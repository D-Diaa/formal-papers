module

public import PaperLib.Probability.CompoundPoisson.Basic
public import PaperLib.Probability.Distributions.LogPoisson.Basic
public import PaperLib.Probability.StochasticCalculus.ItoFormula.Pathwise

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Algebra.BigOperators.Fin

/-!
# Doléans–Dade Jump-Diffusion Exponentials, Pathwise Itô–Lévy Calculus, and Log-Poisson Processes

This module develops deterministic and probabilistic infrastructure for one-dimensional
Itô–Lévy jump-diffusion exponentials and continuous-time log-Poisson processes:

1. **Doléans–Dade geometric jump-diffusion exponentials and Poisson compensator cancellation**
   (`PaperLib.ProbabilityTheory.geomJumpDiffusionExp`):
   multiplicative jump product factorization $z_0 \exp((r - \alpha^2/2) t + \alpha B_t - \Lambda_t)
   \prod_{h \in \text{jumps}} (1 + h)$ (faithful across all $h \in \mathbb{R}$, including
   $1 + h \le 0$), strict positivity and nonnegativity under $1 + h > 0$ / $1 + h \ge 0$,
   log-exponential and compensated Itô–Lévy representation when $1 + h > 0$, calibrated
   constant-jump ($h = \beta - 1$) specialization $b^\gamma \beta^k$, and zero-mean $L^1$
   compensator cancellation with nonpositive drift $\mu (\ln(1 + h) - h) \le 0$.
2. **Pathwise 1D finite-jump + continuous-path chain rule and $C^2$ Itô–Lévy calculus**
   (`PaperLib.ProbabilityTheory.finiteJumpPath`,
   `PaperLib.ProbabilityTheory.finiteJumpLeftLim`,
   `PaperLib.ProbabilityTheory.itoLevyJumpRemainder`):
   càdlàg regularity and left limits of finite-jump perturbations, exact Fundamental-Theorem-of-
   Calculus plus jump-increment decompositions along monotone and strictly monotone partitions,
   second-order Lagrange Taylor representation and quadratic bounds for `itoLevyJumpRemainder` on
   space-time $C^2$ observables $g : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, Föllmer Riemann–Itô
   differential equation satisfaction of jump-free `geomJumpDiffusionExp` along paths with unit
   quadratic variation, and the logarithmic ($g = \ln$) integrating-factor derivation of
   `geomJumpDiffusionExp` for piecewise-$C^1$ multiplicative jump ODEs.
3. **Continuous-time càdlàg log-Poisson processes on general probability spaces**
   (`PaperLib.ProbabilityTheory.logPoissonProcess`,
   `PaperLib.ProbabilityTheory.logPoissonIncrement`):
   driven by any rate-$r$ Poisson counting process
   `ProbabilityTheory.IsPoissonCountingProcess N r P` on an abstract probability space $(\Omega, P)$
   (canonically realized by `isPoissonCountingProcess_poissonCountingProcess` on `unitExpSeqLaw`),
   with pathwise bridge to `geomJumpDiffusionExp`, càdlàg sample paths with explicit left limits,
   multiplicative cocycle factorization, stationary mutually independent increments and history
   independence, exact uncalibrated $n$-th moments $b^{n \gamma t} \exp((\beta^n - 1) r t)$, and
   rate-calibrated ($r = -\gamma \ln b / (\beta - 1)$) unit expectation and She–Leveque $n$-th
   moments for all $t \in \mathbb{R}_{\ge 0}$.

## Main declarations

* `PaperLib.ProbabilityTheory.geomJumpDiffusionExp`,
  `PaperLib.ProbabilityTheory.geomJumpDiffusionExp_eq_exp_add_log`,
  `PaperLib.ProbabilityTheory.geomJumpDiffusionExp_eq_compensated_log`,
  `PaperLib.ProbabilityTheory.geomJumpDiffusionExp_replicate_sub_one`,
  `PaperLib.ProbabilityTheory.exp_nat_mul_log_sub_of_mul_eq`,
  `PaperLib.ProbabilityTheory.exp_nat_mul_log_sub_of_eq_div`,
  `PaperLib.ProbabilityTheory.integrable_sub_mul_log_of_hasLaw_poissonMeasure`,
  `PaperLib.ProbabilityTheory.mul_log_one_add_sub_le_zero`.
* `PaperLib.ProbabilityTheory.finiteJumpPath`, `PaperLib.ProbabilityTheory.finiteJumpLeftLim`,
  `PaperLib.ProbabilityTheory.isCadlag_finiteJumpPath`,
  `PaperLib.ProbabilityTheory.sub_comp_jump_sum_eq_sum_integral_add_jumps`,
  `PaperLib.ProbabilityTheory.finiteJumpPath_comp_sub_eq_integral_add_jumps`,
  `PaperLib.ProbabilityTheory.itoLevyJumpRemainder`,
  `PaperLib.ProbabilityTheory.exists_itoLevyJumpRemainder_eq_half_deriv_sq`,
  `PaperLib.ProbabilityTheory.spacetime_jump_sum_eq_sum_integral_add_jumps`,
  `PaperLib.ProbabilityTheory.tendsto_leftItoSum_geomJumpDiffusionExp_nil`,
  `PaperLib.ProbabilityTheory.multiplicative_jump_ode_eq_geomJumpDiffusionExp`.
* `PaperLib.ProbabilityTheory.logPoissonProcess`,
  `PaperLib.ProbabilityTheory.logPoissonIncrement`,
  `PaperLib.ProbabilityTheory.logPoissonProcess_eq_geomJumpDiffusionExp`,
  `PaperLib.ProbabilityTheory.isCadlag_logPoissonProcess`,
  `PaperLib.ProbabilityTheory.tendsto_logPoissonProcess_nhdsLT`,
  `PaperLib.ProbabilityTheory.logPoissonProcess_mul_logPoissonIncrement`,
  `PaperLib.ProbabilityTheory.iIndepFun_logPoissonIncrement`,
  `PaperLib.ProbabilityTheory.indepFun_logPoissonIncrement_history`,
  `PaperLib.ProbabilityTheory.indepFun_logPoissonProcess_logPoissonIncrement`,
  `PaperLib.ProbabilityTheory.hasLaw_logPoissonIncrement`,
  `PaperLib.ProbabilityTheory.integral_pow_logPoissonProcess`,
  `PaperLib.ProbabilityTheory.integral_logPoissonProcess_of_calibrated`,
  `PaperLib.ProbabilityTheory.integral_pow_logPoissonProcess_of_calibrated`,
  `PaperLib.ProbabilityTheory.integral_logPoissonIncrement_of_calibrated`.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal Nat NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Doléans–Dade jump-diffusion exponentials and compensator cancellation -/

section JumpDiffusionExponential

/-- The one-dimensional Doléans–Dade geometric jump-diffusion exponential
$z_0 \exp\bigl((r - \alpha^2 / 2) t + \alpha B_t - \text{compInt}\bigr)
\prod_{h \in \text{jumps}} (1 + h)$. -/
public def geomJumpDiffusionExp (z₀ r α t bVal : ℝ) (jumps : List ℝ) (compInt : ℝ) : ℝ :=
  z₀ * Real.exp ((r - α ^ 2 / 2) * t + α * bVal - compInt) * (jumps.map fun h ↦ 1 + h).prod

/-- Defining equation for `PaperLib.ProbabilityTheory.geomJumpDiffusionExp`. -/
@[grind =]
public theorem geomJumpDiffusionExp_def (z₀ r α t bVal : ℝ) (jumps : List ℝ) (compInt : ℝ) :
    geomJumpDiffusionExp z₀ r α t bVal jumps compInt =
      z₀ * Real.exp ((r - α ^ 2 / 2) * t + α * bVal - compInt) *
        (jumps.map fun h ↦ 1 + h).prod := (rfl)

/-- Starting from `z₀ = 0`, `geomJumpDiffusionExp` vanishes identically. -/
@[simp, grind =]
public theorem geomJumpDiffusionExp_zero_initial (r α t bVal : ℝ) (jumps : List ℝ)
    (compInt : ℝ) :
    geomJumpDiffusionExp 0 r α t bVal jumps compInt = 0 := by simp [geomJumpDiffusionExp_def]

/-- At `t = 0`, `bVal = 0`, `jumps = []`, and `compInt = 0`, `geomJumpDiffusionExp` equals `z₀`. -/
@[simp, grind =]
public theorem geomJumpDiffusionExp_zero (z₀ r α : ℝ) :
    geomJumpDiffusionExp z₀ r α 0 0 [] 0 = z₀ := by simp [geomJumpDiffusionExp_def]

/-- With no jumps (`jumps = []`), `geomJumpDiffusionExp` reduces to the continuous geometric
diffusion exponential with compensator offset `compInt`. -/
public theorem geomJumpDiffusionExp_nil (z₀ r α t bVal compInt : ℝ) :
    geomJumpDiffusionExp z₀ r α t bVal [] compInt =
      z₀ * Real.exp ((r - α ^ 2 / 2) * t + α * bVal - compInt) := by
  simp [geomJumpDiffusionExp_def]

/-- Strict positivity of `geomJumpDiffusionExp` whenever `0 < z₀` and every jump satisfies
`0 < 1 + h`. -/
public theorem geomJumpDiffusionExp_pos {z₀ : ℝ} (hz₀ : 0 < z₀) (r α t bVal : ℝ)
    {jumps : List ℝ} (hjumps : ∀ h ∈ jumps, 0 < 1 + h) (compInt : ℝ) :
    0 < geomJumpDiffusionExp z₀ r α t bVal jumps compInt := by
  refine mul_pos (mul_pos hz₀ (Real.exp_pos _)) (List.prod_pos fun x hx ↦ ?_)
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hx
  exact hjumps h hh

/-- Nonnegativity of `geomJumpDiffusionExp` whenever `0 ≤ z₀` and every jump satisfies
`0 ≤ 1 + h`. -/
public theorem geomJumpDiffusionExp_nonneg {z₀ : ℝ} (hz₀ : 0 ≤ z₀) (r α t bVal : ℝ)
    {jumps : List ℝ} (hjumps : ∀ h ∈ jumps, 0 ≤ 1 + h) (compInt : ℝ) :
    0 ≤ geomJumpDiffusionExp z₀ r α t bVal jumps compInt := by
  refine mul_nonneg (mul_nonneg hz₀ (Real.exp_nonneg _)) (List.prod_nonneg fun x hx ↦ ?_)
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hx
  exact hjumps h hh

/-- Prepending any jump `h : ℝ` multiplies `geomJumpDiffusionExp` by `1 + h`. -/
public theorem geomJumpDiffusionExp_cons (z₀ r α t bVal h : ℝ) (jumps : List ℝ)
    (compInt : ℝ) :
    geomJumpDiffusionExp z₀ r α t bVal (h :: jumps) compInt =
      (1 + h) * geomJumpDiffusionExp z₀ r α t bVal jumps compInt := by
  rw [geomJumpDiffusionExp_def, geomJumpDiffusionExp_def, List.map_cons, List.prod_cons]
  ring

/-- A total downward jump `h = -1` annihilates `geomJumpDiffusionExp`. -/
public theorem geomJumpDiffusionExp_eq_zero_of_neg_one_mem (z₀ r α t bVal : ℝ)
    {jumps : List ℝ} (hmem : (-1 : ℝ) ∈ jumps) (compInt : ℝ) :
    geomJumpDiffusionExp z₀ r α t bVal jumps compInt = 0 := by
  have hzero : (0 : ℝ) ∈ jumps.map fun h ↦ 1 + h :=
    List.mem_map.mpr ⟨-1, hmem, by norm_num⟩
  rw [geomJumpDiffusionExp_def, List.prod_eq_zero hzero, mul_zero]

private lemma exp_sum_map_log_one_add {jumps : List ℝ} (hjumps : ∀ h ∈ jumps, 0 < 1 + h) :
    Real.exp ((jumps.map fun h ↦ Real.log (1 + h)).sum) =
      (jumps.map fun h ↦ 1 + h).prod := by
  induction jumps with
  | nil => simp
  | cons h hs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, Real.exp_add,
      Real.exp_log (hjumps h List.mem_cons_self),
      ih (fun x hx ↦ hjumps x (List.mem_cons_of_mem h hx))]

/-- **Doléans–Dade log-jump exponential representation**: whenever every relative jump `h ∈ jumps`
satisfies `0 < 1 + h`, `geomJumpDiffusionExp` equals the single exponential
`z₀ * Real.exp ((r - α ^ 2 / 2) * t + α * bVal + (jumps.map fun h ↦ Real.log (1 + h)).sum -
compInt)`. -/
public theorem geomJumpDiffusionExp_eq_exp_add_log (z₀ r α t bVal : ℝ) {jumps : List ℝ}
    (hjumps : ∀ h ∈ jumps, 0 < 1 + h) (compInt : ℝ) :
    geomJumpDiffusionExp z₀ r α t bVal jumps compInt =
      z₀ * Real.exp ((r - α ^ 2 / 2) * t + α * bVal +
        (jumps.map fun h ↦ Real.log (1 + h)).sum - compInt) := by
  rw [geomJumpDiffusionExp_def, ← exp_sum_map_log_one_add hjumps, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Rewriting `geomJumpDiffusionExp` in Øksendal–Sulem compensated Itô–Lévy form whenever
`∀ h ∈ jumps, 0 < 1 + h`, separating the compensated log-jump integral
`(∑ ln(1 + h)) - expectedLog` from the nonlinear jump compensator `expectedLog - compInt`. -/
public theorem geomJumpDiffusionExp_eq_compensated_log (z₀ r α t bVal : ℝ) {jumps : List ℝ}
    (hjumps : ∀ h ∈ jumps, 0 < 1 + h) (expectedLog compInt : ℝ) :
    geomJumpDiffusionExp z₀ r α t bVal jumps compInt =
      z₀ * Real.exp ((r - α ^ 2 / 2) * t + α * bVal +
        ((jumps.map fun h ↦ Real.log (1 + h)).sum - expectedLog) +
        (expectedLog - compInt)) := by
  rw [geomJumpDiffusionExp_eq_exp_add_log _ _ _ _ _ hjumps]; congr 2; ring

/-- For `k` constant jumps of size `β - 1` (for arbitrary `β : ℝ`) and linear compensator
`(β - 1) * μ`, `geomJumpDiffusionExp` simplifies to the multiplicative product form with
`β ^ k`. -/
public theorem geomJumpDiffusionExp_replicate_sub_one (z₀ r α t bVal β : ℝ) (k : ℕ) (μ : ℝ) :
    geomJumpDiffusionExp z₀ r α t bVal (List.replicate k (β - 1)) ((β - 1) * μ) =
      z₀ * Real.exp ((r - α ^ 2 / 2) * t + α * bVal - (β - 1) * μ) * β ^ k := by
  rw [geomJumpDiffusionExp_def, List.map_replicate, show 1 + (β - 1) = β by ring,
    List.prod_replicate]

/-- When `0 < β`, `geomJumpDiffusionExp` for `k` constant jumps of size `β - 1` also reduces to
the exponential form with `k * ln β - (β - 1) * μ`. -/
public theorem geomJumpDiffusionExp_replicate_sub_one_eq_exp_log (z₀ r α t bVal : ℝ) {β : ℝ}
    (hβ : 0 < β) (k : ℕ) (μ : ℝ) :
    geomJumpDiffusionExp z₀ r α t bVal (List.replicate k (β - 1)) ((β - 1) * μ) =
      z₀ * Real.exp ((r - α ^ 2 / 2) * t + α * bVal +
        (k : ℝ) * Real.log β - (β - 1) * μ) := by
  rw [geomJumpDiffusionExp_eq_exp_add_log _ _ _ _ _ (fun h hh ↦ by
      rw [(List.mem_replicate.mp hh).2]; linarith),
    List.map_replicate, List.sum_replicate, nsmul_eq_mul, show 1 + (β - 1) = β by ring]

/-- When `0 < b`, `0 < β`, and the expected jump count `μ` satisfies `(β - 1) * μ = -(γ * ln b)`,
exponentiating `k * ln β - (β - 1) * μ` yields the log-Poisson factor `b ^ γ * β ^ k`. -/
public theorem exp_nat_mul_log_sub_of_mul_eq {b γ β μ : ℝ} (hb : 0 < b) (hβ : 0 < β) (k : ℕ)
    (hμ : (β - 1) * μ = -(γ * Real.log b)) :
    Real.exp ((k : ℝ) * Real.log β - (β - 1) * μ) = b ^ γ * β ^ k := by
  rw [hμ, sub_neg_eq_add, add_comm, mul_comm γ (Real.log b), Real.exp_add,
    ← Real.rpow_def_of_pos hb, Real.exp_nat_mul, Real.exp_log hβ]

/-- Rate-calibrated division form (`β ≠ 1`, `μ = logPoissonCalibratedRate b γ β`):
exponentiating `k * ln β - (β - 1) * μ` yields `b ^ γ * β ^ k`. -/
public theorem exp_nat_mul_log_sub_of_eq_div {b γ β μ : ℝ} (hb : 0 < b) (hβ : 0 < β)
    (hβ_ne : β ≠ 1) (k : ℕ) (hμ : μ = logPoissonCalibratedRate b γ β) :
    Real.exp ((k : ℝ) * Real.log β - (β - 1) * μ) = b ^ γ * β ^ k :=
  exp_nat_mul_log_sub_of_mul_eq hb hβ k
    (by rw [hμ, logPoissonCalibratedRate_def, mul_div_cancel₀ _ (sub_ne_zero.mpr hβ_ne)])

/-- Pure-jump calibrated specialization of `geomJumpDiffusionExp` for `k` jumps of size `β - 1`:
when `(β - 1) * μ = -(γ * ln b)` (`0 < b`, all `β : ℝ`), `geomJumpDiffusionExp` evaluates to
`b ^ γ * β ^ k`. -/
public theorem geomJumpDiffusionExp_replicate_of_mul_eq {b γ : ℝ} (hb : 0 < b) (β μ : ℝ)
    (t : ℝ) (k : ℕ) (hμ : (β - 1) * μ = -(γ * Real.log b)) :
    geomJumpDiffusionExp 1 0 0 t 0 (List.replicate k (β - 1)) ((β - 1) * μ) =
      b ^ γ * β ^ k := by
  rw [geomJumpDiffusionExp_replicate_sub_one, hμ,
    show (0 - (0 : ℝ) ^ 2 / 2) * t + 0 * 0 - -(γ * Real.log b) = γ * Real.log b by ring,
    one_mul, mul_comm γ (Real.log b), ← Real.rpow_def_of_pos hb]

/-- Constant-amplitude Poisson compensator cancellation in $L^1(P)$: if $N \sim \mathrm{Po}(\mu)$
on $(\Omega, P)$, then $\omega \mapsto ((N(\omega) : \mathbb{R}) - \mu) \ln(1 + h)$ is
$P$-integrable with zero expectation. -/
public theorem integrable_sub_mul_log_of_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → ℕ} {μ : ℝ≥0}
    (hN : HasLaw N (poissonMeasure μ) P) (h : ℝ) :
    Integrable (fun ω ↦ ((N ω : ℝ) - (μ : ℝ)) * Real.log (1 + h)) P ∧
      ∫ ω, ((N ω : ℝ) - (μ : ℝ)) * Real.log (1 + h) ∂P = 0 := by
  have hintN : Integrable (fun ω ↦ (N ω : ℝ)) P := by
    have hbase := integrable_natCast_poissonMeasure μ
    have hmap : AEStronglyMeasurable (fun j : ℕ ↦ (j : ℝ)) (P.map N) :=
      (measurable_from_top.aestronglyMeasurable :
        AEStronglyMeasurable (fun j : ℕ ↦ (j : ℝ)) (poissonMeasure μ)).mono_measure
        (by rw [hN.map_eq])
    exact (integrable_map_measure hmap hN.aemeasurable).mp (hN.map_eq.symm ▸ hbase)
  have hint_sub : Integrable (fun ω ↦ ((N ω : ℝ) - (μ : ℝ)) * Real.log (1 + h)) P :=
    (hintN.sub (integrable_const (μ : ℝ))).mul_const _
  have hint_eq : ∫ ω, (N ω : ℝ) ∂P = (μ : ℝ) := by
    have hrew : (∫ ω, (N ω : ℝ) ∂P) = ∫ j, (j : ℝ) ∂(P.map N) :=
      (integral_map hN.aemeasurable (measurable_from_top.aestronglyMeasurable)).symm
    rw [hrew, hN.map_eq, TauCeti.Probability.integral_natCast_poissonMeasure]
  refine ⟨hint_sub, ?_⟩
  rw [integral_mul_const, integral_sub hintN (integrable_const (μ : ℝ)), integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, hint_eq, sub_self, zero_mul]

/-- Nonlinear Jensen compensator drift bound: for `0 ≤ μ` and `0 < 1 + h`,
`μ * (Real.log (1 + h) - h) ≤ 0`. -/
public theorem mul_log_one_add_sub_le_zero {μ h : ℝ} (hμ : 0 ≤ μ) (hh : 0 < 1 + h) :
    μ * (Real.log (1 + h) - h) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos hμ (sub_nonpos.mpr ((Real.log_le_sub_one_of_pos hh).trans_eq
    (by ring)))

/-- Strict nonlinear Jensen compensator drift bound: for `0 < μ`, `0 < 1 + h`, and `h ≠ 0`,
`μ * (Real.log (1 + h) - h) < 0`. -/
public theorem mul_log_one_add_sub_lt_zero {μ h : ℝ} (hμ : 0 < μ) (hh : 0 < 1 + h)
    (hh0 : h ≠ 0) :
    μ * (Real.log (1 + h) - h) < 0 := by
  have h1 : 1 + h ≠ 1 := fun heq ↦ hh0 (by linarith)
  have hlt : Real.log (1 + h) < (1 + h) - 1 := Real.log_lt_sub_one_of_pos hh h1
  exact mul_neg_of_pos_of_neg hμ (sub_neg.mpr (by linarith))

end JumpDiffusionExponential

/-! ### Pathwise 1D finite-jump + continuous-path chain rule and $C^2$ Itô–Lévy calculus -/

section PathwiseItoLevyChainRule

/-- Càdlàg perturbation of a real path `c : ℝ → ℝ` adding jump amplitudes `Δ k` at the right
partition nodes `τ k.succ` (`k : Fin m`). -/
public def finiteJumpPath (c : ℝ → ℝ) {m : ℕ} (τ : Fin (m + 1) → ℝ) (Δ : Fin m → ℝ)
    (t : ℝ) : ℝ :=
  c t + ∑ k : Fin m, if τ k.succ ≤ t then Δ k else 0

/-- Defining equation for `PaperLib.ProbabilityTheory.finiteJumpPath`. -/
public theorem finiteJumpPath_def (c : ℝ → ℝ) {m : ℕ} (τ : Fin (m + 1) → ℝ) (Δ : Fin m → ℝ) :
    finiteJumpPath c τ Δ = fun t ↦ c t + ∑ k : Fin m, if τ k.succ ≤ t then Δ k else 0 := (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.finiteJumpPath`. -/
@[simp, grind =]
public theorem finiteJumpPath_apply (c : ℝ → ℝ) {m : ℕ} (τ : Fin (m + 1) → ℝ) (Δ : Fin m → ℝ)
    (t : ℝ) :
    finiteJumpPath c τ Δ t = c t + ∑ k : Fin m, if τ k.succ ≤ t then Δ k else 0 := (rfl)

/-- Left-limit companion of `finiteJumpPath`, summing strictly prior jump amplitudes
(`τ k.succ < t`). -/
public def finiteJumpLeftLim (c : ℝ → ℝ) {m : ℕ} (τ : Fin (m + 1) → ℝ) (Δ : Fin m → ℝ)
    (t : ℝ) : ℝ :=
  c t + ∑ k : Fin m, if τ k.succ < t then Δ k else 0

/-- Defining equation for `PaperLib.ProbabilityTheory.finiteJumpLeftLim`. -/
public theorem finiteJumpLeftLim_def (c : ℝ → ℝ) {m : ℕ} (τ : Fin (m + 1) → ℝ)
    (Δ : Fin m → ℝ) :
    finiteJumpLeftLim c τ Δ =
      fun t ↦ c t + ∑ k : Fin m, if τ k.succ < t then Δ k else 0 := (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.finiteJumpLeftLim`. -/
@[simp, grind =]
public theorem finiteJumpLeftLim_apply (c : ℝ → ℝ) {m : ℕ} (τ : Fin (m + 1) → ℝ) (Δ : Fin m → ℝ)
    (t : ℝ) :
    finiteJumpLeftLim c τ Δ t = c t + ∑ k : Fin m, if τ k.succ < t then Δ k else 0 := (rfl)

private lemma tendsto_step_nhdsGT (a d t : ℝ) :
    ContinuousWithinAt (fun s : ℝ ↦ if a ≤ s then d else 0) (Set.Ioi t) t := by
  by_cases h : a ≤ t
  · have hc : ContinuousWithinAt (fun _ : ℝ ↦ d) (Set.Ioi t) t := continuousWithinAt_const
    refine hc.congr (fun s hs ↦ ?_) ?_
    · exact Eq.symm (by simp [h.trans (Set.mem_Ioi.mp hs).le])
    · exact Eq.symm (by simp [h])
  · have hc : ContinuousWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ioi t) t := continuousWithinAt_const
    refine hc.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (not_le.mp h)] with s hs
      exact Eq.symm (by simp [not_le.mpr hs.2])
    · exact Eq.symm (by simp [h])

private lemma tendsto_step_nhdsLT (a d t : ℝ) :
    Tendsto (fun s : ℝ ↦ if a ≤ s then d else 0) (𝓝[<] t) (𝓝 (if a < t then d else 0)) := by
  by_cases h : a < t
  · simp only [h, ↓reduceIte]
    refine (tendsto_const_nhds (x := d)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT h] with s hs
    simp [hs.1.le]
  · simp only [h, ↓reduceIte]
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp [not_le.mpr ((Set.mem_Iio.mp hs).trans_le (not_lt.mp h))]

/-- At every point `t` where `c` is continuous, `finiteJumpPath c τ Δ` has left limit equal to
`finiteJumpLeftLim c τ Δ t`. -/
public theorem tendsto_finiteJumpPath_nhdsLT {c : ℝ → ℝ} {m : ℕ} (τ : Fin (m + 1) → ℝ)
    (Δ : Fin m → ℝ) {t : ℝ} (hc : ContinuousAt c t) :
    Tendsto (finiteJumpPath c τ Δ) (𝓝[<] t) (𝓝 (finiteJumpLeftLim c τ Δ t)) := by
  rw [finiteJumpPath_def, finiteJumpLeftLim_apply]
  exact (hc.tendsto.mono_left nhdsWithin_le_nhds).add
    (tendsto_finsetSum Finset.univ fun k _ ↦ tendsto_step_nhdsLT (τ k.succ) (Δ k) t)

/-- If `c : ℝ → ℝ` is continuous, `finiteJumpPath c τ Δ` is càdlàg on `ℝ`. -/
public theorem isCadlag_finiteJumpPath {c : ℝ → ℝ} (hc : Continuous c) {m : ℕ}
    (τ : Fin (m + 1) → ℝ) (Δ : Fin m → ℝ) :
    IsCadlag (finiteJumpPath c τ Δ) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ⟨finiteJumpLeftLim c τ Δ t,
    tendsto_finiteJumpPath_nhdsLT τ Δ hc.continuousAt⟩⟩
  rw [finiteJumpPath_def]
  exact hc.continuousWithinAt.tendsto.add
    (tendsto_finsetSum Finset.univ fun k _ ↦ tendsto_step_nhdsGT (τ k.succ) (Δ k) t)

private lemma prefix_jump_sum_succ {m : ℕ} (Δ : Fin m → ℝ) (k : Fin m) :
    (∑ i : Fin m, if i.succ ≤ k.succ then Δ i else 0) =
      (∑ i : Fin m, if i < k then Δ i else 0) + Δ k := by
  have hiff (i : Fin m) : i.succ ≤ k.succ ↔ i ≤ k := Fin.succ_le_succ_iff
  simp_rw [hiff]
  have hsplit : ∀ i : Fin m, (if i ≤ k then Δ i else 0) =
      (if i < k then Δ i else 0) + (if i = k then Δ i else 0) := fun i ↦ by
    rcases lt_trichotomy i k with hlt | rfl | hgt
    · simp [hlt, hlt.le, hlt.ne]
    · simp
    · simp [not_le.mpr hgt, not_lt.mpr hgt.le, hgt.ne']
  simp [hsplit, Finset.sum_add_distrib]

private lemma prefix_jump_sum_castSucc {m : ℕ} (Δ : Fin m → ℝ) (k : Fin m) :
    (∑ i : Fin m, if i.succ ≤ k.castSucc then Δ i else 0) =
      ∑ i : Fin m, if i < k then Δ i else 0 :=
  Finset.sum_congr rfl fun i _ ↦ by simp only [Fin.succ_le_castSucc_iff]

private lemma sum_intervalIntegral_fin {f : ℝ → ℝ} :
    ∀ {m : ℕ} (τ : Fin (m + 1) → ℝ),
      (∀ k : Fin m, IntervalIntegrable f volume (τ k.castSucc) (τ k.succ)) →
      IntervalIntegrable f volume (τ 0) (τ (Fin.last m)) ∧
        (∑ k : Fin m, ∫ t in (τ k.castSucc)..(τ k.succ), f t) =
          ∫ t in (τ 0)..(τ (Fin.last m)), f t
  | 0, τ, _ => ⟨by simp [IntervalIntegrable], by simp⟩
  | m + 1, τ, hint => by
    obtain ⟨hint_init, hsum_init⟩ :=
      sum_intervalIntegral_fin (fun j : Fin (m + 1) ↦ τ j.castSucc) (fun k ↦ hint k.castSucc)
    have hlast := hint (Fin.last m)
    simp only [Fin.castSucc_zero] at hint_init hsum_init
    have hint_init' : IntervalIntegrable f volume (τ 0) (τ (Fin.last m).castSucc) := hint_init
    have hlast' : IntervalIntegrable f volume (τ (Fin.last m).castSucc) (τ (Fin.last (m + 1))) :=
      hlast
    refine ⟨hint_init'.trans hlast', ?_⟩
    rw [Fin.sum_univ_castSucc]
    have hsum_cast : (∑ k : Fin m, ∫ t in (τ k.castSucc.castSucc)..(τ k.castSucc.succ), f t) =
        ∑ k : Fin m, ∫ t in (τ k.castSucc.castSucc)..(τ k.succ.castSucc), f t :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Fin.castSucc_succ]
    rw [hsum_cast, hsum_init, Fin.succ_last,
      intervalIntegral.integral_add_adjacent_intervals hint_init' hlast']

/-- **1D partition chain rule for $C^1$ drift plus discrete jumps**: along any monotone partition
`0 = τ 0 ≤ τ 1 ≤ ... ≤ τ m = T` where `c` has continuous derivative `u` on `[0, T]` and jump
amplitudes `Δ k` are added after each subinterval `[τ k.castSucc, τ k.succ]`, `g(c T + ∑ Δ_k) -
g(c 0)` equals the sum of subinterval FTC integrals plus the sum of discrete jump increments. -/
public theorem sub_comp_jump_sum_eq_sum_integral_add_jumps {c u g : ℝ → ℝ} {T : ℝ} {m : ℕ}
    {τ : Fin (m + 1) → ℝ} (Δ : Fin m → ℝ) (hτ : Monotone τ) (hτ0 : τ 0 = 0)
    (hτT : τ (Fin.last m) = T) (hc : ∀ t ∈ Set.Icc 0 T, HasDerivAt c (u t) t)
    (hu : ContinuousOn u (Set.Icc 0 T)) (hg : ContDiff ℝ 1 g) :
    g (c T + ∑ k : Fin m, Δ k) - g (c 0) =
      (∑ k : Fin m, ∫ t in (τ k.castSucc)..(τ k.succ),
        deriv g (c t + ∑ i : Fin m, if i < k then Δ i else 0) * u t) +
      ∑ k : Fin m,
        (g (c (τ k.succ) + (∑ i : Fin m, if i < k then Δ i else 0) + Δ k) -
          g (c (τ k.succ) + ∑ i : Fin m, if i < k then Δ i else 0)) := by
  let node (j : Fin (m + 1)) : ℝ := c (τ j) + ∑ i : Fin m, if i.succ ≤ j then Δ i else 0
  have hnode0 : node 0 = c 0 := by simp [node, hτ0]
  have hnodem : node (Fin.last m) = c T + ∑ k : Fin m, Δ k := by simp [node, hτT, Fin.le_last]
  rw [← hnodem, ← hnode0, ← Fin.sum_univ_succ_sub_castSucc (fun j ↦ g (node j)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let S : ℝ := ∑ i : Fin m, if i < k then Δ i else 0
  have hk_succ : node k.succ = c (τ k.succ) + S + Δ k := by
    dsimp only [node, S]; rw [prefix_jump_sum_succ, add_assoc]
  have hk_cast : node k.castSucc = c (τ k.castSucc) + S := by
    dsimp only [node, S]; rw [prefix_jump_sum_castSucc]
  rw [hk_succ, hk_cast]
  have hsub_Icc : Set.uIcc (τ k.castSucc) (τ k.succ) ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_le (hτ (Fin.castSucc_le_succ k))]
    exact fun t ht ↦ ⟨hτ0 ▸ (hτ (Fin.zero_le k.castSucc)).trans ht.1,
      ht.2.trans (hτT ▸ hτ (Fin.le_last k.succ))⟩
  have hc_cont : ContinuousOn c (Set.Icc 0 T) := fun t ht ↦
    (hc t ht).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Set.uIcc (τ k.castSucc) (τ k.succ),
      HasDerivAt (fun s ↦ g (c s + S)) (deriv g (c t + S) * u t) t := fun t ht ↦
    ((hg.differentiable one_ne_zero (c t + S)).hasDerivAt).comp t
      ((hc t (hsub_Icc ht)).add_const S)
  have hint_cont : ContinuousOn (fun t ↦ deriv g (c t + S) * u t)
      (Set.uIcc (τ k.castSucc) (τ k.succ)) :=
    ((hg.continuous_deriv le_rfl).comp_continuousOn
      ((hc_cont.mono hsub_Icc).add continuousOn_const)).mul (hu.mono hsub_Icc)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cont.intervalIntegrable
  dsimp only [S] at hftc ⊢
  linarith

/-- **Global 1D finite-jump chain rule**: along a strictly monotone partition
`0 = τ 0 < τ 1 < ... < τ m = T`, `x = finiteJumpPath c τ Δ` and `x⁻ = finiteJumpLeftLim c τ Δ`
satisfy `g(x T) - g(x 0) = ∫_0^T g'(x t) u(t) dt + ∑_k (g(x⁻(τ_{k+1}) + Δ_k) - g(x⁻(τ_{k+1})))`. -/
public theorem finiteJumpPath_comp_sub_eq_integral_add_jumps {c u g : ℝ → ℝ} {T : ℝ} {m : ℕ}
    {τ : Fin (m + 1) → ℝ} (Δ : Fin m → ℝ) (hτ : StrictMono τ) (hτ0 : τ 0 = 0)
    (hτT : τ (Fin.last m) = T) (hc : ∀ t ∈ Set.Icc 0 T, HasDerivAt c (u t) t)
    (hu : ContinuousOn u (Set.Icc 0 T)) (hg : ContDiff ℝ 1 g) :
    g (finiteJumpPath c τ Δ T) - g (finiteJumpPath c τ Δ 0) =
      (∫ t in (0 : ℝ)..T, deriv g (finiteJumpPath c τ Δ t) * u t) +
      ∑ k : Fin m,
        (g (finiteJumpLeftLim c τ Δ (τ k.succ) + Δ k) -
          g (finiteJumpLeftLim c τ Δ (τ k.succ))) := by
  have hx0 : finiteJumpPath c τ Δ 0 = c 0 := by
    rw [finiteJumpPath_apply, Finset.sum_eq_zero, add_zero]
    intro k _
    have hlt : ¬ τ k.succ ≤ 0 := not_le.mpr (hτ0 ▸ hτ (Fin.succ_pos k))
    simp [hlt]
  have hxT : finiteJumpPath c τ Δ T = c T + ∑ k : Fin m, Δ k := by
    rw [finiteJumpPath_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hle : τ k.succ ≤ T := hτT ▸ hτ.monotone (Fin.le_last k.succ)
    simp [hle]
  have hleft (k : Fin m) :
      finiteJumpLeftLim c τ Δ (τ k.succ) =
        c (τ k.succ) + ∑ i : Fin m, if i < k then Δ i else 0 := by
    rw [finiteJumpLeftLim_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [hτ.lt_iff_lt, Fin.succ_lt_succ_iff]
  rw [hx0, hxT, sub_comp_jump_sum_eq_sum_integral_add_jumps Δ hτ.monotone hτ0 hτT hc hu hg]
  simp_rw [hleft]
  congr 1
  have hc_cont : ContinuousOn c (Set.Icc 0 T) := fun t ht ↦
    (hc t ht).continuousAt.continuousWithinAt
  have hae_Ioc (k : Fin m) :
      ∀ᵐ t ∂(volume.restrict (Set.Ioc (τ k.castSucc) (τ k.succ))),
        deriv g (c t + ∑ i : Fin m, if i < k then Δ i else 0) * u t =
          deriv g (finiteJumpPath c τ Δ t) * u t := by
    have hne : ∀ᵐ t ∂volume, t ≠ τ k.succ := compl_mem_ae_iff.mpr (measure_singleton (τ k.succ))
    refine (ae_restrict_of_ae hne).mp ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht hne_t
    have hts : t < τ k.succ := lt_of_le_of_ne ht.2 hne_t
    have hx_eq : finiteJumpPath c τ Δ t = c t + ∑ i : Fin m, if i < k then Δ i else 0 := by
      rw [finiteJumpPath_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hik : i < k
      · simp [hik, (hτ.monotone (Fin.succ_le_castSucc_iff.mpr hik)).trans ht.1.le]
      · have hki : k.succ ≤ i.succ := Fin.succ_le_succ_iff.mpr (not_lt.mp hik)
        simp [hik, not_le.mpr (hts.trans_le (hτ.monotone hki))]
    rw [hx_eq]
  have hint_sub (k : Fin m) :
      IntervalIntegrable (fun t ↦ deriv g (finiteJumpPath c τ Δ t) * u t) volume
        (τ k.castSucc) (τ k.succ) := by
    have hlt_k : τ k.castSucc < τ k.succ := hτ Fin.castSucc_lt_succ
    have hsub_Icc : Set.uIcc (τ k.castSucc) (τ k.succ) ⊆ Set.Icc 0 T := by
      rw [Set.uIcc_of_le hlt_k.le]
      exact fun t ht ↦ ⟨hτ0 ▸ (hτ.monotone (Fin.zero_le k.castSucc)).trans ht.1,
        ht.2.trans (hτT ▸ hτ.monotone (Fin.le_last k.succ))⟩
    have hcont_k : ContinuousOn
        (fun t ↦ deriv g (c t + ∑ i : Fin m, if i < k then Δ i else 0) * u t)
        (Set.uIcc (τ k.castSucc) (τ k.succ)) :=
      ((hg.continuous_deriv le_rfl).comp_continuousOn
        ((hc_cont.mono hsub_Icc).add continuousOn_const)).mul (hu.mono hsub_Icc)
    exact ⟨hcont_k.intervalIntegrable.1.congr (hae_Ioc k), by
      rw [Set.Ioc_eq_empty (not_lt.mpr hlt_k.le)]; exact integrableOn_empty⟩
  have hsum_eq :
      (∑ k : Fin m, ∫ t in (τ k.castSucc)..(τ k.succ),
        deriv g (c t + ∑ i : Fin m, if i < k then Δ i else 0) * u t) =
      ∑ k : Fin m, ∫ t in (τ k.castSucc)..(τ k.succ),
        deriv g (finiteJumpPath c τ Δ t) * u t := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hle := hτ.monotone (Fin.castSucc_le_succ k)
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    exact setIntegral_congr_ae measurableSet_Ioc (ae_imp_of_ae_restrict (hae_Ioc k))
  rw [hsum_eq, (sum_intervalIntegral_fin τ hint_sub).2, hτ0, hτT]

/-- First-order Taylor / Itô–Lévy nonlinear jump remainder
`g(t, x + δ) - g(t, x) - ∂_x g(t, x) δ` for a space-time observable `g : ℝ → ℝ → ℝ`. -/
public def itoLevyJumpRemainder (g : ℝ → ℝ → ℝ) (t x δ : ℝ) : ℝ :=
  g t (x + δ) - g t x - deriv (g t) x * δ

/-- Defining equation for `PaperLib.ProbabilityTheory.itoLevyJumpRemainder`. -/
@[grind =]
public theorem itoLevyJumpRemainder_def (g : ℝ → ℝ → ℝ) (t x δ : ℝ) :
    itoLevyJumpRemainder g t x δ = g t (x + δ) - g t x - deriv (g t) x * δ := (rfl)

/-- At zero jump amplitude `δ = 0`, `itoLevyJumpRemainder` vanishes. -/
@[simp, grind =]
public theorem itoLevyJumpRemainder_zero (g : ℝ → ℝ → ℝ) (t x : ℝ) :
    itoLevyJumpRemainder g t x 0 = 0 := by simp [itoLevyJumpRemainder_def]

/-- **Second-order Lagrange Taylor representation of `itoLevyJumpRemainder`**: if `g t : ℝ → ℝ`
is $C^2$, then for every `x, δ : ℝ` there exists `ξ ∈ uIcc x (x + δ)` such that
`itoLevyJumpRemainder g t x δ = (1 / 2) * ∂_{xx} g(t, ξ) * δ ^ 2`. -/
public theorem exists_itoLevyJumpRemainder_eq_half_deriv_sq {g : ℝ → ℝ → ℝ} (t : ℝ)
    (hg : ContDiff ℝ 2 (g t)) (x δ : ℝ) :
    ∃ ξ ∈ Set.uIcc x (x + δ),
      itoLevyJumpRemainder g t x δ = (1 / 2) * deriv (deriv (g t)) ξ * δ ^ 2 := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · exact ⟨x, Set.left_mem_uIcc, by simp⟩
  · have hne : x ≠ x + δ := fun h ↦ hδ (by linarith)
    obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne
      (hg.contDiffOn : ContDiffOn ℝ ((1 : ℕ) + 1) (g t) (Set.uIcc x (x + δ)))
    have htaylor : taylorWithinEval (g t) 1 (Set.uIcc x (x + δ)) x (x + δ) =
        g t x + deriv (g t) x * δ := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval]
      simp only [zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, pow_one,
        iteratedDerivWithin_one, smul_eq_mul, add_sub_cancel_left]
      rw [((hg.differentiable two_ne_zero) x).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_uIcc hne x Set.left_mem_uIcc)]
      ring
    rw [htaylor] at hrem
    change g t (x + δ) - (g t x + deriv (g t) x * δ) =
      iteratedDeriv 2 (g t) ξ * (x + δ - x) ^ 2 / ↑(2 : ℕ).factorial at hrem
    rw [iteratedDeriv_succ, iteratedDeriv_one, add_sub_cancel_left,
      show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at hrem
    exact ⟨ξ, Set.uIoo_subset_uIcc_self hξ, by rw [itoLevyJumpRemainder_def]; linarith⟩

/-- Quadratic bound `|itoLevyJumpRemainder g t x δ| ≤ (1 / 2) * M * δ ^ 2` whenever `g t` is $C^2$
and `|∂_{xx} g(t, y)| ≤ M` on `uIcc x (x + δ)`. -/
public theorem abs_itoLevyJumpRemainder_le {g : ℝ → ℝ → ℝ} (t : ℝ) (hg : ContDiff ℝ 2 (g t))
    (x δ : ℝ) {M : ℝ} (hM : ∀ y ∈ Set.uIcc x (x + δ), |deriv (deriv (g t)) y| ≤ M) :
    |itoLevyJumpRemainder g t x δ| ≤ (1 / 2) * M * δ ^ 2 := by
  obtain ⟨ξ, hξ, heq⟩ := exists_itoLevyJumpRemainder_eq_half_deriv_sq t hg x δ
  rw [heq, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
    abs_of_nonneg (sq_nonneg δ)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hM ξ hξ) (by positivity)) (sq_nonneg δ)

private lemma contDiff_partial_snd {g : ℝ → ℝ → ℝ} {n : ℕ}
    (hg : ContDiff ℝ (n + 1) (Function.uncurry g)) :
    ContDiff ℝ n (Function.uncurry fun t x ↦ deriv (g t) x) := by
  have heq : (Function.uncurry fun t x ↦ deriv (g t) x) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry g) p (0, 1) := by
    ext ⟨t, x⟩
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
      (HasFDerivAt.comp_hasDerivAt x
        ((hg.differentiable (by simp)).differentiableAt (x := (t, x))).hasFDerivAt
        (HasDerivAt.prodMk (hasDerivAt_const x t) (hasDerivAt_id x))).deriv
  rw [heq]
  exact (hg.fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const

private lemma contDiff_partial_fst {g : ℝ → ℝ → ℝ} {n : ℕ}
    (hg : ContDiff ℝ (n + 1) (Function.uncurry g)) :
    ContDiff ℝ n (Function.uncurry fun t x ↦ deriv (fun s ↦ g s x) t) := by
  have hswap : ContDiff ℝ (n + 1) (Function.uncurry fun x t ↦ g t x) :=
    hg.comp (contDiff_snd.prodMk contDiff_fst)
  have hc := (contDiff_partial_snd hswap).comp (contDiff_snd.prodMk contDiff_fst)
  have heq : ((Function.uncurry fun x t ↦ deriv (fun s ↦ g s x) t) ∘ fun p : ℝ × ℝ ↦ (p.2, p.1)) =
      Function.uncurry fun t x ↦ deriv (fun s ↦ g s x) t := by ext ⟨_, _⟩; rfl
  rwa [heq] at hc

/-- **Space-time $C^2$ finite-jump + $C^1$ chain rule with Itô–Lévy remainder decomposition**:
for `g : ℝ → ℝ → ℝ` with `Function.uncurry g` of class $C^2$ along a monotone partition
`0 = τ 0 ≤ τ 1 ≤ ... ≤ τ m = T`, `g(T, c T + ∑ Δ_k) - g(0, c 0)` decomposes into the space-time
FTC drift integrals, the first-order linear jump sum `∑ ∂_x g(τ_{k+1}, x^-_k) Δ_k`, and the
second-order Taylor jump remainder sum `∑ itoLevyJumpRemainder g (τ_{k+1}) x^-_k (Δ_k)`. -/
public theorem spacetime_jump_sum_eq_sum_integral_add_jumps {g : ℝ → ℝ → ℝ} {c u : ℝ → ℝ} {T : ℝ}
    {m : ℕ} {τ : Fin (m + 1) → ℝ} (Δ : Fin m → ℝ) (hτ : Monotone τ) (hτ0 : τ 0 = 0)
    (hτT : τ (Fin.last m) = T) (hc : ∀ t ∈ Set.Icc 0 T, HasDerivAt c (u t) t)
    (hu : ContinuousOn u (Set.Icc 0 T)) (hg : ContDiff ℝ 2 (Function.uncurry g)) :
    g T (c T + ∑ k : Fin m, Δ k) - g 0 (c 0) =
      (∑ k : Fin m, ∫ t in (τ k.castSucc)..(τ k.succ),
        (deriv (fun s ↦ g s (c t + ∑ i : Fin m, if i < k then Δ i else 0)) t +
          deriv (g t) (c t + ∑ i : Fin m, if i < k then Δ i else 0) * u t)) +
      (∑ k : Fin m,
        deriv (g (τ k.succ)) (c (τ k.succ) + ∑ i : Fin m, if i < k then Δ i else 0) * Δ k) +
      ∑ k : Fin m,
        itoLevyJumpRemainder g (τ k.succ)
          (c (τ k.succ) + ∑ i : Fin m, if i < k then Δ i else 0) (Δ k) := by
  let node (j : Fin (m + 1)) : ℝ := c (τ j) + ∑ i : Fin m, if i.succ ≤ j then Δ i else 0
  have hnode0 : g (τ 0) (node 0) = g 0 (c 0) := by simp [node, hτ0]
  have hnodem : g (τ (Fin.last m)) (node (Fin.last m)) = g T (c T + ∑ k : Fin m, Δ k) := by
    simp [node, hτT, Fin.le_last]
  rw [← hnodem, ← hnode0, ← Fin.sum_univ_succ_sub_castSucc (fun j ↦ g (τ j) (node j)),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hg1 : ContDiff ℝ ((1 : ℕ) + 1) (Function.uncurry g) := hg
  have hc_cont : ContinuousOn c (Set.Icc 0 T) := fun t ht ↦
    (hc t ht).continuousAt.continuousWithinAt
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let S : ℝ := ∑ i : Fin m, if i < k then Δ i else 0
  have hk_succ : node k.succ = c (τ k.succ) + S + Δ k := by
    dsimp only [node, S]; rw [prefix_jump_sum_succ, add_assoc]
  have hk_cast : node k.castSucc = c (τ k.castSucc) + S := by
    dsimp only [node, S]; rw [prefix_jump_sum_castSucc]
  rw [hk_succ, hk_cast]
  have hsub_Icc : Set.uIcc (τ k.castSucc) (τ k.succ) ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_le (hτ (Fin.castSucc_le_succ k))]
    exact fun t ht ↦ ⟨hτ0 ▸ (hτ (Fin.zero_le k.castSucc)).trans ht.1,
      ht.2.trans (hτT ▸ hτ (Fin.le_last k.succ))⟩
  have hderiv : ∀ t ∈ Set.uIcc (τ k.castSucc) (τ k.succ),
      HasDerivAt (fun s ↦ g s (c s + S))
        (deriv (fun s ↦ g s (c t + S)) t + deriv (g t) (c t + S) * u t) t := by
    intro t ht
    have hfd := ((hg.differentiable two_ne_zero).differentiableAt (x := (t, c t + S))).hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk ((hc t (hsub_Icc ht)).add_const S))
    have h1 : fderiv ℝ (Function.uncurry g) (t, c t + S) (1, u t) =
        fderiv ℝ (Function.uncurry g) (t, c t + S) (1, 0) +
          u t * fderiv ℝ (Function.uncurry g) (t, c t + S) (0, 1) := by
      rw [show ((1 : ℝ), u t) = (1, 0) + u t • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
        map_add, map_smul, smul_eq_mul]
    have hdt : deriv (fun s ↦ g s (c t + S)) t =
        fderiv ℝ (Function.uncurry g) (t, c t + S) (1, 0) := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
        (hfd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (c t + S)))).deriv
    have hdx : deriv (g t) (c t + S) =
        fderiv ℝ (Function.uncurry g) (t, c t + S) (0, 1) := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
        (hfd.comp_hasDerivAt (c t + S)
          ((hasDerivAt_const (c t + S) t).prodMk (hasDerivAt_id (c t + S)))).deriv
    rw [hdt, hdx, mul_comm _ (u t), ← h1]
    exact hcomp
  have hcont_int : ContinuousOn
      (fun t ↦ deriv (fun s ↦ g s (c t + S)) t + deriv (g t) (c t + S) * u t)
      (Set.uIcc (τ k.castSucc) (τ k.succ)) := by
    have hpair : ContinuousOn (fun t ↦ (t, c t + S)) (Set.uIcc (τ k.castSucc) (τ k.succ)) :=
      continuousOn_id.prodMk ((hc_cont.mono hsub_Icc).add continuousOn_const)
    exact ((contDiff_partial_fst hg1).continuous.comp_continuousOn hpair).add
      (((contDiff_partial_snd hg1).continuous.comp_continuousOn hpair).mul (hu.mono hsub_Icc))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_int.intervalIntegrable
  rw [itoLevyJumpRemainder_def]
  dsimp only [S] at hftc ⊢
  linarith

/-- **Föllmer pathwise stochastic differential equation for jump-free `geomJumpDiffusionExp`**:
along any trajectory `B : ℝ → ℝ` with `B 0 = 0` and unit quadratic variation
`HasPathwiseQuadVarAlong B StieltjesFunction.id 0 T l π` (`0 ≤ T`), the geometric diffusion
`Z t = geomJumpDiffusionExp z₀ r α t (B t) [] 0` satisfies
`∑_i α Z(π_{n,i}) (B(π_{n,i+1}) - B(π_{n,i})) → Z T - z₀ - ∫_0^T r Z(s) ds`. -/
public theorem tendsto_leftItoSum_geomJumpDiffusionExp_nil {B : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hB0 : B 0 = 0) {κ : Type*} {l : Filter κ} {N : κ → ℕ} {π : ∀ n, Fin (N n + 1) → ℝ}
    (hB : HasPathwiseQuadVarAlong B StieltjesFunction.id 0 T l π) (z₀ r α : ℝ) :
    Tendsto (fun n ↦ ∑ i : Fin (N n),
        α * geomJumpDiffusionExp z₀ r α (π n i.castSucc) (B (π n i.castSucc)) [] 0 *
          (B (π n i.succ) - B (π n i.castSucc))) l
      (𝓝 (geomJumpDiffusionExp z₀ r α T (B T) [] 0 - z₀ -
        ∫ s in (0 : ℝ)..T, r * geomJumpDiffusionExp z₀ r α s (B s) [] 0)) := by
  let F : ℝ → ℝ → ℝ := fun t x ↦ z₀ * Real.exp ((r - α ^ 2 / 2) * t + α * x)
  have hF_eq (t x : ℝ) : geomJumpDiffusionExp z₀ r α t x [] 0 = F t x := by
    simp [geomJumpDiffusionExp_def, F]
  have hF_c2 : ContDiff ℝ 2 (Function.uncurry F) :=
    contDiff_const.mul (Real.contDiff_exp.comp
      ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)))
  have hhd_x (t x : ℝ) : HasDerivAt (F t) (α * F t x) x := by
    have hlin : HasDerivAt (fun y ↦ (r - α ^ 2 / 2) * t + α * y) α x := by
      simpa using (hasDerivAt_id x).const_mul α |>.const_add ((r - α ^ 2 / 2) * t)
    have hc := ((Real.hasDerivAt_exp _).comp x hlin).const_mul z₀
    exact hc.congr_deriv (by dsimp only [F]; ring)
  have hdx (t x : ℝ) : deriv (F t) x = α * F t x := (hhd_x t x).deriv
  have hdxx (t x : ℝ) : deriv (deriv (F t)) x = α ^ 2 * F t x := by
    rw [funext (hdx t), ((hhd_x t x).const_mul α).deriv]; ring
  have hdt (t x : ℝ) : deriv (fun u ↦ F u x) t = (r - α ^ 2 / 2) * F t x := by
    have hlin : HasDerivAt (fun u ↦ (r - α ^ 2 / 2) * u + α * x) (r - α ^ 2 / 2) t := by
      simpa using (hasDerivAt_id t).const_mul (r - α ^ 2 / 2) |>.add_const (α * x)
    have hd : HasDerivAt (fun u ↦ z₀ * Real.exp ((r - α ^ 2 / 2) * u + α * x))
        (z₀ * (Real.exp ((r - α ^ 2 / 2) * t + α * x) * (r - α ^ 2 / 2))) t :=
      ((Real.hasDerivAt_exp _).comp t hlin).const_mul z₀
    rw [show (fun u ↦ F u x) = fun u ↦ z₀ * Real.exp ((r - α ^ 2 / 2) * u + α * x) from rfl,
      hd.deriv]
    dsimp only [F]; ring
  have hito := hB.tendsto_spacetime_ito hT hF_c2
  simp_rw [hdx, hdxx, hdt, ← Real.volume_eq_stieltjes_id,
    ← intervalIntegral.integral_of_le hT] at hito
  have hB_cont : ContinuousOn B (Set.Icc 0 T) := (hasPathwiseQuadVarAlong_iff.mp hB).1
  have hFB_cont : ContinuousOn (fun s ↦ F s (B s)) (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hT]
    exact hF_c2.continuous.comp_continuousOn (continuousOn_id.prodMk hB_cont)
  have hint1 : IntervalIntegrable (fun s ↦ (r - α ^ 2 / 2) * F s (B s)) volume 0 T :=
    (hFB_cont.const_mul _).intervalIntegrable
  have hint2 : IntervalIntegrable (fun s ↦ α ^ 2 * F s (B s)) volume 0 T :=
    (hFB_cont.const_mul _).intervalIntegrable
  have hcomb :
      F T (B T) - F 0 (B 0) - (∫ s in (0 : ℝ)..T, (r - α ^ 2 / 2) * F s (B s)) -
          1 / 2 * ∫ s in (0 : ℝ)..T, α ^ 2 * F s (B s) =
        F T (B T) - z₀ - ∫ s in (0 : ℝ)..T, r * F s (B s) := by
    have hF0 : F 0 (B 0) = z₀ := by simp [F, hB0]
    rw [hF0, ← intervalIntegral.integral_const_mul (1 / 2), sub_sub,
      ← intervalIntegral.integral_add hint1 (hint2.const_mul (1 / 2))]
    congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hcomb] at hito
  simpa only [hF_eq] using hito

/-- Logarithmic Itô drift-minus-half-variance identity at any `z > 0`:
`∂_z (ln z) (r z) + (1 / 2) ∂_{zz} (ln z) (α z)² = r - α² / 2`. -/
public theorem log_ito_drift_identity {z : ℝ} (hz : 0 < z) (r α : ℝ) :
    deriv Real.log z * (r * z) + (1 / 2) * deriv (deriv Real.log) z * (α * z) ^ 2 =
      r - α ^ 2 / 2 := by
  have hne : z ≠ 0 := hz.ne'
  have hd2 : deriv (deriv Real.log) z = -(z ^ 2)⁻¹ := by rw [Real.deriv_log', deriv_inv]
  rw [Real.deriv_log z, hd2]; field_simp [hne]; ring

/-- Logarithmic Itô–Lévy jump remainder for a multiplicative jump `z ↦ z + h * z` (`0 < z`,
`0 < 1 + h`): `ln(z + h z) - ln z - ∂_z (ln z) (h z) = ln(1 + h) - h`. -/
public theorem itoLevyJumpRemainder_log_mul (t : ℝ) {z h : ℝ} (hz : 0 < z) (hh : 0 < 1 + h) :
    itoLevyJumpRemainder (fun _ x ↦ Real.log x) t z (h * z) = Real.log (1 + h) - h := by
  have hz_ne : z ≠ 0 := hz.ne'
  rw [itoLevyJumpRemainder_def, Real.deriv_log z, show z + h * z = (1 + h) * z by ring,
    Real.log_mul hh.ne' hz_ne]
  field_simp [hz_ne]; ring

/-- **Logarithmic (`g = Real.log`) integrating-factor solution for piecewise-$C^1$ multiplicative
jump ODEs**: if positive branch trajectories `Z k : ℝ → ℝ` along `0 = τ 0 ≤ τ 1 ≤ ... ≤ τ m = T`
satisfy `d(Z k)/dt = u(t) Z_k(t)` on `[τ_k, τ_{k+1}]`, start at `Z_0(0) = z₀ > 0`, and jump
multiplicatively via `Z_{k+1}(τ_{k+1}) = (1 + h_k) Z_k(τ_{k+1})` (`0 < 1 + h_k`) with terminal
state `zT`, then when `∫_0^T u(t) dt = (r - α^2 / 2) T + α bVal - compInt`, `zT` equals
`geomJumpDiffusionExp z₀ r α T bVal (List.ofFn h) compInt`. -/
public theorem multiplicative_jump_ode_eq_geomJumpDiffusionExp {T z₀ zT r α bVal compInt : ℝ}
    {m : ℕ} {τ : Fin (m + 1) → ℝ} (Z : Fin m → ℝ → ℝ) {u : ℝ → ℝ} (h : Fin m → ℝ)
    (hz₀ : 0 < z₀) (hτ : Monotone τ) (hτ0 : τ 0 = 0) (hτT : τ (Fin.last m) = T)
    (hu : ContinuousOn u (Set.Icc 0 T)) (hh : ∀ k, 0 < 1 + h k)
    (hZ_pos : ∀ k, ∀ t ∈ Set.Icc (τ k.castSucc) (τ k.succ), 0 < Z k t)
    (hZ_ode : ∀ k, ∀ t ∈ Set.Icc (τ k.castSucc) (τ k.succ),
      HasDerivAt (Z k) (u t * Z k t) t)
    (hZ_init : (if hm : 0 < m then Z ⟨0, hm⟩ (τ 0) else z₀) = z₀)
    (hZ_step : ∀ (k : Fin m) (hk : k.1 + 1 < m),
      Z ⟨k.1 + 1, hk⟩ (τ k.succ) = (1 + h k) * Z k (τ k.succ))
    (hZ_term : (if hm : 0 < m then (1 + h ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) *
      Z ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ (τ (Fin.last m)) else z₀) = zT)
    (hu_int : ∫ t in (0 : ℝ)..T, u t = (r - α ^ 2 / 2) * T + α * bVal - compInt) :
    zT = geomJumpDiffusionExp z₀ r α T bVal (List.ofFn h) compInt := by
  have hu_sub (k : Fin m) : IntervalIntegrable u volume (τ k.castSucc) (τ k.succ) := by
    have hsub : Set.uIcc (τ k.castSucc) (τ k.succ) ⊆ Set.Icc 0 T := by
      rw [Set.uIcc_of_le (hτ (Fin.castSucc_le_succ k))]
      exact fun t ht ↦ ⟨hτ0 ▸ (hτ (Fin.zero_le k.castSucc)).trans ht.1,
        ht.2.trans (hτT ▸ hτ (Fin.le_last k.succ))⟩
    exact (hu.mono hsub).intervalIntegrable
  have hlog_sub (k : Fin m) :
      Real.log (Z k (τ k.succ)) - Real.log (Z k (τ k.castSucc)) =
        ∫ t in (τ k.castSucc)..(τ k.succ), u t := by
    have hle := hτ (Fin.castSucc_le_succ k)
    have hderiv : ∀ t ∈ Set.uIcc (τ k.castSucc) (τ k.succ),
        HasDerivAt (fun s ↦ Real.log (Z k s)) (u t) t := fun t ht ↦ by
      rw [Set.uIcc_of_le hle] at ht
      have hpos := hZ_pos k t ht
      simpa only [mul_div_cancel_right₀ _ hpos.ne'] using (hZ_ode k t ht).log hpos.ne'
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hu_sub k)).symm
  cases m with
  | zero =>
    simp only [lt_self_iff_false, ↓reduceDIte] at hZ_term
    have hT0 : T = 0 := hτT.symm.trans hτ0
    have hint0 : (0 : ℝ) = (r - α ^ 2 / 2) * T + α * bVal - compInt := by simpa [hT0] using hu_int
    rw [← hZ_term, geomJumpDiffusionExp_def, List.ofFn_zero, List.map_nil, List.prod_nil,
      mul_one, ← hint0, Real.exp_zero, mul_one]
  | succ m =>
    have hm : 0 < m + 1 := Nat.succ_pos m
    simp only [hm, ↓reduceDIte, Nat.add_sub_cancel] at hZ_init hZ_term
    let boundary (j : Fin (m + 2)) : ℝ :=
      if hj : j.1 < m + 1 then Real.log (Z ⟨j.1, hj⟩ (τ j)) else Real.log zT
    have hb0 : boundary 0 = Real.log z₀ := by
      simp only [boundary, Fin.val_zero, hm, ↓reduceDIte, hZ_init]
    have hblast : boundary (Fin.last (m + 1)) = Real.log zT := by
      simp only [boundary, Fin.val_last, lt_irrefl, ↓reduceDIte]
    have hb_step (k : Fin (m + 1)) :
        boundary k.succ - boundary k.castSucc =
          (∫ t in (τ k.castSucc)..(τ k.succ), u t) + Real.log (1 + h k) := by
      have hbc : boundary k.castSucc = Real.log (Z k (τ k.castSucc)) := by
        simp only [boundary, Fin.val_castSucc, k.isLt, ↓reduceDIte, Fin.eta]
      rw [hbc, ← hlog_sub k]
      by_cases hk1 : k.1 + 1 < m + 1
      · have hbs : boundary k.succ = Real.log (Z ⟨k.1 + 1, hk1⟩ (τ k.succ)) := by
          simp only [boundary, Fin.val_succ, hk1, ↓reduceDIte]
        rw [hbs, hZ_step k hk1,
          Real.log_mul (hh k).ne' (hZ_pos k (τ k.succ)
            ⟨hτ (Fin.castSucc_le_succ k), le_rfl⟩).ne']; ring
      · have hk_lt := k.isLt
        have hkeq : k = ⟨m, Nat.lt_succ_self m⟩ := by ext; dsimp; omega
        have hbs : boundary k.succ = Real.log zT := by
          simp only [boundary, Fin.val_succ, hk1, ↓reduceDIte]
        have hlast_τ : τ (Fin.last (m + 1)) = τ k.succ := by congr 1; ext; simp [hkeq]
        rw [hbs, ← hZ_term, hlast_τ, hkeq,
          Real.log_mul (hh ⟨m, Nat.lt_succ_self m⟩).ne'
            (hZ_pos ⟨m, Nat.lt_succ_self m⟩ _ ⟨hτ (Fin.castSucc_le_succ _), le_rfl⟩).ne']; ring
    have htel := Fin.sum_univ_succ_sub_castSucc boundary
    rw [hblast, hb0] at htel
    simp_rw [hb_step] at htel
    rw [Finset.sum_add_distrib, (sum_intervalIntegral_fin τ hu_sub).2, hτ0, hτT, hu_int] at htel
    have hsum_list : (∑ k : Fin (m + 1), Real.log (1 + h k)) =
        ((List.ofFn h).map fun x ↦ Real.log (1 + x)).sum := by
      rw [← List.ofFn_comp', List.sum_ofFn]
    rw [hsum_list] at htel
    have hzT_pos : 0 < zT := by
      rw [← hZ_term]
      have hle_last : τ (Fin.castSucc ⟨m, Nat.lt_succ_self m⟩) ≤ τ (Fin.last (m + 1)) :=
        hτ (Fin.le_last _)
      exact mul_pos (hh _) (hZ_pos ⟨m, Nat.lt_succ_self m⟩ _ ⟨hle_last, le_rfl⟩)
    have hh_list : ∀ x ∈ List.ofFn h, 0 < 1 + x := by
      intro x hx
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
      exact hh k
    have hexp := congrArg Real.exp htel.symm
    rw [Real.exp_sub, Real.exp_log hzT_pos, Real.exp_log hz₀, div_eq_iff hz₀.ne'] at hexp
    rw [hexp, mul_comm _ z₀, geomJumpDiffusionExp_eq_exp_add_log _ _ _ _ _ hh_list]
    congr 2; ring

end PathwiseItoLevyChainRule

/-! ### Continuous-time log-Poisson processes on general probability spaces -/

section LogPoissonProcess

/-- The continuous-time log-Poisson process
$q_t(\omega) = S_{b, \gamma t, \beta}(N_t(\omega)) = b^{\gamma t} \beta^{N_t(\omega)}$ driven by a
counting process `N : ℝ≥0 → Ω → ℕ`. -/
public def logPoissonProcess {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (b γ β : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  logPoissonSample b (γ * (t : ℝ)) β (N t ω)

/-- Function-level defining equation for `PaperLib.ProbabilityTheory.logPoissonProcess`. -/
public theorem logPoissonProcess_def {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (b γ β : ℝ) (t : ℝ≥0) :
    logPoissonProcess N b γ β t =
      fun ω ↦ b ^ (γ * (t : ℝ)) * β ^ N t ω := by
  ext ω; exact logPoissonSample_apply b (γ * (t : ℝ)) β (N t ω)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.logPoissonProcess`. -/
@[simp, grind =]
public theorem logPoissonProcess_apply {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (b γ β : ℝ) (t : ℝ≥0)
    (ω : Ω) :
    logPoissonProcess N b γ β t ω = b ^ (γ * (t : ℝ)) * β ^ N t ω :=
  logPoissonSample_apply b (γ * (t : ℝ)) β (N t ω)

/-- At initial time `t = 0`, if `∀ ω, N 0 ω = 0`, then `logPoissonProcess N b γ β 0` is `1`. -/
@[simp]
public theorem logPoissonProcess_zero_time {Ω : Type*} {N : ℝ≥0 → Ω → ℕ} (hN0 : ∀ ω, N 0 ω = 0)
    (b γ β : ℝ) :
    logPoissonProcess N b γ β 0 = fun _ ↦ 1 := by
  ext ω; simp [hN0 ω]

/-- Pointwise evaluation of `logPoissonProcess` at `t = 0` when `N 0 ω = 0`. -/
public theorem logPoissonProcess_zero_time_apply {Ω : Type*} {N : ℝ≥0 → Ω → ℕ} {ω : Ω}
    (hN0 : N 0 ω = 0) (b γ β : ℝ) :
    logPoissonProcess N b γ β 0 ω = 1 := by
  simp [hN0]

/-- Strict positivity of `logPoissonProcess` when `0 < b` and `0 < β`. -/
public theorem logPoissonProcess_pos {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) {b β : ℝ} (hb : 0 < b)
    (hβ : 0 < β) (γ : ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < logPoissonProcess N b γ β t ω := by
  rw [logPoissonProcess_apply]
  exact mul_pos (Real.rpow_pos_of_pos hb _) (pow_pos hβ _)

/-- Nonnegativity of `logPoissonProcess` when `0 ≤ b` and `0 ≤ β`. -/
public theorem logPoissonProcess_nonneg {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) {b β : ℝ} (hb : 0 ≤ b)
    (hβ : 0 ≤ β) (γ : ℝ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ logPoissonProcess N b γ β t ω := by
  rw [logPoissonProcess_apply]
  exact mul_nonneg (Real.rpow_nonneg hb _) (pow_nonneg hβ _)

/-- Exact pathwise identification of `logPoissonProcess` as a pure-jump Doléans–Dade exponential
`geomJumpDiffusionExp` with `N_t(\omega)` constant jumps of size `β - 1` (`0 < b`, arbitrary
`β : ℝ`). -/
public theorem logPoissonProcess_eq_geomJumpDiffusionExp {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) {b : ℝ}
    (hb : 0 < b) (γ β : ℝ) (t : ℝ≥0) (ω : Ω) :
    logPoissonProcess N b γ β t ω =
      geomJumpDiffusionExp 1 0 0 (t : ℝ) 0
        (List.replicate (N t ω) (β - 1)) (-(γ * (t : ℝ) * Real.log b)) := by
  rw [geomJumpDiffusionExp_def, List.map_replicate, show 1 + (β - 1) = β by ring,
    List.prod_replicate,
    show (0 - (0 : ℝ) ^ 2 / 2) * (t : ℝ) + 0 * 0 - -(γ * (t : ℝ) * Real.log b) =
      γ * (t : ℝ) * Real.log b by ring,
    one_mul, mul_comm (γ * (t : ℝ)) (Real.log b), ← Real.rpow_def_of_pos hb,
    logPoissonProcess_apply]

/-- At every parameter tuple and time `t`, `logPoissonProcess N b γ β t` is measurable whenever
`N t` is measurable. -/
@[fun_prop]
public theorem measurable_logPoissonProcess {Ω : Type*} [MeasurableSpace Ω] {N : ℝ≥0 → Ω → ℕ}
    (hNt : ∀ t, Measurable (N t)) (b γ β : ℝ) (t : ℝ≥0) :
    Measurable (logPoissonProcess N b γ β t) :=
  (measurable_logPoissonSample b (γ * (t : ℝ)) β).comp (hNt t)

/-- Every sample path `t ↦ logPoissonProcess N b γ β t ω` is càdlàg on `ℝ≥0` when `0 < b` and
`t ↦ N t ω` is càdlàg. -/
public theorem isCadlag_logPoissonProcess {Ω : Type*} {N : ℝ≥0 → Ω → ℕ} {ω : Ω}
    (hcad : IsCadlag (fun t : ℝ≥0 ↦ N t ω)) {b : ℝ} (hb : 0 < b) (γ β : ℝ) :
    IsCadlag (fun t : ℝ≥0 ↦ logPoissonProcess N b γ β t ω) := by
  have hcont_drift : Continuous (fun t : ℝ≥0 ↦ b ^ (γ * (t : ℝ))) :=
    continuous_const.rpow (continuous_const.mul NNReal.continuous_coe) fun _ ↦ Or.inl hb.ne'
  have hcad_jump : IsCadlag (fun t : ℝ≥0 ↦ β ^ N t ω) :=
    hcad.continuous_comp (continuous_of_discreteTopology (f := fun k : ℕ ↦ β ^ k))
  have heq : (fun t : ℝ≥0 ↦ logPoissonProcess N b γ β t ω) =
      (fun t : ℝ≥0 ↦ b ^ (γ * (t : ℝ))) * fun t : ℝ≥0 ↦ β ^ N t ω := by
    ext t; exact logPoissonProcess_apply N b γ β t ω
  rw [heq]
  exact hcont_drift.isCadlag.mul hcad_jump

/-- Explicit left limit `lim_{s → t⁻} M_s(ω) = b^(γ t) β^(N_{t-}(ω))` when `0 < b` and
`s ↦ N s ω` is càdlàg (including the vacuous `𝓝[<] 0 = ⊥` case at `t = 0`). -/
public theorem tendsto_logPoissonProcess_nhdsLT {Ω : Type*} {N : ℝ≥0 → Ω → ℕ} {ω : Ω}
    (hcad : IsCadlag (fun t : ℝ≥0 ↦ N t ω)) {b : ℝ} (hb : 0 < b) (γ β : ℝ) (t : ℝ≥0) :
    Tendsto (fun s : ℝ≥0 ↦ logPoissonProcess N b γ β s ω) (𝓝[<] t)
      (𝓝 (b ^ (γ * (t : ℝ)) * β ^ Function.leftLim (fun s : ℝ≥0 ↦ N s ω) t)) := by
  by_cases hne : (𝓝[<] t).NeBot
  · have hcont_drift : ContinuousAt (fun s : ℝ≥0 ↦ b ^ (γ * (s : ℝ))) t :=
      (continuous_const.rpow (continuous_const.mul NNReal.continuous_coe)
        fun _ ↦ Or.inl hb.ne').continuousAt
    obtain ⟨l, hl⟩ := hcad.2 t
    have hlim_eq : Function.leftLim (fun s : ℝ≥0 ↦ N s ω) t = l :=
      leftLim_eq_of_tendsto hl
    rw [hlim_eq]
    have hpow : Tendsto (fun s : ℝ≥0 ↦ β ^ N s ω) (𝓝[<] t) (𝓝 (β ^ l)) :=
      ((continuous_of_discreteTopology (f := fun k : ℕ ↦ β ^ k)).tendsto l).comp hl
    simpa only [logPoissonProcess_apply] using
      (hcont_drift.tendsto.mono_left nhdsWithin_le_nhds).mul hpow
  · rw [not_neBot.mp hne]
    exact tendsto_bot

/-- Marginal law of `logPoissonProcess N b γ β t` under `P` as `logPoissonLaw b (γ * t) β (r * t)`
for any rate-`r` Poisson counting process `N`. -/
public theorem hasLaw_logPoissonProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonCountingProcess N r P) (b γ β : ℝ) (t : ℝ≥0) :
    HasLaw (logPoissonProcess N b γ β t) (logPoissonLaw b (γ * (t : ℝ)) β (r * t)) P :=
  (hasLaw_logPoissonSample b (γ * (t : ℝ)) β (r * t)).comp (hN.hasLaw_eval t)

/-- Multiplicative increment of `logPoissonProcess` over `[s, t]` (`s ≤ t`):
$q_{s, t}(\omega) = S_{b,\gamma(t - s),\beta}(N_t(\omega) - N_s(\omega))
= b^{\gamma (t - s)} \beta^{N_t(\omega) - N_s(\omega)}$. -/
public def logPoissonIncrement {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (b γ β : ℝ) (s t : ℝ≥0)
    (ω : Ω) : ℝ :=
  logPoissonSample b (γ * ((t : ℝ) - (s : ℝ))) β (N t ω - N s ω)

/-- Function-level defining equation for `PaperLib.ProbabilityTheory.logPoissonIncrement`. -/
public theorem logPoissonIncrement_def {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (b γ β : ℝ) (s t : ℝ≥0) :
    logPoissonIncrement N b γ β s t = fun ω ↦
      b ^ (γ * ((t : ℝ) - (s : ℝ))) * β ^ (N t ω - N s ω) := by
  ext ω; exact logPoissonSample_apply b (γ * ((t : ℝ) - (s : ℝ))) β (N t ω - N s ω)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.logPoissonIncrement`. -/
@[simp, grind =]
public theorem logPoissonIncrement_apply {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (b γ β : ℝ) (s t : ℝ≥0)
    (ω : Ω) :
    logPoissonIncrement N b γ β s t ω =
      b ^ (γ * ((t : ℝ) - (s : ℝ))) * β ^ (N t ω - N s ω) :=
  logPoissonSample_apply b (γ * ((t : ℝ) - (s : ℝ))) β (N t ω - N s ω)

/-- Over a zero-length interval `[t, t]`, `logPoissonIncrement` is identically `1`. -/
@[simp]
public theorem logPoissonIncrement_self {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (b γ β : ℝ) (t : ℝ≥0) :
    logPoissonIncrement N b γ β t t = fun _ ↦ 1 := by ext ω; simp

/-- Measurability of `logPoissonIncrement N b γ β s t`. -/
@[fun_prop]
public theorem measurable_logPoissonIncrement {Ω : Type*} [MeasurableSpace Ω] {N : ℝ≥0 → Ω → ℕ}
    (hNt : ∀ u, Measurable (N u)) (b γ β : ℝ) (s t : ℝ≥0) :
    Measurable (logPoissonIncrement N b γ β s t) :=
  (measurable_logPoissonSample b (γ * ((t : ℝ) - (s : ℝ))) β).comp
    ((hNt t).sub (hNt s))

/-- Multiplicative cocycle factorization `q_s(ω) * q_{s, t}(ω) = q_t(ω)` for `0 < b`, `s ≤ t`,
and monotone `u ↦ N u ω`. -/
public theorem logPoissonProcess_mul_logPoissonIncrement {Ω : Type*} {N : ℝ≥0 → Ω → ℕ} {ω : Ω}
    (hmono : Monotone (fun u ↦ N u ω)) {b : ℝ} (hb : 0 < b) (γ β : ℝ) {s t : ℝ≥0}
    (hst : s ≤ t) :
    logPoissonProcess N b γ β s ω * logPoissonIncrement N b γ β s t ω =
      logPoissonProcess N b γ β t ω := by
  rw [logPoissonProcess_apply, logPoissonIncrement_apply, logPoissonProcess_apply,
    mul_mul_mul_comm, ← Real.rpow_add hb, ← pow_add, Nat.add_sub_of_le (hmono hst)]
  congr 2; ring

/-- Along any monotone partition `0 ≤ t_0 ≤ t_1 ≤ ... ≤ t_m`, the multiplicative increments
`logPoissonIncrement N b γ β (t k.castSucc) (t k.succ)` are mutually independent under `P`. -/
public theorem iIndepFun_logPoissonIncrement {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonCountingProcess N r P) (b γ β : ℝ)
    {m : ℕ} {t : Fin (m + 1) → ℝ≥0} (ht : Monotone t) :
    iIndepFun (fun k : Fin m ↦ logPoissonIncrement N b γ β (t k.castSucc) (t k.succ)) P :=
  (hN.iIndepFun_increments ht).comp
    (fun k ↦ logPoissonSample b (γ * ((t k.succ : ℝ) - (t k.castSucc : ℝ))) β)
    (fun _ ↦ measurable_logPoissonSample _ _ _)

/-- For `s ≤ t`, `logPoissonIncrement N b γ β s t` is independent of the entire past history
`(logPoissonProcess N b γ β u)_{u ≤ s}` under `P`. -/
public theorem indepFun_logPoissonIncrement_history {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonCountingProcess N r P) (b γ β : ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    IndepFun (logPoissonIncrement N b γ β s t)
      (fun ω (u : Set.Iic s) ↦ logPoissonProcess N b γ β u.1 ω) P := by
  have hφ : Measurable (logPoissonSample b (γ * ((t : ℝ) - (s : ℝ))) β) :=
    measurable_logPoissonSample _ _ _
  have hψ : Measurable (fun f : Set.Iic s → ℕ ↦
      fun u : Set.Iic s ↦ logPoissonSample b (γ * (u.1 : ℝ)) β (f u)) :=
    measurable_pi_iff.mpr fun u ↦
      (measurable_logPoissonSample _ _ _).comp (measurable_pi_apply u)
  exact (hN.indepFun_sub_history hst).comp hφ hψ

/-- For `s ≤ t`, `logPoissonProcess N b γ β s` and `logPoissonIncrement N b γ β s t` are
independent under `P`. -/
public theorem indepFun_logPoissonProcess_logPoissonIncrement {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonCountingProcess N r P)
    (b γ β : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    IndepFun (logPoissonProcess N b γ β s) (logPoissonIncrement N b γ β s t) P :=
  (hN.indepFun_sub hst).symm.comp
    (measurable_logPoissonSample b (γ * (s : ℝ)) β)
    (measurable_logPoissonSample b (γ * ((t : ℝ) - (s : ℝ))) β)

/-- Stationary multiplicative increment law: for `s ≤ t`, `logPoissonIncrement N b γ β s t` has
law `logPoissonLaw b (γ * (t - s)) β (r * (t - s))` and coincides in distribution with
`logPoissonProcess N b γ β (t - s)`. -/
public theorem hasLaw_logPoissonIncrement {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonCountingProcess N r P) (b γ β : ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (logPoissonIncrement N b γ β s t)
        (logPoissonLaw b (γ * ((t : ℝ) - (s : ℝ))) β (r * (t - s))) P ∧
      HasLaw (logPoissonIncrement N b γ β s t)
        (P.map (logPoissonProcess N b γ β (t - s))) P := by
  have hinc : HasLaw (logPoissonIncrement N b γ β s t)
      (logPoissonLaw b (γ * ((t : ℝ) - (s : ℝ))) β (r * (t - s))) P :=
    (hasLaw_logPoissonSample b (γ * ((t : ℝ) - (s : ℝ))) β (r * (t - s))).comp
      (hN.hasLaw_sub hst)
  have hshift : HasLaw (logPoissonProcess N b γ β (t - s))
      (logPoissonLaw b (γ * ((t : ℝ) - (s : ℝ))) β (r * (t - s))) P := by
    have hlaw := hasLaw_logPoissonProcess hN b γ β (t - s)
    rwa [NNReal.coe_sub hst] at hlaw
  refine ⟨hinc, ?_⟩
  rwa [← hshift.map_eq] at hinc

/-- Every natural moment `(logPoissonProcess N b γ β t) ^ n` is `P`-integrable. -/
public theorem integrable_pow_logPoissonProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonCountingProcess N r P) (b γ β : ℝ)
    (t : ℝ≥0) (n : ℕ) :
    Integrable (fun ω ↦ (logPoissonProcess N b γ β t ω) ^ n) P := by
  let g : ℕ → ℝ := fun j ↦ (logPoissonSample b (γ * (t : ℝ)) β j) ^ n
  have hg : Integrable g (poissonMeasure (r * t)) :=
    integrable_pow_logPoissonSample b (γ * (t : ℝ)) β (r * t) n
  have hmap := (hN.hasLaw_eval t).map_eq
  have hg_ae : AEStronglyMeasurable g (P.map (N t)) := hmap.symm ▸ hg.aestronglyMeasurable
  exact (integrable_map_measure hg_ae (hN.measurable_eval t).aemeasurable).mp (hmap.symm ▸ hg)

/-- `logPoissonProcess N b γ β t` is `P`-integrable. -/
public theorem integrable_logPoissonProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonCountingProcess N r P) (b γ β : ℝ)
    (t : ℝ≥0) :
    Integrable (logPoissonProcess N b γ β t) P := by
  simpa only [pow_one] using integrable_pow_logPoissonProcess hN b γ β t 1

/-- **Uncalibrated `n`-th moment of `logPoissonProcess`**: for `0 < b`, `t : ℝ≥0`, and `n : ℕ`,
`∫ ω, (logPoissonProcess N b γ β t ω) ^ n ∂P = b ^ (n * γ * t) * exp ((β ^ n - 1) * r * t)`. -/
public theorem integral_pow_logPoissonProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonCountingProcess N r P) {b : ℝ} (hb : 0 < b)
    (γ β : ℝ) (t : ℝ≥0) (n : ℕ) :
    ∫ ω, (logPoissonProcess N b γ β t ω) ^ n ∂P =
      b ^ ((n : ℝ) * γ * (t : ℝ)) * Real.exp ((β ^ n - 1) * (r : ℝ) * (t : ℝ)) := by
  let g : ℕ → ℝ := fun j ↦ (logPoissonSample b (γ * (t : ℝ)) β j) ^ n
  have hg_meas : AEStronglyMeasurable g (P.map (N t)) :=
    (measurable_of_countable g).aestronglyMeasurable
  have hmap := (integral_map (hN.measurable_eval t).aemeasurable hg_meas).symm
  change (∫ ω, (logPoissonProcess N b γ β t ω) ^ n ∂P) = _
  rw [show (fun ω ↦ (logPoissonProcess N b γ β t ω) ^ n) = fun ω ↦ g (N t ω) from rfl,
    hmap, (hN.hasLaw_eval t).map_eq, integral_pow_logPoissonSample hb (γ * (t : ℝ)) β (r * t) n,
    NNReal.coe_mul]
  congr 2 <;> ring

/-- **Uncalibrated expectation of `logPoissonProcess`**: for `0 < b` and `t : ℝ≥0`,
`∫ ω, logPoissonProcess N b γ β t ω ∂P = b ^ (γ * t) * exp ((β - 1) * r * t)`. -/
public theorem integral_logPoissonProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonCountingProcess N r P) {b : ℝ} (hb : 0 < b)
    (γ β : ℝ) (t : ℝ≥0) :
    ∫ ω, logPoissonProcess N b γ β t ω ∂P =
      b ^ (γ * (t : ℝ)) * Real.exp ((β - 1) * (r : ℝ) * (t : ℝ)) := by
  simpa only [pow_one, Nat.cast_one, one_mul] using
    integral_pow_logPoissonProcess hN hb γ β t 1

/-- **Rate-calibrated She–Leveque `n`-th moment of `logPoissonProcess`**: when `0 < b`, `β ≠ 1`,
and `(r : ℝ) = logPoissonCalibratedRate b γ β`, for every `t : ℝ≥0` and `n : ℕ`,
`∫ ω, (logPoissonProcess N b γ β t ω) ^ n ∂P =
b ^ (γ * t * (n - (β ^ n - 1) / (β - 1)))`. -/
public theorem integral_pow_logPoissonProcess_of_calibrated {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonCountingProcess N r P)
    {b γ β : ℝ} (hb : 0 < b) (hβ : β ≠ 1) (hr : (r : ℝ) = logPoissonCalibratedRate b γ β)
    (t : ℝ≥0) (n : ℕ) :
    ∫ ω, (logPoissonProcess N b γ β t ω) ^ n ∂P =
      b ^ (γ * (t : ℝ) * ((n : ℝ) - (β ^ n - 1) / (β - 1))) := by
  have hsub : β - 1 ≠ 0 := sub_ne_zero.mpr hβ
  have hrmul : (β - 1) * (r : ℝ) = -(γ * Real.log b) := by
    rw [hr, logPoissonCalibratedRate_def, mul_div_cancel₀ _ hsub]
  rw [integral_pow_logPoissonProcess hN hb γ β t n, Real.rpow_def_of_pos hb,
    Real.rpow_def_of_pos hb, ← Real.exp_add]
  congr 1
  have hsplit : (β ^ n - 1) * (r : ℝ) =
      ((β ^ n - 1) / (β - 1)) * ((β - 1) * (r : ℝ)) := by field_simp [hsub]
  rw [hsplit, hrmul]; ring

/-- **Rate-calibrated unit expectation of `logPoissonProcess`**: when `0 < b`, `β ≠ 1`, and
`(r : ℝ) = logPoissonCalibratedRate b γ β`, `∫ ω, logPoissonProcess N b γ β t ω ∂P = 1`
for every `t : ℝ≥0`. -/
public theorem integral_logPoissonProcess_of_calibrated {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonCountingProcess N r P)
    {b γ β : ℝ} (hb : 0 < b) (hβ : β ≠ 1) (hr : (r : ℝ) = logPoissonCalibratedRate b γ β)
    (t : ℝ≥0) :
    ∫ ω, logPoissonProcess N b γ β t ω ∂P = 1 := by
  have h1 := integral_pow_logPoissonProcess_of_calibrated hN hb hβ hr t 1
  simpa only [pow_one, Nat.cast_one, div_self (sub_ne_zero.mpr hβ), sub_self, mul_zero,
    Real.rpow_zero] using h1

/-- **Rate-calibrated unit expectation of `logPoissonIncrement`**: when `0 < b`, `β ≠ 1`,
`(r : ℝ) = logPoissonCalibratedRate b γ β`, and `s ≤ t`,
`∫ ω, logPoissonIncrement N b γ β s t ω ∂P = 1`. -/
public theorem integral_logPoissonIncrement_of_calibrated {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonCountingProcess N r P)
    {b γ β : ℝ} (hb : 0 < b) (hβ : β ≠ 1) (hr : (r : ℝ) = logPoissonCalibratedRate b γ β)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, logPoissonIncrement N b γ β s t ω ∂P = 1 := by
  have hlaw := (hasLaw_logPoissonIncrement hN b γ β hst).2
  have h1 : (∫ ω, logPoissonIncrement N b γ β s t ω ∂P) =
      ∫ y, id y ∂(P.map (logPoissonProcess N b γ β (t - s))) :=
    hlaw.integral_eq
  rw [h1, integral_map (measurable_logPoissonProcess hN.measurable_eval b γ β (t - s)).aemeasurable
    aestronglyMeasurable_id]
  exact integral_logPoissonProcess_of_calibrated hN hb hβ hr (t - s)

end LogPoissonProcess

end PaperLib.ProbabilityTheory
