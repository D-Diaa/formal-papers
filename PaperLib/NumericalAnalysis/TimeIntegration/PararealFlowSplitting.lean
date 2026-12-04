/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.Parareal
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Dynamics.Flow.Variational

/-!
# Nonlinear Parareal Convergence, Variational Flow Perturbation, and Substep Lipschitz Bounds

This module develops the quantitative convergence and perturbation theory for nonlinear parareal
predictor–corrector iterations, continuous-time Lipschitz ordinary differential equation flows, and
substep $C^1$ time-stepping propagators:

1. **Falling-product polynomials and Gander–Hairer binomial error envelopes (`pararealFallingProd`,
   `pararealErrorBound`)**: falling-product evaluation over `Finset.Icc 1 k`, vanishing for $n < k$,
   factorial-binomial identity $\pi_{n, k} / k! = \binom{n}{k}$, power bound $\pi_{n, k} \le n^k$,
   binomial-form identity, and the Pascal step inequality governing superlinear contraction.
2. **Initial-error maximum and Gander–Hairer nonlinear parareal convergence (`pararealInitMaxError`,
   `norm_pararealIter_sub_seqTraj_le_errorBound`)**: slicewise initial maximum error over
   `{1, ..., N}`, one-step predictor–corrector error recurrence on seminormed commutative additive
   groups, Gander–Hairer superlinear error bound and its $n^k / k!$ corollary, coarse-rollout error
   accumulation, consecutive-iterate and coarse stopping-residual bounds, and a scalar sharpness
   counterexample separating pointwise smallness $\|F - G\|_\infty \le \varepsilon$ from Lipschitz
   smallness of $F - G$.
3. **Space–time propagator splitting, variational ODE flow perturbation, and substep $C^1$ Lipschitz
   accumulation (`norm_sub_sub_le_of_intermediate`, `norm_flowOfLipschitz_sub_lipschitz`,
   `norm_iterate_sub_lipschitz_of_fderiv`)**: Lipschitz splitting across intermediate propagators,
   Grönwall state and variational Fréchet-derivative perturbation bounds for
   `TauCeti.flowOfLipschitz` on Banach spaces, and discrete Alekseev–Gröbner accumulation of $C^1$
   substep truncation errors into slice-level defect Lipschitz constants
   $\mathcal{O}(\Delta T \, \Delta t_g^p)$.

## Main definitions

- `NumericalAnalysis.pararealFallingProd`, `NumericalAnalysis.pararealErrorBound`: falling-product
  polynomial $\prod_{j=1}^k (n+1-j)$ and Gander–Hairer error envelope
  $(\max(1,\beta))^{n-k} (\alpha^k / k!) \pi_{n,k} \delta$.
- `NumericalAnalysis.pararealInitMaxError`: slicewise initial maximum error over $\{1, \dots, N\}$.

## Main results

- `NumericalAnalysis.pararealFallingProd_eq_descFactorial`,
  `NumericalAnalysis.pararealFallingProd_div_factorial_eq_choose`,
  `NumericalAnalysis.pararealFallingProd_le_pow`, `NumericalAnalysis.pararealErrorBound_eq_choose`,
  `NumericalAnalysis.pararealErrorBound_pascal_le`: descending-factorial and binomial
  characterizations, monomial upper bound, and Pascal step inequality for `pararealErrorBound`.
- `NumericalAnalysis.norm_pararealStep_sub_seqTraj_succ_le`,
  `NumericalAnalysis.norm_pararealIter_sub_seqTraj_le_errorBound`,
  `NumericalAnalysis.norm_pararealIter_sub_seqTraj_le_pow`,
  `NumericalAnalysis.pararealInitMaxError_seqTraj_le`,
  `NumericalAnalysis.norm_pararealIter_succ_sub_le`,
  `NumericalAnalysis.norm_coarse_pararealIter_succ_sub_le`,
  `NumericalAnalysis.exists_pointwise_small_not_pararealErrorBound`: Gander–Hairer nonlinear
  parareal convergence, coarse-rollout initialization bound, stopping-residual bound, and
  Lipschitz-defect sharpness.
- `NumericalAnalysis.norm_sub_sub_le_of_intermediate`,
  `NumericalAnalysis.norm_flowOfLipschitz_sub_le_gronwall`,
  `NumericalAnalysis.norm_fderiv_flowOfLipschitz_sub_le`,
  `NumericalAnalysis.norm_flowOfLipschitz_sub_lipschitz`,
  `NumericalAnalysis.norm_fderiv_flowOfLipschitz_lipschitz`: intermediate propagator splitting and
  variational ODE flow perturbation bounds for `TauCeti.flowOfLipschitz`.
- `NumericalAnalysis.norm_iterate_sub_le`, `NumericalAnalysis.norm_fderiv_iterate_sub_le`,
  `NumericalAnalysis.norm_iterate_sub_lipschitz_of_fderiv`: substep $C^1$ integrator trajectory,
  derivative, and slice-defect Lipschitz accumulation bounds.

## References

- J.-L. Lions, Y. Maday, and G. Turinici, *Résolution d'EDP par un schéma en temps « pararéel »*,
  C. R. Acad. Sci. Paris Sér. I Math. **332** (2001), no. 7, 661–668,
  doi:10.1016/S0764-4442(00)01793-6.
- M. J. Gander and E. Hairer, *Nonlinear convergence analysis for the parareal algorithm*, in
  *Domain Decomposition Methods in Science and Engineering XVII* (U. Langer et al., eds.), Lect.
  Notes Comput. Sci. Eng. **60**, Springer, Berlin, 2008, pp. 45–56,
  doi:10.1007/978-3-540-75199-1_4.
- E. Hairer, S. P. Nørsett, and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, 2nd ed., Springer Series in Computational Mathematics **8**, Springer-Verlag, Berlin,
  1993, Chapter I, ISBN 978-3-540-56670-0, doi:10.1007/978-3-540-78862-1.

## Tags

parareal, nonlinear convergence, Gander-Hairer bound, variational ODE flow, Gronwall inequality,
substep integrator, Lipschitz perturbation
-/

public section

open Set
open scoped NNReal

namespace NumericalAnalysis

section FallingProdAndErrorBound

/-- Falling-product polynomial $\pi_{n, k} = \prod_{j=1}^k (n + 1 - j)$ governing the combinatorial
accumulation of $k$ parareal defect corrections across $n$ time slices. -/
@[expose] def pararealFallingProd (n k : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 k, ((n : ℝ) + 1 - (j : ℝ))

/-- Definitional unfolding of `pararealFallingProd`. -/
lemma pararealFallingProd_def (n k : ℕ) :
    pararealFallingProd n k = ∏ j ∈ Finset.Icc 1 k, ((n : ℝ) + 1 - (j : ℝ)) := rfl

/-- Base value $\pi_{n, 0} = 1$ of `pararealFallingProd`. -/
@[simp, grind =]
lemma pararealFallingProd_zero (n : ℕ) : pararealFallingProd n 0 = 1 := by
  simp [pararealFallingProd_def]

/-- Multiplicative step recurrence $\pi_{n, k + 1} = \pi_{n, k} (n - k)$ for
`pararealFallingProd`. -/
lemma pararealFallingProd_succ (n k : ℕ) :
    pararealFallingProd n (k + 1) = pararealFallingProd n k * ((n : ℝ) - (k : ℝ)) := by
  rw [pararealFallingProd_def, pararealFallingProd_def,
    Finset.prod_Icc_succ_top (Nat.le_add_left 1 k)]
  push_cast
  ring

private lemma pararealFallingProd_succ_succ (n k : ℕ) :
    pararealFallingProd (n + 1) (k + 1) = ((n : ℝ) + 1) * pararealFallingProd n k := by
  induction k with
  | zero =>
    simp only [pararealFallingProd_succ, pararealFallingProd_zero]
    push_cast; ring
  | succ k ih =>
    rw [pararealFallingProd_succ (n + 1) (k + 1), ih, pararealFallingProd_succ n k]
    push_cast; ring

/-- Whenever $n < k$, `pararealFallingProd` vanishes because the factor $j = n + 1 \in \{1, \dots,
k\}$ equals zero. -/
theorem pararealFallingProd_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    pararealFallingProd n k = 0 := by
  rw [pararealFallingProd_def]
  refine Finset.prod_eq_zero (i := n + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 n, h⟩) ?_
  push_cast; ring

/-- `pararealFallingProd n k` equals the cast of `Nat.descFactorial n k`. -/
theorem pararealFallingProd_eq_descFactorial (n k : ℕ) :
    pararealFallingProd n k = (Nat.descFactorial n k : ℝ) := by
  induction k with
  | zero =>
    rw [pararealFallingProd_zero, Nat.descFactorial_zero, Nat.cast_one]
  | succ k ih =>
    rcases lt_or_ge n (k + 1) with hlt | hle
    · have hsub : n - k = 0 := Nat.sub_eq_zero_of_le (Nat.lt_succ_iff.mp hlt)
      simp [pararealFallingProd_eq_zero_of_lt hlt, Nat.descFactorial_succ, hsub]
    · rw [pararealFallingProd_succ, Nat.descFactorial_succ, Nat.cast_mul,
        Nat.cast_sub (Nat.le_of_succ_le hle), ih]
      ring

/-- Nonnegativity of `pararealFallingProd` for all $n, k \in \mathbb{N}$. -/
theorem pararealFallingProd_nonneg (n k : ℕ) : 0 ≤ pararealFallingProd n k := by
  rw [pararealFallingProd_eq_descFactorial]
  exact Nat.cast_nonneg _

/-- Dividing `pararealFallingProd` by $k!$ recovers the binomial coefficient $\binom{n}{k}$ for all
$n, k \in \mathbb{N}$. -/
theorem pararealFallingProd_div_factorial_eq_choose (n k : ℕ) :
    pararealFallingProd n k / (Nat.factorial k : ℝ) = (Nat.choose n k : ℝ) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero =>
      rw [pararealFallingProd_eq_zero_of_lt (Nat.succ_pos k), zero_div, Nat.choose_zero_succ,
        Nat.cast_zero]
    | succ n =>
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hchoose : ((n : ℝ) + 1) * (Nat.choose n k : ℝ) =
          (Nat.choose (n + 1) (k + 1) : ℝ) * ((k : ℝ) + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq n k
      rw [pararealFallingProd_succ_succ, Nat.factorial_succ]
      push_cast
      rw [mul_comm ((k : ℝ) + 1), ← div_div, mul_div_assoc, ih n, hchoose]
      exact mul_div_cancel_right₀ _ hk1

/-- Monomial upper bound $\pi_{n, k} \le n^k$ valid for all $n, k \in \mathbb{N}$. -/
theorem pararealFallingProd_le_pow (n k : ℕ) : pararealFallingProd n k ≤ (n : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases lt_or_ge n (k + 1) with hlt | hle
    · rw [pararealFallingProd_eq_zero_of_lt hlt]; positivity
    · rw [pararealFallingProd_succ, pow_succ]
      have hsub_nonneg : 0 ≤ (n : ℝ) - (k : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr (by omega))
      exact mul_le_mul ih (sub_le_self (n : ℝ) (Nat.cast_nonneg k)) hsub_nonneg
        (pow_nonneg (Nat.cast_nonneg n) k)

/-- Gander–Hairer nonlinear parareal error bound envelope
$E_{\beta, \alpha}(n, k; \delta) = (\max(1, \beta))^{n - k} \frac{\alpha^k}{k!} \pi_{n, k} \delta$.
-/
@[expose] noncomputable def pararealErrorBound (β α : ℝ) (n k : ℕ) (δ : ℝ) : ℝ :=
  (max 1 β) ^ ((n : ℤ) - (k : ℤ)) * (α ^ k / (Nat.factorial k : ℝ)) * pararealFallingProd n k * δ

/-- Definitional unfolding of `pararealErrorBound`. -/
lemma pararealErrorBound_def (β α : ℝ) (n k : ℕ) (δ : ℝ) :
    pararealErrorBound β α n k δ =
      (max 1 β) ^ ((n : ℤ) - (k : ℤ)) * (α ^ k / (Nat.factorial k : ℝ)) *
        pararealFallingProd n k * δ := rfl

/-- Vanishing of `pararealErrorBound` at $\delta = 0$. -/
@[simp]
lemma pararealErrorBound_zero_right (β α : ℝ) (n k : ℕ) :
    pararealErrorBound β α n k 0 = 0 := by
  rw [pararealErrorBound_def, mul_zero]

/-- When $n < k$, `pararealErrorBound` vanishes identically. -/
theorem pararealErrorBound_eq_zero_of_lt (β α : ℝ) {n k : ℕ} (h : n < k) (δ : ℝ) :
    pararealErrorBound β α n k δ = 0 := by
  rw [pararealErrorBound_def, pararealFallingProd_eq_zero_of_lt h, mul_zero, zero_mul]

/-- Binomial-form representation $E_{\beta, \alpha}(n, k; \delta) = (\max(1, \beta))^{n - k}
\binom{n}{k} \alpha^k \delta$ valid unconditionally for all $n, k \in \mathbb{N}$. -/
theorem pararealErrorBound_eq_choose (β α : ℝ) (n k : ℕ) (δ : ℝ) :
    pararealErrorBound β α n k δ = (max 1 β) ^ (n - k) * (Nat.choose n k : ℝ) * α ^ k * δ := by
  rcases lt_or_ge n k with hlt | hle
  · rw [pararealErrorBound_eq_zero_of_lt β α hlt δ, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero,
      mul_zero, zero_mul, zero_mul]
  · rw [pararealErrorBound_def, ← Int.ofNat_sub hle, zpow_natCast]
    calc
      (max 1 β) ^ (n - k) * (α ^ k / (Nat.factorial k : ℝ)) * pararealFallingProd n k * δ
          = (max 1 β) ^ (n - k) * (pararealFallingProd n k / (Nat.factorial k : ℝ)) *
              α ^ k * δ := by ring
      _ = (max 1 β) ^ (n - k) * (Nat.choose n k : ℝ) * α ^ k * δ := by
        rw [pararealFallingProd_div_factorial_eq_choose]

/-- Nonnegativity of `pararealErrorBound` whenever $\alpha \ge 0$ and $\delta \ge 0$. -/
theorem pararealErrorBound_nonneg {β α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ) (n k : ℕ) :
    0 ≤ pararealErrorBound β α n k δ := by
  rw [pararealErrorBound_eq_choose]
  have hM : 0 ≤ max 1 β := zero_le_one.trans (le_max_left 1 β)
  positivity

/-- Power upper bound on `pararealErrorBound` replacing `pararealFallingProd n k` by $n^k$ whenever
$\alpha \ge 0$ and $\delta \ge 0$. -/
theorem pararealErrorBound_le_pow {β α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ) (n k : ℕ) :
    pararealErrorBound β α n k δ ≤
      (max 1 β) ^ ((n : ℤ) - (k : ℤ)) * (α ^ k / (Nat.factorial k : ℝ)) * (n : ℝ) ^ k * δ := by
  rw [pararealErrorBound_def]
  have hM : 0 < max 1 β := zero_lt_one.trans_le (le_max_left 1 β)
  have hpref : 0 ≤ (max 1 β) ^ ((n : ℤ) - (k : ℤ)) * (α ^ k / (Nat.factorial k : ℝ)) := by
    positivity
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pararealFallingProd_le_pow n k) hpref) hδ

/-- Pascal recurrence inequality for `pararealErrorBound`: for $\alpha, \delta \ge 0$, any
$\beta \in \mathbb{R}$, and all $n, k \in \mathbb{N}$,
$\alpha E_{\beta, \alpha}(n, k; \delta) + \beta E_{\beta, \alpha}(n, k + 1; \delta) \le
E_{\beta, \alpha}(n + 1, k + 1; \delta)$. -/
theorem pararealErrorBound_pascal_le {β α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ) (n k : ℕ) :
    α * pararealErrorBound β α n k δ + β * pararealErrorBound β α n (k + 1) δ ≤
      pararealErrorBound β α (n + 1) (k + 1) δ := by
  let M := max 1 β
  have hM_nonneg : 0 ≤ M := zero_le_one.trans (le_max_left 1 β)
  rw [pararealErrorBound_eq_choose, pararealErrorBound_eq_choose, pararealErrorBound_eq_choose,
    Nat.succ_sub_succ_eq_sub]
  have hterm2 : β * (M ^ (n - (k + 1)) * (Nat.choose n (k + 1) : ℝ) * α ^ (k + 1) * δ) ≤
      M ^ (n - k) * (Nat.choose n (k + 1) : ℝ) * α ^ (k + 1) * δ := by
    rcases lt_or_ge n (k + 1) with hlt | hle
    · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]; linarith
    · have hpow : β * M ^ (n - (k + 1)) ≤ M ^ (n - k) := by
        rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ']
        exact mul_le_mul_of_nonneg_right (le_max_right 1 β) (pow_nonneg hM_nonneg _)
      have htail : 0 ≤ (Nat.choose n (k + 1) : ℝ) * α ^ (k + 1) * δ := by positivity
      calc
        β * (M ^ (n - (k + 1)) * (Nat.choose n (k + 1) : ℝ) * α ^ (k + 1) * δ)
            = (β * M ^ (n - (k + 1))) * ((Nat.choose n (k + 1) : ℝ) * α ^ (k + 1) * δ) := by ring
        _ ≤ M ^ (n - k) * ((Nat.choose n (k + 1) : ℝ) * α ^ (k + 1) * δ) :=
          mul_le_mul_of_nonneg_right hpow htail
        _ = M ^ (n - k) * (Nat.choose n (k + 1) : ℝ) * α ^ (k + 1) * δ := by ring
  have hchoose : (Nat.choose (n + 1) (k + 1) : ℝ) =
      (Nat.choose n k : ℝ) + (Nat.choose n (k + 1) : ℝ) := by
    exact_mod_cast Nat.choose_succ_succ n k
  have hterm1 : α * (M ^ (n - k) * (Nat.choose n k : ℝ) * α ^ k * δ) =
      M ^ (n - k) * (Nat.choose n k : ℝ) * α ^ (k + 1) * δ := by rw [pow_succ']; ring
  rw [hchoose]; linarith

end FallingProdAndErrorBound

section GanderHairerConvergence

variable {X : Type*} [SeminormedAddCommGroup X]

/-- Maximum initial trajectory error $\max_{1 \le m \le N} \|y_{\mathrm{init}}(m) -
\mathcal{T}_F(y_0)(m)\|$ over $\{1, \dots, N\}$ (evaluating to $0$ when $N = 0$). -/
@[expose] noncomputable def pararealInitMaxError (F : ℕ → X → X) (y₀ : X) (yInit : ℕ → X)
    (N : ℕ) : ℝ :=
  (((Finset.Icc 1 N).sup fun m ↦ ‖yInit m - seqTraj F y₀ m‖₊ : NNReal) : ℝ)

/-- Definitional unfolding of `pararealInitMaxError`. -/
lemma pararealInitMaxError_def (F : ℕ → X → X) (y₀ : X) (yInit : ℕ → X) (N : ℕ) :
    pararealInitMaxError F y₀ yInit N =
      (((Finset.Icc 1 N).sup fun m ↦ ‖yInit m - seqTraj F y₀ m‖₊ : NNReal) : ℝ) := rfl

/-- Zero-horizon evaluation $\delta_0(F, y_0, y_{\mathrm{init}}) = 0$ of `pararealInitMaxError`. -/
@[simp]
lemma pararealInitMaxError_zero (F : ℕ → X → X) (y₀ : X) (yInit : ℕ → X) :
    pararealInitMaxError F y₀ yInit 0 = 0 := by
  simp [pararealInitMaxError_def]

/-- Nonnegativity of `pararealInitMaxError` on every horizon $N \in \mathbb{N}$. -/
theorem pararealInitMaxError_nonneg (F : ℕ → X → X) (y₀ : X) (yInit : ℕ → X) (N : ℕ) :
    0 ≤ pararealInitMaxError F y₀ yInit N :=
  NNReal.coe_nonneg _

/-- Every slice index $1 \le m \le N$ has initial error bounded by `pararealInitMaxError`. -/
theorem norm_sub_le_pararealInitMaxError (F : ℕ → X → X) (y₀ : X) (yInit : ℕ → X) {N m : ℕ}
    (hm₁ : 1 ≤ m) (hmN : m ≤ N) :
    ‖yInit m - seqTraj F y₀ m‖ ≤ pararealInitMaxError F y₀ yInit N := by
  rw [pararealInitMaxError_def, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun j ↦ ‖yInit j - seqTraj F y₀ j‖₊) (Finset.mem_Icc.mpr ⟨hm₁, hmN⟩))

/-- For $B \ge 0$, `pararealInitMaxError` is at most $B$ iff $\|y_{\mathrm{init}}(m) -
\mathcal{T}_F(y_0)(m)\| \le B$ for every $1 \le m \le N$. -/
theorem pararealInitMaxError_le_iff (F : ℕ → X → X) (y₀ : X) (yInit : ℕ → X) (N : ℕ) {B : ℝ}
    (hB : 0 ≤ B) :
    pararealInitMaxError F y₀ yInit N ≤ B ↔
      ∀ m, 1 ≤ m → m ≤ N → ‖yInit m - seqTraj F y₀ m‖ ≤ B := by
  rw [pararealInitMaxError_def]
  let B' : ℝ≥0 := ⟨B, hB⟩
  rw [show B = (B' : ℝ) from rfl, NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h m hm₁ hmN ↦ ?_, fun h m hm ↦ ?_⟩
  · rw [← coe_nnNorm]; exact NNReal.coe_le_coe.mpr (h m (Finset.mem_Icc.mpr ⟨hm₁, hmN⟩))
  · rcases Finset.mem_Icc.mp hm with ⟨hm₁, hmN⟩
    exact NNReal.coe_le_coe.mp (by simpa only [coe_nnNorm] using h m hm₁ hmN)

/-- One-step parareal error recurrence at slice $n$: if $G_n$ is $\beta$-Lipschitz and
$F_n - G_n$ is $\alpha$-Lipschitz, then
$\|\Pi_{G, F, y_0}(y)(n + 1) - \mathcal{T}_F(y_0)(n + 1)\| \le
\alpha \|y(n) - \mathcal{T}_F(y_0)(n)\| + \beta \|\Pi_{G, F, y_0}(y)(n) - \mathcal{T}_F(y_0)(n)\|$.
-/
theorem norm_pararealStep_sub_seqTraj_succ_le (G F : ℕ → X → X) (y₀ : X) (y : ℕ → X) {α β : ℝ}
    (n : ℕ) (hG : ∀ u v : X, ‖G n u - G n v‖ ≤ β * ‖u - v‖)
    (hFG : ∀ u v : X, ‖(F n u - G n u) - (F n v - G n v)‖ ≤ α * ‖u - v‖) :
    ‖pararealStep G F y₀ y (n + 1) - seqTraj F y₀ (n + 1)‖ ≤
      α * ‖y n - seqTraj F y₀ n‖ + β * ‖pararealStep G F y₀ y n - seqTraj F y₀ n‖ := by
  rw [pararealStep_succ, seqTraj_succ]
  have hsplit : G n (pararealStep G F y₀ y n) + (F n (y n) - G n (y n)) - F n (seqTraj F y₀ n) =
      ((F n (y n) - G n (y n)) - (F n (seqTraj F y₀ n) - G n (seqTraj F y₀ n))) +
        (G n (pararealStep G F y₀ y n) - G n (seqTraj F y₀ n)) := by abel
  rw [hsplit]
  exact (norm_add_le _ _).trans
    (add_le_add (hFG (y n) (seqTraj F y₀ n)) (hG (pararealStep G F y₀ y n) (seqTraj F y₀ n)))

/-- Gander–Hairer nonlinear parareal convergence theorem: if $y_{\mathrm{init}}(0) = y_0$, each
$G_m$ ($m < N$) is $\beta$-Lipschitz, and each $F_m - G_m$ ($m < N$) is $\alpha$-Lipschitz with
$\alpha, \beta \ge 0$, then for every $n < N$ and sweep $k \in \mathbb{N}$,
$\|y^k(n + 1) - \mathcal{T}_F(y_0)(n + 1)\| \le E_{\beta, \alpha}(n, k; \delta_N)$. -/
theorem norm_pararealIter_sub_seqTraj_le_errorBound (G F : ℕ → X → X) (y₀ : X)
    {yInit : ℕ → X} {N : ℕ} {α β : ℝ} (hy₀ : yInit 0 = y₀) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hG : ∀ m < N, ∀ u v : X, ‖G m u - G m v‖ ≤ β * ‖u - v‖)
    (hFG : ∀ m < N, ∀ u v : X, ‖(F m u - G m u) - (F m v - G m v)‖ ≤ α * ‖u - v‖)
    {n : ℕ} (hn : n < N) (k : ℕ) :
    ‖pararealIter G F y₀ yInit k (n + 1) - seqTraj F y₀ (n + 1)‖ ≤
      pararealErrorBound β α n k (pararealInitMaxError F y₀ yInit N) := by
  let δ := pararealInitMaxError F y₀ yInit N
  have hδ : 0 ≤ δ := pararealInitMaxError_nonneg F y₀ yInit N
  induction k generalizing n with
  | zero =>
    rw [pararealIter_zero, pararealErrorBound_eq_choose]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
    exact (norm_sub_le_pararealInitMaxError F y₀ yInit (Nat.le_add_left 1 n) hn).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ (le_max_left 1 β)) hδ)
  | succ k ihk =>
    induction n with
    | zero =>
      rw [pararealIter_eq_seqTraj_of_le G F y₀ hy₀ (Nat.succ_le_succ (Nat.zero_le k)),
        sub_self, norm_zero]
      exact pararealErrorBound_nonneg hα hδ 0 (k + 1)
    | succ m ihm =>
      have hm : m < N := Nat.lt_of_succ_lt hn
      rw [pararealIter_succ]
      refine (norm_pararealStep_sub_seqTraj_succ_le G F y₀ (pararealIter G F y₀ yInit k) (m + 1)
        (hG (m + 1) hn) (hFG (m + 1) hn)).trans ?_
      rw [← pararealIter_succ]
      exact (add_le_add (mul_le_mul_of_nonneg_left (ihk hm) hα)
        (mul_le_mul_of_nonneg_left (ihm hm) hβ)).trans (pararealErrorBound_pascal_le hα hδ m k)

/-- Superlinear factorial-power corollary of the Gander–Hairer parareal error bound, replacing
`pararealFallingProd n k` with $n^k$. -/
theorem norm_pararealIter_sub_seqTraj_le_pow (G F : ℕ → X → X) (y₀ : X) {yInit : ℕ → X} {N : ℕ}
    {α β : ℝ} (hy₀ : yInit 0 = y₀) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hG : ∀ m < N, ∀ u v : X, ‖G m u - G m v‖ ≤ β * ‖u - v‖)
    (hFG : ∀ m < N, ∀ u v : X, ‖(F m u - G m u) - (F m v - G m v)‖ ≤ α * ‖u - v‖)
    {n : ℕ} (hn : n < N) (k : ℕ) :
    ‖pararealIter G F y₀ yInit k (n + 1) - seqTraj F y₀ (n + 1)‖ ≤
      (max 1 β) ^ ((n : ℤ) - (k : ℤ)) * (α ^ k / (Nat.factorial k : ℝ)) * (n : ℝ) ^ k *
        pararealInitMaxError F y₀ yInit N :=
  (norm_pararealIter_sub_seqTraj_le_errorBound G F y₀ hy₀ hα hβ hG hFG hn k).trans
    (pararealErrorBound_le_pow hα (pararealInitMaxError_nonneg F y₀ yInit N) n k)

/-- Global slicewise rollout error bound between $\mathcal{T}_G(y_0)$ and $\mathcal{T}_F(y_0)$:
if each $G_m$ ($m < N$) is $\beta$-Lipschitz and $\|F_m(\mathcal{T}_F(y_0)(m)) -
G_m(\mathcal{T}_F(y_0)(m))\| \le \varepsilon_0$ ($\varepsilon_0 \ge 0$), then
$\|\mathcal{T}_G(y_0)(m) - \mathcal{T}_F(y_0)(m)\| \le m (\max(1, \beta))^{m - 1} \varepsilon_0$
for all $m \le N$. -/
theorem norm_seqTraj_sub_seqTraj_le (G F : ℕ → X → X) (y₀ : X) {N : ℕ} {β ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀) (hG : ∀ m < N, ∀ u v : X, ‖G m u - G m v‖ ≤ β * ‖u - v‖)
    (hFG : ∀ m < N, ‖F m (seqTraj F y₀ m) - G m (seqTraj F y₀ m)‖ ≤ ε₀)
    {m : ℕ} (hm : m ≤ N) :
    ‖seqTraj G y₀ m - seqTraj F y₀ m‖ ≤ (m : ℝ) * (max 1 β) ^ (m - 1) * ε₀ := by
  let M := max 1 β
  have hM₁ : 1 ≤ M := le_max_left 1 β
  have hM₀ : 0 ≤ M := zero_le_one.trans hM₁
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < N := Nat.lt_of_succ_le hm
    cases m with
    | zero =>
      rw [seqTraj_succ G, seqTraj_succ F, seqTraj_zero, norm_sub_rev]
      simpa using hFG 0 hm_lt
    | succ r =>
      rw [seqTraj_succ G, seqTraj_succ F]
      have hsplit : G (r + 1) (seqTraj G y₀ (r + 1)) - F (r + 1) (seqTraj F y₀ (r + 1)) =
          (G (r + 1) (seqTraj G y₀ (r + 1)) - G (r + 1) (seqTraj F y₀ (r + 1))) -
            (F (r + 1) (seqTraj F y₀ (r + 1)) - G (r + 1) (seqTraj F y₀ (r + 1))) := by abel
      have hstepG : ‖G (r + 1) (seqTraj G y₀ (r + 1)) - G (r + 1) (seqTraj F y₀ (r + 1))‖ ≤
          M * ‖seqTraj G y₀ (r + 1) - seqTraj F y₀ (r + 1)‖ :=
        (hG (r + 1) hm_lt _ _).trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 β) (norm_nonneg _))
      have hih : ‖seqTraj G y₀ (r + 1) - seqTraj F y₀ (r + 1)‖ ≤
          ((r + 1 : ℕ) : ℝ) * M ^ r * ε₀ := by simpa using ih (Nat.le_of_lt hm_lt)
      rw [hsplit]
      refine ((norm_sub_le _ _).trans (add_le_add hstepG (hFG (r + 1) hm_lt))).trans ?_
      have h1 : ε₀ ≤ M ^ (r + 1) * ε₀ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hM₁) hε₀
      have h2 : M * (((r + 1 : ℕ) : ℝ) * M ^ r * ε₀) + M ^ (r + 1) * ε₀ =
          ((r + 1 + 1 : ℕ) : ℝ) * M ^ (r + 1) * ε₀ := by rw [pow_succ']; push_cast; ring
      exact (add_le_add (mul_le_mul_of_nonneg_left hih hM₀) h1).trans_eq h2

/-- Initial coarse-rollout maximum error bound: when $y_{\mathrm{init}} = \mathcal{T}_G(y_0)$,
each $G_m$ ($m < N$) is $\beta$-Lipschitz, and $\|F_m(\mathcal{T}_F(y_0)(m)) -
G_m(\mathcal{T}_F(y_0)(m))\| \le \varepsilon_0$ ($\varepsilon_0 \ge 0$), we have
$\delta_N(F, y_0, \mathcal{T}_G(y_0)) \le N (\max(1, \beta))^{N - 1} \varepsilon_0$. -/
theorem pararealInitMaxError_seqTraj_le (G F : ℕ → X → X) (y₀ : X) {N : ℕ} {β ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀) (hG : ∀ m < N, ∀ u v : X, ‖G m u - G m v‖ ≤ β * ‖u - v‖)
    (hFG : ∀ m < N, ‖F m (seqTraj F y₀ m) - G m (seqTraj F y₀ m)‖ ≤ ε₀) :
    pararealInitMaxError F y₀ (seqTraj G y₀) N ≤ (N : ℝ) * (max 1 β) ^ (N - 1) * ε₀ := by
  have hM₁ : 1 ≤ max 1 β := le_max_left 1 β
  have hM₀ : 0 ≤ max 1 β := zero_le_one.trans hM₁
  rw [pararealInitMaxError_le_iff F y₀ (seqTraj G y₀) N (by positivity)]
  intro m _ hmN
  refine (norm_seqTraj_sub_seqTraj_le G F y₀ hε₀ hG hFG hmN).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (Nat.cast_le.mpr hmN) (pow_le_pow_right₀ hM₁ (Nat.sub_le_sub_right hmN 1))
      (by positivity) (Nat.cast_nonneg N)) hε₀

/-- Consecutive-sweep iterate difference bound under the Gander–Hairer hypotheses: for $n < N$ and
$k \in \mathbb{N}$, $\|y^{k + 1}(n + 1) - y^k(n + 1)\| \le E_{\beta, \alpha}(n, k + 1; \delta_N) +
E_{\beta, \alpha}(n, k; \delta_N)$. -/
theorem norm_pararealIter_succ_sub_le (G F : ℕ → X → X) (y₀ : X) {yInit : ℕ → X} {N : ℕ}
    {α β : ℝ} (hy₀ : yInit 0 = y₀) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hG : ∀ m < N, ∀ u v : X, ‖G m u - G m v‖ ≤ β * ‖u - v‖)
    (hFG : ∀ m < N, ∀ u v : X, ‖(F m u - G m u) - (F m v - G m v)‖ ≤ α * ‖u - v‖)
    {n : ℕ} (hn : n < N) (k : ℕ) :
    ‖pararealIter G F y₀ yInit (k + 1) (n + 1) - pararealIter G F y₀ yInit k (n + 1)‖ ≤
      pararealErrorBound β α n (k + 1) (pararealInitMaxError F y₀ yInit N) +
        pararealErrorBound β α n k (pararealInitMaxError F y₀ yInit N) := by
  have hsplit : pararealIter G F y₀ yInit (k + 1) (n + 1) - pararealIter G F y₀ yInit k (n + 1) =
      (pararealIter G F y₀ yInit (k + 1) (n + 1) - seqTraj F y₀ (n + 1)) -
        (pararealIter G F y₀ yInit k (n + 1) - seqTraj F y₀ (n + 1)) := by abel
  rw [hsplit]
  exact (norm_sub_le _ _).trans
    (add_le_add (norm_pararealIter_sub_seqTraj_le_errorBound G F y₀ hy₀ hα hβ hG hFG hn (k + 1))
      (norm_pararealIter_sub_seqTraj_le_errorBound G F y₀ hy₀ hα hβ hG hFG hn k))

/-- Practical coarse stopping-residual bound under the Gander–Hairer hypotheses: for any coarse
slice index $m < N$, node offset $n < N$, and sweep $k \in \mathbb{N}$,
$\|G_m(y^{k + 1}(n + 1)) - G_m(y^k(n + 1))\| \le \beta (E_{\beta, \alpha}(n, k + 1; \delta_N) +
E_{\beta, \alpha}(n, k; \delta_N))$. -/
theorem norm_coarse_pararealIter_succ_sub_le (G F : ℕ → X → X) (y₀ : X) {yInit : ℕ → X} {N : ℕ}
    {α β : ℝ} (hy₀ : yInit 0 = y₀) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hG : ∀ m < N, ∀ u v : X, ‖G m u - G m v‖ ≤ β * ‖u - v‖)
    (hFG : ∀ m < N, ∀ u v : X, ‖(F m u - G m u) - (F m v - G m v)‖ ≤ α * ‖u - v‖)
    {m n : ℕ} (hm : m < N) (hn : n < N) (k : ℕ) :
    ‖G m (pararealIter G F y₀ yInit (k + 1) (n + 1)) -
        G m (pararealIter G F y₀ yInit k (n + 1))‖ ≤
      β * (pararealErrorBound β α n (k + 1) (pararealInitMaxError F y₀ yInit N) +
        pararealErrorBound β α n k (pararealInitMaxError F y₀ yInit N)) :=
  (hG m hm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_pararealIter_succ_sub_le G F y₀ hy₀ hα hβ hG hFG hn k) hβ)

end GanderHairerConvergence

section PointwiseSmallCounterexample

/-- Sharpness of the Lipschitz defect hypothesis in the Gander–Hairer bound: for every
$\varepsilon \in (0, 1)$, the scalar maps $G(x) = 0$ and $F(x) = \max(0, \min(\varepsilon,
\varepsilon - x))$ satisfy $\|G(u) - G(v)\| \le 0 \cdot \|u - v\|$ and pointwise smallness
$\|F(u) - G(u)\| \le \varepsilon$ for all $u, v \in \mathbb{R}$, yet starting from
$y_{\mathrm{init}} = \mathcal{T}_{(G)}(0)$ at horizon $N = 2$ and sweep $k = 1$,
$E_{0, \varepsilon}(1, 1; \delta_2) = \varepsilon^2 < \varepsilon = \|y^1(2) -
\mathcal{T}_{(F)}(0)(2)\|$. -/
theorem exists_pointwise_small_not_pararealErrorBound {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ F G : ℝ → ℝ,
      (∀ u v : ℝ, ‖G u - G v‖ ≤ 0 * ‖u - v‖) ∧
      (∀ u : ℝ, ‖F u - G u‖ ≤ ε) ∧
      pararealErrorBound 0 ε 1 1
        (pararealInitMaxError (fun _ ↦ F) (0 : ℝ) (seqTraj (fun _ ↦ G) (0 : ℝ)) 2) <
        ‖pararealIter (fun _ ↦ G) (fun _ ↦ F) (0 : ℝ) (seqTraj (fun _ ↦ G) (0 : ℝ)) 1 2 -
          seqTraj (fun _ ↦ F) (0 : ℝ) 2‖ := by
  let G : ℝ → ℝ := fun _ ↦ 0
  let F : ℝ → ℝ := fun x ↦ max 0 (min ε (ε - x))
  refine ⟨F, G, fun _ _ ↦ by simp [G], fun u ↦ ?_, ?_⟩
  · rw [show F u - G u = F u from sub_zero (F u), Real.norm_eq_abs,
      abs_of_nonneg (le_max_left 0 _)]
    exact max_le hε₀.le (min_le_left ε (ε - u))
  · have hF0 : F 0 = ε := by simp [F, sub_zero, max_eq_right hε₀.le]
    have hFε : F ε = 0 := by simp [F, sub_self, min_eq_right hε₀.le]
    have htraj1 : seqTraj (fun _ ↦ F) (0 : ℝ) 1 = ε := by rw [seqTraj_succ, seqTraj_zero, hF0]
    have htraj2 : seqTraj (fun _ ↦ F) (0 : ℝ) 2 = 0 := by rw [seqTraj_succ, htraj1, hFε]
    have hG1 : seqTraj (fun _ ↦ G) (0 : ℝ) 1 = 0 := by rw [seqTraj_succ, seqTraj_zero]
    have hG2 : seqTraj (fun _ ↦ G) (0 : ℝ) 2 = 0 := by rw [seqTraj_succ, hG1]
    have hmax_le :
        pararealInitMaxError (fun _ ↦ F) (0 : ℝ) (seqTraj (fun _ ↦ G) (0 : ℝ)) 2 ≤ ε := by
      rw [pararealInitMaxError_le_iff _ _ _ 2 hε₀.le]
      intro m hm₁ hm₂
      rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
      · rw [hG1, htraj1, zero_sub, norm_neg, Real.norm_eq_abs, abs_of_pos hε₀]
      · rw [hG2, htraj2, sub_self, norm_zero]; exact hε₀.le
    have hbound : pararealErrorBound 0 ε 1 1
        (pararealInitMaxError (fun _ ↦ F) (0 : ℝ) (seqTraj (fun _ ↦ G) (0 : ℝ)) 2) ≤ ε ^ 2 := by
      rw [pararealErrorBound_eq_choose]
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, pow_one, one_mul]
      exact (mul_le_mul_of_nonneg_left hmax_le hε₀.le).trans_eq (sq ε).symm
    have hiter2 : pararealIter (fun _ ↦ G) (fun _ ↦ F) (0 : ℝ)
        (seqTraj (fun _ ↦ G) (0 : ℝ)) 1 2 = ε := by
      rw [pararealIter_succ, pararealIter_zero, pararealStep_succ, pararealStep_succ,
        pararealStep_zero, seqTraj_zero, hG1, hF0]
      simp [G]
    rw [hiter2, htraj2, sub_zero, Real.norm_eq_abs, abs_of_pos hε₀]
    exact hbound.trans_lt (by nlinarith)

end PointwiseSmallCounterexample

section PropagatorSplitting

/-- Intermediate propagator splitting for Lipschitz difference operators: if $F - H$ is
$\alpha_1$-Lipschitz and $H - G$ is $\alpha_2$-Lipschitz between seminormed commutative additive
groups, then $F - G$ is $(\alpha_1 + \alpha_2)$-Lipschitz. -/
theorem norm_sub_sub_le_of_intermediate {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] (F H G : X → Y) {α₁ α₂ : ℝ}
    (hFH : ∀ u v : X, ‖(F u - H u) - (F v - H v)‖ ≤ α₁ * ‖u - v‖)
    (hHG : ∀ u v : X, ‖(H u - G u) - (H v - G v)‖ ≤ α₂ * ‖u - v‖) (u v : X) :
    ‖(F u - G u) - (F v - G v)‖ ≤ (α₁ + α₂) * ‖u - v‖ := by
  have hsplit : (F u - G u) - (F v - G v) =
      ((F u - H u) - (F v - H v)) + ((H u - G u) - (H v - G v)) := by abel
  rw [hsplit, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hFH u v) (hHG u v))

end PropagatorSplitting

section MeanValueAndGronwallHelpers

private lemma norm_sub_le_of_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {C : ℝ} (hf : Differentiable ℝ f) (hbound : ∀ z : E, ‖fderiv ℝ f z‖ ≤ C)
    (x y : E) : ‖f x - f y‖ ≤ C * ‖x - y‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hf z) (fun z _ ↦ hbound z) convex_univ
    (mem_univ y) (mem_univ x)

private lemma gronwallBound_zero_le_mul_exp {K ε t : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound 0 K ε t ≤ t * Real.exp (K * t) * ε := by
  by_cases hK₀ : K = 0
  · rw [hK₀, congrFun (gronwallBound_K0 0 ε) t, zero_mul, Real.exp_zero]; linarith
  · have hK_pos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK₀)
    rw [congrFun (gronwallBound_of_K_ne_0 hK₀) t, zero_mul, zero_add]
    have hexp : Real.exp (K * t) - 1 ≤ (K * t) * Real.exp (K * t) := by
      have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(K * t)))
        (Real.exp_nonneg (K * t))
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1; linarith
    have hdiv : (Real.exp (K * t) - 1) / K ≤ t * Real.exp (K * t) := by
      rw [div_le_iff₀ hK_pos]; linarith
    exact (show ε / K * (Real.exp (K * t) - 1) = (Real.exp (K * t) - 1) / K * ε by ring).trans_le
      (mul_le_mul_of_nonneg_right hdiv hε)

private lemma norm_le_mul_exp_of_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g g' : ℝ → F} {K ε t : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) (ht : 0 ≤ t) (hg0 : g 0 = 0)
    (hderiv : ∀ τ : ℝ, HasDerivAt g (g' τ) τ)
    (hbound : ∀ τ ∈ Ico (0 : ℝ) t, ‖g' τ‖ ≤ K * ‖g τ‖ + ε) :
    ‖g t‖ ≤ t * Real.exp (K * t) * ε := by
  have hg_diff : Differentiable ℝ g := fun τ ↦ (hderiv τ).differentiableAt
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0)
    hg_diff.continuous.continuousOn (fun τ _ ↦ (hderiv τ).hasDerivWithinAt) (by simp [hg0])
    hbound t ⟨ht, le_rfl⟩
  rw [sub_zero] at hgron
  exact hgron.trans (gronwallBound_zero_le_mul_exp hK hε)

end MeanValueAndGronwallHelpers

section VariationalFlowPerturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Grönwall state-perturbation bound between the globally Lipschitz flows of $v_1$ and $v_2$: if
$v_1$ is $K_1$-Lipschitz, $v_2$ is $K_2$-Lipschitz, $\Delta T \ge 0$, and $\|v_1(x) - v_2(x)\| \le
\eta_0$ for all $x \in E$, then
$\|\Phi_{\Delta T}^{v_1}(x) - \Phi_{\Delta T}^{v_2}(x)\| \le \Delta T e^{K_1 \Delta T} \eta_0$. -/
theorem norm_flowOfLipschitz_sub_le_gronwall {v₁ v₂ : E → E} {K₁ K₂ : ℝ≥0}
    (hv₁ : LipschitzWith K₁ v₁) (hv₂ : LipschitzWith K₂ v₂) {η₀ ΔT : ℝ}
    (hΔT : 0 ≤ ΔT) (hv_sub : ∀ x : E, ‖v₁ x - v₂ x‖ ≤ η₀) (x : E) :
    ‖TauCeti.flowOfLipschitz v₁ hv₁ ΔT x - TauCeti.flowOfLipschitz v₂ hv₂ ΔT x‖ ≤
      ΔT * Real.exp ((K₁ : ℝ) * ΔT) * η₀ := by
  have hη₀ : 0 ≤ η₀ := (norm_nonneg _).trans (hv_sub 0)
  let φ₁ : ℝ → E := fun τ ↦ TauCeti.flowOfLipschitz v₁ hv₁ τ x
  let φ₂ : ℝ → E := fun τ ↦ TauCeti.flowOfLipschitz v₂ hv₂ τ x
  refine norm_le_mul_exp_of_hasDerivAt K₁.2 hη₀ hΔT (by simp)
    (fun τ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hv₁ x τ).sub
      (TauCeti.hasDerivAt_flowOfLipschitz hv₂ x τ)) fun τ _ ↦ ?_
  have hsplit : v₁ (φ₁ τ) - v₂ (φ₂ τ) = (v₁ (φ₁ τ) - v₁ (φ₂ τ)) + (v₁ (φ₂ τ) - v₂ (φ₂ τ)) := by
    abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add (hv₁.norm_sub_le (φ₁ τ) (φ₂ τ)) (hv_sub (φ₂ τ)))

/-- Variational Fréchet-derivative perturbation bound between the flows of globally Lipschitz $C^1$
vector fields $v_1, v_2 : E \to E$: if $Dv_1$ is $L_1$-Lipschitz ($L_1 \ge 0$),
$\|v_1 - v_2\|_\infty \le \eta_0$, $\|Dv_1 - Dv_2\|_\infty \le \eta_1$, and $\Delta T \ge 0$, then
$\|D\Phi_{\Delta T}^{v_1}(x) - D\Phi_{\Delta T}^{v_2}(x)\| \le \Delta T e^{(K_1 + K_2)\Delta T}
(\eta_1 + L_1 \Delta T e^{K_1 \Delta T} \eta_0)$. -/
theorem norm_fderiv_flowOfLipschitz_sub_le {v₁ v₂ : E → E} {K₁ K₂ : ℝ≥0}
    (hv₁ : LipschitzWith K₁ v₁) (hv₂ : LipschitzWith K₂ v₂)
    (hs₁ : ContDiff ℝ 1 v₁) (hs₂ : ContDiff ℝ 1 v₂)
    {L₁ η₀ η₁ ΔT : ℝ} (hL₁ : 0 ≤ L₁) (hΔT : 0 ≤ ΔT)
    (hDf₁ : ∀ x y : E, ‖fderiv ℝ v₁ x - fderiv ℝ v₁ y‖ ≤ L₁ * ‖x - y‖)
    (hv_sub : ∀ x : E, ‖v₁ x - v₂ x‖ ≤ η₀)
    (hDv_sub : ∀ x : E, ‖fderiv ℝ v₁ x - fderiv ℝ v₂ x‖ ≤ η₁) (x : E) :
    ‖fderiv ℝ (TauCeti.flowOfLipschitz v₁ hv₁ ΔT) x -
        fderiv ℝ (TauCeti.flowOfLipschitz v₂ hv₂ ΔT) x‖ ≤
      ΔT * Real.exp (((K₁ : ℝ) + (K₂ : ℝ)) * ΔT) *
        (η₁ + L₁ * ΔT * Real.exp ((K₁ : ℝ) * ΔT) * η₀) := by
  have hη₀ : 0 ≤ η₀ := (norm_nonneg _).trans (hv_sub 0)
  have hη₁ : 0 ≤ η₁ := (norm_nonneg _).trans (hDv_sub 0)
  let φ₁ : ℝ → E := fun τ ↦ TauCeti.flowOfLipschitz v₁ hv₁ τ x
  let φ₂ : ℝ → E := fun τ ↦ TauCeti.flowOfLipschitz v₂ hv₂ τ x
  let D₁ : ℝ → E →L[ℝ] E := fun τ ↦ fderiv ℝ (TauCeti.flowOfLipschitz v₁ hv₁ τ) x
  let D₂ : ℝ → E →L[ℝ] E := fun τ ↦ fderiv ℝ (TauCeti.flowOfLipschitz v₂ hv₂ τ) x
  let ε : ℝ := Real.exp ((K₁ : ℝ) * ΔT) * (η₁ + L₁ * ΔT * Real.exp ((K₁ : ℝ) * ΔT) * η₀)
  have hg0 : D₁ 0 - D₂ 0 = 0 := by
    have h0₁ : TauCeti.flowOfLipschitz v₁ hv₁ 0 = id := funext (Flow.map_zero_apply _)
    have h0₂ : TauCeti.flowOfLipschitz v₂ hv₂ 0 = id := funext (Flow.map_zero_apply _)
    simp [D₁, D₂, h0₁, h0₂]
  have hmain : ‖D₁ ΔT - D₂ ΔT‖ ≤ ΔT * Real.exp ((K₂ : ℝ) * ΔT) * ε := by
    refine norm_le_mul_exp_of_hasDerivAt K₂.2 (by positivity) hΔT hg0
      (fun τ ↦ (TauCeti.hasDerivAt_fderiv_flowOfLipschitz hv₁ hs₁ x τ).sub
        (TauCeti.hasDerivAt_fderiv_flowOfLipschitz hv₂ hs₂ x τ)) fun τ hτ ↦ ?_
    have hsplit : (fderiv ℝ v₁ (φ₁ τ)).comp (D₁ τ) - (fderiv ℝ v₂ (φ₂ τ)).comp (D₂ τ) =
        (fderiv ℝ v₂ (φ₂ τ)).comp (D₁ τ - D₂ τ) +
          (fderiv ℝ v₁ (φ₁ τ) - fderiv ℝ v₂ (φ₂ τ)).comp (D₁ τ) := by
      rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel
    have hterm1 : ‖(fderiv ℝ v₂ (φ₂ τ)).comp (D₁ τ - D₂ τ)‖ ≤ (K₂ : ℝ) * ‖D₁ τ - D₂ τ‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hv₂) (norm_nonneg _))
    have hexp_τ : Real.exp ((K₁ : ℝ) * τ) ≤ Real.exp ((K₁ : ℝ) * ΔT) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2.le K₁.2)
    have hD₁_le : ‖D₁ τ‖ ≤ Real.exp ((K₁ : ℝ) * ΔT) := by
      simpa only [abs_of_nonneg hτ.1] using
        (TauCeti.norm_fderiv_flowOfLipschitz_le hv₁ x τ).trans
          (by simpa only [abs_of_nonneg hτ.1] using hexp_τ)
    have hφ_sub : ‖φ₁ τ - φ₂ τ‖ ≤ ΔT * Real.exp ((K₁ : ℝ) * ΔT) * η₀ :=
      (norm_flowOfLipschitz_sub_le_gronwall hv₁ hv₂ hτ.1 hv_sub x).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul hτ.2.le hexp_τ (Real.exp_nonneg _) hΔT) hη₀)
    have hDv_diff : ‖fderiv ℝ v₁ (φ₁ τ) - fderiv ℝ v₂ (φ₂ τ)‖ ≤
        η₁ + L₁ * ΔT * Real.exp ((K₁ : ℝ) * ΔT) * η₀ := by
      have hsplit2 : fderiv ℝ v₁ (φ₁ τ) - fderiv ℝ v₂ (φ₂ τ) =
          (fderiv ℝ v₁ (φ₂ τ) - fderiv ℝ v₂ (φ₂ τ)) +
            (fderiv ℝ v₁ (φ₁ τ) - fderiv ℝ v₁ (φ₂ τ)) := by abel
      rw [hsplit2]
      exact (norm_add_le _ _).trans ((add_le_add (hDv_sub (φ₂ τ)) (hDf₁ (φ₁ τ) (φ₂ τ))).trans
        (by linarith [mul_le_mul_of_nonneg_left hφ_sub hL₁]))
    have hterm2 : ‖(fderiv ℝ v₁ (φ₁ τ) - fderiv ℝ v₂ (φ₂ τ)).comp (D₁ τ)‖ ≤ ε :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul hDv_diff hD₁_le (norm_nonneg _) (by positivity)).trans_eq (by ring))
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  refine hmain.trans_eq ?_
  calc
    ΔT * Real.exp ((K₂ : ℝ) * ΔT) * ε
        = ΔT * (Real.exp ((K₁ : ℝ) * ΔT) * Real.exp ((K₂ : ℝ) * ΔT)) *
            (η₁ + L₁ * ΔT * Real.exp ((K₁ : ℝ) * ΔT) * η₀) := by ring
    _ = ΔT * Real.exp (((K₁ : ℝ) + (K₂ : ℝ)) * ΔT) *
          (η₁ + L₁ * ΔT * Real.exp ((K₁ : ℝ) * ΔT) * η₀) := by rw [← Real.exp_add, add_mul]

/-- Lipschitz continuity of the slice flow difference $\Phi_{\Delta T}^{v_1} -
\Phi_{\Delta T}^{v_2}$ on Banach spaces, obtained via the mean value inequality. -/
theorem norm_flowOfLipschitz_sub_lipschitz {v₁ v₂ : E → E} {K₁ K₂ : ℝ≥0}
    (hv₁ : LipschitzWith K₁ v₁) (hv₂ : LipschitzWith K₂ v₂)
    (hs₁ : ContDiff ℝ 1 v₁) (hs₂ : ContDiff ℝ 1 v₂)
    {L₁ η₀ η₁ ΔT : ℝ} (hL₁ : 0 ≤ L₁) (hΔT : 0 ≤ ΔT)
    (hDf₁ : ∀ x y : E, ‖fderiv ℝ v₁ x - fderiv ℝ v₁ y‖ ≤ L₁ * ‖x - y‖)
    (hv_sub : ∀ x : E, ‖v₁ x - v₂ x‖ ≤ η₀)
    (hDv_sub : ∀ x : E, ‖fderiv ℝ v₁ x - fderiv ℝ v₂ x‖ ≤ η₁) (x y : E) :
    ‖(TauCeti.flowOfLipschitz v₁ hv₁ ΔT x - TauCeti.flowOfLipschitz v₂ hv₂ ΔT x) -
        (TauCeti.flowOfLipschitz v₁ hv₁ ΔT y - TauCeti.flowOfLipschitz v₂ hv₂ ΔT y)‖ ≤
      (ΔT * Real.exp (((K₁ : ℝ) + (K₂ : ℝ)) * ΔT) *
        (η₁ + L₁ * ΔT * Real.exp ((K₁ : ℝ) * ΔT) * η₀)) * ‖x - y‖ := by
  have hf₁ := TauCeti.differentiable_flowOfLipschitz_apply hv₁ hs₁ ΔT
  have hf₂ := TauCeti.differentiable_flowOfLipschitz_apply hv₂ hs₂ ΔT
  refine norm_sub_le_of_fderiv_le (hf₁.sub hf₂) (fun z ↦ ?_) x y
  rw [fderiv_sub (hf₁ z) (hf₂ z)]
  exact norm_fderiv_flowOfLipschitz_sub_le hv₁ hv₂ hs₁ hs₂ hL₁ hΔT hDf₁ hv_sub hDv_sub z

/-- Spatial Lipschitz regularity of $x \mapsto D\Phi_{\Delta t}^{v_1}(x)$ for a globally Lipschitz
$C^1$ flow with $L_1$-Lipschitz derivative $Dv_1$: for all $\Delta t \ge 0$ and $x, y \in E$,
$\|D\Phi_{\Delta t}^{v_1}(x) - D\Phi_{\Delta t}^{v_1}(y)\| \le L_1 e^{3 K_1 \Delta t} \Delta t
\|x - y\|$. -/
theorem norm_fderiv_flowOfLipschitz_lipschitz {v₁ : E → E} {K₁ : ℝ≥0}
    (hv₁ : LipschitzWith K₁ v₁) (hs₁ : ContDiff ℝ 1 v₁)
    {L₁ Δt : ℝ} (hΔt : 0 ≤ Δt)
    (hDf₁ : ∀ x y : E, ‖fderiv ℝ v₁ x - fderiv ℝ v₁ y‖ ≤ L₁ * ‖x - y‖) (x y : E) :
    ‖fderiv ℝ (TauCeti.flowOfLipschitz v₁ hv₁ Δt) x -
        fderiv ℝ (TauCeti.flowOfLipschitz v₁ hv₁ Δt) y‖ ≤
      (L₁ * Real.exp (3 * (K₁ : ℝ) * Δt)) * Δt * ‖x - y‖ := by
  by_cases hxy : x = y
  · simp [hxy]
  · have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
    have hL₁ : 0 ≤ L₁ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hDf₁ x y)) hxy_pos
    let φ : ℝ → E → E := fun τ z ↦ TauCeti.flowOfLipschitz v₁ hv₁ τ z
    let D : ℝ → E → E →L[ℝ] E := fun τ z ↦ fderiv ℝ (TauCeti.flowOfLipschitz v₁ hv₁ τ) z
    let ε : ℝ := L₁ * Real.exp (2 * (K₁ : ℝ) * Δt) * ‖x - y‖
    have hh0 : D 0 x - D 0 y = 0 := by
      have h0 : TauCeti.flowOfLipschitz v₁ hv₁ 0 = id := funext (Flow.map_zero_apply _)
      simp [D, h0]
    have hmain : ‖D Δt x - D Δt y‖ ≤ Δt * Real.exp ((K₁ : ℝ) * Δt) * ε := by
      refine norm_le_mul_exp_of_hasDerivAt K₁.2 (by positivity) hΔt hh0
        (fun τ ↦ (TauCeti.hasDerivAt_fderiv_flowOfLipschitz hv₁ hs₁ x τ).sub
          (TauCeti.hasDerivAt_fderiv_flowOfLipschitz hv₁ hs₁ y τ)) fun τ hτ ↦ ?_
      have hsplit : (fderiv ℝ v₁ (φ τ x)).comp (D τ x) - (fderiv ℝ v₁ (φ τ y)).comp (D τ y) =
          (fderiv ℝ v₁ (φ τ y)).comp (D τ x - D τ y) +
            (fderiv ℝ v₁ (φ τ x) - fderiv ℝ v₁ (φ τ y)).comp (D τ x) := by
        rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel
      have hterm1 : ‖(fderiv ℝ v₁ (φ τ y)).comp (D τ x - D τ y)‖ ≤
          (K₁ : ℝ) * ‖D τ x - D τ y‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hv₁) (norm_nonneg _))
      have hexp_τ : Real.exp ((K₁ : ℝ) * |τ|) ≤ Real.exp ((K₁ : ℝ) * Δt) := by
        rw [abs_of_nonneg hτ.1]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2.le K₁.2)
      have hφ_lip : ‖φ τ x - φ τ y‖ ≤ Real.exp ((K₁ : ℝ) * Δt) * ‖x - y‖ := by
        have hlip := (TauCeti.lipschitzWith_flowOfLipschitz hv₁ τ).norm_sub_le x y
        rw [Real.coe_toNNReal _ (Real.exp_pos _).le] at hlip
        exact hlip.trans (mul_le_mul_of_nonneg_right hexp_τ (norm_nonneg _))
      have hD_le : ‖D τ x‖ ≤ Real.exp ((K₁ : ℝ) * Δt) :=
        (TauCeti.norm_fderiv_flowOfLipschitz_le hv₁ x τ).trans hexp_τ
      have hterm2 : ‖(fderiv ℝ v₁ (φ τ x) - fderiv ℝ v₁ (φ τ y)).comp (D τ x)‖ ≤ ε := by
        refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hDf₁ (φ τ x) (φ τ y)) hD_le (norm_nonneg _) (by positivity))).trans ?_
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ_lip hL₁)
          (Real.exp_nonneg _)).trans_eq ?_
        dsimp [ε]
        calc
          L₁ * (Real.exp ((K₁ : ℝ) * Δt) * ‖x - y‖) * Real.exp ((K₁ : ℝ) * Δt)
              = L₁ * (Real.exp ((K₁ : ℝ) * Δt) * Real.exp ((K₁ : ℝ) * Δt)) * ‖x - y‖ := by ring
          _ = L₁ * Real.exp (2 * (K₁ : ℝ) * Δt) * ‖x - y‖ := by rw [← Real.exp_add]; ring_nf
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
    refine hmain.trans_eq ?_
    calc
      Δt * Real.exp ((K₁ : ℝ) * Δt) * ε
          = L₁ * (Real.exp ((K₁ : ℝ) * Δt) * Real.exp (2 * (K₁ : ℝ) * Δt)) * Δt * ‖x - y‖ := by
        ring
      _ = (L₁ * Real.exp (3 * (K₁ : ℝ) * Δt)) * Δt * ‖x - y‖ := by rw [← Real.exp_add]; ring_nf

end VariationalFlowPerturbation

section SubstepLipschitzAccumulation

private lemma affine_rec_le_mul_pow_of_le {u : ℕ → ℝ} {q B : ℝ} {N : ℕ}
    (hq : 1 ≤ q) (hB : 0 ≤ B) (hu0 : u 0 ≤ 0)
    (hstep : ∀ m < N, u (m + 1) ≤ q * u m + B) {m : ℕ} (hm : m ≤ N) :
    u m ≤ (m : ℝ) * q ^ m * B := by
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  induction m with
  | zero => simpa using hu0
  | succ m ih =>
    have hm_lt : m < N := Nat.lt_of_succ_le hm
    refine (hstep m hm_lt).trans ?_
    have h1 : B ≤ q ^ (m + 1) * B := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hq) hB
    have h2 : q * ((m : ℝ) * q ^ m * B) + q ^ (m + 1) * B =
        ((m + 1 : ℕ) : ℝ) * q ^ (m + 1) * B := by
      rw [pow_succ']; push_cast; ring
    linarith [mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hm_lt)) hq₀]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma differentiable_iterate_of_differentiable {φ : E → E} (hφ : Differentiable ℝ φ)
    (m : ℕ) : Differentiable ℝ (φ^[m]) := by
  induction m with
  | zero => exact differentiable_id
  | succ m ih => rw [Function.iterate_succ']; exact hφ.comp ih

private lemma norm_fderiv_iterate_le_pow {φ : E → E} {q : ℝ} (hφ : Differentiable ℝ φ)
    (hq : 0 ≤ q) (hDφ : ∀ x : E, ‖fderiv ℝ φ x‖ ≤ q) (m : ℕ) (x : E) :
    ‖fderiv ℝ (φ^[m]) x‖ ≤ q ^ m := by
  induction m with
  | zero => rw [Function.iterate_zero, fderiv_id, pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ m ih =>
    rw [Function.iterate_succ',
      fderiv_comp x (hφ (φ^[m] x)) (differentiable_iterate_of_differentiable hφ m x), pow_succ']
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hDφ (φ^[m] x)) ih (norm_nonneg _) hq)

private lemma exp_pow_eq_exp_mul (Λ Δt : ℝ) (m : ℕ) :
    (Real.exp (Λ * Δt)) ^ m = Real.exp (Λ * ((m : ℝ) * Δt)) := by
  rw [← Real.exp_nat_mul]; ring_nf

/-- Substep trajectory defect accumulation bound over $n_g$ substeps of size $\Delta t_g$ on slice
duration $\Delta T = n_g \Delta t_g$: if $\varphi : E \to E$ is Fréchet differentiable with
$\|D\varphi(x)\| \le e^{\Lambda \Delta t_g}$ ($\Lambda \ge 0$) and $\|\varphi(x) - \psi(x)\| \le
C_0 \Delta t_g^{p + 1}$ ($C_0 \ge 0$, $\Delta t_g \ge 0$), then
$\|\varphi^{[n_g]}(x) - \psi^{[n_g]}(x)\| \le e^{\Lambda \Delta T} C_0 \Delta T \Delta t_g^p$. -/
theorem norm_iterate_sub_le {φ ψ : E → E} (hφ : Differentiable ℝ φ)
    {Λ C₀ Δt_g ΔT : ℝ} {n_g p : ℕ}
    (hΛ : 0 ≤ Λ) (hC₀ : 0 ≤ C₀) (hΔt : 0 ≤ Δt_g) (hΔT : ΔT = (n_g : ℝ) * Δt_g)
    (hDφ : ∀ x : E, ‖fderiv ℝ φ x‖ ≤ Real.exp (Λ * Δt_g))
    (hLoc₀ : ∀ x : E, ‖φ x - ψ x‖ ≤ C₀ * Δt_g ^ (p + 1)) (x : E) :
    ‖φ^[n_g] x - ψ^[n_g] x‖ ≤ (Real.exp (Λ * ΔT) * C₀) * ΔT * Δt_g ^ p := by
  let q : ℝ := Real.exp (Λ * Δt_g)
  have hq₁ : 1 ≤ q := Real.one_le_exp (mul_nonneg hΛ hΔt)
  have hφ_lip : ∀ u v : E, ‖φ u - φ v‖ ≤ q * ‖u - v‖ := norm_sub_le_of_fderiv_le hφ hDφ
  let B₀ : ℝ := C₀ * Δt_g ^ (p + 1)
  have hrec : ∀ m < n_g, ‖φ^[m + 1] x - ψ^[m + 1] x‖ ≤ q * ‖φ^[m] x - ψ^[m] x‖ + B₀ := by
    intro m _
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hsplit : φ (φ^[m] x) - ψ (ψ^[m] x) =
        (φ (φ^[m] x) - φ (ψ^[m] x)) + (φ (ψ^[m] x) - ψ (ψ^[m] x)) := by abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (hφ_lip _ _) (hLoc₀ _))
  refine (affine_rec_le_mul_pow_of_le (u := fun m ↦ ‖φ^[m] x - ψ^[m] x‖) hq₁ (by positivity)
    (by simp) hrec le_rfl).trans_eq ?_
  dsimp [q, B₀]
  rw [exp_pow_eq_exp_mul, ← hΔT, pow_succ]
  subst hΔT; ring

/-- Substep $C^1$ Fréchet-derivative accumulation bound over $n_g \ge 1$ substeps of size
$\Delta t_g > 0$ ($\Delta T = n_g \Delta t_g$): bounds $\|D(\varphi^{[n_g]})(x) -
D(\psi^{[n_g]})(x)\|$ by $e^{2 \Lambda \Delta T} (C_1 + M_2 \Delta T e^{\Lambda \Delta T} C_0)
\Delta T \Delta t_g^p$. -/
theorem norm_fderiv_iterate_sub_le {φ ψ : E → E}
    (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ)
    {Λ M₂ C₀ C₁ Δt_g ΔT : ℝ} {n_g p : ℕ}
    (hΛ : 0 ≤ Λ) (hM₂ : 0 ≤ M₂) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hΔt : 0 < Δt_g) (hn_g : 1 ≤ n_g) (hΔT : ΔT = (n_g : ℝ) * Δt_g)
    (hDφ : ∀ x : E, ‖fderiv ℝ φ x‖ ≤ Real.exp (Λ * Δt_g))
    (hDψ : ∀ x : E, ‖fderiv ℝ ψ x‖ ≤ Real.exp (Λ * Δt_g))
    (hLipDφ : ∀ x y : E, ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ M₂ * Δt_g * ‖x - y‖)
    (hLoc₀ : ∀ x : E, ‖φ x - ψ x‖ ≤ C₀ * Δt_g ^ (p + 1))
    (hLoc₁ : ∀ x : E, ‖fderiv ℝ φ x - fderiv ℝ ψ x‖ ≤ C₁ * Δt_g ^ (p + 1)) (x : E) :
    ‖fderiv ℝ (φ^[n_g]) x - fderiv ℝ (ψ^[n_g]) x‖ ≤
      (Real.exp (2 * Λ * ΔT) * (C₁ + M₂ * ΔT * Real.exp (Λ * ΔT) * C₀)) * ΔT * Δt_g ^ p := by
  have hn_pos : (0 : ℝ) < (n_g : ℝ) := Nat.cast_pos.mpr hn_g
  have hΔT_nonneg : 0 ≤ ΔT := (hΔT ▸ mul_pos hn_pos hΔt).le
  let q : ℝ := Real.exp (Λ * Δt_g)
  have hq₁ : 1 ≤ q := Real.one_le_exp (mul_nonneg hΛ hΔt.le)
  have hq₀ : 0 ≤ q := zero_le_one.trans hq₁
  let B₁ : ℝ := Real.exp (Λ * ΔT) * (C₁ + M₂ * ΔT * Real.exp (Λ * ΔT) * C₀) * Δt_g ^ (p + 1)
  have hrec : ∀ m < n_g,
      ‖fderiv ℝ (φ^[m + 1]) x - fderiv ℝ (ψ^[m + 1]) x‖ ≤
        q * ‖fderiv ℝ (φ^[m]) x - fderiv ℝ (ψ^[m]) x‖ + B₁ := by
    intro m hm
    have hm_le : (m : ℝ) * Δt_g ≤ ΔT :=
      hΔT ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm.le) hΔt.le
    have hexp_m : Real.exp (Λ * ((m : ℝ) * Δt_g)) ≤ Real.exp (Λ * ΔT) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm_le hΛ)
    have htraj_m : ‖φ^[m] x - ψ^[m] x‖ ≤ (Real.exp (Λ * ΔT) * C₀) * ΔT * Δt_g ^ p := by
      refine (norm_iterate_sub_le hφ hΛ hC₀ hΔt.le rfl hDφ hLoc₀ x).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right hexp_m hC₀) hm_le
          (mul_nonneg (Nat.cast_nonneg m) hΔt.le) (by positivity)) (pow_nonneg hΔt.le p)
    rw [Function.iterate_succ', Function.iterate_succ',
      fderiv_comp x (hφ (φ^[m] x)) (differentiable_iterate_of_differentiable hφ m x),
      fderiv_comp x (hψ (ψ^[m] x)) (differentiable_iterate_of_differentiable hψ m x)]
    let Dm := fderiv ℝ (φ^[m]) x - fderiv ℝ (ψ^[m]) x
    have hsplit : (fderiv ℝ φ (φ^[m] x)).comp (fderiv ℝ (φ^[m]) x) -
        (fderiv ℝ ψ (ψ^[m] x)).comp (fderiv ℝ (ψ^[m]) x) =
        (fderiv ℝ φ (φ^[m] x)).comp Dm +
          (fderiv ℝ φ (φ^[m] x) - fderiv ℝ ψ (ψ^[m] x)).comp (fderiv ℝ (ψ^[m]) x) := by
      dsimp only [Dm]; rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel
    have hpiece1 : ‖(fderiv ℝ φ (φ^[m] x)).comp Dm‖ ≤ q * ‖Dm‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hDφ (φ^[m] x)) (norm_nonneg _))
    have hDψm_le : ‖fderiv ℝ (ψ^[m]) x‖ ≤ Real.exp (Λ * ΔT) := by
      refine (norm_fderiv_iterate_le_pow hψ hq₀ hDψ m x).trans ?_
      dsimp [q]; rwa [exp_pow_eq_exp_mul]
    have hdiff_D : ‖fderiv ℝ φ (φ^[m] x) - fderiv ℝ ψ (ψ^[m] x)‖ ≤
        (C₁ + M₂ * ΔT * Real.exp (Λ * ΔT) * C₀) * Δt_g ^ (p + 1) := by
      have hsplit2 : fderiv ℝ φ (φ^[m] x) - fderiv ℝ ψ (ψ^[m] x) =
          (fderiv ℝ φ (ψ^[m] x) - fderiv ℝ ψ (ψ^[m] x)) +
            (fderiv ℝ φ (φ^[m] x) - fderiv ℝ φ (ψ^[m] x)) := by abel
      rw [hsplit2]
      refine ((norm_add_le _ _).trans (add_le_add (hLoc₁ (ψ^[m] x))
        (hLipDφ (φ^[m] x) (ψ^[m] x)))).trans ?_
      refine (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left htraj_m (mul_nonneg hM₂ hΔt.le))).trans_eq ?_
      rw [pow_succ]; ring
    have hpiece2 :
        ‖(fderiv ℝ φ (φ^[m] x) - fderiv ℝ ψ (ψ^[m] x)).comp (fderiv ℝ (ψ^[m]) x)‖ ≤ B₁ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul hdiff_D hDψm_le (norm_nonneg _) (by positivity)).trans_eq (by ring))
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hpiece1 hpiece2)
  refine (affine_rec_le_mul_pow_of_le (u := fun m ↦ ‖fderiv ℝ (φ^[m]) x - fderiv ℝ (ψ^[m]) x‖)
    hq₁ (by positivity) (by simp) hrec le_rfl).trans_eq ?_
  dsimp [q, B₁]
  rw [exp_pow_eq_exp_mul, ← hΔT, pow_succ]
  have hexp2 : Real.exp (Λ * ΔT) * Real.exp (Λ * ΔT) = Real.exp (2 * Λ * ΔT) := by
    rw [← Real.exp_add]; ring_nf
  calc
    (n_g : ℝ) * Real.exp (Λ * ΔT) *
        (Real.exp (Λ * ΔT) * (C₁ + M₂ * ΔT * Real.exp (Λ * ΔT) * C₀) * (Δt_g ^ p * Δt_g))
        = (Real.exp (Λ * ΔT) * Real.exp (Λ * ΔT)) *
            (C₁ + M₂ * ΔT * Real.exp (Λ * ΔT) * C₀) * ((n_g : ℝ) * Δt_g) * Δt_g ^ p := by ring
    _ = (Real.exp (2 * Λ * ΔT) * (C₁ + M₂ * ΔT * Real.exp (Λ * ΔT) * C₀)) * ΔT * Δt_g ^ p := by
      rw [hexp2, ← hΔT]

/-- Substep $C^1$ integrator-to-slice Lipschitz accumulation theorem: if Fréchet differentiable
substep maps $\varphi, \psi : E \to E$ satisfy $\|D\varphi\|_\infty \le e^{\Lambda \Delta t_g}$,
$\|D\psi\|_\infty \le e^{\Lambda \Delta t_g}$, $M_2 \Delta t_g$-Lipschitz continuity of $D\varphi$,
pointwise truncation $\|\varphi - \psi\|_\infty \le C_0 \Delta t_g^{p + 1}$, and derivative
truncation $\|D\varphi - D\psi\|_\infty \le C_1 \Delta t_g^{p + 1}$ over $n_g \ge 1$ substeps of
size $\Delta t_g > 0$ ($\Delta T = n_g \Delta t_g$), then $\varphi^{[n_g]} - \psi^{[n_g]}$ is
Lipschitz with constant
$e^{2 \Lambda \Delta T} (C_1 + M_2 \Delta T e^{\Lambda \Delta T} C_0) \Delta T \Delta t_g^p$. -/
theorem norm_iterate_sub_lipschitz_of_fderiv {φ ψ : E → E}
    (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ)
    {Λ M₂ C₀ C₁ Δt_g ΔT : ℝ} {n_g p : ℕ}
    (hΛ : 0 ≤ Λ) (hM₂ : 0 ≤ M₂) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hΔt : 0 < Δt_g) (hn_g : 1 ≤ n_g) (hΔT : ΔT = (n_g : ℝ) * Δt_g)
    (hDφ : ∀ x : E, ‖fderiv ℝ φ x‖ ≤ Real.exp (Λ * Δt_g))
    (hDψ : ∀ x : E, ‖fderiv ℝ ψ x‖ ≤ Real.exp (Λ * Δt_g))
    (hLipDφ : ∀ x y : E, ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ M₂ * Δt_g * ‖x - y‖)
    (hLoc₀ : ∀ x : E, ‖φ x - ψ x‖ ≤ C₀ * Δt_g ^ (p + 1))
    (hLoc₁ : ∀ x : E, ‖fderiv ℝ φ x - fderiv ℝ ψ x‖ ≤ C₁ * Δt_g ^ (p + 1)) (x y : E) :
    ‖(φ^[n_g] x - ψ^[n_g] x) - (φ^[n_g] y - ψ^[n_g] y)‖ ≤
      (Real.exp (2 * Λ * ΔT) * (C₁ + M₂ * ΔT * Real.exp (Λ * ΔT) * C₀)) *
        ΔT * Δt_g ^ p * ‖x - y‖ := by
  have hdφ := differentiable_iterate_of_differentiable hφ n_g
  have hdψ := differentiable_iterate_of_differentiable hψ n_g
  refine norm_sub_le_of_fderiv_le (hdφ.sub hdψ) (fun z ↦ ?_) x y
  rw [fderiv_sub (hdφ z) (hdψ z)]
  exact norm_fderiv_iterate_sub_le hφ hψ hΛ hM₂ hC₀ hC₁ hΔt hn_g hΔT hDφ hDψ hLipDφ hLoc₀ hLoc₁ z

end SubstepLipschitzAccumulation

end NumericalAnalysis
