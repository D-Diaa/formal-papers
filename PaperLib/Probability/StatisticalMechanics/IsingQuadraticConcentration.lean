module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.StatisticalMechanics.DobrushinComparison
public import PaperLib.Probability.StatisticalMechanics.DobrushinLogSobolev
public import PaperLib.Probability.StatisticalMechanics.IsingAntiConcentration

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Quadratic Form and Score Concentration for Dobrushin Ising Models

Bernstein and sub-Gaussian moment-to-tail inequalities, symmetric matrix $\ell^2$ operator-norm
bounds, single-site Dirichlet energy estimates for quadratic forms and pseudo-likelihood score
functionals of finite Ising spin systems, and `@[megatheorem_corollary]` even-moment and
concentration inequalities derived from the discrete logarithmic Sobolev inequality under
Dobrushin's uniqueness condition (`ProbabilityTheory.ising_even_moment_le_of_discrete_logSobolev`).

## Main declarations

* Unmarked theorems (under standard Lean axioms):
  `ProbabilityTheory.matrix_l2Op_le_of_symm_row_sum`,
  `ProbabilityTheory.matrix_l2Op_le_frob`,
  `ProbabilityTheory.tail_le_of_even_moment_bernstein`,
  `ProbabilityTheory.tail_le_of_even_moment_subgaussian`,
  `ProbabilityTheory.ising_quad_dirichlet_le`,
  `ProbabilityTheory.ising_residual_quad_dirichlet_le`,
  `ProbabilityTheory.ising_score_dirichlet_le`.
* `@[megatheorem_corollary]` theorems:
  `ProbabilityTheory.ising_quadratic_even_moment_le`,
  `ProbabilityTheory.ising_quadratic_concentration`,
  `ProbabilityTheory.ising_score_even_moment_le`,
  `ProbabilityTheory.ising_score_concentration`,
  `ProbabilityTheory.ising_score_concentration_zero`.
-/

@[expose] public section

open Finset
open scoped BigOperators Matrix

namespace ProbabilityTheory

/-! ### 1. Matrix operator-norm bounds, moment-to-tail inequalities, and $L^p$ helpers -/

/-- Schur test $\ell^2$ operator-norm bound for a real symmetric matrix: if $A = A^{\mathsf T}$
satisfies $\sum_j |A_{i, j}| \le R$ for all $i$ with $R \ge 0$, then
$\|A v\|_2^2 \le R^2 \|v\|_2^2$ for every vector $v$. -/
theorem matrix_l2Op_le_of_symm_row_sum {V : Type*} [Fintype V] {A : Matrix V V ℝ} {R : ℝ}
    (hsymm : A.IsSymm) (hrow : ∀ i, ∑ j, |A i j| ≤ R) (hR : 0 ≤ R) (v : V → ℝ) :
    ∑ i, (∑ j, A i j * v j) ^ 2 ≤ R ^ 2 * ∑ j, v j ^ 2 := by
  have hrow_sq (i : V) : (∑ j, A i j * v j) ^ 2 ≤ R * ∑ j, |A i j| * v j ^ 2 := by
    have habs : (∑ j, A i j * v j) ^ 2 ≤ (∑ j, |A i j| * |v j|) ^ 2 := by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun j _ ↦ abs_mul _ _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun j ↦ Real.sqrt |A i j|)
      (fun j ↦ Real.sqrt |A i j| * |v j|)
    have hlhs : ∑ j, Real.sqrt |A i j| * (Real.sqrt |A i j| * |v j|) = ∑ j, |A i j| * |v j| :=
      sum_congr rfl fun j _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have hrhs1 : ∑ j, Real.sqrt |A i j| ^ 2 = ∑ j, |A i j| :=
      sum_congr rfl fun j _ ↦ Real.sq_sqrt (abs_nonneg _)
    have hrhs2 : ∑ j, (Real.sqrt |A i j| * |v j|) ^ 2 = ∑ j, |A i j| * v j ^ 2 :=
      sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    rw [hlhs, hrhs1, hrhs2] at hcs
    exact habs.trans <| hcs.trans <| mul_le_mul_of_nonneg_right (hrow i)
      (sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
  calc ∑ i, (∑ j, A i j * v j) ^ 2
      ≤ ∑ i, R * ∑ j, |A i j| * v j ^ 2 := sum_le_sum fun i _ ↦ hrow_sq i
    _ = R * ∑ j, (∑ i, |A j i|) * v j ^ 2 := by
        rw [← mul_sum, sum_comm]; congr 1
        refine sum_congr rfl fun j _ ↦ ?_
        rw [sum_mul]; exact sum_congr rfl fun i _ ↦ by rw [hsymm.apply j i]
    _ ≤ R * ∑ j, R * v j ^ 2 := mul_le_mul_of_nonneg_left
        (sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hrow j) (sq_nonneg _)) hR
    _ = R ^ 2 * ∑ j, v j ^ 2 := by rw [← mul_sum]; ring

/-- Frobenius bound on the $\ell^2$ operator norm of any real matrix:
$\|A v\|_2^2 \le \|A\|_F^2 \|v\|_2^2$. -/
theorem matrix_l2Op_le_frob {V : Type*} [Fintype V] (A : Matrix V V ℝ) (v : V → ℝ) :
    ∑ i, (∑ j, A i j * v j) ^ 2 ≤ (∑ i, ∑ j, (A i j) ^ 2) * ∑ j, v j ^ 2 := by
  rw [sum_mul]
  exact sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq univ (fun j ↦ A i j) v

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    norm_num at h1 ⊢; linarith
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma tail_le_of_threshold_moment {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ_nn : ∀ ω, 0 ≤ μ ω) (hμ_sum : ∑ ω, μ ω = 1) {X : Ω → ℝ} {u t : ℝ} (hu : 0 ≤ u)
    (ht : 0 ≤ t) (ht_pos : 1 ≤ t → 0 < u)
    (hbound : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ t →
      (∑ ω, μ ω * (X ω) ^ (2 * p)) ^ (1 / (2 * p : ℝ)) ≤ u / Real.exp 1) :
    ∑ ω ∈ Finset.univ.filter (fun ω ↦ u ≤ |X ω|), μ ω ≤ 2 * Real.exp (-t / 2) := by
  by_cases ht1 : t < 1
  · have hle1 : ∑ ω ∈ univ.filter (fun ω ↦ u ≤ |X ω|), μ ω ≤ 1 :=
      (sum_le_univ_sum_of_nonneg hμ_nn).trans_eq hμ_sum
    have hexp : Real.exp (t / 2) ≤ 2 :=
      (Real.exp_le_exp.mpr (by linarith : t / 2 ≤ 1 / 2)).trans exp_half_le_two
    have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-t / 2)).le
    rw [← Real.exp_add, show t / 2 + -t / 2 = 0 by ring, Real.exp_zero] at hmul
    exact hle1.trans hmul
  · push Not at ht1
    have hu_pos : 0 < u := ht_pos ht1
    set p : ℕ := Nat.floor t
    have hp1 : 1 ≤ p := Nat.le_floor (by simpa using ht1)
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hp1)
    have hp_le : (p : ℝ) ≤ t := Nat.floor_le ht
    have ht_le_2p : t ≤ 2 * (p : ℝ) := by
      have hlt : t < (p : ℝ) + 1 := Nat.lt_floor_add_one t
      have hp_ge1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp1
      linarith
    have hmom_p := hbound p hp1 hp_le
    have hS_nn : 0 ≤ ∑ ω, μ ω * (X ω) ^ (2 * p) :=
      sum_nonneg fun ω _ ↦ mul_nonneg (hμ_nn ω) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) p)
    have hS_le : ∑ ω, μ ω * (X ω) ^ (2 * p) ≤ (u / Real.exp 1) ^ (2 * p) := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hS_nn _) hmom_p
        (by positivity : (0 : ℝ) ≤ (2 * p : ℕ))
      rw [← Real.rpow_mul hS_nn,
        show (1 / (2 * (p : ℝ))) * ((2 * p : ℕ) : ℝ) = 1 by push_cast; field_simp [hp_pos.ne'],
        Real.rpow_one, Real.rpow_natCast] at hpow
      exact hpow
    have hmarkov : u ^ (2 * p) * ∑ ω ∈ univ.filter (fun ω ↦ u ≤ |X ω|), μ ω ≤
        ∑ ω, μ ω * (X ω) ^ (2 * p) := by
      rw [mul_sum]
      refine (sum_le_sum fun ω hω ↦ ?_).trans
        (sum_le_univ_sum_of_nonneg fun ω ↦
          mul_nonneg (hμ_nn ω) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) p))
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hμ_nn ω)
      simpa only [pow_mul, sq_abs] using pow_le_pow_left₀ hu (mem_filter.mp hω).2 (2 * p)
    have hrhs_eq : (u / Real.exp 1) ^ (2 * p) = u ^ (2 * p) * Real.exp (-(2 * (p : ℝ))) := by
      rw [div_pow, div_eq_mul_inv, ← Real.exp_nat_mul, mul_one, ← Real.exp_neg]; push_cast; rfl
    have htail_le : ∑ ω ∈ univ.filter (fun ω ↦ u ≤ |X ω|), μ ω ≤ Real.exp (-(2 * (p : ℝ))) :=
      le_of_mul_le_mul_left (hmarkov.trans (hS_le.trans_eq hrhs_eq)) (pow_pos hu_pos (2 * p))
    have hexp_mono : Real.exp (-(2 * (p : ℝ))) ≤ Real.exp (-t / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith [Real.exp_pos (-t / 2)]

/-- Bernstein-type tail inequality from mixed sub-Gaussian / sub-exponential even-moment growth:
if $(\mathbb{E}_\mu[X^{2p}])^{1/(2p)} \le \sigma \sqrt{p} + b p$ for all integers $p \ge 1$
with $\sigma, b > 0$, then for every $u \ge 0$,
$\mu(\{\omega : |X(\omega)| \ge u\}) \le
2 \exp\bigl(-(8 e^2)^{-1} \min(u^2 / \sigma^2, u / b)\bigr)$. -/
theorem tail_le_of_even_moment_bernstein {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ_nn : ∀ ω, 0 ≤ μ ω) (hμ_sum : ∑ ω, μ ω = 1) {X : Ω → ℝ} {σ b : ℝ}
    (hσ : 0 < σ) (hb : 0 < b)
    (hmom : ∀ p : ℕ, 1 ≤ p →
      (∑ ω, μ ω * (X ω) ^ (2 * p)) ^ (1 / (2 * p : ℝ)) ≤ σ * Real.sqrt (p : ℝ) + b * (p : ℝ))
    {u : ℝ} (hu : 0 ≤ u) :
    ∑ ω ∈ Finset.univ.filter (fun ω ↦ u ≤ |X ω|), μ ω ≤
      2 * Real.exp (-(1 / (8 * Real.exp 2)) * min (u ^ 2 / σ ^ 2) (u / b)) := by
  set t : ℝ := min (u ^ 2 / (4 * Real.exp 2 * σ ^ 2)) (u / (2 * Real.exp 1 * b))
  have ht_nn : 0 ≤ t := le_min (by positivity) (by positivity)
  have ht_pos : 1 ≤ t → 0 < u := fun ht1 ↦ by
    rcases hu.eq_or_lt with rfl | hpos
    · simp only [t, zero_div] at ht1; norm_num at ht1
    · exact hpos
  have hstep : ∑ ω ∈ univ.filter (fun ω ↦ u ≤ |X ω|), μ ω ≤ 2 * Real.exp (-t / 2) := by
    refine tail_le_of_threshold_moment hμ_nn hμ_sum hu ht_nn ht_pos fun p hp hpt ↦ ?_
    refine (hmom p hp).trans ?_
    have h1 : σ * Real.sqrt (p : ℝ) ≤ u / (2 * Real.exp 1) := by
      have hp1 : (p : ℝ) ≤ u ^ 2 / (4 * Real.exp 2 * σ ^ 2) := hpt.trans (min_le_left _ _)
      have hsq : (σ * Real.sqrt (p : ℝ)) ^ 2 ≤ (u / (2 * Real.exp 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p), div_pow, mul_pow, ← Real.exp_nat_mul,
          show ((2 : ℕ) : ℝ) * 1 = 2 by norm_num]
        have hmul := mul_le_mul_of_nonneg_left hp1 (sq_nonneg σ)
        refine hmul.trans_eq ?_
        field_simp [hσ.ne', (Real.exp_pos 2).ne']; ring
      nlinarith [mul_nonneg hσ.le (Real.sqrt_nonneg (p : ℝ)),
        div_nonneg hu (by positivity : 0 ≤ 2 * Real.exp 1)]
    have h2 : b * (p : ℝ) ≤ u / (2 * Real.exp 1) := by
      have hp2 : (p : ℝ) ≤ u / (2 * Real.exp 1 * b) := hpt.trans (min_le_right _ _)
      exact (mul_le_mul_of_nonneg_left hp2 hb.le).trans_eq (by
        field_simp [hb.ne', (Real.exp_pos 1).ne'])
    calc σ * Real.sqrt (p : ℝ) + b * (p : ℝ)
        ≤ u / (2 * Real.exp 1) + u / (2 * Real.exp 1) := add_le_add h1 h2
      _ = u / Real.exp 1 := by ring
  refine hstep.trans <| mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hbranch1 : (1 / (8 * Real.exp 2)) * (u ^ 2 / σ ^ 2) =
      (u ^ 2 / (4 * Real.exp 2 * σ ^ 2)) / 2 := by
    field_simp [(Real.exp_pos 2).ne', hσ.ne']; ring
  have hbranch2 : (1 / (8 * Real.exp 2)) * (u / b) ≤ (u / (2 * Real.exp 1 * b)) / 2 := by
    rw [he2]
    have he_sq : Real.exp 1 ≤ Real.exp 1 * Real.exp 1 :=
      le_mul_of_one_le_left (Real.exp_pos 1).le he1
    have hden : 4 * Real.exp 1 * b ≤ 8 * (Real.exp 1 * Real.exp 1) * b := by nlinarith [hb]
    have hdiv := div_le_div_of_nonneg_left hu (by positivity : 0 < 4 * Real.exp 1 * b) hden
    convert hdiv using 1 <;> field_simp [(Real.exp_pos 1).ne', hb.ne']; ring
  have hmin : (1 / (8 * Real.exp 2)) * min (u ^ 2 / σ ^ 2) (u / b) ≤ t / 2 := by
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 1 / (8 * Real.exp 2))]
    rcases le_total (u ^ 2 / (4 * Real.exp 2 * σ ^ 2)) (u / (2 * Real.exp 1 * b)) with hle | hle
    · rw [show t = u ^ 2 / (4 * Real.exp 2 * σ ^ 2) from min_eq_left hle]
      exact (min_le_left _ _).trans hbranch1.le
    · rw [show t = u / (2 * Real.exp 1 * b) from min_eq_right hle]
      exact (min_le_right _ _).trans hbranch2
  linarith

/-- Sub-Gaussian tail inequality from square-root even-moment growth:
if $(\mathbb{E}_\mu[X^{2p}])^{1/(2p)} \le \sigma \sqrt{p}$ for all integers $p \ge 1$ with
$\sigma > 0$, then for every $u \ge 0$,
$\mu(\{\omega : |X(\omega)| \ge u\}) \le 2 \exp\bigl(-(2 e^2)^{-1} u^2 / \sigma^2\bigr)$. -/
theorem tail_le_of_even_moment_subgaussian {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ_nn : ∀ ω, 0 ≤ μ ω) (hμ_sum : ∑ ω, μ ω = 1) {X : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hmom : ∀ p : ℕ, 1 ≤ p →
      (∑ ω, μ ω * (X ω) ^ (2 * p)) ^ (1 / (2 * p : ℝ)) ≤ σ * Real.sqrt (p : ℝ))
    {u : ℝ} (hu : 0 ≤ u) :
    ∑ ω ∈ Finset.univ.filter (fun ω ↦ u ≤ |X ω|), μ ω ≤
      2 * Real.exp (-(1 / (2 * Real.exp 2)) * (u ^ 2 / σ ^ 2)) := by
  set t : ℝ := u ^ 2 / (Real.exp 2 * σ ^ 2)
  have ht_nn : 0 ≤ t := by positivity
  have ht_pos : 1 ≤ t → 0 < u := fun ht1 ↦ by
    rcases hu.eq_or_lt with rfl | hpos
    · simp only [t, zero_pow two_ne_zero, zero_div] at ht1; linarith
    · exact hpos
  refine (tail_le_of_threshold_moment hμ_nn hμ_sum hu ht_nn ht_pos fun p hp hpt ↦ ?_).trans_eq ?_
  · refine (hmom p hp).trans ?_
    have hsq : (σ * Real.sqrt (p : ℝ)) ^ 2 ≤ (u / Real.exp 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p), div_pow, ← Real.exp_nat_mul,
        show ((2 : ℕ) : ℝ) * 1 = 2 by norm_num]
      exact (mul_le_mul_of_nonneg_left hpt (sq_nonneg σ)).trans_eq
        (by dsimp only [t]; field_simp [hσ.ne', (Real.exp_pos 2).ne'])
    nlinarith [mul_nonneg hσ.le (Real.sqrt_nonneg (p : ℝ)),
      div_nonneg hu (Real.exp_pos 1).le]
  · congr 2; dsimp only [t]; field_simp [(Real.exp_pos 2).ne', hσ.ne']

private lemma le_add_sqrt_of_sq_le {x a b : ℝ} (ha : 0 ≤ a)
    (h : x ^ 2 ≤ a * x + b) : x ≤ a + Real.sqrt b := by
  by_cases hxa : x ≤ a
  · linarith [Real.sqrt_nonneg b]
  · have h1 : (x - a) ^ 2 ≤ b := by nlinarith
    have h2 : x - a ≤ Real.sqrt b := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ x - a)]
      exact Real.sqrt_le_sqrt h1
    linarith

private lemma lpNorm_add_le {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    {f g : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) (hg : ∀ ω, 0 ≤ g ω) {p : ℕ} (hp : 1 ≤ p) :
    (∑ ω, μ ω * (f ω + g ω) ^ p) ^ (1 / (p : ℝ)) ≤
      (∑ ω, μ ω * f ω ^ p) ^ (1 / (p : ℝ)) + (∑ ω, μ ω * g ω ^ p) ^ (1 / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hp)
  have hterm (x : Ω → ℝ) (hx : ∀ ω, 0 ≤ x ω) (ω : Ω) :
      ((μ ω) ^ (1 / (p : ℝ)) * x ω) ^ (p : ℝ) = μ ω * x ω ^ p := by
    rw [Real.mul_rpow (Real.rpow_nonneg (hμ ω) _) (hx ω), ← Real.rpow_mul (hμ ω),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one, Real.rpow_natCast]
  have hmink := Real.Lp_add_le_of_nonneg (s := univ) (p := (p : ℝ))
    (f := fun ω ↦ (μ ω) ^ (1 / (p : ℝ)) * f ω) (g := fun ω ↦ (μ ω) ^ (1 / (p : ℝ)) * g ω)
    (Nat.one_le_cast.mpr hp)
    (fun ω _ ↦ mul_nonneg (Real.rpow_nonneg (hμ ω) _) (hf ω))
    (fun ω _ ↦ mul_nonneg (Real.rpow_nonneg (hμ ω) _) (hg ω))
  have hfg_eq : ∑ ω, (μ ω ^ (1 / (p : ℝ)) * f ω + μ ω ^ (1 / (p : ℝ)) * g ω) ^ (p : ℝ) =
      ∑ ω, μ ω * (f ω + g ω) ^ p :=
    sum_congr rfl fun ω _ ↦ by
      rw [← mul_add, hterm (fun ω ↦ f ω + g ω) (fun ω ↦ add_nonneg (hf ω) (hg ω)) ω]
  have hf_eq : ∑ ω, (μ ω ^ (1 / (p : ℝ)) * f ω) ^ (p : ℝ) = ∑ ω, μ ω * f ω ^ p :=
    sum_congr rfl fun ω _ ↦ hterm f hf ω
  have hg_eq : ∑ ω, (μ ω ^ (1 / (p : ℝ)) * g ω) ^ (p : ℝ) = ∑ ω, μ ω * g ω ^ p :=
    sum_congr rfl fun ω _ ↦ hterm g hg ω
  rwa [hfg_eq, hf_eq, hg_eq] at hmink

private lemma lpNorm_smul {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    {c : ℝ} (hc : 0 ≤ c) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) {p : ℕ} (hp : 1 ≤ p) :
    (∑ ω, μ ω * (c * f ω) ^ p) ^ (1 / (p : ℝ)) =
      c * (∑ ω, μ ω * f ω ^ p) ^ (1 / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hp)
  rw [show ∑ ω, μ ω * (c * f ω) ^ p = c ^ p * ∑ ω, μ ω * f ω ^ p by
        rw [mul_sum]; exact sum_congr rfl fun ω _ ↦ by rw [mul_pow]; ring,
    Real.mul_rpow (pow_nonneg hc p)
      (sum_nonneg fun ω _ ↦ mul_nonneg (hμ ω) (pow_nonneg (hf ω) p)),
    ← Real.rpow_natCast, ← Real.rpow_mul hc, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

private lemma lpNorm_const {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ_sum : ∑ ω, μ ω = 1)
    {c : ℝ} (hc : 0 ≤ c) {p : ℕ} (hp : 1 ≤ p) :
    (∑ ω, μ ω * c ^ p) ^ (1 / (p : ℝ)) = c := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hp)
  rw [← sum_mul, hμ_sum, one_mul, ← Real.rpow_natCast, ← Real.rpow_mul hc,
    mul_one_div_cancel hp_pos.ne', Real.rpow_one]

private lemma lpNorm_mono {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    {f g : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) (hfg : ∀ ω, f ω ≤ g ω) {p : ℕ} :
    (∑ ω, μ ω * f ω ^ p) ^ (1 / (p : ℝ)) ≤ (∑ ω, μ ω * g ω ^ p) ^ (1 / (p : ℝ)) :=
  Real.rpow_le_rpow (sum_nonneg fun ω _ ↦ mul_nonneg (hμ ω) (pow_nonneg (hf ω) p))
    (sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hf ω) (hfg ω) p) (hμ ω))
    (by positivity)

private lemma lpNorm_p_le_two_mul {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ_nn : ∀ ω, 0 ≤ μ ω) (hμ_sum : ∑ ω, μ ω = 1) (g : Ω → ℝ) {p : ℕ} (hp : 1 ≤ p) :
    (∑ ω, μ ω * |g ω| ^ p) ^ (1 / (p : ℝ)) ≤
      (∑ ω, μ ω * (g ω) ^ (2 * p)) ^ (1 / (2 * p : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hp)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun ω ↦ Real.sqrt (μ ω))
    (fun ω ↦ Real.sqrt (μ ω) * |g ω| ^ p)
  have hlhs : ∑ ω, Real.sqrt (μ ω) * (Real.sqrt (μ ω) * |g ω| ^ p) =
      ∑ ω, μ ω * |g ω| ^ p :=
    sum_congr rfl fun ω _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hμ_nn ω)]
  have hr1 : ∑ ω, Real.sqrt (μ ω) ^ 2 = 1 :=
    (sum_congr rfl fun ω _ ↦ Real.sq_sqrt (hμ_nn ω)).trans hμ_sum
  have hr2 : ∑ ω, (Real.sqrt (μ ω) * |g ω| ^ p) ^ 2 = ∑ ω, μ ω * (g ω) ^ (2 * p) :=
    sum_congr rfl fun ω _ ↦ by
      rw [mul_pow, Real.sq_sqrt (hμ_nn ω), ← pow_mul, mul_comm p 2, pow_mul, sq_abs, ← pow_mul]
  rw [hlhs, hr1, one_mul, hr2] at hcs
  have hnn : 0 ≤ ∑ ω, μ ω * |g ω| ^ p :=
    sum_nonneg fun ω _ ↦ mul_nonneg (hμ_nn ω) (pow_nonneg (abs_nonneg _) p)
  have hpow := Real.rpow_le_rpow (sq_nonneg _) hcs (by positivity : (0 : ℝ) ≤ 1 / (2 * p : ℝ))
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hnn,
    show ((2 : ℕ) : ℝ) * (1 / (2 * (p : ℝ))) = 1 / (p : ℝ) by push_cast; field_simp [hp_pos.ne']]
    at hpow

private lemma abs_tanh_sub_le (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  have hd (t : ℝ) : HasDerivAt Real.tanh ((Real.cosh t)⁻¹ ^ 2) t := by
    have h := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
    rw [show Real.sinh / Real.cosh = Real.tanh from
      funext fun u ↦ (Real.tanh_eq_sinh_div_cosh u).symm] at h
    exact h.congr_deriv (by
      field_simp [(Real.cosh_pos t).ne']; linarith [Real.cosh_sq_sub_sinh_sq t])
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this y x (le_of_not_ge hxy)
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun t ↦ (Real.cosh t)⁻¹ ^ 2) hlt
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) fun t _ ↦ hd t
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hc
    rw [abs_sub_comm, abs_sub_comm x y,
      show Real.tanh y - Real.tanh x = (Real.cosh c)⁻¹ ^ 2 * (y - x) by linarith,
      abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (sub_pos.mpr hlt)]
    exact mul_le_of_le_one_left (sub_pos.mpr hlt).le (by
      nlinarith [inv_le_one_of_one_le₀ (Real.one_le_cosh c), inv_nonneg.mpr (Real.cosh_pos c).le])

private lemma sum_sq_le_sq_sum_abs {V : Type*} [Fintype V] (a : V → ℝ) :
    ∑ j, a j ^ 2 ≤ (∑ j, |a j|) ^ 2 := by
  calc ∑ j, a j ^ 2 = ∑ j, |a j| * |a j| := sum_congr rfl fun j _ ↦ by rw [← sq, sq_abs]
    _ ≤ ∑ j, (∑ k, |a k|) * |a j| := sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (single_le_sum (fun k _ ↦ abs_nonneg (a k)) (mem_univ j))
          (abs_nonneg _)
    _ = (∑ j, |a j|) ^ 2 := by rw [← mul_sum, sq]

private lemma self_bounding_even_moment_le {V : Type*} [Fintype V] [DecidableEq V]
    {μ : (V → Bool) → ℝ} (hμ_nn : ∀ σ, 0 ≤ μ σ) (hμ_sum : ∑ σ, μ σ = 1)
    {g : (V → Bool) → ℝ} {E_bd A_c B_c K : ℝ}
    (hE_bd : ∑ σ, μ σ * g σ ≤ E_bd) (hE_nn : 0 ≤ E_bd) (hA_nn : 0 ≤ A_c) (hB_nn : 0 ≤ B_c)
    (hK_nn : 0 ≤ K)
    (hdir : ∀ σ, ∑ k, (g σ - g (isingFlipSite σ k)) ^ 2 ≤ A_c * (g σ + B_c))
    {p : ℕ} (hp : 1 ≤ p)
    (hAS : let f : (V → Bool) → ℝ := fun σ ↦ g σ - ∑ τ, μ τ * g τ
      (∑ σ, μ σ * (f σ) ^ (2 * p)) ^ (1 / (p : ℝ)) ≤
        K * (p : ℝ) * (∑ σ, μ σ *
          (∑ k, (f σ - f (isingFlipSite σ k)) ^ 2) ^ p) ^ (1 / (p : ℝ))) :
    (∑ σ, μ σ * (g σ - ∑ τ, μ τ * g τ) ^ (2 * p)) ^ (1 / (2 * p : ℝ)) ≤
      K * A_c * (p : ℝ) + Real.sqrt (K * A_c * (E_bd + B_c) * (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hp)
  set Eg : ℝ := ∑ τ, μ τ * g τ
  let f : (V → Bool) → ℝ := fun σ ↦ g σ - Eg
  set x : ℝ := (∑ σ, μ σ * (f σ) ^ (2 * p)) ^ (1 / (2 * p : ℝ))
  have hS_nn : 0 ≤ ∑ σ, μ σ * (f σ) ^ (2 * p) :=
    sum_nonneg fun σ _ ↦ mul_nonneg (hμ_nn σ) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) p)
  have hx_nn : 0 ≤ x := Real.rpow_nonneg hS_nn _
  have hx_sq : x ^ 2 = (∑ σ, μ σ * (f σ) ^ (2 * p)) ^ (1 / (p : ℝ)) := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS_nn,
      show (1 / (2 * (p : ℝ))) * ((2 : ℕ) : ℝ) = 1 / (p : ℝ) by push_cast; field_simp [hp_pos.ne']]
  have hdir_f (σ : V → Bool) :
      ∑ k, (f σ - f (isingFlipSite σ k)) ^ 2 ≤ A_c * (|f σ| + (E_bd + B_c)) := by
    have heq : ∑ k, (f σ - f (isingFlipSite σ k)) ^ 2 =
        ∑ k, (g σ - g (isingFlipSite σ k)) ^ 2 :=
      sum_congr rfl fun k _ ↦ by dsimp only [f]; ring
    rw [heq]
    refine (hdir σ).trans (mul_le_mul_of_nonneg_left ?_ hA_nn)
    have : g σ = f σ + Eg := by dsimp only [f]; ring
    linarith [le_abs_self (f σ), hE_bd]
  have hlp : (∑ σ, μ σ * (∑ k, (f σ - f (isingFlipSite σ k)) ^ 2) ^ p) ^ (1 / (p : ℝ)) ≤
      A_c * (x + (E_bd + B_c)) := by
    calc (∑ σ, μ σ * (∑ k, (f σ - f (isingFlipSite σ k)) ^ 2) ^ p) ^ (1 / (p : ℝ))
        ≤ (∑ σ, μ σ * (A_c * (|f σ| + (E_bd + B_c))) ^ p) ^ (1 / (p : ℝ)) :=
            lpNorm_mono hμ_nn (fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) hdir_f
      _ = A_c * (∑ σ, μ σ * (|f σ| + (E_bd + B_c)) ^ p) ^ (1 / (p : ℝ)) :=
            lpNorm_smul hμ_nn hA_nn (fun σ ↦ add_nonneg (abs_nonneg _) (add_nonneg hE_nn hB_nn)) hp
      _ ≤ A_c * ((∑ σ, μ σ * |f σ| ^ p) ^ (1 / (p : ℝ)) +
            (∑ σ, μ σ * (E_bd + B_c) ^ p) ^ (1 / (p : ℝ))) :=
            mul_le_mul_of_nonneg_left (lpNorm_add_le hμ_nn (fun _ ↦ abs_nonneg _)
              (fun _ ↦ add_nonneg hE_nn hB_nn) hp) hA_nn
      _ ≤ A_c * (x + (E_bd + B_c)) := by
            rw [lpNorm_const hμ_sum (add_nonneg hE_nn hB_nn) hp]
            exact mul_le_mul_of_nonneg_left
              (add_le_add (lpNorm_p_le_two_mul hμ_nn hμ_sum f hp) le_rfl) hA_nn
  have hquad : x ^ 2 ≤ (K * A_c * (p : ℝ)) * x + K * A_c * (E_bd + B_c) * (p : ℝ) := by
    rw [hx_sq]
    exact (hAS.trans (mul_le_mul_of_nonneg_left hlp (by positivity))).trans_eq (by ring)
  exact le_add_sqrt_of_sq_le (by positivity) hquad

/-! ### 2. Unmarked Ising expectation and single-site Dirichlet energy bounds -/

private lemma ising_sum_mul_residual_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} (hJ_symm : J.IsSymm) (hJ_diag : ∀ i, J i i = 0) (h : V → ℝ)
    (i : V) {w : (V → Bool) → ℝ} (hw : ∀ σ u, w (Function.update σ i u) = w σ) :
    ∑ σ : V → Bool, isingGibbsVec 1 J h σ *
        (w σ * (isingSpin (σ i) - Real.tanh (isingLocalField J h i σ))) = 0 := by
  set μ := isingGibbsVec 1 J h
  have hμ_pos : ∀ σ, 0 < μ σ := isingGibbsVec_pos 1 J h
  let φ : (V → Bool) → ℝ := fun σ ↦ w σ * (isingSpin (σ i) - Real.tanh (isingLocalField J h i σ))
  have hinv : ∑ σ, μ σ * (heatBathSite μ i *ᵥ φ) σ = ∑ σ, μ σ * φ σ := by
    have h1 := l2Inner_mulVec_eq (isReversibleMeasure_heatBathSite μ i) (fun _ ↦ 1) φ
    have hrow (σ : V → Bool) : (heatBathSite μ i *ᵥ fun _ ↦ 1) σ = 1 := by
      rw [heatBathSite_mulVec]; simpa only [mul_one] using sum_siteCondDist hμ_pos i σ
    simpa only [l2Inner_def, hrow, one_mul] using h1.symm
  rw [← hinv]
  refine sum_eq_zero fun σ _ ↦ mul_eq_zero_of_right _ ?_
  rw [heatBathSite_mulVec]
  have hcond : ∑ u : Bool, siteCondDist μ i σ u *
      (isingSpin u - Real.tanh (isingLocalField J h i σ)) = 0 := by
    rw [show ∑ u : Bool, siteCondDist μ i σ u *
          (isingSpin u - Real.tanh (isingLocalField J h i σ)) =
        (∑ u : Bool, siteCondDist μ i σ u * isingSpin u) -
          (∑ u : Bool, siteCondDist μ i σ u) * Real.tanh (isingLocalField J h i σ) by
        simp only [mul_sub, sum_sub_distrib, sum_mul],
      ising_cond_expect_spin_eq_tanh hJ_symm (hJ_diag i) h σ, sum_siteCondDist hμ_pos i σ,
      one_mul, sub_self]
  calc ∑ u : Bool, siteCondDist μ i σ u * φ (Function.update σ i u)
      = w σ * ∑ u : Bool, siteCondDist μ i σ u *
          (isingSpin u - Real.tanh (isingLocalField J h i σ)) := by
        rw [mul_sum]; refine sum_congr rfl fun u _ ↦ ?_
        simp only [φ, hw σ u, Function.update_self, isingLocalField_update_self (hJ_diag i)]; ring
    _ = 0 := by rw [hcond, mul_zero]

private lemma ising_quad_expect_le {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} (hJ_symm : J.IsSymm) (hJ_diag : ∀ i, J i i = 0) (h : V → ℝ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hJ_row : ∀ i, ∑ j, |J i j| ≤ α)
    (A : Matrix V V ℝ) (b : V → ℝ) :
    let μ := isingGibbsVec 1 J h
    let v : (V → Bool) → V → ℝ := fun σ i ↦ ∑ j, A i j * isingSpin (σ j) + b i
    let Q : (V → Bool) → ℝ := fun σ ↦ ∑ i, (v σ i) ^ 2
    let μ_v : V → ℝ := fun i ↦ ∑ σ, μ σ * v σ i
    ∑ σ, μ σ * Q σ ≤ (1 - α)⁻¹ * ((∑ i, ∑ j, (A i j) ^ 2) + ∑ i, (μ_v i) ^ 2) := by
  intro μ v Q μ_v
  have hμ1 : ∑ σ, μ σ = 1 := sum_isingGibbsVec_eq_one 1 J h
  have h1m : 0 < 1 - α := sub_pos.mpr hα1
  have hinv_ge1 : 1 ≤ (1 - α)⁻¹ := (one_le_inv₀ h1m).mpr (by linarith)
  have hswap : ∑ σ, μ σ * Q σ = ∑ i, ∑ σ, μ σ * (v σ i) ^ 2 := by
    simp only [Q, mul_sum]; exact sum_comm
  rw [hswap, mul_add, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  have hvar := ising_linear_variance_le hJ_symm hJ_diag h hα1 hJ_row (fun j ↦ A i j)
  let l : (V → Bool) → ℝ := fun σ ↦ ∑ j, A i j * isingSpin (σ j)
  have hshift : (∑ σ, μ σ * (v σ i) ^ 2) - (μ_v i) ^ 2 =
      (∑ σ, μ σ * (l σ) ^ 2) - (∑ σ, μ σ * l σ) ^ 2 := by
    have hmv : μ_v i = (∑ σ, μ σ * l σ) + b i := by
      simp only [μ_v, v, l, mul_add, sum_add_distrib, ← sum_mul, hμ1, one_mul]
    have hsqv : ∑ σ, μ σ * (v σ i) ^ 2 =
        (∑ σ, μ σ * (l σ) ^ 2) + 2 * b i * (∑ σ, μ σ * l σ) + b i ^ 2 := by
      calc ∑ σ, μ σ * (l σ + b i) ^ 2
          = (∑ σ, μ σ * (l σ) ^ 2) + (∑ σ, μ σ * (2 * b i * l σ)) +
              ∑ σ, μ σ * b i ^ 2 := by
            simp only [← sum_add_distrib]; exact sum_congr rfl fun σ _ ↦ by ring
        _ = (∑ σ, μ σ * (l σ) ^ 2) + 2 * b i * (∑ σ, μ σ * l σ) + b i ^ 2 := by
            rw [← sum_mul, hμ1, one_mul, show ∑ σ, μ σ * (2 * b i * l σ) =
              2 * b i * ∑ σ, μ σ * l σ by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring]
    rw [hsqv, hmv]; ring
  have hmv_le : (μ_v i) ^ 2 ≤ (1 - α)⁻¹ * (μ_v i) ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) hinv_ge1
  linarith

private lemma ising_residual_quad_expect_le {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} (hJ_symm : J.IsSymm) (hJ_diag : ∀ i, J i i = 0) (h : V → ℝ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hJ_row : ∀ i, ∑ j, |J i j| ≤ α)
    (A : Matrix V V ℝ) :
    let μ := isingGibbsVec 1 J h
    let r : (V → Bool) → V → ℝ :=
      fun σ i ↦ isingSpin (σ i) - Real.tanh (isingLocalField J h i σ)
    let W : (V → Bool) → ℝ := fun σ ↦ ∑ k, (∑ i, A k i * r σ i) ^ 2
    ∑ σ, μ σ * W σ ≤ 2 * (1 - α)⁻¹ * (1 + α ^ 2) * ∑ k, ∑ i, (A k i) ^ 2 := by
  intro μ r W
  set Jabs : Matrix V V ℝ := Matrix.of fun m i ↦ |J m i|
  have hJabs_symm : Jabs.IsSymm := by
    ext i j; simp only [Jabs, Matrix.transpose_apply, Matrix.of_apply, hJ_symm.apply j i]
  have hJabs_row (i : V) : ∑ j, |Jabs i j| ≤ α := by
    simpa only [Jabs, Matrix.of_apply, abs_abs] using hJ_row i
  have hswap : ∑ σ, μ σ * W σ = ∑ k, ∑ σ, μ σ * (∑ i, A k i * r σ i) ^ 2 := by
    simp only [W, mul_sum]; exact sum_comm
  rw [hswap, mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  by_cases hV : Nonempty V
  · set a : V → ℝ := fun i ↦ A k i
    let g : (V → Bool) → ℝ := fun σ ↦ ∑ i, a i * r σ i
    have hμ_prob := isProbDist_isingGibbsVec 1 J h
    have hμ_pos := isingGibbsVec_pos 1 J h
    have hg_mean : ∑ σ, μ σ * g σ = 0 := by
      rw [show ∑ σ, μ σ * g σ = ∑ i, a i * ∑ σ, μ σ * (1 * r σ i) by
        simp only [g, one_mul, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring]
      refine sum_eq_zero fun i _ ↦ ?_
      rw [ising_sum_mul_residual_eq_zero hJ_symm hJ_diag h i (fun _ _ ↦ rfl), mul_zero]
    have hosc (m : V) : finSiteOsc g m ≤ 2 * (|a m| + ∑ i, |J m i| * |a i|) := by
      refine finSiteOsc_le_of_forall (by positivity) fun σ u ↦ ?_
      set σ' := Function.update σ m u
      have hsp : |isingSpin (σ m) - isingSpin u| ≤ 2 := by
        cases σ m <;> cases u <;> simp <;> norm_num
      have hdiff : g σ - g σ' = a m * (isingSpin (σ m) - isingSpin u) -
          ∑ i, a i * (Real.tanh (isingLocalField J h i σ) -
            Real.tanh (isingLocalField J h i σ')) := by
        have hs : ∑ i, a i * (isingSpin (σ i) - isingSpin (σ' i)) =
            a m * (isingSpin (σ m) - isingSpin u) := by
          rw [Fintype.sum_eq_single m (fun i him ↦ by simp [σ', him])]; simp [σ']
        simp only [g, r]; rw [← hs, ← sum_sub_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ ↦ by ring
      have h1 : |a m * (isingSpin (σ m) - isingSpin u)| ≤ 2 * |a m| := by
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hsp (abs_nonneg _)
      have h2 : |∑ i, a i * (Real.tanh (isingLocalField J h i σ) -
          Real.tanh (isingLocalField J h i σ'))| ≤ 2 * ∑ i, |J m i| * |a i| := by
        rw [mul_sum]; refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
        have hm : isingLocalField J h i σ - isingLocalField J h i σ' =
            J i m * (isingSpin (σ m) - isingSpin u) := by
          simp only [σ', isingLocalField_def, add_sub_add_right_eq_sub, ← sum_sub_distrib]
          rw [Fintype.sum_eq_single m (fun j hjm ↦ by simp [hjm]), Function.update_self]; ring
        have hth : |Real.tanh (isingLocalField J h i σ) -
            Real.tanh (isingLocalField J h i σ')| ≤ 2 * |J m i| := by
          refine (abs_tanh_sub_le _ _).trans ?_
          rw [hm, abs_mul, hJ_symm.apply i m, mul_comm]
          exact mul_le_mul_of_nonneg_right hsp (abs_nonneg _)
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hth (abs_nonneg _)).trans_eq (by ring)
      rw [hdiff]; linarith [abs_sub (a m * (isingSpin (σ m) - isingSpin u))
        (∑ i, a i * (Real.tanh (isingLocalField J h i σ) -
          Real.tanh (isingLocalField J h i σ')))]
    have hperron : Matrix.perronRoot (dobrushinMatrix μ) ≤ α :=
      perronRoot_le_of_row_sum_le (dobrushinMatrix_nonneg μ) fun i ↦
        (sum_le_sum fun j _ ↦ dobrushinMatrix_isingGibbsVec_le hJ_symm (hJ_diag i) h j).trans
          (hJ_row i)
    have hpoinc := wu_dobrushin_poincare hμ_prob hμ_pos g
    rw [show l2Inner μ g (fun _ ↦ 1) = 0 by simpa [l2Inner_def] using hg_mean,
      zero_pow two_ne_zero, sub_zero,
      show l2Inner μ g g = ∑ σ, μ σ * g σ ^ 2 by simp only [l2Inner_def, sq]] at hpoinc
    have hdir : ∑ m, l2Inner μ g (g - heatBathSite μ m *ᵥ g) ≤
        2 * (1 + α ^ 2) * ∑ i, a i ^ 2 := by
      have hl2 := matrix_l2Op_le_of_symm_row_sum hJabs_symm hJabs_row hα0 (fun i ↦ |a i|)
      simp only [Jabs, Matrix.of_apply, sq_abs] at hl2
      calc ∑ m, l2Inner μ g (g - heatBathSite μ m *ᵥ g)
          ≤ ∑ m, (1 / 4 : ℝ) * finSiteOsc g m ^ 2 :=
            sum_le_sum fun m _ ↦ l2Inner_sub_heatBathSite_mulVec_le_sq_finSiteOsc hμ_prob hμ_pos g m
        _ ≤ ∑ m, (2 * a m ^ 2 + 2 * (∑ i, |J m i| * |a i|) ^ 2) := sum_le_sum fun m _ ↦ by
            have hsq := pow_le_pow_left₀ (finSiteOsc_nonneg g m) (hosc m) 2
            nlinarith [sq_nonneg (|a m| - ∑ i, |J m i| * |a i|), sq_abs (a m)]
        _ = 2 * (∑ m, a m ^ 2) + 2 * ∑ m, (∑ i, |J m i| * |a i|) ^ 2 := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        _ ≤ 2 * (1 + α ^ 2) * ∑ i, a i ^ 2 := by nlinarith
    have h1m : 0 < 1 - α := sub_pos.mpr hα1
    have hmul : (1 - α) * ∑ σ, μ σ * g σ ^ 2 ≤ 2 * (1 + α ^ 2) * ∑ i, a i ^ 2 :=
      (mul_le_mul_of_nonneg_right (by linarith)
        (sum_nonneg fun σ _ ↦ mul_nonneg (hμ_pos σ).le (sq_nonneg _))).trans (hpoinc.trans hdir)
    have hle := (le_div_iff₀' h1m).mpr hmul
    exact hle.trans_eq (by field_simp [h1m.ne']; ring)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    simp

/-- **Unmarked single-site Dirichlet bound for Ising quadratic forms**: for any symmetric matrix
$A$ with $\ell^2$ operator norm at most $L_{\mathrm{op}}$ and affine shift $b$, setting
$Q(\sigma) := \sum_i (\sum_j A_{i, j} s(\sigma_j) + b_i)^2$, every configuration $\sigma$ satisfies
$\sum_k (Q(\sigma) - Q(\sigma^k))^2 \le 32 L_{\mathrm{op}}^2 (Q(\sigma) + \|A\|_F^2)$. -/
theorem ising_quad_dirichlet_le {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA_symm : A.IsSymm) {L_op : ℝ}
    (hA_op : ∀ w : V → ℝ, ∑ i, (∑ j, A i j * w j) ^ 2 ≤ L_op ^ 2 * ∑ j, w j ^ 2)
    (b : V → ℝ) (σ : V → Bool) :
    let Q : (V → Bool) → ℝ := fun τ ↦ ∑ i, (∑ j, A i j * isingSpin (τ j) + b i) ^ 2
    ∑ k, (Q σ - Q (isingFlipSite σ k)) ^ 2 ≤
      32 * L_op ^ 2 * (Q σ + ∑ i, ∑ j, (A i j) ^ 2) := by
  intro Q
  let v : (V → Bool) → V → ℝ := fun τ i ↦ ∑ j, A i j * isingSpin (τ j) + b i
  have hv_flip (k i : V) : v (isingFlipSite σ k) i = v σ i - 2 * isingSpin (σ k) * A i k := by
    have hsub : v (isingFlipSite σ k) i - v σ i = -2 * isingSpin (σ k) * A i k := by
      simp only [v, add_sub_add_right_eq_sub, ← sum_sub_distrib]
      rw [Fintype.sum_eq_single k (fun j hjk ↦ by simp [hjk]), isingFlipSite_same, isingSpin_not]
      ring
    linarith
  have hQ_diff (k : V) : Q σ - Q (isingFlipSite σ k) =
      4 * isingSpin (σ k) * (∑ i, A k i * v σ i) - 4 * ∑ i, (A i k) ^ 2 := by
    simp only [Q, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [show ∑ j, A i j * isingSpin (σ j) + b i = v σ i from rfl,
      show ∑ j, A i j * isingSpin (isingFlipSite σ k j) + b i = v (isingFlipSite σ k) i from rfl,
      hv_flip k i, show A k i = A i k from hA_symm.apply i k]
    have hs : isingSpin (σ k) ^ 2 = 1 := by cases σ k <;> simp
    linear_combination -4 * (A i k) ^ 2 * hs
  have hcol_le (k : V) : ∑ i, (A i k) ^ 2 ≤ L_op ^ 2 := by
    have h1 := hA_op (fun j ↦ if j = k then 1 else 0)
    have hmv (i : V) : ∑ j, A i j * (if j = k then (1 : ℝ) else 0) = A i k := by
      rw [Fintype.sum_eq_single k (fun j hjk ↦ by simp [hjk])]; simp
    have hnorm : ∑ j : V, (if j = k then (1 : ℝ) else 0) ^ 2 = 1 := by
      rw [Fintype.sum_eq_single k (fun j hjk ↦ by simp [hjk])]; simp
    simpa only [hmv, hnorm, mul_one] using h1
  have hsum1 : ∑ k, (∑ i, A k i * v σ i) ^ 2 ≤ L_op ^ 2 * Q σ := hA_op (v σ)
  have hsum2 : ∑ k, (∑ i, (A i k) ^ 2) ^ 2 ≤ L_op ^ 2 * ∑ i, ∑ j, (A i j) ^ 2 := by
    calc ∑ k, (∑ i, (A i k) ^ 2) ^ 2
        ≤ ∑ k, L_op ^ 2 * ∑ i, (A i k) ^ 2 := sum_le_sum fun k _ ↦ by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hcol_le k)
            (sum_nonneg fun i _ ↦ sq_nonneg _)
      _ = L_op ^ 2 * ∑ i, ∑ j, (A i j) ^ 2 := by rw [← mul_sum, sum_comm]
  calc ∑ k, (Q σ - Q (isingFlipSite σ k)) ^ 2
      ≤ ∑ k, (32 * (∑ i, A k i * v σ i) ^ 2 + 32 * (∑ i, (A i k) ^ 2) ^ 2) :=
        sum_le_sum fun k _ ↦ by
          rw [hQ_diff k]
          have hs : isingSpin (σ k) ^ 2 = 1 := by cases σ k <;> simp
          nlinarith [sq_nonneg (4 * isingSpin (σ k) * (∑ i, A k i * v σ i) +
            4 * ∑ i, (A i k) ^ 2),
            show (4 * isingSpin (σ k) * (∑ i, A k i * v σ i)) ^ 2 =
              16 * (∑ i, A k i * v σ i) ^ 2 by
                linear_combination 16 * (∑ i, A k i * v σ i) ^ 2 * hs]
    _ = 32 * (∑ k, (∑ i, A k i * v σ i) ^ 2) + 32 * ∑ k, (∑ i, (A i k) ^ 2) ^ 2 := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 32 * L_op ^ 2 * (Q σ + ∑ i, ∑ j, (A i j) ^ 2) := by nlinarith

private lemma abs_isingResidual_sub_flip_le {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} (hJ_diag : ∀ i, J i i = 0) (h : V → ℝ) (σ : V → Bool) (m j : V) :
    let r : (V → Bool) → V → ℝ :=
      fun τ i ↦ isingSpin (τ i) - Real.tanh (isingLocalField J h i τ)
    (j = m → r σ j - r (isingFlipSite σ m) j = 2 * isingSpin (σ m)) ∧
      (j ≠ m → |r σ j - r (isingFlipSite σ m) j| ≤ 2 * |J j m|) := by
  intro r
  constructor
  · rintro rfl
    have hlf : isingLocalField J h j (isingFlipSite σ j) = isingLocalField J h j σ := by
      rw [isingFlipSite_def, isingLocalField_update_self (hJ_diag j)]
    simp only [r, hlf, isingFlipSite_same, isingSpin_not]; ring
  · intro hjm
    have hlf : isingLocalField J h j σ - isingLocalField J h j (isingFlipSite σ m) =
        2 * isingSpin (σ m) * J j m := by
      simp only [isingLocalField_def, add_sub_add_right_eq_sub, ← sum_sub_distrib]
      rw [Fintype.sum_eq_single m (fun l hlm ↦ by simp [hlm]), isingFlipSite_same, isingSpin_not]
      ring
    have hdiff : r σ j - r (isingFlipSite σ m) j =
        -(Real.tanh (isingLocalField J h j σ) -
          Real.tanh (isingLocalField J h j (isingFlipSite σ m))) := by
      simp only [r, isingFlipSite_ne σ hjm]; ring
    rw [hdiff, abs_neg]
    refine (abs_tanh_sub_le _ _).trans_eq ?_
    rw [hlf, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_isingSpin, mul_one]

/-- **Unmarked single-site Dirichlet bound for the residual quadratic form**: with
$r_i(\sigma) := s(\sigma_i) - \tanh(m_i(\sigma))$ and $W(\sigma) := \|A r(\sigma)\|_2^2$,
every configuration $\sigma$ satisfies
$\sum_m (W(\sigma) - W(\sigma^m))^2 \le 64 (1 + \alpha^2)^2 L_{\mathrm{op}}^2 (W(\sigma) +
\|A\|_F^2)$. -/
theorem ising_residual_quad_dirichlet_le {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} (hJ_symm : J.IsSymm) (hJ_diag : ∀ i, J i i = 0)
    {α : ℝ} (hα0 : 0 ≤ α) (hJ_row : ∀ i, ∑ j, |J i j| ≤ α) (h : V → ℝ)
    {A : Matrix V V ℝ} (hA_symm : A.IsSymm) {L_op : ℝ}
    (hA_op : ∀ w : V → ℝ, ∑ i, (∑ j, A i j * w j) ^ 2 ≤ L_op ^ 2 * ∑ j, w j ^ 2)
    (σ : V → Bool) :
    let r : (V → Bool) → V → ℝ :=
      fun τ i ↦ isingSpin (τ i) - Real.tanh (isingLocalField J h i τ)
    let W : (V → Bool) → ℝ := fun τ ↦ ∑ k, (∑ i, A k i * r τ i) ^ 2
    ∑ m, (W σ - W (isingFlipSite σ m)) ^ 2 ≤
      64 * (1 + α ^ 2) ^ 2 * L_op ^ 2 * (W σ + ∑ i, ∑ j, (A i j) ^ 2) := by
  intro r W
  set Jabs : Matrix V V ℝ := Matrix.of fun m i ↦ |J m i|
  have hJabs_symm : Jabs.IsSymm := by
    ext i j; simp only [Jabs, Matrix.transpose_apply, Matrix.of_apply, hJ_symm.apply j i]
  have hJabs_row (i : V) : ∑ j, |Jabs i j| ≤ α := by
    simpa only [Jabs, Matrix.of_apply, abs_abs] using hJ_row i
  let Δ : V → V → ℝ := fun m j ↦ r σ j - r (isingFlipSite σ m) j
  let u : V → ℝ := fun k ↦ ∑ i, A k i * r σ i
  let δ : V → V → ℝ := fun m k ↦ ∑ i, A k i * Δ m i
  have hΔ_abs (m j : V) : |Δ m j| ≤ 2 * (if j = m then 1 else 0) + 2 * |J j m| := by
    obtain ⟨heq, hne⟩ := abs_isingResidual_sub_flip_le hJ_diag h σ m j
    by_cases hjm : j = m
    · subst hjm
      have h0 := heq rfl; dsimp only [Δ, r] at h0 ⊢
      rw [h0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_isingSpin, mul_one]
      simp [hJ_diag j]
    · simp only [Δ, hjm, ↓reduceIte, mul_zero, zero_add]; exact hne hjm
  have hΔ_sq (m : V) : ∑ j, (Δ m j) ^ 2 ≤ 4 * (1 + α ^ 2) := by
    have hpt (j : V) : (Δ m j) ^ 2 ≤ (if j = m then 4 else 0) + 4 * (J m j) ^ 2 := by
      obtain ⟨heq, hne⟩ := abs_isingResidual_sub_flip_le hJ_diag h σ m j
      by_cases hjm : j = m
      · subst hjm
        have hs : isingSpin (σ j) ^ 2 = 1 := by cases σ j <;> simp
        have h0 := heq rfl; dsimp only [Δ, r] at h0 ⊢
        rw [h0]; simp only [↓reduceIte, hJ_diag j, zero_pow two_ne_zero, mul_zero, add_zero]
        linear_combination 4 * hs
      · simp only [Δ, hjm, ↓reduceIte, zero_add]
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hne hjm) 2
        rw [sq_abs, mul_pow, sq_abs, hJ_symm.apply m j] at h1; linarith
    calc ∑ j, (Δ m j) ^ 2
        ≤ ∑ j, ((if j = m then (4 : ℝ) else 0) + 4 * (J m j) ^ 2) := sum_le_sum fun j _ ↦ hpt j
      _ = 4 + 4 * ∑ j, (J m j) ^ 2 := by
          rw [sum_add_distrib, Fintype.sum_eq_single m (fun j hjm ↦ by simp [hjm]), ← mul_sum]
          simp
      _ ≤ 4 + 4 * α ^ 2 := by
          gcongr; exact (sum_sq_le_sq_sum_abs (J m)).trans
            (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ abs_nonneg _) (hJ_row m) 2)
      _ = 4 * (1 + α ^ 2) := by ring
  have hW_diff (m : V) : W σ - W (isingFlipSite σ m) =
      2 * (∑ k, δ m k * u k) - ∑ k, (δ m k) ^ 2 := by
    have hfl (k : V) : ∑ i, A k i * r (isingFlipSite σ m) i = u k - δ m k := by
      simp only [u, δ, Δ, mul_sub, sum_sub_distrib]; ring
    simp only [W, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun k _ ↦ by rw [hfl k]; dsimp only [u]; ring
  let z : V → ℝ := fun i ↦ ∑ k, A i k * u k
  have hterm1 : ∑ m, (∑ k, δ m k * u k) ^ 2 ≤ 8 * (1 + α ^ 2) * L_op ^ 2 * W σ := by
    have hinner (m : V) : ∑ k, δ m k * u k = ∑ i, Δ m i * z i := by
      simp only [δ, z, sum_mul, mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ by rw [hA_symm.apply i k]; ring
    have hbd (m : V) : (∑ i, Δ m i * z i) ^ 2 ≤
        8 * (z m) ^ 2 + 8 * (∑ i, |J m i| * |z i|) ^ 2 := by
      have habs : |∑ i, Δ m i * z i| ≤ 2 * |z m| + 2 * ∑ i, |J m i| * |z i| := by
        calc |∑ i, Δ m i * z i|
            ≤ ∑ i, |Δ m i| * |z i| := (abs_sum_le_sum_abs _ _).trans_eq
              (sum_congr rfl fun _ _ ↦ abs_mul _ _)
          _ ≤ ∑ i, (2 * (if i = m then 1 else 0) + 2 * |J i m|) * |z i| :=
              sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hΔ_abs m i) (abs_nonneg _)
          _ = 2 * |z m| + 2 * ∑ i, |J m i| * |z i| := by
              simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, ite_mul, one_mul,
                zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
              congr 2; exact sum_congr rfl fun i _ ↦ by rw [hJ_symm.apply i m]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hsq
      nlinarith [sq_nonneg (2 * |z m| - 2 * ∑ i, |J m i| * |z i|), sq_abs (z m)]
    have hl2_J := matrix_l2Op_le_of_symm_row_sum hJabs_symm hJabs_row hα0 (fun i ↦ |z i|)
    simp only [Jabs, Matrix.of_apply, sq_abs] at hl2_J
    have hl2_A : ∑ i, (z i) ^ 2 ≤ L_op ^ 2 * W σ := hA_op u
    calc ∑ m, (∑ k, δ m k * u k) ^ 2
        = ∑ m, (∑ i, Δ m i * z i) ^ 2 := sum_congr rfl fun m _ ↦ by rw [hinner m]
      _ ≤ 8 * (∑ m, (z m) ^ 2) + 8 * ∑ m, (∑ i, |J m i| * |z i|) ^ 2 := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_le_sum fun m _ ↦ hbd m
      _ ≤ 8 * (1 + α ^ 2) * ∑ i, (z i) ^ 2 := by nlinarith
      _ ≤ 8 * (1 + α ^ 2) * L_op ^ 2 * W σ := by nlinarith
  have hterm2 : ∑ m, (∑ k, (δ m k) ^ 2) ^ 2 ≤
      32 * (1 + α ^ 2) ^ 2 * L_op ^ 2 * ∑ i, ∑ j, (A i j) ^ 2 := by
    have hmax (m : V) : ∑ k, (δ m k) ^ 2 ≤ 4 * (1 + α ^ 2) * L_op ^ 2 :=
      (hA_op (Δ m)).trans (by nlinarith [hΔ_sq m, sq_nonneg L_op])
    have hsum_δ : ∑ m, ∑ k, (δ m k) ^ 2 ≤ 8 * (1 + α ^ 2) * ∑ k, ∑ i, (A k i) ^ 2 := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun k _ ↦ ?_
      have hpt (m : V) : (δ m k) ^ 2 ≤ 8 * (A k m) ^ 2 + 8 * (∑ i, |J m i| * |A k i|) ^ 2 := by
        have habs : |δ m k| ≤ 2 * |A k m| + 2 * ∑ i, |J m i| * |A k i| := by
          calc |δ m k| ≤ ∑ i, |A k i| * |Δ m i| := (abs_sum_le_sum_abs _ _).trans_eq
                (sum_congr rfl fun _ _ ↦ abs_mul _ _)
            _ ≤ ∑ i, |A k i| * (2 * (if i = m then 1 else 0) + 2 * |J i m|) :=
                sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hΔ_abs m i) (abs_nonneg _)
            _ = 2 * |A k m| + 2 * ∑ i, |J m i| * |A k i| := by
                simp only [mul_add, sum_add_distrib]
                congr 1
                · rw [Fintype.sum_eq_single m (fun i him ↦ by simp [him])]; simp [mul_comm]
                · rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by rw [hJ_symm.apply i m]; ring
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [sq_abs] at hsq
        nlinarith [sq_nonneg (2 * |A k m| - 2 * ∑ i, |J m i| * |A k i|), sq_abs (A k m)]
      have hl2_J := matrix_l2Op_le_of_symm_row_sum hJabs_symm hJabs_row hα0 (fun i ↦ |A k i|)
      simp only [Jabs, Matrix.of_apply, sq_abs] at hl2_J
      calc ∑ m, (δ m k) ^ 2
          ≤ 8 * (∑ m, (A k m) ^ 2) + 8 * ∑ m, (∑ i, |J m i| * |A k i|) ^ 2 := by
            rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_le_sum fun m _ ↦ hpt m
        _ ≤ 8 * (1 + α ^ 2) * ∑ i, (A k i) ^ 2 := by nlinarith
    calc ∑ m, (∑ k, (δ m k) ^ 2) ^ 2
        ≤ ∑ m, (4 * (1 + α ^ 2) * L_op ^ 2) * ∑ k, (δ m k) ^ 2 := sum_le_sum fun m _ ↦ by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hmax m) (sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = (4 * (1 + α ^ 2) * L_op ^ 2) * ∑ m, ∑ k, (δ m k) ^ 2 := (mul_sum ..).symm
      _ ≤ 32 * (1 + α ^ 2) ^ 2 * L_op ^ 2 * ∑ i, ∑ j, (A i j) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hsum_δ (by positivity : 0 ≤ 4 * (1 + α ^ 2) * L_op ^ 2)
          linarith
  have h1le : 1 + α ^ 2 ≤ (1 + α ^ 2) ^ 2 := by nlinarith [sq_nonneg α]
  have hW_nn : 0 ≤ W σ := sum_nonneg fun _ _ ↦ sq_nonneg _
  calc ∑ m, (W σ - W (isingFlipSite σ m)) ^ 2
      ≤ ∑ m, (8 * (∑ k, δ m k * u k) ^ 2 + 2 * (∑ k, (δ m k) ^ 2) ^ 2) :=
        sum_le_sum fun m _ ↦ by
          rw [hW_diff m]
          nlinarith [sq_nonneg (2 * (∑ k, δ m k * u k) + ∑ k, (δ m k) ^ 2)]
    _ = 8 * (∑ m, (∑ k, δ m k * u k) ^ 2) + 2 * ∑ m, (∑ k, (δ m k) ^ 2) ^ 2 := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 64 * (1 + α ^ 2) * L_op ^ 2 * W σ +
          64 * (1 + α ^ 2) ^ 2 * L_op ^ 2 * ∑ i, ∑ j, (A i j) ^ 2 := by linarith
    _ ≤ 64 * (1 + α ^ 2) ^ 2 * L_op ^ 2 * (W σ + ∑ i, ∑ j, (A i j) ^ 2) := by
        nlinarith [mul_nonneg (sq_nonneg L_op) hW_nn]

/-- **Unmarked single-site Dirichlet bound for the Ising pseudo-likelihood score functional**:
with $v_i(\sigma) := \sum_j A_{i, j} s(\sigma_j) + b_i$,
$r_i(\sigma) := s(\sigma_i) - \tanh(m_i(\sigma))$,
$f(\sigma) := \sum_i v_i(\sigma) r_i(\sigma)$, $Q(\sigma) := \sum_i v_i(\sigma)^2$, and
$W(\sigma) := \sum_k (\sum_i A_{k, i} r_i(\sigma))^2$, every configuration $\sigma$ satisfies
$\sum_k (f(\sigma) - f(\sigma^k))^2 \le
16 (1 + \alpha^2) Q(\sigma) + 16 W(\sigma) + 64 \alpha^2 \|A\|_F^2$. -/
theorem ising_score_dirichlet_le {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} (hJ_symm : J.IsSymm) (hJ_diag : ∀ i, J i i = 0)
    {α : ℝ} (hα0 : 0 ≤ α) (hJ_row : ∀ i, ∑ j, |J i j| ≤ α) (h : V → ℝ)
    {A : Matrix V V ℝ} (hA_symm : A.IsSymm) (hA_diag : ∀ i, A i i = 0)
    (b : V → ℝ) (σ : V → Bool) :
    let v : (V → Bool) → V → ℝ := fun τ i ↦ ∑ j, A i j * isingSpin (τ j) + b i
    let r : (V → Bool) → V → ℝ :=
      fun τ i ↦ isingSpin (τ i) - Real.tanh (isingLocalField J h i τ)
    let f : (V → Bool) → ℝ := fun τ ↦ ∑ i, v τ i * r τ i
    let Q : (V → Bool) → ℝ := fun τ ↦ ∑ i, (v τ i) ^ 2
    let W : (V → Bool) → ℝ := fun τ ↦ ∑ k, (∑ i, A k i * r τ i) ^ 2
    ∑ k, (f σ - f (isingFlipSite σ k)) ^ 2 ≤
      16 * (1 + α ^ 2) * Q σ + 16 * W σ + 64 * α ^ 2 * ∑ i, ∑ j, (A i j) ^ 2 := by
  intro v r f Q W
  set Jabs : Matrix V V ℝ := Matrix.of fun k i ↦ |J k i|
  have hJabs_symm : Jabs.IsSymm := by
    ext i j; simp only [Jabs, Matrix.transpose_apply, Matrix.of_apply, hJ_symm.apply j i]
  have hJabs_row (i : V) : ∑ j, |Jabs i j| ≤ α := by
    simpa only [Jabs, Matrix.of_apply, abs_abs] using hJ_row i
  let Δ : V → V → ℝ := fun k i ↦ r σ i - r (isingFlipSite σ k) i
  have hv_flip (k i : V) : v (isingFlipSite σ k) i = v σ i - 2 * isingSpin (σ k) * A i k := by
    have hsub : v (isingFlipSite σ k) i - v σ i = -2 * isingSpin (σ k) * A i k := by
      simp only [v, add_sub_add_right_eq_sub, ← sum_sub_distrib]
      rw [Fintype.sum_eq_single k (fun j hjk ↦ by simp [hjk]), isingFlipSite_same, isingSpin_not]
      ring
    linarith
  have hsplit (k : V) : f σ - f (isingFlipSite σ k) =
      2 * isingSpin (σ k) * v σ k +
        (∑ i, if i = k then (0 : ℝ) else v σ i * Δ k i) +
        2 * isingSpin (σ k) * (∑ i, A k i * r σ i) +
        (-2 * isingSpin (σ k) * ∑ i, A i k * Δ k i) := by
    have hdiag : v σ k * Δ k k = 2 * isingSpin (σ k) * v σ k := by
      have hd := (abs_isingResidual_sub_flip_le hJ_diag h σ k k).1 rfl
      dsimp only [Δ, r] at hd ⊢; rw [hd]; ring
    have hsum_vΔ : ∑ i, v σ i * Δ k i =
        2 * isingSpin (σ k) * v σ k + ∑ i, if i = k then (0 : ℝ) else v σ i * Δ k i := by
      rw [← hdiag, ← sum_erase_add _ _ (mem_univ k), add_comm]; congr 1
      rw [sum_ite, sum_const_zero, zero_add]
      refine sum_congr ?_ fun _ _ ↦ rfl; ext i; simp
    calc f σ - f (isingFlipSite σ k)
        = ∑ i, (2 * isingSpin (σ k) * (A k i * r σ i) + v σ i * Δ k i +
            -2 * isingSpin (σ k) * (A i k * Δ k i)) := by
          simp only [f, ← sum_sub_distrib]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [hv_flip k i, show A k i = A i k from hA_symm.apply i k,
            show r (isingFlipSite σ k) i = r σ i - Δ k i by dsimp only [Δ]; ring]; ring
      _ = 2 * isingSpin (σ k) * (∑ i, A k i * r σ i) + (∑ i, v σ i * Δ k i) +
            (-2 * isingSpin (σ k) * ∑ i, A i k * Δ k i) := by
          simp only [sum_add_distrib, ← mul_sum]
      _ = _ := by rw [hsum_vΔ]; ring
  have hpt (k : V) : (f σ - f (isingFlipSite σ k)) ^ 2 ≤
      16 * (v σ k) ^ 2 + 16 * (∑ i, |J k i| * |v σ i|) ^ 2 +
        16 * (∑ i, A k i * r σ i) ^ 2 + 64 * α ^ 2 * ∑ i, (A i k) ^ 2 := by
    set x1 := 2 * isingSpin (σ k) * v σ k
    set x2 := ∑ i, if i = k then (0 : ℝ) else v σ i * Δ k i
    set x3 := 2 * isingSpin (σ k) * (∑ i, A k i * r σ i)
    set x4 := -2 * isingSpin (σ k) * ∑ i, A i k * Δ k i
    have hs : isingSpin (σ k) ^ 2 = 1 := by cases σ k <;> simp
    have hx1 : x1 ^ 2 = 4 * (v σ k) ^ 2 := by
      dsimp only [x1]; linear_combination 4 * (v σ k) ^ 2 * hs
    have hx3 : x3 ^ 2 = 4 * (∑ i, A k i * r σ i) ^ 2 := by
      dsimp only [x3]; linear_combination 4 * (∑ i, A k i * r σ i) ^ 2 * hs
    have hx2 : x2 ^ 2 ≤ 4 * (∑ i, |J k i| * |v σ i|) ^ 2 := by
      have habs : |x2| ≤ 2 * ∑ i, |J k i| * |v σ i| := by
        rw [mul_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
        by_cases hik : i = k
        · subst hik; simp [hJ_diag i]
        · simp only [hik, ↓reduceIte, abs_mul]
          have hle := (abs_isingResidual_sub_flip_le hJ_diag h σ k i).2 hik
          dsimp only [Δ, r] at hle ⊢
          rw [show J i k = J k i from hJ_symm.apply k i] at hle
          exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans_eq (by ring)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hsq; linarith
    have hx4 : x4 ^ 2 ≤ 16 * α ^ 2 * ∑ i, (A i k) ^ 2 := by
      have habs : |x4| ≤ 4 * ∑ i, |J k i| * |A i k| := by
        rw [show |x4| = 2 * |∑ i, A i k * Δ k i| by
          dsimp only [x4]
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_isingSpin, mul_one]]
        have hsum_le : |∑ i, A i k * Δ k i| ≤ 2 * ∑ i, |J k i| * |A i k| := by
          rw [mul_sum]; refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
          by_cases hik : i = k
          · subst hik; simp [hA_diag i]
          · rw [abs_mul]
            have hle := (abs_isingResidual_sub_flip_le hJ_diag h σ k i).2 hik
            dsimp only [Δ, r] at hle ⊢
            rw [show J i k = J k i from hJ_symm.apply k i] at hle
            exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans_eq (by ring)
        linarith
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i ↦ |J k i|) (fun i ↦ |A i k|)
      simp only [sq_abs] at hcs
      have hJsq : ∑ i, (J k i) ^ 2 ≤ α ^ 2 :=
        (sum_sq_le_sq_sum_abs (J k)).trans
          (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ abs_nonneg _) (hJ_row k) 2)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hsq
      have hcs2 : (∑ i, |J k i| * |A i k|) ^ 2 ≤ α ^ 2 * ∑ i, (A i k) ^ 2 :=
        hcs.trans (mul_le_mul_of_nonneg_right hJsq (sum_nonneg fun _ _ ↦ sq_nonneg _))
      nlinarith
    have h4sq : (x1 + x2 + x3 + x4) ^ 2 ≤ 4 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) := by
      nlinarith [sq_nonneg (x1 - x2), sq_nonneg (x1 - x3), sq_nonneg (x1 - x4),
        sq_nonneg (x2 - x3), sq_nonneg (x2 - x4), sq_nonneg (x3 - x4)]
    rw [hsplit k]; linarith
  have hl2_J := matrix_l2Op_le_of_symm_row_sum hJabs_symm hJabs_row hα0 (fun i ↦ |v σ i|)
  simp only [Jabs, Matrix.of_apply, sq_abs] at hl2_J
  calc ∑ k, (f σ - f (isingFlipSite σ k)) ^ 2
      ≤ ∑ k, (16 * (v σ k) ^ 2 + 16 * (∑ i, |J k i| * |v σ i|) ^ 2 +
          16 * (∑ i, A k i * r σ i) ^ 2 + 64 * α ^ 2 * ∑ i, (A i k) ^ 2) :=
        sum_le_sum fun k _ ↦ hpt k
    _ = 16 * Q σ + 16 * (∑ k, (∑ i, |J k i| * |v σ i|) ^ 2) + 16 * W σ +
          64 * α ^ 2 * ∑ i, ∑ j, (A i j) ^ 2 := by
        simp only [sum_add_distrib, ← mul_sum, Q, W]; congr 1; rw [sum_comm]
    _ ≤ 16 * (1 + α ^ 2) * Q σ + 16 * W σ + 64 * α ^ 2 * ∑ i, ∑ j, (A i j) ^ 2 := by
        dsimp only [Q] at hl2_J ⊢; nlinarith

/-! ### 3. Quadratic form moment and concentration corollaries -/

/-- **Quadratic form even-moment inequality for Dobrushin Ising models**:
for symmetric zero-diagonal $J$ with $\sum_j |J_{i, j}| \le \alpha < 1$, $|h_i| \le M$,
symmetric zero-diagonal $A$ with $\ell^2$ operator norm at most $L_{\mathrm{op}} \ge 0$, and
$b : V \to \mathbb{R}$, setting $Q(\sigma) := \|A s(\sigma) + b\|_2^2$ and
$R^2 := \|A\|_F^2 + \|\mathbb{E}_\mu[A s(\sigma) + b]\|_2^2$, every integer $p \ge 1$ satisfies
$\|Q - \mathbb{E}_\mu[Q]\|_{2p} \le C_0 e^{c_0 M} L_{\mathrm{op}}^2 p +
\sqrt{C_0 e^{c_0 M}}\, L_{\mathrm{op}} R \sqrt{p}$. -/
@[megatheorem_corollary]
theorem ising_quadratic_even_moment_le.{u} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ c₀ > 0, ∃ C₀ > 0,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (J : Matrix V V ℝ) (h : V → ℝ) (M : ℝ),
        0 ≤ M → J.IsSymm → (∀ i, J i i = 0) → (∀ i, ∑ j, |J i j| ≤ α) → (∀ i, |h i| ≤ M) →
        ∀ (A : Matrix V V ℝ) (b : V → ℝ) (L_op : ℝ),
          A.IsSymm → (∀ i, A i i = 0) → 0 ≤ L_op →
          (∀ w : V → ℝ, ∑ i, (∑ j, A i j * w j) ^ 2 ≤ L_op ^ 2 * ∑ j, w j ^ 2) →
          ∀ p : ℕ, 1 ≤ p →
            let μ := isingGibbsVec 1 J h
            let v : (V → Bool) → V → ℝ := fun σ i ↦ ∑ j, A i j * isingSpin (σ j) + b i
            let Q : (V → Bool) → ℝ := fun σ ↦ ∑ i, (v σ i) ^ 2
            let μ_v : V → ℝ := fun i ↦ ∑ σ, μ σ * v σ i
            let R_sq : ℝ := (∑ i, ∑ j, (A i j) ^ 2) + ∑ i, (μ_v i) ^ 2
            (∑ σ, μ σ * (Q σ - ∑ τ, μ τ * Q τ) ^ (2 * p)) ^ (1 / (2 * p : ℝ)) ≤
              C₀ * Real.exp (c₀ * M) * L_op ^ 2 * (p : ℝ) +
                Real.sqrt (C₀ * Real.exp (c₀ * M)) * L_op * Real.sqrt R_sq * Real.sqrt (p : ℝ) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hmom⟩ := ising_even_moment_le_of_discrete_logSobolev.{u} hα0 hα1
  have h1m : 0 < 1 - α := sub_pos.mpr hα1
  set D : ℝ := (1 - α)⁻¹ + 1
  have hD_ge1 : 1 ≤ D := by linarith [inv_nonneg.mpr h1m.le]
  refine ⟨c₁, hc₁, 32 * D * C₁, by positivity, ?_⟩
  intro V _ _ J h M hM hJ_symm hJ_diag hJ_row hh A b L_op hA_symm _ hL hA_op p hp μ v Q μ_v R_sq
  have hμ1 : ∑ σ, μ σ = 1 := sum_isingGibbsVec_eq_one 1 J h
  have hR_nn : 0 ≤ R_sq := add_nonneg (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
    (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hf_mean : ∑ σ, μ σ * (Q σ - ∑ τ, μ τ * Q τ) = 0 := by
    rw [show ∑ σ, μ σ * (Q σ - ∑ τ, μ τ * Q τ) =
        (∑ σ, μ σ * Q σ) - (∑ σ, μ σ) * ∑ τ, μ τ * Q τ by
      simp only [mul_sub, sum_sub_distrib, sum_mul], hμ1, one_mul, sub_self]
  have hdir (σ : V → Bool) : ∑ k, (Q σ - Q (isingFlipSite σ k)) ^ 2 ≤
      32 * L_op ^ 2 * (Q σ + R_sq) := by
    refine (ising_quad_dirichlet_le hA_symm hA_op b σ).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact add_le_add le_rfl (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hsb := self_bounding_even_moment_le (isingGibbsVec_nonneg 1 J h) hμ1
    (ising_quad_expect_le hJ_symm hJ_diag h hα0 hα1 hJ_row A b) (by positivity) (by positivity)
    hR_nn (by positivity) hdir hp
    (hmom J h M hM hJ_symm hJ_diag hJ_row hh (fun σ ↦ Q σ - ∑ τ, μ τ * Q τ) hf_mean p hp)
  have h1 : C₁ * Real.exp (c₁ * M) * (32 * L_op ^ 2) * (p : ℝ) ≤
      32 * D * C₁ * Real.exp (c₁ * M) * L_op ^ 2 * (p : ℝ) := by
    have hK : 0 ≤ C₁ * Real.exp (c₁ * M) * L_op ^ 2 * (p : ℝ) := by positivity
    nlinarith
  have h2 : Real.sqrt (C₁ * Real.exp (c₁ * M) * (32 * L_op ^ 2) *
      ((1 - α)⁻¹ * R_sq + R_sq) * (p : ℝ)) =
      Real.sqrt (32 * D * C₁ * Real.exp (c₁ * M)) * L_op * Real.sqrt R_sq * Real.sqrt (p : ℝ) := by
    rw [show C₁ * Real.exp (c₁ * M) * (32 * L_op ^ 2) * ((1 - α)⁻¹ * R_sq + R_sq) * (p : ℝ) =
        (((32 * D * C₁ * Real.exp (c₁ * M)) * L_op ^ 2) * R_sq) * (p : ℝ) by dsimp only [D]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq hL]
  linarith

/-- **Quadratic form Bernstein concentration for Dobrushin Ising models**:
under the hypotheses of `ising_quadratic_even_moment_le` with $L_{\mathrm{op}} > 0$ and $R^2 > 0$,
for every $u \ge 0$,
$\mu(\{\sigma : |Q(\sigma) - \mathbb{E}_\mu[Q]| \ge u\}) \le
2 \exp\bigl(-(C_0 e^{c_0 M})^{-1} \min(u^2 / (L_{\mathrm{op}}^2 R^2), u / L_{\mathrm{op}}^2)\bigr)$.
-/
@[megatheorem_corollary]
theorem ising_quadratic_concentration.{u} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ c₀ > 0, ∃ C₀ > 0,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (J : Matrix V V ℝ) (h : V → ℝ) (M : ℝ),
        0 ≤ M → J.IsSymm → (∀ i, J i i = 0) → (∀ i, ∑ j, |J i j| ≤ α) → (∀ i, |h i| ≤ M) →
        ∀ (A : Matrix V V ℝ) (b : V → ℝ) (L_op : ℝ),
          A.IsSymm → (∀ i, A i i = 0) → 0 < L_op →
          (∀ w : V → ℝ, ∑ i, (∑ j, A i j * w j) ^ 2 ≤ L_op ^ 2 * ∑ j, w j ^ 2) →
          let μ := isingGibbsVec 1 J h
          let v : (V → Bool) → V → ℝ := fun σ i ↦ ∑ j, A i j * isingSpin (σ j) + b i
          let Q : (V → Bool) → ℝ := fun σ ↦ ∑ i, (v σ i) ^ 2
          let μ_v : V → ℝ := fun i ↦ ∑ σ, μ σ * v σ i
          let R_sq : ℝ := (∑ i, ∑ j, (A i j) ^ 2) + ∑ i, (μ_v i) ^ 2
          0 < R_sq → ∀ u : ℝ, 0 ≤ u →
            ∑ σ ∈ Finset.univ.filter (fun σ ↦ u ≤ |Q σ - ∑ τ, μ τ * Q τ|), μ σ ≤
              2 * Real.exp (-(C₀ * Real.exp (c₀ * M))⁻¹ *
                min (u ^ 2 / (L_op ^ 2 * R_sq)) (u / L_op ^ 2)) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hmom⟩ := ising_quadratic_even_moment_le.{u} hα0 hα1
  refine ⟨c₁, hc₁, 8 * Real.exp 2 * C₁, by positivity, ?_⟩
  intro V _ _ J h M hM hJ_symm hJ_diag hJ_row hh A b L_op hA_symm hA_diag hL hA_op μ v Q μ_v R_sq
    hR u hu
  set K : ℝ := C₁ * Real.exp (c₁ * M)
  have hK : 0 < K := by positivity
  set σ_b : ℝ := Real.sqrt K * L_op * Real.sqrt R_sq
  set b_b : ℝ := K * L_op ^ 2
  have htail := tail_le_of_even_moment_bernstein (isingGibbsVec_nonneg 1 J h)
    (sum_isingGibbsVec_eq_one 1 J h) (X := fun σ ↦ Q σ - ∑ τ, μ τ * Q τ) (σ := σ_b) (b := b_b)
    (by positivity) (by positivity) (fun p hp ↦ by
      have h1 := hmom J h M hM hJ_symm hJ_diag hJ_row hh A b L_op hA_symm hA_diag hL.le hA_op p hp
      dsimp only [σ_b, b_b, K]; linarith) hu
  refine htail.trans_eq ?_
  have hσ_sq : σ_b ^ 2 = K * (L_op ^ 2 * R_sq) := by
    dsimp only [σ_b]; rw [mul_pow, mul_pow, Real.sq_sqrt hK.le, Real.sq_sqrt hR.le]; ring
  rw [hσ_sq, show u ^ 2 / (K * (L_op ^ 2 * R_sq)) = K⁻¹ * (u ^ 2 / (L_op ^ 2 * R_sq)) by
      field_simp [hK.ne', hL.ne', hR.ne'],
    show u / b_b = K⁻¹ * (u / L_op ^ 2) by dsimp only [b_b]; field_simp [hK.ne', hL.ne'],
    ← mul_min_of_nonneg _ _ (inv_nonneg.mpr hK.le)]
  congr 2; dsimp only [K]; field_simp [(Real.exp_pos 2).ne', hC₁.ne', (Real.exp_pos (c₁ * M)).ne']

/-! ### 4. Pseudo-likelihood score moment and concentration corollaries -/

/-- **Pseudo-likelihood score even-moment inequality for Dobrushin Ising models**:
for symmetric zero-diagonal $J$ with $\sum_j |J_{i, j}| \le \alpha < 1$, $|h_i| \le M$,
symmetric zero-diagonal $A$ with $\ell^2$ operator norm at most $L_{\mathrm{op}} \ge 0$, and
$b : V \to \mathbb{R}$, setting $f(\sigma) := \sum_i (\sum_j A_{i, j} s(\sigma_j) + b_i)
(s(\sigma_i) - \tanh(m_i(\sigma)))$ and $R^2 := \|A\|_F^2 + \|\mathbb{E}_\mu[A s(\sigma) +
b]\|_2^2$, every integer $p \ge 1$ satisfies
$\|f\|_{2p} \le \sqrt{C_0 e^{c_0 M}}\, R \sqrt{p} + C_0 e^{c_0 M} L_{\mathrm{op}} p$. -/
@[megatheorem_corollary]
theorem ising_score_even_moment_le.{u} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ c₀ > 0, ∃ C₀ > 0,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (J : Matrix V V ℝ) (h : V → ℝ) (M : ℝ),
        0 ≤ M → J.IsSymm → (∀ i, J i i = 0) → (∀ i, ∑ j, |J i j| ≤ α) → (∀ i, |h i| ≤ M) →
        ∀ (A : Matrix V V ℝ) (b : V → ℝ) (L_op : ℝ),
          A.IsSymm → (∀ i, A i i = 0) → 0 ≤ L_op →
          (∀ w : V → ℝ, ∑ i, (∑ j, A i j * w j) ^ 2 ≤ L_op ^ 2 * ∑ j, w j ^ 2) →
          ∀ p : ℕ, 1 ≤ p →
            let μ := isingGibbsVec 1 J h
            let v : (V → Bool) → V → ℝ := fun σ i ↦ ∑ j, A i j * isingSpin (σ j) + b i
            let r : (V → Bool) → V → ℝ :=
              fun σ i ↦ isingSpin (σ i) - Real.tanh (isingLocalField J h i σ)
            let f : (V → Bool) → ℝ := fun σ ↦ ∑ i, v σ i * r σ i
            let μ_v : V → ℝ := fun i ↦ ∑ σ, μ σ * v σ i
            let R_sq : ℝ := (∑ i, ∑ j, (A i j) ^ 2) + ∑ i, (μ_v i) ^ 2
            (∑ σ, μ σ * (f σ) ^ (2 * p)) ^ (1 / (2 * p : ℝ)) ≤
              Real.sqrt (C₀ * Real.exp (c₀ * M)) * Real.sqrt R_sq * Real.sqrt (p : ℝ) +
                C₀ * Real.exp (c₀ * M) * L_op * (p : ℝ) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hmom⟩ := ising_even_moment_le_of_discrete_logSobolev.{u} hα0 hα1
  have h1m : 0 < 1 - α := sub_pos.mpr hα1
  set D1 : ℝ := 16 * (1 + α ^ 2) * (2 * (1 - α)⁻¹ + 1) +
    16 * (4 * (1 - α)⁻¹ * (1 + α ^ 2) + 1) + 64 * α ^ 2
  set D2 : ℝ := 16 * (1 + α ^ 2) * 64 + 16 * 128 * (1 + α ^ 2) ^ 2
  have hD1_pos : 0 < D1 := by positivity
  have hD2_pos : 0 < D2 := by positivity
  refine ⟨c₁, hc₁, max D1 (Real.sqrt D2) * C₁, by positivity, ?_⟩
  intro V _ _ J h M hM hJ_symm hJ_diag hJ_row hh A b L_op hA_symm hA_diag hL hA_op p hp μ v r f
    μ_v R_sq
  have hμ1 : ∑ σ, μ σ = 1 := sum_isingGibbsVec_eq_one 1 J h
  have hμ_nn : ∀ σ, 0 ≤ μ σ := isingGibbsVec_nonneg 1 J h
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hp)
  set K : ℝ := C₁ * Real.exp (c₁ * M)
  have hK_pos : 0 < K := by positivity
  set Afrob : ℝ := ∑ i, ∑ j, (A i j) ^ 2
  have hAf_nn : 0 ≤ Afrob := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hAf_le_R : Afrob ≤ R_sq := le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hR_nn : 0 ≤ R_sq := hAf_nn.trans hAf_le_R
  let Q : (V → Bool) → ℝ := fun σ ↦ ∑ i, (v σ i) ^ 2
  let W : (V → Bool) → ℝ := fun σ ↦ ∑ k, (∑ i, A k i * r σ i) ^ 2
  have hQ_nn (σ : V → Bool) : 0 ≤ Q σ := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hW_nn (σ : V → Bool) : 0 ≤ W σ := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsqrt_amgm {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : Real.sqrt (x * y) ≤ x + y := by
    rw [← Real.sqrt_sq (add_nonneg hx hy)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x, sq_nonneg y])
  have hlp_from_sb {g : (V → Bool) → ℝ} (hg_nn : ∀ σ, 0 ≤ g σ) {E_bd A_c B_c : ℝ}
      (hEg : ∑ σ, μ σ * g σ ≤ E_bd) (hE_nn : 0 ≤ E_bd) (hA_nn : 0 ≤ A_c) (hB_nn : 0 ≤ B_c)
      (hdir : ∀ σ, ∑ k, (g σ - g (isingFlipSite σ k)) ^ 2 ≤ A_c * (g σ + B_c)) :
      (∑ σ, μ σ * g σ ^ p) ^ (1 / (p : ℝ)) ≤ 2 * K * A_c * (p : ℝ) + (2 * E_bd + B_c) := by
    set Eg := ∑ τ, μ τ * g τ
    have hEg_nn : 0 ≤ Eg := sum_nonneg fun σ _ ↦ mul_nonneg (hμ_nn σ) (hg_nn σ)
    have hmean : ∑ σ, μ σ * (g σ - Eg) = 0 := by
      rw [show ∑ σ, μ σ * (g σ - Eg) = (∑ σ, μ σ * g σ) - (∑ σ, μ σ) * Eg by
        simp only [mul_sub, sum_sub_distrib, sum_mul], hμ1, one_mul]
      dsimp only [Eg]; ring
    have hsb := self_bounding_even_moment_le hμ_nn hμ1 hEg hE_nn hA_nn hB_nn hK_pos.le hdir hp
      (hmom J h M hM hJ_symm hJ_diag hJ_row hh (fun σ ↦ g σ - Eg) hmean p hp)
    have htri : (∑ σ, μ σ * g σ ^ p) ^ (1 / (p : ℝ)) ≤
        (∑ σ, μ σ * |g σ - Eg| ^ p) ^ (1 / (p : ℝ)) + Eg := by
      calc (∑ σ, μ σ * g σ ^ p) ^ (1 / (p : ℝ))
          ≤ (∑ σ, μ σ * (|g σ - Eg| + Eg) ^ p) ^ (1 / (p : ℝ)) :=
            lpNorm_mono hμ_nn hg_nn fun σ ↦ by linarith [le_abs_self (g σ - Eg)]
        _ ≤ (∑ σ, μ σ * |g σ - Eg| ^ p) ^ (1 / (p : ℝ)) + (∑ σ, μ σ * Eg ^ p) ^ (1 / (p : ℝ)) :=
            lpNorm_add_le hμ_nn (fun _ ↦ abs_nonneg _) (fun _ ↦ hEg_nn) hp
        _ = (∑ σ, μ σ * |g σ - Eg| ^ p) ^ (1 / (p : ℝ)) + Eg := by
            rw [lpNorm_const hμ1 hEg_nn hp]
    have h2p := lpNorm_p_le_two_mul hμ_nn hμ1 (fun σ ↦ g σ - Eg) hp
    have hamgm := hsqrt_amgm (by positivity : 0 ≤ K * A_c * (p : ℝ)) (add_nonneg hE_nn hB_nn)
    rw [show K * A_c * (p : ℝ) * (E_bd + B_c) = K * A_c * (E_bd + B_c) * (p : ℝ) by ring] at hamgm
    linarith
  have hQ_lp : (∑ σ, μ σ * Q σ ^ p) ^ (1 / (p : ℝ)) ≤
      64 * K * L_op ^ 2 * (p : ℝ) + (2 * (1 - α)⁻¹ + 1) * R_sq := by
    have h1 := hlp_from_sb (A_c := 32 * L_op ^ 2) hQ_nn
      (ising_quad_expect_le hJ_symm hJ_diag h hα0 hα1 hJ_row A b)
      (by positivity) (by positivity) hR_nn fun σ ↦ by
        refine (ising_quad_dirichlet_le hA_symm hA_op b σ).trans ?_
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hAf_le_R) (by positivity)
    linarith
  have hW_lp : (∑ σ, μ σ * W σ ^ p) ^ (1 / (p : ℝ)) ≤
      128 * (1 + α ^ 2) ^ 2 * K * L_op ^ 2 * (p : ℝ) +
        (4 * (1 - α)⁻¹ * (1 + α ^ 2) + 1) * R_sq := by
    have h1 := hlp_from_sb hW_nn (ising_residual_quad_expect_le hJ_symm hJ_diag h hα0 hα1 hJ_row A)
      (by positivity) (by positivity) hAf_nn
      (ising_residual_quad_dirichlet_le hJ_symm hJ_diag hα0 hJ_row h hA_symm hA_op)
    have hcoeff : 0 ≤ 4 * (1 - α)⁻¹ * (1 + α ^ 2) + 1 := by positivity
    nlinarith
  have hf_mean : ∑ σ, μ σ * f σ = 0 := by
    rw [show ∑ σ, μ σ * f σ = ∑ i, ∑ σ, μ σ * (v σ i * r σ i) by
      simp only [f, mul_sum]; exact sum_comm]
    refine sum_eq_zero fun i _ ↦ ising_sum_mul_residual_eq_zero hJ_symm hJ_diag h i fun σ u ↦ ?_
    simp only [v]; congr 1; refine sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp [hA_diag j]
    · simp [hji]
  have hdir_lp : (∑ σ, μ σ * (∑ k, (f σ - f (isingFlipSite σ k)) ^ 2) ^ p) ^ (1 / (p : ℝ)) ≤
      D1 * R_sq + D2 * K * L_op ^ 2 * (p : ℝ) := by
    have hpt (σ : V → Bool) : ∑ k, (f σ - f (isingFlipSite σ k)) ^ 2 ≤
        (16 * (1 + α ^ 2) * Q σ + 16 * W σ) + 64 * α ^ 2 * R_sq := by
      have hsc := ising_score_dirichlet_le hJ_symm hJ_diag hα0 hJ_row h hA_symm hA_diag b σ
      nlinarith [sq_nonneg α]
    have h1 := lpNorm_mono (p := p) hμ_nn (fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) hpt
    have h2 := lpNorm_add_le (f := fun σ ↦ 16 * (1 + α ^ 2) * Q σ + 16 * W σ)
      (g := fun _ ↦ 64 * α ^ 2 * R_sq) hμ_nn
      (fun σ ↦ add_nonneg (mul_nonneg (by positivity) (hQ_nn σ))
        (mul_nonneg (by norm_num) (hW_nn σ))) (fun _ ↦ by positivity) hp
    have h3 := lpNorm_add_le (f := fun σ ↦ 16 * (1 + α ^ 2) * Q σ) (g := fun σ ↦ 16 * W σ) hμ_nn
      (fun σ ↦ mul_nonneg (by positivity) (hQ_nn σ))
      (fun σ ↦ mul_nonneg (by norm_num) (hW_nn σ)) hp
    rw [lpNorm_const hμ1 (by positivity : 0 ≤ 64 * α ^ 2 * R_sq) hp] at h2
    rw [lpNorm_smul hμ_nn (by positivity) hQ_nn hp, lpNorm_smul hμ_nn (by norm_num) hW_nn hp] at h3
    dsimp only [D1, D2]; nlinarith
  have hAS := hmom J h M hM hJ_symm hJ_diag hJ_row hh f hf_mean p hp
  have hS_nn : 0 ≤ ∑ σ, μ σ * (f σ) ^ (2 * p) :=
    sum_nonneg fun σ _ ↦ mul_nonneg (hμ_nn σ) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) p)
  have hsq_le : ((∑ σ, μ σ * (f σ) ^ (2 * p)) ^ (1 / (2 * p : ℝ))) ^ 2 ≤
      D1 * K * R_sq * (p : ℝ) + D2 * K ^ 2 * L_op ^ 2 * (p : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS_nn,
      show (1 / (2 * (p : ℝ))) * ((2 : ℕ) : ℝ) = 1 / (p : ℝ) by push_cast; field_simp [hp_pos.ne']]
    exact (hAS.trans (mul_le_mul_of_nonneg_left hdir_lp (by positivity))).trans_eq
      (by dsimp only [K]; ring)
  have hsqrt_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
      Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))]
    refine Real.sqrt_le_sqrt ?_
    rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
    linarith [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]
  have hroot : (∑ σ, μ σ * (f σ) ^ (2 * p)) ^ (1 / (2 * p : ℝ)) ≤
      Real.sqrt (D1 * K) * Real.sqrt R_sq * Real.sqrt (p : ℝ) +
        Real.sqrt D2 * K * L_op * (p : ℝ) := by
    rw [← Real.sqrt_sq (Real.rpow_nonneg hS_nn _)]
    refine (Real.sqrt_le_sqrt hsq_le).trans <|
      (hsqrt_add (by positivity) (by positivity)).trans_eq ?_
    congr 1
    · rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    · rw [show D2 * K ^ 2 * L_op ^ 2 * (p : ℝ) ^ 2 = D2 * (K * L_op * (p : ℝ)) ^ 2 by ring,
        Real.sqrt_mul hD2_pos.le, Real.sqrt_sq (by positivity)]; ring
  set Kmax : ℝ := max D1 (Real.sqrt D2) * C₁ * Real.exp (c₁ * M)
  have h1 : Real.sqrt (D1 * K) ≤ Real.sqrt Kmax :=
    Real.sqrt_le_sqrt (by
      dsimp only [K, Kmax]; rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hC₁.le) (Real.exp_pos _).le)
  have h2 : Real.sqrt D2 * K ≤ Kmax := by
    dsimp only [K, Kmax]; rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hC₁.le) (Real.exp_pos _).le
  exact hroot.trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hL) (Nat.cast_nonneg p)))

/-- **Pseudo-likelihood score Bernstein concentration for Dobrushin Ising models**:
under the hypotheses of `ising_score_even_moment_le` with $L_{\mathrm{op}} > 0$ and $R^2 > 0$,
for every $u \ge 0$,
$\mu(\{\sigma : |f(\sigma)| \ge u\}) \le
2 \exp\bigl(-(C_0 e^{c_0 M})^{-1} \min(u^2 / R^2, u / L_{\mathrm{op}})\bigr)$. -/
@[megatheorem_corollary]
theorem ising_score_concentration.{u} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ c₀ > 0, ∃ C₀ > 0,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (J : Matrix V V ℝ) (h : V → ℝ) (M : ℝ),
        0 ≤ M → J.IsSymm → (∀ i, J i i = 0) → (∀ i, ∑ j, |J i j| ≤ α) → (∀ i, |h i| ≤ M) →
        ∀ (A : Matrix V V ℝ) (b : V → ℝ) (L_op : ℝ),
          A.IsSymm → (∀ i, A i i = 0) → 0 < L_op →
          (∀ w : V → ℝ, ∑ i, (∑ j, A i j * w j) ^ 2 ≤ L_op ^ 2 * ∑ j, w j ^ 2) →
          let μ := isingGibbsVec 1 J h
          let v : (V → Bool) → V → ℝ := fun σ i ↦ ∑ j, A i j * isingSpin (σ j) + b i
          let r : (V → Bool) → V → ℝ :=
            fun σ i ↦ isingSpin (σ i) - Real.tanh (isingLocalField J h i σ)
          let f : (V → Bool) → ℝ := fun σ ↦ ∑ i, v σ i * r σ i
          let μ_v : V → ℝ := fun i ↦ ∑ σ, μ σ * v σ i
          let R_sq : ℝ := (∑ i, ∑ j, (A i j) ^ 2) + ∑ i, (μ_v i) ^ 2
          0 < R_sq → ∀ u : ℝ, 0 ≤ u →
            ∑ σ ∈ Finset.univ.filter (fun σ ↦ u ≤ |f σ|), μ σ ≤
              2 * Real.exp (-(C₀ * Real.exp (c₀ * M))⁻¹ * min (u ^ 2 / R_sq) (u / L_op)) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hmom⟩ := ising_score_even_moment_le.{u} hα0 hα1
  refine ⟨c₁, hc₁, 8 * Real.exp 2 * C₁, by positivity, ?_⟩
  intro V _ _ J h M hM hJ_symm hJ_diag hJ_row hh A b L_op hA_symm hA_diag hL hA_op μ v r f μ_v
    R_sq hR u hu
  set K : ℝ := C₁ * Real.exp (c₁ * M)
  have hK : 0 < K := by positivity
  set σ_b : ℝ := Real.sqrt K * Real.sqrt R_sq
  set b_b : ℝ := K * L_op
  have htail := tail_le_of_even_moment_bernstein (isingGibbsVec_nonneg 1 J h)
    (sum_isingGibbsVec_eq_one 1 J h) (X := f) (σ := σ_b) (b := b_b)
    (by positivity) (by positivity) (fun p hp ↦ by
      have h1 := hmom J h M hM hJ_symm hJ_diag hJ_row hh A b L_op hA_symm hA_diag hL.le hA_op p hp
      dsimp only [σ_b, b_b, K]; linarith) hu
  refine htail.trans_eq ?_
  have hσ_sq : σ_b ^ 2 = K * R_sq := by
    dsimp only [σ_b]; rw [mul_pow, Real.sq_sqrt hK.le, Real.sq_sqrt hR.le]
  rw [hσ_sq, show u ^ 2 / (K * R_sq) = K⁻¹ * (u ^ 2 / R_sq) by field_simp [hK.ne', hR.ne'],
    show u / b_b = K⁻¹ * (u / L_op) by dsimp only [b_b]; field_simp [hK.ne', hL.ne'],
    ← mul_min_of_nonneg _ _ (inv_nonneg.mpr hK.le)]
  congr 2; dsimp only [K]; field_simp [(Real.exp_pos 2).ne', hC₁.ne', (Real.exp_pos (c₁ * M)).ne']

/-- **Pure sub-Gaussian score concentration when $A = 0$**:
for symmetric zero-diagonal $J$ with $\sum_j |J_{i, j}| \le \alpha < 1$, $|h_i| \le M$, and
$b : V \to \mathbb{R}$ with $\sum_i b_i^2 > 0$, every $u \ge 0$ satisfies
$\mu(\{\sigma : |\sum_i b_i (s(\sigma_i) - \tanh(m_i(\sigma)))| \ge u\}) \le
2 \exp\bigl(-(C_0 e^{c_0 M})^{-1} u^2 / \sum_i b_i^2\bigr)$. -/
@[megatheorem_corollary]
theorem ising_score_concentration_zero.{u} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ c₀ > 0, ∃ C₀ > 0,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (J : Matrix V V ℝ) (h : V → ℝ) (M : ℝ),
        0 ≤ M → J.IsSymm → (∀ i, J i i = 0) → (∀ i, ∑ j, |J i j| ≤ α) → (∀ i, |h i| ≤ M) →
        ∀ (b : V → ℝ), 0 < ∑ i, b i ^ 2 → ∀ u : ℝ, 0 ≤ u →
          let μ := isingGibbsVec 1 J h
          let r : (V → Bool) → V → ℝ :=
            fun σ i ↦ isingSpin (σ i) - Real.tanh (isingLocalField J h i σ)
          ∑ σ ∈ Finset.univ.filter (fun σ ↦ u ≤ |∑ i, b i * r σ i|), μ σ ≤
            2 * Real.exp (-(C₀ * Real.exp (c₀ * M))⁻¹ * (u ^ 2 / ∑ i, b i ^ 2)) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hmom⟩ := ising_score_even_moment_le.{u} hα0 hα1
  refine ⟨c₁, hc₁, 2 * Real.exp 2 * C₁, by positivity, ?_⟩
  intro V _ _ J h M hM hJ_symm hJ_diag hJ_row hh b hb u hu μ r
  have hμ1 : ∑ σ, μ σ = 1 := sum_isingGibbsVec_eq_one 1 J h
  set K : ℝ := C₁ * Real.exp (c₁ * M)
  have hK : 0 < K := by positivity
  set S : ℝ := ∑ i, b i ^ 2
  set σ_b : ℝ := Real.sqrt K * Real.sqrt S
  have htail := tail_le_of_even_moment_subgaussian (isingGibbsVec_nonneg 1 J h) hμ1
    (X := fun σ ↦ ∑ i, b i * r σ i) (σ := σ_b) (by positivity) (fun p hp ↦ by
      have h1 := hmom J h M hM hJ_symm hJ_diag hJ_row hh (0 : Matrix V V ℝ) b 0
        Matrix.isSymm_zero (fun _ ↦ rfl) le_rfl (fun _ ↦ by simp) p hp
      dsimp only at h1
      simp only [Matrix.zero_apply, zero_mul, sum_const_zero, zero_add,
        zero_pow two_ne_zero, mul_zero, add_zero, ← sum_mul,
        sum_isingGibbsVec_eq_one 1 J h, one_mul] at h1
      exact h1) hu
  refine htail.trans_eq ?_
  have hσ_sq : σ_b ^ 2 = K * S := by
    dsimp only [σ_b]; rw [mul_pow, Real.sq_sqrt hK.le, Real.sq_sqrt hb.le]
  rw [hσ_sq]; congr 2; dsimp only [K, S]
  field_simp [(Real.exp_pos 2).ne', hC₁.ne', (Real.exp_pos (c₁ * M)).ne', hb.ne']

end ProbabilityTheory
