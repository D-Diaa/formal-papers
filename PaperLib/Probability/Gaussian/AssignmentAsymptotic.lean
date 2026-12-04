/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Discrepancy.GaussianSlab
public import Mathlib.Probability.HasLaw

import PaperLib.Probability.Concentration.SubgaussianMaximal
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Hall.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Asymptotic Maximum of the Gaussian Linear Assignment Problem

This module establishes non-asymptotic upper bounds, Hall-type matching tail bounds, second-moment
control, and the sharp first-order asymptotic $\mathbb{E}[M_n] / (n \sqrt{2 \log n}) \to 1$ for
the maximum-weight linear assignment
$$M_n(G) = \max_{\sigma \in S_n} \sum_{i=0}^{n-1} G_{i, \sigma(i)}$$
of an $n \times n$ matrix $G$ of independent standard normal entries. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.maxAssignmentWeight`: the maximum assignment weight
  $\max_{\sigma \in S_n} \sum_i A_{i, \sigma(i)}$ of a real $n \times n$ matrix `A`.
* `PaperLib.ProbabilityTheory.gaussianAssignmentMax`: canonical measurable realization of
  `maxAssignmentWeight` on the product coordinate space `(Fin n × Fin n) → ℝ` equipped with
  `Discrepancy.gaussianPi (Fin n × Fin n)`.

## Main results

* `PaperLib.ProbabilityTheory.integral_maxAssignmentWeight_le_sqrt_factorial`,
  `PaperLib.ProbabilityTheory.integral_maxAssignmentWeight_le`,
  `PaperLib.ProbabilityTheory.integral_gaussianAssignmentMax_le_sqrt_factorial`,
  `PaperLib.ProbabilityTheory.integral_gaussianAssignmentMax_le`,
  `PaperLib.ProbabilityTheory.integral_sq_gaussianAssignmentMax_le`: exact non-asymptotic upper
  bounds $\mathbb{E}[M_n] \le \sqrt{2 n \log(n!)} \le n \sqrt{2 \log n}$ and the $O(n^3)$
  second-moment bound $\mathbb{E}[M_n^2] \le n^3$ for all $n \in \mathbb{N}$.
* `PaperLib.ProbabilityTheory.exists_nonmatching_block_of_not_exists_perm`,
  `PaperLib.ProbabilityTheory.gaussianReal_real_Ici_lower_bound`,
  `PaperLib.ProbabilityTheory.gaussianPi_real_not_exists_perm_le`,
  `PaperLib.ProbabilityTheory.tendsto_gaussianPi_real_not_exists_perm_mul_pow`: deterministic Hall
  witness decomposition, explicit Gaussian upper-tail lower bound, non-asymptotic union bound, and
  super-polynomial decay for the threshold matching failure event.
* `PaperLib.ProbabilityTheory.tendsto_integral_gaussianAssignmentMax_div`,
  `PaperLib.ProbabilityTheory.tendsto_integral_maxAssignmentWeight_div`: the sharp asymptotic limit
  $\mathbb{E}[M_n] / (n \sqrt{2 \log n}) \to 1$ as $n \to \infty$, both on the canonical product
  Gaussian measure and for arbitrary independent standard Gaussian matrix arrays.
* `PaperLib.ProbabilityTheory.integral_gaussianAssignmentMax_zero`,
  `PaperLib.ProbabilityTheory.integral_gaussianAssignmentMax_one`,
  `PaperLib.ProbabilityTheory.exists_maxAssignmentWeight_strict_pos`: exact $n = 0, 1$ base values
  and a strictly positive $2 \times 2$ assignment witness.

## References

* D. J. Aldous, *The $\zeta(2)$ limit in the random assignment problem*, Random Structures &
  Algorithms **18** (2001), 381–418, `doi:10.1002/rsa.1015`.
* J. B. G. Frenk, M. van Houweninge, and A. H. G. Rinnooy Kan, *Order statistics and the linear
  assignment problem*, Computing **39** (1987), 165–174, `doi:10.1007/bf02310105`.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  Oxford, 2013, `doi:10.1093/acprof:oso/9780199535255.001.0001`.
* M. Talagrand, *Upper and Lower Bounds for Stochastic Processes*, Springer, Heidelberg, 2014,
  `doi:10.1007/978-3-642-54075-2`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

section Definitions

/-- The maximum linear assignment weight $\max_{\sigma \in S_n} \sum_{i=0}^{n-1} A_{i, \sigma(i)}$
of an $n \times n$ real matrix `A`. -/
def maxAssignmentWeight (n : ℕ) (A : Fin n → Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun σ : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, A i (σ i))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.maxAssignmentWeight`. -/
lemma maxAssignmentWeight_def (n : ℕ) (A : Fin n → Fin n → ℝ) :
    maxAssignmentWeight n A =
      Finset.univ.sup' Finset.univ_nonempty
        (fun σ : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, A i (σ i)) := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.maxAssignmentWeight`. -/
@[grind =]
lemma maxAssignmentWeight_apply (n : ℕ) (A : Fin n → Fin n → ℝ) :
    maxAssignmentWeight n A =
      Finset.univ.sup' Finset.univ_nonempty
        (fun σ : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, A i (σ i)) := by
  rfl

/-- Every permutation `σ : Equiv.Perm (Fin n)` bounds `maxAssignmentWeight n A` from below. -/
theorem sum_le_maxAssignmentWeight {n : ℕ} (A : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, A i (σ i) ≤ maxAssignmentWeight n A :=
  Finset.le_sup' (f := fun τ : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, A i (τ i)) (Finset.mem_univ σ)

/-- Continuity of `PaperLib.ProbabilityTheory.maxAssignmentWeight` in the matrix entries. -/
@[fun_prop]
theorem continuous_maxAssignmentWeight (n : ℕ) : Continuous (maxAssignmentWeight n) := by
  classical
  have hfun : maxAssignmentWeight n = fun A : Fin n → Fin n → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty
        (fun σ : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, A i (σ i)) := by
    ext A; exact maxAssignmentWeight_def n A
  rw [hfun]
  exact Continuous.finset_sup'_apply Finset.univ_nonempty fun σ _ ↦ by fun_prop

/-- Measurability of `PaperLib.ProbabilityTheory.maxAssignmentWeight`. -/
@[fun_prop]
theorem measurable_maxAssignmentWeight (n : ℕ) : Measurable (maxAssignmentWeight n) :=
  (continuous_maxAssignmentWeight n).measurable

/-- Pointwise bound on `|maxAssignmentWeight n A|` in terms of the rowwise maxima of `|A i j|`. -/
theorem abs_maxAssignmentWeight_le {n : ℕ} (hn : 0 < n) (A : Fin n → Fin n → ℝ) :
    |maxAssignmentWeight n A| ≤
      ∑ i : Fin n,
        Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j : Fin n ↦ |A i j|) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun τ : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, A i (τ i))
  rw [maxAssignmentWeight_def, hσ]
  calc |∑ i : Fin n, A i (σ i)|
      ≤ ∑ i : Fin n, |A i (σ i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ |A i j|) :=
        Finset.sum_le_sum fun i _ ↦
          Finset.le_sup' (f := fun j : Fin n ↦ |A i j|) (Finset.mem_univ (σ i))

/-- Canonical random assignment maximum `gaussianAssignmentMax n` on the coordinate space
`(Fin n × Fin n) → ℝ`. -/
def gaussianAssignmentMax (n : ℕ) (x : (Fin n × Fin n) → ℝ) : ℝ :=
  maxAssignmentWeight n (Function.curry x)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.gaussianAssignmentMax`. -/
lemma gaussianAssignmentMax_def (n : ℕ) :
    gaussianAssignmentMax n = fun x ↦ maxAssignmentWeight n (Function.curry x) := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.gaussianAssignmentMax`. -/
@[grind =]
lemma gaussianAssignmentMax_apply (n : ℕ) (x : (Fin n × Fin n) → ℝ) :
    gaussianAssignmentMax n x = maxAssignmentWeight n (Function.curry x) := by
  rfl

/-- Continuity of `PaperLib.ProbabilityTheory.gaussianAssignmentMax`. -/
@[fun_prop]
theorem continuous_gaussianAssignmentMax (n : ℕ) : Continuous (gaussianAssignmentMax n) := by
  have heq : gaussianAssignmentMax n =
      fun x ↦ maxAssignmentWeight n (fun i j ↦ x (i, j)) := by
    ext x; rw [gaussianAssignmentMax_apply]; rfl
  rw [heq]
  refine (continuous_maxAssignmentWeight n).comp ?_
  exact continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j)

/-- Measurability of `PaperLib.ProbabilityTheory.gaussianAssignmentMax`. -/
@[fun_prop]
theorem measurable_gaussianAssignmentMax (n : ℕ) : Measurable (gaussianAssignmentMax n) :=
  (continuous_gaussianAssignmentMax n).measurable

end Definitions

section MomentsAndUpperBound

private lemma hasSubgaussianMGF_sum_perm_of_iIndepFun {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : Fin n → Fin n → Ω → ℝ}
    (hIndep : iIndepFun (fun p : Fin n × Fin n ↦ G p.1 p.2) P)
    (hLaw : ∀ i j, HasLaw (G i j) (gaussianReal 0 1) P)
    (σ : Equiv.Perm (Fin n)) :
    HasSubgaussianMGF (fun ω ↦ ∑ i : Fin n, G i (σ i) ω) n P := by
  let ι_σ : Fin n → Fin n × Fin n := fun i ↦ (i, σ i)
  have hinj : Function.Injective ι_σ := fun i j h ↦ (Prod.ext_iff.mp h).1
  have hIndep_σ : iIndepFun (fun i ω ↦ G i (σ i) ω) P := hIndep.precomp hinj
  have hsub := hasSubgaussianMGF_sum_mul_of_hasLaw_gaussianReal hIndep_σ
    (fun i ↦ hLaw i (σ i)) (fun _ ↦ (1 : ℝ)) Finset.univ
  have hsum_eq : (fun ω ↦ ∑ i : Fin n, (1 : ℝ) * G i (σ i) ω) =
      fun ω ↦ ∑ i : Fin n, G i (σ i) ω := by
    ext ω; simp
  rw [hsum_eq] at hsub
  convert hsub using 1
  rw [show (n : ℝ≥0) = ∑ _k : Fin n, (1 : ℝ≥0) by simp]
  refine Finset.sum_congr rfl fun _ _ ↦ NNReal.eq ?_
  change (1 : ℝ) = (1 : ℝ) ^ 2 * 1
  norm_num

/-- Non-asymptotic factorial upper bound for an arbitrary independent standard Gaussian matrix:
$\mathbb{E}[M_n] \le \sqrt{2 n \log(n!)}$. -/
theorem integral_maxAssignmentWeight_le_sqrt_factorial {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : Fin n → Fin n → Ω → ℝ}
    (hIndep : iIndepFun (fun p : Fin n × Fin n ↦ G p.1 p.2) P)
    (hLaw : ∀ i j, HasLaw (G i j) (gaussianReal 0 1) P) :
    ∫ ω, maxAssignmentWeight n (fun i j ↦ G i j ω) ∂P ≤
      √(2 * (n : ℝ) * Real.log (Nat.factorial n : ℝ)) := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hsub : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      HasSubgaussianMGF (fun ω ↦ ∑ i : Fin n, G i (σ i) ω) n P :=
    fun σ _ ↦ hasSubgaussianMGF_sum_perm_of_iIndepFun hIndep hLaw σ
  have hbound := integral_sup'_le_of_hasSubgaussianMGF Finset.univ_nonempty hsub
  simp only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, NNReal.coe_natCast] at hbound
  have h1 : (1 : ℝ) ≤ (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hsqrt : √(2 * Real.log (Nat.factorial n : ℝ)) * √(n : ℝ) =
      √(2 * (n : ℝ) * Real.log (Nat.factorial n : ℝ)) := by
    rw [← Real.sqrt_mul (mul_nonneg two_pos.le (Real.log_nonneg h1))]
    congr 1
    ring
  have hmax : (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun σ : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, G i (σ i) ω)) =
      fun ω ↦ maxAssignmentWeight n (fun i j ↦ G i j ω) := by
    ext ω; rw [maxAssignmentWeight_apply]
  rw [hmax] at hbound
  exact hbound.trans_eq hsqrt

private lemma sqrt_two_mul_nat_mul_log_factorial_le (n : ℕ) :
    √(2 * (n : ℝ) * Real.log (Nat.factorial n : ℝ)) ≤ (n : ℝ) * √(2 * Real.log n) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hfact_le : Nat.factorial n ≤ n ^ n := Nat.factorial_le_pow n
  have hlog_le : Real.log (Nat.factorial n : ℝ) ≤ (n : ℝ) * Real.log n := by
    calc Real.log (Nat.factorial n : ℝ)
        ≤ Real.log ((n : ℝ) ^ n) :=
          Real.log_le_log (by exact_mod_cast Nat.factorial_pos n) (by exact_mod_cast hfact_le)
      _ = (n : ℝ) * Real.log n := Real.log_pow n n
  have hinner : 2 * (n : ℝ) * Real.log (Nat.factorial n : ℝ) ≤
      (n : ℝ) ^ 2 * (2 * Real.log n) := by
    calc 2 * (n : ℝ) * Real.log (Nat.factorial n : ℝ)
        ≤ 2 * (n : ℝ) * ((n : ℝ) * Real.log n) := by gcongr
      _ = (n : ℝ) ^ 2 * (2 * Real.log n) := by ring
  calc √(2 * (n : ℝ) * Real.log (Nat.factorial n : ℝ))
      ≤ √((n : ℝ) ^ 2 * (2 * Real.log n)) := Real.sqrt_le_sqrt hinner
    _ = √((n : ℝ) ^ 2) * √(2 * Real.log n) := Real.sqrt_mul (sq_nonneg _) _
    _ = (n : ℝ) * √(2 * Real.log n) := by rw [Real.sqrt_sq hn_pos.le]

/-- Non-asymptotic upper bound for an arbitrary independent standard Gaussian matrix:
$\mathbb{E}[M_n] \le n \sqrt{2 \log n}$ for all $n \in \mathbb{N}$. -/
theorem integral_maxAssignmentWeight_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : Fin n → Fin n → Ω → ℝ}
    (hIndep : iIndepFun (fun p : Fin n × Fin n ↦ G p.1 p.2) P)
    (hLaw : ∀ i j, HasLaw (G i j) (gaussianReal 0 1) P) :
    ∫ ω, maxAssignmentWeight n (fun i j ↦ G i j ω) ∂P ≤
      (n : ℝ) * √(2 * Real.log n) :=
  (integral_maxAssignmentWeight_le_sqrt_factorial hIndep hLaw).trans
    (sqrt_two_mul_nat_mul_log_factorial_le n)

private lemma iIndepFun_eval_gaussianPi (ι : Type*) [Fintype ι] :
    iIndepFun (fun i (x : ι → ℝ) ↦ x i) (Discrepancy.gaussianPi ι) := by
  rw [Discrepancy.gaussianPi_def]
  exact iIndepFun_pi fun _ ↦ aemeasurable_id

private lemma hasLaw_eval_gaussianPi {ι : Type*} [Fintype ι] (i : ι) :
    HasLaw (fun x : ι → ℝ ↦ x i) (gaussianReal 0 1) (Discrepancy.gaussianPi ι) :=
  (Discrepancy.measurePreserving_eval_gaussianPi i).hasLaw

/-- Integrability of `gaussianAssignmentMax n` under `Discrepancy.gaussianPi (Fin n × Fin n)`. -/
theorem integrable_gaussianAssignmentMax (n : ℕ) :
    Integrable (gaussianAssignmentMax n) (Discrepancy.gaussianPi (Fin n × Fin n)) := by
  have hIndep := iIndepFun_eval_gaussianPi (Fin n × Fin n)
  have hLaw : ∀ i j : Fin n,
      HasLaw (fun x : (Fin n × Fin n) → ℝ ↦ x (i, j))
        (gaussianReal 0 1) (Discrepancy.gaussianPi (Fin n × Fin n)) :=
    fun i j ↦ hasLaw_eval_gaussianPi (i, j)
  have hsub : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      HasSubgaussianMGF (fun x : (Fin n × Fin n) → ℝ ↦ ∑ i : Fin n, x (i, σ i)) n
        (Discrepancy.gaussianPi (Fin n × Fin n)) :=
    fun σ _ ↦ hasSubgaussianMGF_sum_perm_of_iIndepFun hIndep hLaw σ
  have hfun : gaussianAssignmentMax n =
      fun x ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun σ : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, x (i, σ i)) := by
    ext x
    rw [gaussianAssignmentMax_apply, maxAssignmentWeight_apply]
    rfl
  rw [hfun]
  exact HasSubgaussianMGF.integrable_sup' Finset.univ_nonempty hsub

/-- Non-asymptotic factorial upper bound on the canonical Gaussian product space:
$\mathbb{E}[M_n] \le \sqrt{2 n \log(n!)}$. -/
theorem integral_gaussianAssignmentMax_le_sqrt_factorial (n : ℕ) :
    ∫ x, gaussianAssignmentMax n x ∂Discrepancy.gaussianPi (Fin n × Fin n) ≤
      √(2 * (n : ℝ) * Real.log (Nat.factorial n : ℝ)) := by
  have hfun : gaussianAssignmentMax n =
      fun x ↦ maxAssignmentWeight n (fun i j ↦ x (i, j)) := by
    ext x; rw [gaussianAssignmentMax_apply]; rfl
  rw [hfun]
  exact integral_maxAssignmentWeight_le_sqrt_factorial
    (iIndepFun_eval_gaussianPi (Fin n × Fin n))
    (fun i j ↦ hasLaw_eval_gaussianPi (i, j))

/-- Non-asymptotic upper bound on the canonical Gaussian product space:
$\mathbb{E}[M_n] \le n \sqrt{2 \log n}$. -/
theorem integral_gaussianAssignmentMax_le (n : ℕ) :
    ∫ x, gaussianAssignmentMax n x ∂Discrepancy.gaussianPi (Fin n × Fin n) ≤
      (n : ℝ) * √(2 * Real.log n) :=
  (integral_gaussianAssignmentMax_le_sqrt_factorial n).trans
    (sqrt_two_mul_nat_mul_log_factorial_le n)

private lemma integrable_sq_gaussianReal :
    Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) := by
  have hmem : MemLp id (2 : ℝ≥0) (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hnorm : Integrable (fun t : ℝ ↦ |id t| ^ (2 : ℕ)) (gaussianReal 0 1) := by
    simpa only [Real.norm_eq_abs] using hmem.integrable_norm_pow (by norm_num)
  exact hnorm.congr (.of_forall fun t ↦ by simp [sq_abs])

private lemma gaussianAssignmentMax_sq_le {n : ℕ} (hn : 0 < n) (x : (Fin n × Fin n) → ℝ) :
    gaussianAssignmentMax n x ^ 2 ≤ (n : ℝ) * ∑ p : Fin n × Fin n, x p ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hpt : |gaussianAssignmentMax n x| ≤
      ∑ i : Fin n, Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ |x (i, j)|) := by
    rw [gaussianAssignmentMax_apply]
    exact abs_maxAssignmentWeight_le hn (Function.curry x)
  have hsq1 : gaussianAssignmentMax n x ^ 2 ≤
      (∑ i : Fin n, Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ |x (i, j)|)) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hpt 2
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ |x (i, j)|))
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  have hrow : ∀ i : Fin n,
      (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ |x (i, j)|)) ^ 2 ≤
        ∑ j : Fin n, x (i, j) ^ 2 := by
    intro i
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin n ↦ |x (i, j)|)
    rw [hj₀, sq_abs]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x (i, j))) (Finset.mem_univ j₀)
  calc gaussianAssignmentMax n x ^ 2
      ≤ (n : ℝ) * ∑ i : Fin n,
          (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ |x (i, j)|)) ^ 2 :=
        hsq1.trans hcs
    _ ≤ (n : ℝ) * ∑ i : Fin n, ∑ j : Fin n, x (i, j) ^ 2 := by
        gcongr with i
        exact hrow i
    _ = (n : ℝ) * ∑ p : Fin n × Fin n, x p ^ 2 := by
        rw [← Fintype.sum_prod_type']

/-- Square-integrability of `gaussianAssignmentMax n` under `Discrepancy.gaussianPi`. -/
theorem integrable_sq_gaussianAssignmentMax (n : ℕ) :
    Integrable (fun x ↦ gaussianAssignmentMax n x ^ 2)
      (Discrepancy.gaussianPi (Fin n × Fin n)) := by
  have hsq_int : ∀ p : Fin n × Fin n,
      Integrable (fun x : (Fin n × Fin n) → ℝ ↦ x p ^ 2)
        (Discrepancy.gaussianPi (Fin n × Fin n)) := by
    intro p
    have hlaw : HasLaw (fun x : (Fin n × Fin n) → ℝ ↦ x p) (gaussianReal 0 1)
        (Discrepancy.gaussianPi (Fin n × Fin n)) := hasLaw_eval_gaussianPi p
    exact hlaw.integrable_comp integrable_sq_gaussianReal
  have hsum_int : Integrable (fun x : (Fin n × Fin n) → ℝ ↦
      (n : ℝ) * ∑ p : Fin n × Fin n, x p ^ 2)
      (Discrepancy.gaussianPi (Fin n × Fin n)) :=
    (integrable_finsetSum Finset.univ fun p _ ↦ hsq_int p).const_mul (n : ℝ)
  refine hsum_int.mono' ((measurable_gaussianAssignmentMax n).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [gaussianAssignmentMax_apply, maxAssignmentWeight_apply]
  · exact gaussianAssignmentMax_sq_le (Nat.pos_of_ne_zero hn0) x

/-- Explicit $O(n^3)$ second-moment bound $\mathbb{E}[M_n^2] \le n^3$. -/
theorem integral_sq_gaussianAssignmentMax_le (n : ℕ) :
    ∫ x, gaussianAssignmentMax n x ^ 2 ∂Discrepancy.gaussianPi (Fin n × Fin n) ≤
      (n : ℝ) ^ 3 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [gaussianAssignmentMax_apply, maxAssignmentWeight_apply]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hsq_int : ∀ p : Fin n × Fin n,
      Integrable (fun x : (Fin n × Fin n) → ℝ ↦ x p ^ 2)
        (Discrepancy.gaussianPi (Fin n × Fin n)) := by
    intro p
    exact (hasLaw_eval_gaussianPi p).integrable_comp integrable_sq_gaussianReal
  have hsq_val : ∀ p : Fin n × Fin n,
      ∫ x, x p ^ 2 ∂Discrepancy.gaussianPi (Fin n × Fin n) = 1 := by
    intro p
    have hlaw : HasLaw (fun x : (Fin n × Fin n) → ℝ ↦ x p) (gaussianReal 0 1)
        (Discrepancy.gaussianPi (Fin n × Fin n)) := hasLaw_eval_gaussianPi p
    have hcomp := hlaw.integral_comp (measurable_id.pow_const 2).aestronglyMeasurable
    dsimp only [Function.comp_def, id_eq] at hcomp
    rw [hcomp, TauCeti.Probability.integral_sq_gaussianReal 0 1]
    norm_num
  have hsum_int : Integrable (fun x : (Fin n × Fin n) → ℝ ↦
      (n : ℝ) * ∑ p : Fin n × Fin n, x p ^ 2)
      (Discrepancy.gaussianPi (Fin n × Fin n)) :=
    (integrable_finsetSum Finset.univ fun p _ ↦ hsq_int p).const_mul (n : ℝ)
  have hmono : ∫ x, gaussianAssignmentMax n x ^ 2 ∂Discrepancy.gaussianPi (Fin n × Fin n) ≤
      ∫ x, (n : ℝ) * ∑ p : Fin n × Fin n, x p ^ 2
        ∂Discrepancy.gaussianPi (Fin n × Fin n) :=
    integral_mono (integrable_sq_gaussianAssignmentMax n) hsum_int
      (gaussianAssignmentMax_sq_le hn_pos)
  refine hmono.trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ fun p _ ↦ hsq_int p]
  simp_rw [hsq_val]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_mul]
  ring

end MomentsAndUpperBound

section HallLowerBound

/-- **Hall's Marriage witness decomposition**: if a bipartite relation `R` on `Fin n` admits no
perfect matching permutation, then there exists `k ∈ [1, (n + 1) / 2]` and subsets `S, T` of
sizes `(k, n - k + 1)` or `(n - k + 1, k)` with no `R`-edges between `S` and `T`. -/
theorem exists_nonmatching_block_of_not_exists_perm {n : ℕ} (R : Fin n → Fin n → Prop)
    (hno : ¬ ∃ σ : Equiv.Perm (Fin n), ∀ i, R i (σ i)) :
    ∃ k ∈ Finset.Icc 1 ((n + 1) / 2),
      (∃ S T : Finset (Fin n), S.card = k ∧ T.card = n - k + 1 ∧
        ∀ i ∈ S, ∀ j ∈ T, ¬ R i j) ∨
      (∃ S T : Finset (Fin n), S.card = n - k + 1 ∧ T.card = k ∧
        ∀ i ∈ S, ∀ j ∈ T, ¬ R i j) := by
  classical
  let N : Fin n → Finset (Fin n) := fun i ↦ Finset.univ.filter (fun j ↦ R i j)
  have hnot_hall : ¬ ∀ S : Finset (Fin n), S.card ≤ (S.biUnion N).card := by
    intro hhall
    obtain ⟨f, hf_inj, hf_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hhall
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
    refine hno ⟨Equiv.ofBijective f hf_bij, fun i ↦ ?_⟩
    simpa [N] using hf_mem i
  push Not at hnot_hall
  obtain ⟨S, hS⟩ := hnot_hall
  let T : Finset (Fin n) := Finset.univ \ S.biUnion N
  have hS_pos : 1 ≤ S.card := Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt hS)
  have hST_void : ∀ i ∈ S, ∀ j ∈ T, ¬ R i j := by
    intro i hi j hj hR
    have hj_in : j ∈ S.biUnion N := Finset.mem_biUnion.mpr ⟨i, hi, by simp [N, hR]⟩
    exact (Finset.mem_sdiff.mp hj).2 hj_in
  have hT_card : T.card = n - (S.biUnion N).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hbi_le : (S.biUnion N).card ≤ n := by
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (S.biUnion N)
  have hsum_ge : n + 1 ≤ S.card + T.card := by omega
  have hS_le_n : S.card ≤ n := by
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S
  have hT_le_n : T.card ≤ n := by omega
  have hT_pos : 1 ≤ T.card := by omega
  let m := (n + 1) / 2
  have hm_pos : 1 ≤ m := by omega
  by_cases hSm : S.card ≤ m
  · refine ⟨S.card, Finset.mem_Icc.mpr ⟨hS_pos, hSm⟩, Or.inl ?_⟩
    obtain ⟨T₁, hT₁_sub, hT₁⟩ :=
      Finset.exists_subset_card_eq (show n - S.card + 1 ≤ T.card by omega)
    exact ⟨S, T₁, rfl, hT₁, fun i hi j hj ↦ hST_void i hi j (hT₁_sub hj)⟩
  · by_cases hTm : T.card ≤ m
    · refine ⟨T.card, Finset.mem_Icc.mpr ⟨hT_pos, hTm⟩, Or.inr ?_⟩
      obtain ⟨S₁, hS₁_sub, hS₁⟩ :=
        Finset.exists_subset_card_eq (show n - T.card + 1 ≤ S.card by omega)
      exact ⟨S₁, T, hS₁, rfl, fun i hi j hj ↦ hST_void i (hS₁_sub hi) j hj⟩
    · refine ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, le_rfl⟩, Or.inl ?_⟩
      obtain ⟨S₁, hS₁_sub, hS₁⟩ := Finset.exists_subset_card_eq (show m ≤ S.card by omega)
      obtain ⟨T₁, hT₁_sub, hT₁⟩ :=
        Finset.exists_subset_card_eq (show n - m + 1 ≤ T.card by omega)
      exact ⟨S₁, T₁, hS₁, hT₁, fun i hi j hj ↦ hST_void i (hS₁_sub hi) j (hT₁_sub hj)⟩

/-- Explicit upper-tail lower bound for the standard normal distribution: for every $s \ge 0$,
$\frac{1}{\sqrt{2\pi}} e^{-3/2} \frac{1}{s+1} e^{-s^2/2} \le \mathcal{N}(0,1)([s, \infty))$. -/
theorem gaussianReal_real_Ici_lower_bound {s : ℝ} (hs : 0 ≤ s) :
    ((√(2 * π))⁻¹ * Real.exp (-3 / 2) / (s + 1)) * Real.exp (-s ^ 2 / 2) ≤
      (gaussianReal 0 1).real (Ici s) := by
  let t : ℝ := 1 / (s + 1)
  have hs1 : 0 < s + 1 := by linarith
  have hmul := TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal
    (m := 0) (v := 1) (s := s) (t := t) hs
  have hpdf : gaussianPDFReal 0 1 (s + t) =
      (√(2 * π))⁻¹ * Real.exp (-(s + t) ^ 2 / 2) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    congr 2
    ring
  have hquad : (s + t) ^ 2 ≤ s ^ 2 + 3 := by
    have hst : 2 * s * t ≤ 2 := by
      have hle : s / (s + 1) ≤ 1 := (div_le_one hs1).mpr (by linarith)
      calc 2 * s * t = 2 * (s / (s + 1)) := by dsimp [t]; ring
        _ ≤ 2 * 1 := by gcongr
        _ = 2 := mul_one 2
    have ht2 : t ^ 2 ≤ 1 := by
      have h1 : t ≤ 1 := by
        dsimp [t]
        exact div_le_one_of_le₀ (by linarith) hs1.le
      have ht0 : 0 ≤ t := by dsimp [t]; positivity
      nlinarith
    linarith [show (s + t) ^ 2 = s ^ 2 + 2 * s * t + t ^ 2 by ring]
  have hexp : Real.exp (-3 / 2) * Real.exp (-s ^ 2 / 2) ≤ Real.exp (-(s + t) ^ 2 / 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hcomb : ((√(2 * π))⁻¹ * Real.exp (-3 / 2) / (s + 1)) * Real.exp (-s ^ 2 / 2) ≤
      t * gaussianPDFReal 0 1 (s + t) := by
    rw [hpdf]
    calc ((√(2 * π))⁻¹ * Real.exp (-3 / 2) / (s + 1)) * Real.exp (-s ^ 2 / 2)
        = (1 / (s + 1)) * ((√(2 * π))⁻¹ * (Real.exp (-3 / 2) * Real.exp (-s ^ 2 / 2))) := by
          ring
      _ ≤ t * ((√(2 * π))⁻¹ * Real.exp (-(s + t) ^ 2 / 2)) := by
          gcongr
  exact hcomb.trans (hmul.trans (measureReal_mono Ioi_subset_Ici_self))

private lemma gaussianPi_real_block_lt_eq {n : ℕ} (S T : Finset (Fin n)) (t : ℝ) :
    (Discrepancy.gaussianPi (Fin n × Fin n)).real
        {x : (Fin n × Fin n) → ℝ | ∀ i ∈ S, ∀ j ∈ T, x (i, j) < t} =
      (1 - (gaussianReal 0 1).real (Ici t)) ^ (S.card * T.card) := by
  let A : Finset (Fin n × Fin n) := S ×ˢ T
  have hset : {x : (Fin n × Fin n) → ℝ | ∀ i ∈ S, ∀ j ∈ T, x (i, j) < t} =
      Set.univ.pi (fun p : Fin n × Fin n ↦ if p ∈ A then Iio t else univ) := by
    ext x
    simp only [mem_ofPred_eq, mem_univ_pi, A, Finset.mem_product]
    constructor
    · intro h ⟨i, j⟩
      split_ifs with hp
      · exact h i hp.1 j hp.2
      · trivial
    · intro h i hi j hj
      have hx := h (i, j)
      simpa [hi, hj] using hx
  have hcompl : (gaussianReal 0 1).real (Iio t) = 1 - (gaussianReal 0 1).real (Ici t) := by
    have hIio : Iio t = (Ici t)ᶜ := by ext z; simp
    rw [hIio, measureReal_compl measurableSet_Ici, probReal_univ]
  rw [hset, measureReal_def, Discrepancy.gaussianPi_def, Measure.pi_pi]
  simp only [ENNReal.toReal_prod]
  have hfactor : ∀ p : Fin n × Fin n,
      ((gaussianReal 0 1) (if p ∈ A then Iio t else univ)).toReal =
        if p ∈ A then (1 - (gaussianReal 0 1).real (Ici t)) else 1 := by
    intro p
    split_ifs with hp
    · rw [← hcompl, measureReal_def]
    · simp
  simp_rw [hfactor, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_mem_eq_inter, Finset.univ_inter, A, Finset.card_product]

private lemma gaussianPi_real_iUnion_block_lt_le (n a b : ℕ) (t : ℝ) :
    (Discrepancy.gaussianPi (Fin n × Fin n)).real
        (⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          ⋃ T ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
            {x : (Fin n × Fin n) → ℝ | ∀ i ∈ S, ∀ j ∈ T, x (i, j) < t}) ≤
      (n.choose a : ℝ) * (n.choose b : ℝ) *
        (1 - (gaussianReal 0 1).real (Ici t)) ^ (a * b) := by
  let B : Finset (Fin n) → Finset (Fin n) → Set ((Fin n × Fin n) → ℝ) :=
    fun S T ↦ {x | ∀ i ∈ S, ∀ j ∈ T, x (i, j) < t}
  let p : ℝ := (gaussianReal 0 1).real (Ici t)
  calc (Discrepancy.gaussianPi (Fin n × Fin n)).real
          (⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
            ⋃ T ∈ (Finset.univ : Finset (Fin n)).powersetCard b, B S T)
      ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          (Discrepancy.gaussianPi (Fin n × Fin n)).real
            (⋃ T ∈ (Finset.univ : Finset (Fin n)).powersetCard b, B S T) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
            (Discrepancy.gaussianPi (Fin n × Fin n)).real (B S T) :=
        Finset.sum_le_sum fun S _ ↦ measureReal_biUnion_finset_le _ _
    _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard b, (1 - p) ^ (a * b) := by
        refine Finset.sum_congr rfl fun S hS ↦ Finset.sum_congr rfl fun T hT ↦ ?_
        rw [gaussianPi_real_block_lt_eq, (Finset.mem_powersetCard.mp hS).2,
          (Finset.mem_powersetCard.mp hT).2]
    _ = (n.choose a : ℝ) * (n.choose b : ℝ) * (1 - p) ^ (a * b) := by
        simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring

/-- Non-asymptotic Hall union bound for the Gaussian assignment failure event:
$$\mathbb{P}\bigl(\neg\exists \sigma \in S_n,\, \forall i,\, G_{i,\sigma(i)} \ge t\bigr) \le
2 \sum_{k=1}^{\lfloor (n+1)/2 \rfloor} \binom{n}{k}\binom{n}{k-1}(1 - p_t)^{k(n-k+1)}$$
where $p_t = \mathcal{N}(0, 1)([t, \infty))$. -/
theorem gaussianPi_real_not_exists_perm_le {n : ℕ} (t : ℝ) :
    (Discrepancy.gaussianPi (Fin n × Fin n)).real
        {x : (Fin n × Fin n) → ℝ | ¬ ∃ σ : Equiv.Perm (Fin n), ∀ i, t ≤ x (i, σ i)} ≤
      2 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose k : ℝ) * (n.choose (k - 1) : ℝ) *
          (1 - (gaussianReal 0 1).real (Ici t)) ^ (k * (n - k + 1)) := by
  let F : Set ((Fin n × Fin n) → ℝ) :=
    {x | ¬ ∃ σ : Equiv.Perm (Fin n), ∀ i, t ≤ x (i, σ i)}
  let B : Finset (Fin n) → Finset (Fin n) → Set ((Fin n × Fin n) → ℝ) :=
    fun S T ↦ {x | ∀ i ∈ S, ∀ j ∈ T, x (i, j) < t}
  let L : ℕ → Set ((Fin n × Fin n) → ℝ) := fun k ↦
    ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ⋃ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k + 1), B S T
  let Rset : ℕ → Set ((Fin n × Fin n) → ℝ) := fun k ↦
    ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k + 1),
      ⋃ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k, B S T
  have hsub : F ⊆ ⋃ k ∈ Finset.Icc 1 ((n + 1) / 2), (L k ∪ Rset k) := by
    intro x hx
    classical
    obtain ⟨k, hk, hblk⟩ := exists_nonmatching_block_of_not_exists_perm
      (fun i j ↦ t ≤ x (i, j)) hx
    refine Set.mem_iUnion₂.mpr ⟨k, hk, ?_⟩
    rcases hblk with ⟨S, T, hS, hT, hvoid⟩ | ⟨S, T, hS, hT, hvoid⟩
    · refine Or.inl (Set.mem_iUnion₂.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        hS⟩, Set.mem_iUnion₂.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩, ?_⟩⟩)
      intro i hi j hj
      exact lt_of_not_ge (hvoid i hi j hj)
    · refine Or.inr (Set.mem_iUnion₂.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        hS⟩, Set.mem_iUnion₂.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩, ?_⟩⟩)
      intro i hi j hj
      exact lt_of_not_ge (hvoid i hi j hj)
  let p : ℝ := (gaussianReal 0 1).real (Ici t)
  have hsymm_choose : ∀ k ∈ Finset.Icc 1 ((n + 1) / 2),
      n.choose (n - k + 1) = n.choose (k - 1) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk2 : k ≤ (n + 1) / 2 := (Finset.mem_Icc.mp hk).2
    have hidx : n - (k - 1) = n - k + 1 := by omega
    rw [← hidx, Nat.choose_symm (by omega)]
  have hL_le : ∀ k ∈ Finset.Icc 1 ((n + 1) / 2),
      (Discrepancy.gaussianPi (Fin n × Fin n)).real (L k) ≤
        (n.choose k : ℝ) * (n.choose (k - 1) : ℝ) * (1 - p) ^ (k * (n - k + 1)) := by
    intro k hk
    simpa only [hsymm_choose k hk] using gaussianPi_real_iUnion_block_lt_le n k (n - k + 1) t
  have hR_le : ∀ k ∈ Finset.Icc 1 ((n + 1) / 2),
      (Discrepancy.gaussianPi (Fin n × Fin n)).real (Rset k) ≤
        (n.choose k : ℝ) * (n.choose (k - 1) : ℝ) * (1 - p) ^ (k * (n - k + 1)) := by
    intro k hk
    have h := gaussianPi_real_iUnion_block_lt_le n (n - k + 1) k t
    rw [hsymm_choose k hk, mul_comm (n - k + 1) k] at h
    linarith
  calc (Discrepancy.gaussianPi (Fin n × Fin n)).real F
      ≤ (Discrepancy.gaussianPi (Fin n × Fin n)).real
          (⋃ k ∈ Finset.Icc 1 ((n + 1) / 2), (L k ∪ Rset k)) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
          (Discrepancy.gaussianPi (Fin n × Fin n)).real (L k ∪ Rset k) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
          ((Discrepancy.gaussianPi (Fin n × Fin n)).real (L k) +
            (Discrepancy.gaussianPi (Fin n × Fin n)).real (Rset k)) :=
        Finset.sum_le_sum fun k _ ↦ measureReal_union_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
          2 * ((n.choose k : ℝ) * (n.choose (k - 1) : ℝ) * (1 - p) ^ (k * (n - k + 1))) :=
        Finset.sum_le_sum fun k hk ↦ by linarith [hL_le k hk, hR_le k hk]
    _ = 2 * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
          (n.choose k : ℝ) * (n.choose (k - 1) : ℝ) * (1 - p) ^ (k * (n - k + 1)) := by
        rw [Finset.mul_sum]

/-- Super-polynomial decay of the threshold failure probability: for any $\varepsilon \in (0, 1)$
and $t_n = \sqrt{2(1 - \varepsilon)\log n}$, the probability that no permutation has all entries
at least $t_n$ satisfies $n^4 \cdot \mathbb{P}(F_n) \to 0$ as $n \to \infty$. -/
theorem tendsto_gaussianPi_real_not_exists_perm_mul_pow {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℕ ↦
        (Discrepancy.gaussianPi (Fin n × Fin n)).real
          {x : (Fin n × Fin n) → ℝ |
            ¬ ∃ σ : Equiv.Perm (Fin n), ∀ i, √(2 * (1 - ε) * Real.log n) ≤ x (i, σ i)} *
          (n : ℝ) ^ 4)
      atTop (𝓝 0) := by
  -- Step 1: obtain asymptotic ratio and log thresholds so the tail lower bound applies.
  let c₀ : ℝ := (√(2 * π))⁻¹ * Real.exp (-3 / 2)
  have hlog_o : (fun x : ℝ ↦ (Real.log x) ^ (3 / 2 : ℝ)) =o[atTop] fun x : ℝ ↦ x ^ ε :=
    isLittleO_log_rpow_rpow_atTop (3 / 2) hε0
  have hdiv0 : Tendsto (fun x : ℝ ↦ (Real.log x) ^ (3 / 2 : ℝ) / x ^ ε) atTop (𝓝 0) :=
    hlog_o.tendsto_div_nhds_zero
  have hev_ratio : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ (3 / 2 : ℝ) / x ^ ε ≤ c₀ / 48 :=
    hdiv0.eventually (Iic_mem_nhds (by positivity))
  have hev_nat : ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ (Real.log n) ^ (3 / 2 : ℝ) / (n : ℝ) ^ ε ≤ c₀ / 48 ∧
        1 ≤ Real.log n ∧ √(2 * (1 - ε) * Real.log n) + 1 ≤ 3 * √(Real.log n) := by
    refine ((eventually_ge_atTop 2).and (tendsto_natCast_atTop_atTop.eventually hev_ratio)).and
      ((tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1)).and
        (eventually_ge_atTop 3)) |>.mono fun n ⟨⟨hn2, hrat⟩, ⟨hlog1, _⟩⟩ ↦ ?_
    refine ⟨hn2, hrat, hlog1, ?_⟩
    have hsq1 : √(2 * (1 - ε) * Real.log n) ≤ √2 * √(Real.log n) := by
      rw [mul_assoc, Real.sqrt_mul (by linarith)]
      have h1 : √((1 - ε) * Real.log n) ≤ √(Real.log n) :=
        Real.sqrt_le_sqrt (mul_le_of_le_one_left (by linarith) (by linarith))
      gcongr
    have hsq2 : √2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h1_le_sqrt : 1 ≤ √(Real.log n) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hlog1
    nlinarith
  -- Step 2: bound the failure probability by `2 * n ^ (-5)` via the Hall union bound.
  have hbound : ∀ᶠ n : ℕ in atTop,
      (Discrepancy.gaussianPi (Fin n × Fin n)).real
          {x : (Fin n × Fin n) → ℝ |
            ¬ ∃ σ : Equiv.Perm (Fin n), ∀ i, √(2 * (1 - ε) * Real.log n) ≤ x (i, σ i)} *
          (n : ℝ) ^ 4 ≤
        2 * (n : ℝ) ^ (-1 : ℝ) := by
    refine hev_nat.mono fun n ⟨hn2, hrat, hlog1, hadd_le⟩ ↦ ?_
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by positivity
    let t : ℝ := √(2 * (1 - ε) * Real.log n)
    have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
    let p : ℝ := (gaussianReal 0 1).real (Ici t)
    have hp_le1 : p ≤ 1 := by
      simpa only [p, probReal_univ] using
        measureReal_mono (Set.subset_univ (Ici t)) (measure_ne_top (gaussianReal 0 1) Set.univ)
    have hp_nonneg : 0 ≤ p := measureReal_nonneg
    have ht_sq : t ^ 2 / 2 = (1 - ε) * Real.log n := by
      rw [Real.sq_sqrt (mul_nonneg (mul_nonneg two_pos.le (by linarith)) (by linarith))]
      ring
    have hexp_t : Real.exp (-t ^ 2 / 2) = (n : ℝ) ^ (ε - 1) := by
      rw [show -t ^ 2 / 2 = -(t ^ 2 / 2) by ring, ht_sq,
        show -((1 - ε) * Real.log n) = (ε - 1) * Real.log n by ring,
        Real.rpow_def_of_pos hn_pos, mul_comm]
    have hp_low : (c₀ / (3 * √(Real.log n))) * (n : ℝ) ^ (ε - 1) ≤ p := by
      have h1 := gaussianReal_real_Ici_lower_bound ht_nonneg
      change c₀ / (t + 1) * Real.exp (-t ^ 2 / 2) ≤ p at h1
      rw [hexp_t] at h1
      have hden : c₀ / (3 * √(Real.log n)) ≤ c₀ / (t + 1) := by gcongr
      exact (mul_le_mul_of_nonneg_right hden (Real.rpow_nonneg hn_pos.le _)).trans h1
    have hpn_ge : 16 * Real.log n ≤ p * (n : ℝ) := by
      have hpow_split : (n : ℝ) ^ (ε - 1) * (n : ℝ) = (n : ℝ) ^ ε := by
        calc (n : ℝ) ^ (ε - 1) * (n : ℝ)
            = (n : ℝ) ^ (ε - 1) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ ((ε - 1) + 1) := (Real.rpow_add hn_pos _ _).symm
          _ = (n : ℝ) ^ ε := by ring_nf
      have hlog_pow : (Real.log n) ^ (3 / 2 : ℝ) = Real.log n * √(Real.log n) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith),
          Real.rpow_one, Real.sqrt_eq_rpow]
      have hr1 : 48 * (Real.log n * √(Real.log n)) ≤ c₀ * (n : ℝ) ^ ε := by
        rw [← hlog_pow]
        have hrat' := (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos ε)).mp hrat
        linarith
      have hpn_ge' : (c₀ / (3 * √(Real.log n))) * (n : ℝ) ^ ε ≤ p * (n : ℝ) := by
        calc (c₀ / (3 * √(Real.log n))) * (n : ℝ) ^ ε
            = (c₀ / (3 * √(Real.log n))) * ((n : ℝ) ^ (ε - 1) * (n : ℝ)) := by rw [hpow_split]
          _ = ((c₀ / (3 * √(Real.log n))) * (n : ℝ) ^ (ε - 1)) * (n : ℝ) := by ring
          _ ≤ p * (n : ℝ) := mul_le_mul_of_nonneg_right hp_low hn_pos.le
      have h48 : 16 * Real.log n ≤ (c₀ / (3 * √(Real.log n))) * (n : ℝ) ^ ε := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      exact h48.trans hpn_ge'
    have hexp_pn : Real.exp (-p * (n : ℝ) / 2) ≤ (n : ℝ) ^ (-8 : ℝ) := by
      calc Real.exp (-p * (n : ℝ) / 2)
          ≤ Real.exp (-8 * Real.log n) := Real.exp_le_exp.mpr (by linarith)
        _ = (n : ℝ) ^ (-8 : ℝ) := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]
    -- Step 3: bound each Hall summand by `r ^ k ≤ n ^ (-6)`.
    let r : ℝ := (n : ℝ) ^ 2 * Real.exp (-p * (n : ℝ) / 2)
    have hr_nonneg : 0 ≤ r := by positivity
    have hr_le : r ≤ (n : ℝ) ^ (-6 : ℝ) := by
      calc r = (n : ℝ) ^ (2 : ℝ) * Real.exp (-p * (n : ℝ) / 2) := by
              rw [show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 by norm_cast]
        _ ≤ (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-8 : ℝ) :=
            mul_le_mul_of_nonneg_left hexp_pn (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (-6 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
    have hr_le_one : r ≤ 1 := by
      refine hr_le.trans ?_
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num)
    have hhall := gaussianPi_real_not_exists_perm_le (n := n) t
    have hsum_le :
        ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
          (n.choose k : ℝ) * (n.choose (k - 1) : ℝ) * (1 - p) ^ (k * (n - k + 1)) ≤
        (n : ℝ) * (n : ℝ) ^ (-6 : ℝ) := by
      have hterm_le : ∀ k ∈ Finset.Icc 1 ((n + 1) / 2),
          (n.choose k : ℝ) * (n.choose (k - 1) : ℝ) * (1 - p) ^ (k * (n - k + 1)) ≤
            (n : ℝ) ^ (-6 : ℝ) := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk2 : k ≤ (n + 1) / 2 := (Finset.mem_Icc.mp hk).2
        have hch1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow n k
        have hch2 : (n.choose (k - 1) : ℝ) ≤ (n : ℝ) ^ k := by
          have hc : n.choose (k - 1) ≤ n ^ (k - 1) := Nat.choose_le_pow n (k - 1)
          have hp : n ^ (k - 1) ≤ n ^ k := Nat.pow_le_pow_right hn1 (Nat.sub_le k 1)
          exact_mod_cast hc.trans hp
        have h1p : (1 - p) ^ (k * (n - k + 1)) ≤ Real.exp (-p * (n : ℝ) / 2) ^ k := by
          have h1p_exp : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
          have hpow1 : (1 - p) ^ (k * (n - k + 1)) ≤
              (Real.exp (-p)) ^ (k * (n - k + 1)) :=
            pow_le_pow_left₀ (by linarith) h1p_exp _
          have hhalf : (n : ℝ) / 2 ≤ (n - k + 1 : ℕ) := by
            have : n ≤ 2 * (n - k + 1) := by omega
            have : (n : ℝ) ≤ 2 * ((n - k + 1 : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          have hexp_half : (Real.exp (-p)) ^ (n - k + 1) ≤ Real.exp (-p * (n : ℝ) / 2) := by
            rw [← Real.exp_nat_mul]
            refine Real.exp_le_exp.mpr ?_
            nlinarith
          calc (1 - p) ^ (k * (n - k + 1))
              ≤ (Real.exp (-p)) ^ (k * (n - k + 1)) := hpow1
            _ = ((Real.exp (-p)) ^ (n - k + 1)) ^ k := by rw [mul_comm, pow_mul]
            _ ≤ (Real.exp (-p * (n : ℝ) / 2)) ^ k :=
                pow_le_pow_left₀ (pow_nonneg (Real.exp_nonneg _) _) hexp_half k
        calc (n.choose k : ℝ) * (n.choose (k - 1) : ℝ) * (1 - p) ^ (k * (n - k + 1))
            ≤ (n : ℝ) ^ k * (n : ℝ) ^ k * Real.exp (-p * (n : ℝ) / 2) ^ k := by gcongr
          _ = r ^ k := by dsimp [r]; ring
          _ ≤ r ^ 1 := pow_le_pow_of_le_one hr_nonneg hr_le_one hk1
          _ = r := pow_one r
          _ ≤ (n : ℝ) ^ (-6 : ℝ) := hr_le
      calc ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
            (n.choose k : ℝ) * (n.choose (k - 1) : ℝ) * (1 - p) ^ (k * (n - k + 1))
          ≤ ∑ _k ∈ Finset.Icc 1 ((n + 1) / 2), (n : ℝ) ^ (-6 : ℝ) :=
            Finset.sum_le_sum hterm_le
        _ = ((Finset.Icc 1 ((n + 1) / 2)).card : ℝ) * (n : ℝ) ^ (-6 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (n : ℝ) ^ (-6 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
            rw [Nat.card_Icc]
            exact_mod_cast (by omega : (n + 1) / 2 + 1 - 1 ≤ n)
    calc (Discrepancy.gaussianPi (Fin n × Fin n)).real
            {x : (Fin n × Fin n) → ℝ |
              ¬ ∃ σ : Equiv.Perm (Fin n), ∀ i, t ≤ x (i, σ i)} * (n : ℝ) ^ 4
        ≤ (2 * ((n : ℝ) * (n : ℝ) ^ (-6 : ℝ))) * (n : ℝ) ^ 4 := by
          gcongr
          exact hhall.trans (mul_le_mul_of_nonneg_left hsum_le (by norm_num))
      _ = 2 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-6 : ℝ) * (n : ℝ) ^ (4 : ℝ)) := by
          rw [Real.rpow_one, show (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ 4 by norm_cast]
          ring
      _ = 2 * (n : ℝ) ^ (-1 : ℝ) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          norm_num
  -- Step 4: conclude convergence to `0` by squeezing against `2 * n ^ (-1)`.
  have hlim_rhs : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ x ^ (-1 : ℝ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop zero_lt_one
    simpa only [mul_zero, Function.comp_def] using
      (h0.comp tendsto_natCast_atTop_atTop).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg measureReal_nonneg (by positivity))
    hbound hlim_rhs

end HallLowerBound

section MainAsymptotic

private lemma measurableSet_not_exists_perm (n : ℕ) (t : ℝ) :
    MeasurableSet {x : (Fin n × Fin n) → ℝ |
      ¬ ∃ σ : Equiv.Perm (Fin n), ∀ i, t ≤ x (i, σ i)} := by
  have heq : {x : (Fin n × Fin n) → ℝ |
      ¬ ∃ σ : Equiv.Perm (Fin n), ∀ i, t ≤ x (i, σ i)} =
      (⋃ σ : Equiv.Perm (Fin n), ⋂ i : Fin n,
        {x : (Fin n × Fin n) → ℝ | t ≤ x (i, σ i)})ᶜ := by
    ext x; simp
  rw [heq]
  refine (MeasurableSet.iUnion fun σ ↦ MeasurableSet.iInter fun i ↦ ?_).compl
  exact measurableSet_le measurable_const (measurable_pi_apply (i, σ i))

private lemma neg_setIntegral_gaussianAssignmentMax_le {n : ℕ} (hn : 1 ≤ n)
    (F : Set ((Fin n × Fin n) → ℝ)) (hF : MeasurableSet F) :
    -∫ x in F, gaussianAssignmentMax n x ∂Discrepancy.gaussianPi (Fin n × Fin n) ≤
      ((n : ℝ) ^ 4 * (Discrepancy.gaussianPi (Fin n × Fin n)).real F + (n : ℝ)⁻¹) / 2 := by
  let P := Discrepancy.gaussianPi (Fin n × Fin n)
  have hn_pos : (0 : ℝ) < n := by positivity
  let c : ℝ := ((n : ℝ) ^ 4)⁻¹
  have hc_pos : 0 < c := by positivity
  have hc_inv : c⁻¹ = (n : ℝ) ^ 4 := inv_inv _
  have hint_M : Integrable (gaussianAssignmentMax n) P := integrable_gaussianAssignmentMax n
  have hint_M2 : Integrable (fun x ↦ gaussianAssignmentMax n x ^ 2) P :=
    integrable_sq_gaussianAssignmentMax n
  have hpt : ∀ x, |gaussianAssignmentMax n x| ≤
      (c⁻¹ + c * gaussianAssignmentMax n x ^ 2) / 2 := by
    intro x
    have hmul : 2 * c * |gaussianAssignmentMax n x| ≤
        1 + c ^ 2 * gaussianAssignmentMax n x ^ 2 := by
      calc 2 * c * |gaussianAssignmentMax n x|
          ≤ 1 + c ^ 2 * |gaussianAssignmentMax n x| ^ 2 := by
            nlinarith [sq_nonneg (1 - c * |gaussianAssignmentMax n x|)]
        _ = 1 + c ^ 2 * gaussianAssignmentMax n x ^ 2 := by rw [sq_abs]
    have hdiv : |gaussianAssignmentMax n x| ≤
        (1 + c ^ 2 * gaussianAssignmentMax n x ^ 2) / (2 * c) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    refine hdiv.trans_eq ?_
    field_simp [hc_pos.ne']
  have hint_rhs : IntegrableOn (fun x ↦ (c⁻¹ + c * gaussianAssignmentMax n x ^ 2) / 2) F P :=
    (((integrable_const c⁻¹).add (hint_M2.const_mul c)).div_const 2).integrableOn
  have hneg_le_abs : -∫ x in F, gaussianAssignmentMax n x ∂P ≤
      ∫ x in F, |gaussianAssignmentMax n x| ∂P := by
    calc -∫ x in F, gaussianAssignmentMax n x ∂P
        ≤ |-∫ x in F, gaussianAssignmentMax n x ∂P| := le_abs_self _
      _ = ‖∫ x in F, gaussianAssignmentMax n x ∂P‖ := by rw [Real.norm_eq_abs, abs_neg]
      _ ≤ ∫ x in F, ‖gaussianAssignmentMax n x‖ ∂P := norm_integral_le_integral_norm _
      _ = ∫ x in F, |gaussianAssignmentMax n x| ∂P := by simp [Real.norm_eq_abs]
  have habs_le_set : ∫ x in F, |gaussianAssignmentMax n x| ∂P ≤
      ∫ x in F, (c⁻¹ + c * gaussianAssignmentMax n x ^ 2) / 2 ∂P :=
    setIntegral_mono_on hint_M.abs.integrableOn hint_rhs hF fun x _ ↦ hpt x
  have hset_eq : ∫ x in F, (c⁻¹ + c * gaussianAssignmentMax n x ^ 2) / 2 ∂P =
      (c⁻¹ * P.real F + c * ∫ x in F, gaussianAssignmentMax n x ^ 2 ∂P) / 2 := by
    rw [integral_div, integral_add (integrable_const c⁻¹).integrableOn
      (hint_M2.const_mul c).integrableOn, setIntegral_const, smul_eq_mul, mul_comm (P.real F),
      integral_const_mul]
  have hset_sq_le : ∫ x in F, gaussianAssignmentMax n x ^ 2 ∂P ≤
      ∫ x, gaussianAssignmentMax n x ^ 2 ∂P :=
    setIntegral_le_integral hint_M2 (.of_forall fun x ↦ sq_nonneg _)
  have hsq_le_n3 := integral_sq_gaussianAssignmentMax_le n
  calc -∫ x in F, gaussianAssignmentMax n x ∂P
      ≤ (c⁻¹ * P.real F + c * ∫ x, gaussianAssignmentMax n x ^ 2 ∂P) / 2 := by
        linarith [hneg_le_abs, habs_le_set, hset_eq, mul_le_mul_of_nonneg_left hset_sq_le hc_pos.le]
    _ ≤ ((n : ℝ) ^ 4 * P.real F + ((n : ℝ) ^ 4)⁻¹ * (n : ℝ) ^ 3) / 2 := by
        rw [hc_inv]
        gcongr
    _ = ((n : ℝ) ^ 4 * P.real F + (n : ℝ)⁻¹) / 2 := by
        congr 2
        field_simp [hn_pos.ne']

/-- **Asymptotic limit of the Gaussian linear assignment maximum** on the canonical product
space:
$$\lim_{n \to \infty} \frac{\mathbb{E}[M_n]}{n \sqrt{2 \log n}} = 1.$$ -/
theorem tendsto_integral_gaussianAssignmentMax_div :
    Tendsto (fun n : ℕ ↦
        (∫ x, gaussianAssignmentMax n x ∂Discrepancy.gaussianPi (Fin n × Fin n)) /
          ((n : ℝ) * √(2 * Real.log n)))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  -- Step 1: pick `ε = δ' / 2` and wait until the Hall failure event and `1/n` are small.
  let δ' : ℝ := min δ (1 / 2)
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' ≤ 1 / 2 := min_le_right _ _
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  let ε : ℝ := δ' / 2
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by dsimp [ε]; linarith
  have hsqrt_gt : 1 - δ' / 2 ≤ √(1 - ε) := by
    have hd : 0 ≤ 1 - δ' / 2 := by dsimp [δ']; linarith
    have hsq : (1 - δ' / 2) ^ 2 ≤ 1 - ε := by dsimp [ε]; nlinarith
    exact (Real.sqrt_le_sqrt hsq).trans' (by rw [Real.sqrt_sq hd])
  have hfail := tendsto_gaussianPi_real_not_exists_perm_mul_pow hε0 hε1
  have hev_fail : ∀ᶠ n : ℕ in atTop,
      (Discrepancy.gaussianPi (Fin n × Fin n)).real
        {x : (Fin n × Fin n) → ℝ |
          ¬ ∃ σ : Equiv.Perm (Fin n), ∀ i, √(2 * (1 - ε) * Real.log n) ≤ x (i, σ i)} *
        (n : ℝ) ^ 4 ≤ δ' / 4 :=
    hfail.eventually (Iic_mem_nhds (by positivity))
  have hev_inv : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ ≤ δ' / 4 := by
    have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    exact ht.eventually (Iic_mem_nhds (by positivity))
  have hev_n : ∀ᶠ n : ℕ in atTop, 4 ≤ n := eventually_ge_atTop 4
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_n.and (hev_fail.and hev_inv))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn4, hfail_n, hinv_n⟩ := hN n hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hexp1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hlog_ge : 1 ≤ Real.log n := by
    rw [← Real.exp_le_exp, Real.exp_log hn_pos]
    exact hexp1.trans (by exact_mod_cast (by omega : 3 ≤ n))
  have hdenom_pos : 0 < (n : ℝ) * √(2 * Real.log n) := by positivity
  have hdenom_ge1 : 1 ≤ (n : ℝ) * √(2 * Real.log n) := by
    have h1 : 1 ≤ √(2 * Real.log n) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    nlinarith
  -- Step 2: upper bound is `≤ 1`; split the integral over `F` and `Fᶜ` for the lower bound.
  have hupper : (∫ x, gaussianAssignmentMax n x ∂Discrepancy.gaussianPi (Fin n × Fin n)) /
      ((n : ℝ) * √(2 * Real.log n)) ≤ 1 :=
    (div_le_one hdenom_pos).mpr (integral_gaussianAssignmentMax_le n)
  let t : ℝ := √(2 * (1 - ε) * Real.log n)
  let F : Set ((Fin n × Fin n) → ℝ) :=
    {x | ¬ ∃ σ : Equiv.Perm (Fin n), ∀ i, t ≤ x (i, σ i)}
  let P := Discrepancy.gaussianPi (Fin n × Fin n)
  have hF_meas : MeasurableSet F := measurableSet_not_exists_perm n t
  have hF_le_fail : P.real F ≤ δ' / 4 := by
    have hn4_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn_ge1
    calc P.real F = P.real F * 1 := (mul_one _).symm
      _ ≤ P.real F * (n : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hn4_ge1 measureReal_nonneg
      _ ≤ δ' / 4 := hfail_n
  have hsplit := MeasureTheory.integral_add_compl hF_meas (integrable_gaussianAssignmentMax n)
  have hon_Fc : (1 - P.real F) * ((n : ℝ) * t) ≤ ∫ x in Fᶜ, gaussianAssignmentMax n x ∂P := by
    have hpt_Fc : ∀ x ∈ Fᶜ, (n : ℝ) * t ≤ gaussianAssignmentMax n x := by
      intro x hx
      simp only [F, mem_compl_iff, mem_ofPred_eq, not_not] at hx
      obtain ⟨σ, hσ⟩ := hx
      calc (n : ℝ) * t = ∑ _i : Fin n, t := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin n, x (i, σ i) := Finset.sum_le_sum fun i _ ↦ hσ i
        _ ≤ gaussianAssignmentMax n x := by
            rw [gaussianAssignmentMax_apply]
            exact sum_le_maxAssignmentWeight (Function.curry x) σ
    have hconst_le : ∫ _x in Fᶜ, (n : ℝ) * t ∂P ≤ ∫ x in Fᶜ, gaussianAssignmentMax n x ∂P :=
      setIntegral_mono_on (integrable_const ((n : ℝ) * t)).integrableOn
        (integrable_gaussianAssignmentMax n).integrableOn hF_meas.compl hpt_Fc
    have hcompl_prob : P.real Fᶜ = 1 - P.real F := by
      rw [measureReal_compl hF_meas, probReal_univ]
    rw [setIntegral_const, smul_eq_mul, hcompl_prob] at hconst_le
    exact hconst_le
  -- Step 3: bound the negative tail integral on `F` and combine both regions.
  have hon_F : -((n : ℝ) ^ 4 * P.real F + (n : ℝ)⁻¹) / 2 ≤
      ∫ x in F, gaussianAssignmentMax n x ∂P := by
    linarith [neg_setIntegral_gaussianAssignmentMax_le hn1 F hF_meas]
  have hdiv_F : -(δ' / 4) ≤ (∫ x in F, gaussianAssignmentMax n x ∂P) /
      ((n : ℝ) * √(2 * Real.log n)) := by
    have h1 : -(δ' / 4) ≤ ∫ x in F, gaussianAssignmentMax n x ∂P := by
      linarith [mul_comm (P.real F) ((n : ℝ) ^ 4)]
    have h2 : -(δ' / 4) / ((n : ℝ) * √(2 * Real.log n)) ≤
        (∫ x in F, gaussianAssignmentMax n x ∂P) / ((n : ℝ) * √(2 * Real.log n)) :=
      div_le_div_of_nonneg_right h1 hdenom_pos.le
    have h3 : -(δ' / 4) ≤ -(δ' / 4) / ((n : ℝ) * √(2 * Real.log n)) := by
      rw [neg_div, neg_le_neg_iff]
      exact div_le_self (by positivity) hdenom_ge1
    exact h3.trans h2
  have ht_eq : t = √(1 - ε) * √(2 * Real.log n) := by
    dsimp [t]
    rw [show 2 * (1 - ε) * Real.log n = (1 - ε) * (2 * Real.log n) by ring,
      Real.sqrt_mul (by linarith)]
  have hdiv_Fc : (1 - P.real F) * √(1 - ε) ≤
      (∫ x in Fᶜ, gaussianAssignmentMax n x ∂P) / ((n : ℝ) * √(2 * Real.log n)) := by
    have h1 : (1 - P.real F) * ((n : ℝ) * t) / ((n : ℝ) * √(2 * Real.log n)) ≤
        (∫ x in Fᶜ, gaussianAssignmentMax n x ∂P) / ((n : ℝ) * √(2 * Real.log n)) :=
      div_le_div_of_nonneg_right hon_Fc hdenom_pos.le
    refine h1.trans_eq' ?_
    rw [ht_eq]
    have h2 : √(2 * Real.log n) ≠ 0 := by positivity
    field_simp [hn_pos.ne', h2]
  have hlower_prod : (1 - δ' / 4) * (1 - δ' / 2) ≤ (1 - P.real F) * √(1 - ε) :=
    mul_le_mul (by linarith) hsqrt_gt (by linarith) (by linarith)
  have hlower : 1 - δ' <
      (∫ x, gaussianAssignmentMax n x ∂Discrepancy.gaussianPi (Fin n × Fin n)) /
        ((n : ℝ) * √(2 * Real.log n)) := by
    rw [← hsplit, add_div]
    dsimp only [P] at hdiv_F hdiv_Fc hlower_prod
    have hprod_gt : 1 - 3 * δ' / 4 < (1 - δ' / 4) * (1 - δ' / 2) := by
      nlinarith [hδ'0]
    linarith [hdiv_F, hdiv_Fc, hlower_prod, hprod_gt]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hδ'δ]

/-- **Asymptotic limit of the Gaussian linear assignment maximum** for any sequence of
$n \times n$ matrices `G n : Fin n → Fin n → Ω n → ℝ` of independent standard normal random
variables:
$$\lim_{n \to \infty} \frac{\mathbb{E}[M_n(G_n)]}{n \sqrt{2 \log n}} = 1.$$ -/
theorem tendsto_integral_maxAssignmentWeight_div
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} (G : ∀ n, Fin n → Fin n → Ω n → ℝ)
    (hIndep : ∀ n, iIndepFun (fun p : Fin n × Fin n ↦ G n p.1 p.2) (P n))
    (hLaw : ∀ n i j, HasLaw (G n i j) (gaussianReal 0 1) (P n)) :
    Tendsto (fun n : ℕ ↦
        (∫ ω, maxAssignmentWeight n (fun i j ↦ G n i j ω) ∂P n) /
          ((n : ℝ) * √(2 * Real.log n)))
      atTop (𝓝 1) := by
  have heq : ∀ n : ℕ,
      ∫ ω, maxAssignmentWeight n (fun i j ↦ G n i j ω) ∂P n =
        ∫ x, gaussianAssignmentMax n x ∂Discrepancy.gaussianPi (Fin n × Fin n) := by
    intro n
    have : IsProbabilityMeasure (P n) := (hIndep n).isProbabilityMeasure
    let Φ : Ω n → (Fin n × Fin n) → ℝ := fun ω p ↦ G n p.1 p.2 ω
    have hΦ_meas : ∀ p : Fin n × Fin n, AEMeasurable (fun ω ↦ G n p.1 p.2 ω) (P n) :=
      fun p ↦ (hLaw n p.1 p.2).aemeasurable
    have hmap : (P n).map Φ = Discrepancy.gaussianPi (Fin n × Fin n) := by
      rw [(hIndep n).map_fun_eq_pi_map hΦ_meas, Discrepancy.gaussianPi_def]
      have hpi : (fun p : Fin n × Fin n ↦ (P n).map (fun ω ↦ G n p.1 p.2 ω)) =
          fun _ ↦ gaussianReal 0 1 := funext fun p ↦ (hLaw n p.1 p.2).map_eq
      rw [hpi]
    have hΦ_ae : AEMeasurable Φ (P n) := aemeasurable_pi_iff.mpr hΦ_meas
    have hint := integral_map hΦ_ae (measurable_gaussianAssignmentMax n).aestronglyMeasurable
    rw [hmap] at hint
    exact hint.symm
  simpa only [heq] using tendsto_integral_gaussianAssignmentMax_div

end MainAsymptotic

section SmallNWitnesses

/-- Exact $n = 0$ assignment expectation: $\mathbb{E}[M_0] = 0$. -/
theorem integral_gaussianAssignmentMax_zero :
    ∫ x, gaussianAssignmentMax 0 x ∂Discrepancy.gaussianPi (Fin 0 × Fin 0) = 0 := by
  simp [gaussianAssignmentMax_apply, maxAssignmentWeight_apply]

/-- Exact $n = 1$ assignment expectation: $M_1 = G_{0,0}$ and hence $\mathbb{E}[M_1] = 0$. -/
theorem integral_gaussianAssignmentMax_one :
    ∫ x, gaussianAssignmentMax 1 x ∂Discrepancy.gaussianPi (Fin 1 × Fin 1) = 0 := by
  have heq : gaussianAssignmentMax 1 = fun x : (Fin 1 × Fin 1) → ℝ ↦ x (0, 0) := by
    ext x
    rw [gaussianAssignmentMax_apply, maxAssignmentWeight_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Function.curry_apply]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun σ _ ↦ ?_
      have h0 : σ 0 = 0 := Subsingleton.elim (σ 0) 0
      simp [h0]
    · exact Finset.le_sup' (f := fun σ : Equiv.Perm (Fin 1) ↦ x (0, σ 0))
        (Finset.mem_univ (Equiv.refl (Fin 1)))
  rw [heq]
  have hlaw : HasLaw (fun x : (Fin 1 × Fin 1) → ℝ ↦ x (0, 0)) (gaussianReal 0 1)
      (Discrepancy.gaussianPi (Fin 1 × Fin 1)) := hasLaw_eval_gaussianPi (0, 0)
  have hcomp := hlaw.integral_comp measurable_id.aestronglyMeasurable
  dsimp only [Function.comp_def, id_eq] at hcomp
  rw [hcomp, integral_id_gaussianReal]

/-- Strict positivity witness on $2 \times 2$ matrices: there exists $A : \mathrm{Fin}\,2 \to
\mathrm{Fin}\,2 \to \mathbb{R}$ with all entries of magnitude $1$ and zero row/column sums
whose maximum assignment weight satisfies `0 < maxAssignmentWeight 2 A`. -/
theorem exists_maxAssignmentWeight_strict_pos :
    ∃ A : Fin 2 → Fin 2 → ℝ,
      (∀ i j, |A i j| = 1) ∧ (∀ i, ∑ j, A i j = 0) ∧ 0 < maxAssignmentWeight 2 A := by
  let A : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else -1
  refine ⟨A, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [A]
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_two, A]
  · have hle : ∑ i : Fin 2, A i (Equiv.refl (Fin 2) i) ≤ maxAssignmentWeight 2 A :=
      sum_le_maxAssignmentWeight A (Equiv.refl (Fin 2))
    have hsum : ∑ i : Fin 2, A i (Equiv.refl (Fin 2) i) = 2 := by
      norm_num [Fin.sum_univ_two, A]
    linarith

end SmallNWitnesses

end PaperLib.ProbabilityTheory

end
