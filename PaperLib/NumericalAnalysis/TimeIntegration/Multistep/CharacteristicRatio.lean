module

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Characteristic Ratio and Order-Sharp Asymptotics for Linear Multistep Methods

Complex characteristic ratio $\chi_{\mathcal{M}}(z) = \rho(e^z) / \sigma(e^z)$ of a $k$-step linear
multistep method $\mathcal{M} = (\alpha, \beta)$, general $N$-th order Taylor expansion of
$\rho(e^z) - z \sigma(e^z)$ around $z = 0$ in terms of the Dahlquist error constants
$C_q(\mathcal{M})$, asymptotic expansion of $\chi_{\mathcal{M}}(z) - z$ and its leading term
under order-$p$ consistency and $\sigma(1) \ne 0$, real step-size specializations
$\chi_{\mathcal{M}}(\lambda h) - \lambda h = O(h^{p+1})$ and
$\chi_{\mathcal{M}}(\lambda h) / h - \lambda = O(h^p)$, and exact order sharpness when
$C_{p+1}(\mathcal{M}) \ne 0$.

## Main declarations

- `LinearMultistep.characteristicRatio`, `LinearMultistep.characteristicRatio_def`,
  `LinearMultistep.characteristicRatio_apply`: characteristic ratio $\rho(e^z) / \sigma(e^z)$.
- `LinearMultistep.aeval_rhoPoly_sub_mul_sigmaPoly_exp_sub_isBigO`: general Taylor remainder
  bound $\rho(e^z) - z \sigma(e^z) - \sum_{q=0}^N C_q(\mathcal{M}) z^q = O(\|z\|^{N+1})$ as
  $z \to 0$.
- `LinearMultistep.characteristicRatio_sub_isBigO`,
  `LinearMultistep.characteristicRatio_sub_leading_isBigO`: complex neighborhood asymptotics
  $\chi_{\mathcal{M}}(z) - z = O(\|z\|^{p+1})$ and
  $\chi_{\mathcal{M}}(z) - z - \frac{C_{p+1}(\mathcal{M})}{\sigma(1)} z^{p+1} = O(\|z\|^{p+2})$.
- `LinearMultistep.characteristicRatio_scale_sub_isBigO`,
  `LinearMultistep.characteristicRatio_scale_div_sub_isBigO`: real step-size specializations
  along $h \to 0$ and $h \to 0$ ($h \ne 0$).
- `LinearMultistep.not_characteristicRatio_sub_isBigO_succ`: sharpness showing
  $\chi_{\mathcal{M}}(\lambda h) - \lambda h \notin O(h^{p+2})$ when
  $C_{p+1}(\mathcal{M}) \ne 0$ and $\lambda \ne 0$.
-/

public section

open Polynomial
open scoped Topology

namespace LinearMultistep

section CharacteristicRatio

variable {k : ℕ}

/-- Characteristic ratio $\chi_{\mathcal{M}}(z) = \rho(e^z) / \sigma(e^z)$ of a $k$-step linear
multistep method. -/
noncomputable def characteristicRatio (M : LinearMultistep k) (z : ℂ) : ℂ :=
  aeval (Complex.exp z) M.rhoPoly / aeval (Complex.exp z) M.sigmaPoly

/-- Definitional unfolding of `characteristicRatio`. -/
lemma characteristicRatio_def (M : LinearMultistep k) :
    M.characteristicRatio =
      fun z ↦ aeval (Complex.exp z) M.rhoPoly / aeval (Complex.exp z) M.sigmaPoly := by
  with_unfolding_all rfl

/-- Evaluation formula for `characteristicRatio`. -/
@[simp, grind =] lemma characteristicRatio_apply (M : LinearMultistep k) (z : ℂ) :
    M.characteristicRatio z =
      aeval (Complex.exp z) M.rhoPoly / aeval (Complex.exp z) M.sigmaPoly := by
  with_unfolding_all rfl

private lemma aeval_rhoPoly_sum (M : LinearMultistep k) (ζ : ℂ) :
    aeval ζ M.rhoPoly = ∑ j : Fin (k + 1), (M.alpha j : ℂ) * ζ ^ (j : ℕ) := by
  simp [rhoPoly_def, Complex.real_smul, Algebra.algebraMap_eq_smul_one]

private lemma aeval_sigmaPoly_sum (M : LinearMultistep k) (ζ : ℂ) :
    aeval ζ M.sigmaPoly = ∑ j : Fin (k + 1), (M.beta j : ℂ) * ζ ^ (j : ℕ) := by
  simp [sigmaPoly_def, Complex.real_smul, Algebra.algebraMap_eq_smul_one]

private noncomputable def expTail (m : ℕ) (w : ℂ) : ℂ :=
  Complex.exp w - ∑ i ∈ Finset.range m, w ^ i / (i.factorial : ℂ)

private lemma aeval_rhoPoly_sub_mul_sigmaPoly_exp_sub_sum_eq (M : LinearMultistep k)
    (N : ℕ) (z : ℂ) :
    aeval (Complex.exp z) M.rhoPoly - z * aeval (Complex.exp z) M.sigmaPoly -
        ∑ q ∈ Finset.range (N + 1), (M.errorConstant q : ℂ) * z ^ q =
      ∑ j : Fin (k + 1), (M.alpha j : ℂ) * expTail (N + 1) (((j : ℕ) : ℂ) * z) -
        z * ∑ j : Fin (k + 1), (M.beta j : ℂ) * expTail N (((j : ℕ) : ℂ) * z) := by
  have hrho : aeval (Complex.exp z) M.rhoPoly =
      (∑ j : Fin (k + 1),
        (M.alpha j : ℂ) * ∑ q ∈ Finset.range (N + 1),
          (((j : ℕ) : ℂ) * z) ^ q / (q.factorial : ℂ)) +
        ∑ j : Fin (k + 1), (M.alpha j : ℂ) * expTail (N + 1) (((j : ℕ) : ℂ) * z) := by
    rw [aeval_rhoPoly_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_nat_mul z (j : ℕ), ← mul_add]
    simp [expTail]
  have hsigma : z * aeval (Complex.exp z) M.sigmaPoly =
      (∑ j : Fin (k + 1),
        z * ((M.beta j : ℂ) * ∑ r ∈ Finset.range N,
          (((j : ℕ) : ℂ) * z) ^ r / (r.factorial : ℂ))) +
        z * ∑ j : Fin (k + 1), (M.beta j : ℂ) * expTail N (((j : ℕ) : ℂ) * z) := by
    rw [aeval_sigmaPoly_sum, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_nat_mul z (j : ℕ)]
    simp only [expTail]
    ring
  have hmain :
      (∑ j : Fin (k + 1),
        (M.alpha j : ℂ) * ∑ q ∈ Finset.range (N + 1),
          (((j : ℕ) : ℂ) * z) ^ q / (q.factorial : ℂ)) -
      (∑ j : Fin (k + 1),
        z * ((M.beta j : ℂ) * ∑ r ∈ Finset.range N,
          (((j : ℕ) : ℂ) * z) ^ r / (r.factorial : ℂ))) =
        ∑ q ∈ Finset.range (N + 1), (M.errorConstant q : ℂ) * z ^ q := by
    have hsplit1 :
        (∑ j : Fin (k + 1),
          (M.alpha j : ℂ) * ∑ q ∈ Finset.range (N + 1),
            (((j : ℕ) : ℂ) * z) ^ q / (q.factorial : ℂ)) =
          (M.errorConstant 0 : ℂ) +
            ∑ r ∈ Finset.range N,
              (∑ j : Fin (k + 1),
                (((j : ℕ) : ℂ) ^ (r + 1) / ((r + 1).factorial : ℂ)) * (M.alpha j : ℂ)) *
                  z ^ (r + 1) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      · simp [errorConstant_zero]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow, pow_succ]
        ring
    have hsplit2 :
        (∑ j : Fin (k + 1),
          z * ((M.beta j : ℂ) * ∑ r ∈ Finset.range N,
            (((j : ℕ) : ℂ) * z) ^ r / (r.factorial : ℂ))) =
          ∑ r ∈ Finset.range N,
            (∑ j : Fin (k + 1),
              (((j : ℕ) : ℂ) ^ r / (r.factorial : ℂ)) * (M.beta j : ℂ)) * z ^ (r + 1) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, pow_succ]
      ring
    rw [hsplit1, hsplit2, Finset.sum_range_succ', add_comm, ← sub_add_eq_add_sub]
    congr 1
    · rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← sub_mul, ← Finset.sum_sub_distrib, errorConstant_succ]
      congr 1
      push_cast
      rfl
    · simp
  rw [hrho, hsigma]
  linear_combination hmain

private lemma norm_expTail_le {j N : ℕ} {z : ℂ} (hk : j ≤ k)
    (hz : ‖z‖ ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ))) :
    ‖expTail N (((j : ℕ) : ℂ) * z)‖ ≤ 2 * ((j : ℝ) ^ N / (N.factorial : ℝ)) * ‖z‖ ^ N := by
  have hj_le : (j : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (hk.trans (Nat.le_succ k))
  have hcond : ‖((j : ℕ) : ℂ) * z‖ / (N.succ : ℝ) ≤ 1 / 2 := by
    rw [norm_mul, Complex.norm_natCast]
    have hmul : (j : ℝ) * ‖z‖ ≤
        ((k + 1 : ℕ) : ℝ) * (1 / (2 * ((k + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ))) :=
      mul_le_mul hj_le hz (norm_nonneg z) (by positivity)
    have hdiv :
        ((k + 1 : ℕ) : ℝ) * (1 / (2 * ((k + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ))) /
          ((N + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
      have heq :
          ((k + 1 : ℕ) : ℝ) * (1 / (2 * ((k + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ))) /
            ((N + 1 : ℕ) : ℝ) = 1 / (2 * ((N + 1 : ℕ) : ℝ) ^ 2) := by
        field_simp [hk1.ne']
      rw [heq]
      have hsq1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact (div_le_div_of_nonneg_right hmul (by positivity)).trans hdiv
  calc ‖expTail N (((j : ℕ) : ℂ) * z)‖
      ≤ ‖((j : ℕ) : ℂ) * z‖ ^ N / (N.factorial : ℝ) * 2 := Complex.exp_bound' hcond
    _ = 2 * ((j : ℝ) ^ N / (N.factorial : ℝ)) * ‖z‖ ^ N := by
        rw [norm_mul, Complex.norm_natCast, mul_pow]; ring

/-- General Taylor expansion asymptotic for $\rho(e^z) - z \sigma(e^z)$ around $z = 0$: for any
$N \in \mathbb{N}$, subtracting $\sum_{q=0}^N C_q(\mathcal{M}) z^q$ leaves an $O(\|z\|^{N+1})$
remainder as $z \to 0$. -/
theorem aeval_rhoPoly_sub_mul_sigmaPoly_exp_sub_isBigO (M : LinearMultistep k) (N : ℕ) :
    (fun z : ℂ ↦ aeval (Complex.exp z) M.rhoPoly - z * aeval (Complex.exp z) M.sigmaPoly -
        ∑ q ∈ Finset.range (N + 1), (M.errorConstant q : ℂ) * z ^ q) =O[𝓝 (0 : ℂ)]
      fun z ↦ ‖z‖ ^ (N + 1) := by
  let δ : ℝ := 1 / (2 * ((k + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ))
  have hδ : 0 < δ := by positivity
  let C : ℝ :=
    (∑ j : Fin (k + 1), |M.alpha j| * (2 * ((j : ℝ) ^ (N + 1) / ((N + 1).factorial : ℝ)))) +
    (∑ j : Fin (k + 1), |M.beta j| * (2 * ((j : ℝ) ^ N / (N.factorial : ℝ))))
  refine Asymptotics.IsBigO.of_bound C ?_
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  rw [dist_zero_right] at hz
  have hz1 : ‖z‖ ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ) * ((N + 1 + 1 : ℕ) : ℝ)) := hz.le
  have hz0 : ‖z‖ ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ)) := by
    refine hz.le.trans ?_
    exact one_div_le_one_div_of_le (by positivity) (by gcongr; norm_cast)
  rw [aeval_rhoPoly_sub_mul_sigmaPoly_exp_sub_sum_eq]
  have h1 :
      ‖∑ j : Fin (k + 1), (M.alpha j : ℂ) * expTail (N + 1) (((j : ℕ) : ℂ) * z)‖ ≤
        (∑ j : Fin (k + 1), |M.alpha j| * (2 * ((j : ℝ) ^ (N + 1) / ((N + 1).factorial : ℝ)))) *
          ‖z‖ ^ (N + 1) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hb := norm_expTail_le (j := (j : ℕ)) (N := N + 1) (Nat.lt_succ_iff.mp j.isLt) hz1
    exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans_eq (by ring)
  have h2 :
      ‖z * ∑ j : Fin (k + 1), (M.beta j : ℂ) * expTail N (((j : ℕ) : ℂ) * z)‖ ≤
        (∑ j : Fin (k + 1), |M.beta j| * (2 * ((j : ℝ) ^ N / (N.factorial : ℝ)))) *
          ‖z‖ ^ (N + 1) := by
    rw [norm_mul]
    have hs :
        ‖∑ j : Fin (k + 1), (M.beta j : ℂ) * expTail N (((j : ℕ) : ℂ) * z)‖ ≤
          (∑ j : Fin (k + 1), |M.beta j| * (2 * ((j : ℝ) ^ N / (N.factorial : ℝ)))) *
            ‖z‖ ^ N := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hb := norm_expTail_le (j := (j : ℕ)) (N := N) (Nat.lt_succ_iff.mp j.isLt) hz0
      exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans_eq (by ring)
    calc ‖z‖ * ‖∑ j : Fin (k + 1), (M.beta j : ℂ) * expTail N (((j : ℕ) : ℂ) * z)‖
        ≤ ‖z‖ * ((∑ j : Fin (k + 1), |M.beta j| * (2 * ((j : ℝ) ^ N / (N.factorial : ℝ)))) *
            ‖z‖ ^ N) := mul_le_mul_of_nonneg_left hs (norm_nonneg z)
      _ = (∑ j : Fin (k + 1), |M.beta j| * (2 * ((j : ℝ) ^ N / (N.factorial : ℝ)))) *
            ‖z‖ ^ (N + 1) := by rw [pow_succ']; ring
  calc ‖∑ j : Fin (k + 1), (M.alpha j : ℂ) * expTail (N + 1) (((j : ℕ) : ℂ) * z) -
          z * ∑ j : Fin (k + 1), (M.beta j : ℂ) * expTail N (((j : ℕ) : ℂ) * z)‖
      ≤ ‖∑ j : Fin (k + 1), (M.alpha j : ℂ) * expTail (N + 1) (((j : ℕ) : ℂ) * z)‖ +
          ‖z * ∑ j : Fin (k + 1), (M.beta j : ℂ) * expTail N (((j : ℕ) : ℂ) * z)‖ :=
        norm_sub_le _ _
    _ ≤ C * ‖z‖ ^ (N + 1) := by dsimp [C]; linarith
    _ = C * ‖‖z‖ ^ (N + 1)‖ := by rw [Real.norm_of_nonneg (by positivity)]

private lemma sigmaPoly_exp_sub_eval_one_isBigO (M : LinearMultistep k) :
    (fun z : ℂ ↦ aeval (Complex.exp z) M.sigmaPoly - ((M.sigmaPoly.eval 1 : ℝ) : ℂ)) =O[𝓝 (0 : ℂ)]
      fun z ↦ ‖z‖ := by
  let δ : ℝ := 1 / (2 * ((k + 1 : ℕ) : ℝ) * 2)
  let C : ℝ := ∑ j : Fin (k + 1), |M.beta j| * (2 * (j : ℝ))
  refine Asymptotics.IsBigO.of_bound C ?_
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, by positivity, fun z hz ↦ ?_⟩
  rw [dist_zero_right] at hz
  have hz1 : ‖z‖ ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ) * ((1 + 1 : ℕ) : ℝ)) :=
    hz.le.trans_eq (by rw [show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num])
  have hdiff :
      aeval (Complex.exp z) M.sigmaPoly - ((M.sigmaPoly.eval 1 : ℝ) : ℂ) =
        ∑ j : Fin (k + 1), (M.beta j : ℂ) * expTail 1 (((j : ℕ) : ℂ) * z) := by
    have hs1 : ((M.sigmaPoly.eval 1 : ℝ) : ℂ) = ∑ j : Fin (k + 1), (M.beta j : ℂ) := by
      have h1 : ((M.sigmaPoly.eval 1 : ℝ) : ℂ) = aeval (1 : ℂ) M.sigmaPoly := by
        simp [aeval_def]
      rw [h1, aeval_sigmaPoly_sum]
      simp
    rw [aeval_sigmaPoly_sum, hs1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_nat_mul z (j : ℕ)]
    simp [expTail, mul_sub]
  rw [hdiff]
  calc ‖∑ j : Fin (k + 1), (M.beta j : ℂ) * expTail 1 (((j : ℕ) : ℂ) * z)‖
      ≤ ∑ j : Fin (k + 1), ‖(M.beta j : ℂ) * expTail 1 (((j : ℕ) : ℂ) * z)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin (k + 1), |M.beta j| * (2 * (j : ℝ) * ‖z‖) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hb := norm_expTail_le (j := (j : ℕ)) (N := 1) (Nat.lt_succ_iff.mp j.isLt) hz1
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hb
        exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = C * ‖‖z‖‖ := by
        rw [Real.norm_of_nonneg (norm_nonneg z), Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma eventually_norm_sigmaPoly_exp_ge {M : LinearMultistep k}
    (hsigma : M.sigmaPoly.eval 1 ≠ 0) :
    ∀ᶠ z : ℂ in 𝓝 (0 : ℂ),
      |M.sigmaPoly.eval 1| / 2 ≤ ‖aeval (Complex.exp z) M.sigmaPoly‖ := by
  obtain ⟨C, hC⟩ := (sigmaPoly_exp_sub_eval_one_isBigO M).bound
  rw [Metric.eventually_nhds_iff] at hC ⊢
  obtain ⟨δ, hδ, hC⟩ := hC
  have hs_pos : 0 < |M.sigmaPoly.eval 1| := abs_pos.mpr hsigma
  let C' : ℝ := max C 0 + 1
  have hC'_pos : 0 < C' := by positivity
  refine ⟨min δ (|M.sigmaPoly.eval 1| / (2 * C')), lt_min hδ (by positivity), fun z hz ↦ ?_⟩
  have hz_lt : ‖z‖ < δ := lt_of_lt_of_le (by simpa [dist_zero_right] using hz) (min_le_left _ _)
  have hz_bd := hC (by simpa [dist_zero_right] using hz_lt)
  rw [Real.norm_of_nonneg (norm_nonneg z)] at hz_bd
  have hz_small : C' * ‖z‖ ≤ |M.sigmaPoly.eval 1| / 2 := by
    have hz2 : ‖z‖ ≤ |M.sigmaPoly.eval 1| / (2 * C') :=
      (le_of_lt (by simpa [dist_zero_right] using hz)).trans (min_le_right _ _)
    calc C' * ‖z‖ ≤ C' * (|M.sigmaPoly.eval 1| / (2 * C')) :=
          mul_le_mul_of_nonneg_left hz2 hC'_pos.le
      _ = |M.sigmaPoly.eval 1| / 2 := by field_simp [hC'_pos.ne']
  have hdiff_le :
      ‖aeval (Complex.exp z) M.sigmaPoly - ((M.sigmaPoly.eval 1 : ℝ) : ℂ)‖ ≤
        |M.sigmaPoly.eval 1| / 2 := by
    have hCC' : C * ‖z‖ ≤ C' * ‖z‖ := mul_le_mul_of_nonneg_right
      ((le_max_left C 0).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg z)
    exact hz_bd.trans (hCC'.trans hz_small)
  have hrev := norm_sub_norm_le ((M.sigmaPoly.eval 1 : ℝ) : ℂ) (aeval (Complex.exp z) M.sigmaPoly)
  rw [norm_sub_rev] at hdiff_le
  rw [Complex.norm_real, Real.norm_eq_abs] at hrev
  linarith

/-- Characteristic-ratio order estimate: if $\mathcal{M}$ is consistent of order at least
$p \in \mathbb{N}$ and $\sigma(1) \ne 0$, then $\chi_{\mathcal{M}}(z) - z = O(\|z\|^{p+1})$ as
$z \to 0$ in $\mathbb{C}$. -/
theorem characteristicRatio_sub_isBigO (M : LinearMultistep k) {p : ℕ}
    (hcons : M.IsConsistentOfOrder p) (hsigma : M.sigmaPoly.eval 1 ≠ 0) :
    (fun z : ℂ ↦ M.characteristicRatio z - z) =O[𝓝 (0 : ℂ)] fun z ↦ ‖z‖ ^ (p + 1) := by
  have hnum := aeval_rhoPoly_sub_mul_sigmaPoly_exp_sub_isBigO M p
  have hsum0 : ∀ z : ℂ, ∑ q ∈ Finset.range (p + 1), (M.errorConstant q : ℂ) * z ^ q = 0 :=
    fun z ↦ Finset.sum_eq_zero fun q hq ↦ by
      rw [hcons q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)), Complex.ofReal_zero, zero_mul]
  obtain ⟨C, hC⟩ := hnum.bound
  have hs_pos : 0 < |M.sigmaPoly.eval 1| / 2 := by positivity
  refine Asymptotics.IsBigO.of_bound (max C 0 / (|M.sigmaPoly.eval 1| / 2)) ?_
  filter_upwards [hC, eventually_norm_sigmaPoly_exp_ge hsigma] with z hCz hσ
  have hσ_ne : aeval (Complex.exp z) M.sigmaPoly ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le hs_pos hσ)
  rw [characteristicRatio_apply,
    show aeval (Complex.exp z) M.rhoPoly / aeval (Complex.exp z) M.sigmaPoly - z =
      (aeval (Complex.exp z) M.rhoPoly - z * aeval (Complex.exp z) M.sigmaPoly) /
        aeval (Complex.exp z) M.sigmaPoly by field_simp [hσ_ne],
    norm_div]
  have hCz' : ‖aeval (Complex.exp z) M.rhoPoly - z * aeval (Complex.exp z) M.sigmaPoly‖ ≤
      max C 0 * ‖z‖ ^ (p + 1) := by
    rw [hsum0 z, sub_zero, Real.norm_of_nonneg (by positivity)] at hCz
    exact hCz.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖aeval (Complex.exp z) M.rhoPoly - z * aeval (Complex.exp z) M.sigmaPoly‖ /
        ‖aeval (Complex.exp z) M.sigmaPoly‖
      ≤ (max C 0 * ‖z‖ ^ (p + 1)) / (|M.sigmaPoly.eval 1| / 2) :=
        div_le_div₀ (by positivity) hCz' hs_pos hσ
    _ = (max C 0 / (|M.sigmaPoly.eval 1| / 2)) * ‖z‖ ^ (p + 1) := by ring

/-- Leading-term asymptotic expansion of the characteristic ratio: if $\mathcal{M}$ is consistent
of order at least $p \in \mathbb{N}$ and $\sigma(1) \ne 0$, then
$\chi_{\mathcal{M}}(z) - z - \frac{C_{p+1}(\mathcal{M})}{\sigma(1)} z^{p+1} = O(\|z\|^{p+2})$ as
$z \to 0$ in $\mathbb{C}$. -/
theorem characteristicRatio_sub_leading_isBigO (M : LinearMultistep k) {p : ℕ}
    (hcons : M.IsConsistentOfOrder p) (hsigma : M.sigmaPoly.eval 1 ≠ 0) :
    (fun z : ℂ ↦ M.characteristicRatio z - z -
        ((M.errorConstant (p + 1) / M.sigmaPoly.eval 1 : ℝ) : ℂ) * z ^ (p + 1)) =O[𝓝 (0 : ℂ)]
      fun z ↦ ‖z‖ ^ (p + 2) := by
  have hnum := aeval_rhoPoly_sub_mul_sigmaPoly_exp_sub_isBigO M (p + 1)
  have hsum_lead : ∀ z : ℂ,
      ∑ q ∈ Finset.range (p + 2), (M.errorConstant q : ℂ) * z ^ q =
        (M.errorConstant (p + 1) : ℂ) * z ^ (p + 1) := fun z ↦ by
    rw [Finset.sum_range_succ,
      Finset.sum_eq_zero fun q hq ↦ by
        rw [hcons q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)), Complex.ofReal_zero, zero_mul],
      zero_add]
  obtain ⟨C1, hC1⟩ := hnum.bound
  obtain ⟨C2, hC2⟩ := (sigmaPoly_exp_sub_eval_one_isBigO M).bound
  let cLead : ℝ := |M.errorConstant (p + 1) / M.sigmaPoly.eval 1|
  let K : ℝ := (max C1 0 + cLead * max C2 0) / (|M.sigmaPoly.eval 1| / 2)
  have hs_pos : 0 < |M.sigmaPoly.eval 1| / 2 := by positivity
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [hC1, hC2, eventually_norm_sigmaPoly_exp_ge hsigma] with z hz1 hz2 hσ
  have hσ_ne : aeval (Complex.exp z) M.sigmaPoly ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le hs_pos hσ)
  have hσ1_ne : ((M.sigmaPoly.eval 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsigma
  have hid :
      M.characteristicRatio z - z -
          ((M.errorConstant (p + 1) / M.sigmaPoly.eval 1 : ℝ) : ℂ) * z ^ (p + 1) =
        ((aeval (Complex.exp z) M.rhoPoly - z * aeval (Complex.exp z) M.sigmaPoly -
            (M.errorConstant (p + 1) : ℂ) * z ^ (p + 1)) -
          ((M.errorConstant (p + 1) / M.sigmaPoly.eval 1 : ℝ) : ℂ) * z ^ (p + 1) *
            (aeval (Complex.exp z) M.sigmaPoly - ((M.sigmaPoly.eval 1 : ℝ) : ℂ))) /
          aeval (Complex.exp z) M.sigmaPoly := by
    rw [characteristicRatio_apply]
    push_cast
    field_simp [hσ_ne, hσ1_ne]
    ring
  have hterm1 :
      ‖aeval (Complex.exp z) M.rhoPoly - z * aeval (Complex.exp z) M.sigmaPoly -
          (M.errorConstant (p + 1) : ℂ) * z ^ (p + 1)‖ ≤ max C1 0 * ‖z‖ ^ (p + 2) := by
    rw [hsum_lead z, Real.norm_of_nonneg (by positivity)] at hz1
    exact hz1.trans (mul_le_mul_of_nonneg_right (le_max_left C1 0) (by positivity))
  have hterm2 :
      ‖((M.errorConstant (p + 1) / M.sigmaPoly.eval 1 : ℝ) : ℂ) * z ^ (p + 1) *
          (aeval (Complex.exp z) M.sigmaPoly - ((M.sigmaPoly.eval 1 : ℝ) : ℂ))‖ ≤
        cLead * max C2 0 * ‖z‖ ^ (p + 2) := by
    rw [Real.norm_of_nonneg (norm_nonneg z)] at hz2
    have hz2' : ‖aeval (Complex.exp z) M.sigmaPoly - ((M.sigmaPoly.eval 1 : ℝ) : ℂ)‖ ≤
        max C2 0 * ‖z‖ :=
      hz2.trans (mul_le_mul_of_nonneg_right (le_max_left C2 0) (norm_nonneg z))
    calc ‖((M.errorConstant (p + 1) / M.sigmaPoly.eval 1 : ℝ) : ℂ) * z ^ (p + 1) *
            (aeval (Complex.exp z) M.sigmaPoly - ((M.sigmaPoly.eval 1 : ℝ) : ℂ))‖
        = cLead * ‖z‖ ^ (p + 1) *
            ‖aeval (Complex.exp z) M.sigmaPoly - ((M.sigmaPoly.eval 1 : ℝ) : ℂ)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      _ ≤ cLead * ‖z‖ ^ (p + 1) * (max C2 0 * ‖z‖) :=
          mul_le_mul_of_nonneg_left hz2' (by positivity)
      _ = cLead * max C2 0 * ‖z‖ ^ (p + 2) := by rw [pow_succ (‖z‖) (p + 1)]; ring
  rw [hid, norm_div, Real.norm_of_nonneg (by positivity)]
  have hnum_le :
      ‖(aeval (Complex.exp z) M.rhoPoly - z * aeval (Complex.exp z) M.sigmaPoly -
          (M.errorConstant (p + 1) : ℂ) * z ^ (p + 1)) -
        ((M.errorConstant (p + 1) / M.sigmaPoly.eval 1 : ℝ) : ℂ) * z ^ (p + 1) *
          (aeval (Complex.exp z) M.sigmaPoly - ((M.sigmaPoly.eval 1 : ℝ) : ℂ))‖ ≤
        (max C1 0 + cLead * max C2 0) * ‖z‖ ^ (p + 2) := by
    linarith [norm_sub_le
      (aeval (Complex.exp z) M.rhoPoly - z * aeval (Complex.exp z) M.sigmaPoly -
        (M.errorConstant (p + 1) : ℂ) * z ^ (p + 1))
      (((M.errorConstant (p + 1) / M.sigmaPoly.eval 1 : ℝ) : ℂ) * z ^ (p + 1) *
        (aeval (Complex.exp z) M.sigmaPoly - ((M.sigmaPoly.eval 1 : ℝ) : ℂ)))]
  calc ‖(aeval (Complex.exp z) M.rhoPoly - z * aeval (Complex.exp z) M.sigmaPoly -
          (M.errorConstant (p + 1) : ℂ) * z ^ (p + 1)) -
        ((M.errorConstant (p + 1) / M.sigmaPoly.eval 1 : ℝ) : ℂ) * z ^ (p + 1) *
          (aeval (Complex.exp z) M.sigmaPoly - ((M.sigmaPoly.eval 1 : ℝ) : ℂ))‖ /
        ‖aeval (Complex.exp z) M.sigmaPoly‖
      ≤ ((max C1 0 + cLead * max C2 0) * ‖z‖ ^ (p + 2)) / (|M.sigmaPoly.eval 1| / 2) :=
        div_le_div₀ (by positivity) hnum_le hs_pos hσ
    _ = K * ‖z‖ ^ (p + 2) := by dsimp [K]; ring

private lemma eventually_scale_mem (lam : ℂ) (s : Set ℂ) (hs : s ∈ 𝓝 (0 : ℂ)) :
    ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), lam * (h : ℂ) ∈ s := by
  rw [Metric.mem_nhds_iff] at hs
  obtain ⟨δ, hδ, hsub⟩ := hs
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ / (‖lam‖ + 1), by positivity, fun h hh ↦ hsub ?_⟩
  rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real]
  by_cases h0 : ‖lam‖ = 0
  · rw [h0, zero_mul]; exact hδ
  · have hpos : 0 < ‖lam‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    calc ‖lam‖ * |h| < ‖lam‖ * (δ / (‖lam‖ + 1)) :=
          mul_lt_mul_of_pos_left (by simpa [dist_zero_right] using hh) hpos
      _ ≤ (‖lam‖ + 1) * (δ / (‖lam‖ + 1)) := by gcongr; linarith
      _ = δ := mul_div_cancel₀ δ (by positivity)

/-- Scalar step-size specialization: for $p \in \mathbb{N}$, $\mathcal{M}$ consistent of order at
least $p$, $\sigma(1) \ne 0$, and $\lambda \in \mathbb{C}$,
$\chi_{\mathcal{M}}(\lambda h) - \lambda h = O(h^{p+1})$ as $h \to 0$ in $\mathbb{R}$. -/
theorem characteristicRatio_scale_sub_isBigO (M : LinearMultistep k) {p : ℕ}
    (hcons : M.IsConsistentOfOrder p) (hsigma : M.sigmaPoly.eval 1 ≠ 0) (lam : ℂ) :
    (fun h : ℝ ↦ M.characteristicRatio (lam * (h : ℂ)) - lam * (h : ℂ)) =O[𝓝 (0 : ℝ)]
      fun h : ℝ ↦ h ^ (p + 1) := by
  obtain ⟨C, hC⟩ := (M.characteristicRatio_sub_isBigO hcons hsigma).bound
  refine Asymptotics.IsBigO.of_bound (max C 0 * ‖lam‖ ^ (p + 1)) ?_
  filter_upwards [eventually_scale_mem lam _ hC] with h hh
  have hh' : ‖M.characteristicRatio (lam * (h : ℂ)) - lam * (h : ℂ)‖ ≤
      C * ‖lam * (h : ℂ)‖ ^ (p + 1) := by
    simpa [Real.norm_of_nonneg (by positivity : 0 ≤ ‖lam * (h : ℂ)‖ ^ (p + 1))] using hh
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow] at hh'
  rw [Real.norm_eq_abs, abs_pow]
  calc ‖M.characteristicRatio (lam * (h : ℂ)) - lam * (h : ℂ)‖
      ≤ C * (‖lam‖ ^ (p + 1) * |h| ^ (p + 1)) := hh'
    _ ≤ max C 0 * (‖lam‖ ^ (p + 1) * |h| ^ (p + 1)) :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
    _ = max C 0 * ‖lam‖ ^ (p + 1) * |h| ^ (p + 1) := by ring

/-- Scaled frequency-ratio specialization over $h \ne 0$: for $p \in \mathbb{N}$, $\mathcal{M}$
consistent of order at least $p$, $\sigma(1) \ne 0$, and $\lambda \in \mathbb{C}$,
$\chi_{\mathcal{M}}(\lambda h) / h - \lambda = O(h^p)$ along $\mathcal{N}_{\ne 0}(0)$. -/
theorem characteristicRatio_scale_div_sub_isBigO (M : LinearMultistep k) {p : ℕ}
    (hcons : M.IsConsistentOfOrder p) (hsigma : M.sigmaPoly.eval 1 ≠ 0) (lam : ℂ) :
    (fun h : ℝ ↦ M.characteristicRatio (lam * (h : ℂ)) / (h : ℂ) - lam) =O[𝓝[≠] (0 : ℝ)]
      fun h : ℝ ↦ h ^ p := by
  obtain ⟨C, hC⟩ := (M.characteristicRatio_scale_sub_isBigO hcons hsigma lam).bound
  refine Asymptotics.IsBigO.of_bound (max C 0) ?_
  filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with h hh hne
  have hh0 : h ≠ 0 := by simpa using hne
  have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0
  have hdiv_eq :
      M.characteristicRatio (lam * (h : ℂ)) / (h : ℂ) - lam =
        (M.characteristicRatio (lam * (h : ℂ)) - lam * (h : ℂ)) / (h : ℂ) := by
    field_simp [hhc]
  rw [hdiv_eq, norm_div, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  have hh' : ‖M.characteristicRatio (lam * (h : ℂ)) - lam * (h : ℂ)‖ ≤
      max C 0 * |h| ^ (p + 1) := by
    have h1 : ‖M.characteristicRatio (lam * (h : ℂ)) - lam * (h : ℂ)‖ ≤ C * |h| ^ (p + 1) := by
      simpa [Real.norm_eq_abs, abs_pow] using hh
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  have hpos : 0 < |h| := abs_pos.mpr hh0
  calc ‖M.characteristicRatio (lam * (h : ℂ)) - lam * (h : ℂ)‖ / |h|
      ≤ (max C 0 * |h| ^ (p + 1)) / |h| := div_le_div_of_nonneg_right hh' hpos.le
    _ = max C 0 * |h| ^ p := by rw [pow_succ]; field_simp [hpos.ne']

/-- Sharpness of the characteristic-ratio order: if $\mathcal{M}$ is consistent of order at least
$p \in \mathbb{N}$, $\sigma(1) \ne 0$, $C_{p+1}(\mathcal{M}) \ne 0$, and
$\lambda \in \mathbb{C} \setminus \{0\}$, then $\chi_{\mathcal{M}}(\lambda h) - \lambda h$ is not
$O(h^{p+2})$ as $h \to 0$. -/
theorem not_characteristicRatio_sub_isBigO_succ (M : LinearMultistep k) {p : ℕ}
    (hcons : M.IsConsistentOfOrder p) (hsigma : M.sigmaPoly.eval 1 ≠ 0)
    (hcp1 : M.errorConstant (p + 1) ≠ 0) {lam : ℂ} (hlam : lam ≠ 0) :
    ¬ ((fun h : ℝ ↦ M.characteristicRatio (lam * (h : ℂ)) - lam * (h : ℂ)) =O[𝓝 (0 : ℝ)]
        fun h : ℝ ↦ h ^ (p + 2)) := by
  intro hbig
  obtain ⟨C1, hC1⟩ := (M.characteristicRatio_sub_leading_isBigO hcons hsigma).bound
  obtain ⟨C2, hC2⟩ := hbig.bound
  let L : ℂ := ((M.errorConstant (p + 1) / M.sigmaPoly.eval 1 : ℝ) : ℂ) * lam ^ (p + 1)
  have hL_ne : L ≠ 0 := by
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hcp1 hsigma)) (pow_ne_zero _ hlam)
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL_ne
  let K1 : ℝ := max C1 0 * ‖lam‖ ^ (p + 2)
  let K2 : ℝ := max C2 0
  have hcomb : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), ‖L‖ * |h| ^ (p + 1) ≤ (K1 + K2) * |h| ^ (p + 2) := by
    filter_upwards [eventually_scale_mem lam _ hC1, hC2] with h hh1 hh2
    have hL_term : ‖L * (h : ℂ) ^ (p + 1)‖ = ‖L‖ * |h| ^ (p + 1) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hsub1 :
        ‖M.characteristicRatio (lam * (h : ℂ)) - lam * (h : ℂ) - L * (h : ℂ) ^ (p + 1)‖ ≤
          K1 * |h| ^ (p + 2) := by
      have h1 :
          ‖M.characteristicRatio (lam * (h : ℂ)) - lam * (h : ℂ) -
              ((M.errorConstant (p + 1) / M.sigmaPoly.eval 1 : ℝ) : ℂ) *
                (lam * (h : ℂ)) ^ (p + 1)‖ ≤ C1 * ‖lam * (h : ℂ)‖ ^ (p + 2) := by
        simpa [Real.norm_of_nonneg (by positivity : 0 ≤ ‖lam * (h : ℂ)‖ ^ (p + 2))] using hh1
      rw [show L * (h : ℂ) ^ (p + 1) =
          ((M.errorConstant (p + 1) / M.sigmaPoly.eval 1 : ℝ) : ℂ) * (lam * (h : ℂ)) ^ (p + 1) by
        dsimp [L]; rw [mul_pow]; ring]
      refine h1.trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      exact (mul_le_mul_of_nonneg_right (le_max_left C1 0) (by positivity)).trans_eq
        (by dsimp [K1]; ring)
    have hsub2 : ‖M.characteristicRatio (lam * (h : ℂ)) - lam * (h : ℂ)‖ ≤
        K2 * |h| ^ (p + 2) := by
      have h2 : ‖M.characteristicRatio (lam * (h : ℂ)) - lam * (h : ℂ)‖ ≤ C2 * |h| ^ (p + 2) := by
        simpa [Real.norm_eq_abs, abs_pow] using hh2
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left C2 0) (by positivity))
    calc ‖L‖ * |h| ^ (p + 1)
        = ‖(M.characteristicRatio (lam * (h : ℂ)) - lam * (h : ℂ)) -
            (M.characteristicRatio (lam * (h : ℂ)) - lam * (h : ℂ) - L * (h : ℂ) ^ (p + 1))‖ := by
          rw [← hL_term]; congr 1; ring
      _ ≤ ‖M.characteristicRatio (lam * (h : ℂ)) - lam * (h : ℂ)‖ +
            ‖M.characteristicRatio (lam * (h : ℂ)) - lam * (h : ℂ) - L * (h : ℂ) ^ (p + 1)‖ :=
          norm_sub_le _ _
      _ ≤ (K1 + K2) * |h| ^ (p + 2) := by linarith
  rw [Metric.eventually_nhds_iff] at hcomb
  obtain ⟨δ, hδ, hcomb⟩ := hcomb
  let h0 : ℝ := min (δ / 2) (‖L‖ / (2 * (K1 + K2 + 1)))
  have hK0 : 0 ≤ K1 + K2 := by dsimp [K1, K2]; positivity
  have hh0_pos : 0 < h0 := lt_min (by linarith) (by positivity)
  have hh0_ball : dist h0 0 < δ := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hh0_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hineq := hcomb hh0_ball
  rw [abs_of_pos hh0_pos, pow_succ h0 (p + 1)] at hineq
  have hpow_pos : 0 < h0 ^ (p + 1) := pow_pos hh0_pos (p + 1)
  have hL_le : ‖L‖ ≤ (K1 + K2) * h0 := by
    nlinarith
  have hh0_lt : h0 ≤ ‖L‖ / (2 * (K1 + K2 + 1)) := min_le_right _ _
  have hbad : (K1 + K2) * h0 < ‖L‖ := calc
    (K1 + K2) * h0 ≤ (K1 + K2) * (‖L‖ / (2 * (K1 + K2 + 1))) :=
      mul_le_mul_of_nonneg_left hh0_lt hK0
    _ < (K1 + K2 + 1) * (‖L‖ / (2 * (K1 + K2 + 1))) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = ‖L‖ / 2 := by field_simp [(by linarith : (K1 + K2 + 1) ≠ 0)]
    _ < ‖L‖ := by linarith
  linarith

end CharacteristicRatio

end LinearMultistep
