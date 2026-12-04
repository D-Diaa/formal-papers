/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Queueing.HypoexponentialErgodicity

import TauCeti.Probability.Distributions.Hypoexponential.Moments

/-!
# Pollaczek–Khinchine Moments and Phase-Weighted Stationary Series of $M/\mathrm{Hypo}/1/\infty$

First and second raw moments of the hypoexponential service time bridged to
`TauCeti.Probability.hypoexponentialMeasure`, matrix-resolvent identities for $(I - R)^{-2}$ and
$(I - R)^{-1}$, and exact Pollaczek–Khinchine mean customer-count and phase-weighted stationary
series for the infinite-buffer $M/\mathrm{Hypo}/1/\infty$ queue, all proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `ProbabilityTheory.hypoServiceFirstMoment`: first raw service-time moment
  $\mathbb{E}[S] = \sum_{j=0}^{J-1} \mu_j^{-1}$.
* `ProbabilityTheory.hypoServiceSecondMoment`: second raw service-time moment
  $\mathbb{E}[S^2] = (\sum_j \mu_j^{-1})^2 + \sum_j \mu_j^{-2}$.
* `ProbabilityTheory.hypoInfMeanCustomers`: Pollaczek–Khinchine mean customer count
  $E[K] = \rho + \frac{\lambda^2 \mathbb{E}[S^2]}{2(1 - \rho)}$.

## Main results

* `ProbabilityTheory.hypoServiceFirstMoment_eq_integral`,
  `ProbabilityTheory.hypoServiceSecondMoment_eq_integral_sq`: bridges between the algebraic
  service-time moments and the raw moments of `TauCeti.Probability.hypoexponentialMeasure`.
* `ProbabilityTheory.hypoInfLevelVec_one_vecMul_inv_one_sub_sq_dotProduct`,
  `ProbabilityTheory.hasSum_hypoInfLevelProb_succ_mul_nat_add_one`,
  `ProbabilityTheory.hasSum_hypoInfLevelProb_mul_nat`, `ProbabilityTheory.hypoInfMeanCustomers_eq`:
  second-order resolvent identity $\pi_1 (I_J - R)^{-2} \mathbf{1} = E[K]$ and exact
  Pollaczek–Khinchine mean customer-count series
  $\sum_{k=0}^\infty k\,\widetilde{\eta}_{\mathrm{lvl}}(k) = E[K]$.
* `ProbabilityTheory.hasSum_hypoInf_phase_weighted`,
  `ProbabilityTheory.hypoInfLevelVec_one_vecMul_inv_one_sub_dotProduct`,
  `ProbabilityTheory.hypoInfMeanPhase_eq`: phase-weighted stationary series
  $\sum_{n=0}^\infty \sum_{j=0}^{J-1} \varphi(j)\,\widetilde{\eta}(n, j) =
  \pi_1 (I_J - R)^{-1} \varphi = \lambda \sum_{j=0}^{J-1} \varphi(j)\,\mu_j^{-1}$.
* `ProbabilityTheory.hypoInfMeanCustomers_two_quarter_one`,
  `ProbabilityTheory.hypoInfPhaseWeighted_two_quarter_one`: concrete two-phase evaluations at
  $\lambda = 1/4$ and $\mu = (1, 1)$.

## References

* S. Asmussen, *Applied Probability and Queues*, 2nd ed., Applications of Mathematics **51**,
  Springer, 2003, doi:10.1007/b97236.
* D. G. Kendall, *Some Problems in the Theory of Queues*, J. Roy. Statist. Soc. Ser. B **13**
  (1951), no. 2, 151–173, doi:10.1111/j.2517-6161.1951.tb00080.x.
* G. Latouche and V. Ramaswami, *Introduction to Matrix Analytic Methods in Stochastic Modeling*,
  ASA-SIAM Series on Statistics and Applied Probability, SIAM, 1999,
  doi:10.1137/1.9780898719734.
* M. F. Neuts, *Markov chains with applications in queueing theory, which have a matrix-geometric
  invariant probability vector*, Adv. Appl. Probab. **10** (1978), no. 1, 185–212,
  doi:10.1017/s0001867800029542.

## Tags

queueing theory, Pollaczek-Khinchine, hypoexponential service, matrix-geometric, moments
-/

public section

open Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability

namespace ProbabilityTheory

section PollaczekKhinchineMoments
variable {J : ℕ}

/-- First raw moment $\mathbb{E}[S] = \sum_{j=0}^{J-1} \mu_j^{-1}$ of the hypoexponential service
time. -/
@[expose] noncomputable def hypoServiceFirstMoment (μ : Fin J → ℝ) : ℝ := ∑ j : Fin J, (μ j)⁻¹

/-- Definitional evaluation of `ProbabilityTheory.hypoServiceFirstMoment`. -/
@[simp, grind =] lemma hypoServiceFirstMoment_apply (μ : Fin J → ℝ) :
    hypoServiceFirstMoment μ = ∑ j : Fin J, (μ j)⁻¹ := rfl

/-- Second raw moment $\mathbb{E}[S^2] = (\sum_j \mu_j^{-1})^2 + \sum_j \mu_j^{-2}$ of the
hypoexponential service time. -/
@[expose] noncomputable def hypoServiceSecondMoment (μ : Fin J → ℝ) : ℝ :=
  (∑ j : Fin J, (μ j)⁻¹) ^ 2 + ∑ j : Fin J, ((μ j)⁻¹) ^ 2

/-- Definitional evaluation of `ProbabilityTheory.hypoServiceSecondMoment`. -/
@[simp, grind =] lemma hypoServiceSecondMoment_apply (μ : Fin J → ℝ) :
    hypoServiceSecondMoment μ = (∑ j : Fin J, (μ j)⁻¹) ^ 2 + ∑ j : Fin J, ((μ j)⁻¹) ^ 2 := rfl

/-- Bridge between `hypoServiceFirstMoment μ` and `TauCeti.Probability.hypoexponentialMeasure`. -/
theorem hypoServiceFirstMoment_eq_integral {μ : Fin J → ℝ} (hμ : ∀ j, 0 < μ j) :
    hypoServiceFirstMoment μ = ∫ x, x ∂(TauCeti.Probability.hypoexponentialMeasure μ) := by
  rw [TauCeti.Probability.integral_id_hypoexponentialMeasure hμ, hypoServiceFirstMoment_apply]

private lemma two_mul_sum_piAntidiag_two (a : Fin J → ℝ) :
    (2 : ℝ) * ∑ k ∈ univ.piAntidiag 2, ∏ j : Fin J, a j ^ k j =
      (∑ j : Fin J, a j) ^ 2 + ∑ j : Fin J, a j ^ 2 := by
  classical
  have hpow2 : (∑ j : Fin J, a j) ^ 2 =
      ∑ k ∈ univ.piAntidiag 2, (Nat.multinomial univ k : ℝ) * ∏ j : Fin J, a j ^ k j := by
    rw [Finset.sum_pow_eq_sum_piAntidiag]
  have hsingle : ∀ i : Fin J, (Pi.single i 2 : Fin J → ℕ) ∈ univ.piAntidiag 2 := fun i ↦
    Finset.mem_piAntidiag.mpr ⟨by simp, fun _ _ ↦ mem_univ _⟩
  have hinj : Function.Injective (fun i : Fin J ↦ (Pi.single i 2 : Fin J → ℕ)) :=
    fun i₁ i₂ h ↦ by
      by_contra hne
      have h1 := congr_fun h i₁
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
      omega
  -- Step 1: Isolate diagonal terms `k = Pi.single i 2` inside `univ.piAntidiag 2`.
  have hsq_sum : ∑ i : Fin J, a i ^ 2 =
      ∑ k ∈ univ.piAntidiag 2,
        if ∃ i : Fin J, k = Pi.single i 2 then ∏ j : Fin J, a j ^ k j else 0 := by
    rw [← sum_filter]
    refine Finset.sum_bij (s := univ)
      (t := (univ.piAntidiag 2).filter fun k : Fin J → ℕ ↦ ∃ i : Fin J, k = Pi.single i 2)
      (fun i _ ↦ (Pi.single i 2 : Fin J → ℕ))
      (fun i _ ↦ mem_filter.mpr ⟨hsingle i, ⟨i, rfl⟩⟩)
      (fun _ _ _ _ h ↦ hinj h)
      (fun k hk ↦ ?_)
      (fun i _ ↦ ?_)
    · rcases (mem_filter.mp hk).2 with ⟨i, hi⟩
      exact ⟨i, mem_univ i, hi.symm⟩
    · have hprod : (∏ j : Fin J, a j ^ (Pi.single i 2 : Fin J → ℕ) j) =
          a i ^ (Pi.single i 2 : Fin J → ℕ) i :=
        Fintype.prod_eq_single i fun j hj ↦ by rw [Pi.single_eq_of_ne hj, pow_zero]
      rw [hprod, Pi.single_eq_same]
  -- Step 2: Evaluate `Nat.multinomial univ k` as `1` on diagonal terms and `2` off-diagonal.
  rw [hpow2, hsq_sum, ← sum_add_distrib, mul_sum]
  refine (sum_congr rfl fun k hk ↦ ?_).symm
  have hsumk : ∑ j : Fin J, k j = 2 := (Finset.mem_piAntidiag.mp hk).1
  by_cases hex : ∃ i : Fin J, k = Pi.single i 2
  · simp only [hex, ↓reduceIte]
    obtain ⟨i, rfl⟩ := hex
    have hfact : (∏ j : Fin J, (Pi.single (M := fun _ ↦ ℕ) i 2 j).factorial) = 2 := by
      have hprod : (∏ j : Fin J, (Pi.single (M := fun _ ↦ ℕ) i 2 j).factorial) =
          (Pi.single (M := fun _ ↦ ℕ) i 2 i).factorial :=
        Fintype.prod_eq_single i fun j hj ↦ by rw [Pi.single_eq_of_ne hj, Nat.factorial_zero]
      rw [hprod, Pi.single_eq_same]
      rfl
    have hmult : Nat.multinomial univ (Pi.single i 2 : Fin J → ℕ) = 1 := by
      have hm := Nat.multinomial_spec univ (Pi.single i 2 : Fin J → ℕ)
      rw [hfact, hsumk, Nat.factorial_two] at hm
      omega
    rw [hmult, Nat.cast_one, one_mul]
    ring
  · simp only [hex, ↓reduceIte]
    have hle1 : ∀ j : Fin J, k j ≤ 1 := fun j ↦ by
      by_contra hgt
      have hj2 : k j = 2 := by
        have hj_le : k j ≤ ∑ m : Fin J, k m :=
          single_le_sum (fun m _ ↦ Nat.zero_le _) (mem_univ j)
        omega
      refine hex ⟨j, funext fun m ↦ ?_⟩
      by_cases hm : m = j
      · subst hm; rw [Pi.single_eq_same, hj2]
      · rw [Pi.single_eq_of_ne hm]
        have hpair : k j + k m ≤ ∑ r : Fin J, k r :=
          add_le_sum (fun r _ ↦ Nat.zero_le _) (mem_univ j) (mem_univ m) (Ne.symm hm)
        omega
    have hfact : (∏ j : Fin J, (k j).factorial) = 1 :=
      prod_eq_one fun j _ ↦ by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hle1 j) with h0 | h1
        · simp [h0]
        · simp [h1]
    have hmult : Nat.multinomial univ k = 2 := by
      have hm := Nat.multinomial_spec univ k
      rw [hfact, one_mul, hsumk, Nat.factorial_two] at hm
      exact hm
    rw [hmult, Nat.cast_ofNat, add_zero]

/-- Bridge between `hypoServiceSecondMoment μ` and the second raw moment of
`TauCeti.Probability.hypoexponentialMeasure`. -/
theorem hypoServiceSecondMoment_eq_integral_sq {μ : Fin J → ℝ} (hμ : ∀ j, 0 < μ j) :
    hypoServiceSecondMoment μ = ∫ x, x ^ 2 ∂(TauCeti.Probability.hypoexponentialMeasure μ) := by
  rw [TauCeti.Probability.integral_pow_hypoexponentialMeasure hμ 2]
  simp only [Nat.factorial_two, Nat.cast_ofNat, hypoServiceSecondMoment_apply]
  exact (two_mul_sum_piAntidiag_two fun j : Fin J ↦ (μ j)⁻¹).symm

/-- Pollaczek–Khinchine mean number of customers in the $M/\mathrm{Hypo}/1/\infty$ system:
$E[K] = \rho + \frac{\lambda^2 \mathbb{E}[S^2]}{2(1 - \rho)}$. -/
@[expose] noncomputable def hypoInfMeanCustomers (lam : ℝ) (μ : Fin J → ℝ) : ℝ :=
  hypoQueueUtilization lam μ +
    lam ^ 2 * hypoServiceSecondMoment μ / (2 * (1 - hypoQueueUtilization lam μ))

/-- Definitional evaluation of `ProbabilityTheory.hypoInfMeanCustomers`. -/
@[simp, grind =] lemma hypoInfMeanCustomers_apply (lam : ℝ) (μ : Fin J → ℝ) :
    hypoInfMeanCustomers lam μ = hypoQueueUtilization lam μ +
      lam ^ 2 * hypoServiceSecondMoment μ / (2 * (1 - hypoQueueUtilization lam μ)) := rfl

private lemma two_mul_sum_mul_sum_Ici (a : Fin J → ℝ) :
    2 * ∑ i : Fin J, a i * ∑ m ∈ Ici i, a m = (∑ i : Fin J, a i) ^ 2 + ∑ i : Fin J, a i ^ 2 := by
  have h1 : ∑ i : Fin J, a i * ∑ m ∈ Ici i, a m =
      ∑ i : Fin J, ∑ m : Fin J, if i ≤ m then a i * a m else 0 :=
    sum_congr rfl fun i _ ↦ by
      rw [mul_sum, ← sum_filter]
      exact sum_congr (by ext m; simp) fun _ _ ↦ rfl
  have h2 : ∑ i : Fin J, ∑ m : Fin J, (if i ≤ m then a i * a m else 0) =
      ∑ i : Fin J, ∑ m : Fin J, if m ≤ i then a i * a m else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  have hpt : ∀ i m : Fin J,
      (if i ≤ m then a i * a m else 0) + (if m ≤ i then a i * a m else 0) =
        a i * a m + if i = m then a i * a m else 0 := fun i m ↦ by
    rcases lt_trichotomy i m with h | rfl | h
    · simp [h.le, not_le.mpr h, h.ne]
    · simp
    · simp [not_le.mpr h, h.le, h.ne']
  calc 2 * ∑ i : Fin J, a i * ∑ m ∈ Ici i, a m
      = (∑ i : Fin J, a i * ∑ m ∈ Ici i, a m) + (∑ i : Fin J, a i * ∑ m ∈ Ici i, a m) := two_mul _
    _ = (∑ i : Fin J, ∑ m : Fin J, if i ≤ m then a i * a m else 0) +
          (∑ i : Fin J, ∑ m : Fin J, if m ≤ i then a i * a m else 0) := by rw [h1, h2]
    _ = ∑ i : Fin J, ∑ m : Fin J, (a i * a m + if i = m then a i * a m else 0) := by
          simp_rw [← sum_add_distrib, hpt]
    _ = (∑ i : Fin J, a i) ^ 2 + ∑ i : Fin J, a i ^ 2 := by
          simp only [sum_add_distrib, sq, ← mul_sum, ← sum_mul, sum_ite_eq, mem_univ, ↓reduceIte]

private lemma sum_one_add_hypoDriftResolvent_col {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) (i : Fin J) :
    ∑ j : Fin J, (1 + lam • hypoDriftResolvent lam μ) j i =
      1 + lam / (1 - hypoQueueUtilization lam μ) * ∑ k ∈ Ici i, (μ k)⁻¹ := by
  let ρ := hypoQueueUtilization lam μ
  have h1ρ : 1 - ρ ≠ 0 := h.one_sub_utilization_pos.ne'
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sum_add_distrib]
  have hone : (∑ j : Fin J, (1 : Matrix (Fin J) (Fin J) ℝ) j i) = 1 := by
    rw [Fintype.sum_eq_single i fun j hj ↦ one_apply_ne hj, one_apply_eq]
  have hW : ∑ j : Fin J, lam * hypoDriftResolvent lam μ j i =
      lam * (∑ j ∈ Ici i, (μ j)⁻¹) +
        lam * (lam / (1 - ρ)) * (∑ j : Fin J, (μ j)⁻¹) * (∑ k ∈ Ici i, (μ k)⁻¹) := by
    simp_rw [hypoDriftResolvent_apply, mul_add, mul_ite, mul_one, mul_zero]
    rw [sum_add_distrib, ← sum_filter]
    have hfilt : (univ.filter fun j : Fin J ↦ i ≤ j) = Ici i := by ext j; simp
    rw [hfilt]
    congr 1
    · rw [← mul_sum]
    · calc ∑ j : Fin J, lam * ((μ j)⁻¹ * (lam / (1 - ρ) * ∑ m ∈ Ici i, (μ m)⁻¹))
          = ∑ j : Fin J, (μ j)⁻¹ * (lam * (lam / (1 - ρ)) * ∑ m ∈ Ici i, (μ m)⁻¹) :=
            sum_congr rfl fun j _ ↦ by ring
        _ = lam * (lam / (1 - ρ)) * (∑ j : Fin J, (μ j)⁻¹) * (∑ k ∈ Ici i, (μ k)⁻¹) := by
            rw [← sum_mul]; ring
  rw [hone, hW]
  have hρ_def : lam * ∑ j : Fin J, (μ j)⁻¹ = ρ := (hypoQueueUtilization_apply lam μ).symm
  have halg : lam * (∑ k ∈ Ici i, (μ k)⁻¹) +
      lam * (lam / (1 - ρ)) * (∑ j : Fin J, (μ j)⁻¹) * (∑ k ∈ Ici i, (μ k)⁻¹) =
      lam / (1 - ρ) * (∑ k ∈ Ici i, (μ k)⁻¹) := by
    linear_combination (lam / (1 - ρ) * ∑ k ∈ Ici i, (μ k)⁻¹) * hρ_def -
      (lam * (∑ k ∈ Ici i, (μ k)⁻¹)) * (div_mul_cancel₀ (1 : ℝ) h1ρ)
  linarith

section NonemptyMoments
variable [NeZero J]

private lemma one_add_hypoDriftResolvent_mul_hypoRateMatrix {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) :
    (1 + lam • hypoDriftResolvent lam μ) * hypoRateMatrix lam μ =
      lam • hypoDriftResolvent lam μ := by
  let U := 1 + lam • hypoDriftResolvent lam μ
  have hsub : U - U * hypoRateMatrix lam μ = 1 := by
    simpa only [U, mul_sub, mul_one] using
      mul_eq_one_comm.mp (one_sub_hypoRateMatrix_mul_one_add_hypoDriftResolvent h)
  calc U * hypoRateMatrix lam μ = U - (U - U * hypoRateMatrix lam μ) := by abel
    _ = lam • hypoDriftResolvent lam μ := by rw [hsub]; dsimp only [U]; abel

private lemma one_sub_transpose_hypoRateMatrix_mul_resolvent {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) :
    (1 - (hypoRateMatrix lam μ)ᵀ) * (1 + lam • hypoDriftResolvent lam μ)ᵀ = 1 := by
  have ht := congr_arg Matrix.transpose
    (mul_eq_one_comm.mp (one_sub_hypoRateMatrix_mul_one_add_hypoDriftResolvent h))
  simpa only [transpose_mul, transpose_sub, transpose_one] using ht

private lemma realSpectralRadius_transpose_hypoRateMatrix_lt_one {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) :
    ((hypoRateMatrix lam μ)ᵀ).realSpectralRadius < 1 := by
  simpa only [Matrix.realSpectralRadius_transpose] using realSpectralRadius_hypoRateMatrix_lt_one h

private lemma hypoInfLevelVec_succ_eq_sum_transpose_pow (lam : ℝ) (μ : Fin J → ℝ)
    (n : ℕ) (j : Fin J) :
    hypoInfLevelVec lam μ (n + 1) j =
      ∑ i : Fin J, hypoInfLevelVec lam μ 1 i * ((hypoRateMatrix lam μ)ᵀ ^ n) i j := by
  have h1 := congr_fun (hypoInfLevelVec_succ_eq_hypoRateMatrix_pow_mulVec lam μ n) j
  simpa only [mulVec, dotProduct, ← Matrix.transpose_pow, transpose_apply, mul_comm] using h1

/-- Matrix-resolvent identity $\pi_1 (I_J - R)^{-2} \mathbf{1} = \mathrm{hypoInfMeanCustomers}$
under `IsHypoQueueUnderloaded`. -/
theorem hypoInfLevelVec_one_vecMul_inv_one_sub_sq_dotProduct {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) :
    (hypoInfLevelVec lam μ 1 ᵥ* ((1 - (hypoRateMatrix lam μ)ᵀ)⁻¹ ^ 2)) ⬝ᵥ (1 : Fin J → ℝ) =
      hypoInfMeanCustomers lam μ := by
  -- Step 1: Identify `(1 - R)⁻¹` with the transposed drift resolvent `U`.
  let U := (1 + lam • hypoDriftResolvent lam μ)ᵀ
  have hRU : (1 - (hypoRateMatrix lam μ)ᵀ) * U = 1 :=
    one_sub_transpose_hypoRateMatrix_mul_resolvent h
  rw [Matrix.inv_eq_right_inv hRU]
  -- Step 2: Evaluate `π₁ ᵥ* U` as `i ↦ lam * (μ i)⁻¹`.
  let ρ := hypoQueueUtilization lam μ
  have h1ρ : 1 - ρ ≠ 0 := h.one_sub_utilization_pos.ne'
  have hπU : ∀ i : Fin J, (hypoInfLevelVec lam μ 1 ᵥ* U) i = lam * (μ i)⁻¹ := fun i ↦ by
    simp only [vecMul, dotProduct, hypoInfLevelVec_succ, hypoInfStationary_some_eq_pow_apply,
      U, transpose_apply]
    simp_rw [zero_add, pow_one, mul_assoc]
    rw [← mul_sum]
    have hmul : ∑ x : Fin J, hypoRateMatrix lam μ x 0 * (1 + lam • hypoDriftResolvent lam μ) i x =
        ((1 + lam • hypoDriftResolvent lam μ) * hypoRateMatrix lam μ) i 0 := by
      rw [Matrix.mul_apply]; exact sum_congr rfl fun x _ ↦ mul_comm _ _
    rw [hmul, one_add_hypoDriftResolvent_mul_hypoRateMatrix h, Matrix.smul_apply, smul_eq_mul,
      hypoDriftResolvent_apply, ite_eq_left (Fin.zero_le i)]
    have hsum0 : ∑ m ∈ Ici (0 : Fin J), (μ m)⁻¹ = ∑ m : Fin J, (μ m)⁻¹ :=
      sum_congr (by ext m; simp only [mem_Ici, Fin.zero_le, mem_univ]) fun _ _ ↦ rfl
    rw [hsum0]
    have hρ_def : lam * ∑ m : Fin J, (μ m)⁻¹ = ρ := (hypoQueueUtilization_apply lam μ).symm
    have hden := mul_inv_cancel₀ h1ρ
    rw [div_eq_mul_inv]
    linear_combination lam * (μ i)⁻¹ * (lam * (∑ m : Fin J, (μ m)⁻¹)) * hden +
      lam * (μ i)⁻¹ * hρ_def
  -- Step 3: Contract `(π₁ ᵥ* U) ᵥ* U` against `1` and apply the upper-triangular sum identity.
  rw [sq, ← vecMul_vecMul]
  simp only [vecMul, dotProduct, Pi.one_apply, mul_one]
  rw [sum_comm]
  simp_rw [← mul_sum]
  have hπU' : ∀ x : Fin J, (∑ i : Fin J, hypoInfLevelVec lam μ 1 i * U i x) = lam * (μ x)⁻¹ := hπU
  have hcol : ∀ i : Fin J, ∑ j : Fin J, U i j =
      1 + lam / (1 - ρ) * ∑ k ∈ Ici i, (μ k)⁻¹ := fun i ↦ by
    simpa only [U, transpose_apply] using sum_one_add_hypoDriftResolvent_col h i
  simp_rw [hπU', hcol]
  have h2 := two_mul_sum_mul_sum_Ici (fun i : Fin J ↦ (μ i)⁻¹)
  have halg : (∑ i : Fin J, lam * (μ i)⁻¹ * (1 + lam / (1 - ρ) * ∑ k ∈ Ici i, (μ k)⁻¹)) =
      lam * ∑ i : Fin J, (μ i)⁻¹ +
        lam ^ 2 / (1 - ρ) * ∑ i : Fin J, (μ i)⁻¹ * ∑ k ∈ Ici i, (μ k)⁻¹ := by
    simp only [mul_add, sum_add_distrib]
    congr 1
    · simp only [mul_one, ← mul_sum]
    · calc ∑ i : Fin J, lam * (μ i)⁻¹ * (lam / (1 - ρ) * ∑ k ∈ Ici i, (μ k)⁻¹)
          = ∑ i : Fin J, (lam ^ 2 / (1 - ρ)) * ((μ i)⁻¹ * ∑ k ∈ Ici i, (μ k)⁻¹) :=
            sum_congr rfl fun i _ ↦ by ring
        _ = lam ^ 2 / (1 - ρ) * ∑ i : Fin J, (μ i)⁻¹ * ∑ k ∈ Ici i, (μ k)⁻¹ := by rw [← mul_sum]
  have hsecond : lam ^ 2 / (1 - ρ) * ∑ i : Fin J, (μ i)⁻¹ * ∑ k ∈ Ici i, (μ k)⁻¹ =
      lam ^ 2 * ((∑ j : Fin J, (μ j)⁻¹) ^ 2 + ∑ j : Fin J, ((μ j)⁻¹) ^ 2) / (2 * (1 - ρ)) := by
    rw [← h2]
    field_simp
  rw [halg, hsecond, hypoInfMeanCustomers_apply, hypoServiceSecondMoment_apply]
  dsimp only [ρ]
  rw [hypoQueueUtilization_apply]

/-- **Pollaczek–Khinchine Shifted Queue-Length Moment Series**: under `IsHypoQueueUnderloaded`,
$\sum_{n=0}^\infty (n + 1)\,\widetilde{\eta}_{\mathrm{lvl}}(n + 1) = E[K]$. -/
theorem hasSum_hypoInfLevelProb_succ_mul_nat_add_one {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * hypoInfLevelProb lam μ (n + 1))
      (hypoInfMeanCustomers lam μ) := by
  let R := (hypoRateMatrix lam μ)ᵀ
  let U := (1 + lam • hypoDriftResolvent lam μ)ᵀ
  have hr : R.realSpectralRadius < 1 := realSpectralRadius_transpose_hypoRateMatrix_lt_one h
  have hRU : (1 - R) * U = 1 := one_sub_transpose_hypoRateMatrix_mul_resolvent h
  have hinv : (1 - R)⁻¹ = U := Matrix.inv_eq_right_inv hRU
  have hmat := Matrix.hasSum_nat_add_one_smul_pow_of_realSpectralRadius_lt_one hr hRU
  have hval : (∑ j : Fin J, ∑ i : Fin J, hypoInfLevelVec lam μ 1 i * (U ^ 2) i j) =
      hypoInfMeanCustomers lam μ := by
    have hdot := hypoInfLevelVec_one_vecMul_inv_one_sub_sq_dotProduct h
    rw [hinv] at hdot
    simpa only [vecMul, dotProduct, Pi.one_apply, mul_one] using hdot
  rw [← hval]
  have hs : HasSum (fun n : ℕ ↦
      ∑ j : Fin J, ∑ i : Fin J, hypoInfLevelVec lam μ 1 i * (((n + 1 : ℕ) : ℝ) • R ^ n) i j)
      (∑ j : Fin J, ∑ i : Fin J, hypoInfLevelVec lam μ 1 i * (U ^ 2) i j) :=
    hasSum_sum fun j _ ↦ hasSum_sum fun i _ ↦
      (Pi.hasSum.mp (Pi.hasSum.mp hmat i) j).mul_left (hypoInfLevelVec lam μ 1 i)
  refine hs.congr_fun fun n ↦ ?_
  rw [hypoInfLevelProb_apply]
  simp_rw [hypoInfLevelVec_succ_eq_sum_transpose_pow lam μ n, mul_sum, Matrix.smul_apply,
    smul_eq_mul]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Pollaczek–Khinchine Mean System Size Series**: under `IsHypoQueueUnderloaded`,
$\sum_{k=0}^\infty k\,\widetilde{\eta}_{\mathrm{lvl}}(k) = E[K]$. -/
theorem hasSum_hypoInfLevelProb_mul_nat {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * hypoInfLevelProb lam μ k) (hypoInfMeanCustomers lam μ) := by
  rw [← hasSum_nat_add_iff' 1, sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  exact (hasSum_hypoInfLevelProb_succ_mul_nat_add_one h).congr_fun fun n ↦ by
    rw [add_comm n 1]

/-- Closed-form `tsum` evaluation of the mean customer count under `IsHypoQueueUnderloaded`. -/
theorem hypoInfMeanCustomers_eq {lam : ℝ} {μ : Fin J → ℝ} (h : IsHypoQueueUnderloaded lam μ) :
    (∑' k : ℕ, (k : ℝ) * hypoInfLevelProb lam μ k) = hypoInfMeanCustomers lam μ :=
  (hasSum_hypoInfLevelProb_mul_nat h).tsum_eq

/-- **Phase-Weighted Stationary Series**: under `IsHypoQueueUnderloaded`, for any phase weight
$\varphi : \mathrm{Fin}\, J \to \mathbb{R}$,
$\sum_{n=0}^\infty \sum_{j=0}^{J-1} \varphi(j)\,\widetilde{\eta}(n, j) =
\lambda \sum_{j=0}^{J-1} \varphi(j)\,\mu_j^{-1}$. -/
theorem hasSum_hypoInf_phase_weighted {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) (φ : Fin J → ℝ) :
    HasSum (fun n : ℕ ↦ ∑ j : Fin J, φ j * hypoInfStationary lam μ (some (n, j)))
      (lam * ∑ j : Fin J, φ j * (μ j)⁻¹) := by
  have hs := hasSum_sum fun j (_ : j ∈ univ) ↦
    (hasSum_hypoInfStationary_phase h j).mul_left (φ j)
  have hsum : (∑ j : Fin J, φ j * (lam * (μ j)⁻¹)) = lam * ∑ j : Fin J, φ j * (μ j)⁻¹ := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  rwa [hsum] at hs

/-- Matrix-resolvent form of the phase-weighted stationary sum:
$\pi_1 (I_J - R)^{-1} \varphi = \lambda \sum_{j=0}^{J-1} \varphi(j)\,\mu_j^{-1}$. -/
theorem hypoInfLevelVec_one_vecMul_inv_one_sub_dotProduct {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) (φ : Fin J → ℝ) :
    (hypoInfLevelVec lam μ 1 ᵥ* (1 - (hypoRateMatrix lam μ)ᵀ)⁻¹) ⬝ᵥ φ =
      lam * ∑ j : Fin J, φ j * (μ j)⁻¹ := by
  let R := (hypoRateMatrix lam μ)ᵀ
  let U := (1 + lam • hypoDriftResolvent lam μ)ᵀ
  have hr : R.realSpectralRadius < 1 := realSpectralRadius_transpose_hypoRateMatrix_lt_one h
  have hRU : (1 - R) * U = 1 := one_sub_transpose_hypoRateMatrix_mul_resolvent h
  rw [Matrix.inv_eq_right_inv hRU]
  have hqbd := hasSum_qbdMatrixGeomVec_dotProduct hr hRU (hypoInfLevelVec lam μ 1) φ
  have hsame : (fun n : ℕ ↦ (hypoInfLevelVec lam μ 1 ᵥ* R ^ n) ⬝ᵥ φ) =
      fun n : ℕ ↦ ∑ j : Fin J, φ j * hypoInfStationary lam μ (some (n, j)) := by
    ext n
    simp only [vecMul, dotProduct]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← hypoInfLevelVec_succ, hypoInfLevelVec_succ_eq_sum_transpose_pow lam μ n j, mul_comm (φ j)]
  rw [hsame] at hqbd
  exact hqbd.unique (hasSum_hypoInf_phase_weighted h φ)

/-- Closed-form `tsum` evaluation of the phase-weighted stationary sum. -/
theorem hypoInfMeanPhase_eq {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) (φ : Fin J → ℝ) :
    (∑' n : ℕ, ∑ j : Fin J, φ j * hypoInfStationary lam μ (some (n, j))) =
      lam * ∑ j : Fin J, φ j * (μ j)⁻¹ :=
  (hasSum_hypoInf_phase_weighted h φ).tsum_eq

end NonemptyMoments
end PollaczekKhinchineMoments

section MomentWitnesses

/-- Concrete Pollaczek–Khinchine mean customer count $E[K] = \frac{7}{8}$ at
$J = 2, \lambda = \frac{1}{4}, \mu = (1, 1)$. -/
theorem hypoInfMeanCustomers_two_quarter_one :
    hypoInfMeanCustomers (1 / 4) (fun _ : Fin 2 ↦ (1 : ℝ)) = 7 / 8 := by
  rw [hypoInfMeanCustomers_apply, hypoServiceSecondMoment_apply, hypoQueueUtilization_apply,
    Fin.sum_univ_two]
  norm_num

/-- Concrete phase-weighted stationary sum $\frac{1}{4}$ for phase index $j \in \mathrm{Fin}\, 2$ at
$J = 2, \lambda = \frac{1}{4}, \mu = (1, 1)$. -/
theorem hypoInfPhaseWeighted_two_quarter_one :
    (∑' n : ℕ, ∑ j : Fin 2, (j.val : ℝ) *
      hypoInfStationary (1 / 4) (fun _ : Fin 2 ↦ (1 : ℝ)) (some (n, j))) = 1 / 4 := by
  rw [hypoInfMeanPhase_eq isHypoQueueUnderloaded_two_quarter_one, Fin.sum_univ_two]
  norm_num

end MomentWitnesses
end ProbabilityTheory
