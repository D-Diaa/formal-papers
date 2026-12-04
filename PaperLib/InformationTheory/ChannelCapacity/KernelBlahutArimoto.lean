/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.Entropy.Shannon

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import PaperLib.InformationTheory.Entropy.DistributedTesting.IProjection

/-!
# Blahut–Arimoto Convergence for General Markov Kernels and Averaged Kernel Families

This module develops the exponential-tilt Blahut–Arimoto algorithm (Arimoto 1972; Blahut 1972;
Csiszár 1974; Csiszár–Tusnády 1984) for general Markov kernels $\kappa : K \leadsto Y$ with a
finite nonempty input alphabet $K$ and an arbitrary measurable output space $Y$, as well as for
averaged (compound / fading) channel families $\kappa : \Theta \to \mathrm{Kernel}\, K\, Y$
integrated against a probability measure $\mu_\Theta$.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) without external finiteness assumptions on $\kappa$: for every full-support input
distribution $p$ on $K$, the data-processing inequality automatically yields
$D(\kappa(k) \Vert \kappa \circ_m p) \le -\log p(k) < \infty$ and
$I(p, \kappa) \le \log |K| < \infty$.

## Main definitions

* `PaperLib.InformationTheory.ChannelCapacity.baaTiltNorm`,
  `PaperLib.InformationTheory.ChannelCapacity.baaTiltStep`,
  `PaperLib.InformationTheory.ChannelCapacity.baaTiltSeq`: abstract exponential-tilt normalization,
  single-step update, and iterate sequence on `PMF K`.
* `PaperLib.InformationTheory.ChannelCapacity.kernelBaaDiv`,
  `PaperLib.InformationTheory.ChannelCapacity.kernelBaaStep`,
  `PaperLib.InformationTheory.ChannelCapacity.kernelBaaSeq`: conditional KL score, single-step
  Blahut–Arimoto update, and iterate sequence for a general Markov kernel.
* `PaperLib.InformationTheory.ChannelCapacity.avgChannelMutualInfo`,
  `PaperLib.InformationTheory.ChannelCapacity.avgBaaDiv`,
  `PaperLib.InformationTheory.ChannelCapacity.avgBaaStep`,
  `PaperLib.InformationTheory.ChannelCapacity.avgBaaSeq`: averaged mutual information, averaged
  conditional KL score, single-step update, and iterate sequence for a parameterized Markov kernel
  family.

## Main results

* `PaperLib.InformationTheory.ChannelCapacity.discreteKLDiv_sub_discreteKLDiv_baaTiltStep`,
  `PaperLib.InformationTheory.ChannelCapacity.monotone_baaTiltSeq`,
  `PaperLib.InformationTheory.ChannelCapacity.baaTiltSeq_step_sub_le`,
  `PaperLib.InformationTheory.ChannelCapacity.baaTiltSeq_sub_le`,
  `PaperLib.InformationTheory.ChannelCapacity.tendsto_baaTiltSeq`: abstract log-ratio identity,
  monotone ascent, Arimoto–Csiszár telescoping $O(1/T)$ rate, and global convergence to the
  supremum.
* `PaperLib.InformationTheory.ChannelCapacity.klDiv_apply_comp_toMeasure_le`,
  `PaperLib.InformationTheory.ChannelCapacity.channelMutualInfo_toMeasure_le_log_card`,
  `PaperLib.InformationTheory.ChannelCapacity.toReal_channelMutualInfo_add_toReal_klDiv_comp`:
  automatic finiteness bounds and real-valued Kemperman–Golden identity for finite-input Markov
  kernels.
* `PaperLib.InformationTheory.ChannelCapacity.monotone_channelMutualInfo_kernelBaaSeq`,
  `PaperLib.InformationTheory.ChannelCapacity.channelMutualInfo_sub_kernelBaaSeq_le`,
  `PaperLib.InformationTheory.ChannelCapacity.channelMutualInfo_sub_kernelBaaSeq_uniform_le`,
  `PaperLib.InformationTheory.ChannelCapacity.tendsto_channelMutualInfo_kernelBaaSeq`: single
  Markov kernel Blahut–Arimoto monotonicity, $O(1/T)$ rate, and global convergence to capacity.
* `PaperLib.InformationTheory.ChannelCapacity.avgChannelMutualInfo_le_log_card`,
  `PaperLib.InformationTheory.ChannelCapacity.monotone_avgChannelMutualInfo_avgBaaSeq`,
  `PaperLib.InformationTheory.ChannelCapacity.avgChannelMutualInfo_sub_avgBaaSeq_le`,
  `PaperLib.InformationTheory.ChannelCapacity.avgChannelMutualInfo_sub_avgBaaSeq_uniform_le`,
  `PaperLib.InformationTheory.ChannelCapacity.tendsto_avgChannelMutualInfo_avgBaaSeq`: averaged /
  fading kernel family Blahut–Arimoto capacity bound, monotonicity, $O(1/T)$ rate, and global
  convergence.
* `PaperLib.InformationTheory.ChannelCapacity.kernelBaaStep_id_eq_uniformFintype`,
  `PaperLib.InformationTheory.ChannelCapacity.kernelBaaSeq_uniform_id_bool`,
  `PaperLib.InformationTheory.ChannelCapacity.exists_kernelBaaSeq_strict_improvement_id_bool`:
  one-step uniformization for noiseless identity channels and concrete Boolean fixed-point and
  strict-improvement benchmarks.

## References

* S. Arimoto, *An algorithm for computing the capacity of arbitrary discrete memoryless channels*,
  IEEE Trans. Inf. Theory 18(1) (1972), 14–20, doi:10.1109/TIT.1972.1054753.
* R. E. Blahut, *Computation of channel capacity and rate-distortion functions*, IEEE Trans. Inf.
  Theory 18(4) (1972), 460–473, doi:10.1109/TIT.1972.1054855.
* I. Csiszár and G. Tusnády, *Information geometry and alternating minimization procedures*,
  Statistics & Decisions, Supplement Issue 1 (1984), 205–237.
* I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press, 2011, ISBN 978-0-521-19681-9.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.

## Tags

Blahut–Arimoto algorithm, channel capacity, Markov kernel, Kullback–Leibler divergence,
exponential tilt, fading channel, alternating minimization
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open PaperLib.InformationTheory (klDiv_pmf_eq_ofReal_sum toReal_klDiv_pmf)
open scoped ENNReal NNReal Topology

namespace PaperLib.InformationTheory.ChannelCapacity

/-! ### Abstract exponential-tilt Blahut–Arimoto core -/

section AbstractCore

private lemma toReal_pmf_pos {K : Type*} {p : PMF K} {k : K} (hk : p k ≠ 0) :
    0 < (p k).toReal :=
  ENNReal.toReal_pos hk (p.apply_ne_top k)

private lemma toReal_pmf_le_one {K : Type*} (p : PMF K) (k : K) : (p k).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one k)

private lemma uniformFintype_ne_zero {K : Type*} [Fintype K] [Nonempty K] (k : K) :
    PMF.uniformFintype K k ≠ 0 := by
  rw [PMF.uniformFintype_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

variable {K : Type*} [Fintype K]

private lemma sum_toReal_pmf (p : PMF K) : ∑ k : K, (p k).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun k _ ↦ p.apply_ne_top k)]
  have hsum : ∑ k : K, p k = 1 := by
    simpa only [tsum_fintype] using p.tsum_coe
  rw [hsum, ENNReal.toReal_one]

private lemma discreteKLDiv_pmf_nonneg (p q : PMF K) (hq : ∀ k, q k ≠ 0) :
    0 ≤ discreteKLDiv (fun k ↦ (p k).toReal) (fun k ↦ (q k).toReal) :=
  discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    (sum_toReal_pmf p) (sum_toReal_pmf q)
    (fun k hqk ↦ absurd hqk (toReal_pmf_pos (hq k)).ne')

/-- The exponential-tilt normalizing partition function
$Z(p) = \sum_{k \in K} p(k)\exp(d(p, k))$ for a score function $d : \mathcal{P}(K) \to K \to
\mathbb{R}$. -/
noncomputable def baaTiltNorm (d : PMF K → K → ℝ) (p : PMF K) : ℝ :=
  ∑ k : K, (p k).toReal * Real.exp (d p k)

/-- Definitional expansion of `baaTiltNorm`. -/
theorem baaTiltNorm_def (d : PMF K → K → ℝ) (p : PMF K) :
    baaTiltNorm d p = ∑ k : K, (p k).toReal * Real.exp (d p k) := by
  rfl

/-- The exponential-tilt partition function `baaTiltNorm d p` is strictly positive for every input
distribution `p : PMF K`. -/
theorem baaTiltNorm_pos (d : PMF K → K → ℝ) (p : PMF K) : 0 < baaTiltNorm d p := by
  rw [baaTiltNorm_def]
  have hne : ∃ k : K, 0 < (p k).toReal := by
    by_contra hall
    push Not at hall
    have hzero : ∑ k : K, (p k).toReal = 0 :=
      Finset.sum_eq_zero fun k _ ↦ le_antisymm (hall k) ENNReal.toReal_nonneg
    linarith [sum_toReal_pmf p]
  obtain ⟨k₀, hk₀⟩ := hne
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
    ⟨k₀, Finset.mem_univ k₀, mul_pos hk₀ (Real.exp_pos _)⟩

/-- One step of the abstract exponential-tilt Blahut–Arimoto update, tilting `p` by
$\exp(d(p, \cdot))$ and normalizing by `baaTiltNorm d p`. -/
noncomputable def baaTiltStep (d : PMF K → K → ℝ) (p : PMF K) : PMF K :=
  PMF.ofFintype
    (fun k ↦ ENNReal.ofReal ((p k).toReal * Real.exp (d p k) / baaTiltNorm d p))
    (by
      have hZ : 0 < baaTiltNorm d p := baaTiltNorm_pos d p
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun k _ ↦ div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) hZ.le),
        ← Finset.sum_div, ← baaTiltNorm_def, div_self hZ.ne', ENNReal.ofReal_one])

/-- Evaluation formula for `baaTiltStep d p`. -/
@[simp, grind =]
theorem baaTiltStep_apply (d : PMF K → K → ℝ) (p : PMF K) (k : K) :
    baaTiltStep d p k =
      ENNReal.ofReal ((p k).toReal * Real.exp (d p k) / baaTiltNorm d p) := by
  simp [baaTiltStep]

/-- Real-valued evaluation formula for `baaTiltStep d p`. -/
@[grind =]
theorem toReal_baaTiltStep (d : PMF K → K → ℝ) (p : PMF K) (k : K) :
    (baaTiltStep d p k).toReal = (p k).toReal * Real.exp (d p k) / baaTiltNorm d p := by
  rw [baaTiltStep_apply, ENNReal.toReal_ofReal]
  exact div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
    (baaTiltNorm_pos d p).le

/-- The exponential-tilt update preserves positivity of every atom in the support of `p`. -/
theorem baaTiltStep_ne_zero (d : PMF K → K → ℝ) {p : PMF K} {k : K} (hk : p k ≠ 0) :
    baaTiltStep d p k ≠ 0 := by
  rw [baaTiltStep_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact div_pos (mul_pos (toReal_pmf_pos hk) (Real.exp_pos _)) (baaTiltNorm_pos d p)

/-- The abstract exponential-tilt Blahut–Arimoto iterate sequence initialized at `p₀ : PMF K`. -/
noncomputable def baaTiltSeq (d : PMF K → K → ℝ) (p₀ : PMF K) : ℕ → PMF K
  | 0 => p₀
  | t + 1 => baaTiltStep d (baaTiltSeq d p₀ t)

/-- At step `0`, `baaTiltSeq d p₀` equals the initial distribution `p₀`. -/
@[simp, grind =]
theorem baaTiltSeq_zero (d : PMF K → K → ℝ) (p₀ : PMF K) :
    baaTiltSeq d p₀ 0 = p₀ := by
  rfl

/-- Successor recurrence for `baaTiltSeq d p₀`. -/
@[simp, grind =]
theorem baaTiltSeq_succ (d : PMF K → K → ℝ) (p₀ : PMF K) (t : ℕ) :
    baaTiltSeq d p₀ (t + 1) = baaTiltStep d (baaTiltSeq d p₀ t) := by
  rfl

/-- Starting from a full-support distribution `p₀`, every iterate of `baaTiltSeq d p₀` has full
support. -/
theorem baaTiltSeq_ne_zero (d : PMF K → K → ℝ) {p₀ : PMF K} (h₀ : ∀ k, p₀ k ≠ 0) (t : ℕ)
    (k : K) : baaTiltSeq d p₀ t k ≠ 0 := by
  induction t with
  | zero => exact h₀ k
  | succ t ih => exact baaTiltStep_ne_zero d ih

/-- **Exact KL-difference identity for one exponential-tilt step**: for any full-support `p : PMF K`
and any `q : PMF K`,
$D_{\mathrm{KL}}(q \Vert p) - D_{\mathrm{KL}}(q \Vert T_d(p)) = \sum_k q(k) d(p, k) - \log Z(p)$.
-/
theorem discreteKLDiv_sub_discreteKLDiv_baaTiltStep (d : PMF K → K → ℝ) {p : PMF K}
    (hp : ∀ k, p k ≠ 0) (q : PMF K) :
    discreteKLDiv (fun k ↦ (q k).toReal) (fun k ↦ (p k).toReal) -
        discreteKLDiv (fun k ↦ (q k).toReal) (fun k ↦ (baaTiltStep d p k).toReal) =
      (∑ k : K, (q k).toReal * d p k) - Real.log (baaTiltNorm d p) := by
  have hZ : 0 < baaTiltNorm d p := baaTiltNorm_pos d p
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ k : K,
      (q k).toReal * Real.log ((q k).toReal / (p k).toReal) -
        (q k).toReal * Real.log ((q k).toReal / (baaTiltStep d p k).toReal) =
      (q k).toReal * (d p k - Real.log (baaTiltNorm d p)) := by
    intro k
    by_cases hqk : q k = 0
    · simp [hqk]
    · have hqpos : 0 < (q k).toReal := toReal_pmf_pos hqk
      have hppos : 0 < (p k).toReal := toReal_pmf_pos (hp k)
      have hp'pos : 0 < (baaTiltStep d p k).toReal := toReal_pmf_pos (baaTiltStep_ne_zero d (hp k))
      rw [← mul_sub, Real.log_div hqpos.ne' hppos.ne', Real.log_div hqpos.ne' hp'pos.ne',
        toReal_baaTiltStep, Real.log_div (mul_pos hppos (Real.exp_pos _)).ne' hZ.ne',
        Real.log_mul hppos.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
  simp_rw [hterm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal_pmf, one_mul]

/-- Exact Jensen gap identity for the log partition function:
$\log Z(p) = \sum_k p(k) d(p, k) + D_{\mathrm{KL}}(p \Vert T_d(p))$. -/
theorem log_baaTiltNorm_eq_add_discreteKLDiv (d : PMF K → K → ℝ) {p : PMF K}
    (hp : ∀ k, p k ≠ 0) :
    Real.log (baaTiltNorm d p) =
      (∑ k : K, (p k).toReal * d p k) +
        discreteKLDiv (fun k ↦ (p k).toReal) (fun k ↦ (baaTiltStep d p k).toReal) := by
  have hid := discreteKLDiv_sub_discreteKLDiv_baaTiltStep d hp p
  rw [discreteKLDiv_self, zero_sub] at hid
  linarith

/-- Lower bound $\sum_k p(k) d(p, k) \le \log Z(p)$ for every full-support `p : PMF K`. -/
theorem sum_mul_le_log_baaTiltNorm (d : PMF K → K → ℝ) {p : PMF K} (hp : ∀ k, p k ≠ 0) :
    ∑ k : K, (p k).toReal * d p k ≤ Real.log (baaTiltNorm d p) := by
  rw [log_baaTiltNorm_eq_add_discreteKLDiv d hp]
  linarith [discreteKLDiv_pmf_nonneg p (baaTiltStep d p) (fun k ↦ baaTiltStep_ne_zero d (hp k))]

/-- Exact dual representation of the log partition function at the updated iterate:
$\log Z(p) = \sum_k T_d(p)(k) d(p, k) - D_{\mathrm{KL}}(T_d(p) \Vert p)$. -/
theorem log_baaTiltNorm_eq_sub_discreteKLDiv (d : PMF K → K → ℝ) {p : PMF K}
    (hp : ∀ k, p k ≠ 0) :
    Real.log (baaTiltNorm d p) =
      (∑ k : K, (baaTiltStep d p k).toReal * d p k) -
        discreteKLDiv (fun k ↦ (baaTiltStep d p k).toReal) (fun k ↦ (p k).toReal) := by
  have hid := discreteKLDiv_sub_discreteKLDiv_baaTiltStep d hp (baaTiltStep d p)
  rw [discreteKLDiv_self, sub_zero] at hid
  linarith

/-- Relative entropy of any `PMF K` to the uniform distribution is bounded by $\log |K|$. -/
theorem discreteKLDiv_uniformFintype_le_log_card [Nonempty K] (p : PMF K) :
    discreteKLDiv (fun k ↦ (p k).toReal) (fun k ↦ (PMF.uniformFintype K k).toReal) ≤
      Real.log (Fintype.card K) := by
  have hcard : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [discreteKLDiv_eq_sum]
  have hterm : ∀ k : K,
      (p k).toReal * Real.log ((p k).toReal / (PMF.uniformFintype K k).toReal) ≤
        (p k).toReal * Real.log (Fintype.card K) := by
    intro k
    by_cases hpk : p k = 0
    · simp [hpk]
    · have hppos : 0 < (p k).toReal := toReal_pmf_pos hpk
      have hple : (p k).toReal ≤ 1 := toReal_pmf_le_one p k
      have hunif : (PMF.uniformFintype K k).toReal = (Fintype.card K : ℝ)⁻¹ := by
        rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      rw [hunif, div_inv_eq_mul, Real.log_mul hppos.ne' hcard.ne', mul_add]
      have hlog_nonpos : Real.log (p k).toReal ≤ 0 := Real.log_nonpos hppos.le hple
      nlinarith
  calc ∑ k : K, (p k).toReal * Real.log ((p k).toReal / (PMF.uniformFintype K k).toReal)
      ≤ ∑ k : K, (p k).toReal * Real.log (Fintype.card K) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (∑ k : K, (p k).toReal) * Real.log (Fintype.card K) := by rw [Finset.sum_mul]
    _ = Real.log (Fintype.card K) := by rw [sum_toReal_pmf, one_mul]

/-- **Abstract monotone ascent**: under the score-representation and KL-gap inequalities, the
objective `I` is nondecreasing along `baaTiltSeq d p₀`. -/
theorem monotone_baaTiltSeq {I : PMF K → ℝ} {d : PMF K → K → ℝ} {p₀ : PMF K}
    (h₀ : ∀ k, p₀ k ≠ 0)
    (hI_eq : ∀ p : PMF K, (∀ k, p k ≠ 0) → I p = ∑ k : K, (p k).toReal * d p k)
    (hI_gap : ∀ p : PMF K, (∀ k, p k ≠ 0) →
      (∑ k : K, (baaTiltStep d p k).toReal * d p k) - I (baaTiltStep d p) ≤
        discreteKLDiv (fun k ↦ (baaTiltStep d p k).toReal) (fun k ↦ (p k).toReal)) :
    Monotone fun t ↦ I (baaTiltSeq d p₀ t) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  have ht : ∀ k, baaTiltSeq d p₀ t k ≠ 0 := baaTiltSeq_ne_zero d h₀ t
  have h1 : I (baaTiltSeq d p₀ t) ≤ Real.log (baaTiltNorm d (baaTiltSeq d p₀ t)) := by
    rw [hI_eq _ ht]
    exact sum_mul_le_log_baaTiltNorm d ht
  have h2 : Real.log (baaTiltNorm d (baaTiltSeq d p₀ t)) ≤ I (baaTiltSeq d p₀ (t + 1)) := by
    rw [baaTiltSeq_succ, log_baaTiltNorm_eq_sub_discreteKLDiv d ht]
    linarith [hI_gap _ ht]
  exact h1.trans h2

/-- **Single-step Arimoto–Csiszár telescoping inequality** for the abstract exponential-tilt
iteration. -/
theorem baaTiltSeq_step_sub_le {I : PMF K → ℝ} {d : PMF K → K → ℝ} {p₀ : PMF K}
    (h₀ : ∀ k, p₀ k ≠ 0)
    (hI_gap : ∀ p : PMF K, (∀ k, p k ≠ 0) →
      (∑ k : K, (baaTiltStep d p k).toReal * d p k) - I (baaTiltStep d p) ≤
        discreteKLDiv (fun k ↦ (baaTiltStep d p k).toReal) (fun k ↦ (p k).toReal))
    {p_star : PMF K}
    (hI_le : ∀ p : PMF K, (∀ k, p k ≠ 0) → I p_star ≤ ∑ k : K, (p_star k).toReal * d p k)
    (t : ℕ) :
    I p_star - I (baaTiltSeq d p₀ (t + 1)) ≤
      discreteKLDiv (fun k ↦ (p_star k).toReal) (fun k ↦ (baaTiltSeq d p₀ t k).toReal) -
        discreteKLDiv (fun k ↦ (p_star k).toReal) (fun k ↦ (baaTiltSeq d p₀ (t + 1) k).toReal) := by
  have ht : ∀ k, baaTiltSeq d p₀ t k ≠ 0 := baaTiltSeq_ne_zero d h₀ t
  have hlog : Real.log (baaTiltNorm d (baaTiltSeq d p₀ t)) ≤ I (baaTiltSeq d p₀ (t + 1)) := by
    rw [baaTiltSeq_succ, log_baaTiltNorm_eq_sub_discreteKLDiv d ht]
    linarith [hI_gap _ ht]
  have hkl := discreteKLDiv_sub_discreteKLDiv_baaTiltStep d ht p_star
  rw [← baaTiltSeq_succ d p₀ t] at hkl
  linarith [hI_le _ ht]

/-- **Explicit $O(1/T)$ convergence rate** for the abstract exponential-tilt Blahut–Arimoto
iteration against any competing input distribution `p_star : PMF K`. -/
theorem baaTiltSeq_sub_le {I : PMF K → ℝ} {d : PMF K → K → ℝ} {p₀ : PMF K}
    (h₀ : ∀ k, p₀ k ≠ 0)
    (hI_eq : ∀ p : PMF K, (∀ k, p k ≠ 0) → I p = ∑ k : K, (p k).toReal * d p k)
    (hI_gap : ∀ p : PMF K, (∀ k, p k ≠ 0) →
      (∑ k : K, (baaTiltStep d p k).toReal * d p k) - I (baaTiltStep d p) ≤
        discreteKLDiv (fun k ↦ (baaTiltStep d p k).toReal) (fun k ↦ (p k).toReal))
    {p_star : PMF K}
    (hI_le : ∀ p : PMF K, (∀ k, p k ≠ 0) → I p_star ≤ ∑ k : K, (p_star k).toReal * d p k)
    {T : ℕ} (hT : 0 < T) :
    I p_star - I (baaTiltSeq d p₀ T) ≤
      discreteKLDiv (fun k ↦ (p_star k).toReal) (fun k ↦ (p₀ k).toReal) / T := by
  have hmono : Monotone fun t ↦ I (baaTiltSeq d p₀ t) := monotone_baaTiltSeq h₀ hI_eq hI_gap
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  let D : ℕ → ℝ := fun t ↦
    discreteKLDiv (fun k ↦ (p_star k).toReal) (fun k ↦ (baaTiltSeq d p₀ t k).toReal)
  have hsum_le :
      (T : ℝ) * (I p_star - I (baaTiltSeq d p₀ T)) ≤ D 0 - D T := by
    calc (T : ℝ) * (I p_star - I (baaTiltSeq d p₀ T))
        = ∑ _t ∈ Finset.range T, (I p_star - I (baaTiltSeq d p₀ T)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range T, (I p_star - I (baaTiltSeq d p₀ (t + 1))) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have hle : t + 1 ≤ T := Finset.mem_range.mp ht
          linarith [hmono hle]
      _ ≤ ∑ t ∈ Finset.range T, (D t - D (t + 1)) :=
          Finset.sum_le_sum fun t _ ↦ baaTiltSeq_step_sub_le h₀ hI_gap hI_le t
      _ = D 0 - D T := Finset.sum_range_sub' D T
  have hDT : 0 ≤ D T :=
    discreteKLDiv_pmf_nonneg p_star (baaTiltSeq d p₀ T) (baaTiltSeq_ne_zero d h₀ T)
  have hD0 : D 0 = discreteKLDiv (fun k ↦ (p_star k).toReal) (fun k ↦ (p₀ k).toReal) := by
    simp [D]
  rw [le_div_iff₀ hTpos]
  linarith

/-- **Global convergence** of the abstract exponential-tilt Blahut–Arimoto sequence to
`sSup (Set.range I)`. -/
theorem tendsto_baaTiltSeq {I : PMF K → ℝ} {d : PMF K → K → ℝ} {p₀ : PMF K}
    (h₀ : ∀ k, p₀ k ≠ 0)
    (hI_eq : ∀ p : PMF K, (∀ k, p k ≠ 0) → I p = ∑ k : K, (p k).toReal * d p k)
    (hI_gap : ∀ p : PMF K, (∀ k, p k ≠ 0) →
      (∑ k : K, (baaTiltStep d p k).toReal * d p k) - I (baaTiltStep d p) ≤
        discreteKLDiv (fun k ↦ (baaTiltStep d p k).toReal) (fun k ↦ (p k).toReal))
    (hI_le : ∀ p_star p : PMF K, (∀ k, p k ≠ 0) →
      I p_star ≤ ∑ k : K, (p_star k).toReal * d p k)
    (hbdd : BddAbove (Set.range I)) :
    Tendsto (fun t ↦ I (baaTiltSeq d p₀ t)) atTop (nhds (sSup (Set.range I))) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have : Nonempty (PMF K) := ⟨p₀⟩
    obtain ⟨_, ⟨p_star, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (Set.range_nonempty I) ha
    let ε : ℝ := I p_star - a
    have hε : 0 < ε := sub_pos.mpr hlt
    let D : ℝ := discreteKLDiv (fun k ↦ (p_star k).toReal) (fun k ↦ (p₀ k).toReal)
    obtain ⟨N, hN⟩ := exists_nat_gt (D / ε)
    refine Filter.eventually_atTop.mpr ⟨max 1 N, fun t ht ↦ ?_⟩
    have ht1 : 0 < t := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left 1 N) ht)
    have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
    have hD_div_lt : D / t < ε := by
      rw [div_lt_iff₀ htpos]
      have hNle : (N : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right 1 N) ht)
      have h1 : D / ε < (t : ℝ) := lt_of_lt_of_le hN hNle
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
    have hrate := baaTiltSeq_sub_le h₀ hI_eq hI_gap (hI_le p_star) ht1
    linarith
  · exact Filter.Eventually.of_forall fun t ↦
      lt_of_le_of_lt (le_csSup hbdd ⟨baaTiltSeq d p₀ t, rfl⟩) hb

end AbstractCore

/-! ### Single Markov kernel Blahut–Arimoto -/

section SingleKernelFiniteness

private lemma comp_toMeasure_pure {K Y : Type*} [MeasurableSpace K] [MeasurableSpace Y]
    (κ : Kernel K Y) (k : K) :
    κ ∘ₘ (PMF.pure k).toMeasure = κ k := by
  rw [PMF.toMeasure_pure]
  ext s hs
  rw [Measure.bind_apply hs κ.aemeasurable, lintegral_dirac' k (Kernel.measurable_coe κ hs)]

/-- **Automatic KL finiteness for finite-input Markov kernels**: for any Markov kernel
$\kappa : K \leadsto Y$, any input distribution $p \in \mathcal{P}(K)$, and any atom $k$ with
$p(k) \neq 0$, the data-processing inequality yields
$D(\kappa(k) \Vert \kappa \circ_m p) \le -\log p(k)$. -/
theorem klDiv_apply_comp_toMeasure_le {K Y : Type*} [Finite K] [MeasurableSpace K]
    [MeasurableSingletonClass K] [MeasurableSpace Y] (κ : Kernel K Y) [IsMarkovKernel κ]
    (p : PMF K) {k : K} (hk : p k ≠ 0) :
    klDiv (κ k) (κ ∘ₘ p.toMeasure) ≤ ENNReal.ofReal (-Real.log (p k).toReal) := by
  let _ : Fintype K := Fintype.ofFinite K
  have hsupp : ∀ a : K, PMF.pure k a ≠ 0 → p a ≠ 0 := by
    intro a ha
    have hak : a = k := by simpa [PMF.pure_apply] using ha
    exact hak ▸ hk
  have hpure :
      klDiv (PMF.pure k).toMeasure p.toMeasure = ENNReal.ofReal (-Real.log (p k).toReal) := by
    rw [klDiv_pmf_eq_ofReal_sum hsupp]
    congr 1
    rw [Finset.sum_eq_single k]
    · simp [PMF.pure_apply]
    · intro a _ hak
      simp [PMF.pure_apply, hak]
    · intro hkmem
      exact absurd (Finset.mem_univ k) hkmem
  calc klDiv (κ k) (κ ∘ₘ p.toMeasure)
      = klDiv (κ ∘ₘ (PMF.pure k).toMeasure) (κ ∘ₘ p.toMeasure) := by rw [comp_toMeasure_pure]
    _ ≤ klDiv (PMF.pure k).toMeasure p.toMeasure :=
        klDiv_comp_right_le (PMF.pure k).toMeasure p.toMeasure κ
    _ = ENNReal.ofReal (-Real.log (p k).toReal) := hpure

/-- For every atom $k$ in the support of $p$, $D(\kappa(k) \Vert \kappa \circ_m p)$ is finite. -/
theorem klDiv_apply_comp_toMeasure_ne_top {K Y : Type*} [Finite K] [MeasurableSpace K]
    [MeasurableSingletonClass K] [MeasurableSpace Y] (κ : Kernel K Y) [IsMarkovKernel κ]
    (p : PMF K) {k : K} (hk : p k ≠ 0) :
    klDiv (κ k) (κ ∘ₘ p.toMeasure) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (klDiv_apply_comp_toMeasure_le κ p hk)

/-- Real-valued upper bound $D(\kappa(k) \Vert \kappa \circ_m p) \le -\log p(k)$ for $p(k) \neq 0$.
-/
theorem toReal_klDiv_apply_comp_toMeasure_le {K Y : Type*} [Finite K] [MeasurableSpace K]
    [MeasurableSingletonClass K] [MeasurableSpace Y] (κ : Kernel K Y) [IsMarkovKernel κ]
    (p : PMF K) {k : K} (hk : p k ≠ 0) :
    (klDiv (κ k) (κ ∘ₘ p.toMeasure)).toReal ≤ -Real.log (p k).toReal := by
  have hnonneg : 0 ≤ -Real.log (p k).toReal :=
    neg_nonneg.mpr (Real.log_nonpos (toReal_pmf_pos hk).le (toReal_pmf_le_one p k))
  simpa [ENNReal.toReal_ofReal hnonneg] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (klDiv_apply_comp_toMeasure_le κ p hk)

/-- **Uniform mutual-information capacity ceiling**: for every Markov kernel $\kappa : K \leadsto Y$
and every input distribution $p \in \mathcal{P}(K)$, $I(p, \kappa) \le \log |K|$. -/
theorem channelMutualInfo_toMeasure_le_log_card {K Y : Type*} [Fintype K] [Nonempty K]
    [MeasurableSpace K] [DiscreteMeasurableSpace K] [MeasurableSpace Y] (κ : Kernel K Y)
    [IsMarkovKernel κ] (p : PMF K) :
    channelMutualInfo p.toMeasure κ ≤ ENNReal.ofReal (Real.log (Fintype.card K)) := by
  let u : PMF K := PMF.uniformFintype K
  refine channelMutualInfo_le_of_ae_klDiv_le (ν := κ ∘ₘ u.toMeasure)
    (Filter.Eventually.of_forall fun k ↦ ?_)
  have hlog : -Real.log (u k).toReal = Real.log (Fintype.card K) := by
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Real.log_inv, neg_neg]
  simpa [hlog] using klDiv_apply_comp_toMeasure_le κ u (uniformFintype_ne_zero k)

/-- Channel mutual information is finite for every finite-alphabet input `p : PMF K` and Markov
kernel `κ : Kernel K Y`. -/
theorem channelMutualInfo_toMeasure_ne_top {K Y : Type*} [Finite K] [MeasurableSpace K]
    [DiscreteMeasurableSpace K] [MeasurableSpace Y] (κ : Kernel K Y) [IsMarkovKernel κ]
    (p : PMF K) :
    channelMutualInfo p.toMeasure κ ≠ ∞ := by
  let _ : Fintype K := Fintype.ofFinite K
  have : Nonempty K := ⟨p.support_nonempty.some⟩
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (channelMutualInfo_toMeasure_le_log_card κ p)

/-- Real-valued mutual-information ceiling $I(p, \kappa) \le \log |K|$. -/
theorem toReal_channelMutualInfo_toMeasure_le_log_card {K Y : Type*} [Fintype K] [Nonempty K]
    [MeasurableSpace K] [DiscreteMeasurableSpace K] [MeasurableSpace Y] (κ : Kernel K Y)
    [IsMarkovKernel κ] (p : PMF K) :
    (channelMutualInfo p.toMeasure κ).toReal ≤ Real.log (Fintype.card K) := by
  have hnonneg : 0 ≤ Real.log (Fintype.card K) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  simpa [ENNReal.toReal_ofReal hnonneg] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (channelMutualInfo_toMeasure_le_log_card κ p)

/-- **Real-valued Kemperman–Golden identity** for finite-alphabet Markov kernels: for any input
`p' : PMF K` and full-support reference `p : PMF K`,
$I(p', \kappa) + D(\kappa \circ_m p' \Vert \kappa \circ_m p) = \sum_k p'(k)\, D(\kappa(k) \Vert
\kappa \circ_m p)$. -/
theorem toReal_channelMutualInfo_add_toReal_klDiv_comp {K Y : Type*} [Fintype K]
    [MeasurableSpace K] [DiscreteMeasurableSpace K] [MeasurableSpace Y] (κ : Kernel K Y)
    [IsMarkovKernel κ] (p' : PMF K) {p : PMF K} (hp : ∀ k, p k ≠ 0) :
    (channelMutualInfo p'.toMeasure κ).toReal +
        (klDiv (κ ∘ₘ p'.toMeasure) (κ ∘ₘ p.toMeasure)).toReal =
      ∑ k : K, (p' k).toReal * (klDiv (κ k) (κ ∘ₘ p.toMeasure)).toReal := by
  have hgolden := channelMutualInfo_add_klDiv_comp p'.toMeasure κ (κ ∘ₘ p.toMeasure)
  rw [lintegral_fintype] at hgolden
  have hkl_comp_ne_top : klDiv (κ ∘ₘ p'.toMeasure) (κ ∘ₘ p.toMeasure) ≠ ∞ := by
    have hpmf_ne_top : klDiv p'.toMeasure p.toMeasure ≠ ∞ := by
      rw [klDiv_pmf_eq_ofReal_sum (fun k _ ↦ hp k)]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hpmf_ne_top (klDiv_comp_right_le p'.toMeasure p.toMeasure κ)
  have htoReal := congrArg ENNReal.toReal hgolden
  rw [ENNReal.toReal_add (channelMutualInfo_toMeasure_ne_top κ p') hkl_comp_ne_top,
    ENNReal.toReal_sum (fun k _ ↦ ENNReal.mul_ne_top
      (klDiv_apply_comp_toMeasure_ne_top κ p (hp k))
      (measure_ne_top p'.toMeasure {k}))] at htoReal
  rw [htoReal]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.toReal_mul, p'.toMeasure_apply_singleton k (measurableSet_singleton k), mul_comm]

end SingleKernelFiniteness

section SingleKernelDefs

/-- Pointwise conditional KL score $d_\kappa(p, k) = D(\kappa(k) \Vert \kappa \circ_m p)$ for a
Markov kernel $\kappa : K \leadsto Y$. -/
noncomputable def kernelBaaDiv {K Y : Type*} [MeasurableSpace K] [MeasurableSpace Y]
    (κ : Kernel K Y) (p : PMF K) (k : K) : ℝ :=
  (klDiv (κ k) (κ ∘ₘ p.toMeasure)).toReal

/-- Definitional expansion of `kernelBaaDiv`. -/
theorem kernelBaaDiv_def {K Y : Type*} [MeasurableSpace K] [MeasurableSpace Y]
    (κ : Kernel K Y) (p : PMF K) (k : K) :
    kernelBaaDiv κ p k = (klDiv (κ k) (κ ∘ₘ p.toMeasure)).toReal := by
  rfl

variable {K Y : Type*} [Fintype K] [MeasurableSpace K] [MeasurableSpace Y]

/-- One step of the Blahut–Arimoto update for a general Markov kernel $\kappa : K \leadsto Y$. -/
noncomputable def kernelBaaStep (κ : Kernel K Y) (p : PMF K) : PMF K :=
  baaTiltStep (kernelBaaDiv κ) p

/-- Definitional expansion of `kernelBaaStep`. -/
theorem kernelBaaStep_def (κ : Kernel K Y) (p : PMF K) :
    kernelBaaStep κ p = baaTiltStep (kernelBaaDiv κ) p := by
  rfl

/-- Evaluation formula for `kernelBaaStep`. -/
@[simp, grind =]
theorem kernelBaaStep_apply (κ : Kernel K Y) (p : PMF K) (k : K) :
    kernelBaaStep κ p k = baaTiltStep (kernelBaaDiv κ) p k := by
  rfl

/-- The Blahut–Arimoto iterate sequence for a general Markov kernel $\kappa : K \leadsto Y$
initialized at `p₀ : PMF K`. -/
noncomputable def kernelBaaSeq (κ : Kernel K Y) (p₀ : PMF K) : ℕ → PMF K :=
  baaTiltSeq (kernelBaaDiv κ) p₀

/-- Definitional expansion of `kernelBaaSeq`. -/
theorem kernelBaaSeq_def (κ : Kernel K Y) (p₀ : PMF K) :
    kernelBaaSeq κ p₀ = baaTiltSeq (kernelBaaDiv κ) p₀ := by
  rfl

/-- At step `0`, `kernelBaaSeq κ p₀` equals `p₀`. -/
@[simp, grind =]
theorem kernelBaaSeq_zero (κ : Kernel K Y) (p₀ : PMF K) :
    kernelBaaSeq κ p₀ 0 = p₀ := by
  rfl

/-- Successor recurrence for `kernelBaaSeq κ p₀`. -/
@[simp, grind =]
theorem kernelBaaSeq_succ (κ : Kernel K Y) (p₀ : PMF K) (t : ℕ) :
    kernelBaaSeq κ p₀ (t + 1) = kernelBaaStep κ (kernelBaaSeq κ p₀ t) := by
  rfl

/-- Starting from a full-support distribution `p₀`, every iterate of `kernelBaaSeq κ p₀` has full
support. -/
theorem kernelBaaSeq_ne_zero (κ : Kernel K Y) {p₀ : PMF K} (h₀ : ∀ k, p₀ k ≠ 0) (t : ℕ) (k : K) :
    kernelBaaSeq κ p₀ t k ≠ 0 :=
  baaTiltSeq_ne_zero (kernelBaaDiv κ) h₀ t k

end SingleKernelDefs

section SingleKernelConvergence

variable {K Y : Type*} [Fintype K] [Nonempty K] [MeasurableSpace K] [DiscreteMeasurableSpace K]
  [MeasurableSpace Y]

omit [Nonempty K] in
private lemma kernelBaa_eq (κ : Kernel K Y) [IsMarkovKernel κ] (p : PMF K) (hp : ∀ k, p k ≠ 0) :
    (channelMutualInfo p.toMeasure κ).toReal = ∑ k : K, (p k).toReal * kernelBaaDiv κ p k := by
  have h := toReal_channelMutualInfo_add_toReal_klDiv_comp κ p hp
  rw [klDiv_self, ENNReal.toReal_zero, add_zero] at h
  simpa only [kernelBaaDiv_def] using h

omit [Nonempty K] in
private lemma kernelBaa_le (κ : Kernel K Y) [IsMarkovKernel κ] (p' : PMF K) (p : PMF K)
    (hp : ∀ k, p k ≠ 0) :
    (channelMutualInfo p'.toMeasure κ).toReal ≤ ∑ k : K, (p' k).toReal * kernelBaaDiv κ p k := by
  have h := toReal_channelMutualInfo_add_toReal_klDiv_comp κ p' hp
  have hnonneg : 0 ≤ (klDiv (κ ∘ₘ p'.toMeasure) (κ ∘ₘ p.toMeasure)).toReal := ENNReal.toReal_nonneg
  simp_rw [kernelBaaDiv_def]
  linarith

omit [Nonempty K] in
private lemma kernelBaa_gap (κ : Kernel K Y) [IsMarkovKernel κ] (p' : PMF K) (p : PMF K)
    (hp : ∀ k, p k ≠ 0) :
    (∑ k : K, (p' k).toReal * kernelBaaDiv κ p k) - (channelMutualInfo p'.toMeasure κ).toReal ≤
      discreteKLDiv (fun k ↦ (p' k).toReal) (fun k ↦ (p k).toReal) := by
  have h := toReal_channelMutualInfo_add_toReal_klDiv_comp κ p' hp
  have hpmf_ne_top : klDiv p'.toMeasure p.toMeasure ≠ ∞ := by
    rw [klDiv_pmf_eq_ofReal_sum (fun k _ ↦ hp k)]
    exact ENNReal.ofReal_ne_top
  have hdpi :
      (klDiv (κ ∘ₘ p'.toMeasure) (κ ∘ₘ p.toMeasure)).toReal ≤
        (klDiv p'.toMeasure p.toMeasure).toReal :=
    ENNReal.toReal_mono hpmf_ne_top (klDiv_comp_right_le p'.toMeasure p.toMeasure κ)
  rw [toReal_klDiv_pmf (fun k _ ↦ hp k), ← discreteKLDiv_eq_sum] at hdpi
  simp_rw [kernelBaaDiv_def]
  linarith

omit [Nonempty K] in
/-- **Monotone ascent for general Markov kernels**: for any Markov kernel $\kappa : K \leadsto Y$
and any full-support initialization `p₀ : PMF K`, mutual information is nondecreasing along
`kernelBaaSeq κ p₀`. -/
theorem monotone_channelMutualInfo_kernelBaaSeq (κ : Kernel K Y) [IsMarkovKernel κ] {p₀ : PMF K}
    (h₀ : ∀ k, p₀ k ≠ 0) :
    Monotone fun t ↦ (channelMutualInfo (kernelBaaSeq κ p₀ t).toMeasure κ).toReal :=
  monotone_baaTiltSeq h₀ (kernelBaa_eq κ) (fun p hp ↦ kernelBaa_gap κ _ p hp)

omit [Nonempty K] in
/-- **Explicit $O(1/T)$ convergence rate for general Markov kernels**: for every Markov kernel
$\kappa : K \leadsto Y$, full-support initialization `p₀ : PMF K`, competing input `p_star : PMF K`,
and iteration count `T ≥ 1`,
$I(p_\star, \kappa) - I(p^{(T)}, \kappa) \le D_{\mathrm{KL}}(p_\star \Vert p_0) / T$. -/
theorem channelMutualInfo_sub_kernelBaaSeq_le (κ : Kernel K Y) [IsMarkovKernel κ] {p₀ : PMF K}
    (h₀ : ∀ k, p₀ k ≠ 0) (p_star : PMF K) {T : ℕ} (hT : 0 < T) :
    (channelMutualInfo p_star.toMeasure κ).toReal -
        (channelMutualInfo (kernelBaaSeq κ p₀ T).toMeasure κ).toReal ≤
      discreteKLDiv (fun k ↦ (p_star k).toReal) (fun k ↦ (p₀ k).toReal) / T :=
  baaTiltSeq_sub_le h₀ (kernelBaa_eq κ) (fun p hp ↦ kernelBaa_gap κ _ p hp)
    (kernelBaa_le κ p_star) hT

/-- **Uniform-initialization $O(1/T)$ rate**: starting from `PMF.uniformFintype K`,
$I(p_\star, \kappa) - I(p^{(T)}, \kappa) \le (\log |K|) / T$ for all `p_star : PMF K` and
`T ≥ 1`. -/
theorem channelMutualInfo_sub_kernelBaaSeq_uniform_le (κ : Kernel K Y) [IsMarkovKernel κ]
    (p_star : PMF K) {T : ℕ} (hT : 0 < T) :
    (channelMutualInfo p_star.toMeasure κ).toReal -
        (channelMutualInfo (kernelBaaSeq κ (PMF.uniformFintype K) T).toMeasure κ).toReal ≤
      Real.log (Fintype.card K) / T := by
  calc (channelMutualInfo p_star.toMeasure κ).toReal -
          (channelMutualInfo (kernelBaaSeq κ (PMF.uniformFintype K) T).toMeasure κ).toReal
      ≤ discreteKLDiv (fun k ↦ (p_star k).toReal)
          (fun k ↦ (PMF.uniformFintype K k).toReal) / T :=
        channelMutualInfo_sub_kernelBaaSeq_le κ uniformFintype_ne_zero p_star hT
    _ ≤ Real.log (Fintype.card K) / T :=
        div_le_div_of_nonneg_right (discreteKLDiv_uniformFintype_le_log_card p_star)
          (Nat.cast_nonneg T)

/-- **Global convergence of Blahut–Arimoto for general Markov kernels**: for every Markov kernel
$\kappa : K \leadsto Y$ and full-support initialization `p₀ : PMF K`,
$\lim_{t \to \infty} I(p^{(t)}, \kappa) = \sup_{p \in \mathcal{P}(K)} I(p, \kappa)$. -/
theorem tendsto_channelMutualInfo_kernelBaaSeq (κ : Kernel K Y) [IsMarkovKernel κ] {p₀ : PMF K}
    (h₀ : ∀ k, p₀ k ≠ 0) :
    Tendsto (fun t ↦ (channelMutualInfo (kernelBaaSeq κ p₀ t).toMeasure κ).toReal) atTop
      (nhds (sSup (Set.range fun p : PMF K ↦ (channelMutualInfo p.toMeasure κ).toReal))) :=
  tendsto_baaTiltSeq h₀ (kernelBaa_eq κ) (fun p hp ↦ kernelBaa_gap κ _ p hp) (kernelBaa_le κ)
    ⟨Real.log (Fintype.card K), by
      rintro _ ⟨p, rfl⟩
      exact toReal_channelMutualInfo_toMeasure_le_log_card κ p⟩

end SingleKernelConvergence

/-! ### Averaged / fading Markov kernel family Blahut–Arimoto -/

section AveragedKernelDefs

/-- Averaged mutual information $\bar I(\mu_\Theta, \kappa; p) = \int_\Theta I(p, \kappa_\theta)\,
d\mu_\Theta(\theta)$ for a parameterized family of Markov kernels $\kappa : \Theta \to
\mathrm{Kernel}\, K\, Y$. -/
noncomputable def avgChannelMutualInfo {K Y Θ : Type*} [MeasurableSpace K] [MeasurableSpace Y]
    [MeasurableSpace Θ] (μ_Θ : Measure Θ) (κ : Θ → Kernel K Y) (p : PMF K) : ℝ :=
  ∫ θ, (channelMutualInfo p.toMeasure (κ θ)).toReal ∂μ_Θ

/-- Definitional expansion of `avgChannelMutualInfo`. -/
theorem avgChannelMutualInfo_def {K Y Θ : Type*} [MeasurableSpace K] [MeasurableSpace Y]
    [MeasurableSpace Θ] (μ_Θ : Measure Θ) (κ : Θ → Kernel K Y) (p : PMF K) :
    avgChannelMutualInfo μ_Θ κ p = ∫ θ, (channelMutualInfo p.toMeasure (κ θ)).toReal ∂μ_Θ := by
  rfl

/-- Averaged conditional KL score
$\bar d(\mu_\Theta, \kappa; p, k) = \int_\Theta D(\kappa_\theta(k) \Vert \kappa_\theta \circ_m p)\,
d\mu_\Theta(\theta)$. -/
noncomputable def avgBaaDiv {K Y Θ : Type*} [MeasurableSpace K] [MeasurableSpace Y]
    [MeasurableSpace Θ] (μ_Θ : Measure Θ) (κ : Θ → Kernel K Y) (p : PMF K) (k : K) : ℝ :=
  ∫ θ, (klDiv (κ θ k) (κ θ ∘ₘ p.toMeasure)).toReal ∂μ_Θ

/-- Definitional expansion of `avgBaaDiv`. -/
theorem avgBaaDiv_def {K Y Θ : Type*} [MeasurableSpace K] [MeasurableSpace Y]
    [MeasurableSpace Θ] (μ_Θ : Measure Θ) (κ : Θ → Kernel K Y) (p : PMF K) (k : K) :
    avgBaaDiv μ_Θ κ p k = ∫ θ, (klDiv (κ θ k) (κ θ ∘ₘ p.toMeasure)).toReal ∂μ_Θ := by
  rfl

variable {K Y Θ : Type*} [Fintype K] [MeasurableSpace K] [MeasurableSpace Y]
  [MeasurableSpace Θ]

/-- One step of the Blahut–Arimoto update for an averaged Markov kernel family. -/
noncomputable def avgBaaStep (μ_Θ : Measure Θ) (κ : Θ → Kernel K Y) (p : PMF K) : PMF K :=
  baaTiltStep (avgBaaDiv μ_Θ κ) p

/-- Definitional expansion of `avgBaaStep`. -/
theorem avgBaaStep_def (μ_Θ : Measure Θ) (κ : Θ → Kernel K Y) (p : PMF K) :
    avgBaaStep μ_Θ κ p = baaTiltStep (avgBaaDiv μ_Θ κ) p := by
  rfl

/-- Evaluation formula for `avgBaaStep`. -/
@[simp, grind =]
theorem avgBaaStep_apply (μ_Θ : Measure Θ) (κ : Θ → Kernel K Y) (p : PMF K) (k : K) :
    avgBaaStep μ_Θ κ p k = baaTiltStep (avgBaaDiv μ_Θ κ) p k := by
  rfl

/-- The Blahut–Arimoto iterate sequence for an averaged Markov kernel family initialized at
`p₀ : PMF K`. -/
noncomputable def avgBaaSeq (μ_Θ : Measure Θ) (κ : Θ → Kernel K Y) (p₀ : PMF K) : ℕ → PMF K :=
  baaTiltSeq (avgBaaDiv μ_Θ κ) p₀

/-- Definitional expansion of `avgBaaSeq`. -/
theorem avgBaaSeq_def (μ_Θ : Measure Θ) (κ : Θ → Kernel K Y) (p₀ : PMF K) :
    avgBaaSeq μ_Θ κ p₀ = baaTiltSeq (avgBaaDiv μ_Θ κ) p₀ := by
  rfl

/-- At step `0`, `avgBaaSeq μ_Θ κ p₀` equals `p₀`. -/
@[simp, grind =]
theorem avgBaaSeq_zero (μ_Θ : Measure Θ) (κ : Θ → Kernel K Y) (p₀ : PMF K) :
    avgBaaSeq μ_Θ κ p₀ 0 = p₀ := by
  rfl

/-- Successor recurrence for `avgBaaSeq μ_Θ κ p₀`. -/
@[simp, grind =]
theorem avgBaaSeq_succ (μ_Θ : Measure Θ) (κ : Θ → Kernel K Y) (p₀ : PMF K) (t : ℕ) :
    avgBaaSeq μ_Θ κ p₀ (t + 1) = avgBaaStep μ_Θ κ (avgBaaSeq μ_Θ κ p₀ t) := by
  rfl

/-- Starting from a full-support distribution `p₀`, every iterate of `avgBaaSeq μ_Θ κ p₀` has full
support. -/
theorem avgBaaSeq_ne_zero (μ_Θ : Measure Θ) (κ : Θ → Kernel K Y) {p₀ : PMF K}
    (h₀ : ∀ k, p₀ k ≠ 0) (t : ℕ) (k : K) :
    avgBaaSeq μ_Θ κ p₀ t k ≠ 0 :=
  baaTiltSeq_ne_zero (avgBaaDiv μ_Θ κ) h₀ t k

end AveragedKernelDefs

section AveragedKernelConvergence

private lemma integrable_klDiv_family {K Y Θ : Type*} [Finite K] [MeasurableSpace K]
    [MeasurableSingletonClass K] [MeasurableSpace Y] [MeasurableSpace Θ] (μ_Θ : Measure Θ)
    [IsProbabilityMeasure μ_Θ] (κ : Θ → Kernel K Y) [∀ θ, IsMarkovKernel (κ θ)] {p : PMF K}
    {k : K} (hk : p k ≠ 0)
    (hmeas : AEStronglyMeasurable
      (fun θ ↦ (klDiv (κ θ k) (κ θ ∘ₘ p.toMeasure)).toReal) μ_Θ) :
    Integrable (fun θ ↦ (klDiv (κ θ k) (κ θ ∘ₘ p.toMeasure)).toReal) μ_Θ := by
  refine Integrable.of_bound hmeas (-Real.log (p k).toReal) (Filter.Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact toReal_klDiv_apply_comp_toMeasure_le (κ θ) p hk

private lemma integrable_channelMutualInfo_family {K Y Θ : Type*} [Finite K] [MeasurableSpace K]
    [DiscreteMeasurableSpace K] [MeasurableSpace Y] [MeasurableSpace Θ] (μ_Θ : Measure Θ)
    [IsProbabilityMeasure μ_Θ] (κ : Θ → Kernel K Y) [∀ θ, IsMarkovKernel (κ θ)] (p : PMF K)
    (hmeas : AEStronglyMeasurable (fun θ ↦ (channelMutualInfo p.toMeasure (κ θ)).toReal) μ_Θ) :
    Integrable (fun θ ↦ (channelMutualInfo p.toMeasure (κ θ)).toReal) μ_Θ := by
  let _ : Fintype K := Fintype.ofFinite K
  have : Nonempty K := ⟨p.support_nonempty.some⟩
  refine Integrable.of_bound hmeas (Real.log (Fintype.card K))
    (Filter.Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact toReal_channelMutualInfo_toMeasure_le_log_card (κ θ) p

variable {K Y Θ : Type*} [Fintype K] [Nonempty K] [MeasurableSpace K] [DiscreteMeasurableSpace K]
  [MeasurableSpace Y] [MeasurableSpace Θ]

/-- Unconditional upper bound $\bar I(\mu_\Theta, \kappa; p) \le \log |K|$ for any probability
measure $\mu_\Theta$ and family of Markov kernels. -/
theorem avgChannelMutualInfo_le_log_card (μ_Θ : Measure Θ) [IsProbabilityMeasure μ_Θ]
    (κ : Θ → Kernel K Y) [∀ θ, IsMarkovKernel (κ θ)] (p : PMF K) :
    avgChannelMutualInfo μ_Θ κ p ≤ Real.log (Fintype.card K) := by
  rw [avgChannelMutualInfo_def]
  by_cases hint : Integrable (fun θ ↦ (channelMutualInfo p.toMeasure (κ θ)).toReal) μ_Θ
  · calc ∫ θ, (channelMutualInfo p.toMeasure (κ θ)).toReal ∂μ_Θ
        ≤ ∫ _θ, Real.log (Fintype.card K) ∂μ_Θ :=
          integral_mono hint (integrable_const _) fun θ ↦
            toReal_channelMutualInfo_toMeasure_le_log_card (κ θ) p
      _ = Real.log (Fintype.card K) := by
          rw [integral_const, probReal_univ, one_smul]
  · rw [integral_undef hint]
    exact Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)

omit [Nonempty K] [DiscreteMeasurableSpace K] in
private lemma integrable_weighted_klDiv_family (μ_Θ : Measure Θ) [IsProbabilityMeasure μ_Θ]
    (κ : Θ → Kernel K Y) [∀ θ, IsMarkovKernel (κ θ)] [MeasurableSingletonClass K]
    (hmeas_div : ∀ (p : PMF K) (k : K), (∀ j, p j ≠ 0) →
      AEStronglyMeasurable (fun θ ↦ (klDiv (κ θ k) (κ θ ∘ₘ p.toMeasure)).toReal) μ_Θ)
    (p' : PMF K) {p : PMF K} (hp : ∀ k, p k ≠ 0) :
    Integrable
      (fun θ ↦ ∑ k : K, (p' k).toReal * (klDiv (κ θ k) (κ θ ∘ₘ p.toMeasure)).toReal) μ_Θ :=
  integrable_finsetSum Finset.univ fun k _ ↦
    (integrable_klDiv_family μ_Θ κ (hp k) (hmeas_div p k hp)).const_mul _

omit [Nonempty K] [DiscreteMeasurableSpace K] in
private lemma sum_mul_avgBaaDiv_eq_integral (μ_Θ : Measure Θ) [IsProbabilityMeasure μ_Θ]
    (κ : Θ → Kernel K Y) [∀ θ, IsMarkovKernel (κ θ)] [MeasurableSingletonClass K]
    (hmeas_div : ∀ (p : PMF K) (k : K), (∀ j, p j ≠ 0) →
      AEStronglyMeasurable (fun θ ↦ (klDiv (κ θ k) (κ θ ∘ₘ p.toMeasure)).toReal) μ_Θ)
    (p' : PMF K) {p : PMF K} (hp : ∀ k, p k ≠ 0) :
    ∑ k : K, (p' k).toReal * avgBaaDiv μ_Θ κ p k =
      ∫ θ, (∑ k : K, (p' k).toReal * (klDiv (κ θ k) (κ θ ∘ₘ p.toMeasure)).toReal) ∂μ_Θ := by
  rw [integral_finsetSum Finset.univ fun k _ ↦
    (integrable_klDiv_family μ_Θ κ (hp k) (hmeas_div p k hp)).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, avgBaaDiv_def]

omit [Nonempty K] in
private lemma avgBaa_eq (μ_Θ : Measure Θ) [IsProbabilityMeasure μ_Θ]
    (κ : Θ → Kernel K Y) [∀ θ, IsMarkovKernel (κ θ)]
    (hmeas_div : ∀ (p : PMF K) (k : K), (∀ j, p j ≠ 0) →
      AEStronglyMeasurable (fun θ ↦ (klDiv (κ θ k) (κ θ ∘ₘ p.toMeasure)).toReal) μ_Θ)
    (p : PMF K) (hp : ∀ k, p k ≠ 0) :
    avgChannelMutualInfo μ_Θ κ p = ∑ k : K, (p k).toReal * avgBaaDiv μ_Θ κ p k := by
  rw [avgChannelMutualInfo_def, sum_mul_avgBaaDiv_eq_integral μ_Θ κ hmeas_div p hp]
  congr 1
  ext θ
  simpa only [kernelBaaDiv_def] using kernelBaa_eq (κ θ) p hp

omit [Nonempty K] in
private lemma avgBaa_le (μ_Θ : Measure Θ) [IsProbabilityMeasure μ_Θ]
    (κ : Θ → Kernel K Y) [∀ θ, IsMarkovKernel (κ θ)]
    (hmeas_div : ∀ (p : PMF K) (k : K), (∀ j, p j ≠ 0) →
      AEStronglyMeasurable (fun θ ↦ (klDiv (κ θ k) (κ θ ∘ₘ p.toMeasure)).toReal) μ_Θ)
    (p' : PMF K)
    (hmeas_p' : AEStronglyMeasurable (fun θ ↦ (channelMutualInfo p'.toMeasure (κ θ)).toReal) μ_Θ)
    (p : PMF K) (hp : ∀ k, p k ≠ 0) :
    avgChannelMutualInfo μ_Θ κ p' ≤ ∑ k : K, (p' k).toReal * avgBaaDiv μ_Θ κ p k := by
  have hint_p' := integrable_channelMutualInfo_family μ_Θ κ p' hmeas_p'
  have hint_sum := integrable_weighted_klDiv_family μ_Θ κ hmeas_div p' hp
  rw [avgChannelMutualInfo_def, sum_mul_avgBaaDiv_eq_integral μ_Θ κ hmeas_div p' hp]
  exact integral_mono hint_p' hint_sum fun θ ↦ by
    simpa only [kernelBaaDiv_def] using kernelBaa_le (κ θ) p' p hp

omit [Nonempty K] in
private lemma avgBaa_gap (μ_Θ : Measure Θ) [IsProbabilityMeasure μ_Θ]
    (κ : Θ → Kernel K Y) [∀ θ, IsMarkovKernel (κ θ)]
    (hmeas_div : ∀ (p : PMF K) (k : K), (∀ j, p j ≠ 0) →
      AEStronglyMeasurable (fun θ ↦ (klDiv (κ θ k) (κ θ ∘ₘ p.toMeasure)).toReal) μ_Θ)
    (p : PMF K) (hp : ∀ k, p k ≠ 0) :
    (∑ k : K, (avgBaaStep μ_Θ κ p k).toReal * avgBaaDiv μ_Θ κ p k) -
        avgChannelMutualInfo μ_Θ κ (avgBaaStep μ_Θ κ p) ≤
      discreteKLDiv (fun k ↦ (avgBaaStep μ_Θ κ p k).toReal) (fun k ↦ (p k).toReal) := by
  let p' : PMF K := avgBaaStep μ_Θ κ p
  have hp' : ∀ k, p' k ≠ 0 := fun k ↦ baaTiltStep_ne_zero (avgBaaDiv μ_Θ κ) (hp k)
  have hint_sum := integrable_weighted_klDiv_family μ_Θ κ hmeas_div p' hp
  have hint_p' : Integrable (fun θ ↦ (channelMutualInfo p'.toMeasure (κ θ)).toReal) μ_Θ := by
    have hpt : (fun θ ↦ (channelMutualInfo p'.toMeasure (κ θ)).toReal) =
        fun θ ↦ ∑ k : K, (p' k).toReal * (klDiv (κ θ k) (κ θ ∘ₘ p'.toMeasure)).toReal := by
      ext θ
      simpa only [kernelBaaDiv_def] using kernelBaa_eq (κ θ) p' hp'
    rw [hpt]
    exact integrable_weighted_klDiv_family μ_Θ κ hmeas_div p' hp'
  change (∑ k : K, (p' k).toReal * avgBaaDiv μ_Θ κ p k) - avgChannelMutualInfo μ_Θ κ p' ≤
    discreteKLDiv (fun k ↦ (p' k).toReal) (fun k ↦ (p k).toReal)
  rw [sum_mul_avgBaaDiv_eq_integral μ_Θ κ hmeas_div p' hp, avgChannelMutualInfo_def,
    ← integral_sub hint_sum hint_p']
  calc ∫ θ, ((∑ k : K, (p' k).toReal * (klDiv (κ θ k) (κ θ ∘ₘ p.toMeasure)).toReal) -
          (channelMutualInfo p'.toMeasure (κ θ)).toReal) ∂μ_Θ
      ≤ ∫ _θ, discreteKLDiv (fun k ↦ (p' k).toReal) (fun k ↦ (p k).toReal) ∂μ_Θ :=
        integral_mono (hint_sum.sub hint_p') (integrable_const _) fun θ ↦ by
          simpa only [kernelBaaDiv_def] using kernelBaa_gap (κ θ) p' p hp
    _ = discreteKLDiv (fun k ↦ (p' k).toReal) (fun k ↦ (p k).toReal) := by
        rw [integral_const, probReal_univ, one_smul]

omit [Nonempty K] in
/-- **Monotone ascent for averaged / fading Markov kernel families**: under measurability of the
pointwise KL scores on full-support inputs, averaged mutual information is nondecreasing along
`avgBaaSeq μ_Θ κ p₀`. -/
theorem monotone_avgChannelMutualInfo_avgBaaSeq (μ_Θ : Measure Θ) [IsProbabilityMeasure μ_Θ]
    (κ : Θ → Kernel K Y) [∀ θ, IsMarkovKernel (κ θ)] {p₀ : PMF K} (h₀ : ∀ k, p₀ k ≠ 0)
    (hmeas_div : ∀ (p : PMF K) (k : K), (∀ j, p j ≠ 0) →
      AEStronglyMeasurable (fun θ ↦ (klDiv (κ θ k) (κ θ ∘ₘ p.toMeasure)).toReal) μ_Θ) :
    Monotone fun t ↦ avgChannelMutualInfo μ_Θ κ (avgBaaSeq μ_Θ κ p₀ t) :=
  monotone_baaTiltSeq h₀ (avgBaa_eq μ_Θ κ hmeas_div) (avgBaa_gap μ_Θ κ hmeas_div)

omit [Nonempty K] in
/-- **Explicit $O(1/T)$ convergence rate for averaged / fading Markov kernel families**: for any
competing input `p_star : PMF K` with measurable mutual-information integrand and every `T ≥ 1`,
$\bar I(p_\star) - \bar I(p^{(T)}) \le D_{\mathrm{KL}}(p_\star \Vert p_0) / T$. -/
theorem avgChannelMutualInfo_sub_avgBaaSeq_le (μ_Θ : Measure Θ) [IsProbabilityMeasure μ_Θ]
    (κ : Θ → Kernel K Y) [∀ θ, IsMarkovKernel (κ θ)] {p₀ : PMF K} (h₀ : ∀ k, p₀ k ≠ 0)
    (hmeas_div : ∀ (p : PMF K) (k : K), (∀ j, p j ≠ 0) →
      AEStronglyMeasurable (fun θ ↦ (klDiv (κ θ k) (κ θ ∘ₘ p.toMeasure)).toReal) μ_Θ)
    (p_star : PMF K)
    (hmeas_star : AEStronglyMeasurable
      (fun θ ↦ (channelMutualInfo p_star.toMeasure (κ θ)).toReal) μ_Θ)
    {T : ℕ} (hT : 0 < T) :
    avgChannelMutualInfo μ_Θ κ p_star -
        avgChannelMutualInfo μ_Θ κ (avgBaaSeq μ_Θ κ p₀ T) ≤
      discreteKLDiv (fun k ↦ (p_star k).toReal) (fun k ↦ (p₀ k).toReal) / T :=
  baaTiltSeq_sub_le h₀ (avgBaa_eq μ_Θ κ hmeas_div) (avgBaa_gap μ_Θ κ hmeas_div)
    (avgBaa_le μ_Θ κ hmeas_div p_star hmeas_star) hT

/-- **Uniform-initialization $O(1/T)$ rate for averaged kernel families**: starting from
`PMF.uniformFintype K`, $\bar I(p_\star) - \bar I(p^{(T)}) \le (\log |K|) / T$. -/
theorem avgChannelMutualInfo_sub_avgBaaSeq_uniform_le (μ_Θ : Measure Θ) [IsProbabilityMeasure μ_Θ]
    (κ : Θ → Kernel K Y) [∀ θ, IsMarkovKernel (κ θ)]
    (hmeas_div : ∀ (p : PMF K) (k : K), (∀ j, p j ≠ 0) →
      AEStronglyMeasurable (fun θ ↦ (klDiv (κ θ k) (κ θ ∘ₘ p.toMeasure)).toReal) μ_Θ)
    (p_star : PMF K)
    (hmeas_star : AEStronglyMeasurable
      (fun θ ↦ (channelMutualInfo p_star.toMeasure (κ θ)).toReal) μ_Θ)
    {T : ℕ} (hT : 0 < T) :
    avgChannelMutualInfo μ_Θ κ p_star -
        avgChannelMutualInfo μ_Θ κ (avgBaaSeq μ_Θ κ (PMF.uniformFintype K) T) ≤
      Real.log (Fintype.card K) / T := by
  calc avgChannelMutualInfo μ_Θ κ p_star -
          avgChannelMutualInfo μ_Θ κ (avgBaaSeq μ_Θ κ (PMF.uniformFintype K) T)
      ≤ discreteKLDiv (fun k ↦ (p_star k).toReal)
          (fun k ↦ (PMF.uniformFintype K k).toReal) / T :=
        avgChannelMutualInfo_sub_avgBaaSeq_le μ_Θ κ uniformFintype_ne_zero hmeas_div p_star
          hmeas_star hT
    _ ≤ Real.log (Fintype.card K) / T :=
        div_le_div_of_nonneg_right (discreteKLDiv_uniformFintype_le_log_card p_star)
          (Nat.cast_nonneg T)

/-- **Global convergence of Blahut–Arimoto for averaged / fading Markov kernel families**:
$\lim_{t \to \infty} \bar I(\mu_\Theta, \kappa; p^{(t)}) = \sup_{p \in \mathcal{P}(K)}
\bar I(\mu_\Theta, \kappa; p)$. -/
theorem tendsto_avgChannelMutualInfo_avgBaaSeq (μ_Θ : Measure Θ) [IsProbabilityMeasure μ_Θ]
    (κ : Θ → Kernel K Y) [∀ θ, IsMarkovKernel (κ θ)] {p₀ : PMF K} (h₀ : ∀ k, p₀ k ≠ 0)
    (hmeas_div : ∀ (p : PMF K) (k : K), (∀ j, p j ≠ 0) →
      AEStronglyMeasurable (fun θ ↦ (klDiv (κ θ k) (κ θ ∘ₘ p.toMeasure)).toReal) μ_Θ)
    (hmeas_mi : ∀ p : PMF K,
      AEStronglyMeasurable (fun θ ↦ (channelMutualInfo p.toMeasure (κ θ)).toReal) μ_Θ) :
    Tendsto (fun t ↦ avgChannelMutualInfo μ_Θ κ (avgBaaSeq μ_Θ κ p₀ t)) atTop
      (nhds (sSup (Set.range (avgChannelMutualInfo μ_Θ κ)))) :=
  tendsto_baaTiltSeq h₀ (avgBaa_eq μ_Θ κ hmeas_div) (avgBaa_gap μ_Θ κ hmeas_div)
    (fun p_star p hp ↦ avgBaa_le μ_Θ κ hmeas_div p_star (hmeas_mi p_star) p hp)
    ⟨Real.log (Fintype.card K), by
      rintro _ ⟨p, rfl⟩
      exact avgChannelMutualInfo_le_log_card μ_Θ κ p⟩

end AveragedKernelConvergence

/-! ### Concrete base-case and sharpness witnesses -/

section Witnesses

private lemma kernelBaaDiv_id_eq {K : Type*} [Finite K] [MeasurableSpace K]
    [MeasurableSingletonClass K] {p : PMF K} (hp : ∀ k, p k ≠ 0) (k : K) :
    kernelBaaDiv (Kernel.id : Kernel K K) p k = -Real.log (p k).toReal := by
  let _ : Fintype K := Fintype.ofFinite K
  rw [kernelBaaDiv_def, Measure.id_comp, Kernel.id_apply, ← PMF.toMeasure_pure]
  have hsupp : ∀ a : K, PMF.pure k a ≠ 0 → p a ≠ 0 := by
    intro a ha
    have hak : a = k := by simpa [PMF.pure_apply] using ha
    exact hak ▸ hp k
  rw [toReal_klDiv_pmf hsupp, Finset.sum_eq_single k]
  · simp [PMF.pure_apply]
  · intro a _ hak
    simp [PMF.pure_apply, hak]
  · intro hkmem
    exact absurd (Finset.mem_univ k) hkmem

private lemma toReal_channelMutualInfo_id_eq_entropy {K : Type*} [Fintype K]
    [MeasurableSpace K] [DiscreteMeasurableSpace K] {p : PMF K} (hp : ∀ k, p k ≠ 0) :
    (channelMutualInfo p.toMeasure (Kernel.id : Kernel K K)).toReal = pmfShannonEntropyReal p := by
  rw [kernelBaa_eq (Kernel.id : Kernel K K) p hp, pmfShannonEntropyReal_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [kernelBaaDiv_id_eq hp k, Real.negMulLog]
  ring

/-- For the noiseless identity kernel `Kernel.id : Kernel K K`, a single Blahut–Arimoto step from
any full-support distribution immediately jumps to the uniform distribution `PMF.uniformFintype K`.
-/
theorem kernelBaaStep_id_eq_uniformFintype {K : Type*} [Fintype K] [Nonempty K]
    [MeasurableSpace K] [DiscreteMeasurableSpace K] {p : PMF K} (hp : ∀ k, p k ≠ 0) :
    kernelBaaStep (Kernel.id : Kernel K K) p = PMF.uniformFintype K := by
  have hwt : ∀ k : K, (p k).toReal * Real.exp (kernelBaaDiv (Kernel.id : Kernel K K) p k) = 1 := by
    intro k
    have hpos : 0 < (p k).toReal := toReal_pmf_pos (hp k)
    rw [kernelBaaDiv_id_eq hp k, Real.exp_neg, Real.exp_log hpos, mul_inv_cancel₀ hpos.ne']
  have hnorm : baaTiltNorm (kernelBaaDiv (Kernel.id : Kernel K K)) p = (Fintype.card K : ℝ) := by
    rw [baaTiltNorm_def]
    simp [hwt]
  ext k
  rw [kernelBaaStep_apply, baaTiltStep_apply, hwt k, hnorm, PMF.uniformFintype_apply, one_div,
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]

/-- **Fixed-point capacity witness**: on the noiseless Boolean channel
`Kernel.id : Kernel Bool Bool`, starting from `PMF.uniformFintype Bool` fixes every iterate at
`PMF.uniformFintype Bool` and attains capacity $\log 2$ at every step. -/
theorem kernelBaaSeq_uniform_id_bool (t : ℕ) :
    kernelBaaSeq (Kernel.id : Kernel Bool Bool) (PMF.uniformFintype Bool) t =
        PMF.uniformFintype Bool ∧
      (channelMutualInfo
          (kernelBaaSeq (Kernel.id : Kernel Bool Bool) (PMF.uniformFintype Bool) t).toMeasure
          (Kernel.id : Kernel Bool Bool)).toReal = Real.log 2 := by
  have hu : ∀ b : Bool, PMF.uniformFintype Bool b ≠ 0 := uniformFintype_ne_zero
  have hseq :
      kernelBaaSeq (Kernel.id : Kernel Bool Bool) (PMF.uniformFintype Bool) t =
        PMF.uniformFintype Bool := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [kernelBaaSeq_succ, ih]
      exact kernelBaaStep_id_eq_uniformFintype hu
  refine ⟨hseq, ?_⟩
  rw [hseq, toReal_channelMutualInfo_id_eq_entropy hu]
  have hent := (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl
  simpa using hent

/-- **Strict-improvement witness**: on the noiseless Boolean channel
`Kernel.id : Kernel Bool Bool`, there exists a full-support non-uniform initialization
`p₀ : PMF Bool` whose first Blahut–Arimoto step strictly increases mutual information and achieves
capacity $\log 2$. -/
theorem exists_kernelBaaSeq_strict_improvement_id_bool :
    ∃ p₀ : PMF Bool,
      (∀ b : Bool, p₀ b ≠ 0) ∧
        (channelMutualInfo p₀.toMeasure (Kernel.id : Kernel Bool Bool)).toReal <
          (channelMutualInfo
            (kernelBaaSeq (Kernel.id : Kernel Bool Bool) p₀ 1).toMeasure
            (Kernel.id : Kernel Bool Bool)).toReal ∧
        (channelMutualInfo
          (kernelBaaSeq (Kernel.id : Kernel Bool Bool) p₀ 1).toMeasure
          (Kernel.id : Kernel Bool Bool)).toReal = Real.log 2 := by
  let p₀ : PMF Bool :=
    PMF.ofFintype (fun b : Bool ↦ if b then (4⁻¹ : ℝ≥0∞) else (3 : ℝ≥0∞) / 4) (by
      rw [Fintype.sum_bool]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← one_div, ← ENNReal.add_div]
      norm_num
      exact ENNReal.div_self (by norm_num) (by norm_num))
  have hp₀ : ∀ b : Bool, p₀ b ≠ 0 := by
    intro b
    cases b <;> simp [p₀]
  have hstep : kernelBaaSeq (Kernel.id : Kernel Bool Bool) p₀ 1 = PMF.uniformFintype Bool := by
    rw [kernelBaaSeq_succ, kernelBaaSeq_zero]
    exact kernelBaaStep_id_eq_uniformFintype hp₀
  have hcap :
      (channelMutualInfo
          (kernelBaaSeq (Kernel.id : Kernel Bool Bool) p₀ 1).toMeasure
          (Kernel.id : Kernel Bool Bool)).toReal = Real.log 2 := by
    rw [hstep]
    simpa using (kernelBaaSeq_uniform_id_bool 0).2
  have hne : p₀ ≠ PMF.uniformFintype Bool := by
    intro heq
    have htrue := congrArg (fun p : PMF Bool ↦ p true) heq
    simp only [p₀, PMF.ofFintype_apply, ite_true, PMF.uniformFintype_apply, Fintype.card_bool,
      Nat.cast_ofNat] at htrue
    have hreal := congrArg ENNReal.toReal htrue
    norm_num at hreal
  have hlt :
      (channelMutualInfo p₀.toMeasure (Kernel.id : Kernel Bool Bool)).toReal < Real.log 2 := by
    rw [toReal_channelMutualInfo_id_eq_entropy hp₀]
    have hle : pmfShannonEntropyReal p₀ ≤ Real.log 2 := by
      simpa using pmfShannonEntropyReal_le_log_card p₀
    refine lt_of_le_of_ne hle ?_
    intro heq
    exact hne ((pmfShannonEntropyReal_eq_log_card_iff p₀).mp (by simpa using heq))
  exact ⟨p₀, hp₀, by rw [hcap]; exact hlt, hcap⟩

end Witnesses

end PaperLib.InformationTheory.ChannelCapacity
