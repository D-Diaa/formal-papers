/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.KullbackLeibler.BinaryProductSDPI.SDPI

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Multi-Client Product Channels, Averaged-KL Assouad Bound, and Minimax Contraction

This module defines the `n`-client product channel `InformationTheory.signBiasProductChannel`
induced by local Markov kernels on `Fin d → ℝ`, establishes coordinate-flip KL tensorization
and communication-constrained / locally differentially private sum-KL bounds, proves the
averaged-KL hypercube-sum and minimax Assouad lower bounds
(`ProbabilityTheory.assouad_sum_estimatorRisk_lower_bound_of_sum_klDiv_le` and
`ProbabilityTheory.assouad_minimaxRisk_lower_bound_of_sum_klDiv_le`), derives Hamming and
squared-mean minimax risk corollaries, and provides explicit non-vacuity and sharpness witnesses.
All definitions and theorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `InformationTheory.signBiasProductChannel`: multi-client `n`-fold product channel induced by
  local Markov kernels `κ i` on `Fin d → ℝ`, with `signBiasProductChannel_def` and
  `signBiasProductChannel_apply`.
* `InformationTheory.hammingLoss`: Hamming loss on Boolean hypercube vectors `Fin d → Bool`, with
  `hammingLoss_def`.
* `InformationTheory.sqMeanLoss`: squared Euclidean mean-estimation loss against the biased
  hypercube mean `δ * boolSign (u j)`, with `sqMeanLoss_def`.

## Main results

* `InformationTheory.isMarkovKernel_signBiasProductChannel`,
  `InformationTheory.klDiv_signBiasProductChannel_flip`: Markov property and exact
  coordinate-flip relative-entropy tensorization for `signBiasProductChannel`.
* `InformationTheory.sum_klDiv_signBiasProductChannel_flip_le`,
  `InformationTheory.sum_klDiv_signBiasProductChannel_flip_le_sum_log_card`,
  `InformationTheory.sum_klDiv_signBiasProductChannel_flip_le_mul_log_two`,
  `InformationTheory.sum_klDiv_signBiasProductChannel_flip_le_of_ratio_le`: multi-client strong
  data-processing inequalities in mutual-information, finite-alphabet, `b`-bit communication, and
  `ε`-local differential privacy forms.
* `ProbabilityTheory.assouad_sum_estimatorRisk_lower_bound_of_sum_klDiv_le`,
  `ProbabilityTheory.assouad_minimaxRisk_lower_bound_of_sum_klDiv_le`: averaged-KL Assouad
  hypercube-sum and minimax risk lower bounds over arbitrary measurable spaces.
* `InformationTheory.minimaxRisk_hammingLoss_signBiasProductChannel_ge_of_sum_klDiv_le`,
  `InformationTheory.minimaxRisk_hammingLoss_signBiasProductChannel_ge_of_card_le`,
  `InformationTheory.minimaxRisk_hammingLoss_signBiasProductChannel_ge_of_ratio_le`,
  `InformationTheory.sum_estimatorRisk_sqMeanLoss_signBiasProductChannel_ge_of_card_le`,
  `InformationTheory.minimaxRisk_sqMeanLoss_signBiasProductChannel_ge_of_card_le`,
  `InformationTheory.minimaxRisk_sqMeanLoss_signBiasProductChannel_ge_of_ratio_le`: distributed
  minimax lower bounds for Hamming and squared-error mean estimation under communication and
  local-privacy constraints.
* `InformationTheory.strict_contraction_oneBit_channel_witness`,
  `InformationTheory.minimaxRisk_hammingLoss_oneBit_pos_witness`,
  `InformationTheory.minimaxRisk_sqMeanLoss_oneBit_pos_witness`,
  `InformationTheory.sum_klDiv_signBiasProductChannel_flip_zero`: strict 1-bit contraction,
  strictly positive minimax risk, and zero-bias sharpness witnesses.

## References

* P. Assouad, *Densité et dimension*, Annales de l'Institut Fourier **33** (1983), no. 3,
  233–282, `doi:10.5802/aif.938`.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, `doi:10.1093/acprof:oso/9780199535255.001.0001`.
* J. C. Duchi, M. I. Jordan, and M. J. Wainwright, *Local Privacy and Statistical Minimax Rates*,
  FOCS 2013, `doi:10.1109/focs.2013.53`.
* J. C. Duchi, M. I. Jordan, and M. J. Wainwright, *Minimax Optimal Procedures for Locally
  Private Estimation*, Journal of the American Statistical Association **113** (2018), no. 521,
  182–201, `doi:10.1080/01621459.2017.1389735` (online 2017).
* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2008,
  `doi:10.1007/b13794`.

## Tags

Assouad lemma, minimax risk, strong data-processing inequality, local differential privacy,
communication complexity, product channels
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Multi-client product-channel tensorization -/

section ProductChannel

/-- Multi-client `n`-fold product channel induced by `n` local Markov kernels `κ i`. -/
@[expose]
noncomputable def signBiasProductChannel {n d : ℕ} {Ω : Fin n → Type*}
    [∀ i, MeasurableSpace (Ω i)] (κ : ∀ i : Fin n, Kernel (Fin d → ℝ) (Ω i)) (δ : ℝ) :
    Kernel (Fin d → Bool) (∀ i : Fin n, Ω i) :=
  Kernel.ofFunOfCountable fun u ↦ Measure.pi fun i ↦ κ i ∘ₘ signBiasPi d δ u

/-- Definitional unfolding of `InformationTheory.signBiasProductChannel`. -/
lemma signBiasProductChannel_def {n d : ℕ} {Ω : Fin n → Type*}
    [∀ i, MeasurableSpace (Ω i)] (κ : ∀ i : Fin n, Kernel (Fin d → ℝ) (Ω i)) (δ : ℝ) :
    signBiasProductChannel κ δ =
      Kernel.ofFunOfCountable fun u ↦ Measure.pi fun i ↦ κ i ∘ₘ signBiasPi d δ u := rfl

/-- Evaluating `signBiasProductChannel κ δ u` yields the product of client marginals. -/
@[simp, grind =] theorem signBiasProductChannel_apply {n d : ℕ} {Ω : Fin n → Type*}
    [∀ i, MeasurableSpace (Ω i)] (κ : ∀ i : Fin n, Kernel (Fin d → ℝ) (Ω i)) (δ : ℝ)
    (u : Fin d → Bool) :
    signBiasProductChannel κ δ u = Measure.pi fun i ↦ κ i ∘ₘ signBiasPi d δ u := rfl

/-- When `|δ| ≤ 1` and each `κ i` is Markov, `signBiasProductChannel κ δ` is Markov. -/
theorem isMarkovKernel_signBiasProductChannel {n d : ℕ} {Ω : Fin n → Type*}
    [∀ i, MeasurableSpace (Ω i)] (κ : ∀ i : Fin n, Kernel (Fin d → ℝ) (Ω i))
    [∀ i, IsMarkovKernel (κ i)] {δ : ℝ} (hδ : |δ| ≤ 1) :
    IsMarkovKernel (signBiasProductChannel κ δ) := ⟨fun u ↦ by
  rw [signBiasProductChannel_apply]
  have hprob_ν := isProbabilityMeasure_signBiasPi d hδ u
  infer_instance⟩

/-- Exact product-channel coordinate-flip KL tensorization. -/
theorem klDiv_signBiasProductChannel_flip {n d : ℕ} {Ω : Fin n → Type*}
    [∀ i, MeasurableSpace (Ω i)] (κ : ∀ i : Fin n, Kernel (Fin d → ℝ) (Ω i))
    [∀ i, IsMarkovKernel (κ i)] {δ : ℝ} (hδ : |δ| ≤ 1) (u : Fin d → Bool) (j : Fin d) :
    klDiv (signBiasProductChannel κ δ (hypercubeFlip u j)) (signBiasProductChannel κ δ u) =
      ∑ i : Fin n, klDiv (κ i ∘ₘ signBiasPi d δ (hypercubeFlip u j))
        (κ i ∘ₘ signBiasPi d δ u) := by
  have hprob_u := isProbabilityMeasure_signBiasPi d hδ u
  have hprob_f := isProbabilityMeasure_signBiasPi d hδ (hypercubeFlip u j)
  rw [signBiasProductChannel_apply, signBiasProductChannel_apply, klDiv_pi_eq_sum]

/-- **Multi-client mutual-information SDPI** for `signBiasProductChannel`. -/
theorem sum_klDiv_signBiasProductChannel_flip_le {n d : ℕ} {Ω : Fin n → Type*}
    [∀ i, MeasurableSpace (Ω i)] (κ : ∀ i : Fin n, Kernel (Fin d → ℝ) (Ω i))
    [∀ i, IsMarkovKernel (κ i)] {δ : ℝ} (hδ : |δ| < 1) (u : Fin d → Bool) :
    ∑ j : Fin d, klDiv (signBiasProductChannel κ δ (hypercubeFlip u j))
        (signBiasProductChannel κ δ u) ≤
      ENNReal.ofReal (8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) *
        ∑ i : Fin n, mutualInfo ((signBiasPi d δ u) ⊗ₘ κ i) := by
  simp_rw [klDiv_signBiasProductChannel_flip κ hδ.le u]; rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ sum_klDiv_comp_signBiasPi_flip_le (κ i) hδ u

/-- **Multi-client finite-alphabet SDPI** for `signBiasProductChannel`. -/
theorem sum_klDiv_signBiasProductChannel_flip_le_sum_log_card {n d : ℕ} {Ω : Fin n → Type*}
    [∀ i, MeasurableSpace (Ω i)] [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    [∀ i, MeasurableSingletonClass (Ω i)] (κ : ∀ i : Fin n, Kernel (Fin d → ℝ) (Ω i))
    [∀ i, IsMarkovKernel (κ i)] {δ : ℝ} (hδ : |δ| < 1) (u : Fin d → Bool) :
    ∑ j : Fin d, klDiv (signBiasProductChannel κ δ (hypercubeFlip u j))
        (signBiasProductChannel κ δ u) ≤
      ENNReal.ofReal ((8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) *
        ∑ i : Fin n, Real.log (Fintype.card (Ω i))) := by
  simp_rw [klDiv_signBiasProductChannel_flip κ hδ.le u]
  rw [Finset.sum_comm, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact sum_klDiv_comp_signBiasPi_flip_le_log_card (κ i) hδ u

/-- **Multi-client `b`-bit communication-constrained SDPI** for `signBiasProductChannel`. -/
theorem sum_klDiv_signBiasProductChannel_flip_le_mul_log_two {n d : ℕ} {Ω : Fin n → Type*}
    [∀ i, MeasurableSpace (Ω i)] [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    [∀ i, MeasurableSingletonClass (Ω i)] {b : Fin n → ℕ}
    (hb : ∀ i, Fintype.card (Ω i) ≤ 2 ^ b i)
    (κ : ∀ i : Fin n, Kernel (Fin d → ℝ) (Ω i)) [∀ i, IsMarkovKernel (κ i)]
    {δ : ℝ} (hδ : |δ| < 1) (u : Fin d → Bool) :
    ∑ j : Fin d, klDiv (signBiasProductChannel κ δ (hypercubeFlip u j))
        (signBiasProductChannel κ δ u) ≤
      ENNReal.ofReal ((8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) *
        ((∑ i : Fin n, (b i : ℝ)) * Real.log 2)) := by
  simp_rw [klDiv_signBiasProductChannel_flip κ hδ.le u]; rw [Finset.sum_comm]
  calc ∑ i : Fin n, ∑ j : Fin d,
          klDiv (κ i ∘ₘ signBiasPi d δ (hypercubeFlip u j)) (κ i ∘ₘ signBiasPi d δ u)
      ≤ ∑ i : Fin n, ENNReal.ofReal ((8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) * (b i * Real.log 2)) :=
        Finset.sum_le_sum fun i _ ↦
          sum_klDiv_comp_signBiasPi_flip_le_mul_log_two (hb i) (κ i) hδ u
    _ = ENNReal.ofReal (∑ i : Fin n, (8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) * (b i * Real.log 2)) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity).symm
    _ = ENNReal.ofReal ((8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) *
          ((∑ i : Fin n, (b i : ℝ)) * Real.log 2)) := by
        congr 1; simp_rw [← mul_assoc]; rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- **Multi-client `ε`-LDP SDPI** for `signBiasProductChannel`. -/
theorem sum_klDiv_signBiasProductChannel_flip_le_of_ratio_le {n d : ℕ} {Ω : Fin n → Type*}
    [∀ i, MeasurableSpace (Ω i)] (κ : ∀ i : Fin n, Kernel (Fin d → ℝ) (Ω i))
    [∀ i, IsMarkovKernel (κ i)] {δ : ℝ} {ε : Fin n → ℝ} (hδ : |δ| < 1) (hε : ∀ i, 0 ≤ ε i)
    (hldp : ∀ i, ∀ x x' : Fin d → ℝ, κ i x ≤ ENNReal.ofReal (Real.exp (ε i)) • κ i x')
    (u : Fin d → Bool) :
    ∑ j : Fin d, klDiv (signBiasProductChannel κ δ (hypercubeFlip u j))
        (signBiasProductChannel κ δ u) ≤
      ENNReal.ofReal ((8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) *
        ∑ i : Fin n, min (ε i) ((Real.exp (ε i) - 1) ^ 2)) := by
  simp_rw [klDiv_signBiasProductChannel_flip κ hδ.le u]; rw [Finset.sum_comm]
  calc ∑ i : Fin n, ∑ j : Fin d,
          klDiv (κ i ∘ₘ signBiasPi d δ (hypercubeFlip u j)) (κ i ∘ₘ signBiasPi d δ u)
      ≤ ∑ i : Fin n, ENNReal.ofReal ((8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) *
            min (ε i) ((Real.exp (ε i) - 1) ^ 2)) :=
        Finset.sum_le_sum fun i _ ↦
          sum_klDiv_comp_signBiasPi_flip_le_of_ratio_le (κ i) hδ (hε i) (hldp i) u
    _ = ENNReal.ofReal (∑ i : Fin n, (8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) *
            min (ε i) ((Real.exp (ε i) - 1) ^ 2)) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ ↦
          mul_nonneg (by positivity) (le_min (hε i) (sq_nonneg _))).symm
    _ = ENNReal.ofReal ((8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) *
          ∑ i : Fin n, min (ε i) ((Real.exp (ε i) - 1) ^ 2)) := by rw [Finset.mul_sum]

end ProductChannel

end InformationTheory

/-! ### Averaged-KL Assouad hypercube-sum and minimax lower bounds -/

namespace ProbabilityTheory

section AveragedAssouad

open MeasureTheory InformationTheory Real

private lemma assouad_coord_event_bound {Y : Type*} [MeasurableSpace Y]
    (M₁ M₂ : Measure Y) [IsProbabilityMeasure M₁] [IsProbabilityMeasure M₂]
    {s : Set Y} (hs : MeasurableSet s) {L r : ℝ} (hL : 0 ≤ L)
    (hdiff : |M₁.real s - M₂.real s| ≤ r) :
    ENNReal.ofReal (L * max (1 - r) 0) ≤ ENNReal.ofReal L * (M₁ s + M₂ sᶜ) := by
  have hsum_real : M₁.real s + M₂.real sᶜ = 1 + (M₁.real s - M₂.real s) := by
    rw [measureReal_compl hs, probReal_univ]; ring
  have hge1 : max (1 - r) 0 ≤ M₁.real s + M₂.real sᶜ :=
    max_le (by linarith [(abs_le.1 hdiff).1]) (add_nonneg measureReal_nonneg measureReal_nonneg)
  calc ENNReal.ofReal (L * max (1 - r) 0)
      ≤ ENNReal.ofReal (L * (M₁.real s + M₂.real sᶜ)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hge1 hL)
    _ = ENNReal.ofReal L * (M₁ s + M₂ sᶜ) := by
        rw [ENNReal.ofReal_mul hL, ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,
          ofReal_measureReal (measure_ne_top _ _), ofReal_measureReal (measure_ne_top _ _)]

private lemma assouad_sum_sqrt_half_le {d : ℕ} (hd : 0 < d)
    {k : (Fin d → Bool) → Fin d → ℝ} {B : ℝ}
    (hk_nonneg : ∀ u j, 0 ≤ k u j) (hk_sum : ∀ u, ∑ j : Fin d, k u j ≤ B) :
    ∑ u : Fin d → Bool, ∑ j : Fin d, √(k u j / 2) ≤
      (d : ℝ) * (2 ^ d : ℝ) * √(B / (2 * d)) := by
  let N : ℝ := (d : ℝ) * (2 ^ d : ℝ)
  have hN_pos : 0 < N := mul_pos (Nat.cast_pos.2 hd) (by positivity)
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ ×ˢ Finset.univ : Finset ((Fin d → Bool) × Fin d))
    (fun _ ↦ (1 : ℝ)) (fun p ↦ √(k p.1 p.2 / 2))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_product, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_product] at hsq
  have hk_tot : ∑ u : Fin d → Bool, ∑ j : Fin d, (√(k u j / 2)) ^ 2 ≤
      (2 ^ d : ℝ) * (B / 2) := by
    calc ∑ u : Fin d → Bool, ∑ j : Fin d, (√(k u j / 2)) ^ 2
        = ∑ u : Fin d → Bool, ∑ j : Fin d, k u j / 2 :=
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun j _ ↦
            Real.sq_sqrt (div_nonneg (hk_nonneg u j) zero_le_two)
      _ ≤ ∑ _u : Fin d → Bool, B / 2 := Finset.sum_le_sum fun u _ ↦ by
          rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right (hk_sum u) zero_le_two
      _ = (2 ^ d : ℝ) * (B / 2) := by simp
  have hprod_le : (∑ u : Fin d → Bool, ∑ j : Fin d, √(k u j / 2)) ^ 2 ≤
      N ^ 2 * (B / (2 * d)) := by
    have hcast : ((2 ^ d * d : ℕ) : ℝ) = N := by dsimp [N]; push_cast; ring
    rw [hcast] at hsq
    calc (∑ u : Fin d → Bool, ∑ j : Fin d, √(k u j / 2)) ^ 2
        ≤ N * ∑ u : Fin d → Bool, ∑ j : Fin d, (√(k u j / 2)) ^ 2 := hsq
      _ ≤ N * ((2 ^ d : ℝ) * (B / 2)) := mul_le_mul_of_nonneg_left hk_tot hN_pos.le
      _ = N ^ 2 * (B / (2 * d)) := by
          have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
          dsimp [N]; field_simp [hd0]
  calc ∑ u : Fin d → Bool, ∑ j : Fin d, √(k u j / 2)
      ≤ √(N ^ 2 * (B / (2 * d))) := Real.le_sqrt_of_sq_le hprod_le
    _ = N * √(B / (2 * d)) := by
        rw [Real.sqrt_mul (sq_nonneg N), Real.sqrt_sq hN_pos.le]

private lemma assouad_real_sum_max_le {d : ℕ} {L B : ℝ} (hL : 0 ≤ L)
    {k : (Fin d → Bool) → Fin d → ℝ}
    (hcs : ∑ u : Fin d → Bool, ∑ j : Fin d, √(k u j / 2) ≤
      (d : ℝ) * (2 ^ d : ℝ) * √(B / (2 * d))) :
    (d : ℝ) * (2 ^ d : ℝ) * L * max (1 - √(B / (2 * d))) 0 ≤
      ∑ u : Fin d → Bool, ∑ j : Fin d, L * max (1 - √(k u j / 2)) 0 := by
  let N : ℝ := (d : ℝ) * (2 ^ d : ℝ)
  have hN_nonneg : 0 ≤ N := by positivity
  have h1 : N * L * (1 - √(B / (2 * d))) ≤
      ∑ u : Fin d → Bool, ∑ j : Fin d, L * max (1 - √(k u j / 2)) 0 := by
    calc N * L * (1 - √(B / (2 * d))) = L * (N - N * √(B / (2 * d))) := by ring
      _ ≤ L * (N - ∑ u : Fin d → Bool, ∑ j : Fin d, √(k u j / 2)) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left hcs N) hL
      _ = ∑ u : Fin d → Bool, ∑ j : Fin d, L * (1 - √(k u j / 2)) := by
          simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul, mul_one, N]; push_cast; ring
      _ ≤ ∑ u : Fin d → Bool, ∑ j : Fin d, L * max (1 - √(k u j / 2)) 0 :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (le_max_left _ _) hL
  rw [mul_max_of_nonneg _ _ (mul_nonneg hN_nonneg hL), mul_zero]
  exact max_le h1 (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg hL (le_max_right _ _))

/-- **Averaged-KL Assouad hypercube-sum risk lower bound**: under a coordinate-sum KL bound
`∀ u, ∑ j : Fin d, KL(P (θ (hypercubeFlip u j)) ‖ P (θ u)) ≤ B`, every Markov estimator `κ_hat`
satisfies
`(2 ^ d) * ((d * L / 2) * max (1 - √(B / (2 * d))) 0) ≤ ∑ u, estimatorRisk ℓ P κ_hat (θ u)`. -/
theorem assouad_sum_estimatorRisk_lower_bound_of_sum_klDiv_le
    {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
    {d : ℕ} (hd : 0 < d) {P : Kernel Θ X} [IsMarkovKernel P]
    {θ : (Fin d → Bool) → Θ} {ℓ : Θ → Y → ℝ≥0∞} {ℓCoord : Fin d → Bool → Y → ℝ≥0∞}
    {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hdecomp : ∀ u y, ∑ j : Fin d, ℓCoord j (u j) y ≤ ℓ (θ u) y)
    (hmeas : ∀ j, Measurable (ℓCoord j false))
    (hsep : ∀ j y, ENNReal.ofReal L ≤ max (ℓCoord j false y) (ℓCoord j true y))
    (hkl : ∀ u, ∑ j : Fin d, klDiv (P (θ (hypercubeFlip u j))) (P (θ u)) ≤ ENNReal.ofReal B)
    (κ_hat : Kernel X Y) [IsMarkovKernel κ_hat] :
    ((2 ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal (d * L / 2 * max (1 - √(B / (2 * d))) 0) ≤
      ∑ u : Fin d → Bool, estimatorRisk ℓ P κ_hat (θ u) := by
  -- Step 1: Threshold each coordinate loss at `L` into binary indicator lower bounds `mCoord`.
  let Q : (Fin d → Bool) → Measure Y := fun u ↦ (κ_hat ∘ₖ P) (θ u)
  let A : Fin d → Set Y := fun j ↦ {y : Y | ℓCoord j false y < ENNReal.ofReal L}
  have hA : ∀ j, MeasurableSet (A j) := fun j ↦ measurableSet_lt (hmeas j) measurable_const
  let mCoord : Fin d → Bool → Y → ℝ≥0∞ := fun j b ↦
    if b then (A j).indicator fun _ ↦ ENNReal.ofReal L
    else (A j)ᶜ.indicator fun _ ↦ ENNReal.ofReal L
  have hm_meas : ∀ j b, Measurable (mCoord j b) := fun j b ↦ by
    cases b <;> exact measurable_const.indicator (by simp [hA j])
  have hm_le : ∀ j b y, mCoord j b y ≤ ℓCoord j b y := fun j b y ↦ by
    cases b
    · by_cases hy : y ∈ (A j)ᶜ
      · simp only [mCoord, Bool.false_eq_true, ↓reduceIte, Set.indicator_of_mem hy]
        exact not_lt.1 hy
      · simp [mCoord, hy]
    · by_cases hy : y ∈ A j
      · simp only [mCoord, ↓reduceIte, Set.indicator_of_mem hy]
        exact (le_max_iff.1 (hsep j y)).resolve_left (not_le_of_gt hy)
      · simp [mCoord, hy]
  -- Step 2: Apply data processing and Pinsker's inequality on each adjacent edge `(u, j)`.
  let k : (Fin d → Bool) → Fin d → ℝ :=
    fun u j ↦ (klDiv (P (θ (hypercubeFlip u j))) (P (θ u))).toReal
  have hk_ne_top : ∀ u j, klDiv (P (θ (hypercubeFlip u j))) (P (θ u)) ≠ ⊤ := fun u j ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ j)).trans (hkl u))
  have hk_sum_le : ∀ u, ∑ j : Fin d, k u j ≤ B := fun u ↦ by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkl u)
    rwa [ENNReal.toReal_sum (fun j _ ↦ hk_ne_top u j), ENNReal.toReal_ofReal hB] at h1
  have hpair : ∀ u (j : Fin d),
      ENNReal.ofReal (L * max (1 - √(k u j / 2)) 0) ≤
        (∫⁻ y, mCoord j (u j) y ∂(Q u)) +
          ∫⁻ y, mCoord j (hypercubeFlip u j j) y ∂(Q (hypercubeFlip u j)) := fun u j ↦ by
    have hdpi : klDiv (Q (hypercubeFlip u j)) (Q u) ≤
        klDiv (P (θ (hypercubeFlip u j))) (P (θ u)) :=
      klDiv_comp_right_le (P (θ (hypercubeFlip u j))) (P (θ u)) κ_hat
    have hpin := (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top (hk_ne_top u j) hdpi)).1
      (TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := Q (hypercubeFlip u j)) (ν := Q u) (hA j))
    have hpin' : |(Q (hypercubeFlip u j)).real (A j) - (Q u).real (A j)| ≤ √(k u j / 2) := by
      rw [← Real.sqrt_sq (abs_nonneg _)]
      exact Real.sqrt_le_sqrt (by
        have hto : (klDiv (Q (hypercubeFlip u j)) (Q u)).toReal ≤ k u j :=
          ENNReal.toReal_mono (hk_ne_top u j) hdpi
        rw [sq_abs]; linarith)
    cases huj : u j
    · rw [hypercubeFlip_self, huj, Bool.not_false]
      simpa only [mCoord, Bool.false_eq_true, ↓reduceIte, lintegral_indicator_const (hA j).compl,
        lintegral_indicator_const (hA j), ← mul_add, add_comm ((Q u) (A j)ᶜ)] using
        assouad_coord_event_bound (Q (hypercubeFlip u j)) (Q u) (hA j) hL hpin'
    · rw [hypercubeFlip_self, huj, Bool.not_true]
      simpa only [mCoord, Bool.false_eq_true, ↓reduceIte, lintegral_indicator_const (hA j),
        lintegral_indicator_const (hA j).compl, ← mul_add] using
        assouad_coord_event_bound (Q u) (Q (hypercubeFlip u j)) (hA j) hL
          (by rwa [abs_sub_comm])
  -- Step 3: Average `√(k u j / 2)` over all `d * 2^d` edges via Cauchy–Schwarz.
  have hreal_sum_le :
      (d : ℝ) * (2 ^ d : ℝ) * L * max (1 - √(B / (2 * d))) 0 ≤
        ∑ u : Fin d → Bool, ∑ j : Fin d, L * max (1 - √(k u j / 2)) 0 :=
    assouad_real_sum_max_le hL
      (assouad_sum_sqrt_half_le hd (fun _ _ ↦ ENNReal.toReal_nonneg) hk_sum_le)
  -- Step 4: Recombine edge pairs across the hypercube bijection `u ↦ hypercubeFlip u j`.
  refine (ENNReal.mul_le_mul_iff_right (by positivity : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top).1 ?_
  calc (2 : ℝ≥0∞) * (((2 ^ d : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (d * L / 2 * max (1 - √(B / (2 * d))) 0))
      = ENNReal.ofReal ((d : ℝ) * (2 ^ d : ℝ) * L * max (1 - √(B / (2 * d))) 0) := by
        have h2pow : (2 : ℝ≥0∞) * ((2 ^ d : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * (2 ^ d : ℝ)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
          simp
        rw [← mul_assoc, h2pow, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ ≤ ENNReal.ofReal (∑ u : Fin d → Bool, ∑ j : Fin d, L * max (1 - √(k u j / 2)) 0) :=
        ENNReal.ofReal_le_ofReal hreal_sum_le
    _ = ∑ u : Fin d → Bool, ∑ j : Fin d, ENNReal.ofReal (L * max (1 - √(k u j / 2)) 0) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun u _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg hL (le_max_right _ _)]
        exact Finset.sum_congr rfl fun u _ ↦
          ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg hL (le_max_right _ _)
    _ ≤ ∑ u : Fin d → Bool, ∑ j : Fin d, ((∫⁻ y, mCoord j (u j) y ∂(Q u)) +
          ∫⁻ y, mCoord j (hypercubeFlip u j j) y ∂(Q (hypercubeFlip u j))) :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun j _ ↦ hpair u j
    _ = ∑ j : Fin d, (∑ u : Fin d → Bool, ∫⁻ y, mCoord j (u j) y ∂(Q u) +
          ∑ u : Fin d → Bool,
            ∫⁻ y, mCoord j (hypercubeFlip u j j) y ∂(Q (hypercubeFlip u j))) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_add_distrib
    _ = 2 * ∑ u : Fin d → Bool, ∑ j : Fin d, ∫⁻ y, mCoord j (u j) y ∂(Q u) := by
        have hbij : ∀ j : Fin d,
            ∑ u : Fin d → Bool, ∫⁻ y, mCoord j (hypercubeFlip u j j) y ∂(Q (hypercubeFlip u j)) =
              ∑ u : Fin d → Bool, ∫⁻ y, mCoord j (u j) y ∂(Q u) := fun j ↦
          Fintype.sum_bijective (fun u ↦ hypercubeFlip u j) (hypercubeFlip_bijective j) _ _
            fun _ ↦ rfl
        simp_rw [hbij, ← two_mul, ← Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ 2 * ∑ u : Fin d → Bool, estimatorRisk ℓ P κ_hat (θ u) := by
        refine mul_le_mul_right (Finset.sum_le_sum fun u _ ↦ ?_) 2
        rw [estimatorRisk_def, ← lintegral_finsetSum _ fun j _ ↦ hm_meas j (u j)]
        exact lintegral_mono fun y ↦ (Finset.sum_le_sum fun j _ ↦ hm_le j (u j) y).trans
          (hdecomp u y)

/-- **Averaged-KL Assouad minimax lower bound**: under a coordinate-sum KL bound
`∀ u, ∑ j : Fin d, KL(P (θ (hypercubeFlip u j)) ‖ P (θ u)) ≤ B`,
`(d * L / 2) * max (1 - √(B / (2 * d))) 0 ≤ minimaxRisk ℓ P`. -/
theorem assouad_minimaxRisk_lower_bound_of_sum_klDiv_le
    {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
    {d : ℕ} (hd : 0 < d) {P : Kernel Θ X} [IsMarkovKernel P]
    {θ : (Fin d → Bool) → Θ} {ℓ : Θ → Y → ℝ≥0∞} {ℓCoord : Fin d → Bool → Y → ℝ≥0∞}
    {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hdecomp : ∀ u y, ∑ j : Fin d, ℓCoord j (u j) y ≤ ℓ (θ u) y)
    (hmeas : ∀ j, Measurable (ℓCoord j false))
    (hsep : ∀ j y, ENNReal.ofReal L ≤ max (ℓCoord j false y) (ℓCoord j true y))
    (hkl : ∀ u, ∑ j : Fin d, klDiv (P (θ (hypercubeFlip u j))) (P (θ u)) ≤ ENNReal.ofReal B) :
    ENNReal.ofReal (d * L / 2 * max (1 - √(B / (2 * d))) 0) ≤ minimaxRisk ℓ P := by
  refine le_minimaxRisk_iff.2 fun κ _ ↦ ?_
  have hsum :=
    assouad_sum_estimatorRisk_lower_bound_of_sum_klDiv_le hd hL hB hdecomp hmeas hsep hkl κ
  refine (ENNReal.mul_le_mul_iff_right (by positivity : ((2 ^ d : ℕ) : ℝ≥0∞) ≠ 0)
    (ENNReal.natCast_ne_top _)).1 (hsum.trans ?_)
  calc ∑ u : Fin d → Bool, estimatorRisk ℓ P κ (θ u)
      ≤ ∑ _u : Fin d → Bool, ⨆ θ' : Θ, estimatorRisk ℓ P κ θ' :=
        Finset.sum_le_sum fun u _ ↦ le_iSup _ (θ u)
    _ = ((2 ^ d : ℕ) : ℝ≥0∞) * ⨆ θ' : Θ, estimatorRisk ℓ P κ θ' := by
        simp [Finset.sum_const, nsmul_eq_mul]

end AveragedAssouad

end ProbabilityTheory

/-! ### Minimax risk corollaries and non-vacuity / sharpness witnesses -/

namespace InformationTheory

section MinimaxApplications

/-- Hamming loss on Boolean hypercube vectors `Fin d → Bool`. -/
@[expose]
noncomputable def hammingLoss {d : ℕ} (u y : Fin d → Bool) : ℝ≥0∞ :=
  ∑ j : Fin d, boolZeroOneLoss (u j) (y j)

/-- Definitional unfolding of `InformationTheory.hammingLoss`. -/
lemma hammingLoss_def {d : ℕ} (u y : Fin d → Bool) :
    hammingLoss u y = ∑ j : Fin d, boolZeroOneLoss (u j) (y j) := rfl

/-- Squared Euclidean mean-estimation loss against the biased hypercube mean
`δ * boolSign (u j)`. -/
@[expose]
noncomputable def sqMeanLoss (d : ℕ) (δ : ℝ) (u : Fin d → Bool) (y : Fin d → ℝ) : ℝ≥0∞ :=
  ∑ j : Fin d, ENNReal.ofReal ((y j - δ * boolSign (u j)) ^ 2)

/-- Definitional unfolding of `InformationTheory.sqMeanLoss`. -/
lemma sqMeanLoss_def (d : ℕ) (δ : ℝ) (u : Fin d → Bool) (y : Fin d → ℝ) :
    sqMeanLoss d δ u y = ∑ j : Fin d, ENNReal.ofReal ((y j - δ * boolSign (u j)) ^ 2) := rfl

/-- General Hamming-loss minimax lower bound under any sum-KL bound on
`signBiasProductChannel`. -/
theorem minimaxRisk_hammingLoss_signBiasProductChannel_ge_of_sum_klDiv_le
    {n d : ℕ} (hd : 0 < d) {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)]
    (κ : ∀ i : Fin n, Kernel (Fin d → ℝ) (Ω i)) [∀ i, IsMarkovKernel (κ i)]
    {δ B : ℝ} (hδ : |δ| ≤ 1) (hB : 0 ≤ B)
    (hkl : ∀ u : Fin d → Bool, ∑ j : Fin d, klDiv
        (signBiasProductChannel κ δ (hypercubeFlip u j))
        (signBiasProductChannel κ δ u) ≤ ENNReal.ofReal B) :
    ENNReal.ofReal (d / 2 * max (1 - √(B / (2 * d))) 0) ≤
      minimaxRisk (hammingLoss (d := d)) (signBiasProductChannel κ δ) := by
  have _ := isMarkovKernel_signBiasProductChannel κ hδ
  have h := assouad_minimaxRisk_lower_bound_of_sum_klDiv_le hd
    (P := signBiasProductChannel κ δ) (θ := id)
    (ℓ := hammingLoss (d := d)) (ℓCoord := fun j b y ↦ boolZeroOneLoss b (y j))
    zero_le_one hB (fun u y ↦ by rw [hammingLoss_def]; rfl) (fun _ ↦ by fun_prop)
    (fun j y ↦ by cases y j <;> simp [boolZeroOneLoss_def]) hkl
  simpa only [mul_one] using h

/-- **Communication-constrained Hamming minimax lower bound** under `|Ω i| ≤ 2 ^ b i`. -/
theorem minimaxRisk_hammingLoss_signBiasProductChannel_ge_of_card_le
    {n d : ℕ} (hd : 0 < d) {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)]
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]
    {b : Fin n → ℕ} (hb : ∀ i, Fintype.card (Ω i) ≤ 2 ^ b i)
    (κ : ∀ i : Fin n, Kernel (Fin d → ℝ) (Ω i)) [∀ i, IsMarkovKernel (κ i)]
    {δ : ℝ} (hδ : |δ| < 1) :
    ENNReal.ofReal (d / 2 * max (1 - √((8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) *
        ((∑ i : Fin n, (b i : ℝ)) * Real.log 2) / (2 * d))) 0) ≤
      minimaxRisk (hammingLoss (d := d)) (signBiasProductChannel κ δ) :=
  minimaxRisk_hammingLoss_signBiasProductChannel_ge_of_sum_klDiv_le hd κ hδ.le (by positivity)
    (sum_klDiv_signBiasProductChannel_flip_le_mul_log_two hb κ hδ)

/-- **`ε`-LDP Hamming minimax lower bound** for `signBiasProductChannel`. -/
theorem minimaxRisk_hammingLoss_signBiasProductChannel_ge_of_ratio_le
    {n d : ℕ} (hd : 0 < d) {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)]
    (κ : ∀ i : Fin n, Kernel (Fin d → ℝ) (Ω i)) [∀ i, IsMarkovKernel (κ i)]
    {δ : ℝ} {ε : Fin n → ℝ} (hδ : |δ| < 1) (hε : ∀ i, 0 ≤ ε i)
    (hldp : ∀ i, ∀ x x' : Fin d → ℝ, κ i x ≤ ENNReal.ofReal (Real.exp (ε i)) • κ i x') :
    ENNReal.ofReal (d / 2 * max (1 - √((8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) *
        (∑ i : Fin n, min (ε i) ((Real.exp (ε i) - 1) ^ 2)) / (2 * d))) 0) ≤
      minimaxRisk (hammingLoss (d := d)) (signBiasProductChannel κ δ) :=
  minimaxRisk_hammingLoss_signBiasProductChannel_ge_of_sum_klDiv_le hd κ hδ.le
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ le_min (hε i) (sq_nonneg _)))
    (sum_klDiv_signBiasProductChannel_flip_le_of_ratio_le κ hδ hε hldp)

private lemma sqMeanLoss_coord_sep (δ y : ℝ) :
    ENNReal.ofReal (δ ^ 2) ≤
      max (ENNReal.ofReal ((y - δ * boolSign false) ^ 2))
        (ENNReal.ofReal ((y - δ * boolSign true) ^ 2)) := by
  rw [← ENNReal.ofReal_max]; refine ENNReal.ofReal_le_ofReal ?_
  simp only [boolSign_false, boolSign_true, mul_neg, mul_one, sub_neg_eq_add]
  rcases le_total (y * δ) 0 with h | h
  · exact le_max_of_le_right (by nlinarith [sq_nonneg y])
  · exact le_max_of_le_left (by nlinarith [sq_nonneg y])

private lemma sqMeanLoss_minimaxRisk_ge_of_sum_klDiv_le
    {n d : ℕ} (hd : 0 < d) {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)]
    (κ : ∀ i : Fin n, Kernel (Fin d → ℝ) (Ω i)) [∀ i, IsMarkovKernel (κ i)]
    {δ B : ℝ} (hδ : |δ| ≤ 1) (hB : 0 ≤ B)
    (hkl : ∀ u : Fin d → Bool, ∑ j : Fin d, klDiv
        (signBiasProductChannel κ δ (hypercubeFlip u j))
        (signBiasProductChannel κ δ u) ≤ ENNReal.ofReal B) :
    ENNReal.ofReal (d * δ ^ 2 / 2 * max (1 - √(B / (2 * d))) 0) ≤
      minimaxRisk (sqMeanLoss d δ) (signBiasProductChannel κ δ) := by
  have _ := isMarkovKernel_signBiasProductChannel κ hδ
  exact assouad_minimaxRisk_lower_bound_of_sum_klDiv_le hd
    (P := signBiasProductChannel κ δ) (θ := id)
    (ℓ := sqMeanLoss d δ) (ℓCoord := fun j b y ↦ ENNReal.ofReal ((y j - δ * boolSign b) ^ 2))
    (sq_nonneg δ) hB (fun u y ↦ by rw [sqMeanLoss_def]; rfl)
    (fun _ ↦ by fun_prop) (fun j y ↦ sqMeanLoss_coord_sep δ (y j)) hkl

/-- **Communication-constrained hypercube-sum squared-error lower bound** for any Markov
estimator `κ_hat`. -/
theorem sum_estimatorRisk_sqMeanLoss_signBiasProductChannel_ge_of_card_le
    {n d : ℕ} (hd : 0 < d) {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)]
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]
    {b : Fin n → ℕ} (hb : ∀ i, Fintype.card (Ω i) ≤ 2 ^ b i)
    (κ : ∀ i : Fin n, Kernel (Fin d → ℝ) (Ω i)) [∀ i, IsMarkovKernel (κ i)]
    {δ : ℝ} (hδ : |δ| < 1)
    (κ_hat : Kernel (∀ i : Fin n, Ω i) (Fin d → ℝ)) [IsMarkovKernel κ_hat] :
    ((2 ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal (d * δ ^ 2 / 2 *
        max (1 - √((8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) *
          ((∑ i : Fin n, (b i : ℝ)) * Real.log 2) / (2 * d))) 0) ≤
      ∑ u : Fin d → Bool,
        estimatorRisk (sqMeanLoss d δ) (signBiasProductChannel κ δ) κ_hat u := by
  have _ := isMarkovKernel_signBiasProductChannel κ hδ.le
  exact assouad_sum_estimatorRisk_lower_bound_of_sum_klDiv_le hd
    (P := signBiasProductChannel κ δ) (θ := id)
    (ℓ := sqMeanLoss d δ) (ℓCoord := fun j b y ↦ ENNReal.ofReal ((y j - δ * boolSign b) ^ 2))
    (sq_nonneg δ) (by positivity) (fun u y ↦ by rw [sqMeanLoss_def]; rfl)
    (fun _ ↦ by fun_prop) (fun j y ↦ sqMeanLoss_coord_sep δ (y j))
    (sum_klDiv_signBiasProductChannel_flip_le_mul_log_two hb κ hδ) κ_hat

/-- **Communication-constrained squared-error minimax lower bound** for mean estimation. -/
theorem minimaxRisk_sqMeanLoss_signBiasProductChannel_ge_of_card_le
    {n d : ℕ} (hd : 0 < d) {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)]
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]
    {b : Fin n → ℕ} (hb : ∀ i, Fintype.card (Ω i) ≤ 2 ^ b i)
    (κ : ∀ i : Fin n, Kernel (Fin d → ℝ) (Ω i)) [∀ i, IsMarkovKernel (κ i)]
    {δ : ℝ} (hδ : |δ| < 1) :
    ENNReal.ofReal (d * δ ^ 2 / 2 * max (1 - √((8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) *
        ((∑ i : Fin n, (b i : ℝ)) * Real.log 2) / (2 * d))) 0) ≤
      minimaxRisk (sqMeanLoss d δ) (signBiasProductChannel κ δ) :=
  sqMeanLoss_minimaxRisk_ge_of_sum_klDiv_le hd κ hδ.le (by positivity)
    (sum_klDiv_signBiasProductChannel_flip_le_mul_log_two hb κ hδ)

/-- **`ε`-LDP squared-error minimax lower bound** for mean estimation. -/
theorem minimaxRisk_sqMeanLoss_signBiasProductChannel_ge_of_ratio_le
    {n d : ℕ} (hd : 0 < d) {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)]
    (κ : ∀ i : Fin n, Kernel (Fin d → ℝ) (Ω i)) [∀ i, IsMarkovKernel (κ i)]
    {δ : ℝ} {ε : Fin n → ℝ} (hδ : |δ| < 1) (hε : ∀ i, 0 ≤ ε i)
    (hldp : ∀ i, ∀ x x' : Fin d → ℝ, κ i x ≤ ENNReal.ofReal (Real.exp (ε i)) • κ i x') :
    ENNReal.ofReal (d * δ ^ 2 / 2 * max (1 - √((8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) *
        (∑ i : Fin n, min (ε i) ((Real.exp (ε i) - 1) ^ 2)) / (2 * d))) 0) ≤
      minimaxRisk (sqMeanLoss d δ) (signBiasProductChannel κ δ) :=
  sqMeanLoss_minimaxRisk_ge_of_sum_klDiv_le hd κ hδ.le
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ le_min (hε i) (sq_nonneg _)))
    (sum_klDiv_signBiasProductChannel_flip_le_of_ratio_le κ hδ hε hldp)

end MinimaxApplications

section Witnesses

/-- **Strict contraction witness**: for `d = 8`, `δ = 1 / 4`, and ANY 1-bit Markov channel `κ`,
the pushed-forward coordinate-flip KL sum is strictly smaller than the unconstrained KL sum. -/
theorem strict_contraction_oneBit_channel_witness
    (κ : Kernel (Fin 8 → ℝ) Bool) [IsMarkovKernel κ] (u : Fin 8 → Bool) :
    ∑ j : Fin 8, klDiv (κ ∘ₘ signBiasPi 8 (1 / 4) (hypercubeFlip u j))
        (κ ∘ₘ signBiasPi 8 (1 / 4) u) <
      ∑ j : Fin 8, klDiv (signBiasPi 8 (1 / 4) (hypercubeFlip u j))
        (signBiasPi 8 (1 / 4) u) := by
  have hδ : |(1 / 4 : ℝ)| < 1 := by norm_num
  have hub := sum_klDiv_comp_signBiasPi_flip_le_mul_log_two (b := 1) (by simp) κ hδ u
  have hcoeff : (8 * (1 / 4 : ℝ) ^ 2 / (1 - (1 / 4 : ℝ) ^ 2) ^ 2) * ((1 : ℕ) * Real.log 2) =
      (128 / 225 : ℝ) * Real.log 2 := by norm_num
  have hunc : ∑ j : Fin 8, klDiv (signBiasPi 8 (1 / 4) (hypercubeFlip u j))
        (signBiasPi 8 (1 / 4) u) = ENNReal.ofReal (2 * Real.log (5 / 3)) := by
    simp_rw [klDiv_signBiasPi_flip hδ u]
    have hnum : (1 + (1 / 4 : ℝ)) / (1 - (1 / 4 : ℝ)) = 5 / 3 := by norm_num
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hnum,
      ← ENNReal.ofReal_natCast 8, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hlog_lt : (128 / 225 : ℝ) * Real.log 2 < 2 * Real.log (5 / 3) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2 : Real.log 2 < Real.log ((5 / 3 : ℝ) ^ 2) := Real.log_lt_log zero_lt_two (by norm_num)
    rw [Real.log_pow] at h2
    nlinarith
  rw [hcoeff] at hub; rw [hunc]
  exact hub.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hlog_lt)

private lemma oneBit_d16_quarter_sqrt_le :
    1 / 2 ≤ max (1 - √((8 * (1 / 4 : ℝ) ^ 2 / (1 - (1 / 4 : ℝ) ^ 2) ^ 2) *
      ((∑ _i : Fin 1, ((1 : ℕ) : ℝ)) * Real.log 2) / (2 * (16 : ℕ)))) 0 := by
  have hlog2_le : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
  have hB_lt : (8 * (1 / 4 : ℝ) ^ 2 / (1 - (1 / 4 : ℝ) ^ 2) ^ 2) *
      ((∑ _i : Fin 1, ((1 : ℕ) : ℝ)) * Real.log 2) / (2 * (16 : ℕ)) < 1 / 4 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one,
      mul_one, Nat.cast_ofNat]
    linarith
  have hsqrt : √((8 * (1 / 4 : ℝ) ^ 2 / (1 - (1 / 4 : ℝ) ^ 2) ^ 2) *
      ((∑ _i : Fin 1, ((1 : ℕ) : ℝ)) * Real.log 2) / (2 * (16 : ℕ))) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = √(1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hB_lt.le
  exact le_trans (by linarith) (le_max_left _ 0)

/-- **Non-vacuity Hamming minimax witness** for `d = 16`, `n = 1`, `δ = 1 / 4`,
1-bit feedback. -/
theorem minimaxRisk_hammingLoss_oneBit_pos_witness
    (κ : Fin 1 → Kernel (Fin 16 → ℝ) Bool) [∀ i, IsMarkovKernel (κ i)] :
    ENNReal.ofReal 4 ≤ minimaxRisk (hammingLoss (d := 16)) (signBiasProductChannel κ (1 / 4)) ∧
      0 < minimaxRisk (hammingLoss (d := 16)) (signBiasProductChannel κ (1 / 4)) := by
  have h := minimaxRisk_hammingLoss_signBiasProductChannel_ge_of_card_le (n := 1) (d := 16)
    (by decide) (b := fun _ ↦ 1) (fun _ ↦ by simp) κ (by norm_num : |(1 / 4 : ℝ)| < 1)
  have hge : (4 : ℝ) ≤ (16 : ℕ) / 2 *
      max (1 - √((8 * (1 / 4 : ℝ) ^ 2 / (1 - (1 / 4 : ℝ) ^ 2) ^ 2) *
        ((∑ _i : Fin 1, ((1 : ℕ) : ℝ)) * Real.log 2) / (2 * (16 : ℕ)))) 0 := by
    have h8 : (16 : ℕ) / (2 : ℝ) = 8 := by norm_num
    rw [h8]; nlinarith [oneBit_d16_quarter_sqrt_le]
  have h4 := (ENNReal.ofReal_le_ofReal hge).trans h
  exact ⟨h4, lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by norm_num)) h4⟩

/-- **Non-vacuity squared-error minimax witness** for `d = 16`, `n = 1`, `δ = 1 / 4`,
1-bit feedback. -/
theorem minimaxRisk_sqMeanLoss_oneBit_pos_witness
    (κ : Fin 1 → Kernel (Fin 16 → ℝ) Bool) [∀ i, IsMarkovKernel (κ i)] :
    ENNReal.ofReal (1 / 4) ≤
        minimaxRisk (sqMeanLoss 16 (1 / 4)) (signBiasProductChannel κ (1 / 4)) ∧
      0 < minimaxRisk (sqMeanLoss 16 (1 / 4)) (signBiasProductChannel κ (1 / 4)) := by
  have h := minimaxRisk_sqMeanLoss_signBiasProductChannel_ge_of_card_le (n := 1) (d := 16)
    (by decide) (b := fun _ ↦ 1) (fun _ ↦ by simp) κ (by norm_num : |(1 / 4 : ℝ)| < 1)
  have hge : (1 / 4 : ℝ) ≤ (16 : ℕ) * (1 / 4 : ℝ) ^ 2 / 2 *
      max (1 - √((8 * (1 / 4 : ℝ) ^ 2 / (1 - (1 / 4 : ℝ) ^ 2) ^ 2) *
        ((∑ _i : Fin 1, ((1 : ℕ) : ℝ)) * Real.log 2) / (2 * (16 : ℕ)))) 0 := by
    have hhalf : (16 : ℕ) * (1 / 4 : ℝ) ^ 2 / 2 = 1 / 2 := by norm_num
    rw [hhalf]; nlinarith [oneBit_d16_quarter_sqrt_le]
  have h4 := (ENNReal.ofReal_le_ofReal hge).trans h
  exact ⟨h4, lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by norm_num)) h4⟩

/-- **Zero-bias sharpness witness**: when `δ = 0`, the product-channel KL sum vanishes
identically. -/
theorem sum_klDiv_signBiasProductChannel_flip_zero {n d : ℕ} {Ω : Fin n → Type*}
    [∀ i, MeasurableSpace (Ω i)] (κ : ∀ i : Fin n, Kernel (Fin d → ℝ) (Ω i))
    [∀ i, IsMarkovKernel (κ i)] (u : Fin d → Bool) :
    ∑ j : Fin d, klDiv (signBiasProductChannel κ 0 (hypercubeFlip u j))
        (signBiasProductChannel κ 0 u) = 0 := by
  have h := sum_klDiv_signBiasProductChannel_flip_le κ (by norm_num : |(0 : ℝ)| < 1) u
  simpa using h

end Witnesses

end InformationTheory
