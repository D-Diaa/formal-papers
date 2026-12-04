/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian MIMO Multiple-Access Channels, Operational Coding, and Sum-Capacity Converse

Operational block-coding model, shared-dither derandomization, positive-semidefinite trace-ball
compactness, single-letter sum-capacity attainment, and the Shannon–Fano finite-blocklength and
asymptotic sum-capacity converse for two-user real Gaussian MIMO multiple-access channels with
independent transmit antenna counts `(t₁, t₂)` and independent per-user power budgets `(P₁, P₂)`:

1. **Operational MIMO MAC codes, achievable rate pairs, and dither derandomization**:
   deterministic block codes (`PaperLib.InformationTheory.MIMOMACCode`), dithered code ensembles
   (`PaperLib.InformationTheory.DitheredMIMOMACCode`,
   `PaperLib.InformationTheory.DitheredMIMOMACCode.fixDither`), AWGN block noise
   (`PaperLib.InformationTheory.awgnBlockMeasure`), channel output mean
   (`PaperLib.InformationTheory.mimoMACMean`), per-user block powers
   (`PaperLib.InformationTheory.MIMOMACCode.userPower₁`,
   `PaperLib.InformationTheory.MIMOMACCode.userPower₂`), average error probability
   (`PaperLib.InformationTheory.MIMOMACCode.errorProb`), operational achievability in nats and bits
   (`PaperLib.InformationTheory.IsAchievableMIMOMACRatePair`,
   `PaperLib.InformationTheory.IsAchievableMIMOMACRatePairBits`), topological closure, and
   Markov-product derandomization (`PaperLib.InformationTheory.exists_fixDither_le`,
   `PaperLib.InformationTheory.isAchievableMIMOMACRatePair_of_dithered`).
2. **PSD trace-ball compactness, MIMO MAC sum-capacity, and precoding attainment**:
   the covariance set `PaperLib.InformationTheory.psdTraceBall`, entrywise trace bounds, closedness,
   compactness (`PaperLib.InformationTheory.isCompact_psdTraceBall`), single-letter sum-rate
   objective (`PaperLib.InformationTheory.mimoMACSumObjective`,
   `PaperLib.InformationTheory.mimoMACSumObjectiveBits`), sum capacity
   (`PaperLib.InformationTheory.mimoMACSumCapacity`,
   `PaperLib.InformationTheory.mimoMACSumCapacityBits`), compact attainment, monotonicity, and
   precoding-matrix maximization equivalence.
3. **Shannon–Fano MIMO MAC sum-capacity converse**:
   log-determinant concavity (`PaperLib.InformationTheory.sum_log_det_le_mul_log_det_smul_sum`),
   finite-blocklength Fano–KL converse
   (`PaperLib.InformationTheory.mimoMAC_fano_converse_bound`), and asymptotic sum-capacity converse
   in nats and bits
   (`PaperLib.InformationTheory.IsAchievableMIMOMACRatePair.add_le_mimoMACSumCapacity`,
   `PaperLib.InformationTheory.IsAchievableMIMOMACRatePairBits.add_le_mimoMACSumCapacityBits`).

## Main declarations

* `PaperLib.InformationTheory.MIMOMACCode`,
  `PaperLib.InformationTheory.DitheredMIMOMACCode`,
  `PaperLib.InformationTheory.DitheredMIMOMACCode.fixDither`,
  `PaperLib.InformationTheory.awgnBlockMeasure`,
  `PaperLib.InformationTheory.mimoMACMean`,
  `PaperLib.InformationTheory.MIMOMACCode.userPower₁`,
  `PaperLib.InformationTheory.MIMOMACCode.userPower₂`,
  `PaperLib.InformationTheory.MIMOMACCode.errorProb`
* `PaperLib.InformationTheory.IsAchievableMIMOMACRatePair`,
  `PaperLib.InformationTheory.IsAchievableMIMOMACRatePairBits`,
  `PaperLib.InformationTheory.isAchievableMIMOMACRatePairBits_iff`,
  `PaperLib.InformationTheory.isClosed_setOf_isAchievableMIMOMACRatePair`,
  `PaperLib.InformationTheory.exists_fixDither_le`,
  `PaperLib.InformationTheory.isAchievableMIMOMACRatePair_of_dithered`
* `PaperLib.InformationTheory.psdTraceBall`,
  `PaperLib.InformationTheory.isCompact_psdTraceBall`,
  `PaperLib.InformationTheory.mimoMACSumObjective`,
  `PaperLib.InformationTheory.mimoMACSumCapacity`,
  `PaperLib.InformationTheory.exists_mem_psdTraceBall_mimoMACSumObjective_eq`,
  `PaperLib.InformationTheory.mimoMACSumCapacity_eq_sSup_precoding`
* `PaperLib.InformationTheory.sum_log_det_le_mul_log_det_smul_sum`,
  `PaperLib.InformationTheory.mimoMAC_fano_converse_bound`,
  `PaperLib.InformationTheory.IsAchievableMIMOMACRatePair.add_le_mimoMACSumCapacity`,
  `PaperLib.InformationTheory.IsAchievableMIMOMACRatePairBits.add_le_mimoMACSumCapacityBits`
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MatrixOrder NNReal RealInnerProductSpace

namespace PaperLib.InformationTheory

open _root_.InformationTheory

/-! ### 1. Operational Two-User Gaussian MIMO MAC Model & Dither Derandomization -/

/-- Operational deterministic blocklength-`n` code for a two-user real Gaussian MIMO
multiple-access channel with `t₁` and `t₂` transmit antennas for Users 1 and 2, respectively, and
`r` receive antennas. -/
public structure MIMOMACCode (r t₁ t₂ n : ℕ) where
  /-- Message cardinality of User 1. -/
  M₁ : ℕ
  /-- Message cardinality of User 2. -/
  M₂ : ℕ
  /-- Blocklength-`n` encoder of User 1. -/
  enc₁ : Fin M₁ → Fin n → EuclideanSpace ℝ (Fin t₁)
  /-- Blocklength-`n` encoder of User 2. -/
  enc₂ : Fin M₂ → Fin n → EuclideanSpace ℝ (Fin t₂)
  /-- Joint block decoder at the receiver. -/
  dec : (Fin n → EuclideanSpace ℝ (Fin r)) → Fin M₁ × Fin M₂

/-- Shared-dither (common-randomness) blocklength-`n` code ensemble for a two-user real Gaussian
MIMO multiple-access channel with `t₁` and `t₂` transmit antennas and `r` receive antennas,
parameterized by dither carriers `Ω₁` and `Ω₂`. -/
public structure DitheredMIMOMACCode (r t₁ t₂ n : ℕ) (Ω₁ Ω₂ : Type*) where
  /-- Message cardinality of User 1. -/
  M₁ : ℕ
  /-- Message cardinality of User 2. -/
  M₂ : ℕ
  /-- Dither-indexed block encoder of User 1. -/
  enc₁ : Fin M₁ → Ω₁ → Fin n → EuclideanSpace ℝ (Fin t₁)
  /-- Dither-indexed block encoder of User 2. -/
  enc₂ : Fin M₂ → Ω₂ → Fin n → EuclideanSpace ℝ (Fin t₂)
  /-- Dither-aware joint block decoder at the receiver. -/
  dec : Ω₁ → Ω₂ → (Fin n → EuclideanSpace ℝ (Fin r)) → Fin M₁ × Fin M₂

/-- Fixes deterministic dither realizations `(ω₁, ω₂)` in `D` to form a
`MIMOMACCode r t₁ t₂ n`. -/
@[expose] public def DitheredMIMOMACCode.fixDither {r t₁ t₂ n : ℕ} {Ω₁ Ω₂ : Type*}
    (D : DitheredMIMOMACCode r t₁ t₂ n Ω₁ Ω₂) (ω₁ : Ω₁) (ω₂ : Ω₂) : MIMOMACCode r t₁ t₂ n :=
  ⟨D.M₁, D.M₂, fun m₁ ↦ D.enc₁ m₁ ω₁, fun m₂ ↦ D.enc₂ m₂ ω₂, D.dec ω₁ ω₂⟩

@[simp, grind =] public theorem DitheredMIMOMACCode.fixDither_M₁ {r t₁ t₂ n : ℕ} {Ω₁ Ω₂ : Type*}
    (D : DitheredMIMOMACCode r t₁ t₂ n Ω₁ Ω₂) (ω₁ : Ω₁) (ω₂ : Ω₂) :
    (D.fixDither ω₁ ω₂).M₁ = D.M₁ := by rfl

@[simp, grind =] public theorem DitheredMIMOMACCode.fixDither_M₂ {r t₁ t₂ n : ℕ} {Ω₁ Ω₂ : Type*}
    (D : DitheredMIMOMACCode r t₁ t₂ n Ω₁ Ω₂) (ω₁ : Ω₁) (ω₂ : Ω₂) :
    (D.fixDither ω₁ ω₂).M₂ = D.M₂ := by rfl

@[simp, grind =] public theorem DitheredMIMOMACCode.fixDither_enc₁ {r t₁ t₂ n : ℕ} {Ω₁ Ω₂ : Type*}
    (D : DitheredMIMOMACCode r t₁ t₂ n Ω₁ Ω₂) (ω₁ : Ω₁) (ω₂ : Ω₂) (m₁ : Fin D.M₁) :
    (D.fixDither ω₁ ω₂).enc₁ m₁ = D.enc₁ m₁ ω₁ := by rfl

@[simp, grind =] public theorem DitheredMIMOMACCode.fixDither_enc₂ {r t₁ t₂ n : ℕ} {Ω₁ Ω₂ : Type*}
    (D : DitheredMIMOMACCode r t₁ t₂ n Ω₁ Ω₂) (ω₁ : Ω₁) (ω₂ : Ω₂) (m₂ : Fin D.M₂) :
    (D.fixDither ω₁ ω₂).enc₂ m₂ = D.enc₂ m₂ ω₂ := by rfl

@[simp, grind =] public theorem DitheredMIMOMACCode.fixDither_dec {r t₁ t₂ n : ℕ} {Ω₁ Ω₂ : Type*}
    (D : DitheredMIMOMACCode r t₁ t₂ n Ω₁ Ω₂) (ω₁ : Ω₁) (ω₂ : Ω₂) :
    (D.fixDither ω₁ ω₂).dec = D.dec ω₁ ω₂ := by rfl

/-- Standard i.i.d. blocklength-`n` AWGN measure on `Fin n → EuclideanSpace ℝ (Fin r)` with
per-symbol law `multivariateGaussian 0 1`. -/
@[expose] public def awgnBlockMeasure (r n : ℕ) : Measure (Fin n → EuclideanSpace ℝ (Fin r)) :=
  Measure.pi fun _ : Fin n ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin r)) 1

/-- `awgnBlockMeasure r n` is a Borel probability measure. -/
public instance instIsProbabilityMeasureAwgnBlockMeasure (r n : ℕ) :
    IsProbabilityMeasure (awgnBlockMeasure r n) := by
  dsimp only [awgnBlockMeasure]; infer_instance

/-- Noiseless MIMO MAC output mean `H₁ x₁(s) + H₂ x₂(s)` at channel use `s : Fin n`. -/
@[expose] public def mimoMACMean {r t₁ t₂ n : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ)
    (x₁ : Fin n → EuclideanSpace ℝ (Fin t₁)) (x₂ : Fin n → EuclideanSpace ℝ (Fin t₂))
    (s : Fin n) : EuclideanSpace ℝ (Fin r) :=
  Matrix.toEuclideanLin H₁ (x₁ s) + Matrix.toEuclideanLin H₂ (x₂ s)

@[simp, grind =] public theorem mimoMACMean_zero {r t₁ t₂ n : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ) (s : Fin n) :
    mimoMACMean H₁ H₂ 0 0 s = 0 := by simp [mimoMACMean]

/-- Average per-symbol transmit power of User 1 across uniform messages and blocklength `n`. -/
@[expose] public def MIMOMACCode.userPower₁ {r t₁ t₂ n : ℕ} (C : MIMOMACCode r t₁ t₂ n) : ℝ :=
  (n : ℝ)⁻¹ * (C.M₁ : ℝ)⁻¹ * ∑ m₁ : Fin C.M₁, ∑ s : Fin n, ‖C.enc₁ m₁ s‖ ^ 2

/-- Average per-symbol transmit power of User 2 across uniform messages and blocklength `n`. -/
@[expose] public def MIMOMACCode.userPower₂ {r t₁ t₂ n : ℕ} (C : MIMOMACCode r t₁ t₂ n) : ℝ :=
  (n : ℝ)⁻¹ * (C.M₂ : ℝ)⁻¹ * ∑ m₂ : Fin C.M₂, ∑ s : Fin n, ‖C.enc₂ m₂ s‖ ^ 2

/-- Per-user power of User 1 is always nonnegative. -/
public theorem MIMOMACCode.userPower₁_nonneg {r t₁ t₂ n : ℕ} (C : MIMOMACCode r t₁ t₂ n) :
    0 ≤ C.userPower₁ := by dsimp only [userPower₁]; positivity

/-- Per-user power of User 2 is always nonnegative. -/
public theorem MIMOMACCode.userPower₂_nonneg {r t₁ t₂ n : ℕ} (C : MIMOMACCode r t₁ t₂ n) :
    0 ≤ C.userPower₂ := by dsimp only [userPower₂]; positivity

@[simp, grind =] public theorem MIMOMACCode.userPower₁_zero_block {r t₁ t₂ : ℕ}
    (C : MIMOMACCode r t₁ t₂ 0) : C.userPower₁ = 0 := by simp [userPower₁]

@[simp, grind =] public theorem MIMOMACCode.userPower₂_zero_block {r t₁ t₂ : ℕ}
    (C : MIMOMACCode r t₁ t₂ 0) : C.userPower₂ = 0 := by simp [userPower₂]

/-- `(D.fixDither ω₁ ω₂).userPower₁` is independent of `ω₂`. -/
public theorem DitheredMIMOMACCode.userPower₁_fixDither_congr {r t₁ t₂ n : ℕ} {Ω₁ Ω₂ : Type*}
    (D : DitheredMIMOMACCode r t₁ t₂ n Ω₁ Ω₂) (ω₁ : Ω₁) (ω₂ ω₂' : Ω₂) :
    (D.fixDither ω₁ ω₂).userPower₁ = (D.fixDither ω₁ ω₂').userPower₁ := by rfl

/-- `(D.fixDither ω₁ ω₂).userPower₂` is independent of `ω₁`. -/
public theorem DitheredMIMOMACCode.userPower₂_fixDither_congr {r t₁ t₂ n : ℕ} {Ω₁ Ω₂ : Type*}
    (D : DitheredMIMOMACCode r t₁ t₂ n Ω₁ Ω₂) (ω₁ ω₁' : Ω₁) (ω₂ : Ω₂) :
    (D.fixDither ω₁ ω₂).userPower₂ = (D.fixDither ω₁' ω₂).userPower₂ := by rfl

/-- Average block decoding error probability of `C` over uniform message pairs `(m₁, m₂)` and
additive white Gaussian block noise `awgnBlockMeasure r n`. -/
@[expose] public def MIMOMACCode.errorProb {r t₁ t₂ n : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ)
    (C : MIMOMACCode r t₁ t₂ n) : ℝ :=
  ((C.M₁ * C.M₂ : ℕ) : ℝ)⁻¹ * ∑ m : Fin C.M₁ × Fin C.M₂,
    (awgnBlockMeasure r n).real
      {z | C.dec (fun s ↦ mimoMACMean H₁ H₂ (C.enc₁ m.1) (C.enc₂ m.2) s + z s) ≠ m}

/-- Average block error probability is nonnegative. -/
public theorem MIMOMACCode.errorProb_nonneg {r t₁ t₂ n : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ)
    (C : MIMOMACCode r t₁ t₂ n) : 0 ≤ C.errorProb H₁ H₂ := by
  dsimp only [errorProb]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)

/-- Average block error probability never exceeds `1`. -/
public theorem MIMOMACCode.errorProb_le_one {r t₁ t₂ n : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ)
    (C : MIMOMACCode r t₁ t₂ n) : C.errorProb H₁ H₂ ≤ 1 := by
  dsimp only [errorProb]
  by_cases hM : C.M₁ * C.M₂ = 0
  · simp [hM]
  · have hpos : (0 : ℝ) < ((C.M₁ * C.M₂ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    have hsum : (∑ m : Fin C.M₁ × Fin C.M₂, (awgnBlockMeasure r n).real
        {z | C.dec (fun s ↦ mimoMACMean H₁ H₂ (C.enc₁ m.1) (C.enc₂ m.2) s + z s) ≠ m}) ≤
        ((C.M₁ * C.M₂ : ℕ) : ℝ) := by
      calc _ ≤ ∑ _m : Fin C.M₁ × Fin C.M₂, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦
            (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        _ = ((C.M₁ * C.M₂ : ℕ) : ℝ) := by simp
    exact (inv_mul_le_iff₀ hpos).mpr (by linarith)

/-- Operational achievability of a rate pair `(R₁, R₂)` (in nats per channel use) on the two-user
Gaussian MIMO MAC `(H₁, H₂)` under independent per-user block power constraints `(P₁, P₂)`. -/
@[expose] public def IsAchievableMIMOMACRatePair {r t₁ t₂ : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ)
    (P₁ P₂ R₁ R₂ : ℝ) : Prop :=
  ∀ ε > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, ∃ C : MIMOMACCode r t₁ t₂ n,
    0 < C.M₁ ∧ 0 < C.M₂ ∧ Measurable C.dec ∧
      C.userPower₁ ≤ P₁ ∧ C.userPower₂ ≤ P₂ ∧ C.errorProb H₁ H₂ ≤ ε ∧
      R₁ - ε ≤ Real.log C.M₁ / n ∧ R₂ - ε ≤ Real.log C.M₂ / n

/-- Operational achievability of a rate pair `(R₁, R₂)` in bits (base-2) per channel use on the
two-user Gaussian MIMO MAC `(H₁, H₂)` under independent per-user block power constraints
`(P₁, P₂)`. -/
@[expose] public def IsAchievableMIMOMACRatePairBits {r t₁ t₂ : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ)
    (P₁ P₂ R₁ R₂ : ℝ) : Prop :=
  ∀ ε > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, ∃ C : MIMOMACCode r t₁ t₂ n,
    0 < C.M₁ ∧ 0 < C.M₂ ∧ Measurable C.dec ∧
      C.userPower₁ ≤ P₁ ∧ C.userPower₂ ≤ P₂ ∧ C.errorProb H₁ H₂ ≤ ε ∧
      R₁ - ε ≤ Real.logb 2 C.M₁ / n ∧ R₂ - ε ≤ Real.logb 2 C.M₂ / n

/-- Equivalence between operational achievability in bits per channel use and in nats per channel
use via scaling rates by `Real.log 2`. -/
public theorem isAchievableMIMOMACRatePairBits_iff {r t₁ t₂ : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ)
    (P₁ P₂ R₁ R₂ : ℝ) :
    IsAchievableMIMOMACRatePairBits H₁ H₂ P₁ P₂ R₁ R₂ ↔
      IsAchievableMIMOMACRatePair H₁ H₂ P₁ P₂ (R₁ * Real.log 2) (R₂ * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · let ε' := min ε (ε / Real.log 2)
    obtain ⟨N₀, hN₀, hn⟩ := h ε' (lt_min hε (div_pos hε hlog2))
    refine ⟨N₀, hN₀, fun n hnge ↦ ?_⟩
    obtain ⟨C, hM₁, hM₂, hdec, hp₁, hp₂, herr, hr₁, hr₂⟩ := hn n hnge
    have hε'2 : ε' * Real.log 2 ≤ ε :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hlog2.le).trans_eq
        (div_mul_cancel₀ ε hlog2.ne')
    refine ⟨C, hM₁, hM₂, hdec, hp₁, hp₂, herr.trans (min_le_left _ _), ?_, ?_⟩
    · have hconv : Real.logb 2 C.M₁ / (n : ℝ) * Real.log 2 = Real.log C.M₁ / (n : ℝ) := by
        rw [Real.logb]; field_simp [hlog2.ne']
      have hm := mul_le_mul_of_nonneg_right hr₁ hlog2.le
      rw [hconv, sub_mul] at hm; linarith
    · have hconv : Real.logb 2 C.M₂ / (n : ℝ) * Real.log 2 = Real.log C.M₂ / (n : ℝ) := by
        rw [Real.logb]; field_simp [hlog2.ne']
      have hm := mul_le_mul_of_nonneg_right hr₂ hlog2.le
      rw [hconv, sub_mul] at hm; linarith
  · let ε' := min ε (ε * Real.log 2)
    obtain ⟨N₀, hN₀, hn⟩ := h ε' (lt_min hε (mul_pos hε hlog2))
    refine ⟨N₀, hN₀, fun n hnge ↦ ?_⟩
    obtain ⟨C, hM₁, hM₂, hdec, hp₁, hp₂, herr, hr₁, hr₂⟩ := hn n hnge
    have hε'2 : ε' / Real.log 2 ≤ ε := (div_le_iff₀ hlog2).mpr (min_le_right _ _)
    refine ⟨C, hM₁, hM₂, hdec, hp₁, hp₂, herr.trans (min_le_left _ _), ?_, ?_⟩
    · have hconv : (Real.log C.M₁ / (n : ℝ)) / Real.log 2 = Real.logb 2 C.M₁ / (n : ℝ) := by
        rw [Real.logb]; field_simp [hlog2.ne']
      have hd := div_le_div_of_nonneg_right hr₁ hlog2.le
      rw [hconv, sub_div, mul_div_cancel_right₀ _ hlog2.ne'] at hd; linarith
    · have hconv : (Real.log C.M₂ / (n : ℝ)) / Real.log 2 = Real.logb 2 C.M₂ / (n : ℝ) := by
        rw [Real.logb]; field_simp [hlog2.ne']
      have hd := div_le_div_of_nonneg_right hr₂ hlog2.le
      rw [hconv, sub_div, mul_div_cancel_right₀ _ hlog2.ne'] at hd; linarith

/-- Operational achievability in nats is monotone in `(P₁, P₂)` and downward-closed in
`(R₁, R₂)`. -/
public theorem IsAchievableMIMOMACRatePair.mono {r t₁ t₂ : ℕ}
    {H₁ : Matrix (Fin r) (Fin t₁) ℝ} {H₂ : Matrix (Fin r) (Fin t₂) ℝ}
    {P₁ P₁' P₂ P₂' R₁ R₁' R₂ R₂' : ℝ}
    (h : IsAchievableMIMOMACRatePair H₁ H₂ P₁ P₂ R₁ R₂)
    (hP₁ : P₁ ≤ P₁') (hP₂ : P₂ ≤ P₂') (hR₁ : R₁' ≤ R₁) (hR₂ : R₂' ≤ R₂) :
    IsAchievableMIMOMACRatePair H₁ H₂ P₁' P₂' R₁' R₂' := by
  intro ε hε
  obtain ⟨N₀, hN₀, hn⟩ := h ε hε
  refine ⟨N₀, hN₀, fun n hnge ↦ ?_⟩
  obtain ⟨C, hM₁, hM₂, hdec, hp₁, hp₂, herr, hr₁, hr₂⟩ := hn n hnge
  exact ⟨C, hM₁, hM₂, hdec, hp₁.trans hP₁, hp₂.trans hP₂, herr,
    (sub_le_sub_right hR₁ ε).trans hr₁, (sub_le_sub_right hR₂ ε).trans hr₂⟩

/-- Operational achievability in bits is monotone in `(P₁, P₂)` and downward-closed in
`(R₁, R₂)`. -/
public theorem IsAchievableMIMOMACRatePairBits.mono {r t₁ t₂ : ℕ}
    {H₁ : Matrix (Fin r) (Fin t₁) ℝ} {H₂ : Matrix (Fin r) (Fin t₂) ℝ}
    {P₁ P₁' P₂ P₂' R₁ R₁' R₂ R₂' : ℝ}
    (h : IsAchievableMIMOMACRatePairBits H₁ H₂ P₁ P₂ R₁ R₂)
    (hP₁ : P₁ ≤ P₁') (hP₂ : P₂ ≤ P₂') (hR₁ : R₁' ≤ R₁) (hR₂ : R₂' ≤ R₂) :
    IsAchievableMIMOMACRatePairBits H₁ H₂ P₁' P₂' R₁' R₂' := by
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  rw [isAchievableMIMOMACRatePairBits_iff] at h ⊢
  exact h.mono hP₁ hP₂ (mul_le_mul_of_nonneg_right hR₁ hlog2)
    (mul_le_mul_of_nonneg_right hR₂ hlog2)

/-- For `0 ≤ P₁` and `0 ≤ P₂`, the zero rate pair `(0, 0)` is operationally achievable in nats. -/
public theorem isAchievableMIMOMACRatePair_zero {r t₁ t₂ : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    IsAchievableMIMOMACRatePair H₁ H₂ P₁ P₂ 0 0 := by
  intro ε hε
  refine ⟨1, le_rfl, fun n _ ↦ ⟨⟨1, 1, 0, 0, fun _ ↦ (0, 0)⟩, Nat.zero_lt_one, Nat.zero_lt_one,
    measurable_const, ?_, ?_, ?_, by simp [hε.le], by simp [hε.le]⟩⟩
  · simp [MIMOMACCode.userPower₁, hP₁]
  · simp [MIMOMACCode.userPower₂, hP₂]
  · have herr0 : (⟨1, 1, 0, 0, fun _ ↦ (0, 0)⟩ : MIMOMACCode r t₁ t₂ n).errorProb H₁ H₂ = 0 := by
      dsimp only [MIMOMACCode.errorProb]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ ↦ ?_)
      rcases Subsingleton.elim m (0, 0) with rfl; simp
    rw [herr0]; exact hε.le

/-- For `0 ≤ P₁` and `0 ≤ P₂`, the zero rate pair `(0, 0)` is operationally achievable in bits. -/
public theorem isAchievableMIMOMACRatePairBits_zero {r t₁ t₂ : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    IsAchievableMIMOMACRatePairBits H₁ H₂ P₁ P₂ 0 0 := by
  rw [isAchievableMIMOMACRatePairBits_iff, zero_mul]
  exact isAchievableMIMOMACRatePair_zero H₁ H₂ hP₁ hP₂

/-- The set of operationally achievable rate pairs `(R₁, R₂)` in nats is closed in `ℝ × ℝ`. -/
public theorem isClosed_setOf_isAchievableMIMOMACRatePair {r t₁ t₂ : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ) (P₁ P₂ : ℝ) :
    IsClosed {R : ℝ × ℝ | IsAchievableMIMOMACRatePair H₁ H₂ P₁ P₂ R.1 R.2} := by
  rw [isClosed_iff_nhds]
  intro R hcl ε hε
  have hmem : (Set.Ioo (R.1 - ε / 2) (R.1 + ε / 2) ×ˢ Set.Ioo (R.2 - ε / 2) (R.2 + ε / 2)) ∈
      nhds R :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨R', ⟨⟨h1, _⟩, ⟨h2, _⟩⟩, hR'⟩ := hcl _ hmem
  obtain ⟨N₀, hN₀, hn⟩ := hR' (ε / 2) (half_pos hε)
  refine ⟨N₀, hN₀, fun n hnge ↦ ?_⟩
  obtain ⟨C, hM₁, hM₂, hdec, hp₁, hp₂, herr, hr₁, hr₂⟩ := hn n hnge
  exact ⟨C, hM₁, hM₂, hdec, hp₁, hp₂, herr.trans (by linarith), by linarith, by linarith⟩

/-- The set of operationally achievable rate pairs `(R₁, R₂)` in bits is closed in `ℝ × ℝ`. -/
public theorem isClosed_setOf_isAchievableMIMOMACRatePairBits {r t₁ t₂ : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ) (P₁ P₂ : ℝ) :
    IsClosed {R : ℝ × ℝ | IsAchievableMIMOMACRatePairBits H₁ H₂ P₁ P₂ R.1 R.2} := by
  have heq : {R : ℝ × ℝ | IsAchievableMIMOMACRatePairBits H₁ H₂ P₁ P₂ R.1 R.2} =
      (fun R : ℝ × ℝ ↦ (R.1 * Real.log 2, R.2 * Real.log 2)) ⁻¹'
        {R : ℝ × ℝ | IsAchievableMIMOMACRatePair H₁ H₂ P₁ P₂ R.1 R.2} := by
    ext R; exact isAchievableMIMOMACRatePairBits_iff H₁ H₂ P₁ P₂ R.1 R.2
  rw [heq]
  exact (isClosed_setOf_isAchievableMIMOMACRatePair H₁ H₂ P₁ P₂).preimage (by fun_prop)

private lemma exists_good_sublevel_set {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {P δ : ℝ} (hP : 0 < P)
    (hf_nn : ∀ ω, 0 ≤ f ω) (hint : Integrable f μ) (havg : ∫ ω, f ω ∂μ ≤ (1 - δ) * P) :
    ∃ B : Set Ω, MeasurableSet B ∧ (∀ ω ∈ B, f ω ≤ P) ∧ δ ≤ μ.real B := by
  let f' : Ω → ℝ := hint.aemeasurable.mk f
  have hf'_meas : Measurable f' := hint.aemeasurable.measurable_mk
  have hf_ae : f =ᵐ[μ] f' := hint.aemeasurable.ae_eq_mk
  let S : Set Ω := {ω | P < f' ω}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hf'_meas
  have hind_le : S.indicator (fun _ : Ω ↦ P) ≤ᵐ[μ] f := by
    filter_upwards [hf_ae] with ω hω
    by_cases hmem : ω ∈ S
    · simp only [Set.indicator_of_mem hmem]
      exact (show P < f' ω from hmem).le.trans_eq hω.symm
    · simp only [Set.indicator_of_notMem hmem]; exact hf_nn ω
  have hmarkov : μ.real S * P ≤ (1 - δ) * P := by
    have h1 := integral_mono_ae ((integrable_const P).indicator hS_meas) hint hind_le
    rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul] at h1
    exact h1.trans havg
  have hS_le : μ.real S ≤ 1 - δ := le_of_mul_le_mul_right hmarkov hP
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hf_ae)
  let B : Set Ω := Sᶜ \ N
  have hB_le : ∀ ω ∈ B, f ω ≤ P := fun ω ⟨hnotS, hnotN⟩ ↦
    (Classical.not_not.mp fun hne ↦ hnotN (hN_sub hne)).trans_le (not_lt.mp hnotS)
  have huniv_sub : (Set.univ : Set Ω) ⊆ S ∪ (N ∪ B) := fun ω _ ↦ by
    by_cases hωS : ω ∈ S
    · exact Or.inl hωS
    · by_cases hωN : ω ∈ N
      · exact Or.inr (Or.inl hωN)
      · exact Or.inr (Or.inr ⟨hωS, hωN⟩)
  have hN_real : μ.real N = 0 := by simp [Measure.real, hN_zero]
  have hcov : 1 ≤ μ.real S + (μ.real N + μ.real B) := by
    calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ ≤ μ.real (S ∪ (N ∪ B)) := measureReal_mono huniv_sub
      _ ≤ μ.real S + μ.real (N ∪ B) := measureReal_union_le S (N ∪ B)
      _ ≤ μ.real S + (μ.real N + μ.real B) := by gcongr; exact measureReal_union_le N B
  exact ⟨B, hS_meas.compl.diff hN_meas, hB_le, by linarith⟩

/-- **Shared-dither derandomization lemma**: if independent dither laws `μ₁` on `Ω₁` and `μ₂` on
`Ω₂` achieve expected per-user powers at most `(1 - δ₁) P₁` and `(1 - δ₂) P₂` and expected block
error probability at most `δ₁ * δ₂ * ε` (`0 < P₁`, `0 < P₂`, `0 < δ₁`, `0 < δ₂`, `0 ≤ ε`), then
there exists a deterministic dither pair `(ω₁, ω₂)` whose fixed-dither code simultaneously
satisfies both per-user power bounds `≤ P₁`, `≤ P₂` and average error probability `≤ ε`. -/
public theorem exists_fixDither_le {r t₁ t₂ n : ℕ} {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ)
    (D : DitheredMIMOMACCode r t₁ t₂ n Ω₁ Ω₂)
    {ω₁₀ : Ω₁} {ω₂₀ : Ω₂} {P₁ P₂ δ₁ δ₂ ε : ℝ}
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hε : 0 ≤ ε)
    (hint₁ : Integrable (fun ω₁ ↦ (D.fixDither ω₁ ω₂₀).userPower₁) μ₁)
    (hint₂ : Integrable (fun ω₂ ↦ (D.fixDither ω₁₀ ω₂).userPower₂) μ₂)
    (hinte : Integrable (fun ω : Ω₁ × Ω₂ ↦ (D.fixDither ω.1 ω.2).errorProb H₁ H₂)
      (μ₁.prod μ₂))
    (hp₁ : ∫ ω₁, (D.fixDither ω₁ ω₂₀).userPower₁ ∂μ₁ ≤ (1 - δ₁) * P₁)
    (hp₂ : ∫ ω₂, (D.fixDither ω₁₀ ω₂).userPower₂ ∂μ₂ ≤ (1 - δ₂) * P₂)
    (herr : ∫ ω : Ω₁ × Ω₂, (D.fixDither ω.1 ω.2).errorProb H₁ H₂ ∂(μ₁.prod μ₂) ≤
      δ₁ * δ₂ * ε) :
    ∃ ω₁ : Ω₁, ∃ ω₂ : Ω₂,
      (D.fixDither ω₁ ω₂).userPower₁ ≤ P₁ ∧
        (D.fixDither ω₁ ω₂).userPower₂ ≤ P₂ ∧
        (D.fixDither ω₁ ω₂).errorProb H₁ H₂ ≤ ε := by
  obtain ⟨B₁, hB₁_meas, hB₁_le, hB₁_mass⟩ := exists_good_sublevel_set μ₁ hP₁
    (fun ω₁ ↦ (D.fixDither ω₁ ω₂₀).userPower₁_nonneg) hint₁ hp₁
  obtain ⟨B₂, hB₂_meas, hB₂_le, hB₂_mass⟩ := exists_good_sublevel_set μ₂ hP₂
    (fun ω₂ ↦ (D.fixDither ω₁₀ ω₂).userPower₂_nonneg) hint₂ hp₂
  let G : Set (Ω₁ × Ω₂) := B₁ ×ˢ B₂
  have hG_meas : MeasurableSet G := hB₁_meas.prod hB₂_meas
  have hG_mass : δ₁ * δ₂ ≤ (μ₁.prod μ₂).real G := by
    have hprod : (μ₁.prod μ₂).real G = μ₁.real B₁ * μ₂.real B₂ := by
      rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul, Measure.real, Measure.real]
    rw [hprod]
    exact mul_le_mul hB₁_mass hB₂_mass hδ₂.le (hδ₁.le.trans hB₁_mass)
  have hG_pos : 0 < (μ₁.prod μ₂) G := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    have hreal0 : (μ₁.prod μ₂).real G = 0 := by simp [Measure.real, h0]
    have hprod_pos : 0 < δ₁ * δ₂ := mul_pos hδ₁ hδ₂
    linarith
  by_contra hnone
  push Not at hnone
  let e : Ω₁ × Ω₂ → ℝ := fun ω ↦ (D.fixDither ω.1 ω.2).errorProb H₁ H₂
  have hgt : ∀ ω ∈ G, 0 < e ω - ε := fun ω hω ↦
    sub_pos.mpr (hnone ω.1 ω.2
      ((D.userPower₁_fixDither_congr ω.1 ω.2 ω₂₀).trans_le (hB₁_le ω.1 hω.1))
      ((D.userPower₂_fixDither_congr ω.1 ω₁₀ ω.2).trans_le (hB₂_le ω.2 hω.2)))
  have hsupp : Function.support (fun ω ↦ e ω - ε) ∩ G = G :=
    Set.inter_eq_right.mpr fun ω hω ↦ (hgt ω hω).ne'
  have hnn_ae : 0 ≤ᵐ[(μ₁.prod μ₂).restrict G] fun ω ↦ e ω - ε :=
    (ae_restrict_iff' hG_meas).mpr (ae_of_all _ fun ω hω ↦ (hgt ω hω).le)
  have hint_sub : IntegrableOn (fun ω ↦ e ω - ε) G (μ₁.prod μ₂) :=
    (hinte.sub (integrable_const ε)).integrableOn
  have hdiff_pos : 0 < ∫ ω in G, (e ω - ε) ∂(μ₁.prod μ₂) :=
    (setIntegral_pos_iff_support_of_nonneg_ae hnn_ae hint_sub).mpr (hsupp.symm ▸ hG_pos)
  rw [integral_sub hinte.integrableOn (integrable_const ε).integrableOn,
    setIntegral_const, smul_eq_mul] at hdiff_pos
  have hset_le : ∫ ω in G, e ω ∂(μ₁.prod μ₂) ≤ ∫ ω, e ω ∂(μ₁.prod μ₂) :=
    setIntegral_le_integral hinte (ae_of_all _ fun ω ↦ (D.fixDither ω.1 ω.2).errorProb_nonneg H₁ H₂)
  have hmul_le : δ₁ * δ₂ * ε ≤ (μ₁.prod μ₂).real G * ε :=
    mul_le_mul_of_nonneg_right hG_mass hε
  linarith

/-- **Operational achievability from shared-dither ensembles**: if for every `ε > 0` there exist
power-backoff margins `δ₁, δ₂ > 0` and threshold `N₀ ≥ 1` such that every blocklength `n ≥ N₀`
admits a dithered code ensemble `D` with expected user powers `≤ (1 - δ₁) P₁` and `≤ (1 - δ₂) P₂`,
expected error `≤ δ₁ * δ₂ * ε`, and rates at least `R_l - ε`, then `(R₁, R₂)` is operationally
achievable by deterministic codes. -/
public theorem isAchievableMIMOMACRatePair_of_dithered.{u, v} {r t₁ t₂ : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ)
    {P₁ P₂ R₁ R₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hdith : ∀ ε > 0, ∃ δ₁ > 0, ∃ δ₂ > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
      ∃ (Ω₁ : Type u) (Ω₂ : Type v) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
        (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
        (_ : IsProbabilityMeasure μ₁) (_ : IsProbabilityMeasure μ₂)
        (ω₁₀ : Ω₁) (ω₂₀ : Ω₂) (D : DitheredMIMOMACCode r t₁ t₂ n Ω₁ Ω₂),
        0 < D.M₁ ∧ 0 < D.M₂ ∧ (∀ ω₁ ω₂, Measurable (D.fixDither ω₁ ω₂).dec) ∧
          Integrable (fun ω₁ ↦ (D.fixDither ω₁ ω₂₀).userPower₁) μ₁ ∧
          Integrable (fun ω₂ ↦ (D.fixDither ω₁₀ ω₂).userPower₂) μ₂ ∧
          Integrable (fun ω : Ω₁ × Ω₂ ↦ (D.fixDither ω.1 ω.2).errorProb H₁ H₂) (μ₁.prod μ₂) ∧
          ∫ ω₁, (D.fixDither ω₁ ω₂₀).userPower₁ ∂μ₁ ≤ (1 - δ₁) * P₁ ∧
          ∫ ω₂, (D.fixDither ω₁₀ ω₂).userPower₂ ∂μ₂ ≤ (1 - δ₂) * P₂ ∧
          ∫ ω : Ω₁ × Ω₂, (D.fixDither ω.1 ω.2).errorProb H₁ H₂ ∂(μ₁.prod μ₂) ≤
            δ₁ * δ₂ * ε ∧
          R₁ - ε ≤ Real.log D.M₁ / n ∧ R₂ - ε ≤ Real.log D.M₂ / n) :
    IsAchievableMIMOMACRatePair H₁ H₂ P₁ P₂ R₁ R₂ := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, δ₂, hδ₂, N₀, hN₀, hn⟩ := hdith ε hε
  refine ⟨N₀, hN₀, fun n hnge ↦ ?_⟩
  obtain ⟨Ω₁, Ω₂, _, _, μ₁, μ₂, _, _, ω₁₀, ω₂₀, D, hM₁, hM₂, hdec, hint₁, hint₂, hinte,
    hp₁, hp₂, herr, hr₁, hr₂⟩ := hn n hnge
  obtain ⟨ω₁, ω₂, hcp₁, hcp₂, hcerr⟩ :=
    exists_fixDither_le μ₁ μ₂ H₁ H₂ D hP₁ hP₂ hδ₁ hδ₂ hε.le hint₁ hint₂ hinte hp₁ hp₂ herr
  exact ⟨D.fixDither ω₁ ω₂, hM₁, hM₂, hdec ω₁ ω₂, hcp₁, hcp₂, hcerr, hr₁, hr₂⟩

/-! ### 2. PSD Trace Constraint Compactness, MIMO MAC Sum-Capacity & Attainment -/

/-- The positive-semidefinite trace ball `{K ∈ ℝ^{t × t} | K.PosSemidef ∧ K.trace ≤ P}` modeling
single-letter transmit covariance matrices under average power constraint `P`. -/
@[expose] public def psdTraceBall (t : ℕ) (P : ℝ) : Set (Matrix (Fin t) (Fin t) ℝ) :=
  {K | K.PosSemidef ∧ K.trace ≤ P}

@[simp, grind =] public theorem mem_psdTraceBall_iff {t : ℕ} {P : ℝ}
    {K : Matrix (Fin t) (Fin t) ℝ} :
    K ∈ psdTraceBall t P ↔ K.PosSemidef ∧ K.trace ≤ P := by exact Iff.rfl

public theorem zero_mem_psdTraceBall_iff {t : ℕ} {P : ℝ} :
    (0 : Matrix (Fin t) (Fin t) ℝ) ∈ psdTraceBall t P ↔ 0 ≤ P := by simp [Matrix.PosSemidef.zero]

/-- Monotonicity of `psdTraceBall t P` in the trace budget `P`. -/
public theorem psdTraceBall_mono {t : ℕ} {P₁ P₂ : ℝ} (hP : P₁ ≤ P₂) :
    psdTraceBall t P₁ ⊆ psdTraceBall t P₂ :=
  fun _ ⟨hK, htr⟩ ↦ ⟨hK, htr.trans hP⟩

/-- `psdTraceBall t P` is nonempty if and only if `0 ≤ P`. -/
@[simp, grind =]
public theorem psdTraceBall_nonempty_iff {t : ℕ} {P : ℝ} :
    (psdTraceBall t P).Nonempty ↔ 0 ≤ P :=
  ⟨fun ⟨_, hK, htr⟩ ↦ (Finset.sum_nonneg fun _ _ ↦ hK.diag_nonneg).trans htr,
    fun hP ↦ ⟨0, zero_mem_psdTraceBall_iff.mpr hP⟩⟩

/-- `psdTraceBall t P` is convex in `Matrix (Fin t) (Fin t) ℝ`. -/
public theorem convex_psdTraceBall (t : ℕ) (P : ℝ) : Convex ℝ (psdTraceBall t P) := by
  intro K₁ ⟨hK₁, htr₁⟩ K₂ ⟨hK₂, htr₂⟩ a b ha hb hab
  refine ⟨(hK₁.smul ha).add (hK₂.smul hb), ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  calc a * K₁.trace + b * K₂.trace ≤ a * P + b * P := by gcongr
    _ = (a + b) * P := by ring
    _ = P := by rw [hab, one_mul]

/-- Every entry of a real positive-semidefinite matrix is bounded in absolute value by its trace. -/
public theorem abs_apply_le_trace_of_posSemidef {t : ℕ} {K : Matrix (Fin t) (Fin t) ℝ}
    (hK : K.PosSemidef) (i j : Fin t) : |K i j| ≤ K.trace := by
  have hdiag : ∀ k : Fin t, ‖K k k‖ ≤ K.trace := fun k ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg hK.diag_nonneg]
    change K k k ≤ ∑ m : Fin t, K m m
    exact Finset.single_le_sum (fun m _ ↦ hK.diag_nonneg (i := m)) (Finset.mem_univ k)
  simpa only [Real.norm_eq_abs] using hK.norm_le_of_norm_apply_self_le hdiag i j

/-- Uniform entrywise bound `|K i j| ≤ P` on `psdTraceBall t P`. -/
public theorem abs_apply_le_of_mem_psdTraceBall {t : ℕ} {P : ℝ} {K : Matrix (Fin t) (Fin t) ℝ}
    (hK : K ∈ psdTraceBall t P) (i j : Fin t) : |K i j| ≤ P :=
  (abs_apply_le_trace_of_posSemidef hK.1 i j).trans hK.2

/-- `psdTraceBall t P` is closed in `Matrix (Fin t) (Fin t) ℝ`. -/
public theorem isClosed_psdTraceBall (t : ℕ) (P : ℝ) : IsClosed (psdTraceBall t P) := by
  have heq : psdTraceBall t P =
      ({K : Matrix (Fin t) (Fin t) ℝ | K.transpose = K} ∩
        ⋂ x : Fin t → ℝ, {K : Matrix (Fin t) (Fin t) ℝ | 0 ≤ star x ⬝ᵥ K.mulVec x}) ∩
      {K : Matrix (Fin t) (Fin t) ℝ | K.trace ≤ P} := by
    ext K
    simp only [psdTraceBall, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [heq]
  refine ((isClosed_eq continuous_id.matrix_transpose continuous_id).inter ?_).inter
    (isClosed_le continuous_id.matrix_trace continuous_const)
  refine isClosed_iInter fun x ↦ isClosed_le continuous_const ?_
  have hlin : (fun K : Matrix (Fin t) (Fin t) ℝ ↦ star x ⬝ᵥ K.mulVec x) =
      fun K ↦ ∑ a : Fin t, ∑ b : Fin t, star x a * K a b * x b := by
    funext K; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [hlin]; fun_prop

/-- `psdTraceBall t P` is compact in `Matrix (Fin t) (Fin t) ℝ`. -/
public theorem isCompact_psdTraceBall (t : ℕ) (P : ℝ) : IsCompact (psdTraceBall t P) :=
  (isCompact_univ_pi fun _ : Fin t ↦ isCompact_univ_pi fun _ : Fin t ↦ isCompact_Icc
    (a := -P) (b := P)).of_isClosed_subset (isClosed_psdTraceBall t P)
    fun _ hK i _ j _ ↦ abs_le.mp (abs_apply_le_of_mem_psdTraceBall hK i j)

/-- Single-letter Gaussian MIMO MAC sum-rate objective (in nats per channel use):
`(1 / 2) * log det(I_r + H₁ K₁ H₁ᵀ + H₂ K₂ H₂ᵀ)`. -/
@[expose] public def mimoMACSumObjective {r t₁ t₂ : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ)
    (K₁ : Matrix (Fin t₁) (Fin t₁) ℝ) (K₂ : Matrix (Fin t₂) (Fin t₂) ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + H₁ * K₁ * H₁.transpose + H₂ * K₂ * H₂.transpose).det

/-- Single-letter Gaussian MIMO MAC sum-rate objective in bits (base-2) per channel use. -/
@[expose] public def mimoMACSumObjectiveBits {r t₁ t₂ : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ)
    (K₁ : Matrix (Fin t₁) (Fin t₁) ℝ) (K₂ : Matrix (Fin t₂) (Fin t₂) ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 (1 + H₁ * K₁ * H₁.transpose + H₂ * K₂ * H₂.transpose).det

/-- Conversion between `mimoMACSumObjectiveBits` and `mimoMACSumObjective`. -/
public theorem mimoMACSumObjectiveBits_eq_div_log_two {r t₁ t₂ : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ)
    (K₁ : Matrix (Fin t₁) (Fin t₁) ℝ) (K₂ : Matrix (Fin t₂) (Fin t₂) ℝ) :
    mimoMACSumObjectiveBits H₁ H₂ K₁ K₂ = mimoMACSumObjective H₁ H₂ K₁ K₂ / Real.log 2 := by
  rw [mimoMACSumObjectiveBits, mimoMACSumObjective, Real.logb, mul_div_assoc]

@[simp, grind =] public theorem mimoMACSumObjective_zero {r t₁ t₂ : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ) :
    mimoMACSumObjective H₁ H₂ 0 0 = 0 := by simp [mimoMACSumObjective]

private lemma posSemidef_mimoMACCov_sum {r t₁ t₂ : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ)
    {K₁ : Matrix (Fin t₁) (Fin t₁) ℝ} {K₂ : Matrix (Fin t₂) (Fin t₂) ℝ}
    (hK₁ : K₁.PosSemidef) (hK₂ : K₂.PosSemidef) :
    (H₁ * K₁ * H₁.transpose + H₂ * K₂ * H₂.transpose).PosSemidef := by
  have h₁ : (H₁ * K₁ * H₁.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hK₁.mul_mul_conjTranspose_same H₁
  have h₂ : (H₂ * K₂ * H₂.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hK₂.mul_mul_conjTranspose_same H₂
  exact h₁.add h₂

/-- For positive-semidefinite input covariances `K₁` and `K₂`, the MIMO MAC output covariance
`1 + H₁ * K₁ * H₁.transpose + H₂ * K₂ * H₂.transpose` is strictly positive definite. -/
public theorem posDef_one_add_mimoMACCov {r t₁ t₂ : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ)
    {K₁ : Matrix (Fin t₁) (Fin t₁) ℝ} {K₂ : Matrix (Fin t₂) (Fin t₂) ℝ}
    (hK₁ : K₁.PosSemidef) (hK₂ : K₂.PosSemidef) :
    (1 + H₁ * K₁ * H₁.transpose + H₂ * K₂ * H₂.transpose).PosDef := by
  rw [add_assoc]
  exact Matrix.PosDef.one.add_posSemidef (posSemidef_mimoMACCov_sum H₁ H₂ hK₁ hK₂)

/-- For positive-semidefinite input covariances `K₁` and `K₂`,
`1 ≤ (1 + H₁ * K₁ * H₁.transpose + H₂ * K₂ * H₂.transpose).det`. -/
public theorem one_le_det_one_add_mimoMACCov {r t₁ t₂ : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ)
    {K₁ : Matrix (Fin t₁) (Fin t₁) ℝ} {K₂ : Matrix (Fin t₂) (Fin t₂) ℝ}
    (hK₁ : K₁.PosSemidef) (hK₂ : K₂.PosSemidef) :
    1 ≤ (1 + H₁ * K₁ * H₁.transpose + H₂ * K₂ * H₂.transpose).det := by
  rw [add_assoc]
  exact (posSemidef_mimoMACCov_sum H₁ H₂ hK₁ hK₂).one_le_det_one_add

/-- `mimoMACSumObjective H₁ H₂ K₁ K₂` is nonnegative for positive-semidefinite `K₁, K₂`. -/
public theorem mimoMACSumObjective_nonneg {r t₁ t₂ : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ)
    {K₁ : Matrix (Fin t₁) (Fin t₁) ℝ} {K₂ : Matrix (Fin t₂) (Fin t₂) ℝ}
    (hK₁ : K₁.PosSemidef) (hK₂ : K₂.PosSemidef) :
    0 ≤ mimoMACSumObjective H₁ H₂ K₁ K₂ :=
  mul_nonneg (by norm_num) (Real.log_nonneg (one_le_det_one_add_mimoMACCov H₁ H₂ hK₁ hK₂))

/-- Single-letter Gaussian MIMO MAC sum-capacity (in nats per channel use) under independent
per-user trace power constraints `(P₁, P₂)`. -/
@[expose] public def mimoMACSumCapacity {r t₁ t₂ : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ) (P₁ P₂ : ℝ) : ℝ :=
  sSup ((fun p : Matrix (Fin t₁) (Fin t₁) ℝ × Matrix (Fin t₂) (Fin t₂) ℝ ↦
    mimoMACSumObjective H₁ H₂ p.1 p.2) '' (psdTraceBall t₁ P₁ ×ˢ psdTraceBall t₂ P₂))

/-- Single-letter Gaussian MIMO MAC sum-capacity in bits (base-2) per channel use. -/
@[expose] public def mimoMACSumCapacityBits {r t₁ t₂ : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ) (P₁ P₂ : ℝ) : ℝ :=
  mimoMACSumCapacity H₁ H₂ P₁ P₂ / Real.log 2

private lemma isCompact_image_mimoMACSumObjective {r t₁ t₂ : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ) (P₁ P₂ : ℝ) :
    IsCompact ((fun p : Matrix (Fin t₁) (Fin t₁) ℝ × Matrix (Fin t₂) (Fin t₂) ℝ ↦
      mimoMACSumObjective H₁ H₂ p.1 p.2) '' (psdTraceBall t₁ P₁ ×ˢ psdTraceBall t₂ P₂)) := by
  have hdet_cont : Continuous (fun p : Matrix (Fin t₁) (Fin t₁) ℝ × Matrix (Fin t₂) (Fin t₂) ℝ ↦
      (1 + H₁ * p.1 * H₁.transpose + H₂ * p.2 * H₂.transpose).det) := by fun_prop
  refine ((isCompact_psdTraceBall t₁ P₁).prod (isCompact_psdTraceBall t₂ P₂)).image_of_continuousOn
    ?_
  refine ContinuousOn.const_mul (ContinuousOn.log hdet_cont.continuousOn ?_) _
  exact fun _ ⟨⟨hp₁, _⟩, ⟨hp₂, _⟩⟩ ↦
    (lt_of_lt_of_le zero_lt_one (one_le_det_one_add_mimoMACCov H₁ H₂ hp₁ hp₂)).ne'

/-- Every feasible covariance pair `(K₁, K₂) ∈ psdTraceBall t₁ P₁ × psdTraceBall t₂ P₂` has
objective at most `mimoMACSumCapacity H₁ H₂ P₁ P₂`. -/
public theorem mimoMACSumObjective_le_mimoMACSumCapacity {r t₁ t₂ : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ)
    {P₁ P₂ : ℝ} {K₁ : Matrix (Fin t₁) (Fin t₁) ℝ} {K₂ : Matrix (Fin t₂) (Fin t₂) ℝ}
    (hK₁ : K₁ ∈ psdTraceBall t₁ P₁) (hK₂ : K₂ ∈ psdTraceBall t₂ P₂) :
    mimoMACSumObjective H₁ H₂ K₁ K₂ ≤ mimoMACSumCapacity H₁ H₂ P₁ P₂ :=
  le_csSup (isCompact_image_mimoMACSumObjective H₁ H₂ P₁ P₂).bddAbove ⟨(K₁, K₂), ⟨hK₁, hK₂⟩, rfl⟩

/-- **Compact attainment of MIMO MAC sum-capacity**: for every `0 ≤ P₁` and `0 ≤ P₂`, there exist
PSD covariance matrices `K₁ ∈ psdTraceBall t₁ P₁` and `K₂ ∈ psdTraceBall t₂ P₂` attaining
`mimoMACSumCapacity H₁ H₂ P₁ P₂`. -/
public theorem exists_mem_psdTraceBall_mimoMACSumObjective_eq {r t₁ t₂ : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    ∃ K₁ ∈ psdTraceBall t₁ P₁, ∃ K₂ ∈ psdTraceBall t₂ P₂,
      mimoMACSumObjective H₁ H₂ K₁ K₂ = mimoMACSumCapacity H₁ H₂ P₁ P₂ := by
  have hne : ((fun p : Matrix (Fin t₁) (Fin t₁) ℝ × Matrix (Fin t₂) (Fin t₂) ℝ ↦
      mimoMACSumObjective H₁ H₂ p.1 p.2) ''
      (psdTraceBall t₁ P₁ ×ˢ psdTraceBall t₂ P₂)).Nonempty :=
    ⟨_, (0, 0), ⟨zero_mem_psdTraceBall_iff.mpr hP₁, zero_mem_psdTraceBall_iff.mpr hP₂⟩, rfl⟩
  obtain ⟨⟨K₁, K₂⟩, ⟨hK₁, hK₂⟩, heq⟩ :=
    (isCompact_image_mimoMACSumObjective H₁ H₂ P₁ P₂).sSup_mem hne
  exact ⟨K₁, hK₁, K₂, hK₂, heq⟩

/-- For `0 ≤ P₁` and `0 ≤ P₂`, `mimoMACSumCapacity H₁ H₂ P₁ P₂` is nonnegative. -/
public theorem mimoMACSumCapacity_nonneg {r t₁ t₂ : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) : 0 ≤ mimoMACSumCapacity H₁ H₂ P₁ P₂ := by
  simpa using mimoMACSumObjective_le_mimoMACSumCapacity H₁ H₂
    (zero_mem_psdTraceBall_iff.mpr hP₁) (zero_mem_psdTraceBall_iff.mpr hP₂)

/-- At zero power budgets `P₁ = P₂ = 0`, `mimoMACSumCapacity H₁ H₂ 0 0 = 0`. -/
@[simp, grind =]
public theorem mimoMACSumCapacity_zero {r t₁ t₂ : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ) :
    mimoMACSumCapacity H₁ H₂ 0 0 = 0 := by
  obtain ⟨K₁, ⟨hK₁, htr₁⟩, K₂, ⟨hK₂, htr₂⟩, heq⟩ :=
    exists_mem_psdTraceBall_mimoMACSumObjective_eq H₁ H₂ le_rfl le_rfl
  have hzero : ∀ {t : ℕ} {K : Matrix (Fin t) (Fin t) ℝ}, K.PosSemidef → K.trace ≤ 0 → K = 0 := by
    intro t K hK htr
    have hsum0 : ∑ i : Fin t, K i i = 0 :=
      le_antisymm htr (Finset.sum_nonneg fun _ _ ↦ hK.diag_nonneg)
    ext i j
    exact hK.eq_zero_of_apply_self_eq_zero_left
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ hK.diag_nonneg).mp hsum0 i (Finset.mem_univ i))
  rw [← heq, hzero hK₁ htr₁, hzero hK₂ htr₂, mimoMACSumObjective_zero]

/-- `mimoMACSumCapacity H₁ H₂ P₁ P₂` is monotone in `(P₁, P₂)` on `[0, ∞) × [0, ∞)`. -/
public theorem mimoMACSumCapacity_mono {r t₁ t₂ : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ)
    {P₁ P₁' P₂ P₂' : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hP₁' : P₁ ≤ P₁') (hP₂' : P₂ ≤ P₂') :
    mimoMACSumCapacity H₁ H₂ P₁ P₂ ≤ mimoMACSumCapacity H₁ H₂ P₁' P₂' := by
  obtain ⟨K₁, hK₁, K₂, hK₂, heq⟩ := exists_mem_psdTraceBall_mimoMACSumObjective_eq H₁ H₂ hP₁ hP₂
  rw [← heq]
  exact mimoMACSumObjective_le_mimoMACSumCapacity H₁ H₂
    (psdTraceBall_mono hP₁' hK₁) (psdTraceBall_mono hP₂' hK₂)

private lemma sqrt_mul_transpose_self {t : ℕ} {K : Matrix (Fin t) (Fin t) ℝ} (hK : K.PosSemidef) :
    CFC.sqrt K * (CFC.sqrt K).transpose = K := by
  have hs : (CFC.sqrt K).transpose = CFC.sqrt K := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian.eq
  rw [hs, CFC.sqrt_mul_sqrt_self K hK.nonneg]

/-- **Precoding-matrix maximization equivalence**: maximizing over covariance pairs in
`psdTraceBall t₁ P₁ × psdTraceBall t₂ P₂` coincides with maximizing over square precoding matrices
`B₁, B₂` satisfying `(B₁ * B₁.transpose).trace ≤ P₁` and `(B₂ * B₂.transpose).trace ≤ P₂`. -/
public theorem mimoMACSumCapacity_eq_sSup_precoding {r t₁ t₂ : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ) (P₁ P₂ : ℝ) :
    mimoMACSumCapacity H₁ H₂ P₁ P₂ =
      sSup ((fun p : Matrix (Fin t₁) (Fin t₁) ℝ × Matrix (Fin t₂) (Fin t₂) ℝ ↦
        mimoMACSumObjective H₁ H₂ (p.1 * p.1.transpose) (p.2 * p.2.transpose)) ''
          {p | (p.1 * p.1.transpose).trace ≤ P₁ ∧ (p.2 * p.2.transpose).trace ≤ P₂}) := by
  dsimp only [mimoMACSumCapacity]
  congr 1; ext v; refine ⟨?_, ?_⟩
  · rintro ⟨⟨K₁, K₂⟩, ⟨⟨hK₁, htr₁⟩, ⟨hK₂, htr₂⟩⟩, rfl⟩
    exact ⟨(CFC.sqrt K₁, CFC.sqrt K₂),
      ⟨by rwa [sqrt_mul_transpose_self hK₁], by rwa [sqrt_mul_transpose_self hK₂]⟩,
      by simp [sqrt_mul_transpose_self hK₁, sqrt_mul_transpose_self hK₂]⟩
  · rintro ⟨⟨B₁, B₂⟩, ⟨htr₁, htr₂⟩, rfl⟩
    have hpsd : ∀ {t : ℕ} (B : Matrix (Fin t) (Fin t) ℝ), (B * B.transpose).PosSemidef :=
      fun B ↦ by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_self_mul_conjTranspose B
    exact ⟨(B₁ * B₁.transpose, B₂ * B₂.transpose), ⟨⟨hpsd B₁, htr₁⟩, ⟨hpsd B₂, htr₂⟩⟩, rfl⟩

/-- Attainment of `mimoMACSumCapacity H₁ H₂ P₁ P₂` by square precoding matrices `B₁, B₂`
(`0 ≤ P₁`, `0 ≤ P₂`). -/
public theorem exists_precoding_mimoMACSumObjective_eq {r t₁ t₂ : ℕ}
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    ∃ (B₁ : Matrix (Fin t₁) (Fin t₁) ℝ) (B₂ : Matrix (Fin t₂) (Fin t₂) ℝ),
      (B₁ * B₁.transpose).trace ≤ P₁ ∧ (B₂ * B₂.transpose).trace ≤ P₂ ∧
        mimoMACSumObjective H₁ H₂ (B₁ * B₁.transpose) (B₂ * B₂.transpose) =
          mimoMACSumCapacity H₁ H₂ P₁ P₂ := by
  obtain ⟨K₁, ⟨hK₁, htr₁⟩, K₂, ⟨hK₂, htr₂⟩, heq⟩ :=
    exists_mem_psdTraceBall_mimoMACSumObjective_eq H₁ H₂ hP₁ hP₂
  exact ⟨CFC.sqrt K₁, CFC.sqrt K₂,
    (congrArg Matrix.trace (sqrt_mul_transpose_self hK₁)).trans_le htr₁,
    (congrArg Matrix.trace (sqrt_mul_transpose_self hK₂)).trans_le htr₂,
    by rw [sqrt_mul_transpose_self hK₁, sqrt_mul_transpose_self hK₂, heq]⟩

/-! ### 3. Shannon–Fano MIMO MAC Sum-Capacity Converse -/

/-- **Concavity of `log det` across `n` positive-definite matrices**: for `1 ≤ n` and any family
`S : Fin n → Matrix (Fin r) (Fin r) ℝ` of positive-definite matrices, the time-averaged matrix
`Sbar := (n : ℝ)⁻¹ • ∑ s, S s` is positive definite and satisfies
`∑ s, Real.log (S s).det ≤ n * Real.log Sbar.det`. -/
public theorem sum_log_det_le_mul_log_det_smul_sum {r n : ℕ} (hn : 1 ≤ n)
    {S : Fin n → Matrix (Fin r) (Fin r) ℝ} (hS : ∀ s, (S s).PosDef) :
    ((n : ℝ)⁻¹ • ∑ s : Fin n, S s).PosDef ∧
      ∑ s : Fin n, Real.log (S s).det ≤
        (n : ℝ) * Real.log ((n : ℝ)⁻¹ • ∑ s : Fin n, S s).det := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let s0 : Fin n := ⟨0, by omega⟩
  have hsum_pd : (∑ s : Fin n, S s).PosDef := by
    have hrest : (∑ s ∈ Finset.univ.erase s0, S s).PosSemidef :=
      Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb)
        Matrix.PosSemidef.zero fun s _ ↦ (hS s).posSemidef
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s0)]
    exact (hS s0).add_posSemidef hrest
  let Sbar : Matrix (Fin r) (Fin r) ℝ := (n : ℝ)⁻¹ • ∑ s : Fin n, S s
  have hSbar_pd : Sbar.PosDef := hsum_pd.smul (inv_pos.mpr hn_pos)
  refine ⟨hSbar_pd, ?_⟩
  have hpt : ∀ s : Fin n,
      Real.log (S s).det ≤ Real.log Sbar.det + (Sbar⁻¹ * S s).trace - (r : ℝ) := fun s ↦ by
    have hkl_nn : 0 ≤ (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin r)) (S s))
        (multivariateGaussian 0 Sbar)).toReal := ENNReal.toReal_nonneg
    rw [toReal_klDiv_multivariateGaussian_same_mean 0 (hS s) hSbar_pd, Fintype.card_fin,
      Real.log_div hSbar_pd.det_pos.ne' (hS s).det_pos.ne'] at hkl_nn
    linarith
  have hsum_le := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ hpt s
  have hsum_S : ∑ s : Fin n, S s = (n : ℝ) • Sbar := by
    dsimp [Sbar]; rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
  have htr_sum : ∑ s : Fin n, (Sbar⁻¹ * S s).trace = (n : ℝ) * (r : ℝ) := by
    rw [← Matrix.trace_sum, ← Matrix.mul_sum, hsum_S, Matrix.mul_smul,
      Matrix.nonsing_inv_mul Sbar (isUnit_iff_ne_zero.mpr hSbar_pd.det_pos.ne'),
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, htr_sum] at hsum_le
  linarith

private def vecOuter {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ v i * v j

private lemma vecOuter_posSemidef {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (vecOuter v).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by ext i j; simp [vecOuter, mul_comm],
    fun x ↦ ?_⟩
  have hdot : star x ⬝ᵥ (vecOuter v).mulVec x = (∑ i : Fin d, x i * v i) ^ 2 := by
    simp only [vecOuter, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.star_apply,
      RCLike.star_def, conj_trivial, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdot]; exact sq_nonneg _

private lemma vecOuter_trace {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (vecOuter v).trace = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [vecOuter, Matrix.trace, sq]

private lemma mul_vecOuter_mul_transpose {r t : ℕ} (H : Matrix (Fin r) (Fin t) ℝ)
    (v : EuclideanSpace ℝ (Fin t)) :
    H * vecOuter v * H.transpose = vecOuter (H.toEuclideanLin v) := by
  ext i j
  have hv : ∀ k : Fin r, (H.toEuclideanLin v) k = ∑ a : Fin t, H k a * v a := fun k ↦ by
    simpa only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using
      congrFun (Matrix.ofLp_toLpLin (p := 2) (q := 2) H v) k
  simp only [vecOuter, Matrix.of_apply, hv, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inner_toEuclideanLin_eq_trace_mul_vecOuter {r : ℕ}
    (A : Matrix (Fin r) (Fin r) ℝ) (u : EuclideanSpace ℝ (Fin r)) :
    ⟪u, A.toEuclideanLin u⟫ = (A * vecOuter u).trace := by
  have hu : ∀ i : Fin r, (A.toEuclideanLin u) i = ∑ j : Fin r, A i j * u j := fun i ↦ by
    simpa only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using
      congrFun (Matrix.ofLp_toLpLin (p := 2) (q := 2) A u) i
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, vecOuter, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (A.toEuclideanLin u) i * u i = _
  rw [hu i, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma centered_empCov_posSemidef_and_trace_le {M t : ℕ} (hM : 0 < M)
    (f : Fin M → EuclideanSpace ℝ (Fin t)) :
    let μ : EuclideanSpace ℝ (Fin t) := (M : ℝ)⁻¹ • ∑ m : Fin M, f m
    let K : Matrix (Fin t) (Fin t) ℝ := (M : ℝ)⁻¹ • ∑ m : Fin M, vecOuter (f m - μ)
    K.PosSemidef ∧ (∑ m : Fin M, (f m - μ)) = 0 ∧
      K.trace ≤ (M : ℝ)⁻¹ * ∑ m : Fin M, ‖f m‖ ^ 2 := by
  intro μ K
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hK_psd : K.PosSemidef :=
    (Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb)
      Matrix.PosSemidef.zero fun _ _ ↦ vecOuter_posSemidef _).smul (inv_pos.mpr hM_pos).le
  have hsum_f : ∑ m : Fin M, f m = (M : ℝ) • μ := by
    dsimp [μ]; rw [smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul]
  have hsum_sub : ∑ m : Fin M, (f m - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, hsum_f, sub_self]
  refine ⟨hK_psd, hsum_sub, ?_⟩
  have htr : K.trace = (M : ℝ)⁻¹ * ∑ m : Fin M, ‖f m - μ‖ ^ 2 := by
    simp [K, Matrix.trace_smul, Matrix.trace_sum, vecOuter_trace]
  rw [htr]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hM_pos).le
  have hinner : ∑ m : Fin M, ⟪f m, μ⟫ = (M : ℝ) * ‖μ‖ ^ 2 := by
    rw [← sum_inner, hsum_f, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
  have hsum_norm : ∑ m : Fin M, ‖f m - μ‖ ^ 2 = (∑ m : Fin M, ‖f m‖ ^ 2) - (M : ℝ) * ‖μ‖ ^ 2 := by
    simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum_norm]; nlinarith [sq_nonneg ‖μ‖]

private lemma empAvgCov_mem_psdTraceBall {M t n : ℕ} (hn : 1 ≤ n) (hM : 0 < M)
    (enc : Fin M → Fin n → EuclideanSpace ℝ (Fin t)) {P : ℝ}
    (hp : (n : ℝ)⁻¹ * (M : ℝ)⁻¹ * ∑ m : Fin M, ∑ s : Fin n, ‖enc m s‖ ^ 2 ≤ P) :
    ((n : ℝ)⁻¹ • ∑ s : Fin n, (M : ℝ)⁻¹ • ∑ m : Fin M,
      vecOuter (enc m s - (M : ℝ)⁻¹ • ∑ m' : Fin M, enc m' s)) ∈ psdTraceBall t P := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine ⟨(Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb)
    Matrix.PosSemidef.zero fun s _ ↦
      (centered_empCov_posSemidef_and_trace_le hM (fun m ↦ enc m s)).1).smul
    (inv_pos.mpr hn_pos).le, ?_⟩
  refine le_trans ?_ hp
  rw [Finset.sum_comm, mul_assoc, Finset.mul_sum]
  simp only [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ by
    have h := (centered_empCov_posSemidef_and_trace_le hM (fun m ↦ enc m s)).2.2
    rwa [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul] at h) (inv_pos.mpr hn_pos).le

private lemma avg_vecOuter_mimoMACMean_eq {r t₁ t₂ M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ)
    (f₁ : Fin M₁ → EuclideanSpace ℝ (Fin t₁)) (f₂ : Fin M₂ → EuclideanSpace ℝ (Fin t₂)) :
    let μ₁ : EuclideanSpace ℝ (Fin t₁) := (M₁ : ℝ)⁻¹ • ∑ m₁ : Fin M₁, f₁ m₁
    let μ₂ : EuclideanSpace ℝ (Fin t₂) := (M₂ : ℝ)⁻¹ • ∑ m₂ : Fin M₂, f₂ m₂
    let K₁ : Matrix (Fin t₁) (Fin t₁) ℝ := (M₁ : ℝ)⁻¹ • ∑ m₁ : Fin M₁, vecOuter (f₁ m₁ - μ₁)
    let K₂ : Matrix (Fin t₂) (Fin t₂) ℝ := (M₂ : ℝ)⁻¹ • ∑ m₂ : Fin M₂, vecOuter (f₂ m₂ - μ₂)
    let mY : EuclideanSpace ℝ (Fin r) := H₁.toEuclideanLin μ₁ + H₂.toEuclideanLin μ₂
    ((M₁ * M₂ : ℕ) : ℝ)⁻¹ • ∑ m : Fin M₁ × Fin M₂,
        vecOuter (mY - (H₁.toEuclideanLin (f₁ m.1) + H₂.toEuclideanLin (f₂ m.2))) =
      H₁ * K₁ * H₁.transpose + H₂ * K₂ * H₂.transpose := by
  intro μ₁ μ₂ K₁ K₂ mY
  have hM₁_ne : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM₁.ne'
  have hM₂_ne : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM₂.ne'
  obtain ⟨_, hsum₁, _⟩ := centered_empCov_posSemidef_and_trace_le hM₁ f₁
  obtain ⟨_, hsum₂, _⟩ := centered_empCov_posSemidef_and_trace_le hM₂ f₂
  let u₁ : Fin M₁ → EuclideanSpace ℝ (Fin r) := fun m₁ ↦ H₁.toEuclideanLin (f₁ m₁ - μ₁)
  let u₂ : Fin M₂ → EuclideanSpace ℝ (Fin r) := fun m₂ ↦ H₂.toEuclideanLin (f₂ m₂ - μ₂)
  have hu₁_sum : ∀ i : Fin r, ∑ m₁ : Fin M₁, (u₁ m₁) i = 0 := fun i ↦ by
    have h0 : ∑ m₁ : Fin M₁, u₁ m₁ = 0 := by dsimp [u₁]; rw [← map_sum, hsum₁, map_zero]
    have hi : (∑ m₁ : Fin M₁, u₁ m₁).ofLp i = ∑ m₁ : Fin M₁, (u₁ m₁).ofLp i := by
      simp [Finset.sum_apply]
    simpa [h0] using hi.symm
  have hu₂_sum : ∀ i : Fin r, ∑ m₂ : Fin M₂, (u₂ m₂) i = 0 := fun i ↦ by
    have h0 : ∑ m₂ : Fin M₂, u₂ m₂ = 0 := by dsimp [u₂]; rw [← map_sum, hsum₂, map_zero]
    have hi : (∑ m₂ : Fin M₂, u₂ m₂).ofLp i = ∑ m₂ : Fin M₂, (u₂ m₂).ofLp i := by
      simp [Finset.sum_apply]
    simpa [h0] using hi.symm
  have hdiff : ∀ (m₁ : Fin M₁) (m₂ : Fin M₂),
      mY - (H₁.toEuclideanLin (f₁ m₁) + H₂.toEuclideanLin (f₂ m₂)) = -(u₁ m₁ + u₂ m₂) := by
    intro m₁ m₂; dsimp [mY, u₁, u₂]; rw [map_sub, map_sub]; abel
  have hHK₁ : H₁ * K₁ * H₁.transpose = (M₁ : ℝ)⁻¹ • ∑ m₁ : Fin M₁, vecOuter (u₁ m₁) := by
    dsimp [K₁, u₁]; rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    simp_rw [mul_vecOuter_mul_transpose]
  have hHK₂ : H₂ * K₂ * H₂.transpose = (M₂ : ℝ)⁻¹ • ∑ m₂ : Fin M₂, vecOuter (u₂ m₂) := by
    dsimp [K₂, u₂]; rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    simp_rw [mul_vecOuter_mul_transpose]
  rw [hHK₁, hHK₂]
  ext i j
  rw [Fintype.sum_prod_type]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, hdiff, vecOuter,
    Matrix.of_apply, PiLp.neg_apply, PiLp.add_apply, smul_eq_mul, Nat.cast_mul, mul_inv_rev]
  have hexp : ∀ (m₁ : Fin M₁) (m₂ : Fin M₂),
      (-((u₁ m₁) i + (u₂ m₂) i)) * (-((u₁ m₁) j + (u₂ m₂) j)) =
        (u₁ m₁) i * (u₁ m₁) j + (u₂ m₂) i * (u₂ m₂) j +
          (u₁ m₁) i * (u₂ m₂) j + (u₂ m₂) i * (u₁ m₁) j := fun _ _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have hcross₁ : ∑ x : Fin M₁, ∑ y : Fin M₂, (u₁ x) i * (u₂ y) j = 0 := by
    simp_rw [← Finset.mul_sum, hu₂_sum j, mul_zero, Finset.sum_const_zero]
  have hcross₂ : ∑ x : Fin M₁, ∑ y : Fin M₂, (u₂ y) i * (u₁ x) j = 0 := by
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hu₁_sum j, mul_zero, Finset.sum_const_zero]
  rw [hcross₁, hcross₂, add_zero, add_zero]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]; field_simp [hM₁_ne, hM₂_ne]

/-- **Finite-blocklength Shannon–Fano MIMO MAC sum-capacity converse**: for any deterministic
blocklength-`n` (`1 ≤ n`) code `C : MIMOMACCode r t₁ t₂ n` with `0 < C.M₁`, `0 < C.M₂`, measurable
decoder `C.dec`, and per-user powers at most `P₁, P₂` (`0 ≤ P₁`, `0 ≤ P₂`),
`(1 - C.errorProb H₁ H₂) * ((Real.log C.M₁ + Real.log C.M₂) / n) - Real.log 2 / n ≤
mimoMACSumCapacity H₁ H₂ P₁ P₂`. -/
public theorem mimoMAC_fano_converse_bound {r t₁ t₂ n : ℕ} (hn : 1 ≤ n)
    (H₁ : Matrix (Fin r) (Fin t₁) ℝ) (H₂ : Matrix (Fin r) (Fin t₂) ℝ)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (C : MIMOMACCode r t₁ t₂ n) (hM₁ : 0 < C.M₁) (hM₂ : 0 < C.M₂)
    (hdec : Measurable C.dec) (hp₁ : C.userPower₁ ≤ P₁) (hp₂ : C.userPower₂ ≤ P₂) :
    (1 - C.errorProb H₁ H₂) * ((Real.log C.M₁ + Real.log C.M₂) / n) - Real.log 2 / n ≤
      mimoMACSumCapacity H₁ H₂ P₁ P₂ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  by_cases hcard1 : C.M₁ * C.M₂ < 2
  · have hprod1 : C.M₁ * C.M₂ = 1 := by have := Nat.mul_pos hM₁ hM₂; omega
    have h1 : C.M₁ = 1 := by nlinarith
    have h2 : C.M₂ = 1 := by nlinarith
    have hlog2_nn : 0 ≤ Real.log 2 / (n : ℝ) := div_nonneg (Real.log_nonneg (by norm_num)) hn_pos.le
    have hcap_nn : 0 ≤ mimoMACSumCapacity H₁ H₂ P₁ P₂ := mimoMACSumCapacity_nonneg H₁ H₂ hP₁ hP₂
    simp only [h1, h2, Nat.cast_one, Real.log_one, add_zero, zero_div, mul_zero, zero_sub]
    linarith
  have hcard2 : 2 ≤ C.M₁ * C.M₂ := not_lt.mp hcard1
  let α := Fin C.M₁ × Fin C.M₂
  let β := Fin n → EuclideanSpace ℝ (Fin r)
  have hne₁ : Nonempty (Fin C.M₁) := Fin.pos_iff_nonempty.mp hM₁
  have hne₂ : Nonempty (Fin C.M₂) := Fin.pos_iff_nonempty.mp hM₂
  have hcard_α : Fintype.card α = C.M₁ * C.M₂ := by simp [α]
  have hcard_ge2 : 2 ≤ Fintype.card α := hcard_α ▸ hcard2
  let μW : Measure α := (PMF.uniformFintype α).toMeasure
  let κ_fn : α → Measure β := fun m ↦ Measure.pi fun s : Fin n ↦
    multivariateGaussian (mimoMACMean H₁ H₂ (C.enc₁ m.1) (C.enc₂ m.2) s) 1
  let κ : Kernel α β := Kernel.ofFunOfCountable κ_fn
  have hκ_apply : ∀ m : α, κ m = κ_fn m := fun _ ↦ rfl
  have hκ_markov : IsMarkovKernel κ := ⟨fun m ↦ by rw [hκ_apply]; infer_instance⟩
  let ρ : Measure (α × β) := μW ⊗ₘ κ
  have hρ_fst : ρ.fst = μW := Measure.fst_compProd μW κ
  have hμW_sing : ∀ m : α, μW {m} = ((C.M₁ * C.M₂ : ℕ) : ℝ≥0∞)⁻¹ := fun m ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton m),
      PMF.uniformFintype_apply, hcard_α, Nat.cast_mul]
  -- 1. Identify average error event under `ρ` with `C.errorProb H₁ H₂`.
  have herr_eq : ρ.real {ω : α × β | C.dec ω.2 ≠ ω.1} = C.errorProb H₁ H₂ := by
    let E : Set (α × β) := {ω | C.dec ω.2 ≠ ω.1}
    have hE_meas : MeasurableSet E :=
      (MeasurableSet.of_discrete (s := {p : α × α | p.1 ≠ p.2})).preimage
        ((hdec.comp measurable_snd).prodMk measurable_fst)
    have hcomp : ρ E = ∑ m : α, μW {m} * κ_fn m {y : β | C.dec y ≠ m} := by
      rw [Measure.compProd_apply hE_meas, lintegral_fintype]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [hκ_apply, mul_comm]; rfl
    have hshift : ∀ m : α, κ_fn m {y : β | C.dec y ≠ m} =
        (awgnBlockMeasure r n) {z : β | C.dec (fun s ↦
          mimoMACMean H₁ H₂ (C.enc₁ m.1) (C.enc₂ m.2) s + z s) ≠ m} := fun m ↦ by
      let sh : β → β := fun z s ↦ mimoMACMean H₁ H₂ (C.enc₁ m.1) (C.enc₂ m.2) s + z s
      have hsh_meas : Measurable sh := by fun_prop
      have hmap_eq : (awgnBlockMeasure r n).map sh = κ_fn m := by
        dsimp only [awgnBlockMeasure]
        refine (Measure.pi_map_pi (fun _ ↦ (by fun_prop : Measurable _).aemeasurable)).trans ?_
        congr 1; funext s
        simpa using TauCeti.Probability.map_add_smul_multivariateGaussian
          (0 : EuclideanSpace ℝ (Fin r)) Matrix.PosSemidef.one
          (mimoMACMean H₁ H₂ (C.enc₁ m.1) (C.enc₂ m.2) s) 1
      have hset_meas : MeasurableSet {y : β | C.dec y ≠ m} :=
        (measurableSet_singleton m).compl.preimage hdec
      rw [← hmap_eq, Measure.map_apply hsh_meas hset_meas]
      rfl
    simp_rw [hshift, hμW_sing, ← Finset.mul_sum] at hcomp
    rw [Measure.real, show {ω : α × β | C.dec ω.2 ≠ ω.1} = E from rfl, hcomp,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    rfl
  -- 2. Empirical per-symbol means & covariances and time-averaged covariances.
  let μ₁ : Fin n → EuclideanSpace ℝ (Fin t₁) :=
    fun s ↦ (C.M₁ : ℝ)⁻¹ • ∑ m₁ : Fin C.M₁, C.enc₁ m₁ s
  let μ₂ : Fin n → EuclideanSpace ℝ (Fin t₂) :=
    fun s ↦ (C.M₂ : ℝ)⁻¹ • ∑ m₂ : Fin C.M₂, C.enc₂ m₂ s
  let K₁ : Fin n → Matrix (Fin t₁) (Fin t₁) ℝ :=
    fun s ↦ (C.M₁ : ℝ)⁻¹ • ∑ m₁ : Fin C.M₁, vecOuter (C.enc₁ m₁ s - μ₁ s)
  let K₂ : Fin n → Matrix (Fin t₂) (Fin t₂) ℝ :=
    fun s ↦ (C.M₂ : ℝ)⁻¹ • ∑ m₂ : Fin C.M₂, vecOuter (C.enc₂ m₂ s - μ₂ s)
  let Kbar₁ : Matrix (Fin t₁) (Fin t₁) ℝ := (n : ℝ)⁻¹ • ∑ s : Fin n, K₁ s
  let Kbar₂ : Matrix (Fin t₂) (Fin t₂) ℝ := (n : ℝ)⁻¹ • ∑ s : Fin n, K₂ s
  have hK₁_mem : Kbar₁ ∈ psdTraceBall t₁ P₁ := empAvgCov_mem_psdTraceBall hn hM₁ C.enc₁ hp₁
  have hK₂_mem : Kbar₂ ∈ psdTraceBall t₂ P₂ := empAvgCov_mem_psdTraceBall hn hM₂ C.enc₂ hp₂
  -- 3. Reference product Gaussian law `νY` with per-symbol mean `mY s` and covariance `Sbar`.
  let mY : Fin n → EuclideanSpace ℝ (Fin r) :=
    fun s ↦ H₁.toEuclideanLin (μ₁ s) + H₂.toEuclideanLin (μ₂ s)
  let S_s : Fin n → Matrix (Fin r) (Fin r) ℝ :=
    fun s ↦ 1 + H₁ * K₁ s * H₁.transpose + H₂ * K₂ s * H₂.transpose
  let Sbar : Matrix (Fin r) (Fin r) ℝ :=
    1 + H₁ * Kbar₁ * H₁.transpose + H₂ * Kbar₂ * H₂.transpose
  have hSbar_pd : Sbar.PosDef := posDef_one_add_mimoMACCov H₁ H₂ hK₁_mem.1 hK₂_mem.1
  let νY : Measure β := Measure.pi fun s : Fin n ↦ multivariateGaussian (mY s) Sbar
  have hkl_m : ∀ m : α, klDiv (κ_fn m) νY = ∑ s : Fin n,
      klDiv (multivariateGaussian (mimoMACMean H₁ H₂ (C.enc₁ m.1) (C.enc₂ m.2) s) 1)
        (multivariateGaussian (mY s) Sbar) := fun m ↦ by
    rw [klDiv_pi_eq_multiInfo_add_sum (κ_fn m) (fun s ↦ multivariateGaussian (mY s) Sbar),
      multiInfo_pi, zero_add]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [(measurePreserving_eval (fun s' : Fin n ↦
        multivariateGaussian (mimoMACMean H₁ H₂ (C.enc₁ m.1) (C.enc₂ m.2) s') 1) s).map_eq]
  have hkl_m_ne_top : ∀ m : α, klDiv (κ_fn m) νY ≠ ∞ := fun m ↦ by
    rw [hkl_m m]
    exact ENNReal.sum_ne_top.mpr fun _ _ ↦
      klDiv_multivariateGaussian_ne_top Matrix.PosDef.one hSbar_pd
  have hkl_joint_eq : klDiv ρ (ρ.fst.prod νY) =
      ((C.M₁ * C.M₂ : ℕ) : ℝ≥0∞)⁻¹ * ∑ m : α, klDiv (κ_fn m) νY := by
    rw [hρ_fst, ← Measure.compProd_const (μ := μW) (ν := νY), TauCeti.klDiv_compProd_right,
      lintegral_fintype]
    simp_rw [hκ_apply, Kernel.const_apply, mul_comm (klDiv _ _), hμW_sing, ← Finset.mul_sum]
  have hkl_joint_ne_top : klDiv ρ (ρ.fst.prod νY) ≠ ∞ := by
    rw [hkl_joint_eq]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr
      (Nat.cast_ne_zero.mpr (Nat.mul_pos hM₁ hM₂).ne'))
      (ENNReal.sum_ne_top.mpr fun m _ ↦ hkl_m_ne_top m)
  have hmi_le_kl : mutualInfo ρ ≤ klDiv ρ (ρ.fst.prod νY) := mutualInfo_le_klDiv_fst_prod ρ νY
  have hmi_ne_top : mutualInfo ρ ≠ ∞ := ne_top_of_le_ne_top hkl_joint_ne_top hmi_le_kl
  -- 4. Evaluate `(klDiv ρ (ρ.fst.prod νY)).toReal = n * mimoMACSumObjective H₁ H₂ Kbar₁ Kbar₂`.
  have hkl_toReal : (klDiv ρ (ρ.fst.prod νY)).toReal =
      (n : ℝ) * mimoMACSumObjective H₁ H₂ Kbar₁ Kbar₂ := by
    rw [hkl_joint_eq, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum fun m _ ↦ hkl_m_ne_top m]
    simp_rw [hkl_m]
    have hinner_toReal : ∀ m : α, (∑ s : Fin n,
        klDiv (multivariateGaussian (mimoMACMean H₁ H₂ (C.enc₁ m.1) (C.enc₂ m.2) s) 1)
          (multivariateGaussian (mY s) Sbar)).toReal =
        ∑ s : Fin n,
          (klDiv (multivariateGaussian (mimoMACMean H₁ H₂ (C.enc₁ m.1) (C.enc₂ m.2) s) 1)
            (multivariateGaussian (mY s) Sbar)).toReal := fun _ ↦
      ENNReal.toReal_sum fun _ _ ↦ klDiv_multivariateGaussian_ne_top Matrix.PosDef.one hSbar_pd
    simp_rw [hinner_toReal]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm_s : ∀ s : Fin n,
        ((C.M₁ * C.M₂ : ℕ) : ℝ)⁻¹ * ∑ m : α,
          (klDiv (multivariateGaussian (mimoMACMean H₁ H₂ (C.enc₁ m.1) (C.enc₂ m.2) s) 1)
            (multivariateGaussian (mY s) Sbar)).toReal =
          2⁻¹ * (Real.log Sbar.det - (r : ℝ) + (Sbar⁻¹ * S_s s).trace) := fun s ↦ by
      have hpt : ∀ m : α,
          (klDiv (multivariateGaussian (mimoMACMean H₁ H₂ (C.enc₁ m.1) (C.enc₂ m.2) s) 1)
            (multivariateGaussian (mY s) Sbar)).toReal =
          2⁻¹ * (Real.log Sbar.det - (r : ℝ) + (Sbar⁻¹).trace) +
            2⁻¹ * (Sbar⁻¹ * vecOuter (mY s -
              mimoMACMean H₁ H₂ (C.enc₁ m.1) (C.enc₂ m.2) s)).trace := fun m ↦ by
        rw [toReal_klDiv_multivariateGaussian _ _ Matrix.PosDef.one hSbar_pd,
          Matrix.det_one, div_one, Fintype.card_fin, Matrix.mul_one,
          inner_toEuclideanLin_eq_trace_mul_vecOuter]
        ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, hcard_α, nsmul_eq_mul]
      have havg_outer : ((C.M₁ * C.M₂ : ℕ) : ℝ)⁻¹ *
          ∑ m : α, (Sbar⁻¹ * vecOuter (mY s -
            mimoMACMean H₁ H₂ (C.enc₁ m.1) (C.enc₂ m.2) s)).trace =
          (Sbar⁻¹ * (H₁ * K₁ s * H₁.transpose + H₂ * K₂ s * H₂.transpose)).trace := by
        rw [← Matrix.trace_sum, ← Matrix.mul_sum, ← smul_eq_mul, ← Matrix.trace_smul,
          ← Matrix.mul_smul]
        congr 2
        exact avg_vecOuter_mimoMACMean_eq hM₁ hM₂ H₁ H₂ (fun m₁ ↦ C.enc₁ m₁ s)
          (fun m₂ ↦ C.enc₂ m₂ s)
      have hM_ne : ((C.M₁ * C.M₂ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hM₁ hM₂).ne'
      calc ((C.M₁ * C.M₂ : ℕ) : ℝ)⁻¹ * (2⁻¹ * (((C.M₁ * C.M₂ : ℕ) : ℝ) *
              (Real.log Sbar.det - (r : ℝ) + (Sbar⁻¹).trace)) +
              2⁻¹ * ∑ m : α, (Sbar⁻¹ * vecOuter (mY s -
                mimoMACMean H₁ H₂ (C.enc₁ m.1) (C.enc₂ m.2) s)).trace)
          = 2⁻¹ * (Real.log Sbar.det - (r : ℝ) + (Sbar⁻¹).trace) +
              2⁻¹ * (((C.M₁ * C.M₂ : ℕ) : ℝ)⁻¹ * ∑ m : α, (Sbar⁻¹ * vecOuter (mY s -
                mimoMACMean H₁ H₂ (C.enc₁ m.1) (C.enc₂ m.2) s)).trace) := by field_simp [hM_ne]
        _ = 2⁻¹ * (Real.log Sbar.det - (r : ℝ) + (Sbar⁻¹).trace +
              (Sbar⁻¹ * (H₁ * K₁ s * H₁.transpose + H₂ * K₂ s * H₂.transpose)).trace) := by
              rw [havg_outer]; ring
        _ = 2⁻¹ * (Real.log Sbar.det - (r : ℝ) + (Sbar⁻¹ * S_s s).trace) := by
              dsimp [S_s]
              rw [add_assoc 1, Matrix.mul_add Sbar⁻¹ 1, Matrix.mul_one, Matrix.trace_add]
              ring
    simp_rw [hterm_s, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_S : ∑ s : Fin n, S_s s = (n : ℝ) • Sbar := by
      have hsum_K₁ : ∑ s : Fin n, K₁ s = (n : ℝ) • Kbar₁ := by
        dsimp [Kbar₁]; rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
      have hsum_K₂ : ∑ s : Fin n, K₂ s = (n : ℝ) • Kbar₂ := by
        dsimp [Kbar₂]; rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
      dsimp [S_s, Sbar]
      simp_rw [Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum, hsum_K₁, hsum_K₂,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        Matrix.mul_smul, Matrix.smul_mul, smul_add]
    have htr_S : ∑ s : Fin n, (Sbar⁻¹ * S_s s).trace = (n : ℝ) * (r : ℝ) := by
      rw [← Matrix.trace_sum, ← Matrix.mul_sum, hsum_S, Matrix.mul_smul,
        Matrix.nonsing_inv_mul Sbar (isUnit_iff_ne_zero.mpr hSbar_pd.det_pos.ne'),
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    rw [htr_S, mimoMACSumObjective]; dsimp [Sbar]; ring
  -- 5. Apply data processing + Fano's inequality to `(Prod.fst, C.dec ∘ Prod.snd)` under `ρ`.
  let W : α × β → α := Prod.fst
  let Wh : α × β → α := C.dec ∘ Prod.snd
  have hW_ae : AEMeasurable W ρ := measurable_fst.aemeasurable
  have hWh_ae : AEMeasurable Wh ρ := (hdec.comp measurable_snd).aemeasurable
  have hdpi : mutualInfoRV W Wh ρ ≤ mutualInfo ρ := by
    have h1 := mutualInfoRV_comp_le (X := Prod.fst) (Y := Prod.snd) (P := ρ)
      (f := id) (g := C.dec) measurable_fst.aemeasurable measurable_snd.aemeasurable
      measurable_id hdec
    have hid : mutualInfoRV Prod.fst Prod.snd ρ = mutualInfo ρ := by
      rw [mutualInfoRV_def, show (ρ.map fun ω : α × β ↦ (ω.1, ω.2)) = ρ from Measure.map_id]
    exact h1.trans_eq hid
  have hdpi_real : (mutualInfoRV W Wh ρ).toReal ≤ (mutualInfo ρ).toReal :=
    ENNReal.toReal_mono hmi_ne_top hdpi
  have hHW : shannonEntropyRVReal W ρ = Real.log C.M₁ + Real.log C.M₂ := by
    have hunif : ∀ m : α, (ρ.map W) {m} = (Fintype.card α : ℝ≥0∞)⁻¹ := fun m ↦ by
      rw [show ρ.map W = ρ.fst from rfl, hρ_fst, hμW_sing m, hcard_α, Nat.cast_mul]
    rw [shannonEntropyRVReal_def, (shannonEntropyReal_eq_log_card_iff (ρ.map W)).2 hunif,
      hcard_α, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr hM₁.ne') (Nat.cast_ne_zero.mpr hM₂.ne')]
  have hfano := condEntropyRVReal_sub_log_two_le_mul_error hcard_ge2 hW_ae hWh_ae measurable_id
  have herr_wh : ρ.real {ω : α × β | id (Wh ω) ≠ W ω} = C.errorProb H₁ H₂ := herr_eq
  rw [herr_wh] at hfano
  have hlog_mono : Real.log ((Fintype.card α : ℝ) - 1) ≤ Real.log C.M₁ + Real.log C.M₂ := by
    have hge2_real : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hcard_ge2
    rw [← Real.log_mul (Nat.cast_ne_zero.mpr hM₁.ne') (Nat.cast_ne_zero.mpr hM₂.ne'),
      ← Nat.cast_mul, ← hcard_α]
    exact Real.log_le_log (by linarith) (by linarith)
  have hfano' : condEntropyRVReal W Wh ρ - Real.log 2 ≤
      C.errorProb H₁ H₂ * (Real.log C.M₁ + Real.log C.M₂) :=
    hfano.trans (mul_le_mul_of_nonneg_left hlog_mono (C.errorProb_nonneg H₁ H₂))
  have hmi_ent := toReal_mutualInfoRV_eq_sub_condEntropyRVReal hW_ae hWh_ae
  have hmi_real_le : (mutualInfo ρ).toReal ≤ (n : ℝ) * mimoMACSumCapacity H₁ H₂ P₁ P₂ := by
    calc (mutualInfo ρ).toReal ≤ (klDiv ρ (ρ.fst.prod νY)).toReal :=
          ENNReal.toReal_mono hkl_joint_ne_top hmi_le_kl
      _ = (n : ℝ) * mimoMACSumObjective H₁ H₂ Kbar₁ Kbar₂ := hkl_toReal
      _ ≤ (n : ℝ) * mimoMACSumCapacity H₁ H₂ P₁ P₂ :=
          mul_le_mul_of_nonneg_left
            (mimoMACSumObjective_le_mimoMACSumCapacity H₁ H₂ hK₁_mem hK₂_mem) hn_pos.le
  have hblock : (1 - C.errorProb H₁ H₂) * (Real.log C.M₁ + Real.log C.M₂) - Real.log 2 ≤
      (n : ℝ) * mimoMACSumCapacity H₁ H₂ P₁ P₂ := by linarith
  have hdiv := div_le_div_of_nonneg_right hblock hn_pos.le
  rwa [sub_div, mul_div_assoc, mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv

/-- **Asymptotic MIMO MAC sum-capacity converse (nats)**: every operationally achievable rate pair
`(R₁, R₂)` at power budgets `P₁, P₂ ≥ 0` satisfies `R₁ + R₂ ≤ mimoMACSumCapacity H₁ H₂ P₁ P₂`. -/
public theorem IsAchievableMIMOMACRatePair.add_le_mimoMACSumCapacity {r t₁ t₂ : ℕ}
    {H₁ : Matrix (Fin r) (Fin t₁) ℝ} {H₂ : Matrix (Fin r) (Fin t₂) ℝ}
    {P₁ P₂ R₁ R₂ : ℝ} (h : IsAchievableMIMOMACRatePair H₁ H₂ P₁ P₂ R₁ R₂)
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    R₁ + R₂ ≤ mimoMACSumCapacity H₁ H₂ P₁ P₂ := by
  by_cases hR : R₁ + R₂ ≤ 0
  · exact hR.trans (mimoMACSumCapacity_nonneg H₁ H₂ hP₁ hP₂)
  have hS_pos : 0 < R₁ + R₂ := not_le.mp hR
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let S := R₁ + R₂
  let ε := min (1 / 2 : ℝ) (η / (2 * (S + 2)))
  have hS2_pos : 0 < 2 * (S + 2) := by positivity
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hη hS2_pos)
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_S : ε * (S + 2) ≤ η / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity : 0 ≤ S + 2)).trans_eq
      (by field_simp [(by positivity : S + 2 ≠ 0)])
  obtain ⟨N₀, hN₀, hn⟩ := h ε hε_pos
  let n : ℕ := max N₀ (Nat.ceil (2 * Real.log 2 / η) + 1)
  have hn_ge_N₀ : n ≥ N₀ := le_max_left _ _
  have hn_ge_1 : 1 ≤ n := hN₀.trans hn_ge_N₀
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨C, hM₁, hM₂, hdec, hp₁, hp₂, herr, hr₁, hr₂⟩ := hn n hn_ge_N₀
  have hconverse := mimoMAC_fano_converse_bound hn_ge_1 H₁ H₂ hP₁ hP₂ C hM₁ hM₂ hdec hp₁ hp₂
  have hrate_sum : S - 2 * ε ≤ (Real.log C.M₁ + Real.log C.M₂) / (n : ℝ) := by
    rw [add_div]; dsimp [S]; linarith
  have hlog_nn : 0 ≤ (Real.log C.M₁ + Real.log C.M₂) / (n : ℝ) :=
    div_nonneg (add_nonneg (Real.log_nonneg (by exact_mod_cast hM₁))
      (Real.log_nonneg (by exact_mod_cast hM₂))) hn_pos.le
  have hmul₁ : (1 - ε) * (S - 2 * ε) ≤
      (1 - C.errorProb H₁ H₂) * ((Real.log C.M₁ + Real.log C.M₂) / (n : ℝ)) :=
    (mul_le_mul_of_nonneg_left hrate_sum (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hlog_nn)
  have hlog2_div : Real.log 2 / (n : ℝ) ≤ η / 2 := by
    have hn_gt : 2 * Real.log 2 / η ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans ((by exact_mod_cast Nat.le_succ _ :
        (Nat.ceil (2 * Real.log 2 / η) : ℝ) ≤ (Nat.ceil (2 * Real.log 2 / η) + 1 : ℕ)).trans
        (by exact_mod_cast le_max_right N₀ _))
    rw [div_le_iff₀ hn_pos]; linarith [(div_le_iff₀ hη).mp hn_gt]
  have hgap : S - (1 - ε) * (S - 2 * ε) ≤ ε * (S + 2) := by nlinarith [sq_nonneg ε]
  dsimp [S] at *; linarith

/-- **Asymptotic MIMO MAC sum-capacity converse (bits)**: every operationally achievable rate pair
`(R₁, R₂)` in bits per channel use at power budgets `P₁, P₂ ≥ 0` satisfies
`R₁ + R₂ ≤ mimoMACSumCapacityBits H₁ H₂ P₁ P₂`. -/
public theorem IsAchievableMIMOMACRatePairBits.add_le_mimoMACSumCapacityBits {r t₁ t₂ : ℕ}
    {H₁ : Matrix (Fin r) (Fin t₁) ℝ} {H₂ : Matrix (Fin r) (Fin t₂) ℝ}
    {P₁ P₂ R₁ R₂ : ℝ} (h : IsAchievableMIMOMACRatePairBits H₁ H₂ P₁ P₂ R₁ R₂)
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    R₁ + R₂ ≤ mimoMACSumCapacityBits H₁ H₂ P₁ P₂ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hle :=
    ((isAchievableMIMOMACRatePairBits_iff H₁ H₂ P₁ P₂ R₁ R₂).mp h).add_le_mimoMACSumCapacity
      hP₁ hP₂
  rw [← add_mul] at hle
  rwa [mimoMACSumCapacityBits, le_div_iff₀ hlog2]

/-- **Non-vacuous `2 × 2` MIMO MAC capacity, spatial-multiplexing, and converse witness**: on the
two-antenna channel `H₁ = I₂`, `H₂ = 2 I₂` at power budgets `P₁ = P₂ = 1`:
1. `mimoMACSumCapacity H₁ H₂ 1 1 = log (7 / 2) > 0`, strictly exceeding single-stream rank-1
   beamforming `K₀ = diag(1, 0)` (`(1 / 2) log 6 < log (7 / 2)`);
2. The operational rate region is nonempty (`IsAchievableMIMOMACRatePair H₁ H₂ 1 1 0 0`);
3. Any rate pair violating the sum-capacity bound (such as `(1, 1)`) is operationally unachievable
   (`¬ IsAchievableMIMOMACRatePair H₁ H₂ 1 1 1 1`). -/
private theorem exists_mimo_mac_two_by_two_witness :
    let H₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let H₂ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let K₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    0 < mimoMACSumCapacity H₁ H₂ 1 1 ∧
      K₀ ∈ psdTraceBall 2 1 ∧
      mimoMACSumObjective H₁ H₂ K₀ K₀ < mimoMACSumCapacity H₁ H₂ 1 1 ∧
      IsAchievableMIMOMACRatePair H₁ H₂ 1 1 0 0 ∧
      ¬ IsAchievableMIMOMACRatePair H₁ H₂ 1 1 1 1 := by
  intro H₁ H₂ K₀
  have hcap : mimoMACSumCapacity H₁ H₂ 1 1 = Real.log (7 / 2) := by
    let Kstar : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    have hKstar_mem : Kstar ∈ psdTraceBall 2 1 := ⟨Matrix.PosSemidef.one.smul (by norm_num), by
      simp [Kstar]⟩
    have hobj_star : mimoMACSumObjective H₁ H₂ Kstar Kstar = Real.log (7 / 2) := by
      have hcov : 1 + H₁ * Kstar * H₁.transpose + H₂ * Kstar * H₂.transpose =
          (7 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [H₁, H₂, Kstar] <;> norm_num
      rw [mimoMACSumObjective, hcov, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
        Real.log_pow]; ring
    refine le_antisymm ?_ (hobj_star ▸ mimoMACSumObjective_le_mimoMACSumCapacity H₁ H₂
      hKstar_mem hKstar_mem)
    obtain ⟨K₁, ⟨hK₁, htr₁⟩, K₂, ⟨hK₂, htr₂⟩, heq⟩ :=
      exists_mem_psdTraceBall_mimoMACSumObjective_eq H₁ H₂ zero_le_one zero_le_one
    rw [← heq, mimoMACSumObjective]
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1 + H₁ * K₁ * H₁.transpose + H₂ * K₂ * H₂.transpose
    have hM_pd : M.PosDef := posDef_one_add_mimoMACCov H₁ H₂ hK₁ hK₂
    have hM_eq : M = 1 + K₁ + (4 : ℝ) • K₂ := by dsimp [M, H₁, H₂]; simp [smul_smul]; norm_num
    have hM_tr : M.trace ≤ 7 := by
      rw [hM_eq, Matrix.trace_add, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin,
        Matrix.trace_smul, smul_eq_mul]
      push_cast; linarith
    have hM_det : M.det ≤ (7 / 2 : ℝ) ^ 2 := by
      have hamgm := hM_pd.posSemidef.det_le_trace_div_card_pow
      rw [Fintype.card_fin] at hamgm; push_cast at hamgm
      exact hamgm.trans (pow_le_pow_left₀
        (div_nonneg hM_pd.posSemidef.trace_nonneg (by norm_num)) (by linarith) 2)
    have hlog_le : Real.log M.det ≤ 2 * Real.log (7 / 2) :=
      (Real.log_le_log hM_pd.det_pos hM_det).trans_eq (by rw [Real.log_pow]; norm_num)
    linarith
  have hK₀_mem : K₀ ∈ psdTraceBall 2 1 :=
    ⟨Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
      by simp [K₀, Matrix.trace, Fin.sum_univ_two]⟩
  have hK₀_lt : mimoMACSumObjective H₁ H₂ K₀ K₀ < mimoMACSumCapacity H₁ H₂ 1 1 := by
    have hcov₀ : 1 + H₁ * K₀ * H₁.transpose + H₂ * K₀ * H₂.transpose = Matrix.diagonal ![6, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H₁, H₂, K₀]; norm_num
    have hdet₀ : (Matrix.diagonal (![6, 1] : Fin 2 → ℝ)).det = 6 := by
      simp [Matrix.det_diagonal, Fin.prod_univ_two]
    rw [hcap, mimoMACSumObjective, hcov₀, hdet₀]
    have hlt_sq : Real.log 6 < Real.log ((7 / 2 : ℝ) ^ 2) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at hlt_sq; linarith
  have hnot_ach : ¬ IsAchievableMIMOMACRatePair H₁ H₂ 1 1 1 1 := by
    intro hach
    have hle := hach.add_le_mimoMACSumCapacity zero_le_one zero_le_one
    rw [hcap] at hle
    have hexp1 : (2 : ℝ) < Real.exp 1 :=
      by linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
    have hsq : (2 : ℝ) * 2 < Real.exp 1 * Real.exp 1 :=
      mul_lt_mul hexp1 hexp1.le (by norm_num) (Real.exp_pos 1).le
    rw [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] at hsq
    have hlog_lt : Real.log (7 / 2) < 2 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)
    linarith
  exact ⟨hcap ▸ Real.log_pos (by norm_num), hK₀_mem, hK₀_lt,
    isAchievableMIMOMACRatePair_zero H₁ H₂ zero_le_one zero_le_one, hnot_ach⟩

end PaperLib.InformationTheory
end
