module

public import PaperLib.Analysis.Fourier.CircleDistribution.MeanFreeFourier

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Homogeneous Sobolev Seminorms and Functional Embeddings on the Circle

This module defines the homogeneous Sobolev membership predicate `AddCircle.MemHomogeneousSobolev`,
the squared seminorm `AddCircle.homogeneousSobolevSqNorm`, and the homogeneous Sobolev seminorm
`AddCircle.homogeneousSobolevNorm` on `AddCircle.Distribution T 𝕜` (`T > 0`, `[RCLike 𝕜]`,
$s \in \mathbb{R}$), and proves vector-space closure, regularity monotonicity, spectral-gap and
band-limited scaling, exact differentiation scaling, the $L^2(\mathbb{T}_T)$ Parseval identity,
the $L^1(\mathbb{T}_T) \hookrightarrow \dot{H}^{-s}(\mathbb{T}_T)$ ($s > 1/2$) embedding, and
membership of all smooth test functions under standard Lean axioms.

## Main declarations

* `AddCircle.MemHomogeneousSobolev`, `AddCircle.homogeneousSobolevSqNorm`,
  `AddCircle.homogeneousSobolevNorm`: homogeneous $\dot{H}^s(\mathbb{T}_T, \mathbb{K})$ membership
  and seminorms, with zero-mode invariance under `AddCircle.meanFreeProj` and
  `AddCircle.constDistribution`.
* `AddCircle.MemHomogeneousSobolev.add`, `AddCircle.MemHomogeneousSobolev.smul`,
  `AddCircle.homogeneousSobolevNorm_add_le`, `AddCircle.homogeneousSobolevNorm_le_of_le`:
  triangle inequality, homogeneity, and regularity monotonicity.
* `AddCircle.homogeneousSobolevNorm_le_rpow_mul_of_low_zero`,
  `AddCircle.homogeneousSobolevNorm_le_rpow_mul_of_high_zero`: spectral-gap and band-limited
  frequency scaling bounds.
* `AddCircle.MemHomogeneousSobolev.distribIteratedDeriv`,
  `AddCircle.homogeneousSobolevNorm_distribIteratedDeriv`: exact derivative regularity shift and
  norm scaling.
* `AddCircle.homogeneousSobolevSqNorm_zero_ofIntegrable`,
  `AddCircle.homogeneousSobolevNorm_le_L2_of_nonpos`, `AddCircle.summable_homWeight_neg`,
  `AddCircle.memHomogeneousSobolev_neg_of_integrable`,
  `AddCircle.homogeneousSobolevNorm_neg_of_integrable_le`,
  `AddCircle.SmoothMap.memHomogeneousSobolev`: $L^2$ Parseval identity,
  $L^1 \hookrightarrow \dot{H}^{-s}$ ($s > 1/2$), and smooth embeddings.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace AddCircle

/-! ### Private helpers -/

private theorem norm_rclikeMap {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    ‖RCLike.map 𝕜 ℂ z‖ = ‖z‖ := by
  rw [RCLike.map_apply]; exact RCLike.norm_to_complex z

private theorem tsum_mul_sq_le_sq_mul_sq {a b : ℤ → ℝ}
    (ha : Summable fun ξ ↦ a ξ ^ 2) (hb : Summable fun ξ ↦ b ξ ^ 2)
    (hab : Summable fun ξ ↦ a ξ * b ξ) :
    (∑' ξ : ℤ, a ξ * b ξ) ^ 2 ≤ (∑' ξ : ℤ, a ξ ^ 2) * ∑' ξ : ℤ, b ξ ^ 2 :=
  le_of_tendsto_of_tendsto (hab.hasSum.pow 2) (Tendsto.mul ha.hasSum hb.hasSum)
    (Eventually.of_forall fun s ↦ Finset.sum_mul_sq_le_sq_mul_sq s a b)

private theorem norm_fourier_apply_unit {T : ℝ} (m : ℤ) (z : AddCircle T) : ‖fourier m z‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

/-! ### Homogeneous Sobolev membership, seminorm, scaling, and differentiation -/

section HomogeneousSobolevSeminorm
variable {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)]

/-- Homogeneous Sobolev weight `|(ξ : ℝ)| ^ (2 * s)` for `ξ ≠ 0` and `0` for `ξ = 0`. -/
def homWeight (s : ℝ) (ξ : ℤ) : ℝ :=
  if ξ = 0 then 0 else |(ξ : ℝ)| ^ (2 * s)

@[simp] theorem homWeight_zero (s : ℝ) : homWeight s 0 = 0 := by simp [homWeight]

theorem homWeight_nonneg (s : ℝ) (ξ : ℤ) : 0 ≤ homWeight s ξ := by
  unfold homWeight; split_ifs <;> positivity

theorem homWeight_pos {s : ℝ} {ξ : ℤ} (hξ : ξ ≠ 0) : 0 < homWeight s ξ := by
  unfold homWeight; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hξ]
  exact Real.rpow_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hξ)) _

/-- Membership predicate for `u : Distribution T 𝕜` in the homogeneous Sobolev class
$\dot{H}^s(\mathbb{T}_T, \mathbb{K})$:
$\sum_{\xi \neq 0} |\xi|^{2s} |\widehat{u}(\xi)|^2 < \infty$. -/
def MemHomogeneousSobolev (s : ℝ) (u : Distribution T 𝕜) : Prop :=
  Summable fun ξ : ℤ ↦ homWeight s ξ * ‖distribFourierCoeffRCLike u ξ‖ ^ 2

theorem memHomogeneousSobolev_def (s : ℝ) (u : Distribution T 𝕜) :
    MemHomogeneousSobolev s u =
      Summable fun ξ : ℤ ↦
        (if ξ = 0 then 0 else |(ξ : ℝ)| ^ (2 * s)) * ‖distribFourierCoeffRCLike u ξ‖ ^ 2 := by
  rfl

@[simp] theorem memHomogeneousSobolev_iff (s : ℝ) (u : Distribution T 𝕜) :
    MemHomogeneousSobolev s u ↔
      Summable fun ξ : ℤ ↦
        (if ξ = 0 then 0 else |(ξ : ℝ)| ^ (2 * s)) * ‖distribFourierCoeffRCLike u ξ‖ ^ 2 :=
  Iff.rfl

/-- Squared homogeneous Sobolev seminorm
$\|u\|_{\dot{H}^s}^2 = \sum_{\xi \neq 0} |\xi|^{2s} |\widehat{u}(\xi)|^2$. -/
def homogeneousSobolevSqNorm (s : ℝ) (u : Distribution T 𝕜) : ℝ :=
  ∑' ξ : ℤ, homWeight s ξ * ‖distribFourierCoeffRCLike u ξ‖ ^ 2

theorem homogeneousSobolevSqNorm_def (s : ℝ) (u : Distribution T 𝕜) :
    homogeneousSobolevSqNorm s u =
      ∑' ξ : ℤ, (if ξ = 0 then 0 else |(ξ : ℝ)| ^ (2 * s)) *
        ‖distribFourierCoeffRCLike u ξ‖ ^ 2 := by
  rfl

/-- Homogeneous Sobolev seminorm
$\|u\|_{\dot{H}^s} = \bigl(\sum_{\xi \neq 0} |\xi|^{2s} |\widehat{u}(\xi)|^2\bigr)^{1/2}$. -/
def homogeneousSobolevNorm (s : ℝ) (u : Distribution T 𝕜) : ℝ :=
  Real.sqrt (homogeneousSobolevSqNorm s u)

theorem homogeneousSobolevNorm_def (s : ℝ) (u : Distribution T 𝕜) :
    homogeneousSobolevNorm s u = Real.sqrt (homogeneousSobolevSqNorm s u) := by rfl

theorem homogeneousSobolevSqNorm_nonneg (s : ℝ) (u : Distribution T 𝕜) :
    0 ≤ homogeneousSobolevSqNorm s u :=
  tsum_nonneg fun ξ ↦ mul_nonneg (homWeight_nonneg s ξ) (sq_nonneg _)

theorem homogeneousSobolevNorm_nonneg (s : ℝ) (u : Distribution T 𝕜) :
    0 ≤ homogeneousSobolevNorm s u :=
  Real.sqrt_nonneg _

@[simp] theorem homogeneousSobolevNorm_sq (s : ℝ) (u : Distribution T 𝕜) :
    homogeneousSobolevNorm s u ^ 2 = homogeneousSobolevSqNorm s u :=
  Real.sq_sqrt (homogeneousSobolevSqNorm_nonneg s u)

theorem memHomogeneousSobolev_zero (s : ℝ) :
    MemHomogeneousSobolev s (0 : Distribution T 𝕜) := by
  simp [memHomogeneousSobolev_iff]

@[simp] theorem homogeneousSobolevSqNorm_zero (s : ℝ) :
    homogeneousSobolevSqNorm s (0 : Distribution T 𝕜) = 0 := by
  simp [homogeneousSobolevSqNorm_def]

@[simp] theorem homogeneousSobolevNorm_zero (s : ℝ) :
    homogeneousSobolevNorm s (0 : Distribution T 𝕜) = 0 := by
  simp [homogeneousSobolevNorm_def]

theorem memHomogeneousSobolev_constDistribution (s : ℝ) (c : 𝕜) :
    MemHomogeneousSobolev s (constDistribution T c) := by
  rw [memHomogeneousSobolev_iff]
  refine (summable_zero (α := ℝ) (β := ℤ)).congr fun ξ ↦ ?_
  by_cases hξ : ξ = 0 <;> simp [hξ]

@[simp] theorem homogeneousSobolevSqNorm_constDistribution (s : ℝ) (c : 𝕜) :
    homogeneousSobolevSqNorm s (constDistribution T c) = 0 := by
  rw [homogeneousSobolevSqNorm_def]
  exact (tsum_congr fun ξ ↦ by by_cases hξ : ξ = 0 <;> simp [hξ]).trans tsum_zero

@[simp] theorem homogeneousSobolevNorm_constDistribution (s : ℝ) (c : 𝕜) :
    homogeneousSobolevNorm s (constDistribution T c) = 0 := by
  simp [homogeneousSobolevNorm_def]

theorem memHomogeneousSobolev_meanFreeProj (s : ℝ) (u : Distribution T 𝕜) :
    MemHomogeneousSobolev s (meanFreeProj T u) ↔ MemHomogeneousSobolev s u := by
  simp only [memHomogeneousSobolev_iff]
  exact summable_congr fun ξ ↦ by by_cases hξ : ξ = 0 <;> simp [hξ]

@[simp] theorem homogeneousSobolevSqNorm_meanFreeProj (s : ℝ) (u : Distribution T 𝕜) :
    homogeneousSobolevSqNorm s (meanFreeProj T u) = homogeneousSobolevSqNorm s u := by
  simp only [homogeneousSobolevSqNorm_def]
  exact tsum_congr fun ξ ↦ by by_cases hξ : ξ = 0 <;> simp [hξ]

@[simp] theorem homogeneousSobolevNorm_meanFreeProj (s : ℝ) (u : Distribution T 𝕜) :
    homogeneousSobolevNorm s (meanFreeProj T u) = homogeneousSobolevNorm s u := by
  simp [homogeneousSobolevNorm_def]

@[simp] theorem homogeneousSobolevNorm_add_constDistribution (s : ℝ) (u : Distribution T 𝕜)
    (c : 𝕜) :
    homogeneousSobolevNorm s (u + constDistribution T c) = homogeneousSobolevNorm s u := by
  rw [homogeneousSobolevNorm_def, homogeneousSobolevNorm_def]; congr 1
  simp only [homogeneousSobolevSqNorm_def]
  refine tsum_congr fun ξ ↦ ?_
  by_cases hξ : ξ = 0 <;> simp [hξ, distribFourierCoeffRCLike_add]

theorem MemHomogeneousSobolev.add {s : ℝ} {u v : Distribution T 𝕜}
    (hu : MemHomogeneousSobolev s u) (hv : MemHomogeneousSobolev s v) :
    MemHomogeneousSobolev s (u + v) := by
  refine Summable.of_nonneg_of_le (fun ξ ↦ mul_nonneg (homWeight_nonneg s ξ) (sq_nonneg _))
    (fun ξ ↦ ?_) ((Summable.add hu hv).mul_left 2)
  have hsq : ‖distribFourierCoeffRCLike (u + v) ξ‖ ^ 2 ≤
      2 * (‖distribFourierCoeffRCLike u ξ‖ ^ 2 + ‖distribFourierCoeffRCLike v ξ‖ ^ 2) := by
    rw [distribFourierCoeffRCLike_add]
    have htri := norm_add_le (distribFourierCoeffRCLike u ξ) (distribFourierCoeffRCLike v ξ)
    nlinarith [sq_nonneg (‖distribFourierCoeffRCLike u ξ‖ - ‖distribFourierCoeffRCLike v ξ‖),
      norm_nonneg (distribFourierCoeffRCLike u ξ + distribFourierCoeffRCLike v ξ)]
  calc homWeight s ξ * ‖distribFourierCoeffRCLike (u + v) ξ‖ ^ 2
      ≤ homWeight s ξ * (2 * (‖distribFourierCoeffRCLike u ξ‖ ^ 2 +
          ‖distribFourierCoeffRCLike v ξ‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq (homWeight_nonneg s ξ)
    _ = 2 * (homWeight s ξ * ‖distribFourierCoeffRCLike u ξ‖ ^ 2 +
          homWeight s ξ * ‖distribFourierCoeffRCLike v ξ‖ ^ 2) := by ring

theorem MemHomogeneousSobolev.smul {s : ℝ} (c : 𝕜) {u : Distribution T 𝕜}
    (hu : MemHomogeneousSobolev s u) : MemHomogeneousSobolev s (c • u) := by
  refine (hu.mul_left (‖c‖ ^ 2)).congr fun ξ ↦ ?_
  rw [distribFourierCoeffRCLike_smul, norm_mul, norm_rclikeMap, mul_pow]; ring

theorem MemHomogeneousSobolev.neg {s : ℝ} {u : Distribution T 𝕜}
    (hu : MemHomogeneousSobolev s u) : MemHomogeneousSobolev s (-u) := by
  simpa using hu.smul (-1 : 𝕜)

theorem MemHomogeneousSobolev.sub {s : ℝ} {u v : Distribution T 𝕜}
    (hu : MemHomogeneousSobolev s u) (hv : MemHomogeneousSobolev s v) :
    MemHomogeneousSobolev s (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem homogeneousSobolevNorm_smul {s : ℝ} (c : 𝕜) (u : Distribution T 𝕜) :
    homogeneousSobolevNorm s (c • u) = ‖c‖ * homogeneousSobolevNorm s u := by
  rw [homogeneousSobolevNorm_def, homogeneousSobolevNorm_def, homogeneousSobolevSqNorm,
    homogeneousSobolevSqNorm]
  have heq : (∑' ξ : ℤ, homWeight s ξ * ‖distribFourierCoeffRCLike (c • u) ξ‖ ^ 2) =
      ‖c‖ ^ 2 * ∑' ξ : ℤ, homWeight s ξ * ‖distribFourierCoeffRCLike u ξ‖ ^ 2 := by
    rw [← tsum_mul_left]; refine tsum_congr fun ξ ↦ ?_
    rw [distribFourierCoeffRCLike_smul, norm_mul, norm_rclikeMap, mul_pow]; ring
  rw [heq, Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

@[simp] theorem homogeneousSobolevNorm_neg {s : ℝ} (u : Distribution T 𝕜) :
    homogeneousSobolevNorm s (-u) = homogeneousSobolevNorm s u := by
  simpa [norm_neg] using homogeneousSobolevNorm_smul (-1 : 𝕜) u

theorem homogeneousSobolevNorm_add_le {s : ℝ} {u v : Distribution T 𝕜}
    (hu : MemHomogeneousSobolev s u) (hv : MemHomogeneousSobolev s v) :
    homogeneousSobolevNorm s (u + v) ≤
      homogeneousSobolevNorm s u + homogeneousSobolevNorm s v := by
  have hsq : homogeneousSobolevNorm s (u + v) ^ 2 ≤
      (homogeneousSobolevNorm s u + homogeneousSobolevNorm s v) ^ 2 := by
    let a : ℤ → ℝ := fun ξ ↦ Real.sqrt (homWeight s ξ) * ‖distribFourierCoeffRCLike u ξ‖
    let b : ℤ → ℝ := fun ξ ↦ Real.sqrt (homWeight s ξ) * ‖distribFourierCoeffRCLike v ξ‖
    have ha_sum : Summable fun ξ ↦ a ξ ^ 2 := hu.congr fun ξ ↦ by
      dsimp only [a]; rw [mul_pow, Real.sq_sqrt (homWeight_nonneg s ξ)]
    have hb_sum : Summable fun ξ ↦ b ξ ^ 2 := hv.congr fun ξ ↦ by
      dsimp only [b]; rw [mul_pow, Real.sq_sqrt (homWeight_nonneg s ξ)]
    have hab_sum : Summable fun ξ ↦ a ξ * b ξ :=
      Summable.of_nonneg_of_le
        (fun ξ ↦ mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
          (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
        (fun ξ ↦ by nlinarith [sq_nonneg (a ξ - b ξ)]) ((ha_sum.add hb_sum).mul_left (1 / 2))
    have hcs : (∑' ξ : ℤ, a ξ * b ξ) ^ 2 ≤ (∑' ξ : ℤ, a ξ ^ 2) * (∑' ξ : ℤ, b ξ ^ 2) :=
      tsum_mul_sq_le_sq_mul_sq ha_sum hb_sum hab_sum
    have hcs1 : ∑' ξ : ℤ, a ξ * b ξ ≤ homogeneousSobolevNorm s u * homogeneousSobolevNorm s v := by
      have ha_eq : ∑' ξ : ℤ, a ξ ^ 2 = homogeneousSobolevSqNorm s u := tsum_congr fun ξ ↦ by
        dsimp only [a]; rw [mul_pow, Real.sq_sqrt (homWeight_nonneg s ξ)]
      have hb_eq : ∑' ξ : ℤ, b ξ ^ 2 = homogeneousSobolevSqNorm s v := tsum_congr fun ξ ↦ by
        dsimp only [b]; rw [mul_pow, Real.sq_sqrt (homWeight_nonneg s ξ)]
      rw [ha_eq, hb_eq] at hcs
      rw [homogeneousSobolevNorm_def, homogeneousSobolevNorm_def,
        ← Real.sqrt_mul (homogeneousSobolevSqNorm_nonneg s u)]
      refine (Real.sqrt_le_sqrt hcs).trans_eq' ?_
      exact Real.sqrt_sq (tsum_nonneg fun ξ ↦ mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (norm_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
    have hterm : ∀ ξ : ℤ, homWeight s ξ * ‖distribFourierCoeffRCLike (u + v) ξ‖ ^ 2 ≤
        a ξ ^ 2 + 2 * (a ξ * b ξ) + b ξ ^ 2 := fun ξ ↦ by
      have htri : ‖distribFourierCoeffRCLike (u + v) ξ‖ ≤
          ‖distribFourierCoeffRCLike u ξ‖ + ‖distribFourierCoeffRCLike v ξ‖ := by
        rw [distribFourierCoeffRCLike_add]; exact norm_add_le _ _
      have htri_sq : ‖distribFourierCoeffRCLike (u + v) ξ‖ ^ 2 ≤
          (‖distribFourierCoeffRCLike u ξ‖ + ‖distribFourierCoeffRCLike v ξ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h1 := mul_le_mul_of_nonneg_left htri_sq (homWeight_nonneg s ξ)
      refine h1.trans_eq ?_
      dsimp only [a, b]
      have hw := Real.sq_sqrt (homWeight_nonneg s ξ)
      calc homWeight s ξ * (‖distribFourierCoeffRCLike u ξ‖ + ‖distribFourierCoeffRCLike v ξ‖) ^ 2
          = (Real.sqrt (homWeight s ξ)) ^ 2 *
              (‖distribFourierCoeffRCLike u ξ‖ + ‖distribFourierCoeffRCLike v ξ‖) ^ 2 := by rw [hw]
        _ = _ := by ring
    have hsum_rhs : Summable fun ξ ↦ a ξ ^ 2 + 2 * (a ξ * b ξ) + b ξ ^ 2 :=
      (ha_sum.add (hab_sum.mul_left 2)).add hb_sum
    have htot := (hu.add hv).tsum_le_tsum hterm hsum_rhs
    rw [homogeneousSobolevNorm_sq, homogeneousSobolevSqNorm]
    have hcalc : ∑' ξ : ℤ, (a ξ ^ 2 + 2 * (a ξ * b ξ) + b ξ ^ 2) =
        homogeneousSobolevSqNorm s u + 2 * (∑' ξ : ℤ, a ξ * b ξ) +
          homogeneousSobolevSqNorm s v := by
      have h1 : ∑' ξ : ℤ, a ξ ^ 2 = homogeneousSobolevSqNorm s u :=
        tsum_congr fun ξ ↦ by dsimp only [a]; rw [mul_pow, Real.sq_sqrt (homWeight_nonneg s ξ)]
      have h2 : ∑' ξ : ℤ, b ξ ^ 2 = homogeneousSobolevSqNorm s v :=
        tsum_congr fun ξ ↦ by dsimp only [b]; rw [mul_pow, Real.sq_sqrt (homWeight_nonneg s ξ)]
      rw [(ha_sum.add (hab_sum.mul_left 2)).tsum_add hb_sum,
        ha_sum.tsum_add (hab_sum.mul_left 2), tsum_mul_left, h1, h2]
    linarith [htot, hcalc, hcs1, homogeneousSobolevNorm_sq s u, homogeneousSobolevNorm_sq s v]
  nlinarith [homogeneousSobolevNorm_nonneg s (u + v), homogeneousSobolevNorm_nonneg s u,
    homogeneousSobolevNorm_nonneg s v]

theorem MemHomogeneousSobolev.of_le {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) {u : Distribution T 𝕜}
    (hu : MemHomogeneousSobolev s₂ u) : MemHomogeneousSobolev s₁ u := by
  refine Summable.of_nonneg_of_le (fun ξ ↦ mul_nonneg (homWeight_nonneg s₁ ξ) (sq_nonneg _))
    (fun ξ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hu
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · have h1 : (1 : ℝ) ≤ |(ξ : ℝ)| := by exact_mod_cast Int.one_le_abs hξ
    simpa only [homWeight, ite_eq_right_iff.mpr fun h ↦ absurd h hξ] using
      Real.rpow_le_rpow_of_exponent_le h1 (by linarith : 2 * s₁ ≤ 2 * s₂)

theorem homogeneousSobolevNorm_le_of_le {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) {u : Distribution T 𝕜}
    (hu : MemHomogeneousSobolev s₂ u) :
    homogeneousSobolevNorm s₁ u ≤ homogeneousSobolevNorm s₂ u := by
  have hsq : homogeneousSobolevSqNorm s₁ u ≤ homogeneousSobolevSqNorm s₂ u :=
    (hu.of_le hs).tsum_le_tsum (fun ξ ↦ mul_le_mul_of_nonneg_right (by
      by_cases hξ : ξ = 0
      · subst hξ; simp
      · have h1 : (1 : ℝ) ≤ |(ξ : ℝ)| := by exact_mod_cast Int.one_le_abs hξ
        simpa only [homWeight, ite_eq_right_iff.mpr fun h ↦ absurd h hξ] using
          Real.rpow_le_rpow_of_exponent_le h1 (by linarith : 2 * s₁ ≤ 2 * s₂)) (sq_nonneg _)) hu
  exact Real.sqrt_le_sqrt hsq

/-- Spectral-gap scaling: if `u` has vanishing Fourier coefficients on `0 < |ξ| < Λ` (`0 < Λ`)
and `s ≤ t`, then `‖u‖_{\dot{H}^s} ≤ Λ ^ (s - t) * ‖u‖_{\dot{H}^t}`. -/
theorem homogeneousSobolevNorm_le_rpow_mul_of_low_zero {Λ s t : ℝ} (hΛ : 0 < Λ) (hst : s ≤ t)
    {u : Distribution T 𝕜} (hu : MemHomogeneousSobolev t u)
    (hgap : ∀ ξ : ℤ, ξ ≠ 0 → |(ξ : ℝ)| < Λ → distribFourierCoeffRCLike u ξ = 0) :
    MemHomogeneousSobolev s u ∧
      homogeneousSobolevNorm s u ≤ Λ ^ (s - t) * homogeneousSobolevNorm t u := by
  have hterm : ∀ ξ : ℤ, homWeight s ξ * ‖distribFourierCoeffRCLike u ξ‖ ^ 2 ≤
      Λ ^ (2 * (s - t)) * (homWeight t ξ * ‖distribFourierCoeffRCLike u ξ‖ ^ 2) := by
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ; simp
    · by_cases hlt : |(ξ : ℝ)| < Λ
      · simp [hgap ξ hξ hlt]
      · have hge : Λ ≤ |(ξ : ℝ)| := not_lt.mp hlt
        have hrp : |(ξ : ℝ)| ^ (2 * (s - t)) ≤ Λ ^ (2 * (s - t)) :=
          Real.rpow_le_rpow_of_nonpos hΛ hge (by linarith)
        have hpos : (0 : ℝ) < |(ξ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hξ)
        have hsplit : |(ξ : ℝ)| ^ (2 * s) = |(ξ : ℝ)| ^ (2 * (s - t)) * |(ξ : ℝ)| ^ (2 * t) := by
          rw [← Real.rpow_add hpos]; congr 1; ring
        simp only [homWeight, ite_eq_right_iff.mpr fun h ↦ absurd h hξ, hsplit]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hrp (by positivity)
  have hmem : MemHomogeneousSobolev s u :=
    Summable.of_nonneg_of_le (fun ξ ↦ mul_nonneg (homWeight_nonneg s ξ) (sq_nonneg _)) hterm
      (hu.mul_left (Λ ^ (2 * (s - t))))
  have hsq : homogeneousSobolevSqNorm s u ≤ Λ ^ (2 * (s - t)) * homogeneousSobolevSqNorm t u := by
    rw [homogeneousSobolevSqNorm, homogeneousSobolevSqNorm, ← tsum_mul_left]
    exact hmem.tsum_le_tsum hterm (hu.mul_left (Λ ^ (2 * (s - t))))
  refine ⟨hmem, ?_⟩
  rw [homogeneousSobolevNorm_def, homogeneousSobolevNorm_def]
  have heq : Λ ^ (2 * (s - t)) = (Λ ^ (s - t)) ^ 2 := by
    rw [← Real.rpow_natCast (Λ ^ (s - t)) 2, ← Real.rpow_mul hΛ.le]; congr 1; ring
  rw [← Real.sqrt_sq (Real.rpow_nonneg hΛ.le (s - t)), ← Real.sqrt_mul (sq_nonneg _), ← heq]
  exact Real.sqrt_le_sqrt hsq

/-- Band-limited scaling: if `u` has vanishing Fourier coefficients on `M < |ξ|` (`0 < M`) and
`t ≤ s`, then `‖u‖_{\dot{H}^s} ≤ M ^ (s - t) * ‖u‖_{\dot{H}^t}`. -/
theorem homogeneousSobolevNorm_le_rpow_mul_of_high_zero {M s t : ℝ} (hM : 0 < M) (hts : t ≤ s)
    {u : Distribution T 𝕜} (hu : MemHomogeneousSobolev t u)
    (hband : ∀ ξ : ℤ, ξ ≠ 0 → M < |(ξ : ℝ)| → distribFourierCoeffRCLike u ξ = 0) :
    MemHomogeneousSobolev s u ∧
      homogeneousSobolevNorm s u ≤ M ^ (s - t) * homogeneousSobolevNorm t u := by
  have hterm : ∀ ξ : ℤ, homWeight s ξ * ‖distribFourierCoeffRCLike u ξ‖ ^ 2 ≤
      M ^ (2 * (s - t)) * (homWeight t ξ * ‖distribFourierCoeffRCLike u ξ‖ ^ 2) := by
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ; simp
    · by_cases hgt : M < |(ξ : ℝ)|
      · simp [hband ξ hξ hgt]
      · have hle : |(ξ : ℝ)| ≤ M := not_lt.mp hgt
        have hpos : (0 : ℝ) < |(ξ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hξ)
        have hrp : |(ξ : ℝ)| ^ (2 * (s - t)) ≤ M ^ (2 * (s - t)) :=
          Real.rpow_le_rpow hpos.le hle (by linarith)
        have hsplit : |(ξ : ℝ)| ^ (2 * s) = |(ξ : ℝ)| ^ (2 * (s - t)) * |(ξ : ℝ)| ^ (2 * t) := by
          rw [← Real.rpow_add hpos]; congr 1; ring
        simp only [homWeight, ite_eq_right_iff.mpr fun h ↦ absurd h hξ, hsplit]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hrp (by positivity)
  have hmem : MemHomogeneousSobolev s u :=
    Summable.of_nonneg_of_le (fun ξ ↦ mul_nonneg (homWeight_nonneg s ξ) (sq_nonneg _)) hterm
      (hu.mul_left (M ^ (2 * (s - t))))
  have hsq : homogeneousSobolevSqNorm s u ≤ M ^ (2 * (s - t)) * homogeneousSobolevSqNorm t u := by
    rw [homogeneousSobolevSqNorm, homogeneousSobolevSqNorm, ← tsum_mul_left]
    exact hmem.tsum_le_tsum hterm (hu.mul_left (M ^ (2 * (s - t))))
  refine ⟨hmem, ?_⟩
  rw [homogeneousSobolevNorm_def, homogeneousSobolevNorm_def]
  have heq : M ^ (2 * (s - t)) = (M ^ (s - t)) ^ 2 := by
    rw [← Real.rpow_natCast (M ^ (s - t)) 2, ← Real.rpow_mul hM.le]; congr 1; ring
  rw [← Real.sqrt_sq (Real.rpow_nonneg hM.le (s - t)), ← Real.sqrt_mul (sq_nonneg _), ← heq]
  exact Real.sqrt_le_sqrt hsq

private theorem homWeight_deriv_term (k : ℕ) (s : ℝ) (u : Distribution T 𝕜) (ξ : ℤ) :
    homWeight (s - (k : ℝ)) ξ * ‖distribFourierCoeffRCLike (distribIteratedDeriv k u) ξ‖ ^ 2 =
      (2 * Real.pi / T) ^ (2 * k) * (homWeight s ξ * ‖distribFourierCoeffRCLike u ξ‖ ^ 2) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · have hpos : (0 : ℝ) < |(ξ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hξ)
    have hT : 0 < T := Fact.out
    have hnorm : ‖(2 * Real.pi * Complex.I * (ξ : ℂ) / T) ^ k‖ =
        (2 * Real.pi / T) ^ k * |(ξ : ℝ)| ^ k := by
      rw [norm_pow, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast,
        Complex.norm_real, Real.norm_of_nonneg hT.le, ← mul_pow]
      congr 1; ring
    rw [distribFourierCoeffRCLike_distribIteratedDeriv, norm_mul, hnorm, mul_pow, mul_pow,
      ← pow_mul, ← pow_mul, mul_comm k 2]
    simp only [homWeight, ite_eq_right_iff.mpr fun h ↦ absurd h hξ]
    have hsplit : |(ξ : ℝ)| ^ (2 * (s - (k : ℝ))) * (|(ξ : ℝ)| ^ (2 * k) : ℝ) =
        |(ξ : ℝ)| ^ (2 * s) := by
      rw [← Real.rpow_natCast |(ξ : ℝ)| (2 * k), ← Real.rpow_add hpos]
      congr 1; push_cast; ring
    calc |(ξ : ℝ)| ^ (2 * (s - (k : ℝ))) *
          (((2 * Real.pi / T) ^ (2 * k) * |(ξ : ℝ)| ^ (2 * k)) *
            ‖distribFourierCoeffRCLike u ξ‖ ^ 2)
        = (2 * Real.pi / T) ^ (2 * k) * ((|(ξ : ℝ)| ^ (2 * (s - (k : ℝ))) * |(ξ : ℝ)| ^ (2 * k)) *
            ‖distribFourierCoeffRCLike u ξ‖ ^ 2) := by ring
      _ = _ := by rw [hsplit]

theorem MemHomogeneousSobolev.distribIteratedDeriv (k : ℕ) {s : ℝ} {u : Distribution T 𝕜}
    (hu : MemHomogeneousSobolev s u) :
    MemHomogeneousSobolev (s - (k : ℝ)) (distribIteratedDeriv k u) :=
  (hu.mul_left ((2 * Real.pi / T) ^ (2 * k))).congr fun ξ ↦ (homWeight_deriv_term k s u ξ).symm

theorem MemHomogeneousSobolev.distribDeriv {s : ℝ} {u : Distribution T 𝕜}
    (hu : MemHomogeneousSobolev s u) : MemHomogeneousSobolev (s - 1) (distribDeriv u) := by
  simpa [distribIteratedDeriv_one] using hu.distribIteratedDeriv 1

theorem homogeneousSobolevNorm_distribIteratedDeriv (k : ℕ) (s : ℝ) (u : Distribution T 𝕜) :
    homogeneousSobolevNorm (s - (k : ℝ)) (distribIteratedDeriv k u) =
      (2 * Real.pi / T) ^ k * homogeneousSobolevNorm s u := by
  have hT : 0 < T := Fact.out
  rw [homogeneousSobolevNorm_def, homogeneousSobolevNorm_def, homogeneousSobolevSqNorm,
    homogeneousSobolevSqNorm]
  have heq : (∑' ξ : ℤ, homWeight (s - (k : ℝ)) ξ *
      ‖distribFourierCoeffRCLike (distribIteratedDeriv k u) ξ‖ ^ 2) =
      ((2 * Real.pi / T) ^ k) ^ 2 *
        ∑' ξ : ℤ, homWeight s ξ * ‖distribFourierCoeffRCLike u ξ‖ ^ 2 := by
    rw [← pow_mul, mul_comm k 2, ← tsum_mul_left]
    exact tsum_congr fun ξ ↦ homWeight_deriv_term k s u ξ
  rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

theorem homogeneousSobolevNorm_distribDeriv (s : ℝ) (u : Distribution T 𝕜) :
    homogeneousSobolevNorm (s - 1) (distribDeriv u) =
      (2 * Real.pi / T) * homogeneousSobolevNorm s u := by
  simpa [distribIteratedDeriv_one] using homogeneousSobolevNorm_distribIteratedDeriv 1 s u

/-! ### $L^2$, $L^1 \hookrightarrow \dot{H}^{-s}$, and smooth embeddings -/

/-- Parseval identity at `s = 0` for `f ∈ L²(𝕋_T, 𝕜)`. -/
theorem homogeneousSobolevSqNorm_zero_ofIntegrable {f : AddCircle T → 𝕜}
    (hf : MemLp f 2 haarAddCircle) :
    MemHomogeneousSobolev 0 (ofIntegrable f (hf.integrable one_le_two)) ∧
      ‖∫ x, f x ∂haarAddCircle‖ ^ 2 +
          homogeneousSobolevSqNorm 0 (ofIntegrable f (hf.integrable one_le_two)) =
        ∫ x, ‖f x‖ ^ 2 ∂haarAddCircle := by
  let fC : AddCircle T → ℂ := fun x ↦ RCLike.map 𝕜 ℂ (f x)
  have hfc_norm : ∀ x : AddCircle T, ‖fC x‖ = ‖f x‖ := fun x ↦ norm_rclikeMap (f x)
  have hfC_mem : MemLp fC 2 haarAddCircle := (RCLike.map 𝕜 ℂ).comp_memLp' hf
  have hparseval := (hasSum_sq_fourierCoeff (hfC_mem.toLp fC)).tsum_eq
  have hfc_eq : ∀ ξ : ℤ, fourierCoeff (⇑(hfC_mem.toLp fC)) ξ =
      distribFourierCoeffRCLike (ofIntegrable f (hf.integrable one_le_two)) ξ := fun ξ ↦ by
    rw [congr_fun (fourierCoeff_congr_ae hfC_mem.coeFn_toLp) ξ,
      distribFourierCoeffRCLike_ofIntegrable]
  have hint_eq : (∫ t : AddCircle T, ‖(hfC_mem.toLp fC) t‖ ^ 2 ∂haarAddCircle) =
      ∫ x, ‖f x‖ ^ 2 ∂haarAddCircle := by
    refine integral_congr_ae ?_
    filter_upwards [hfC_mem.coeFn_toLp] with x hx
    rw [hx, hfc_norm]
  rw [hint_eq] at hparseval
  have hsum_full : Summable fun ξ : ℤ ↦
      ‖distribFourierCoeffRCLike (ofIntegrable f (hf.integrable one_le_two)) ξ‖ ^ 2 :=
    (hasSum_sq_fourierCoeff (hfC_mem.toLp fC)).summable.congr fun ξ ↦ by rw [hfc_eq ξ]
  have hmem : MemHomogeneousSobolev 0 (ofIntegrable f (hf.integrable one_le_two)) := by
    rw [memHomogeneousSobolev_iff]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ξ ↦ ?_) hsum_full
    by_cases hξ : ξ = 0 <;> simp [hξ]
  refine ⟨hmem, ?_⟩
  have hzero : ‖distribFourierCoeffRCLike (ofIntegrable f (hf.integrable one_le_two)) 0‖ ^ 2 =
      ‖∫ x, f x ∂haarAddCircle‖ ^ 2 := by
    rw [distribFourierCoeffRCLike_zero_mode, ofIntegrable_apply]
    simp only [SmoothMap.one_apply, mul_one, norm_rclikeMap]
  have hsplit : (∑' ξ : ℤ,
      ‖distribFourierCoeffRCLike (ofIntegrable f (hf.integrable one_le_two)) ξ‖ ^ 2) =
      ‖distribFourierCoeffRCLike (ofIntegrable f (hf.integrable one_le_two)) 0‖ ^ 2 +
        homogeneousSobolevSqNorm 0 (ofIntegrable f (hf.integrable one_le_two)) := by
    have hsplit_fun : (fun ξ : ℤ ↦
        ‖distribFourierCoeffRCLike (ofIntegrable f (hf.integrable one_le_two)) ξ‖ ^ 2) =
        fun ξ : ℤ ↦ (if ξ = 0 then
          ‖distribFourierCoeffRCLike (ofIntegrable f (hf.integrable one_le_two)) 0‖ ^ 2 else 0) +
          homWeight 0 ξ *
            ‖distribFourierCoeffRCLike (ofIntegrable f (hf.integrable one_le_two)) ξ‖ ^ 2 := by
      ext ξ; by_cases hξ : ξ = 0 <;> simp [hξ, homWeight]
    have h0_sum : Summable (fun ξ : ℤ ↦ if ξ = 0 then
        ‖distribFourierCoeffRCLike (ofIntegrable f (hf.integrable one_le_two)) 0‖ ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun ξ hξ ↦ by
        simp only [Finset.mem_singleton] at hξ; simp [hξ]
    conv_lhs => rw [hsplit_fun]
    rw [h0_sum.tsum_add hmem, tsum_ite_eq]; rfl
  rw [← hzero, ← hsplit, ← hparseval]
  exact tsum_congr fun ξ ↦ by rw [hfc_eq ξ]

theorem homogeneousSobolevNorm_le_L2_of_nonpos {s : ℝ} (hs : s ≤ 0) {f : AddCircle T → 𝕜}
    (hf : MemLp f 2 haarAddCircle) :
    MemHomogeneousSobolev s (ofIntegrable f (hf.integrable one_le_two)) ∧
      homogeneousSobolevNorm s (ofIntegrable f (hf.integrable one_le_two)) ≤
        Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂haarAddCircle) := by
  obtain ⟨hmem0, hpars⟩ := homogeneousSobolevSqNorm_zero_ofIntegrable hf
  refine ⟨hmem0.of_le hs, (homogeneousSobolevNorm_le_of_le hs hmem0).trans ?_⟩
  rw [homogeneousSobolevNorm_def]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖∫ x, f x ∂haarAddCircle‖])

/-- For `s > 1 / 2`, the weight sequence `ξ ↦ if ξ = 0 then 0 else |(ξ : ℝ)| ^ (-2 * s)` is
summable on `ℤ`. -/
theorem summable_homWeight_neg {s : ℝ} (hs : 1 / 2 < s) :
    Summable fun ξ : ℤ ↦ homWeight (-s) ξ := by
  have hp : 1 < 2 * s := by linarith
  have hnat : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 * s))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr hp
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · refine hnat.congr fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [homWeight, Real.zero_rpow (by linarith : 2 * s ≠ 0)]
    · have hn0 : (n : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hn
      rw [homWeight, ite_eq_right_iff.mpr fun h ↦ absurd h hn0, Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg n), mul_neg, Real.rpow_neg (Nat.cast_nonneg n)]
  · refine hnat.congr fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [homWeight, Real.zero_rpow (by linarith : 2 * s ≠ 0)]
    · have hn0 : -(n : ℤ) ≠ 0 := neg_ne_zero.mpr (Int.ofNat_ne_zero.mpr hn)
      rw [homWeight, ite_eq_right_iff.mpr fun h ↦ absurd h hn0, Int.cast_neg, abs_neg,
        Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n), mul_neg,
        Real.rpow_neg (Nat.cast_nonneg n)]

private theorem norm_distribFourierCoeffRCLike_ofIntegrable_le {f : AddCircle T → 𝕜}
    (hf : Integrable f haarAddCircle) (ξ : ℤ) :
    ‖distribFourierCoeffRCLike (ofIntegrable f hf) ξ‖ ≤ ∫ x, ‖f x‖ ∂haarAddCircle := by
  rw [distribFourierCoeffRCLike_ofIntegrable]
  change ‖∫ x : AddCircle T, fourier (-ξ) x • RCLike.map 𝕜 ℂ (f x) ∂haarAddCircle‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hf.norm (Eventually.of_forall fun x ↦ ?_))
  dsimp only; rw [norm_smul, norm_fourier_apply_unit, one_mul, norm_rclikeMap]

/-- Embedding $L^1(\mathbb{T}_T, \mathbb{K}) \hookrightarrow \dot{H}^{-s}(\mathbb{T}_T, \mathbb{K})$
for every `s > 1 / 2`. -/
theorem memHomogeneousSobolev_neg_of_integrable {s : ℝ} (hs : 1 / 2 < s)
    {f : AddCircle T → 𝕜} (hf : Integrable f haarAddCircle) :
    MemHomogeneousSobolev (-s) (ofIntegrable f hf) := by
  refine Summable.of_nonneg_of_le (fun ξ ↦ mul_nonneg (homWeight_nonneg (-s) ξ) (sq_nonneg _))
    (fun ξ ↦ ?_) ((summable_homWeight_neg hs).mul_right ((∫ x, ‖f x‖ ∂haarAddCircle) ^ 2))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_distribFourierCoeffRCLike_ofIntegrable_le hf ξ) 2)
    (homWeight_nonneg (-s) ξ)

theorem homogeneousSobolevNorm_neg_of_integrable_le {s : ℝ} (hs : 1 / 2 < s)
    {f : AddCircle T → 𝕜} (hf : Integrable f haarAddCircle) :
    homogeneousSobolevNorm (-s) (ofIntegrable f hf) ≤
      Real.sqrt (∑' ξ : ℤ, homWeight (-s) ξ) * ∫ x, ‖f x‖ ∂haarAddCircle := by
  have hmem := memHomogeneousSobolev_neg_of_integrable hs hf
  have hsq : homogeneousSobolevSqNorm (-s) (ofIntegrable f hf) ≤
      (∑' ξ : ℤ, homWeight (-s) ξ) * (∫ x, ‖f x‖ ∂haarAddCircle) ^ 2 := by
    rw [homogeneousSobolevSqNorm, ← tsum_mul_right]
    exact hmem.tsum_le_tsum
      (fun ξ ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_distribFourierCoeffRCLike_ofIntegrable_le hf ξ) 2)
        (homWeight_nonneg (-s) ξ))
      ((summable_homWeight_neg hs).mul_right _)
  rw [homogeneousSobolevNorm_def]
  refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
  rw [Real.sqrt_mul (tsum_nonneg fun ξ ↦ homWeight_nonneg (-s) ξ),
    Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _)]

/-- Every smooth test function `φ : SmoothMap T 𝕜` belongs to $\dot{H}^s(\mathbb{T}_T, \mathbb{K})$
for every real regularity `s : ℝ`. -/
theorem SmoothMap.memHomogeneousSobolev (s : ℝ) (φ : SmoothMap T 𝕜) :
    MemHomogeneousSobolev s (ofSmoothMap φ) := by
  have hT : 0 < T := Fact.out
  let k : ℕ := Nat.ceil (max 0 s)
  have hk : s ≤ (k : ℝ) := (le_max_right 0 s).trans (Nat.le_ceil _)
  have hL2 : MemHomogeneousSobolev 0 (ofSmoothMap (φ.iteratedDeriv k)) := by
    rw [ofSmoothMap_def]
    exact (homogeneousSobolevSqNorm_zero_ofIntegrable ((φ.iteratedDeriv k).memLp 2)).1
  rw [← distribIteratedDeriv_ofSmoothMap] at hL2
  have hpos : 0 < (2 * Real.pi / T) ^ (2 * k) := by positivity
  have hmem_k : MemHomogeneousSobolev (k : ℝ) (ofSmoothMap φ) := by
    refine (hL2.mul_left (((2 * Real.pi / T) ^ (2 * k))⁻¹)).congr fun ξ ↦ ?_
    have hterm := homWeight_deriv_term k (k : ℝ) (ofSmoothMap φ) ξ
    rw [sub_self] at hterm
    rw [hterm, inv_mul_cancel_left₀ hpos.ne']
  exact hmem_k.of_le hk

end HomogeneousSobolevSeminorm

end AddCircle
end
