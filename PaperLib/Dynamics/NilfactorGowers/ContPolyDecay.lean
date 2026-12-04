module

public import PaperLib.Dynamics.NilfactorGowers.AnisoGaussKernel
public import PaperLib.Dynamics.NilfactorGowers.ContPolyGauss
public import PaperLib.Dynamics.NilfactorGowers.MajorArcApprox

import PaperLib.Dynamics.NilfactorGowers.WeylLogBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Pointwise Multiplier Decay and Littlewood–Paley Kernel Sums

Pointwise small- and large-frequency decay estimates for the dyadic difference multiplier
`contPolyMult d ((2 : ℝ) ^ k) ξ - anisoGaussMultZ d k ξ`, the joint exponential decay bound
against `gaussDiffMult d (k + n) ξ`, and the uniform $L^2$ multiplier square-sum bound.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

open MeasureTheory.ContinuousPolyVar MeasureTheory.IonescuWainger
  MeasureTheory.MajorArcApprox MeasureTheory.WeylPrimeArcs
  PaperLib.Dynamics.NilfactorGowers

namespace MeasureTheory.ContPolyCurve

public section

/-! ### 1. Pointwise Multiplier Decay and Littlewood–Paley Kernel Sums -/

/-- Anisotropic $\ell^1$-normalized frequency magnitude at scale $k \in \mathbb{Z}$. -/
noncomputable def anisoFreqZ (d : ℕ) (k : ℤ) (ξ : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, anisoScaleZ j k * |ξ j|

theorem anisoFreqZ_nonneg (d : ℕ) (k : ℤ) (ξ : Fin d → ℝ) : 0 ≤ anisoFreqZ d k ξ :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (anisoScaleZ_pos j k).le (abs_nonneg _)

private lemma anisoFreqZ_sq_le (d : ℕ) (k : ℤ) (ξ : Fin d → ℝ) :
    anisoFreqZ d k ξ ^ 2 ≤ (d : ℝ) * ∑ j : Fin d, (anisoScaleZ j k * ξ j) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ ↦ (1 : ℝ)) (fun j ↦ anisoScaleZ j k * |ξ j|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  refine h.trans_eq ?_
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, mul_pow, sq_abs]

private lemma anisoScaleZ_mul_eq {d : ℕ} (j : Fin d) (k r : ℤ) :
    anisoScaleZ j (k + r) = (2 : ℝ) ^ (r * ((j.1 + 1 : ℕ) : ℤ)) * anisoScaleZ j k := by
  change (2 : ℝ) ^ ((k + r) * ((j.1 + 1 : ℕ) : ℤ)) =
    (2 : ℝ) ^ (r * ((j.1 + 1 : ℕ) : ℤ)) * (2 : ℝ) ^ (k * ((j.1 + 1 : ℕ) : ℤ))
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring

theorem anisoFreqZ_le_of_le {d : ℕ} {k j : ℤ} (h : k ≤ j) (ξ : Fin d → ℝ) :
    anisoFreqZ d k ξ ≤ (2 : ℝ) ^ (k - j) * anisoFreqZ d j ξ := by
  rw [anisoFreqZ, anisoFreqZ, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hk : k = j + (k - j) := by ring
  rw [hk, anisoScaleZ_mul_eq]
  refine mul_le_mul_of_nonneg_right ?_ (anisoScaleZ_pos i j).le
  refine zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ?_
  have h1 : (1 : ℤ) ≤ ((i.1 + 1 : ℕ) : ℤ) := by omega
  nlinarith

theorem mul_anisoFreqZ_le_of_le {d : ℕ} {k j : ℤ} (h : k ≤ j) (ξ : Fin d → ℝ) :
    (2 : ℝ) ^ (j - k) * anisoFreqZ d k ξ ≤ anisoFreqZ d j ξ := by
  have h1 := anisoFreqZ_le_of_le h ξ
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (j - k) := by positivity
  calc (2 : ℝ) ^ (j - k) * anisoFreqZ d k ξ
      ≤ (2 : ℝ) ^ (j - k) * ((2 : ℝ) ^ (k - j) * anisoFreqZ d j ξ) :=
        mul_le_mul_of_nonneg_left h1 hpos.le
    _ = anisoFreqZ d j ξ := by
        rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          show j - k + (k - j) = 0 by ring, zpow_zero, one_mul]

/-- Small-frequency bound for `contPolyMult d (2^k) - anisoGaussMultZ d k`. -/
theorem norm_contPolyMult_sub_anisoGaussMultZ_small (d : ℕ) (k : ℤ) (ξ : Fin d → ℝ) :
    ‖contPolyMult d ((2 : ℝ) ^ k) ξ - anisoGaussMultZ d k ξ‖ ≤
      3 * Real.pi * min 1 (anisoFreqZ d k ξ) := by
  have hpm1 : ‖contPolyMult d ((2 : ℝ) ^ k) ξ‖ ≤ 1 := norm_contPolyMult_le_one d _ ξ
  have hgm1 : ‖anisoGaussMultZ d k ξ‖ ≤ 1 := by
    change ‖(Real.exp (-Real.pi * ∑ j : Fin d, (anisoScaleZ j k * ξ j) ^ 2) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    have : 0 ≤ Real.pi * ∑ j : Fin d, (anisoScaleZ j k * ξ j) ^ 2 :=
      mul_nonneg Real.pi_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  by_cases ha : anisoFreqZ d k ξ ≤ 1
  · rw [min_eq_right ha]
    have h1 : ‖contPolyMult d ((2 : ℝ) ^ k) ξ - 1‖ ≤ 2 * Real.pi * anisoFreqZ d k ξ := by
      have h := norm_contPolyMult_sub_one_le d (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k) ξ
      refine h.trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpow : ((2 : ℝ) ^ k) ^ (j.1 + 1) = anisoScaleZ j k := by
        change ((2 : ℝ) ^ k) ^ (j.1 + 1) = (2 : ℝ) ^ (k * ((j.1 + 1 : ℕ) : ℤ))
        rw [← zpow_natCast, ← zpow_mul]
      rw [hpow]
    have h2 : ‖anisoGaussMultZ d k ξ - 1‖ ≤ Real.pi * anisoFreqZ d k ξ ^ 2 := by
      set Q : ℝ := ∑ j : Fin d, (anisoScaleZ j k * ξ j) ^ 2
      have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hQ_le : Q ≤ anisoFreqZ d k ξ ^ 2 := by
        calc Q = ∑ j : Fin d, (anisoScaleZ j k * |ξ j|) ^ 2 :=
              Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, mul_pow, sq_abs]
          _ ≤ (∑ j : Fin d, anisoScaleZ j k * |ξ j|) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦
                mul_nonneg (anisoScaleZ_pos j k).le (abs_nonneg _)
      change ‖(Real.exp (-Real.pi * Q) : ℂ) - 1‖ ≤ Real.pi * anisoFreqZ d k ξ ^ 2
      rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      have hexp_le : Real.exp (-Real.pi * Q) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
      have hexp_ge : 1 - Real.pi * Q ≤ Real.exp (-Real.pi * Q) := by
        have := Real.add_one_le_exp (-Real.pi * Q); linarith
      rw [abs_of_nonpos (by linarith)]
      nlinarith [Real.pi_pos]
    have ha_sq : anisoFreqZ d k ξ ^ 2 ≤ anisoFreqZ d k ξ := by
      nlinarith [anisoFreqZ_nonneg d k ξ]
    calc ‖contPolyMult d ((2 : ℝ) ^ k) ξ - anisoGaussMultZ d k ξ‖
        = ‖(contPolyMult d ((2 : ℝ) ^ k) ξ - 1) - (anisoGaussMultZ d k ξ - 1)‖ := by ring_nf
      _ ≤ ‖contPolyMult d ((2 : ℝ) ^ k) ξ - 1‖ + ‖anisoGaussMultZ d k ξ - 1‖ := norm_sub_le _ _
      _ ≤ 2 * Real.pi * anisoFreqZ d k ξ + Real.pi * anisoFreqZ d k ξ ^ 2 := add_le_add h1 h2
      _ ≤ 3 * Real.pi * anisoFreqZ d k ξ := by nlinarith [Real.pi_pos]
  · rw [min_eq_left (le_of_not_ge ha), mul_one]
    have htri : ‖contPolyMult d ((2 : ℝ) ^ k) ξ - anisoGaussMultZ d k ξ‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith)
    linarith [Real.pi_gt_three]

/-- Large-frequency decay of `contPolyMult d (2^k) - anisoGaussMultZ d k` for $1 \le d$. -/
theorem exists_contPolyMult_sub_anisoGaussMultZ_decay {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℤ) (ξ : Fin d → ℝ),
      ‖contPolyMult d ((2 : ℝ) ^ k) ξ - anisoGaussMultZ d k ξ‖ ≤
        C * (1 + anisoFreqZ d k ξ) ^ (-(1 / (d : ℝ))) := by
  obtain ⟨C₀, hC₀, hdecay⟩ := exists_poly_stdExp_integral_decay d hd
  refine ⟨C₀ + 2 * (d : ℝ), by positivity, fun k ξ ↦ ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpoly : ‖contPolyMult d ((2 : ℝ) ^ k) ξ‖ ≤
      C₀ * (1 + anisoFreqZ d k ξ) ^ (-(1 / (d : ℝ))) := by
    let c : Fin d → ℝ := fun j ↦ anisoScaleZ j k * ξ j
    have heq : contPolyMult d ((2 : ℝ) ^ k) ξ =
        ∫ s in (0 : ℝ)..1, CircleMethod.stdExp (∑ j : Fin d, c j * s ^ (j.1 + 1)) := by
      rw [contPolyMult_apply]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [CircleMethod.stdExp_def]
      congr 1; congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpow : ((2 : ℝ) ^ k) ^ (j.1 + 1) = anisoScaleZ j k := by
        change ((2 : ℝ) ^ k) ^ (j.1 + 1) = (2 : ℝ) ^ (k * ((j.1 + 1 : ℕ) : ℤ))
        rw [← zpow_natCast, ← zpow_mul]
      dsimp only [c]; rw [mul_pow, hpow]; ring
    have hsum_c : ∑ j : Fin d, |c j| = anisoFreqZ d k ξ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [c]; rw [abs_mul, abs_of_pos (anisoScaleZ_pos j k)]
    rw [heq, ← hsum_c]
    exact hdecay c
  have hgauss : ‖anisoGaussMultZ d k ξ‖ ≤
      (2 * (d : ℝ)) * (1 + anisoFreqZ d k ξ) ^ (-(1 / (d : ℝ))) := by
    set Q : ℝ := ∑ j : Fin d, (anisoScaleZ j k * ξ j) ^ 2
    set a : ℝ := anisoFreqZ d k ξ
    have ha0 : 0 ≤ a := anisoFreqZ_nonneg d k ξ
    have hcs : a ^ 2 ≤ (d : ℝ) * Q := anisoFreqZ_sq_le d k ξ
    have hlin : 1 + a ≤ (2 * (d : ℝ)) * (1 + Real.pi * Q) := by
      have h1 : 1 + a ≤ 2 + a ^ 2 := by nlinarith
      have h2 : 2 + a ^ 2 ≤ 2 * (d : ℝ) + Real.pi * (2 * (d : ℝ) * Q) := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        nlinarith [Real.pi_gt_three]
      linarith
    have hexp_ge : 1 + Real.pi * Q ≤ Real.exp (Real.pi * Q) := by
      have := Real.add_one_le_exp (Real.pi * Q); linarith
    have hrpow_le : (1 + a) ^ (1 / (d : ℝ)) ≤ 1 + a := by
      calc (1 + a) ^ (1 / (d : ℝ)) ≤ (1 + a) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith)
              (div_le_one_of_le₀ (by exact_mod_cast hd) hd_pos.le)
        _ = 1 + a := Real.rpow_one _
    have hbound : (1 + a) ^ (1 / (d : ℝ)) * Real.exp (-Real.pi * Q) ≤ 2 * (d : ℝ) := by
      have hmul : Real.exp (Real.pi * Q) * Real.exp (-Real.pi * Q) = 1 := by
        rw [← Real.exp_add, show Real.pi * Q + -Real.pi * Q = 0 by ring, Real.exp_zero]
      calc (1 + a) ^ (1 / (d : ℝ)) * Real.exp (-Real.pi * Q)
          ≤ (2 * (d : ℝ)) * Real.exp (Real.pi * Q) * Real.exp (-Real.pi * Q) := by
            gcongr; exact hrpow_le.trans (hlin.trans (by gcongr))
        _ = 2 * (d : ℝ) := by rw [mul_assoc, hmul, mul_one]
    change ‖(Real.exp (-Real.pi * Q) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.rpow_neg (by linarith),
      ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _), mul_comm]
    exact hbound
  calc ‖contPolyMult d ((2 : ℝ) ^ k) ξ - anisoGaussMultZ d k ξ‖
      ≤ ‖contPolyMult d ((2 : ℝ) ^ k) ξ‖ + ‖anisoGaussMultZ d k ξ‖ := norm_sub_le _ _
    _ ≤ C₀ * (1 + anisoFreqZ d k ξ) ^ (-(1 / (d : ℝ))) +
          (2 * (d : ℝ)) * (1 + anisoFreqZ d k ξ) ^ (-(1 / (d : ℝ))) := add_le_add hpoly hgauss
    _ = (C₀ + 2 * (d : ℝ)) * (1 + anisoFreqZ d k ξ) ^ (-(1 / (d : ℝ))) := by ring

private lemma gaussDiffMult_eq_real (d : ℕ) (j : ℤ) (ξ : Fin d → ℝ) :
    gaussDiffMult d j ξ =
      ((Real.exp (-Real.pi * ∑ i : Fin d, (anisoScaleZ i (j - 1) * ξ i) ^ 2) -
        Real.exp (-Real.pi * ∑ i : Fin d, (anisoScaleZ i j * ξ i) ^ 2) : ℝ) : ℂ) := by
  rw [gaussDiffMult_apply]; exact (Complex.ofReal_sub _ _).symm

private lemma gaussDiffMult_real_nonneg (d : ℕ) (j : ℤ) (ξ : Fin d → ℝ) :
    0 ≤ Real.exp (-Real.pi * ∑ i : Fin d, (anisoScaleZ i (j - 1) * ξ i) ^ 2) -
        Real.exp (-Real.pi * ∑ i : Fin d, (anisoScaleZ i j * ξ i) ^ 2) := by
  have hQ : ∑ i : Fin d, (anisoScaleZ i (j - 1) * ξ i) ^ 2 ≤
      ∑ i : Fin d, (anisoScaleZ i j * ξ i) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hsc : anisoScaleZ i (j - 1) ≤ anisoScaleZ i j := by
      change (2 : ℝ) ^ ((j - 1) * ((i.1 + 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (j * ((i.1 + 1 : ℕ) : ℤ))
      refine zpow_le_zpow_right₀ (by norm_num) ?_
      have : (0 : ℤ) ≤ ((i.1 + 1 : ℕ) : ℤ) := by omega
      nlinarith
    exact pow_le_pow_left₀ (anisoScaleZ_pos i (j - 1)).le hsc 2
  have hexp : Real.exp (-Real.pi * ∑ i : Fin d, (anisoScaleZ i j * ξ i) ^ 2) ≤
      Real.exp (-Real.pi * ∑ i : Fin d, (anisoScaleZ i (j - 1) * ξ i) ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  linarith

theorem norm_gaussDiffMult_le_one (d : ℕ) (j : ℤ) (ξ : Fin d → ℝ) :
    ‖gaussDiffMult d j ξ‖ ≤ 1 := by
  rw [gaussDiffMult_eq_real, Complex.norm_real,
    Real.norm_of_nonneg (gaussDiffMult_real_nonneg d j ξ)]
  have h1 : Real.exp (-Real.pi * ∑ i : Fin d, (anisoScaleZ i (j - 1) * ξ i) ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ Real.pi * ∑ i : Fin d, (anisoScaleZ i (j - 1) * ξ i) ^ 2 :=
      mul_nonneg Real.pi_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  linarith [Real.exp_nonneg (-Real.pi * ∑ i : Fin d, (anisoScaleZ i j * ξ i) ^ 2)]

theorem sum_norm_gaussDiffMult_le_one (d : ℕ) (K : ℕ) (n : ℤ) (ξ : Fin d → ℝ) :
    ∑ k ∈ Finset.range K, ‖gaussDiffMult d ((k : ℤ) + n) ξ‖ ≤ 1 := by
  have hterm : ∀ k : ℕ, ‖gaussDiffMult d ((k : ℤ) + n) ξ‖ =
      Real.exp (-Real.pi * ∑ i : Fin d, (anisoScaleZ i ((k : ℤ) + n - 1) * ξ i) ^ 2) -
      Real.exp (-Real.pi * ∑ i : Fin d, (anisoScaleZ i ((k : ℤ) + n) * ξ i) ^ 2) := fun k ↦ by
    rw [gaussDiffMult_eq_real, Complex.norm_real,
      Real.norm_of_nonneg (gaussDiffMult_real_nonneg d _ ξ)]
  simp_rw [hterm]
  let g : ℕ → ℝ := fun k ↦
    Real.exp (-Real.pi * ∑ i : Fin d, (anisoScaleZ i ((k : ℤ) + n - 1) * ξ i) ^ 2)
  have htele : ∑ k ∈ Finset.range K, (g k - g (k + 1)) = g 0 - g K := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]; ring
  have hmatch : (∑ k ∈ Finset.range K,
      (Real.exp (-Real.pi * ∑ i : Fin d, (anisoScaleZ i ((k : ℤ) + n - 1) * ξ i) ^ 2) -
       Real.exp (-Real.pi * ∑ i : Fin d, (anisoScaleZ i ((k : ℤ) + n) * ξ i) ^ 2))) =
      ∑ k ∈ Finset.range K, (g k - g (k + 1)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [g]
    congr 2; congr 1; congr 1; ext i; congr 2; congr 1; push_cast; ring
  rw [hmatch, htele]
  have hg0 : g 0 ≤ 1 := by
    dsimp only [g]; rw [Real.exp_le_one_iff]
    have : 0 ≤ Real.pi * ∑ i : Fin d, (anisoScaleZ i ((0 : ℕ) + n - 1) * ξ i) ^ 2 :=
      mul_nonneg Real.pi_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  linarith [Real.exp_nonneg (-Real.pi * ∑ i : Fin d, (anisoScaleZ i ((K : ℕ) + n - 1) * ξ i) ^ 2)]

/-- Joint exponential-decay bound on the $L^2$ multiplier sum for dyadic difference
`contPolyMult d (2^k) - anisoGaussMultZ d k` against the shifted Gaussian LP multiplier
`gaussDiffMult d (k + n)`. -/
theorem exists_dyadic_diff_gaussDiff_sq_sum_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (n : ℤ) (ξ : Fin d → ℝ),
      ∑ k ∈ Finset.range K,
        ‖(contPolyMult d ((2 : ℝ) ^ (k : ℤ)) ξ - anisoGaussMultZ d (k : ℤ) ξ) *
          gaussDiffMult d ((k : ℤ) + n) ξ‖ ^ 2 ≤
        C * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ n.natAbs := by
  obtain ⟨C₁, hC₁, hdecay⟩ := exists_contPolyMult_sub_anisoGaussMultZ_decay hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set C : ℝ := max (max ((3 * Real.pi) ^ 2) (16 * (d : ℝ) / Real.pi)) (max (4 * Real.pi) (C₁ ^ 2))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity)
    ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C, hC_pos, fun K n ξ ↦ ?_⟩
  have hpt : ∀ k : ℤ,
      ‖contPolyMult d ((2 : ℝ) ^ k) ξ - anisoGaussMultZ d k ξ‖ ^ 2 *
          ‖gaussDiffMult d (k + n) ξ‖ ≤
        C * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ n.natAbs := fun k ↦ by
    have hdiff_le2 : ‖contPolyMult d ((2 : ℝ) ^ k) ξ - anisoGaussMultZ d k ξ‖ ≤ 2 := by
      have h1 : ‖contPolyMult d ((2 : ℝ) ^ k) ξ‖ ≤ 1 := norm_contPolyMult_le_one d _ ξ
      have h2 : ‖anisoGaussMultZ d k ξ‖ ≤ 1 := by
        change ‖(Real.exp (-Real.pi * ∑ j : Fin d, (anisoScaleZ j k * ξ j) ^ 2) : ℂ)‖ ≤ 1
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        have : 0 ≤ Real.pi * ∑ j : Fin d, (anisoScaleZ j k * ξ j) ^ 2 :=
          mul_nonneg Real.pi_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        linarith
      exact (norm_sub_le _ _).trans (by linarith)
    have hpsi1 : ‖gaussDiffMult d (k + n) ξ‖ ≤ 1 := norm_gaussDiffMult_le_one d _ ξ
    have h2pow_le : ∀ m : ℕ, (2 : ℝ) ^ (-(m : ℝ)) ≤ ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ m := fun m ↦ by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / (d : ℝ)))), ← Real.rpow_mul (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
      have hle : (1 / (d : ℝ)) * (m : ℝ) ≤ (m : ℝ) := by
        calc (1 / (d : ℝ)) * (m : ℝ) ≤ 1 * (m : ℝ) :=
              mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hd1 hd_pos.le) (Nat.cast_nonneg m)
          _ = (m : ℝ) := one_mul _
      linarith
    rcases le_or_gt (0 : ℤ) n with hn | hn
    · lift n to ℕ using hn
      simp only [Int.natAbs_natCast]
      by_cases ha : anisoFreqZ d k ξ ≤ (2 : ℝ) ^ (-((n : ℝ) / 2))
      · have hsm := (norm_contPolyMult_sub_anisoGaussMultZ_small d k ξ).trans
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
        have hsq : ‖contPolyMult d ((2 : ℝ) ^ k) ξ - anisoGaussMultZ d k ξ‖ ^ 2 ≤
            (3 * Real.pi) ^ 2 * (2 : ℝ) ^ (-(n : ℝ)) := by
          calc ‖contPolyMult d ((2 : ℝ) ^ k) ξ - anisoGaussMultZ d k ξ‖ ^ 2
              ≤ (3 * Real.pi * (2 : ℝ) ^ (-((n : ℝ) / 2))) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (hsm.trans (by gcongr)) 2
            _ = (3 * Real.pi) ^ 2 * ((2 : ℝ) ^ (-((n : ℝ) / 2))) ^ 2 := mul_pow _ _ 2
            _ = (3 * Real.pi) ^ 2 * (2 : ℝ) ^ (-(n : ℝ)) := by
                congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
                congr 1; push_cast; ring
        calc ‖contPolyMult d ((2 : ℝ) ^ k) ξ - anisoGaussMultZ d k ξ‖ ^ 2 *
              ‖gaussDiffMult d (k + ↑n) ξ‖
            ≤ ‖contPolyMult d ((2 : ℝ) ^ k) ξ - anisoGaussMultZ d k ξ‖ ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hpsi1 (sq_nonneg _)
          _ ≤ (3 * Real.pi) ^ 2 * (2 : ℝ) ^ (-(n : ℝ)) := by rwa [mul_one]
          _ ≤ C * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ n :=
              mul_le_mul ((le_max_left _ _).trans (le_max_left _ _)) (h2pow_le n)
                (by positivity) hC_pos.le
      · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · simp only [Nat.cast_zero, pow_zero, mul_one]
          have hC4 : (4 : ℝ) ≤ C := by
            have : (4 : ℝ) ≤ (3 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
            exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
          calc ‖contPolyMult d ((2 : ℝ) ^ k) ξ - anisoGaussMultZ d k ξ‖ ^ 2 *
                ‖gaussDiffMult d (k + 0) ξ‖
              ≤ 2 ^ 2 * 1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hdiff_le2 2) hpsi1
                (norm_nonneg _) (by norm_num)
            _ ≤ C := by linarith
        · push Not at ha
          have hscale : (2 : ℝ) ^ ((n : ℝ) / 2 - 1) ≤ anisoFreqZ d (k + (n : ℤ) - 1) ξ := by
            have hle : k ≤ k + (n : ℤ) - 1 := by omega
            have h1 := mul_anisoFreqZ_le_of_le hle ξ
            have hexp : (2 : ℝ) ^ (k + (n : ℤ) - 1 - k) = (2 : ℝ) ^ ((n : ℝ) - 1) := by
              rw [show k + (n : ℤ) - 1 - k = ((n : ℤ) - 1) by ring, ← Real.rpow_intCast]
              push_cast; rfl
            rw [hexp] at h1
            calc (2 : ℝ) ^ ((n : ℝ) / 2 - 1)
                = (2 : ℝ) ^ ((n : ℝ) - 1) * (2 : ℝ) ^ (-((n : ℝ) / 2)) := by
                  rw [← Real.rpow_add (by norm_num)]; congr 1; ring
              _ ≤ (2 : ℝ) ^ ((n : ℝ) - 1) * anisoFreqZ d k ξ :=
                  mul_le_mul_of_nonneg_left ha.le (by positivity)
              _ ≤ anisoFreqZ d (k + (n : ℤ) - 1) ξ := h1
          set Q : ℝ := ∑ i : Fin d, (anisoScaleZ i (k + (n : ℤ) - 1) * ξ i) ^ 2
          have hcs : anisoFreqZ d (k + (n : ℤ) - 1) ξ ^ 2 ≤ (d : ℝ) * Q :=
            anisoFreqZ_sq_le d (k + (n : ℤ) - 1) ξ
          have hQ_ge : (2 : ℝ) ^ ((n : ℝ) - 2) / (d : ℝ) ≤ Q := by
            rw [div_le_iff₀ hd_pos, mul_comm]
            calc (2 : ℝ) ^ ((n : ℝ) - 2)
                = ((2 : ℝ) ^ ((n : ℝ) / 2 - 1)) ^ 2 := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
              _ ≤ anisoFreqZ d (k + (n : ℤ) - 1) ξ ^ 2 := pow_le_pow_left₀ (by positivity) hscale 2
              _ ≤ (d : ℝ) * Q := hcs
          have hpsi_le : ‖gaussDiffMult d (k + (n : ℤ)) ξ‖ ≤
              (4 * (d : ℝ) / Real.pi) * (2 : ℝ) ^ (-(n : ℝ)) := by
            rw [gaussDiffMult_eq_real, Complex.norm_real,
              Real.norm_of_nonneg (gaussDiffMult_real_nonneg d _ ξ)]
            have h1 : Real.exp (-Real.pi * Q) -
                Real.exp (-Real.pi * ∑ i : Fin d, (anisoScaleZ i (k + ↑n) * ξ i) ^ 2) ≤
                Real.exp (-Real.pi * Q) := by
              linarith [Real.exp_nonneg
                (-Real.pi * ∑ i : Fin d, (anisoScaleZ i (k + ↑n) * ξ i) ^ 2)]
            have h2 : Real.exp (-Real.pi * Q) ≤ 1 / (Real.pi * Q) := by
              have hQpos : 0 < Real.pi * Q := lt_of_lt_of_le (by positivity)
                (mul_le_mul_of_nonneg_left hQ_ge Real.pi_pos.le)
              rw [le_div_iff₀ hQpos, mul_comm]
              have h3 : Real.pi * Q ≤ Real.exp (Real.pi * Q) := by
                linarith [Real.add_one_le_exp (Real.pi * Q)]
              have hmul : Real.exp (Real.pi * Q) * Real.exp (-Real.pi * Q) = 1 := by
                rw [← Real.exp_add, show Real.pi * Q + -Real.pi * Q = 0 by ring, Real.exp_zero]
              calc Real.pi * Q * Real.exp (-Real.pi * Q)
                  ≤ Real.exp (Real.pi * Q) * Real.exp (-Real.pi * Q) := by gcongr
                _ = 1 := hmul
            have h3 : 1 / (Real.pi * Q) ≤ (4 * (d : ℝ) / Real.pi) * (2 : ℝ) ^ (-(n : ℝ)) := by
              have hQpos : 0 < Real.pi * Q := lt_of_lt_of_le (by positivity)
                (mul_le_mul_of_nonneg_left hQ_ge Real.pi_pos.le)
              rw [div_le_iff₀ hQpos]
              have h2eq : (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) - 2) = 1 / 4 := by
                rw [← Real.rpow_add (by norm_num), show -(n : ℝ) + ((n : ℝ) - 2) = -2 by ring]
                norm_num
              calc (1 : ℝ) = (4 * (d : ℝ) / Real.pi) * ((2 : ℝ) ^ (-(n : ℝ)) *
                    (Real.pi * ((2 : ℝ) ^ ((n : ℝ) - 2) / (d : ℝ)))) := by
                    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
                    calc (1 : ℝ) = 4 * (1 / 4) := by norm_num
                      _ = 4 * ((2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) - 2)) := by rw [h2eq]
                      _ = _ := by field_simp [hpi, hd_pos.ne']
                _ ≤ (4 * (d : ℝ) / Real.pi) * ((2 : ℝ) ^ (-(n : ℝ)) * (Real.pi * Q)) := by gcongr
                _ = (4 * (d : ℝ) / Real.pi) * (2 : ℝ) ^ (-(n : ℝ)) * (Real.pi * Q) := by ring
            exact h1.trans (h2.trans h3)
          calc ‖contPolyMult d ((2 : ℝ) ^ k) ξ - anisoGaussMultZ d k ξ‖ ^ 2 *
                ‖gaussDiffMult d (k + ↑n) ξ‖
              ≤ 2 ^ 2 * ((4 * (d : ℝ) / Real.pi) * (2 : ℝ) ^ (-(n : ℝ))) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hdiff_le2 2) hpsi_le
                  (norm_nonneg _) (by norm_num)
            _ = (16 * (d : ℝ) / Real.pi) * (2 : ℝ) ^ (-(n : ℝ)) := by ring
            _ ≤ C * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ n :=
                mul_le_mul ((le_max_right _ _).trans (le_max_left _ _)) (h2pow_le n)
                  (by positivity) hC_pos.le
    · set m : ℕ := n.natAbs
      have hm_eq : n = -(m : ℤ) := by omega
      have hm_pos : 0 < m := by omega
      by_cases ha : anisoFreqZ d (k + n) ξ ≤ (2 : ℝ) ^ (-((m : ℝ) / 2))
      · have hpsi_le : ‖gaussDiffMult d (k + n) ξ‖ ≤ Real.pi * (2 : ℝ) ^ (-(m : ℝ)) := by
          set Q₁ : ℝ := ∑ i : Fin d, (anisoScaleZ i (k + n) * ξ i) ^ 2
          have hQ₁_le : Q₁ ≤ (2 : ℝ) ^ (-(m : ℝ)) := by
            have h1 : Q₁ ≤ anisoFreqZ d (k + n) ξ ^ 2 := by
              calc Q₁ = ∑ i : Fin d, (anisoScaleZ i (k + n) * |ξ i|) ^ 2 :=
                    Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, mul_pow, sq_abs]
                _ ≤ (∑ i : Fin d, anisoScaleZ i (k + n) * |ξ i|) ^ 2 :=
                    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦
                      mul_nonneg (anisoScaleZ_pos i _).le (abs_nonneg _)
            calc Q₁ ≤ ((2 : ℝ) ^ (-((m : ℝ) / 2))) ^ 2 :=
                  h1.trans (pow_le_pow_left₀ (anisoFreqZ_nonneg _ _ _) ha 2)
              _ = (2 : ℝ) ^ (-(m : ℝ)) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
          rw [gaussDiffMult_eq_real, Complex.norm_real,
            Real.norm_of_nonneg (gaussDiffMult_real_nonneg d _ ξ)]
          have h1 : Real.exp (-Real.pi *
              ∑ i : Fin d, (anisoScaleZ i (k + n - 1) * ξ i) ^ 2) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have : 0 ≤ Real.pi * ∑ i : Fin d, (anisoScaleZ i (k + n - 1) * ξ i) ^ 2 :=
              mul_nonneg Real.pi_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            linarith
          have h2 : 1 - Real.pi * Q₁ ≤ Real.exp (-Real.pi * Q₁) := by
            linarith [Real.add_one_le_exp (-Real.pi * Q₁)]
          nlinarith [Real.pi_pos]
        calc ‖contPolyMult d ((2 : ℝ) ^ k) ξ - anisoGaussMultZ d k ξ‖ ^ 2 *
              ‖gaussDiffMult d (k + n) ξ‖
            ≤ 2 ^ 2 * (Real.pi * (2 : ℝ) ^ (-(m : ℝ))) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hdiff_le2 2) hpsi_le
                (norm_nonneg _) (by norm_num)
          _ = (4 * Real.pi) * (2 : ℝ) ^ (-(m : ℝ)) := by ring
          _ ≤ C * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ m :=
              mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) (h2pow_le m)
                (by positivity) hC_pos.le
      · push Not at ha
        have hscale : (2 : ℝ) ^ ((m : ℝ) / 2) ≤ anisoFreqZ d k ξ := by
          have hle : k + n ≤ k := by omega
          have h1 := mul_anisoFreqZ_le_of_le hle ξ
          have hexp : (2 : ℝ) ^ (k - (k + n)) = (2 : ℝ) ^ (m : ℝ) := by
            rw [show k - (k + n) = (m : ℤ) by omega, ← Real.rpow_intCast]; push_cast; rfl
          rw [hexp] at h1
          calc (2 : ℝ) ^ ((m : ℝ) / 2)
              = (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-((m : ℝ) / 2)) := by
                rw [← Real.rpow_add (by norm_num)]; congr 1; ring
            _ ≤ (2 : ℝ) ^ (m : ℝ) * anisoFreqZ d (k + n) ξ :=
                mul_le_mul_of_nonneg_left ha.le (by positivity)
            _ ≤ anisoFreqZ d k ξ := h1
        have hdec := hdecay k ξ
        have hrpow : (1 + anisoFreqZ d k ξ) ^ (-(1 / (d : ℝ))) ≤
            (2 : ℝ) ^ (-((m : ℝ) / (2 * (d : ℝ)))) := by
          calc (1 + anisoFreqZ d k ξ) ^ (-(1 / (d : ℝ)))
              ≤ ((2 : ℝ) ^ ((m : ℝ) / 2)) ^ (-(1 / (d : ℝ))) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
                  (neg_nonpos.mpr (by positivity))
            _ = (2 : ℝ) ^ (-((m : ℝ) / (2 * (d : ℝ)))) := by
                rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
        have hsq : ‖contPolyMult d ((2 : ℝ) ^ k) ξ - anisoGaussMultZ d k ξ‖ ^ 2 ≤
            C₁ ^ 2 * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ m := by
          calc ‖contPolyMult d ((2 : ℝ) ^ k) ξ - anisoGaussMultZ d k ξ‖ ^ 2
              ≤ (C₁ * (2 : ℝ) ^ (-((m : ℝ) / (2 * (d : ℝ))))) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (hdec.trans (by gcongr)) 2
            _ = C₁ ^ 2 * ((2 : ℝ) ^ (-((m : ℝ) / (2 * (d : ℝ))))) ^ 2 := mul_pow _ _ 2
            _ = C₁ ^ 2 * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ m := by
                congr 1
                rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                  ← Real.rpow_mul (by norm_num)]
                congr 1; push_cast; ring
        calc ‖contPolyMult d ((2 : ℝ) ^ k) ξ - anisoGaussMultZ d k ξ‖ ^ 2 *
              ‖gaussDiffMult d (k + n) ξ‖
            ≤ ‖contPolyMult d ((2 : ℝ) ^ k) ξ - anisoGaussMultZ d k ξ‖ ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hpsi1 (sq_nonneg _)
          _ ≤ C₁ ^ 2 * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ m := by rwa [mul_one]
          _ ≤ C * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ m :=
              mul_le_mul_of_nonneg_right
                ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
  calc ∑ k ∈ Finset.range K,
        ‖(contPolyMult d ((2 : ℝ) ^ (k : ℤ)) ξ - anisoGaussMultZ d (k : ℤ) ξ) *
          gaussDiffMult d ((k : ℤ) + n) ξ‖ ^ 2
      = ∑ k ∈ Finset.range K,
          (‖contPolyMult d ((2 : ℝ) ^ (k : ℤ)) ξ - anisoGaussMultZ d (k : ℤ) ξ‖ ^ 2 *
            ‖gaussDiffMult d ((k : ℤ) + n) ξ‖) * ‖gaussDiffMult d ((k : ℤ) + n) ξ‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_mul, mul_pow]; ring
    _ ≤ ∑ k ∈ Finset.range K,
          (C * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ n.natAbs) * ‖gaussDiffMult d ((k : ℤ) + n) ξ‖ :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hpt k) (norm_nonneg _)
    _ = (C * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ n.natAbs) *
          ∑ k ∈ Finset.range K, ‖gaussDiffMult d ((k : ℤ) + n) ξ‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ (C * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ n.natAbs) * 1 :=
        mul_le_mul_of_nonneg_left (sum_norm_gaussDiffMult_le_one d K n ξ) (by positivity)
    _ = C * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ n.natAbs := mul_one _

/-- Uniform $L^2$ multiplier sum bound for `contPolyMult d (2^k) - anisoGaussMultZ d k`
over any finite range `Finset.range K`. -/
theorem exists_dyadic_diff_sq_sum_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (ξ : Fin d → ℝ),
      ∑ k ∈ Finset.range K,
        ‖contPolyMult d ((2 : ℝ) ^ (k : ℤ)) ξ - anisoGaussMultZ d (k : ℤ) ξ‖ ^ 2 ≤ C := by
  obtain ⟨C₁, hC₁, hdecay⟩ := exists_contPolyMult_sub_anisoGaussMultZ_decay hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set r : ℝ := (2 : ℝ) ^ (-(2 / (d : ℝ)))
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (by positivity))
  set A : ℝ := max ((3 * Real.pi * (2 : ℝ) ^ d) ^ 2) (C₁ ^ 2)
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨2 * A / (1 - r), div_pos (mul_pos two_pos hA0) (by linarith), fun K ξ ↦ ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ
    have hzero : ∀ k : ℕ, contPolyMult d ((2 : ℝ) ^ (k : ℤ)) 0 - anisoGaussMultZ d (k : ℤ) 0 = 0 :=
      fun k ↦ by
        rw [contPolyMult_apply, anisoGaussMultZ_zero]; simp
    simp only [hzero, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
    exact div_nonneg (mul_nonneg zero_le_two hA0.le) (by linarith)
  · have ha0_pos : 0 < anisoFreqZ d 0 ξ := by
      have hex : ∃ j : Fin d, ξ j ≠ 0 := by
        by_contra hall; push Not at hall; exact hξ (funext hall)
      obtain ⟨j₀, hj₀⟩ := hex
      have hterm : 0 < anisoScaleZ j₀ 0 * |ξ j₀| :=
        mul_pos (anisoScaleZ_pos j₀ 0) (abs_pos.mpr hj₀)
      exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun j ↦ anisoScaleZ j 0 * |ξ j|)
        (fun j _ ↦ mul_nonneg (anisoScaleZ_pos j 0).le (abs_nonneg _)) (Finset.mem_univ j₀))
    have hex_j : ∃ j₀ : ℤ, 1 ≤ anisoFreqZ d j₀ ξ ∧ anisoFreqZ d (j₀ - 1) ξ < 1 := by
      obtain ⟨N, hN⟩ := exists_nat_gt (max (anisoFreqZ d 0 ξ) (anisoFreqZ d 0 ξ)⁻¹)
      have hhi : 1 ≤ anisoFreqZ d (N : ℤ) ξ := by
        have h1 := mul_anisoFreqZ_le_of_le (show (0 : ℤ) ≤ (N : ℤ) by omega) ξ
        rw [sub_zero, zpow_natCast] at h1
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ N * anisoFreqZ d 0 ξ := by
          have h2N : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
          have hinv : (anisoFreqZ d 0 ξ)⁻¹ < (2 : ℝ) ^ N :=
            (le_max_right _ _).trans_lt (hN.trans h2N)
          rw [inv_lt_iff_one_lt_mul₀' ha0_pos] at hinv; linarith
        exact h2.trans h1
      have hlo : anisoFreqZ d (-(N : ℤ)) ξ < 1 := by
        have h1 := anisoFreqZ_le_of_le (show -(N : ℤ) ≤ (0 : ℤ) by omega) ξ
        rw [sub_zero, zpow_neg, zpow_natCast] at h1
        have h2N : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
        have haN : anisoFreqZ d 0 ξ < (2 : ℝ) ^ N :=
          (le_max_left _ _).trans_lt (hN.trans h2N)
        calc anisoFreqZ d (-(N : ℤ)) ξ
            ≤ ((2 : ℝ) ^ N)⁻¹ * anisoFreqZ d 0 ξ := h1
          _ < ((2 : ℝ) ^ N)⁻¹ * (2 : ℝ) ^ N :=
              mul_lt_mul_of_pos_left haN (by positivity)
          _ = 1 := inv_mul_cancel₀ (by positivity)
      let P : ℕ → Prop := fun m ↦ 1 ≤ anisoFreqZ d (-(N : ℤ) + (m : ℤ)) ξ
      classical
      have hex_m : ∃ m : ℕ, P m := by
        refine ⟨2 * N, ?_⟩
        dsimp only [P]
        rwa [show -(N : ℤ) + ((2 * N : ℕ) : ℤ) = (N : ℤ) by omega]
      let m₀ := Nat.find hex_m
      have hm₀ : P m₀ := Nat.find_spec hex_m
      have hm₀_pos : 0 < m₀ := by
        by_contra h0; simp only [not_lt, Nat.le_zero] at h0
        have hP0 : P 0 := h0 ▸ hm₀
        simp only [P, Nat.cast_zero, add_zero] at hP0
        linarith
      have hprev : ¬ P (m₀ - 1) := Nat.find_min hex_m (by omega)
      refine ⟨-(N : ℤ) + (m₀ : ℤ), hm₀, ?_⟩
      have heq : -(N : ℤ) + (m₀ : ℤ) - 1 = -(N : ℤ) + ((m₀ - 1 : ℕ) : ℤ) := by omega
      rw [heq]; exact not_le.mp hprev
    obtain ⟨j₀, hj₀_ge, hj₀_lt⟩ := hex_j
    have hpt_k : ∀ k : ℤ,
        ‖contPolyMult d ((2 : ℝ) ^ k) ξ - anisoGaussMultZ d k ξ‖ ^ 2 ≤
          A * r ^ (k - j₀).natAbs := fun k ↦ by
      rcases le_or_gt j₀ k with hk | hk
      · have hscale : (2 : ℝ) ^ (k - j₀) ≤ anisoFreqZ d k ξ := by
          calc (2 : ℝ) ^ (k - j₀) = (2 : ℝ) ^ (k - j₀) * 1 := (mul_one _).symm
            _ ≤ (2 : ℝ) ^ (k - j₀) * anisoFreqZ d j₀ ξ :=
                mul_le_mul_of_nonneg_left hj₀_ge (by positivity)
            _ ≤ anisoFreqZ d k ξ := mul_anisoFreqZ_le_of_le hk ξ
        have hdec := hdecay k ξ
        have hnat : (k - j₀ : ℤ) = ((k - j₀).natAbs : ℤ) := by omega
        have hrpow : (1 + anisoFreqZ d k ξ) ^ (-(1 / (d : ℝ))) ≤
            ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ (k - j₀).natAbs := by
          calc (1 + anisoFreqZ d k ξ) ^ (-(1 / (d : ℝ)))
              ≤ ((2 : ℝ) ^ ((k - j₀).natAbs : ℝ)) ^ (-(1 / (d : ℝ))) := by
                refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_
                  (neg_nonpos.mpr (by positivity))
                rw [Real.rpow_natCast, ← zpow_natCast, ← hnat]; linarith
            _ = ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ (k - j₀).natAbs := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                  ← Real.rpow_mul (by norm_num)]; congr 1; ring
        calc ‖contPolyMult d ((2 : ℝ) ^ k) ξ - anisoGaussMultZ d k ξ‖ ^ 2
            ≤ (C₁ * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ (k - j₀).natAbs) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hdec.trans (by gcongr)) 2
          _ = C₁ ^ 2 * r ^ (k - j₀).natAbs := by
              rw [mul_pow]; congr 1
              rw [← pow_mul, mul_comm, pow_mul]
              congr 1; dsimp only [r]
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
          _ ≤ A * r ^ (k - j₀).natAbs :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · have hle : k ≤ j₀ - 1 := by omega
        have h1 := anisoFreqZ_le_of_le hle ξ
        have hsm := (norm_contPolyMult_sub_anisoGaussMultZ_small d k ξ).trans
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
        have hnat : k - (j₀ - 1) = -(((k - j₀).natAbs : ℤ) - 1) := by omega
        have hbound : anisoFreqZ d k ξ ≤
            (2 : ℝ) ^ d * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ (k - j₀).natAbs := by
          have h2 : anisoFreqZ d k ξ ≤ (2 : ℝ) ^ (k - (j₀ - 1)) :=
            h1.trans (mul_le_of_le_one_right (by positivity) hj₀_lt.le)
          refine h2.trans ?_
          rw [hnat, ← Real.rpow_intCast, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / (d : ℝ)))),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ) d,
            ← Real.rpow_add (by norm_num)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
          rw [Int.cast_neg, Int.cast_sub, Int.cast_natCast, Int.cast_one]
          have hm1 : (1 : ℝ) ≤ ((k - j₀).natAbs : ℝ) := by
            have : 1 ≤ (k - j₀).natAbs := by omega
            exact_mod_cast this
          have hinv : (1 / (d : ℝ)) * ((k - j₀).natAbs : ℝ) ≤ ((k - j₀).natAbs : ℝ) := by
            calc (1 / (d : ℝ)) * ((k - j₀).natAbs : ℝ) ≤ 1 * ((k - j₀).natAbs : ℝ) :=
                  mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hd1 hd_pos.le) (by linarith)
              _ = ((k - j₀).natAbs : ℝ) := one_mul _
          linarith
        calc ‖contPolyMult d ((2 : ℝ) ^ k) ξ - anisoGaussMultZ d k ξ‖ ^ 2
            ≤ (3 * Real.pi * ((2 : ℝ) ^ d * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ (k - j₀).natAbs)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hsm.trans (by gcongr)) 2
          _ = (3 * Real.pi * (2 : ℝ) ^ d) ^ 2 * r ^ (k - j₀).natAbs := by
              rw [← mul_assoc, mul_pow]; congr 1
              rw [← pow_mul, mul_comm, pow_mul]
              congr 1; dsimp only [r]
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
          _ ≤ A * r ^ (k - j₀).natAbs :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    set M : ℕ := K + j₀.natAbs + 1
    have hsplit : ∑ k ∈ Finset.range K, r ^ ((k : ℤ) - j₀).natAbs ≤
        2 * ∑ m ∈ Finset.range M, r ^ m := by
      have hpos_part : ∑ k ∈ (Finset.range K).filter (fun k : ℕ ↦ j₀ ≤ (k : ℤ)),
          r ^ ((k : ℤ) - j₀).natAbs ≤ ∑ m ∈ Finset.range M, r ^ m := by
        let φ : ℕ → ℕ := fun k ↦ ((k : ℤ) - j₀).natAbs
        have hinj : Set.InjOn φ ↑((Finset.range K).filter (fun k : ℕ ↦ j₀ ≤ (k : ℤ))) := by
          intro a ha b hb hab
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          dsimp only [φ] at hab; omega
        have hsub : ((Finset.range K).filter (fun k : ℕ ↦ j₀ ≤ (k : ℤ))).image φ ⊆
            Finset.range M := by
          intro m hm
          rw [Finset.mem_image] at hm
          obtain ⟨k, hk, rfl⟩ := hm
          rw [Finset.mem_filter, Finset.mem_range] at hk
          rw [Finset.mem_range]; dsimp only [φ, M]; omega
        rw [← Finset.sum_image (f := fun m ↦ r ^ m) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hr0 _
      have hneg_part : ∑ k ∈ (Finset.range K).filter (fun k : ℕ ↦ ¬ j₀ ≤ (k : ℤ)),
          r ^ ((k : ℤ) - j₀).natAbs ≤ ∑ m ∈ Finset.range M, r ^ m := by
        let φ : ℕ → ℕ := fun k ↦ ((k : ℤ) - j₀).natAbs
        have hinj : Set.InjOn φ ↑((Finset.range K).filter (fun k : ℕ ↦ ¬ j₀ ≤ (k : ℤ))) := by
          intro a ha b hb hab
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          dsimp only [φ] at hab; omega
        have hsub : ((Finset.range K).filter (fun k : ℕ ↦ ¬ j₀ ≤ (k : ℤ))).image φ ⊆
            Finset.range M := by
          intro m hm
          rw [Finset.mem_image] at hm
          obtain ⟨k, hk, rfl⟩ := hm
          rw [Finset.mem_filter, Finset.mem_range] at hk
          rw [Finset.mem_range]; dsimp only [φ, M]; omega
        rw [← Finset.sum_image (f := fun m ↦ r ^ m) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hr0 _
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range K) (fun k : ℕ ↦ j₀ ≤ (k : ℤ))]
      linarith
    have hgeom : ∑ m ∈ Finset.range M, r ^ m ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr1.ne, one_div, ← neg_div_neg_eq, neg_sub, neg_sub,
        div_le_iff₀ (by linarith)]
      have : (1 - r)⁻¹ * (1 - r) = 1 := inv_mul_cancel₀ (by linarith)
      linarith [pow_nonneg hr0 M]
    calc ∑ k ∈ Finset.range K,
          ‖contPolyMult d ((2 : ℝ) ^ (k : ℤ)) ξ - anisoGaussMultZ d (k : ℤ) ξ‖ ^ 2
        ≤ ∑ k ∈ Finset.range K, A * r ^ ((k : ℤ) - j₀).natAbs :=
          Finset.sum_le_sum fun k _ ↦ hpt_k (k : ℤ)
      _ = A * ∑ k ∈ Finset.range K, r ^ ((k : ℤ) - j₀).natAbs := (Finset.mul_sum _ _ _).symm
      _ ≤ A * (2 * ∑ m ∈ Finset.range M, r ^ m) := mul_le_mul_of_nonneg_left hsplit hA0.le
      _ ≤ A * (2 * (1 / (1 - r))) := by gcongr
      _ = 2 * A / (1 - r) := by ring


end

end MeasureTheory.ContPolyCurve
