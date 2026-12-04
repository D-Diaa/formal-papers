module

public import PaperLib.Probability.CentralLimitTheorem.BivariateCramer
public import PaperLib.Probability.CentralLimitTheorem.EdgeworthCumulants
public import PaperLib.Probability.CentralLimitTheorem.EdgeworthGaussian
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Probability.HasLaw

import PaperLib.Probability.CentralLimitTheorem.EdgeworthLowFreq
import PaperLib.Probability.CentralLimitTheorem.EdgeworthSmoothShift
import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Smoothing
import PaperLib.Probability.Moments.StudentStatistic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Uniform Two-Term Edgeworth Expansion for Studentized Sample Means

Asymptotic two-term `O(n ^ (-3/2))` Edgeworth expansion for the Studentized sample mean
`√n (X̄ - μ) / σ̂` (equivalently `-√n Ȳ ≤ z σ̂_Y` and `-√n Ȳ < z σ̂_Y`) uniformly over compact
evaluation intervals `z ∈ [-R, R]` and all probability spaces `(Ω, P)` carrying i.i.d.
observations with finite eighth moment and the squared-pair bivariate Cramér condition
`HasSqPairCramerCondition ν id`.

## Main declarations

* `ProbabilityTheory.exists_abs_measureReal_studentized_sub_edgeworthCdf_le`: uniform
  `O(n ^ (-3/2))` Edgeworth approximation for both `≤` and `<` tail events of standardized
  Studentized sample means across all probability spaces `(Ω, P)` and `z ∈ [-R, R]`.
* `ProbabilityTheory.exists_abs_measureReal_studentized_sub_edgeworthCdf_le_of_sqPairCramer`:
  general unstandardized two-term Edgeworth expansion for `P.real {ω | μ ≤ X̄ + z σ̂ / √n}`
  and `P.real {ω | μ < X̄ + z σ̂ / √n}` on `z ∈ [-R, R]` under `MemLp id 8 ν` and
  `HasSqPairCramerCondition ν id`.
* `ProbabilityTheory.exists_nontrivial_studentizedEdgeworth`: concrete standard-Gaussian witness
  on `Measure.pi`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Algebraic Self-Normalized Equivalence and Square-Root Taylor Remainder -/

section StudentizedAlgebra

private lemma sqrt_one_add_sub_taylor_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.sqrt (1 + u) - (1 + u / 2 - u ^ 2 / 8)| ≤ |u| ^ 3 / 4 := by
  have hu1 := abs_le.mp hu
  have h1u : 0 < 1 + u := by linarith
  have hs_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 + u) := Real.le_sqrt_of_sq_le (by linarith)
  let p : ℝ := 1 + u / 2 - u ^ 2 / 8
  have hu2 : u ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs u]; exact (pow_le_pow_left₀ (abs_nonneg u) hu 2).trans_eq (by norm_num)
  have hp_ge : (1 / 2 : ℝ) ≤ p := by dsimp [p]; linarith
  have hden : (1 : ℝ) ≤ Real.sqrt (1 + u) + p := by linarith
  have hsq : (Real.sqrt (1 + u) - p) * (Real.sqrt (1 + u) + p) = u ^ 3 * (8 - u) / 64 := by
    rw [show (Real.sqrt (1 + u) - p) * (Real.sqrt (1 + u) + p) =
      Real.sqrt (1 + u) ^ 2 - p ^ 2 by ring, Real.sq_sqrt h1u.le]
    dsimp [p]; ring
  have hdiff : Real.sqrt (1 + u) - p = u ^ 3 * (8 - u) / (64 * (Real.sqrt (1 + u) + p)) := by
    have hsp : Real.sqrt (1 + u) + p ≠ 0 := by linarith
    rw [eq_div_iff (mul_ne_zero (by norm_num) hsp)]
    linarith [hsq]
  rw [show 1 + u / 2 - u ^ 2 / 8 = p from rfl, hdiff, abs_div, abs_mul, abs_pow,
    abs_of_pos (by positivity : 0 < 64 * (Real.sqrt (1 + u) + p))]
  have h8u : |8 - u| ≤ 9 := (abs_sub 8 u).trans (by norm_num; linarith)
  have h64 : (64 : ℝ) ≤ 64 * (Real.sqrt (1 + u) + p) := by linarith
  calc |u| ^ 3 * |8 - u| / (64 * (Real.sqrt (1 + u) + p))
      ≤ |u| ^ 3 * 9 / 64 := div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left h8u (pow_nonneg (abs_nonneg u) 3)) (by norm_num) h64
    _ ≤ |u| ^ 3 / 4 := by linarith [pow_nonneg (abs_nonneg u) 3]

private lemma sampleMean_fin_eq_div {n : ℕ} (y : Fin n → ℝ) :
    sampleMean y = (∑ i : Fin n, y i) / (n : ℝ) := by
  simp [sampleMean_apply, Fintype.card_fin]

private lemma sampleVariance_fin_eq {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ) :
    let U := (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, y i
    let V := (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, (y i ^ 2 - 1)
    sampleVariance y = (1 + V / Real.sqrt (n : ℝ)) - U ^ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hrn_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hmean : sampleMean y = finsetSampleMean Finset.univ y := by
    simp [sampleMean_apply, finsetSampleMean_apply]
  have hsum1 : ∑ i : Fin n, (y i ^ 2 - 1) = (∑ i : Fin n, y i ^ 2) - (n : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  rw [sampleVariance_def, sampleCentralMoment_def, Fintype.card_fin, hmean,
    sum_sq_sub_finsetSampleMean Finset.univ y, Finset.card_univ, Fintype.card_fin]
  dsimp only
  rw [hsum1]
  field_simp [hn_pos.ne', hrn_pos.ne']
  rw [hrn_sq]
  ring

private lemma studentized_pivot_le_iff_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x)
    (y : Fin n → ℝ) :
    let U := (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, y i;
    let V := (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, (y i ^ 2 - 1);
    (-Real.sqrt (n : ℝ)) * sampleMean y ≤ x * Real.sqrt (sampleVariance y) ↔
      (-Real.sqrt (1 + x ^ 2 / (n : ℝ))) * U -
        x * (Real.sqrt (1 + V / Real.sqrt (n : ℝ)) - 1) ≤ x := by
  intro U V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hrn_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hU_eq : (-Real.sqrt (n : ℝ)) * sampleMean y = -U := by
    dsimp only [U]
    rw [sampleMean_fin_eq_div]
    field_simp [hn_pos.ne', hrn_pos.ne']
    rw [hrn_sq]
    ring
  have hR_iff :
      ((-Real.sqrt (1 + x ^ 2 / (n : ℝ))) * U -
        x * (Real.sqrt (1 + V / Real.sqrt (n : ℝ)) - 1) ≤ x) ↔
        (-Real.sqrt (1 + x ^ 2 / (n : ℝ))) * U ≤ x * Real.sqrt (1 + V / Real.sqrt (n : ℝ)) := by
    constructor <;> intro h <;> linarith
  rw [hU_eq, hR_iff]
  let v := sampleVariance y
  let w := 1 + V / Real.sqrt (n : ℝ)
  have hv : 0 ≤ v := sampleVariance_nonneg y
  have hv_eq : v = w - U ^ 2 / (n : ℝ) := sampleVariance_fin_eq hn y
  have hw : 0 ≤ w := by linarith [hv, div_nonneg (sq_nonneg U) hn_pos.le]
  have hsq_diff : (x * Real.sqrt w) ^ 2 - ((-Real.sqrt (1 + x ^ 2 / (n : ℝ))) * U) ^ 2 =
      (x * Real.sqrt v) ^ 2 - (-U) ^ 2 := by
    rw [show (x * Real.sqrt w) ^ 2 = x ^ 2 * Real.sqrt w ^ 2 by ring,
      show ((-Real.sqrt (1 + x ^ 2 / (n : ℝ))) * U) ^ 2 =
        Real.sqrt (1 + x ^ 2 / (n : ℝ)) ^ 2 * U ^ 2 by ring,
      show (x * Real.sqrt v) ^ 2 = x ^ 2 * Real.sqrt v ^ 2 by ring,
      Real.sq_sqrt hw, Real.sq_sqrt (by positivity), Real.sq_sqrt hv, neg_sq, hv_eq]
    ring
  rcases lt_trichotomy U 0 with hU | hU | hU
  · have h1 : 0 ≤ -U := by linarith
    have h2 : 0 ≤ (-Real.sqrt (1 + x ^ 2 / (n : ℝ))) * U :=
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Real.sqrt_nonneg _)) hU.le
    have h3 : 0 ≤ x * Real.sqrt v := mul_nonneg hx (Real.sqrt_nonneg _)
    have h4 : 0 ≤ x * Real.sqrt w := mul_nonneg hx (Real.sqrt_nonneg _)
    rw [← sq_le_sq₀ h1 h3, ← sq_le_sq₀ h2 h4]
    constructor <;> intro h <;> linarith [hsq_diff]
  · have hvw : sampleVariance y = 1 + V / Real.sqrt (n : ℝ) := by change v = w; rw [hv_eq, hU]; ring
    simp only [hU, neg_zero, mul_zero, hvw]
  · have hsqrt_pos : 0 < Real.sqrt (1 + x ^ 2 / (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hL : -U ≤ x * Real.sqrt v := by linarith [mul_nonneg hx (Real.sqrt_nonneg v)]
    have hR : (-Real.sqrt (1 + x ^ 2 / (n : ℝ))) * U ≤ x * Real.sqrt w := by
      have : (-Real.sqrt (1 + x ^ 2 / (n : ℝ))) * U ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsqrt_pos.le) hU.le
      linarith [mul_nonneg hx (Real.sqrt_nonneg w)]
    exact iff_of_true hL hR

private lemma studentized_pivot_lt_iff_lt {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x)
    (y : Fin n → ℝ) :
    let U := (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, y i;
    let V := (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, (y i ^ 2 - 1);
    (-Real.sqrt (n : ℝ)) * sampleMean y < x * Real.sqrt (sampleVariance y) ↔
      (-Real.sqrt (1 + x ^ 2 / (n : ℝ))) * U -
        x * (Real.sqrt (1 + V / Real.sqrt (n : ℝ)) - 1) < x := by
  intro U V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hrn_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hU_eq : (-Real.sqrt (n : ℝ)) * sampleMean y = -U := by
    dsimp only [U]
    rw [sampleMean_fin_eq_div]
    field_simp [hn_pos.ne', hrn_pos.ne']
    rw [hrn_sq]
    ring
  have hR_iff :
      ((-Real.sqrt (1 + x ^ 2 / (n : ℝ))) * U -
        x * (Real.sqrt (1 + V / Real.sqrt (n : ℝ)) - 1) < x) ↔
        (-Real.sqrt (1 + x ^ 2 / (n : ℝ))) * U < x * Real.sqrt (1 + V / Real.sqrt (n : ℝ)) := by
    constructor <;> intro h <;> linarith
  rw [hU_eq, hR_iff]
  let v := sampleVariance y
  let w := 1 + V / Real.sqrt (n : ℝ)
  have hv : 0 ≤ v := sampleVariance_nonneg y
  have hv_eq : v = w - U ^ 2 / (n : ℝ) := sampleVariance_fin_eq hn y
  have hw : 0 ≤ w := by linarith [hv, div_nonneg (sq_nonneg U) hn_pos.le]
  have hsq_diff : (x * Real.sqrt w) ^ 2 - ((-Real.sqrt (1 + x ^ 2 / (n : ℝ))) * U) ^ 2 =
      (x * Real.sqrt v) ^ 2 - (-U) ^ 2 := by
    rw [show (x * Real.sqrt w) ^ 2 = x ^ 2 * Real.sqrt w ^ 2 by ring,
      show ((-Real.sqrt (1 + x ^ 2 / (n : ℝ))) * U) ^ 2 =
        Real.sqrt (1 + x ^ 2 / (n : ℝ)) ^ 2 * U ^ 2 by ring,
      show (x * Real.sqrt v) ^ 2 = x ^ 2 * Real.sqrt v ^ 2 by ring,
      Real.sq_sqrt hw, Real.sq_sqrt (by positivity), Real.sq_sqrt hv, neg_sq, hv_eq]
    ring
  rcases lt_trichotomy U 0 with hU | hU | hU
  · have h1 : 0 ≤ -U := by linarith
    have h2 : 0 ≤ (-Real.sqrt (1 + x ^ 2 / (n : ℝ))) * U :=
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Real.sqrt_nonneg _)) hU.le
    have h3 : 0 ≤ x * Real.sqrt v := mul_nonneg hx (Real.sqrt_nonneg _)
    have h4 : 0 ≤ x * Real.sqrt w := mul_nonneg hx (Real.sqrt_nonneg _)
    rw [← not_le, ← not_le, ← sq_le_sq₀ h3 h1, ← sq_le_sq₀ h4 h2]
    constructor <;> intro h hn_le <;> apply h <;> linarith [hsq_diff]
  · have hvw : sampleVariance y = 1 + V / Real.sqrt (n : ℝ) := by change v = w; rw [hv_eq, hU]; ring
    simp only [hU, neg_zero, mul_zero, hvw]
  · have hsqrt_pos : 0 < Real.sqrt (1 + x ^ 2 / (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hL : -U < x * Real.sqrt v := by linarith [mul_nonneg hx (Real.sqrt_nonneg v)]
    have hR : (-Real.sqrt (1 + x ^ 2 / (n : ℝ))) * U < x * Real.sqrt w := by
      have : (-Real.sqrt (1 + x ^ 2 / (n : ℝ))) * U < 0 :=
        mul_neg_of_neg_of_pos (neg_lt_zero.mpr hsqrt_pos) hU
      linarith [mul_nonneg hx (Real.sqrt_nonneg w)]
    exact iff_of_true hL hR

private lemma rpow_neg_three_halves_eq_inv_pow3 (n : ℕ) :
    (n : ℝ) ^ (-(3 / 2 : ℝ)) = (Real.sqrt (n : ℝ))⁻¹ ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg n), ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1; norm_num

private lemma studentizedExactStat_abs_sub_le {Ω : Type*} (Y : ℕ → Ω → ℝ) {n : ℕ}
    (hn : 16 ≤ n) {R x : ℝ} (hx : x ∈ Set.Icc 0 R) (u : Ω)
    (hV1 : |(Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range (n / 2), (Y i u ^ 2 - 1)| ≤
      Real.sqrt (n : ℝ) / 4)
    (hV2 : |(Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.Ico (n / 2) n, (Y i u ^ 2 - 1)| ≤
      Real.sqrt (n : ℝ) / 4) :
    let y : Fin n → ℝ := fun i ↦ Y i.1 u
    let U := (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, y i
    let V := (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, (y i ^ 2 - 1)
    let S_exact := -Real.sqrt (1 + x ^ 2 / (n : ℝ)) * U -
      x * (Real.sqrt (1 + V / Real.sqrt (n : ℝ)) - 1)
    let β₀ := R * (n : ℝ) ^ (-(3 / 2 : ℝ))
    studentizedSmoothShift Y n x (-β₀) u ≤ S_exact ∧
      S_exact ≤ studentizedSmoothShift Y n x β₀ u := by
  intro y U V S_exact β₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hrn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hrn_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  let V₁ := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range (n / 2), (Y i u ^ 2 - 1)
  let V₂ := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.Ico (n / 2) n, (Y i u ^ 2 - 1)
  let V_full := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (Y i u ^ 2 - 1)
  let L_full := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n,
    (-Real.sqrt (1 + x ^ 2 / (n : ℝ)) * Y i u - (x / (2 * Real.sqrt (n : ℝ))) * (Y i u ^ 2 - 1))
  have hU_eq : U = (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, Y i u := by
    dsimp [U, y]; congr 1; exact Fin.sum_univ_eq_sum_range (fun k ↦ Y k u) n
  have hV_eq : V = V_full := by
    dsimp [V, V_full, y]; congr 1; exact Fin.sum_univ_eq_sum_range (fun k ↦ Y k u ^ 2 - 1) n
  have hV_split : V_full = V₁ + V₂ := by
    dsimp [V_full, V₁, V₂]
    rw [← mul_add, Finset.sum_range_add_sum_Ico _ (Nat.div_le_self n 2)]
  have hV_abs : |V / Real.sqrt (n : ℝ)| ≤ 1 / 2 := by
    rw [hV_eq, hV_split, abs_div, abs_of_pos hrn_pos, div_le_iff₀ hrn_pos]
    exact (abs_add_le V₁ V₂).trans (by linarith)
  have hL_eq : L_full = -Real.sqrt (1 + x ^ 2 / (n : ℝ)) * U -
      (x / (2 * Real.sqrt (n : ℝ))) * V := by
    dsimp only [L_full]
    have hsum : ∑ i ∈ Finset.range n,
        (-Real.sqrt (1 + x ^ 2 / (n : ℝ)) * Y i u -
          (x / (2 * Real.sqrt (n : ℝ))) * (Y i u ^ 2 - 1)) =
        -Real.sqrt (1 + x ^ 2 / (n : ℝ)) * (∑ i ∈ Finset.range n, Y i u) -
          (x / (2 * Real.sqrt (n : ℝ))) * (∑ i ∈ Finset.range n, (Y i u ^ 2 - 1)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum, hU_eq, hV_eq]; dsimp only [V_full]; ring
  have hrem_eq : S_exact - (L_full + (x / (8 * (n : ℝ))) * V_full ^ 2) =
      -x * (Real.sqrt (1 + V / Real.sqrt (n : ℝ)) -
        (1 + (V / Real.sqrt (n : ℝ)) / 2 - (V / Real.sqrt (n : ℝ)) ^ 2 / 8)) := by
    have h8 : (x / (8 * (n : ℝ))) * V ^ 2 = x * ((V / Real.sqrt (n : ℝ)) ^ 2 / 8) := by
      rw [div_pow, hrn_sq]; ring
    dsimp only [S_exact]
    rw [hL_eq, ← hV_eq, h8]
    ring
  have hcub : |V₁ + V₂| ^ 3 ≤ 4 * (|V₁| ^ 3 + |V₂| ^ 3) := by
    have hid : 4 * (|V₁| ^ 3 + |V₂| ^ 3) - (|V₁| + |V₂|) ^ 3 =
        3 * (|V₁| + |V₂|) * (|V₁| - |V₂|) ^ 2 := by ring
    have hnn : 0 ≤ 3 * (|V₁| + |V₂|) * (|V₁| - |V₂|) ^ 2 := by positivity
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le V₁ V₂) 3).trans (by linarith only [hid, hnn])
  have herr : |S_exact - (L_full + (x / (8 * (n : ℝ))) * V_full ^ 2)| ≤
      β₀ * (|V₁| ^ 3 + |V₂| ^ 3) := by
    rw [hrem_eq, abs_mul, abs_neg, abs_of_nonneg hx.1]
    have hxR : |V / Real.sqrt (n : ℝ)| ^ 3 / 4 =
        (|V₁ + V₂| ^ 3 * (n : ℝ) ^ (-(3 / 2 : ℝ))) / 4 := by
      rw [hV_eq, hV_split, abs_div, abs_of_pos hrn_pos, div_pow,
        div_eq_mul_inv _ (Real.sqrt (n : ℝ) ^ 3), ← inv_pow, ← rpow_neg_three_halves_eq_inv_pow3]
    have hRnn : 0 ≤ R := hx.1.trans hx.2
    calc x * |Real.sqrt (1 + V / Real.sqrt (n : ℝ)) -
            (1 + (V / Real.sqrt (n : ℝ)) / 2 - (V / Real.sqrt (n : ℝ)) ^ 2 / 8)|
        ≤ R * (|V / Real.sqrt (n : ℝ)| ^ 3 / 4) :=
          mul_le_mul hx.2 (sqrt_one_add_sub_taylor_le hV_abs) (abs_nonneg _) hRnn
      _ = R * ((|V₁ + V₂| ^ 3 * (n : ℝ) ^ (-(3 / 2 : ℝ))) / 4) := by rw [hxR]
      _ ≤ R * ((4 * (|V₁| ^ 3 + |V₂| ^ 3) * (n : ℝ) ^ (-(3 / 2 : ℝ))) / 4) := by gcongr
      _ = β₀ * (|V₁| ^ 3 + |V₂| ^ 3) := by dsimp [β₀]; ring
  have hβ₀ : 0 ≤ β₀ := mul_nonneg (hx.1.trans hx.2) (by positivity)
  have hlo := studentizedSmoothShift_le_of_abs_le Y hn x (neg_nonpos.mpr hβ₀) hV1 hV2
  have hhi := le_studentizedSmoothShift_of_abs_le Y hn x hβ₀ hV1 hV2
  dsimp only at hlo hhi
  have hle_abs := abs_le.mp herr
  exact ⟨by linarith, by linarith⟩

end StudentizedAlgebra

/-! ### 2. Bad-Event Tail Bound and Uniform Edgeworth Coefficient Bounds -/

section BadEventAndBounds

private lemma integrable_pow_se {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {m k : ℕ} (hX : MemLp X m P) (hk : k ≤ m) :
    Integrable (fun ω ↦ X ω ^ k) P := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · exact ((hX.mono_exponent (by exact_mod_cast hk)).integrable_norm_pow hk0).mono'
      (hX.aestronglyMeasurable.pow k) (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs])

private lemma memLp_sq_sub_one_four_se {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX8 : MemLp X 8 P) :
    MemLp (fun ω ↦ X ω ^ 2 - 1) 4 P := by
  have hX2_4 : MemLp (fun ω ↦ X ω ^ 2) 4 P := by
    have h := hX8.norm_rpow_div 2
    have hdiv : (8 : ℝ≥0∞) / 2 = 4 := by
      simpa [show (8 : ℝ) / 2 = 4 by norm_num] using
        (ENNReal.ofReal_div_of_pos (x := (8 : ℝ)) (by norm_num : (0 : ℝ) < 2)).symm
    rw [hdiv] at h
    exact (memLp_norm_iff (hX8.aestronglyMeasurable.pow 2)).mp
      (h.ae_eq (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs, sq_abs]))
  exact hX2_4.sub (memLp_const 1)

private lemma measureReal_badQuadEvent_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y P)
    (hident : ∀ i : ℕ, IdentDistrib (Y i) (Y 0) P P) (hY8 : MemLp (Y 0) 8 P)
    (hmean2 : ∫ ω, Y 0 ω ^ 2 ∂P = 1) {n : ℕ} (hn : 16 ≤ n) :
    let m₂ := ∫ ω, (Y 0 ω ^ 2 - 1) ^ 2 ∂P
    let m₄ := ∫ ω, (Y 0 ω ^ 2 - 1) ^ 4 ∂P
    let C_bad := 512 * (m₄ + 3 * m₂ ^ 2 + 1)
    P.real {ω : Ω | ¬(|(Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range (n / 2), (Y i ω ^ 2 - 1)| ≤
        Real.sqrt (n : ℝ) / 4 ∧
      |(Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.Ico (n / 2) n, (Y i ω ^ 2 - 1)| ≤
        Real.sqrt (n : ℝ) / 4)} ≤ C_bad * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  intro m₂ m₄ C_bad
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let Z : ℕ → Ω → ℝ := fun i ω ↦ Y i ω ^ 2 - 1
  have hindZ : iIndepFun Z P := hind.comp (fun _ y ↦ y ^ 2 - 1) (fun _ ↦ by fun_prop)
  have hidentZ (i : ℕ) : IdentDistrib (Z i) (Z 0) P P :=
    (hident i).comp (by fun_prop : Measurable fun y : ℝ ↦ y ^ 2 - 1)
  have hZ4 (i : ℕ) : MemLp (Z i) 4 P := (hidentZ i).memLp_iff.mpr (memLp_sq_sub_one_four_se hY8)
  have hZmean (i : ℕ) : ∫ ω, Z i ω ∂P = 0 := by
    rw [(hidentZ i).integral_eq]
    exact (integral_sub (integrable_pow_se hY8 (by norm_num)) (integrable_const 1)).trans (by
      rw [hmean2, integral_const, probReal_univ, one_smul, sub_self])
  have hmem4 (T : Finset ℕ) : MemLp (fun ω ↦ ∑ i ∈ T, Z i ω) 4 P := by
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [show (fun ω ↦ ∑ i ∈ insert a t, Z i ω) = Z a + fun ω ↦ ∑ i ∈ t, Z i ω from
        funext fun _ ↦ Finset.sum_insert hat]
      exact (hZ4 a).add ih
  have hS_tail (S : Finset ℕ) (hS : S.card ≤ n) :
      P.real {ω : Ω | Real.sqrt (n : ℝ) / 4 <
        |(Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ S, Z i ω|} ≤
      (256 * (m₄ + 3 * m₂ ^ 2)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    let V_S : Ω → ℝ := fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ S, Z i ω
    have hV4_bound : ∫ ω, V_S ω ^ 4 ∂P ≤ m₄ + 3 * m₂ ^ 2 := by
      have hm4_sum := integral_sum_pow_four_le_of_iIndepFun S hindZ
        (fun i _ ↦ hZ4 i) (fun i _ ↦ hZmean i)
      have hi4 : ∀ i ∈ S, ∫ ω, Z i ω ^ 4 ∂P = m₄ := fun i _ ↦
        ((hidentZ i).comp (by fun_prop : Measurable fun y : ℝ ↦ y ^ 4)).integral_eq
      have hi2 : ∀ i ∈ S, ∫ ω, Z i ω ^ 2 ∂P = m₂ := fun i _ ↦
        ((hidentZ i).comp (by fun_prop : Measurable fun y : ℝ ↦ y ^ 2)).integral_eq
      rw [Finset.sum_congr rfl hi4, Finset.sum_congr rfl hi2, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul] at hm4_sum
      have hV_eq : V_S = fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ S, Z i ω := rfl
      have hpow4 : (fun ω ↦ V_S ω ^ 4) =
          fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * (∑ i ∈ S, Z i ω) ^ 4 := by
        ext ω; dsimp only [V_S]; rw [mul_pow, inv_pow,
          show Real.sqrt (n : ℝ) ^ 4 = (Real.sqrt (n : ℝ) ^ 2) ^ 2 by ring,
          Real.sq_sqrt hn_pos.le]
      rw [hpow4, integral_const_mul]
      have hm4_nn : 0 ≤ m₄ := integral_nonneg fun _ ↦ by positivity
      have hS_r : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hS
      calc ((n : ℝ) ^ 2)⁻¹ * ∫ ω, (∑ i ∈ S, Z i ω) ^ 4 ∂P
          ≤ ((n : ℝ) ^ 2)⁻¹ * ((S.card : ℝ) * m₄ + 3 * ((S.card : ℝ) * m₂) ^ 2) :=
            mul_le_mul_of_nonneg_left hm4_sum (by positivity)
        _ ≤ ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * m₄ + 3 * ((n : ℝ) * m₂) ^ 2) := by
            gcongr
        _ = ((n : ℝ) / (n : ℝ) ^ 2) * m₄ + 3 * m₂ ^ 2 := by
            field_simp [hn_pos.ne']
        _ ≤ 1 * m₄ + 3 * m₂ ^ 2 := by
            gcongr; rw [div_le_one (sq_pos_of_pos hn_pos)]; nlinarith
        _ = m₄ + 3 * m₂ ^ 2 := by ring
    have hV4_int : Integrable (fun ω ↦ V_S ω ^ 4) P :=
      integrable_pow_se ((hmem4 S).const_mul _) le_rfl
    have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦ by positivity)
      hV4_int ((Real.sqrt (n : ℝ) / 4) ^ 4)
    have hsub : {ω : Ω | Real.sqrt (n : ℝ) / 4 < |V_S ω|} ⊆
        {ω : Ω | (Real.sqrt (n : ℝ) / 4) ^ 4 ≤ V_S ω ^ 4} := fun ω hω ↦ by
      rw [Set.mem_ofPred_eq, show V_S ω ^ 4 = |V_S ω| ^ 4 by
        rw [show V_S ω ^ 4 = (V_S ω ^ 2) ^ 2 by ring, ← sq_abs (V_S ω)]; ring]
      exact pow_le_pow_left₀ (by positivity) hω.le 4
    have hpow4_val : (Real.sqrt (n : ℝ) / 4) ^ 4 = (n : ℝ) ^ 2 / 256 := by
      rw [div_pow, show Real.sqrt (n : ℝ) ^ 4 = (Real.sqrt (n : ℝ) ^ 2) ^ 2 by ring,
        Real.sq_sqrt hn_pos.le]; norm_num
    have hpow_le : (n : ℝ) ^ (-(2 : ℝ)) ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hdiv_le : P.real {ω : Ω | (Real.sqrt (n : ℝ) / 4) ^ 4 ≤ V_S ω ^ 4} ≤
        256 * (m₄ + 3 * m₂ ^ 2) / (n : ℝ) ^ 2 := by
      have hpos_eps : 0 < (Real.sqrt (n : ℝ) / 4) ^ 4 := by positivity
      rw [le_div_iff₀ (sq_pos_of_pos hn_pos)]
      calc P.real {ω : Ω | (Real.sqrt (n : ℝ) / 4) ^ 4 ≤ V_S ω ^ 4} * (n : ℝ) ^ 2
          = 256 * ((Real.sqrt (n : ℝ) / 4) ^ 4 *
              P.real {ω : Ω | (Real.sqrt (n : ℝ) / 4) ^ 4 ≤ V_S ω ^ 4}) := by
            rw [hpow4_val]; ring
        _ ≤ 256 * ∫ ω, V_S ω ^ 4 ∂P := mul_le_mul_of_nonneg_left hmark (by norm_num)
        _ ≤ 256 * (m₄ + 3 * m₂ ^ 2) := mul_le_mul_of_nonneg_left hV4_bound (by norm_num)
    calc P.real {ω : Ω | Real.sqrt (n : ℝ) / 4 < |V_S ω|}
        ≤ P.real {ω : Ω | (Real.sqrt (n : ℝ) / 4) ^ 4 ≤ V_S ω ^ 4} := measureReal_mono hsub
      _ ≤ 256 * (m₄ + 3 * m₂ ^ 2) / (n : ℝ) ^ 2 := hdiv_le
      _ = 256 * (m₄ + 3 * m₂ ^ 2) * (n : ℝ) ^ (-(2 : ℝ)) := by
          rw [div_eq_mul_inv, show ((n : ℝ) ^ 2)⁻¹ = (n : ℝ) ^ (-(2 : ℝ)) by
            rw [Real.rpow_neg hn_pos.le]; norm_cast]
      _ ≤ 256 * (m₄ + 3 * m₂ ^ 2) * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_le
            (mul_nonneg (by norm_num)
              (add_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity)))
  have h1 := hS_tail (Finset.range (n / 2)) (Finset.card_range _ ▸ Nat.div_le_self n 2)
  have h2 := hS_tail (Finset.Ico (n / 2) n) (Nat.card_Ico _ _ ▸ Nat.sub_le n (n / 2))
  have hunion : {ω : Ω | ¬(|(Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range (n / 2), Z i ω| ≤
      Real.sqrt (n : ℝ) / 4 ∧
      |(Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.Ico (n / 2) n, Z i ω| ≤ Real.sqrt (n : ℝ) / 4)} =
      {ω : Ω | Real.sqrt (n : ℝ) / 4 <
        |(Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range (n / 2), Z i ω|} ∪
      {ω : Ω | Real.sqrt (n : ℝ) / 4 <
        |(Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.Ico (n / 2) n, Z i ω|} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, not_and_or, not_le]
  rw [show {ω : Ω | ¬(|(Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range (n / 2), (Y i ω ^ 2 - 1)| ≤
      Real.sqrt (n : ℝ) / 4 ∧
      |(Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.Ico (n / 2) n, (Y i ω ^ 2 - 1)| ≤
        Real.sqrt (n : ℝ) / 4)} =
      {ω : Ω | ¬(|(Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range (n / 2), Z i ω| ≤
      Real.sqrt (n : ℝ) / 4 ∧
      |(Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.Ico (n / 2) n, Z i ω| ≤
        Real.sqrt (n : ℝ) / 4)} from rfl,
    hunion]
  refine (measureReal_union_le _ _).trans ?_
  dsimp only [C_bad]
  linarith [h1, h2, show 0 ≤ 512 * (n : ℝ) ^ (-(3 / 2 : ℝ)) by positivity]

private lemma abs_hallEdgeworthCoeff_le {R γ κ x : ℝ} (hR : 0 < R) (hx : x ∈ Set.Icc 0 R)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    let M := |γ| + |κ| + R + 1
    |hallEdgeworthCoeff n γ κ x k| ≤ 2 * M ^ 4 := by
  intro M
  have hM : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg γ, abs_nonneg κ, hR]
  have hxM : |x| ≤ M := by
    rw [abs_of_nonneg hx.1]; dsimp [M]; linarith [hx.2, abs_nonneg γ, abs_nonneg κ]
  have hγM : |γ| ≤ M := by dsimp [M]; linarith [abs_nonneg κ, hR]
  have hκM : |κ| ≤ M := by dsimp [M]; linarith [abs_nonneg γ, hR]
  have hM12 : M ≤ M ^ 2 := le_self_pow₀ hM (by norm_num)
  have hM14 : M ≤ M ^ 4 := le_self_pow₀ hM (by norm_num)
  have hM24 : M ^ 2 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have hM34 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrn1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hn1
  have h4M4 : 0 ≤ M ^ 4 := by positivity
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · rw [hallEdgeworthCoeff_zero, abs_zero]; positivity
  · rw [hallEdgeworthCoeff_one, abs_div, abs_of_pos (by positivity : 0 < 8 * (n : ℝ)), abs_mul]
    have hκ2 : |κ + 2| ≤ 3 * M := (abs_add_le κ 2).trans (by norm_num; linarith)
    calc |κ + 2| * |x| / (8 * (n : ℝ)) ≤ (3 * M) * M / (8 * 1) := by gcongr
      _ = 3 / 8 * M ^ 2 := by ring
      _ ≤ 2 * M ^ 4 := by linarith
  · rw [hallEdgeworthCoeff_two]
    have h1 : |γ * x / (2 * Real.sqrt (n : ℝ))| ≤ M ^ 4 / 2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt (n : ℝ)), abs_mul]
      calc |γ| * |x| / (2 * Real.sqrt (n : ℝ)) ≤ M * M / (2 * 1) := by gcongr
        _ = M ^ 2 / 2 := by ring
        _ ≤ M ^ 4 / 2 := by linarith
    have h2 : |(κ + 6) * x ^ 2 / (8 * (n : ℝ))| ≤ M ^ 4 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 8 * (n : ℝ)), abs_mul, abs_pow]
      have hκ6 : |κ + 6| ≤ 7 * M := (abs_add_le κ 6).trans (by norm_num; linarith)
      calc |κ + 6| * |x| ^ 2 / (8 * (n : ℝ)) ≤ (7 * M) * M ^ 2 / (8 * 1) := by gcongr
        _ = 7 / 8 * M ^ 3 := by ring
        _ ≤ M ^ 4 := by linarith
    exact (abs_add_le _ _).trans (by linarith)
  · rw [hallEdgeworthCoeff_three]
    have h1 : |-γ / (6 * Real.sqrt (n : ℝ))| ≤ M ^ 4 / 6 := by
      rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 6 * Real.sqrt (n : ℝ))]
      calc |γ| / (6 * Real.sqrt (n : ℝ)) ≤ M / (6 * 1) := by gcongr
        _ ≤ M ^ 4 / 6 := by linarith
    have h2 : |(γ ^ 2 - 2 * κ - 4) * x / (8 * (n : ℝ))| ≤ M ^ 4 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 8 * (n : ℝ)), abs_mul]
      have hb : |γ ^ 2 - 2 * κ - 4| ≤ 7 * M ^ 2 := by
        have htri : |γ ^ 2 - 2 * κ - 4| ≤ |γ ^ 2| + |2 * κ| + |4| :=
          (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        rw [abs_pow, abs_mul, abs_two, show |(4 : ℝ)| = 4 by norm_num] at htri
        have hγ2 : |γ| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hγM 2
        have hM02 : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ hM
        linarith
      calc |γ ^ 2 - 2 * κ - 4| * |x| / (8 * (n : ℝ)) ≤ (7 * M ^ 2) * M / (8 * 1) := by gcongr
        _ = 7 / 8 * M ^ 3 := by ring
        _ ≤ M ^ 4 := by linarith
    exact (abs_add_le _ _).trans (by linarith)
  · rw [hallEdgeworthCoeff_four, abs_div, abs_of_pos (by positivity : 0 < 24 * (n : ℝ))]
    have hb : |κ + 3 * γ ^ 2 * x ^ 2| ≤ 4 * M ^ 4 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_pow, abs_pow, show |(3 : ℝ)| = 3 by norm_num]
      have : |γ| ^ 2 * |x| ^ 2 ≤ M ^ 2 * M ^ 2 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hγM 2)
        (pow_le_pow_left₀ (abs_nonneg _) hxM 2) (by positivity) (by positivity)
      linarith
    calc |κ + 3 * γ ^ 2 * x ^ 2| / (24 * (n : ℝ)) ≤ (4 * M ^ 4) / (24 * 1) := by gcongr
      _ = M ^ 4 / 6 := by ring
      _ ≤ 2 * M ^ 4 := by linarith
  · rw [hallEdgeworthCoeff_five, abs_div, abs_mul, abs_neg, abs_pow,
      abs_of_pos (by positivity : 0 < 12 * (n : ℝ))]
    calc |γ| ^ 2 * |x| / (12 * (n : ℝ)) ≤ M ^ 2 * M / (12 * 1) := by gcongr
      _ = M ^ 3 / 12 := by ring
      _ ≤ 2 * M ^ 4 := by linarith
  · rw [hallEdgeworthCoeff_six, abs_div, abs_pow, abs_of_pos (by positivity : 0 < 72 * (n : ℝ))]
    calc |γ| ^ 2 / (72 * (n : ℝ)) ≤ M ^ 2 / (72 * 1) := by gcongr
      _ ≤ 2 * M ^ 4 := by linarith
  · rw [hallEdgeworthCoeff_of_seven_le n γ κ x (by omega), abs_zero]; positivity

private lemma exists_uniform_hermite_dom_bound (R γ κ : ℝ) (hR : 0 < R) :
    ∃ A > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ x ∈ Set.Icc 0 R, ∀ y : ℝ,
      |∑ k ∈ Finset.Icc 1 6, hallEdgeworthCoeff n γ κ x k *
          (Polynomial.aeval y (Polynomial.hermite k) * gaussianPDFReal 0 1 y)| ≤
        A * gaussianPDFReal 0 2 y := by
  choose B hB0 hB using abs_hermite_mul_gaussianPDFReal_le_gaussianPDFReal_two
  let M := |γ| + |κ| + R + 1
  let A := 1 + 2 * M ^ 4 * ∑ k ∈ Finset.Icc 1 6, B k
  have hBsum : 0 ≤ ∑ k ∈ Finset.Icc 1 6, B k := Finset.sum_nonneg fun k _ ↦ hB0 k
  refine ⟨A, by dsimp [A]; positivity, fun {n} hn x hx y ↦ ?_⟩
  have hpdf2 : 0 ≤ gaussianPDFReal 0 2 y := (gaussianPDFReal_pos 0 2 y two_ne_zero).le
  calc |∑ k ∈ Finset.Icc 1 6, hallEdgeworthCoeff n γ κ x k *
          (Polynomial.aeval y (Polynomial.hermite k) * gaussianPDFReal 0 1 y)|
      ≤ ∑ k ∈ Finset.Icc 1 6, |hallEdgeworthCoeff n γ κ x k *
          (Polynomial.aeval y (Polynomial.hermite k) * gaussianPDFReal 0 1 y)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 6, (2 * M ^ 4) * (B k * gaussianPDFReal 0 2 y) :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (abs_hallEdgeworthCoeff_le hR hx hn k) (hB k y) (abs_nonneg _)
            (by positivity)
    _ = (2 * M ^ 4 * ∑ k ∈ Finset.Icc 1 6, B k) * gaussianPDFReal 0 2 y := by
        simp_rw [← mul_assoc, ← Finset.sum_mul, Finset.mul_sum]
    _ ≤ A * gaussianPDFReal 0 2 y := by
        dsimp [A]; gcongr; linarith

end BadEventAndBounds

/-! ### 3. Smooth-Shift CDF Approximation via Esseen Smoothing -/

section SmoothShiftCdf

private lemma exists_log_cut_threshold (C₁ : ℝ) (hC₁ : 0 < C₁) :
    ∃ N_l : ℕ, 16 ≤ N_l ∧ ∀ n : ℕ, N_l ≤ n →
      1 ≤ Real.log (n : ℝ) ∧ C₁ * Real.sqrt (Real.log (n : ℝ)) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
  let ε : ℝ := (C₁ ^ 2 + 1)⁻¹
  have hε : 0 < ε := by positivity
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound hε)
  refine ⟨max 16 (Nat.ceil (max X₀ 16) + 1), le_max_left _ _, fun n hn ↦ ?_⟩
  have hn16 : 16 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      (le_trans Real.exp_one_lt_three.le (by exact_mod_cast (by omega : 3 ≤ n)))
  have hlog_b : Real.log (n : ℝ) ≤ ε * Real.sqrt (n : ℝ) := by
    have hb := hX₀ (n : ℝ) ((le_max_left X₀ 16).trans ((Nat.le_ceil _).trans
      (by exact_mod_cast (by omega : Nat.ceil (max X₀ 16) ≤ n))))
    rwa [Real.norm_of_nonneg (zero_le_one.trans hlog1),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), ← Real.sqrt_eq_rpow] at hb
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨hn_pos.le, by nlinarith⟩
  have hC1_le : C₁ ^ 2 * Real.log (n : ℝ) ≤ (n : ℝ) := by
    have h1 : C₁ ^ 2 * ε ≤ 1 := by
      rw [show C₁ ^ 2 * ε = C₁ ^ 2 / (C₁ ^ 2 + 1) by dsimp [ε]; ring]
      exact (div_le_one (by positivity)).mpr (by linarith)
    calc C₁ ^ 2 * Real.log (n : ℝ) ≤ C₁ ^ 2 * (ε * Real.sqrt (n : ℝ)) := by gcongr
      _ = (C₁ ^ 2 * ε) * Real.sqrt (n : ℝ) := by ring
      _ ≤ 1 * (n : ℝ) := mul_le_mul h1 hsqrt_le (Real.sqrt_nonneg _) zero_le_one
      _ = (n : ℝ) := one_mul _
  have hcut_sqrt : C₁ * Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq hC₁.le, ← Real.sqrt_mul (sq_nonneg C₁)]
    exact Real.sqrt_le_sqrt hC1_le
  have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  refine ⟨hlog1, hcut_sqrt.trans ?_⟩
  rw [hrpow]; exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hn1

private lemma continuous_edgeworthCharFun_se (N : ℕ) (c : ℕ → ℝ) :
    Continuous (finiteEdgeworthCharFun N c) := by
  rw [finiteEdgeworthCharFun_def]
  exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.pow 2).div_const 2).neg).mul
    (continuous_const.add (continuous_finsetSum _ fun k _ ↦
      continuous_const.mul ((continuous_const.mul Complex.continuous_ofReal).pow k)))

private lemma edgeworthCharFun_tail_integral_le {M : ℝ} (hM : 1 ≤ M) (c : ℕ → ℝ)
    (hc : ∀ k ∈ Finset.Icc 1 6, |c k| ≤ 2 * M ^ 4) {n : ℕ} (hn : 1 ≤ n)
    (hlog : 1 ≤ Real.log (n : ℝ)) {C₁ : ℝ} (hC₁ : 3 ≤ C₁) :
    let T_lo := C₁ * Real.sqrt (Real.log (n : ℝ))
    let T_hi := (n : ℝ) ^ (3 / 2 : ℝ)
    IntegrableOn (fun t : ℝ ↦ ‖finiteEdgeworthCharFun 6 c t‖ / t) (Set.Ioc T_lo T_hi) ∧
      ∫ t in Set.Ioc T_lo T_hi, ‖finiteEdgeworthCharFun 6 c t‖ / t ≤
        (3072 * (1 + 12 * M ^ 4) * (Real.sqrt (Real.pi / (1 / 8)) / 2)) *
          (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  intro T_lo T_hi
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hT_lo_pos : 0 < T_lo := mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
  let C_e : ℝ := 3072 * (1 + 12 * M ^ 4) * (n : ℝ) ^ (-(3 / 2 : ℝ))
  have hCe_nn : 0 ≤ C_e := by positivity
  have hdom : IntegrableOn (fun t : ℝ ↦ C_e * Real.exp (-(1 / 8 : ℝ) * t ^ 2)) (Set.Ioi 0) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul C_e).integrableOn
  have hpt : ∀ t ∈ Set.Ioc T_lo T_hi, ‖finiteEdgeworthCharFun 6 c t‖ / t ≤
      C_e * Real.exp (-(1 / 8 : ℝ) * t ^ 2) := by
    intro t ht
    have ht_lo : T_lo < t := ht.1
    have ht3 : 3 ≤ t := by
      have : 1 ≤ Real.sqrt (Real.log (n : ℝ)) := Real.one_le_sqrt.mpr hlog
      nlinarith
    have ht1 : 1 ≤ t := by linarith
    have ht_pos : 0 < t := by linarith
    have ht2_log : 9 * Real.log (n : ℝ) ≤ t ^ 2 := by
      have h1 : T_lo ^ 2 ≤ t ^ 2 := (sq_le_sq₀ hT_lo_pos.le ht_pos.le).mpr ht_lo.le
      have h2 : T_lo ^ 2 = C₁ ^ 2 * Real.log (n : ℝ) := by
        dsimp [T_lo]; rw [mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith [show 9 ≤ C₁ ^ 2 by nlinarith]
    have hpoly : ‖1 + ∑ k ∈ Finset.Icc 1 6, (c k : ℂ) * (Complex.I * (t : ℂ)) ^ k‖ ≤
        (1 + 12 * M ^ 4) * t ^ 6 := by
      refine (norm_add_le _ _).trans ?_
      have hsum : ‖∑ k ∈ Finset.Icc 1 6, (c k : ℂ) * (Complex.I * (t : ℂ)) ^ k‖ ≤
          12 * M ^ 4 * t ^ 6 := by
        calc ‖∑ k ∈ Finset.Icc 1 6, (c k : ℂ) * (Complex.I * (t : ℂ)) ^ k‖
            ≤ ∑ k ∈ Finset.Icc 1 6, ‖(c k : ℂ) * (Complex.I * (t : ℂ)) ^ k‖ :=
              norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.Icc 1 6, (2 * M ^ 4) * t ^ 6 := Finset.sum_le_sum fun k hk ↦ by
              rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht_pos]
              exact mul_le_mul (hc k hk) (pow_le_pow_right₀ ht1 (Finset.mem_Icc.mp hk).2)
                (by positivity) (by positivity)
          _ = 12 * M ^ 4 * t ^ 6 := by simp; ring
      have ht6 : (1 : ℝ) ≤ t ^ 6 := one_le_pow₀ ht1
      linarith [norm_one (α := ℂ)]
    have hexp_n : Real.exp (-t ^ 2 / 4) ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have hn94 : Real.exp (-(9 / 4 : ℝ) * Real.log (n : ℝ)) = (n : ℝ) ^ (-(9 / 4 : ℝ)) := by
        rw [mul_comm, ← Real.rpow_def_of_pos hn_pos]
      calc Real.exp (-t ^ 2 / 4) ≤ Real.exp (-(9 / 4 : ℝ) * Real.log (n : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith [ht2_log])
        _ = (n : ℝ) ^ (-(9 / 4 : ℝ)) := hn94
        _ ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have ht5_exp : t ^ 5 * Real.exp (-t ^ 2 / 8) ≤ 3072 := by
      have hu0 : 0 ≤ t ^ 2 / 8 := by positivity
      have hfac := Real.pow_div_factorial_le_exp (t ^ 2 / 8) hu0 3
      have hdiv : (t ^ 2 / 8) ^ 3 / ((3 : ℕ).factorial : ℝ) = t ^ 6 / 3072 := by
        norm_num [Nat.factorial]; ring
      rw [hdiv] at hfac
      have hle : t ^ 5 ≤ 3072 * Real.exp (t ^ 2 / 8) := by
        have h56 : t ^ 5 ≤ t ^ 6 := pow_le_pow_right₀ ht1 (by norm_num)
        linarith
      rw [show -t ^ 2 / 8 = -(t ^ 2 / 8) by ring, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
      exact hle
    have hexp_ce : ‖Complex.exp (-((t : ℂ) ^ 2 / 2))‖ = Real.exp (-t ^ 2 / 4) *
        (Real.exp (-t ^ 2 / 8) * Real.exp (-t ^ 2 / 8)) := by
      rw [show -((t : ℂ) ^ 2 / 2) = ((-(t ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp, Complex.ofReal_re, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have ht6_div : t ^ 6 / t = t ^ 5 := by field_simp [ht_pos.ne']
    rw [finiteEdgeworthCharFun_apply, norm_mul, mul_div_assoc, hexp_ce]
    calc Real.exp (-t ^ 2 / 4) * (Real.exp (-t ^ 2 / 8) * Real.exp (-t ^ 2 / 8)) *
          (‖1 + ∑ k ∈ Finset.Icc 1 6, (c k : ℂ) * (Complex.I * (t : ℂ)) ^ k‖ / t)
        ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.exp (-t ^ 2 / 8) * Real.exp (-t ^ 2 / 8)) *
          (((1 + 12 * M ^ 4) * t ^ 6) / t) := by gcongr
      _ = (n : ℝ) ^ (-(3 / 2 : ℝ)) * (1 + 12 * M ^ 4) * (t ^ 5 * Real.exp (-t ^ 2 / 8)) *
          Real.exp (-t ^ 2 / 8) := by rw [mul_div_assoc, ht6_div]; ring
      _ ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) * (1 + 12 * M ^ 4) * 3072 * Real.exp (-t ^ 2 / 8) := by gcongr
      _ = C_e * Real.exp (-(1 / 8 : ℝ) * t ^ 2) := by dsimp [C_e]; ring_nf
  have hcont : ContinuousOn (fun t : ℝ ↦ ‖finiteEdgeworthCharFun 6 c t‖ / t) (Set.Ioc T_lo T_hi) :=
    ((continuous_edgeworthCharFun_se 6 c).norm.continuousOn).div continuous_id.continuousOn
      fun _ ht ↦ (hT_lo_pos.trans ht.1).ne'
  have hsub_oi : Set.Ioc T_lo T_hi ⊆ Set.Ioi 0 := fun _ ht ↦ hT_lo_pos.trans ht.1
  have hint : IntegrableOn (fun t : ℝ ↦ ‖finiteEdgeworthCharFun 6 c t‖ / t) (Set.Ioc T_lo T_hi) :=
    (hdom.mono_set hsub_oi).mono' (hcont.aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (hT_lo_pos.trans ht.1).le)]
        exact hpt t ht)
  refine ⟨hint, (setIntegral_mono_on hint (hdom.mono_set hsub_oi) measurableSet_Ioc hpt).trans ?_⟩
  refine (setIntegral_mono_set hdom (ae_of_all _ fun _ ↦ by positivity)
    (Eventually.of_forall hsub_oi)).trans_eq ?_
  rw [MeasureTheory.integral_const_mul, integral_gaussian_Ioi (1 / 8)]
  dsimp [C_e]; ring

private lemma abs_cdf_studentizedSmoothShift_sub_edgeworthCdf_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY_indep : iIndepFun Y P)
    (hident : ∀ i : ℕ, IdentDistrib (Y i) (Y 0) P P) (hY8 : MemLp (Y 0) 8 P)
    (hmean : ∫ ω, Y 0 ω ∂P = 0) (hmean2 : ∫ ω, Y 0 ω ^ 2 ∂P = 1)
    (hcramer : HasBivariateCramerCondition P (Y 0) (fun ω ↦ Y 0 ω ^ 2 - 1))
    {R K_β : ℝ} (hR : 0 < R) (hK_β : 0 < K_β) :
    let γ := ∫ ω, Y 0 ω ^ 3 ∂P; let κ := (∫ ω, Y 0 ω ^ 4 ∂P) - 3
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∃ B > 0, ∀ n : ℕ, N₀ ≤ n → ∀ x ∈ Set.Icc 0 R, ∀ β : ℝ,
      |β| ≤ K_β * (n : ℝ) ^ (-(3 / 2 : ℝ)) → ∀ y : ℝ,
        |cdf (P.map (studentizedSmoothShift Y n x β)) y -
          edgeworthCdf 6 (hallEdgeworthCoeff n γ κ x) y| ≤
          B * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  intro γ κ
  have hYa (i : ℕ) : AEMeasurable (Y i) P := (hident i).aestronglyMeasurable_fst.aemeasurable
  let M := |γ| + |κ| + R + 1
  have hM : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg γ, abs_nonneg κ, hR]
  obtain ⟨A, hA0, hA⟩ := exists_uniform_hermite_dom_bound R γ κ hR
  obtain ⟨C₁_raw, hC₁_raw, N_hi, hN_hi, B_hi, hB_hi, hhi⟩ :=
    exists_highFreq_studentizedSmoothShift_bound hY_indep hident hY8 hmean hmean2 hcramer hR hK_β
  let C₁ := max C₁_raw 3
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) (le_max_right _ _)
  have hC₁_3 : 3 ≤ C₁ := le_max_right _ _
  have hC₁_raw_le : C₁_raw ≤ C₁ := le_max_left _ _
  obtain ⟨N_lo1, hN_lo1, B_lo1, hB_lo1, hlo1⟩ :=
    integral_Ioc_lowFreq_studentizedSmoothShift_sub_le hY_indep hident hY8 hmean hmean2 hcramer
      hR hK_β hC₁_pos
  obtain ⟨N_lo2, hN_lo2, B_lo2, hB_lo2, hlo2⟩ :=
    integral_Ioc_studentizedLinear_sub_edgeworthCharFun_le hY_indep hident hY8 hmean hmean2 hcramer
      hR hC₁_pos
  obtain ⟨N_log, hN_log, hlog⟩ := exists_log_cut_threshold C₁ hC₁_pos
  let B_ec : ℝ := 3072 * (1 + 12 * M ^ 4) * (Real.sqrt (Real.pi / (1 / 8)) / 2)
  let L_A : ℝ := (1 + 2 * A) / ((1 + A) * Real.sqrt (2 * Real.pi))
  let B_tot : ℝ := (1 + A) * ((2 / Real.pi) * ((B_lo1 + B_lo2 + B_hi + B_ec) / (1 + A)) +
    24 * L_A / Real.pi)
  let N₀ := max (max N_hi N_lo1) (max N_lo2 N_log)
  have hN₀16 : 16 ≤ N₀ := le_trans hN_hi ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨N₀, hN₀16, B_tot, by positivity, fun n hn x hx β hβ y ↦ ?_⟩
  have hn_hi : N_hi ≤ n := le_trans (le_max_left _ _) ((le_max_left _ _).trans hn)
  have hn_lo1 : N_lo1 ≤ n := le_trans (le_max_right _ _) ((le_max_left _ _).trans hn)
  have hn_lo2 : N_lo2 ≤ n := le_trans (le_max_left _ _) ((le_max_right _ _).trans hn)
  have hn_log : N_log ≤ n := le_trans (le_max_right _ _) ((le_max_right _ _).trans hn)
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hlog1, hcut_le⟩ := hlog n hn_log
  let T_cut := C₁ * Real.sqrt (Real.log (n : ℝ))
  let T_hi := (n : ℝ) ^ (3 / 2 : ℝ)
  have hT_cut_pos : 0 < T_cut := mul_pos hC₁_pos (Real.sqrt_pos.mpr (by linarith))
  have hT_hi_pos : 0 < T_hi := by positivity
  let μ_n := P.map (studentizedSmoothShift Y n x β)
  have hμ_prob : IsProbabilityMeasure μ_n :=
    (Measure.isProbabilityMeasure_map_iff (aemeasurable_studentizedSmoothShift hYa n x β)).mpr
      inferInstance
  let c := hallEdgeworthCoeff n γ κ x
  have hc_b (k : ℕ) (_ : k ∈ Finset.Icc 1 6) : |c k| ≤ 2 * M ^ 4 :=
    abs_hallEdgeworthCoeff_le hR hx hn1 k
  have hA_n : ∀ z : ℝ, |∑ k ∈ Finset.Icc 1 6,
      c k * (Polynomial.aeval z (Polynomial.hermite k) * gaussianPDFReal 0 1 z)| ≤
      A * gaussianPDFReal 0 2 z := hA hn1 x hx
  have ⟨hblend_prob, hblend_cdf, hblend_cf⟩ := measure_blendProb_eq μ_n 6 c hA0 hA_n
  let L_full := fun u : Ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n,
    (-Real.sqrt (1 + x ^ 2 / (n : ℝ)) * Y i u - (x / (2 * Real.sqrt (n : ℝ))) * (Y i u ^ 2 - 1))
  let V_full := fun u : Ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (Y i u ^ 2 - 1)
  have hL_eq : L_full = studentizedLinearSum Y n x (Finset.range n) := by
    ext u; dsimp only [L_full]; rw [studentizedLinearSum_apply]; simp_rw [studentizedSummand_apply]
  have hV_eq : V_full = studentizedQuadCenteredSum Y n (Finset.range n) := by
    ext u; dsimp only [V_full]; rw [studentizedQuadCenteredSum_apply]
  obtain ⟨hlo1_int, hlo1_b⟩ := hlo1 n hn_lo1 x hx β hβ
  obtain ⟨hlo2_int, hlo2_b⟩ := hlo2 n hn_lo2 x hx
  dsimp only at hlo1_int hlo1_b hlo2_int hlo2_b
  rw [← hL_eq, ← hV_eq] at hlo2_int hlo2_b
  obtain ⟨hhi_int_raw, hhi_b_raw⟩ := hhi n hn_hi x hx β hβ
  obtain ⟨hec_int, hec_b⟩ := edgeworthCharFun_tail_integral_le hM c hc_b hn1 hlog1 hC₁_3
  have hsub_cut : Set.Ioc T_cut T_hi ⊆ Set.Ioc (C₁_raw * Real.sqrt (Real.log (n : ℝ))) T_hi :=
    Set.Ioc_subset_Ioc_left (mul_le_mul_of_nonneg_right hC₁_raw_le (Real.sqrt_nonneg _))
  have hhi_int : IntegrableOn (fun t : ℝ ↦ ‖charFun μ_n t‖ / t) (Set.Ioc T_cut T_hi) :=
    hhi_int_raw.mono_set hsub_cut
  have hhi_b : ∫ t in Set.Ioc T_cut T_hi, ‖charFun μ_n t‖ / t ≤
      B_hi * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
    (setIntegral_mono_set hhi_int_raw (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
      div_nonneg (norm_nonneg _)
        (lt_trans (mul_pos hC₁_raw (Real.sqrt_pos.mpr (by linarith))) ht.1).le)
      (Eventually.of_forall hsub_cut)).trans hhi_b_raw
  let I_lq : ℝ → ℂ := fun t ↦ ∫ u, Complex.exp (Complex.I * (t : ℂ) * (L_full u : ℂ)) *
    (1 + Complex.I * (t : ℂ) * ((x / (8 * (n : ℝ)) : ℝ) : ℂ) * ((V_full u : ℝ) : ℂ) ^ 2) ∂P
  have hcont_diff : ContinuousOn (fun t : ℝ ↦ ‖charFun μ_n t - finiteEdgeworthCharFun 6 c t‖ / t)
      (Ioi 0) :=
    (((continuous_charFun (μ := μ_n)).sub
      (continuous_edgeworthCharFun_se 6 c)).norm.continuousOn).div
      continuous_id.continuousOn fun _ ht ↦ ht.ne'
  have hlo_pt : ∀ t ∈ Set.Ioc 0 T_cut,
      ‖charFun μ_n t - finiteEdgeworthCharFun 6 c t‖ / t ≤
        ‖charFun μ_n t - I_lq t‖ / t + ‖I_lq t - finiteEdgeworthCharFun 6 c t‖ / t := fun t ht ↦ by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ ht.1.le
    calc ‖charFun μ_n t - finiteEdgeworthCharFun 6 c t‖
        = ‖(charFun μ_n t - I_lq t) + (I_lq t - finiteEdgeworthCharFun 6 c t)‖ := by ring_nf
      _ ≤ ‖charFun μ_n t - I_lq t‖ + ‖I_lq t - finiteEdgeworthCharFun 6 c t‖ := norm_add_le _ _
  have hint_lo : IntegrableOn (fun t : ℝ ↦ ‖charFun μ_n t - finiteEdgeworthCharFun 6 c t‖ / t)
      (Set.Ioc 0 T_cut) :=
    (hlo1_int.add hlo2_int).mono'
      ((hcont_diff.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) ht.1.le)]; exact hlo_pt t ht)
  have hint_lo_b : ∫ t in Set.Ioc 0 T_cut, ‖charFun μ_n t - finiteEdgeworthCharFun 6 c t‖ / t ≤
      (B_lo1 + B_lo2) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hm := setIntegral_mono_on hint_lo (hlo1_int.add hlo2_int) measurableSet_Ioc hlo_pt
    dsimp only [Pi.add_apply] at hm
    rw [integral_add hlo1_int hlo2_int] at hm
    linarith
  have hhi_pt : ∀ t ∈ Set.Ioc T_cut T_hi,
      ‖charFun μ_n t - finiteEdgeworthCharFun 6 c t‖ / t ≤
        ‖charFun μ_n t‖ / t + ‖finiteEdgeworthCharFun 6 c t‖ / t := fun t ht ↦ by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (norm_sub_le _ _) (hT_cut_pos.trans ht.1).le
  have hsub_hi_oi : Set.Ioc T_cut T_hi ⊆ Set.Ioi 0 := fun _ ht ↦ hT_cut_pos.trans ht.1
  have hint_hi : IntegrableOn (fun t : ℝ ↦ ‖charFun μ_n t - finiteEdgeworthCharFun 6 c t‖ / t)
      (Set.Ioc T_cut T_hi) :=
    (hhi_int.add hec_int).mono'
      ((hcont_diff.mono hsub_hi_oi).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (hT_cut_pos.trans ht.1).le)]
        exact hhi_pt t ht)
  have hint_hi_b : ∫ t in Set.Ioc T_cut T_hi, ‖charFun μ_n t - finiteEdgeworthCharFun 6 c t‖ / t ≤
      (B_hi + B_ec) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hm := setIntegral_mono_on hint_hi (hhi_int.add hec_int) measurableSet_Ioc hhi_pt
    dsimp only [Pi.add_apply] at hm
    rw [integral_add hhi_int hec_int] at hm
    dsimp only [B_ec]; linarith
  have hIoc_union : Set.Ioc 0 T_cut ∪ Set.Ioc T_cut T_hi = Set.Ioc 0 T_hi :=
    Set.Ioc_union_Ioc_eq_Ioc hT_cut_pos.le hcut_le
  have hIoc_disj : Disjoint (Set.Ioc 0 T_cut) (Set.Ioc T_cut T_hi) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_irrefl T_cut (lt_of_lt_of_le h2.1 h1.2)
  have hint_full : IntegrableOn (fun t : ℝ ↦ ‖charFun μ_n t - finiteEdgeworthCharFun 6 c t‖ / t)
      (Set.Ioc 0 T_hi) := hIoc_union ▸ hint_lo.union hint_hi
  have hint_full_b : ∫ t in Set.Ioc 0 T_hi, ‖charFun μ_n t - finiteEdgeworthCharFun 6 c t‖ / t ≤
      (B_lo1 + B_lo2 + B_hi + B_ec) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [← hIoc_union, setIntegral_union hIoc_disj measurableSet_Ioc hint_lo hint_hi]
    linarith
  let μ_b := blendWithGaussianTwo μ_n A
  let ν_b := edgeworthBlendMeasure 6 c A
  have _ : IsProbabilityMeasure μ_b := hblend_prob
  have _ : IsProbabilityMeasure ν_b := isProbabilityMeasure_edgeworthBlendMeasure 6 c hA0 hA_n
  have h1A_pos : 0 < 1 + A := by linarith
  have hcf_div : ∀ t : ℝ, ‖charFun μ_b t - charFun ν_b t‖ / t =
      (‖charFun μ_n t - finiteEdgeworthCharFun 6 c t‖ / t) * (1 + A)⁻¹ := fun t ↦ by
    rw [hblend_cf t, norm_div, Complex.norm_real, Real.norm_of_nonneg h1A_pos.le]
    ring
  have hint_blend : IntegrableOn (fun t : ℝ ↦ ‖charFun μ_b t - charFun ν_b t‖ / t)
      (Set.Ioc 0 T_hi) := by
    simp_rw [hcf_div]
    exact hint_full.mul_const (1 + A)⁻¹
  have hesseen := abs_cdf_sub_cdf_le_of_integrableOn_Ioc μ_b ν_b (by positivity)
    (abs_cdf_edgeworthBlendMeasure_sub_le 6 c hA0 hA_n) hT_hi_pos hint_blend y
  have hint_blend_b : ∫ t in Set.Ioc 0 T_hi, ‖charFun μ_b t - charFun ν_b t‖ / t ≤
      ((B_lo1 + B_lo2 + B_hi + B_ec) / (1 + A)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    simp_rw [hcf_div, integral_mul_const]
    exact (mul_le_mul_of_nonneg_right hint_full_b (by positivity)).trans_eq (by ring)
  have hrem_eq : 24 * ((1 + 2 * A) / ((1 + A) * Real.sqrt (2 * Real.pi))) / (Real.pi * T_hi) =
      (24 * L_A / Real.pi) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    dsimp only [T_hi, L_A]
    rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hn_pos.le, div_eq_mul_inv]
    ring
  rw [hblend_cdf y, abs_div, abs_of_pos h1A_pos, div_le_iff₀ h1A_pos] at hesseen
  refine hesseen.trans ?_
  calc ((2 / Real.pi * ∫ t in Set.Ioc 0 T_hi, ‖charFun μ_b t - charFun ν_b t‖ / t) +
        24 * ((1 + 2 * A) / ((1 + A) * Real.sqrt (2 * Real.pi))) / (Real.pi * T_hi)) * (1 + A)
      ≤ (2 / Real.pi * (((B_lo1 + B_lo2 + B_hi + B_ec) / (1 + A)) * (n : ℝ) ^ (-(3 / 2 : ℝ))) +
          (24 * L_A / Real.pi) * (n : ℝ) ^ (-(3 / 2 : ℝ))) * (1 + A) := by
        rw [hrem_eq]; gcongr
    _ = B_tot * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by dsimp [B_tot]; ring

end SmoothShiftCdf

/-! ### 4. Uniform Two-Term Edgeworth Expansion for Studentized Sample Means -/

section MainStudentizedEdgeworth

private lemma exists_edgeworthCdf_lipschitz (R γ κ : ℝ) (hR : 0 < R) :
    ∃ L > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ x ∈ Set.Icc 0 R, ∀ y₁ y₂ : ℝ,
      |edgeworthCdf 6 (hallEdgeworthCoeff n γ κ x) y₁ -
          edgeworthCdf 6 (hallEdgeworthCoeff n γ κ x) y₂| ≤
        L * |y₁ - y₂| := by
  obtain ⟨A, hA0, hA⟩ := exists_uniform_hermite_dom_bound R γ κ hR
  refine ⟨(1 + A) / Real.sqrt (2 * Real.pi), by positivity, fun {n} hn x hx y₁ y₂ ↦ ?_⟩
  let c := hallEdgeworthCoeff n γ κ x
  have hpdf_le : ∀ z : ℝ, ‖finiteEdgeworthDensity 6 c z‖ ≤ (1 + A) / Real.sqrt (2 * Real.pi) := by
    intro z
    have hpdf1 : gaussianPDFReal 0 1 z ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z]))
    have hpdf2 : gaussianPDFReal 0 2 z ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_ofNat]
      have hinv : (Real.sqrt (2 * Real.pi * 2))⁻¹ ≤ (Real.sqrt (2 * Real.pi))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (by linarith [Real.pi_pos]))
      exact (mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z]))).trans hinv
    rw [Real.norm_eq_abs, finiteEdgeworthDensity_apply]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z)]
    have hdom := hA hn x hx z
    calc gaussianPDFReal 0 1 z + |∑ k ∈ Finset.Icc 1 6,
            c k * (Polynomial.aeval z (Polynomial.hermite k) * gaussianPDFReal 0 1 z)|
        ≤ gaussianPDFReal 0 1 z + A * gaussianPDFReal 0 2 z := by gcongr
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ + A * (Real.sqrt (2 * Real.pi))⁻¹ := by gcongr
      _ = (1 + A) / Real.sqrt (2 * Real.pi) := by ring
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := edgeworthCdf 6 c) (f' := finiteEdgeworthDensity 6 c) (s := Set.univ)
    (C := (1 + A) / Real.sqrt (2 * Real.pi))
    (fun z _ ↦ (hasDerivAt_edgeworthCdf 6 c z).hasDerivWithinAt)
    (fun z _ ↦ hpdf_le z) convex_univ (Set.mem_univ y₂) (Set.mem_univ y₁)

private lemma edgeworthCdf_hallEdgeworthCoeff_neg (n : ℕ) (γ κ x : ℝ) :
    1 - edgeworthCdf 6 (hallEdgeworthCoeff n (-γ) κ (-x)) (-x) =
      edgeworthCdf 6 (hallEdgeworthCoeff n γ κ x) x := by
  rw [edgeworthCdf_hallEdgeworthCoeff_eq, edgeworthCdf_hallEdgeworthCoeff_eq,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
    show gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x by simp [gaussianPDFReal]]
  ring

private lemma hasBivariateCramerCondition_sqPair_sub_one (ν : Measure ℝ)
    (hcramer : HasSqPairCramerCondition ν id) :
    HasBivariateCramerCondition ν id (fun y ↦ y ^ 2 - 1) := by
  obtain ⟨R₀, hR₀, θ, hθ, hbound⟩ := hcramer
  refine ⟨R₀, hR₀, θ, hθ, fun s₁ s₂ hs ↦ ?_⟩
  have hmul : bivCharFun ν id (fun y ↦ y ^ 2 - 1) s₁ s₂ =
      Complex.exp (((-s₂ : ℝ) : ℂ) * Complex.I) * bivCharFun ν id (fun y ↦ y ^ 2) s₁ s₂ := by
    rw [bivCharFun_def, bivCharFun_def, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hmul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact hbound s₁ s₂ hs

private lemma measureReal_studentized_eq_infinitePi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (ν : Measure ℝ) [IsProbabilityMeasure ν] {n : ℕ} (Y : Fin n → Ω → ℝ)
    (hind : iIndepFun Y P) (hY : ∀ i : Fin n, HasLaw (Y i) ν P)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    P.real {ω : Ω | (fun i : Fin n ↦ Y i ω) ∈ S} =
      (Measure.infinitePi fun _ : ℕ ↦ ν).real {ω : ℕ → ℝ | (fun i : Fin n ↦ ω i.1) ∈ S} := by
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν
  let Φ : Ω → Fin n → ℝ := fun ω i ↦ Y i ω
  let Ψ : (ℕ → ℝ) → Fin n → ℝ := fun ω i ↦ ω i.1
  have hΦm : AEMeasurable Φ P := aemeasurable_pi_iff.mpr fun i ↦ (hY i).aemeasurable
  have hΦ_map : P.map Φ = Measure.pi fun _ : Fin n ↦ ν := by
    rw [hind.map_fun_eq_pi_map fun i ↦ (hY i).aemeasurable]
    congr 1; funext i; exact (hY i).map_eq
  have hY0_ind : iIndepFun (fun (i : Fin n) (ω : ℕ → ℝ) ↦ ω i.1) P₀ :=
    (iIndepFun_infinitePi fun _ ↦ measurable_id).precomp Fin.val_injective
  have hΨm : Measurable Ψ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hΨ_map : P₀.map Ψ = Measure.pi fun _ : Fin n ↦ ν := by
    rw [hY0_ind.map_fun_eq_pi_map fun i ↦ (measurable_pi_apply i.1).aemeasurable]
    congr 1; funext i; exact Measure.infinitePi_map_eval _ i.1
  change P.real (Φ ⁻¹' S) = P₀.real (Ψ ⁻¹' S)
  rw [Measure.real, Measure.real, ← Measure.map_apply_of_aemeasurable hΦm hS,
    ← Measure.map_apply hΨm hS, hΦ_map, hΨ_map]

private lemma exists_studentized_infinitePi_nonneg (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν8 : MemLp id 8 ν) (hmean : ∫ y : ℝ, y ∂ν = 0) (hmean2 : ∫ y : ℝ, y ^ 2 ∂ν = 1)
    (hcramer : HasSqPairCramerCondition ν id) {R : ℝ} (hR : 0 < R) :
    let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν
    let γ := ∫ y : ℝ, y ^ 3 ∂ν
    let κ := (∫ y : ℝ, y ^ 4 ∂ν) - 3
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∃ C > 0, ∀ n : ℕ, N₀ ≤ n → ∀ x ∈ Set.Icc 0 R,
      P₀.real {ω : ℕ → ℝ | -Real.sqrt (n : ℝ) * sampleMean (fun i : Fin n ↦ ω i.1) ≤
          x * Real.sqrt (sampleVariance (fun i : Fin n ↦ ω i.1))} ≤
        edgeworthCdf 6 (hallEdgeworthCoeff n γ κ x) x + C * (n : ℝ) ^ (-(3 / 2 : ℝ)) ∧
      edgeworthCdf 6 (hallEdgeworthCoeff n γ κ x) x - C * (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        P₀.real {ω : ℕ → ℝ | -Real.sqrt (n : ℝ) * sampleMean (fun i : Fin n ↦ ω i.1) <
          x * Real.sqrt (sampleVariance (fun i : Fin n ↦ ω i.1))} := by
  intro P₀ γ κ
  let Y₀ : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hLaw (i : ℕ) : HasLaw (Y₀ i) ν P₀ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).hasLaw
  have hY₀_ind : iIndepFun Y₀ P₀ := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hY₀_ident (i : ℕ) : IdentDistrib (Y₀ i) (Y₀ 0) P₀ P₀ :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      by rw [(hLaw i).map_eq, (hLaw 0).map_eq]⟩
  have hY₀_8 : MemLp (Y₀ 0) 8 P₀ := (hLaw 0).memLp hν8
  have hY₀_mean : ∫ ω, Y₀ 0 ω ∂P₀ = 0 := by
    simpa [Function.id_comp] using (hLaw 0).integral_comp aestronglyMeasurable_id |>.trans hmean
  have hY₀_mean2 : ∫ ω, Y₀ 0 ω ^ 2 ∂P₀ = 1 := by
    have hcomp := (hLaw 0).integral_comp (f := fun y : ℝ ↦ y ^ 2) (by fun_prop)
    simpa using hcomp.trans hmean2
  have hY₀_γ : ∫ ω, Y₀ 0 ω ^ 3 ∂P₀ = γ := by
    have hcomp := (hLaw 0).integral_comp (f := fun y : ℝ ↦ y ^ 3) (by fun_prop)
    simpa [γ] using hcomp
  have hY₀_κ : (∫ ω, Y₀ 0 ω ^ 4 ∂P₀) - 3 = κ := by
    have hcomp := (hLaw 0).integral_comp (f := fun y : ℝ ↦ y ^ 4) (by fun_prop)
    change (∫ ω, Y₀ 0 ω ^ 4 ∂P₀) - 3 = (∫ y : ℝ, y ^ 4 ∂ν) - 3
    rw [show (∫ ω, Y₀ 0 ω ^ 4 ∂P₀) = ∫ y : ℝ, y ^ 4 ∂ν by simpa using hcomp]
  have hY₀_cramer : HasBivariateCramerCondition P₀ (Y₀ 0) (fun ω ↦ Y₀ 0 ω ^ 2 - 1) := by
    have hc := hasBivariateCramerCondition_sqPair_sub_one ν hcramer
    have hbiv : ∀ s₁ s₂ : ℝ, bivCharFun P₀ (Y₀ 0) (fun ω ↦ Y₀ 0 ω ^ 2 - 1) s₁ s₂ =
        bivCharFun ν id (fun y ↦ y ^ 2 - 1) s₁ s₂ := fun s₁ s₂ ↦ by
      rw [bivCharFun_def, bivCharFun_def]
      simp only [id_eq]
      have hf : Continuous fun y : ℝ ↦
          Complex.exp (Complex.I * ((s₁ : ℂ) * (y : ℂ) + (s₂ : ℂ) * ((y ^ 2 - 1 : ℝ) : ℂ))) := by
        fun_prop
      simpa only [Function.comp_def] using (hLaw 0).integral_comp hf.aestronglyMeasurable
    simpa only [hasBivariateCramerCondition_iff, hbiv] using hc
  obtain ⟨N₀, hN₀16, B_cdf, hB_cdf, hshift⟩ :=
    abs_cdf_studentizedSmoothShift_sub_edgeworthCdf_le hY₀_ind hY₀_ident hY₀_8 hY₀_mean hY₀_mean2
      hY₀_cramer hR hR
  rw [hY₀_γ, hY₀_κ] at hshift
  obtain ⟨L_ec, hL_ec, hlip⟩ := exists_edgeworthCdf_lipschitz R γ κ hR
  let m₂ := ∫ ω, (Y₀ 0 ω ^ 2 - 1) ^ 2 ∂P₀
  let m₄ := ∫ ω, (Y₀ 0 ω ^ 2 - 1) ^ 4 ∂P₀
  let C_bad := 512 * (m₄ + 3 * m₂ ^ 2 + 1)
  have hC_bad_nn : 0 ≤ C_bad := by
    dsimp [C_bad, m₄, m₂]
    have hm4 : 0 ≤ ∫ ω, (Y₀ 0 ω ^ 2 - 1) ^ 4 ∂P₀ := integral_nonneg fun _ ↦ by positivity
    positivity
  refine ⟨N₀, hN₀16, B_cdf + C_bad + L_ec + 1, by linarith, fun n hn x hx ↦ ?_⟩
  have hn16 : 16 ≤ n := hN₀16.trans hn
  have hn1 : 1 ≤ n := by omega
  have hbad := measureReal_badQuadEvent_le hY₀_ind hY₀_ident hY₀_8 hY₀_mean2 hn16
  dsimp only at hbad
  let δ_n : ℝ := (n : ℝ) ^ (-(3 / 2 : ℝ))
  let β₀ : ℝ := R * δ_n
  have hδ_pos : 0 < δ_n := by positivity
  have hβ_pos : 0 ≤ β₀ := mul_nonneg hR.le hδ_pos.le
  have hβ_neg : |(-β₀)| ≤ R * δ_n := by rw [abs_neg, abs_of_nonneg hβ_pos]
  have hβ_pos_le : |β₀| ≤ R * δ_n := by rw [abs_of_nonneg hβ_pos]
  let Good : Set (ℕ → ℝ) := {ω : ℕ → ℝ |
    |(Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range (n / 2), (Y₀ i ω ^ 2 - 1)| ≤
      Real.sqrt (n : ℝ) / 4 ∧
    |(Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.Ico (n / 2) n, (Y₀ i ω ^ 2 - 1)| ≤
      Real.sqrt (n : ℝ) / 4}
  let Bad : Set (ℕ → ℝ) := Goodᶜ
  have hm_shift (β : ℝ) : Measurable (studentizedSmoothShift Y₀ n x β) :=
    measurable_studentizedSmoothShift (fun i ↦ measurable_pi_apply i) n x β
  have hcdf_eq (β y : ℝ) : cdf (P₀.map (studentizedSmoothShift Y₀ n x β)) y =
      P₀.real {ω : ℕ → ℝ | studentizedSmoothShift Y₀ n x β ω ≤ y} := by
    have _ : IsProbabilityMeasure (P₀.map (studentizedSmoothShift Y₀ n x β)) :=
      (Measure.isProbabilityMeasure_map_iff (hm_shift β).aemeasurable).mpr inferInstance
    rw [cdf_eq_real, Measure.real, Measure.map_apply (hm_shift β) measurableSet_Iic]
    rfl
  have hsub_le : {ω : ℕ → ℝ | -Real.sqrt (n : ℝ) * sampleMean (fun i : Fin n ↦ ω i.1) ≤
      x * Real.sqrt (sampleVariance (fun i : Fin n ↦ ω i.1))} ⊆
      {ω : ℕ → ℝ | studentizedSmoothShift Y₀ n x (-β₀) ω ≤ x} ∪ Bad := by
    intro ω hω
    by_cases hG : ω ∈ Good
    · left
      change studentizedSmoothShift Y₀ n x (-β₀) ω ≤ x
      have hω' : -Real.sqrt (n : ℝ) * sampleMean (fun i : Fin n ↦ ω i.1) ≤
          x * Real.sqrt (sampleVariance (fun i : Fin n ↦ ω i.1)) := hω
      have hpiv := (studentized_pivot_le_iff_le hn1 hx.1 (fun i : Fin n ↦ ω i.1)).mp hω'
      exact (studentizedExactStat_abs_sub_le Y₀ hn16 hx ω hG.1 hG.2).1.trans hpiv
    · exact Or.inr hG
  have hsub_lt : {ω : ℕ → ℝ | studentizedSmoothShift Y₀ n x β₀ ω ≤ x - δ_n} ⊆
      {ω : ℕ → ℝ | -Real.sqrt (n : ℝ) * sampleMean (fun i : Fin n ↦ ω i.1) <
        x * Real.sqrt (sampleVariance (fun i : Fin n ↦ ω i.1))} ∪ Bad := by
    intro ω hω
    by_cases hG : ω ∈ Good
    · left
      change -Real.sqrt (n : ℝ) * sampleMean (fun i : Fin n ↦ ω i.1) <
        x * Real.sqrt (sampleVariance (fun i : Fin n ↦ ω i.1))
      refine (studentized_pivot_lt_iff_lt hn1 hx.1 (fun i : Fin n ↦ ω i.1)).mpr ?_
      have hω' : studentizedSmoothShift Y₀ n x β₀ ω ≤ x - δ_n := hω
      exact (studentizedExactStat_abs_sub_le Y₀ hn16 hx ω hG.1 hG.2).2.trans_lt (by linarith)
    · exact Or.inr hG
  have hup_shift := abs_le.mp (hshift n hn x hx (-β₀) hβ_neg x)
  have hlo_shift := abs_le.mp (hshift n hn x hx β₀ hβ_pos_le (x - δ_n))
  have hlip_x := abs_le.mp (hlip hn1 x hx (x - δ_n) x)
  rw [hcdf_eq (-β₀) x] at hup_shift
  rw [hcdf_eq β₀ (x - δ_n)] at hlo_shift
  rw [show |(x - δ_n) - x| = δ_n by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]]
    at hlip_x
  change P₀.real Bad ≤ C_bad * δ_n at hbad
  constructor
  · have hm1a : P₀.real {ω : ℕ → ℝ | -Real.sqrt (n : ℝ) * sampleMean (fun i : Fin n ↦ ω i.1) ≤
        x * Real.sqrt (sampleVariance (fun i : Fin n ↦ ω i.1))} ≤
        P₀.real ({ω : ℕ → ℝ | studentizedSmoothShift Y₀ n x (-β₀) ω ≤ x} ∪ Bad) :=
      measureReal_mono hsub_le
    have hm1b : P₀.real ({ω : ℕ → ℝ | studentizedSmoothShift Y₀ n x (-β₀) ω ≤ x} ∪ Bad) ≤
        P₀.real {ω : ℕ → ℝ | studentizedSmoothShift Y₀ n x (-β₀) ω ≤ x} + P₀.real Bad :=
      measureReal_union_le _ _
    linarith [hm1a, hm1b, hbad, hup_shift.2, show (0 : ℝ) ≤ (L_ec + 1) * δ_n by positivity]
  · have hm2a : P₀.real {ω : ℕ → ℝ | studentizedSmoothShift Y₀ n x β₀ ω ≤ x - δ_n} ≤
        P₀.real ({ω : ℕ → ℝ | -Real.sqrt (n : ℝ) * sampleMean (fun i : Fin n ↦ ω i.1) <
          x * Real.sqrt (sampleVariance (fun i : Fin n ↦ ω i.1))} ∪ Bad) :=
      measureReal_mono hsub_lt
    have hm2b : P₀.real ({ω : ℕ → ℝ | -Real.sqrt (n : ℝ) * sampleMean (fun i : Fin n ↦ ω i.1) <
          x * Real.sqrt (sampleVariance (fun i : Fin n ↦ ω i.1))} ∪ Bad) ≤
        P₀.real {ω : ℕ → ℝ | -Real.sqrt (n : ℝ) * sampleMean (fun i : Fin n ↦ ω i.1) <
          x * Real.sqrt (sampleVariance (fun i : Fin n ↦ ω i.1))} + P₀.real Bad :=
      measureReal_union_le _ _
    linarith [hm2a, hm2b, hbad, hlo_shift.1, hlip_x.1, show (0 : ℝ) ≤ 1 * δ_n by positivity]

/-- **Uniform two-term Studentized Edgeworth expansion (standardized law)**: for any Borel
probability measure `ν` on `ℝ` with `MemLp id 8 ν`, mean `0`, variance `1`, and the squared-pair
bivariate Cramér condition `HasSqPairCramerCondition ν id`, and any `R > 0`, there exist `N₀ ≥ 16`
and `B > 0` (depending only on `ν` and `R`) such that for every probability space `(Ω, P)`, every
`n ≥ N₀`, every i.i.d. tuple `Y : Fin n → Ω → ℝ` with law `ν`, and every `z ∈ [-R, R]`, both the
closed and open Studentized tail probabilities `-√n Ȳ ≤ z σ̂` and `-√n Ȳ < z σ̂` match
`edgeworthCdf 6 (hallEdgeworthCoeff n γ κ z) z` within `B * n ^ (-(3 / 2))`. -/
theorem exists_abs_measureReal_studentized_sub_edgeworthCdf_le
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν8 : MemLp id 8 ν)
    (hmean : ∫ y : ℝ, y ∂ν = 0) (hmean2 : ∫ y : ℝ, y ^ 2 ∂ν = 1)
    (hcramer : HasSqPairCramerCondition ν id) {R : ℝ} (hR : 0 < R) :
    let γ := ∫ y : ℝ, y ^ 3 ∂ν
    let κ := (∫ y : ℝ, y ^ 4 ∂ν) - 3
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∃ B > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (n : ℕ), N₀ ≤ n → ∀ {Y : Fin n → Ω → ℝ}, iIndepFun Y P →
      (∀ i : Fin n, HasLaw (Y i) ν P) → ∀ z ∈ Set.Icc (-R) R,
      |P.real {ω : Ω | -Real.sqrt (n : ℝ) * sampleMean (fun i ↦ Y i ω) ≤
          z * Real.sqrt (sampleVariance (fun i ↦ Y i ω))} -
        edgeworthCdf 6 (hallEdgeworthCoeff n γ κ z) z| ≤ B * (n : ℝ) ^ (-(3 / 2 : ℝ)) ∧
      |P.real {ω : Ω | -Real.sqrt (n : ℝ) * sampleMean (fun i ↦ Y i ω) <
          z * Real.sqrt (sampleVariance (fun i ↦ Y i ω))} -
        edgeworthCdf 6 (hallEdgeworthCoeff n γ κ z) z| ≤ B * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  intro γ κ
  let ν_neg : Measure ℝ := ν.map Neg.neg
  have _ : IsProbabilityMeasure ν_neg :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hνneg8 : MemLp id 8 ν_neg := (memLp_map_measure_iff aestronglyMeasurable_id
    measurable_neg.aemeasurable).mpr hν8.neg
  have hneg_mean : ∫ y : ℝ, y ∂ν_neg = 0 := by
    dsimp only [ν_neg]
    rw [integral_map measurable_neg.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun y : ℝ ↦ y) _),
      integral_neg, hmean, neg_zero]
  have hneg_mean2 : ∫ y : ℝ, y ^ 2 ∂ν_neg = 1 := by
    dsimp only [ν_neg]
    rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
    simpa [neg_sq] using hmean2
  have hneg_γ : ∫ y : ℝ, y ^ 3 ∂ν_neg = -γ := by
    dsimp only [ν_neg, γ]
    rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
    simp_rw [show ∀ y : ℝ, (-y) ^ 3 = -(y ^ 3) by intro y; ring]
    rw [integral_neg]
  have hneg_κ : (∫ y : ℝ, y ^ 4 ∂ν_neg) - 3 = κ := by
    dsimp only [ν_neg]
    rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
    change (∫ y : ℝ, (-y) ^ 4 ∂ν) - 3 = (∫ y : ℝ, y ^ 4 ∂ν) - 3
    congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  have hneg_cramer : HasSqPairCramerCondition ν_neg id := by
    obtain ⟨R₀, hR₀, θ, hθ, hbound⟩ := hcramer
    refine ⟨R₀, hR₀, θ, hθ, fun s₁ s₂ hs ↦ ?_⟩
    have hbiv : bivCharFun ν_neg id (fun y ↦ id y ^ 2) s₁ s₂ =
        bivCharFun ν id (fun y ↦ id y ^ 2) (-s₁) s₂ := by
      rw [bivCharFun_def, bivCharFun_def, integral_map measurable_neg.aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [id_eq]; congr 1; push_cast; ring
    rw [hbiv]
    exact hbound (-s₁) s₂ (by simpa [neg_sq] using hs)
  obtain ⟨N₁, hN₁, C₁, hC₁, hpos_bd⟩ :=
    exists_studentized_infinitePi_nonneg ν hν8 hmean hmean2 hcramer hR
  obtain ⟨N₂, hN₂, C₂, hC₂, hneg_bd⟩ :=
    exists_studentized_infinitePi_nonneg ν_neg hνneg8 hneg_mean hneg_mean2 hneg_cramer hR
  rw [hneg_γ, hneg_κ] at hneg_bd
  refine ⟨max N₁ N₂, le_trans hN₁ (le_max_left _ _), max C₁ C₂, lt_max_of_lt_left hC₁, ?_⟩
  intro Ω _ P n hn Y hind hY z hz
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans hn
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν
  let S_le : Set (Fin n → ℝ) := {y : Fin n → ℝ |
    -Real.sqrt (n : ℝ) * sampleMean y ≤ z * Real.sqrt (sampleVariance y)}
  let S_lt : Set (Fin n → ℝ) := {y : Fin n → ℝ |
    -Real.sqrt (n : ℝ) * sampleMean y < z * Real.sqrt (sampleVariance y)}
  have hS_le_m : MeasurableSet S_le := by
    have hm1 : Measurable fun y : Fin n → ℝ ↦ -Real.sqrt (n : ℝ) * sampleMean y := by
      simp only [sampleMean_apply]; fun_prop
    have hm2 : Measurable fun y : Fin n → ℝ ↦ z * Real.sqrt (sampleVariance y) := by
      simp only [sampleVariance_def, sampleCentralMoment_def, sampleMean_apply]; fun_prop
    exact measurableSet_le hm1 hm2
  have hS_lt_m : MeasurableSet S_lt := by
    have hm1 : Measurable fun y : Fin n → ℝ ↦ -Real.sqrt (n : ℝ) * sampleMean y := by
      simp only [sampleMean_apply]; fun_prop
    have hm2 : Measurable fun y : Fin n → ℝ ↦ z * Real.sqrt (sampleVariance y) := by
      simp only [sampleVariance_def, sampleCentralMoment_def, sampleMean_apply]; fun_prop
    exact measurableSet_lt hm1 hm2
  have hP_le : P.real {ω : Ω | -Real.sqrt (n : ℝ) * sampleMean (fun i ↦ Y i ω) ≤
      z * Real.sqrt (sampleVariance (fun i ↦ Y i ω))} =
      P₀.real {ω : ℕ → ℝ | (fun i : Fin n ↦ ω i.1) ∈ S_le} :=
    measureReal_studentized_eq_infinitePi ν Y hind hY hS_le_m
  have hP_lt : P.real {ω : Ω | -Real.sqrt (n : ℝ) * sampleMean (fun i ↦ Y i ω) <
      z * Real.sqrt (sampleVariance (fun i ↦ Y i ω))} =
      P₀.real {ω : ℕ → ℝ | (fun i : Fin n ↦ ω i.1) ∈ S_lt} :=
    measureReal_studentized_eq_infinitePi ν Y hind hY hS_lt_m
  have hsub : {ω : ℕ → ℝ | (fun i : Fin n ↦ ω i.1) ∈ S_lt} ⊆
      {ω : ℕ → ℝ | (fun i : Fin n ↦ ω i.1) ∈ S_le} := fun _ hω ↦ by
    dsimp only [Set.mem_ofPred_eq, S_lt, S_le] at hω ⊢
    exact le_of_lt hω
  have hmono : P₀.real {ω : ℕ → ℝ | (fun i : Fin n ↦ ω i.1) ∈ S_lt} ≤
      P₀.real {ω : ℕ → ℝ | (fun i : Fin n ↦ ω i.1) ∈ S_le} := measureReal_mono hsub
  have hs_le_sand : edgeworthCdf 6 (hallEdgeworthCoeff n γ κ z) z -
        max C₁ C₂ * (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      P₀.real {ω : ℕ → ℝ | (fun i : Fin n ↦ ω i.1) ∈ S_lt} ∧
      P₀.real {ω : ℕ → ℝ | (fun i : Fin n ↦ ω i.1) ∈ S_le} ≤
        edgeworthCdf 6 (hallEdgeworthCoeff n γ κ z) z +
          max C₁ C₂ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rcases le_or_gt 0 z with hz0 | hz0
    · obtain ⟨hup, hlo⟩ := hpos_bd n hn₁ z ⟨hz0, hz.2⟩
      have hmax : C₁ ≤ max C₁ C₂ := le_max_left _ _
      have hdn : 0 ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
      have hC₁d : C₁ * (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ max C₁ C₂ * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hmax hdn
      change P₀.real {ω : ℕ → ℝ | (fun i : Fin n ↦ ω i.1) ∈ S_le} ≤
        edgeworthCdf 6 (hallEdgeworthCoeff n γ κ z) z + C₁ * (n : ℝ) ^ (-(3 / 2 : ℝ)) at hup
      change edgeworthCdf 6 (hallEdgeworthCoeff n γ κ z) z - C₁ * (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        P₀.real {ω : ℕ → ℝ | (fun i : Fin n ↦ ω i.1) ∈ S_lt} at hlo
      exact ⟨by linarith [hlo, hC₁d], by linarith [hup, hC₁d]⟩
    · have hxz : -z ∈ Set.Icc 0 R := ⟨by linarith, by linarith [hz.1]⟩
      obtain ⟨hup_neg, hlo_neg⟩ := hneg_bd n hn₂ (-z) hxz
      let Y₀_neg : Fin n → (ℕ → ℝ) → ℝ := fun i ω ↦ -ω i.1
      have hY0_neg_ind : iIndepFun Y₀_neg P₀ :=
        ((iIndepFun_infinitePi fun _ ↦ measurable_id).precomp Fin.val_injective).comp
          (fun _ y ↦ -y) (fun _ ↦ measurable_neg)
      have hY0_neg_law (i : Fin n) : HasLaw (Y₀_neg i) ν_neg P₀ :=
        ⟨(measurable_neg.comp (measurable_pi_apply i.1)).aemeasurable, by
          dsimp only [ν_neg]
          have hm_eval : Measure.map (fun ω : ℕ → ℝ ↦ ω i.1) P₀ = ν :=
            Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) i.1
          change Measure.map (Neg.neg ∘ fun ω : ℕ → ℝ ↦ ω i.1) P₀ = Measure.map Neg.neg ν
          exact (Measure.map_map measurable_neg (measurable_pi_apply i.1)).symm.trans
            (congrArg (Measure.map Neg.neg) hm_eval)⟩
      let S'_le : Set (Fin n → ℝ) := {y : Fin n → ℝ |
        -Real.sqrt (n : ℝ) * sampleMean y ≤ (-z) * Real.sqrt (sampleVariance y)}
      let S'_lt : Set (Fin n → ℝ) := {y : Fin n → ℝ |
        -Real.sqrt (n : ℝ) * sampleMean y < (-z) * Real.sqrt (sampleVariance y)}
      have hS'_le_m : MeasurableSet S'_le := by
        have hm1 : Measurable fun y : Fin n → ℝ ↦ -Real.sqrt (n : ℝ) * sampleMean y := by
          simp only [sampleMean_apply]; fun_prop
        have hm2 : Measurable fun y : Fin n → ℝ ↦ (-z) * Real.sqrt (sampleVariance y) := by
          simp only [sampleVariance_def, sampleCentralMoment_def, sampleMean_apply]; fun_prop
        exact measurableSet_le hm1 hm2
      have hS'_lt_m : MeasurableSet S'_lt := by
        have hm1 : Measurable fun y : Fin n → ℝ ↦ -Real.sqrt (n : ℝ) * sampleMean y := by
          simp only [sampleMean_apply]; fun_prop
        have hm2 : Measurable fun y : Fin n → ℝ ↦ (-z) * Real.sqrt (sampleVariance y) := by
          simp only [sampleVariance_def, sampleCentralMoment_def, sampleMean_apply]; fun_prop
        exact measurableSet_lt hm1 hm2
      have hmean_neg (y : Fin n → ℝ) : sampleMean (fun i ↦ -y i) = -sampleMean y := by
        simp [sampleMean_apply, Finset.sum_neg_distrib, neg_div]
      have hvar_neg (y : Fin n → ℝ) : sampleVariance (fun i ↦ -y i) = sampleVariance y := by
        simp only [sampleVariance_def, sampleCentralMoment_def, hmean_neg]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      have hcompl_le : {ω : ℕ → ℝ | (fun i : Fin n ↦ ω i.1) ∈ S_le} =
          ({ω : ℕ → ℝ | (fun i : Fin n ↦ Y₀_neg i ω) ∈ S'_lt})ᶜ := by
        ext ω
        simp only [S_le, S'_lt, Set.mem_compl_iff, Set.mem_ofPred_eq, Y₀_neg, hmean_neg, hvar_neg,
          not_lt]
        constructor <;> intro h <;> linarith
      have hcompl_lt : {ω : ℕ → ℝ | (fun i : Fin n ↦ ω i.1) ∈ S_lt} =
          ({ω : ℕ → ℝ | (fun i : Fin n ↦ Y₀_neg i ω) ∈ S'_le})ᶜ := by
        ext ω
        simp only [S_lt, S'_le, Set.mem_compl_iff, Set.mem_ofPred_eq, Y₀_neg, hmean_neg, hvar_neg,
          not_le]
        constructor <;> intro h <;> linarith
      have hmS'_le : MeasurableSet {ω : ℕ → ℝ | (fun i : Fin n ↦ Y₀_neg i ω) ∈ S'_le} :=
        hS'_le_m.preimage
          (measurable_pi_iff.mpr fun i ↦ measurable_neg.comp (measurable_pi_apply i.1))
      have hmS'_lt : MeasurableSet {ω : ℕ → ℝ | (fun i : Fin n ↦ Y₀_neg i ω) ∈ S'_lt} :=
        hS'_lt_m.preimage
          (measurable_pi_iff.mpr fun i ↦ measurable_neg.comp (measurable_pi_apply i.1))
      have hP0_le_compl : P₀.real {ω : ℕ → ℝ | (fun i : Fin n ↦ ω i.1) ∈ S_le} =
          1 - (Measure.infinitePi fun _ : ℕ ↦ ν_neg).real
            {ω : ℕ → ℝ | (fun i : Fin n ↦ ω i.1) ∈ S'_lt} := by
        rw [hcompl_le, measureReal_compl hmS'_lt, probReal_univ,
          measureReal_studentized_eq_infinitePi ν_neg Y₀_neg hY0_neg_ind hY0_neg_law hS'_lt_m]
      have hP0_lt_compl : P₀.real {ω : ℕ → ℝ | (fun i : Fin n ↦ ω i.1) ∈ S_lt} =
          1 - (Measure.infinitePi fun _ : ℕ ↦ ν_neg).real
            {ω : ℕ → ℝ | (fun i : Fin n ↦ ω i.1) ∈ S'_le} := by
        rw [hcompl_lt, measureReal_compl hmS'_le, probReal_univ,
          measureReal_studentized_eq_infinitePi ν_neg Y₀_neg hY0_neg_ind hY0_neg_law hS'_le_m]
      have hedge := edgeworthCdf_hallEdgeworthCoeff_neg n γ κ z
      have hmax : C₂ ≤ max C₁ C₂ := le_max_right _ _
      have hdn : 0 ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
      have hC₂d : C₂ * (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ max C₁ C₂ * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hmax hdn
      change (Measure.infinitePi fun _ : ℕ ↦ ν_neg).real
          {ω : ℕ → ℝ | (fun i : Fin n ↦ ω i.1) ∈ S'_le} ≤
        edgeworthCdf 6 (hallEdgeworthCoeff n (-γ) κ (-z)) (-z) + C₂ * (n : ℝ) ^ (-(3 / 2 : ℝ))
        at hup_neg
      change edgeworthCdf 6 (hallEdgeworthCoeff n (-γ) κ (-z)) (-z) -
          C₂ * (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        (Measure.infinitePi fun _ : ℕ ↦ ν_neg).real
          {ω : ℕ → ℝ | (fun i : Fin n ↦ ω i.1) ∈ S'_lt} at hlo_neg
      exact ⟨by linarith [hP0_lt_compl, hup_neg, hedge, hC₂d],
        by linarith [hP0_le_compl, hlo_neg, hedge, hC₂d]⟩
  rw [hP_le, hP_lt]
  refine ⟨abs_le.mpr ⟨by linarith [hs_le_sand.1, hmono], by linarith [hs_le_sand.2]⟩,
    abs_le.mpr ⟨by linarith [hs_le_sand.1], by linarith [hs_le_sand.2, hmono]⟩⟩

/-- **Uniform two-term Studentized Edgeworth expansion (general distribution)**: for any Borel
probability measure `ν` on `ℝ` with `MemLp id 8 ν` and `HasSqPairCramerCondition ν id`, let
`μ = ∫ y dν`, `σ = √Var[id; ν]` (`σ > 0`), `γ = (∫ (y - μ)³ dν) / σ³`, and
`κ = (∫ (y - μ)⁴ dν) / σ⁴ - 3`. Then for every `R > 0`, there exist `N₀ ≥ 16` and `B > 0`
(depending only on `ν` and `R`) such that for every probability space `(Ω, P)`, every `n ≥ N₀`,
every i.i.d. tuple `X : Fin n → Ω → ℝ` with law `ν`, and every `z ∈ [-R, R]`, both
`P.real {ω | μ ≤ X̄ + z σ̂ / √n}` and `P.real {ω | μ < X̄ + z σ̂ / √n}` approximate
`edgeworthCdf 6 (hallEdgeworthCoeff n γ κ z) z` within `B * n ^ (-(3 / 2))`. -/
theorem exists_abs_measureReal_studentized_sub_edgeworthCdf_le_of_sqPairCramer
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν8 : MemLp id 8 ν)
    (hcramer : HasSqPairCramerCondition ν id) {R : ℝ} (hR : 0 < R) :
    let μ := ∫ y : ℝ, y ∂ν
    let σ := Real.sqrt Var[id; ν]
    let γ := (∫ y : ℝ, (y - μ) ^ 3 ∂ν) / σ ^ 3
    let κ := (∫ y : ℝ, (y - μ) ^ 4 ∂ν) / σ ^ 4 - 3
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∃ B > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (n : ℕ), N₀ ≤ n → ∀ {X : Fin n → Ω → ℝ}, iIndepFun X P →
      (∀ i : Fin n, HasLaw (X i) ν P) → ∀ z ∈ Set.Icc (-R) R,
      |P.real {ω : Ω | μ ≤ sampleMean (fun i ↦ X i ω) +
          z * Real.sqrt (sampleVariance (fun i ↦ X i ω)) / Real.sqrt (n : ℝ)} -
        edgeworthCdf 6 (hallEdgeworthCoeff n γ κ z) z| ≤ B * (n : ℝ) ^ (-(3 / 2 : ℝ)) ∧
      |P.real {ω : Ω | μ < sampleMean (fun i ↦ X i ω) +
          z * Real.sqrt (sampleVariance (fun i ↦ X i ω)) / Real.sqrt (n : ℝ)} -
        edgeworthCdf 6 (hallEdgeworthCoeff n γ κ z) z| ≤ B * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  intro μ σ γ κ
  have hvar_pos : 0 < Var[id; ν] :=
    variance_pos_of_hasSqPairCramerCondition (hν8.mono_exponent (by norm_num)) hcramer
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar_pos
  have hσ2 : σ ^ 2 = Var[id; ν] := Real.sq_sqrt hvar_pos.le
  let std : ℝ → ℝ := fun y ↦ (y - μ) / σ
  let ν_std : Measure ℝ := ν.map std
  have hstd_m : Measurable std := by fun_prop
  have _ : IsProbabilityMeasure ν_std :=
    (Measure.isProbabilityMeasure_map_iff hstd_m.aemeasurable).mpr inferInstance
  have hstd_mem : MemLp std 8 ν :=
    ((hν8.sub (memLp_const μ)).const_mul σ⁻¹).ae_eq (ae_of_all _ fun y ↦ by dsimp [std]; ring)
  have hνstd8 : MemLp id 8 ν_std :=
    (memLp_map_measure_iff aestronglyMeasurable_id hstd_m.aemeasurable).mpr hstd_mem
  have hν_int1 : Integrable id ν := hν8.integrable (by norm_num)
  have hstd_mean : ∫ y : ℝ, y ∂ν_std = 0 := by
    dsimp only [ν_std]
    rw [integral_map hstd_m.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun y : ℝ ↦ y) _)]
    have heq : (fun y : ℝ ↦ std y) = fun y ↦ (y - μ) * σ⁻¹ := funext fun y ↦ div_eq_mul_inv _ _
    have hid : Integrable (fun a : ℝ ↦ a) ν := hν_int1
    rw [heq, integral_mul_const, integral_sub hid (integrable_const μ),
      integral_const, probReal_univ, one_smul]
    change (μ - μ) * σ⁻¹ = 0; ring
  have hvar_eq : Var[id; ν] = ∫ y : ℝ, (y - μ) ^ 2 ∂ν :=
    variance_eq_integral (hν8.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 8)).aemeasurable
  have hstd_mean2 : ∫ y : ℝ, y ^ 2 ∂ν_std = 1 := by
    dsimp only [ν_std]
    rw [integral_map hstd_m.aemeasurable (by fun_prop)]
    simp_rw [std, div_pow, div_eq_mul_inv]
    rw [integral_mul_const, ← hvar_eq, ← hσ2]
    exact mul_inv_cancel₀ (pow_ne_zero 2 hσ_pos.ne')
  have hstd_γ : ∫ y : ℝ, y ^ 3 ∂ν_std = γ := by
    dsimp only [ν_std, γ]
    rw [integral_map hstd_m.aemeasurable (by fun_prop)]
    simp_rw [std, div_pow, div_eq_mul_inv]
    rw [integral_mul_const, ← div_eq_mul_inv]
  have hstd_κ : (∫ y : ℝ, y ^ 4 ∂ν_std) - 3 = κ := by
    dsimp only [ν_std, κ]
    rw [integral_map hstd_m.aemeasurable (by fun_prop)]
    simp_rw [std, div_pow, div_eq_mul_inv]
    rw [integral_mul_const, ← div_eq_mul_inv]
  have hstd_cramer : HasSqPairCramerCondition ν_std id := by
    have hc := hasBivariateCramerCondition_standardize_sqPair
      (hν8.mono_exponent (by norm_num)) hcramer
    change HasBivariateCramerCondition ν std (fun ω ↦ std ω ^ 2 - 1) at hc
    obtain ⟨R₀, hR₀, θ, hθ, hbound⟩ := hc
    refine ⟨R₀, hR₀, θ, hθ, fun s₁ s₂ hs ↦ ?_⟩
    have hbiv : bivCharFun ν_std id (fun y ↦ id y ^ 2) s₁ s₂ =
        Complex.exp (((s₂ : ℝ) : ℂ) * Complex.I) *
          bivCharFun ν std (fun ω ↦ std ω ^ 2 - 1) s₁ s₂ := by
      rw [bivCharFun_def, bivCharFun_def, integral_map hstd_m.aemeasurable (by fun_prop),
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [id_eq]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hbiv, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hbound s₁ s₂ hs
  obtain ⟨N₀, hN₀16, B, hB, hbound⟩ :=
    exists_abs_measureReal_studentized_sub_edgeworthCdf_le ν_std hνstd8 hstd_mean hstd_mean2
      hstd_cramer hR
  rw [hstd_γ, hstd_κ] at hbound
  refine ⟨N₀, hN₀16, B, hB, fun {Ω} _ {P} n hn {X} hind hX z hz ↦ ?_⟩
  let Y : Fin n → Ω → ℝ := fun i ω ↦ std (X i ω)
  have hindY : iIndepFun Y P := hind.comp (fun _ ↦ std) (fun _ ↦ hstd_m)
  have hY : ∀ i : Fin n, HasLaw (Y i) ν_std P := fun i ↦
    ⟨hstd_m.comp_aemeasurable (hX i).aemeasurable, by
      rw [show Y i = std ∘ X i from rfl,
        ← AEMeasurable.map_map_of_aemeasurable hstd_m.aemeasurable (hX i).aemeasurable,
        (hX i).map_eq]⟩
  have hmean_Y (ω : Ω) : sampleMean (fun i ↦ Y i ω) =
      (sampleMean (fun i ↦ X i ω) - μ) / σ := by
    simp only [sampleMean_apply, Y, std, div_eq_mul_inv, sub_eq_add_neg, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp [hn0, hσ_pos.ne']
  have hvar_Y (ω : Ω) : sampleVariance (fun i ↦ Y i ω) =
      sampleVariance (fun i ↦ X i ω) / σ ^ 2 := by
    simp only [sampleVariance_def, sampleCentralMoment_def, hmean_Y, Y, std]
    have hsum : ∑ i : Fin n, ((X i ω - μ) / σ - (sampleMean (fun i ↦ X i ω) - μ) / σ) ^ 2 =
        (∑ i : Fin n, (X i ω - sampleMean (fun i ↦ X i ω)) ^ 2) / σ ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hσ_pos.ne']; ring
    rw [hsum]; ring
  have hsqrt_Y (ω : Ω) : Real.sqrt (sampleVariance (fun i ↦ Y i ω)) =
      Real.sqrt (sampleVariance (fun i ↦ X i ω)) / σ := by
    rw [hvar_Y, Real.sqrt_div (sampleVariance_nonneg _), Real.sqrt_sq hσ_pos.le]
  have hsrn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hev_le : {ω : Ω | μ ≤ sampleMean (fun i ↦ X i ω) +
        z * Real.sqrt (sampleVariance (fun i ↦ X i ω)) / Real.sqrt (n : ℝ)} =
      {ω : Ω | -Real.sqrt (n : ℝ) * sampleMean (fun i ↦ Y i ω) ≤
        z * Real.sqrt (sampleVariance (fun i ↦ Y i ω))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hmean_Y, hsqrt_Y]
    have h1 : (-Real.sqrt (n : ℝ) * ((sampleMean (fun i ↦ X i ω) - μ) / σ) ≤
        z * (Real.sqrt (sampleVariance (fun i ↦ X i ω)) / σ)) ↔
        -Real.sqrt (n : ℝ) * (sampleMean (fun i ↦ X i ω) - μ) ≤
          z * Real.sqrt (sampleVariance (fun i ↦ X i ω)) := by
      rw [show -Real.sqrt (n : ℝ) * ((sampleMean (fun i ↦ X i ω) - μ) / σ) =
          (-Real.sqrt (n : ℝ) * (sampleMean (fun i ↦ X i ω) - μ)) / σ by ring,
        show z * (Real.sqrt (sampleVariance (fun i ↦ X i ω)) / σ) =
          (z * Real.sqrt (sampleVariance (fun i ↦ X i ω))) / σ by ring]
      exact div_le_div_iff_of_pos_right hσ_pos
    have hmul : -Real.sqrt (n : ℝ) * (sampleMean (fun i ↦ X i ω) - μ) =
        Real.sqrt (n : ℝ) * (μ - sampleMean (fun i ↦ X i ω)) := by ring
    rw [h1, hmul, ← le_div_iff₀' hsrn_pos]
    constructor <;> intro h <;> linarith
  have hev_lt : {ω : Ω | μ < sampleMean (fun i ↦ X i ω) +
        z * Real.sqrt (sampleVariance (fun i ↦ X i ω)) / Real.sqrt (n : ℝ)} =
      {ω : Ω | -Real.sqrt (n : ℝ) * sampleMean (fun i ↦ Y i ω) <
        z * Real.sqrt (sampleVariance (fun i ↦ Y i ω))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hmean_Y, hsqrt_Y]
    have h1 : (-Real.sqrt (n : ℝ) * ((sampleMean (fun i ↦ X i ω) - μ) / σ) <
        z * (Real.sqrt (sampleVariance (fun i ↦ X i ω)) / σ)) ↔
        -Real.sqrt (n : ℝ) * (sampleMean (fun i ↦ X i ω) - μ) <
          z * Real.sqrt (sampleVariance (fun i ↦ X i ω)) := by
      rw [show -Real.sqrt (n : ℝ) * ((sampleMean (fun i ↦ X i ω) - μ) / σ) =
          (-Real.sqrt (n : ℝ) * (sampleMean (fun i ↦ X i ω) - μ)) / σ by ring,
        show z * (Real.sqrt (sampleVariance (fun i ↦ X i ω)) / σ) =
          (z * Real.sqrt (sampleVariance (fun i ↦ X i ω))) / σ by ring]
      exact div_lt_div_iff_of_pos_right hσ_pos
    have hmul : -Real.sqrt (n : ℝ) * (sampleMean (fun i ↦ X i ω) - μ) =
        Real.sqrt (n : ℝ) * (μ - sampleMean (fun i ↦ X i ω)) := by ring
    rw [h1, hmul, ← lt_div_iff₀' hsrn_pos]
    constructor <;> intro h <;> linarith
  rw [hev_le, hev_lt]
  exact hbound n hn hindY hY z hz

/-- Non-vacuous active witness for `exists_abs_measureReal_studentized_sub_edgeworthCdf_le`:
for standard Gaussian i.i.d. observations (`γ = 0, κ = 0`), the uniform `O(n ^ (-3/2))`
Edgeworth expansion holds on `Measure.pi` for all `z ∈ [-3, 3]`. -/
theorem exists_nontrivial_studentizedEdgeworth :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∃ B > 0, ∀ n : ℕ, N₀ ≤ n → ∀ z ∈ Set.Icc (-3 : ℝ) 3,
      let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
      |P.real {ω : Fin n → ℝ | -Real.sqrt (n : ℝ) * sampleMean ω ≤
          z * Real.sqrt (sampleVariance ω)} -
        edgeworthCdf 6 (hallEdgeworthCoeff n 0 0 z) z| ≤ B * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hmem : MemLp id 8 (gaussianReal 0 1) := memLp_id_gaussianReal 8
  have hm1 : ∫ y : ℝ, y ∂gaussianReal 0 1 = 0 := by simp
  have hm2 : ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (hmem.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 8)).aemeasurable] at h
    simpa using h
  have hcr : HasSqPairCramerCondition (gaussianReal 0 1) id :=
    hasSqPairCramerCondition_gaussianReal_zero_one
  obtain ⟨N₀, hN₀, B, hB, hbd⟩ :=
    exists_abs_measureReal_studentized_sub_edgeworthCdf_le (gaussianReal 0 1) hmem hm1 hm2 hcr
      (by norm_num : (0 : ℝ) < 3)
  have hm3 : ∫ y : ℝ, y ^ 3 ∂gaussianReal 0 1 = 0 := by
    have h3 := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
    simpa [centralMoment] using h3
  have hm4 : (∫ y : ℝ, y ^ 4 ∂gaussianReal 0 1) - 3 = 0 := by
    have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 (1 : ℝ≥0)
    simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at h4
    linarith
  rw [hm3, hm4] at hbd
  refine ⟨N₀, hN₀, B, hB, fun n hn z hz ↦ ?_⟩
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have _ : IsProbabilityMeasure (gaussianReal (0 : ℝ) 1) := instIsProbabilityMeasureGaussianReal _ _
  have hind : iIndepFun (fun (i : Fin n) (ω : Fin n → ℝ) ↦ ω i) P :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hlaw (i : Fin n) : HasLaw (fun ω : Fin n → ℝ ↦ ω i) (gaussianReal 0 1) P :=
    (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).hasLaw
  exact (hbd n hn hind hlaw z hz).1

end MainStudentizedEdgeworth

end ProbabilityTheory

