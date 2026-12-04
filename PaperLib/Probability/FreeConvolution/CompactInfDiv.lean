module

public import PaperLib.Probability.FreeConvolution.CompactCumulants

import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Probability.FreeProbability.Semicircular.Basic
import TauCeti.Probability.FreeProbability.Semicircular.Law
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Characterization of Compactly Supported Free Infinite Divisibility

This module establishes the four-way equivalence characterizing compactly supported `⊞`-infinitely
divisible Borel probability measures on `ℝ` via Hankel positive semidefiniteness of the shifted
free cumulant sequence `m ↦ κ_{m+2}(μ)`, compactly supported representing measures `τ` for
`κ_{m+2}(μ)`, and limits of second-moment-reweighted compactly supported measures (compound free
Poisson moment limits), together with the $C^*$-algebra law specialization and explicit Dirac,
semicircle, and symmetric Bernoulli benchmarks.

## Main declarations

* `ProbabilityTheory.isFreeInfDiv_tfae_of_support_subset_Icc`: four-way equivalence (`List.TFAE`)
  between `IsFreeInfDiv μ`, `IsHankelPosSemidef (fun m ↦ measureFreeCumulant μ (m + 2))`,
  compactly supported moment representation `measureFreeCumulant μ (m + 2) = ∫ t ^ m ∂τ`, and
  compactly supported moment-limit approximation of `measureFreeCumulant μ n` for `n ≥ 2`.
* `ProbabilityTheory.isFreeInfDiv_iff_isHankelPosSemidef_of_support_subset_Icc`: equivalence of
  `IsFreeInfDiv μ` and Hankel positive semidefiniteness of the shifted free cumulants.
* `ProbabilityTheory.exists_compact_measure_measureFreeCumulant_eq_of_isFreeInfDiv`: existence of
  a compactly supported representing measure for `m ↦ measureFreeCumulant μ (m + 2)`.
* `ProbabilityTheory.exists_compoundFreePoisson_approx_of_isFreeInfDiv`: approximation of higher
  free cumulants by moments of compactly supported measures away from `0`.
* `ProbabilityTheory.isFreeInfDiv_of_measureFreeCumulant_eq_integral_pow`: sufficiency of a
  compactly supported representing measure for `IsFreeInfDiv μ`.
* `PositiveLinearMap.isFreeInfDiv_law_iff_isHankelPosSemidef`: $C^*$-algebra state law
  specialization of the Hankel positive semidefiniteness criterion.
* `ProbabilityTheory.measureFreeCumulant_dirac`: free cumulants of `Measure.dirac a`.
* `ProbabilityTheory.measureFreeCumulant_semicircleReal`,
  `ProbabilityTheory.isFreeInfDiv_semicircleReal`: free cumulants and `⊞`-infinite divisibility
  of the semicircle law `semicircleReal a v`.
* `ProbabilityTheory.not_isHankelPosSemidef_measureFreeCumulant_bernoulli`: failure of Hankel
  positive semidefiniteness for the shifted cumulants of the symmetric Bernoulli law.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Metric Set Polynomial
open scoped Topology ENNReal NNReal PowerSeries ComplexOrder

namespace ProbabilityTheory

/-! ### Part 1: Algebraic and analytic helpers for the four-way equivalence -/

private lemma ae_abs_le_of_compl_Icc {μ : Measure ℝ} {R : ℝ} (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) :
    ∀ᵐ x : ℝ ∂μ, |x| ≤ R := by
  filter_upwards [ae_iff.mpr hsupp] with x hx
  exact abs_le.mpr hx

private lemma integrable_pow_of_compl_Icc {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ}
    (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) (m : ℕ) : Integrable (fun x : ℝ ↦ x ^ m) μ := by
  refine Integrable.of_bound (continuous_id.pow m).aestronglyMeasurable (R ^ m) ?_
  filter_upwards [ae_abs_le_of_compl_Icc hsupp] with x hx
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg x) hx m

private lemma nevanlinnaKernel_eval_mul_I (u : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (1 + (u : ℂ) * ((y : ℂ) * I)) / ((y : ℂ) * I - (u : ℂ)) =
      ((u * (y ^ 2 - 1) / (u ^ 2 + y ^ 2) : ℝ) : ℂ) -
        ((y * (1 + u ^ 2) / (u ^ 2 + y ^ 2) : ℝ) : ℂ) * I := by
  have hden : (y : ℂ) * I - (u : ℂ) ≠ 0 := fun h0 ↦ by
    have him : ((y : ℂ) * I - (u : ℂ)).im = y := by
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      ring
    exact hy (by rw [← him, h0, Complex.zero_im])
  have hdenR : u ^ 2 + y ^ 2 ≠ 0 := by positivity
  rw [div_eq_iff hden, Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  constructor <;> · field_simp [hdenR]; ring

private lemma norm_nevanlinnaKernel_mul_I_le (u : ℝ) {y : ℝ} (hy : 1 ≤ y) :
    ‖(1 + (u : ℂ) * ((y : ℂ) * I)) / ((y : ℂ) * I - (u : ℂ))‖ ≤ 2 * y := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  rw [nevanlinnaKernel_eval_mul_I u hy0.ne']
  have h1 : |u * (y ^ 2 - 1) / (u ^ 2 + y ^ 2)| ≤ y := by
    rw [abs_div, abs_of_pos (by positivity : 0 < u ^ 2 + y ^ 2),
      div_le_iff₀ (by positivity : 0 < u ^ 2 + y ^ 2), abs_mul,
      abs_of_nonneg (by nlinarith : 0 ≤ y ^ 2 - 1)]
    have h2u : 2 * |u| * y ≤ u ^ 2 + y ^ 2 := by
      have : 0 ≤ (|u| - y) ^ 2 := sq_nonneg _
      nlinarith [sq_abs u]
    nlinarith [abs_nonneg u, sq_abs u]
  have h2 : |y * (1 + u ^ 2) / (u ^ 2 + y ^ 2)| ≤ y := by
    rw [abs_div, abs_of_pos (by positivity : 0 < u ^ 2 + y ^ 2),
      div_le_iff₀ (by positivity : 0 < u ^ 2 + y ^ 2), abs_mul,
      abs_of_pos hy0, abs_of_pos (by positivity : 0 < 1 + u ^ 2)]
    nlinarith
  have hre : ‖((u * (y ^ 2 - 1) / (u ^ 2 + y ^ 2) : ℝ) : ℂ)‖ ≤ y := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact h1
  have him : ‖((y * (1 + u ^ 2) / (u ^ 2 + y ^ 2) : ℝ) : ℂ) * I‖ ≤ y := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; exact h2
  exact (norm_sub_le _ _).trans (by linarith)

private lemma summable_measureFreeCumulant_mul_inv_pow' (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R) (hsupp : μ (Set.Icc (-R) R)ᶜ = 0)
    {z : ℂ} (hz : 16 * (R + 1) < ‖z‖) :
    Summable (fun n : ℕ ↦ ((measureFreeCumulant μ (n + 1) : ℝ) : ℂ) * z⁻¹ ^ n) := by
  let C₀ : ℝ := 16 * (R + 1)
  have hz0 : 0 < ‖z‖ := (by dsimp [C₀]; positivity : 0 < C₀).trans hz
  have hq : C₀ * ‖z⁻¹‖ < 1 := by rw [norm_inv, ← div_eq_mul_inv, div_lt_one hz0]; exact hz
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hq).mul_left C₀)
    fun n ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  calc |measureFreeCumulant μ (n + 1)| * ‖z⁻¹‖ ^ n
      ≤ (16 * R) ^ (n + 1) * ‖z⁻¹‖ ^ n :=
        mul_le_mul_of_nonneg_right (abs_measureFreeCumulant_le_mul_pow μ hR hsupp (n + 1))
          (by positivity)
    _ ≤ C₀ ^ (n + 1) * ‖z⁻¹‖ ^ n :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by dsimp [C₀]; linarith) _) (by positivity)
    _ = C₀ * (C₀ * ‖z⁻¹‖) ^ n := by rw [pow_succ', mul_assoc, ← mul_pow]

private lemma inv_mul_I_pow_even (y : ℝ) (k : ℕ) :
    ((y : ℂ) * I)⁻¹ ^ (2 * k) = (((-1 : ℝ) ^ k * y⁻¹ ^ (2 * k) : ℝ) : ℂ) := by
  rw [pow_mul, mul_inv, mul_pow, inv_I, neg_sq, Complex.I_sq, ← Complex.ofReal_inv]
  push_cast; ring

private lemma inv_mul_I_pow_odd (y : ℝ) (k : ℕ) :
    ((y : ℂ) * I)⁻¹ ^ (2 * k + 1) = -((((-1 : ℝ) ^ k * y⁻¹ ^ (2 * k + 1) : ℝ) : ℂ) * I) := by
  rw [pow_succ, inv_mul_I_pow_even, mul_inv, inv_I, ← Complex.ofReal_inv]
  push_cast; ring

private lemma alternating_geom_sub_cauchy (k : ℕ) {u y : ℝ} (hy : y ≠ 0) :
    (-1 : ℝ) ^ k * y ^ (2 * k) *
      (y ^ 2 / (u ^ 2 + y ^ 2) - ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * u ^ (2 * j) * y⁻¹ ^ (2 * j)) =
      u ^ (2 * k) * (y ^ 2 / (u ^ 2 + y ^ 2)) := by
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
  have hden : u ^ 2 + y ^ 2 ≠ 0 := by positivity
  let r : ℝ := -u ^ 2 * y⁻¹ ^ 2
  have hr1 : 1 - r = (u ^ 2 + y ^ 2) / y ^ 2 := by dsimp [r]; field_simp [hy2]; ring
  have hr1_ne : 1 - r ≠ 0 := by rw [hr1]; exact div_ne_zero hden hy2
  have hgeom := geom_sum_mul r k
  have hsum : ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * u ^ (2 * j) * y⁻¹ ^ (2 * j) =
      ∑ j ∈ Finset.range k, r ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [r]; rw [mul_pow, neg_eq_neg_one_mul, mul_pow, ← pow_mul]; ring
  have hsum_val : (∑ j ∈ Finset.range k, r ^ j) = (1 - r ^ k) / (1 - r) := by
    rw [eq_div_iff hr1_ne]; linear_combination -hgeom
  have hy_val : y ^ 2 / (u ^ 2 + y ^ 2) = 1 / (1 - r) := by rw [hr1, one_div_div]
  rw [hsum, hy_val, hsum_val, ← sub_div, sub_sub_cancel, div_eq_mul_one_div, ← hy_val]
  have hrk : r ^ k = (-1 : ℝ) ^ k * u ^ (2 * k) * y⁻¹ ^ (2 * k) := by
    dsimp [r]; rw [mul_pow, neg_eq_neg_one_mul, mul_pow, ← pow_mul]; ring
  have hpow_mul : y ^ (2 * k) * y⁻¹ ^ (2 * k) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hy, one_pow]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul]; exact (even_two_mul k).neg_one_pow
  rw [hrk, show (-1 : ℝ) ^ k * y ^ (2 * k) * (((-1 : ℝ) ^ k * u ^ (2 * k) * y⁻¹ ^ (2 * k)) *
    (y ^ 2 / (u ^ 2 + y ^ 2))) = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
      (y ^ (2 * k) * y⁻¹ ^ (2 * k)) * (u ^ (2 * k) * (y ^ 2 / (u ^ 2 + y ^ 2))) by ring,
    hsign, hpow_mul, one_mul, one_mul]

private lemma tendsto_shifted_alternating_tsum (a : ℕ → ℝ) {B₀ C : ℝ} (hB₀ : 0 ≤ B₀) (hC : 0 < C)
    (ha : ∀ m : ℕ, |a m| ≤ B₀ * C ^ (2 * m)) (k : ℕ) :
    Tendsto
      (fun y : ℝ ↦ (-1 : ℝ) ^ k * y ^ (2 * k) *
        ((∑' m : ℕ, (-1 : ℝ) ^ m * a m * y⁻¹ ^ (2 * m)) -
          ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * a j * y⁻¹ ^ (2 * j)))
      atTop (nhds (a k)) := by
  let g : ℝ → ℕ → ℝ := fun y m ↦ (-1 : ℝ) ^ m * a (m + k) * y⁻¹ ^ (2 * m)
  have heq : ∀ᶠ y : ℝ in atTop,
      (-1 : ℝ) ^ k * y ^ (2 * k) *
        ((∑' m : ℕ, (-1 : ℝ) ^ m * a m * y⁻¹ ^ (2 * m)) -
          ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * a j * y⁻¹ ^ (2 * j)) =
      ∑' m : ℕ, g y m := by
    filter_upwards [eventually_gt_atTop (2 * C)] with y hy
    have hy0 : 0 < y := (by positivity : 0 < 2 * C).trans hy
    have hq : (C * y⁻¹) ^ 2 < 1 := by
      have hCy : C * y⁻¹ < 1 / 2 := by rw [← div_eq_mul_inv, div_lt_iff₀ hy0]; linarith
      nlinarith [mul_nonneg hC.le (inv_nonneg.mpr hy0.le)]
    have hsum : Summable (fun m : ℕ ↦ (-1 : ℝ) ^ m * a m * y⁻¹ ^ (2 * m)) := by
      refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (sq_nonneg _) hq).mul_left B₀)
        fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, abs_of_nonneg (inv_nonneg.mpr hy0.le)]
      refine (mul_le_mul_of_nonneg_right (ha m) (by positivity)).trans_eq ?_
      rw [pow_mul, pow_mul, mul_assoc, ← mul_pow, ← mul_pow]
    rw [← hsum.sum_add_tsum_nat_add k, add_sub_cancel_left, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    dsimp only [g]
    have hyk : y ^ (2 * k) * y⁻¹ ^ (2 * (m + k)) = y⁻¹ ^ (2 * m) := by
      rw [mul_add, pow_add, show y ^ (2 * k) * (y⁻¹ ^ (2 * m) * y⁻¹ ^ (2 * k)) =
        y⁻¹ ^ (2 * m) * (y * y⁻¹) ^ (2 * k) by rw [mul_pow]; ring, mul_inv_cancel₀ hy0.ne',
        one_pow, mul_one]
    have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (m + k) = (-1 : ℝ) ^ m := by
      rw [← pow_add, show k + (m + k) = 2 * k + m by ring, pow_add,
        (even_two_mul k).neg_one_pow, one_mul]
    rw [show (-1 : ℝ) ^ k * y ^ (2 * k) * ((-1 : ℝ) ^ (m + k) * a (m + k) *
      y⁻¹ ^ (2 * (m + k))) = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (m + k)) * a (m + k) *
        (y ^ (2 * k) * y⁻¹ ^ (2 * (m + k))) by ring, hsign, hyk]
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have htend_m : ∀ m : ℕ, Tendsto (fun y : ℝ ↦ g y m) atTop (nhds (if m = 0 then a k else 0)) := by
    intro m
    rcases m with _ | m
    · simp [g]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have h0 : Tendsto (fun y : ℝ ↦ y⁻¹ ^ (2 * (m + 1))) atTop (nhds ((0 : ℝ) ^ (2 * (m + 1)))) :=
        tendsto_inv_atTop_zero.pow (2 * (m + 1))
      rw [zero_pow (by omega)] at h0
      simpa [g, mul_assoc] using
        (tendsto_const_nhds (x := (-1 : ℝ) ^ (m + 1) * a (m + 1 + k))).mul h0
  have hsum_bound : Summable (fun m : ℕ ↦ B₀ * C ^ (2 * k) * (1 / 4 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  have ht := tendsto_tsum_of_dominated_convergence hsum_bound htend_m
    (eventually_atTop.mpr ⟨2 * C, fun y hy m ↦ by
      have hy0 : 0 < y := (by positivity : 0 < 2 * C).trans_le hy
      have hCy : C * y⁻¹ ≤ 1 / 2 := by rw [← div_eq_mul_inv, div_le_iff₀ hy0]; linarith
      rw [Real.norm_eq_abs]
      dsimp only [g]
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
        abs_of_nonneg (inv_nonneg.mpr hy0.le)]
      calc |a (m + k)| * y⁻¹ ^ (2 * m)
          ≤ B₀ * C ^ (2 * k) * ((C * y⁻¹) ^ 2) ^ m := by
            refine (mul_le_mul_of_nonneg_right (ha (m + k)) (by positivity)).trans_eq ?_
            rw [mul_add, pow_add, pow_mul, pow_mul, mul_pow]; ring
        _ ≤ B₀ * C ^ (2 * k) * ((1 / 2 : ℝ) ^ 2) ^ m := by gcongr
        _ = B₀ * C ^ (2 * k) * (1 / 4 : ℝ) ^ m := by norm_num⟩)
  simpa using ht

private lemma compl_Icc_eq_zero_of_integral_even_pow_le {τ : Measure ℝ} [IsFiniteMeasure τ]
    {C : ℝ} (hC : 0 < C)
    (hbd : ∀ k : ℕ, Integrable (fun u : ℝ ↦ u ^ (2 * k)) τ ∧
      ∫ u : ℝ, u ^ (2 * k) ∂τ ≤ C ^ (2 * k + 2)) :
    τ (Set.Icc (-C) C)ᶜ = 0 := by
  have htail : ∀ ε > 0, τ {u : ℝ | C + ε ≤ |u|} = 0 := fun ε hε ↦ by
    have hCE : 0 < C + ε := by linarith
    have hlim : Tendsto (fun k : ℕ ↦ C ^ 2 * (C / (C + ε)) ^ (2 * k)) atTop (nhds 0) := by
      have hq1 : C / (C + ε) < 1 := (div_lt_one hCE).mpr (by linarith)
      have hpow : Tendsto (fun k : ℕ ↦ ((C / (C + ε)) ^ 2) ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (by nlinarith [div_nonneg hC.le hCE.le])
      simpa only [← pow_mul, mul_zero] using tendsto_const_nhds.mul hpow
    have hle : ∀ k : ℕ, τ.real {u : ℝ | C + ε ≤ |u|} ≤ C ^ 2 * (C / (C + ε)) ^ (2 * k) := fun k ↦ by
      have hsub_set : {u : ℝ | C + ε ≤ |u|} ⊆ {u : ℝ | (C + ε) ^ (2 * k) ≤ u ^ (2 * k)} := by
        intro u hu
        have hu_eq : u ^ (2 * k) = |u| ^ (2 * k) := by
          rw [← abs_pow, abs_of_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg u) k)]
        change (C + ε) ^ (2 * k) ≤ u ^ (2 * k)
        rw [hu_eq]
        exact pow_le_pow_left₀ hCE.le hu (2 * k)
      have hm : (C + ε) ^ (2 * k) * τ.real {u : ℝ | C + ε ≤ |u|} ≤ ∫ u : ℝ, u ^ (2 * k) ∂τ :=
        (mul_le_mul_of_nonneg_left (measureReal_mono hsub_set) (by positivity)).trans
          (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun u ↦ by
            rw [pow_mul]; exact pow_nonneg (sq_nonneg u) k) (hbd k).1 ((C + ε) ^ (2 * k)))
      have h1 : (C + ε) ^ (2 * k) * τ.real {u : ℝ | C + ε ≤ |u|} ≤ C ^ 2 * C ^ (2 * k) :=
        hm.trans ((hbd k).2.trans_eq (by rw [pow_add]; ring))
      rw [← le_div_iff₀' (pow_pos hCE (2 * k))] at h1
      exact h1.trans_eq (by rw [mul_div_assoc, div_pow])
    have hnonpos : τ.real {u : ℝ | C + ε ≤ |u|} ≤ 0 :=
      ge_of_tendsto hlim (Eventually.of_forall hle)
    exact (measureReal_eq_zero_iff (μ := τ)).mp (le_antisymm hnonpos ENNReal.toReal_nonneg)
  have hsub : (Set.Icc (-C) C)ᶜ ⊆ ⋃ m : ℕ, {u : ℝ | C + 1 / ((m : ℝ) + 1) ≤ |u|} := by
    intro u hu
    have hlt : C < |u| := by by_contra hle; push Not at hle; exact hu (abs_le.mp hle)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    exact Set.mem_iUnion.mpr ⟨m, show C + 1 / ((m : ℝ) + 1) ≤ |u| by linarith⟩
  exact measure_mono_null hsub (measure_iUnion_null fun m ↦ htail _ (by positivity))

private lemma integrable_pow_two_mul_one_add_sq_of_im_eq (σ : Measure ℝ) [IsFiniteMeasure σ]
    {a : ℕ → ℝ} {B C₀ : ℝ} (hB1 : 1 ≤ B) (hC₀ : 0 < C₀)
    (ha_bd : ∀ k : ℕ, |a k| ≤ C₀ ^ 2 * C₀ ^ (2 * k))
    (him_eq : ∀ {y : ℝ}, B < y →
      ∫ u : ℝ, (y ^ 2 / (u ^ 2 + y ^ 2)) * (1 + u ^ 2) ∂σ =
        ∑' k : ℕ, (-1 : ℝ) ^ k * a k * y⁻¹ ^ (2 * k)) :
    ∀ k : ℕ, Integrable (fun u : ℝ ↦ u ^ (2 * k) * (1 + u ^ 2)) σ ∧
      ∫ u : ℝ, u ^ (2 * k) * (1 + u ^ 2) ∂σ = a k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let g : ℕ → ℝ → ℝ := fun n u ↦
      u ^ (2 * k) * ((((n : ℝ) + (B + 1)) ^ 2) / (u ^ 2 + ((n : ℝ) + (B + 1)) ^ 2)) * (1 + u ^ 2)
    have hg_int_eq : ∀ n : ℕ, Integrable (g n) σ ∧ ∫ u : ℝ, g n u ∂σ =
        (-1 : ℝ) ^ k * ((n : ℝ) + (B + 1)) ^ (2 * k) *
          ((∑' j : ℕ, (-1 : ℝ) ^ j * a j * ((n : ℝ) + (B + 1))⁻¹ ^ (2 * j)) -
            ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * a j * ((n : ℝ) + (B + 1))⁻¹ ^ (2 * j)) := by
      intro n
      let y : ℝ := (n : ℝ) + (B + 1)
      have hyB : B < y := by dsimp [y]; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      have hy0 : 0 < y := zero_lt_one.trans_le (hB1.trans hyB.le)
      have hbase_int : Integrable (fun u : ℝ ↦ (y ^ 2 / (u ^ 2 + y ^ 2)) * (1 + u ^ 2)) σ := by
        refine Integrable.of_bound ((Continuous.div (by fun_prop) (by fun_prop)
          fun u ↦ by positivity).mul (by fun_prop)).aestronglyMeasurable (y ^ 2)
          (ae_of_all _ fun u ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm, ← mul_div_assoc,
          div_le_iff₀ (by positivity)]
        have h1u : 1 + u ^ 2 ≤ u ^ 2 + y ^ 2 := by nlinarith [hB1.trans hyB.le]
        nlinarith [sq_nonneg y]
      have hsum_int : Integrable (fun u : ℝ ↦ ∑ j ∈ Finset.range k,
          ((-1 : ℝ) ^ j * y⁻¹ ^ (2 * j)) * (u ^ (2 * j) * (1 + u ^ 2))) σ :=
        integrable_finsetSum _ fun j hj ↦ ((ih j (Finset.mem_range.mp hj)).1).const_mul _
      have hrew : g n = fun u : ℝ ↦ (-1 : ℝ) ^ k * y ^ (2 * k) *
          ((y ^ 2 / (u ^ 2 + y ^ 2)) * (1 + u ^ 2) - ∑ j ∈ Finset.range k,
            ((-1 : ℝ) ^ j * y⁻¹ ^ (2 * j)) * (u ^ (2 * j) * (1 + u ^ 2))) := by
        ext u
        have halg := alternating_geom_sub_cauchy k (u := u) hy0.ne'
        have hsum_rew : (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * u ^ (2 * j) * y⁻¹ ^ (2 * j)) *
            (1 + u ^ 2) = ∑ j ∈ Finset.range k,
              ((-1 : ℝ) ^ j * y⁻¹ ^ (2 * j)) * (u ^ (2 * j) * (1 + u ^ 2)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        calc g n u = (u ^ (2 * k) * (y ^ 2 / (u ^ 2 + y ^ 2))) * (1 + u ^ 2) := rfl
          _ = (-1 : ℝ) ^ k * y ^ (2 * k) *
                ((y ^ 2 / (u ^ 2 + y ^ 2) -
                  ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * u ^ (2 * j) * y⁻¹ ^ (2 * j)) *
                  (1 + u ^ 2)) := by rw [← halg]; ring
          _ = _ := by rw [sub_mul, hsum_rew]
      refine ⟨hrew ▸ (hbase_int.sub hsum_int).const_mul _, ?_⟩
      rw [hrew, integral_const_mul, integral_sub hbase_int hsum_int, him_eq hyB,
        integral_finsetSum _ fun j hj ↦ ((ih j (Finset.mem_range.mp hj)).1).const_mul _]
      congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [integral_const_mul, (ih j (Finset.mem_range.mp hj)).2]; ring
    have htend_rhs : Tendsto (fun n : ℕ ↦ ∫ u : ℝ, g n u ∂σ) atTop (nhds (a k)) :=
      ((tendsto_shifted_alternating_tsum a (by positivity) hC₀ ha_bd k).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)).congr
        fun n ↦ ((hg_int_eq n).2).symm
    have hg_nonneg : ∀ n u, 0 ≤ g n u := fun n u ↦ by
      dsimp [g]; refine mul_nonneg (mul_nonneg ?_ (by positivity)) (by positivity)
      rw [pow_mul]; exact pow_nonneg (sq_nonneg u) k
    have hg_mono : ∀ u, Monotone (fun n ↦ ENNReal.ofReal (g n u)) := fun u m n hmn ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp [g]
      have hu2k : 0 ≤ u ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg u) k
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hu2k) (by positivity)
      have hm0 : 0 < (m : ℝ) + (B + 1) := by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
      have hn0 : 0 < (n : ℝ) + (B + 1) := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      have hmn' : ((m : ℝ) + (B + 1)) ^ 2 ≤ ((n : ℝ) + (B + 1)) ^ 2 := by
        have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
        nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg u]
    have hg_lim : ∀ u, Tendsto (fun n ↦ ENNReal.ofReal (g n u)) atTop
        (nhds (ENNReal.ofReal (u ^ (2 * k) * (1 + u ^ 2)))) := fun u ↦ by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have hfrac : Tendsto (fun n : ℕ ↦
          (((n : ℝ) + (B + 1)) ^ 2) / (u ^ 2 + ((n : ℝ) + (B + 1)) ^ 2)) atTop (𝓝 1) := by
        have htop : Tendsto (fun n : ℕ ↦ ((n : ℝ) + (B + 1)) ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 : Tendsto (fun n : ℕ ↦ (1 + (u ^ 2) / ((n : ℝ) + (B + 1)) ^ 2)⁻¹) atTop (𝓝 1) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
            (tendsto_const_nhds.div_atTop htop)).inv₀ (by norm_num)
        refine h1.congr' (Eventually.of_forall fun n ↦ ?_)
        have hy0 : ((n : ℝ) + (B + 1)) ^ 2 ≠ 0 := by positivity
        field_simp [hy0]; ring
      simpa [g] using (tendsto_const_nhds.mul hfrac).mul tendsto_const_nhds
    have hmct := lintegral_tendsto_of_tendsto_of_monotone (μ := σ)
      (f := fun n u ↦ ENNReal.ofReal (g n u)) (fun n ↦ by
        refine (Continuous.measurable ?_).ennreal_ofReal.aemeasurable
        dsimp only [g]
        exact ((continuous_pow (2 * k)).mul (Continuous.div (by fun_prop) (by fun_prop)
          fun u ↦ by positivity)).mul (by fun_prop))
      (ae_of_all _ hg_mono) (ae_of_all _ hg_lim)
    have hlint_eq : (fun n : ℕ ↦ ∫⁻ u, ENNReal.ofReal (g n u) ∂σ) =
        fun n : ℕ ↦ ENNReal.ofReal (∫ u : ℝ, g n u ∂σ) := funext fun n ↦
      (ofReal_integral_eq_lintegral_ofReal (hg_int_eq n).1 (ae_of_all _ (hg_nonneg n))).symm
    rw [hlint_eq] at hmct
    have hmct' :=
      tendsto_nhds_unique hmct (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_rhs)
    have ha_nonneg : 0 ≤ a k :=
      ge_of_tendsto htend_rhs (Eventually.of_forall fun n ↦ integral_nonneg (hg_nonneg n))
    have hfn_nonneg : ∀ u : ℝ, 0 ≤ u ^ (2 * k) * (1 + u ^ 2) := fun u ↦
      mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg u) k) (by positivity)
    have hint_f : Integrable (fun u : ℝ ↦ u ^ (2 * k) * (1 + u ^ 2)) σ := by
      refine ⟨(Continuous.aestronglyMeasurable (by fun_prop)), ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have hfn : (fun u : ℝ ↦ ‖u ^ (2 * k) * (1 + u ^ 2)‖ₑ) =
          fun u : ℝ ↦ ENNReal.ofReal (u ^ (2 * k) * (1 + u ^ 2)) :=
        funext fun u ↦ Real.eNorm_eq_ofReal (hfn_nonneg u)
      rw [hfn, hmct']
      exact ENNReal.ofReal_lt_top
    have heq_int : ∫ u : ℝ, u ^ (2 * k) * (1 + u ^ 2) ∂σ = a k := by
      have hof := ofReal_integral_eq_lintegral_ofReal hint_f (ae_of_all _ hfn_nonneg)
      rw [hmct'] at hof
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hfn_nonneg) ha_nonneg).mp hof
    exact ⟨hint_f, heq_int⟩

private lemma integral_pow_odd_one_add_sq_of_re_eq (σ : Measure ℝ)
    {b : ℕ → ℝ} {B C₀ : ℝ} (hB1 : 1 ≤ B) (hC₀ : 0 < C₀)
    (hb_bd : ∀ k : ℕ, |b k| ≤ C₀ ^ 3 * C₀ ^ (2 * k))
    (hσ_pow_int : ∀ m : ℕ, Integrable (fun u : ℝ ↦ u ^ m * (1 + u ^ 2)) σ)
    (hodd_eq_sum : ∀ {y : ℝ}, B < y →
      ∫ u : ℝ, (y ^ 2 / (u ^ 2 + y ^ 2)) * u * (1 + u ^ 2) ∂σ =
        ∑' k : ℕ, (-1 : ℝ) ^ k * b k * y⁻¹ ^ (2 * k)) :
    ∀ k : ℕ, ∫ u : ℝ, u ^ (2 * k + 1) * (1 + u ^ 2) ∂σ = b k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hLHS_lim : Tendsto (fun y : ℝ ↦
        ∫ u : ℝ, u ^ (2 * k + 1) * (y ^ 2 / (u ^ 2 + y ^ 2)) * (1 + u ^ 2) ∂σ)
        atTop (nhds (∫ u : ℝ, u ^ (2 * k + 1) * (1 + u ^ 2) ∂σ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (μ := σ)
        (bound := fun u : ℝ ↦ |u ^ (2 * k + 1) * (1 + u ^ 2)|) ?_ ?_
        (hσ_pow_int (2 * k + 1)).abs (ae_of_all _ fun u ↦ ?_)
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        exact (((continuous_id.pow (2 * k + 1)).mul (Continuous.div (by fun_prop) (by fun_prop)
          fun u ↦ by positivity)).mul (by fun_prop)).aestronglyMeasurable
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        refine ae_of_all _ fun u ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ y ^ 2 / (u ^ 2 + y ^ 2)), abs_mul]
        calc |u ^ (2 * k + 1)| * (y ^ 2 / (u ^ 2 + y ^ 2)) * |1 + u ^ 2|
            ≤ |u ^ (2 * k + 1)| * 1 * |1 + u ^ 2| := by
              gcongr; exact div_le_one_of_le₀ (by linarith [sq_nonneg u]) (by positivity)
          _ = |u ^ (2 * k + 1)| * |1 + u ^ 2| := by ring
      · have hfrac : Tendsto (fun y : ℝ ↦ y ^ 2 / (u ^ 2 + y ^ 2)) atTop (𝓝 1) := by
          have h1 : Tendsto (fun y : ℝ ↦ (1 + u ^ 2 / y ^ 2)⁻¹) atTop (𝓝 1) := by
            simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
              (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))).inv₀
                (by norm_num)
          refine h1.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_)
          have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy.ne'
          field_simp [hy2]; ring
        simpa using (tendsto_const_nhds.mul hfrac).mul tendsto_const_nhds
    have hRHS_lim : Tendsto (fun y : ℝ ↦
        ∫ u : ℝ, u ^ (2 * k + 1) * (y ^ 2 / (u ^ 2 + y ^ 2)) * (1 + u ^ 2) ∂σ)
        atTop (nhds (b k)) := by
      have ht := tendsto_shifted_alternating_tsum b (by positivity) hC₀ hb_bd k
      refine ht.congr' (eventually_gt_atTop B |>.mono fun y hy ↦ ?_)
      have hy0 : 0 < y := zero_lt_one.trans_le (hB1.trans hy.le)
      have hbase_int : Integrable (fun u : ℝ ↦ (y ^ 2 / (u ^ 2 + y ^ 2)) * u * (1 + u ^ 2)) σ := by
        refine (hσ_pow_int 1).mono ((Continuous.div (by fun_prop) (by fun_prop)
          fun u ↦ by positivity).mul (by fun_prop) |>.mul (by fun_prop)).aestronglyMeasurable
          (ae_of_all _ fun u ↦ ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, pow_one, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ y ^ 2 / (u ^ 2 + y ^ 2))]
        have hle1 : y ^ 2 / (u ^ 2 + y ^ 2) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [sq_nonneg u]) (by positivity)
        calc y ^ 2 / (u ^ 2 + y ^ 2) * |u| * |1 + u ^ 2|
            ≤ 1 * |u| * |1 + u ^ 2| := by gcongr
          _ = |u| * |1 + u ^ 2| := by ring
      have hsum_int : Integrable (fun u : ℝ ↦ ∑ j ∈ Finset.range k,
          ((-1 : ℝ) ^ j * y⁻¹ ^ (2 * j)) * (u ^ (2 * j + 1) * (1 + u ^ 2))) σ :=
        integrable_finsetSum _ fun j _ ↦ (hσ_pow_int (2 * j + 1)).const_mul _
      have hrew : (fun u : ℝ ↦ u ^ (2 * k + 1) * (y ^ 2 / (u ^ 2 + y ^ 2)) * (1 + u ^ 2)) =
          fun u : ℝ ↦ (-1 : ℝ) ^ k * y ^ (2 * k) *
            ((y ^ 2 / (u ^ 2 + y ^ 2)) * u * (1 + u ^ 2) - ∑ j ∈ Finset.range k,
              ((-1 : ℝ) ^ j * y⁻¹ ^ (2 * j)) * (u ^ (2 * j + 1) * (1 + u ^ 2))) := by
        ext u
        have halg := alternating_geom_sub_cauchy k (u := u) hy0.ne'
        have hsum_rew : (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * u ^ (2 * j) * y⁻¹ ^ (2 * j)) *
            (u * (1 + u ^ 2)) = ∑ j ∈ Finset.range k,
              ((-1 : ℝ) ^ j * y⁻¹ ^ (2 * j)) * (u ^ (2 * j + 1) * (1 + u ^ 2)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
        calc u ^ (2 * k + 1) * (y ^ 2 / (u ^ 2 + y ^ 2)) * (1 + u ^ 2)
            = (u ^ (2 * k) * (y ^ 2 / (u ^ 2 + y ^ 2))) * (u * (1 + u ^ 2)) := by
                rw [pow_succ]; ring
          _ = (-1 : ℝ) ^ k * y ^ (2 * k) *
                ((y ^ 2 / (u ^ 2 + y ^ 2) -
                  ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * u ^ (2 * j) * y⁻¹ ^ (2 * j)) *
                  (u * (1 + u ^ 2))) := by rw [← halg]; ring
          _ = _ := by rw [sub_mul, hsum_rew]; congr 2; ring
      symm
      change ∫ u : ℝ, u ^ (2 * k + 1) * (y ^ 2 / (u ^ 2 + y ^ 2)) * (1 + u ^ 2) ∂σ = _
      rw [hrew, integral_const_mul, integral_sub hbase_int hsum_int, hodd_eq_sum hy,
        integral_finsetSum _ fun j _ ↦ (hσ_pow_int (2 * j + 1)).const_mul _]
      congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [integral_const_mul, ih j (Finset.mem_range.mp hj)]; ring
    exact tendsto_nhds_unique hLHS_lim hRHS_lim

/-! ### Part 2: Four-way characterization and implications -/

private lemma nevanlinnaKernel_integrable_mul_I (σ : Measure ℝ) [IsFiniteMeasure σ] {y : ℝ}
    (hy : 1 ≤ y) :
    Integrable (fun u : ℝ ↦ (1 + (u : ℂ) * ((y : ℂ) * I)) / ((y : ℂ) * I - (u : ℂ))) σ := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (Continuous.div (by fun_prop)
    (by fun_prop) fun u h0 ↦ by have := congrArg Complex.im h0; simp at this; linarith))
    (2 * y) (ae_of_all _ fun u ↦ norm_nevanlinnaKernel_mul_I_le u hy)

private lemma levyKhintchine_im_eq_tsum (μ : Measure ℝ) (γ : ℝ) (σ : Measure ℝ)
    [IsFiniteMeasure σ] {y : ℝ} (hy1 : 1 ≤ y)
    (heq : (γ : ℂ) + ∫ u : ℝ, (1 + (u : ℂ) * ((y : ℂ) * I)) / ((y : ℂ) * I - (u : ℂ)) ∂σ =
      ∑' n : ℕ, ((measureFreeCumulant μ (n + 1) : ℝ) : ℂ) * ((y : ℂ) * I)⁻¹ ^ n)
    (hsum_z : Summable fun n : ℕ ↦
      ((measureFreeCumulant μ (n + 1) : ℝ) : ℂ) * ((y : ℂ) * I)⁻¹ ^ n) :
    ∫ u : ℝ, (y ^ 2 / (u ^ 2 + y ^ 2)) * (1 + u ^ 2) ∂σ =
      ∑' k : ℕ, (-1 : ℝ) ^ k * measureFreeCumulant μ (2 * k + 2) * y⁻¹ ^ (2 * k) := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy1
  have him := congrArg (fun w : ℂ ↦ -y * w.im) heq
  have hint_im :
      (∫ u : ℝ, (1 + (u : ℂ) * ((y : ℂ) * I)) / ((y : ℂ) * I - (u : ℂ)) ∂σ).im =
        -∫ u : ℝ, y * (1 + u ^ 2) / (u ^ 2 + y ^ 2) ∂σ := by
    change Complex.imCLM
      (∫ u : ℝ, (1 + (u : ℂ) * ((y : ℂ) * I)) / ((y : ℂ) * I - (u : ℂ)) ∂σ) = _
    rw [← Complex.imCLM.integral_comp_comm (nevanlinnaKernel_integrable_mul_I σ hy1),
      ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [Complex.imCLM_apply, nevanlinnaKernel_eval_mul_I u hy0.ne', Complex.sub_im,
      Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  have htsum_im :
      (∑' n : ℕ, ((measureFreeCumulant μ (n + 1) : ℝ) : ℂ) * ((y : ℂ) * I)⁻¹ ^ n).im =
        -∑' k : ℕ, (-1 : ℝ) ^ k * measureFreeCumulant μ (2 * k + 2) * y⁻¹ ^ (2 * k + 1) := by
    change Complex.imCLM (∑' n : ℕ, ((measureFreeCumulant μ (n + 1) : ℝ) : ℂ) *
      ((y : ℂ) * I)⁻¹ ^ n) = _
    rw [Complex.imCLM.map_tsum hsum_z]
    have him_sum : Summable (fun n : ℕ ↦
        (((measureFreeCumulant μ (n + 1) : ℝ) : ℂ) * ((y : ℂ) * I)⁻¹ ^ n).im) :=
      Complex.imCLM.summable hsum_z
    rw [← tsum_even_add_odd (him_sum.comp_injective fun _ _ h ↦ by omega)
      (him_sum.comp_injective fun _ _ h ↦ by omega)]
    simp only [Complex.imCLM_apply]
    have heven0 : (∑' k : ℕ, (((measureFreeCumulant μ (2 * k + 1) : ℝ) : ℂ) *
        ((y : ℂ) * I)⁻¹ ^ (2 * k)).im) = 0 := by
      have hterm : ∀ k : ℕ, (((measureFreeCumulant μ (2 * k + 1) : ℝ) : ℂ) *
          ((y : ℂ) * I)⁻¹ ^ (2 * k)).im = 0 := fun k ↦ by
        rw [inv_mul_I_pow_even, ← Complex.ofReal_mul, Complex.ofReal_im]
      simp_rw [hterm, tsum_zero]
    rw [heven0, zero_add, ← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    rw [inv_mul_I_pow_odd]
    have hterm : ((measureFreeCumulant μ (2 * k + 1 + 1) : ℝ) : ℂ) *
        -((((-1 : ℝ) ^ k * y⁻¹ ^ (2 * k + 1) : ℝ) : ℂ) * I) =
        (((-((-1 : ℝ) ^ k * measureFreeCumulant μ (2 * k + 2) *
          y⁻¹ ^ (2 * k + 1)) : ℝ) : ℂ) * I) := by
      push_cast; ring
    rw [hterm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  simp only [Complex.add_im, Complex.ofReal_im, zero_add] at him
  rw [hint_im, htsum_im] at him
  have him' : y * ∫ u : ℝ, y * (1 + u ^ 2) / (u ^ 2 + y ^ 2) ∂σ =
      y * ∑' k : ℕ, (-1 : ℝ) ^ k * measureFreeCumulant μ (2 * k + 2) * y⁻¹ ^ (2 * k + 1) := by
    linarith
  rw [← integral_const_mul, ← tsum_mul_left] at him'
  have hL : (∫ u : ℝ, y * (y * (1 + u ^ 2) / (u ^ 2 + y ^ 2)) ∂σ) =
      ∫ u : ℝ, (y ^ 2 / (u ^ 2 + y ^ 2)) * (1 + u ^ 2) ∂σ :=
    integral_congr_ae (ae_of_all _ fun u ↦ by ring)
  have hR' : (∑' k : ℕ, y * ((-1 : ℝ) ^ k * measureFreeCumulant μ (2 * k + 2) *
      y⁻¹ ^ (2 * k + 1))) =
      ∑' k : ℕ, (-1 : ℝ) ^ k * measureFreeCumulant μ (2 * k + 2) * y⁻¹ ^ (2 * k) := by
    refine tsum_congr fun k ↦ ?_
    have hyy : y * y⁻¹ = 1 := mul_inv_cancel₀ hy0.ne'
    rw [pow_succ', show y * ((-1 : ℝ) ^ k * measureFreeCumulant μ (2 * k + 2) *
      (y⁻¹ * y⁻¹ ^ (2 * k))) = (y * y⁻¹) *
        ((-1 : ℝ) ^ k * measureFreeCumulant μ (2 * k + 2) * y⁻¹ ^ (2 * k)) by ring, hyy, one_mul]
  rw [← hL, ← hR', him']

private lemma levyKhintchine_re_eq_tsum (μ : Measure ℝ) (γ : ℝ) (σ : Measure ℝ)
    [IsFiniteMeasure σ] (hσ_pow_int : ∀ m : ℕ, Integrable (fun u : ℝ ↦ u ^ m * (1 + u ^ 2)) σ)
    (hσ_id_int : Integrable (fun u : ℝ ↦ u) σ) {y : ℝ} (hy1 : 1 ≤ y)
    (heq : (γ : ℂ) + ∫ u : ℝ, (1 + (u : ℂ) * ((y : ℂ) * I)) / ((y : ℂ) * I - (u : ℂ)) ∂σ =
      ∑' n : ℕ, ((measureFreeCumulant μ (n + 1) : ℝ) : ℂ) * ((y : ℂ) * I)⁻¹ ^ n)
    (hsum_z : Summable fun n : ℕ ↦
      ((measureFreeCumulant μ (n + 1) : ℝ) : ℂ) * ((y : ℂ) * I)⁻¹ ^ n) :
    γ + ∫ u : ℝ, u ∂σ - ∫ u : ℝ, u * (1 + u ^ 2) / (u ^ 2 + y ^ 2) ∂σ =
      measureFreeCumulant μ 1 +
        ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * measureFreeCumulant μ (2 * k + 3) * y⁻¹ ^ (2 * k + 2) := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy1
  have hre := congrArg Complex.re heq
  have hint_re :
      (∫ u : ℝ, (1 + (u : ℂ) * ((y : ℂ) * I)) / ((y : ℂ) * I - (u : ℂ)) ∂σ).re =
        ∫ u : ℝ, u ∂σ - ∫ u : ℝ, u * (1 + u ^ 2) / (u ^ 2 + y ^ 2) ∂σ := by
    change Complex.reCLM
      (∫ u : ℝ, (1 + (u : ℂ) * ((y : ℂ) * I)) / ((y : ℂ) * I - (u : ℂ)) ∂σ) = _
    rw [← Complex.reCLM.integral_comp_comm (nevanlinnaKernel_integrable_mul_I σ hy1)]
    have hfrac_int : Integrable (fun u : ℝ ↦ u * (1 + u ^ 2) / (u ^ 2 + y ^ 2)) σ := by
      refine (hσ_pow_int 1).mono ((Continuous.div (by fun_prop) (by fun_prop)
        fun u ↦ by positivity).aestronglyMeasurable) (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, pow_one, abs_div, abs_mul,
        abs_of_pos (by positivity : 0 < 1 + u ^ 2),
        abs_of_pos (by positivity : 0 < u ^ 2 + y ^ 2)]
      exact div_le_self (mul_nonneg (abs_nonneg u) (by positivity)) (by nlinarith)
    rw [← integral_sub hσ_id_int hfrac_int]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [Complex.reCLM_apply, nevanlinnaKernel_eval_mul_I u hy0.ne', Complex.sub_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      mul_one, sub_zero]
    have hden : u ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  have htsum_re :
      (∑' n : ℕ, ((measureFreeCumulant μ (n + 1) : ℝ) : ℂ) * ((y : ℂ) * I)⁻¹ ^ n).re =
        measureFreeCumulant μ 1 +
          ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * measureFreeCumulant μ (2 * k + 3) *
            y⁻¹ ^ (2 * k + 2) := by
    change Complex.reCLM (∑' n : ℕ, ((measureFreeCumulant μ (n + 1) : ℝ) : ℂ) *
      ((y : ℂ) * I)⁻¹ ^ n) = _
    rw [Complex.reCLM.map_tsum hsum_z]
    have hre_sum : Summable (fun n : ℕ ↦
        (((measureFreeCumulant μ (n + 1) : ℝ) : ℂ) * ((y : ℂ) * I)⁻¹ ^ n).re) :=
      Complex.reCLM.summable hsum_z
    rw [← tsum_even_add_odd (hre_sum.comp_injective fun _ _ h ↦ by omega)
      (hre_sum.comp_injective fun _ _ h ↦ by omega)]
    simp only [Complex.reCLM_apply]
    have hodd0 : (∑' k : ℕ, (((measureFreeCumulant μ (2 * k + 1 + 1) : ℝ) : ℂ) *
        ((y : ℂ) * I)⁻¹ ^ (2 * k + 1)).re) = 0 := by
      have hterm : ∀ k : ℕ, (((measureFreeCumulant μ (2 * k + 1 + 1) : ℝ) : ℂ) *
          ((y : ℂ) * I)⁻¹ ^ (2 * k + 1)).re = 0 := fun k ↦ by
        rw [inv_mul_I_pow_odd, mul_neg, ← mul_assoc, ← Complex.ofReal_mul, Complex.neg_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      simp_rw [hterm, tsum_zero]
    have heven_sum : Summable (fun k : ℕ ↦
        (((measureFreeCumulant μ (2 * k + 1) : ℝ) : ℂ) * ((y : ℂ) * I)⁻¹ ^ (2 * k)).re) :=
      hre_sum.comp_injective fun _ _ h ↦ by omega
    rw [hodd0, add_zero, heven_sum.tsum_eq_zero_add]
    have h0 : (((measureFreeCumulant μ (2 * 0 + 1) : ℝ) : ℂ) *
        ((y : ℂ) * I)⁻¹ ^ (2 * 0)).re = measureFreeCumulant μ 1 := by simp
    rw [h0]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [inv_mul_I_pow_even, ← Complex.ofReal_mul, Complex.ofReal_re,
      show 2 * (k + 1) + 1 = 2 * k + 3 by omega, show 2 * (k + 1) = 2 * k + 2 by omega]
    ring
  simp only [Complex.add_re, Complex.ofReal_re] at hre
  rw [hint_re, htsum_re] at hre
  linarith

private lemma drift_add_integral_eq_kappa_one (μ : Measure ℝ) (γ : ℝ) (σ : Measure ℝ)
    [IsFiniteMeasure σ] {B C₀ : ℝ} (hC₀ : 0 < C₀) (hσ_ae : ∀ᵐ u : ℝ ∂σ, |u| ≤ C₀)
    (hκ_odd_bd : ∀ k : ℕ, |measureFreeCumulant μ (2 * k + 3)| ≤ C₀ ^ 3 * C₀ ^ (2 * k))
    (hre_eq : ∀ {y : ℝ}, B < y →
      γ + ∫ u : ℝ, u ∂σ - ∫ u : ℝ, u * (1 + u ^ 2) / (u ^ 2 + y ^ 2) ∂σ =
        measureFreeCumulant μ 1 +
          ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * measureFreeCumulant μ (2 * k + 3) * y⁻¹ ^ (2 * k + 2)) :
    γ + ∫ u : ℝ, u ∂σ = measureFreeCumulant μ 1 := by
  have hL : Tendsto (fun y : ℝ ↦ γ + ∫ u : ℝ, u ∂σ - ∫ u : ℝ, u * (1 + u ^ 2) / (u ^ 2 + y ^ 2) ∂σ)
      atTop (𝓝 (γ + ∫ u : ℝ, u ∂σ)) := by
    have hint0 :
        Tendsto (fun y : ℝ ↦ ∫ u : ℝ, u * (1 + u ^ 2) / (u ^ 2 + y ^ 2) ∂σ) atTop (𝓝 0) := by
      have hbound : Tendsto (fun y : ℝ ↦ (σ.real Set.univ) * (C₀ * (1 + C₀ ^ 2)) / y ^ 2)
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      refine squeeze_zero_norm' ?_ hbound
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      rw [Real.norm_eq_abs, ← Real.norm_eq_abs]
      have hbd_ae :
          ∀ᵐ u : ℝ ∂σ, |u * (1 + u ^ 2) / (u ^ 2 + y ^ 2)| ≤ C₀ * (1 + C₀ ^ 2) / y ^ 2 := by
        filter_upwards [hσ_ae] with u hu
        rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 1 + u ^ 2),
          abs_of_pos (by positivity : 0 < u ^ 2 + y ^ 2)]
        have hsq : u ^ 2 ≤ C₀ ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
        refine div_le_div₀ (by positivity) ?_ (by positivity) (by linarith [sq_nonneg u])
        exact mul_le_mul hu (by linarith) (by positivity) hC₀.le
      have hmono : ‖∫ u : ℝ, u * (1 + u ^ 2) / (u ^ 2 + y ^ 2) ∂σ‖ ≤
          ∫ _ : ℝ, (C₀ * (1 + C₀ ^ 2)) / y ^ 2 ∂σ := by
        refine (norm_integral_le_integral_norm _).trans
          (integral_mono_ae ?_ (integrable_const _) ?_)
        · refine (integrable_const ((C₀ * (1 + C₀ ^ 2)) / y ^ 2)).mono
            ((Continuous.div (by fun_prop) (by fun_prop)
              fun u ↦ by positivity).norm.aestronglyMeasurable) ?_
          filter_upwards [hbd_ae] with u hu
          rw [norm_norm, Real.norm_eq_abs, Real.norm_eq_abs]
          exact hu.trans (le_abs_self _)
        · filter_upwards [hbd_ae] with u hu
          rw [Real.norm_eq_abs]; exact hu
      simpa [mul_div_assoc] using hmono
    simpa using tendsto_const_nhds.sub hint0
  have hR_lim : Tendsto (fun y : ℝ ↦ measureFreeCumulant μ 1 +
      ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * measureFreeCumulant μ (2 * k + 3) * y⁻¹ ^ (2 * k + 2))
      atTop (𝓝 (measureFreeCumulant μ 1)) := by
    have ht := tendsto_shifted_alternating_tsum (fun k ↦ measureFreeCumulant μ (2 * k + 3))
      (by positivity) hC₀ hκ_odd_bd 0
    have hdiv : Tendsto (fun y : ℝ ↦
        (-1 : ℝ) * y⁻¹ ^ 2 * ∑' k : ℕ, (-1 : ℝ) ^ k * measureFreeCumulant μ (2 * k + 3) *
          y⁻¹ ^ (2 * k)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (-1 : ℝ))).mul
        (tendsto_inv_atTop_zero.pow 2)).mul ht
    have heq' : (fun y : ℝ ↦ (-1 : ℝ) * y⁻¹ ^ 2 *
        ∑' k : ℕ, (-1 : ℝ) ^ k * measureFreeCumulant μ (2 * k + 3) * y⁻¹ ^ (2 * k)) =
        fun y : ℝ ↦ ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * measureFreeCumulant μ (2 * k + 3) *
          y⁻¹ ^ (2 * k + 2) := by
      ext y; rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_; rw [pow_succ', pow_add]; ring
    rw [heq'] at hdiv
    simpa using tendsto_const_nhds.add hdiv
  exact tendsto_nhds_unique (hL.congr' (eventually_gt_atTop B |>.mono fun y hy ↦ hre_eq hy)) hR_lim

private lemma levyKhintchine_odd_eq_tsum (μ : Measure ℝ) (γ : ℝ) (σ : Measure ℝ)
    {B : ℝ} (hB1 : 1 ≤ B)
    (hre_eq : ∀ {y : ℝ}, B < y →
      γ + ∫ u : ℝ, u ∂σ - ∫ u : ℝ, u * (1 + u ^ 2) / (u ^ 2 + y ^ 2) ∂σ =
        measureFreeCumulant μ 1 +
          ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * measureFreeCumulant μ (2 * k + 3) * y⁻¹ ^ (2 * k + 2))
    (hdrift_eq : γ + ∫ u : ℝ, u ∂σ = measureFreeCumulant μ 1)
    {y : ℝ} (hy : B < y) :
    ∫ u : ℝ, (y ^ 2 / (u ^ 2 + y ^ 2)) * u * (1 + u ^ 2) ∂σ =
      ∑' k : ℕ, (-1 : ℝ) ^ k * measureFreeCumulant μ (2 * k + 3) * y⁻¹ ^ (2 * k) := by
  have hy0 : 0 < y := zero_lt_one.trans_le (hB1.trans hy.le)
  have hre := hre_eq hy
  rw [hdrift_eq, add_comm (measureFreeCumulant μ 1)] at hre
  have hneg : -∫ u : ℝ, u * (1 + u ^ 2) / (u ^ 2 + y ^ 2) ∂σ =
      ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * measureFreeCumulant μ (2 * k + 3) * y⁻¹ ^ (2 * k + 2) := by
    linarith
  have hmul := congrArg (fun t : ℝ ↦ -y ^ 2 * t) hneg
  have hmul_lhs : -y ^ 2 * -∫ u : ℝ, u * (1 + u ^ 2) / (u ^ 2 + y ^ 2) ∂σ =
      ∫ u : ℝ, (y ^ 2 / (u ^ 2 + y ^ 2)) * u * (1 + u ^ 2) ∂σ := by
    rw [neg_mul_neg, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by ring)
  have hmul_rhs : -y ^ 2 * ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * measureFreeCumulant μ (2 * k + 3) *
      y⁻¹ ^ (2 * k + 2) =
      ∑' k : ℕ, (-1 : ℝ) ^ k * measureFreeCumulant μ (2 * k + 3) * y⁻¹ ^ (2 * k) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hk : (-1 : ℝ) ^ (k + 1) = -(-1 : ℝ) ^ k := by rw [pow_succ]; ring
    have hyinv : y⁻¹ ^ (2 * k + 2) = y⁻¹ ^ (2 * k) * y⁻¹ ^ 2 := pow_add _ _ _
    have hyy : y ^ 2 * y⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hy0.ne', one_pow]
    rw [hk, hyinv, show -y ^ 2 * (-(-1 : ℝ) ^ k * measureFreeCumulant μ (2 * k + 3) *
      (y⁻¹ ^ (2 * k) * y⁻¹ ^ 2)) = (y ^ 2 * y⁻¹ ^ 2) *
        ((-1 : ℝ) ^ k * measureFreeCumulant μ (2 * k + 3) * y⁻¹ ^ (2 * k)) by ring, hyy, one_mul]
  rw [← hmul_lhs, ← hmul_rhs, hmul]

/-- **Existence of compactly supported representing measure for shifted free cumulants.**
If `μ` is a compactly supported `⊞`-infinitely divisible probability measure on `ℝ`, then there
exists a finite compactly supported Borel measure `τ` on `ℝ` whose moments are
`measureFreeCumulant μ (m + 2)` for all `m : ℕ`. -/
theorem exists_compact_measure_measureFreeCumulant_eq_of_isFreeInfDiv {μ : Measure ℝ}
    (hμ : IsFreeInfDiv μ) {R : ℝ} (hR : 0 ≤ R) (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) :
    ∃ τ : Measure ℝ, IsFiniteMeasure τ ∧ (∃ M ≥ 0, τ (Set.Icc (-M) M)ᶜ = 0) ∧
      ∀ m : ℕ, measureFreeCumulant μ (m + 2) = ∫ t : ℝ, t ^ m ∂τ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let γ : ℝ := freeDrift μ
  let σ : Measure ℝ := freeLevyMeasure μ
  obtain ⟨β₁, _, hLK⟩ := voiculescuTransform_eq_freeLevyKhintchine hμ one_pos
  obtain ⟨β₂, _, hLaurent⟩ := voiculescuTransform_eq_tsum_measureFreeCumulant μ hR hsupp one_pos
  let C₀ : ℝ := 16 * (R + 1)
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  let B : ℝ := max (max β₁ β₂) (max C₀ 1)
  have hB1 : 1 ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  have hBC₀ : C₀ ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hcone_eq : ∀ {y : ℝ}, B < y →
      (γ : ℂ) + ∫ u : ℝ, (1 + (u : ℂ) * ((y : ℂ) * I)) / ((y : ℂ) * I - (u : ℂ)) ∂σ =
        ∑' n : ℕ, ((measureFreeCumulant μ (n + 1) : ℝ) : ℂ) * ((y : ℂ) * I)⁻¹ ^ n ∧
      Summable (fun n : ℕ ↦ ((measureFreeCumulant μ (n + 1) : ℝ) : ℂ) * ((y : ℂ) * I)⁻¹ ^ n) := by
    intro y hy
    have hy0 : 0 < y := zero_lt_one.trans_le (hB1.trans hy.le)
    have hc1 := mul_I_mem_uhpTruncCone one_pos hy0
      ((le_trans (le_max_left _ _) (le_max_left _ _)).trans_lt hy)
    have hc2 := mul_I_mem_uhpTruncCone one_pos hy0
      ((le_trans (le_max_right _ _) (le_max_left _ _)).trans_lt hy)
    have hnorm : C₀ < ‖(y : ℂ) * I‖ := by
      simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0, Complex.norm_I]
        using hBC₀.trans_lt hy
    exact ⟨(hLK _ hc1).symm.trans (hLaurent _ hc2),
      summable_measureFreeCumulant_mul_inv_pow' μ hR hsupp hnorm⟩
  have h16RC₀ : 16 * R ≤ C₀ := by dsimp [C₀]; linarith
  have hκ_even_bd :
      ∀ k : ℕ, |measureFreeCumulant μ (2 * k + 2)| ≤ C₀ ^ 2 * C₀ ^ (2 * k) := fun k ↦
    (abs_measureFreeCumulant_le_mul_pow μ hR hsupp (2 * k + 2)).trans
      ((pow_le_pow_left₀ (by positivity) h16RC₀ _).trans_eq (by rw [pow_add]; ring))
  have heven_int := integrable_pow_two_mul_one_add_sq_of_im_eq σ hB1 hC₀ hκ_even_bd
    (fun hy ↦ levyKhintchine_im_eq_tsum μ γ σ (hB1.trans hy.le) (hcone_eq hy).1 (hcone_eq hy).2)
  let τ : Measure ℝ := σ.withDensity (fun u : ℝ ↦ ENNReal.ofReal (1 + u ^ 2))
  have hτ_meas : Measurable (fun u : ℝ ↦ ENNReal.ofReal (1 + u ^ 2)) := by fun_prop
  have hτ_fin : IsFiniteMeasure τ := by
    refine ⟨?_⟩
    dsimp only [τ]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have h0 := hasFiniteIntegral_iff_eNorm.mp (heven_int 0).1.2
    refine lt_of_eq_of_lt (lintegral_congr fun u ↦ ?_) h0
    rw [mul_zero, pow_zero, one_mul, Real.eNorm_eq_ofReal (by positivity)]
  have hτ_even : ∀ k : ℕ, Integrable (fun u : ℝ ↦ u ^ (2 * k)) τ ∧
      ∫ u : ℝ, u ^ (2 * k) ∂τ = measureFreeCumulant μ (2 * k + 2) := fun k ↦ by
    have hint_τ : Integrable (fun u : ℝ ↦ u ^ (2 * k)) τ := by
      refine ⟨(Continuous.aestronglyMeasurable (by fun_prop)), ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have hfn : (fun u : ℝ ↦ ‖u ^ (2 * k)‖ₑ) = fun u : ℝ ↦ ENNReal.ofReal (u ^ (2 * k)) :=
        funext fun u ↦ Real.eNorm_eq_ofReal (by rw [pow_mul]; exact pow_nonneg (sq_nonneg u) k)
      dsimp only [τ]
      rw [hfn, lintegral_withDensity_eq_lintegral_mul₀ hτ_meas.aemeasurable
        ((continuous_pow (2 * k)).measurable.ennreal_ofReal.aemeasurable)]
      have hfn2 : ∀ u : ℝ, ENNReal.ofReal (1 + u ^ 2) * ENNReal.ofReal (u ^ (2 * k)) =
          ‖u ^ (2 * k) * (1 + u ^ 2)‖ₑ := fun u ↦ by
        rw [← ENNReal.ofReal_mul (by positivity), mul_comm (1 + u ^ 2),
          ← Real.eNorm_eq_ofReal (mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg u) k)
            (by positivity))]
      rw [lintegral_congr fun u ↦ (Pi.mul_apply _ _ u).trans (hfn2 u)]
      exact (hasFiniteIntegral_iff_eNorm.mp (heven_int k).1.2)
    have heq_τ : ∫ u : ℝ, u ^ (2 * k) ∂τ = measureFreeCumulant μ (2 * k + 2) := by
      rw [integral_withDensity_eq_integral_toReal_smul hτ_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine (integral_congr_ae (ae_of_all _ fun u ↦ ?_)).trans (heven_int k).2
      rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]
    exact ⟨hint_τ, heq_τ⟩
  have hτ_supp : τ (Set.Icc (-C₀) C₀)ᶜ = 0 := by
    refine compl_Icc_eq_zero_of_integral_even_pow_le hC₀ fun k ↦ ⟨(hτ_even k).1, ?_⟩
    rw [(hτ_even k).2]
    exact (le_abs_self _).trans ((abs_measureFreeCumulant_le_mul_pow μ hR hsupp (2 * k + 2)).trans
      (pow_le_pow_left₀ (by positivity) (by dsimp [C₀]; linarith) _))
  have hσ_supp : σ (Set.Icc (-C₀) C₀)ᶜ = 0 := by
    have hle : σ (Set.Icc (-C₀) C₀)ᶜ ≤ τ (Set.Icc (-C₀) C₀)ᶜ := by
      dsimp only [τ]
      rw [withDensity_apply _ measurableSet_Icc.compl, ← setLIntegral_one]
      refine setLIntegral_mono (by fun_prop) fun u _ ↦ ?_
      simpa using ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg u] : (1 : ℝ) ≤ 1 + u ^ 2)
    exact le_antisymm (hle.trans hτ_supp.le) bot_le
  have hσ_ae : ∀ᵐ u : ℝ ∂σ, |u| ≤ C₀ := ae_abs_le_of_compl_Icc hσ_supp
  have hσ_pow_int : ∀ m : ℕ, Integrable (fun u : ℝ ↦ u ^ m * (1 + u ^ 2)) σ := fun m ↦ by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
      (C₀ ^ m * (1 + C₀ ^ 2)) ?_
    filter_upwards [hσ_ae] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by positivity : 0 < 1 + u ^ 2)]
    have hsq : u ^ 2 ≤ C₀ ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg u) hu m) (by linarith) (by positivity)
      (by positivity)
  have hσ_id_int : Integrable (fun u : ℝ ↦ u) σ :=
    (integrable_pow_of_compl_Icc hσ_supp 1).congr (ae_of_all _ fun u ↦ by simp)
  have hre_eq : ∀ {y : ℝ}, B < y →
      γ + ∫ u : ℝ, u ∂σ - ∫ u : ℝ, u * (1 + u ^ 2) / (u ^ 2 + y ^ 2) ∂σ =
        measureFreeCumulant μ 1 +
          ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * measureFreeCumulant μ (2 * k + 3) *
            y⁻¹ ^ (2 * k + 2) := fun hy ↦
    levyKhintchine_re_eq_tsum μ γ σ hσ_pow_int hσ_id_int (hB1.trans hy.le) (hcone_eq hy).1
      (hcone_eq hy).2
  have hκ_odd_bd :
      ∀ k : ℕ, |measureFreeCumulant μ (2 * k + 3)| ≤ C₀ ^ 3 * C₀ ^ (2 * k) := fun k ↦
    (abs_measureFreeCumulant_le_mul_pow μ hR hsupp (2 * k + 3)).trans
      ((pow_le_pow_left₀ (by positivity) h16RC₀ _).trans_eq (by rw [pow_add]; ring))
  have hdrift_eq := drift_add_integral_eq_kappa_one μ γ σ hC₀ hσ_ae hκ_odd_bd hre_eq
  have hodd_int := integral_pow_odd_one_add_sq_of_re_eq σ hB1 hC₀ hκ_odd_bd hσ_pow_int
    (fun hy ↦ levyKhintchine_odd_eq_tsum μ γ σ hB1 hre_eq hdrift_eq hy)
  refine ⟨τ, hτ_fin, ⟨C₀, hC₀.le, hτ_supp⟩, fun m ↦ ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul hτ_meas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq_mul : (∫ u : ℝ, (ENNReal.ofReal (1 + u ^ 2)).toReal • u ^ m ∂σ) =
      ∫ u : ℝ, u ^ m * (1 + u ^ 2) ∂σ := by
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]
  rw [heq_mul]
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · exact (heven_int k).2.symm
  · exact (hodd_int k).symm

/-- **Compound free Poisson moment approximation for compactly supported infinitely divisible
laws.** Given a compactly supported `⊞`-infinitely divisible probability measure `μ` on `ℝ`, there
exists a sequence `(ρ_k)` of finite compactly supported measures on `ℝ` whose `n`-th moments
(`n ≥ 2`) converge to `measureFreeCumulant μ n`. -/
theorem exists_compoundFreePoisson_approx_of_isFreeInfDiv {μ : Measure ℝ} (hμ : IsFreeInfDiv μ)
    {R : ℝ} (hR : 0 ≤ R) (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) :
    ∃ ρ : ℕ → Measure ℝ, (∀ k : ℕ, IsFiniteMeasure (ρ k)) ∧
      (∀ k : ℕ, ∃ M ≥ 0, ρ k (Set.Icc (-M) M)ᶜ = 0) ∧
      ∀ n : ℕ, 2 ≤ n →
        Tendsto (fun k ↦ ∫ t : ℝ, t ^ n ∂(ρ k)) atTop (nhds (measureFreeCumulant μ n)) := by
  obtain ⟨τ, hτ_fin, ⟨M, hM, hτ_supp⟩, hτ_mom⟩ :=
    exists_compact_measure_measureFreeCumulant_eq_of_isFreeInfDiv hμ hR hsupp
  let M' : ℝ := max M 1
  have hM'0 : 0 ≤ M' := le_trans zero_le_one (le_max_right _ _)
  let δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  let A : ℕ → Set ℝ := fun k ↦ {t : ℝ | δ k ≤ |t|}
  let τk : ℕ → Measure ℝ := fun k ↦ τ.restrict (A k) + (τ (A k)ᶜ) • Measure.dirac (δ k)
  let ρ : ℕ → Measure ℝ := fun k ↦ (τk k).withDensity (fun t : ℝ ↦ ENNReal.ofReal (t ^ 2)⁻¹)
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
  have hδ_le_one : ∀ k : ℕ, δ k ≤ 1 := fun k ↦ by
    dsimp [δ]; exact inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦
    measurableSet_le measurable_const continuous_abs.measurable
  have hdir_fin : ∀ k : ℕ, IsFiniteMeasure ((τ (A k)ᶜ) • Measure.dirac (δ k)) := fun k ↦
    ⟨by rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
  have hτk_fin : ∀ k : ℕ, IsFiniteMeasure (τk k) := fun k ↦ by
    have := hdir_fin k; dsimp only [τk]; infer_instance
  have hτk_compl_A : ∀ k : ℕ, (τk k) (A k)ᶜ = 0 := fun k ↦ by
    dsimp only [τk]
    rw [add_apply, Measure.restrict_apply (hA_meas k).compl, Set.compl_inter_self, measure_empty,
      zero_add, smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hA_meas k).compl,
      Set.indicator_of_notMem, mul_zero]
    simp [A, abs_of_pos (hδ_pos k)]
  have hτk_supp : ∀ k : ℕ, (τk k) (Set.Icc (-M') M')ᶜ = 0 := fun k ↦ by
    dsimp only [τk]
    have h1 : (τ.restrict (A k)) (Set.Icc (-M') M')ᶜ = 0 := le_antisymm
      ((Measure.restrict_le_self _).trans ((measure_mono (Set.compl_subset_compl.mpr
        (Set.Icc_subset_Icc (neg_le_neg (le_max_left M 1)) (le_max_left M 1)))).trans hτ_supp.le))
      bot_le
    have h2 : ((τ (A k)ᶜ) • Measure.dirac (δ k)) (Set.Icc (-M') M')ᶜ = 0 := by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Icc.compl,
        Set.indicator_of_notMem, mul_zero]
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and, not_le]
      intro hlt; exfalso
      have hgt := hlt (by linarith [hδ_pos k, hM'0])
      linarith [(hδ_le_one k).trans (le_max_right M 1)]
    rw [add_apply, h1, h2, add_zero]
  have hρ_fin : ∀ k : ℕ, IsFiniteMeasure (ρ k) := fun k ↦ by
    have := hτk_fin k
    refine ⟨?_⟩
    dsimp only [ρ]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hae : ∀ᵐ t ∂(τk k), ENNReal.ofReal (t ^ 2)⁻¹ ≤ ENNReal.ofReal ((δ k) ^ 2)⁻¹ := by
      filter_upwards [ae_iff.mpr (hτk_compl_A k)] with t ht
      have hta : δ k ≤ |t| := by simpa [A] using ht
      have ht_ne : t ≠ 0 := abs_pos.mp (by linarith [hδ_pos k])
      refine ENNReal.ofReal_le_ofReal ?_
      rw [inv_le_inv₀ (sq_pos_iff.mpr ht_ne) (sq_pos_of_pos (hδ_pos k)), ← sq_abs t]
      exact pow_le_pow_left₀ (hδ_pos k).le hta 2
    calc ∫⁻ t, ENNReal.ofReal (t ^ 2)⁻¹ ∂(τk k)
        ≤ ∫⁻ _, ENNReal.ofReal ((δ k) ^ 2)⁻¹ ∂(τk k) := lintegral_mono_ae hae
      _ = ENNReal.ofReal ((δ k) ^ 2)⁻¹ * (τk k) Set.univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (τk k) Set.univ)
  have hρ_supp : ∀ k : ℕ, (ρ k) (Set.Icc (-M') M')ᶜ = 0 := fun k ↦ by
    dsimp only [ρ]
    rw [withDensity_apply _ measurableSet_Icc.compl]
    exact setLIntegral_measure_zero _ _ (hτk_supp k)
  have hρ_mom : ∀ k m : ℕ, ∫ t : ℝ, t ^ (m + 2) ∂(ρ k) = ∫ t : ℝ, t ^ m ∂(τk k) := fun k m ↦ by
    have := hτk_fin k
    have hmeas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ 2)⁻¹) := by fun_prop
    dsimp only [ρ]
    rw [integral_withDensity_eq_integral_toReal_smul hmeas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (hτk_compl_A k)] with t ht
    have hta : δ k ≤ |t| := by simpa [A] using ht
    have ht0 : t ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hta; linarith [hδ_pos k]
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, pow_add]
    field_simp [pow_ne_zero 2 ht0]
  have hτ_pow_int : ∀ m : ℕ, Integrable (fun t : ℝ ↦ t ^ m) τ := integrable_pow_of_compl_Icc hτ_supp
  have hτk_pow_eq : ∀ k m : ℕ,
      ∫ t : ℝ, t ^ m ∂(τk k) = (∫ t in A k, t ^ m ∂τ) + τ.real (A k)ᶜ * (δ k) ^ m := fun k m ↦ by
    dsimp only [τk]
    have := hdir_fin k
    have hint1 : Integrable (fun t : ℝ ↦ t ^ m) (τ.restrict (A k)) := (hτ_pow_int m).restrict
    have hint2 : Integrable (fun t : ℝ ↦ t ^ m) ((τ (A k)ᶜ) • Measure.dirac (δ k)) :=
      (integrable_dirac (by simp)).smul_measure (measure_lt_top τ (A k)ᶜ).ne
    rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_dirac, smul_eq_mul,
      Measure.real]
  refine ⟨ρ, hρ_fin, fun k ↦ ⟨M', hM'0, hρ_supp k⟩, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp_rw [hρ_mom _ m, hτk_pow_eq _ m]
  rcases m with _ | m
  · have hconst : ∀ k : ℕ,
        (∫ t in A k, t ^ 0 ∂τ) + τ.real (A k)ᶜ * (δ k) ^ 0 = measureFreeCumulant μ 2 := fun k ↦ by
      have huniv : τ.real (A k) + τ.real (A k)ᶜ = τ.real Set.univ := by
        rw [← measureReal_union disjoint_compl_right (hA_meas k).compl, Set.union_compl_self]
      have h0 : τ.real Set.univ = measureFreeCumulant μ 2 := by simpa using (hτ_mom 0).symm
      simp only [pow_zero, setIntegral_const, smul_eq_mul, mul_one, huniv, h0]
    simp_rw [hconst]; exact tendsto_const_nhds
  · have hdiff_le : ∀ k : ℕ,
        |(∫ t in A k, t ^ (m + 1) ∂τ) + τ.real (A k)ᶜ * (δ k) ^ (m + 1) -
          measureFreeCumulant μ (m + 1 + 2)| ≤
          (2 * τ.real Set.univ) * (δ k) ^ (m + 1) := fun k ↦ by
      rw [hτ_mom (m + 1), ← integral_add_compl (hA_meas k) (hτ_pow_int (m + 1))]
      have h1 : |(∫ t in A k, t ^ (m + 1) ∂τ) + τ.real (A k)ᶜ * (δ k) ^ (m + 1) -
          ((∫ t in A k, t ^ (m + 1) ∂τ) + ∫ t in (A k)ᶜ, t ^ (m + 1) ∂τ)| =
          |τ.real (A k)ᶜ * (δ k) ^ (m + 1) - ∫ t in (A k)ᶜ, t ^ (m + 1) ∂τ| := by congr 1; ring
      rw [h1]
      have hmeas_le : τ.real (A k)ᶜ ≤ τ.real Set.univ := measureReal_mono (Set.subset_univ _)
      have hterm1 : |τ.real (A k)ᶜ * (δ k) ^ (m + 1)| ≤ τ.real Set.univ * (δ k) ^ (m + 1) := by
        rw [abs_of_nonneg (mul_nonneg measureReal_nonneg (pow_nonneg (hδ_pos k).le _))]
        exact mul_le_mul_of_nonneg_right hmeas_le (pow_nonneg (hδ_pos k).le _)
      have hterm2 : |∫ t in (A k)ᶜ, t ^ (m + 1) ∂τ| ≤ τ.real Set.univ * (δ k) ^ (m + 1) := by
        rw [← Real.norm_eq_abs]
        calc ‖∫ t in (A k)ᶜ, t ^ (m + 1) ∂τ‖
            ≤ ∫ t in (A k)ᶜ, ‖t ^ (m + 1)‖ ∂τ := norm_integral_le_integral_norm _
          _ ≤ ∫ _ in (A k)ᶜ, (δ k) ^ (m + 1) ∂τ := by
              refine setIntegral_mono_on (hτ_pow_int (m + 1)).norm.integrableOn
                (integrable_const _).integrableOn (hA_meas k).compl fun t ht ↦ ?_
              have ht_lt : |t| < δ k := by
                simpa [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] using ht
              rw [Real.norm_eq_abs, abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg t) ht_lt.le (m + 1)
          _ = τ.real (A k)ᶜ * (δ k) ^ (m + 1) := by simp [smul_eq_mul]
          _ ≤ τ.real Set.univ * (δ k) ^ (m + 1) :=
              mul_le_mul_of_nonneg_right hmeas_le (pow_nonneg (hδ_pos k).le _)
      exact (abs_sub _ _).trans (by linarith)
    have hδ_zero : Tendsto (fun k : ℕ ↦ (2 * τ.real Set.univ) * (δ k) ^ (m + 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ (δ k) ^ (m + 1)) atTop (𝓝 ((0 : ℝ) ^ (m + 1))) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).pow (m + 1)
      rw [zero_pow (Nat.succ_ne_zero m)] at h0
      simpa using tendsto_const_nhds.mul h0
    have hsub0 : Tendsto (fun k : ℕ ↦
        (∫ t in A k, t ^ (m + 1) ∂τ) + τ.real (A k)ᶜ * (δ k) ^ (m + 1) -
          measureFreeCumulant μ (m + 1 + 2)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k ↦ by rw [Real.norm_eq_abs]; exact hdiff_le k) hδ_zero
    simpa using hsub0.add (tendsto_const_nhds (x := measureFreeCumulant μ (m + 1 + 2)))

/-- **Sufficiency of compactly supported moment representation for free infinite divisibility.**
If `μ` is a compactly supported probability measure on `ℝ` and `m ↦ measureFreeCumulant μ (m + 2)`
is represented by a finite compactly supported Borel measure `τ`, then `IsFreeInfDiv μ`. -/
theorem isFreeInfDiv_of_measureFreeCumulant_eq_integral_pow {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R) (hsupp : μ (Set.Icc (-R) R)ᶜ = 0)
    {τ : Measure ℝ} [IsFiniteMeasure τ] {M : ℝ} (hM : 0 ≤ M) (hτ : τ (Set.Icc (-M) M)ᶜ = 0)
    (hκ : ∀ m : ℕ, measureFreeCumulant μ (m + 2) = ∫ t : ℝ, t ^ m ∂τ) : IsFreeInfDiv μ := by
  let σ : Measure ℝ := τ.withDensity (fun t : ℝ ↦ ENNReal.ofReal (1 + t ^ 2)⁻¹)
  have hσ_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (1 + t ^ 2)⁻¹) := by fun_prop
  have hσ_le_τ : σ ≤ τ := Measure.le_iff.mpr fun s hs ↦ by
    dsimp only [σ]
    rw [withDensity_apply _ hs]
    calc ∫⁻ t in s, ENNReal.ofReal (1 + t ^ 2)⁻¹ ∂τ
        ≤ ∫⁻ _ in s, (1 : ℝ≥0∞) ∂τ :=
          setLIntegral_mono (by fun_prop) fun t _ ↦ by
            simpa using ENNReal.ofReal_le_ofReal
              (inv_le_one_of_one_le₀ (by linarith [sq_nonneg t]))
      _ = τ s := setLIntegral_one s
  have hσ_fin : IsFiniteMeasure σ := isFiniteMeasure_of_le τ hσ_le_τ
  have hσ_supp : σ (Set.Icc (-M) M)ᶜ = 0 := le_antisymm ((hσ_le_τ _).trans hτ.le) bot_le
  have hσ_ae : ∀ᵐ t : ℝ ∂σ, |t| ≤ M := ae_abs_le_of_compl_Icc hσ_supp
  have hσ_pow_eq :
      ∀ m : ℕ, ∫ t : ℝ, (1 + t ^ 2) * t ^ m ∂σ = measureFreeCumulant μ (m + 2) := fun m ↦ by
    dsimp only [σ]
    rw [integral_withDensity_eq_integral_toReal_smul hσ_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), hκ m]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have hpos : 0 < 1 + t ^ 2 := by positivity
    dsimp only; rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    field_simp [hpos.ne']
  have hσ_id_int : Integrable (fun t : ℝ ↦ t) σ :=
    (integrable_pow_of_compl_Icc hσ_supp 1).congr (ae_of_all _ fun t ↦ by simp)
  let γ : ℝ := measureFreeCumulant μ 1 - ∫ t : ℝ, t ∂σ
  obtain ⟨β₀, hβ₀, hLaurent⟩ := voiculescuTransform_eq_tsum_measureFreeCumulant μ hR hsupp one_pos
  let β : ℝ := max β₀ (max (2 * M + 2) (16 * (R + 1) + 2))
  have hβ : 0 < β := lt_max_of_lt_left hβ₀
  refine (isFreeInfDiv_iff_exists_freeLevyKhintchine μ).mpr ⟨γ, σ, hσ_fin, 1, one_pos, β, hβ, ?_⟩
  intro z hz
  have hz_cone : z ∈ uhpTruncCone 1 β₀ := uhpTruncCone_mono le_rfl (le_max_left _ _) hβ.le hz
  have hz_im : β < z.im := (mem_uhpTruncCone_iff.mp hz).1
  have hz_im_pos : 0 < z.im := hβ.trans hz_im
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_im_pos
  have hz_norm : z.im ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm z)
  have h2M_lt : 2 * M + 2 < ‖z‖ :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) (hz_im.trans_le hz_norm)
  have h16R_lt : 16 * (R + 1) < ‖z‖ := by
    have : 16 * (R + 1) + 2 ≤ β := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have hsum_z := summable_measureFreeCumulant_mul_inv_pow' μ hR hsupp h16R_lt
  let f : ℕ → ℝ → ℂ := fun m t ↦ ((1 + (t : ℂ) ^ 2) * (t : ℂ) ^ m) * z⁻¹ ^ (m + 1)
  have hf_meas : ∀ m : ℕ, AEStronglyMeasurable (f m) σ := fun m ↦
    Continuous.aestronglyMeasurable (by fun_prop)
  let q : ℝ := M * ‖z‖⁻¹
  have hq0 : 0 ≤ q := by positivity
  have hq_lt : q < 1 / 2 := by
    dsimp [q]; rw [← div_eq_mul_inv, div_lt_iff₀ (norm_pos_iff.mpr hz_ne)]; linarith
  have hf_sum_top : (∑' m : ℕ, ∫⁻ t, ‖f m t‖ₑ ∂σ) ≠ ⊤ := by
    have hterm_le : ∀ m : ℕ,
        ∫⁻ t, ‖f m t‖ₑ ∂σ ≤ σ Set.univ * ENNReal.ofReal ((1 + M ^ 2) * ‖z‖⁻¹ * q ^ m) := fun m ↦ by
      have hae : ∀ᵐ t ∂σ, ‖f m t‖ₑ ≤ ENNReal.ofReal ((1 + M ^ 2) * ‖z‖⁻¹ * q ^ m) := by
        filter_upwards [hσ_ae] with t ht
        have hn : ‖f m t‖ ≤ (1 + M ^ 2) * ‖z‖⁻¹ * q ^ m := by
          dsimp [f, q]
          rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv]
          have h1t : ‖(1 : ℂ) + (t : ℂ) ^ 2‖ = 1 + t ^ 2 := by
            have : ((1 : ℂ) + (t : ℂ) ^ 2) = ((1 + t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
            rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          rw [h1t, Complex.norm_real, Real.norm_eq_abs]
          have h1t_le : 1 + t ^ 2 ≤ 1 + M ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
          refine (mul_le_mul_of_nonneg_right (mul_le_mul h1t_le (pow_le_pow_left₀ (abs_nonneg t)
            ht m) (by positivity) (by positivity)) (by positivity)).trans_eq ?_
          rw [pow_succ', mul_pow]; ring
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hn
      exact (lintegral_mono_ae hae).trans_eq (by rw [lintegral_const, mul_comm])
    have hsum_R : Summable (fun m : ℕ ↦ (1 + M ^ 2) * ‖z‖⁻¹ * q ^ m) :=
      (summable_geometric_of_lt_one hq0 (hq_lt.trans (by norm_num))).mul_left _
    have htot : (∑' m : ℕ, ∫⁻ t, ‖f m t‖ₑ ∂σ) ≤
        σ Set.univ * ENNReal.ofReal (∑' m : ℕ, (1 + M ^ 2) * ‖z‖⁻¹ * q ^ m) :=
      (tsum_le_tsum hterm_le).trans_eq (by
        rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_R])
    exact (htot.trans_lt (ENNReal.mul_lt_top (measure_lt_top σ Set.univ) ENNReal.ofReal_lt_top)).ne
  have hint_tsum := integral_tsum hf_meas hf_sum_top
  have hgeom_ae : ∀ᵐ t : ℝ ∂σ, (1 + (t : ℂ) ^ 2) / (z - (t : ℂ)) = ∑' m : ℕ, f m t := by
    filter_upwards [hσ_ae] with t ht
    have htz_lt : ‖(t : ℂ) * z⁻¹‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv]
      exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans_lt (by
        rw [← div_eq_mul_inv, div_lt_one (norm_pos_iff.mpr hz_ne)]; linarith)
    have hzt : z - (t : ℂ) = z * (1 - (t : ℂ) * z⁻¹) := by
      rw [mul_sub, mul_one]; field_simp [hz_ne]
    have hhas := (hasSum_geometric_of_norm_lt_one htz_lt).mul_left ((1 + (t : ℂ) ^ 2) * z⁻¹)
    have h1tz : 1 - (t : ℂ) * z⁻¹ ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hzt
      have him := congrArg Complex.im hzt; simp at him; linarith
    have halg : (1 + (t : ℂ) ^ 2) / (z - (t : ℂ)) =
        ((1 + (t : ℂ) ^ 2) * z⁻¹) * (1 - (t : ℂ) * z⁻¹)⁻¹ := by
      rw [div_eq_iff (by rw [hzt]; exact mul_ne_zero hz_ne h1tz), hzt,
        show ((1 + (t : ℂ) ^ 2) * z⁻¹) * (1 - (t : ℂ) * z⁻¹)⁻¹ * (z * (1 - (t : ℂ) * z⁻¹)) =
          (1 + (t : ℂ) ^ 2) * (z⁻¹ * z) * ((1 - (t : ℂ) * z⁻¹)⁻¹ * (1 - (t : ℂ) * z⁻¹)) by ring,
        inv_mul_cancel₀ hz_ne, inv_mul_cancel₀ h1tz, mul_one, mul_one]
    rw [halg, ← hhas.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    dsimp [f]; rw [mul_pow, pow_succ']; ring
  have hint_split : ∫ t : ℝ, (1 + (t : ℂ) * z) / (z - (t : ℂ)) ∂σ =
      ((∫ t : ℝ, t ∂σ : ℝ) : ℂ) +
        ∑' m : ℕ, ((measureFreeCumulant μ (m + 2) : ℝ) : ℂ) * z⁻¹ ^ (m + 1) := by
    have hker_eq : (fun t : ℝ ↦ (1 + (t : ℂ) * z) / (z - (t : ℂ))) =ᵐ[σ]
        fun t : ℝ ↦ (t : ℂ) + (1 + (t : ℂ) ^ 2) / (z - (t : ℂ)) := by
      filter_upwards [hσ_ae] with t _
      have hzt0 : z - (t : ℂ) ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0; simp at this; linarith
      field_simp [hzt0]; ring
    have ht_int_C : Integrable (fun t : ℝ ↦ (t : ℂ)) σ :=
      Complex.ofRealCLM.integrable_comp hσ_id_int
    have hrem_int : Integrable (fun t : ℝ ↦ (1 + (t : ℂ) ^ 2) / (z - (t : ℂ))) σ := by
      have hcont : Continuous (fun t : ℝ ↦ (1 + (t : ℂ) ^ 2) / (z - (t : ℂ))) :=
        Continuous.div (by fun_prop) (by fun_prop) fun t h0 ↦ by
          have := congrArg Complex.im h0; simp at this; linarith
      refine Integrable.of_bound hcont.aestronglyMeasurable ((1 + M ^ 2) / z.im) ?_
      filter_upwards [hσ_ae] with t ht
      have hden_ge : z.im ≤ ‖z - (t : ℂ)‖ := by
        simpa [abs_of_pos hz_im_pos] using Complex.abs_im_le_norm (z - (t : ℂ))
      rw [norm_div]
      refine div_le_div₀ (by positivity) ?_ hz_im_pos hden_ge
      have h1t : ‖(1 : ℂ) + (t : ℂ) ^ 2‖ = 1 + t ^ 2 := by
        have : ((1 : ℂ) + (t : ℂ) ^ 2) = ((1 + t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [h1t]
      nlinarith [sq_abs t, abs_nonneg t]
    rw [integral_congr_ae hker_eq, integral_add ht_int_C hrem_int,
      integral_complex_ofReal, integral_congr_ae hgeom_ae, hint_tsum]
    congr 1
    refine tsum_congr fun m ↦ ?_
    dsimp [f]
    rw [integral_mul_const]
    have hreal : ∫ t : ℝ, (1 + (t : ℂ) ^ 2) * (t : ℂ) ^ m ∂σ =
        ((∫ t : ℝ, (1 + t ^ 2) * t ^ m ∂σ : ℝ) : ℂ) := by
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
        ← Complex.ofReal_mul, integral_complex_ofReal]
    rw [hreal, hσ_pow_eq m]
  rw [hLaurent z hz_cone, hint_split, hsum_z.tsum_eq_zero_add]
  dsimp [γ]; push_cast; ring

/-- **Four-way characterization of compactly supported `⊞`-infinite divisibility** (`TFAE`).
For a Borel probability measure `μ` supported in `[-R, R]` (`R ≥ 0`), `IsFreeInfDiv μ`, Hankel
positive semidefiniteness of `m ↦ measureFreeCumulant μ (m + 2)`, existence of a compactly
supported representing measure `τ` for `m ↦ measureFreeCumulant μ (m + 2)`, and existence of
compactly supported measures whose `n`-th moments converge to `measureFreeCumulant μ n` for all
`n ≥ 2` are mutually equivalent. -/
theorem isFreeInfDiv_tfae_of_support_subset_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0 ≤ R) (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) :
    List.TFAE
      [IsFreeInfDiv μ,
       MeasureTheory.IsHankelPosSemidef (fun m : ℕ ↦ measureFreeCumulant μ (m + 2)),
       ∃ τ : Measure ℝ, IsFiniteMeasure τ ∧ (∃ M ≥ 0, τ (Set.Icc (-M) M)ᶜ = 0) ∧
         ∀ m : ℕ, measureFreeCumulant μ (m + 2) = ∫ t : ℝ, t ^ m ∂τ,
       ∃ ρ : ℕ → Measure ℝ, (∀ k : ℕ, IsFiniteMeasure (ρ k)) ∧
         (∀ k : ℕ, ∃ M ≥ 0, ρ k (Set.Icc (-M) M)ᶜ = 0) ∧
         ∀ n : ℕ, 2 ≤ n →
           Tendsto (fun k ↦ ∫ t : ℝ, t ^ n ∂(ρ k)) atTop (nhds (measureFreeCumulant μ n))] := by
  tfae_have 1 → 3 := fun hμ ↦
    exists_compact_measure_measureFreeCumulant_eq_of_isFreeInfDiv hμ hR hsupp
  tfae_have 3 → 4 := by
    rintro ⟨τ, hτ_fin, ⟨M, hM, hτ_supp⟩, hτ_mom⟩
    exact exists_compoundFreePoisson_approx_of_isFreeInfDiv
      (isFreeInfDiv_of_measureFreeCumulant_eq_integral_pow hR hsupp hM hτ_supp hτ_mom) hR hsupp
  tfae_have 4 → 2 := by
    rintro ⟨ρ, hρ_fin, hρ_supp, hρ_lim⟩ N c
    have hhankel_k : ∀ k : ℕ, 0 ≤ ∑ j : Fin N, ∑ l : Fin N,
        (∫ t : ℝ, t ^ ((j : ℕ) + (l : ℕ) + 2) ∂(ρ k)) * c j * c l := fun k ↦ by
      have := hρ_fin k
      obtain ⟨Mk, hMk, hρk_supp⟩ := hρ_supp k
      let νk : Measure ℝ := (ρ k).withDensity (fun t : ℝ ↦ ENNReal.ofReal (t ^ 2))
      have hνk_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ 2)) := by fun_prop
      have hρk_ae := ae_abs_le_of_compl_Icc hρk_supp
      have hνk_fin : IsFiniteMeasure νk := by
        refine ⟨?_⟩
        dsimp only [νk]
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
        have hae : ∀ᵐ t ∂(ρ k), ENNReal.ofReal (t ^ 2) ≤ ENNReal.ofReal (Mk ^ 2) := by
          filter_upwards [hρk_ae] with t ht
          exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_abs t, abs_nonneg t])
        exact ((lintegral_mono_ae hae).trans_eq (by rw [lintegral_const, mul_comm])).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (ρ k) Set.univ))
      have hνk_supp : νk (Set.Icc (-Mk) Mk)ᶜ = 0 := by
        dsimp only [νk]
        rw [withDensity_apply _ measurableSet_Icc.compl]
        exact setLIntegral_measure_zero _ _ hρk_supp
      have hνk_rep : RepresentsHamburgerMoment νk
          (fun m : ℕ ↦ ∫ t : ℝ, t ^ (m + 2) ∂(ρ k)) := by
        refine ⟨hνk_fin, fun m ↦ ⟨integrable_pow_of_compl_Icc hνk_supp m, ?_⟩⟩
        dsimp only [νk]
        rw [integral_withDensity_eq_integral_toReal_smul hνk_meas
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only; rw [ENNReal.toReal_ofReal (sq_nonneg t), smul_eq_mul, pow_add]; ring
      exact hνk_rep.isHankelPosSemidef N c
    have htend : Tendsto
        (fun k : ℕ ↦ ∑ j : Fin N, ∑ l : Fin N,
          (∫ t : ℝ, t ^ ((j : ℕ) + (l : ℕ) + 2) ∂(ρ k)) * c j * c l)
        atTop (nhds (∑ j : Fin N, ∑ l : Fin N,
          measureFreeCumulant μ ((j : ℕ) + (l : ℕ) + 2) * c j * c l)) :=
      tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun l _ ↦
        ((hρ_lim ((j : ℕ) + (l : ℕ) + 2) (by omega)).mul_const (c j)).mul_const (c l)
    exact ge_of_tendsto htend (Eventually.of_forall hhankel_k)
  tfae_have 2 → 3 := by
    intro hs
    obtain ⟨τ, hτ_rep⟩ := exists_representsHamburgerMoment_of_isHankelPosSemidef hs
    have := hτ_rep.isFiniteMeasure
    let C : ℝ := max (16 * R) 1
    have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hτ_supp : τ (Set.Icc (-C) C)ᶜ = 0 := by
      refine compl_Icc_eq_zero_of_integral_even_pow_le hC fun k ↦
        ⟨hτ_rep.integrable_pow (2 * k), ?_⟩
      rw [hτ_rep.integral_pow_eq (2 * k)]
      exact (le_abs_self _).trans ((abs_measureFreeCumulant_le_mul_pow μ hR hsupp (2 * k + 2)).trans
        (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _))
    exact ⟨τ, hτ_rep.isFiniteMeasure, ⟨C, hC.le, hτ_supp⟩,
      fun m ↦ (hτ_rep.integral_pow_eq m).symm⟩
  tfae_have 3 → 1 := by
    rintro ⟨τ, hτ_fin, ⟨M, hM, hτ_supp⟩, hτ_mom⟩
    exact isFreeInfDiv_of_measureFreeCumulant_eq_integral_pow hR hsupp hM hτ_supp hτ_mom
  tfae_finish

/-- For a compactly supported Borel probability measure `μ` on `ℝ`, `IsFreeInfDiv μ` holds if and
only if the shifted free cumulant sequence `m ↦ measureFreeCumulant μ (m + 2)` is Hankel positive
semidefinite. -/
theorem isFreeInfDiv_iff_isHankelPosSemidef_of_support_subset_Icc (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R) (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) :
    IsFreeInfDiv μ ↔
      MeasureTheory.IsHankelPosSemidef (fun m : ℕ ↦ measureFreeCumulant μ (m + 2)) :=
  (isFreeInfDiv_tfae_of_support_subset_Icc μ hR hsupp).out 1 2

end ProbabilityTheory

namespace PositiveLinearMap

/-- **$C^*$-algebra law characterization of free infinite divisibility.** For any state `φ`
(`φ 1 = 1`) on a unital $C^*$-algebra `A` and any selfadjoint element `a : A`, the spectral law
`φ.law a` is `⊞`-infinitely divisible if and only if the real-part shifted algebraic free cumulant
sequence `m ↦ (TauCeti.freeCumulant φ.toLinearMap (fun _ : Fin (m + 2) ↦ a) Finset.univ).re` is
Hankel positive semidefinite. -/
theorem isFreeInfDiv_law_iff_isHankelPosSemidef {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (φ : A →ₚ[ℂ] ℂ) (hφ : φ 1 = 1) {a : A} (ha : IsSelfAdjoint a) :
    ProbabilityTheory.IsFreeInfDiv (φ.law a) ↔
      MeasureTheory.IsHankelPosSemidef fun m : ℕ ↦
        (TauCeti.freeCumulant φ.toLinearMap (fun _ : Fin (m + 2) ↦ a) Finset.univ).re := by
  have _ : IsProbabilityMeasure (φ.law a) := φ.isProbabilityMeasure_law hφ ha
  obtain ⟨R, hR⟩ :=
    (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) a).isBounded.subset_closedBall (0 : ℝ)
  have hsupp : (φ.law a) (Set.Icc (-(max R 0)) (max R 0))ᶜ = 0 := by
    refine measure_mono_null (Set.compl_subset_compl.mpr fun x hx ↦ ?_) (φ.law_compl_spectrum a)
    have hx' := hR hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hx'
    exact ⟨by linarith [le_max_left R 0], by linarith [le_max_left R 0]⟩
  rw [ProbabilityTheory.isFreeInfDiv_iff_isHankelPosSemidef_of_support_subset_Icc
    (φ.law a) (le_max_right _ _) hsupp]
  have hcongr : (fun m : ℕ ↦ ProbabilityTheory.measureFreeCumulant (φ.law a) (m + 2)) =
      fun m : ℕ ↦
        (TauCeti.freeCumulant φ.toLinearMap (fun _ : Fin (m + 2) ↦ a) Finset.univ).re := by
    ext m
    have h := congrArg Complex.re
      (ofReal_measureFreeCumulant_law φ hφ ha (by omega : 1 ≤ m + 2))
    simpa using h
  rw [hcongr]

end PositiveLinearMap

namespace ProbabilityTheory

/-! ### Part 3: Dirac, semicircle, and symmetric Bernoulli benchmarks -/

private lemma integrable_eval_of_integrable_pow {μ : Measure ℝ}
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (P : ℝ[X]) :
    Integrable (fun x : ℝ ↦ P.eval x) μ := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    have hadd : (fun x : ℝ ↦ (P + Q).eval x) = (fun x ↦ P.eval x) + (fun x ↦ Q.eval x) := by
      ext x; simp
    rw [hadd]
    exact ihP.add ihQ
  | monomial n a => simpa using (hint n).const_mul a

private lemma momentLinearMap_eval_eq_integral {μ : Measure ℝ}
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (P : ℝ[X]) :
    momentLinearMap (fun k ↦ ∫ x : ℝ, x ^ k ∂μ) P = ∫ x : ℝ, P.eval x ∂μ := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [map_add, ihP, ihQ, ← integral_add (integrable_eval_of_integrable_pow hint P)
      (integrable_eval_of_integrable_pow hint Q)]
    simp
  | monomial n a =>
    rw [← Polynomial.smul_X_eq_monomial, map_smul, momentLinearMap_X_pow, smul_eq_mul,
      ← integral_const_mul]
    simp

private lemma measureFreeCumulant_map_add_const {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (a : ℝ) (n : ℕ) :
    measureFreeCumulant (μ.map (fun x : ℝ ↦ x + a)) n =
      if n = 1 then measureFreeCumulant μ 1 + a else measureFreeCumulant μ n := by
  rcases n with _ | n
  · simp
  · have hmeas : AEMeasurable (fun x : ℝ ↦ x + a) μ :=
      (continuous_id.add continuous_const).aemeasurable
    let ψ₀ : ℝ[X] →ₗ[ℝ] ℝ := momentLinearMap fun k ↦ ∫ x : ℝ, x ^ k ∂μ
    let ψa : ℝ[X] →ₗ[ℝ] ℝ := momentLinearMap fun k ↦ ∫ x : ℝ, x ^ k ∂(μ.map (fun x : ℝ ↦ x + a))
    have hψ₀1 : ψ₀ 1 = 1 := by
      simpa [ψ₀] using momentLinearMap_X_pow (fun k ↦ ∫ x : ℝ, x ^ k ∂μ) 0
    have hmom : TauCeti.momentSeries ψa Polynomial.X =
        TauCeti.momentSeries ψ₀ (Polynomial.X + algebraMap ℝ ℝ[X] a) := by
      ext k
      rw [TauCeti.coeff_momentSeries, TauCeti.coeff_momentSeries, momentLinearMap_X_pow]
      have hint_k : AEStronglyMeasurable (fun x : ℝ ↦ x ^ k) (μ.map (fun x : ℝ ↦ x + a)) :=
        (continuous_id.pow k).aestronglyMeasurable
      rw [integral_map hmeas hint_k, momentLinearMap_eval_eq_integral hint]
      simp
    have hr := TauCeti.rSeries_congr ψa Polynomial.X hmom
    rw [TauCeti.rSeries_add_algebraMap hψ₀1 Polynomial.X a] at hr
    rw [measureFreeCumulant_succ_eq_coeff_rSeries]
    change PowerSeries.coeff n (TauCeti.rSeries ψa Polynomial.X) = _
    rw [hr, map_add, PowerSeries.coeff_C, ← measureFreeCumulant_succ_eq_coeff_rSeries μ n]
    rcases n with _ | n <;> simp [Nat.add_eq_zero_iff]

/-- **Free cumulants of a Dirac point mass.** For every `a : ℝ`,
`measureFreeCumulant (Measure.dirac a) n = if n = 1 then a else 0`. -/
@[simp]
theorem measureFreeCumulant_dirac (a : ℝ) (n : ℕ) :
    measureFreeCumulant (Measure.dirac a) n = if n = 1 then a else 0 := by
  rcases n with _ | n
  · simp
  · let ψ : ℝ[X] →ₗ[ℝ] ℝ := momentLinearMap fun k ↦ ∫ x : ℝ, x ^ k ∂(Measure.dirac a)
    have hmom : TauCeti.momentSeries ψ Polynomial.X =
        TauCeti.momentSeries (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (algebraMap ℝ ℝ a) := by
      ext k
      rw [TauCeti.coeff_momentSeries, TauCeti.coeff_momentSeries, momentLinearMap_X_pow,
        integral_dirac]
      simp
    have hr := TauCeti.rSeries_congr ψ Polynomial.X hmom
    rw [TauCeti.rSeries_algebraMap (rfl : (LinearMap.id : ℝ →ₗ[ℝ] ℝ) 1 = 1) a] at hr
    rw [measureFreeCumulant_succ_eq_coeff_rSeries]
    change PowerSeries.coeff n (TauCeti.rSeries ψ Polynomial.X) = _
    rw [hr, PowerSeries.coeff_C]
    rcases n with _ | n <;> simp

/-- **Free cumulants of the semicircle law.** For every mean `a : ℝ` and variance `v : ℝ≥0`,
`measureFreeCumulant (semicircleReal a v) n` equals `a` for `n = 1`, `(v : ℝ)` for `n = 2`, and `0`
otherwise. -/
@[simp]
theorem measureFreeCumulant_semicircleReal (a : ℝ) (v : ℝ≥0) (n : ℕ) :
    measureFreeCumulant (TauCeti.Probability.semicircleReal a v) n =
      if n = 1 then a else if n = 2 then (v : ℝ) else 0 := by
  have hzero : ∀ m : ℕ, measureFreeCumulant (TauCeti.Probability.semicircleReal 0 v) m =
      if m = 2 then (v : ℝ) else 0 := by
    intro m
    rcases m with _ | m
    · simp
    · let K : Set ℝ := Set.Icc (-(2 * Real.sqrt (v : ℝ))) (2 * Real.sqrt (v : ℝ))
      let φ : C(K, ℂ) →ₚ[ℂ] ℂ := ContinuousMap.integralPositiveLinearMap
        ((TauCeti.Probability.semicircleReal 0 v).comap ((↑) : K → ℝ))
      let f₀ : C(K, ℝ) := ContinuousMap.restrict K (ContinuousMap.id ℝ)
      let x₀ : C(K, ℂ) := f₀.realToRCLike ℂ
      have hsemi : TauCeti.IsSemicircular φ.toLinearMap x₀ ((v : ℝ) : ℂ) :=
        TauCeti.isSemicircular_integralPositiveLinearMap_semicircleReal v
      have hlaw : φ.law x₀ = TauCeti.Probability.semicircleReal 0 v :=
        PositiveLinearMap.law_integralPositiveLinearMap_comap_restrict_id
          (by simpa only [zero_sub, zero_add, Set.ofPred_mem_eq] using
            mem_ae_iff.1 (TauCeti.Probability.ae_mem_Icc_semicircleReal 0 v))
      have hfc := PositiveLinearMap.ofReal_measureFreeCumulant_law φ hsemi.apply_one
        (ContinuousMap.isSelfAdjoint_realToRCLike ℂ (f := f₀)) (by omega : 1 ≤ m + 1)
      rw [hlaw, hsemi.freeCumulant_const Finset.univ_nonempty] at hfc
      simp only [Finset.card_univ, Fintype.card_fin] at hfc
      rcases eq_or_ne (m + 1) 2 with hm | hm
      · simp only [hm, ↓reduceIte] at hfc ⊢
        exact Complex.ofReal_injective hfc
      · simp only [hm, ↓reduceIte] at hfc ⊢
        exact Complex.ofReal_injective (by simpa using hfc)
  have hmap : TauCeti.Probability.semicircleReal a v =
      (TauCeti.Probability.semicircleReal 0 v).map (fun x : ℝ ↦ x + a) := by
    have hma := TauCeti.Probability.map_affine_semicircleReal 0 a 1 v
    simpa [add_comm] using hma.symm
  rw [hmap, measureFreeCumulant_map_add_const
    (fun k ↦ TauCeti.Probability.integrable_pow_semicircleReal 0 v k) a n, hzero n]
  split_ifs with h1 h2 <;> simp_all

/-- Every semicircle law `TauCeti.Probability.semicircleReal a v` (`a : ℝ`, `v : ℝ≥0`) is
`⊞`-infinitely divisible. -/
theorem isFreeInfDiv_semicircleReal (a : ℝ) (v : ℝ≥0) :
    IsFreeInfDiv (TauCeti.Probability.semicircleReal a v) := by
  let R : ℝ := |a| + 2 * Real.sqrt (v : ℝ)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hsupp : (TauCeti.Probability.semicircleReal a v) (Set.Icc (-R) R)ᶜ = 0 := by
    refine measure_mono_null (Set.compl_subset_compl.mpr fun x hx ↦ ?_)
      (mem_ae_iff.1 (TauCeti.Probability.ae_mem_Icc_semicircleReal a v))
    exact ⟨by linarith [hx.1, neg_abs_le a], by linarith [hx.2, le_abs_self a]⟩
  let τ : Measure ℝ := (v : ℝ≥0∞) • Measure.dirac 0
  have hτ_fin : IsFiniteMeasure τ := ⟨by simp [τ]⟩
  have hτ_supp : τ (Set.Icc (-(0 : ℝ)) 0)ᶜ = 0 := by simp [τ]
  refine isFreeInfDiv_of_measureFreeCumulant_eq_integral_pow hR hsupp (le_refl (0 : ℝ)) hτ_supp
    fun m ↦ ?_
  rw [measureFreeCumulant_semicircleReal, integral_smul_measure, integral_dirac]
  rcases m with _ | m <;> simp [Nat.add_eq_zero_iff]

/-- **Failure of Hankel positive semidefiniteness for symmetric Bernoulli free cumulants.**
For `μB = 1/2 (δ_{-1} + δ_1)`, `κ_4(μB) = -1 < 0`, so `m ↦ measureFreeCumulant μB (m + 2)` is not
Hankel positive semidefinite. -/
theorem not_isHankelPosSemidef_measureFreeCumulant_bernoulli :
    ¬ MeasureTheory.IsHankelPosSemidef
      (fun m : ℕ ↦ measureFreeCumulant
        ((1 / 2 : ℝ≥0∞) • (Measure.dirac (-1 : ℝ) + Measure.dirac (1 : ℝ))) (m + 2)) := by
  let μB : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac (-1 : ℝ) + Measure.dirac (1 : ℝ))
  have hmom : ∀ k : ℕ, ∫ x : ℝ, x ^ k ∂μB = if Even k then 1 else 0 := fun k ↦ by
    dsimp [μB]
    rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp)), integral_dirac, integral_dirac, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofNat]
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have : (-1 : ℝ) ^ (2 * m) = 1 := (even_two_mul m).neg_one_pow
      simp [this]; norm_num
    · have : (-1 : ℝ) ^ (2 * m + 1) = -1 := (even_two_mul m).add_one.neg_one_pow
      simp [this]
  let ψ : ℝ[X] →ₗ[ℝ] ℝ := momentLinearMap fun k ↦ ∫ x : ℝ, x ^ k ∂μB
  have hψ1 : ψ 1 = 1 := by
    have h0 := momentLinearMap_X_pow (fun k ↦ ∫ x : ℝ, x ^ k ∂μB) 0
    have hmom0 : ∫ x : ℝ, (1 : ℝ) ∂μB = 1 := by simpa using hmom 0
    simp only [pow_zero, hmom0] at h0
    exact h0
  let C := TauCeti.freeCumulantSeries ψ Polynomial.X
  let M := TauCeti.momentSeries ψ Polynomial.X
  have hMk : ∀ k : ℕ, M.coeff k = if Even k then 1 else 0 := fun k ↦ by
    dsimp [M, ψ]
    rw [TauCeti.coeff_momentSeries, momentLinearMap_X_pow, hmom k]
  have hC1 : C.coeff 1 = 0 := by
    rw [← measureFreeCumulant_of_ne_zero μB one_ne_zero, measureFreeCumulant_one,
      show (∫ x : ℝ, x ∂μB) = ∫ x : ℝ, x ^ 1 ∂μB by simp, hmom 1]
    simp
  have hC2 : C.coeff 2 = 1 := by
    rw [← measureFreeCumulant_of_ne_zero μB two_ne_zero, measureFreeCumulant_two,
      show (∫ x : ℝ, x ∂μB) = ∫ x : ℝ, x ^ 1 ∂μB by simp, hmom 2, hmom 1]
    norm_num
  have hsubst := TauCeti.freeCumulantSeries_subst_X_mul_momentSeries (φ := ψ) Polynomial.X hψ1
  have hc4 := congrArg (PowerSeries.coeff 4) hsubst
  have hg0 : PowerSeries.constantCoeff (PowerSeries.X * M) = 0 := by simp
  rw [PowerSeries.coeff_subst_eq_sum_range C hg0 4] at hc4
  have hM0 : M.coeff 0 = 1 := by simp [hMk]
  have hM1 : M.coeff 1 = 0 := by simp [hMk]
  have hM2 : M.coeff 2 = 1 := by simp [hMk]
  have hM3 : M.coeff 3 = 0 := by simp [hMk, show ¬ Even 3 by decide]
  have hM4 : M.coeff 4 = 1 := by simp [hMk, show Even 4 by decide]
  have hpow2 : PowerSeries.coeff 4 ((PowerSeries.X * M) ^ 2) = 2 := by
    rw [mul_pow, PowerSeries.coeff_X_pow_mul' (M ^ 2) 2 4]
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub, sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    rw [hM0, hM1, hM2]; norm_num
  have hpow3 : PowerSeries.coeff 4 ((PowerSeries.X * M) ^ 3) = 0 := by
    rw [mul_pow, PowerSeries.coeff_X_pow_mul' (M ^ 3) 3 4]
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub]
    rw [show M ^ 3 = M * (M * M) by ring]
    simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, hM0, hM1]
  have hpow4 : PowerSeries.coeff 4 ((PowerSeries.X * M) ^ 4) = 1 := by
    rw [mul_pow, PowerSeries.coeff_X_pow_mul' (M ^ 4) 4 4]
    simp only [le_refl, ↓reduceIte, tsub_self]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hM0, one_pow]
  have hpow1 : PowerSeries.coeff 4 ((PowerSeries.X * M) ^ 1) = 0 := by
    rw [pow_one, show (4 : ℕ) = 3 + 1 by rfl, PowerSeries.coeff_succ_X_mul, hM3]
  have hpow0 : PowerSeries.coeff 4 ((PowerSeries.X * M) ^ 0) = 0 := by simp
  have hRHS : (TauCeti.momentSeries ψ Polynomial.X).coeff 4 = 1 := hM4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, smul_eq_mul,
    hpow0, hpow1, hpow2, hpow3, hpow4, hC1, hC2] at hc4
  rw [hRHS] at hc4
  have hC4 : C.coeff 4 = -1 := by linarith
  have hκ4 : measureFreeCumulant μB 4 = -1 := by
    rw [measureFreeCumulant_of_ne_zero μB (by norm_num)]; exact hC4
  intro hpos
  have h2 := hpos.even_nonneg 1
  change 0 ≤ measureFreeCumulant μB (2 * 1 + 2) at h2
  rw [show 2 * 1 + 2 = 4 by rfl, hκ4] at h2
  linarith

end ProbabilityTheory

end
