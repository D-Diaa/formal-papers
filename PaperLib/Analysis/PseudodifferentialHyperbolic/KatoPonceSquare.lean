/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.KatoPonceOperator
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Pointwise `L^∞ · L²` Multiplication, Discrete Young, and `L⁴` Square-Function Bounds

This module provides the auxiliary harmonic-analysis tools used for the Kato–Ponce commutator
diagonal estimate:

1. **`lpMulLp`**: Pointwise multiplication of an `L²` function by an `L^∞` function, with `L²`
   norm bounds and linearity/sum identities.
2. **Discrete Young inequality (`sum_sq_sum_geom_mul_le`)**: Finite `ℓ¹ * ℓ² → ℓ²` convolution
   bound for geometric weights `r ^ (k + D - l)` (`0 ≤ r < 1`).
3. **`L⁴ × L⁴ → L²` diagonal reduction & elementary `s ≠ 1` square-function bound**.
4. **`s = 1` machinery**: Classical/weak derivative identification, smooth frequency-localized
   inverse-gradient multiplier `kpDerivMulDil`, and the `L⁴` Fefferman–Stein + Littlewood–Paley
   square-function inequality.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set Real FourierTransform TemperedDistribution
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace RealInnerProductSpace ContDiff
open scoped LineDeriv

namespace TauCeti

open PaperLib.Analysis.PseudodifferentialHyperbolic

/-! ### Pointwise `L^∞ · L² → L²` multiplication -/

/-- Pointwise multiplication `a · u` in `L²(CoordinateSpace n, ℂ)` for an a.e. bounded function
`a` and `u ∈ L²`. -/
def lpMulLp {n : ℕ} (a : CoordinateSpace n → ℂ)
    (ha_meas : AEStronglyMeasurable a volume) {M : ℝ} (ha_le : ∀ᵐ x, ‖a x‖ ≤ M)
    (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
    Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
  ((Lp.memLp u).of_le_mul (c := max M 0) (ha_meas.mul (Lp.aestronglyMeasurable u))
    (ha_le.mono fun x hx ↦ by
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left M 0)) (norm_nonneg _))).toLp

theorem coeFn_lpMulLp {n : ℕ} (a : CoordinateSpace n → ℂ)
    (ha_meas : AEStronglyMeasurable a volume) {M : ℝ} (ha_le : ∀ᵐ x, ‖a x‖ ≤ M)
    (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
    (lpMulLp a ha_meas ha_le u : CoordinateSpace n → ℂ) =ᵐ[volume] fun x ↦ a x * u x :=
  MemLp.coeFn_toLp _

theorem norm_lpMulLp_le {n : ℕ} (a : CoordinateSpace n → ℂ)
    (ha_meas : AEStronglyMeasurable a volume) {M : ℝ} (hM : 0 ≤ M) (ha_le : ∀ᵐ x, ‖a x‖ ≤ M)
    (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
    ‖lpMulLp a ha_meas ha_le u‖ ≤ M * ‖u‖ := by
  have hsq : ‖lpMulLp a ha_meas ha_le u‖ ^ 2 ≤ (M * ‖u‖) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, mul_pow, ← Lp.integral_norm_sq_eq_norm_sq,
      ← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp _).norm.integrable_sq)
      (((Lp.memLp u).norm.integrable_sq).const_mul (M ^ 2)) ?_
    filter_upwards [coeFn_lpMulLp a ha_meas ha_le u, ha_le] with x hx ha
    rw [hx, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ha 2) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).1 hsq

theorem lpMulLp_congr_ae {n : ℕ} {a a' : CoordinateSpace n → ℂ}
    {ha_meas : AEStronglyMeasurable a volume} {ha'_meas : AEStronglyMeasurable a' volume}
    {M M' : ℝ} {ha_le : ∀ᵐ x, ‖a x‖ ≤ M} {ha'_le : ∀ᵐ x, ‖a' x‖ ≤ M'}
    {u u' : Lp ℂ 2 (volume : Measure (CoordinateSpace n))}
    (ha : a =ᵐ[volume] a') (hu : u = u') :
    lpMulLp a ha_meas ha_le u = lpMulLp a' ha'_meas ha'_le u' := by
  subst hu
  refine Lp.ext ?_
  filter_upwards [coeFn_lpMulLp a ha_meas ha_le u, coeFn_lpMulLp a' ha'_meas ha'_le u, ha]
    with x h1 h2 h3
  rw [h1, h2, h3]

theorem lpMulLp_add_right {n : ℕ} (a : CoordinateSpace n → ℂ)
    (ha_meas : AEStronglyMeasurable a volume) {M : ℝ} (ha_le : ∀ᵐ x, ‖a x‖ ≤ M)
    (u v : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
    lpMulLp a ha_meas ha_le (u + v) =
      lpMulLp a ha_meas ha_le u + lpMulLp a ha_meas ha_le v := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpMulLp a ha_meas ha_le (u + v),
    Lp.coeFn_add (lpMulLp a ha_meas ha_le u) (lpMulLp a ha_meas ha_le v),
    coeFn_lpMulLp a ha_meas ha_le u, coeFn_lpMulLp a ha_meas ha_le v,
    Lp.coeFn_add u v] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]

theorem lpMulLp_sub_right {n : ℕ} (a : CoordinateSpace n → ℂ)
    (ha_meas : AEStronglyMeasurable a volume) {M : ℝ} (ha_le : ∀ᵐ x, ‖a x‖ ≤ M)
    (u v : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
    lpMulLp a ha_meas ha_le (u - v) =
      lpMulLp a ha_meas ha_le u - lpMulLp a ha_meas ha_le v := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpMulLp a ha_meas ha_le (u - v),
    Lp.coeFn_sub (lpMulLp a ha_meas ha_le u) (lpMulLp a ha_meas ha_le v),
    coeFn_lpMulLp a ha_meas ha_le u, coeFn_lpMulLp a ha_meas ha_le v,
    Lp.coeFn_sub u v] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.sub_apply, h3, h4, h5, Pi.sub_apply, mul_sub]

theorem lpMulLp_sum_right {ι : Type*} {n : ℕ} (a : CoordinateSpace n → ℂ)
    (ha_meas : AEStronglyMeasurable a volume) {M : ℝ} (ha_le : ∀ᵐ x, ‖a x‖ ≤ M)
    (s : Finset ι) (u : ι → Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
    lpMulLp a ha_meas ha_le (∑ i ∈ s, u i) = ∑ i ∈ s, lpMulLp a ha_meas ha_le (u i) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpMulLp a ha_meas ha_le (∑ i ∈ s, u i),
    Lp.coeFn_fun_finsetSum s (fun i ↦ lpMulLp a ha_meas ha_le (u i)),
    Lp.coeFn_fun_finsetSum s u,
    (ae_ball_iff s.countable_toSet).2 fun i _ ↦ coeFn_lpMulLp a ha_meas ha_le (u i)]
    with x h1 h2 h3 h4
  rw [h1, h2, h3, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ (h4 i hi).symm

theorem lpMulLp_sum_left {ι : Type*} {n : ℕ} (s : Finset ι)
    (a : ι → CoordinateSpace n → ℂ)
    (ha_meas : ∀ i ∈ s, AEStronglyMeasurable (a i) volume)
    (M : ι → ℝ) (ha_le : ∀ i ∈ s, ∀ᵐ x, ‖a i x‖ ≤ M i)
    (A : CoordinateSpace n → ℂ) (hA_meas : AEStronglyMeasurable A volume)
    {MA : ℝ} (hA_le : ∀ᵐ x, ‖A x‖ ≤ MA)
    (hsum : A =ᵐ[volume] fun x ↦ ∑ i ∈ s, a i x)
    (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
    lpMulLp A hA_meas hA_le u =
      ∑ i ∈ s.attach, lpMulLp (a i.1) (ha_meas i.1 i.2) (ha_le i.1 i.2) u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpMulLp A hA_meas hA_le u,
    Lp.coeFn_fun_finsetSum s.attach
      (fun i ↦ lpMulLp (a i.1) (ha_meas i.1 i.2) (ha_le i.1 i.2) u),
    hsum,
    (ae_ball_iff s.attach.countable_toSet).2 fun i _ ↦
      coeFn_lpMulLp (a i.1) (ha_meas i.1 i.2) (ha_le i.1 i.2) u] with x h1 h2 h3 h4
  rw [h1, h2, h3, Finset.sum_mul, ← Finset.sum_attach s (fun i ↦ a i x * u x)]
  exact Finset.sum_congr rfl fun i hi ↦ (h4 i hi).symm

/-! ### Geometric sum and discrete Young inequality -/

/-- Finite geometric sum bound `∑_{m < K} r ^ m ≤ (1 - r)⁻¹` for `0 ≤ r < 1`. -/
theorem sum_pow_range_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ m ∈ Finset.range K, r ^ m ≤ (1 - r)⁻¹ := by
  rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hrK : 0 ≤ r ^ K := pow_nonneg hr0 K
  nlinarith [inv_pos.mpr h1r]

/-- Discrete Young convolution bound for geometric weights `r ^ (k + D - l)` (`0 ≤ r < 1`). -/
theorem sum_sq_sum_geom_mul_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (D M N : ℕ) (a : ℕ → ℝ) :
    ∑ l ∈ Finset.range M,
        (∑ k ∈ (Finset.range N).filter (fun k ↦ l ≤ k + D),
          r ^ (k + D - l) * a k) ^ 2 ≤
      ((1 - r)⁻¹) ^ 2 * ∑ k ∈ Finset.range N, (a k) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hinv_nn : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr h1r.le
  have hrow : ∀ l, ∑ k ∈ (Finset.range N).filter (fun k ↦ l ≤ k + D),
      r ^ (k + D - l) ≤ (1 - r)⁻¹ := fun l ↦ by
    have himg : ∑ k ∈ (Finset.range N).filter (fun k ↦ l ≤ k + D), r ^ (k + D - l) =
        ∑ m ∈ ((Finset.range N).filter (fun k ↦ l ≤ k + D)).image (fun k ↦ k + D - l),
          r ^ m := by
      rw [Finset.sum_image]
      intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
      dsimp only at heq
      omega
    rw [himg]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (N + D)) ?_
      (fun m _ _ ↦ pow_nonneg hr0 m)).trans (sum_pow_range_le_inv_one_sub hr0 hr1 (N + D))
    intro m hm
    rcases Finset.mem_image.1 hm with ⟨k, hk, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [Finset.mem_range]; omega
  have hcol : ∀ k, ∑ l ∈ (Finset.range M).filter (fun l ↦ l ≤ k + D),
      r ^ (k + D - l) ≤ (1 - r)⁻¹ := fun k ↦ by
    have himg : ∑ l ∈ (Finset.range M).filter (fun l ↦ l ≤ k + D), r ^ (k + D - l) =
        ∑ m ∈ ((Finset.range M).filter (fun l ↦ l ≤ k + D)).image (fun l ↦ k + D - l),
          r ^ m := by
      rw [Finset.sum_image]
      intro l₁ hl₁ l₂ hl₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hl₁ hl₂
      dsimp only at heq
      omega
    rw [himg]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (k + D + 1)) ?_
      (fun m _ _ ↦ pow_nonneg hr0 m)).trans (sum_pow_range_le_inv_one_sub hr0 hr1 (k + D + 1))
    intro m hm
    rcases Finset.mem_image.1 hm with ⟨l, hl, rfl⟩
    rw [Finset.mem_filter] at hl
    rw [Finset.mem_range]; omega
  have hcs : ∀ l, (∑ k ∈ (Finset.range N).filter (fun k ↦ l ≤ k + D),
      r ^ (k + D - l) * a k) ^ 2 ≤
      (1 - r)⁻¹ * ∑ k ∈ (Finset.range N).filter (fun k ↦ l ≤ k + D),
        r ^ (k + D - l) * (a k) ^ 2 := fun l ↦ by
    have hrewrite : ∑ k ∈ (Finset.range N).filter (fun k ↦ l ≤ k + D),
        r ^ (k + D - l) * a k =
        ∑ k ∈ (Finset.range N).filter (fun k ↦ l ≤ k + D),
          Real.sqrt (r ^ (k + D - l)) * (Real.sqrt (r ^ (k + D - l)) * a k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hr0 _)]
    rw [hrewrite]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq
      ((Finset.range N).filter (fun k ↦ l ≤ k + D))
      (fun k ↦ Real.sqrt (r ^ (k + D - l)))
      (fun k ↦ Real.sqrt (r ^ (k + D - l)) * a k)
    have h2 : ∑ k ∈ (Finset.range N).filter (fun k ↦ l ≤ k + D),
        Real.sqrt (r ^ (k + D - l)) ^ 2 =
        ∑ k ∈ (Finset.range N).filter (fun k ↦ l ≤ k + D), r ^ (k + D - l) :=
      Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (pow_nonneg hr0 _)
    have h3 : ∑ k ∈ (Finset.range N).filter (fun k ↦ l ≤ k + D),
        (Real.sqrt (r ^ (k + D - l)) * a k) ^ 2 =
        ∑ k ∈ (Finset.range N).filter (fun k ↦ l ≤ k + D),
          r ^ (k + D - l) * (a k) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_pow, Real.sq_sqrt (pow_nonneg hr0 _)]
    rw [h2, h3] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (hrow l) ?_)
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hr0 _) (sq_nonneg _)
  calc ∑ l ∈ Finset.range M,
        (∑ k ∈ (Finset.range N).filter (fun k ↦ l ≤ k + D),
          r ^ (k + D - l) * a k) ^ 2
      ≤ ∑ l ∈ Finset.range M, (1 - r)⁻¹ *
          ∑ k ∈ (Finset.range N).filter (fun k ↦ l ≤ k + D),
            r ^ (k + D - l) * (a k) ^ 2 := Finset.sum_le_sum fun l _ ↦ hcs l
    _ = (1 - r)⁻¹ * ∑ l ∈ Finset.range M,
          ∑ k ∈ Finset.range N,
            if l ≤ k + D then r ^ (k + D - l) * (a k) ^ 2 else 0 := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_filter _ _
    _ = (1 - r)⁻¹ * ∑ k ∈ Finset.range N,
          (∑ l ∈ (Finset.range M).filter (fun l ↦ l ≤ k + D), r ^ (k + D - l)) *
            (a k) ^ 2 := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> simp
    _ ≤ (1 - r)⁻¹ * ∑ k ∈ Finset.range N, (1 - r)⁻¹ * (a k) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) hinv_nn
        exact mul_le_mul_of_nonneg_right (hcol k) (sq_nonneg _)
    _ = ((1 - r)⁻¹) ^ 2 * ∑ k ∈ Finset.range N, (a k) ^ 2 := by
        rw [← Finset.mul_sum, ← mul_assoc, sq]

/-! ### `L⁴ × L⁴ → L²` diagonal reduction and `s ≠ 1` bound -/

/-- Squared `L²` norm as a `lintegral` of `‖f x‖ₑ ^ 2`. -/
theorem ofReal_norm_sq_eq_lintegral_enorm_sq {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
    ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂volume := by
  rw [← Lp.integral_norm_sq_eq_norm_sq, ofReal_integral_eq_lintegral_ofReal
    ((Lp.memLp f).norm.integrable_sq) (.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Cauchy–Schwarz + `L⁴ × L⁴ → L²` diagonal reduction in `ℝ≥0∞`. -/
theorem lintegral_enorm_sum_lpMulLp_sq_le {n : ℕ} (S : Finset ℕ)
    (u v : ℕ → Lp ℂ 2 (volume : Measure (CoordinateSpace n)))
    (Mu : ℕ → ℝ) (hu : ∀ j ∈ S, ∀ᵐ x, ‖u j x‖ ≤ Mu j)
    (w : ℕ → ℝ) (hw : ∀ j ∈ S, 0 < w j) :
    ENNReal.ofReal (‖∑ j ∈ S.attach,
        lpMulLp (u j.1) (Lp.aestronglyMeasurable _) (hu j.1 j.2) (v j.1)‖ ^ 2) ≤
      (∫⁻ x, (∑ j ∈ S, ENNReal.ofReal (w j ^ 2) * ‖u j x‖ₑ ^ 2) ^ (2 : ℝ) ∂volume) ^
          (1 / 2 : ℝ) *
        (∫⁻ x, (∑ j ∈ S, ENNReal.ofReal ((w j)⁻¹ ^ 2) * ‖v j x‖ₑ ^ 2) ^ (2 : ℝ) ∂volume) ^
          (1 / 2 : ℝ) := by
  set W : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    ∑ j ∈ S.attach, lpMulLp (u j.1) (Lp.aestronglyMeasurable _) (hu j.1 j.2) (v j.1)
  set A : CoordinateSpace n → ℝ≥0∞ :=
    fun x ↦ ∑ j ∈ S, ENNReal.ofReal (w j ^ 2) * ‖u j x‖ₑ ^ 2
  set B : CoordinateSpace n → ℝ≥0∞ :=
    fun x ↦ ∑ j ∈ S, ENNReal.ofReal ((w j)⁻¹ ^ 2) * ‖v j x‖ₑ ^ 2
  have hA_meas : AEMeasurable A volume :=
    Finset.aemeasurable_fun_sum S fun j _ ↦
      aemeasurable_const.mul ((Lp.aestronglyMeasurable (u j)).eNorm.pow_const 2)
  have hB_meas : AEMeasurable B volume :=
    Finset.aemeasurable_fun_sum S fun j _ ↦
      aemeasurable_const.mul ((Lp.aestronglyMeasurable (v j)).eNorm.pow_const 2)
  have hpt : ∀ᵐ x, ‖W x‖ₑ ^ 2 ≤ A x * B x := by
    filter_upwards [Lp.coeFn_fun_finsetSum S.attach
      (fun j ↦ lpMulLp (u j.1) (Lp.aestronglyMeasurable _) (hu j.1 j.2) (v j.1)),
      (ae_ball_iff S.attach.countable_toSet).2 fun j _ ↦
        coeFn_lpMulLp (u j.1) (Lp.aestronglyMeasurable _) (hu j.1 j.2) (v j.1)]
      with x hW hmul
    have hnorm : ‖W x‖ ≤ ∑ j ∈ S, (w j * ‖u j x‖) * ((w j)⁻¹ * ‖v j x‖) := by
      rw [hW]
      refine (norm_sum_le _ _).trans ?_
      rw [← Finset.sum_attach S (fun j ↦ (w j * ‖u j x‖) * ((w j)⁻¹ * ‖v j x‖))]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [hmul j hj, norm_mul]
      have hwne : w j.1 ≠ 0 := (hw j.1 j.2).ne'
      have heq : (w j.1 * ‖u j.1 x‖) * ((w j.1)⁻¹ * ‖v j.1 x‖) = ‖u j.1 x‖ * ‖v j.1 x‖ := by
        field_simp
      rw [heq]
    have hsq : ‖W x‖ ^ 2 ≤
        (∑ j ∈ S, w j ^ 2 * ‖u j x‖ ^ 2) * (∑ j ∈ S, (w j)⁻¹ ^ 2 * ‖v j x‖ ^ 2) := by
      calc ‖W x‖ ^ 2
          ≤ (∑ j ∈ S, (w j * ‖u j x‖) * ((w j)⁻¹ * ‖v j x‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ ≤ (∑ j ∈ S, (w j * ‖u j x‖) ^ 2) * (∑ j ∈ S, ((w j)⁻¹ * ‖v j x‖) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq S _ _
        _ = (∑ j ∈ S, w j ^ 2 * ‖u j x‖ ^ 2) * (∑ j ∈ S, (w j)⁻¹ ^ 2 * ‖v j x‖ ^ 2) := by
            simp_rw [mul_pow]
    have hofReal := ENNReal.ofReal_le_ofReal hsq
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at hofReal
    refine hofReal.trans_eq ?_
    rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [ofReal_norm_sq_eq_lintegral_enorm_sq]
  refine (lintegral_mono_ae hpt).trans ?_
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two hA_meas hB_meas

/-- Elementary `s ≠ 1` `L⁴` square-function bound in `ℝ≥0∞`: if `aⱼ(x) ≤ M · 2^{j α}` a.e. and
`∫⁻ aⱼ ≤ 2^{-j α} · cⱼ` with `α ≠ 0`, then
`∫⁻ (∑ j ∈ S, aⱼ)² ≤ 2 (1 - 2^{-|α|})⁻¹ M ∑ j ∈ S, cⱼ`. -/
theorem lintegral_sum_sq_le_of_linf_l1 {n : ℕ} (S : Finset ℕ)
    (a : ℕ → CoordinateSpace n → ℝ≥0∞)
    (hmeas : ∀ j ∈ S, AEMeasurable (a j) volume)
    {α M : ℝ} (hα : α ≠ 0) (hM : 0 ≤ M) (c : ℕ → ℝ) (hc : ∀ j ∈ S, 0 ≤ c j)
    (hinf : ∀ j ∈ S, ∀ᵐ x, a j x ≤ ENNReal.ofReal (M * ((2 : ℝ) ^ j) ^ α))
    (hl1 : ∀ j ∈ S, ∫⁻ x, a j x ∂volume ≤ ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-α) * c j)) :
    ∫⁻ x, (∑ j ∈ S, a j x) ^ (2 : ℝ) ∂volume ≤
      ENNReal.ofReal (2 * (1 - (2 : ℝ) ^ (-|α|))⁻¹ * M * ∑ j ∈ S, c j) := by
  have habs_pos : 0 < |α| := abs_pos.mpr hα
  set r : ℝ := (2 : ℝ) ^ (-|α|)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr habs_pos)
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hsq_le : ∀ x, (∑ j ∈ S, a j x) ^ (2 : ℝ) ≤
      2 * ∑ j ∈ S, ∑ l ∈ S.filter (fun l ↦ j ≤ l), a j x * a l x := fun x ↦ by
    have hsplit : ∀ j l, a j x * a l x ≤
        (if j ≤ l then a j x * a l x else 0) + (if l ≤ j then a j x * a l x else 0) :=
      fun j l ↦ by
        rcases le_total j l with h | h
        · simp [h]
        · simp [h]
    calc (∑ j ∈ S, a j x) ^ (2 : ℝ)
        = ∑ j ∈ S, ∑ l ∈ S, a j x * a l x := by
          rw [ENNReal.rpow_two, sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum S _ _
      _ ≤ ∑ j ∈ S, ∑ l ∈ S,
            ((if j ≤ l then a j x * a l x else 0) +
              (if l ≤ j then a j x * a l x else 0)) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ hsplit j l
      _ = (∑ j ∈ S, ∑ l ∈ S, if j ≤ l then a j x * a l x else 0) +
            (∑ j ∈ S, ∑ l ∈ S, if l ≤ j then a j x * a l x else 0) := by
          simp_rw [Finset.sum_add_distrib]
      _ = 2 * ∑ j ∈ S, ∑ l ∈ S, if j ≤ l then a j x * a l x else 0 := by
          have hsym : ∑ j ∈ S, ∑ l ∈ S, (if l ≤ j then a j x * a l x else 0) =
              ∑ j ∈ S, ∑ l ∈ S, (if j ≤ l then a j x * a l x else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            rw [mul_comm (a l x) (a j x)]
          rw [hsym, two_mul]
      _ = 2 * ∑ j ∈ S, ∑ l ∈ S.filter (fun l ↦ j ≤ l), a j x * a l x := by
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_filter _ _).symm
  have hlint_sum : ∫⁻ x, (∑ j ∈ S, a j x) ^ (2 : ℝ) ∂volume ≤
      2 * ∑ j ∈ S, ∑ l ∈ S.filter (fun l ↦ j ≤ l), ∫⁻ x, a j x * a l x ∂volume := by
    refine (lintegral_mono hsq_le).trans ?_
    rw [lintegral_const_mul' 2 _ (by simp)]
    refine mul_le_mul_right (le_of_eq ?_) 2
    rw [lintegral_finsetSum' S (f := fun j x ↦ ∑ l ∈ S.filter (fun l ↦ j ≤ l), a j x * a l x)
      (fun j hj ↦ Finset.aemeasurable_fun_sum _ fun l hl ↦
        (hmeas j hj).mul (hmeas l (Finset.mem_filter.1 hl).1))]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact lintegral_finsetSum' _ (f := fun l x ↦ a j x * a l x) (fun l hl ↦
      (hmeas j hj).mul (hmeas l (Finset.mem_filter.1 hl).1))
  refine hlint_sum.trans ?_
  have hpow_mul : ∀ {j l : ℕ}, j ≤ l → ∀ β : ℝ,
      ((2 : ℝ) ^ j) ^ β * ((2 : ℝ) ^ l) ^ (-β) = ((2 : ℝ) ^ (-β)) ^ (l - j) := fun {j l} hjl β ↦ by
    rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_natCast (2 : ℝ) l,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_add two_pos, ← Real.rpow_natCast ((2 : ℝ) ^ (-β)) (l - j),
      ← Real.rpow_mul zero_le_two]
    congr 1
    rw [Nat.cast_sub hjl]
    ring
  rcases lt_or_gt_of_ne hα with hα_neg | hα_pos
  · -- `α < 0`: bound `a l` in `L^∞` and integrate `a j`.
    have hr_eq : r = (2 : ℝ) ^ α := by
      simp only [r, abs_of_neg hα_neg, neg_neg]
    have hpair : ∀ j ∈ S, ∀ l ∈ S.filter (fun l ↦ j ≤ l),
        ∫⁻ x, a j x * a l x ∂volume ≤
          ENNReal.ofReal (M * r ^ (l - j) * c j) := fun j hj l hl ↦ by
      have hlS : l ∈ S := (Finset.mem_filter.1 hl).1
      have hjl : j ≤ l := (Finset.mem_filter.1 hl).2
      calc ∫⁻ x, a j x * a l x ∂volume
          ≤ ∫⁻ x, a j x * ENNReal.ofReal (M * ((2 : ℝ) ^ l) ^ α) ∂volume :=
            lintegral_mono_ae ((hinf l hlS).mono fun x hx ↦ mul_le_mul_right hx _)
        _ = ENNReal.ofReal (M * ((2 : ℝ) ^ l) ^ α) * ∫⁻ x, a j x ∂volume := by
            rw [lintegral_mul_const'' _ (hmeas j hj), mul_comm]
        _ ≤ ENNReal.ofReal (M * ((2 : ℝ) ^ l) ^ α) *
              ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-α) * c j) :=
            mul_le_mul_right (hl1 j hj) _
        _ = ENNReal.ofReal (M * r ^ (l - j) * c j) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have h1 := hpow_mul hjl (-α)
            rw [neg_neg, ← hr_eq] at h1
            calc M * ((2 : ℝ) ^ l) ^ α * (((2 : ℝ) ^ j) ^ (-α) * c j)
                = M * (((2 : ℝ) ^ j) ^ (-α) * ((2 : ℝ) ^ l) ^ α) * c j := by ring
              _ = M * r ^ (l - j) * c j := by rw [h1]
    have hSmax : ∃ K, ∀ l ∈ S, l < K := ⟨S.sup id + 1, fun l hl ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hl)⟩
    obtain ⟨K, hK⟩ := hSmax
    calc 2 * ∑ j ∈ S, ∑ l ∈ S.filter (fun l ↦ j ≤ l), ∫⁻ x, a j x * a l x ∂volume
        ≤ 2 * ∑ j ∈ S, ∑ l ∈ S.filter (fun l ↦ j ≤ l),
            ENNReal.ofReal (M * r ^ (l - j) * c j) := by
          refine mul_le_mul_right (Finset.sum_le_sum fun j hj ↦
            Finset.sum_le_sum fun l hl ↦ hpair j hj l hl) 2
      _ = ENNReal.ofReal (2 * ∑ j ∈ S, ∑ l ∈ S.filter (fun l ↦ j ≤ l),
            M * r ^ (l - j) * c j) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
            ENNReal.ofReal_sum_of_nonneg (fun j hj ↦ Finset.sum_nonneg fun l _ ↦
              mul_nonneg (mul_nonneg hM (pow_nonneg hr0 _)) (hc j hj))]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦
            (ENNReal.ofReal_sum_of_nonneg (fun l _ ↦
              mul_nonneg (mul_nonneg hM (pow_nonneg hr0 _)) (hc j hj))).symm
      _ ≤ ENNReal.ofReal (2 * (1 - r)⁻¹ * M * ∑ j ∈ S, c j) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hrew : 2 * (1 - r)⁻¹ * M * ∑ j ∈ S, c j =
              2 * ∑ j ∈ S, (1 - r)⁻¹ * (M * c j) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
          rw [hrew]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) zero_le_two
          have hfac : ∑ l ∈ S.filter (fun l ↦ j ≤ l), M * r ^ (l - j) * c j =
              (∑ l ∈ S.filter (fun l ↦ j ≤ l), r ^ (l - j)) * (M * c j) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ ↦ by ring
          rw [hfac]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hM (hc j hj))
          have himg : ∑ l ∈ S.filter (fun l ↦ j ≤ l), r ^ (l - j) =
              ∑ m ∈ (S.filter (fun l ↦ j ≤ l)).image (fun l ↦ l - j), r ^ m := by
            rw [Finset.sum_image]
            intro l₁ hl₁ l₂ hl₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hl₁ hl₂
            dsimp only at heq
            omega
          rw [himg]
          refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range K) ?_
            (fun m _ _ ↦ pow_nonneg hr0 m)).trans (sum_pow_range_le_inv_one_sub hr0 hr1 K)
          intro m hm
          rcases Finset.mem_image.1 hm with ⟨l, hl, rfl⟩
          rw [Finset.mem_filter] at hl
          rw [Finset.mem_range]
          have := hK l hl.1; omega
  · -- `0 < α`: bound `a j` in `L^∞` and integrate `a l`.
    have hr_eq : r = (2 : ℝ) ^ (-α) := by simp only [r, abs_of_pos hα_pos]
    have hpair : ∀ j ∈ S, ∀ l ∈ S.filter (fun l ↦ j ≤ l),
        ∫⁻ x, a j x * a l x ∂volume ≤
          ENNReal.ofReal (M * r ^ (l - j) * c l) := fun j hj l hl ↦ by
      have hlS : l ∈ S := (Finset.mem_filter.1 hl).1
      have hjl : j ≤ l := (Finset.mem_filter.1 hl).2
      calc ∫⁻ x, a j x * a l x ∂volume
          ≤ ∫⁻ x, ENNReal.ofReal (M * ((2 : ℝ) ^ j) ^ α) * a l x ∂volume :=
            lintegral_mono_ae ((hinf j hj).mono fun x hx ↦ mul_le_mul_left hx _)
        _ = ENNReal.ofReal (M * ((2 : ℝ) ^ j) ^ α) * ∫⁻ x, a l x ∂volume :=
            lintegral_const_mul'' _ (hmeas l hlS)
        _ ≤ ENNReal.ofReal (M * ((2 : ℝ) ^ j) ^ α) *
              ENNReal.ofReal (((2 : ℝ) ^ l) ^ (-α) * c l) :=
            mul_le_mul_right (hl1 l hlS) _
        _ = ENNReal.ofReal (M * r ^ (l - j) * c l) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have h1 := hpow_mul hjl α
            rw [← hr_eq] at h1
            calc M * ((2 : ℝ) ^ j) ^ α * (((2 : ℝ) ^ l) ^ (-α) * c l)
                = M * (((2 : ℝ) ^ j) ^ α * ((2 : ℝ) ^ l) ^ (-α)) * c l := by ring
              _ = M * r ^ (l - j) * c l := by rw [h1]
    have hSmax : ∃ K, ∀ l ∈ S, l < K := ⟨S.sup id + 1, fun l hl ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hl)⟩
    obtain ⟨K, hK⟩ := hSmax
    calc 2 * ∑ j ∈ S, ∑ l ∈ S.filter (fun l ↦ j ≤ l), ∫⁻ x, a j x * a l x ∂volume
        ≤ 2 * ∑ j ∈ S, ∑ l ∈ S.filter (fun l ↦ j ≤ l),
            ENNReal.ofReal (M * r ^ (l - j) * c l) := by
          refine mul_le_mul_right (Finset.sum_le_sum fun j hj ↦
            Finset.sum_le_sum fun l hl ↦ hpair j hj l hl) 2
      _ = ENNReal.ofReal (2 * ∑ j ∈ S, ∑ l ∈ S.filter (fun l ↦ j ≤ l),
            M * r ^ (l - j) * c l) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
            ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ Finset.sum_nonneg fun l hl ↦
              mul_nonneg (mul_nonneg hM (pow_nonneg hr0 _)) (hc l (Finset.mem_filter.1 hl).1))]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦
            (ENNReal.ofReal_sum_of_nonneg (fun l hl ↦
              mul_nonneg (mul_nonneg hM (pow_nonneg hr0 _)) (hc l (Finset.mem_filter.1 hl).1))).symm
      _ ≤ ENNReal.ofReal (2 * (1 - r)⁻¹ * M * ∑ l ∈ S, c l) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hswap : ∑ j ∈ S, ∑ l ∈ S.filter (fun l ↦ j ≤ l), M * r ^ (l - j) * c l =
              ∑ l ∈ S, (∑ j ∈ S.filter (fun j ↦ j ≤ l), r ^ (l - j)) * (M * c l) := by
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
          have hrew : 2 * (1 - r)⁻¹ * M * ∑ l ∈ S, c l =
              2 * ∑ l ∈ S, (1 - r)⁻¹ * (M * c l) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
          rw [hswap, hrew]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl ↦ ?_) zero_le_two
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hM (hc l hl))
          have himg : ∑ j ∈ S.filter (fun j ↦ j ≤ l), r ^ (l - j) =
              ∑ m ∈ (S.filter (fun j ↦ j ≤ l)).image (fun j ↦ l - j), r ^ m := by
            rw [Finset.sum_image]
            intro j₁ hj₁ j₂ hj₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
            dsimp only at heq
            omega
          rw [himg]
          refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range K) ?_
            (fun m _ _ ↦ pow_nonneg hr0 m)).trans (sum_pow_range_le_inv_one_sub hr0 hr1 K)
          intro m hm
          rcases Finset.mem_image.1 hm with ⟨j, hj, rfl⟩
          rw [Finset.mem_filter] at hj
          rw [Finset.mem_range]
          have := hK l hl; omega

/-! ### `s = 1` machinery: classical derivative identification and inverse-gradient multiplier -/

/-- For `F ∈ H¹(ℝⁿ, ℂ)` represented a.e. by a `C¹` function `f`, the `L²` inclusion of
`besselLineDerivCLM 1 v F` agrees a.e. with `fderiv ℝ f · v`. -/
theorem ae_eq_fderiv_besselLineDerivCLM {n : ℕ}
    (F : H^{1}(CoordinateSpace n, ℂ)) {f : CoordinateSpace n → ℂ}
    (hf : ContDiff ℝ 1 f)
    (hf_ae : ((BesselPotentialSpace.inclusion zero_le_one F).toLp :
        CoordinateSpace n → ℂ) =ᵐ[volume] f)
    (v : CoordinateSpace n) :
    ((BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1 - 1)
        (BesselPotentialSpace.besselLineDerivCLM 1 v F)).toLp : CoordinateSpace n → ℂ) =ᵐ[volume]
      fun x ↦ fderiv ℝ f x v := by
  set uF : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    (BesselPotentialSpace.inclusion zero_le_one F).toLp
  set dF : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1 - 1)
      (BesselPotentialSpace.besselLineDerivCLM 1 v F)).toLp
  have htoD_inc : ∀ {r : ℝ} (hr : 0 ≤ r) (U : H^{r}(CoordinateSpace n, ℂ)),
      Lp.toTemperedDistribution (BesselPotentialSpace.inclusion hr U).toLp = U.toDistr := by
    intro r hr U
    have hb := (BesselPotentialSpace.inclusion hr U).bessel_toDistr_eq_toLp
    rw [besselPotential_zero, ContinuousLinearMap.id_apply,
      BesselPotentialSpace.toDistr_inclusion] at hb
    exact hb.symm
  have hdistr : ∂_{v} (Lp.toTemperedDistribution uF) = Lp.toTemperedDistribution dF := by
    rw [htoD_inc zero_le_one F, htoD_inc (by linarith) _,
      BesselPotentialSpace.toDistr_besselLineDerivCLM]
  have hweak_uF : HasWeakLineDerivOn (volume : Measure (CoordinateSpace n)) ⊤ uF dF v :=
    hasWeakLineDerivOn_of_lineDerivOp_toTemperedDistribution_eq hdistr
  have hweak_f : HasWeakLineDerivOn (volume : Measure (CoordinateSpace n)) ⊤ f dF v := by
    refine hweak_uF.congr_ae ?_
    rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
    exact hf_ae
  have hcont_df : Continuous fun x ↦ fderiv ℝ f x v :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hline_eq : (fun x ↦ lineDeriv ℝ f x v) = fun x ↦ fderiv ℝ f x v := by
    ext x
    exact (hf.differentiable one_ne_zero x).lineDeriv_eq_fderiv
  have hres := hweak_f.ae_eq_lineDeriv
    (by rw [hline_eq]; exact hcont_df.locallyIntegrable.locallyIntegrableOn _)
    (fun x _ ↦ (hf.differentiable one_ne_zero x).lineDifferentiableAt)
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ, hline_eq] at hres
  exact hres

/-- Raw frequency multiplier `ψ₁(η) · ηₗ / (π i ‖η‖²)` for recovering `2^{j+1} Δ_{j+1} u` from
the coordinate derivatives `∂ₗ u`. -/
def kpDerivMulFun (n : ℕ) (l : Fin n) (η : CoordinateSpace n) : ℂ :=
  if η = 0 then 0
  else dyadicSymbol (unitDyadicBump n) 1 η *
    ((η l : ℂ) / ((π : ℂ) * Complex.I * ((‖η‖ ^ 2 : ℝ) : ℂ)))

theorem kpDerivMulFun_eq_zero_of_norm_le {n : ℕ} (l : Fin n) {η : CoordinateSpace n}
    (hη : ‖η‖ ≤ 1 / 2) : kpDerivMulFun n l η = 0 := by
  unfold kpDerivMulFun
  split_ifs with h0
  · rfl
  · have hψ : dyadicSymbol (unitDyadicBump n) 1 η = 0 := by
      have hurIn : (unitDyadicBump n).rIn = 1 / 2 := rfl
      have hz := (unitDyadicBump n).inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le
        (j := 0) (ξ := η) (by rw [pow_zero, one_mul, hurIn]; exact hη)
      rw [dyadicSymbol_apply, hz, Complex.ofReal_zero]
    rw [hψ, zero_mul]

theorem kpDerivMulFun_eq_zero_of_le_norm {n : ℕ} (l : Fin n) {η : CoordinateSpace n}
    (hη : 2 ≤ ‖η‖) : kpDerivMulFun n l η = 0 := by
  unfold kpDerivMulFun
  split_ifs with h0
  · rfl
  · have hψ : dyadicSymbol (unitDyadicBump n) 1 η = 0 := by
      have hurOut : (unitDyadicBump n).rOut = 1 := rfl
      have hz := (unitDyadicBump n).inhomogeneousLittlewoodPaley_eq_zero_of_le_norm
        (j := 1) (ξ := η) (by rw [pow_one, hurOut, mul_one]; exact hη)
      rw [dyadicSymbol_apply, hz, Complex.ofReal_zero]
    rw [hψ, zero_mul]

theorem hasCompactSupport_kpDerivMulFun (n : ℕ) (l : Fin n) :
    HasCompactSupport (kpDerivMulFun n l) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : CoordinateSpace n) 2) fun η hη ↦ ?_
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  push Not at hlt
  exact hη (kpDerivMulFun_eq_zero_of_le_norm l hlt.le)

theorem contDiff_kpDerivMulFun (n : ℕ) (l : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (kpDerivMulFun n l) := by
  rw [contDiff_iff_contDiffAt]
  intro η
  by_cases hη : ‖η‖ < 1 / 2
  · refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
    have hmem : ball (0 : CoordinateSpace n) (1 / 2) ∈ nhds η :=
      isOpen_ball.mem_nhds (by simpa [mem_ball_zero_iff] using hη)
    filter_upwards [hmem] with ξ hξ
    exact kpDerivMulFun_eq_zero_of_norm_le l (mem_ball_zero_iff.1 hξ).le
  · push Not at hη
    have hη_ne : η ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hη; linarith
    have hopen : IsOpen ({(0 : CoordinateSpace n)}ᶜ) := isOpen_compl_singleton
    have hnhds : ({(0 : CoordinateSpace n)}ᶜ) ∈ nhds η := hopen.mem_nhds hη_ne
    have hcd_num : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : CoordinateSpace n ↦ (ξ l : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff
    have hcd_den : ContDiff ℝ (⊤ : ℕ∞)
        (fun ξ : CoordinateSpace n ↦ (π : ℂ) * Complex.I * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ))
    have hden_ne : (π : ℂ) * Complex.I * ((‖η‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
        Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hη_ne)))
    have hcd_at : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun ξ : CoordinateSpace n ↦
          dyadicSymbol (unitDyadicBump n) 1 ξ *
            ((ξ l : ℂ) * ((π : ℂ) * Complex.I * ((‖ξ‖ ^ 2 : ℝ) : ℂ))⁻¹)) η :=
      ((dyadicSymbol (unitDyadicBump n) 1).smooth ⊤).contDiffAt.mul
        (hcd_num.contDiffAt.mul (hcd_den.contDiffAt.inv hden_ne))
    refine hcd_at.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with ξ hξ
    simp [kpDerivMulFun, Set.mem_compl_singleton_iff.1 hξ, div_eq_mul_inv]

/-- Smooth compactly supported Schwartz multiplier for `kpDerivMulFun n l`. -/
def kpDerivMul (n : ℕ) (l : Fin n) : 𝓢(CoordinateSpace n, ℂ) :=
  (hasCompactSupport_kpDerivMulFun n l).toSchwartzMap (contDiff_kpDerivMulFun n l)

@[simp]
theorem kpDerivMul_apply (n : ℕ) (l : Fin n) (η : CoordinateSpace n) :
    kpDerivMul n l η = kpDerivMulFun n l η :=
  HasCompactSupport.toSchwartzMap_toFun _ _ η

/-- Dyadic dilation `ζ ↦ kpDerivMul n l (2^{-j} ζ)` as a Schwartz function. -/
def kpDerivMulDil (n j : ℕ) (l : Fin n) : 𝓢(CoordinateSpace n, ℂ) :=
  (HasCompactSupport.of_support_subset_isCompact
    (f := fun ζ : CoordinateSpace n ↦ kpDerivMul n l (((2 : ℝ) ^ j)⁻¹ • ζ))
    (isCompact_closedBall (0 : CoordinateSpace n) (2 ^ (j + 1))) fun ζ hζ ↦ by
      rw [mem_closedBall_zero_iff]
      by_contra hlt
      push Not at hlt
      apply hζ
      dsimp only
      rw [kpDerivMul_apply]
      refine kpDerivMulFun_eq_zero_of_le_norm l ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div,
        le_div_iff₀ (by positivity)]
      linarith [pow_succ' (2 : ℝ) j]).toSchwartzMap
    (((kpDerivMul n l).smooth ⊤).comp (contDiff_id.const_smul (((2 : ℝ) ^ j)⁻¹)))

@[simp]
theorem kpDerivMulDil_apply (n j : ℕ) (l : Fin n) (ζ : CoordinateSpace n) :
    kpDerivMulDil n j l ζ = kpDerivMul n l (((2 : ℝ) ^ j)⁻¹ • ζ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ζ

/-- Pointwise a.e. maximal majorant for `Lp.fourierMultiplierCLM (kpDerivMulDil n j l)`,
uniformly in the dyadic scale `j`. -/
theorem exists_ae_enorm_kpDerivMulDil_le_maximalFunction (n : ℕ) (l : Fin n) :
    ∃ C : ℝ≥0, ∀ (j : ℕ) (v : Lp ℂ 2 (volume : Measure (CoordinateSpace n))),
      ∀ᵐ x, ‖Lp.fourierMultiplierCLM ℂ ((kpDerivMulDil n j l).toLp ∞ volume) v x‖ₑ ≤
        (C : ℝ≥0∞) * maximalFunction volume (v : CoordinateSpace n → ℂ) x := by
  set K : 𝓢(CoordinateSpace n, ℂ) := 𝓕⁻ (kpDerivMul n l)
  set C₀ : ℝ := (2 : ℝ) ^ (n + 1) *
    (SchwartzMap.seminorm ℝ 0 0 K + SchwartzMap.seminorm ℝ (n + 1) 0 K)
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hK_dec : ∀ w : CoordinateSpace n,
      ‖K w‖ ≤ C₀ * ((1 + ‖w‖) ^ (n + 1))⁻¹ := fun w ↦ by
    have hpos : 0 < (1 + ‖w‖) ^ (n + 1) := by positivity
    rw [le_mul_inv_iff₀ hpos, mul_comm]
    have hpow : (1 + ‖w‖) ^ (n + 1) ≤ (2 : ℝ) ^ (n + 1) * (1 + ‖w‖ ^ (n + 1)) := by
      have h1 : 1 + ‖w‖ ≤ 2 * max 1 ‖w‖ := by
        linarith [le_max_left (1 : ℝ) ‖w‖, le_max_right (1 : ℝ) ‖w‖]
      have h2 : (max (1 : ℝ) ‖w‖) ^ (n + 1) ≤ 1 + ‖w‖ ^ (n + 1) := by
        rcases le_total 1 ‖w‖ with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg w) (n + 1)]
      calc (1 + ‖w‖) ^ (n + 1)
          ≤ (2 * max 1 ‖w‖) ^ (n + 1) := pow_le_pow_left₀ (by positivity) h1 (n + 1)
        _ = (2 : ℝ) ^ (n + 1) * (max 1 ‖w‖) ^ (n + 1) := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ (n + 1) * (1 + ‖w‖ ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    have hs0 : ‖K w‖ ≤ SchwartzMap.seminorm ℝ 0 0 K := by
      simpa using SchwartzMap.le_seminorm ℝ 0 0 K w
    have hsn : ‖w‖ ^ (n + 1) * ‖K w‖ ≤ SchwartzMap.seminorm ℝ (n + 1) 0 K := by
      simpa using SchwartzMap.le_seminorm ℝ (n + 1) 0 K w
    calc (1 + ‖w‖) ^ (n + 1) * ‖K w‖
        ≤ (2 : ℝ) ^ (n + 1) * (1 + ‖w‖ ^ (n + 1)) * ‖K w‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = (2 : ℝ) ^ (n + 1) * (‖K w‖ + ‖w‖ ^ (n + 1) * ‖K w‖) := by ring
      _ ≤ (2 : ℝ) ^ (n + 1) *
            (SchwartzMap.seminorm ℝ 0 0 K + SchwartzMap.seminorm ℝ (n + 1) 0 K) :=
          mul_le_mul_of_nonneg_left (add_le_add hs0 hsn) (by positivity)
  set vol1 : ℝ := volume.real (ball (0 : CoordinateSpace n) 1)
  have hvol1_eq : volume (ball (0 : CoordinateSpace n) 1) = ENNReal.ofReal vol1 :=
    (ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume)).ne).symm
  refine ⟨Real.toNNReal (C₀ * (2 : ℝ) ^ (n + 2) * vol1), fun j v ↦ ?_⟩
  have hscale : ∀ z, 𝓕⁻ (kpDerivMulDil n j l) z =
      ((2 : ℝ) ^ j) ^ n • K ((2 : ℝ) ^ j • z) := fun z ↦ by
    have hfun : (kpDerivMulDil n j l : CoordinateSpace n → ℂ) =
        fun ζ ↦ (kpDerivMul n l : CoordinateSpace n → ℂ) (((2 : ℝ) ^ j)⁻¹ • ζ) := by
      ext ζ; exact kpDerivMulDil_apply n j l ζ
    rw [congrFun (SchwartzMap.fourierInv_coe _) z, hfun, fourierInv_comp_smul,
      finrank_euclideanSpace_fin, abs_of_pos (by positivity), inv_pow, inv_inv, inv_inv,
      ← congrFun (SchwartzMap.fourierInv_coe (kpDerivMul n l)) _]
  filter_upwards [(kpDerivMulDil n j l).coeFn_fourierMultiplierCLM_toLp v] with x hx
  rw [hx]
  have h1 : ‖∫ y, 𝓕⁻ (kpDerivMulDil n j l) (x - y) • v y‖ₑ ≤
      ENNReal.ofReal (C₀ * ((2 : ℝ) ^ j) ^ n) *
        ∫⁻ y, ENNReal.ofReal (((1 + ‖x - y‖ / ((2 : ℝ) ^ j)⁻¹) ^ (n + 1))⁻¹) *
          ‖v y‖ₑ ∂volume := by
    calc ‖∫ y, 𝓕⁻ (kpDerivMulDil n j l) (x - y) • v y‖ₑ
        ≤ ∫⁻ y, ‖𝓕⁻ (kpDerivMulDil n j l) (x - y) • v y‖ₑ ∂volume :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ y, ENNReal.ofReal (C₀ * ((2 : ℝ) ^ j) ^ n) *
            (ENNReal.ofReal (((1 + ‖x - y‖ / ((2 : ℝ) ^ j)⁻¹) ^ (n + 1))⁻¹) *
              ‖v y‖ₑ) ∂volume := by
          refine lintegral_mono fun y ↦ ?_
          rw [eNorm_smul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul_left ?_ _
          rw [← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hscale (x - y), norm_smul, Real.norm_of_nonneg (by positivity)]
          have hdec := hK_dec ((2 : ℝ) ^ j • (x - y))
          rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hdec
          calc ((2 : ℝ) ^ j) ^ n * ‖K ((2 : ℝ) ^ j • (x - y))‖
              ≤ ((2 : ℝ) ^ j) ^ n * (C₀ * ((1 + (2 : ℝ) ^ j * ‖x - y‖) ^ (n + 1))⁻¹) :=
                mul_le_mul_of_nonneg_left hdec (by positivity)
            _ = C₀ * ((2 : ℝ) ^ j) ^ n *
                  ((1 + ‖x - y‖ / ((2 : ℝ) ^ j)⁻¹) ^ (n + 1))⁻¹ := by
                rw [div_inv_eq_mul, mul_comm ‖x - y‖]; ring
      _ = ENNReal.ofReal (C₀ * ((2 : ℝ) ^ j) ^ n) *
            ∫⁻ y, ENNReal.ofReal (((1 + ‖x - y‖ / ((2 : ℝ) ^ j)⁻¹) ^ (n + 1))⁻¹) *
              ‖v y‖ₑ ∂volume := lintegral_const_mul' _ _ (by simp)
  refine h1.trans ?_
  have hmax := lintegral_inv_one_add_norm_div_pow_mul_le_maximalFunction
    (R := ((2 : ℝ) ^ j)⁻¹) (by positivity) (v : CoordinateSpace n → ℂ) x
  have h2 := mul_le_mul_right hmax (ENNReal.ofReal (C₀ * ((2 : ℝ) ^ j) ^ n))
  refine h2.trans_eq ?_
  rw [hvol1_eq, ENNReal.ofNNReal_toNNReal]
  have h2pow : (2 : ℝ≥0∞) ^ (n + 2) = ENNReal.ofReal ((2 : ℝ) ^ (n + 2)) := by
    rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  rw [h2pow]
  have hvol1_nn : 0 ≤ vol1 := ENNReal.toReal_nonneg
  have hcoeff : ENNReal.ofReal (C₀ * ((2 : ℝ) ^ j) ^ n) *
      (ENNReal.ofReal ((2 : ℝ) ^ (n + 2)) * ENNReal.ofReal ((((2 : ℝ) ^ j)⁻¹) ^ n) *
        ENNReal.ofReal vol1) =
      ENNReal.ofReal (C₀ * (2 : ℝ) ^ (n + 2) * vol1) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [inv_pow]
    have hne : ((2 : ℝ) ^ j) ^ n ≠ 0 := by positivity
    field_simp
  calc ENNReal.ofReal (C₀ * ((2 : ℝ) ^ j) ^ n) *
        (ENNReal.ofReal ((2 : ℝ) ^ (n + 2)) * ENNReal.ofReal ((((2 : ℝ) ^ j)⁻¹) ^ n) *
          ENNReal.ofReal vol1 * maximalFunction volume (v : CoordinateSpace n → ℂ) x)
      = (ENNReal.ofReal (C₀ * ((2 : ℝ) ^ j) ^ n) *
          (ENNReal.ofReal ((2 : ℝ) ^ (n + 2)) * ENNReal.ofReal ((((2 : ℝ) ^ j)⁻¹) ^ n) *
            ENNReal.ofReal vol1)) * maximalFunction volume (v : CoordinateSpace n → ℂ) x := by ring
    _ = ENNReal.ofReal (C₀ * (2 : ℝ) ^ (n + 2) * vol1) *
          maximalFunction volume (v : CoordinateSpace n → ℂ) x := by rw [hcoeff]

private theorem kpSymbol_enlarged_mul (n j : ℕ) (ζ : CoordinateSpace n) :
    (dyadicSymbol (unitDyadicBump n) j ζ + dyadicSymbol (unitDyadicBump n) (j + 1) ζ +
        dyadicSymbol (unitDyadicBump n) (j + 2) ζ) *
      dyadicSymbol (unitDyadicBump n) (j + 1) ζ =
      dyadicSymbol (unitDyadicBump n) (j + 1) ζ := by
  have hdisj : ∀ a b : ℕ, a + 2 ≤ b → ∀ ξ : CoordinateSpace n,
      (unitDyadicBump n).inhomogeneousLittlewoodPaley a ξ *
        (unitDyadicBump n).inhomogeneousLittlewoodPaley b ξ = 0 := by
    intro a b hab ξ
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_one.2 (by omega : 0 < b)
    rcases le_or_gt ‖ξ‖ ((2 : ℝ) ^ b' * (unitDyadicBump n).rIn) with hξ | hξ
    · rw [(unitDyadicBump n).inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le hξ, mul_zero]
    · refine mul_eq_zero_of_left
        ((unitDyadicBump n).inhomogeneousLittlewoodPaley_eq_zero_of_le_norm ?_) _
      refine le_trans ?_ hξ.le
      have hurIn : (unitDyadicBump n).rIn = 1 / 2 := rfl
      have hurOut : (unitDyadicBump n).rOut = 1 := rfl
      rw [hurOut, hurIn, mul_one]
      have hpow : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (b' - 1) :=
        pow_le_pow_right₀ one_le_two (by omega)
      have h2 : (2 : ℝ) ^ b' * (1 / 2) = (2 : ℝ) ^ (b' - 1) := by
        cases b' with
        | zero => omega
        | succ k => rw [Nat.add_sub_cancel, pow_succ]; ring
      rw [h2]; exact hpow
  have h := (unitDyadicBump n).enlargedLittlewoodPaley_mul_inhomogeneousLittlewoodPaley
    hdisj (j + 1) ζ
  have hset : Finset.Ico (j + 1 + 1 - 2) (j + 1 + 2) = {j, j + 1, j + 2} := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [ContDiffBump.enlargedLittlewoodPaley_apply, hset] at h
  have hsum_eq : ∑ k ∈ ({j, j + 1, j + 2} : Finset ℕ),
      (unitDyadicBump n).inhomogeneousLittlewoodPaley k ζ =
      (unitDyadicBump n).inhomogeneousLittlewoodPaley j ζ +
        (unitDyadicBump n).inhomogeneousLittlewoodPaley (j + 1) ζ +
        (unitDyadicBump n).inhomogeneousLittlewoodPaley (j + 2) ζ := by
    simp [Finset.sum_insert, add_assoc]
  rw [hsum_eq] at h
  simp only [dyadicSymbol_apply]
  exact_mod_cast h

private theorem kpDerivMul_pointwise_id (n j : ℕ) (ζ : CoordinateSpace n) :
    (((2 : ℝ) ^ (j + 1) : ℂ)) * dyadicSymbol (unitDyadicBump n) (j + 1) ζ =
      ∑ l : Fin n, kpDerivMulDil n j l ζ *
        (dyadicSymbol (unitDyadicBump n) j ζ + dyadicSymbol (unitDyadicBump n) (j + 1) ζ +
          dyadicSymbol (unitDyadicBump n) (j + 2) ζ) *
        (2 * π * Complex.I * (ζ l : ℂ)) := by
  set η : CoordinateSpace n := ((2 : ℝ) ^ j)⁻¹ • ζ
  have hψ_eq : dyadicSymbol (unitDyadicBump n) 1 η =
      dyadicSymbol (unitDyadicBump n) (j + 1) ζ := by
    rw [dyadicSymbol_apply, dyadicSymbol_apply,
      (unitDyadicBump n).inhomogeneousLittlewoodPaley_succ_apply_eq_one_apply j ζ]
  by_cases hψ0 : dyadicSymbol (unitDyadicBump n) (j + 1) ζ = 0
  · rw [hψ0, mul_zero]
    symm
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [kpDerivMulDil_apply, kpDerivMul_apply]
    change kpDerivMulFun n l η * _ * _ = 0
    rw [kpDerivMulFun]
    split_ifs with hη0
    · simp
    · rw [hψ_eq, hψ0]; simp
  · have hη_ne : η ≠ 0 := by
      intro h0
      apply hψ0
      rw [← hψ_eq, h0, dyadicSymbol_apply]
      have hurIn : (unitDyadicBump n).rIn = 1 / 2 := rfl
      have hz := (unitDyadicBump n).inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le
        (j := 0) (ξ := 0)
        (by rw [norm_zero, pow_zero, one_mul, hurIn]; positivity)
      rw [hz, Complex.ofReal_zero]
    have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hζ_eq : ∀ l : Fin n, (ζ l : ℂ) = ((2 : ℝ) ^ j : ℂ) * (η l : ℂ) := fun l ↦ by
      have h : ζ l = (2 : ℝ) ^ j * η l := by
        simp only [η, PiLp.smul_apply, smul_eq_mul]
        have h2ne : (2 : ℝ) ^ j ≠ 0 := by positivity
        field_simp
      exact_mod_cast h
    have hsum_sq : ∑ l : Fin n, ((η l : ℂ) * (η l : ℂ)) = ((‖η‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq]
      push_cast
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs, sq, Complex.ofReal_mul]
    have heval : ∀ l : Fin n,
        kpDerivMulDil n j l ζ *
          (dyadicSymbol (unitDyadicBump n) j ζ + dyadicSymbol (unitDyadicBump n) (j + 1) ζ +
            dyadicSymbol (unitDyadicBump n) (j + 2) ζ) *
          (2 * π * Complex.I * (ζ l : ℂ)) =
        dyadicSymbol (unitDyadicBump n) (j + 1) ζ *
          ((2 * π * Complex.I * ((2 : ℝ) ^ j : ℂ)) /
            ((π : ℂ) * Complex.I * ((‖η‖ ^ 2 : ℝ) : ℂ))) *
          ((η l : ℂ) * (η l : ℂ)) := fun l ↦ by
      rw [kpDerivMulDil_apply, kpDerivMul_apply]
      change kpDerivMulFun n l η * _ * _ = _
      rw [kpDerivMulFun, hψ_eq, hζ_eq l]
      simp only [hη_ne, ↓reduceIte]
      have hmul : dyadicSymbol (unitDyadicBump n) (j + 1) ζ *
          ((η l : ℂ) / ((π : ℂ) * Complex.I * ((‖η‖ ^ 2 : ℝ) : ℂ))) *
          (dyadicSymbol (unitDyadicBump n) j ζ + dyadicSymbol (unitDyadicBump n) (j + 1) ζ +
            dyadicSymbol (unitDyadicBump n) (j + 2) ζ) =
          ((dyadicSymbol (unitDyadicBump n) j ζ + dyadicSymbol (unitDyadicBump n) (j + 1) ζ +
            dyadicSymbol (unitDyadicBump n) (j + 2) ζ) *
            dyadicSymbol (unitDyadicBump n) (j + 1) ζ) *
          ((η l : ℂ) / ((π : ℂ) * Complex.I * ((‖η‖ ^ 2 : ℝ) : ℂ))) := by ring
      rw [hmul, kpSymbol_enlarged_mul n j ζ]
      ring
    simp_rw [heval, ← Finset.mul_sum, hsum_sq]
    rw [pow_succ']
    have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hη_n : (‖η‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hη_ne)
    push_cast
    field_simp [hpi_ne, hI_ne, hη_n]

/-- Exact dyadic derivative identity in `L²`:
`2^{j+1} • Δ_{j+1} uF = ∑_l T_{kpDerivMulDil n j l} (Δ_j dF_l + Δ_{j+1} dF_l + Δ_{j+2} dF_l)`
for any `F ∈ H¹(ℝⁿ, ℂ)`. -/
theorem two_pow_smul_kpDelta_succ_eq_sum {n : ℕ} (F : H^{1}(CoordinateSpace n, ℂ)) (j : ℕ) :
    (((2 : ℝ) ^ (j + 1) : ℂ)) •
        dyadicBlock (unitDyadicBump n) (j + 1)
          (BesselPotentialSpace.inclusion zero_le_one F).toLp =
      ∑ l : Fin n,
        Lp.fourierMultiplierCLM ℂ ((kpDerivMulDil n j l).toLp ∞ volume)
          (dyadicBlock (unitDyadicBump n) j
              (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1 - 1)
                (BesselPotentialSpace.besselLineDerivCLM 1
                  (EuclideanSpace.single l 1) F)).toLp +
            dyadicBlock (unitDyadicBump n) (j + 1)
              (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1 - 1)
                (BesselPotentialSpace.besselLineDerivCLM 1
                  (EuclideanSpace.single l 1) F)).toLp +
            dyadicBlock (unitDyadicBump n) (j + 2)
              (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1 - 1)
                (BesselPotentialSpace.besselLineDerivCLM 1
                  (EuclideanSpace.single l 1) F)).toLp) := by
  set uF : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    (BesselPotentialSpace.inclusion zero_le_one F).toLp
  set dF : Fin n → Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := fun l ↦
    (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1 - 1)
      (BesselPotentialSpace.besselLineDerivCLM 1 (EuclideanSpace.single l 1) F)).toLp
  apply (Lp.fourierTransformₗᵢ (CoordinateSpace n) ℂ).injective
  rw [map_smul, map_sum]
  change (((2 : ℝ) ^ (j + 1) : ℂ)) • 𝓕 (dyadicBlock (unitDyadicBump n) (j + 1) uF) =
    ∑ l : Fin n, 𝓕 (Lp.fourierMultiplierCLM ℂ ((kpDerivMulDil n j l).toLp ∞ volume)
      (dyadicBlock (unitDyadicBump n) j (dF l) + dyadicBlock (unitDyadicBump n) (j + 1) (dF l) +
        dyadicBlock (unitDyadicBump n) (j + 2) (dF l)))
  have hf_add : ∀ x y : Lp ℂ 2 (volume : Measure (CoordinateSpace n)),
      𝓕 (x + y) = 𝓕 x + 𝓕 y := fun x y ↦ map_add (Lp.fourierTransformₗᵢ (CoordinateSpace n) ℂ) x y
  have hterm_fourier : ∀ l : Fin n,
      ((𝓕 (Lp.fourierMultiplierCLM ℂ ((kpDerivMulDil n j l).toLp ∞ volume)
        (dyadicBlock (unitDyadicBump n) j (dF l) +
          dyadicBlock (unitDyadicBump n) (j + 1) (dF l) +
          dyadicBlock (unitDyadicBump n) (j + 2) (dF l))) :
          Lp ℂ 2 (volume : Measure (CoordinateSpace n))) : CoordinateSpace n → ℂ) =ᵐ[volume]
      fun ζ ↦ kpDerivMulDil n j l ζ *
        (dyadicSymbol (unitDyadicBump n) j ζ + dyadicSymbol (unitDyadicBump n) (j + 1) ζ +
          dyadicSymbol (unitDyadicBump n) (j + 2) ζ) *
        (2 * π * Complex.I * (ζ l : ℂ)) *
        ((𝓕 uF : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) : CoordinateSpace n → ℂ) ζ := by
    intro l
    rw [Lp.fourier_fourierMultiplierCLM]
    filter_upwards [Lp.coeFn_lpSMul (r := 2) ((kpDerivMulDil n j l).toLp ∞ volume)
        (𝓕 (dyadicBlock (unitDyadicBump n) j (dF l) +
          dyadicBlock (unitDyadicBump n) (j + 1) (dF l) +
          dyadicBlock (unitDyadicBump n) (j + 2) (dF l))),
      (kpDerivMulDil n j l).coeFn_toLp ∞ (volume : Measure (CoordinateSpace n)),
      Lp.coeFn_add (𝓕 (dyadicBlock (unitDyadicBump n) j (dF l) +
          dyadicBlock (unitDyadicBump n) (j + 1) (dF l)))
        (𝓕 (dyadicBlock (unitDyadicBump n) (j + 2) (dF l))),
      Lp.coeFn_add (𝓕 (dyadicBlock (unitDyadicBump n) j (dF l)))
        (𝓕 (dyadicBlock (unitDyadicBump n) (j + 1) (dF l))),
      ae_fourier_dyadicBlock (unitDyadicBump n) j (dF l),
      ae_fourier_dyadicBlock (unitDyadicBump n) (j + 1) (dF l),
      ae_fourier_dyadicBlock (unitDyadicBump n) (j + 2) (dF l),
      BesselPotentialSpace.fourier_inclusion_besselLineDerivCLM_ae_eq le_rfl
        (EuclideanSpace.single l (1 : ℝ)) F]
      with ζ h1 h2 h3 h4 hd0 hd1 hd2 hder
    rw [h1, Pi.smul_apply', h2, smul_eq_mul, hf_add, h3, Pi.add_apply, hf_add, h4, Pi.add_apply,
      hd0, hd1, hd2]
    have hinner : ⟪ζ, EuclideanSpace.single l (1 : ℝ)⟫ = ζ l := by
      simp [EuclideanSpace.inner_single_right]
    rw [hder, hinner]
    simp only [smul_eq_mul, dyadicSymbol_apply]
    ring
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul (((2 : ℝ) ^ (j + 1) : ℂ))
      (𝓕 (dyadicBlock (unitDyadicBump n) (j + 1) uF)),
    ae_fourier_dyadicBlock (unitDyadicBump n) (j + 1) uF,
    Lp.coeFn_fun_finsetSum Finset.univ (fun l : Fin n ↦
      𝓕 (Lp.fourierMultiplierCLM ℂ ((kpDerivMulDil n j l).toLp ∞ volume)
        (dyadicBlock (unitDyadicBump n) j (dF l) +
          dyadicBlock (unitDyadicBump n) (j + 1) (dF l) +
          dyadicBlock (unitDyadicBump n) (j + 2) (dF l)))),
    ae_all_iff.2 hterm_fourier] with ζ hsmul hdel hsum hterms
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hdel, hsum]
  have hrhs : ∑ l : Fin n,
      ((𝓕 (Lp.fourierMultiplierCLM ℂ ((kpDerivMulDil n j l).toLp ∞ volume)
        (dyadicBlock (unitDyadicBump n) j (dF l) +
          dyadicBlock (unitDyadicBump n) (j + 1) (dF l) +
          dyadicBlock (unitDyadicBump n) (j + 2) (dF l))) :
          Lp ℂ 2 (volume : Measure (CoordinateSpace n))) : CoordinateSpace n → ℂ) ζ =
      (∑ l : Fin n, kpDerivMulDil n j l ζ *
        (dyadicSymbol (unitDyadicBump n) j ζ + dyadicSymbol (unitDyadicBump n) (j + 1) ζ +
          dyadicSymbol (unitDyadicBump n) (j + 2) ζ) *
        (2 * π * Complex.I * (ζ l : ℂ))) *
        ((𝓕 uF : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) : CoordinateSpace n → ℂ) ζ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ hterms l
  rw [hrhs, ← mul_assoc]
  congr 1
  rw [← dyadicSymbol_apply]
  exact kpDerivMul_pointwise_id n j ζ

/-! ### `L⁴` Fefferman–Stein + Littlewood–Paley square-function bound -/

/-- `L⁴` interpolation from `L²` and `L^∞`: `(eLpNorm u 4 volume)^4 ≤ ofReal (M² ‖u‖²)`. -/
theorem eLpNorm_four_rpow_four_le {n : ℕ}
    (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x, ‖u x‖ ≤ M) :
    (eLpNorm (u : CoordinateSpace n → ℂ) 4 volume) ^ (4 : ℝ) ≤
      ENNReal.ofReal (M ^ 2 * ‖u‖ ^ 2) := by
  have h40 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
  have h4t : (4 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞) := by simp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h40 h4t (Lp.aestronglyMeasurable u)]
  have htoR : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  rw [htoR, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (4 : ℝ) ≠ 0), ENNReal.rpow_one]
  calc ∫⁻ x, ‖u x‖ₑ ^ (4 : ℝ) ∂volume
      ≤ ∫⁻ x, ENNReal.ofReal (M ^ 2) * ‖u x‖ₑ ^ 2 ∂volume := by
        refine lintegral_mono_ae (hu.mono fun x hx ↦ ?_)
        have h4eq : ‖u x‖ₑ ^ (4 : ℝ) = ‖u x‖ₑ ^ 2 * ‖u x‖ₑ ^ 2 := by
          have : (4 : ℝ) = ((2 + 2 : ℕ) : ℝ) := by norm_num
          rw [this, ENNReal.rpow_natCast, pow_add]
        rw [h4eq]
        refine mul_le_mul_left ?_ _
        rw [ENNReal.ofReal_pow hM]
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hx
    _ = ENNReal.ofReal (M ^ 2) * ∫⁻ x, ‖u x‖ₑ ^ 2 ∂volume :=
        lintegral_const_mul' _ _ (by simp)
    _ = ENNReal.ofReal (M ^ 2 * ‖u‖ ^ 2) := by
        rw [← ofReal_norm_sq_eq_lintegral_enorm_sq, ← ENNReal.ofReal_mul (sq_nonneg M)]

/-- Combined `L⁴` Fefferman–Stein + Littlewood–Paley square-function bound for `dyadicBlock`. -/
theorem exists_lintegral_tsum_maximalFunction_kpDelta_sq_le (n : ℕ)
    [Nontrivial (CoordinateSpace n)] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (v : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) {M : ℝ}, 0 ≤ M →
        (∀ᵐ x, ‖v x‖ ≤ M) →
        ∫⁻ x, (∑' j, maximalFunction volume
            ((dyadicBlock (unitDyadicBump n) j v :
                Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
              CoordinateSpace n → ℂ) x ^ 2) ^ (2 : ℝ) ∂volume ≤
          ENNReal.ofReal (C * M ^ 2 * ‖v‖ ^ 2) := by
  obtain ⟨C_LP, hLP⟩ :=
    exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow_le (F := ℂ) (unitDyadicBump n)
      (p := 4) (by norm_num) (by simp)
  set C_FS_enn : ℝ≥0∞ :=
    (ENNReal.ofReal (2 * (2 : ℝ) * 2 ^ ((2 : ℝ) - 1) / ((2 : ℝ) - 1)) *
      5 ^ Module.finrank ℝ (CoordinateSpace n) *
      (ENNReal.ofReal (2 * ((4 : ℝ) / ((4 : ℝ) - 2)) *
          2 ^ ((4 : ℝ) / ((4 : ℝ) - 2) - 1) / ((4 : ℝ) / ((4 : ℝ) - 2) - 1)) *
        4 ^ Module.finrank ℝ (CoordinateSpace n)) ^ (((4 : ℝ) - 2) / 4)) ^ (2 : ℝ)
  have hFS_ne_top : C_FS_enn ≠ ⊤ := by
    simp only [C_FS_enn]
    finiteness
  set C_FS : ℝ := C_FS_enn.toReal
  have hFS_eq : C_FS_enn = ENNReal.ofReal C_FS := (ENNReal.ofReal_toReal hFS_ne_top).symm
  have hC_FS_nn : 0 ≤ C_FS := ENNReal.toReal_nonneg
  set C : ℝ := max (C_FS * (C_LP : ℝ) ^ 4) 1
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun v M hM hv ↦ ?_⟩
  have hfs := lintegral_rpow_tsum_maximalFunction_rpow_le (volume : Measure (CoordinateSpace n))
    (f := fun j x ↦ (dyadicBlock (unitDyadicBump n) j v : CoordinateSpace n → ℂ) x)
    (fun j ↦ (Lp.aestronglyMeasurable _).eNorm) (r := 2) (p := 4)
    (by norm_num) (by norm_num)
  have hfs' : ∫⁻ x, (∑' j, maximalFunction volume
        ((dyadicBlock (unitDyadicBump n) j v :
            Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
          CoordinateSpace n → ℂ) x ^ 2) ^ (2 : ℝ) ∂volume ≤
      C_FS_enn * ∫⁻ x, (∑' j, ‖dyadicBlock (unitDyadicBump n) j v x‖ₑ ^ 2) ^ (2 : ℝ) ∂volume := by
    simp_rw [ENNReal.rpow_two] at hfs
    rw [show (4 : ℝ) / 2 = 2 by norm_num] at hfs
    exact hfs
  have hdelta_eq : ∀ j,
      Lp.fourierMultiplierCLM ℂ ((dyadicSymbol (unitDyadicBump n) j).toLp ∞ volume) v =
        dyadicBlock (unitDyadicBump n) j v := fun j ↦ by
    apply (Lp.fourierTransformₗᵢ (CoordinateSpace n) ℂ).injective
    refine Lp.ext ?_
    change ((𝓕 (Lp.fourierMultiplierCLM ℂ
        ((dyadicSymbol (unitDyadicBump n) j).toLp ∞ volume) v) :
        Lp ℂ 2 (volume : Measure (CoordinateSpace n))) : CoordinateSpace n → ℂ) =ᵐ[volume] _
    rw [Lp.fourier_fourierMultiplierCLM]
    filter_upwards [Lp.coeFn_lpSMul (r := 2)
        ((dyadicSymbol (unitDyadicBump n) j).toLp ∞ volume)
        (𝓕 v : Lp ℂ 2 (volume : Measure (CoordinateSpace n))),
      (dyadicSymbol (unitDyadicBump n) j).coeFn_toLp ∞ (volume : Measure (CoordinateSpace n)),
      ae_fourier_dyadicBlock (unitDyadicBump n) j v] with ζ h1 h2 h3
    rw [h1, Pi.smul_apply', h2, dyadicSymbol_apply, smul_eq_mul]
    exact h3.symm
  have hlp := hLP (fun j ↦ (dyadicSymbol (unitDyadicBump n) j).toLp ∞ volume)
    (fun j ↦ ((dyadicSymbol (unitDyadicBump n) j).coeFn_toLp ∞ volume).mono fun ξ hξ ↦ by
      rw [hξ, dyadicSymbol_apply]) v
  simp_rw [hdelta_eq] at hlp
  have hsq_meas : AEStronglyMeasurable
      (fun x ↦ (∑' j, ‖dyadicBlock (unitDyadicBump n) j v x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) volume :=
    (AEMeasurable.tsum fun j ↦
      (Lp.aestronglyMeasurable (dyadicBlock (unitDyadicBump n) j v)).eNorm.pow_const 2).pow_const
        (2⁻¹ : ℝ) |>.aestronglyMeasurable
  have hlp4 : ∫⁻ x, (∑' j, ‖dyadicBlock (unitDyadicBump n) j v x‖ₑ ^ 2) ^ (2 : ℝ) ∂volume ≤
      (C_LP : ℝ≥0∞) ^ (4 : ℝ) * (eLpNorm (v : CoordinateSpace n → ℂ) 4 volume) ^ (4 : ℝ) := by
    have h4 := ENNReal.rpow_le_rpow hlp (by norm_num : (0 : ℝ) ≤ 4)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at h4
    have h40 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
    have h4t : (4 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞) := by simp
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h40 h4t hsq_meas] at h4
    have htoR : (4 : ℝ≥0∞).toReal = 4 := by norm_num
    rw [htoR, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (4 : ℝ) ≠ 0),
      ENNReal.rpow_one] at h4
    refine (le_of_eq ?_).trans h4
    refine lintegral_congr fun x ↦ ?_
    rw [eNorm_eq_self, ← ENNReal.rpow_mul]
    norm_num
  have hv4 := eLpNorm_four_rpow_four_le v hM hv
  calc ∫⁻ x, (∑' j, maximalFunction volume
          ((dyadicBlock (unitDyadicBump n) j v :
              Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
            CoordinateSpace n → ℂ) x ^ 2) ^ (2 : ℝ) ∂volume
      ≤ C_FS_enn *
          ∫⁻ x, (∑' j, ‖dyadicBlock (unitDyadicBump n) j v x‖ₑ ^ 2) ^ (2 : ℝ) ∂volume := hfs'
    _ ≤ C_FS_enn * ((C_LP : ℝ≥0∞) ^ (4 : ℝ) * ENNReal.ofReal (M ^ 2 * ‖v‖ ^ 2)) :=
        mul_le_mul_right (hlp4.trans (mul_le_mul_right hv4 _)) _
    _ = ENNReal.ofReal ((C_FS * (C_LP : ℝ) ^ 4) * M ^ 2 * ‖v‖ ^ 2) := by
        have hlp_pow : (C_LP : ℝ≥0∞) ^ (4 : ℝ) = ENNReal.ofReal ((C_LP : ℝ) ^ 4) := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
            ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
        rw [hFS_eq, hlp_pow, ← mul_assoc, ← ENNReal.ofReal_mul hC_FS_nn,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (C * M ^ 2 * ‖v‖ ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hle : C_FS * (C_LP : ℝ) ^ 4 ≤ C := le_max_left _ _
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle (sq_nonneg M)) (sq_nonneg ‖v‖)


end TauCeti
