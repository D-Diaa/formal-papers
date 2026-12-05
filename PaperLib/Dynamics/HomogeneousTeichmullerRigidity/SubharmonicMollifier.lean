module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Subharmonic Mollification, Green Kernel, and Abel Decomposition

Given a continuous, `1`-periodic, bounded nonnegative function `u : ℝ → ℝ → ℝ` satisfying a
uniform local circle-average subharmonicity inequality on `|y| ≤ (3/2) a`, this file constructs
a `C²` mollification `v` with `Δ v ≥ 0` and total Laplacian mass `≤ 128 M / a` on
`[-a, a] × [0, 1]`,
solves the Fourier-mode ODE `v̂_k'' - (2π|k|)² v̂_k = μ̂_k`, and establishes an Abel-regularized
decomposition `u(x, 0) - ū ≈ H_ρ(x) + P_ρ(x)` with a sharp Birkhoff-sum bound on the smooth
part `H_ρ` along rational approximants `|β - a₀/b| ≤ 2/b²`.
-/

open MeasureTheory Set Filter Topology

namespace Dynamics

public section

/-! ### 1. Smooth `C²` Compactly Supported Bump and Rescaled Mollifier -/

private noncomputable def bump (t : ℝ) : ℝ :=
  if |t| ≤ 1 then (35 / 32 : ℝ) * (1 - t ^ 2) ^ 3 else 0

private noncomputable def bump1 (t : ℝ) : ℝ :=
  if |t| ≤ 1 then -(105 / 16 : ℝ) * t * (1 - t ^ 2) ^ 2 else 0

private noncomputable def bump2 (t : ℝ) : ℝ :=
  if |t| ≤ 1 then (105 / 16 : ℝ) * (5 * t ^ 2 - 1) * (1 - t ^ 2) else 0

private lemma bump_nonneg (t : ℝ) : 0 ≤ bump t := by
  unfold bump
  split_ifs with h
  · have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [sq_abs t, abs_le.mp h]
    positivity
  · exact le_rfl

private lemma bump_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ |t|) : bump t = 0 := by
  unfold bump
  split_ifs with h
  · have : |t| = 1 := le_antisymm h ht
    have hsq : t ^ 2 = 1 := by rw [← sq_abs, this]; norm_num
    rw [hsq]; norm_num
  · rfl

private lemma bump1_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ |t|) : bump1 t = 0 := by
  unfold bump1
  split_ifs with h
  · have : |t| = 1 := le_antisymm h ht
    have hsq : t ^ 2 = 1 := by rw [← sq_abs, this]; norm_num
    rw [hsq]; norm_num
  · rfl

private lemma bump2_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ |t|) : bump2 t = 0 := by
  unfold bump2
  split_ifs with h
  · have : |t| = 1 := le_antisymm h ht
    have hsq : t ^ 2 = 1 := by rw [← sq_abs, this]; norm_num
    rw [hsq]; norm_num
  · rfl

private lemma bump_neg (t : ℝ) : bump (-t) = bump t := by
  simp [bump]

private lemma bump1_neg (t : ℝ) : bump1 (-t) = -bump1 t := by
  unfold bump1
  simp only [abs_neg, neg_sq]
  split_ifs <;> ring

private lemma bump2_neg (t : ℝ) : bump2 (-t) = bump2 t := by
  unfold bump2
  simp only [abs_neg, neg_sq]

private lemma abs_bump_le (t : ℝ) : |bump t| ≤ 2 := by
  unfold bump
  split_ifs with h
  · have hsq : 0 ≤ t ^ 2 := sq_nonneg t
    have hsq1 : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_le.mp h]
    have hnn : 0 ≤ (35 / 32 : ℝ) * (1 - t ^ 2) ^ 3 := by positivity
    rw [abs_of_nonneg hnn]
    have h1 : 0 ≤ 1 - t ^ 2 := by linarith
    have h2 : 1 - t ^ 2 ≤ 1 := by linarith
    have hpow : (1 - t ^ 2) ^ 3 ≤ 1 := by nlinarith [sq_nonneg (1 - t ^ 2)]
    linarith
  · norm_num

private lemma abs_bump1_le (t : ℝ) : |bump1 t| ≤ 7 := by
  unfold bump1
  split_ifs with h
  · have ht := abs_le.mp h
    have hsq1 : t ^ 2 ≤ 1 := by nlinarith
    have h1 : 0 ≤ 1 - t ^ 2 := by linarith
    have h2 : (1 - t ^ 2) ^ 2 ≤ 1 := by nlinarith
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 105 / 16),
      show |(1 - t ^ 2) ^ 2| = (1 - t ^ 2) ^ 2 from abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_nonneg t]
  · norm_num

private lemma abs_bump2_le (t : ℝ) : |bump2 t| ≤ 27 := by
  unfold bump2
  split_ifs with h
  · have ht := abs_le.mp h
    have hsq1 : t ^ 2 ≤ 1 := by nlinarith
    have h1 : 0 ≤ 1 - t ^ 2 := by linarith
    have h2 : |5 * t ^ 2 - 1| ≤ 4 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 105 / 16), abs_of_nonneg h1]
    nlinarith [abs_nonneg (5 * t ^ 2 - 1)]
  · norm_num

private lemma hasDerivAt_bump_one : HasDerivAt bump 0 1 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine squeeze_zero_norm' (a := fun h : ℝ ↦ 30 * |h|) ?_ (by
    have h0 : ContinuousAt (fun h : ℝ ↦ 30 * |h|) 0 :=
      (continuous_const.mul continuous_abs).continuousAt
    simpa using h0.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1))] with h hh
  have hb1 : bump 1 = 0 := bump_eq_zero_of_one_le (by norm_num)
  rw [hb1, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
  by_cases hpos : 0 ≤ h
  · have hge : 1 ≤ |1 + h| := by rw [abs_of_nonneg (by linarith)]; linarith
    rw [bump_eq_zero_of_one_le hge, abs_zero, mul_zero]
    positivity
  · push Not at hpos
    have hle : |1 + h| ≤ 1 := abs_le.mpr ⟨by linarith [hh.1], by linarith⟩
    have hval : bump (1 + h) = (35 / 32 : ℝ) * (-(h * (2 + h))) ^ 3 := by
      unfold bump; simp only [hle, ↓reduceIte]; ring
    have hnn_b : 0 ≤ (35 / 32 : ℝ) * (-(h * (2 + h))) ^ 3 := by
      have : 0 ≤ -(h * (2 + h)) := by nlinarith [hh.1]
      positivity
    rw [hval, show |(35 / 32 : ℝ) * (-(h * (2 + h))) ^ 3| =
      (35 / 32 : ℝ) * (-(h * (2 + h))) ^ 3 from abs_of_nonneg hnn_b]
    have hne : |h| ≠ 0 := abs_ne_zero.mpr (ne_of_lt hpos)
    have habs_h : |h| = -h := abs_of_neg hpos
    have h2 : 0 ≤ 2 + h := by linarith [hh.1]
    have h2le : 2 + h ≤ 2 := by linarith
    have hprod : (-(h * (2 + h))) ^ 3 = |h| ^ 3 * (2 + h) ^ 3 := by rw [habs_h]; ring
    rw [hprod]
    have hcancel : |h|⁻¹ * ((35 / 32 : ℝ) * (|h| ^ 3 * (2 + h) ^ 3)) =
        35 / 32 * |h| ^ 2 * (2 + h) ^ 3 := by field_simp [hne]
    rw [hcancel]
    have hpow2 : |h| ^ 2 ≤ |h| := by
      have : |h| ≤ 1 := by rw [habs_h]; linarith [hh.1]
      nlinarith [abs_nonneg h]
    have hpow3 : (2 + h) ^ 3 ≤ 8 := by nlinarith [sq_nonneg (2 + h)]
    nlinarith [abs_nonneg h]

private lemma hasDerivAt_bump (t : ℝ) : HasDerivAt bump (bump1 t) t := by
  by_cases hlt : |t| < 1
  · have hev : bump =ᶠ[𝓝 t] fun x ↦ (35 / 32 : ℝ) * (1 - x ^ 2) ^ 3 := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with x hx
      unfold bump; simp only [hx.le, ↓reduceIte]
    have hd : HasDerivAt (fun x : ℝ ↦ (35 / 32 : ℝ) * (1 - x ^ 2) ^ 3)
        (-(105 / 16 : ℝ) * t * (1 - t ^ 2) ^ 2) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * t) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
      have h2 := (h1.pow 3).const_mul (35 / 32 : ℝ)
      convert h2 using 1; ring
    refine hd.congr_of_eventuallyEq hev |>.congr_deriv ?_
    unfold bump1; simp only [hlt.le, ↓reduceIte]
  · push Not at hlt
    by_cases hgt : 1 < |t|
    · have hev : bump =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with x hx
        exact bump_eq_zero_of_one_le hx.le
      rw [bump1_eq_zero_of_one_le hlt]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · have heq : |t| = 1 := le_antisymm (not_lt.mp hgt) hlt
      rw [bump1_eq_zero_of_one_le hlt]
      rcases eq_or_eq_neg_of_abs_eq heq with rfl | rfl
      · exact hasDerivAt_bump_one
      · have h1 : HasDerivAt bump 0 (-(-1 : ℝ)) := by simpa using hasDerivAt_bump_one
        have hcomp := h1.comp (-1 : ℝ) (hasDerivAt_neg (-1 : ℝ))
        have hfun : (bump ∘ Neg.neg) = bump := funext bump_neg
        simpa [hfun] using hcomp

private lemma hasDerivAt_bump1_one : HasDerivAt bump1 0 1 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine squeeze_zero_norm' (a := fun h : ℝ ↦ 60 * |h|) ?_ (by
    have h0 : ContinuousAt (fun h : ℝ ↦ 60 * |h|) 0 :=
      (continuous_const.mul continuous_abs).continuousAt
    simpa using h0.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1))] with h hh
  have hb1 : bump1 1 = 0 := bump1_eq_zero_of_one_le (by norm_num)
  rw [hb1, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
  by_cases hpos : 0 ≤ h
  · have hge : 1 ≤ |1 + h| := by rw [abs_of_nonneg (by linarith)]; linarith
    rw [bump1_eq_zero_of_one_le hge, abs_zero, mul_zero]
    positivity
  · push Not at hpos
    have hle : |1 + h| ≤ 1 := abs_le.mpr ⟨by linarith [hh.1], by linarith⟩
    have hval : bump1 (1 + h) = -(105 / 16 : ℝ) * (1 + h) * (-(h * (2 + h))) ^ 2 := by
      unfold bump1; simp only [hle, ↓reduceIte]; ring
    rw [hval, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 105 / 16),
      show |1 + h| = 1 + h from abs_of_nonneg (by linarith [hh.1]),
      show |(-(h * (2 + h))) ^ 2| = (-(h * (2 + h))) ^ 2 from abs_of_nonneg (sq_nonneg _)]
    have hne : |h| ≠ 0 := abs_ne_zero.mpr (ne_of_lt hpos)
    have habs_h : |h| = -h := abs_of_neg hpos
    have h2 : 0 ≤ 2 + h := by linarith [hh.1]
    have hprod : (-(h * (2 + h))) ^ 2 = |h| ^ 2 * (2 + h) ^ 2 := by rw [habs_h]; ring
    rw [hprod]
    have hcancel : |h|⁻¹ * (105 / 16 * (1 + h) * (|h| ^ 2 * (2 + h) ^ 2)) =
        105 / 16 * (1 + h) * (2 + h) ^ 2 * |h| := by field_simp [hne]
    rw [hcancel]
    have h1le : 1 + h ≤ 1 := by linarith
    have h2le : (2 + h) ^ 2 ≤ 4 := by nlinarith
    nlinarith [abs_nonneg h, hh.1]

private lemma hasDerivAt_bump1 (t : ℝ) : HasDerivAt bump1 (bump2 t) t := by
  by_cases hlt : |t| < 1
  · have hev : bump1 =ᶠ[𝓝 t] fun x ↦ -(105 / 16 : ℝ) * x * (1 - x ^ 2) ^ 2 := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with x hx
      unfold bump1; simp only [hx.le, ↓reduceIte]
    have hd : HasDerivAt (fun x : ℝ ↦ -(105 / 16 : ℝ) * x * (1 - x ^ 2) ^ 2)
        ((105 / 16 : ℝ) * (5 * t ^ 2 - 1) * (1 - t ^ 2)) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -(105 / 16 : ℝ) * x) (-(105 / 16 : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(105 / 16 : ℝ))
      have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ 2) (2 * (1 - t ^ 2) * (-2 * t)) t := by
        have ha : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * t) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
        exact (ha.pow 2).congr_deriv (by ring)
      convert h1.mul h2 using 1; ring
    refine hd.congr_of_eventuallyEq hev |>.congr_deriv ?_
    unfold bump2; simp only [hlt.le, ↓reduceIte]
  · push Not at hlt
    by_cases hgt : 1 < |t|
    · have hev : bump1 =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with x hx
        exact bump1_eq_zero_of_one_le hx.le
      rw [bump2_eq_zero_of_one_le hlt]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · have heq : |t| = 1 := le_antisymm (not_lt.mp hgt) hlt
      rw [bump2_eq_zero_of_one_le hlt]
      rcases eq_or_eq_neg_of_abs_eq heq with rfl | rfl
      · exact hasDerivAt_bump1_one
      · have h1 : HasDerivAt bump1 0 (-(-1 : ℝ)) := by simpa using hasDerivAt_bump1_one
        have hcomp := h1.comp (-1 : ℝ) (hasDerivAt_neg (-1 : ℝ))
        have hneg : HasDerivAt (fun x ↦ -bump1 (-x)) (-(0 * -1)) (-1) := hcomp.neg
        have hfun : (fun x ↦ -bump1 (-x)) = bump1 := funext fun x ↦ by rw [bump1_neg, neg_neg]
        simpa [hfun] using hneg

private lemma continuous_bump : Continuous bump :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_bump t).continuousAt

private lemma continuous_bump1 : Continuous bump1 :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_bump1 t).continuousAt

private lemma continuous_bump2 : Continuous bump2 := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases hlt : |t| < 1
  · have hev : bump2 =ᶠ[𝓝 t] fun x ↦ (105 / 16 : ℝ) * (5 * x ^ 2 - 1) * (1 - x ^ 2) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with x hx
      unfold bump2; simp only [hx.le, ↓reduceIte]
    exact ContinuousAt.congr (by fun_prop) hev.symm
  · push Not at hlt
    by_cases hgt : 1 < |t|
    · have hev : bump2 =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with x hx
        exact bump2_eq_zero_of_one_le hx.le
      exact ContinuousAt.congr continuousAt_const hev.symm
    · have heq : |t| = 1 := le_antisymm (not_lt.mp hgt) hlt
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hpoly : ContinuousAt (fun x : ℝ ↦ (105 / 16 : ℝ) * (5 * x ^ 2 - 1) * (1 - x ^ 2)) t :=
        by fun_prop
      have hval0 : (105 / 16 : ℝ) * (5 * t ^ 2 - 1) * (1 - t ^ 2) = 0 := by
        have hsq : t ^ 2 = 1 := by rw [← sq_abs, heq]; norm_num
        rw [hsq]; norm_num
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hpoly ε hε
      refine ⟨δ, hδ, fun x hx ↦ ?_⟩
      rw [bump2_eq_zero_of_one_le hlt]
      unfold bump2
      split_ifs with h
      · simpa [hval0] using hclose hx
      · simpa using hε

private lemma integral_bump : ∫ t in (-1 : ℝ)..1, bump t = 1 := by
  have heq : ∀ t ∈ uIcc (-1 : ℝ) 1, bump t = (35 / 32 : ℝ) * (1 - t ^ 2) ^ 3 := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    unfold bump; simp only [abs_le.mpr ht, ↓reduceIte]
  rw [intervalIntegral.integral_congr heq]
  let F : ℝ → ℝ := fun t ↦ (35 / 32 : ℝ) * (t - t ^ 3 + (3 / 5 : ℝ) * t ^ 5 - (1 / 7 : ℝ) * t ^ 7)
  have hF : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt F ((35 / 32 : ℝ) * (1 - t ^ 2) ^ 3) t := by
    intro t _
    have h1 := hasDerivAt_id t
    have h3 := hasDerivAt_pow 3 t
    have h5 := (hasDerivAt_pow 5 t).const_mul (3 / 5 : ℝ)
    have h7 := (hasDerivAt_pow 7 t).const_mul (1 / 7 : ℝ)
    exact ((((h1.sub h3).add h5).sub h7).const_mul (35 / 32 : ℝ)).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun t : ℝ ↦ (35 / 32 : ℝ) * (1 - t ^ 2) ^ 3) volume (-1) 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ (35 / 32 : ℝ) * (1 - t ^ 2) ^ 3).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  dsimp only [F]; norm_num

private noncomputable def moll (η t : ℝ) : ℝ := η⁻¹ * bump (t / η)

private noncomputable def moll1 (η t : ℝ) : ℝ := η⁻¹ ^ 2 * bump1 (t / η)

private noncomputable def moll2 (η t : ℝ) : ℝ := η⁻¹ ^ 3 * bump2 (t / η)

private lemma moll_nonneg {η : ℝ} (hη : 0 < η) (t : ℝ) : 0 ≤ moll η t :=
  mul_nonneg (inv_nonneg.mpr hη.le) (bump_nonneg _)

private lemma moll_eq_zero {η t : ℝ} (hη : 0 < η) (ht : η ≤ |t|) : moll η t = 0 := by
  unfold moll
  rw [bump_eq_zero_of_one_le (by rw [abs_div, abs_of_pos hη, one_le_div hη]; exact ht), mul_zero]

private lemma moll1_eq_zero {η t : ℝ} (hη : 0 < η) (ht : η ≤ |t|) : moll1 η t = 0 := by
  unfold moll1
  rw [bump1_eq_zero_of_one_le (by rw [abs_div, abs_of_pos hη, one_le_div hη]; exact ht), mul_zero]

private lemma moll2_eq_zero {η t : ℝ} (hη : 0 < η) (ht : η ≤ |t|) : moll2 η t = 0 := by
  unfold moll2
  rw [bump2_eq_zero_of_one_le (by rw [abs_div, abs_of_pos hη, one_le_div hη]; exact ht), mul_zero]

private lemma hasDerivAt_moll {η : ℝ} (hη : 0 < η) (t : ℝ) :
    HasDerivAt (moll η) (moll1 η t) t := by
  have hd := ((hasDerivAt_bump (t / η)).comp t ((hasDerivAt_id t).div_const η)).const_mul η⁻¹
  refine hd.congr_deriv ?_
  unfold moll1; field_simp [hη.ne']

private lemma hasDerivAt_moll1 {η : ℝ} (hη : 0 < η) (t : ℝ) :
    HasDerivAt (moll1 η) (moll2 η t) t := by
  have hd := ((hasDerivAt_bump1 (t / η)).comp t ((hasDerivAt_id t).div_const η)).const_mul (η⁻¹ ^ 2)
  refine hd.congr_deriv ?_
  unfold moll2; field_simp [hη.ne']

private lemma continuous_moll {η : ℝ} : Continuous (moll η) :=
  continuous_const.mul (continuous_bump.comp (continuous_id.div_const η))

private lemma continuous_moll1 {η : ℝ} : Continuous (moll1 η) :=
  continuous_const.mul (continuous_bump1.comp (continuous_id.div_const η))

private lemma continuous_moll2 {η : ℝ} : Continuous (moll2 η) :=
  continuous_const.mul (continuous_bump2.comp (continuous_id.div_const η))

private lemma integral_moll {η : ℝ} (hη : 0 < η) : ∫ t in (-η)..η, moll η t = 1 := by
  unfold moll
  rw [intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_div (f := bump) (a := -η) (b := η) hη.ne'
  rw [smul_eq_mul, neg_div, div_self hη.ne'] at hsub
  rw [hsub, integral_bump, mul_one, inv_mul_cancel₀ hη.ne']

private lemma abs_moll_le {η : ℝ} (hη : 0 < η) (t : ℝ) : |moll η t| ≤ 2 * η⁻¹ := by
  unfold moll; rw [abs_mul, abs_of_pos (inv_pos.mpr hη)]
  have := mul_le_mul_of_nonneg_left (abs_bump_le (t / η)) (inv_pos.mpr hη).le
  linarith

private lemma abs_moll1_le {η : ℝ} (hη : 0 < η) (t : ℝ) : |moll1 η t| ≤ 7 * η⁻¹ ^ 2 := by
  unfold moll1; rw [abs_mul, abs_of_pos (sq_pos_of_pos (inv_pos.mpr hη))]
  have := mul_le_mul_of_nonneg_left (abs_bump1_le (t / η)) (sq_nonneg η⁻¹)
  linarith

private lemma abs_moll2_le {η : ℝ} (hη : 0 < η) (t : ℝ) : |moll2 η t| ≤ 27 * η⁻¹ ^ 3 := by
  unfold moll2; rw [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hη) 3)]
  have := mul_le_mul_of_nonneg_left (abs_bump2_le (t / η)) (pow_nonneg (inv_pos.mpr hη).le 3)
  linarith

/-! ### 2. 2D Mollification, Fixed-Limits Form, and Derivatives -/

/-- Two-dimensional mollification of `u` at scale `η` using the product bump kernel. -/
noncomputable def mollify2D (u : ℝ → ℝ → ℝ) (η x y : ℝ) : ℝ :=
  ∫ s in (-η)..η, moll η s * ∫ t in (-η)..η, moll η t * u (x - s) (y - t)

private lemma intervalIntegral_eq_of_eq_zero_outside {f : ℝ → ℝ} (hf : Continuous f)
    {c d A B : ℝ} (hAc : A ≤ c) (_hcd : c ≤ d) (hdB : d ≤ B)
    (hzero : ∀ x, x ≤ c ∨ d ≤ x → f x = 0) :
    ∫ x in c..d, f x = ∫ x in A..B, f x := by
  have h1 : ∫ x in A..c, f x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
      rw [uIcc_of_le hAc] at hx; exact hzero x (Or.inl hx.2)]
    simp
  have h2 : ∫ x in d..B, f x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
      rw [uIcc_of_le hdB] at hx; exact hzero x (Or.inr hx.1)]
    simp
  have hAc_d := (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) A c) (hf.intervalIntegrable (μ := volume) c d)).symm
  have hAd_B := (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) A d) (hf.intervalIntegrable (μ := volume) d B)).symm
  rw [hAd_B, hAc_d, h1, h2, zero_add, add_zero]

private noncomputable def g0 (u : ℝ → ℝ → ℝ) (η a ξ y : ℝ) : ℝ :=
  ∫ ζ in (-(3 / 2 : ℝ) * a)..((3 / 2 : ℝ) * a), moll η (y - ζ) * u ξ ζ

private noncomputable def g1 (u : ℝ → ℝ → ℝ) (η a ξ y : ℝ) : ℝ :=
  ∫ ζ in (-(3 / 2 : ℝ) * a)..((3 / 2 : ℝ) * a), moll1 η (y - ζ) * u ξ ζ

private noncomputable def g2 (u : ℝ → ℝ → ℝ) (η a ξ y : ℝ) : ℝ :=
  ∫ ζ in (-(3 / 2 : ℝ) * a)..((3 / 2 : ℝ) * a), moll2 η (y - ζ) * u ξ ζ

/-- Fixed-limits form of the 2D mollification `mollify2D u η x y` on the strip `|y| ≤ (11/8) a`. -/
noncomputable def vFixed (u : ℝ → ℝ → ℝ) (η a x y : ℝ) : ℝ :=
  ∫ ξ in (-2 : ℝ)..3, moll η (x - ξ) * g0 u η a ξ y

/-- First $x$-partial derivative of `vFixed u η a`. -/
noncomputable def vFixedX (u : ℝ → ℝ → ℝ) (η a x y : ℝ) : ℝ :=
  ∫ ξ in (-2 : ℝ)..3, moll1 η (x - ξ) * g0 u η a ξ y

/-- Second $x$-partial derivative of `vFixed u η a`. -/
noncomputable def vFixedXX (u : ℝ → ℝ → ℝ) (η a x y : ℝ) : ℝ :=
  ∫ ξ in (-2 : ℝ)..3, moll2 η (x - ξ) * g0 u η a ξ y

/-- First $y$-partial derivative of `vFixed u η a`. -/
noncomputable def vFixedY (u : ℝ → ℝ → ℝ) (η a x y : ℝ) : ℝ :=
  ∫ ξ in (-2 : ℝ)..3, moll η (x - ξ) * g1 u η a ξ y

/-- Second $y$-partial derivative of `vFixed u η a`. -/
noncomputable def vFixedYY (u : ℝ → ℝ → ℝ) (η a x y : ℝ) : ℝ :=
  ∫ ξ in (-2 : ℝ)..3, moll η (x - ξ) * g2 u η a ξ y

/-- Smooth Laplacian $\partial_{xx} v + \partial_{yy} v$ of `vFixed u η a`. -/
@[expose] noncomputable def vLap (u : ℝ → ℝ → ℝ) (η a x y : ℝ) : ℝ :=
  vFixedXX u η a x y + vFixedYY u η a x y

lemma mollify2D_eq_fixed {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    {η a : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hηa : η ≤ a / 8)
    {x y : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 2) (hy : |y| ≤ (11 / 8 : ℝ) * a) :
    mollify2D u η x y = vFixed u η a x y := by
  have ha_pos : 0 < a := by linarith
  have hinner : ∀ ξ, ∫ t in (-η)..η, moll η t * u ξ (y - t) =
      ∫ ζ in (-(3 / 2 : ℝ) * a)..((3 / 2 : ℝ) * a), moll η (y - ζ) * u ξ ζ := by
    intro ξ
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun ζ ↦ moll η (y - ζ) * u ξ ζ) y (a := -η) (b := η)
    have hsimp : (fun t ↦ moll η (y - (y - t)) * u ξ (y - t)) =
        fun t ↦ moll η t * u ξ (y - t) := by ext t; ring_nf
    rw [hsimp, sub_neg_eq_add] at hsub
    rw [hsub]
    have hcont : Continuous (fun ζ ↦ moll η (y - ζ) * u ξ ζ) :=
      (continuous_moll.comp (continuous_const.sub continuous_id)).mul
        (hu.comp (continuous_const.prodMk continuous_id))
    have hyb := abs_le.mp hy
    refine intervalIntegral_eq_of_eq_zero_outside hcont (by linarith) (by linarith) (by linarith) ?_
    intro ζ hζ
    have hge : η ≤ |y - ζ| := by
      rcases hζ with h1 | h2
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    rw [moll_eq_zero hη hge, zero_mul]
  unfold mollify2D
  simp_rw [hinner]
  let G : ℝ → ℝ := fun ξ ↦
    ∫ ζ in (-(3 / 2 : ℝ) * a)..((3 / 2 : ℝ) * a), moll η (y - ζ) * u ξ ζ
  have hG_cont : Continuous G := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    exact (continuous_moll.comp (continuous_const.sub continuous_snd)).mul hu
  have hsub := intervalIntegral.integral_comp_sub_left
    (f := fun ξ ↦ moll η (x - ξ) * G ξ) x (a := -η) (b := η)
  have hsimp : (fun s ↦ moll η (x - (x - s)) * G (x - s)) = fun s ↦ moll η s * G (x - s) := by
    ext s; ring_nf
  rw [hsimp, sub_neg_eq_add] at hsub
  rw [hsub]
  refine intervalIntegral_eq_of_eq_zero_outside
    ((continuous_moll.comp (continuous_const.sub continuous_id)).mul hG_cont)
    (by linarith [hx.1]) (by linarith) (by linarith [hx.2]) ?_
  intro ξ hξ
  have hge : η ≤ |x - ξ| := by
    rcases hξ with h1 | h2
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  change moll η (x - ξ) * G ξ = 0
  rw [moll_eq_zero hη hge, zero_mul]

private lemma continuous_g0 {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u)) (η a : ℝ) :
    Continuous (Function.uncurry (g0 u η a)) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  have h1 : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ moll η (p.1.2 - p.2)) :=
    continuous_moll.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)
  have h2 : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ u p.1.1 p.2) :=
    hu.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  exact h1.mul h2

private lemma continuous_g1 {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u)) (η a : ℝ) :
    Continuous (Function.uncurry (g1 u η a)) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  have h1 : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ moll1 η (p.1.2 - p.2)) :=
    continuous_moll1.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)
  have h2 : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ u p.1.1 p.2) :=
    hu.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  exact h1.mul h2

private lemma continuous_g2 {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u)) (η a : ℝ) :
    Continuous (Function.uncurry (g2 u η a)) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  have h1 : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ moll2 η (p.1.2 - p.2)) :=
    continuous_moll2.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)
  have h2 : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ u p.1.1 p.2) :=
    hu.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  exact h1.mul h2

lemma continuous_vFixed_family {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    (η a : ℝ) :
    Continuous (Function.uncurry (vFixed u η a)) ∧
    Continuous (Function.uncurry (vFixedX u η a)) ∧
    Continuous (Function.uncurry (vFixedXX u η a)) ∧
    Continuous (Function.uncurry (vFixedY u η a)) ∧
    Continuous (Function.uncurry (vFixedYY u η a)) := by
  have mk : ∀ (K : ℝ → ℝ) (g : ℝ → ℝ → ℝ), Continuous K → Continuous (Function.uncurry g) →
      Continuous (fun p : ℝ × ℝ ↦ ∫ ξ in (-2 : ℝ)..3, K (p.1 - ξ) * g ξ p.2) := by
    intro K g hK hg
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    have h1 : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ K (p.1.1 - p.2)) :=
      hK.comp ((continuous_fst.comp continuous_fst).sub continuous_snd)
    have h2 : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ g p.2 p.1.2) :=
      hg.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
    exact h1.mul h2
  exact ⟨mk _ _ continuous_moll (continuous_g0 hu η a),
    mk _ _ continuous_moll1 (continuous_g0 hu η a),
    mk _ _ continuous_moll2 (continuous_g0 hu η a),
    mk _ _ continuous_moll (continuous_g1 hu η a),
    mk _ _ continuous_moll (continuous_g2 hu η a)⟩

@[simp] lemma mollify2D_zero (η x y : ℝ) : mollify2D (fun _ _ ↦ 0) η x y = 0 := by
  simp [mollify2D]

private lemma abs_y_integral_le {K : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {C M a : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hK : ∀ t, |K t| ≤ C)
    (hnn : ∀ x y, 0 ≤ u x y) (hle : ∀ x y, u x y ≤ M) (ξ y : ℝ) :
    |∫ ζ in (-(3 / 2 : ℝ) * a)..((3 / 2 : ℝ) * a), K (y - ζ) * u ξ ζ| ≤ 3 * a * (C * M) := by
  have hbound : ∀ ζ ∈ uIoc (-(3 / 2 : ℝ) * a) ((3 / 2 : ℝ) * a),
      ‖K (y - ζ) * u ξ ζ‖ ≤ C * M := by
    intro ζ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn ξ ζ)]
    exact mul_le_mul (hK _) (hle ξ ζ) (hnn ξ ζ) hC
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs] at h
  have hlen : |(3 / 2 : ℝ) * a - -(3 / 2 : ℝ) * a| = 3 * a := by
    rw [show (3 / 2 : ℝ) * a - -(3 / 2 : ℝ) * a = 3 * a by ring, abs_of_pos (by linarith)]
  rw [hlen] at h
  linarith

private lemma abs_g0_le {u : ℝ → ℝ → ℝ} (_hu : Continuous (Function.uncurry u))
    {M : ℝ} (_hM : 0 ≤ M) (hnn : ∀ x y, 0 ≤ u x y) (hle : ∀ x y, u x y ≤ M)
    {η a : ℝ} (hη : 0 < η) (ha : 0 < a) (ξ y : ℝ) :
    |g0 u η a ξ y| ≤ 3 * a * (2 * η⁻¹ * M) :=
  abs_y_integral_le (by positivity) ha (abs_moll_le hη) hnn hle ξ y

private lemma abs_g1_le {u : ℝ → ℝ → ℝ} (_hu : Continuous (Function.uncurry u))
    {M : ℝ} (_hM : 0 ≤ M) (hnn : ∀ x y, 0 ≤ u x y) (hle : ∀ x y, u x y ≤ M)
    {η a : ℝ} (hη : 0 < η) (ha : 0 < a) (ξ y : ℝ) :
    |g1 u η a ξ y| ≤ 3 * a * (7 * η⁻¹ ^ 2 * M) :=
  abs_y_integral_le (by positivity) ha (abs_moll1_le hη) hnn hle ξ y

private lemma abs_g2_le {u : ℝ → ℝ → ℝ} (_hu : Continuous (Function.uncurry u))
    {M : ℝ} (_hM : 0 ≤ M) (hnn : ∀ x y, 0 ≤ u x y) (hle : ∀ x y, u x y ≤ M)
    {η a : ℝ} (hη : 0 < η) (ha : 0 < a) (ξ y : ℝ) :
    |g2 u η a ξ y| ≤ 3 * a * (27 * η⁻¹ ^ 3 * M) :=
  abs_y_integral_le (by positivity) ha (abs_moll2_le hη) hnn hle ξ y

private lemma hasDerivAt_g0 {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    {M : ℝ} (_hM : 0 ≤ M) (hnn : ∀ x y, 0 ≤ u x y) (hle : ∀ x y, u x y ≤ M)
    {η a : ℝ} (hη : 0 < η) (ξ y : ℝ) :
    HasDerivAt (g0 u η a ξ) (g1 u η a ξ y) y := by
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := -(3 / 2 : ℝ) * a) (b := (3 / 2 : ℝ) * a)
    (F := fun y ζ ↦ moll η (y - ζ) * u ξ ζ)
    (F' := fun y ζ ↦ moll1 η (y - ζ) * u ξ ζ)
    (bound := fun _ ↦ 7 * η⁻¹ ^ 2 * M) (x₀ := y)
    (s := Set.univ) univ_mem
    (Filter.Eventually.of_forall fun y' ↦
      ((continuous_moll.comp (continuous_const.sub continuous_id)).mul
        (hu.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (((continuous_moll.comp (continuous_const.sub continuous_id)).mul
      (hu.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
    ((continuous_moll1.comp (continuous_const.sub continuous_id)).mul
      (hu.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ζ _ y' _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn ξ ζ)]
      exact mul_le_mul (abs_moll1_le hη _) (hle ξ ζ) (hnn ξ ζ) (by positivity))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun ζ _ y' _ ↦ by
      have hd := (hasDerivAt_moll hη (y' - ζ)).comp y' ((hasDerivAt_id y').sub_const ζ)
      simpa using hd.mul_const (u ξ ζ))
  exact hres.2

private lemma hasDerivAt_g1 {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    {M : ℝ} (_hM : 0 ≤ M) (hnn : ∀ x y, 0 ≤ u x y) (hle : ∀ x y, u x y ≤ M)
    {η a : ℝ} (hη : 0 < η) (ξ y : ℝ) :
    HasDerivAt (g1 u η a ξ) (g2 u η a ξ y) y := by
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := -(3 / 2 : ℝ) * a) (b := (3 / 2 : ℝ) * a)
    (F := fun y ζ ↦ moll1 η (y - ζ) * u ξ ζ)
    (F' := fun y ζ ↦ moll2 η (y - ζ) * u ξ ζ)
    (bound := fun _ ↦ 27 * η⁻¹ ^ 3 * M) (x₀ := y)
    (s := Set.univ) univ_mem
    (Filter.Eventually.of_forall fun y' ↦
      ((continuous_moll1.comp (continuous_const.sub continuous_id)).mul
        (hu.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (((continuous_moll1.comp (continuous_const.sub continuous_id)).mul
      (hu.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
    ((continuous_moll2.comp (continuous_const.sub continuous_id)).mul
      (hu.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ζ _ y' _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn ξ ζ)]
      exact mul_le_mul (abs_moll2_le hη _) (hle ξ ζ) (hnn ξ ζ) (by positivity))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun ζ _ y' _ ↦ by
      have hd := (hasDerivAt_moll1 hη (y' - ζ)).comp y' ((hasDerivAt_id y').sub_const ζ)
      simpa using hd.mul_const (u ξ ζ))
  exact hres.2

lemma hasDerivAt_vFixed_x {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    {M : ℝ} (hM : 0 ≤ M) (hnn : ∀ x y, 0 ≤ u x y) (hle : ∀ x y, u x y ≤ M)
    {η a : ℝ} (hη : 0 < η) (ha : 0 < a) (x y : ℝ) :
    HasDerivAt (fun x' ↦ vFixed u η a x' y) (vFixedX u η a x y) x := by
  have hg0 : Continuous (fun ξ ↦ g0 u η a ξ y) :=
    (continuous_g0 hu η a).comp (continuous_id.prodMk continuous_const)
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (-2 : ℝ)) (b := 3)
    (F := fun x' ξ ↦ moll η (x' - ξ) * g0 u η a ξ y)
    (F' := fun x' ξ ↦ moll1 η (x' - ξ) * g0 u η a ξ y)
    (bound := fun _ ↦ (7 * η⁻¹ ^ 2) * (3 * a * (2 * η⁻¹ * M))) (x₀ := x)
    (s := Set.univ) univ_mem
    (Filter.Eventually.of_forall fun x' ↦
      ((continuous_moll.comp (continuous_const.sub continuous_id)).mul hg0).aestronglyMeasurable)
    (((continuous_moll.comp (continuous_const.sub continuous_id)).mul hg0).intervalIntegrable _ _)
    ((continuous_moll1.comp (continuous_const.sub continuous_id)).mul hg0).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ _ x' _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_moll1_le hη _) (abs_g0_le hu hM hnn hle hη ha ξ y)
        (abs_nonneg _) (by positivity))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun ξ _ x' _ ↦ by
      have hd := (hasDerivAt_moll hη (x' - ξ)).comp x' ((hasDerivAt_id x').sub_const ξ)
      simpa using hd.mul_const (g0 u η a ξ y))
  exact hres.2

lemma hasDerivAt_vFixedX_x {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    {M : ℝ} (hM : 0 ≤ M) (hnn : ∀ x y, 0 ≤ u x y) (hle : ∀ x y, u x y ≤ M)
    {η a : ℝ} (hη : 0 < η) (ha : 0 < a) (x y : ℝ) :
    HasDerivAt (fun x' ↦ vFixedX u η a x' y) (vFixedXX u η a x y) x := by
  have hg0 : Continuous (fun ξ ↦ g0 u η a ξ y) :=
    (continuous_g0 hu η a).comp (continuous_id.prodMk continuous_const)
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (-2 : ℝ)) (b := 3)
    (F := fun x' ξ ↦ moll1 η (x' - ξ) * g0 u η a ξ y)
    (F' := fun x' ξ ↦ moll2 η (x' - ξ) * g0 u η a ξ y)
    (bound := fun _ ↦ (27 * η⁻¹ ^ 3) * (3 * a * (2 * η⁻¹ * M))) (x₀ := x)
    (s := Set.univ) univ_mem
    (Filter.Eventually.of_forall fun x' ↦
      ((continuous_moll1.comp (continuous_const.sub continuous_id)).mul hg0).aestronglyMeasurable)
    (((continuous_moll1.comp (continuous_const.sub continuous_id)).mul hg0).intervalIntegrable _ _)
    ((continuous_moll2.comp (continuous_const.sub continuous_id)).mul hg0).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ _ x' _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_moll2_le hη _) (abs_g0_le hu hM hnn hle hη ha ξ y)
        (abs_nonneg _) (by positivity))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun ξ _ x' _ ↦ by
      have hd := (hasDerivAt_moll1 hη (x' - ξ)).comp x' ((hasDerivAt_id x').sub_const ξ)
      simpa using hd.mul_const (g0 u η a ξ y))
  exact hres.2

lemma hasDerivAt_vFixed_y {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    {M : ℝ} (hM : 0 ≤ M) (hnn : ∀ x y, 0 ≤ u x y) (hle : ∀ x y, u x y ≤ M)
    {η a : ℝ} (hη : 0 < η) (ha : 0 < a) (x y : ℝ) :
    HasDerivAt (fun y' ↦ vFixed u η a x y') (vFixedY u η a x y) y := by
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (-2 : ℝ)) (b := 3)
    (F := fun y' ξ ↦ moll η (x - ξ) * g0 u η a ξ y')
    (F' := fun y' ξ ↦ moll η (x - ξ) * g1 u η a ξ y')
    (bound := fun _ ↦ (2 * η⁻¹) * (3 * a * (7 * η⁻¹ ^ 2 * M))) (x₀ := y)
    (s := Set.univ) univ_mem
    (Filter.Eventually.of_forall fun y' ↦
      ((continuous_moll.comp (continuous_const.sub continuous_id)).mul
        ((continuous_g0 hu η a).comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
    (((continuous_moll.comp (continuous_const.sub continuous_id)).mul
      ((continuous_g0 hu η a).comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _)
    ((continuous_moll.comp (continuous_const.sub continuous_id)).mul
      ((continuous_g1 hu η a).comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ _ y' _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_moll_le hη _) (abs_g1_le hu hM hnn hle hη ha ξ y')
        (abs_nonneg _) (by positivity))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun ξ _ y' _ ↦
      (hasDerivAt_g0 hu hM hnn hle hη ξ y').const_mul _)
  exact hres.2

lemma hasDerivAt_vFixedY_y {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    {M : ℝ} (hM : 0 ≤ M) (hnn : ∀ x y, 0 ≤ u x y) (hle : ∀ x y, u x y ≤ M)
    {η a : ℝ} (hη : 0 < η) (ha : 0 < a) (x y : ℝ) :
    HasDerivAt (fun y' ↦ vFixedY u η a x y') (vFixedYY u η a x y) y := by
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (-2 : ℝ)) (b := 3)
    (F := fun y' ξ ↦ moll η (x - ξ) * g1 u η a ξ y')
    (F' := fun y' ξ ↦ moll η (x - ξ) * g2 u η a ξ y')
    (bound := fun _ ↦ (2 * η⁻¹) * (3 * a * (27 * η⁻¹ ^ 3 * M))) (x₀ := y)
    (s := Set.univ) univ_mem
    (Filter.Eventually.of_forall fun y' ↦
      ((continuous_moll.comp (continuous_const.sub continuous_id)).mul
        ((continuous_g1 hu η a).comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
    (((continuous_moll.comp (continuous_const.sub continuous_id)).mul
      ((continuous_g1 hu η a).comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _)
    ((continuous_moll.comp (continuous_const.sub continuous_id)).mul
      ((continuous_g2 hu η a).comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ _ y' _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_moll_le hη _) (abs_g2_le hu hM hnn hle hη ha ξ y')
        (abs_nonneg _) (by positivity))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun ξ _ y' _ ↦
      (hasDerivAt_g1 hu hM hnn hle hη ξ y').const_mul _)
  exact hres.2

lemma mollify2D_periodic {u : ℝ → ℝ → ℝ} (hper : ∀ x y, u (x + 1) y = u x y)
    (η x y : ℝ) : mollify2D u η (x + 1) y = mollify2D u η x y := by
  unfold mollify2D
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [show x + 1 - s = (x - s) + 1 by ring, hper]

lemma mollify2D_nonneg_le {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    {M : ℝ} (hnn : ∀ x y, 0 ≤ u x y) (hle : ∀ x y, u x y ≤ M)
    {η : ℝ} (hη : 0 < η) (x y : ℝ) :
    0 ≤ mollify2D u η x y ∧ mollify2D u η x y ≤ M := by
  have hinner_nn : ∀ s, 0 ≤ ∫ t in (-η)..η, moll η t * u (x - s) (y - t) := fun s ↦
    intervalIntegral.integral_nonneg (by linarith) fun t _ ↦
      mul_nonneg (moll_nonneg hη t) (hnn _ _)
  have hinner_le : ∀ s, ∫ t in (-η)..η, moll η t * u (x - s) (y - t) ≤ M := by
    intro s
    have hcont : Continuous (fun t ↦ moll η t * u (x - s) (y - t)) :=
      continuous_moll.mul (hu.comp (continuous_const.prodMk (continuous_const.sub continuous_id)))
    calc ∫ t in (-η)..η, moll η t * u (x - s) (y - t)
        ≤ ∫ t in (-η)..η, moll η t * M :=
          intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
            ((continuous_moll.mul continuous_const).intervalIntegrable _ _) fun t _ ↦
              mul_le_mul_of_nonneg_left (hle _ _) (moll_nonneg hη t)
      _ = M := by rw [intervalIntegral.integral_mul_const, integral_moll hη, one_mul]
  have houter_cont : Continuous (fun s ↦ moll η s * ∫ t in (-η)..η, moll η t * u (x - s) (y - t)) :=
    continuous_moll.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((continuous_moll.comp continuous_snd).mul
        (hu.comp ((continuous_const.sub continuous_fst).prodMk
          (continuous_const.sub continuous_snd)))) (-η) η)
  refine ⟨intervalIntegral.integral_nonneg (by linarith) fun s _ ↦
      mul_nonneg (moll_nonneg hη s) (hinner_nn s), ?_⟩
  calc mollify2D u η x y
      ≤ ∫ s in (-η)..η, moll η s * M :=
        intervalIntegral.integral_mono_on (by linarith) (houter_cont.intervalIntegrable _ _)
          ((continuous_moll.mul continuous_const).intervalIntegrable _ _) fun s _ ↦
            mul_le_mul_of_nonneg_left (hinner_le s) (moll_nonneg hη s)
    _ = M := by rw [intervalIntegral.integral_mul_const, integral_moll hη, one_mul]

lemma vFixedX_one_eq_zero {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    (hper : ∀ x y, u (x + 1) y = u x y)
    {M : ℝ} (hM : 0 ≤ M) (hnn : ∀ x y, 0 ≤ u x y) (hle : ∀ x y, u x y ≤ M)
    {η a : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hηa : η ≤ a / 8)
    {y : ℝ} (hy : |y| ≤ (11 / 8 : ℝ) * a) :
    vFixedX u η a 1 y = vFixedX u η a 0 y := by
  have ha : 0 < a := by linarith
  have heq : (fun x ↦ vFixed u η a (x + 1) y) =ᶠ[𝓝 (0 : ℝ)] fun x ↦ vFixed u η a x y := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)]
      with x hx
    have hx1 : x + 1 ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx0 : x ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [← mollify2D_eq_fixed hu hη hη1 hηa hx1 hy,
      ← mollify2D_eq_fixed hu hη hη1 hηa hx0 hy,
      mollify2D_periodic hper]
  have hd1 : HasDerivAt (fun x ↦ vFixed u η a (x + 1) y) (vFixedX u η a 1 y) 0 := by
    have hc := (hasDerivAt_vFixed_x hu hM hnn hle hη ha (0 + 1) y).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).add_const 1)
    rw [zero_add, mul_one] at hc
    exact hc
  have hd0 : HasDerivAt (fun x ↦ vFixed u η a x y) (vFixedX u η a 0 y) 0 :=
    hasDerivAt_vFixed_x hu hM hnn hle hη ha 0 y
  exact (hd1.congr_of_eventuallyEq heq.symm).unique hd0


/-! ### 3. Subharmonicity Inheritance, Uniform Approximation, and Derivative Bounds -/

lemma intervalIntegral_swap_continuous {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ x in a..b, ∫ y in c..d, f x y = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

lemma mollify2D_subharmonic {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    {η a r₀ : ℝ} (hη : 0 < η) (hηa : η ≤ a / 8) (_hr₀ : 0 < r₀)
    (hsub : ∀ x y, |y| ≤ (3 / 2 : ℝ) * a → ∀ r ∈ Ioo 0 r₀,
      u x y ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        u (x + r * Real.cos θ) (y + r * Real.sin θ))
    {x₀ y₀ r : ℝ} (hy₀ : |y₀| ≤ (5 / 4 : ℝ) * a) (hr : r ∈ Ioo 0 r₀) :
    mollify2D u η x₀ y₀ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      mollify2D u η (x₀ + r * Real.cos θ) (y₀ + r * Real.sin θ) := by
  have ha : 0 < a := by linarith
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have h1 : ∀ s ∈ Icc (-η) η, ∀ t ∈ Icc (-η) η,
      moll η t * u (x₀ - s) (y₀ - t) ≤
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
          moll η t * u (x₀ + r * Real.cos θ - s) (y₀ + r * Real.sin θ - t) := by
    intro s _ t ht
    have hyt : |y₀ - t| ≤ (3 / 2 : ℝ) * a := by
      have htb : |t| ≤ η := abs_le.mpr ht
      calc |y₀ - t| ≤ |y₀| + |t| := abs_sub y₀ t
        _ ≤ (5 / 4 : ℝ) * a + a / 8 := by linarith
        _ ≤ (3 / 2 : ℝ) * a := by linarith
    have hu_le := hsub (x₀ - s) (y₀ - t) hyt r hr
    have hmul := mul_le_mul_of_nonneg_left hu_le (moll_nonneg hη t)
    calc moll η t * u (x₀ - s) (y₀ - t)
        ≤ moll η t * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
            u (x₀ - s + r * Real.cos θ) (y₀ - t + r * Real.sin θ)) := hmul
      _ = (2 * Real.pi)⁻¹ * (moll η t * ∫ θ in (0 : ℝ)..2 * Real.pi,
            u (x₀ - s + r * Real.cos θ) (y₀ - t + r * Real.sin θ)) := by ring
      _ = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
            moll η t * u (x₀ + r * Real.cos θ - s) (y₀ + r * Real.sin θ - t) := by
          rw [← intervalIntegral.integral_const_mul]
          congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          congr 1; ring_nf
  have hinner : ∀ s ∈ Icc (-η) η,
      ∫ t in (-η)..η, moll η t * u (x₀ - s) (y₀ - t) ≤
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
          ∫ t in (-η)..η, moll η t * u (x₀ + r * Real.cos θ - s) (y₀ + r * Real.sin θ - t) := by
    intro s hs
    have hcont_tθ : Continuous (Function.uncurry fun t θ ↦
        moll η t * u (x₀ + r * Real.cos θ - s) (y₀ + r * Real.sin θ - t)) :=
      (continuous_moll.comp continuous_fst).mul (hu.comp
        (((continuous_const.add (continuous_const.mul
          (Real.continuous_cos.comp continuous_snd))).sub
          continuous_const).prodMk
        ((continuous_const.add (continuous_const.mul (Real.continuous_sin.comp continuous_snd))).sub
          continuous_fst)))
    have hcont_rhs : Continuous (fun t ↦ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        moll η t * u (x₀ + r * Real.cos θ - s) (y₀ + r * Real.sin θ - t)) :=
      continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_tθ _ _)
    have hcont_lhs : Continuous (fun t ↦ moll η t * u (x₀ - s) (y₀ - t)) :=
      continuous_moll.mul (hu.comp (continuous_const.prodMk (continuous_const.sub continuous_id)))
    calc ∫ t in (-η)..η, moll η t * u (x₀ - s) (y₀ - t)
        ≤ ∫ t in (-η)..η, (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
            moll η t * u (x₀ + r * Real.cos θ - s) (y₀ + r * Real.sin θ - t) :=
          intervalIntegral.integral_mono_on (by linarith) (hcont_lhs.intervalIntegrable _ _)
            (hcont_rhs.intervalIntegrable _ _) fun t ht ↦ h1 s hs t ht
      _ = (2 * Real.pi)⁻¹ * ∫ t in (-η)..η, ∫ θ in (0 : ℝ)..2 * Real.pi,
            moll η t * u (x₀ + r * Real.cos θ - s) (y₀ + r * Real.sin θ - t) :=
          intervalIntegral.integral_const_mul _ _
      _ = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ t in (-η)..η,
            moll η t * u (x₀ + r * Real.cos θ - s) (y₀ + r * Real.sin θ - t) := by
          rw [intervalIntegral_swap_continuous hcont_tθ (by linarith) h2pi]
  have hcont_sθ : Continuous (Function.uncurry fun s θ ↦
      moll η s * ∫ t in (-η)..η,
        moll η t * u (x₀ + r * Real.cos θ - s) (y₀ + r * Real.sin θ - t)) := by
    refine (continuous_moll.comp continuous_fst).mul ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    exact (continuous_moll.comp continuous_snd).mul (hu.comp
      (((continuous_const.add (continuous_const.mul
          (Real.continuous_cos.comp (continuous_snd.comp continuous_fst)))).sub
          (continuous_fst.comp continuous_fst)).prodMk
       ((continuous_const.add (continuous_const.mul
          (Real.continuous_sin.comp (continuous_snd.comp continuous_fst)))).sub
          continuous_snd)))
  have hcont_lhs : Continuous (fun s ↦ moll η s * ∫ t in (-η)..η, moll η t * u (x₀ - s) (y₀ - t)) :=
    continuous_moll.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((continuous_moll.comp continuous_snd).mul
        (hu.comp ((continuous_const.sub continuous_fst).prodMk
          (continuous_const.sub continuous_snd)))) (-η) η)
  have hcont_rhs : Continuous (fun s ↦ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      moll η s * ∫ t in (-η)..η,
        moll η t * u (x₀ + r * Real.cos θ - s) (y₀ + r * Real.sin θ - t)) :=
    continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_sθ _ _)
  calc mollify2D u η x₀ y₀
      ≤ ∫ s in (-η)..η, (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
          moll η s * ∫ t in (-η)..η,
            moll η t * u (x₀ + r * Real.cos θ - s) (y₀ + r * Real.sin θ - t) := by
        refine intervalIntegral.integral_mono_on (by linarith) (hcont_lhs.intervalIntegrable _ _)
          (hcont_rhs.intervalIntegrable _ _) fun s hs ↦ ?_
        have hm := mul_le_mul_of_nonneg_left (hinner s hs) (moll_nonneg hη s)
        calc moll η s * ∫ t in (-η)..η, moll η t * u (x₀ - s) (y₀ - t)
            ≤ (2 * Real.pi)⁻¹ * (moll η s * ∫ θ in (0 : ℝ)..2 * Real.pi,
                ∫ t in (-η)..η,
                  moll η t * u (x₀ + r * Real.cos θ - s) (y₀ + r * Real.sin θ - t)) := by linarith
          _ = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
                moll η s * ∫ t in (-η)..η,
                  moll η t * u (x₀ + r * Real.cos θ - s) (y₀ + r * Real.sin θ - t) := by
              rw [← intervalIntegral.integral_const_mul]
    _ = (2 * Real.pi)⁻¹ * ∫ s in (-η)..η, ∫ θ in (0 : ℝ)..2 * Real.pi,
          moll η s * ∫ t in (-η)..η,
            moll η t * u (x₀ + r * Real.cos θ - s) (y₀ + r * Real.sin θ - t) :=
        intervalIntegral.integral_const_mul _ _
    _ = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
          mollify2D u η (x₀ + r * Real.cos θ) (y₀ + r * Real.sin θ) := by
        rw [intervalIntegral_swap_continuous hcont_sθ (by linarith) h2pi]; rfl


lemma exists_mollify2D_close {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    (hper : ∀ x y, u (x + 1) y = u x y) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ η > 0, η ≤ 1 / 4 ∧ η ≤ a / 8 ∧ ∀ x, |mollify2D u η x 0 - u x 0| ≤ δ := by
  have hunif := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) |>.uniformContinuousOn_of_continuous hu.continuousOn
  obtain ⟨d, hd_pos, hclose⟩ := Metric.uniformContinuousOn_iff.mp hunif δ hδ
  set η : ℝ := min (min (1 / 4) (a / 8)) (d / 2)
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hηa : η ≤ a / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hηd : η < d := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hd_pos)
  refine ⟨η, hη, hη1, hηa, fun x ↦ ?_⟩
  have hper_int : ∀ (k : ℤ) (x y : ℝ), u (x + (k : ℝ)) y = u x y := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x y; simp
    | succ n ih =>
      intro x y
      rw [show x + ((n + 1 : ℤ) : ℝ) = (x + ((n : ℤ) : ℝ)) + 1 by push_cast; ring, hper, ih]
    | pred n ih =>
      intro x y
      have h := ih (x - 1) y
      rw [show x - 1 + ((-n : ℤ) : ℝ) = x + ((-n - 1 : ℤ) : ℝ) by push_cast; ring] at h
      have h1 := hper (x - 1) y
      rw [sub_add_cancel] at h1
      exact h.trans h1.symm
  have hper_moll : ∀ (k : ℤ) (x : ℝ), mollify2D u η (x + (k : ℝ)) 0 = mollify2D u η x 0 := by
    intro k x
    unfold mollify2D
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show x + (k : ℝ) - s = (x - s) + (k : ℝ) by ring, hper_int]
  set k : ℤ := ⌊x⌋
  set x' : ℝ := x - (k : ℝ)
  have hx' : x' ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le x),
    by linarith [Int.lt_floor_add_one x]⟩
  have hx_eq : x = x' + (k : ℝ) := by dsimp [x']; ring
  rw [hx_eq, hper_moll, hper_int]
  have hconst : u x' 0 = ∫ s in (-η)..η, moll η s * ∫ t in (-η)..η, moll η t * u x' 0 := by
    simp_rw [intervalIntegral.integral_mul_const, integral_moll hη, one_mul]
  rw [hconst]
  unfold mollify2D
  have hcont_o1 : Continuous (fun s ↦ moll η s * ∫ t in (-η)..η, moll η t * u (x' - s) (0 - t)) :=
    continuous_moll.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((continuous_moll.comp continuous_snd).mul
        (hu.comp ((continuous_const.sub continuous_fst).prodMk
          (continuous_const.sub continuous_snd)))) (-η) η)
  have hcont_o2 : Continuous (fun s ↦ moll η s * ∫ t in (-η)..η, moll η t * u x' 0) :=
    continuous_moll.mul continuous_const
  rw [← intervalIntegral.integral_sub (hcont_o1.intervalIntegrable _ _)
    (hcont_o2.intervalIntegrable _ _)]
  have habs_le : |∫ s in (-η)..η,
      ((moll η s * ∫ t in (-η)..η, moll η t * u (x' - s) (0 - t)) -
        (moll η s * ∫ t in (-η)..η, moll η t * u x' 0))| ≤
      ∫ s in (-η)..η, moll η s * δ := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
    have hdiff_c : Continuous (fun s ↦
        (moll η s * ∫ t in (-η)..η, moll η t * u (x' - s) (0 - t)) -
          (moll η s * ∫ t in (-η)..η, moll η t * u x' 0)) := hcont_o1.sub hcont_o2
    refine intervalIntegral.integral_mono_on (by linarith)
      (hdiff_c.abs.intervalIntegrable _ _)
      ((continuous_moll.mul continuous_const).intervalIntegrable _ _) fun s hs ↦ ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (moll_nonneg hη s)]
    refine mul_le_mul_of_nonneg_left ?_ (moll_nonneg hη s)
    have hci1 : Continuous (fun t ↦ moll η t * u (x' - s) (0 - t)) :=
      continuous_moll.mul (hu.comp (continuous_const.prodMk (continuous_const.sub continuous_id)))
    have hci2 : Continuous (fun t ↦ moll η t * u x' 0) := continuous_moll.mul continuous_const
    rw [← intervalIntegral.integral_sub (hci1.intervalIntegrable _ _) (hci2.intervalIntegrable _ _)]
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
    calc ∫ t in (-η)..η, |moll η t * u (x' - s) (0 - t) - moll η t * u x' 0|
        ≤ ∫ t in (-η)..η, moll η t * δ := by
          refine intervalIntegral.integral_mono_on (by linarith)
            ((hci1.sub hci2).abs.intervalIntegrable _ _)
            ((continuous_moll.mul continuous_const).intervalIntegrable _ _) fun t ht ↦ ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (moll_nonneg hη t)]
          refine mul_le_mul_of_nonneg_left ?_ (moll_nonneg hη t)
          have hmem1 : (x' - s, 0 - t) ∈ Icc (-1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 1 :=
            ⟨⟨by linarith [hx'.1, hs.2, hη1], by linarith [hx'.2, hs.1, hη1]⟩,
             ⟨by linarith [ht.2, hη1], by linarith [ht.1, hη1]⟩⟩
          have hmem2 : (x', (0 : ℝ)) ∈ Icc (-1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 1 :=
            ⟨⟨by linarith [hx'.1], by linarith [hx'.2]⟩, ⟨by norm_num, by norm_num⟩⟩
          have hdist : dist (x' - s, 0 - t) (x', (0 : ℝ)) < d := by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
            simp only [sub_sub_cancel_left, zero_sub, sub_zero, abs_neg]
            exact max_lt (lt_of_le_of_lt (abs_le.mpr hs) hηd) (lt_of_le_of_lt (abs_le.mpr ht) hηd)
          exact (hclose _ hmem1 _ hmem2 hdist).le
      _ = δ := by rw [intervalIntegral.integral_mul_const, integral_moll hη, one_mul]
  exact habs_le.trans_eq (by rw [intervalIntegral.integral_mul_const, integral_moll hη, one_mul])


lemma vLap_def (u : ℝ → ℝ → ℝ) (η a x y : ℝ) :
    vLap u η a x y = vFixedXX u η a x y + vFixedYY u η a x y := rfl

private lemma abs_x_integral_le {K : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hK : ∀ t, |K t| ≤ C₁) (hG : ∀ ξ y, |G ξ y| ≤ C₂)
    (x y : ℝ) :
    |∫ ξ in (-2 : ℝ)..3, K (x - ξ) * G ξ y| ≤ 5 * (C₁ * C₂) := by
  have hb : ∀ ξ ∈ uIoc (-2 : ℝ) 3, ‖K (x - ξ) * G ξ y‖ ≤ C₁ * C₂ := by
    intro ξ _; rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hK _) (hG ξ y) (abs_nonneg _) hC₁
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs] at h
  have h5 : |(3 : ℝ) - (-2)| = 5 := by norm_num
  rw [h5] at h; linarith

lemma abs_vFixedXX_le {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    {M : ℝ} (hM : 0 ≤ M) (hnn : ∀ x y, 0 ≤ u x y) (hle : ∀ x y, u x y ≤ M)
    {η a : ℝ} (hη : 0 < η) (ha : 0 < a) (x y : ℝ) :
    |vFixedXX u η a x y| ≤ 5 * ((27 * η⁻¹ ^ 3) * (3 * a * (2 * η⁻¹ * M))) :=
  abs_x_integral_le (by positivity) (abs_moll2_le hη) (abs_g0_le hu hM hnn hle hη ha) x y

lemma abs_vFixedY_le {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    {M : ℝ} (hM : 0 ≤ M) (hnn : ∀ x y, 0 ≤ u x y) (hle : ∀ x y, u x y ≤ M)
    {η a : ℝ} (hη : 0 < η) (ha : 0 < a) (x y : ℝ) :
    |vFixedY u η a x y| ≤ 5 * ((2 * η⁻¹) * (3 * a * (7 * η⁻¹ ^ 2 * M))) :=
  abs_x_integral_le (by positivity) (abs_moll_le hη) (abs_g1_le hu hM hnn hle hη ha) x y

lemma abs_vFixedYY_le {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    {M : ℝ} (hM : 0 ≤ M) (hnn : ∀ x y, 0 ≤ u x y) (hle : ∀ x y, u x y ≤ M)
    {η a : ℝ} (hη : 0 < η) (ha : 0 < a) (x y : ℝ) :
    |vFixedYY u η a x y| ≤ 5 * ((2 * η⁻¹) * (3 * a * (27 * η⁻¹ ^ 3 * M))) :=
  abs_x_integral_le (by positivity) (abs_moll_le hη) (abs_g2_le hu hM hnn hle hη ha) x y

end

end Dynamics
