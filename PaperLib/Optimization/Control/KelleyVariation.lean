module

public import PaperLib.Optimization.Control.SingularControl
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Calculus.SecondOrderTaylor
import PaperLib.Analysis.Convex.HessianTaylor
import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Kelley Second-Order Needle-Pulse Variation Limit

Second-order needle-pulse perturbation expansion and variational limit inequality
(`Dynamics.kelley_secondOrder_limit`) along interior singular arcs of control-affine Mayer optimal
control problems `x'(t) = Q(x(t)) + u(t) • P(x(t))` in finite-dimensional real inner product spaces.

## Main declarations

- `Dynamics.kelleyPulse`, `Dynamics.kelleyPulse_def`, `Dynamics.kelleyPulse_apply`,
  `Dynamics.abs_kelleyPulse_le_one`, `Dynamics.kelleyPulse_eq_zero_of_notMem`,
  `Dynamics.stronglyMeasurable_kelleyPulse`.
- `Dynamics.kelleyHat`, `Dynamics.kelleyHat_def`, `Dynamics.kelleyHat_apply`,
  `Dynamics.kelleyHat_nonneg`, `Dynamics.kelleyHat_le`, `Dynamics.kelleyHat_eq_zero_of_le_left`,
  `Dynamics.kelleyHat_eq_zero_of_right_le`, `Dynamics.kelleyHat_eq_zero_of_notMem`,
  `Dynamics.lipschitzWith_kelleyHat`, `Dynamics.ae_hasDerivAt_kelleyHat`,
  `Dynamics.integral_kelleyHat`, `Dynamics.integral_kelleyHat_sq`.
- `Dynamics.switchingBracketP_identity`, `Dynamics.bilinear_sub_norm_le`,
  `Dynamics.integrableOn_smul_continuousOn`, `Dynamics.kelley_secondOrder_limit`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Dynamics

section KelleyHelpers

/-- Antisymmetric second-order needle pulse `1_{(t₀ - h, t₀]} - 1_{(t₀, t₀ + h]}` centered at
`t₀` with half-width `h`. -/
noncomputable def kelleyPulse (t₀ h t : ℝ) : ℝ :=
  Set.indicator (Ioc (t₀ - h) t₀) (fun _ ↦ 1) t -
    Set.indicator (Ioc t₀ (t₀ + h)) (fun _ ↦ 1) t

/-- Definitional unfolding of `Dynamics.kelleyPulse`. -/
lemma kelleyPulse_def (t₀ h : ℝ) :
    kelleyPulse t₀ h = fun t ↦
      Set.indicator (Ioc (t₀ - h) t₀) (fun _ ↦ 1) t -
        Set.indicator (Ioc t₀ (t₀ + h)) (fun _ ↦ 1) t :=
  rfl

/-- Pointwise evaluation of `Dynamics.kelleyPulse`. -/
@[simp, grind =]
lemma kelleyPulse_apply (t₀ h t : ℝ) :
    kelleyPulse t₀ h t =
      Set.indicator (Ioc (t₀ - h) t₀) (fun _ ↦ 1) t -
        Set.indicator (Ioc t₀ (t₀ + h)) (fun _ ↦ 1) t :=
  rfl

/-- Piecewise-linear Goh hat primitive `max 0 (h - |t - t₀|)` whose weak derivative is
`kelleyPulse t₀ h`. -/
noncomputable def kelleyHat (t₀ h t : ℝ) : ℝ :=
  max 0 (h - |t - t₀|)

/-- Definitional unfolding of `Dynamics.kelleyHat`. -/
lemma kelleyHat_def (t₀ h : ℝ) :
    kelleyHat t₀ h = fun t ↦ max 0 (h - |t - t₀|) :=
  rfl

/-- Pointwise evaluation of `Dynamics.kelleyHat`. -/
@[simp, grind =]
lemma kelleyHat_apply (t₀ h t : ℝ) :
    kelleyHat t₀ h t = max 0 (h - |t - t₀|) :=
  rfl

/-- Pointwise bound `|kelleyPulse t₀ h t| ≤ 1`. -/
lemma abs_kelleyPulse_le_one (t₀ h t : ℝ) : |kelleyPulse t₀ h t| ≤ 1 := by
  dsimp only [kelleyPulse]
  by_cases h1 : t ∈ Ioc (t₀ - h) t₀
  · have h2 : t ∉ Ioc t₀ (t₀ + h) := fun hmem ↦ not_le.mpr hmem.1 h1.2
    simp [indicator_of_mem h1, indicator_of_notMem h2]
  · by_cases h2 : t ∈ Ioc t₀ (t₀ + h)
    · simp [indicator_of_notMem h1, indicator_of_mem h2]
    · simp [indicator_of_notMem h1, indicator_of_notMem h2]

/-- `kelleyPulse t₀ h` vanishes outside `Ioc (t₀ - h) (t₀ + h)`. -/
lemma kelleyPulse_eq_zero_of_notMem {t₀ h t : ℝ} (hh : 0 ≤ h)
    (ht : t ∉ Ioc (t₀ - h) (t₀ + h)) : kelleyPulse t₀ h t = 0 := by
  have h1 : t ∉ Ioc (t₀ - h) t₀ := fun hmem ↦ ht ⟨hmem.1, hmem.2.trans (by linarith)⟩
  have h2 : t ∉ Ioc t₀ (t₀ + h) := fun hmem ↦ ht ⟨by linarith [hmem.1], hmem.2⟩
  simp [kelleyPulse, indicator_of_notMem h1, indicator_of_notMem h2]

/-- Strong measurability of `kelleyPulse t₀ h`. -/
lemma stronglyMeasurable_kelleyPulse (t₀ h : ℝ) : StronglyMeasurable (kelleyPulse t₀ h) :=
  (stronglyMeasurable_const.indicator measurableSet_Ioc).sub
    (stronglyMeasurable_const.indicator measurableSet_Ioc)

/-- Nonnegativity `0 ≤ kelleyHat t₀ h t`. -/
lemma kelleyHat_nonneg (t₀ h t : ℝ) : 0 ≤ kelleyHat t₀ h t :=
  le_max_left _ _

/-- Upper bound `kelleyHat t₀ h t ≤ h` for `0 ≤ h`. -/
lemma kelleyHat_le {t₀ h : ℝ} (hh : 0 ≤ h) (t : ℝ) : kelleyHat t₀ h t ≤ h :=
  max_le hh (sub_le_self h (abs_nonneg _))

/-- `kelleyHat t₀ h t = 0` for `t ≤ t₀ - h`. -/
lemma kelleyHat_eq_zero_of_le_left {t₀ h t : ℝ} (ht : t ≤ t₀ - h) :
    kelleyHat t₀ h t = 0 :=
  max_eq_left (by linarith [neg_le_abs (t - t₀)])

/-- `kelleyHat t₀ h t = 0` for `t₀ + h ≤ t`. -/
lemma kelleyHat_eq_zero_of_right_le {t₀ h t : ℝ} (ht : t₀ + h ≤ t) :
    kelleyHat t₀ h t = 0 :=
  max_eq_left (by linarith [le_abs_self (t - t₀)])

/-- `kelleyHat t₀ h t = 0` outside `(t₀ - h, t₀ + h)`. -/
lemma kelleyHat_eq_zero_of_notMem {t₀ h t : ℝ} (ht : t ∉ Ioo (t₀ - h) (t₀ + h)) :
    kelleyHat t₀ h t = 0 := by
  by_cases hlt : t ≤ t₀ - h
  · exact kelleyHat_eq_zero_of_le_left hlt
  · push Not at hlt
    exact kelleyHat_eq_zero_of_right_le (by by_contra hgt; push Not at hgt; exact ht ⟨hlt, hgt⟩)

/-- `kelleyHat t₀ h` is `1`-Lipschitz. -/
lemma lipschitzWith_kelleyHat (t₀ h : ℝ) : LipschitzWith 1 (kelleyHat t₀ h) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  have h1 : |(h - |s - t₀|) - (h - |t - t₀|)| ≤ |s - t| := by
    rw [show (h - |s - t₀|) - (h - |t - t₀|) = |t - t₀| - |s - t₀| by ring]
    exact (abs_abs_sub_abs_le_abs_sub (t - t₀) (s - t₀)).trans_eq
      (by rw [show (t - t₀) - (s - t₀) = t - s by ring, abs_sub_comm])
  dsimp only [kelleyHat]
  by_cases hs : 0 ≤ h - |s - t₀| <;> by_cases ht : 0 ≤ h - |t - t₀|
  · rwa [max_eq_right hs, max_eq_right ht]
  · push Not at ht
    rw [max_eq_right hs, max_eq_left ht.le, sub_zero, abs_of_nonneg hs]
    exact le_trans (by linarith [le_abs_self (h - |s - t₀| - (h - |t - t₀|))]) h1
  · push Not at hs
    rw [max_eq_left hs.le, max_eq_right ht, zero_sub, abs_neg, abs_of_nonneg ht]
    rw [abs_sub_comm] at h1
    exact le_trans (by linarith [le_abs_self (h - |t - t₀| - (h - |s - t₀|))]) h1
  · push Not at hs ht; simp [max_eq_left hs.le, max_eq_left ht.le]

private lemma hasDerivAt_kelleyHat {t₀ h t : ℝ} (hh : 0 < h)
    (ht : t ∉ ({t₀ - h, t₀, t₀ + h} : Finset ℝ)) :
    HasDerivAt (kelleyHat t₀ h) (kelleyPulse t₀ h t) t := by
  have hne1 : t ≠ t₀ - h := fun h_eq ↦ ht (by simp [h_eq])
  have hne2 : t ≠ t₀ := fun h_eq ↦ ht (by simp [h_eq])
  have hne3 : t ≠ t₀ + h := fun h_eq ↦ ht (by simp [h_eq])
  rcases lt_or_gt_of_ne hne1 with h_lt1 | h_gt1
  · rw [kelleyPulse_eq_zero_of_notMem hh.le fun hm ↦ not_lt.mpr h_lt1.le hm.1]
    refine (hasDerivAt_const t 0).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h_lt1] with s hs; exact kelleyHat_eq_zero_of_le_left hs.le
  · rcases lt_or_gt_of_ne hne2 with h_lt2 | h_gt2
    · have hp1 : kelleyPulse t₀ h t = 1 := by
        dsimp only [kelleyPulse]
        rw [indicator_of_mem (⟨h_gt1, h_lt2.le⟩ : t ∈ Ioc (t₀ - h) t₀),
          indicator_of_notMem (fun hm : t ∈ Ioc t₀ (t₀ + h) ↦ lt_asymm h_lt2 hm.1), sub_zero]
      rw [hp1]
      refine ((hasDerivAt_id t).sub_const (t₀ - h) |>.congr_deriv
        (by simp)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds h_gt1 h_lt2] with s hs
      dsimp only [kelleyHat, id_eq]
      rw [abs_of_neg (by linarith [hs.2]), max_eq_right (by linarith [hs.1])]; ring
    · rcases lt_or_gt_of_ne hne3 with h_lt3 | h_gt3
      · have hp_neg : kelleyPulse t₀ h t = -1 := by
          dsimp only [kelleyPulse]
          rw [indicator_of_notMem (fun hm : t ∈ Ioc (t₀ - h) t₀ ↦ not_lt.mpr hm.2 h_gt2),
            indicator_of_mem (⟨h_gt2, h_lt3.le⟩ : t ∈ Ioc t₀ (t₀ + h)), zero_sub]
        rw [hp_neg]
        refine ((hasDerivAt_id t).const_sub (t₀ + h) |>.congr_deriv
          (by simp)).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds h_gt2 h_lt3] with s hs
        dsimp only [kelleyHat, id_eq]
        rw [abs_of_pos (by linarith [hs.1]), max_eq_right (by linarith [hs.2])]; ring
      · rw [kelleyPulse_eq_zero_of_notMem hh.le fun hm ↦ not_lt.mpr hm.2 h_gt3]
        refine (hasDerivAt_const t 0).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds h_gt3] with s hs; exact kelleyHat_eq_zero_of_right_le hs.le

/-- Almost-everywhere differentiability of `kelleyHat t₀ h` with derivative `kelleyPulse t₀ h`. -/
lemma ae_hasDerivAt_kelleyHat {t₀ h : ℝ} (hh : 0 < h) :
    ∀ᵐ t ∂volume, HasDerivAt (kelleyHat t₀ h) (kelleyPulse t₀ h t) t := by
  have hnull : ∀ᵐ t ∂volume, t ∉ ({t₀ - h, t₀, t₀ + h} : Finset ℝ) := by
    rw [ae_iff]
    simpa only [not_not, ← Finset.mem_coe, ofPred_mem_eq] using
      ({t₀ - h, t₀, t₀ + h} : Finset ℝ).finite_toSet.measure_zero volume
  filter_upwards [hnull] with t ht; exact hasDerivAt_kelleyHat hh ht

private lemma integral_kelleyHat_pow {a b t₀ h : ℝ} (hh : 0 ≤ h)
    (hsub : Icc (t₀ - h) (t₀ + h) ⊆ Icc a b) (k : ℕ) (hk : 1 ≤ k) :
    ∫ t in a..b, (kelleyHat t₀ h t) ^ k = (2 / ((k : ℝ) + 1)) * h ^ (k + 1) := by
  have hle1 : a ≤ t₀ - h := (hsub ⟨le_rfl, by linarith⟩).1
  have hle2 : t₀ - h ≤ t₀ := by linarith
  have hle3 : t₀ ≤ t₀ + h := by linarith
  have hle4 : t₀ + h ≤ b := (hsub ⟨by linarith, le_rfl⟩).2
  have hab : a ≤ b := hle1.trans (hle2.trans (hle3.trans hle4))
  have hint_all : IntervalIntegrable (fun t ↦ (kelleyHat t₀ h t) ^ k) volume a b :=
    ((lipschitzWith_kelleyHat t₀ h).continuous.pow k).intervalIntegrable a b
  have hm_l : t₀ - h ∈ uIcc a b := uIcc_of_le hab ▸ hsub ⟨le_rfl, by linarith⟩
  have hm_0 : t₀ ∈ uIcc a b := uIcc_of_le hab ▸ hsub ⟨by linarith, by linarith⟩
  have hm_r : t₀ + h ∈ uIcc a b := uIcc_of_le hab ▸ hsub ⟨by linarith, le_rfl⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc hm_r))
    (hint_all.mono_set (uIcc_subset_uIcc hm_r right_mem_uIcc))
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc hm_l))
    (hint_all.mono_set (uIcc_subset_uIcc hm_l hm_r))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hint_all.mono_set (uIcc_subset_uIcc hm_l hm_0))
    (hint_all.mono_set (uIcc_subset_uIcc hm_0 hm_r))
  have hkne : k ≠ 0 := by omega
  have hleft : ∫ t in a..(t₀ - h), (kelleyHat t₀ h t) ^ k = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le hle1] at ht; rw [kelleyHat_eq_zero_of_le_left ht.2, zero_pow hkne]
  have hright : ∫ t in (t₀ + h)..b, (kelleyHat t₀ h t) ^ k = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le hle4] at ht; rw [kelleyHat_eq_zero_of_right_le ht.1, zero_pow hkne]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hmid1 : ∫ t in (t₀ - h)..t₀, (kelleyHat t₀ h t) ^ k = h ^ (k + 1) / ((k : ℝ) + 1) := by
    have hcongr : ∫ t in (t₀ - h)..t₀, (kelleyHat t₀ h t) ^ k =
        ∫ t in (t₀ - h)..t₀, (t - (t₀ - h)) ^ k := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hle2] at ht; dsimp only [kelleyHat]
      rw [abs_of_nonpos (by linarith [ht.2]), max_eq_right (by linarith [ht.1])]; ring_nf
    rw [hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ (t - (t₀ - h)) ^ (k + 1) / ((k : ℝ) + 1))
      (f' := fun t : ℝ ↦ (t - (t₀ - h)) ^ k) (a := t₀ - h) (b := t₀)
      (fun t _ ↦ by
        have hd := (((hasDerivAt_id t).sub_const (t₀ - h)).pow (k + 1)).div_const ((k : ℝ) + 1)
        refine hd.congr_deriv ?_; push_cast; simp [hk1])
      (((continuous_id.sub continuous_const).pow k).intervalIntegrable _ _)
    rw [hftc, show t₀ - (t₀ - h) = h by ring, sub_self, zero_pow (Nat.succ_ne_zero k), zero_div,
      sub_zero]
  have hmid2 : ∫ t in t₀..(t₀ + h), (kelleyHat t₀ h t) ^ k = h ^ (k + 1) / ((k : ℝ) + 1) := by
    have hcongr : ∫ t in t₀..(t₀ + h), (kelleyHat t₀ h t) ^ k =
        ∫ t in t₀..(t₀ + h), ((t₀ + h) - t) ^ k := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hle3] at ht; dsimp only [kelleyHat]
      rw [abs_of_nonneg (by linarith [ht.1]), max_eq_right (by linarith [ht.2])]; ring_nf
    rw [hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ -((t₀ + h) - t) ^ (k + 1) / ((k : ℝ) + 1))
      (f' := fun t : ℝ ↦ ((t₀ + h) - t) ^ k) (a := t₀) (b := t₀ + h)
      (fun t _ ↦ by
        have hd :=
          ((((hasDerivAt_id t).const_sub (t₀ + h)).pow (k + 1)).neg).div_const ((k : ℝ) + 1)
        refine hd.congr_deriv ?_; push_cast; field_simp [hk1]; simp)
      (((continuous_const.sub continuous_id).pow k).intervalIntegrable _ _)
    rw [hftc, sub_self, zero_pow (Nat.succ_ne_zero k), neg_zero, zero_div, zero_sub, neg_div,
      neg_neg, show t₀ + h - t₀ = h by ring]
  rw [← hsplit, ← hsplit1, ← hsplit2, hleft, hright, hmid1, hmid2]; ring

/-- Total integral `∫ a..b, kelleyHat t₀ h = h ^ 2` when `[t₀ - h, t₀ + h] ⊆ [a, b]`. -/
lemma integral_kelleyHat {a b t₀ h : ℝ} (hh : 0 ≤ h)
    (hsub : Icc (t₀ - h) (t₀ + h) ⊆ Icc a b) :
    ∫ t in a..b, kelleyHat t₀ h t = h ^ 2 := by
  have h1 := integral_kelleyHat_pow hh hsub 1 le_rfl
  simp only [pow_one] at h1
  linarith

/-- Squared integral `∫ a..b, (kelleyHat t₀ h)^2 = (2 / 3) * h ^ 3` when
`[t₀ - h, t₀ + h] ⊆ [a, b]`. -/
lemma integral_kelleyHat_sq {a b t₀ h : ℝ} (hh : 0 ≤ h)
    (hsub : Icc (t₀ - h) (t₀ + h) ⊆ Icc a b) :
    ∫ t in a..b, (kelleyHat t₀ h t) ^ 2 = (2 / 3 : ℝ) * h ^ 3 := by
  simpa [show (2 : ℝ) + 1 = 3 by norm_num] using integral_kelleyHat_pow hh hsub 2 (by norm_num)

private noncomputable def clampBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (z : E) : E :=
  if ‖z‖ ≤ R then z else (R / ‖z‖) • z

private lemma clampBall_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {z : E} (hz : ‖z‖ ≤ R) : clampBall R z = z := by
  simp [clampBall, hz]

private lemma norm_clampBall_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (z : E) : ‖clampBall R z‖ ≤ R := by
  dsimp only [clampBall]
  split_ifs with hz
  · exact hz
  · push Not at hz
    have hz_pos : 0 < ‖z‖ := hR.trans_lt hz
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hz_pos.le),
      div_mul_cancel₀ _ hz_pos.ne']

private lemma lipschitzWith_clampBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) : LipschitzWith 2 (clampBall R : E → E) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
  dsimp only [clampBall]
  split_ifs with hx hy hy
  · linarith [norm_nonneg (x - y)]
  · push Not at hy
    have hy_pos : 0 < ‖y‖ := hR.trans_lt hy
    have hdiff : ‖y - (R / ‖y‖) • y‖ = ‖y‖ - R := by
      have hnn : 0 ≤ 1 - R / ‖y‖ := sub_nonneg.mpr ((div_le_one hy_pos).mpr hy.le)
      rw [show y - (R / ‖y‖) • y = (1 - R / ‖y‖) • y by rw [sub_smul, one_smul],
        norm_smul, Real.norm_of_nonneg hnn]
      field_simp [hy_pos.ne']
    have hbd : ‖y‖ - R ≤ ‖x - y‖ := by
      have htr := norm_sub_norm_le y x; rw [norm_sub_rev] at htr; linarith
    calc ‖x - (R / ‖y‖) • y‖
      _ = ‖(x - y) + (y - (R / ‖y‖) • y)‖ := by abel_nf
      _ ≤ ‖x - y‖ + ‖y - (R / ‖y‖) • y‖ := norm_add_le _ _
      _ ≤ 2 * ‖x - y‖ := by linarith [hdiff, hbd]
  · push Not at hx
    have hx_pos : 0 < ‖x‖ := hR.trans_lt hx
    have hdiff : ‖(R / ‖x‖) • x - x‖ = ‖x‖ - R := by
      have hnp : R / ‖x‖ - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one hx_pos).mpr hx.le)
      rw [show (R / ‖x‖) • x - x = (R / ‖x‖ - 1) • x by rw [sub_smul, one_smul],
        norm_smul, Real.norm_of_nonpos hnp]
      field_simp [hx_pos.ne']; ring
    have hbd : ‖x‖ - R ≤ ‖x - y‖ := by have htr := norm_sub_norm_le x y; linarith
    calc ‖(R / ‖x‖) • x - y‖
      _ = ‖((R / ‖x‖) • x - x) + (x - y)‖ := by abel_nf
      _ ≤ ‖(R / ‖x‖) • x - x‖ + ‖x - y‖ := norm_add_le _ _
      _ ≤ 2 * ‖x - y‖ := by linarith [hdiff, hbd]
  · push Not at hx hy
    have hx_pos : 0 < ‖x‖ := hR.trans_lt hx
    have hy_pos : 0 < ‖y‖ := hR.trans_lt hy
    have hsplit : (R / ‖x‖) • x - (R / ‖y‖) • y =
        (R / ‖x‖) • (x - y) + (R / ‖x‖ - R / ‖y‖) • y := by rw [smul_sub, sub_smul]; abel
    have hterm1 : ‖(R / ‖x‖) • (x - y)‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hx_pos.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hx_pos).mpr hx.le)
    have hterm2 : ‖(R / ‖x‖ - R / ‖y‖) • y‖ ≤ ‖x - y‖ := by
      rw [norm_smul, show R / ‖x‖ - R / ‖y‖ = R * (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) by
          field_simp [hx_pos.ne', hy_pos.ne'],
        Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hR, abs_of_pos (mul_pos hx_pos hy_pos)]
      calc (R * |‖y‖ - ‖x‖| / (‖x‖ * ‖y‖)) * ‖y‖
        _ = (R / ‖x‖) * |‖y‖ - ‖x‖| := by field_simp [hx_pos.ne', hy_pos.ne']
        _ ≤ 1 * ‖x - y‖ := mul_le_mul ((div_le_one hx_pos).mpr hx.le)
            (by rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y) (abs_nonneg _) zero_le_one
        _ = ‖x - y‖ := one_mul _
    calc ‖(R / ‖x‖) • x - (R / ‖y‖) • y‖
      _ ≤ ‖(R / ‖x‖) • (x - y)‖ + ‖(R / ‖x‖ - R / ‖y‖) • y‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ 2 * ‖x - y‖ := by linarith [hterm1, hterm2]

/-- **Goh cancellation identity for the second-order Kelley bracket.** Expands the
integration-by-parts and quadratic second-variation coefficients into `-⟪p, [P, [Q, P]](x)⟫`,
canceling the linear `u` terms via symmetry of `D²P(x)`. -/
lemma switchingBracketP_identity {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Q P : E → E} (hQ : ContDiff ℝ 2 Q) (hP : ContDiff ℝ 2 P)
    (x p : E) (u : ℝ) :
    -(inner ℝ (-((fderiv ℝ Q x + u • fderiv ℝ P x).adjoint p)) (fderiv ℝ P x (P x)) +
        inner ℝ p (fderiv ℝ (fun y ↦ fderiv ℝ P y (P y)) x (Q x + u • P x))) +
      2 * inner ℝ p (fderiv ℝ P x (VectorField.lieBracket ℝ Q P x)) +
      inner ℝ p
        (fderiv ℝ (fderiv ℝ Q) x (P x) (P x) + u • fderiv ℝ (fderiv ℝ P) x (P x) (P x)) =
      -inner ℝ p (switchingBracketP (fun z _ ↦ Q z) P x 0) := by
  have hDP_diff : DifferentiableAt ℝ (fderiv ℝ P) x :=
    (hP.contDiffAt.hasFDerivAt_fderiv le_rfl).differentiableAt
  have hDQ_diff : DifferentiableAt ℝ (fderiv ℝ Q) x :=
    (hQ.contDiffAt.hasFDerivAt_fderiv le_rfl).differentiableAt
  have hP_diff : DifferentiableAt ℝ P x := hP.differentiable (by norm_num) x
  have hQ_diff : DifferentiableAt ℝ Q x := hQ.differentiable (by norm_num) x
  have hG : fderiv ℝ (fun y ↦ fderiv ℝ P y (P y)) x (Q x + u • P x) =
      fderiv ℝ (fderiv ℝ P) x (Q x + u • P x) (P x) +
        fderiv ℝ P x (fderiv ℝ P x (Q x + u • P x)) := by
    have hd := hDP_diff.hasFDerivAt.clm_apply hP_diff.hasFDerivAt
    rw [hd.fderiv, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    abel
  have hQP_deriv : fderiv ℝ (fun y ↦ fderiv ℝ P y (Q y) - fderiv ℝ Q y (P y)) x (P x) =
      (fderiv ℝ (fderiv ℝ P) x (P x) (Q x) + fderiv ℝ P x (fderiv ℝ Q x (P x))) -
        (fderiv ℝ (fderiv ℝ Q) x (P x) (P x) + fderiv ℝ Q x (fderiv ℝ P x (P x))) := by
    have hd1 := hDP_diff.hasFDerivAt.clm_apply hQ_diff.hasFDerivAt
    have hd2 := hDQ_diff.hasFDerivAt.clm_apply hP_diff.hasFDerivAt
    have hsub_eq : (fun y ↦ fderiv ℝ P y (Q y) - fderiv ℝ Q y (P y)) =
        (fun y ↦ fderiv ℝ P y (Q y)) - fun y ↦ fderiv ℝ Q y (P y) := rfl
    rw [hsub_eq, (hd1.sub hd2).fderiv, sub_apply, add_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply]
    abel
  have hsymmP : fderiv ℝ (fderiv ℝ P) x (P x) (Q x) = fderiv ℝ (fderiv ℝ P) x (Q x) (P x) :=
    (hP.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (P x) (Q x)
  rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left, add_apply, smul_apply, hG,
    switchingBracketP_apply, switchingBracket₁_def]
  simp only [VectorField.lieBracket, hQP_deriv, hsymmP, map_add, map_sub, map_smul,
    add_apply, smul_apply, inner_add_right, inner_sub_right, inner_smul_right]
  ring

/-- Difference bound `‖B z z - B w w‖ ≤ ‖B‖ * (‖z‖ + ‖w‖) * ‖z - w‖` for a continuous
bilinear map `B : E →L[ℝ] E →L[ℝ] F`. -/
lemma bilinear_sub_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →L[ℝ] E →L[ℝ] F) (z w : E) :
    ‖B z z - B w w‖ ≤ ‖B‖ * (‖z‖ + ‖w‖) * ‖z - w‖ := by
  have hsplit : B z z - B w w = B (z - w) z + B w (z - w) := by
    simp only [map_sub, sub_apply]; abel
  have h1 : ‖B (z - w) z‖ ≤ ‖B‖ * ‖z - w‖ * ‖z‖ :=
    ((B (z - w)).le_opNorm z).trans (mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _))
  have h2 : ‖B w (z - w)‖ ≤ ‖B‖ * ‖w‖ * ‖z - w‖ :=
    ((B w).le_opNorm (z - w)).trans (mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _))
  rw [hsplit]; exact (norm_add_le _ _).trans (by linarith [h1, h2])

/-- Scalar-measurable bounded function times a continuous function on `[a, b]` is integrable on
`[a, b]`. -/
lemma integrableOn_smul_continuousOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b U_bd : ℝ} {u : ℝ → ℝ} {g : ℝ → F}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc a b)))
    (hu_bd : ∀ s ∈ Icc a b, |u s| ≤ U_bd) (hg : ContinuousOn g (Icc a b)) :
    IntegrableOn (fun s ↦ u s • g s) (Icc a b) := by
  by_cases hab : a ≤ b
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    have hU_nn : 0 ≤ U_bd := (abs_nonneg _).trans (hu_bd a (left_mem_Icc.mpr hab))
    refine (integrableOn_const (C := U_bd * max M 0) (hs := measure_Icc_lt_top.ne)).mono'
      (hu_meas.smul (hg.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hu_bd s hs) ((hM s hs).trans (le_max_left _ _)) (norm_nonneg _) hU_nn
  · rw [Icc_eq_empty hab]; exact integrableOn_empty

private lemma continuous_fderiv_two {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ 2 f) :
    Continuous (fderiv ℝ (fderiv ℝ f)) :=
  ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous

private lemma integrableOn_kelleyQuad {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q P : E → E} (hQ : ContDiff ℝ 2 Q) (hP : ContDiff ℝ 2 P)
    {a b c U_bd : ℝ} (hab : a ≤ b) {x_star lam v : ℝ → E} {u_star : ℝ → ℝ}
    (hx : ContinuousOn x_star (Icc a b)) (hlam : ContinuousOn lam (Icc a b))
    (hv : ContinuousOn v (Icc a b))
    (hu_meas : AEStronglyMeasurable u_star (volume.restrict (Icc a b)))
    (hu_bd : ∀ s ∈ Icc a b, |u_star s| ≤ U_bd) (t₀ h : ℝ) :
    IntervalIntegrable (fun s ↦
      (1 / 2 : ℝ) * inner ℝ (lam s)
        (fderiv ℝ (fderiv ℝ Q) (x_star s) (v s) (v s) +
          u_star s • fderiv ℝ (fderiv ℝ P) (x_star s) (v s) (v s)) +
      (c * kelleyPulse t₀ h s) * inner ℝ (lam s) (fderiv ℝ P (x_star s) (v s))) volume a b := by
  have hDP_cont : Continuous (fderiv ℝ P) := hP.continuous_fderiv two_ne_zero
  have hD2Q_cont : Continuous (fderiv ℝ (fderiv ℝ Q)) := continuous_fderiv_two hQ
  have hD2P_cont : Continuous (fderiv ℝ (fderiv ℝ P)) := continuous_fderiv_two hP
  have hD2Q_c : ContinuousOn (fun s ↦ fderiv ℝ (fderiv ℝ Q) (x_star s) (v s) (v s)) (Icc a b) :=
    ((hD2Q_cont.comp_continuousOn hx).clm_apply hv).clm_apply hv
  have hD2P_c : ContinuousOn (fun s ↦ fderiv ℝ (fderiv ℝ P) (x_star s) (v s) (v s)) (Icc a b) :=
    ((hD2P_cont.comp_continuousOn hx).clm_apply hv).clm_apply hv
  have hDP_c : ContinuousOn (fun s ↦ fderiv ℝ P (x_star s) (v s)) (Icc a b) :=
    (hDP_cont.comp_continuousOn hx).clm_apply hv
  have hint1 : IntegrableOn (fun s ↦ inner ℝ (lam s)
      (fderiv ℝ (fderiv ℝ Q) (x_star s) (v s) (v s) +
        u_star s • fderiv ℝ (fderiv ℝ P) (x_star s) (v s) (v s))) (Icc a b) := by
    have heq : (fun s ↦ inner ℝ (lam s)
        (fderiv ℝ (fderiv ℝ Q) (x_star s) (v s) (v s) +
          u_star s • fderiv ℝ (fderiv ℝ P) (x_star s) (v s) (v s))) =
        (fun s ↦ inner ℝ (lam s) (fderiv ℝ (fderiv ℝ Q) (x_star s) (v s) (v s)) +
          u_star s * inner ℝ (lam s) (fderiv ℝ (fderiv ℝ P) (x_star s) (v s) (v s))) := by
      ext s; rw [inner_add_right, inner_smul_right]
    rw [heq]
    exact (continuous_inner.comp_continuousOn (hlam.prodMk hD2Q_c)).integrableOn_Icc.add
      (integrableOn_smul_continuousOn hu_meas hu_bd
        (continuous_inner.comp_continuousOn (hlam.prodMk hD2P_c)))
  have hint2 : IntegrableOn
      (fun s ↦ (c * kelleyPulse t₀ h s) * inner ℝ (lam s) (fderiv ℝ P (x_star s) (v s)))
      (Icc a b) :=
    integrableOn_smul_continuousOn
      ((stronglyMeasurable_kelleyPulse t₀ h).const_mul c).aestronglyMeasurable
      (fun s _ ↦ by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg c) (abs_kelleyPulse_le_one t₀ h s))
      (continuous_inner.comp_continuousOn (hlam.prodMk hDP_c))
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    ((hint1.const_mul (1 / 2)).add hint2)

private lemma kelley_perturbation_bounds {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Q P : E → E} (hQ : ContDiff ℝ 2 Q) (hP : ContDiff ℝ 2 P)
    {a b t₀ r δ₀ uMin uMax : ℝ} (hab : a < b) (hδ₀ : 0 < δ₀)
    (x₀ : E) (x_star : ℝ → E) (u_star : ℝ → ℝ)
    (hu_meas : AEStronglyMeasurable u_star (volume.restrict (Icc a b)))
    (hu_mem : ∀ t ∈ Icc a b, u_star t ∈ Icc uMin uMax)
    (hu_int : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), u_star t ∈ Icc (uMin + δ₀) (uMax - δ₀))
    (hx_cont : ContinuousOn x_star (Icc a b))
    (hx_sol : ∀ t ∈ Icc a b,
      x_star t = x₀ + ∫ s in a..t, (Q (x_star s) + u_star s • P (x_star s)))
    {h : ℝ} (hh_pos : 0 < h) (hh_lt : h < r)
    (y₁ : ℝ → E) (hy₁_cont : ContinuousOn y₁ (Icc a b))
    (hy₁_sol : ∀ t ∈ Icc a b, y₁ t = ∫ s in a..t,
      ((fderiv ℝ Q (x_star s) + u_star s • fderiv ℝ P (x_star s)) (y₁ s) +
        kelleyPulse t₀ h s • P (x_star s))) :
    ∃ R C₁ C₂ M_P2 ε₀ : ℝ, 0 < R ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ M_P2 ∧ 0 < ε₀ ∧
      (∀ t ∈ Icc a b, ‖x_star t‖ ≤ R - 1) ∧
      (∀ z ∈ Metric.closedBall (0 : E) R, ‖fderiv ℝ (fderiv ℝ P) z‖ ≤ M_P2) ∧
      ∀ ε ∈ Ioc 0 ε₀, ∃ x_ε : ℝ → E,
        let u_ε : ℝ → ℝ := fun t ↦ u_star t + ε * kelleyPulse t₀ h t
        AEStronglyMeasurable u_ε (volume.restrict (Icc a b)) ∧
        (∀ t ∈ Icc a b, u_ε t ∈ Icc uMin uMax) ∧
        ContinuousOn x_ε (Icc a b) ∧
        (∀ t ∈ Icc a b, x_ε t = x₀ + ∫ s in a..t, (Q (x_ε s) + u_ε s • P (x_ε s))) ∧
        (∀ t ∈ Icc a b, x_ε t ∈ Metric.closedBall (0 : E) R) ∧
        (∀ t ∈ Icc a b, ‖x_ε t - x_star t‖ ≤ C₁ * ε) ∧
        (∀ t ∈ Icc a b, ‖(x_ε t - x_star t) - ε • y₁ t‖ ≤ C₂ * ε ^ 2) := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  let R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hx_bd : ∀ t ∈ Icc a b, ‖x_star t‖ ≤ R - 1 := fun t ht ↦ by
    dsimp [R]; linarith [hR₀ t ht, le_max_left R₀ 0]
  let K : Set E := Metric.closedBall 0 R
  have hK_cpt : IsCompact K := isCompact_closedBall 0 R
  have hK_conv : Convex ℝ K := convex_closedBall 0 R
  have hx_in_K : ∀ t ∈ Icc a b, x_star t ∈ K := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith [hx_bd t ht]
  have hDQ_cont : Continuous (fderiv ℝ Q) := hQ.continuous_fderiv two_ne_zero
  have hDP_cont : Continuous (fderiv ℝ P) := hP.continuous_fderiv two_ne_zero
  have hD2Q_cont : Continuous (fderiv ℝ (fderiv ℝ Q)) := continuous_fderiv_two hQ
  have hD2P_cont : Continuous (fderiv ℝ (fderiv ℝ P)) := continuous_fderiv_two hP
  obtain ⟨MQ₀, hMQ₀⟩ := hK_cpt.exists_bound_of_continuousOn hQ.continuous.continuousOn
  obtain ⟨MP₀, hMP₀⟩ := hK_cpt.exists_bound_of_continuousOn hP.continuous.continuousOn
  obtain ⟨LQ₀, hLQ₀⟩ := hK_cpt.exists_bound_of_continuousOn hDQ_cont.continuousOn
  obtain ⟨LP₀, hLP₀⟩ := hK_cpt.exists_bound_of_continuousOn hDP_cont.continuousOn
  obtain ⟨MQ2₀, hMQ2₀⟩ := hK_cpt.exists_bound_of_continuousOn hD2Q_cont.continuousOn
  obtain ⟨MP2₀, hMP2₀⟩ := hK_cpt.exists_bound_of_continuousOn hD2P_cont.continuousOn
  let M_Q := max MQ₀ 0; let M_P := max MP₀ 0; let L_Q := max LQ₀ 0; let L_P := max LP₀ 0
  let M_Q2 := max MQ2₀ 0; let M_P2 := max MP2₀ 0; let U_bd := max |uMin| |uMax|
  have hU_bd : ∀ t ∈ Icc a b, |u_star t| ≤ U_bd := fun t ht ↦ by
    have hm := hu_mem t ht; dsimp only [U_bd]; rw [abs_le]
    exact ⟨by linarith [hm.1, neg_le_abs uMin, le_max_left |uMin| |uMax|],
      by linarith [hm.2, le_abs_self uMax, le_max_right |uMin| |uMax|]⟩
  have hLP_nn : 0 ≤ L_P := le_max_right _ _
  have hLQ_nn : 0 ≤ L_Q := le_max_right _ _
  have hQ_lip_K : ∀ z₁ ∈ K, ∀ z₂ ∈ K, ‖Q z₁ - Q z₂‖ ≤ L_Q * ‖z₁ - z₂‖ := fun z₁ hz₁ z₂ hz₂ ↦
    hK_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hQ.differentiable two_ne_zero z)
      (fun z hz ↦ (hLQ₀ z hz).trans (le_max_left _ _)) hz₂ hz₁
  have hP_lip_K : ∀ z₁ ∈ K, ∀ z₂ ∈ K, ‖P z₁ - P z₂‖ ≤ L_P * ‖z₁ - z₂‖ := fun z₁ hz₁ z₂ hz₂ ↦
    hK_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hP.differentiable two_ne_zero z)
      (fun z hz ↦ (hLP₀ z hz).trans (le_max_left _ _)) hz₂ hz₁
  let Q_c : E → E := Q ∘ clampBall R; let P_c : E → E := P ∘ clampBall R
  have hclamp_K : ∀ z : E, clampBall R z ∈ K := fun z ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact norm_clampBall_le hR_pos.le z
  have hQc_lip : ∀ z₁ z₂ : E, ‖Q_c z₁ - Q_c z₂‖ ≤ 2 * L_Q * ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
    refine (hQ_lip_K _ (hclamp_K z₁) _ (hclamp_K z₂)).trans ?_
    have hl := (lipschitzWith_clampBall hR_pos.le).dist_le_mul z₁ z₂
    rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm] at hl
    exact (mul_le_mul_of_nonneg_left hl hLQ_nn).trans_eq (by ring)
  have hPc_lip : ∀ z₁ z₂ : E, ‖P_c z₁ - P_c z₂‖ ≤ 2 * L_P * ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
    refine (hP_lip_K _ (hclamp_K z₁) _ (hclamp_K z₂)).trans ?_
    have hl := (lipschitzWith_clampBall hR_pos.le).dist_le_mul z₁ z₂
    rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm] at hl
    exact (mul_le_mul_of_nonneg_left hl hLP_nn).trans_eq (by ring)
  let L_c := 2 * L_Q + U_bd * (2 * L_P)
  let C₁ := (b - a) * M_P * Real.exp (L_c * (b - a))
  let L_A := L_Q + U_bd * L_P
  let C₂ := (b - a) * ((M_Q2 / 2 + U_bd * (M_P2 / 2)) * C₁ ^ 2 + L_P * C₁) *
    Real.exp (L_A * (b - a))
  let ε₀ := min δ₀ (1 / (C₁ + 1))
  have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁, M_P]; positivity
  have hC₂_nn : 0 ≤ C₂ := by dsimp [C₂, M_Q2, M_P2, U_bd]; positivity
  refine ⟨R, C₁, C₂, M_P2, ε₀, hR_pos, hC₁_nn, hC₂_nn, le_max_right _ _,
    lt_min hδ₀ (by positivity), hx_bd,
    fun z hz ↦ (hMP2₀ z hz).trans (le_max_left _ _), ?_⟩
  intro ε hε
  have hε_pos : 0 < ε := hε.1
  have hε_δ₀ : ε ≤ δ₀ := hε.2.trans (min_le_left _ _)
  have hC₁ε_le : C₁ * ε ≤ 1 := by
    have h1 : ε ≤ 1 / (C₁ + 1) := hε.2.trans (min_le_right _ _)
    calc C₁ * ε ≤ C₁ * (1 / (C₁ + 1)) := mul_le_mul_of_nonneg_left h1 hC₁_nn
      _ ≤ 1 := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  let u_ε : ℝ → ℝ := fun t ↦ u_star t + ε * kelleyPulse t₀ h t
  have hu_ε_meas : AEStronglyMeasurable u_ε μ :=
    hu_meas.add ((stronglyMeasurable_kelleyPulse t₀ h).const_mul ε).aestronglyMeasurable
  have hu_ε_mem : ∀ t ∈ Icc a b, u_ε t ∈ Icc uMin uMax := fun t ht ↦ by
    dsimp only [u_ε]
    by_cases hmem : t ∈ Ioc (t₀ - h) (t₀ + h)
    · have hint := hu_int t ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have habs : |ε * kelleyPulse t₀ h t| ≤ ε := by
        rw [abs_mul, abs_of_pos hε_pos]
        exact mul_le_of_le_one_right hε_pos.le (abs_kelleyPulse_le_one t₀ h t)
      have hbd := abs_le.mp habs
      exact ⟨by linarith [hint.1, hbd.1], by linarith [hint.2, hbd.2]⟩
    · rw [kelleyPulse_eq_zero_of_notMem hh_pos.le hmem, mul_zero, add_zero]; exact hu_mem t ht
  have hu_ε_bd : ∀ s ∈ Icc a b, |u_ε s| ≤ U_bd := fun s hs ↦ by
    have hm := hu_ε_mem s hs; dsimp only [U_bd]; rw [abs_le]
    exact ⟨by linarith [hm.1, neg_le_abs uMin, le_max_left |uMin| |uMax|],
      by linarith [hm.2, le_abs_self uMax, le_max_right |uMin| |uMax|]⟩
  let f_c : (ℝ → ℝ) → ℝ → E → E := fun u s z ↦ Q_c z + u s • P_c z
  have hLc_nn : 0 ≤ L_c := by dsimp [L_c, U_bd]; positivity
  have hcar_ε : ODE.IsCaratheodoryLipschitzOn (f_c u_ε) a b (fun _ ↦ L_c) := by
    have hcont_c : Continuous (fun p : E × ℝ ↦ Q_c p.1 + p.2 • P_c p.1) :=
      ((hQ.continuous.comp (lipschitzWith_clampBall hR_pos.le).continuous).comp continuous_fst).add
        (continuous_snd.smul
          ((hP.continuous.comp (lipschitzWith_clampBall hR_pos.le).continuous).comp continuous_fst))
    refine ⟨hab.le, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ hLc_nn, fun x ↦
        (hcont_c.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable hu_ε_meas,
      ?_, ?_⟩
    · refine (integrableOn_const (C := M_Q + U_bd * M_P) (hs := measure_Icc_lt_top.ne)).mono'
        ((hcont_c.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable
          hu_ε_meas) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      calc ‖Q_c 0 + u_ε s • P_c 0‖
        _ ≤ ‖Q_c 0‖ + |u_ε s| * ‖P_c 0‖ := by
            rw [← Real.norm_eq_abs, ← norm_smul]; exact norm_add_le _ _
        _ ≤ M_Q + U_bd * M_P := by
            gcongr
            · exact (hMQ₀ _ (hclamp_K 0)).trans (le_max_left _ _)
            · exact hu_ε_bd s hs
            · exact (hMP₀ _ (hclamp_K 0)).trans (le_max_left _ _)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs x y
      dsimp only [f_c]
      rw [show (Q_c x + u_ε s • P_c x) - (Q_c y + u_ε s • P_c y) =
          (Q_c x - Q_c y) + u_ε s • (P_c x - P_c y) by rw [smul_sub]; abel]
      calc ‖(Q_c x - Q_c y) + u_ε s • (P_c x - P_c y)‖
        _ ≤ ‖Q_c x - Q_c y‖ + |u_ε s| * ‖P_c x - P_c y‖ := by
            rw [← Real.norm_eq_abs, ← norm_smul]; exact norm_add_le _ _
        _ ≤ 2 * L_Q * ‖x - y‖ + U_bd * (2 * L_P * ‖x - y‖) := by
            gcongr; exacts [hQc_lip x y, hu_ε_bd s hs, hPc_lip x y]
        _ = L_c * ‖x - y‖ := by dsimp [L_c]; ring
  let x_ε : ℝ → E := hcar_ε.forwardSol x₀
  have hx_ε_cont : ContinuousOn x_ε (Icc a b) := hcar_ε.continuousOn_forwardSol x₀
  have hxa : x_star a = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hx_sol a (left_mem_Icc.mpr hab.le)
  have hx_star_c_sol : ∀ t ∈ Icc a b,
      x_star t = x_star a + ∫ s in a..t, f_c u_star s (x_star s) := fun t ht ↦ by
    rw [hxa, hx_sol t ht]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hR_le : ‖x_star s‖ ≤ R := by linarith [hx_bd s ⟨hs.1, hs.2.trans ht.2⟩]
    dsimp only [f_c, Q_c, P_c, Function.comp_apply]
    rw [clampBall_eq_self hR_le]
  have hfc_star_int : IntegrableOn (fun s ↦ f_c u_star s (x_star s)) (Icc a b) := by
    have heq : (fun s ↦ f_c u_star s (x_star s)) =ᵐ[μ]
        fun s ↦ Q (x_star s) + u_star s • P (x_star s) :=
      (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
        have hR_le : ‖x_star s‖ ≤ R := by linarith [hx_bd s hs]
        dsimp only [f_c, Q_c, P_c, Function.comp_apply]
        rw [clampBall_eq_self hR_le]
    exact ((hQ.continuous.comp_continuousOn hx_cont).integrableOn_Icc.add
      (integrableOn_smul_continuousOn hu_meas hU_bd
        (hP.continuous.comp_continuousOn hx_cont))).congr heq.symm
  have hx_ε_bd : ∀ t ∈ Icc a b, ‖x_ε t - x_star t‖ ≤ C₁ * ε := by
    intro t ht
    have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral hcar_ε hx_ε_cont hx_cont hfc_star_int
      (fun r hr ↦ by
        dsimp only [x_ε]; rw [hcar_ε.forwardSol_initial]
        exact hcar_ε.forwardSol_eq_add_intervalIntegral x₀ r hr)
      hx_star_c_sol t ht
    dsimp only [x_ε] at hgr
    rw [hcar_ε.forwardSol_initial, hxa, sub_self, norm_zero, zero_add] at hgr
    have hint_le : (∫ s in a..t, ‖f_c u_ε s (x_star s) - f_c u_star s (x_star s)‖) ≤
        (b - a) * (ε * M_P) := by
      have hcongr : (∫ s in a..t, ‖f_c u_ε s (x_star s) - f_c u_star s (x_star s)‖) ≤
          ∫ _ in a..t, (ε * M_P) := by
        refine intervalIntegral.integral_mono_on ht.1
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            ((((hcar_ε.integrableOn_comp hx_cont).sub hfc_star_int).mono_set
              (Icc_subset_Icc_right ht.2)).norm)) intervalIntegrable_const fun s hs ↦ ?_
        have hs_ab : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
        have hR_le : ‖x_star s‖ ≤ R := by linarith [hx_bd s hs_ab]
        have hdiff : f_c u_ε s (x_star s) - f_c u_star s (x_star s) =
            (ε * kelleyPulse t₀ h s) • P (x_star s) := by
          dsimp only [f_c, Q_c, P_c, Function.comp_apply, u_ε]
          rw [clampBall_eq_self hR_le, add_smul]; abel
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε_pos]
        exact (mul_le_mul (mul_le_of_le_one_right hε_pos.le (abs_kelleyPulse_le_one t₀ h s))
          ((hMP₀ _ (hx_in_K s hs_ab)).trans (le_max_left _ _)) (norm_nonneg _) hε_pos.le).trans_eq
          (by ring)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hcongr
      exact hcongr.trans
        (mul_le_mul_of_nonneg_right (by linarith [ht.2]) (by dsimp [M_P]; positivity))
    have hexp_le : Real.exp (∫ _ in a..t, L_c) ≤ Real.exp (L_c * (b - a)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      exact Real.exp_le_exp.mpr (by nlinarith [ht.2, hLc_nn])
    exact hgr.trans ((mul_le_mul hint_le hexp_le (Real.exp_nonneg _)
      (by dsimp [M_P]; positivity)).trans_eq (by dsimp [C₁]; ring))
  have hx_ε_in_K : ∀ t ∈ Icc a b, x_ε t ∈ K := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖x_ε t‖ ≤ ‖x_star t‖ + ‖x_ε t - x_star t‖ := by
          have := norm_add_le (x_star t) (x_ε t - x_star t); simpa using this
      _ ≤ (R - 1) + C₁ * ε := add_le_add (hx_bd t ht) (hx_ε_bd t ht)
      _ ≤ R := by linarith [hC₁ε_le]
  have hx_ε_sol : ∀ t ∈ Icc a b, x_ε t = x₀ + ∫ s in a..t, (Q (x_ε s) + u_ε s • P (x_ε s)) := by
    intro t ht
    dsimp only [x_ε]
    rw [hcar_ε.forwardSol_eq_add_intervalIntegral x₀ t ht]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hmem := hx_ε_in_K s ⟨hs.1, hs.2.trans ht.2⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    dsimp only [f_c, Q_c, P_c, Function.comp_apply, x_ε] at hmem ⊢
    rw [clampBall_eq_self hmem]
  let A : ℝ → E →L[ℝ] E := fun s ↦ fderiv ℝ Q (x_star s) + u_star s • fderiv ℝ P (x_star s)
  have hA_meas : AEStronglyMeasurable A μ :=
    (hDQ_cont.comp_continuousOn hx_cont).aestronglyMeasurable measurableSet_Icc |>.add
      (hu_meas.smul ((hDP_cont.comp_continuousOn hx_cont).aestronglyMeasurable measurableSet_Icc))
  have hA_bd : ∀ s ∈ Icc a b, ‖A s‖ ≤ L_A := fun s hs ↦ by
    calc ‖fderiv ℝ Q (x_star s) + u_star s • fderiv ℝ P (x_star s)‖
      _ ≤ ‖fderiv ℝ Q (x_star s)‖ + |u_star s| * ‖fderiv ℝ P (x_star s)‖ := by
          rw [← Real.norm_eq_abs, ← norm_smul]; exact norm_add_le _ _
      _ ≤ L_A := by
          dsimp [L_A]; gcongr
          · exact (hLQ₀ _ (hx_in_K s hs)).trans (le_max_left _ _)
          · exact hU_bd s hs
          · exact (hLP₀ _ (hx_in_K s hs)).trans (le_max_left _ _)
  have hA_norm_int : IntegrableOn (fun s ↦ ‖A s‖) (Icc a b) :=
    (integrableOn_const (C := L_A) (hs := measure_Icc_lt_top.ne)).mono' hA_meas.norm
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hA_bd s hs)
  let z_ε : ℝ → E := fun t ↦ x_ε t - x_star t
  have hz_ε_cont : ContinuousOn z_ε (Icc a b) := hx_ε_cont.sub hx_cont
  have hza : z_ε a = 0 := by
    dsimp [z_ε]; rw [hx_ε_sol a (left_mem_Icc.mpr hab.le), hxa]; simp
  let v_ε : ℝ → E := fun s ↦
    (Q (x_ε s) - Q (x_star s) - fderiv ℝ Q (x_star s) (z_ε s)) +
      u_star s • (P (x_ε s) - P (x_star s) - fderiv ℝ P (x_star s) (z_ε s)) +
      (ε * kelleyPulse t₀ h s) • (P (x_ε s) - P (x_star s)) +
      (ε * kelleyPulse t₀ h s) • P (x_star s)
  have hv_ε_int : IntegrableOn v_ε (Icc a b) := by
    have hcQ : ContinuousOn (fun s ↦ Q (x_ε s) - Q (x_star s) - fderiv ℝ Q (x_star s) (z_ε s))
        (Icc a b) :=
      ((hQ.continuous.comp_continuousOn hx_ε_cont).sub
        (hQ.continuous.comp_continuousOn hx_cont)).sub
        ((hDQ_cont.comp_continuousOn hx_cont).clm_apply hz_ε_cont)
    have hcP : ContinuousOn (fun s ↦ P (x_ε s) - P (x_star s) - fderiv ℝ P (x_star s) (z_ε s))
        (Icc a b) :=
      ((hP.continuous.comp_continuousOn hx_ε_cont).sub
        (hP.continuous.comp_continuousOn hx_cont)).sub
        ((hDP_cont.comp_continuousOn hx_cont).clm_apply hz_ε_cont)
    have hεp_meas : AEStronglyMeasurable (fun s ↦ ε * kelleyPulse t₀ h s) μ :=
      ((stronglyMeasurable_kelleyPulse t₀ h).const_mul ε).aestronglyMeasurable
    have hεp_bd : ∀ s ∈ Icc a b, |ε * kelleyPulse t₀ h s| ≤ ε := fun s _ ↦ by
      rw [abs_mul, abs_of_pos hε_pos]
      exact mul_le_of_le_one_right hε_pos.le (abs_kelleyPulse_le_one t₀ h s)
    exact ((hcQ.integrableOn_Icc.add (integrableOn_smul_continuousOn hu_meas hU_bd hcP)).add
      (integrableOn_smul_continuousOn hεp_meas hεp_bd
        ((hP.continuous.comp_continuousOn hx_ε_cont).sub
          (hP.continuous.comp_continuousOn hx_cont)))).add
      (integrableOn_smul_continuousOn hεp_meas hεp_bd (hP.continuous.comp_continuousOn hx_cont))
  have hz_ε_sol : ∀ t ∈ Icc a b, z_ε t = z_ε a + ∫ s in a..t, (A s (z_ε s) + v_ε s) := by
    intro t ht; rw [hza, zero_add]
    have h1_int : IntervalIntegrable (fun s ↦ Q (x_ε s) + u_ε s • P (x_ε s)) volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hQ.continuous.comp_continuousOn hx_ε_cont).integrableOn_Icc.mono_set
          (Icc_subset_Icc_right ht.2) |>.add ((integrableOn_smul_continuousOn hu_ε_meas hu_ε_bd
          (hP.continuous.comp_continuousOn hx_ε_cont)).mono_set (Icc_subset_Icc_right ht.2)))
    have h2_int : IntervalIntegrable (fun s ↦ Q (x_star s) + u_star s • P (x_star s)) volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hQ.continuous.comp_continuousOn hx_cont).integrableOn_Icc.mono_set
          (Icc_subset_Icc_right ht.2) |>.add ((integrableOn_smul_continuousOn hu_meas hU_bd
          (hP.continuous.comp_continuousOn hx_cont)).mono_set (Icc_subset_Icc_right ht.2)))
    have hcongr : (∫ s in a..t, (A s (z_ε s) + v_ε s)) =
        ∫ s in a..t, ((Q (x_ε s) + u_ε s • P (x_ε s)) - (Q (x_star s) + u_star s • P (x_star s))) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        dsimp only [A, v_ε, z_ε, u_ε]
        simp only [add_apply, smul_apply, add_smul, smul_sub]; abel
    rw [hcongr, intervalIntegral.integral_sub h1_int h2_int]
    dsimp [z_ε]; rw [hx_ε_sol t ht, hx_sol t ht]; abel
  refine ⟨x_ε, hu_ε_meas, hu_ε_mem, hx_ε_cont, hx_ε_sol, hx_ε_in_K, hx_ε_bd, ?_⟩
  intro t ht
  have hv4 : IntegrableOn (fun s ↦ (ε * kelleyPulse t₀ h s) • P (x_star s)) (Icc a b) :=
    integrableOn_smul_continuousOn
      ((stronglyMeasurable_kelleyPulse t₀ h).const_mul ε).aestronglyMeasurable
      (fun s _ ↦ by
        rw [abs_mul, abs_of_pos hε_pos]
        exact mul_le_of_le_one_right hε_pos.le (abs_kelleyPulse_le_one t₀ h s))
      (hP.continuous.comp_continuousOn hx_cont)
  have hcar_lin := ODE.isCaratheodoryLipschitzOn_linear hab.le hA_meas hA_norm_int hv4
  have hcar_lin_vε := ODE.isCaratheodoryLipschitzOn_linear hab.le hA_meas hA_norm_int hv_ε_int
  have hy₁_a : y₁ a = 0 := by
    simpa only [intervalIntegral.integral_same] using hy₁_sol a (left_mem_Icc.mpr hab.le)
  have hepy_sol : ∀ r ∈ Icc a b, ε • y₁ r = ε • y₁ a + ∫ s in a..r,
      (A s (ε • y₁ s) + (ε * kelleyPulse t₀ h s) • P (x_star s)) := fun r hr ↦ by
    rw [hy₁_a, smul_zero, zero_add]
    have heq : (fun s ↦ A s (ε • y₁ s) + (ε * kelleyPulse t₀ h s) • P (x_star s)) =
        fun s ↦ ε • (A s (y₁ s) + kelleyPulse t₀ h s • P (x_star s)) := by
      ext s; rw [map_smul, smul_add, mul_smul]
    rw [heq, intervalIntegral.integral_smul, ← hy₁_sol r hr]
  have hepy_cont : ContinuousOn (fun s ↦ ε • y₁ s) (Icc a b) :=
    (continuousOn_const (c := ε)).smul hy₁_cont
  have hf₂_int : IntegrableOn
      (fun s ↦ A s (ε • y₁ s) + (ε * kelleyPulse t₀ h s) • P (x_star s)) (Icc a b) :=
    hcar_lin.integrableOn_comp hepy_cont
  have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral
    (f₂ := fun t x ↦ A t x + (ε * kelleyPulse t₀ h t) • P (x_star t))
    hcar_lin_vε hz_ε_cont hepy_cont hf₂_int hz_ε_sol hepy_sol t ht
  rw [hza, hy₁_a, smul_zero, sub_zero, norm_zero, zero_add] at hgr
  have hrem_pt : ∀ s ∈ Icc a b,
      ‖(A s (ε • y₁ s) + v_ε s) - (A s (ε • y₁ s) + (ε * kelleyPulse t₀ h s) • P (x_star s))‖ ≤
        ((M_Q2 / 2 + U_bd * (M_P2 / 2)) * C₁ ^ 2 + L_P * C₁) * ε ^ 2 := fun s hs ↦ by
    rw [show (A s (ε • y₁ s) + v_ε s) -
        (A s (ε • y₁ s) + (ε * kelleyPulse t₀ h s) • P (x_star s)) =
        (Q (x_ε s) - Q (x_star s) - fderiv ℝ Q (x_star s) (z_ε s)) +
          u_star s • (P (x_ε s) - P (x_star s) - fderiv ℝ P (x_star s) (z_ε s)) +
          (ε * kelleyPulse t₀ h s) • (P (x_ε s) - P (x_star s)) by dsimp only [v_ε]; abel]
    have hQ_tay := Convex.norm_taylorRemainder_le_of_convex isOpen_univ hQ.contDiffOn hK_conv
      (subset_univ _) (fun z hz ↦ (hMQ2₀ z hz).trans (le_max_left MQ2₀ 0))
      (hx_ε_in_K s hs) (hx_in_K s hs)
    rw [Convex.taylorRemainder_def] at hQ_tay
    have hP_tay := Convex.norm_taylorRemainder_le_of_convex isOpen_univ hP.contDiffOn hK_conv
      (subset_univ _) (fun z hz ↦ (hMP2₀ z hz).trans (le_max_left MP2₀ 0))
      (hx_ε_in_K s hs) (hx_in_K s hs)
    rw [Convex.taylorRemainder_def] at hP_tay
    have hQ_bd := hQ_tay.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hx_ε_bd s hs) 2)
      (div_nonneg (le_max_right MQ2₀ 0) zero_le_two))
    have hP_bd : ‖u_star s • (P (x_ε s) - P (x_star s) - fderiv ℝ P (x_star s) (z_ε s))‖ ≤
        U_bd * (M_P2 / 2) * (C₁ * ε) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hU_bd s hs) (hP_tay.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hx_ε_bd s hs) 2)
        (div_nonneg (le_max_right MP2₀ 0) zero_le_two)))
        (norm_nonneg _) (by dsimp [U_bd]; positivity)).trans_eq (by ring)
    have hP_lip : ‖(ε * kelleyPulse t₀ h s) • (P (x_ε s) - P (x_star s))‖ ≤ L_P * C₁ * ε ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε_pos]
      exact (mul_le_mul (mul_le_of_le_one_right hε_pos.le (abs_kelleyPulse_le_one t₀ h s))
        ((hP_lip_K _ (hx_ε_in_K s hs) _ (hx_in_K s hs)).trans
          (mul_le_mul_of_nonneg_left (hx_ε_bd s hs) hLP_nn))
        (norm_nonneg _) hε_pos.le).trans_eq (by ring)
    calc ‖_‖ ≤ ‖Q (x_ε s) - Q (x_star s) - fderiv ℝ Q (x_star s) (z_ε s)‖ +
            ‖u_star s • (P (x_ε s) - P (x_star s) - fderiv ℝ P (x_star s) (z_ε s))‖ +
            ‖(ε * kelleyPulse t₀ h s) • (P (x_ε s) - P (x_star s))‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ((M_Q2 / 2 + U_bd * (M_P2 / 2)) * C₁ ^ 2 + L_P * C₁) * ε ^ 2 := by
          linarith [hQ_bd, hP_bd, hP_lip]
  have hint_le : (∫ s in a..t,
      ‖(A s (ε • y₁ s) + v_ε s) -
        (A s (ε • y₁ s) + (ε * kelleyPulse t₀ h s) • P (x_star s))‖) ≤
      (b - a) * (((M_Q2 / 2 + U_bd * (M_P2 / 2)) * C₁ ^ 2 + L_P * C₁) * ε ^ 2) := by
    have hmono := intervalIntegral.integral_mono_on ht.1
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((((hcar_lin_vε.integrableOn_comp hepy_cont).sub
          hf₂_int).mono_set (Icc_subset_Icc_right ht.2)).norm))
      (intervalIntegrable_const
        (c := ((M_Q2 / 2 + U_bd * (M_P2 / 2)) * C₁ ^ 2 + L_P * C₁) * ε ^ 2))
      fun s hs ↦ hrem_pt s ⟨hs.1, hs.2.trans ht.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_right (by linarith [ht.2])
      (by dsimp [M_Q2, M_P2, U_bd]; positivity))
  have hexp_le : Real.exp (∫ s in a..t, ‖A s‖) ≤ Real.exp (L_A * (b - a)) := by
    refine Real.exp_le_exp.mpr ?_
    have hmono := intervalIntegral.integral_mono_on ht.1
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hA_norm_int.mono_set (Icc_subset_Icc_right ht.2)))
      (intervalIntegrable_const (c := L_A)) fun s hs ↦ hA_bd s ⟨hs.1, hs.2.trans ht.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hLA_nn : 0 ≤ L_A := by dsimp [L_A, U_bd]; positivity
    exact hmono.trans (by nlinarith [ht.2, hLA_nn])
  exact hgr.trans ((mul_le_mul hint_le hexp_le (Real.exp_nonneg _)
    (by dsimp [M_Q2, M_P2, U_bd]; positivity)).trans_eq (by dsimp [C₂]; ring))

private lemma kelley_eps_limit_step {J₂ Δ S_den θ ε C_rem3 : ℝ}
    (hθ : 0 < θ) (hS : 0 < S_den) (hε : 0 < ε) (hopt : 0 ≤ Δ)
    (hrem : C_rem3 * ε ≤ θ / (2 * S_den))
    (hbound : Δ - ε ^ 2 * J₂ ≤ (θ / (2 * S_den) * (S_den - 1) + C_rem3 * ε) * ε ^ 2) :
    0 ≤ J₂ + θ := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  let err : ℝ := θ / (2 * S_den) * (S_den - 1) + C_rem3 * ε
  have h1 : -(ε ^ 2 * J₂) ≤ err * ε ^ 2 := by dsimp [err]; linarith
  have h2 : 0 ≤ (J₂ + err) * ε ^ 2 := by linarith
  have h3 : 0 ≤ J₂ + err := (mul_nonneg_iff_of_pos_right hε2).mp h2
  have h4 : err ≤ θ / 2 := by
    have hhalf : θ / (2 * S_den) * S_den = θ / 2 := by
      rw [div_mul_eq_mul_div, show θ * S_den / (2 * S_den) = (θ / 2) * (S_den / S_den) by ring,
        div_self hS.ne', mul_one]
    dsimp [err]; linarith
  linarith [half_le_self hθ.le]

/-- **Second-order needle-pulse variational limit.** Along an interior singular trajectory
`(x_star, u_star, lam)` minimizing `φ (x b)`, the second variation evaluated at the linear
variational trajectory `y₁` driven by `kelleyPulse t₀ h` is nonnegative. -/
theorem kelley_secondOrder_limit {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Q P : E → E} (hQ : ContDiff ℝ 2 Q) (hP : ContDiff ℝ 2 P)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    {a b t₀ r δ₀ uMin uMax : ℝ} (hab : a < b) (hδ₀ : 0 < δ₀)
    (x₀ : E) (x_star : ℝ → E) (u_star : ℝ → ℝ) (lam : ℝ → E)
    (hu_meas : AEStronglyMeasurable u_star (volume.restrict (Icc a b)))
    (hu_mem : ∀ t ∈ Icc a b, u_star t ∈ Icc uMin uMax)
    (hu_int : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), u_star t ∈ Icc (uMin + δ₀) (uMax - δ₀))
    (hx_cont : ContinuousOn x_star (Icc a b))
    (hx_sol : ∀ t ∈ Icc a b,
      x_star t = x₀ + ∫ s in a..t, (Q (x_star s) + u_star s • P (x_star s)))
    (hlam_cont : ContinuousOn lam (Icc a b))
    (hlam_sol : ∀ t ∈ Icc a b, lam t = gradient φ (x_star b) +
      ∫ s in t..b, (fderiv ℝ Q (x_star s) + u_star s • fderiv ℝ P (x_star s)).adjoint (lam s))
    (hswitch : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), switchingFun P x_star lam t = 0)
    (h_opt : ∀ (u : ℝ → ℝ) (x : ℝ → E),
      AEStronglyMeasurable u (volume.restrict (Icc a b)) →
      (∀ t ∈ Icc a b, u t ∈ Icc uMin uMax) →
      ContinuousOn x (Icc a b) →
      (∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, (Q (x s) + u s • P (x s))) →
      φ (x_star b) ≤ φ (x b))
    {h : ℝ} (hh_pos : 0 < h) (hh_lt : h < r)
    (y₁ : ℝ → E) (hy₁_cont : ContinuousOn y₁ (Icc a b))
    (hy₁_sol : ∀ t ∈ Icc a b, y₁ t = ∫ s in a..t,
      ((fderiv ℝ Q (x_star s) + u_star s • fderiv ℝ P (x_star s)) (y₁ s) +
        kelleyPulse t₀ h s • P (x_star s))) :
    0 ≤ (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) (x_star b) (y₁ b) (y₁ b) +
      (∫ t in a..b, kelleyPulse t₀ h t * inner ℝ (lam t) (fderiv ℝ P (x_star t) (y₁ t))) +
      (1 / 2 : ℝ) * ∫ t in a..b, inner ℝ (lam t)
        (fderiv ℝ (fderiv ℝ Q) (x_star t) (y₁ t) (y₁ t) +
          u_star t • fderiv ℝ (fderiv ℝ P) (x_star t) (y₁ t) (y₁ t)) := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  obtain ⟨R, C₁, C₂, M_P2, ε₀, hR_pos, hC₁_nn, hC₂_nn, hMP2_nn, hε₀, hx_bd, hMP2_K, hpert⟩ :=
    kelley_perturbation_bounds hQ hP hab hδ₀ x₀ x_star u_star hu_meas hu_mem hu_int
      hx_cont hx_sol hh_pos hh_lt y₁ hy₁_cont hy₁_sol
  let K : Set E := Metric.closedBall 0 R
  have hK_cpt : IsCompact K := isCompact_closedBall 0 R
  have hK_conv : Convex ℝ K := convex_closedBall 0 R
  have hx_in_K : ∀ t ∈ Icc a b, x_star t ∈ K := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith [hx_bd t ht]
  have hDQ_cont : Continuous (fderiv ℝ Q) := hQ.continuous_fderiv two_ne_zero
  have hDP_cont : Continuous (fderiv ℝ P) := hP.continuous_fderiv two_ne_zero
  have hD2Q_cont : Continuous (fderiv ℝ (fderiv ℝ Q)) := continuous_fderiv_two hQ
  have hD2P_cont : Continuous (fderiv ℝ (fderiv ℝ P)) := continuous_fderiv_two hP
  obtain ⟨LQ₀, hLQ₀⟩ := hK_cpt.exists_bound_of_continuousOn hDQ_cont.continuousOn
  obtain ⟨LP₀, hLP₀⟩ := hK_cpt.exists_bound_of_continuousOn hDP_cont.continuousOn
  obtain ⟨MQ2₀, hMQ2₀⟩ := hK_cpt.exists_bound_of_continuousOn hD2Q_cont.continuousOn
  obtain ⟨Mlam₀, hMlam₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hlam_cont
  obtain ⟨My₀, hMy₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hy₁_cont
  let L_Q := max LQ₀ 0; let L_P := max LP₀ 0; let M_Q2 := max MQ2₀ 0
  let M_lam := max Mlam₀ 0; let M_y := max My₀ 0; let U_bd := max |uMin| |uMax|
  have hU_bd : ∀ t ∈ Icc a b, |u_star t| ≤ U_bd := fun t ht ↦ by
    have hm := hu_mem t ht; dsimp only [U_bd]; rw [abs_le]
    exact ⟨by linarith [hm.1, neg_le_abs uMin, le_max_left |uMin| |uMax|],
      by linarith [hm.2, le_abs_self uMax, le_max_right |uMin| |uMax|]⟩
  have hLP_nn : 0 ≤ L_P := le_max_right _ _
  have hMlam_nn : 0 ≤ M_lam := le_max_right _ _
  have hU_nn : 0 ≤ U_bd := le_trans (abs_nonneg uMin) (le_max_left _ _)
  let A : ℝ → E →L[ℝ] E := fun s ↦ fderiv ℝ Q (x_star s) + u_star s • fderiv ℝ P (x_star s)
  have hA_meas : AEStronglyMeasurable A μ :=
    (hDQ_cont.comp_continuousOn hx_cont).aestronglyMeasurable measurableSet_Icc |>.add
      (hu_meas.smul ((hDP_cont.comp_continuousOn hx_cont).aestronglyMeasurable measurableSet_Icc))
  have hA_norm_int : IntegrableOn (fun s ↦ ‖A s‖) (Icc a b) :=
    (integrableOn_const (C := L_Q + U_bd * L_P) (hs := measure_Icc_lt_top.ne)).mono' hA_meas.norm
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        calc ‖fderiv ℝ Q (x_star s) + u_star s • fderiv ℝ P (x_star s)‖
          _ ≤ ‖fderiv ℝ Q (x_star s)‖ + |u_star s| * ‖fderiv ℝ P (x_star s)‖ := by
              rw [← Real.norm_eq_abs, ← norm_smul]; exact norm_add_le _ _
          _ ≤ L_Q + U_bd * L_P := by
              gcongr
              · exact (hLQ₀ _ (hx_in_K s hs)).trans (le_max_left _ _)
              · exact hU_bd s hs
              · exact (hLP₀ _ (hx_in_K s hs)).trans (le_max_left _ _))
  let J₂ : ℝ := (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) (x_star b) (y₁ b) (y₁ b) +
    (∫ t in a..b, kelleyPulse t₀ h t * inner ℝ (lam t) (fderiv ℝ P (x_star t) (y₁ t))) +
    (1 / 2 : ℝ) * ∫ t in a..b, inner ℝ (lam t)
      (fderiv ℝ (fderiv ℝ Q) (x_star t) (y₁ t) (y₁ t) +
        u_star t • fderiv ℝ (fderiv ℝ P) (x_star t) (y₁ t) (y₁ t))
  change 0 ≤ J₂
  refine le_of_forall_pos_le_add fun θ hθ ↦ ?_
  let S_den : ℝ := 1 + C₁ ^ 2 + (b - a) * M_lam * (1 + U_bd) * C₁ ^ 2 + 1
  have hS_den : 0 < S_den := by dsimp [S_den, M_lam, U_bd]; positivity
  let θ₀ := θ / (2 * S_den)
  have hθ₀ : 0 < θ₀ := div_pos hθ (by positivity)
  obtain ⟨δQ, hδQ, hremQ⟩ := ContDiff.exists_norm_taylorRemainder2_le_of_isCompact hQ hK_cpt hθ₀
  obtain ⟨δP, hδP, hremP⟩ := ContDiff.exists_norm_taylorRemainder2_le_of_isCompact hP hK_cpt hθ₀
  obtain ⟨δφ, hδφ, hremφ⟩ := ContDiff.exists_norm_taylorRemainder2_le_of_isCompact hφ hK_cpt hθ₀
  let C_rem3 := (1 / 2 : ℝ) * ‖fderiv ℝ (fderiv ℝ φ) (x_star b)‖ * (C₁ + M_y) * C₂ +
    (b - a) * M_lam * (L_P * C₂ + (1 / 2 : ℝ) * (M_Q2 + U_bd * M_P2) * (C₁ + M_y) * C₂ +
      (M_P2 / 2) * C₁ ^ 2)
  have hCrem3_nn : 0 ≤ C_rem3 := by
    dsimp [C_rem3, M_y, M_lam, L_P, M_Q2, U_bd]; positivity
  let ε := min ε₀ (min ((min δQ (min δP δφ)) / (2 * (C₁ + 1))) (θ₀ / (C_rem3 + 1)))
  have hε_pos : 0 < ε := lt_min hε₀ (lt_min
    (div_pos (lt_min hδQ (lt_min hδP hδφ)) (by positivity)) (by positivity))
  have hC₁ε_δ : C₁ * ε < min δQ (min δP δφ) := by
    have h1 : ε ≤ (min δQ (min δP δφ)) / (2 * (C₁ + 1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hmin_pos : 0 < min δQ (min δP δφ) := lt_min hδQ (lt_min hδP hδφ)
    calc C₁ * ε ≤ C₁ * ((min δQ (min δP δφ)) / (2 * (C₁ + 1))) :=
          mul_le_mul_of_nonneg_left h1 hC₁_nn
      _ < min δQ (min δP δφ) := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  have hCrem3ε : C_rem3 * ε ≤ θ₀ := by
    have h1 : ε ≤ θ₀ / (C_rem3 + 1) := (min_le_right _ _).trans (min_le_right _ _)
    calc C_rem3 * ε ≤ C_rem3 * (θ₀ / (C_rem3 + 1)) := mul_le_mul_of_nonneg_left h1 hCrem3_nn
      _ ≤ θ₀ := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [hθ₀]
  obtain ⟨x_ε, hu_ε_meas, hu_ε_mem, hx_ε_cont, hx_ε_sol, hx_ε_in_K, hx_ε_bd, hlin_bd⟩ :=
    hpert ε ⟨hε_pos, min_le_left _ _⟩
  let u_ε : ℝ → ℝ := fun t ↦ u_star t + ε * kelleyPulse t₀ h t
  have hopt_ε : 0 ≤ φ (x_ε b) - φ (x_star b) :=
    sub_nonneg.mpr (h_opt u_ε x_ε hu_ε_meas hu_ε_mem hx_ε_cont hx_ε_sol)
  let z_ε : ℝ → E := fun t ↦ x_ε t - x_star t
  have hz_ε_cont : ContinuousOn z_ε (Icc a b) := hx_ε_cont.sub hx_cont
  have hxa : x_star a = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hx_sol a (left_mem_Icc.mpr hab.le)
  have hza : z_ε a = 0 := by
    dsimp [z_ε]; rw [hx_ε_sol a (left_mem_Icc.mpr hab.le), hxa]; simp
  let v_ε : ℝ → E := fun s ↦
    (Q (x_ε s) - Q (x_star s) - fderiv ℝ Q (x_star s) (z_ε s)) +
      u_star s • (P (x_ε s) - P (x_star s) - fderiv ℝ P (x_star s) (z_ε s)) +
      (ε * kelleyPulse t₀ h s) • (P (x_ε s) - P (x_star s)) +
      (ε * kelleyPulse t₀ h s) • P (x_star s)
  have hεp_meas : AEStronglyMeasurable (fun s ↦ ε * kelleyPulse t₀ h s) μ :=
    ((stronglyMeasurable_kelleyPulse t₀ h).const_mul ε).aestronglyMeasurable
  have hεp_bd : ∀ s ∈ Icc a b, |ε * kelleyPulse t₀ h s| ≤ ε := fun s _ ↦ by
    rw [abs_mul, abs_of_pos hε_pos]
    exact mul_le_of_le_one_right hε_pos.le (abs_kelleyPulse_le_one t₀ h s)
  have hu_ε_bd : ∀ s ∈ Icc a b, |u_ε s| ≤ U_bd := fun s hs ↦ by
    have hm := hu_ε_mem s hs; dsimp only [U_bd]; rw [abs_le]
    exact ⟨by linarith [hm.1, neg_le_abs uMin, le_max_left |uMin| |uMax|],
      by linarith [hm.2, le_abs_self uMax, le_max_right |uMin| |uMax|]⟩
  have hv_ε_int : IntegrableOn v_ε (Icc a b) := by
    have hcQ := ((hQ.continuous.comp_continuousOn hx_ε_cont).sub
      (hQ.continuous.comp_continuousOn hx_cont)).sub
      ((hDQ_cont.comp_continuousOn hx_cont).clm_apply hz_ε_cont)
    have hcP := ((hP.continuous.comp_continuousOn hx_ε_cont).sub
      (hP.continuous.comp_continuousOn hx_cont)).sub
      ((hDP_cont.comp_continuousOn hx_cont).clm_apply hz_ε_cont)
    exact ((hcQ.integrableOn_Icc.add (integrableOn_smul_continuousOn hu_meas hU_bd hcP)).add
      (integrableOn_smul_continuousOn hεp_meas hεp_bd
        ((hP.continuous.comp_continuousOn hx_ε_cont).sub
          (hP.continuous.comp_continuousOn hx_cont)))).add
      (integrableOn_smul_continuousOn hεp_meas hεp_bd (hP.continuous.comp_continuousOn hx_cont))
  have hz_ε_sol : ∀ t ∈ Icc a b, z_ε t = z_ε a + ∫ s in a..t, (A s (z_ε s) + v_ε s) := by
    intro t ht; rw [hza, zero_add]
    have h1_int : IntervalIntegrable (fun s ↦ Q (x_ε s) + u_ε s • P (x_ε s)) volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hQ.continuous.comp_continuousOn hx_ε_cont).integrableOn_Icc.mono_set
          (Icc_subset_Icc_right ht.2) |>.add ((integrableOn_smul_continuousOn hu_ε_meas hu_ε_bd
          (hP.continuous.comp_continuousOn hx_ε_cont)).mono_set (Icc_subset_Icc_right ht.2)))
    have h2_int : IntervalIntegrable (fun s ↦ Q (x_star s) + u_star s • P (x_star s)) volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hQ.continuous.comp_continuousOn hx_cont).integrableOn_Icc.mono_set
          (Icc_subset_Icc_right ht.2) |>.add ((integrableOn_smul_continuousOn hu_meas hU_bd
          (hP.continuous.comp_continuousOn hx_cont)).mono_set (Icc_subset_Icc_right ht.2)))
    have hcongr : (∫ s in a..t, (A s (z_ε s) + v_ε s)) =
        ∫ s in a..t, ((Q (x_ε s) + u_ε s • P (x_ε s)) - (Q (x_star s) + u_star s • P (x_star s))) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        dsimp only [A, v_ε, z_ε, u_ε]
        simp only [add_apply, smul_apply, add_smul, smul_sub]; abel
    rw [hcongr, intervalIntegral.integral_sub h1_int h2_int]
    dsimp [z_ε]; rw [hx_ε_sol t ht, hx_sol t ht]; abel
  have hadj_pair : inner ℝ (gradient φ (x_star b)) (z_ε b) =
      ∫ s in a..b, inner ℝ (lam s) (v_ε s) := by
    have hlam_b : lam b = gradient φ (x_star b) := by
      simpa only [intervalIntegral.integral_same, add_zero] using
        hlam_sol b (right_mem_Icc.mpr hab.le)
    have hdual := ODE.inner_adjoint_sub_eq_integral hab.le hA_meas hA_norm_int hv_ε_int
      (integrableOn_zero (μ := volume)) hz_ε_cont hlam_cont hz_ε_sol
      (fun s hs ↦ by rw [hlam_b]; simpa only [add_zero] using hlam_sol s hs)
    simpa only [hlam_b, hza, inner_zero_right, sub_zero, inner_zero_left] using hdual
  have hgrad_eq : inner ℝ (gradient φ (x_star b)) (z_ε b) = fderiv ℝ φ (x_star b) (z_ε b) := by
    have hf_d := (hφ.differentiable two_ne_zero (x_star b)).hasGradientAt.hasFDerivAt.fderiv
    rw [hf_d, InnerProductSpace.toDual_apply_apply]
  have hφ_exp : φ (x_ε b) - φ (x_star b) =
      (∫ s in a..b, inner ℝ (lam s) (v_ε s)) +
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) (x_star b) (z_ε b) (z_ε b) +
        ContDiff.taylorRemainder2 φ (x_star b) (z_ε b) := by
    have htay := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2_real φ
      (x_star b) (z_ε b)
    rw [show x_star b + z_ε b = x_ε b by dsimp [z_ε]; abel] at htay
    linarith [htay, hgrad_eq, hadj_pair]
  let remQ : ℝ → E := fun s ↦ ContDiff.taylorRemainder2 Q (x_star s) (z_ε s)
  let remP : ℝ → E := fun s ↦ ContDiff.taylorRemainder2 P (x_star s) (z_ε s)
  let remP1 : ℝ → E := fun s ↦ Convex.taylorRemainder P (x_ε s) (x_star s)
  have hsw_zero : ∀ s ∈ Icc a b,
      inner ℝ (lam s) ((ε * kelleyPulse t₀ h s) • P (x_star s)) = 0 := fun s _ ↦ by
    by_cases hmem : s ∈ Ioc (t₀ - h) (t₀ + h)
    · have hs0 := hswitch s ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      rw [switchingFun_apply] at hs0; rw [inner_smul_right, hs0, mul_zero]
    · rw [kelleyPulse_eq_zero_of_notMem hh_pos.le hmem, mul_zero, zero_smul, inner_zero_right]
  let F_quad : ℝ → ℝ := fun s ↦
    (1 / 2 : ℝ) * inner ℝ (lam s)
      (fderiv ℝ (fderiv ℝ Q) (x_star s) (z_ε s) (z_ε s) +
        u_star s • fderiv ℝ (fderiv ℝ P) (x_star s) (z_ε s) (z_ε s)) +
    (ε * kelleyPulse t₀ h s) * inner ℝ (lam s) (fderiv ℝ P (x_star s) (z_ε s))
  let F_quad0 : ℝ → ℝ := fun s ↦
    (1 / 2 : ℝ) * inner ℝ (lam s)
      (fderiv ℝ (fderiv ℝ Q) (x_star s) (ε • y₁ s) (ε • y₁ s) +
        u_star s • fderiv ℝ (fderiv ℝ P) (x_star s) (ε • y₁ s) (ε • y₁ s)) +
    (ε * kelleyPulse t₀ h s) * inner ℝ (lam s) (fderiv ℝ P (x_star s) (ε • y₁ s))
  let F_rem : ℝ → ℝ := fun s ↦
    inner ℝ (lam s) (remQ s + u_star s • remP s + (ε * kelleyPulse t₀ h s) • remP1 s)
  have hF_quad_int := integrableOn_kelleyQuad hQ hP hab.le hx_cont hlam_cont hz_ε_cont
    hu_meas hU_bd t₀ h (c := ε)
  have hepy_cont : ContinuousOn (fun s ↦ ε • y₁ s) (Icc a b) :=
    (continuousOn_const (c := ε)).smul hy₁_cont
  have hF_quad0_int : IntervalIntegrable F_quad0 volume a b :=
    integrableOn_kelleyQuad hQ hP hab.le hx_cont hlam_cont hepy_cont hu_meas hU_bd t₀ h (c := ε)
  have hF_rem_int : IntervalIntegrable F_rem volume a b := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr ?_
    have hrQ_c : ContinuousOn remQ (Icc a b) := by
      rw [show remQ = fun s ↦ Q (x_ε s) - Q (x_star s) - fderiv ℝ Q (x_star s) (z_ε s) -
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ Q) (x_star s) (z_ε s) (z_ε s) by
        ext s; dsimp [remQ]
        rw [ContDiff.taylorRemainder2_apply, show x_star s + z_ε s = x_ε s by dsimp [z_ε]; abel]]
      exact (((hQ.continuous.comp_continuousOn hx_ε_cont).sub
        (hQ.continuous.comp_continuousOn hx_cont)).sub
        ((hDQ_cont.comp_continuousOn hx_cont).clm_apply hz_ε_cont)).sub
        ((continuousOn_const (c := (1 / 2 : ℝ))).smul
          (((hD2Q_cont.comp_continuousOn hx_cont).clm_apply hz_ε_cont).clm_apply hz_ε_cont))
    have hrP_c : ContinuousOn remP (Icc a b) := by
      rw [show remP = fun s ↦ P (x_ε s) - P (x_star s) - fderiv ℝ P (x_star s) (z_ε s) -
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ P) (x_star s) (z_ε s) (z_ε s) by
        ext s; dsimp [remP]
        rw [ContDiff.taylorRemainder2_apply, show x_star s + z_ε s = x_ε s by dsimp [z_ε]; abel]]
      exact (((hP.continuous.comp_continuousOn hx_ε_cont).sub
        (hP.continuous.comp_continuousOn hx_cont)).sub
        ((hDP_cont.comp_continuousOn hx_cont).clm_apply hz_ε_cont)).sub
        ((continuousOn_const (c := (1 / 2 : ℝ))).smul
          (((hD2P_cont.comp_continuousOn hx_cont).clm_apply hz_ε_cont).clm_apply hz_ε_cont))
    have hrP1_c : ContinuousOn remP1 (Icc a b) := by
      rw [show remP1 = fun s ↦ P (x_ε s) - P (x_star s) - fderiv ℝ P (x_star s) (z_ε s) by
        ext s; dsimp [remP1]; rw [Convex.taylorRemainder_def]]
      exact ((hP.continuous.comp_continuousOn hx_ε_cont).sub
        (hP.continuous.comp_continuousOn hx_cont)).sub
        ((hDP_cont.comp_continuousOn hx_cont).clm_apply hz_ε_cont)
    rw [show F_rem = fun s ↦ inner ℝ (lam s) (remQ s) + u_star s * inner ℝ (lam s) (remP s) +
        (ε * kelleyPulse t₀ h s) * inner ℝ (lam s) (remP1 s) by
      ext s; dsimp only [F_rem]; simp only [inner_add_right, inner_smul_right]]
    exact ((continuous_inner.comp_continuousOn (hlam_cont.prodMk hrQ_c)).integrableOn_Icc.add
      (integrableOn_smul_continuousOn hu_meas hU_bd
        (continuous_inner.comp_continuousOn (hlam_cont.prodMk hrP_c)))).add
      (integrableOn_smul_continuousOn hεp_meas hεp_bd
        (continuous_inner.comp_continuousOn (hlam_cont.prodMk hrP1_c)))
  have hint_split : ∫ s in a..b, inner ℝ (lam s) (v_ε s) =
      (∫ s in a..b, F_quad s) + (∫ s in a..b, F_rem s) := by
    have hcongr : ∫ s in a..b, inner ℝ (lam s) (v_ε s) = ∫ s in a..b, (F_quad s + F_rem s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hab.le] at hs
      have hv_split : v_ε s =
          ((1 / 2 : ℝ) • (fderiv ℝ (fderiv ℝ Q) (x_star s) (z_ε s) (z_ε s) +
            u_star s • fderiv ℝ (fderiv ℝ P) (x_star s) (z_ε s) (z_ε s)) +
          (ε * kelleyPulse t₀ h s) • fderiv ℝ P (x_star s) (z_ε s)) +
          ((remQ s + u_star s • remP s + (ε * kelleyPulse t₀ h s) • remP1 s) +
            (ε * kelleyPulse t₀ h s) • P (x_star s)) := by
        dsimp only [v_ε, remQ, remP, remP1]
        rw [ContDiff.taylorRemainder2_apply, ContDiff.taylorRemainder2_apply,
          Convex.taylorRemainder_def, show x_star s + z_ε s = x_ε s by dsimp [z_ε]; abel,
          show x_ε s - x_star s = z_ε s by rfl]
        simp only [smul_add, smul_sub, smul_comm (1 / 2 : ℝ) (u_star s)]; abel
      rw [hv_split, inner_add_right, inner_add_right, inner_add_right, hsw_zero s hs, add_zero,
        inner_smul_right, inner_smul_right]
    rw [hcongr, intervalIntegral.integral_add hF_quad_int hF_rem_int]
  have hF_quad0_eq : ∫ s in a..b, F_quad0 s = ε ^ 2 *
      ((∫ t in a..b, kelleyPulse t₀ h t * inner ℝ (lam t) (fderiv ℝ P (x_star t) (y₁ t))) +
        (1 / 2 : ℝ) * ∫ t in a..b, inner ℝ (lam t)
          (fderiv ℝ (fderiv ℝ Q) (x_star t) (y₁ t) (y₁ t) +
            u_star t • fderiv ℝ (fderiv ℝ P) (x_star t) (y₁ t) (y₁ t))) := by
    have hcongr : ∫ s in a..b, F_quad0 s = ∫ s in a..b, ε ^ 2 *
        (kelleyPulse t₀ h s * inner ℝ (lam s) (fderiv ℝ P (x_star s) (y₁ s)) +
          (1 / 2 : ℝ) * inner ℝ (lam s)
            (fderiv ℝ (fderiv ℝ Q) (x_star s) (y₁ s) (y₁ s) +
              u_star s • fderiv ℝ (fderiv ℝ P) (x_star s) (y₁ s) (y₁ s))) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        dsimp only [F_quad0]
        simp only [map_smul, smul_apply, smul_smul, inner_add_right, inner_smul_right]
        ring
    have hint_part1 : IntervalIntegrable
        (fun s ↦ kelleyPulse t₀ h s * inner ℝ (lam s) (fderiv ℝ P (x_star s) (y₁ s))) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
        (integrableOn_smul_continuousOn (stronglyMeasurable_kelleyPulse t₀ h).aestronglyMeasurable
          (fun s _ ↦ abs_kelleyPulse_le_one t₀ h s)
          (continuous_inner.comp_continuousOn
            (hlam_cont.prodMk ((hDP_cont.comp_continuousOn hx_cont).clm_apply hy₁_cont))))
    have hint_part2 : IntervalIntegrable (fun s ↦ inner ℝ (lam s)
        (fderiv ℝ (fderiv ℝ Q) (x_star s) (y₁ s) (y₁ s) +
          u_star s • fderiv ℝ (fderiv ℝ P) (x_star s) (y₁ s) (y₁ s))) volume a b := by
      have hD2Q_c := ((hD2Q_cont.comp_continuousOn hx_cont).clm_apply hy₁_cont).clm_apply hy₁_cont
      have hD2P_c := ((hD2P_cont.comp_continuousOn hx_cont).clm_apply hy₁_cont).clm_apply hy₁_cont
      rw [show (fun s ↦ inner ℝ (lam s)
          (fderiv ℝ (fderiv ℝ Q) (x_star s) (y₁ s) (y₁ s) +
            u_star s • fderiv ℝ (fderiv ℝ P) (x_star s) (y₁ s) (y₁ s))) =
          fun s ↦ inner ℝ (lam s) (fderiv ℝ (fderiv ℝ Q) (x_star s) (y₁ s) (y₁ s)) +
            u_star s * inner ℝ (lam s) (fderiv ℝ (fderiv ℝ P) (x_star s) (y₁ s) (y₁ s)) by
        ext s; rw [inner_add_right, inner_smul_right]]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
        ((continuous_inner.comp_continuousOn (hlam_cont.prodMk hD2Q_c)).integrableOn_Icc.add
          (integrableOn_smul_continuousOn hu_meas hU_bd
            (continuous_inner.comp_continuousOn (hlam_cont.prodMk hD2P_c))))
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hint_part1 (hint_part2.const_mul (1 / 2)),
      intervalIntegral.integral_const_mul]
  have hterm_quad_diff :
      |(1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) (x_star b) (z_ε b) (z_ε b) -
          (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) (x_star b) (ε • y₁ b) (ε • y₁ b)| ≤
        ((1 / 2 : ℝ) * ‖fderiv ℝ (fderiv ℝ φ) (x_star b)‖ * (C₁ + M_y) * C₂ * ε) * ε ^ 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hb := bilinear_sub_norm_le (fderiv ℝ (fderiv ℝ φ) (x_star b)) (z_ε b) (ε • y₁ b)
    rw [Real.norm_eq_abs] at hb
    have hb_right := right_mem_Icc.mpr hab.le
    have hnorm_sum : ‖z_ε b‖ + ‖ε • y₁ b‖ ≤ (C₁ + M_y) * ε := by
      rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
      linarith [hx_ε_bd b hb_right,
        mul_le_mul_of_nonneg_left ((hMy₀ b hb_right).trans (le_max_left My₀ 0)) hε_pos.le]
    have hnorm_diff : ‖z_ε b - ε • y₁ b‖ ≤ C₂ * ε ^ 2 := hlin_bd b hb_right
    have hmul_b : ‖fderiv ℝ (fderiv ℝ φ) (x_star b)‖ * (‖z_ε b‖ + ‖ε • y₁ b‖) *
        ‖z_ε b - ε • y₁ b‖ ≤
        ‖fderiv ℝ (fderiv ℝ φ) (x_star b)‖ * ((C₁ + M_y) * ε) * (C₂ * ε ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hnorm_sum (norm_nonneg _)) hnorm_diff
        (norm_nonneg _) (mul_nonneg (norm_nonneg _)
          (mul_nonneg (add_nonneg hC₁_nn (le_max_right My₀ 0)) hε_pos.le))
    calc (1 / 2 : ℝ) * |fderiv ℝ (fderiv ℝ φ) (x_star b) (z_ε b) (z_ε b) -
            fderiv ℝ (fderiv ℝ φ) (x_star b) (ε • y₁ b) (ε • y₁ b)|
      _ ≤ (1 / 2 : ℝ) * (‖fderiv ℝ (fderiv ℝ φ) (x_star b)‖ *
            ((C₁ + M_y) * ε) * (C₂ * ε ^ 2)) :=
          mul_le_mul_of_nonneg_left (hb.trans hmul_b) (by norm_num)
      _ = ((1 / 2 : ℝ) * ‖fderiv ℝ (fderiv ℝ φ) (x_star b)‖ * (C₁ + M_y) * C₂ * ε) * ε ^ 2 := by
          ring
  have hF_quad_diff : |(∫ s in a..b, F_quad s) - (∫ s in a..b, F_quad0 s)| ≤
      ((b - a) * M_lam * (L_P * C₂ + (1 / 2 : ℝ) * (M_Q2 + U_bd * M_P2) * (C₁ + M_y) * C₂) * ε) *
        ε ^ 2 := by
    rw [← intervalIntegral.integral_sub hF_quad_int hF_quad0_int]
    refine (intervalIntegral.norm_integral_le_integral_norm hab.le).trans
      ((intervalIntegral.integral_mono_on hab.le (hF_quad_int.sub hF_quad0_int).norm
        (intervalIntegrable_const
          (c := M_lam * (L_P * C₂ + (1 / 2 : ℝ) * (M_Q2 + U_bd * M_P2) * (C₁ + M_y) * C₂) *
            ε ^ 3))
        fun s hs ↦ ?_).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring))
    have hs_ab : s ∈ Icc a b := hs
    rw [Real.norm_eq_abs]
    rw [show F_quad s - F_quad0 s =
        (1 / 2 : ℝ) * (inner ℝ (lam s)
          ((fderiv ℝ (fderiv ℝ Q) (x_star s) (z_ε s) (z_ε s) -
              fderiv ℝ (fderiv ℝ Q) (x_star s) (ε • y₁ s) (ε • y₁ s)) +
            u_star s • (fderiv ℝ (fderiv ℝ P) (x_star s) (z_ε s) (z_ε s) -
              fderiv ℝ (fderiv ℝ P) (x_star s) (ε • y₁ s) (ε • y₁ s)))) +
        (ε * kelleyPulse t₀ h s) * inner ℝ (lam s) (fderiv ℝ P (x_star s) (z_ε s - ε • y₁ s)) by
      dsimp only [F_quad, F_quad0]
      simp only [map_sub, inner_sub_right, inner_add_right, inner_smul_right, smul_sub]; ring]
    have hsum_bd : ‖z_ε s‖ + ‖ε • y₁ s‖ ≤ (C₁ + M_y) * ε := by
      rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
      linarith [hx_ε_bd s hs_ab,
        mul_le_mul_of_nonneg_left ((hMy₀ s hs_ab).trans (le_max_left My₀ 0)) hε_pos.le]
    have hlin_s : ‖z_ε s - ε • y₁ s‖ ≤ C₂ * ε ^ 2 := hlin_bd s hs_ab
    have hsum_nn : 0 ≤ (C₁ + M_y) * ε :=
      mul_nonneg (add_nonneg hC₁_nn (le_max_right My₀ 0)) hε_pos.le
    have hMQ2_nn : 0 ≤ M_Q2 := le_max_right _ _
    have hbQ : ‖fderiv ℝ (fderiv ℝ Q) (x_star s) (z_ε s) (z_ε s) -
        fderiv ℝ (fderiv ℝ Q) (x_star s) (ε • y₁ s) (ε • y₁ s)‖ ≤
        M_Q2 * (C₁ + M_y) * C₂ * ε ^ 3 :=
      (bilinear_sub_norm_le (fderiv ℝ (fderiv ℝ Q) (x_star s)) (z_ε s) (ε • y₁ s)).trans (by
        have h1 : ‖fderiv ℝ (fderiv ℝ Q) (x_star s)‖ ≤ M_Q2 :=
          (hMQ2₀ _ (hx_in_K s hs_ab)).trans (le_max_left _ _)
        have hmul1 : ‖fderiv ℝ (fderiv ℝ Q) (x_star s)‖ * (‖z_ε s‖ + ‖ε • y₁ s‖) ≤
            M_Q2 * ((C₁ + M_y) * ε) :=
          mul_le_mul h1 hsum_bd (add_nonneg (norm_nonneg _) (norm_nonneg _)) hMQ2_nn
        exact (mul_le_mul hmul1 hlin_s (norm_nonneg _) (mul_nonneg hMQ2_nn hsum_nn)).trans_eq
          (by ring))
    have hbP : ‖u_star s • (fderiv ℝ (fderiv ℝ P) (x_star s) (z_ε s) (z_ε s) -
        fderiv ℝ (fderiv ℝ P) (x_star s) (ε • y₁ s) (ε • y₁ s))‖ ≤
        U_bd * M_P2 * (C₁ + M_y) * C₂ * ε ^ 3 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hb := bilinear_sub_norm_le (fderiv ℝ (fderiv ℝ P) (x_star s)) (z_ε s) (ε • y₁ s)
      have h1 : ‖fderiv ℝ (fderiv ℝ P) (x_star s)‖ ≤ M_P2 := hMP2_K _ (hx_in_K s hs_ab)
      have hmul1 : ‖fderiv ℝ (fderiv ℝ P) (x_star s)‖ * (‖z_ε s‖ + ‖ε • y₁ s‖) ≤
          M_P2 * ((C₁ + M_y) * ε) :=
        mul_le_mul h1 hsum_bd (add_nonneg (norm_nonneg _) (norm_nonneg _)) hMP2_nn
      have hmul2 : ‖fderiv ℝ (fderiv ℝ P) (x_star s) (z_ε s) (z_ε s) -
          fderiv ℝ (fderiv ℝ P) (x_star s) (ε • y₁ s) (ε • y₁ s)‖ ≤
          M_P2 * ((C₁ + M_y) * ε) * (C₂ * ε ^ 2) :=
        hb.trans (mul_le_mul hmul1 hlin_s (norm_nonneg _) (mul_nonneg hMP2_nn hsum_nn))
      exact (mul_le_mul (hU_bd s hs_ab) hmul2 (norm_nonneg _) hU_nn).trans_eq (by ring)
    have hdp : |(ε * kelleyPulse t₀ h s) *
        inner ℝ (lam s) (fderiv ℝ P (x_star s) (z_ε s - ε • y₁ s))| ≤
        M_lam * L_P * C₂ * ε ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos hε_pos]
      have h2 : |inner ℝ (lam s) (fderiv ℝ P (x_star s) (z_ε s - ε • y₁ s))| ≤
          M_lam * (L_P * (C₂ * ε ^ 2)) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul ((hMlam₀ s hs_ab).trans (le_max_left _ _))
          (((fderiv ℝ P (x_star s)).le_opNorm _).trans (mul_le_mul
            ((hLP₀ _ (hx_in_K s hs_ab)).trans (le_max_left _ _)) hlin_s
            (norm_nonneg _) hLP_nn)) (norm_nonneg _) hMlam_nn)
      exact (mul_le_mul (mul_le_of_le_one_right hε_pos.le (abs_kelleyPulse_le_one t₀ h s)) h2
        (abs_nonneg _) hε_pos.le).trans_eq (by ring)
    have hpart1 : |(1 / 2 : ℝ) * inner ℝ (lam s)
        ((fderiv ℝ (fderiv ℝ Q) (x_star s) (z_ε s) (z_ε s) -
            fderiv ℝ (fderiv ℝ Q) (x_star s) (ε • y₁ s) (ε • y₁ s)) +
          u_star s • (fderiv ℝ (fderiv ℝ P) (x_star s) (z_ε s) (z_ε s) -
            fderiv ℝ (fderiv ℝ P) (x_star s) (ε • y₁ s) (ε • y₁ s)))| ≤
        (1 / 2 : ℝ) * M_lam * (M_Q2 + U_bd * M_P2) * (C₁ + M_y) * C₂ * ε ^ 3 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hin := (abs_real_inner_le_norm (lam s) _).trans (mul_le_mul
        ((hMlam₀ s hs_ab).trans (le_max_left _ _))
        ((norm_add_le _ _).trans (add_le_add hbQ hbP)) (norm_nonneg _) hMlam_nn)
      exact (mul_le_mul_of_nonneg_left hin (by norm_num)).trans_eq (by ring)
    exact (abs_add_le _ _).trans ((add_le_add hpart1 hdp).trans_eq (by ring))
  have hF_rem_bd : |∫ s in a..b, F_rem s| ≤
      ((b - a) * M_lam * ((1 + U_bd) * θ₀ * C₁ ^ 2 + (M_P2 / 2) * C₁ ^ 2 * ε)) * ε ^ 2 := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab.le).trans
      ((intervalIntegral.integral_mono_on hab.le hF_rem_int.norm
        (intervalIntegrable_const
          (c := M_lam * ((1 + U_bd) * θ₀ * C₁ ^ 2 + (M_P2 / 2) * C₁ ^ 2 * ε) * ε ^ 2))
        fun s hs ↦ ?_).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring))
    have hs_ab : s ∈ Icc a b := hs
    rw [Real.norm_eq_abs]
    have hz_sq : ‖z_ε s‖ ^ 2 ≤ C₁ ^ 2 * ε ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hx_ε_bd s hs_ab) 2).trans_eq (by ring)
    have h1 : ‖remQ s‖ ≤ θ₀ * C₁ ^ 2 * ε ^ 2 :=
      ((hremQ (x_star s) (hx_in_K s hs_ab) (z_ε s)
        ((hx_ε_bd s hs_ab).trans_lt (hC₁ε_δ.trans_le (min_le_left _ _)))).trans
        (mul_le_mul_of_nonneg_left hz_sq hθ₀.le)).trans_eq (by ring)
    have h2 : ‖u_star s • remP s‖ ≤ U_bd * (θ₀ * C₁ ^ 2 * ε ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs]
      have hrem_p := (hremP (x_star s) (hx_in_K s hs_ab) (z_ε s)
        ((hx_ε_bd s hs_ab).trans_lt
          (hC₁ε_δ.trans_le ((min_le_right _ _).trans (min_le_left _ _))))).trans
        (mul_le_mul_of_nonneg_left hz_sq hθ₀.le)
      exact mul_le_mul (hU_bd s hs_ab) (hrem_p.trans_eq (by ring)) (norm_nonneg _) hU_nn
    have h3 : ‖(ε * kelleyPulse t₀ h s) • remP1 s‖ ≤ ε * ((M_P2 / 2) * C₁ ^ 2 * ε ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε_pos]
      have hbd := Convex.norm_taylorRemainder_le_of_convex isOpen_univ hP.contDiffOn hK_conv
        (subset_univ _) hMP2_K (hx_ε_in_K s hs_ab) (hx_in_K s hs_ab)
      have hbd' : ‖remP1 s‖ ≤ (M_P2 / 2) * C₁ ^ 2 * ε ^ 2 :=
        (hbd.trans (mul_le_mul_of_nonneg_left hz_sq (by positivity))).trans_eq (by ring)
      exact mul_le_mul (mul_le_of_le_one_right hε_pos.le (abs_kelleyPulse_le_one t₀ h s)) hbd'
        (norm_nonneg _) hε_pos.le
    have hnorm_rem :
        ‖remQ s + u_star s • remP s + (ε * kelleyPulse t₀ h s) • remP1 s‖ ≤
          ((1 + U_bd) * θ₀ * C₁ ^ 2 + (M_P2 / 2) * C₁ ^ 2 * ε) * ε ^ 2 := by
      calc ‖remQ s + u_star s • remP s + (ε * kelleyPulse t₀ h s) • remP1 s‖
        _ ≤ ‖remQ s‖ + ‖u_star s • remP s‖ + ‖(ε * kelleyPulse t₀ h s) • remP1 s‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ ((1 + U_bd) * θ₀ * C₁ ^ 2 + (M_P2 / 2) * C₁ ^ 2 * ε) * ε ^ 2 := by linarith
    calc |F_rem s|
      _ ≤ ‖lam s‖ * ‖remQ s + u_star s • remP s + (ε * kelleyPulse t₀ h s) • remP1 s‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ M_lam * (((1 + U_bd) * θ₀ * C₁ ^ 2 + (M_P2 / 2) * C₁ ^ 2 * ε) * ε ^ 2) :=
          mul_le_mul ((hMlam₀ s hs_ab).trans (le_max_left _ _)) hnorm_rem
            (norm_nonneg _) hMlam_nn
      _ = M_lam * ((1 + U_bd) * θ₀ * C₁ ^ 2 + (M_P2 / 2) * C₁ ^ 2 * ε) * ε ^ 2 := by ring
  have hφ_tay_bd : |ContDiff.taylorRemainder2 φ (x_star b) (z_ε b)| ≤ θ₀ * C₁ ^ 2 * ε ^ 2 := by
    have hbd := hremφ (x_star b) (hx_in_K b (right_mem_Icc.mpr hab.le)) (z_ε b)
      ((hx_ε_bd b (right_mem_Icc.mpr hab.le)).trans_lt
        (hC₁ε_δ.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
    rw [Real.norm_eq_abs] at hbd
    calc |ContDiff.taylorRemainder2 φ (x_star b) (z_ε b)|
      _ ≤ θ₀ * ‖z_ε b‖ ^ 2 := hbd
      _ ≤ θ₀ * (C₁ * ε) ^ 2 := by gcongr; exact hx_ε_bd b (right_mem_Icc.mpr hab.le)
      _ = θ₀ * C₁ ^ 2 * ε ^ 2 := by ring
  have hφ_err : φ (x_ε b) - φ (x_star b) - ε ^ 2 * J₂ ≤
      (θ / (2 * S_den) * (S_den - 1) + C_rem3 * ε) * ε ^ 2 := by
    have hJ₂_eq : ε ^ 2 * J₂ =
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) (x_star b) (ε • y₁ b) (ε • y₁ b) +
        ∫ s in a..b, F_quad0 s := by
      rw [hF_quad0_eq]; simp only [map_smul, smul_apply, smul_eq_mul]; dsimp only [J₂]; ring
    rw [hφ_exp, hint_split, hJ₂_eq]
    have ht1 := (abs_le.mp hterm_quad_diff).2
    have ht2 := (abs_le.mp hF_quad_diff).2
    have ht3 := (abs_le.mp hF_rem_bd).2
    have ht4 := (abs_le.mp hφ_tay_bd).2
    have hsum_le : ((∫ s in a..b, F_quad s) + (∫ s in a..b, F_rem s) +
          (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) (x_star b) (z_ε b) (z_ε b) +
          ContDiff.taylorRemainder2 φ (x_star b) (z_ε b)) -
        ((1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) (x_star b) (ε • y₁ b) (ε • y₁ b) +
          ∫ s in a..b, F_quad0 s) ≤
        ((1 / 2 : ℝ) * ‖fderiv ℝ (fderiv ℝ φ) (x_star b)‖ * (C₁ + M_y) * C₂ * ε) * ε ^ 2 +
        ((b - a) * M_lam * (L_P * C₂ + (1 / 2 : ℝ) * (M_Q2 + U_bd * M_P2) * (C₁ + M_y) * C₂) *
          ε) * ε ^ 2 +
        ((b - a) * M_lam * ((1 + U_bd) * θ₀ * C₁ ^ 2 + (M_P2 / 2) * C₁ ^ 2 * ε)) * ε ^ 2 +
        θ₀ * C₁ ^ 2 * ε ^ 2 := by linarith
    refine hsum_le.trans ?_
    have hθ_nn : 0 ≤ θ₀ * ε ^ 2 := mul_nonneg hθ₀.le (sq_nonneg ε)
    have hS_sub : S_den - 1 = 1 + C₁ ^ 2 + (b - a) * M_lam * (1 + U_bd) * C₁ ^ 2 := by
      dsimp only [S_den]; ring
    have heq : ((1 / 2 : ℝ) * ‖fderiv ℝ (fderiv ℝ φ) (x_star b)‖ * (C₁ + M_y) * C₂ * ε) * ε ^ 2 +
        ((b - a) * M_lam * (L_P * C₂ + (1 / 2 : ℝ) * (M_Q2 + U_bd * M_P2) * (C₁ + M_y) * C₂) *
          ε) * ε ^ 2 +
        ((b - a) * M_lam * ((1 + U_bd) * θ₀ * C₁ ^ 2 + (M_P2 / 2) * C₁ ^ 2 * ε)) * ε ^ 2 +
        θ₀ * C₁ ^ 2 * ε ^ 2 + θ₀ * ε ^ 2 =
        (θ / (2 * S_den) * (S_den - 1) + C_rem3 * ε) * ε ^ 2 := by
      rw [hS_sub]; dsimp only [θ₀, C_rem3]; ring
    linarith
  exact kelley_eps_limit_step hθ hS_den hε_pos hopt_ε hCrem3ε hφ_err

end KelleyHelpers

end Dynamics
