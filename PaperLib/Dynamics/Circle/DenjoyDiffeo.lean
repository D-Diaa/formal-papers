module

public import PaperLib.Dynamics.Circle.CircleDiffeo
public import PaperLib.Dynamics.Circle.DenjoySequence
public import PaperLib.Dynamics.Circle.DenjoySystem
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Smooth $C^{1+\theta}$ Denjoy Circle Diffeomorphism Realizations

Explicit piecewise-linear-derivative $C^{1+\theta}$ Denjoy realization
`Dynamics.denjoySmoothHomeo α ℓ` (via `Dynamics.denjoySmoothDeriv` and `Dynamics.denjoySmoothLift`)
on `UnitAddCircle` ($\mathbb{S} = \mathbb{R}/\mathbb{Z}$), whose semiconjugacy to
`circleRotation α` has prescribed wandering gap lengths `ℓ n`, derivative equal to $1$ outside all
gaps (and in particular at every gap endpoint), $C^{1+\theta}$ regularity for every
`IsDenjoySeq δ ℓ` with strictly positive weights ($0 < \theta < \delta$), and exact $C^{1+\delta}$
regularity for `classicalDenjoySeq δ`.

## Main declarations

- `Dynamics.denjoySmoothDeriv`, `Dynamics.denjoySmoothDeriv_def`,
  `Dynamics.periodic_denjoySmoothDeriv`, `Dynamics.denjoySmoothDeriv_pos`,
  `Dynamics.denjoySmoothDeriv_eq_one_of_notMem_gap`,
  `Dynamics.holderWith_denjoySmoothDeriv`, `Dynamics.continuous_denjoySmoothDeriv`,
  `Dynamics.intervalIntegral_denjoySmoothDeriv_gap`,
  `Dynamics.intervalIntegral_denjoySmoothDeriv_unit`: $1$-periodic $\theta$-Hölder lift derivative
  equal to $1$ outside all gaps and integrating to $\ell_{n+1}$ on $J_n$ and $1$ over $[0, 1]$.
- `Dynamics.denjoySmoothLift`, `Dynamics.denjoySmoothLift_def`, `Dynamics.denjoySmoothLift_zero`,
  `Dynamics.hasDerivAt_denjoySmoothLift`, `Dynamics.deriv_denjoySmoothLift`,
  `Dynamics.deriv_denjoySmoothLift_denjoyGapLift`,
  `Dynamics.deriv_denjoySmoothLift_denjoyGapLiftLeft`, `Dynamics.denjoySmoothLift_add_one`:
  degree-$1$ $C^1$ antiderivative lift with derivative $1$ at every left/right gap endpoint.
- `Dynamics.denjoySmoothHomeo`, `Dynamics.denjoySmoothHomeo_def`,
  `Dynamics.denjoySmoothHomeo_coe`, `Dynamics.isCircleC1Lift_denjoySmoothLift`,
  `Dynamics.denjoySmoothLift_denjoyGapLift`, `Dynamics.denjoySmoothLift_denjoyGapLiftLeft`,
  `Dynamics.denjoySemiConjLift_denjoySmoothLift`,
  `Dynamics.isC1HolderCircleDiffeo_denjoySmoothHomeo`,
  `Dynamics.isDenjoyCircleSystem_denjoySmoothHomeo`: general $C^{1+\theta}$ Denjoy circle
  diffeomorphism and `IsDenjoyCircleSystem` realization.
- `Dynamics.exists_abs_sub_le_mul_rpow_of_isDenjoySeq`,
  `Dynamics.exists_abs_sub_le_mul_rpow_classicalDenjoySeq`,
  `Dynamics.isC1HolderCircleDiffeo_denjoySmoothHomeo_of_isDenjoySeq`,
  `Dynamics.isDenjoyCircleSystem_denjoySmoothHomeo_of_isDenjoySeq`,
  `Dynamics.isC1HolderCircleDiffeo_denjoySmoothHomeo_classical`,
  `Dynamics.isDenjoyCircleSystem_denjoySmoothHomeo_classical`: $C^{1+\theta}$ realizations for
  arbitrary positive `IsDenjoySeq δ ℓ` ($0 < \theta < \delta$) and exact $C^{1+\delta}$ realization
  for `classicalDenjoySeq δ`.
-/

public section

namespace Dynamics

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Interval NNReal Topology

section SmoothBump

private lemma abs_max_const_sub_max_const_le (c x y : ℝ) :
    |max c x - max c y| ≤ |x - y| := by
  rw [abs_le]; rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy <;>
    simp only [max_eq_right, max_eq_left, hx, hy] <;>
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]

private lemma abs_min_const_sub_min_const_le (c x y : ℝ) :
    |min c x - min c y| ≤ |x - y| := by
  rw [abs_le]; rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy <;>
    simp only [min_eq_left, min_eq_right, hx, hy] <;>
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]

private noncomputable def bumpTri (t : ℝ) : ℝ := max 0 (1 - |2 * t - 1|)

private lemma bumpTri_nonneg (t : ℝ) : 0 ≤ bumpTri t := le_max_left _ _

private lemma bumpTri_le_one (t : ℝ) : bumpTri t ≤ 1 :=
  max_le zero_le_one (by linarith [abs_nonneg (2 * t - 1)])

private lemma bumpTri_eq_zero_of_notMem {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) : bumpTri t = 0 := by
  dsimp [bumpTri]; rw [max_eq_left_iff]; rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
  rcases ht with hle | hge
  · have habs : |2 * t - 1| = 1 - 2 * t := by rw [abs_of_nonpos (by linarith)]; ring
    linarith
  · have habs : |2 * t - 1| = 2 * t - 1 := abs_of_nonneg (by linarith)
    linarith

private lemma abs_bumpTri_sub_le (u v : ℝ) : |bumpTri u - bumpTri v| ≤ 2 * |u - v| := by
  calc |bumpTri u - bumpTri v|
      ≤ |(1 - |2 * u - 1|) - (1 - |2 * v - 1|)| := abs_max_const_sub_max_const_le 0 _ _
    _ = |(|2 * v - 1| - |2 * u - 1|)| := by congr 1; ring
    _ ≤ |(2 * v - 1) - (2 * u - 1)| := abs_abs_sub_abs_le _ _
    _ = 2 * |u - v| := by
        rw [show (2 * v - 1) - (2 * u - 1) = (-2) * (u - v) by ring, abs_mul]; norm_num

private lemma continuous_bumpTri : Continuous bumpTri :=
  continuous_const.max (continuous_const.sub ((continuous_const.mul continuous_id).sub
    continuous_const).abs)

private lemma intervalIntegral_bumpTri : ∫ t in (0 : ℝ)..1, bumpTri t = 1 / 2 := by
  have hint1 : ∫ t in (0 : ℝ)..(1 / 2), bumpTri t = 1 / 4 := by
    have heq : EqOn bumpTri (fun t : ℝ ↦ 2 * t) [[(0 : ℝ), 1 / 2]] := by
      intro t ht; rw [uIcc_of_le (by norm_num)] at ht
      dsimp [bumpTri]
      rw [abs_of_nonpos (by linarith [ht.2]), max_eq_right (by linarith [ht.1])]; ring
    rw [intervalIntegral.integral_congr heq]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t ^ 2)
      (fun t _ ↦ by simpa using (hasDerivAt_pow 2 t))
      ((by fun_prop : Continuous fun t : ℝ ↦ 2 * t).intervalIntegrable 0 (1 / 2))
    rw [hftc]; norm_num
  have hint2 : ∫ t in (1 / 2 : ℝ)..1, bumpTri t = 1 / 4 := by
    have heq : EqOn bumpTri (fun t : ℝ ↦ 2 - 2 * t) [[(1 / 2 : ℝ), 1]] := by
      intro t ht; rw [uIcc_of_le (by norm_num)] at ht
      dsimp [bumpTri]
      rw [abs_of_nonneg (by linarith [ht.1]), max_eq_right (by linarith [ht.2])]; ring
    rw [intervalIntegral.integral_congr heq]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ 2 * t - t ^ 2)
      (fun t _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
          simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
        have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        exact h1.sub h2)
      ((by fun_prop : Continuous fun t : ℝ ↦ 2 - 2 * t).intervalIntegrable (1 / 2) 1)
    rw [hftc]; norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (continuous_bumpTri.intervalIntegrable 0 (1 / 2))
      (continuous_bumpTri.intervalIntegrable (1 / 2) 1), hint1, hint2]
  norm_num

private noncomputable def bumpTrap (s t : ℝ) : ℝ := max 0 (min 1 (min (t / s) ((1 - t) / s)))

private lemma bumpTrap_le_one (s t : ℝ) : bumpTrap s t ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma bumpTrap_eq_zero_of_notMem {s t : ℝ} (hs : 0 < s) (ht : t ∉ Ioo (0 : ℝ) 1) :
    bumpTrap s t = 0 := by
  dsimp [bumpTrap]; rw [max_eq_left_iff, mem_Ioo, not_and_or, not_lt, not_lt] at *
  rcases ht with hle | hge
  · exact (min_le_right _ _).trans
      ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg hle hs.le))
  · exact (min_le_right _ _).trans
      ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le))

private lemma abs_bumpTrap_sub_le {s : ℝ} (hs : 0 < s) (u v : ℝ) :
    |bumpTrap s u - bumpTrap s v| ≤ (1 / s) * |u - v| := by
  have h1 : |u / s - v / s| = (1 / s) * |u - v| := by
    rw [← sub_div, abs_div, abs_of_pos hs]; ring
  have h2 : |(1 - u) / s - (1 - v) / s| = (1 / s) * |u - v| := by
    rw [← sub_div, abs_div, abs_of_pos hs, show (1 - u) - (1 - v) = -(u - v) by ring, abs_neg]; ring
  have hmin : |min (u / s) ((1 - u) / s) - min (v / s) ((1 - v) / s)| ≤ (1 / s) * |u - v| := by
    rw [abs_le]; have ha1 := abs_le.mp h1.le; have ha2 := abs_le.mp h2.le
    rcases le_total (u / s) ((1 - u) / s) with hu | hu <;>
      rcases le_total (v / s) ((1 - v) / s) with hv | hv
    · rw [min_eq_left hu, min_eq_left hv]; exact ha1
    · rw [min_eq_left hu, min_eq_right hv]; constructor <;> linarith
    · rw [min_eq_right hu, min_eq_left hv]; constructor <;> linarith
    · rw [min_eq_right hu, min_eq_right hv]; exact ha2
  exact (abs_max_const_sub_max_const_le 0 _ _).trans
    ((abs_min_const_sub_min_const_le 1 _ _).trans hmin)

private lemma continuous_bumpTrap (s : ℝ) : Continuous (bumpTrap s) :=
  continuous_const.max (continuous_const.min
    ((continuous_id.div_const s).min ((continuous_const.sub continuous_id).div_const s)))

private lemma intervalIntegral_bumpTrap {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1 / 2) :
    ∫ t in (0 : ℝ)..1, bumpTrap s t = 1 - s := by
  have hint1 : ∫ t in (0 : ℝ)..s, bumpTrap s t = s / 2 := by
    have heq : EqOn (bumpTrap s) (fun t : ℝ ↦ t / s) [[(0 : ℝ), s]] := by
      intro t ht; rw [uIcc_of_le hs₀.le] at ht
      dsimp [bumpTrap]
      rw [min_eq_left (div_le_div_of_nonneg_right (by linarith [ht.2]) hs₀.le),
        min_eq_right ((div_le_one hs₀).mpr ht.2), max_eq_right (div_nonneg ht.1 hs₀.le)]
    rw [intervalIntegral.integral_congr heq]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t ^ 2 / (2 * s))
      (fun t _ ↦ by
        have h : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * s)) (2 * t / (2 * s)) t := by
          simpa using (hasDerivAt_pow 2 t).div_const (2 * s)
        convert h using 1; field_simp [hs₀.ne'])
      ((by fun_prop : Continuous fun t : ℝ ↦ t / s).intervalIntegrable 0 s)
    rw [hftc]; field_simp [hs₀.ne']; ring
  have hint2 : ∫ t in s..(1 - s), bumpTrap s t = 1 - 2 * s := by
    have heq : EqOn (bumpTrap s) (fun _ : ℝ ↦ 1) [[s, 1 - s]] := by
      intro t ht; rw [uIcc_of_le (by linarith : s ≤ 1 - s)] at ht
      dsimp [bumpTrap]
      rw [min_eq_left (le_min ((one_le_div hs₀).mpr ht.1)
          ((one_le_div hs₀).mpr (by linarith [ht.2]))), max_eq_right zero_le_one]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  have hint3 : ∫ t in (1 - s)..1, bumpTrap s t = s / 2 := by
    have heq : EqOn (bumpTrap s) (fun t : ℝ ↦ (1 - t) / s) [[1 - s, 1]] := by
      intro t ht; rw [uIcc_of_le (by linarith : 1 - s ≤ 1)] at ht
      have h1 : (1 - t) / s ≤ 1 := (div_le_one hs₀).mpr (by linarith [ht.1])
      have hmin : (1 - t) / s ≤ t / s := div_le_div_of_nonneg_right (by linarith [ht.1]) hs₀.le
      dsimp [bumpTrap]
      rw [min_eq_right hmin, min_eq_right h1, max_eq_right (div_nonneg (by linarith [ht.2]) hs₀.le)]
    rw [intervalIntegral.integral_congr heq]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ -((1 - t) ^ 2 / (2 * s)))
      (fun t _ ↦ by
        have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
        convert ((hsub.pow 2).div_const (2 * s)).neg using 1
        simp; field_simp [hs₀.ne'])
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) / s).intervalIntegrable (1 - s) 1)
    rw [hftc]; field_simp [hs₀.ne']; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_bumpTrap s).intervalIntegrable 0 (1 - s))
      ((continuous_bumpTrap s).intervalIntegrable (1 - s) 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_bumpTrap s).intervalIntegrable 0 s)
      ((continuous_bumpTrap s).intervalIntegrable s (1 - s)),
    hint1, hint2, hint3]; ring

private noncomputable def bumpDeriv (r t : ℝ) : ℝ :=
  if 3 / 4 ≤ r then 1 + 2 * (r - 1) * bumpTri t
  else 1 - ((1 - r) / (1 - r / 2)) * bumpTrap (r / 2) t

private lemma bumpDeriv_eq_one_of_notMem {r t : ℝ} (hr : 0 < r) (ht : t ∉ Ioo (0 : ℝ) 1) :
    bumpDeriv r t = 1 := by
  dsimp [bumpDeriv]; split_ifs
  · rw [bumpTri_eq_zero_of_notMem ht, mul_zero, add_zero]
  · rw [bumpTrap_eq_zero_of_notMem (half_pos hr) ht, mul_zero, sub_zero]

private lemma bumpDeriv_strictPos {r : ℝ} (hr : 0 < r) (t : ℝ) : 0 < bumpDeriv r t := by
  dsimp [bumpDeriv]; split_ifs with hr34
  · have h0 := bumpTri_nonneg t; have h1 := bumpTri_le_one t
    rcases le_or_gt r 1 with hr1 | hr1 <;> nlinarith
  · have hr_lt : r < 3 / 4 := not_le.mp hr34
    have hs1 : 0 < 1 - r / 2 := by linarith
    have htrap1 := bumpTrap_le_one (r / 2) t
    have hcoef : 0 ≤ (1 - r) / (1 - r / 2) := div_nonneg (by linarith) hs1.le
    have h1 : 1 - (1 - r) / (1 - r / 2) * bumpTrap (r / 2) t ≥ 1 - (1 - r) / (1 - r / 2) := by
      nlinarith
    have heq : 1 - (1 - r) / (1 - r / 2) = r / (2 - r) := by
      field_simp [hs1.ne', (by linarith : 2 - r ≠ 0)]; ring
    have hpos : 0 < r / (2 - r) := div_pos hr (by linarith)
    linarith

private lemma intervalIntegral_bumpDeriv {r : ℝ} (hr : 0 < r) :
    ∫ t in (0 : ℝ)..1, bumpDeriv r t = r := by
  dsimp [bumpDeriv]; split_ifs with hr34
  · have hadd := intervalIntegral.integral_add
      ((by fun_prop : Continuous fun _ : ℝ ↦ (1 : ℝ)).intervalIntegrable (μ := volume) 0 1)
      ((continuous_bumpTri.const_mul (2 * (r - 1))).intervalIntegrable (μ := volume) 0 1)
    rw [hadd, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
      intervalIntegral.integral_const_mul, intervalIntegral_bumpTri]; ring
  · have hr_lt : r < 3 / 4 := not_le.mp hr34
    have hsub := intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun _ : ℝ ↦ (1 : ℝ)).intervalIntegrable (μ := volume) 0 1)
      (((continuous_bumpTrap (r / 2)).const_mul ((1 - r) / (1 - r / 2))).intervalIntegrable
        (μ := volume) 0 1)
    have htrap := intervalIntegral_bumpTrap (half_pos hr) (by linarith)
    rw [hsub, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
      intervalIntegral.integral_const_mul, htrap,
      div_mul_cancel₀ _ (by linarith : 1 - r / 2 ≠ 0)]; ring

private noncomputable def bumpLipConst (r : ℝ) : ℝ :=
  if 3 / 4 ≤ r then 4 * |r - 1| else 4 * (1 - r) / (r * (2 - r))

private lemma bumpLipConst_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ bumpLipConst r := by
  dsimp [bumpLipConst]; split_ifs with hr34
  · positivity
  · have hr_lt : r < 3 / 4 := not_le.mp hr34
    exact div_nonneg (by linarith) (mul_nonneg hr.le (by linarith))

private lemma abs_bumpDeriv_sub_le {r : ℝ} (hr : 0 < r) (u v : ℝ) :
    |bumpDeriv r u - bumpDeriv r v| ≤ bumpLipConst r * |u - v| := by
  dsimp [bumpDeriv, bumpLipConst]; split_ifs with hr34
  · rw [show (1 + 2 * (r - 1) * bumpTri u) - (1 + 2 * (r - 1) * bumpTri v) =
        2 * (r - 1) * (bumpTri u - bumpTri v) by ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |r - 1| * |bumpTri u - bumpTri v|
        ≤ 2 * |r - 1| * (2 * |u - v|) :=
          mul_le_mul_of_nonneg_left (abs_bumpTri_sub_le u v) (by positivity)
      _ = 4 * |r - 1| * |u - v| := by ring
  · have hr_lt : r < 3 / 4 := not_le.mp hr34
    have hs1 : 0 < 1 - r / 2 := by linarith
    have htrap := abs_bumpTrap_sub_le (half_pos hr) u v
    rw [show (1 - (1 - r) / (1 - r / 2) * bumpTrap (r / 2) u) -
          (1 - (1 - r) / (1 - r / 2) * bumpTrap (r / 2) v) =
          -((1 - r) / (1 - r / 2)) * (bumpTrap (r / 2) u - bumpTrap (r / 2) v) by ring,
      abs_mul, abs_neg, abs_of_nonneg (div_nonneg (by linarith) hs1.le)]
    calc (1 - r) / (1 - r / 2) * |bumpTrap (r / 2) u - bumpTrap (r / 2) v|
        ≤ (1 - r) / (1 - r / 2) * (1 / (r / 2) * |u - v|) :=
          mul_le_mul_of_nonneg_left htrap (div_nonneg (by linarith) hs1.le)
      _ = 4 * (1 - r) / (r * (2 - r)) * |u - v| := by
          field_simp [hs1.ne', hr.ne', (by linarith : 2 - r ≠ 0)]; ring

end SmoothBump

section SmoothDenjoyConstruction

private lemma eq_of_int_mul_add_int_eq_smooth {α : ℝ} (hα : Irrational α) {n₁ m₁ n₂ m₂ : ℤ}
    (heq : (n₁ : ℝ) * α + m₁ = (n₂ : ℝ) * α + m₂) : n₁ = n₂ ∧ m₁ = m₂ := by
  have hdiff : ((n₁ - n₂ : ℤ) : ℝ) * α = (m₂ - m₁ : ℤ) := by push_cast; linarith
  by_cases hn : n₁ = n₂
  · subst hn; simp only [sub_self, Int.cast_zero, zero_mul] at hdiff
    exact ⟨rfl, (Int.cast_injective (α := ℝ) (by linarith)).symm⟩
  · exfalso; have hne : ((n₁ - n₂ : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hn)
    rw [mul_comm] at hdiff
    exact hα.ne_rat (((m₂ - m₁ : ℤ) : ℚ) / ((n₁ - n₂ : ℤ) : ℚ))
      (by rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]; exact (eq_div_iff hne).mpr hdiff)

/-- Derivative $g_{\alpha,\ell} : \mathbb{R} \to \mathbb{R}$ of the smooth Denjoy lift: equal to
$1$ outside every open gap $(\varphi_-(n\alpha + m), \varphi_+(n\alpha + m))$ and equal to a
rescaled positive bump profile of integral $\ell_{n+1}$ inside each gap. -/
noncomputable def denjoySmoothDeriv (α : ℝ) (ℓ : ℤ → ℝ) (u : ℝ) : ℝ :=
  @dite _
    (∃ p : ℤ × ℤ, denjoySemiConjLift α ℓ u = (p.1 : ℝ) * α + (p.2 : ℝ) ∧
      denjoyGapLiftLeft α ℓ ((p.1 : ℝ) * α + (p.2 : ℝ)) < u ∧
      u < denjoyGapLift α ℓ ((p.1 : ℝ) * α + (p.2 : ℝ)))
    (Classical.propDecidable _)
    (fun h ↦
      let p := Classical.choose h
      let x : ℝ := (p.1 : ℝ) * α + (p.2 : ℝ)
      let L := denjoyGapLiftLeft α ℓ x
      let R := denjoyGapLift α ℓ x
      bumpDeriv (ℓ (p.1 + 1) / ℓ p.1) ((u - L) / (R - L)))
    (fun _ ↦ 1)

/-- Definitional unfolding of `Dynamics.denjoySmoothDeriv`. -/
theorem denjoySmoothDeriv_def (α : ℝ) (ℓ : ℤ → ℝ) (u : ℝ) :
    denjoySmoothDeriv α ℓ u =
      @dite _
        (∃ p : ℤ × ℤ, denjoySemiConjLift α ℓ u = (p.1 : ℝ) * α + (p.2 : ℝ) ∧
          denjoyGapLiftLeft α ℓ ((p.1 : ℝ) * α + (p.2 : ℝ)) < u ∧
          u < denjoyGapLift α ℓ ((p.1 : ℝ) * α + (p.2 : ℝ)))
        (Classical.propDecidable _)
        (fun h ↦
          let p := Classical.choose h
          let x : ℝ := (p.1 : ℝ) * α + (p.2 : ℝ)
          let r := ℓ (p.1 + 1) / ℓ p.1
          let t := (u - denjoyGapLiftLeft α ℓ x) /
            (denjoyGapLift α ℓ x - denjoyGapLiftLeft α ℓ x)
          if 3 / 4 ≤ r then
            1 + 2 * (r - 1) * max 0 (1 - |2 * t - 1|)
          else
            1 - ((1 - r) / (1 - r / 2)) *
              max 0 (min 1 (min (t / (r / 2)) ((1 - t) / (r / 2)))))
        (fun _ ↦ 1) := by rfl

private lemma denjoySmoothDeriv_eq_of_mem_gap {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1)
    {n m : ℤ} {u : ℝ}
    (hu₁ : denjoyGapLiftLeft α ℓ ((n : ℝ) * α + m) < u)
    (hu₂ : u < denjoyGapLift α ℓ ((n : ℝ) * α + m)) :
    denjoySmoothDeriv α ℓ u =
      bumpDeriv (ℓ (n + 1) / ℓ n)
        ((u - denjoyGapLiftLeft α ℓ ((n : ℝ) * α + m)) /
          (denjoyGapLift α ℓ ((n : ℝ) * α + m) - denjoyGapLiftLeft α ℓ ((n : ℝ) * α + m))) := by
  classical
  have hsc : denjoySemiConjLift α ℓ u = (n : ℝ) * α + m :=
    (denjoySemiConjLift_eq_iff hα hℓ_pos hℓ_sum hℓ_one u _).mpr ⟨hu₁.le, hu₂.le⟩
  have hex : ∃ p : ℤ × ℤ, denjoySemiConjLift α ℓ u = (p.1 : ℝ) * α + (p.2 : ℝ) ∧
      denjoyGapLiftLeft α ℓ ((p.1 : ℝ) * α + (p.2 : ℝ)) < u ∧
      u < denjoyGapLift α ℓ ((p.1 : ℝ) * α + (p.2 : ℝ)) :=
    ⟨(n, m), hsc, hu₁, hu₂⟩
  dsimp only [denjoySmoothDeriv]
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  have heq_x : ((Classical.choose hex).1 : ℝ) * α + ((Classical.choose hex).2 : ℝ) =
      (n : ℝ) * α + m := hspec.1.symm.trans hsc
  obtain ⟨hn, hm⟩ := eq_of_int_mul_add_int_eq_smooth hα heq_x
  rw [hn, hm]

private lemma mem_gap_iff_exists_int {α : ℝ} {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1)
    (n : ℤ) (u : ℝ) :
    (u : UnitAddCircle) ∈ denjoyGap α ℓ n ↔
      ∃ m : ℤ, denjoyGapLiftLeft α ℓ ((n : ℝ) * α + m) < u ∧
        u < denjoyGapLift α ℓ ((n : ℝ) * α + m) := by
  have hnn : ∀ k, 0 ≤ ℓ k := fun k ↦ (hℓ_pos k).le
  rw [denjoyGap_def, mem_circleIoo_iff]
  constructor
  · rintro ⟨v, ⟨hv1, hv2⟩, hvu⟩
    obtain ⟨m, hm⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub u v).mp hvu.symm
    refine ⟨m, ?_, ?_⟩
    · rw [denjoyGapLiftLeft_add_int α hnn hℓ_sum hℓ_one]; linarith
    · rw [denjoyGapLift_add_int α hnn hℓ_sum hℓ_one]; linarith
  · rintro ⟨m, hu1, hu2⟩
    rw [denjoyGapLiftLeft_add_int α hnn hℓ_sum hℓ_one] at hu1
    rw [denjoyGapLift_add_int α hnn hℓ_sum hℓ_one] at hu2
    exact ⟨u - m, ⟨by linarith, by linarith⟩, UnitAddCircle.coe_sub_int u m⟩

private lemma denjoySmoothDeriv_eq_one_of_forall {α : ℝ} {ℓ : ℤ → ℝ} {u : ℝ}
    (hu : ∀ n m : ℤ, ¬ (denjoyGapLiftLeft α ℓ ((n : ℝ) * α + m) < u ∧
      u < denjoyGapLift α ℓ ((n : ℝ) * α + m))) :
    denjoySmoothDeriv α ℓ u = 1 := by
  classical
  have hnot : ¬ ∃ p : ℤ × ℤ, denjoySemiConjLift α ℓ u = (p.1 : ℝ) * α + (p.2 : ℝ) ∧
      denjoyGapLiftLeft α ℓ ((p.1 : ℝ) * α + (p.2 : ℝ)) < u ∧
      u < denjoyGapLift α ℓ ((p.1 : ℝ) * α + (p.2 : ℝ)) := by
    rintro ⟨p, _, hp1, hp2⟩
    exact hu p.1 p.2 ⟨hp1, hp2⟩
  dsimp only [denjoySmoothDeriv]
  rw [dite_eq_right hnot]

/-- Period-$1$ translation invariance of `denjoySmoothDeriv α ℓ`. -/
theorem periodic_denjoySmoothDeriv {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) :
    Periodic (denjoySmoothDeriv α ℓ) 1 := by
  have hnn : ∀ k, 0 ≤ ℓ k := fun k ↦ (hℓ_pos k).le
  intro u
  by_cases hex : ∃ n m : ℤ,
      denjoyGapLiftLeft α ℓ ((n : ℝ) * α + m) < u ∧ u < denjoyGapLift α ℓ ((n : ℝ) * α + m)
  · rcases hex with ⟨n, m, hu1, hu2⟩
    have hu1' : denjoyGapLiftLeft α ℓ ((n : ℝ) * α + ((m + 1 : ℤ) : ℝ)) < u + 1 := by
      rw [show (n : ℝ) * α + ((m + 1 : ℤ) : ℝ) = ((n : ℝ) * α + m) + 1 by push_cast; ring,
        denjoyGapLiftLeft_add_one α hnn hℓ_sum hℓ_one]
      linarith
    have hu2' : u + 1 < denjoyGapLift α ℓ ((n : ℝ) * α + ((m + 1 : ℤ) : ℝ)) := by
      rw [show (n : ℝ) * α + ((m + 1 : ℤ) : ℝ) = ((n : ℝ) * α + m) + 1 by push_cast; ring,
        denjoyGapLift_add_one α hnn hℓ_sum hℓ_one]
      linarith
    rw [denjoySmoothDeriv_eq_of_mem_gap hα hℓ_pos hℓ_sum hℓ_one hu1' hu2',
      denjoySmoothDeriv_eq_of_mem_gap hα hℓ_pos hℓ_sum hℓ_one hu1 hu2]
    congr 1
    rw [show (n : ℝ) * α + ((m + 1 : ℤ) : ℝ) = ((n : ℝ) * α + m) + 1 by push_cast; ring,
      denjoyGapLiftLeft_add_one α hnn hℓ_sum hℓ_one,
      denjoyGapLift_add_one α hnn hℓ_sum hℓ_one]
    ring_nf
  · push Not at hex
    have hnot : ∀ n m : ℤ, ¬ (denjoyGapLiftLeft α ℓ ((n : ℝ) * α + m) < u + 1 ∧
        u + 1 < denjoyGapLift α ℓ ((n : ℝ) * α + m)) := by
      intro n m ⟨h1, h2⟩
      have h1' : denjoyGapLiftLeft α ℓ ((n : ℝ) * α + ((m - 1 : ℤ) : ℝ)) < u := by
        have hadd := denjoyGapLiftLeft_add_one α hnn hℓ_sum hℓ_one
          ((n : ℝ) * α + ((m - 1 : ℤ) : ℝ))
        rw [show (n : ℝ) * α + ((m - 1 : ℤ) : ℝ) + 1 = (n : ℝ) * α + m by push_cast; ring] at hadd
        linarith
      have h2' : u < denjoyGapLift α ℓ ((n : ℝ) * α + ((m - 1 : ℤ) : ℝ)) := by
        have hadd := denjoyGapLift_add_one α hnn hℓ_sum hℓ_one
          ((n : ℝ) * α + ((m - 1 : ℤ) : ℝ))
        rw [show (n : ℝ) * α + ((m - 1 : ℤ) : ℝ) + 1 = (n : ℝ) * α + m by push_cast; ring] at hadd
        linarith
      exact absurd h2' (not_lt.mpr (hex n (m - 1) h1'))
    rw [denjoySmoothDeriv_eq_one_of_forall hnot,
      denjoySmoothDeriv_eq_one_of_forall fun n m h ↦ absurd h.2 (not_lt.mpr (hex n m h.1))]

/-- Strict positivity of `denjoySmoothDeriv α ℓ u` everywhere on $\mathbb{R}$. -/
theorem denjoySmoothDeriv_pos {α : ℝ} {ℓ : ℤ → ℝ} (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (u : ℝ) :
    0 < denjoySmoothDeriv α ℓ u := by
  classical
  dsimp only [denjoySmoothDeriv]
  split_ifs with h
  · exact bumpDeriv_strictPos (div_pos (hℓ_pos _) (hℓ_pos _)) _
  · exact zero_lt_one

/-- Outside all wandering gaps `denjoyGap α ℓ n` (in particular on `denjoyMinimalSet α ℓ`),
`denjoySmoothDeriv α ℓ u = 1`. -/
theorem denjoySmoothDeriv_eq_one_of_notMem_gap {α : ℝ} {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1)
    {u : ℝ} (hu : ∀ n : ℤ, (u : UnitAddCircle) ∉ denjoyGap α ℓ n) :
    denjoySmoothDeriv α ℓ u = 1 :=
  denjoySmoothDeriv_eq_one_of_forall fun n m hmem ↦
    hu n ((mem_gap_iff_exists_int hℓ_pos hℓ_sum hℓ_one n u).mpr ⟨m, hmem⟩)

private lemma denjoyGapLift_notMem_gap {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1)
    (x : ℝ) (k : ℤ) :
    ((denjoyGapLift α ℓ x : ℝ) : UnitAddCircle) ∉ denjoyGap α ℓ k := by
  rw [mem_gap_iff_exists_int hℓ_pos hℓ_sum hℓ_one]
  rintro ⟨m, h1, h2⟩
  rcases lt_or_ge x ((k : ℝ) * α + m) with hlt | hge
  · have hlt' := denjoyGapLift_lt_denjoyGapLiftLeft_of_lt hα hℓ_pos hℓ_sum hlt
    linarith
  · have hle' := monotone_denjoyGapLift α (fun n ↦ (hℓ_pos n).le) hℓ_sum hge
    linarith

private lemma denjoyGapLiftLeft_notMem_gap {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1)
    (x : ℝ) (k : ℤ) :
    ((denjoyGapLiftLeft α ℓ x : ℝ) : UnitAddCircle) ∉ denjoyGap α ℓ k := by
  rw [mem_gap_iff_exists_int hℓ_pos hℓ_sum hℓ_one]
  rintro ⟨m, h1, h2⟩
  rcases lt_or_ge ((k : ℝ) * α + m) x with hlt | hge
  · have hlt' := denjoyGapLift_lt_denjoyGapLiftLeft_of_lt hα hℓ_pos hℓ_sum hlt
    linarith
  · have hle' := monotone_denjoyGapLiftLeft α (fun n ↦ (hℓ_pos n).le) hℓ_sum hge
    linarith

private lemma tendsto_div_add_one_of_rpow_bound {ℓ : ℤ → ℝ} (hℓ_pos : ∀ n : ℤ, 0 < ℓ n)
    (hℓ_sum : Summable ℓ) {θ K : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K)
    (hdiff : ∀ n : ℤ, |ℓ (n + 1) - ℓ n| ≤ K * ℓ n ^ (1 + θ)) :
    ∃ N₀ : ℕ, ∀ n : ℤ, N₀ ≤ n.natAbs → 3 / 4 ≤ ℓ (n + 1) / ℓ n := by
  rcases eq_or_lt_of_le hK with rfl | hK_pos
  · refine ⟨0, fun n _ ↦ ?_⟩
    have h0 : ℓ (n + 1) = ℓ n := by
      have := hdiff n
      rw [zero_mul] at this
      exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
    rw [h0, div_self (hℓ_pos n).ne']
    norm_num
  · let ε : ℝ := min 1 ((1 / (4 * K)) ^ (1 / θ))
    have hε : 0 < ε := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
    have hev : ∀ᶠ n : ℤ in cofinite, dist (ℓ n) 0 < ε :=
      (Metric.tendsto_nhds.mp hℓ_sum.tendsto_cofinite_zero) ε hε
    let S : Finset ℤ := (eventually_cofinite.mp hev).toFinset
    refine ⟨S.sup Int.natAbs + 1, fun n hn ↦ ?_⟩
    have hnS : n ∉ S := fun hmem ↦ by
      have hle := Finset.le_sup (f := Int.natAbs) hmem
      omega
    have hdist : dist (ℓ n) 0 < ε := by
      by_contra hnot
      exact hnS ((eventually_cofinite.mp hev).mem_toFinset.mpr hnot)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hℓ_pos n)] at hdist
    have hlt : ℓ n < (1 / (4 * K)) ^ (1 / θ) := lt_of_lt_of_le hdist (min_le_right _ _)
    have hpow : ℓ n ^ θ < 1 / (4 * K) := by
      calc ℓ n ^ θ < ((1 / (4 * K)) ^ (1 / θ)) ^ θ :=
            Real.rpow_lt_rpow (hℓ_pos n).le hlt hθ
        _ = (1 / (4 * K)) ^ ((1 / θ) * θ) := (Real.rpow_mul (by positivity) _ _).symm
        _ = 1 / (4 * K) := by rw [one_div_mul_cancel hθ.ne', Real.rpow_one]
    have hdiv : |ℓ (n + 1) / ℓ n - 1| ≤ 1 / 4 := by
      have hdiff_n := hdiff n
      rw [Real.rpow_add (hℓ_pos n), Real.rpow_one, mul_left_comm] at hdiff_n
      have h1 : |ℓ (n + 1) / ℓ n - 1| ≤ K * ℓ n ^ θ := by
        calc |ℓ (n + 1) / ℓ n - 1|
            = |(ℓ (n + 1) - ℓ n) / ℓ n| := by rw [sub_div, div_self (hℓ_pos n).ne']
          _ = |ℓ (n + 1) - ℓ n| / ℓ n := by rw [abs_div, abs_of_pos (hℓ_pos n)]
          _ ≤ K * ℓ n ^ θ := (div_le_iff₀ (hℓ_pos n)).mpr (by linarith)
      have h2 : K * ℓ n ^ θ < 1 / 4 := by
        calc K * ℓ n ^ θ < K * (1 / (4 * K)) := mul_lt_mul_of_pos_left hpow hK_pos
          _ = 1 / 4 := by field_simp [hK_pos.ne']
      exact h1.trans h2.le
    linarith [(abs_le.mp hdiv).1]

private lemma denjoySmoothDeriv_eq_bumpDeriv_on_Icc {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1)
    {n m : ℤ} {u : ℝ}
    (hu₁ : denjoyGapLiftLeft α ℓ ((n : ℝ) * α + m) ≤ u)
    (hu₂ : u ≤ denjoyGapLift α ℓ ((n : ℝ) * α + m)) :
    denjoySmoothDeriv α ℓ u =
      bumpDeriv (ℓ (n + 1) / ℓ n)
        ((u - denjoyGapLiftLeft α ℓ ((n : ℝ) * α + m)) /
          (denjoyGapLift α ℓ ((n : ℝ) * α + m) - denjoyGapLiftLeft α ℓ ((n : ℝ) * α + m))) := by
  set L := denjoyGapLiftLeft α ℓ ((n : ℝ) * α + m)
  set R := denjoyGapLift α ℓ ((n : ℝ) * α + m)
  have hRL : R - L = ℓ n :=
    denjoyGapLift_sub_denjoyGapLiftLeft_eq_self hα (fun k ↦ (hℓ_pos k).le) hℓ_sum n m
  have hr : 0 < ℓ (n + 1) / ℓ n := div_pos (hℓ_pos _) (hℓ_pos _)
  rcases eq_or_lt_of_le hu₁ with rfl | hu₁'
  · rw [denjoySmoothDeriv_eq_one_of_notMem_gap hℓ_pos hℓ_sum hℓ_one
        (denjoyGapLiftLeft_notMem_gap hα hℓ_pos hℓ_sum hℓ_one _),
      sub_self, zero_div, bumpDeriv_eq_one_of_notMem hr (by simp)]
  · rcases eq_or_lt_of_le hu₂ with rfl | hu₂'
    · rw [denjoySmoothDeriv_eq_one_of_notMem_gap hℓ_pos hℓ_sum hℓ_one
          (denjoyGapLift_notMem_gap hα hℓ_pos hℓ_sum hℓ_one _),
        div_self (by linarith [hℓ_pos n] : R - L ≠ 0),
        bumpDeriv_eq_one_of_notMem hr (by simp)]
    · exact denjoySmoothDeriv_eq_of_mem_gap hα hℓ_pos hℓ_sum hℓ_one hu₁' hu₂'

private lemma abs_denjoySmoothDeriv_sub_le_on_Icc {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1)
    {θ C₁ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hC₁ : 0 ≤ C₁)
    (hbump : ∀ n : ℤ, bumpLipConst (ℓ (n + 1) / ℓ n) ≤ C₁ * ℓ n ^ θ)
    {n m : ℤ} {x y : ℝ}
    (hx₁ : denjoyGapLiftLeft α ℓ ((n : ℝ) * α + m) ≤ x)
    (hx₂ : x ≤ denjoyGapLift α ℓ ((n : ℝ) * α + m))
    (hy₁ : denjoyGapLiftLeft α ℓ ((n : ℝ) * α + m) ≤ y)
    (hy₂ : y ≤ denjoyGapLift α ℓ ((n : ℝ) * α + m)) :
    |denjoySmoothDeriv α ℓ x - denjoySmoothDeriv α ℓ y| ≤ C₁ * |x - y| ^ θ := by
  set L := denjoyGapLiftLeft α ℓ ((n : ℝ) * α + m)
  set R := denjoyGapLift α ℓ ((n : ℝ) * α + m)
  have hRL : R - L = ℓ n :=
    denjoyGapLift_sub_denjoyGapLiftLeft_eq_self hα (fun k ↦ (hℓ_pos k).le) hℓ_sum n m
  have hℓn : 0 < ℓ n := hℓ_pos n
  rw [denjoySmoothDeriv_eq_bumpDeriv_on_Icc hα hℓ_pos hℓ_sum hℓ_one hx₁ hx₂,
    denjoySmoothDeriv_eq_bumpDeriv_on_Icc hα hℓ_pos hℓ_sum hℓ_one hy₁ hy₂, hRL]
  have hsub := abs_bumpDeriv_sub_le (div_pos (hℓ_pos (n + 1)) hℓn) ((x - L) / ℓ n) ((y - L) / ℓ n)
  have harg : |(x - L) / ℓ n - (y - L) / ℓ n| = |x - y| / ℓ n := by
    rw [← sub_div, show (x - L) - (y - L) = x - y by ring, abs_div, abs_of_pos hℓn]
  rw [harg] at hsub
  have hxy_le : |x - y| / ℓ n ≤ 1 := (div_le_one hℓn).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hrpow_le : |x - y| / ℓ n ≤ (|x - y| / ℓ n) ^ θ := by
    rcases eq_or_lt_of_le (div_nonneg (abs_nonneg (x - y)) hℓn.le) with h0 | hpos
    · rw [← h0, Real.zero_rpow hθ₀.ne']
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hxy_le hθ₁
  have hpow_mul : ℓ n ^ θ * (|x - y| / ℓ n) ^ θ = |x - y| ^ θ := by
    rw [← Real.mul_rpow hℓn.le (div_nonneg (abs_nonneg (x - y)) hℓn.le),
      mul_div_cancel₀ _ hℓn.ne']
  calc |bumpDeriv (ℓ (n + 1) / ℓ n) ((x - L) / ℓ n) -
        bumpDeriv (ℓ (n + 1) / ℓ n) ((y - L) / ℓ n)|
      ≤ bumpLipConst (ℓ (n + 1) / ℓ n) * (|x - y| / ℓ n) := hsub
    _ ≤ (C₁ * ℓ n ^ θ) * (|x - y| / ℓ n) :=
        mul_le_mul_of_nonneg_right (hbump n) (div_nonneg (abs_nonneg _) hℓn.le)
    _ ≤ (C₁ * ℓ n ^ θ) * (|x - y| / ℓ n) ^ θ :=
        mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg hC₁ (Real.rpow_nonneg hℓn.le _))
    _ = C₁ * (ℓ n ^ θ * (|x - y| / ℓ n) ^ θ) := by ring
    _ = C₁ * |x - y| ^ θ := by rw [hpow_mul]

private lemma abs_denjoySmoothDeriv_sub_one_le {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1)
    {θ C₁ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hC₁ : 0 ≤ C₁)
    (hbump : ∀ n : ℤ, bumpLipConst (ℓ (n + 1) / ℓ n) ≤ C₁ * ℓ n ^ θ)
    {n m : ℤ} {u v : ℝ}
    (hu₁ : denjoyGapLiftLeft α ℓ ((n : ℝ) * α + m) < u)
    (hu₂ : u < denjoyGapLift α ℓ ((n : ℝ) * α + m))
    (hv : ¬ (denjoyGapLiftLeft α ℓ ((n : ℝ) * α + m) < v ∧
      v < denjoyGapLift α ℓ ((n : ℝ) * α + m))) :
    |denjoySmoothDeriv α ℓ u - 1| ≤ C₁ * |u - v| ^ θ := by
  set L := denjoyGapLiftLeft α ℓ ((n : ℝ) * α + m)
  set R := denjoyGapLift α ℓ ((n : ℝ) * α + m)
  rw [not_and_or, not_lt, not_lt] at hv
  rcases hv with hvL | hRv
  · have hL1 : denjoySmoothDeriv α ℓ L = 1 :=
      denjoySmoothDeriv_eq_one_of_notMem_gap hℓ_pos hℓ_sum hℓ_one
        (denjoyGapLiftLeft_notMem_gap hα hℓ_pos hℓ_sum hℓ_one _)
    have hdiff : |u - L| ≤ |u - v| := by
      rw [abs_of_pos (sub_pos.mpr hu₁), abs_of_pos (by linarith)]
      linarith
    calc |denjoySmoothDeriv α ℓ u - 1|
        = |denjoySmoothDeriv α ℓ u - denjoySmoothDeriv α ℓ L| := by rw [hL1]
      _ ≤ C₁ * |u - L| ^ θ :=
          abs_denjoySmoothDeriv_sub_le_on_Icc hα hℓ_pos hℓ_sum hℓ_one hθ₀ hθ₁ hC₁ hbump
            hu₁.le hu₂.le le_rfl (hu₁.le.trans hu₂.le)
      _ ≤ C₁ * |u - v| ^ θ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdiff hθ₀.le) hC₁
  · have hR1 : denjoySmoothDeriv α ℓ R = 1 :=
      denjoySmoothDeriv_eq_one_of_notMem_gap hℓ_pos hℓ_sum hℓ_one
        (denjoyGapLift_notMem_gap hα hℓ_pos hℓ_sum hℓ_one _)
    have hdiff : |u - R| ≤ |u - v| := by
      rw [abs_sub_comm u R, abs_sub_comm u v, abs_of_pos (sub_pos.mpr hu₂),
        abs_of_pos (by linarith)]
      linarith
    calc |denjoySmoothDeriv α ℓ u - 1|
        = |denjoySmoothDeriv α ℓ u - denjoySmoothDeriv α ℓ R| := by rw [hR1]
      _ ≤ C₁ * |u - R| ^ θ :=
          abs_denjoySmoothDeriv_sub_le_on_Icc hα hℓ_pos hℓ_sum hℓ_one hθ₀ hθ₁ hC₁ hbump
            hu₁.le hu₂.le (hu₁.le.trans hu₂.le) le_rfl
      _ ≤ C₁ * |u - v| ^ θ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdiff hθ₀.le) hC₁

private lemma holderWith_real_of_le_smooth {C θ : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ) {g : ℝ → ℝ}
    (hg : ∀ x y : ℝ, |g x - g y| ≤ C * |x - y| ^ θ) :
    HolderWith C.toNNReal θ.toNNReal g := by
  intro x y
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, Real.coe_toNNReal θ hθ,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C hC,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hθ, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (hg x y)

/-- Global $\theta$-Hölder continuity of `denjoySmoothDeriv α ℓ` whenever
`|\ell_{n+1} - \ell_n| \le K \ell_n^{1+\theta}$ for all `n : ℤ`. -/
theorem holderWith_denjoySmoothDeriv {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1)
    {θ K : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hK₀ : 0 ≤ K)
    (hdiff : ∀ n : ℤ, |ℓ (n + 1) - ℓ n| ≤ K * ℓ n ^ (1 + θ)) :
    ∃ C : ℝ≥0, HolderWith C θ.toNNReal (denjoySmoothDeriv α ℓ) := by
  obtain ⟨N₀, hN₀⟩ := tendsto_div_add_one_of_rpow_bound hℓ_pos hℓ_sum hθ₀ hK₀ hdiff
  let S : Finset ℤ := Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)
  have h0S : (0 : ℤ) ∈ S :=
    Finset.mem_Icc.mpr ⟨Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _), Int.natCast_nonneg _⟩
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  let M₀ : ℝ := S.sup' hS_ne fun n ↦ bumpLipConst (ℓ (n + 1) / ℓ n) / ℓ n ^ θ
  have hM₀ : 0 ≤ M₀ := le_trans
    (div_nonneg (bumpLipConst_nonneg (div_pos (hℓ_pos 1) (hℓ_pos 0)))
      (Real.rpow_nonneg (hℓ_pos 0).le _))
    (Finset.le_sup' (fun n ↦ bumpLipConst (ℓ (n + 1) / ℓ n) / ℓ n ^ θ) h0S)
  let C₁ : ℝ := max (4 * K) M₀
  have hC₁ : 0 ≤ C₁ := le_max_of_le_left (by positivity)
  have hbump : ∀ n : ℤ, bumpLipConst (ℓ (n + 1) / ℓ n) ≤ C₁ * ℓ n ^ θ := fun n ↦ by
    by_cases hn : N₀ ≤ n.natAbs
    · have hr34 := hN₀ n hn
      have hbc : bumpLipConst (ℓ (n + 1) / ℓ n) = 4 * |ℓ (n + 1) / ℓ n - 1| := by
        simp only [bumpLipConst, hr34, ↓reduceIte]
      have h4 : 4 * |ℓ (n + 1) / ℓ n - 1| ≤ 4 * K * ℓ n ^ θ := by
        have hdn := hdiff n
        rw [Real.rpow_add (hℓ_pos n), Real.rpow_one, mul_left_comm] at hdn
        have h1 : |ℓ (n + 1) / ℓ n - 1| ≤ K * ℓ n ^ θ := by
          calc |ℓ (n + 1) / ℓ n - 1|
              = |(ℓ (n + 1) - ℓ n) / ℓ n| := by rw [sub_div, div_self (hℓ_pos n).ne']
            _ = |ℓ (n + 1) - ℓ n| / ℓ n := by rw [abs_div, abs_of_pos (hℓ_pos n)]
            _ ≤ K * ℓ n ^ θ := (div_le_iff₀ (hℓ_pos n)).mpr (by linarith)
        linarith
      exact hbc.le.trans (h4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (hℓ_pos n).le _)))
    · have hnS : n ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsup : bumpLipConst (ℓ (n + 1) / ℓ n) / ℓ n ^ θ ≤ M₀ :=
        Finset.le_sup' (fun k : ℤ ↦ bumpLipConst (ℓ (k + 1) / ℓ k) / ℓ k ^ θ) hnS
      have hpow_pos : 0 < ℓ n ^ θ := Real.rpow_pos_of_pos (hℓ_pos n) θ
      have h1 : bumpLipConst (ℓ (n + 1) / ℓ n) ≤ M₀ * ℓ n ^ θ := (div_le_iff₀ hpow_pos).mp hsup
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow_pos.le)
  refine ⟨(2 * C₁).toNNReal, holderWith_real_of_le_smooth (by positivity) hθ₀.le fun u v ↦ ?_⟩
  by_cases hu : ∃ n m : ℤ,
      denjoyGapLiftLeft α ℓ ((n : ℝ) * α + m) < u ∧ u < denjoyGapLift α ℓ ((n : ℝ) * α + m)
  · rcases hu with ⟨n, m, hu₁, hu₂⟩
    by_cases hv_same : denjoyGapLiftLeft α ℓ ((n : ℝ) * α + m) < v ∧
        v < denjoyGapLift α ℓ ((n : ℝ) * α + m)
    · have hsame := abs_denjoySmoothDeriv_sub_le_on_Icc hα hℓ_pos hℓ_sum hℓ_one hθ₀ hθ₁ hC₁ hbump
        hu₁.le hu₂.le hv_same.1.le hv_same.2.le
      exact hsame.trans (mul_le_mul_of_nonneg_right (by linarith)
        (Real.rpow_nonneg (abs_nonneg _) _))
    · have h1 := abs_denjoySmoothDeriv_sub_one_le hα hℓ_pos hℓ_sum hℓ_one hθ₀ hθ₁ hC₁ hbump
        hu₁ hu₂ hv_same
      by_cases hv : ∃ n' m' : ℤ, denjoyGapLiftLeft α ℓ ((n' : ℝ) * α + m') < v ∧
          v < denjoyGapLift α ℓ ((n' : ℝ) * α + m')
      · rcases hv with ⟨n', m', hv₁, hv₂⟩
        have hne : (n : ℝ) * α + m ≠ (n' : ℝ) * α + m' := fun heq ↦ by
          rw [← heq] at hv₁ hv₂; exact hv_same ⟨hv₁, hv₂⟩
        have hu_not : ¬ (denjoyGapLiftLeft α ℓ ((n' : ℝ) * α + m') < u ∧
            u < denjoyGapLift α ℓ ((n' : ℝ) * α + m')) := by
          rintro ⟨hu₁', hu₂'⟩
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · linarith [denjoyGapLift_lt_denjoyGapLiftLeft_of_lt hα hℓ_pos hℓ_sum hlt]
          · linarith [denjoyGapLift_lt_denjoyGapLiftLeft_of_lt hα hℓ_pos hℓ_sum hlt]
        have h2 := abs_denjoySmoothDeriv_sub_one_le hα hℓ_pos hℓ_sum hℓ_one hθ₀ hθ₁ hC₁ hbump
          hv₁ hv₂ hu_not
        rw [abs_sub_comm v u] at h2
        calc |denjoySmoothDeriv α ℓ u - denjoySmoothDeriv α ℓ v|
            = |(denjoySmoothDeriv α ℓ u - 1) - (denjoySmoothDeriv α ℓ v - 1)| := by ring_nf
          _ ≤ |denjoySmoothDeriv α ℓ u - 1| + |denjoySmoothDeriv α ℓ v - 1| := abs_sub _ _
          _ ≤ C₁ * |u - v| ^ θ + C₁ * |u - v| ^ θ := add_le_add h1 h2
          _ = 2 * C₁ * |u - v| ^ θ := by ring
      · push Not at hv
        rw [denjoySmoothDeriv_eq_one_of_forall
          fun n' m' ⟨h1, h2⟩ ↦ absurd h2 (not_lt.mpr (hv n' m' h1))]
        exact h1.trans (mul_le_mul_of_nonneg_right (by linarith)
          (Real.rpow_nonneg (abs_nonneg _) _))
  · push Not at hu
    rw [denjoySmoothDeriv_eq_one_of_forall fun n m ⟨h1, h2⟩ ↦ absurd h2 (not_lt.mpr (hu n m h1))]
    by_cases hv : ∃ n m : ℤ,
        denjoyGapLiftLeft α ℓ ((n : ℝ) * α + m) < v ∧ v < denjoyGapLift α ℓ ((n : ℝ) * α + m)
    · rcases hv with ⟨n, m, hv₁, hv₂⟩
      have h2 := abs_denjoySmoothDeriv_sub_one_le hα hℓ_pos hℓ_sum hℓ_one hθ₀ hθ₁ hC₁ hbump
        hv₁ hv₂ fun ⟨h1, h2⟩ ↦ absurd h2 (not_lt.mpr (hu n m h1))
      rw [abs_sub_comm (1 : ℝ)]
      rw [abs_sub_comm v u] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (by linarith)
        (Real.rpow_nonneg (abs_nonneg _) _))
    · push Not at hv
      rw [denjoySmoothDeriv_eq_one_of_forall fun n m ⟨h1, h2⟩ ↦ absurd h2 (not_lt.mpr (hv n m h1)),
        sub_self, abs_zero]
      positivity

/-- Continuity of `denjoySmoothDeriv α ℓ` under the $\theta$-Hölder gap-difference bound. -/
theorem continuous_denjoySmoothDeriv {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1)
    {θ K : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hK₀ : 0 ≤ K)
    (hdiff : ∀ n : ℤ, |ℓ (n + 1) - ℓ n| ≤ K * ℓ n ^ (1 + θ)) :
    Continuous (denjoySmoothDeriv α ℓ) :=
  let ⟨_, hC⟩ := holderWith_denjoySmoothDeriv hα hℓ_pos hℓ_sum hℓ_one hθ₀ hθ₁ hK₀ hdiff
  hC.continuous (Real.toNNReal_pos.mpr hθ₀)

/-- Exact integral of `denjoySmoothDeriv α ℓ` over each wandering gap
$[\varphi_-(n\alpha + m), \varphi_+(n\alpha + m)]$ equals $\ell_{n+1}$. -/
theorem intervalIntegral_denjoySmoothDeriv_gap {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) (n m : ℤ) :
    ∫ u in denjoyGapLiftLeft α ℓ ((n : ℝ) * α + m)..denjoyGapLift α ℓ ((n : ℝ) * α + m),
      denjoySmoothDeriv α ℓ u = ℓ (n + 1) := by
  set L := denjoyGapLiftLeft α ℓ ((n : ℝ) * α + m)
  set R := denjoyGapLift α ℓ ((n : ℝ) * α + m)
  have hRL : R - L = ℓ n :=
    denjoyGapLift_sub_denjoyGapLiftLeft_eq_self hα (fun k ↦ (hℓ_pos k).le) hℓ_sum n m
  have hLR : L ≤ R := by linarith [hℓ_pos n]
  have heq : EqOn (denjoySmoothDeriv α ℓ)
      (fun u ↦ bumpDeriv (ℓ (n + 1) / ℓ n) ((u - L) / ℓ n)) [[L, R]] := by
    intro u hu
    rw [uIcc_of_le hLR] at hu
    have h := denjoySmoothDeriv_eq_bumpDeriv_on_Icc hα hℓ_pos hℓ_sum hℓ_one hu.1 hu.2
    change denjoySmoothDeriv α ℓ u = bumpDeriv (ℓ (n + 1) / ℓ n) ((u - L) / (R - L)) at h
    rwa [hRL] at h
  rw [intervalIntegral.integral_congr heq,
    intervalIntegral.integral_comp_sub_right (fun t ↦ bumpDeriv (ℓ (n + 1) / ℓ n) (t / ℓ n)) L,
    sub_self, hRL,
    intervalIntegral.integral_comp_div (bumpDeriv (ℓ (n + 1) / ℓ n)) (hℓ_pos n).ne',
    zero_div, div_self (hℓ_pos n).ne', smul_eq_mul,
    intervalIntegral_bumpDeriv (div_pos (hℓ_pos (n + 1)) (hℓ_pos n))]
  exact mul_div_cancel₀ _ (hℓ_pos n).ne'

private lemma setIntegral_circleIoo_lift {g : ℝ → ℝ} (hper : Periodic g 1) (hg : Continuous g)
    {a b : ℝ} (hab₀ : a < b) (hab₁ : b - a < 1) :
    ∫ z in circleIoo a b, hper.lift z = ∫ t in a..b, g t := by
  have hind : ∫ z in circleIoo a b, hper.lift z =
      ∫ z : UnitAddCircle, (circleIoo a b).indicator hper.lift z :=
    (integral_indicator (isOpen_circleIoo a b).measurableSet).symm
  rw [hind, ← UnitAddCircle.intervalIntegral_preimage a ((circleIoo a b).indicator hper.lift)]
  have hcongr : EqOn (fun t : ℝ ↦ (circleIoo a b).indicator hper.lift (t : UnitAddCircle))
      ((Ioo a b).indicator g) (Ioo a (a + 1)) := by
    intro t ht
    dsimp only
    by_cases ht_mem : t ∈ Ioo a b
    · have hcoe : (t : UnitAddCircle) ∈ circleIoo a b := by
        rw [mem_circleIoo_iff]; exact ⟨t, ht_mem, rfl⟩
      rw [Set.indicator_of_mem hcoe, Set.indicator_of_mem ht_mem, hper.lift_coe]
    · have hnot : (t : UnitAddCircle) ∉ circleIoo a b := by
        rw [mem_circleIoo_iff]
        rintro ⟨v, hv, hvt⟩
        obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub t v).mp hvt.symm
        have hk0 : k = 0 := by
          have h1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith [ht.1, hv.2] : (-1 : ℝ) < k)
          have h2 : k < (1 : ℤ) := by exact_mod_cast (by linarith [ht.2, hv.1] : (k : ℝ) < 1)
          omega
        have htv : t = v := by linarith [show (k : ℝ) = 0 by exact_mod_cast hk0]
        exact ht_mem (htv ▸ hv)
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem ht_mem]
  have hint_full : IntegrableOn ((Ioo a b).indicator g) (Icc a (a + 1)) :=
    (hg.continuousOn.integrableOn_Icc).indicator measurableSet_Ioo
  have hi1 : IntervalIntegrable ((Ioo a b).indicator g) volume a b :=
    (hint_full.mono_set (uIcc_of_le hab₀.le ▸
      Icc_subset_Icc_right (by linarith : b ≤ a + 1))).intervalIntegrable
  have hi2 : IntervalIntegrable ((Ioo a b).indicator g) volume b (a + 1) :=
    (hint_full.mono_set (uIcc_of_le (by linarith : b ≤ a + 1) ▸
      Icc_subset_Icc_left hab₀.le)).intervalIntegrable
  rw [intervalIntegral.integral_congr_Ioo_of_le (by linarith : a ≤ a + 1) hcongr,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hpart1 : ∫ t in a..b, (Ioo a b).indicator g t = ∫ t in a..b, g t :=
    intervalIntegral.integral_congr_Ioo_of_le hab₀.le fun t ht ↦ Set.indicator_of_mem ht g
  have hpart2 : ∫ t in b..(a + 1), (Ioo a b).indicator g t = 0 := by
    have h0 := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) (by linarith : b ≤ a + 1)
      (f := (Ioo a b).indicator g) (g := fun _ ↦ 0)
      fun t ht ↦ Set.indicator_of_notMem (fun hmem ↦ by linarith [ht.1, hmem.2]) g
    simpa using h0
  rw [hpart1, hpart2, add_zero]

/-- Unit-period integral of `denjoySmoothDeriv α ℓ` equals $1$. -/
theorem intervalIntegral_denjoySmoothDeriv_unit {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1)
    (hcont : Continuous (denjoySmoothDeriv α ℓ)) :
    ∫ u in (0 : ℝ)..1, denjoySmoothDeriv α ℓ u = 1 := by
  have hper := periodic_denjoySmoothDeriv hα hℓ_pos hℓ_sum hℓ_one
  let g := denjoySmoothDeriv α ℓ
  let G : UnitAddCircle → ℝ := hper.lift
  have hG_coe : ∀ u : ℝ, G (u : UnitAddCircle) = g u := fun u ↦ hper.lift_coe u
  have hG_cont : Continuous G := by
    rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff]
    exact hcont.congr fun u ↦ (hG_coe u).symm
  have hG_int : Integrable G volume :=
    integrableOn_univ.mp (hG_cont.continuousOn.integrableOn_compact isCompact_univ)
  have hsys := isDenjoyCircleSystem_denjoyHomeo hα hℓ_pos hℓ_sum hℓ_one
  let U : Set UnitAddCircle := ⋃ n : ℤ, denjoyGap α ℓ n
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun n ↦ (hsys.isOpen_gap n).measurableSet
  have hgap_int (n : ℤ) : ∫ z in denjoyGap α ℓ n, G z = ℓ (n + 1) := by
    set L := denjoyGapLiftLeft α ℓ ((n : ℝ) * α)
    set R := denjoyGapLift α ℓ ((n : ℝ) * α)
    have hRL : R - L = ℓ n := by
      have h := denjoyGapLift_sub_denjoyGapLiftLeft_eq_self hα (fun k ↦ (hℓ_pos k).le) hℓ_sum n 0
      simpa only [Int.cast_zero, add_zero] using h
    have hℓ_lt : ℓ n < 1 := by
      have hsum2 : ℓ n + ℓ (n + 1) ≤ ∑' k : ℤ, ℓ k := by
        have hs := hℓ_sum.sum_le_tsum {n, n + 1} fun k _ ↦ (hℓ_pos k).le
        rwa [Finset.sum_pair (by omega : n ≠ n + 1)] at hs
      linarith [hℓ_pos (n + 1), hℓ_one]
    rw [denjoyGap_def, setIntegral_circleIoo_lift hper hcont (by linarith [hℓ_pos n]) (by linarith)]
    simpa only [Int.cast_zero, add_zero] using
      intervalIntegral_denjoySmoothDeriv_gap hα hℓ_pos hℓ_sum hℓ_one n 0
  have hzero : ∫ z in Uᶜ, G z = 0 := setIntegral_measure_zero G hsys.volume_minimalSet
  have hiUnion : ∫ z in U, G z = ∑' n : ℤ, ∫ z in denjoyGap α ℓ n, G z :=
    integral_iUnion (fun n ↦ (hsys.isOpen_gap n).measurableSet)
      hsys.2.2.2.2.2.2.2.2.2.1 hG_int.integrableOn
  have hsplit : ∫ z : UnitAddCircle, G z = ∑' n : ℤ, ℓ (n + 1) := by
    have hadd := integral_add_compl hU_meas hG_int
    rw [hzero, add_zero, hiUnion] at hadd
    exact hadd.symm.trans (tsum_congr hgap_int)
  calc ∫ u in (0 : ℝ)..1, g u
      = ∫ u in (0 : ℝ)..(0 + 1), G (u : UnitAddCircle) := by
          simp only [zero_add]; exact intervalIntegral.integral_congr fun u _ ↦ (hG_coe u).symm
    _ = ∫ z : UnitAddCircle, G z := UnitAddCircle.intervalIntegral_preimage 0 G
    _ = ∑' n : ℤ, ℓ (n + 1) := hsplit
    _ = ∑' n : ℤ, ℓ n := (Equiv.addRight (1 : ℤ)).tsum_eq ℓ
    _ = 1 := hℓ_one

/-- Smooth Denjoy lift $F_{\alpha,\ell}(u) = \varphi_+(\alpha) + \int_0^u g_{\alpha,\ell}(t)\,dt$
on $\mathbb{R}$. -/
noncomputable def denjoySmoothLift (α : ℝ) (ℓ : ℤ → ℝ) (u : ℝ) : ℝ :=
  denjoyGapLift α ℓ α + ∫ t in (0 : ℝ)..u, denjoySmoothDeriv α ℓ t

/-- Definitional unfolding of `Dynamics.denjoySmoothLift`. -/
theorem denjoySmoothLift_def (α : ℝ) (ℓ : ℤ → ℝ) (u : ℝ) :
    denjoySmoothLift α ℓ u =
      denjoyGapLift α ℓ α + ∫ t in (0 : ℝ)..u, denjoySmoothDeriv α ℓ t := by rfl

/-- Normalization at `0`: `denjoySmoothLift α ℓ 0 = denjoyGapLift α ℓ α`. -/
@[simp] theorem denjoySmoothLift_zero (α : ℝ) (ℓ : ℤ → ℝ) :
    denjoySmoothLift α ℓ 0 = denjoyGapLift α ℓ α := by
  rw [denjoySmoothLift_def, intervalIntegral.integral_same, add_zero]

/-- Everywhere differentiability of `denjoySmoothLift α ℓ` with derivative
`denjoySmoothDeriv α ℓ u`. -/
theorem hasDerivAt_denjoySmoothLift {α : ℝ} {ℓ : ℤ → ℝ}
    (hcont : Continuous (denjoySmoothDeriv α ℓ)) (u : ℝ) :
    HasDerivAt (denjoySmoothLift α ℓ) (denjoySmoothDeriv α ℓ u) u := by
  have hint := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  change HasDerivAt
    (fun x : ℝ ↦ denjoyGapLift α ℓ α + ∫ t in (0 : ℝ)..x, denjoySmoothDeriv α ℓ t)
    (denjoySmoothDeriv α ℓ u) u
  convert hint.const_add (denjoyGapLift α ℓ α)

/-- Derivative identity `deriv (denjoySmoothLift α ℓ) u = denjoySmoothDeriv α ℓ u`. -/
theorem deriv_denjoySmoothLift {α : ℝ} {ℓ : ℤ → ℝ}
    (hcont : Continuous (denjoySmoothDeriv α ℓ)) (u : ℝ) :
    deriv (denjoySmoothLift α ℓ) u = denjoySmoothDeriv α ℓ u :=
  (hasDerivAt_denjoySmoothLift hcont u).deriv

/-- Derivative equals `1` at every right gap endpoint `denjoyGapLift α ℓ x`. -/
theorem deriv_denjoySmoothLift_denjoyGapLift {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1)
    (hcont : Continuous (denjoySmoothDeriv α ℓ)) (x : ℝ) :
    deriv (denjoySmoothLift α ℓ) (denjoyGapLift α ℓ x) = 1 := by
  rw [deriv_denjoySmoothLift hcont]
  exact denjoySmoothDeriv_eq_one_of_notMem_gap hℓ_pos hℓ_sum hℓ_one
    (denjoyGapLift_notMem_gap hα hℓ_pos hℓ_sum hℓ_one x)

/-- Derivative equals `1` at every left gap endpoint `denjoyGapLiftLeft α ℓ x`. -/
theorem deriv_denjoySmoothLift_denjoyGapLiftLeft {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1)
    (hcont : Continuous (denjoySmoothDeriv α ℓ)) (x : ℝ) :
    deriv (denjoySmoothLift α ℓ) (denjoyGapLiftLeft α ℓ x) = 1 := by
  rw [deriv_denjoySmoothLift hcont]
  exact denjoySmoothDeriv_eq_one_of_notMem_gap hℓ_pos hℓ_sum hℓ_one
    (denjoyGapLiftLeft_notMem_gap hα hℓ_pos hℓ_sum hℓ_one x)

/-- Period-$1$ translation equivariance
`denjoySmoothLift α ℓ (u + 1) = denjoySmoothLift α ℓ u + 1`. -/
theorem denjoySmoothLift_add_one {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1)
    (hcont : Continuous (denjoySmoothDeriv α ℓ)) (u : ℝ) :
    denjoySmoothLift α ℓ (u + 1) = denjoySmoothLift α ℓ u + 1 := by
  let g := denjoySmoothDeriv α ℓ
  have hper := periodic_denjoySmoothDeriv hα hℓ_pos hℓ_sum hℓ_one
  have hunit := intervalIntegral_denjoySmoothDeriv_unit hα hℓ_pos hℓ_sum hℓ_one hcont
  have hshift : ∫ t in (1 : ℝ)..(u + 1), g t = ∫ t in (0 : ℝ)..u, g t := by
    calc ∫ t in (1 : ℝ)..(u + 1), g t
        = ∫ t in (0 : ℝ)..u, g (t + 1) := by
            rw [intervalIntegral.integral_comp_add_right g 1, zero_add]
      _ = ∫ t in (0 : ℝ)..u, g t := intervalIntegral.integral_congr fun t _ ↦ hper t
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 1)
    (hcont.intervalIntegrable (μ := volume) 1 (u + 1))
  rw [denjoySmoothLift_def, denjoySmoothLift_def, ← hsplit, hunit, hshift]
  ring

private lemma contDiff_denjoySmoothLift {α : ℝ} {ℓ : ℤ → ℝ}
    (hcont : Continuous (denjoySmoothDeriv α ℓ)) : ContDiff ℝ 1 (denjoySmoothLift α ℓ) :=
  contDiff_one_iff_deriv.mpr
    ⟨fun u ↦ (hasDerivAt_denjoySmoothLift hcont u).differentiableAt,
      hcont.congr fun u ↦ (deriv_denjoySmoothLift hcont u).symm⟩

private noncomputable def denjoySmoothCircleDeg1Lift {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1)
    {θ K : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hK₀ : 0 ≤ K)
    (hdiff : ∀ n : ℤ, |ℓ (n + 1) - ℓ n| ≤ K * ℓ n ^ (1 + θ)) : CircleDeg1Lift :=
  have hcont := continuous_denjoySmoothDeriv hα hℓ_pos hℓ_sum hℓ_one hθ₀ hθ₁ hK₀ hdiff
  { toFun := denjoySmoothLift α ℓ
    monotone' := monotone_of_deriv_nonneg
      (fun u ↦ (hasDerivAt_denjoySmoothLift hcont u).differentiableAt)
      (fun u ↦ by rw [deriv_denjoySmoothLift hcont]; exact (denjoySmoothDeriv_pos hℓ_pos u).le)
    map_add_one' := denjoySmoothLift_add_one hα hℓ_pos hℓ_sum hℓ_one hcont }

private lemma bijective_denjoySmoothLift {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1)
    {θ K : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hK₀ : 0 ≤ K)
    (hdiff : ∀ n : ℤ, |ℓ (n + 1) - ℓ n| ≤ K * ℓ n ^ (1 + θ)) :
    Bijective (denjoySmoothLift α ℓ) :=
  let hcont := continuous_denjoySmoothDeriv hα hℓ_pos hℓ_sum hℓ_one hθ₀ hθ₁ hK₀ hdiff
  let hdeg := (denjoySmoothCircleDeg1Lift hα hℓ_pos hℓ_sum hℓ_one hθ₀ hθ₁ hK₀
    hdiff).isCircleDeg1MapLift (contDiff_denjoySmoothLift hcont).continuous
  IsCircleC1Lift.bijective
    ⟨hdeg.toIsCircleMapLift, hdeg.circleLiftDegree_eq_one, contDiff_denjoySmoothLift hcont⟩
    fun u ↦ by rw [deriv_denjoySmoothLift hcont]; exact denjoySmoothDeriv_pos hℓ_pos u

/-- Smooth $C^{1+\theta}$ Denjoy circle diffeomorphism $f_{\alpha,\ell}^{\mathrm{sm}} : \mathbb{S}
\simeq_t \mathbb{S}$ induced by `denjoySmoothLift α ℓ` (falling back to `Homeomorph.refl` outside
valid Hölder-Denjoy weights). -/
noncomputable def denjoySmoothHomeo (α : ℝ) (ℓ : ℤ → ℝ) : UnitAddCircle ≃ₜ UnitAddCircle :=
  @dite _
    (Irrational α ∧ (∀ n : ℤ, 0 < ℓ n) ∧ Summable ℓ ∧ (∑' n : ℤ, ℓ n = 1) ∧
      ∃ θ K : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 ≤ K ∧ ∀ n : ℤ, |ℓ (n + 1) - ℓ n| ≤ K * ℓ n ^ (1 + θ))
    (Classical.propDecidable _)
    (fun h ↦
      let hθ := Classical.choose_spec h.2.2.2.2
      let hK := Classical.choose_spec hθ
      let L := denjoySmoothCircleDeg1Lift h.1 h.2.1 h.2.2.1 h.2.2.2.1
        hK.1 hK.2.1 hK.2.2.1 hK.2.2.2
      L.toHomeomorphOfBijective (bijective_denjoySmoothLift h.1 h.2.1 h.2.2.1 h.2.2.2.1
        hK.1 hK.2.1 hK.2.2.1 hK.2.2.2))
    (fun _ ↦ Homeomorph.refl UnitAddCircle)

/-- Definitional unfolding of `Dynamics.denjoySmoothHomeo`. -/
theorem denjoySmoothHomeo_def (α : ℝ) (ℓ : ℤ → ℝ) :
    denjoySmoothHomeo α ℓ =
      @dite _
        (Irrational α ∧ (∀ n : ℤ, 0 < ℓ n) ∧ Summable ℓ ∧ (∑' n : ℤ, ℓ n = 1) ∧
          ∃ θ K : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 ≤ K ∧ ∀ n : ℤ, |ℓ (n + 1) - ℓ n| ≤ K * ℓ n ^ (1 + θ))
        (Classical.propDecidable _)
        (fun h ↦
          let hθ := Classical.choose_spec h.2.2.2.2
          let hK := Classical.choose_spec hθ
          have hcont := continuous_denjoySmoothDeriv h.1 h.2.1 h.2.2.1 h.2.2.2.1
            hK.1 hK.2.1 hK.2.2.1 hK.2.2.2
          let L : CircleDeg1Lift :=
            { toFun := denjoySmoothLift α ℓ
              monotone' := monotone_of_deriv_nonneg
                (fun u ↦ (hasDerivAt_denjoySmoothLift hcont u).differentiableAt)
                (fun u ↦ by
                  rw [deriv_denjoySmoothLift hcont]
                  exact (denjoySmoothDeriv_pos h.2.1 u).le)
              map_add_one' := denjoySmoothLift_add_one h.1 h.2.1 h.2.2.1 h.2.2.2.1 hcont }
          L.toHomeomorphOfBijective
            (by
              have hdeg := L.isCircleDeg1MapLift
                (continuous_iff_continuousAt.mpr fun u ↦
                  (hasDerivAt_denjoySmoothLift hcont u).continuousAt)
              have hc1 : IsCircleC1Lift 1 (denjoySmoothLift α ℓ) L.toCircle :=
                ⟨hdeg.toIsCircleMapLift, hdeg.circleLiftDegree_eq_one,
                  contDiff_one_iff_deriv.mpr
                    ⟨fun u ↦ (hasDerivAt_denjoySmoothLift hcont u).differentiableAt,
                      hcont.congr fun u ↦ (deriv_denjoySmoothLift hcont u).symm⟩⟩
              exact hc1.bijective fun u ↦ by
                rw [deriv_denjoySmoothLift hcont]; exact denjoySmoothDeriv_pos h.2.1 u))
        (fun _ ↦ Homeomorph.refl UnitAddCircle) := by rfl

/-- Coercion of `denjoySmoothHomeo α ℓ` at any real lift representative `u : ℝ` equals
`(denjoySmoothLift α ℓ u : UnitAddCircle)`. -/
theorem denjoySmoothHomeo_coe {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1)
    {θ K : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hK₀ : 0 ≤ K)
    (hdiff : ∀ n : ℤ, |ℓ (n + 1) - ℓ n| ≤ K * ℓ n ^ (1 + θ)) (u : ℝ) :
    denjoySmoothHomeo α ℓ (u : UnitAddCircle) = (denjoySmoothLift α ℓ u : UnitAddCircle) := by
  have hex : Irrational α ∧ (∀ n : ℤ, 0 < ℓ n) ∧ Summable ℓ ∧ (∑' n : ℤ, ℓ n = 1) ∧
      ∃ θ K : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 ≤ K ∧ ∀ n : ℤ, |ℓ (n + 1) - ℓ n| ≤ K * ℓ n ^ (1 + θ) :=
    ⟨hα, hℓ_pos, hℓ_sum, hℓ_one, θ, K, hθ₀, hθ₁, hK₀, hdiff⟩
  rw [denjoySmoothHomeo_def]
  split_ifs
  rw [CircleDeg1Lift.coe_toHomeomorphOfBijective, CircleDeg1Lift.toCircle_coe]
  rfl

/-- Degree-$1$ $C^1$ circle lift witness `IsCircleC1Lift 1 (denjoySmoothLift α ℓ)
(denjoySmoothHomeo α ℓ)`. -/
theorem isCircleC1Lift_denjoySmoothLift {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1)
    {θ K : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hK₀ : 0 ≤ K)
    (hdiff : ∀ n : ℤ, |ℓ (n + 1) - ℓ n| ≤ K * ℓ n ^ (1 + θ)) :
    IsCircleC1Lift 1 (denjoySmoothLift α ℓ) (denjoySmoothHomeo α ℓ) := by
  have hcont := continuous_denjoySmoothDeriv hα hℓ_pos hℓ_sum hℓ_one hθ₀ hθ₁ hK₀ hdiff
  have hc1 := contDiff_denjoySmoothLift hcont
  refine ⟨⟨hc1.continuous, fun u ↦ ?_⟩, ?_, hc1⟩
  · exact (denjoySmoothHomeo_coe hα hℓ_pos hℓ_sum hℓ_one hθ₀ hθ₁ hK₀ hdiff u).symm
  · have hdeg := eq_circleLiftDegree_of_map_add_one (d := 1) fun u ↦ by
      simpa only [Int.cast_one] using denjoySmoothLift_add_one hα hℓ_pos hℓ_sum hℓ_one hcont u
    exact hdeg.symm

/-- Gap-endpoint preservation: `denjoySmoothLift α ℓ (denjoyGapLift α ℓ x) =
denjoyGapLift α ℓ (x + α)` for all `x : ℝ`. -/
theorem denjoySmoothLift_denjoyGapLift {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1)
    (hcont : Continuous (denjoySmoothDeriv α ℓ)) (x : ℝ) :
    denjoySmoothLift α ℓ (denjoyGapLift α ℓ x) = denjoyGapLift α ℓ (x + α) := by
  have hnn : ∀ k, 0 ≤ ℓ k := fun k ↦ (hℓ_pos k).le
  have hper := periodic_denjoySmoothDeriv hα hℓ_pos hℓ_sum hℓ_one
  let g := denjoySmoothDeriv α ℓ
  let G : UnitAddCircle → ℝ := hper.lift
  have hG_coe : ∀ u : ℝ, G (u : UnitAddCircle) = g u := fun u ↦ hper.lift_coe u
  have hG_cont : Continuous G := by
    rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff]
    exact hcont.congr fun u ↦ (hG_coe u).symm
  have hG_int : Integrable G volume :=
    integrableOn_univ.mp (hG_cont.continuousOn.integrableOn_compact isCompact_univ)
  have hsys := isDenjoyCircleSystem_denjoyHomeo hα hℓ_pos hℓ_sum hℓ_one
  let U : Set UnitAddCircle := ⋃ n : ℤ, denjoyGap α ℓ n
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun n ↦ (hsys.isOpen_gap n).measurableSet
  have hunit_step (y : ℝ) (hy₀ : 0 < y) (hy₁ : y < 1) :
      denjoySmoothLift α ℓ (denjoyGapLift α ℓ y) = denjoyGapLift α ℓ (y + α) := by
    set b := denjoyGapLift α ℓ y
    have hb0 : 0 < b := by
      simpa only [denjoyGapLift_zero] using strictMono_denjoyGapLift hα hℓ_pos hℓ_sum hy₀
    have hb1 : b < 1 := by
      have h1 : denjoyGapLift α ℓ (1 : ℝ) = 1 := by
        simpa only [zero_add, denjoyGapLift_zero] using
          denjoyGapLift_add_one α hnn hℓ_sum hℓ_one 0
      simpa only [h1] using strictMono_denjoyGapLift hα hℓ_pos hℓ_sum hy₁
    let A : Set UnitAddCircle := circleIoo 0 b
    have hA_meas : MeasurableSet A := (isOpen_circleIoo 0 b).measurableSet
    have hint_A : ∫ t in (0 : ℝ)..b, g t = ∫ z in A, G z :=
      (setIntegral_circleIoo_lift hper hcont hb0 (by linarith)).symm
    have hzero_AU : ∫ z in A \ U, G z = 0 :=
      setIntegral_measure_zero G (measure_mono_null (fun _ hz ↦ hz.2) hsys.volume_minimalSet)
    have hAU_eq : A ∩ U = ⋃ n : ℤ, (A ∩ denjoyGap α ℓ n) := by
      ext z; simp [A, U, mem_inter_iff, mem_iUnion]
    have hAU_iUnion : ∫ z in A ∩ U, G z = ∑' n : ℤ, ∫ z in A ∩ denjoyGap α ℓ n, G z := by
      rw [hAU_eq]
      refine integral_iUnion (fun n ↦ hA_meas.inter (hsys.isOpen_gap n).measurableSet)
        (fun i j hij ↦ ?_) hG_int.integrableOn
      exact (hsys.2.2.2.2.2.2.2.2.2.1 hij).mono inter_subset_right inter_subset_right
    have hterm (n : ℤ) : ∫ z in A ∩ denjoyGap α ℓ n, G z =
        @ite _ (∃ m : ℤ, (m : ℝ) + (n : ℝ) * α ∈ Ioc 0 y) (Classical.propDecidable _)
          (ℓ (n + 1)) 0 := by
      classical
      split_ifs with hex
      · rcases hex with ⟨m, hm0, hmy⟩
        have hL0 : 0 < denjoyGapLiftLeft α ℓ ((m : ℝ) + (n : ℝ) * α) := by
          simpa only [denjoyGapLift_zero] using
            denjoyGapLift_lt_denjoyGapLiftLeft_of_lt hα hℓ_pos hℓ_sum hm0
        have hRb : denjoyGapLift α ℓ ((m : ℝ) + (n : ℝ) * α) ≤ b :=
          monotone_denjoyGapLift α hnn hℓ_sum hmy
        have hsub_gap : denjoyGap α ℓ n ⊆ A := by
          intro z hz
          rw [denjoyGap_def, mem_circleIoo_iff] at hz
          rcases hz with ⟨u, hu, rfl⟩
          rw [show (n : ℝ) * α = ((n : ℝ) * α + m) + ((-m : ℤ) : ℝ) by push_cast; ring,
            denjoyGapLiftLeft_add_int α hnn hℓ_sum hℓ_one,
            denjoyGapLift_add_int α hnn hℓ_sum hℓ_one,
            add_comm ((n : ℝ) * α) (m : ℝ)] at hu
          refine ⟨u + m, ⟨?_, ?_⟩, UnitAddCircle.coe_add_int u m⟩
          · linarith [hu.1, show ((-m : ℤ) : ℝ) = -(m : ℝ) from Int.cast_neg m]
          · linarith [hu.2, show ((-m : ℤ) : ℝ) = -(m : ℝ) from Int.cast_neg m]
        rw [inter_eq_right.mpr hsub_gap]
        set L := denjoyGapLiftLeft α ℓ ((n : ℝ) * α)
        set R := denjoyGapLift α ℓ ((n : ℝ) * α)
        have hRL : R - L = ℓ n := by
          have h := denjoyGapLift_sub_denjoyGapLiftLeft_eq_self hα hnn hℓ_sum n 0
          simpa only [Int.cast_zero, add_zero] using h
        have hℓ_lt : ℓ n < 1 := by
          have hs := hℓ_sum.sum_le_tsum {n, n + 1} fun k _ ↦ hnn k
          rw [Finset.sum_pair (by omega : n ≠ n + 1)] at hs
          linarith [hℓ_pos (n + 1), hℓ_one]
        rw [denjoyGap_def, setIntegral_circleIoo_lift hper hcont (by linarith [hℓ_pos n])
          (by linarith)]
        simpa only [Int.cast_zero, add_zero] using
          intervalIntegral_denjoySmoothDeriv_gap hα hℓ_pos hℓ_sum hℓ_one n 0
      · have hempty : A ∩ denjoyGap α ℓ n = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          rintro z ⟨hzA, hzJ⟩
          rcases (mem_circleIoo_iff 0 b z).mp hzA with ⟨u, ⟨hu0, hub⟩, rfl⟩
          have hsub : denjoySemiConj α ℓ (u : UnitAddCircle) = ((n : ℝ) * α : UnitAddCircle) :=
            Set.mem_singleton_iff.mp
              (hsys.2.2.2.2.2.2.2.2.2.2.2.2.1 n ▸ Set.mem_image_of_mem _ hzJ)
          rw [denjoySemiConj_coe, UnitAddCircle.coe_eq_coe_iff_exists_int_sub] at hsub
          rcases hsub with ⟨k, hk⟩
          have hpos_sc : 0 < denjoySemiConjLift α ℓ u := by
            by_contra! hle
            have h1 := le_denjoyGapLift_denjoySemiConjLift hα hℓ_pos hℓ_sum hℓ_one u
            have h2 := monotone_denjoyGapLift α hnn hℓ_sum hle
            rw [denjoyGapLift_zero] at h2
            linarith
          have hle_sc : denjoySemiConjLift α ℓ u ≤ y := by
            have h := (denjoySemiConjLift α ℓ).monotone hub.le
            rwa [denjoySemiConjLift_denjoyGapLift hα hℓ_pos hℓ_sum hℓ_one y] at h
          exact hex ⟨k, ⟨by linarith [hpos_sc, hk], by linarith [hle_sc, hk]⟩⟩
        rw [hempty, setIntegral_empty]
    have hshift : (∑' n : ℤ, @ite _ (∃ m : ℤ, (m : ℝ) + (n : ℝ) * α ∈ Ioc 0 y)
          (Classical.propDecidable _) (ℓ (n + 1)) 0) =
        denjoyGapLift α ℓ (y + α) - denjoyGapLift α ℓ α := by
      let F : ℤ → ℝ := fun k ↦
        @ite _ (∃ m : ℤ, (m : ℝ) + (k : ℝ) * α ∈ Ioc α (y + α)) (Classical.propDecidable _) (ℓ k) 0
      have hleft : (∑' n : ℤ, @ite _ (∃ m : ℤ, (m : ℝ) + (n : ℝ) * α ∈ Ioc 0 y)
            (Classical.propDecidable _) (ℓ (n + 1)) 0) = ∑' k : ℤ, F k := by
        rw [← (Equiv.addRight (1 : ℤ)).tsum_eq F]
        refine tsum_congr fun n ↦ ?_
        change @ite _ (∃ m : ℤ, (m : ℝ) + (n : ℝ) * α ∈ Ioc 0 y) (Classical.propDecidable _)
            (ℓ (n + 1)) 0 =
          @ite _ (∃ m : ℤ, (m : ℝ) + ((n + 1 : ℤ) : ℝ) * α ∈ Ioc α (y + α))
            (Classical.propDecidable _) (ℓ (n + 1)) 0
        congr 1
        refine propext ⟨fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩⟩
        · constructor <;> push_cast <;> linarith [hm.1, hm.2]
        · constructor <;> push_cast at hm <;> linarith [hm.1, hm.2]
      dsimp only [F] at hleft
      rw [hleft, ← abs_denjoyGapLift_sub_eq_tsum α hnn hℓ_sum (by linarith) (by linarith)]
    have hsplit_A := integral_inter_add_sdiff hU_meas (hG_int.integrableOn (s := A))
    rw [hzero_AU, add_zero, hAU_iUnion, tsum_congr hterm, hshift] at hsplit_A
    rw [denjoySmoothLift_def, hint_A, ← hsplit_A]
    ring
  have hF_add_nat (u : ℝ) (n : ℕ) :
      denjoySmoothLift α ℓ (u + n) = denjoySmoothLift α ℓ u + n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [show u + ((k + 1 : ℕ) : ℝ) = (u + (k : ℝ)) + 1 by push_cast; ring,
        denjoySmoothLift_add_one hα hℓ_pos hℓ_sum hℓ_one hcont, ih]
      push_cast; ring
  have hF_add_int (u : ℝ) (k : ℤ) :
      denjoySmoothLift α ℓ (u + k) = denjoySmoothLift α ℓ u + k := by
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · exact_mod_cast hF_add_nat u n
    · have h := hF_add_nat (u + (-(n : ℤ) : ℝ)) n
      rw [show u + (-(n : ℤ) : ℝ) + (n : ℝ) = u by push_cast; ring] at h
      push_cast at h ⊢
      linarith
  have hx_split : x = Int.fract x + (⌊x⌋ : ℝ) := by rw [Int.fract]; ring
  rw [hx_split, denjoyGapLift_add_int α hnn hℓ_sum hℓ_one,
    show Int.fract x + (⌊x⌋ : ℝ) + α = (Int.fract x + α) + (⌊x⌋ : ℝ) by ring,
    denjoyGapLift_add_int α hnn hℓ_sum hℓ_one, hF_add_int]
  congr 1
  rcases eq_or_lt_of_le (Int.fract_nonneg x) with h0 | hpos
  · rw [← h0, denjoyGapLift_zero, zero_add, denjoySmoothLift_def, intervalIntegral.integral_same,
      add_zero]
  · exact hunit_step (Int.fract x) hpos (Int.fract_lt_one x)

/-- Left gap-endpoint preservation: `denjoySmoothLift α ℓ (denjoyGapLiftLeft α ℓ x) =
denjoyGapLiftLeft α ℓ (x + α)` for all `x : ℝ`. -/
theorem denjoySmoothLift_denjoyGapLiftLeft {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1)
    (hcont : Continuous (denjoySmoothDeriv α ℓ)) (x : ℝ) :
    denjoySmoothLift α ℓ (denjoyGapLiftLeft α ℓ x) = denjoyGapLiftLeft α ℓ (x + α) := by
  have hnn : ∀ k, 0 ≤ ℓ k := fun k ↦ (hℓ_pos k).le
  have hF_cont : Continuous (denjoySmoothLift α ℓ) :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_denjoySmoothLift hcont u).continuousAt
  have hl := (hF_cont.continuousAt (x := denjoyGapLiftLeft α ℓ x)).tendsto.comp
    (tendsto_denjoyGapLift_nhdsLT α hnn hℓ_sum x)
  have hr : Tendsto (fun y : ℝ ↦ denjoyGapLift α ℓ (y + α)) (𝓝[<] x)
      (𝓝 (denjoyGapLiftLeft α ℓ (x + α))) := by
    have hadd : Tendsto (fun y : ℝ ↦ y + α) (𝓝[<] x) (𝓝[<] (x + α)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun y hy ↦ by
            change y + α < x + α; linarith [show y < x from hy]⟩
    exact (tendsto_denjoyGapLift_nhdsLT α hnn hℓ_sum (x + α)).comp hadd
  exact tendsto_nhds_unique hl
    (hr.congr fun y ↦ (denjoySmoothLift_denjoyGapLift hα hℓ_pos hℓ_sum hℓ_one hcont y).symm)

/-- Lifted semiconjugacy for `denjoySmoothLift α ℓ`:
`denjoySemiConjLift α ℓ (denjoySmoothLift α ℓ u) = denjoySemiConjLift α ℓ u + α`. -/
theorem denjoySemiConjLift_denjoySmoothLift {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1)
    (hcont : Continuous (denjoySmoothDeriv α ℓ)) (u : ℝ) :
    denjoySemiConjLift α ℓ (denjoySmoothLift α ℓ u) = denjoySemiConjLift α ℓ u + α := by
  have hmono : Monotone (denjoySmoothLift α ℓ) := monotone_of_deriv_nonneg
    (fun t ↦ (hasDerivAt_denjoySmoothLift hcont t).differentiableAt)
    (fun t ↦ by rw [deriv_denjoySmoothLift hcont]; exact (denjoySmoothDeriv_pos hℓ_pos t).le)
  have hL := denjoyGapLiftLeft_denjoySemiConjLift_le hα hℓ_pos hℓ_sum hℓ_one u
  have hR := le_denjoyGapLift_denjoySemiConjLift hα hℓ_pos hℓ_sum hℓ_one u
  refine (denjoySemiConjLift_eq_iff hα hℓ_pos hℓ_sum hℓ_one _ _).mpr ⟨?_, ?_⟩
  · rw [← denjoySmoothLift_denjoyGapLiftLeft hα hℓ_pos hℓ_sum hℓ_one hcont]
    exact hmono hL
  · rw [← denjoySmoothLift_denjoyGapLift hα hℓ_pos hℓ_sum hℓ_one hcont]
    exact hmono hR

/-- `denjoySmoothHomeo α ℓ` is a $C^{1+\theta}$ orientation-preserving circle diffeomorphism
whenever `|\ell_{n+1} - \ell_n| \le K \ell_n^{1+\theta}`. -/
theorem isC1HolderCircleDiffeo_denjoySmoothHomeo {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1)
    {θ K : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hK₀ : 0 ≤ K)
    (hdiff : ∀ n : ℤ, |ℓ (n + 1) - ℓ n| ≤ K * ℓ n ^ (1 + θ)) :
    IsC1HolderCircleDiffeo θ (denjoySmoothHomeo α ℓ) := by
  obtain ⟨C, hC⟩ := holderWith_denjoySmoothDeriv hα hℓ_pos hℓ_sum hℓ_one hθ₀ hθ₁ hK₀ hdiff
  have hcont := hC.continuous (Real.toNNReal_pos.mpr hθ₀)
  have hc1 := isCircleC1Lift_denjoySmoothLift hα hℓ_pos hℓ_sum hℓ_one hθ₀ hθ₁ hK₀ hdiff
  let L := denjoySmoothCircleDeg1Lift hα hℓ_pos hℓ_sum hℓ_one hθ₀ hθ₁ hK₀ hdiff
  have hbij : Bijective L := bijective_denjoySmoothLift hα hℓ_pos hℓ_sum hℓ_one hθ₀ hθ₁ hK₀ hdiff
  have hcircle : L.toCircle = ⇑(denjoySmoothHomeo α ℓ) := by
    ext z
    induction z using QuotientAddGroup.induction_on with | H u =>
    rw [CircleDeg1Lift.toCircle_coe]
    exact (denjoySmoothHomeo_coe hα hℓ_pos hℓ_sum hℓ_one hθ₀ hθ₁ hK₀ hdiff u).symm
  have horient : IsOrientationPreservingCircleHomeo (denjoySmoothHomeo α ℓ) :=
    hcircle ▸ L.isOrientationPreservingCircleHomeo_toCircle hbij
  refine (isC1HolderCircleDiffeo_iff _ _).mpr ⟨hθ₀, hθ₁, horient, denjoySmoothLift α ℓ, hc1,
    fun u ↦ by rw [deriv_denjoySmoothLift hcont]; exact denjoySmoothDeriv_pos hℓ_pos u,
    C, fun x y ↦ ?_⟩
  simpa only [deriv_denjoySmoothLift hcont] using hC x y

/-- `(denjoySmoothHomeo α ℓ, denjoySemiConj α ℓ, denjoyGap α ℓ)` is an `IsDenjoyCircleSystem`. -/
theorem isDenjoyCircleSystem_denjoySmoothHomeo {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1)
    {θ K : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hK₀ : 0 ≤ K)
    (hdiff : ∀ n : ℤ, |ℓ (n + 1) - ℓ n| ≤ K * ℓ n ^ (1 + θ)) :
    IsDenjoyCircleSystem α ℓ (denjoySmoothHomeo α ℓ) (denjoySemiConj α ℓ) (denjoyGap α ℓ) := by
  have hsys0 := isDenjoyCircleSystem_denjoyHomeo hα hℓ_pos hℓ_sum hℓ_one
  have hdiffeo := isC1HolderCircleDiffeo_denjoySmoothHomeo hα hℓ_pos hℓ_sum hℓ_one hθ₀ hθ₁ hK₀ hdiff
  have hcont := continuous_denjoySmoothDeriv hα hℓ_pos hℓ_sum hℓ_one hθ₀ hθ₁ hK₀ hdiff
  have hc1 := isCircleC1Lift_denjoySmoothLift hα hℓ_pos hℓ_sum hℓ_one hθ₀ hθ₁ hK₀ hdiff
  have hpos_d : ∀ u : ℝ, 0 < deriv (denjoySmoothLift α ℓ) u := fun u ↦ by
    rw [deriv_denjoySmoothLift hcont]; exact denjoySmoothDeriv_pos hℓ_pos u
  have hmono := hc1.strictMono hpos_d
  have hsemi : Semiconj (denjoySemiConj α ℓ) (denjoySmoothHomeo α ℓ) (circleRotation α) := by
    intro z
    induction z using QuotientAddGroup.induction_on with | H u =>
    rw [denjoySmoothHomeo_coe hα hℓ_pos hℓ_sum hℓ_one hθ₀ hθ₁ hK₀ hdiff u,
      denjoySemiConj_coe, denjoySemiConj_coe,
      denjoySemiConjLift_denjoySmoothLift hα hℓ_pos hℓ_sum hℓ_one hcont u,
      circleRotation_coe, add_comm α]
  have himg : ∀ n : ℤ, denjoySmoothHomeo α ℓ '' denjoyGap α ℓ n = denjoyGap α ℓ (n + 1) := by
    intro n
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [denjoyGap_def, mem_circleIoo_iff] at hz
      rcases hz with ⟨u, ⟨hu1, hu2⟩, rfl⟩
      rw [denjoySmoothHomeo_coe hα hℓ_pos hℓ_sum hℓ_one hθ₀ hθ₁ hK₀ hdiff u,
        denjoyGap_def, mem_circleIoo_iff]
      refine ⟨denjoySmoothLift α ℓ u, ⟨?_, ?_⟩, rfl⟩
      · have h1 := hmono hu1
        rwa [denjoySmoothLift_denjoyGapLiftLeft hα hℓ_pos hℓ_sum hℓ_one hcont,
          show (n : ℝ) * α + α = ((n + 1 : ℤ) : ℝ) * α by push_cast; ring] at h1
      · have h2 := hmono hu2
        rwa [denjoySmoothLift_denjoyGapLift hα hℓ_pos hℓ_sum hℓ_one hcont,
          show (n : ℝ) * α + α = ((n + 1 : ℤ) : ℝ) * α by push_cast; ring] at h2
    · intro hw
      rw [denjoyGap_def, mem_circleIoo_iff] at hw
      rcases hw with ⟨v, ⟨hv1, hv2⟩, rfl⟩
      let u := liftSymm (denjoySmoothLift α ℓ) v
      have hsurj := hc1.surjective hpos_d
      have hFu : denjoySmoothLift α ℓ u = v := apply_liftSymm hsurj v
      have hsymm_mono := strictMono_liftSymm hmono hsurj
      have hu1 : denjoyGapLiftLeft α ℓ ((n : ℝ) * α) < u := by
        have hL : denjoySmoothLift α ℓ (denjoyGapLiftLeft α ℓ ((n : ℝ) * α)) < v := by
          rw [denjoySmoothLift_denjoyGapLiftLeft hα hℓ_pos hℓ_sum hℓ_one hcont,
            show (n : ℝ) * α + α = ((n + 1 : ℤ) : ℝ) * α by push_cast; ring]
          exact hv1
        simpa only [liftSymm_apply_self hmono] using hsymm_mono hL
      have hu2 : u < denjoyGapLift α ℓ ((n : ℝ) * α) := by
        have hR : v < denjoySmoothLift α ℓ (denjoyGapLift α ℓ ((n : ℝ) * α)) := by
          rw [denjoySmoothLift_denjoyGapLift hα hℓ_pos hℓ_sum hℓ_one hcont,
            show (n : ℝ) * α + α = ((n + 1 : ℤ) : ℝ) * α by push_cast; ring]
          exact hv2
        simpa only [liftSymm_apply_self hmono] using hsymm_mono hR
      refine ⟨(u : UnitAddCircle), ?_, ?_⟩
      · rw [denjoyGap_def, mem_circleIoo_iff]; exact ⟨u, ⟨hu1, hu2⟩, rfl⟩
      · rw [denjoySmoothHomeo_coe hα hℓ_pos hℓ_sum hℓ_one hθ₀ hθ₁ hK₀ hdiff u, hFu]
  exact ⟨hα, hℓ_pos, hℓ_sum, hℓ_one, hdiffeo.isOrientationPreservingCircleHomeo,
    hsys0.2.2.2.2.2.1, hsys0.2.2.2.2.2.2.1, hsys0.2.2.2.2.2.2.2.1, hsemi,
    hsys0.2.2.2.2.2.2.2.2.2.1, himg, hsys0.2.2.2.2.2.2.2.2.2.2.2⟩

/-- From `IsDenjoySeq δ ℓ` with `0 < ℓ n`, deduce `|ℓ (n + 1) - ℓ n| ≤ K * ℓ n ^ (1 + θ)`
for every `0 < θ < δ`. -/
theorem exists_abs_sub_le_mul_rpow_of_isDenjoySeq {δ : ℝ} {ℓ : ℤ → ℝ} (hℓ : IsDenjoySeq δ ℓ)
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) {θ : ℝ} (hθ₀ : 0 < θ) (hθδ : θ < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℤ, |ℓ (n + 1) - ℓ n| ≤ K * ℓ n ^ (1 + θ) := by
  have hlim_lt : ((1 + θ : ℝ) : EReal) <
      Filter.liminf (denjoySmoothnessRatio ℓ) (Filter.atTop ⊔ Filter.atBot) := by
    rw [hℓ.liminf_eq, EReal.coe_lt_coe_iff]; linarith
  have hev := Filter.eventually_lt_of_lt_liminf hlim_lt
  rw [Filter.eventually_sup, Filter.eventually_atTop, Filter.eventually_atBot] at hev
  rcases hev with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  let N₀ : ℕ := max a.natAbs b.natAbs + 1
  have htail (n : ℤ) (hn : N₀ ≤ n.natAbs) : |ℓ (n + 1) - ℓ n| ≤ ℓ n ^ (1 + θ) := by
    have hr : ((1 + θ : ℝ) : EReal) < denjoySmoothnessRatio ℓ n := by
      rcases le_or_gt 0 n with hn0 | hn0
      · exact ha n (Int.le_natAbs.trans (by omega))
      · exact hb n (by omega)
    have h1 : ℓ n < 1 := by
      by_contra! hge
      rw [denjoySmoothnessRatio_of_one_le hge] at hr
      exact (EReal.coe_lt_coe_iff.mp hr).not_ge (by linarith)
    by_cases heq : ℓ n = ℓ (n + 1)
    · rw [heq, sub_self, abs_zero]; exact Real.rpow_nonneg (hℓ_pos (n + 1)).le _
    · rw [denjoySmoothnessRatio_of_ne (hℓ_pos n) h1 heq, EReal.coe_lt_coe_iff] at hr
      have hlog_neg : Real.log (ℓ n) < 0 := Real.log_neg (hℓ_pos n) h1
      have hmul : Real.log |ℓ n - ℓ (n + 1)| < (1 + θ) * Real.log (ℓ n) := by
        have := mul_lt_mul_of_neg_right hr hlog_neg
        rwa [div_mul_cancel₀ _ hlog_neg.ne] at this
      rw [← Real.log_rpow (hℓ_pos n)] at hmul
      have habs := ((Real.log_lt_log_iff (abs_pos.mpr (sub_ne_zero.mpr heq))
        (Real.rpow_pos_of_pos (hℓ_pos n) _)).mp hmul).le
      rwa [abs_sub_comm] at habs
  let S : Finset ℤ := Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)
  have h0S : (0 : ℤ) ∈ S :=
    Finset.mem_Icc.mpr ⟨Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _), Int.natCast_nonneg _⟩
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  let M : ℝ := S.sup' hS_ne fun n ↦ |ℓ (n + 1) - ℓ n| / ℓ n ^ (1 + θ)
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n ↦ ?_⟩
  by_cases hn : N₀ ≤ n.natAbs
  · calc |ℓ (n + 1) - ℓ n| ≤ 1 * ℓ n ^ (1 + θ) := by simpa only [one_mul] using htail n hn
      _ ≤ max 1 M * ℓ n ^ (1 + θ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (hℓ_pos n).le _)
  · have hnS : n ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hle : |ℓ (n + 1) - ℓ n| / ℓ n ^ (1 + θ) ≤ max 1 M :=
      (Finset.le_sup' (fun k ↦ |ℓ (k + 1) - ℓ k| / ℓ k ^ (1 + θ)) hnS).trans (le_max_right _ _)
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (hℓ_pos n) _)).mp hle

/-- Exact Hölder gap-difference bound at exponent `δ` for `classicalDenjoySeq δ`. -/
theorem exists_abs_sub_le_mul_rpow_classicalDenjoySeq {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ n : ℤ, |classicalDenjoySeq δ (n + 1) - classicalDenjoySeq δ n| ≤
        K * (classicalDenjoySeq δ n) ^ (1 + δ) := by
  let c := classicalDenjoyNormConst δ
  have hc_pos : 0 < c := classicalDenjoyNormConst_pos hδ₀ hδ₁
  let q : ℝ := 1 / δ
  let p : ℝ := 1 / δ + 1
  have hp_nn : 0 ≤ p := by dsimp [p]; positivity
  have hmvt (m : ℕ) (hm : 1 ≤ m) :
      (m : ℝ) ^ (-q) - ((m : ℝ) + 1) ^ (-q) ≤ q * (m : ℝ) ^ (-p) := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    let h : ℝ → ℝ := fun t ↦ t ^ (-q)
    have hderiv : ∀ t ∈ Icc (m : ℝ) ((m : ℝ) + 1), HasDerivAt h (-q * t ^ (-p)) t := fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le hm_pos ht.1
      simpa [h, show -q - 1 = -p by dsimp [p, q]; ring] using
        (hasDerivAt_id t).rpow_const (p := -q) (Or.inl ht_pos.ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope h _ (lt_add_one (m : ℝ))
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
    rw [show (m : ℝ) + 1 - (m : ℝ) = 1 by ring, div_one] at hslope
    have hmul := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hm_pos hξ.1.le (neg_nonpos.mpr hp_nn))
      (one_div_pos.mpr hδ₀).le
    dsimp [h, q] at hslope hmul ⊢; linarith
  let K : ℝ := (2 : ℝ) ^ p / (δ * c ^ δ)
  refine ⟨K, by positivity, fun n ↦ ?_⟩
  let m : ℕ := min n.natAbs (n + 1).natAbs + 1
  have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hstep : |classicalDenjoySeq δ (n + 1) - classicalDenjoySeq δ n| =
      c * ((m : ℝ) ^ (-q) - ((m : ℝ) + 1) ^ (-q)) := by
    rw [classicalDenjoySeq_apply, classicalDenjoySeq_apply, ← mul_sub, abs_mul, abs_of_pos hc_pos]
    congr 1
    rcases le_or_gt 0 n with hn0 | hn0
    · rw [show (n.natAbs : ℝ) + 1 = (m : ℝ) from by exact_mod_cast (by dsimp [m]; omega : _ = m),
        show ((n + 1).natAbs : ℝ) + 1 = (m : ℝ) + 1 from by
          exact_mod_cast (by dsimp [m]; omega : _ = m + 1), abs_sub_comm]
      exact abs_of_pos (sub_pos.mpr
        (Real.rpow_lt_rpow_of_neg hm_pos (by linarith) (neg_neg_of_pos (one_div_pos.mpr hδ₀))))
    · rw [show ((n + 1).natAbs : ℝ) + 1 = (m : ℝ) from by
          exact_mod_cast (by dsimp [m]; omega : _ = m),
        show (n.natAbs : ℝ) + 1 = (m : ℝ) + 1 from by
          exact_mod_cast (by dsimp [m]; omega : _ = m + 1)]
      exact abs_of_pos (sub_pos.mpr
        (Real.rpow_lt_rpow_of_neg hm_pos (by linarith) (neg_neg_of_pos (one_div_pos.mpr hδ₀))))
  have hn_le : (n.natAbs + 1 : ℝ) ≤ 2 * (m : ℝ) := by
    exact_mod_cast (by dsimp [m]; omega : n.natAbs + 1 ≤ 2 * m)
  have hrpow_m : (m : ℝ) ^ (-p) ≤ (2 : ℝ) ^ p * (n.natAbs + 1 : ℝ) ^ (-p) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hn_le (neg_nonpos.mpr hp_nn)
    rw [Real.mul_rpow (by norm_num) hm_pos.le, Real.rpow_neg (by norm_num)] at h1
    have h2p : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
    calc (m : ℝ) ^ (-p) = (2 : ℝ) ^ p * ((2 : ℝ) ^ p)⁻¹ * (m : ℝ) ^ (-p) := by field_simp [h2p.ne']
      _ ≤ (2 : ℝ) ^ p * (n.natAbs + 1 : ℝ) ^ (-p) := by nlinarith
  have hrpow_n : ((n.natAbs + 1 : ℝ) ^ (-q)) ^ (1 + δ) = (n.natAbs + 1 : ℝ) ^ (-p) := by
    rw [← Real.rpow_mul (by positivity)]; congr 1; dsimp [p, q]; field_simp [hδ₀.ne']
  rw [hstep, classicalDenjoySeq_apply, Real.mul_rpow hc_pos.le (by positivity), hrpow_n,
    Real.rpow_add hc_pos, Real.rpow_one]
  calc c * ((m : ℝ) ^ (-q) - ((m : ℝ) + 1) ^ (-q))
      ≤ c * (q * (m : ℝ) ^ (-p)) := mul_le_mul_of_nonneg_left (hmvt m hm) hc_pos.le
    _ ≤ c * (q * ((2 : ℝ) ^ p * (n.natAbs + 1 : ℝ) ^ (-p))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_m (by dsimp [q]; positivity))
          hc_pos.le
    _ = K * (c * c ^ δ * (n.natAbs + 1 : ℝ) ^ (-p)) := by
        dsimp [K, q]; field_simp [hc_pos.ne', hδ₀.ne']

/-- For any `IsDenjoySeq δ ℓ` with strictly positive weights and any `0 < θ < δ`,
`denjoySmoothHomeo α ℓ` is a $C^{1+\theta}$ circle diffeomorphism. -/
theorem isC1HolderCircleDiffeo_denjoySmoothHomeo_of_isDenjoySeq {δ : ℝ} {ℓ : ℤ → ℝ}
    (hℓ : IsDenjoySeq δ ℓ) (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) {α : ℝ} (hα : Irrational α)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθδ : θ < δ) :
    IsC1HolderCircleDiffeo θ (denjoySmoothHomeo α ℓ) :=
  let ⟨_, hK, hdiff⟩ := exists_abs_sub_le_mul_rpow_of_isDenjoySeq hℓ hℓ_pos hθ₀ hθδ
  isC1HolderCircleDiffeo_denjoySmoothHomeo hα hℓ_pos hℓ.summable hℓ.tsum_eq_one hθ₀
    (hθδ.le.trans hℓ.lt_one.le) hK.le hdiff

/-- Smooth `IsDenjoyCircleSystem` realization for any `IsDenjoySeq δ ℓ` with `0 < ℓ n`. -/
theorem isDenjoyCircleSystem_denjoySmoothHomeo_of_isDenjoySeq {δ : ℝ} {ℓ : ℤ → ℝ}
    (hℓ : IsDenjoySeq δ ℓ) (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) {α : ℝ} (hα : Irrational α) :
    IsDenjoyCircleSystem α ℓ (denjoySmoothHomeo α ℓ) (denjoySemiConj α ℓ) (denjoyGap α ℓ) :=
  let ⟨_, hK, hdiff⟩ := exists_abs_sub_le_mul_rpow_of_isDenjoySeq hℓ hℓ_pos (half_pos hℓ.pos)
    (half_lt_self hℓ.pos)
  isDenjoyCircleSystem_denjoySmoothHomeo hα hℓ_pos hℓ.summable hℓ.tsum_eq_one (half_pos hℓ.pos)
    ((half_lt_self hℓ.pos).le.trans hℓ.lt_one.le) hK.le hdiff

/-- Exact $C^{1+\delta}$ circle diffeomorphism realization for the classical Denjoy sequence
`classicalDenjoySeq δ`. -/
theorem isC1HolderCircleDiffeo_denjoySmoothHomeo_classical {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {α : ℝ} (hα : Irrational α) :
    IsC1HolderCircleDiffeo δ (denjoySmoothHomeo α (classicalDenjoySeq δ)) :=
  let ⟨_, hK, hdiff⟩ := exists_abs_sub_le_mul_rpow_classicalDenjoySeq hδ₀ hδ₁
  isC1HolderCircleDiffeo_denjoySmoothHomeo hα (classicalDenjoySeq_pos hδ₀ hδ₁)
    (summable_classicalDenjoySeq hδ₀ hδ₁) (tsum_classicalDenjoySeq hδ₀ hδ₁) hδ₀ hδ₁.le hK.le hdiff

/-- Smooth `IsDenjoyCircleSystem` realization for the classical Denjoy sequence
`classicalDenjoySeq δ`. -/
theorem isDenjoyCircleSystem_denjoySmoothHomeo_classical {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {α : ℝ} (hα : Irrational α) :
    IsDenjoyCircleSystem α (classicalDenjoySeq δ) (denjoySmoothHomeo α (classicalDenjoySeq δ))
      (denjoySemiConj α (classicalDenjoySeq δ)) (denjoyGap α (classicalDenjoySeq δ)) :=
  let ⟨_, hK, hdiff⟩ := exists_abs_sub_le_mul_rpow_classicalDenjoySeq hδ₀ hδ₁
  isDenjoyCircleSystem_denjoySmoothHomeo hα (classicalDenjoySeq_pos hδ₀ hδ₁)
    (summable_classicalDenjoySeq hδ₀ hδ₁) (tsum_classicalDenjoySeq hδ₀ hδ₁) hδ₀ hδ₁.le hK.le hdiff

end SmoothDenjoyConstruction

end Dynamics
