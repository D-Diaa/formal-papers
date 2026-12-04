/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.HomogeneousBoltzmann.CutoffMild

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Spatially Homogeneous 3D Boltzmann Equation: Weighted $L^1_2$ Sign Stability

Weighted $L^1_2(\mathbb{R}^3)$ sign-stability inequality on positive-time intervals $[\delta, T]$
with uniformly bounded $L^1_{2 + \gamma}(\mathbb{R}^3)$ moments for nonnegative weak solutions of
the spatially homogeneous 3D Boltzmann equation with cutoff hard-potential kernels, proved under
standard Lean axioms via smooth convex regularization $\alpha_\varepsilon(x) = \sqrt{x^2 +
\varepsilon^2} - \varepsilon$ and truncated weights $w_R(v) = \min(1 + \|v\|^2, R)$.

## Main declarations

* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.weightedVelL1Norm_two_sub_le_cutoff`: sharp weighted
  $L^1_2$ difference estimate on $[\delta, t] \subseteq [\delta, T]$ controlled by
  $L^1_2$, $L^1$, and $L^1_{2 + \gamma}$ norms of $f - g$ and $f + g$.

## References

* L. Arkeryd, *On the Boltzmann equation*, Arch. Ration. Mech. Anal. 45 (1972), 1–16,
  `doi:10.1007/bf00253392`.
* S. Mischler and B. Wennberg, *On the spatially homogeneous Boltzmann equation*,
  Ann. Inst. H. Poincaré C Anal. Non Linéaire 16 (1999), no. 4, 467–501,
  `doi:10.1016/s0294-1449(99)80025-0`.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology RealInnerProductSpace

namespace PaperLib.Analysis.PDE.HomogeneousBoltzmann

private lemma l1_norm_eq_integral_abs_stab (x : Lp ℝ 1 (volume : Measure VelSpace3)) :
    ‖x‖ = ∫ v, |(x : VelSpace3 → ℝ) v| := by
  have hx : Integrable (x : VelSpace3 → ℝ) volume := L1.integrable_coeFn x
  rw [L1.norm_def, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun v ↦ abs_nonneg _) hx.abs.aestronglyMeasurable]
  congr 1
  exact lintegral_congr fun v ↦ by simp [Real.eNorm_eq_ofReal_abs]

private lemma memWeightedVelL1_sub_stab {p : ℝ} {u w : VelSpace3 → ℝ}
    (hu : MemWeightedVelL1 p u) (hw : MemWeightedVelL1 p w) :
    MemWeightedVelL1 p (fun v ↦ u v - w v) := by
  rw [memWeightedVelL1_iff]
  refine (((memWeightedVelL1_iff p u).mp hu).sub ((memWeightedVelL1_iff p w).mp hw)).congr
    (Filter.Eventually.of_forall fun v ↦ by dsimp only [Pi.sub_apply]; ring)

private lemma memWeightedVelL1_add_stab {p : ℝ} {u w : VelSpace3 → ℝ}
    (hu : MemWeightedVelL1 p u) (hw : MemWeightedVelL1 p w) :
    MemWeightedVelL1 p (fun v ↦ u v + w v) := by
  rw [memWeightedVelL1_iff]
  refine (((memWeightedVelL1_iff p u).mp hu).add ((memWeightedVelL1_iff p w).mp hw)).congr
    (Filter.Eventually.of_forall fun v ↦ by dsimp only [Pi.add_apply]; ring)

private def smoothAbs (ε x : ℝ) : ℝ := Real.sqrt (x ^ 2 + ε ^ 2) - ε

private def smoothSign (ε x : ℝ) : ℝ := x / Real.sqrt (x ^ 2 + ε ^ 2)

private def sgn0 (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

private lemma le_sqrt_sq_add_sq {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ε ≤ Real.sqrt (x ^ 2 + ε ^ 2) := by
  calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
    _ ≤ Real.sqrt (x ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg x])

private lemma abs_le_sqrt_sq_add_sq (ε x : ℝ) : |x| ≤ Real.sqrt (x ^ 2 + ε ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])

private lemma smoothAbs_nonneg {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 ≤ smoothAbs ε x := by
  have h1 := le_sqrt_sq_add_sq hε x
  dsimp only [smoothAbs]; linarith

private lemma smoothAbs_le_abs {ε : ℝ} (hε : 0 < ε) (x : ℝ) : smoothAbs ε x ≤ |x| := by
  have h1 : Real.sqrt (x ^ 2 + ε ^ 2) ≤ |x| + ε := by
    calc Real.sqrt (x ^ 2 + ε ^ 2) ≤ Real.sqrt ((|x| + ε) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_abs x, abs_nonneg x])
      _ = |x| + ε := Real.sqrt_sq (by positivity)
  dsimp only [smoothAbs]; linarith

private lemma abs_smoothAbs_sub_abs_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |smoothAbs ε x - (|x|)| ≤ ε := by
  have h1 := smoothAbs_le_abs hε x
  have h2 := abs_le_sqrt_sq_add_sq ε x
  rw [abs_le]; dsimp only [smoothAbs] at h1 ⊢; constructor <;> linarith

private lemma abs_smoothSign_le_one {ε : ℝ} (hε : 0 < ε) (x : ℝ) : |smoothSign ε x| ≤ 1 := by
  have hs : 0 < Real.sqrt (x ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [smoothSign, abs_div, abs_of_pos hs, div_le_one hs]
  exact abs_le_sqrt_sq_add_sq ε x

private lemma abs_smoothAbs_sub_le {ε : ℝ} (hε : 0 < ε) (y x : ℝ) :
    |smoothAbs ε y - smoothAbs ε x| ≤ |y - x| := by
  set sy := Real.sqrt (y ^ 2 + ε ^ 2)
  set sx := Real.sqrt (x ^ 2 + ε ^ 2)
  have hsy : 0 < sy := Real.sqrt_pos.mpr (by positivity)
  have hsx : 0 < sx := Real.sqrt_pos.mpr (by positivity)
  have hsum_pos : 0 < sy + sx := add_pos hsy hsx
  have hdiff : smoothAbs ε y - smoothAbs ε x = (y - x) * (y + x) / (sy + sx) := by
    dsimp only [smoothAbs]
    have hy2 : sy ^ 2 = y ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
    have hx2 : sx ^ 2 = x ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
    exact eq_div_of_mul_eq hsum_pos.ne' (by nlinarith)
  rw [hdiff, abs_div, abs_mul, abs_of_pos hsum_pos]
  have hnum : |y + x| ≤ sy + sx :=
    (abs_add_le y x).trans (add_le_add (abs_le_sqrt_sq_add_sq ε y) (abs_le_sqrt_sq_add_sq ε x))
  exact (div_le_iff₀ hsum_pos).mpr (mul_le_mul_of_nonneg_left hnum (abs_nonneg _))

private lemma abs_smoothSign_sub_le {ε : ℝ} (hε : 0 < ε) (y x : ℝ) :
    |smoothSign ε y - smoothSign ε x| ≤ (2 / ε) * |y - x| := by
  set sy := Real.sqrt (y ^ 2 + ε ^ 2)
  set sx := Real.sqrt (x ^ 2 + ε ^ 2)
  have hsy : ε ≤ sy := le_sqrt_sq_add_sq hε y
  have hsx : ε ≤ sx := le_sqrt_sq_add_sq hε x
  have hsy_pos : 0 < sy := lt_of_lt_of_le hε hsy
  have hsx_pos : 0 < sx := lt_of_lt_of_le hε hsx
  have hrew : smoothSign ε y - smoothSign ε x =
      (y - x) / sy + (x / sx) * ((sx - sy) / sy) := by
    dsimp only [smoothSign]; field_simp [hsy_pos.ne', hsx_pos.ne']; ring
  rw [hrew]
  have h1 : |(y - x) / sy| ≤ |y - x| / ε := by
    rw [abs_div, abs_of_pos hsy_pos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hε hsy
  have h2 : |(x / sx) * ((sx - sy) / sy)| ≤ |y - x| / ε := by
    rw [abs_mul, abs_div, abs_div, abs_of_pos hsx_pos, abs_of_pos hsy_pos]
    have hxs : |x| / sx ≤ 1 := (div_le_one hsx_pos).mpr (abs_le_sqrt_sq_add_sq ε x)
    have hds : |sx - sy| ≤ |y - x| := by
      have h := abs_smoothAbs_sub_le hε y x
      dsimp only [smoothAbs] at h
      rwa [show |sx - sy| = |(sy - ε) - (sx - ε)| by rw [abs_sub_comm]; congr 1; ring]
    calc (|x| / sx) * (|sx - sy| / sy) ≤ 1 * (|y - x| / ε) :=
          mul_le_mul hxs (div_le_div₀ (abs_nonneg _) hds hε hsy) (by positivity) zero_le_one
      _ = |y - x| / ε := one_mul _
  calc |(y - x) / sy + (x / sx) * ((sx - sy) / sy)|
      ≤ |(y - x) / sy| + |(x / sx) * ((sx - sy) / sy)| := abs_add_le _ _
    _ ≤ |y - x| / ε + |y - x| / ε := add_le_add h1 h2
    _ = (2 / ε) * |y - x| := by ring

private lemma abs_smoothAbs_taylor_le {ε : ℝ} (hε : 0 < ε) (y x : ℝ) :
    |smoothAbs ε y - smoothAbs ε x - smoothSign ε x * (y - x)| ≤ 2 * |y - x| ∧
    |smoothAbs ε y - smoothAbs ε x - smoothSign ε x * (y - x)| ≤ (1 / ε) * |y - x| ^ 2 := by
  constructor
  · calc |smoothAbs ε y - smoothAbs ε x - smoothSign ε x * (y - x)|
        ≤ |smoothAbs ε y - smoothAbs ε x| + |smoothSign ε x * (y - x)| := abs_sub _ _
      _ ≤ |y - x| + 1 * |y - x| := by
          rw [abs_mul]
          exact add_le_add (abs_smoothAbs_sub_le hε y x)
            (mul_le_mul_of_nonneg_right (abs_smoothSign_le_one hε x) (abs_nonneg _))
      _ = 2 * |y - x| := by ring
  · set sy := Real.sqrt (y ^ 2 + ε ^ 2)
    set sx := Real.sqrt (x ^ 2 + ε ^ 2)
    have hsy : ε ≤ sy := le_sqrt_sq_add_sq hε y
    have hsx : ε ≤ sx := le_sqrt_sq_add_sq hε x
    have hsy_pos : 0 < sy := lt_of_lt_of_le hε hsy
    have hsx_pos : 0 < sx := lt_of_lt_of_le hε hsx
    have hsum_pos : 0 < sy + sx := add_pos hsy_pos hsx_pos
    have hsq : (sy - sx) * (sy + sx) = (y - x) * (y + x) := by
      have hy2 : sy ^ 2 = y ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
      have hx2 : sx ^ 2 = x ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith
    have hid : smoothAbs ε y - smoothAbs ε x - smoothSign ε x * (y - x) =
        (y - x) * (sx * (y - x) + x * (sx - sy)) / (sx * (sy + sx)) := by
      dsimp only [smoothAbs, smoothSign]
      have h1 : sy - sx = (y - x) * (y + x) / (sy + sx) := eq_div_of_mul_eq hsum_pos.ne' hsq
      rw [show (sy - ε) - (sx - ε) = sy - sx by ring, h1]
      field_simp [hsx_pos.ne', hsum_pos.ne']; ring
    rw [hid, abs_div, abs_mul, abs_of_pos (mul_pos hsx_pos hsum_pos)]
    have hds : |sx - sy| ≤ |y - x| := by
      have h := abs_smoothAbs_sub_le hε y x
      dsimp only [smoothAbs] at h
      rwa [show |sx - sy| = |(sy - ε) - (sx - ε)| by rw [abs_sub_comm]; congr 1; ring]
    have hnum : |sx * (y - x) + x * (sx - sy)| ≤ 2 * sx * |y - x| := by
      have hmul : |x| * |sx - sy| ≤ sx * |y - x| :=
        mul_le_mul (abs_le_sqrt_sq_add_sq ε x) hds (abs_nonneg _) hsx_pos.le
      calc |sx * (y - x) + x * (sx - sy)|
          ≤ |sx * (y - x)| + |x * (sx - sy)| := abs_add_le _ _
        _ = sx * |y - x| + |x| * |sx - sy| := by rw [abs_mul, abs_mul, abs_of_pos hsx_pos]
        _ ≤ 2 * sx * |y - x| := by linarith
    have hden : 2 * sx * ε ≤ sx * (sy + sx) := by nlinarith
    calc |y - x| * |sx * (y - x) + x * (sx - sy)| / (sx * (sy + sx))
        ≤ |y - x| * (2 * sx * |y - x|) / (2 * sx * ε) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hnum (abs_nonneg _)) (by positivity) hden
      _ = (1 / ε) * |y - x| ^ 2 := by field_simp [hsx_pos.ne', hε.ne']

private lemma tendsto_smoothSign_sgn0 (x : ℝ) :
    Tendsto (fun n : ℕ ↦ smoothSign ((n : ℝ) + 1)⁻¹ x) atTop (𝓝 (sgn0 x)) := by
  have hε0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt (x ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2)) atTop (𝓝 |x|) := by
    have h1 := ((tendsto_const_nhds (x := x ^ 2)).add (hε0.pow 2)).sqrt
    simpa [Real.sqrt_sq_eq_abs] using h1
  by_cases hx0 : 0 < x
  · have heq : sgn0 x = 1 := by simp [sgn0, hx0]
    rw [heq]
    have h := (tendsto_const_nhds (x := x)).div hsq (by rw [abs_of_pos hx0]; exact hx0.ne')
    rw [abs_of_pos hx0, div_self hx0.ne'] at h
    exact h
  · by_cases hx1 : x < 0
    · have heq : sgn0 x = -1 := by simp [sgn0, hx0, hx1]
      rw [heq]
      have h := (tendsto_const_nhds (x := x)).div hsq (by rw [abs_of_neg hx1]; linarith)
      rw [abs_of_neg hx1, div_neg, div_self hx1.ne] at h
      exact h
    · have hx : x = 0 := le_antisymm (not_lt.mp hx0) (not_lt.mp hx1)
      simp [hx, smoothSign, sgn0]

private lemma integrable_tail_of_integrable {g : VelSpace3 → ℝ} (hg : Integrable g) (M : ℝ) :
    Integrable (fun v ↦ if M < |g v| then |g v| else 0) := by
  obtain ⟨g', hg'_m, hg_ae⟩ := hg.aestronglyMeasurable
  have hs' : MeasurableSet {v : VelSpace3 | M < |g' v|} :=
    measurableSet_lt measurable_const hg'_m.norm.measurable
  refine hg.abs.mono'
    ((hg'_m.norm.indicator hs').aestronglyMeasurable.congr
      (hg_ae.mono fun v hv ↦ by
        by_cases h : M < |g' v| <;> simp [Set.indicator, h, hv]))
    (Filter.Eventually.of_forall fun v ↦ by
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      · rw [Real.norm_eq_abs, abs_zero]; exact abs_nonneg _)

private lemma exists_tail_integral_lt {g : VelSpace3 → ℝ} (hg : Integrable g)
    {η : ℝ} (hη : 0 < η) :
    ∃ M > (0 : ℝ), ∫ v, (if M < |g v| then |g v| else 0) < η := by
  have hlim : Tendsto (fun n : ℕ ↦ ∫ v, (if ((n : ℝ) + 1) < |g v| then |g v| else 0))
      atTop (𝓝 (∫ _ : VelSpace3, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun v ↦ |g v|)
      (fun n ↦ (integrable_tail_of_integrable hg ((n : ℝ) + 1)).aestronglyMeasurable) hg.abs
      (fun n ↦ Filter.Eventually.of_forall fun v ↦ by
        split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
        · rw [Real.norm_eq_abs, abs_zero]; exact abs_nonneg _)
      (Filter.Eventually.of_forall fun v ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt |g v|
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    dsimp only
    have hle : |g v| ≤ (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    exact (ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr hle hlt).elim).symm
  rw [integral_zero] at hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim η hη
  refine ⟨(N : ℝ) + 1, by positivity, ?_⟩
  have h := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun v ↦ by
    split_ifs <;> positivity)] at h
  exact h

private lemma integrable_smoothSign_mul {w : VelSpace3 → ℝ} (hw_meas : Measurable w)
    {R : ℝ} (hR : 0 < R) (hw_nn : ∀ v, 0 ≤ w v) (hw_le : ∀ v, w v ≤ R)
    {ε : ℝ} (hε : 0 < ε) (x y : Lp ℝ 1 (volume : Measure VelSpace3)) :
    Integrable (fun v ↦ w v * smoothSign ε ((x : VelSpace3 → ℝ) v) *
      (y : VelSpace3 → ℝ) v) := by
  have hsm_sgn : Continuous (smoothSign ε) := by
    unfold smoothSign
    exact continuous_id.div (by fun_prop) fun z ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ((L1.integrable_coeFn y).abs.const_mul R).mono'
    ((hw_meas.aestronglyMeasurable.mul
      (hsm_sgn.comp_aestronglyMeasurable (L1.integrable_coeFn x).aestronglyMeasurable)).mul
      (L1.integrable_coeFn y).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hw_nn v)]
  calc w v * |smoothSign ε ((x : VelSpace3 → ℝ) v)| * |(y : VelSpace3 → ℝ) v|
      ≤ R * 1 * |(y : VelSpace3 → ℝ) v| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (hw_le v) (abs_smoothSign_le_one hε _) (abs_nonneg _) hR.le) (abs_nonneg _)
    _ = R * |(y : VelSpace3 → ℝ) v| := by ring

private lemma continuousOn_smoothSign_integral {w : VelSpace3 → ℝ} (hw_meas : Measurable w)
    {R : ℝ} (hR : 0 < R) (hw_nn : ∀ v, 0 ≤ w v) (hw_le : ∀ v, w v ≤ R)
    {ε : ℝ} (hε : 0 < ε)
    {H H' : ℝ → Lp ℝ 1 (volume : Measure VelSpace3)}
    (hH_cont : ContinuousOn H (Ici 0)) (hH'_cont : ContinuousOn H' (Ici 0)) :
    ContinuousOn (fun τ ↦ ∫ v, w v * smoothSign ε ((H τ : VelSpace3 → ℝ) v) *
      (H' τ : VelSpace3 → ℝ) v) (Ici 0) := by
  intro τ₀ hτ₀
  rw [Metric.continuousWithinAt_iff]
  intro η hη
  obtain ⟨M, hM, htail⟩ := exists_tail_integral_lt (L1.integrable_coeFn (H' τ₀))
    (show 0 < η / (4 * R) by positivity)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hH_cont τ₀ hτ₀)
    (η * ε / (8 * R * M)) (by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hH'_cont τ₀ hτ₀)
    (η / (4 * R)) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun τ hτ hdist ↦ ?_⟩
  have h1' := h1 hτ (hdist.trans_le (min_le_left _ _))
  have h2' := h2 hτ (hdist.trans_le (min_le_right _ _))
  rw [dist_eq_norm, l1_norm_eq_integral_abs_stab] at h1' h2'
  have hint_sgn : ∀ r, Integrable (fun v ↦ w v * smoothSign ε ((H r : VelSpace3 → ℝ) v) *
      (H' r : VelSpace3 → ℝ) v) :=
    fun r ↦ integrable_smoothSign_mul hw_meas hR hw_nn hw_le hε (H r) (H' r)
  have htail_int : Integrable (fun v ↦
      if M < |(H' τ₀ : VelSpace3 → ℝ) v| then |(H' τ₀ : VelSpace3 → ℝ) v| else 0) :=
    integrable_tail_of_integrable (L1.integrable_coeFn (H' τ₀)) M
  have h1_int : Integrable (fun v ↦
      (2 / ε) * M * |((H τ - H τ₀ : Lp ℝ 1 volume) : VelSpace3 → ℝ) v|) :=
    (L1.integrable_coeFn (H τ - H τ₀)).abs.const_mul ((2 / ε) * M)
  have h2_int : Integrable (fun v ↦
      2 * (if M < |(H' τ₀ : VelSpace3 → ℝ) v| then |(H' τ₀ : VelSpace3 → ℝ) v| else 0)) :=
    htail_int.const_mul 2
  have h3_int : Integrable (fun v ↦ |((H' τ - H' τ₀ : Lp ℝ 1 volume) : VelSpace3 → ℝ) v|) :=
    (L1.integrable_coeFn (H' τ - H' τ₀)).abs
  have h12_int : Integrable (fun v ↦
      (2 / ε) * M * |((H τ - H τ₀ : Lp ℝ 1 volume) : VelSpace3 → ℝ) v| +
        2 * (if M < |(H' τ₀ : VelSpace3 → ℝ) v| then |(H' τ₀ : VelSpace3 → ℝ) v| else 0)) :=
    h1_int.add h2_int
  have hdom : Integrable (fun v ↦ R *
      ((2 / ε) * M * |((H τ - H τ₀ : Lp ℝ 1 volume) : VelSpace3 → ℝ) v| +
        2 * (if M < |(H' τ₀ : VelSpace3 → ℝ) v| then |(H' τ₀ : VelSpace3 → ℝ) v| else 0) +
        |((H' τ - H' τ₀ : Lp ℝ 1 volume) : VelSpace3 → ℝ) v|)) :=
    (h12_int.add h3_int).const_mul R
  have hle : |(∫ v, w v * smoothSign ε ((H τ : VelSpace3 → ℝ) v) * (H' τ : VelSpace3 → ℝ) v) -
      (∫ v, w v * smoothSign ε ((H τ₀ : VelSpace3 → ℝ) v) * (H' τ₀ : VelSpace3 → ℝ) v)| ≤
      R * ((2 / ε) * M * (∫ v, |((H τ - H τ₀ : Lp ℝ 1 volume) : VelSpace3 → ℝ) v|) +
        2 * (∫ v, (if M < |(H' τ₀ : VelSpace3 → ℝ) v| then |(H' τ₀ : VelSpace3 → ℝ) v| else 0)) +
        (∫ v, |((H' τ - H' τ₀ : Lp ℝ 1 volume) : VelSpace3 → ℝ) v|)) := by
    rw [← integral_sub (hint_sgn τ) (hint_sgn τ₀)]
    calc |∫ v, (w v * smoothSign ε ((H τ : VelSpace3 → ℝ) v) * (H' τ : VelSpace3 → ℝ) v -
            w v * smoothSign ε ((H τ₀ : VelSpace3 → ℝ) v) * (H' τ₀ : VelSpace3 → ℝ) v)|
        ≤ ∫ v, |w v * smoothSign ε ((H τ : VelSpace3 → ℝ) v) * (H' τ : VelSpace3 → ℝ) v -
            w v * smoothSign ε ((H τ₀ : VelSpace3 → ℝ) v) * (H' τ₀ : VelSpace3 → ℝ) v| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ v, R * ((2 / ε) * M * |((H τ - H τ₀ : Lp ℝ 1 volume) : VelSpace3 → ℝ) v| +
            2 * (if M < |(H' τ₀ : VelSpace3 → ℝ) v| then |(H' τ₀ : VelSpace3 → ℝ) v| else 0) +
            |((H' τ - H' τ₀ : Lp ℝ 1 volume) : VelSpace3 → ℝ) v|) := by
          refine integral_mono_ae ((hint_sgn τ).sub (hint_sgn τ₀)).abs hdom ?_
          filter_upwards [Lp.coeFn_sub (H τ) (H τ₀), Lp.coeFn_sub (H' τ) (H' τ₀)] with v h1v h2v
          rw [h1v, h2v, Pi.sub_apply, Pi.sub_apply]
          set s1 := smoothSign ε ((H τ : VelSpace3 → ℝ) v)
          set s0 := smoothSign ε ((H τ₀ : VelSpace3 → ℝ) v)
          have hsplit : w v * s1 * (H' τ : VelSpace3 → ℝ) v -
              w v * s0 * (H' τ₀ : VelSpace3 → ℝ) v =
              w v * ((s1 - s0) * (H' τ₀ : VelSpace3 → ℝ) v +
                s1 * ((H' τ : VelSpace3 → ℝ) v - (H' τ₀ : VelSpace3 → ℝ) v)) := by ring
          rw [hsplit, abs_mul, abs_of_nonneg (hw_nn v)]
          refine mul_le_mul (hw_le v) ?_ (abs_nonneg _) hR.le
          have hterm2 : |s1 * ((H' τ : VelSpace3 → ℝ) v - (H' τ₀ : VelSpace3 → ℝ) v)| ≤
              |(H' τ : VelSpace3 → ℝ) v - (H' τ₀ : VelSpace3 → ℝ) v| := by
            rw [abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (abs_smoothSign_le_one hε _)
          have hterm1 : |(s1 - s0) * (H' τ₀ : VelSpace3 → ℝ) v| ≤
              (2 / ε) * M * |(H τ : VelSpace3 → ℝ) v - (H τ₀ : VelSpace3 → ℝ) v| +
                2 * (if M < |(H' τ₀ : VelSpace3 → ℝ) v| then
                  |(H' τ₀ : VelSpace3 → ℝ) v| else 0) := by
            rw [abs_mul]
            split_ifs with hgt
            · have hs10 : |s1 - s0| ≤ 2 :=
                (abs_sub s1 s0).trans (by
                  linarith [abs_smoothSign_le_one hε ((H τ : VelSpace3 → ℝ) v),
                    abs_smoothSign_le_one hε ((H τ₀ : VelSpace3 → ℝ) v)])
              have hpos : 0 ≤ (2 / ε) * M *
                  |(H τ : VelSpace3 → ℝ) v - (H τ₀ : VelSpace3 → ℝ) v| := by positivity
              nlinarith [abs_nonneg ((H' τ₀ : VelSpace3 → ℝ) v)]
            · rw [mul_zero, add_zero]
              have hlip := abs_smoothSign_sub_le hε ((H τ : VelSpace3 → ℝ) v)
                ((H τ₀ : VelSpace3 → ℝ) v)
              have h1p := mul_le_mul hlip (not_lt.mp hgt) (abs_nonneg _) (by positivity)
              linarith
          exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
      _ = R * ((2 / ε) * M * (∫ v, |((H τ - H τ₀ : Lp ℝ 1 volume) : VelSpace3 → ℝ) v|) +
            2 * (∫ v, (if M < |(H' τ₀ : VelSpace3 → ℝ) v| then
              |(H' τ₀ : VelSpace3 → ℝ) v| else 0)) +
            (∫ v, |((H' τ - H' τ₀ : Lp ℝ 1 volume) : VelSpace3 → ℝ) v|)) := by
          rw [integral_const_mul, integral_add h12_int h3_int,
            integral_add h1_int h2_int, integral_const_mul, integral_const_mul]
  rw [Real.dist_eq]
  have hb1 : R * ((2 / ε) * M * ∫ v, |((H τ - H τ₀ : Lp ℝ 1 volume) : VelSpace3 → ℝ) v|) <
      η / 4 := by
    have hpos : 0 < R * ((2 / ε) * M) := by positivity
    calc R * ((2 / ε) * M * ∫ v, |((H τ - H τ₀ : Lp ℝ 1 volume) : VelSpace3 → ℝ) v|)
        = (R * ((2 / ε) * M)) * ∫ v, |((H τ - H τ₀ : Lp ℝ 1 volume) : VelSpace3 → ℝ) v| := by
          ring
      _ < (R * ((2 / ε) * M)) * (η * ε / (8 * R * M)) := mul_lt_mul_of_pos_left h1' hpos
      _ = η / 4 := by field_simp [hR.ne', hM.ne', hε.ne']; ring
  have hb2 : R * (2 * ∫ v, (if M < |(H' τ₀ : VelSpace3 → ℝ) v| then
      |(H' τ₀ : VelSpace3 → ℝ) v| else 0)) < η / 2 := by
    have := mul_lt_mul_of_pos_left htail (show 0 < 2 * R by positivity)
    have heq : 2 * R * (η / (4 * R)) = η / 2 := by field_simp [hR.ne']; ring
    linarith
  have hb3 : R * ∫ v, |((H' τ - H' τ₀ : Lp ℝ 1 volume) : VelSpace3 → ℝ) v| < η / 4 := by
    have := mul_lt_mul_of_pos_left h2' hR
    have heq : R * (η / (4 * R)) = η / 4 := by field_simp [hR.ne']
    linarith
  rw [mul_add, mul_add] at hle
  linarith

private lemma smoothAbs_diff_quot_bound {ε M r y x g e : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hr0 : r ≠ 0) (hr1 : |r| < 1) (he : e = r⁻¹ * (y - x) - g) :
    |r⁻¹ * (smoothAbs ε y - smoothAbs ε x) - smoothSign ε x * g| ≤
      (1 / ε) * |r| * (M + 1) * |g| + 2 * (if M < |g| then |g| else 0) +
        (2 * (M + 1) + (1 / ε) * (M + 1) + 1) * |e| := by
  have hyx : y - x = r * (g + e) := by
    have hΔ : r⁻¹ * (y - x) = g + e := by linarith
    have := congrArg (r * ·) hΔ
    rwa [← mul_assoc, mul_inv_cancel₀ hr0, one_mul] at this
  have hdecomp : r⁻¹ * (smoothAbs ε y - smoothAbs ε x) - smoothSign ε x * g =
      r⁻¹ * (smoothAbs ε y - smoothAbs ε x - smoothSign ε x * (y - x)) +
        smoothSign ε x * e := by rw [he]; ring
  rw [hdecomp]
  have hpart2 : |smoothSign ε x * e| ≤ |e| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_smoothSign_le_one hε x)
  obtain ⟨htay1, htay2⟩ := abs_smoothAbs_taylor_le hε y x
  have hlin : |r|⁻¹ * |smoothAbs ε y - smoothAbs ε x - smoothSign ε x * (y - x)| ≤
      2 * (|g| + |e|) := by
    calc |r|⁻¹ * |smoothAbs ε y - smoothAbs ε x - smoothSign ε x * (y - x)|
        ≤ |r|⁻¹ * (2 * |y - x|) := mul_le_mul_of_nonneg_left htay1 (by positivity)
      _ = |r|⁻¹ * (2 * (|r| * |g + e|)) := by rw [hyx, abs_mul]
      _ = 2 * |g + e| := by field_simp [(abs_pos.mpr hr0).ne']
      _ ≤ 2 * (|g| + |e|) := mul_le_mul_of_nonneg_left (abs_add_le g e) zero_le_two
  have hpart1 : |r⁻¹ * (smoothAbs ε y - smoothAbs ε x - smoothSign ε x * (y - x))| ≤
      (1 / ε) * |r| * (M + 1) * |g| + 2 * (if M < |g| then |g| else 0) +
        (2 * (M + 1) + (1 / ε) * (M + 1)) * |e| := by
    rw [abs_mul, abs_inv]
    have hnn1 : 0 ≤ (1 / ε) * |r| * (M + 1) * |g| := by positivity
    have hnn2 : 0 ≤ (1 / ε) * (M + 1) * |e| := by positivity
    split_ifs with hgt
    · have hnn3 : 0 ≤ 2 * M * |e| := by positivity
      linarith
    · rw [mul_zero, add_zero]
      have hleM : |g| ≤ M := not_lt.mp hgt
      by_cases he1 : 1 < |e|
      · have : |g| ≤ M * |e| := by nlinarith
        linarith
      · have hle1 : |e| ≤ 1 := not_lt.mp he1
        have hsum : |g + e| ≤ M + 1 := (abs_add_le g e).trans (by linarith)
        have hquad : |r|⁻¹ * |smoothAbs ε y - smoothAbs ε x - smoothSign ε x * (y - x)| ≤
            (1 / ε) * |r| * (M + 1) * (|g| + |e|) := by
          calc |r|⁻¹ * |smoothAbs ε y - smoothAbs ε x - smoothSign ε x * (y - x)|
              ≤ |r|⁻¹ * ((1 / ε) * |y - x| ^ 2) := mul_le_mul_of_nonneg_left htay2 (by positivity)
            _ = |r|⁻¹ * ((1 / ε) * (|r| * |g + e|) ^ 2) := by rw [hyx, abs_mul]
            _ = (1 / ε) * |r| * |g + e| * |g + e| := by field_simp [(abs_pos.mpr hr0).ne']
            _ ≤ (1 / ε) * |r| * (M + 1) * (|g| + |e|) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hsum (by positivity))
                  (abs_add_le g e) (abs_nonneg _) (by positivity)
        have hre : (1 / ε) * |r| * (M + 1) * |e| ≤ (1 / ε) * (M + 1) * |e| := by
          nlinarith [abs_nonneg e, show 0 ≤ (1 / ε) * (M + 1) by positivity]
        have hnn3 : 0 ≤ 2 * (M + 1) * |e| := by positivity
        linarith
  linarith [abs_add_le (r⁻¹ * (smoothAbs ε y - smoothAbs ε x - smoothSign ε x * (y - x)))
    (smoothSign ε x * e)]

private lemma smoothAbs_integral_eq_sub {w : VelSpace3 → ℝ} (hw_meas : Measurable w)
    {R : ℝ} (hR : 0 < R) (hw_nn : ∀ v, 0 ≤ w v) (hw_le : ∀ v, w v ≤ R)
    {ε : ℝ} (hε : 0 < ε)
    {H H' : ℝ → Lp ℝ 1 (volume : Measure VelSpace3)}
    (hH'_cont : ContinuousOn H' (Ici 0))
    (hH_deriv : ∀ τ ≥ (0 : ℝ), HasDerivWithinAt H (H' τ) (Ici 0) τ)
    {δ t : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) :
    (∫ v, w v * smoothAbs ε ((H t : VelSpace3 → ℝ) v)) -
      (∫ v, w v * smoothAbs ε ((H δ : VelSpace3 → ℝ) v)) =
      ∫ τ in δ..t, ∫ v, w v * smoothSign ε ((H τ : VelSpace3 → ℝ) v) *
        (H' τ : VelSpace3 → ℝ) v := by
  have hH_cont : ContinuousOn H (Ici 0) := fun τ hτ ↦ (hH_deriv τ hτ).continuousWithinAt
  have hsm_abs : Continuous (smoothAbs ε) := by unfold smoothAbs; fun_prop
  have hint_abs : ∀ τ, Integrable (fun v ↦ w v * smoothAbs ε ((H τ : VelSpace3 → ℝ) v)) := fun τ ↦
    ((L1.integrable_coeFn (H τ)).abs.const_mul R).mono'
      (hw_meas.aestronglyMeasurable.mul
        (hsm_abs.comp_aestronglyMeasurable (L1.integrable_coeFn (H τ)).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun v ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nn v) (smoothAbs_nonneg hε _))]
        exact mul_le_mul (hw_le v) (smoothAbs_le_abs hε _) (smoothAbs_nonneg hε _) hR.le)
  have hint_sgn : ∀ τ, Integrable (fun v ↦ w v * smoothSign ε ((H τ : VelSpace3 → ℝ) v) *
      (H' τ : VelSpace3 → ℝ) v) :=
    fun τ ↦ integrable_smoothSign_mul hw_meas hR hw_nn hw_le hε (H τ) (H' τ)
  let Ψ : ℝ → ℝ := fun τ ↦ ∫ v, w v * smoothAbs ε ((H τ : VelSpace3 → ℝ) v)
  let Ψ' : ℝ → ℝ := fun τ ↦
    ∫ v, w v * smoothSign ε ((H τ : VelSpace3 → ℝ) v) * (H' τ : VelSpace3 → ℝ) v
  have hΨ_cont : ContinuousOn Ψ (Ici 0) := by
    intro τ₀ hτ₀; rw [Metric.continuousWithinAt_iff]; intro η hη
    obtain ⟨δ₁, hδ₁, h1⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (hH_cont τ₀ hτ₀) (η / R) (div_pos hη hR)
    refine ⟨δ₁, hδ₁, fun τ hτ hdist ↦ ?_⟩
    have h1' := h1 hτ hdist; rw [dist_eq_norm, l1_norm_eq_integral_abs_stab] at h1'
    have hle : |Ψ τ - Ψ τ₀| ≤ R * ∫ v, |((H τ - H τ₀ : Lp ℝ 1 volume) : VelSpace3 → ℝ) v| := by
      dsimp only [Ψ]; rw [← integral_sub (hint_abs τ) (hint_abs τ₀)]
      calc |∫ v, (w v * smoothAbs ε ((H τ : VelSpace3 → ℝ) v) -
              w v * smoothAbs ε ((H τ₀ : VelSpace3 → ℝ) v))|
          ≤ ∫ v, |w v * smoothAbs ε ((H τ : VelSpace3 → ℝ) v) -
              w v * smoothAbs ε ((H τ₀ : VelSpace3 → ℝ) v)| := abs_integral_le_integral_abs
        _ ≤ ∫ v, R * |((H τ - H τ₀ : Lp ℝ 1 volume) : VelSpace3 → ℝ) v| := by
            refine integral_mono_ae ((hint_abs τ).sub (hint_abs τ₀)).abs
              ((L1.integrable_coeFn (H τ - H τ₀)).abs.const_mul R) ?_
            filter_upwards [Lp.coeFn_sub (H τ) (H τ₀)] with v hv
            rw [hv, Pi.sub_apply, ← mul_sub, abs_mul, abs_of_nonneg (hw_nn v)]
            exact mul_le_mul (hw_le v) (abs_smoothAbs_sub_le hε _ _) (abs_nonneg _) hR.le
        _ = R * ∫ v, |((H τ - H τ₀ : Lp ℝ 1 volume) : VelSpace3 → ℝ) v| := integral_const_mul _ _
    rw [Real.dist_eq]
    calc |Ψ τ - Ψ τ₀| ≤ R * ∫ v, |((H τ - H τ₀ : Lp ℝ 1 volume) : VelSpace3 → ℝ) v| := hle
      _ < R * (η / R) := mul_lt_mul_of_pos_left h1' hR
      _ = η := mul_div_cancel₀ η hR.ne'
  have hΨ'_cont : ContinuousOn Ψ' (Ici 0) :=
    continuousOn_smoothSign_integral hw_meas hR hw_nn hw_le hε hH_cont hH'_cont
  have hΨ_deriv : ∀ τ ∈ Ioo δ t, HasDerivAt Ψ (Ψ' τ) τ := by
    intro τ hτ
    have hτ_pos : 0 < τ := lt_of_lt_of_le hδ hτ.1.le
    have hH_at : HasDerivAt H (H' τ) τ :=
      (hH_deriv τ hτ_pos.le).hasDerivAt
        (Filter.mem_of_superset (Ioi_mem_nhds hτ_pos) Ioi_subset_Ici_self)
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]; intro η hη
    obtain ⟨M, hM, htail⟩ := exists_tail_integral_lt (L1.integrable_coeFn (H' τ))
      (show 0 < η / (6 * R) by positivity)
    have hslope_lim : Tendsto (fun r : ℝ ↦ r⁻¹ • (H (τ + r) - H τ) - H' τ)
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa [sub_self] using
        (hasDerivAt_iff_tendsto_slope_zero.mp hH_at).sub (tendsto_const_nhds (x := H' τ))
    let C_E : ℝ := R * (2 * (M + 1) + (1 / ε) * (M + 1) + 1)
    let C_r : ℝ := R * ((1 / ε) * (M + 1) * (‖H' τ‖ + 1))
    have hCE_pos : 0 < C_E := by positivity
    have hCr_pos : 0 < C_r := by positivity
    obtain ⟨δ₁, hδ₁, h1⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp hslope_lim (η / (3 * C_E)) (by positivity)
    refine ⟨min (min δ₁ 1) (η / (3 * C_r)), lt_min (lt_min hδ₁ zero_lt_one) (by positivity),
      fun r hr hdist ↦ ?_⟩
    have hr0 : r ≠ 0 := hr
    have hdist1 : dist r 0 < δ₁ := hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hdist_one : |r| < 1 := by
      simpa [Real.dist_eq] using hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hdist_r : |r| < η / (3 * C_r) := by
      simpa [Real.dist_eq] using hdist.trans_le (min_le_right _ _)
    have hE_lt : ∫ v, |((r⁻¹ • (H (τ + r) - H τ) - H' τ : Lp ℝ 1 volume) : VelSpace3 → ℝ) v| <
        η / (3 * C_E) := by
      have h := h1 hr hdist1; rwa [dist_zero_right, l1_norm_eq_integral_abs_stab] at h
    set E_r : Lp ℝ 1 (volume : Measure VelSpace3) := r⁻¹ • (H (τ + r) - H τ) - H' τ
    have htail_int := integrable_tail_of_integrable (L1.integrable_coeFn (H' τ)) M
    have h1_int := (L1.integrable_coeFn (H' τ)).abs.const_mul ((1 / ε) * |r| * (M + 1))
    have h2_int := htail_int.const_mul 2
    have h3_int := (L1.integrable_coeFn E_r).abs.const_mul (2 * (M + 1) + (1 / ε) * (M + 1) + 1)
    have h12_int : Integrable (fun v ↦
        (1 / ε) * |r| * (M + 1) * |(H' τ : VelSpace3 → ℝ) v| +
          2 * (if M < |(H' τ : VelSpace3 → ℝ) v| then |(H' τ : VelSpace3 → ℝ) v| else 0)) :=
      h1_int.add h2_int
    have hdom : Integrable (fun v ↦ R *
        ((1 / ε) * |r| * (M + 1) * |(H' τ : VelSpace3 → ℝ) v| +
          2 * (if M < |(H' τ : VelSpace3 → ℝ) v| then |(H' τ : VelSpace3 → ℝ) v| else 0) +
          (2 * (M + 1) + (1 / ε) * (M + 1) + 1) * |(E_r : VelSpace3 → ℝ) v|)) :=
      (h12_int.add h3_int).const_mul R
    have hdiff_eq : r⁻¹ • (Ψ (τ + r) - Ψ τ) - Ψ' τ =
        ∫ v, w v * (r⁻¹ * (smoothAbs ε ((H (τ + r) : VelSpace3 → ℝ) v) -
            smoothAbs ε ((H τ : VelSpace3 → ℝ) v)) -
          smoothSign ε ((H τ : VelSpace3 → ℝ) v) * (H' τ : VelSpace3 → ℝ) v) := by
      dsimp only [Ψ, Ψ']
      have hsub1 : Integrable (fun v ↦
          w v * smoothAbs ε ((H (τ + r) : VelSpace3 → ℝ) v) -
            w v * smoothAbs ε ((H τ : VelSpace3 → ℝ) v)) :=
        (hint_abs (τ + r)).sub (hint_abs τ)
      rw [smul_eq_mul, ← integral_sub (hint_abs (τ + r)) (hint_abs τ),
        ← integral_const_mul, ← integral_sub (hsub1.const_mul r⁻¹) (hint_sgn τ)]
      congr 1; ext v; ring
    have hle : |r⁻¹ • (Ψ (τ + r) - Ψ τ) - Ψ' τ| ≤
        R * ((1 / ε) * |r| * (M + 1) * ‖H' τ‖ +
          2 * (∫ v, (if M < |(H' τ : VelSpace3 → ℝ) v| then |(H' τ : VelSpace3 → ℝ) v| else 0)) +
          (2 * (M + 1) + (1 / ε) * (M + 1) + 1) * (∫ v, |(E_r : VelSpace3 → ℝ) v|)) := by
      rw [hdiff_eq]
      have hint_lhs : Integrable (fun v ↦
          w v * (r⁻¹ * (smoothAbs ε ((H (τ + r) : VelSpace3 → ℝ) v) -
              smoothAbs ε ((H τ : VelSpace3 → ℝ) v)) -
            smoothSign ε ((H τ : VelSpace3 → ℝ) v) * (H' τ : VelSpace3 → ℝ) v)) :=
        (((hint_abs (τ + r)).sub (hint_abs τ)).const_mul r⁻¹).sub (hint_sgn τ) |>.congr
          (Filter.Eventually.of_forall fun v ↦ by dsimp only [Pi.sub_apply]; ring)
      calc |∫ v, w v * (r⁻¹ * (smoothAbs ε ((H (τ + r) : VelSpace3 → ℝ) v) -
              smoothAbs ε ((H τ : VelSpace3 → ℝ) v)) -
            smoothSign ε ((H τ : VelSpace3 → ℝ) v) * (H' τ : VelSpace3 → ℝ) v)|
          ≤ ∫ v, |w v * (r⁻¹ * (smoothAbs ε ((H (τ + r) : VelSpace3 → ℝ) v) -
              smoothAbs ε ((H τ : VelSpace3 → ℝ) v)) -
            smoothSign ε ((H τ : VelSpace3 → ℝ) v) * (H' τ : VelSpace3 → ℝ) v)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ v, R * ((1 / ε) * |r| * (M + 1) * |(H' τ : VelSpace3 → ℝ) v| +
              2 * (if M < |(H' τ : VelSpace3 → ℝ) v| then |(H' τ : VelSpace3 → ℝ) v| else 0) +
              (2 * (M + 1) + (1 / ε) * (M + 1) + 1) * |(E_r : VelSpace3 → ℝ) v|) := by
            refine integral_mono_ae hint_lhs.abs hdom ?_
            filter_upwards [Lp.coeFn_sub (r⁻¹ • (H (τ + r) - H τ)) (H' τ),
              Lp.coeFn_smul r⁻¹ (H (τ + r) - H τ),
              Lp.coeFn_sub (H (τ + r)) (H τ)] with v hE1 hE2 hE3
            have hEv : (E_r : VelSpace3 → ℝ) v =
                r⁻¹ * ((H (τ + r) : VelSpace3 → ℝ) v - (H τ : VelSpace3 → ℝ) v) -
                  (H' τ : VelSpace3 → ℝ) v := by
              change (r⁻¹ • (H (τ + r) - H τ) - H' τ : Lp ℝ 1 volume) v = _
              rw [hE1, Pi.sub_apply, hE2, Pi.smul_apply, smul_eq_mul, hE3, Pi.sub_apply]
            rw [abs_mul, abs_of_nonneg (hw_nn v)]
            exact mul_le_mul (hw_le v)
              (smoothAbs_diff_quot_bound hε hM hr0 hdist_one hEv) (abs_nonneg _) hR.le
        _ = R * ((1 / ε) * |r| * (M + 1) * ‖H' τ‖ +
              2 * (∫ v, (if M < |(H' τ : VelSpace3 → ℝ) v| then
                |(H' τ : VelSpace3 → ℝ) v| else 0)) +
              (2 * (M + 1) + (1 / ε) * (M + 1) + 1) * (∫ v, |(E_r : VelSpace3 → ℝ) v|)) := by
            rw [integral_const_mul, integral_add h12_int h3_int,
              integral_add h1_int h2_int, integral_const_mul, integral_const_mul,
              integral_const_mul, ← l1_norm_eq_integral_abs_stab]
    rw [Real.dist_eq]
    have hb1 : R * ((1 / ε) * |r| * (M + 1) * ‖H' τ‖) < η / 3 := by
      have h1 : R * ((1 / ε) * |r| * (M + 1) * ‖H' τ‖) ≤ C_r * |r| := by
        dsimp only [C_r]
        nlinarith [norm_nonneg (H' τ), show 0 ≤ R * ((1 / ε) * |r| * (M + 1)) by positivity]
      have h2 := mul_lt_mul_of_pos_left hdist_r hCr_pos
      have h3 : C_r * (η / (3 * C_r)) = η / 3 := by field_simp [hCr_pos.ne']
      linarith
    have hb2 : R * (2 * ∫ v, (if M < |(H' τ : VelSpace3 → ℝ) v| then
        |(H' τ : VelSpace3 → ℝ) v| else 0)) < η / 3 := by
      have := mul_lt_mul_of_pos_left htail (show 0 < 2 * R by positivity)
      have heq : 2 * R * (η / (6 * R)) = η / 3 := by field_simp [hR.ne']; ring
      linarith
    have hb3 : R * ((2 * (M + 1) + (1 / ε) * (M + 1) + 1) *
        ∫ v, |(E_r : VelSpace3 → ℝ) v|) < η / 3 := by
      have h1 : R * ((2 * (M + 1) + (1 / ε) * (M + 1) + 1) *
          ∫ v, |(E_r : VelSpace3 → ℝ) v|) = C_E * ∫ v, |(E_r : VelSpace3 → ℝ) v| := by
        dsimp only [C_E]; ring
      have h2 := mul_lt_mul_of_pos_left hE_lt hCE_pos
      have h3 : C_E * (η / (3 * C_E)) = η / 3 := by field_simp [hCE_pos.ne']
      linarith
    rw [mul_add, mul_add] at hle; linarith
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδt
    (hΨ_cont.mono fun x (hx : x ∈ Icc δ t) ↦ hδ.le.trans hx.1)
    hΨ_deriv
    ((hΨ'_cont.mono fun x (hx : x ∈ Icc δ t) ↦ hδ.le.trans hx.1).intervalIntegrable_of_Icc
      hδt)).symm

private lemma aestronglyMeasurable_integral_weight_mul_abs {W : VelSpace3 → ℝ}
    (hW_meas : Measurable W) (hW_nn : ∀ v, 0 ≤ W v)
    {u : ℝ → VelSpace3 → ℝ} (hu_cont : IsContWeightedVelL1 2 u)
    {δ T : ℝ} (hδ : 0 ≤ δ)
    (hu_int : ∀ τ ∈ Icc δ T, Integrable (fun v ↦ W v * |u τ v|)) :
    AEStronglyMeasurable (fun τ ↦ ∫ v, W v * |u τ v|) (volume.restrict (Icc δ T)) := by
  have hcont_k : ∀ k : ℕ, ContinuousOn (fun τ ↦ ∫ v, min (W v) (k : ℝ) * |u τ v|) (Ici 0) := by
    intro k τ₀ hτ₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hu_cont.2 τ₀ hτ₀)
      (ε / ((k : ℝ) + 1)) (by positivity)
    refine ⟨δ₁, hδ₁, fun τ hτ hdist ↦ ?_⟩
    have h1' := h1 hτ hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedVelL1Norm_nonneg 2 _)] at h1'
    have hi : ∀ r ≥ (0 : ℝ), Integrable (fun v ↦ min (W v) (k : ℝ) * |u r v|) := fun r hr ↦
      ((hu_cont.1 r hr).integrable zero_le_two).abs.bdd_mul
        (hW_meas.min measurable_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hW_nn v) (Nat.cast_nonneg k))]
          exact min_le_right _ _)
    have hle : |(∫ v, min (W v) (k : ℝ) * |u τ v|) - (∫ v, min (W v) (k : ℝ) * |u τ₀ v|)| ≤
        ((k : ℝ) + 1) * weightedVelL1Norm 2 (fun v ↦ u τ v - u τ₀ v) := by
      rw [← integral_sub (hi τ hτ) (hi τ₀ hτ₀), weightedVelL1Norm_def]
      calc |∫ v, (min (W v) (k : ℝ) * |u τ v| - min (W v) (k : ℝ) * |u τ₀ v|)|
          ≤ ∫ v, |min (W v) (k : ℝ) * |u τ v| - min (W v) (k : ℝ) * (|u τ₀ v|)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ v, ((k : ℝ) + 1) * (|u τ v - u τ₀ v| * velPolyWeight 2 v) := by
            refine integral_mono_ae ((hi τ hτ).sub (hi τ₀ hτ₀)).abs
              ((memWeightedVelL1_sub_stab (hu_cont.1 τ hτ)
                (hu_cont.1 τ₀ hτ₀)).integrable_abs.const_mul _)
              (Filter.Eventually.of_forall fun v ↦ ?_)
            dsimp only
            rw [← mul_sub, abs_mul, abs_of_nonneg (le_min (hW_nn v) (Nat.cast_nonneg k))]
            have h1w : 1 ≤ velPolyWeight 2 v := one_le_velPolyWeight zero_le_two v
            have hmin : min (W v) (k : ℝ) ≤ (k : ℝ) + 1 := (min_le_right _ _).trans (by linarith)
            have habs : |(|u τ v| - |u τ₀ v|)| ≤ |u τ v - u τ₀ v| := abs_abs_sub_abs_le _ _
            have hmul : |u τ v - u τ₀ v| ≤ |u τ v - u τ₀ v| * velPolyWeight 2 v :=
              le_mul_of_one_le_right (abs_nonneg _) h1w
            exact mul_le_mul hmin (habs.trans hmul) (abs_nonneg _) (by positivity)
        _ = ((k : ℝ) + 1) * ∫ v, |u τ v - u τ₀ v| * velPolyWeight 2 v := integral_const_mul _ _
    rw [Real.dist_eq]
    calc |(∫ v, min (W v) (k : ℝ) * |u τ v|) - (∫ v, min (W v) (k : ℝ) * |u τ₀ v|)|
        ≤ ((k : ℝ) + 1) * weightedVelL1Norm 2 (fun v ↦ u τ v - u τ₀ v) := hle
      _ < ((k : ℝ) + 1) * (ε / ((k : ℝ) + 1)) := mul_lt_mul_of_pos_left h1' (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦
    ((hcont_k k).mono fun x (hx : x ∈ Icc δ T) ↦ hδ.trans hx.1).aestronglyMeasurable
      measurableSet_Icc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  refine tendsto_integral_of_dominated_convergence (fun v ↦ W v * |u τ v|) (fun k ↦
    (hW_meas.min measurable_const).aestronglyMeasurable.mul
      ((hu_cont.1 τ (hδ.trans hτ.1)).integrable zero_le_two).abs.aestronglyMeasurable)
    (hu_int τ hτ) (fun k ↦ Filter.Eventually.of_forall fun v ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_min (hW_nn v) (Nat.cast_nonneg k))
        (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
    (Filter.Eventually.of_forall fun v ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_ge (W v)
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
  dsimp only
  have hle : W v ≤ (k : ℝ) := hN.trans (Nat.cast_le.mpr hk)
  rw [min_eq_left hle]

private lemma sigmaPostVel_swap_neg (v vStar σ : VelSpace3) :
    sigmaPostVel vStar v (-σ) = sigmaPostVelStar v vStar σ := by
  rw [sigmaPostVel_def, sigmaPostVelStar_def, add_comm vStar v, norm_sub_rev, smul_neg,
    ← sub_eq_add_neg]

private lemma velPolyWeight_add_mul (p q : ℝ) (v : VelSpace3) :
    velPolyWeight p v * velPolyWeight q v = velPolyWeight (p + q) v := by
  rw [velPolyWeight_def, velPolyWeight_def, velPolyWeight_def,
    ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖v‖ ^ 2)]
  congr 1; ring

private lemma weightedVelL1Norm_add_le_stab {p : ℝ} {u w : VelSpace3 → ℝ}
    (hu : MemWeightedVelL1 p u) (hw : MemWeightedVelL1 p w) :
    weightedVelL1Norm p (fun v ↦ u v + w v) ≤
      weightedVelL1Norm p u + weightedVelL1Norm p w := by
  rw [weightedVelL1Norm_def, weightedVelL1Norm_def, weightedVelL1Norm_def,
    ← integral_add hu.integrable_abs hw.integrable_abs]
  refine integral_mono_ae (memWeightedVelL1_add_stab hu hw).integrable_abs
    (hu.integrable_abs.add hw.integrable_abs) (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only; nlinarith [abs_add_le (u v) (w v), velPolyWeight_pos p v]

private lemma weightedVelL1Norm_sub_le_stab {p : ℝ} {u w : VelSpace3 → ℝ}
    (hu : MemWeightedVelL1 p u) (hw : MemWeightedVelL1 p w) :
    weightedVelL1Norm p (fun v ↦ u v - w v) ≤
      weightedVelL1Norm p u + weightedVelL1Norm p w := by
  rw [weightedVelL1Norm_def, weightedVelL1Norm_def, weightedVelL1Norm_def,
    ← integral_add hu.integrable_abs hw.integrable_abs]
  refine integral_mono_ae (memWeightedVelL1_sub_stab hu hw).integrable_abs
    (hu.integrable_abs.add hw.integrable_abs) (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only; nlinarith [abs_sub (u v) (w v), velPolyWeight_pos p v]

private lemma measurePreserving_exchange_triple :
    MeasurePreserving
      (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        ((z.1.2, z.1.1),
          (⟨-(z.2 : VelSpace3), by
            simpa only [mem_sphere_zero_iff_norm, norm_neg] using z.2.2⟩ :
            Metric.sphere (0 : VelSpace3) 1)))
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere)
      ((volume.prod volume).prod (volume : Measure VelSpace3).toSphere) := by
  let e : VelSpace3 ≃ₗᵢ[ℝ] VelSpace3 := LinearIsometryEquiv.neg ℝ
  have hfn : (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
        (⟨-(σ : VelSpace3), by
          simpa only [mem_sphere_zero_iff_norm, norm_neg] using σ.2⟩ :
          Metric.sphere (0 : VelSpace3) 1)) =
      Subtype.map e (fun x hx ↦ by
        rw [Metric.mem_sphere, dist_zero_right] at hx ⊢; rw [e.norm_map, hx]) := by
    funext σ; exact Subtype.ext rfl
  have hneg : MeasurePreserving
      (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
        (⟨-(σ : VelSpace3), by
          simpa only [mem_sphere_zero_iff_norm, norm_neg] using σ.2⟩ :
          Metric.sphere (0 : VelSpace3) 1))
      (volume : Measure VelSpace3).toSphere (volume : Measure VelSpace3).toSphere := by
    rw [hfn]
    refine ⟨e.continuous.measurable.subtype_map _, ?_⟩
    rw [e.map_toSphere, e.measurePreserving.map_eq]
  exact (Measure.measurePreserving_swap (μ := (volume : Measure VelSpace3))
    (ν := (volume : Measure VelSpace3))).prod hneg

private lemma cutoff_sign_pairing_le {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsCutoffHardPotentialKernel γ b) {u w : VelSpace3 → ℝ}
    (hu_nn : 0 ≤ᵐ[volume] u) (hw_nn : 0 ≤ᵐ[volume] w)
    {B : ℝ} (hu_mom : MemWeightedVelL1 (2 + γ) u) (hw_mom : MemWeightedVelL1 (2 + γ) w)
    (hu_le : weightedVelL1Norm (2 + γ) u ≤ B) (hw_le : weightedVelL1Norm (2 + γ) w ≤ B)
    {R : ℝ} (hR : 1 ≤ R) :
    ∫ v, (min (velPolyWeight 2 v) R * sgn0 (u v - w v)) *
        (cutoffCollisionOp γ b u u v - cutoffCollisionOp γ b w w v) ≤
      cutoffSphMass b *
        (weightedVelL1Norm 2 (fun v ↦ u v + w v) * weightedVelL1Norm 2 (fun v ↦ u v - w v) +
          (∫ v, |u v - w v|) * weightedVelL1Norm (2 + γ) (fun v ↦ u v + w v)) +
      cutoffSphMass b * (2 * B) *
        ∫ v, (if R < velPolyWeight 2 v then velPolyWeight (2 + γ) v else 0) * |u v - w v| := by
  have hγ0 : 0 < γ := hb.1
  have hγ1 : γ ≤ 1 := hb.2.1
  have hu2 : MemWeightedVelL1 2 u := hu_mom.of_le (by linarith)
  have hw2 : MemWeightedVelL1 2 w := hw_mom.of_le (by linarith)
  let h : VelSpace3 → ℝ := fun v ↦ u v - w v
  let S : VelSpace3 → ℝ := fun v ↦ u v + w v
  let wR : VelSpace3 → ℝ := fun v ↦ min (velPolyWeight 2 v) R
  let φ : VelSpace3 → ℝ := fun v ↦ wR v * sgn0 (h v)
  have hS_mom : MemWeightedVelL1 (2 + γ) S := memWeightedVelL1_add_stab hu_mom hw_mom
  have hh_mom : MemWeightedVelL1 (2 + γ) h := memWeightedVelL1_sub_stab hu_mom hw_mom
  have hS2 : MemWeightedVelL1 2 S := hS_mom.of_le (by linarith)
  have hh2 : MemWeightedVelL1 2 h := hh_mom.of_le (by linarith)
  have hφ_bdd : ∀ v, |φ v| ≤ R := fun v ↦ by
    dsimp only [φ, wR]
    rw [abs_mul, abs_of_nonneg (le_min (velPolyWeight_pos 2 v).le (by linarith))]
    have hsgn : |sgn0 (h v)| ≤ 1 := by dsimp only [sgn0]; split_ifs <;> norm_num
    exact (mul_le_of_le_one_right (le_min (velPolyWeight_pos 2 v).le (by linarith)) hsgn).trans
      (min_le_right _ _)
  have hφ_meas : AEStronglyMeasurable φ volume := by
    have hsgn_meas : Measurable sgn0 :=
      Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        (Measurable.ite (measurableSet_lt measurable_id measurable_const)
          measurable_const measurable_const)
    have hwR_meas : Measurable wR :=
      (continuous_velPolyWeight 2).measurable.min measurable_const
    exact hwR_meas.aestronglyMeasurable.mul
      ((hsgn_meas.comp_aemeasurable
        (hh2.integrable zero_le_two).aemeasurable).aestronglyMeasurable)
  set μ := ((volume : Measure VelSpace3).prod (volume : Measure VelSpace3)).prod
    (volume : Measure VelSpace3).toSphere
  have hQ_sub : ∫ v, φ v * (cutoffCollisionOp γ b u u v - cutoffCollisionOp γ b w w v) =
      (∫ v, φ v * cutoffCollisionOp γ b u u v) - ∫ v, φ v * cutoffCollisionOp γ b w w v := by
    have h1 := (integrable_cutoffCollisionOp hb hu2 hu2).bdd_mul hφ_meas
      (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hφ_bdd v)
    have h2 := (integrable_cutoffCollisionOp hb hw2 hw2).bdd_mul hφ_meas
      (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hφ_bdd v)
    rw [← integral_sub h1 h2]; congr 1; ext v; ring
  have htu := integrable_cutoff_triple_mul hb hu2 hu2 hφ_meas hφ_bdd
  have htw := integrable_cutoff_triple_mul hb hw2 hw2 hφ_meas hφ_bdd
  have hthS := integrable_cutoff_triple_mul hb hh2 hS2 hφ_meas hφ_bdd
  have htSh := integrable_cutoff_triple_mul hb hS2 hh2 hφ_meas hφ_bdd
  have hQ_symm : ∫ v, φ v * (cutoffCollisionOp γ b u u v - cutoffCollisionOp γ b w w v) =
      (1 / 2 : ℝ) *
        ((∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
          ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
            h z.1.1 * S z.1.2 * (φ (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) - φ z.1.1) ∂μ) +
        (∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
          ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
            S z.1.1 * h z.1.2 *
              (φ (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) - φ z.1.1) ∂μ)) := by
    rw [hQ_sub, integral_cutoffCollisionOp_mul_eq hb hu2 hu2 hφ_meas hφ_bdd,
      integral_cutoffCollisionOp_mul_eq hb hw2 hw2 hφ_meas hφ_bdd,
      ← integral_sub htu htw, ← integral_add hthS htSh, ← integral_const_mul]
    congr 1; ext z; dsimp only [h, S]; ring
  have hexch_int : Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
        h z.1.1 * S z.1.2 *
        (φ (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3)) - φ z.1.2)) μ := by
    have hcomp := measurePreserving_exchange_triple.integrable_comp_of_integrable htSh
    refine hcomp.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [norm_sub_rev, relVelDir_swap, inner_neg_neg, sigmaPostVel_swap_neg]
    ring
  have hexch_eq :
      (∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
        ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
          S z.1.1 * h z.1.2 * (φ (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) - φ z.1.1) ∂μ) =
      ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
        ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
          h z.1.1 * S z.1.2 *
          (φ (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3)) - φ z.1.2) ∂μ := by
    rw [← integral_monoSpecies_exchange_involution
      (F := fun v vStar σ ↦ ‖v - vStar‖ ^ γ * b ⟪relVelDir v vStar, σ⟫ *
        S v * h vStar * (φ (sigmaPostVel v vStar σ) - φ v))]
    congr 1; ext z
    rw [norm_sub_rev, relVelDir_swap, inner_neg_neg, sigmaPostVel_swap_neg]
    ring
  have hQ_comb : ∫ v, φ v * (cutoffCollisionOp γ b u u v - cutoffCollisionOp γ b w w v) =
      ∫ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1,
        (1 / 2 : ℝ) * (‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
          h z.1.1 * S z.1.2 *
          (φ (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) +
            φ (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3)) - φ z.1.1 - φ z.1.2)) ∂μ := by
    rw [hQ_symm, hexch_eq, ← integral_add hthS hexch_int, ← integral_const_mul]
    congr 1; ext z; ring
  have hcomb_int : Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      (1 / 2 : ℝ) * (‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
        h z.1.1 * S z.1.2 *
        (φ (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) +
          φ (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3)) - φ z.1.1 - φ z.1.2))) μ :=
    ((hthS.add hexch_int).const_mul (1 / 2)).congr
      (Filter.Eventually.of_forall fun z ↦ by dsimp only [Pi.add_apply]; ring)
  -- Upper bound functions for `integral_cutoff_sphere_prod`
  let p1 : VelSpace3 → ℝ := fun v ↦ |h v| * velPolyWeight 2 v
  let q1 : VelSpace3 → ℝ := fun v ↦ |S v| * velPolyWeight 2 v
  let p2 : VelSpace3 → ℝ := fun v ↦ |h v|
  let q2 : VelSpace3 → ℝ := fun v ↦ |S v| * velPolyWeight (2 + γ) v
  let p3 : VelSpace3 → ℝ := fun v ↦
    (if R < velPolyWeight 2 v then velPolyWeight (2 + γ) v else 0) * |h v|
  have hp1 : Integrable p1 := hh2.integrable_abs
  have hq1 : Integrable q1 := hS2.integrable_abs
  have hp2 : Integrable p2 := (hh2.integrable zero_le_two).abs
  have hq2 : Integrable q2 := hS_mom.integrable_abs
  have hp3 : Integrable p3 := by
    have hs : MeasurableSet {v : VelSpace3 | R < velPolyWeight 2 v} :=
      measurableSet_lt measurable_const (continuous_velPolyWeight 2).measurable
    have hm : AEStronglyMeasurable p3 volume :=
      (Measurable.ite hs (continuous_velPolyWeight (2 + γ)).measurable
        measurable_const).aestronglyMeasurable.mul hp2.aestronglyMeasurable
    refine hh_mom.integrable_abs.mono' hm (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only [p3]
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (velPolyWeight_pos _ v).le (abs_nonneg _)),
        mul_comm]
    · rw [zero_mul, Real.norm_eq_abs, abs_zero]
      exact mul_nonneg (abs_nonneg _) (velPolyWeight_pos _ v).le
  obtain ⟨hI1, hEq1⟩ := integral_cutoff_sphere_prod hb hp1 hq1
  obtain ⟨hI2, hEq2⟩ := integral_cutoff_sphere_prod hb hp2 hq2
  obtain ⟨hI3, hEq3⟩ := integral_cutoff_sphere_prod hb hp3 hq2
  have hS_nn : 0 ≤ᵐ[volume] S := by
    filter_upwards [hu_nn, hw_nn] with v huv hwv
    exact add_nonneg huv hwv
  have hS_nn_snd : ∀ᵐ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ∂μ,
      0 ≤ S z.1.2 :=
    QuasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst) hS_nn
  have hpt_ae : ∀ᵐ z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ∂μ,
      (1 / 2 : ℝ) * (‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
        h z.1.1 * S z.1.2 *
        (φ (sigmaPostVel z.1.1 z.1.2 (z.2 : VelSpace3)) +
          φ (sigmaPostVelStar z.1.1 z.1.2 (z.2 : VelSpace3)) - φ z.1.1 - φ z.1.2)) ≤
      (b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ * p1 z.1.1 * q1 z.1.2 +
        b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ * p2 z.1.1 * q2 z.1.2) +
        b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ * p3 z.1.1 * q2 z.1.2 := by
    filter_upwards [hS_nn_snd, ae_b_nonneg_triple hb] with z hSz hb_nn
    set v := z.1.1
    set vStar := z.1.2
    set σ : VelSpace3 := (z.2 : VelSpace3)
    have hσ1 : ‖σ‖ = 1 := mem_sphere_zero_iff_norm.mp z.2.2
    have hS_abs : S vStar = |S vStar| := (abs_of_nonneg hSz).symm
    have hφ_le_wR : ∀ x, |φ x| ≤ wR x := fun x ↦ by
      dsimp only [φ, wR]
      rw [abs_mul, abs_of_nonneg (le_min (velPolyWeight_pos 2 x).le (by linarith))]
      have hsgn : |sgn0 (h x)| ≤ 1 := by dsimp only [sgn0]; split_ifs <;> norm_num
      exact mul_le_of_le_one_right (le_min (velPolyWeight_pos 2 x).le (by linarith)) hsgn
    have hhφ_eq : h v * φ v = |h v| * wR v := by
      dsimp only [φ, sgn0]
      split_ifs with h1 h2
      · rw [abs_of_pos h1]; ring
      · rw [abs_of_neg h2]; ring
      · have h0 : h v = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        simp [h0]
    have hsign_step : h v * (φ (sigmaPostVel v vStar σ) +
        φ (sigmaPostVelStar v vStar σ) - φ v - φ vStar) ≤
        |h v| * (wR (sigmaPostVel v vStar σ) + wR (sigmaPostVelStar v vStar σ) -
          wR v + wR vStar) := by
      have habs_le : ∀ x, |h v * φ x| ≤ |h v| * wR x := fun x ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hφ_le_wR x) (abs_nonneg _)
      have h1 : h v * φ (sigmaPostVel v vStar σ) ≤ |h v| * wR (sigmaPostVel v vStar σ) :=
        (le_abs_self _).trans (habs_le _)
      have h2 : h v * φ (sigmaPostVelStar v vStar σ) ≤ |h v| * wR (sigmaPostVelStar v vStar σ) :=
        (le_abs_self _).trans (habs_le _)
      have h3 : -(h v * φ vStar) ≤ |h v| * wR vStar := (neg_le_abs _).trans (habs_le _)
      linarith [hhφ_eq]
    have hen : velPolyWeight 2 (sigmaPostVel v vStar σ) +
        velPolyWeight 2 (sigmaPostVelStar v vStar σ) =
        velPolyWeight 2 v + velPolyWeight 2 vStar := by
      rw [velPolyWeight_two, velPolyWeight_two, velPolyWeight_two, velPolyWeight_two]
      linarith [norm_sigmaPostVel_sq_add_sq_unit v vStar hσ1]
    have hwR_bound : wR (sigmaPostVel v vStar σ) + wR (sigmaPostVelStar v vStar σ) -
        wR v + wR vStar ≤
        2 * velPolyWeight 2 vStar +
          (if R < velPolyWeight 2 v then velPolyWeight 2 v else 0) := by
      have hle1 : wR (sigmaPostVel v vStar σ) ≤ velPolyWeight 2 (sigmaPostVel v vStar σ) :=
        min_le_left _ _
      have hle2 : wR (sigmaPostVelStar v vStar σ) ≤ velPolyWeight 2 (sigmaPostVelStar v vStar σ) :=
        min_le_left _ _
      have hle3 : wR vStar ≤ velPolyWeight 2 vStar := min_le_left _ _
      split_ifs with hRlt
      · have hwR_nn : 0 ≤ wR v := le_min (velPolyWeight_pos 2 v).le (by linarith)
        linarith
      · rw [add_zero]
        have hwR_eq : wR v = velPolyWeight 2 v := min_eq_left (not_lt.mp hRlt)
        linarith
    have hr_bound1 : ‖v - vStar‖ ^ γ * velPolyWeight 2 vStar ≤
        velPolyWeight 2 v * velPolyWeight 2 vStar + velPolyWeight (2 + γ) vStar := by
      have h1 := norm_sub_rpow_le_velPolyWeight_add hγ0 hγ1 v vStar
      have h2 := mul_le_mul_of_nonneg_right h1 (velPolyWeight_pos 2 vStar).le
      have h3 : velPolyWeight γ vStar * velPolyWeight 2 vStar = velPolyWeight (2 + γ) vStar := by
        rw [velPolyWeight_add_mul]; congr 1; ring
      linarith
    have hr_bound2 : ‖v - vStar‖ ^ γ *
        (if R < velPolyWeight 2 v then velPolyWeight 2 v else 0) ≤
        2 * (if R < velPolyWeight 2 v then velPolyWeight (2 + γ) v else 0) *
          velPolyWeight (2 + γ) vStar := by
      split_ifs with hRlt
      · have h1 : ‖v - vStar‖ ^ γ ≤ velPolyWeight 2 vStar + velPolyWeight γ v := by
          rw [norm_sub_rev]; exact norm_sub_rpow_le_velPolyWeight_add hγ0 hγ1 vStar v
        have h2 := mul_le_mul_of_nonneg_right h1 (velPolyWeight_pos 2 v).le
        have h3 : velPolyWeight γ v * velPolyWeight 2 v = velPolyWeight (2 + γ) v := by
          rw [velPolyWeight_add_mul]; congr 1; ring
        have h4 : velPolyWeight 2 v ≤ velPolyWeight (2 + γ) v :=
          velPolyWeight_mono (by linarith) v
        have h5 : velPolyWeight 2 vStar ≤ velPolyWeight (2 + γ) vStar :=
          velPolyWeight_mono (by linarith) vStar
        have h6 : 1 ≤ velPolyWeight (2 + γ) vStar := one_le_velPolyWeight (by linarith) vStar
        have h7 : velPolyWeight 2 vStar * velPolyWeight 2 v ≤
            velPolyWeight (2 + γ) v * velPolyWeight (2 + γ) vStar := by
          rw [mul_comm (velPolyWeight 2 vStar)]
          exact mul_le_mul h4 h5 (velPolyWeight_pos 2 vStar).le (velPolyWeight_pos _ v).le
        have h8 : velPolyWeight (2 + γ) v ≤
            velPolyWeight (2 + γ) v * velPolyWeight (2 + γ) vStar :=
          le_mul_of_one_le_right (velPolyWeight_pos _ v).le h6
        linarith
      · simp
    have hcoeff_nn : 0 ≤ (1 / 2 : ℝ) * (‖v - vStar‖ ^ γ * b ⟪relVelDir v vStar, σ⟫ * S vStar) := by
      have : 0 ≤ ‖v - vStar‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) γ
      positivity
    have hstep1 : (1 / 2 : ℝ) * (‖v - vStar‖ ^ γ * b ⟪relVelDir v vStar, σ⟫ *
        h v * S vStar * (φ (sigmaPostVel v vStar σ) + φ (sigmaPostVelStar v vStar σ) -
          φ v - φ vStar)) ≤
        (1 / 2 : ℝ) * (‖v - vStar‖ ^ γ * b ⟪relVelDir v vStar, σ⟫ * S vStar) *
          (|h v| * (2 * velPolyWeight 2 vStar +
            (if R < velPolyWeight 2 v then velPolyWeight 2 v else 0))) := by
      have heq : (1 / 2 : ℝ) * (‖v - vStar‖ ^ γ * b ⟪relVelDir v vStar, σ⟫ *
          h v * S vStar * (φ (sigmaPostVel v vStar σ) + φ (sigmaPostVelStar v vStar σ) -
            φ v - φ vStar)) =
          ((1 / 2 : ℝ) * (‖v - vStar‖ ^ γ * b ⟪relVelDir v vStar, σ⟫ * S vStar)) *
            (h v * (φ (sigmaPostVel v vStar σ) + φ (sigmaPostVelStar v vStar σ) -
              φ v - φ vStar)) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left
        (hsign_step.trans (mul_le_mul_of_nonneg_left hwR_bound (abs_nonneg _))) hcoeff_nn
    have hstep2 : (1 / 2 : ℝ) * (‖v - vStar‖ ^ γ * b ⟪relVelDir v vStar, σ⟫ * S vStar) *
        (|h v| * (2 * velPolyWeight 2 vStar +
          (if R < velPolyWeight 2 v then velPolyWeight 2 v else 0))) ≤
        (b ⟪relVelDir v vStar, σ⟫ * p1 v * q1 vStar +
          b ⟪relVelDir v vStar, σ⟫ * p2 v * q2 vStar) +
          b ⟪relVelDir v vStar, σ⟫ * p3 v * q2 vStar := by
      have hfactor : (1 / 2 : ℝ) * (‖v - vStar‖ ^ γ * b ⟪relVelDir v vStar, σ⟫ * S vStar) *
          (|h v| * (2 * velPolyWeight 2 vStar +
            (if R < velPolyWeight 2 v then velPolyWeight 2 v else 0))) =
          (b ⟪relVelDir v vStar, σ⟫ * |h v| * |S vStar|) *
            (‖v - vStar‖ ^ γ * velPolyWeight 2 vStar +
              (1 / 2 : ℝ) * (‖v - vStar‖ ^ γ *
                (if R < velPolyWeight 2 v then velPolyWeight 2 v else 0))) := by
        rw [← hS_abs]; ring
      have hrhs_fac : (b ⟪relVelDir v vStar, σ⟫ * p1 v * q1 vStar +
          b ⟪relVelDir v vStar, σ⟫ * p2 v * q2 vStar) +
          b ⟪relVelDir v vStar, σ⟫ * p3 v * q2 vStar =
          (b ⟪relVelDir v vStar, σ⟫ * |h v| * |S vStar|) *
            ((velPolyWeight 2 v * velPolyWeight 2 vStar + velPolyWeight (2 + γ) vStar) +
              (if R < velPolyWeight 2 v then velPolyWeight (2 + γ) v else 0) *
                velPolyWeight (2 + γ) vStar) := by
        dsimp only [p1, q1, p2, q2, p3]; ring
      rw [hfactor, hrhs_fac]
      exact mul_le_mul_of_nonneg_left (by linarith [hr_bound1, hr_bound2]) (by positivity)
    exact hstep1.trans hstep2
  have hI12 : Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ * p1 z.1.1 * q1 z.1.2 +
        b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ * p2 z.1.1 * q2 z.1.2) μ := hI1.add hI2
  have hI123 : Integrable (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
      (b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ * p1 z.1.1 * q1 z.1.2 +
        b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ * p2 z.1.1 * q2 z.1.2) +
        b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ * p3 z.1.1 * q2 z.1.2) μ := hI12.add hI3
  have hmono := integral_mono_ae hcomb_int hI123 hpt_ae
  rw [← hQ_comb, integral_add hI12 hI3, integral_add hI1 hI2, hEq1, hEq2, hEq3] at hmono
  have hS_norm_le : ∫ v, q2 v ≤ 2 * B := by
    have h1 : ∫ v, q2 v = weightedVelL1Norm (2 + γ) S := (weightedVelL1Norm_def (2 + γ) S).symm
    have h2 := weightedVelL1Norm_add_le_stab hu_mom hw_mom
    linarith
  have hp3_nn : 0 ≤ ∫ v, p3 v := integral_nonneg fun v ↦ by
    dsimp only [p3]; split_ifs
    · exact mul_nonneg (velPolyWeight_pos _ v).le (abs_nonneg _)
    · simp
  have htail_le : cutoffSphMass b * (∫ v, p3 v) * (∫ v, q2 v) ≤
      cutoffSphMass b * (2 * B) * ∫ v, p3 v := by
    have h1 := mul_le_mul_of_nonneg_left hS_norm_le (mul_nonneg (cutoffSphMass_nonneg hb) hp3_nn)
    linarith
  rw [(weightedVelL1Norm_def 2 h).symm, (weightedVelL1Norm_def 2 S).symm,
    (weightedVelL1Norm_def (2 + γ) S).symm] at hmono
  rw [(weightedVelL1Norm_def (2 + γ) S).symm] at htail_le
  dsimp only [h, S, p2, p3, φ, wR] at hmono htail_le
  linarith

private lemma isContWeightedVelL1_linear_stab {f g : ℝ → VelSpace3 → ℝ}
    (hf : IsContWeightedVelL1 2 f) (hg : IsContWeightedVelL1 2 g) (s : ℝ) (hs : |s| = 1) :
    IsContWeightedVelL1 2 (fun τ v ↦ f τ v + s * g τ v) := by
  have hmem : ∀ τ ≥ (0 : ℝ), MemWeightedVelL1 2 (fun v ↦ f τ v + s * g τ v) := fun τ hτ ↦ by
    rw [memWeightedVelL1_iff]
    refine (((memWeightedVelL1_iff 2 (f τ)).mp (hf.1 τ hτ)).add
      (((memWeightedVelL1_iff 2 (g τ)).mp (hg.1 τ hτ)).const_mul s)).congr
      (Filter.Eventually.of_forall fun v ↦ by dsimp only [Pi.add_apply]; ring)
  refine ⟨hmem, fun τ₀ hτ₀ ↦ ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hf.2 τ₀ hτ₀) (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hg.2 τ₀ hτ₀) (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun τ hτ hdist ↦ ?_⟩
  have h1' := h1 hτ (hdist.trans_le (min_le_left _ _))
  have h2' := h2 hτ (hdist.trans_le (min_le_right _ _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedVelL1Norm_nonneg 2 _)] at h1' h2' ⊢
  have hmf := memWeightedVelL1_sub_stab (hf.1 τ hτ) (hf.1 τ₀ hτ₀)
  have hmg := memWeightedVelL1_sub_stab (hg.1 τ hτ) (hg.1 τ₀ hτ₀)
  have hm := memWeightedVelL1_sub_stab (hmem τ hτ) (hmem τ₀ hτ₀)
  have htri : weightedVelL1Norm 2 (fun v ↦ (f τ v + s * g τ v) - (f τ₀ v + s * g τ₀ v)) ≤
      weightedVelL1Norm 2 (fun v ↦ f τ v - f τ₀ v) +
        weightedVelL1Norm 2 (fun v ↦ g τ v - g τ₀ v) := by
    rw [weightedVelL1Norm_def, weightedVelL1Norm_def, weightedVelL1Norm_def,
      ← integral_add hmf.integrable_abs hmg.integrable_abs]
    refine integral_mono_ae hm.integrable_abs (hmf.integrable_abs.add hmg.integrable_abs)
      (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only
    have hre : (f τ v + s * g τ v) - (f τ₀ v + s * g τ₀ v) =
        (f τ v - f τ₀ v) + s * (g τ v - g τ₀ v) := by ring
    have habs : |(f τ v - f τ₀ v) + s * (g τ v - g τ₀ v)| ≤
        |f τ v - f τ₀ v| + |g τ v - g τ₀ v| := by
      calc |(f τ v - f τ₀ v) + s * (g τ v - g τ₀ v)|
          ≤ |f τ v - f τ₀ v| + |s * (g τ v - g τ₀ v)| := abs_add_le _ _
        _ = |f τ v - f τ₀ v| + |g τ v - g τ₀ v| := by rw [abs_mul, hs, one_mul]
    rw [hre]; nlinarith [velPolyWeight_pos 2 v]
  linarith

private lemma tailWeight_measurable (γ : ℝ) (m : ℕ) :
    Measurable (fun v : VelSpace3 ↦
      if ((m : ℝ) + 1) < velPolyWeight 2 v then velPolyWeight (2 + γ) v else 0) :=
  Measurable.ite (measurableSet_lt measurable_const (continuous_velPolyWeight 2).measurable)
    (continuous_velPolyWeight (2 + γ)).measurable measurable_const

private lemma tailWeight_mul_abs_integrable_and_le {γ : ℝ} (hγ : 0 < γ) (m : ℕ)
    {u : VelSpace3 → ℝ} (hu : MemWeightedVelL1 (2 + γ) u) :
    Integrable (fun v ↦
        (if ((m : ℝ) + 1) < velPolyWeight 2 v then velPolyWeight (2 + γ) v else 0) * |u v|) ∧
      ∫ v, (if ((m : ℝ) + 1) < velPolyWeight 2 v then velPolyWeight (2 + γ) v else 0) * |u v| ≤
        weightedVelL1Norm (2 + γ) u := by
  have hint : Integrable (fun v ↦
      (if ((m : ℝ) + 1) < velPolyWeight 2 v then velPolyWeight (2 + γ) v else 0) * |u v|) := by
    refine hu.integrable_abs.mono'
      ((tailWeight_measurable γ m).aestronglyMeasurable.mul
        ((hu.integrable (by linarith)).abs.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun v ↦ ?_)
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (velPolyWeight_pos _ v).le (abs_nonneg _)),
        mul_comm]
    · rw [zero_mul, Real.norm_eq_abs, abs_zero]
      exact mul_nonneg (abs_nonneg _) (velPolyWeight_pos _ v).le
  refine ⟨hint, ?_⟩
  rw [weightedVelL1Norm_def]
  refine integral_mono_ae hint hu.integrable_abs (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  split_ifs
  · rw [mul_comm]
  · rw [zero_mul]; exact mul_nonneg (abs_nonneg _) (velPolyWeight_pos _ v).le

private lemma aestronglyMeasurable_weightedVelL1Norm_stab {p : ℝ} {u : ℝ → VelSpace3 → ℝ}
    (hu_cont : IsContWeightedVelL1 2 u) {δ t : ℝ} (hδ : 0 ≤ δ)
    (hu_mem : ∀ τ ∈ Icc δ t, MemWeightedVelL1 p (u τ)) :
    AEStronglyMeasurable (fun τ ↦ weightedVelL1Norm p (u τ)) (volume.restrict (Icc δ t)) :=
  (aestronglyMeasurable_integral_weight_mul_abs (continuous_velPolyWeight p).measurable
    (fun v ↦ (velPolyWeight_pos p v).le) hu_cont hδ (fun τ hτ ↦
      (hu_mem τ hτ).integrable_abs.congr (Filter.Eventually.of_forall fun v ↦ mul_comm _ _))).congr
    (Filter.Eventually.of_forall fun τ ↦ by
      dsimp only; rw [weightedVelL1Norm_def]; congr 1; ext v; ring)

/-- **Weighted $L^1_2$ sign-stability inequality on positive-time intervals**: if
$f, g \in C([0, \infty); L^1_2(\mathbb{R}^3))$ are two nonnegative weak solutions with cutoff
hard-potential kernel $(\gamma, b)$ and identical initial datum $f_0 \in L^1_2(\mathbb{R}^3)$, and
their $L^1_{2 + \gamma}$ norms are uniformly bounded by $B \ge 0$ on $[\delta, T]$ ($0 < \delta \le
T$), then for every $t \in [\delta, T]$,
$$\|f(t) - g(t)\|_{L^1_2} - \|f(\delta) - g(\delta)\|_{L^1_2}
  \le 2 C_b \int_\delta^t \Bigl(\|f(\tau) + g(\tau)\|_{L^1_2}\|f(\tau) - g(\tau)\|_{L^1_2}
    + \|f(\tau) - g(\tau)\|_{L^1}\|f(\tau) + g(\tau)\|_{L^1_{2 + \gamma}}\Bigr)\,d\tau.$$ -/
theorem weightedVelL1Norm_two_sub_le_cutoff {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsCutoffHardPotentialKernel γ b) {f₀ : VelSpace3 → ℝ}
    (hf₀ : MemWeightedVelL1 2 f₀) {f g : ℝ → VelSpace3 → ℝ}
    (hf_nn : ∀ t ≥ (0 : ℝ), 0 ≤ᵐ[volume] f t)
    (hg_nn : ∀ t ≥ (0 : ℝ), 0 ≤ᵐ[volume] g t)
    (hf_cont : IsContWeightedVelL1 2 f)
    (hg_cont : IsContWeightedVelL1 2 g)
    (hf_sol : IsWeakHomogBoltzmannSol (sigmaFactorizedKernel γ b) f₀ f)
    (hg_sol : IsWeakHomogBoltzmannSol (sigmaFactorizedKernel γ b) f₀ g)
    {δ T B : ℝ} (hδ : 0 < δ) (_hδT : δ ≤ T) (hB : 0 ≤ B)
    (hf_mom : ∀ τ ∈ Icc δ T, MemWeightedVelL1 (2 + γ) (f τ) ∧ weightedVelL1Norm (2 + γ) (f τ) ≤ B)
    (hg_mom : ∀ τ ∈ Icc δ T, MemWeightedVelL1 (2 + γ) (g τ) ∧ weightedVelL1Norm (2 + γ) (g τ) ≤ B)
    {t : ℝ} (ht_lo : δ ≤ t) (ht_hi : t ≤ T) :
    weightedVelL1Norm 2 (fun v ↦ f t v - g t v) - weightedVelL1Norm 2 (fun v ↦ f δ v - g δ v) ≤
      2 * cutoffSphMass b *
        ∫ τ in δ..t,
          (weightedVelL1Norm 2 (fun v ↦ f τ v + g τ v) *
              weightedVelL1Norm 2 (fun v ↦ f τ v - g τ v) +
            (∫ v, |f τ v - g τ v|) *
              weightedVelL1Norm (2 + γ) (fun v ↦ f τ v + g τ v)) := by
  obtain ⟨Ff, Gf, hFf_ae, hGf_ae, hGf_cont, _, hFf_deriv⟩ :=
    cutoff_mild_representation hb hf₀ hf_cont hf_sol
  obtain ⟨Fg, Gg, hFg_ae, hGg_ae, hGg_cont, _, hFg_deriv⟩ :=
    cutoff_mild_representation hb hf₀ hg_cont hg_sol
  let H : ℝ → Lp ℝ 1 (volume : Measure VelSpace3) := fun τ ↦ Ff τ - Fg τ
  let H' : ℝ → Lp ℝ 1 (volume : Measure VelSpace3) := fun τ ↦ Gf τ - Gg τ
  have hH'_cont : ContinuousOn H' (Ici 0) := hGf_cont.sub hGg_cont
  have hH_deriv : ∀ τ ≥ (0 : ℝ), HasDerivWithinAt H (H' τ) (Ici 0) τ := fun τ hτ ↦
    (hFf_deriv τ hτ).sub (hFg_deriv τ hτ)
  have hH_cont : ContinuousOn H (Ici 0) := fun τ hτ ↦ (hH_deriv τ hτ).continuousWithinAt
  have hH_ae : ∀ τ ≥ (0 : ℝ), (H τ : VelSpace3 → ℝ) =ᵐ[volume] fun v ↦ f τ v - g τ v :=
    fun τ hτ ↦ by
      filter_upwards [Lp.coeFn_sub (Ff τ) (Fg τ), hFf_ae τ hτ, hFg_ae τ hτ] with v hv1 hv2 hv3
      rw [hv1, Pi.sub_apply, hv2, hv3]
  have hH'_ae : ∀ τ ≥ (0 : ℝ), (H' τ : VelSpace3 → ℝ) =ᵐ[volume]
      fun v ↦ cutoffCollisionOp γ b (f τ) (f τ) v - cutoffCollisionOp γ b (g τ) (g τ) v :=
    fun τ hτ ↦ by
      filter_upwards [Lp.coeFn_sub (Gf τ) (Gg τ), hGf_ae τ hτ, hGg_ae τ hτ] with v hv1 hv2 hv3
      rw [hv1, Pi.sub_apply, hv2, hv3]
  have hfg_add_cont : IsContWeightedVelL1 2 (fun τ v ↦ f τ v + g τ v) := by
    simpa [one_mul] using isContWeightedVelL1_linear_stab hf_cont hg_cont 1 (by norm_num)
  have hfg_sub_cont : IsContWeightedVelL1 2 (fun τ v ↦ f τ v - g τ v) := by
    simpa [sub_eq_add_neg] using isContWeightedVelL1_linear_stab hf_cont hg_cont (-1) (by norm_num)
  let mainIntegrand : ℝ → ℝ := fun τ ↦
    weightedVelL1Norm 2 (fun v ↦ f τ v + g τ v) *
      weightedVelL1Norm 2 (fun v ↦ f τ v - g τ v) +
    (∫ v, |f τ v - g τ v|) *
      weightedVelL1Norm (2 + γ) (fun v ↦ f τ v + g τ v)
  have hmain_int : IntervalIntegrable mainIntegrand volume δ t := by
    have h_l12_S := aestronglyMeasurable_weightedVelL1Norm_stab (t := t) hfg_add_cont hδ.le
      (fun τ hτ ↦ hfg_add_cont.1 τ (hδ.le.trans hτ.1))
    have h_l12_h := aestronglyMeasurable_weightedVelL1Norm_stab (t := t) hfg_sub_cont hδ.le
      (fun τ hτ ↦ hfg_sub_cont.1 τ (hδ.le.trans hτ.1))
    have h_l1_h : AEStronglyMeasurable (fun τ ↦ ∫ v, |f τ v - g τ v|)
        (volume.restrict (Icc δ t)) :=
      (aestronglyMeasurable_integral_weight_mul_abs (measurable_const (a := (1 : ℝ)))
        (fun _ ↦ zero_le_one) hfg_sub_cont hδ.le (fun τ hτ ↦ by
          simpa using ((hfg_sub_cont.1 τ (hδ.le.trans hτ.1)).integrable zero_le_two).abs)).congr
        (Filter.Eventually.of_forall fun τ ↦ by simp only [one_mul])
    have h_l2g_S := aestronglyMeasurable_weightedVelL1Norm_stab (t := t) hfg_add_cont hδ.le
      (fun τ hτ ↦ memWeightedVelL1_add_stab (hf_mom τ ⟨hτ.1, hτ.2.trans ht_hi⟩).1
        (hg_mom τ ⟨hτ.1, hτ.2.trans ht_hi⟩).1)
    have h_on : IntegrableOn mainIntegrand (Icc δ t) volume := by
      refine (integrableOn_const (C := 8 * B ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
        ((h_l12_S.mul h_l12_h).add (h_l1_h.mul h_l2g_S)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      have hτT : τ ∈ Icc δ T := ⟨hτ.1, hτ.2.trans ht_hi⟩
      have hS_le : weightedVelL1Norm (2 + γ) (fun v ↦ f τ v + g τ v) ≤ 2 * B :=
        (weightedVelL1Norm_add_le_stab (hf_mom τ hτT).1 (hg_mom τ hτT).1).trans
          (by linarith [(hf_mom τ hτT).2, (hg_mom τ hτT).2])
      have hh_le : weightedVelL1Norm (2 + γ) (fun v ↦ f τ v - g τ v) ≤ 2 * B :=
        (weightedVelL1Norm_sub_le_stab (hf_mom τ hτT).1 (hg_mom τ hτT).1).trans
          (by linarith [(hf_mom τ hτT).2, (hg_mom τ hτT).2])
      have hS2_le : weightedVelL1Norm 2 (fun v ↦ f τ v + g τ v) ≤ 2 * B :=
        (weightedVelL1Norm_le_of_le (by linarith [hb.1])
          (memWeightedVelL1_add_stab (hf_mom τ hτT).1 (hg_mom τ hτT).1)).trans hS_le
      have hh2_le : weightedVelL1Norm 2 (fun v ↦ f τ v - g τ v) ≤ 2 * B :=
        (weightedVelL1Norm_le_of_le (by linarith [hb.1])
          (memWeightedVelL1_sub_stab (hf_mom τ hτT).1 (hg_mom τ hτT).1)).trans hh_le
      have hh0_le : (∫ v, |f τ v - g τ v|) ≤ 2 * B :=
        (integral_mono_ae
          ((hfg_sub_cont.1 τ (hδ.le.trans hτ.1)).integrable zero_le_two).abs
          (hfg_sub_cont.1 τ (hδ.le.trans hτ.1)).integrable_abs
          (Filter.Eventually.of_forall fun v ↦
            le_mul_of_one_le_right (abs_nonneg _) (one_le_velPolyWeight zero_le_two v))).trans
          (by rwa [← weightedVelL1Norm_def])
      have hnn : 0 ≤ mainIntegrand τ := add_nonneg
        (mul_nonneg (weightedVelL1Norm_nonneg 2 _) (weightedVelL1Norm_nonneg 2 _))
        (mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (weightedVelL1Norm_nonneg _ _))
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      dsimp only [mainIntegrand]
      have hp1 : weightedVelL1Norm 2 (fun v ↦ f τ v + g τ v) *
          weightedVelL1Norm 2 (fun v ↦ f τ v - g τ v) ≤ 4 * B ^ 2 := by
        nlinarith [weightedVelL1Norm_nonneg 2 (fun v ↦ f τ v + g τ v),
          weightedVelL1Norm_nonneg 2 (fun v ↦ f τ v - g τ v)]
      have hp2 : (∫ v, |f τ v - g τ v|) *
          weightedVelL1Norm (2 + γ) (fun v ↦ f τ v + g τ v) ≤ 4 * B ^ 2 := by
        have h0 : 0 ≤ ∫ v, |f τ v - g τ v| := integral_nonneg fun _ ↦ abs_nonneg _
        nlinarith [weightedVelL1Norm_nonneg (2 + γ) (fun v ↦ f τ v + g τ v)]
      linarith
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht_lo).mpr h_on
  let tailTerm : ℕ → ℝ → ℝ := fun m τ ↦
    cutoffSphMass b * (2 * B) *
      ∫ v, (if ((m : ℝ) + 1) < velPolyWeight 2 v then velPolyWeight (2 + γ) v else 0) *
        |f τ v - g τ v|
  have htail_bound : ∀ (m : ℕ) {τ : ℝ}, τ ∈ Icc δ T →
      0 ≤ tailTerm m τ ∧ tailTerm m τ ≤ cutoffSphMass b * (2 * B) * (2 * B) := fun m τ hτT ↦ by
    have hm := memWeightedVelL1_sub_stab (hf_mom τ hτT).1 (hg_mom τ hτT).1
    have h2B : 0 ≤ 2 * B := by linarith
    have hnn : 0 ≤ tailTerm m τ := mul_nonneg (mul_nonneg (cutoffSphMass_nonneg hb) h2B)
      (integral_nonneg fun v ↦ mul_nonneg (ite_nonneg (velPolyWeight_pos _ v).le le_rfl)
        (abs_nonneg _))
    have h1 := (tailWeight_mul_abs_integrable_and_le hb.1 m hm).2
    have h2 : weightedVelL1Norm (2 + γ) (fun v ↦ f τ v - g τ v) ≤ 2 * B :=
      (weightedVelL1Norm_sub_le_stab (hf_mom τ hτT).1 (hg_mom τ hτT).1).trans
        (by linarith [(hf_mom τ hτT).2, (hg_mom τ hτT).2])
    exact ⟨hnn, mul_le_mul_of_nonneg_left (h1.trans h2) (mul_nonneg (cutoffSphMass_nonneg hb) h2B)⟩
  have htail_int : ∀ m : ℕ, IntervalIntegrable (tailTerm m) volume δ t := fun m ↦ by
    have hasm := (aestronglyMeasurable_integral_weight_mul_abs (tailWeight_measurable γ m)
      (fun v ↦ ite_nonneg (velPolyWeight_pos _ v).le le_rfl)
      hfg_sub_cont hδ.le (fun τ hτ ↦
        (tailWeight_mul_abs_integrable_and_le hb.1 m
          (memWeightedVelL1_sub_stab (hf_mom τ ⟨hτ.1, hτ.2.trans ht_hi⟩).1
            (hg_mom τ ⟨hτ.1, hτ.2.trans ht_hi⟩).1)).1)).const_mul (cutoffSphMass b * (2 * B))
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht_lo).mpr <|
      (integrableOn_const (C := cutoffSphMass b * (2 * B) * (2 * B))
        (hs := measure_Icc_lt_top.ne)).mono' hasm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    obtain ⟨hnn, hle⟩ := htail_bound m ⟨hτ.1, hτ.2.trans ht_hi⟩
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hle
  have hstep_R : ∀ m : ℕ,
      (∫ v, min (velPolyWeight 2 v) ((m : ℝ) + 1) * |f t v - g t v|) -
        (∫ v, min (velPolyWeight 2 v) ((m : ℝ) + 1) * |f δ v - g δ v|) ≤
        cutoffSphMass b * (∫ τ in δ..t, mainIntegrand τ) + ∫ τ in δ..t, tailTerm m τ := by
    intro m
    set R : ℝ := (m : ℝ) + 1
    have hR1 : 1 ≤ R := by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hR0 : 0 < R := by linarith
    let wR : VelSpace3 → ℝ := fun v ↦ min (velPolyWeight 2 v) R
    have hwR_meas : Measurable wR := (continuous_velPolyWeight 2).measurable.min measurable_const
    have hwR_nn : ∀ v, 0 ≤ wR v := fun v ↦ le_min (velPolyWeight_pos 2 v).le hR0.le
    have hwR_le : ∀ v, wR v ≤ R := fun v ↦ min_le_right _ _
    let lhs_n : ℕ → ℝ := fun n ↦
      (∫ v, wR v * smoothAbs ((n : ℝ) + 1)⁻¹ ((H t : VelSpace3 → ℝ) v)) -
        (∫ v, wR v * smoothAbs ((n : ℝ) + 1)⁻¹ ((H δ : VelSpace3 → ℝ) v))
    let rhs_n : ℕ → ℝ := fun n ↦
      ∫ τ in δ..t, ∫ v, wR v * smoothSign ((n : ℝ) + 1)⁻¹ ((H τ : VelSpace3 → ℝ) v) *
        (H' τ : VelSpace3 → ℝ) v
    have heq_n : ∀ n : ℕ, lhs_n n = rhs_n n := fun n ↦
      smoothAbs_integral_eq_sub hwR_meas hR0 hwR_nn hwR_le (ε := ((n : ℝ) + 1)⁻¹) (by positivity)
        hH'_cont hH_deriv hδ ht_lo
    have hpt_sgn : ∀ (n : ℕ) (τ : ℝ) (v : VelSpace3),
        |wR v * smoothSign ((n : ℝ) + 1)⁻¹ ((H τ : VelSpace3 → ℝ) v) *
          (H' τ : VelSpace3 → ℝ) v| ≤ R * |(H' τ : VelSpace3 → ℝ) v| := fun n τ v ↦ by
      have hε : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      rw [abs_mul, abs_mul, abs_of_nonneg (hwR_nn v)]
      calc wR v * |smoothSign ((n : ℝ) + 1)⁻¹ ((H τ : VelSpace3 → ℝ) v)| *
            |(H' τ : VelSpace3 → ℝ) v|
          ≤ R * 1 * |(H' τ : VelSpace3 → ℝ) v| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hwR_le v) (abs_smoothSign_le_one hε _) (abs_nonneg _) hR0.le)
              (abs_nonneg _)
        _ = R * |(H' τ : VelSpace3 → ℝ) v| := by ring
    have hlhs_lim : Tendsto lhs_n atTop (𝓝
        ((∫ v, wR v * |f t v - g t v|) - ∫ v, wR v * |f δ v - g δ v|)) := by
      have hlim_at : ∀ r ≥ (0 : ℝ), Tendsto (fun n : ℕ ↦
          ∫ v, wR v * smoothAbs ((n : ℝ) + 1)⁻¹ ((H r : VelSpace3 → ℝ) v))
          atTop (𝓝 (∫ v, wR v * |f r v - g r v|)) := fun r hr ↦ by
        have hcongr : (∫ v, wR v * |f r v - g r v|) = ∫ v, wR v * |(H r : VelSpace3 → ℝ) v| :=
          integral_congr_ae ((hH_ae r hr).symm.mono fun v hv ↦ by dsimp only at hv ⊢; rw [hv])
        rw [hcongr]
        refine tendsto_integral_of_dominated_convergence (fun v ↦ R * |(H r : VelSpace3 → ℝ) v|)
          (fun n ↦ hwR_meas.aestronglyMeasurable.mul
            ((by unfold smoothAbs; fun_prop :
              Continuous (smoothAbs ((n : ℝ) + 1)⁻¹)).comp_aestronglyMeasurable
              (L1.integrable_coeFn (H r)).aestronglyMeasurable))
          ((L1.integrable_coeFn (H r)).abs.const_mul R)
          (fun n ↦ Filter.Eventually.of_forall fun v ↦ by
            have hε : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hwR_nn v) (smoothAbs_nonneg hε _))]
            exact mul_le_mul (hwR_le v) (smoothAbs_le_abs hε _) (smoothAbs_nonneg hε _) hR0.le)
          (Filter.Eventually.of_forall fun v ↦ ?_)
        have hε0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 : Tendsto (fun n : ℕ ↦ smoothAbs ((n : ℝ) + 1)⁻¹ ((H r : VelSpace3 → ℝ) v))
            atTop (𝓝 |(H r : VelSpace3 → ℝ) v|) := by
          rw [Metric.tendsto_atTop]; intro η hη
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hε0 η hη
          refine ⟨N, fun n hn ↦ ?_⟩
          have h := hN n hn
          rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
          rw [Real.dist_eq]; exact (abs_smoothAbs_sub_abs_le (by positivity) _).trans_lt h
        exact h1.const_mul (wR v)
      exact (hlim_at t (hδ.le.trans ht_lo)).sub (hlim_at δ hδ.le)
    have hcont_n : ∀ n : ℕ, ContinuousOn (fun τ ↦
        ∫ v, wR v * smoothSign ((n : ℝ) + 1)⁻¹ ((H τ : VelSpace3 → ℝ) v) *
          (H' τ : VelSpace3 → ℝ) v) (Ici 0) := fun n ↦
      continuousOn_smoothSign_integral hwR_meas hR0 hwR_nn hwR_le
        (ε := ((n : ℝ) + 1)⁻¹) (by positivity) hH_cont hH'_cont
    have hinner_lim : ∀ τ ∈ Ioc δ t, Tendsto (fun n : ℕ ↦
        ∫ v, wR v * smoothSign ((n : ℝ) + 1)⁻¹ ((H τ : VelSpace3 → ℝ) v) *
          (H' τ : VelSpace3 → ℝ) v)
        atTop (𝓝 (∫ v, wR v * sgn0 (f τ v - g τ v) *
          (cutoffCollisionOp γ b (f τ) (f τ) v - cutoffCollisionOp γ b (g τ) (g τ) v))) := by
      intro τ hτ
      have hτ0 : 0 ≤ τ := hδ.le.trans hτ.1.le
      have hcongr : (∫ v, wR v * sgn0 (f τ v - g τ v) *
          (cutoffCollisionOp γ b (f τ) (f τ) v - cutoffCollisionOp γ b (g τ) (g τ) v)) =
          ∫ v, wR v * sgn0 ((H τ : VelSpace3 → ℝ) v) * (H' τ : VelSpace3 → ℝ) v :=
        integral_congr_ae (by
          filter_upwards [hH_ae τ hτ0, hH'_ae τ hτ0] with v hv1 hv2; rw [hv1, hv2])
      rw [hcongr]
      exact tendsto_integral_of_dominated_convergence (fun v ↦ R * |(H' τ : VelSpace3 → ℝ) v|)
        (fun n ↦ (integrable_smoothSign_mul hwR_meas hR0 hwR_nn hwR_le
          (ε := ((n : ℝ) + 1)⁻¹) (by positivity) (H τ) (H' τ)).aestronglyMeasurable)
        ((L1.integrable_coeFn (H' τ)).abs.const_mul R)
        (fun n ↦ Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hpt_sgn n τ v)
        (Filter.Eventually.of_forall fun v ↦
          ((tendsto_smoothSign_sgn0 _).const_mul (wR v)).mul_const _)
    have hbound_n : ∀ (n : ℕ) (τ : ℝ),
        ‖∫ v, wR v * smoothSign ((n : ℝ) + 1)⁻¹ ((H τ : VelSpace3 → ℝ) v) *
          (H' τ : VelSpace3 → ℝ) v‖ ≤ R * ‖H' τ‖ := fun n τ ↦ by
      rw [Real.norm_eq_abs, l1_norm_eq_integral_abs_stab]
      have hi := integrable_smoothSign_mul hwR_meas hR0 hwR_nn hwR_le
        (ε := ((n : ℝ) + 1)⁻¹) (by positivity) (H τ) (H' τ)
      calc |∫ v, wR v * smoothSign ((n : ℝ) + 1)⁻¹ ((H τ : VelSpace3 → ℝ) v) *
              (H' τ : VelSpace3 → ℝ) v|
          ≤ ∫ v, |wR v * smoothSign ((n : ℝ) + 1)⁻¹ ((H τ : VelSpace3 → ℝ) v) *
              (H' τ : VelSpace3 → ℝ) v| := abs_integral_le_integral_abs
        _ ≤ ∫ v, R * |(H' τ : VelSpace3 → ℝ) v| :=
            integral_mono_ae hi.abs ((L1.integrable_coeFn (H' τ)).abs.const_mul R)
              (Filter.Eventually.of_forall fun v ↦ hpt_sgn n τ v)
        _ = R * ∫ v, |(H' τ : VelSpace3 → ℝ) v| := integral_const_mul _ _
    have hdom_int : IntegrableOn (fun τ ↦ R * ‖H' τ‖) (Ioc δ t) volume :=
      ((hH'_cont.mono fun x (hx : x ∈ Icc δ t) ↦ hδ.le.trans hx.1).norm.const_mul
        R).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hrhs_lim : Tendsto rhs_n atTop (𝓝 (∫ τ in δ..t,
        ∫ v, wR v * sgn0 (f τ v - g τ v) *
          (cutoffCollisionOp γ b (f τ) (f τ) v - cutoffCollisionOp γ b (g τ) (g τ) v))) := by
      simp_rw [rhs_n, intervalIntegral.integral_of_le ht_lo]
      exact tendsto_integral_of_dominated_convergence (fun τ ↦ R * ‖H' τ‖)
        (fun n ↦ ((hcont_n n).mono fun x (hx : x ∈ Ioc δ t) ↦
          hδ.le.trans hx.1.le).aestronglyMeasurable measurableSet_Ioc)
        hdom_int (fun n ↦ Filter.Eventually.of_forall fun τ ↦ hbound_n n τ)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ; exact hinner_lim τ hτ)
    have hlim_eq : (∫ v, wR v * |f t v - g t v|) - (∫ v, wR v * |f δ v - g δ v|) =
        ∫ τ in δ..t, ∫ v, wR v * sgn0 (f τ v - g τ v) *
          (cutoffCollisionOp γ b (f τ) (f τ) v - cutoffCollisionOp γ b (g τ) (g τ) v) :=
      tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun n ↦ (heq_n n).symm)
    rw [hlim_eq]
    have hlhs_int : IntervalIntegrable (fun τ ↦ ∫ v, wR v * sgn0 (f τ v - g τ v) *
        (cutoffCollisionOp γ b (f τ) (f τ) v - cutoffCollisionOp γ b (g τ) (g τ) v))
        volume δ t := by
      have h_asm : AEStronglyMeasurable (fun τ ↦ ∫ v, wR v * sgn0 (f τ v - g τ v) *
          (cutoffCollisionOp γ b (f τ) (f τ) v - cutoffCollisionOp γ b (g τ) (g τ) v))
          (volume.restrict (Ioc δ t)) :=
        aestronglyMeasurable_of_tendsto_ae atTop
          (fun n ↦ ((hcont_n n).mono fun x (hx : x ∈ Ioc δ t) ↦
            hδ.le.trans hx.1.le).aestronglyMeasurable measurableSet_Ioc)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ; exact hinner_lim τ hτ)
      refine ⟨hdom_int.mono' h_asm ?_, by simp [Set.Ioc_eq_empty_of_le ht_lo]⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      exact le_of_tendsto (hinner_lim τ hτ).norm (Filter.Eventually.of_forall fun n ↦ hbound_n n τ)
    have hmono := intervalIntegral.integral_mono_on ht_lo hlhs_int
      ((hmain_int.const_mul (cutoffSphMass b)).add (htail_int m))
      (fun τ hτ ↦ cutoff_sign_pairing_le hb (hf_nn τ (hδ.le.trans hτ.1))
        (hg_nn τ (hδ.le.trans hτ.1)) (hf_mom τ ⟨hτ.1, hτ.2.trans ht_hi⟩).1
        (hg_mom τ ⟨hτ.1, hτ.2.trans ht_hi⟩).1 (hf_mom τ ⟨hτ.1, hτ.2.trans ht_hi⟩).2
        (hg_mom τ ⟨hτ.1, hτ.2.trans ht_hi⟩).2 hR1)
    rwa [intervalIntegral.integral_add (hmain_int.const_mul (cutoffSphMass b)) (htail_int m),
      intervalIntegral.integral_const_mul] at hmono
  have hlhs_R_lim : Tendsto (fun m : ℕ ↦
      (∫ v, min (velPolyWeight 2 v) ((m : ℝ) + 1) * |f t v - g t v|) -
        (∫ v, min (velPolyWeight 2 v) ((m : ℝ) + 1) * |f δ v - g δ v|))
      atTop (𝓝 (weightedVelL1Norm 2 (fun v ↦ f t v - g t v) -
        weightedVelL1Norm 2 (fun v ↦ f δ v - g δ v))) := by
    have hlim_at : ∀ r ≥ (0 : ℝ), Tendsto (fun m : ℕ ↦
        ∫ v, min (velPolyWeight 2 v) ((m : ℝ) + 1) * |f r v - g r v|)
        atTop (𝓝 (weightedVelL1Norm 2 (fun v ↦ f r v - g r v))) := fun r hr ↦ by
      rw [weightedVelL1Norm_def,
        show (∫ v, |f r v - g r v| * velPolyWeight 2 v) =
          ∫ v, velPolyWeight 2 v * |f r v - g r v| by congr 1; ext v; ring]
      refine tendsto_integral_of_dominated_convergence
        (fun v ↦ velPolyWeight 2 v * |f r v - g r v|)
        (fun m ↦ ((continuous_velPolyWeight 2).measurable.min
          measurable_const).aestronglyMeasurable.mul
          ((hfg_sub_cont.1 r hr).integrable zero_le_two).abs.aestronglyMeasurable)
        ((hfg_sub_cont.1 r hr).integrable_abs.congr
          (Filter.Eventually.of_forall fun v ↦ mul_comm _ _))
        (fun m ↦ Filter.Eventually.of_forall fun v ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
            (le_min (velPolyWeight_pos 2 v).le (by positivity)) (abs_nonneg _))]
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
        (Filter.Eventually.of_forall fun v ↦ ?_)
      obtain ⟨N, hN⟩ := exists_nat_ge (velPolyWeight 2 v)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
      dsimp only
      have hle : velPolyWeight 2 v ≤ (m : ℝ) + 1 := by
        have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        linarith
      rw [min_eq_left hle]
    exact (hlim_at t (hδ.le.trans ht_lo)).sub (hlim_at δ hδ.le)
  have htail_lim : Tendsto (fun m : ℕ ↦ ∫ τ in δ..t, tailTerm m τ) atTop (𝓝 0) := by
    simp_rw [intervalIntegral.integral_of_le ht_lo]
    have hlim' : Tendsto (fun m : ℕ ↦ ∫ τ in Ioc δ t, tailTerm m τ) atTop
        (𝓝 (∫ _ in Ioc δ t, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun _ ↦ cutoffSphMass b * (2 * B) * (2 * B))
        (fun m ↦ ((htail_int m).1).aestronglyMeasurable)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (fun m ↦ ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        obtain ⟨hnn, hle⟩ := htail_bound m ⟨hτ.1.le, hτ.2.trans ht_hi⟩
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hle
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        have hτT : τ ∈ Icc δ T := ⟨hτ.1.le, hτ.2.trans ht_hi⟩
        have hm := memWeightedVelL1_sub_stab (hf_mom τ hτT).1 (hg_mom τ hτT).1
        have hinner0 : Tendsto (fun m : ℕ ↦
            ∫ v, (if ((m : ℝ) + 1) < velPolyWeight 2 v then velPolyWeight (2 + γ) v else 0) *
              |f τ v - g τ v|) atTop (𝓝 (∫ _ : VelSpace3, (0 : ℝ))) := by
          refine tendsto_integral_of_dominated_convergence
            (fun v ↦ |f τ v - g τ v| * velPolyWeight (2 + γ) v)
            (fun m ↦ (tailWeight_mul_abs_integrable_and_le hb.1 m hm).1.aestronglyMeasurable)
            hm.integrable_abs (fun m ↦ Filter.Eventually.of_forall fun v ↦ ?_)
            (Filter.Eventually.of_forall fun v ↦ ?_)
          · split_ifs
            · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (velPolyWeight_pos _ v).le
                (abs_nonneg _)), mul_comm]
            · rw [zero_mul, Real.norm_eq_abs, abs_zero]
              exact mul_nonneg (abs_nonneg _) (velPolyWeight_pos _ v).le
          · obtain ⟨N, hN⟩ := exists_nat_ge (velPolyWeight 2 v)
            refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun m hm' ↦ ?_⟩)
            dsimp only
            have hle : velPolyWeight 2 v ≤ (m : ℝ) + 1 := by
              have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm'; linarith
            rw [ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr hle hlt).elim, zero_mul]
        rw [integral_zero] at hinner0
        simpa [tailTerm] using hinner0.const_mul (cutoffSphMass b * (2 * B))
    rwa [integral_zero] at hlim'
  have hrhs_R_lim : Tendsto (fun m : ℕ ↦
      cutoffSphMass b * (∫ τ in δ..t, mainIntegrand τ) + ∫ τ in δ..t, tailTerm m τ)
      atTop (𝓝 (cutoffSphMass b * ∫ τ in δ..t, mainIntegrand τ)) := by
    simpa [add_zero] using (tendsto_const_nhds.add htail_lim)
  have hle_final :=
    le_of_tendsto_of_tendsto hlhs_R_lim hrhs_R_lim (Filter.Eventually.of_forall hstep_R)
  have hint_nn : 0 ≤ ∫ τ in δ..t, mainIntegrand τ :=
    intervalIntegral.integral_nonneg ht_lo fun τ _ ↦
      add_nonneg (mul_nonneg (weightedVelL1Norm_nonneg 2 _) (weightedVelL1Norm_nonneg 2 _))
        (mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (weightedVelL1Norm_nonneg _ _))
  nlinarith [cutoffSphMass_nonneg hb]

end PaperLib.Analysis.PDE.HomogeneousBoltzmann
