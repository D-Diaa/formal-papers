module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Nevanlinna.PoissonJensen
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Cartan-Type Circle Minimum-Modulus Lower Bounds for Entire Functions

This module proves a one-dimensional radial logarithmic-distance integral estimate and uses it,
together with Jensen's inequality and the Poisson--Jensen formula, to establish a Cartan-type
circle minimum-modulus lower bound for entire functions normalized at the origin.

## Main declarations

* `Complex.intervalIntegral_posLog_div_abs_sub_le`: uniform upper bound for the radial integral of
  `max 0 (Real.log (8 * R / |r - a|))` over `((1 - κ) * R, R)`.
* `Complex.exists_mem_Ioo_avoid_sum_posLog_le`: existence of a radius `r₀ ∈ Set.Ioo ((1 - κ) * R) R`
  avoiding the moduli of a finite point set `S` while keeping the weighted logarithmic-distance sum
  bounded by `2 * (Real.log (8 / κ) + 1)` times the total weight.
* `Complex.circleMinModulusConst`, `Complex.circleMinModulusConst_def`: universal radial constant
  `5 / 2 + 2 * (Real.log (8 / κ) + 1) / Real.log 2`.
* `Complex.exists_sphere_norm_ge_of_differentiable`: Cartan-type circle minimum-modulus theorem for
  entire functions `f` with `f 0 = 1` and `‖f w‖ ≤ M` on `closedBall 0 (8 * R)`.
* `Complex.exists_sphere_norm_ge_of_norm_le_exp`: exponential-bound specialization giving
  `Real.exp (-(circleMinModulusConst κ) * B) ≤ ‖f z‖` on `‖z‖ = r₀` together with
  `8 * R ≤ (8 / (1 - κ)) * r₀`.
* `Complex.exists_sphere_norm_ge_one_sub`, `Complex.sphere_norm_ge_one_sub_three_halves`,
  `Complex.exists_sphere_norm_ge_cexp`, `Complex.exists_zero_on_sphere_mem_Ioo_one_sub_div_two`:
  concrete non-vacuity and sharpness witnesses showing why a radius choice inside
  `Set.Ioo ((1 - κ) * R) R` is required.
-/

public section

open Filter MeasureTheory Metric Real Set
open scoped Interval ComplexConjugate

namespace Complex

/-! ### Section 1: 1D Radial Log-Distance Integral Average Bound -/

private lemma intervalIntegrable_posLog_div_abs {R : ℝ} (hR : 0 < R) (c d : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ max 0 (Real.log (8 * R / |u|))) volume c d := by
  have hmer : MeromorphicOn (fun u : ℝ ↦ (8 * R) / u) [[c, d]] := fun u _ ↦
    (MeromorphicAt.const (8 * R) u).div (MeromorphicAt.id u)
  convert hmer.intervalIntegrable_posLog_norm using 1
  ext u
  simp [Real.norm_eq_abs, abs_of_pos hR, Real.posLog_apply]

private lemma intervalIntegrable_posLog_div_abs_sub {R : ℝ} (hR : 0 < R) (a c d : ℝ) :
    IntervalIntegrable (fun r : ℝ ↦ max 0 (Real.log (8 * R / |r - a|))) volume c d := by
  convert (intervalIntegrable_posLog_div_abs hR (c - a) (d - a)).comp_sub_right a using 1
  · ring
  · ring

private lemma integral_posLog_div_abs_zero_to_mul {R κ : ℝ}
    (hR : 0 < R) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    ∫ u in (0 : ℝ)..(κ * R), max 0 (Real.log (8 * R / |u|)) =
      (κ * R) * (Real.log (8 / κ) + 1) := by
  have hL_pos : 0 < κ * R := mul_pos hκ0 hR
  have hL_lt : κ * R < 8 * R := by nlinarith
  have hcongr : EqOn (fun u : ℝ ↦ max 0 (Real.log (8 * R / |u|)))
      (fun u : ℝ ↦ Real.log (8 * R) - Real.log u) (Ioo 0 (κ * R)) := by
    intro u hu
    dsimp only
    have hu_pos : 0 < u := hu.1
    have hu_lt : u < 8 * R := hu.2.trans hL_lt
    have hge1 : 1 ≤ 8 * R / u := (one_le_div hu_pos).mpr hu_lt.le
    rw [abs_of_pos hu_pos, max_eq_right (Real.log_nonneg hge1),
      Real.log_div (by positivity) hu_pos.ne']
  calc ∫ u in (0 : ℝ)..(κ * R), max 0 (Real.log (8 * R / |u|))
      = ∫ u in (0 : ℝ)..(κ * R), (Real.log (8 * R) - Real.log u) := by
        refine intervalIntegral.integral_congr_uIoo ?_
        rwa [uIoo_of_le hL_pos.le]
    _ = (∫ _ in (0 : ℝ)..(κ * R), Real.log (8 * R)) -
          ∫ u in (0 : ℝ)..(κ * R), Real.log u :=
        intervalIntegral.integral_sub intervalIntegrable_const
          intervalIntegral.intervalIntegrable_log'
    _ = (κ * R) * Real.log (8 * R) - ((κ * R) * Real.log (κ * R) - (κ * R)) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, integral_log]
        simp
    _ = (κ * R) * (Real.log (8 * R) - Real.log (κ * R) + 1) := by ring
    _ = (κ * R) * (Real.log (8 / κ) + 1) := by
        rw [← Real.log_div (by positivity) hL_pos.ne']
        have hdiv : 8 * R / (κ * R) = 8 / κ := by
          field_simp [hR.ne', hκ0.ne']
        rw [hdiv]

private lemma integral_posLog_div_abs_shift_le {R L s : ℝ}
    (hR : 0 < R) (hL : 0 ≤ L) (hs : 0 ≤ s) :
    ∫ u in s..(s + L), max 0 (Real.log (8 * R / |u|)) ≤
      ∫ u in (0 : ℝ)..L, max 0 (Real.log (8 * R / |u|)) := by
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ max 0 (Real.log (8 * R / |s + u|)))
      volume 0 L := by
    convert (intervalIntegrable_posLog_div_abs hR s (s + L)).comp_add_left s using 1
    · ring
    · ring
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ max 0 (Real.log (8 * R / |u|))) volume 0 L :=
    intervalIntegrable_posLog_div_abs hR 0 L
  have hshift : ∫ u in s..(s + L), max 0 (Real.log (8 * R / |u|)) =
      ∫ u in (0 : ℝ)..L, max 0 (Real.log (8 * R / |s + u|)) := by
    simpa [add_zero] using
      (intervalIntegral.integral_comp_add_left
        (fun u : ℝ ↦ max 0 (Real.log (8 * R / |u|))) s (a := 0) (b := L)).symm
  rw [hshift]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hL hint1 hint2 fun u hu ↦ ?_
  have hu_pos : 0 < u := hu.1
  have hsu_pos : 0 < s + u := by linarith
  have hdiv_le : 8 * R / |s + u| ≤ 8 * R / |u| := by
    rw [abs_of_pos hu_pos, abs_of_pos hsu_pos]
    exact div_le_div_of_nonneg_left (by positivity) hu_pos (by linarith)
  exact max_le_max_left 0 (Real.log_le_log (div_pos (by positivity) (by positivity)) hdiv_le)

private lemma integral_posLog_div_abs_le_two_mul {R κ c d : ℝ}
    (hR : 0 < R) (hκ0 : 0 < κ) (hcd : d - c = κ * R) :
    ∫ u in c..d, max 0 (Real.log (8 * R / |u|)) ≤
      2 * ∫ u in (0 : ℝ)..(κ * R), max 0 (Real.log (8 * R / |u|)) := by
  let L := κ * R
  let g : ℝ → ℝ := fun u ↦ max 0 (Real.log (8 * R / |u|))
  have hL_pos : 0 < L := mul_pos hκ0 hR
  have hg_nonneg : ∀ u : ℝ, 0 ≤ g u := fun u ↦ le_max_left 0 _
  have hg_even : ∀ u : ℝ, g (-u) = g u := fun u ↦ by simp only [g, abs_neg]
  have h0L_nonneg : 0 ≤ ∫ u in (0 : ℝ)..L, g u :=
    intervalIntegral.integral_nonneg_of_forall hL_pos.le hg_nonneg
  have hd_eq : d = c + L := by linarith [show L = κ * R from rfl]
  rcases le_or_gt 0 c with hc | hc
  · rw [hd_eq]
    exact (integral_posLog_div_abs_shift_le hR hL_pos.le hc).trans (by linarith)
  · rcases le_or_gt d 0 with hd | hd
    · have hneg_c : -c = -d + L := by linarith
      have hsym : ∫ u in c..d, g u = ∫ u in (-d)..(-c), g u := by
        calc ∫ u in c..d, g u
            = ∫ u in c..d, g (-u) := by simp_rw [hg_even]
          _ = ∫ u in (-d)..(-c), g u := intervalIntegral.integral_comp_neg g
      rw [hsym, hneg_c]
      exact (integral_posLog_div_abs_shift_le hR hL_pos.le (neg_nonneg.mpr hd)).trans (by linarith)
    · have hcL : -c ≤ L := by linarith
      have hdL : d ≤ L := by linarith
      have hsplit : ∫ u in c..d, g u = (∫ u in c..0, g u) + ∫ u in (0 : ℝ)..d, g u :=
        (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_posLog_div_abs hR c 0)
          (intervalIntegrable_posLog_div_abs hR 0 d)).symm
      have hleft : ∫ u in c..0, g u ≤ ∫ u in (0 : ℝ)..L, g u := by
        have hsym : ∫ u in c..0, g u = ∫ u in (0 : ℝ)..(-c), g u := by
          calc ∫ u in c..0, g u
              = ∫ u in c..0, g (-u) := by simp_rw [hg_even]
            _ = ∫ u in (0 : ℝ)..(-c), g u := by
                simp [intervalIntegral.integral_comp_neg g (a := c) (b := 0)]
        rw [hsym]
        exact intervalIntegral.integral_mono_interval le_rfl (neg_nonneg.mpr hc.le) hcL
          (ae_of_all _ hg_nonneg) (intervalIntegrable_posLog_div_abs hR 0 L)
      have hright : ∫ u in (0 : ℝ)..d, g u ≤ ∫ u in (0 : ℝ)..L, g u :=
        intervalIntegral.integral_mono_interval le_rfl hd.le hdL
          (ae_of_all _ hg_nonneg) (intervalIntegrable_posLog_div_abs hR 0 L)
      rw [hsplit]
      exact (add_le_add hleft hright).trans_eq (two_mul _).symm

/-- Uniform radial integral upper bound for `r ↦ max 0 (Real.log (8 * R / |r - a|))` over the
annular interval `(1 - κ) * R .. R`. -/
theorem intervalIntegral_posLog_div_abs_sub_le {R κ : ℝ} (hR : 0 < R) (hκ0 : 0 < κ)
    (hκ1 : κ < 1) (a : ℝ) :
    ∫ r in (1 - κ) * R..R, max 0 (Real.log (8 * R / |r - a|)) ≤
      (κ * R) * (2 * (Real.log (8 / κ) + 1)) := by
  have hshift : ∫ r in (1 - κ) * R..R, max 0 (Real.log (8 * R / |r - a|)) =
      ∫ u in ((1 - κ) * R - a)..(R - a), max 0 (Real.log (8 * R / |u|)) :=
    intervalIntegral.integral_comp_sub_right
      (fun u : ℝ ↦ max 0 (Real.log (8 * R / |u|))) a
  have hdiff : (R - a) - ((1 - κ) * R - a) = κ * R := by ring
  rw [hshift]
  have hle := integral_posLog_div_abs_le_two_mul hR hκ0 hdiff
  rw [integral_posLog_div_abs_zero_to_mul hR hκ0 hκ1] at hle
  linarith

/-- Given a finite point set `S : Finset ℂ`, nonnegative integer weights `m : ℂ → ℕ`, and
`0 < R`, `0 < κ < 1`, there exists a radius `r₀ ∈ Set.Ioo ((1 - κ) * R) R` avoiding all moduli
`‖a‖` (`a ∈ S`) such that the weighted radial log-distance sum at `r₀` is bounded by
`2 * (Real.log (8 / κ) + 1)` times the total weight. -/
theorem exists_mem_Ioo_avoid_sum_posLog_le (S : Finset ℂ) (m : ℂ → ℕ)
    {R κ : ℝ} (hR : 0 < R) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    ∃ r₀ ∈ Set.Ioo ((1 - κ) * R) R, (∀ a ∈ S, r₀ ≠ ‖a‖) ∧
      ∑ a ∈ S, (m a : ℝ) * max 0 (Real.log (8 * R / |r₀ - ‖a‖|)) ≤
        (2 * (Real.log (8 / κ) + 1)) * ∑ a ∈ S, (m a : ℝ) := by
  let r₁ : ℝ := (1 - κ) * R
  let F : ℝ → ℝ := fun r ↦ ∑ a ∈ S, (m a : ℝ) * max 0 (Real.log (8 * R / |r - ‖a‖|))
  let B : ℝ := (2 * (Real.log (8 / κ) + 1)) * ∑ a ∈ S, (m a : ℝ)
  have hr₁ : r₁ < R := by
    dsimp [r₁]
    nlinarith
  have hterm_int : ∀ a ∈ S, IntervalIntegrable
      (fun r : ℝ ↦ (m a : ℝ) * max 0 (Real.log (8 * R / |r - ‖a‖|))) volume r₁ R :=
    fun a _ ↦ (intervalIntegrable_posLog_div_abs_sub hR ‖a‖ r₁ R).const_mul (m a : ℝ)
  have hF_int : IntervalIntegrable F volume r₁ R := by
    convert IntervalIntegrable.sum S hterm_int using 1
    ext r
    simp [F]
  have hInt_F_le : ∫ r in r₁..R, F r ≤ ∫ _ in r₁..R, B := by
    calc ∫ r in r₁..R, F r
        = ∑ a ∈ S, ∫ r in r₁..R, (m a : ℝ) * max 0 (Real.log (8 * R / |r - ‖a‖|)) :=
          intervalIntegral.integral_finsetSum hterm_int
      _ = ∑ a ∈ S, (m a : ℝ) * ∫ r in r₁..R, max 0 (Real.log (8 * R / |r - ‖a‖|)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          exact intervalIntegral.integral_const_mul _ _
      _ ≤ ∑ a ∈ S, (m a : ℝ) * ((κ * R) * (2 * (Real.log (8 / κ) + 1))) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (intervalIntegral_posLog_div_abs_sub_le hR hκ0 hκ1 ‖a‖) (Nat.cast_nonneg _)
      _ = (R - r₁) * B := by
          rw [← Finset.sum_mul]
          dsimp [r₁, B]
          ring
      _ = ∫ _ in r₁..R, B := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
  by_contra! hcontra
  let N : Set ℝ := {R} ∪ ((fun a : ℂ ↦ ‖a‖) '' (S : Set ℂ))
  have hN_fin : N.Finite := (Set.finite_singleton R).union (S.finite_toSet.image _)
  have hN_null : volume N = 0 := hN_fin.measure_zero volume
  have hN_compl_ae : ∀ᵐ r ∂(volume.restrict (Ioc r₁ R)), r ∉ N :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hN_null)
  have hlt_pt : ∀ r ∈ Ioc r₁ R \ N, B < F r := by
    intro r ⟨hrIoc, hrN⟩
    have hrIoo : r ∈ Ioo r₁ R := ⟨hrIoc.1, lt_of_le_of_ne hrIoc.2 fun hR_eq ↦ hrN (Or.inl hR_eq)⟩
    have hravoid : ∀ a ∈ S, r ≠ ‖a‖ := fun a ha hnorm ↦ hrN (Or.inr ⟨a, ha, hnorm.symm⟩)
    exact hcontra r hrIoo hravoid
  have hle : (fun _ ↦ B) ≤ᵐ[volume.restrict (Ioc r₁ R)] F := by
    refine (hN_compl_ae.and (ae_restrict_mem measurableSet_Ioc)).mono fun r ⟨hrN, hrIoc⟩ ↦ ?_
    exact (hlt_pt r ⟨hrIoc, hrN⟩).le
  have hlt : (volume.restrict (Ioc r₁ R)) {r | B < F r} ≠ 0 := by
    intro hzero
    have hsub : Ioc r₁ R \ N ⊆ {r | B < F r} := fun r hr ↦ hlt_pt r hr
    have hnull1 : (volume.restrict (Ioc r₁ R)) (Ioc r₁ R \ N) = 0 :=
      measure_mono_null hsub hzero
    have hmeas : MeasurableSet (Ioc r₁ R \ N) :=
      measurableSet_Ioc.diff hN_fin.measurableSet
    rw [Measure.restrict_apply hmeas, Set.inter_eq_left.mpr Set.sdiff_subset,
      measure_sdiff_null hN_null, Real.volume_Ioc] at hnull1
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hr₁)).ne' hnull1
  have hInt_lt : (∫ _ in r₁..R, B) < ∫ r in r₁..R, F r :=
    intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
      hr₁.le intervalIntegrable_const hF_int hle hlt
  linarith

/-! ### Section 2: Cartan-Type Circle Minimum-Modulus Theorem -/

/-- Universal radial constant appearing in Cartan's circle minimum-modulus lower bound on the
annular interval `((1 - κ) * R, R)`. -/
noncomputable def circleMinModulusConst (κ : ℝ) : ℝ :=
  5 / 2 + 2 * (Real.log (8 / κ) + 1) / Real.log 2

/-- Definitional formula for `Complex.circleMinModulusConst`. -/
theorem circleMinModulusConst_def (κ : ℝ) :
    circleMinModulusConst κ = 5 / 2 + 2 * (Real.log (8 / κ) + 1) / Real.log 2 := by
  rw [circleMinModulusConst]

private lemma circleAverage_log_norm_nonneg {f : ℂ → ℂ} {R₁ : ℝ}
    (hR₁ : 0 < R₁) (hf_an : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) R₁)) (hf0 : f 0 = 1) :
    0 ≤ circleAverage (fun ζ ↦ Real.log ‖f ζ‖) 0 R₁ := by
  have hf_an' : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) |R₁|) := by rwa [abs_of_pos hR₁]
  have hf0_ne : f 0 ≠ 0 := by simp [hf0]
  rw [hf_an'.circleAverage_log_norm hf0_ne]
  have hlog0 : Real.log ‖f 0‖ = 0 := by simp [hf0]
  rw [hlog0, add_zero]
  refine finsum_nonneg fun u ↦ ?_
  by_cases hu : u ∈ closedBall (0 : ℂ) |R₁|
  · by_cases hu0 : u = 0
    · simp [hu0]
    · have hu_pos : 0 < ‖0 - u‖ := by
        rw [zero_sub, norm_neg, norm_pos_iff]
        exact hu0
      have hu_le : ‖0 - u‖ ≤ R₁ := by
        simpa [mem_closedBall, dist_zero_right, abs_of_pos hR₁] using hu
      have hge1 : 1 ≤ R₁ * ‖0 - u‖⁻¹ := by
        rw [← div_eq_mul_inv]
        exact (one_le_div hu_pos).mpr hu_le
      have hdiv_nn : 0 ≤ (MeromorphicOn.divisor f (closedBall (0 : ℂ) |R₁|) u : ℝ) :=
        Int.cast_nonneg (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf_an' u)
      exact mul_nonneg hdiv_nn (Real.log_nonneg hge1)
  · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]

private lemma planarPoissonIntegral_log_norm_ge {f : ℂ → ℂ} {R R₁ M : ℝ} {z : ℂ}
    (hR : 0 < R) (hR₁_gt : 3 * R < R₁) (hM : 1 ≤ M) (hz_lt : ‖z‖ < R)
    (hf_an : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) R₁)) (hf0 : f 0 = 1)
    (hbound : ∀ ζ ∈ sphere (0 : ℂ) R₁, f ζ ≠ 0 ∧ ‖f ζ‖ ≤ M) :
    -(5 / 2 : ℝ) * Real.log M ≤
      TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R₁ z := by
  have hR₁_pos : 0 < R₁ := by linarith
  have hz_ball : z ∈ ball (0 : ℂ) |R₁| := by
    rw [mem_ball_zero_iff, abs_of_pos hR₁_pos]
    linarith
  have hg_int : CircleIntegrable (fun ζ ↦ Real.log ‖f ζ‖) 0 R₁ :=
    (hf_an.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm_of_nonneg
      hR₁_pos.le
  have hsub := TauCeti.planarPoissonIntegral_sub_const hg_int hz_ball (Real.log M)
  have hK_cont : ContinuousOn (poissonKernel 0 z) (sphere (0 : ℂ) |R₁|) :=
    TauCeti.continuousOn_poissonKernel (Set.disjoint_right.mp sphere_disjoint_ball hz_ball)
  have hdiff_int : CircleIntegrable (fun ζ ↦ Real.log ‖f ζ‖ - Real.log M) 0 R₁ :=
    hg_int.sub (circleIntegrable_const _ _ _)
  have hLHS_int : CircleIntegrable (fun ζ ↦ 2 * (Real.log ‖f ζ‖ - Real.log M)) 0 R₁ :=
    hdiff_int.const_mul 2
  have hRHS_int : CircleIntegrable (fun ζ ↦ poissonKernel 0 z ζ * (Real.log ‖f ζ‖ - Real.log M))
      0 R₁ := by
    convert hdiff_int.continuousOn_smul hK_cont using 1
  have hpt : ∀ ζ ∈ sphere (0 : ℂ) |R₁|,
      2 * (Real.log ‖f ζ‖ - Real.log M) ≤
        poissonKernel 0 z ζ * (Real.log ‖f ζ‖ - Real.log M) := by
    intro ζ hζ
    have hζ' : ζ ∈ sphere (0 : ℂ) R₁ := by rwa [abs_of_pos hR₁_pos] at hζ
    have hζ_norm : ‖ζ‖ = R₁ := by simpa [mem_sphere, dist_zero_right] using hζ'
    obtain ⟨hfζ_ne, hfζ_le⟩ := hbound ζ hζ'
    have hlog_le : Real.log ‖f ζ‖ - Real.log M ≤ 0 :=
      sub_nonpos.mpr (Real.log_le_log (norm_pos_iff.mpr hfζ_ne) hfζ_le)
    have hdist_ge : R₁ - ‖z‖ ≤ ‖ζ - z‖ := by
      have hrev := norm_sub_norm_le ζ z
      rw [hζ_norm] at hrev
      exact hrev
    have hdist_pos : 0 < R₁ - ‖z‖ := by linarith
    have hK_le : poissonKernel 0 z ζ ≤ 2 := by
      rw [poissonKernel_def, sub_zero, sub_zero, hζ_norm]
      have hnum_nn : 0 ≤ R₁ ^ 2 - ‖z‖ ^ 2 := by
        nlinarith [norm_nonneg z]
      have h1 : (R₁ ^ 2 - ‖z‖ ^ 2) / ‖ζ - z‖ ^ 2 ≤ (R₁ ^ 2 - ‖z‖ ^ 2) / (R₁ - ‖z‖) ^ 2 :=
        div_le_div_of_nonneg_left hnum_nn (sq_pos_of_pos hdist_pos)
          (sq_le_sq' (by linarith [norm_nonneg (ζ - z)]) hdist_ge)
      have h2 : (R₁ ^ 2 - ‖z‖ ^ 2) / (R₁ - ‖z‖) ^ 2 = (R₁ + ‖z‖) / (R₁ - ‖z‖) := by
        have hne : R₁ - ‖z‖ ≠ 0 := hdist_pos.ne'
        field_simp [hne]
        ring
      have h3 : (R₁ + ‖z‖) / (R₁ - ‖z‖) ≤ 2 := by
        rw [div_le_iff₀ hdist_pos]
        linarith
      exact h1.trans (h2.le.trans h3)
    exact mul_le_mul_of_nonpos_right hK_le hlog_le
  have havg_mono := circleAverage_mono hLHS_int hRHS_int hpt
  have hLHS_eq : circleAverage (fun ζ ↦ 2 * (Real.log ‖f ζ‖ - Real.log M)) 0 R₁ =
      2 * (circleAverage (fun ζ ↦ Real.log ‖f ζ‖) 0 R₁ - Real.log M) := by
    rw [show (fun ζ ↦ 2 * (Real.log ‖f ζ‖ - Real.log M)) =
        (fun ζ ↦ (2 : ℝ) • (Real.log ‖f ζ‖ - Real.log M)) from rfl,
      circleAverage_fun_smul, smul_eq_mul,
      circleAverage_fun_sub hg_int (circleIntegrable_const _ _ _),
      circleAverage_const]
  rw [hLHS_eq, ← hsub] at havg_mono
  have hca_nn := circleAverage_log_norm_nonneg hR₁_pos hf_an hf0
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM
  linarith

private lemma neg_log_norm_blaschkeFactor_le {R R₁ : ℝ} {a z : ℂ}
    (hR : 0 < R) (hR₁_gt : R ≤ R₁) (hR₁_lt : R₁ < 4 * R) (ha : ‖a‖ < R₁)
    (hz : ‖z‖ < R) (hne : ‖z‖ ≠ ‖a‖) :
    -Real.log ‖ValueDistribution.blaschkeFactor R₁ a z‖ ≤
      max 0 (Real.log (8 * R / |‖z‖ - ‖a‖|)) := by
  have hR₁_pos : 0 < R₁ := hR.trans_le hR₁_gt
  have hz_le : ‖z‖ ≤ R₁ := hz.le.trans hR₁_gt
  have hden_ne : (R₁ : ℂ) ^ 2 - starRingEnd ℂ a * z ≠ 0 :=
    ValueDistribution.denom_blaschkeFactor_ne_zero hR₁_pos ha hz_le
  have hza : z ≠ a := fun h ↦ hne (congrArg norm h)
  have hza_pos : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
  have hden_pos : 0 < ‖(R₁ : ℂ) ^ 2 - starRingEnd ℂ a * z‖ := norm_pos_iff.mpr hden_ne
  have hnum_pos : 0 < R₁ * ‖z - a‖ := mul_pos hR₁_pos hza_pos
  have hnorm_bf : ‖ValueDistribution.blaschkeFactor R₁ a z‖ =
      (R₁ * ‖z - a‖) / ‖(R₁ : ℂ) ^ 2 - starRingEnd ℂ a * z‖ := by
    rw [ValueDistribution.blaschkeFactor_def, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR₁_pos.le]
  have hden_le : ‖(R₁ : ℂ) ^ 2 - starRingEnd ℂ a * z‖ ≤ 2 * R₁ ^ 2 := by
    calc ‖(R₁ : ℂ) ^ 2 - starRingEnd ℂ a * z‖
        ≤ ‖(R₁ : ℂ) ^ 2‖ + ‖starRingEnd ℂ a * z‖ := norm_sub_le _ _
      _ = R₁ ^ 2 + ‖a‖ * ‖z‖ := by
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR₁_pos.le, norm_mul,
            Complex.norm_conj]
      _ ≤ R₁ ^ 2 + R₁ * R₁ := by gcongr
      _ = 2 * R₁ ^ 2 := by ring
  have hdiff_pos : 0 < |‖z‖ - ‖a‖| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hdiff_le : |‖z‖ - ‖a‖| ≤ ‖z - a‖ := abs_norm_sub_norm_le z a
  have hratio_le : ‖(R₁ : ℂ) ^ 2 - starRingEnd ℂ a * z‖ / (R₁ * ‖z - a‖) ≤
      8 * R / |‖z‖ - ‖a‖| := by
    calc ‖(R₁ : ℂ) ^ 2 - starRingEnd ℂ a * z‖ / (R₁ * ‖z - a‖)
        ≤ (2 * R₁ ^ 2) / (R₁ * ‖z - a‖) := div_le_div_of_nonneg_right hden_le hnum_pos.le
      _ = (2 * R₁) / ‖z - a‖ := by
          have hR₁_ne : R₁ ≠ 0 := hR₁_pos.ne'
          field_simp [hR₁_ne]
      _ ≤ (8 * R) / |‖z‖ - ‖a‖| := div_le_div₀ (by positivity) (by linarith) hdiff_pos hdiff_le
  rw [hnorm_bf, ← Real.log_inv, inv_div]
  exact (Real.log_le_log (div_pos hden_pos hnum_pos) hratio_le).trans (le_max_right _ _)

/-- **Cartan-type circle minimum-modulus theorem**: if `f : ℂ → ℂ` is entire with `f 0 = 1` and
satisfies `‖f w‖ ≤ M` (`1 ≤ M`) on `Metric.closedBall (0 : ℂ) (8 * R)`, then for any `0 < κ < 1`
there exists a radius `r₀ ∈ Set.Ioo ((1 - κ) * R) R` such that on the circle `‖z‖ = r₀`, `f z ≠ 0`
and `Real.exp (-(circleMinModulusConst κ) * Real.log M) ≤ ‖f z‖`. -/
theorem exists_sphere_norm_ge_of_differentiable {f : ℂ → ℂ} {R κ M : ℝ}
    (hf : Differentiable ℂ f) (hf0 : f 0 = 1)
    (hR : 0 < R) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hM : 1 ≤ M)
    (hbound : ∀ w ∈ Metric.closedBall (0 : ℂ) (8 * R), ‖f w‖ ≤ M) :
    ∃ r₀ ∈ Set.Ioo ((1 - κ) * R) R,
      ∀ z : ℂ, ‖z‖ = r₀ →
        f z ≠ 0 ∧ Real.exp (-(circleMinModulusConst κ) * Real.log M) ≤ ‖f z‖ := by
  have hf_an : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  have hf_mer : Meromorphic f := fun z ↦ (hf_an z (mem_univ z)).meromorphicAt
  have hntop : ∀ u : ℂ, meromorphicOrderAt f u ≠ ⊤ := by
    have h0_ne_top : meromorphicOrderAt f 0 ≠ ⊤ := by
      have h0_zero : meromorphicOrderAt f 0 = 0 :=
        (hf_an 0 (mem_univ 0)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (by simp [hf0])
      simp [h0_zero]
    intro u
    exact (hf_mer.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall_mem
      isConnected_univ).mp ⟨0, mem_univ 0, h0_ne_top⟩ u (mem_univ u)
  obtain ⟨R₁, hR₁_Ioo, hR₁_sph_univ⟩ :=
    ValueDistribution.exists_radius_no_divisor_on_sphere hf_mer
      (by positivity : 0 < 3 * R) (by linarith : 3 * R < 4 * R)
  have hR₁_pos : 0 < R₁ := by linarith [hR₁_Ioo.1]
  have hR₁_gt : 3 * R < R₁ := hR₁_Ioo.1
  have hR₁_lt : R₁ < 4 * R := hR₁_Ioo.2
  let D := MeromorphicOn.divisor f (closedBall (0 : ℂ) R₁)
  have hsph : ∀ ζ ∈ sphere (0 : ℂ) R₁, D ζ = 0 := by
    intro ζ hζ
    have hζ_cb : ζ ∈ closedBall (0 : ℂ) R₁ := sphere_subset_closedBall hζ
    rw [MeromorphicOn.divisor_apply hf_mer.meromorphicOn hζ_cb,
      ← MeromorphicOn.divisor_apply hf_mer.meromorphicOn (mem_univ ζ)]
    exact hR₁_sph_univ ζ hζ
  have hD_fin : D.support.Finite := D.finiteSupport (isCompact_closedBall 0 R₁)
  let S : Finset ℂ := hD_fin.toFinset
  let m : ℂ → ℕ := fun a ↦ (D a).toNat
  have hf_an_cb : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) R₁) := hf_an.mono (subset_univ _)
  have hD_nonneg : ∀ a : ℂ, 0 ≤ D a := fun a ↦ MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf_an_cb a
  have hm_cast : ∀ a : ℂ, (m a : ℝ) = (D a : ℝ) := fun a ↦ by
    dsimp [m]
    exact_mod_cast Int.toNat_of_nonneg (hD_nonneg a)
  have hS_lt : ∀ a ∈ S, ‖a‖ < R₁ := by
    intro a ha
    have ha_supp : a ∈ D.support := hD_fin.mem_toFinset.mp ha
    have ha_cb : a ∈ closedBall (0 : ℂ) R₁ := D.supportWithinDomain ha_supp
    have ha_le : ‖a‖ ≤ R₁ := by simpa [mem_closedBall, dist_zero_right] using ha_cb
    refine lt_of_le_of_ne ha_le fun heq ↦ ha_supp ?_
    exact hsph a (by simpa [mem_sphere, dist_zero_right] using heq)
  have hsum_div_le : ∑ a ∈ S, (m a : ℝ) ≤ Real.log M / Real.log 2 := by
    have hf_an_big : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) |8 * R|) := hf_an.mono (subset_univ _)
    have hsum_le := AnalyticOnNhd.sum_divisor_le (c := (0 : ℂ)) (r := R₁) (R := 8 * R) (M := M)
      (by rwa [abs_of_pos hR₁_pos])
      (by rw [abs_of_pos hR₁_pos, abs_of_pos (by positivity : 0 < 8 * R)]; linarith)
      hM hf_an_big (by simp [hf0]) (fun w hw ↦ hbound w (by
        rw [abs_of_pos (by positivity : 0 < 8 * R)] at hw
        exact sphere_subset_closedBall hw))
    rw [abs_of_pos hR₁_pos] at hsum_le
    have hLHS : ∑ a ∈ S, (m a : ℝ) = ((∑ᶠ u, D u : ℤ) : ℝ) := by
      rw [finsum_eq_sum_of_support_subset _ (fun u hu ↦ hD_fin.mem_toFinset.mpr hu)]
      push_cast
      refine Finset.sum_congr rfl fun a _ ↦ hm_cast a
    have hLHS_le : ((∑ᶠ u, D u : ℤ) : ℝ) ≤ Real.log (M / ‖f 0‖) / Real.log ((8 * R) / R₁) :=
      hsum_le
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hratio_gt : 2 < 8 * R / R₁ := by
      rw [lt_div_iff₀ hR₁_pos]
      linarith
    have hlog_gt : Real.log 2 < Real.log (8 * R / R₁) := Real.log_lt_log (by norm_num) hratio_gt
    have hf0_norm : Real.log (M / ‖f 0‖) = Real.log M := by simp [hf0]
    rw [hLHS]
    calc ((∑ᶠ u, D u : ℤ) : ℝ)
        ≤ Real.log M / Real.log (8 * R / R₁) := by rwa [← hf0_norm]
      _ ≤ Real.log M / Real.log 2 :=
          div_le_div_of_nonneg_left (Real.log_nonneg hM) hlog2_pos hlog_gt.le
  obtain ⟨r₀, hr₀_Ioo, hr₀_avoid, hr₀_sum⟩ :=
    exists_mem_Ioo_avoid_sum_posLog_le S m hR hκ0 hκ1
  have hcoeff_nn : 0 ≤ 2 * (Real.log (8 / κ) + 1) := by
    have hlog_pos : 0 < Real.log (8 / κ) :=
      Real.log_pos ((one_lt_div hκ0).mpr (by linarith))
    linarith
  have hblaschke_bound :
      ∑ a ∈ S, (m a : ℝ) * max 0 (Real.log (8 * R / |r₀ - ‖a‖|)) ≤
        (2 * (Real.log (8 / κ) + 1) / Real.log 2) * Real.log M := by
    calc ∑ a ∈ S, (m a : ℝ) * max 0 (Real.log (8 * R / |r₀ - ‖a‖|))
        ≤ (2 * (Real.log (8 / κ) + 1)) * ∑ a ∈ S, (m a : ℝ) := hr₀_sum
      _ ≤ (2 * (Real.log (8 / κ) + 1)) * (Real.log M / Real.log 2) :=
          mul_le_mul_of_nonneg_left hsum_div_le hcoeff_nn
      _ = (2 * (Real.log (8 / κ) + 1) / Real.log 2) * Real.log M := by ring
  refine ⟨r₀, hr₀_Ioo, fun z hz_norm ↦ ?_⟩
  have hz_lt_R : ‖z‖ < R := hz_norm.symm ▸ hr₀_Ioo.2
  have hz_ball : z ∈ ball (0 : ℂ) R₁ := by
    rw [mem_ball_zero_iff]
    linarith
  have hfz_an : AnalyticAt ℂ f z := hf.analyticAt z
  have hfz_ne : f z ≠ 0 := by
    intro hfz0
    have hDz_ne : D z ≠ 0 := by
      rw [MeromorphicOn.divisor_apply hf_mer.meromorphicOn (ball_subset_closedBall hz_ball)]
      intro h0
      have hord_zero : meromorphicOrderAt f z = 0 :=
        WithTop.untop₀_eq_zero.mp h0 |>.resolve_right (hntop z)
      exact ((hfz_an.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff).mp hord_zero) hfz0
    have hz_mem_S : z ∈ S := hD_fin.mem_toFinset.mpr hDz_ne
    exact hr₀_avoid z hz_mem_S hz_norm.symm
  refine ⟨hfz_ne, ?_⟩
  have hpj := ValueDistribution.poisson_jensen_formula hR₁_pos hf_mer.meromorphicOn
    (fun u _ ↦ hntop u) hsph hz_ball hfz_an hfz_ne
  have hsph_bound : ∀ ζ ∈ sphere (0 : ℂ) R₁, f ζ ≠ 0 ∧ ‖f ζ‖ ≤ M := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = R₁ := by simpa [mem_sphere, dist_zero_right] using hζ
    have hζ_big : ζ ∈ closedBall (0 : ℂ) (8 * R) := by
      rw [mem_closedBall, dist_zero_right, hζ_norm]
      linarith
    have hζ_ne : f ζ ≠ 0 := by
      have hDζ : D ζ = 0 := hsph ζ hζ
      rw [MeromorphicOn.divisor_apply hf_mer.meromorphicOn (sphere_subset_closedBall hζ)] at hDζ
      have hord_zero : meromorphicOrderAt f ζ = 0 :=
        WithTop.untop₀_eq_zero.mp hDζ |>.resolve_right (hntop ζ)
      exact (hf_an ζ (mem_univ ζ)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp hord_zero
    exact ⟨hζ_ne, hbound ζ hζ_big⟩
  have hpoisson_ge :=
    planarPoissonIntegral_log_norm_ge hR hR₁_gt hM hz_lt_R hf_an_cb hf0 hsph_bound
  have hsum_eq :
      ∑ᶠ a ∈ ball (0 : ℂ) R₁, (D a : ℝ) * Real.log ‖ValueDistribution.blaschkeFactor R₁ a z‖ =
        ∑ a ∈ S, (m a : ℝ) * Real.log ‖ValueDistribution.blaschkeFactor R₁ a z‖ := by
    have h1 : ∑ᶠ a ∈ ball (0 : ℂ) R₁, (D a : ℝ) *
          Real.log ‖ValueDistribution.blaschkeFactor R₁ a z‖ =
        ∑ a ∈ S, (D a : ℝ) * Real.log ‖ValueDistribution.blaschkeFactor R₁ a z‖ :=
      finsum_mem_eq_sum_of_subset _ (fun a ha ↦ by
        simp only [mem_inter_iff, Function.mem_support, mul_ne_zero_iff, Int.cast_ne_zero] at ha
        exact hD_fin.mem_toFinset.mpr ha.2.1)
        (fun a ha ↦ mem_ball_zero_iff.mpr (hS_lt a ha))
    rw [h1]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hm_cast a]
  have hblaschke_ge :
      -((2 * (Real.log (8 / κ) + 1) / Real.log 2) * Real.log M) ≤
        ∑ a ∈ S, (m a : ℝ) * Real.log ‖ValueDistribution.blaschkeFactor R₁ a z‖ := by
    have hterm_le : ∀ a ∈ S,
        -( (m a : ℝ) * max 0 (Real.log (8 * R / |r₀ - ‖a‖|)) ) ≤
          (m a : ℝ) * Real.log ‖ValueDistribution.blaschkeFactor R₁ a z‖ := by
      intro a ha
      have hne : ‖z‖ ≠ ‖a‖ := hz_norm.symm ▸ hr₀_avoid a ha
      have hneg := neg_log_norm_blaschkeFactor_le hR (by linarith : R ≤ R₁) hR₁_lt
        (hS_lt a ha) hz_lt_R hne
      rw [hz_norm] at hneg
      have hneg' := mul_le_mul_of_nonneg_left hneg (Nat.cast_nonneg (m a))
      linarith
    have hsum_ge := Finset.sum_le_sum hterm_le
    rw [Finset.sum_neg_distrib] at hsum_ge
    linarith
  have hlog_ge : -(circleMinModulusConst κ) * Real.log M ≤ Real.log ‖f z‖ := by
    rw [hpj, hsum_eq, circleMinModulusConst_def]
    linarith
  calc Real.exp (-(circleMinModulusConst κ) * Real.log M)
      ≤ Real.exp (Real.log ‖f z‖) := Real.exp_le_exp.mpr hlog_ge
    _ = ‖f z‖ := Real.exp_log (norm_pos_iff.mpr hfz_ne)

/-- Exponential-bound specialization of `Complex.exists_sphere_norm_ge_of_differentiable`:
if `f` is entire with `f 0 = 1` and `‖f w‖ ≤ Real.exp B` (`0 ≤ B`) on `closedBall 0 (8 * R)`,
then there exists `r₀ ∈ Set.Ioo ((1 - κ) * R) R` satisfying `8 * R ≤ (8 / (1 - κ)) * r₀` such that
for every `z` with `‖z‖ = r₀`, `f z ≠ 0` and `Real.exp (-(circleMinModulusConst κ) * B) ≤ ‖f z‖`. -/
theorem exists_sphere_norm_ge_of_norm_le_exp {f : ℂ → ℂ} {R κ B : ℝ}
    (hf : Differentiable ℂ f) (hf0 : f 0 = 1)
    (hR : 0 < R) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hB : 0 ≤ B)
    (hbound : ∀ w ∈ Metric.closedBall (0 : ℂ) (8 * R), ‖f w‖ ≤ Real.exp B) :
    ∃ r₀ ∈ Set.Ioo ((1 - κ) * R) R,
      8 * R ≤ (8 / (1 - κ)) * r₀ ∧
        ∀ z : ℂ, ‖z‖ = r₀ → f z ≠ 0 ∧ Real.exp (-(circleMinModulusConst κ) * B) ≤ ‖f z‖ := by
  obtain ⟨r₀, hr₀_Ioo, hr₀_min⟩ := exists_sphere_norm_ge_of_differentiable hf hf0 hR hκ0 hκ1
    (Real.one_le_exp hB) hbound
  have h1κ_pos : 0 < 1 - κ := sub_pos.mpr hκ1
  have hscale : 8 * R ≤ (8 / (1 - κ)) * r₀ := by
    calc 8 * R
        = (8 / (1 - κ)) * ((1 - κ) * R) := by field_simp [h1κ_pos.ne']
      _ ≤ (8 / (1 - κ)) * r₀ :=
          mul_le_mul_of_nonneg_left hr₀_Ioo.1.le (div_nonneg (by norm_num) h1κ_pos.le)
  refine ⟨r₀, hr₀_Ioo, hscale, fun z hz ↦ ?_⟩
  simpa only [Real.log_exp] using hr₀_min z hz

/-! ### Section 3: Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness for `Complex.exists_sphere_norm_ge_of_differentiable` on `f z = 1 - z`,
`R = 2`, `κ = 1 / 2`, and `M = 17`. -/
theorem exists_sphere_norm_ge_one_sub :
    ∃ r₀ ∈ Set.Ioo ((1 - (1 / 2 : ℝ)) * 2) 2,
      ∀ z : ℂ, ‖z‖ = r₀ →
        (1 - z ≠ 0 ∧ Real.exp (-(circleMinModulusConst (1 / 2)) * Real.log 17) ≤ ‖1 - z‖) := by
  refine exists_sphere_norm_ge_of_differentiable (f := fun z : ℂ ↦ 1 - z)
    (differentiable_const 1 |>.sub differentiable_id) (by simp)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun w hw ↦ ?_
  rw [mem_closedBall_zero_iff] at hw
  calc ‖(1 : ℂ) - w‖
      ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le 1 w
    _ ≤ 1 + 8 * 2 := by simpa using add_le_add_left hw 1
    _ = 17 := by norm_num

/-- Explicit verification for `f z = 1 - z` at the concrete radius `r₀ = 3 / 2 ∈ Ioo 1 2`:
every `z` with `‖z‖ = 3 / 2` satisfies `1 - z ≠ 0` and `1 / 2 ≤ ‖1 - z‖`. -/
theorem sphere_norm_ge_one_sub_three_halves :
    (3 / 2 : ℝ) ∈ Set.Ioo ((1 - (1 / 2 : ℝ)) * 2) 2 ∧
      ∀ z : ℂ, ‖z‖ = (3 / 2 : ℝ) → (1 - z ≠ 0 ∧ (1 / 2 : ℝ) ≤ ‖1 - z‖) := by
  refine ⟨by norm_num, fun z hz ↦ ?_⟩
  have hge : (1 / 2 : ℝ) ≤ ‖1 - z‖ := by
    have hrev := norm_sub_norm_le z 1
    rw [norm_sub_rev, hz, norm_one] at hrev
    linarith
  refine ⟨sub_ne_zero.mpr fun h ↦ ?_, hge⟩
  rw [← h, sub_self, norm_zero] at hge
  linarith

/-- Non-vacuity witness for `Complex.exists_sphere_norm_ge_of_norm_le_exp` on `f = Complex.exp`,
`R = 2`, `κ = 1 / 2`, and `B = 16`. -/
theorem exists_sphere_norm_ge_cexp :
    ∃ r₀ ∈ Set.Ioo ((1 - (1 / 2 : ℝ)) * 2) 2,
      8 * (2 : ℝ) ≤ (8 / (1 - (1 / 2 : ℝ))) * r₀ ∧
        ∀ z : ℂ, ‖z‖ = r₀ →
          Complex.exp z ≠ 0 ∧
            Real.exp (-(circleMinModulusConst (1 / 2)) * 16) ≤ ‖Complex.exp z‖ := by
  refine exists_sphere_norm_ge_of_norm_le_exp Complex.differentiable_exp (by simp)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun w hw ↦ ?_
  rw [mem_closedBall_zero_iff] at hw
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans (by linarith))

/-- Sharpness witness showing why `Complex.exists_sphere_norm_ge_of_differentiable` requires an
existential choice of radius `r₀ ∈ Set.Ioo ((1 - κ) * R) R`: for `f z = 1 - z / 2` on `R = 3`,
`κ = 1 / 2`, `f` satisfies all hypotheses with `M = 13`, yet vanishes at `z = 2` with
`‖z‖ = 2 ∈ Set.Ioo (3 / 2) 3`. -/
theorem exists_zero_on_sphere_mem_Ioo_one_sub_div_two :
    let f : ℂ → ℂ := fun z ↦ 1 - z / 2
    Differentiable ℂ f ∧ f 0 = 1 ∧ (1 : ℝ) ≤ 13 ∧
      (∀ w ∈ Metric.closedBall (0 : ℂ) (8 * 3), ‖f w‖ ≤ 13) ∧
      ∃ r ∈ Set.Ioo ((1 - (1 / 2 : ℝ)) * 3) 3, ∃ z : ℂ, ‖z‖ = r ∧ f z = 0 := by
  refine ⟨differentiable_const 1 |>.sub (differentiable_id.div_const 2), by simp, by norm_num,
    fun w hw ↦ ?_, 2, by norm_num, 2, by norm_num, by norm_num⟩
  rw [mem_closedBall_zero_iff] at hw
  calc ‖(1 : ℂ) - w / 2‖
      ≤ ‖(1 : ℂ)‖ + ‖w / 2‖ := norm_sub_le 1 (w / 2)
    _ = 1 + ‖w‖ / 2 := by simp
    _ ≤ 1 + (8 * 3) / 2 := by linarith
    _ = 13 := by norm_num

end Complex
