module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.CaloricTraceConverse

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Boundary Trace Existence and Full `T^{α, 2}` Characterization (`-1 < α < 1`)

This module completes the caloric Carleson–Campanato trace theorem
(`\label{thm:uhc-caloric-trace}`(i)) on an arbitrary nontrivial finite-dimensional real inner
product space `E` for `α ∈ (-1, 1)`:

1. **Sublinear spatial growth and algebraic tail integrability** of every positive time slice
   `y ↦ u y δ` of a function `u ∈ T^{α, 2}(E × (0, ∞))`, proved by combining the caloric time-
   derivative and spatial-gradient interior bounds along a vertical-horizontal-vertical path.
2. **Weak-`L²` diagonal subsequence extraction** on the expanding family of balls `ball 0 (2^m)`
   via reflexivity of `L²` (`MeasureTheory.Lp.surjective_inclusionInDoubleDual`,
   `TauCeti.isCompact_toWeakSpace_closedBall`, `TauCeti.isSeqCompact_toWeakSpace_of_isCompact`).
3. **Boundary trace existence and full `iff` characterization**
   (`exists_memSquareCampanato_heatExtension_eq_of_memCaloricCarleson`,
   `memCaloricCarleson_iff_exists_memSquareCampanato`): every `u ∈ T^{α, 2}(E × (0, ∞))` is the
   heat extension of some `f ∈ ℒ_{2, n + 2α}(E)`, yielding
   `MemCaloricCarleson α u ↔ ∃ f, MemSquareCampanato α f ∧ ∀ x, ∀ {t}, 0 < t →
   u x t = heatExtension f x t`.

## Main declarations

* `MeasureTheory.exists_memSquareCampanato_heatExtension_eq_of_memCaloricCarleson`: boundary trace
  existence and heat representation for `u ∈ T^{α, 2}` (`-1 < α < 1`).
* `MeasureTheory.memCaloricCarleson_iff_exists_memSquareCampanato`: full `iff` characterization
  `T^{α, 2}(E × (0, ∞)) = e^{tΔ} ℒ_{2, n + 2α}(E)` for `-1 < α < 1`.
-/

@[expose] public section

noncomputable section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### Boundary Trace Existence and Full `T^{α, 2}` Characterization (`-1 < α < 1`) -/

section CaloricTraceExistence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Sublinear spatial growth and algebraic tail integrability of time slices of `T^{α, 2}`**:
for `α < 1`, `u ∈ T^{α, 2}(E × (0, ∞))`, and `δ > 0`, the time slice `y ↦ u y δ` satisfies
`∫_E (1 + ‖y‖)^{-(n + 1)} |u y δ| dy < ∞`. -/
private lemma integrable_tail_slice_of_memCaloricCarleson [Nontrivial E] {α : ℝ} (hα_lt : α < 1)
    {u : E → ℝ → ℝ} (hu : MemCaloricCarleson α u) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |u y δ|) volume := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set U : ℝ := (caloricCarlesonSeminorm α u).toReal
  have hU_nn : 0 ≤ U := ENNReal.toReal_nonneg
  obtain ⟨C_g, hC_g, hgrad⟩ := caloric_grad_interior_l2_bound (E := E) α
  obtain ⟨C_t, hC_t, htime⟩ := caloric_timeDeriv_bound (E := E) α
  set β : ℝ := (max α 0 + 1) / 2
  have hβ_pos : 0 < β := by dsimp [β]; linarith [le_max_right α 0]
  have hβ_gt_α : α < β := by dsimp [β]; linarith [le_max_left α 0, max_lt hα_lt zero_lt_one]
  have hβ_lt_1 : β < 1 := by dsimp [β]; linarith [max_lt hα_lt zero_lt_one]
  -- Vertical increment bound: `|u z (t₂) - u z (t₁)| ≤ M_v * t₂^{β/2}` for `δ ≤ t₁ ≤ t₂`.
  have htime_diff (z : E) {t : ℝ} (ht : 0 < t) :
      DifferentiableAt ℝ (fun s ↦ u z s) t := by
    have hcd := hu.1.1.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
      (show WithLp.toLp 2 (z, t) ∈ upperHalfSpaceSet E from ht))
    have hmap : DifferentiableAt ℝ (fun s : ℝ ↦ WithLp.toLp 2 (z, s)) t :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.differentiableAt.comp t
        ((differentiableAt_const z).prodMk differentiableAt_id)
    exact show DifferentiableAt ℝ (toUpperHalfSpace u ∘ fun s ↦ WithLp.toLp 2 (z, s)) t from
      (hcd.differentiableAt (by norm_num)).comp t hmap
  have htime_cont (z : E) {a b : ℝ} (ha : 0 < a) :
      ContinuousOn (fun s ↦ deriv (fun τ ↦ u z τ) s) (Icc a b) := by
    have hcd := hu.1.1.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E) (by norm_num)
    have hline : ContinuousOn (fun s : ℝ ↦ WithLp.toLp 2 (z, s)) (Icc a b) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn
    have h1 : ContinuousOn (fun s : ℝ ↦
        fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (z, s))
          (WithLp.toLp 2 ((0 : E), (1 : ℝ)))) (Icc a b) :=
      ((ContinuousLinearMap.apply ℝ ℝ (WithLp.toLp 2 ((0 : E), (1 : ℝ)))).continuous
        |>.comp_continuousOn (hcd.comp hline fun s hs ↦ show 0 < s by linarith [hs.1]))
    refine h1.congr fun s hs ↦ ?_
    have hs0 : 0 < s := by linarith [hs.1]
    have hcd_s := hu.1.1.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
      (show WithLp.toLp 2 (z, s) ∈ upperHalfSpaceSet E from hs0))
    have hline_d : HasDerivAt (fun τ : ℝ ↦ WithLp.toLp 2 (z, τ))
        (WithLp.toLp 2 ((0 : E), (1 : ℝ))) s := by
      have h0 : HasDerivAt (fun τ : ℝ ↦ (z, τ)) ((0 : E), (1 : ℝ)) s :=
        (hasDerivAt_const s z).prodMk (hasDerivAt_id s)
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.hasFDerivAt
        |>.comp_hasDerivAt s h0
    exact ((hcd_s.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hline_d).deriv
  set C_v : ℝ := C_t * U * δ ^ ((α - β) / 2) / (β / 2)
  have hCv_nn : 0 ≤ C_v := by positivity
  have hvert (z : E) (R : ℝ) (hR : 0 ≤ R) :
      |u z (R ^ 2 + δ) - u z δ| ≤ C_v * (R ^ 2 + δ) ^ (β / 2) := by
    have hle : δ ≤ R ^ 2 + δ := by nlinarith
    have hftc : ∫ s in δ..(R ^ 2 + δ), deriv (fun τ ↦ u z τ) s =
        u z (R ^ 2 + δ) - u z δ := by
      refine intervalIntegral.integral_deriv_eq_sub
        (fun s hs ↦ htime_diff z (by rw [uIcc_of_le hle] at hs; linarith [hs.1])) ?_
      exact (htime_cont z hδ).intervalIntegrable_of_Icc hle
    rw [← hftc, ← Real.norm_eq_abs]
    have hdom_int : IntervalIntegrable
        (fun s : ℝ ↦ (C_t * U * δ ^ ((α - β) / 2)) * s ^ (β / 2 - 1)) volume δ (R ^ 2 + δ) :=
      ((continuousOn_id.rpow_const fun s hs ↦
        Or.inl (show s ≠ 0 by linarith [hs.1])).const_mul _).intervalIntegrable_of_Icc hle
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun s ↦ deriv (fun τ ↦ u z τ) s)
      (g := fun s : ℝ ↦ (C_t * U * δ ^ ((α - β) / 2)) * s ^ (β / 2 - 1)) hle
      (.of_forall fun s hs ↦ ?_) hdom_int
    · refine hnorm.trans ?_
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
          rw [uIcc_of_le hle] at h0; linarith [h0.1]⟩),
        show β / 2 - 1 + 1 = β / 2 by ring]
      have hsub : (R ^ 2 + δ) ^ (β / 2) - δ ^ (β / 2) ≤ (R ^ 2 + δ) ^ (β / 2) :=
        sub_le_self _ (Real.rpow_nonneg hδ.le _)
      have h1 := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hsub (by positivity : 0 ≤ β / 2))
        (by positivity : 0 ≤ C_t * U * δ ^ ((α - β) / 2))
      exact h1.trans_eq (by dsimp only [C_v]; ring)
    · have hs0 : 0 < s := by linarith [hs.1]
      rw [Real.norm_eq_abs]
      refine (htime hu z hs0).trans ?_
      have hpow : s ^ (α / 2 - 1) ≤ δ ^ ((α - β) / 2) * s ^ (β / 2 - 1) := by
        have h1 : s ^ ((α - β) / 2) ≤ δ ^ ((α - β) / 2) :=
          Real.rpow_le_rpow_of_nonpos hδ hs.1.le (by linarith)
        have h2 : s ^ ((α - β) / 2) * s ^ (β / 2 - 1) = s ^ (α / 2 - 1) := by
          rw [← Real.rpow_add hs0]; congr 1; ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hs0.le _)
      calc C_t * s ^ (α / 2 - 1) * U
        _ ≤ C_t * (δ ^ ((α - β) / 2) * s ^ (β / 2 - 1)) * U := by gcongr
        _ = _ := by ring
  -- Horizontal increment at height `t = ‖y‖² + δ`:
  -- `|u y (‖y‖² + δ) - u 0 (‖y‖² + δ)| ≤ C_h (‖y‖² + δ)^{β/2}`.
  set C_h : ℝ := Real.sqrt C_g * U * δ ^ ((α - β) / 2)
  have hhoriz (y : E) :
      |u y (‖y‖ ^ 2 + δ) - u 0 (‖y‖ ^ 2 + δ)| ≤ C_h * (‖y‖ ^ 2 + δ) ^ (β / 2) := by
    set t : ℝ := ‖y‖ ^ 2 + δ
    have ht : 0 < t := by positivity
    have hcd : ContDiff ℝ 2 (fun z : E ↦ u z t) :=
      hu.1.1.comp_contDiff ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
        (contDiff_id.prodMk contDiff_const)) fun _ ↦ show 0 < t from ht
    have hM_bd : ∀ z ∈ (Set.univ : Set E),
        ‖fderiv ℝ (fun w ↦ u w t) z‖ ≤ Real.sqrt C_g * U * t ^ ((α - 1) / 2) := fun z _ ↦ by
      have h1 := hgrad hu z ht
      rw [spatialGradNormSq_def] at h1
      have hsq : C_g * t ^ (α - 1) * U ^ 2 = (Real.sqrt C_g * U * t ^ ((α - 1) / 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hC_g.le,
          ← Real.rpow_natCast (t ^ ((α - 1) / 2)) 2, ← Real.rpow_mul ht.le,
          show (α - 1) / 2 * ((2 : ℕ) : ℝ) = α - 1 by push_cast; ring]; ring
      rw [hsq] at h1
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h2
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hcd.differentiable (by norm_num) z) hM_bd convex_univ (mem_univ 0) (mem_univ y)
    rw [Real.norm_eq_abs, sub_zero] at hmvt
    refine hmvt.trans ?_
    have hy_le : ‖y‖ ≤ t ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg y)]
      exact Real.sqrt_le_sqrt (by dsimp [t]; linarith)
    have ht_pow : t ^ ((α - 1) / 2) * t ^ (1 / 2 : ℝ) ≤ δ ^ ((α - β) / 2) * t ^ (β / 2) := by
      rw [← Real.rpow_add ht, show (α - 1) / 2 + 1 / 2 = α / 2 by ring]
      have h1 : t ^ ((α - β) / 2) ≤ δ ^ ((α - β) / 2) :=
        Real.rpow_le_rpow_of_nonpos hδ (by dsimp [t]; nlinarith) (by linarith)
      have h2 : t ^ ((α - β) / 2) * t ^ (β / 2) = t ^ (α / 2) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht.le _)
    calc Real.sqrt C_g * U * t ^ ((α - 1) / 2) * ‖y‖
      _ ≤ Real.sqrt C_g * U * (t ^ ((α - 1) / 2) * t ^ (1 / 2 : ℝ)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hy_le (by positivity)) (by positivity)
      _ ≤ Real.sqrt C_g * U * (δ ^ ((α - β) / 2) * t ^ (β / 2)) :=
          mul_le_mul_of_nonneg_left ht_pow (by positivity)
      _ = C_h * t ^ (β / 2) := by dsimp only [C_h]; ring
  -- Combine into `|u y δ| ≤ |u 0 δ| + K * (1 + ‖y‖)^β`, tail integrable since `n + 1 - β > n`.
  set K : ℝ := (2 * C_v + C_h) * (max 1 δ) ^ (β / 2)
  have hpt (y : E) : |u y δ| ≤ |u 0 δ| + K * (1 + ‖y‖) ^ β := by
    have htri : |u y δ - u 0 δ| ≤
        |u y (‖y‖ ^ 2 + δ) - u y δ| + |u y (‖y‖ ^ 2 + δ) - u 0 (‖y‖ ^ 2 + δ)| +
          |u 0 (‖y‖ ^ 2 + δ) - u 0 δ| := by
      have h1 := abs_sub_le (u y δ) (u y (‖y‖ ^ 2 + δ)) (u 0 δ)
      have h2 := abs_sub_le (u y (‖y‖ ^ 2 + δ)) (u 0 (‖y‖ ^ 2 + δ)) (u 0 δ)
      rw [abs_sub_comm (u y δ) (u y (‖y‖ ^ 2 + δ))] at h1
      linarith
    have hv1 := hvert y ‖y‖ (norm_nonneg y)
    have hv2 := hvert 0 ‖y‖ (norm_nonneg y)
    have hh := hhoriz y
    have hbase : ‖y‖ ^ 2 + δ ≤ max 1 δ * (1 + ‖y‖) ^ 2 := by
      have h1 : (1 : ℝ) ≤ max 1 δ := le_max_left 1 δ
      have h2 : δ ≤ max 1 δ := le_max_right 1 δ
      nlinarith [norm_nonneg y, sq_nonneg ‖y‖]
    have hpow_le : (‖y‖ ^ 2 + δ) ^ (β / 2) ≤ (max 1 δ) ^ (β / 2) * (1 + ‖y‖) ^ β := by
      have h1 := Real.rpow_le_rpow (by positivity) hbase (by positivity : 0 ≤ β / 2)
      refine h1.trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (1 + ‖y‖) 2,
        ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * (β / 2) = β by push_cast; ring]
    have hdiff : |u y δ - u 0 δ| ≤ K * (1 + ‖y‖) ^ β := by
      calc |u y δ - u 0 δ|
        _ ≤ (2 * C_v + C_h) * (‖y‖ ^ 2 + δ) ^ (β / 2) := by linarith
        _ ≤ (2 * C_v + C_h) * ((max 1 δ) ^ (β / 2) * (1 + ‖y‖) ^ β) :=
            mul_le_mul_of_nonneg_left hpow_le (by dsimp [C_h]; positivity)
        _ = K * (1 + ‖y‖) ^ β := by dsimp only [K]; ring
    linarith [abs_sub_abs_le_abs_sub (u y δ) (u 0 δ)]
  have hwt_β : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-(n + 1 - β))) volume := by
    have hjp : Integrable (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ (-(n + 1 - β) / 2)) volume :=
      integrable_rpow_neg_one_add_norm_sq (E := E) (μ := volume) (show n < n + 1 - β by linarith)
    refine hjp.mono' (((continuous_const.add continuous_norm).rpow_const fun y ↦
      Or.inl (show (0 : ℝ) < 1 + ‖y‖ by positivity).ne').aestronglyMeasurable)
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have h1 : (1 + ‖y‖) ^ (-(n + 1 - β)) = ((1 + ‖y‖) ^ 2) ^ (-(n + 1 - β) / 2) := by
      rw [← Real.rpow_natCast (1 + ‖y‖) 2, ← Real.rpow_mul (by positivity)]; congr 1; ring
    rw [h1]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [norm_nonneg y])
      (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])
  have hslice_cont : Continuous (fun y : E ↦ u y δ) :=
    (hu.1.1.comp_contDiff ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
      (contDiff_id.prodMk contDiff_const)) fun _ ↦ show 0 < δ from hδ).continuous
  refine ((integrable_one_add_norm_rpow_neg_heat.const_mul |u 0 δ|).add
    (hwt_β.const_mul K)).mono'
    (((continuous_const.add continuous_norm).rpow_const fun y ↦
      Or.inl (show (0 : ℝ) < 1 + ‖y‖ by positivity).ne').aestronglyMeasurable.mul
      hslice_cont.aestronglyMeasurable.norm) (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left (hpt y)
    (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖y‖) (-(n + 1)))
  refine hmul.trans_eq ?_
  have hpow_comb : (1 + ‖y‖) ^ (-(n + 1)) * (1 + ‖y‖) ^ β = (1 + ‖y‖) ^ (-(n + 1 - β)) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  calc (1 + ‖y‖) ^ (-(n + 1)) * (|u 0 δ| + K * (1 + ‖y‖) ^ β)
    _ = |u 0 δ| * (1 + ‖y‖) ^ (-(n + 1)) + K * ((1 + ‖y‖) ^ (-(n + 1)) * (1 + ‖y‖) ^ β) := by ring
    _ = _ := by rw [hpow_comb]; rfl

/-- Diagonal subsequence extraction for a countable family of bounded `L²(ball 0 (2^m))`
sequences: given `g : ℕ → E → ℝ` whose restrictions to each ball `B_m = ball 0 (2^m)` are
uniformly bounded in `L²(B_m)`, there exist a strictly increasing `σ : ℕ → ℕ` and a single
measurable `g_lim : E → ℝ` that is locally `L²` such that for every `m : ℕ` and every
`ψ ∈ L²(B_m)`, `∫ y in B_m, g (σ k) y * ψ y → ∫ y in B_m, g_lim y * ψ y`. -/
private lemma exists_weak_L2_subseq_on_balls {g : ℕ → E → ℝ}
    (hg_loc : ∀ (k m : ℕ), MemLp (g k) 2 (volume.restrict (ball (0 : E) ((2 : ℝ) ^ m))))
    (hbd : ∀ m : ℕ, ∃ R : ℝ, 0 ≤ R ∧ ∀ k : ℕ,
      ‖(hg_loc k m).toLp (g k)‖ ≤ R) :
    ∃ (σ : ℕ → ℕ) (g_lim : E → ℝ), StrictMono σ ∧ AEStronglyMeasurable g_lim volume ∧
      (∀ m : ℕ, MemLp g_lim 2 (volume.restrict (ball (0 : E) ((2 : ℝ) ^ m)))) ∧
      ∀ (m : ℕ) {ψ : E → ℝ}, MemLp ψ 2 (volume.restrict (ball (0 : E) ((2 : ℝ) ^ m))) →
        Tendsto (fun k ↦ ∫ y in ball (0 : E) ((2 : ℝ) ^ m), g (σ k) y * ψ y)
          atTop (𝓝 (∫ y in ball (0 : E) ((2 : ℝ) ^ m), g_lim y * ψ y)) := by
  let μ : ℕ → Measure E := fun m ↦ volume.restrict (ball (0 : E) ((2 : ℝ) ^ m))
  -- Step 1: On each fixed ball `B_m`, any subsequence `τ` has a further subsequence converging
  -- weakly in `Lp ℝ 2 (μ m)`.
  have hstep (m : ℕ) (τ : ℕ → ℕ) :
      ∃ (φ : ℕ → ℕ) (w : Lp ℝ 2 (μ m)), StrictMono φ ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 (μ m))
            ((hg_loc (τ (φ k)) m).toLp (g (τ (φ k)))))
          atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (μ m)) w)) := by
    obtain ⟨R, _, hR⟩ := hbd m
    have hrefl := MeasureTheory.Lp.surjective_inclusionInDoubleDual
      (𝕜 := ℝ) (E := ℝ) (μ := μ m) (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
    have hcomp := TauCeti.isCompact_toWeakSpace_closedBall hrefl (0 : Lp ℝ 2 (μ m)) R
    have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hcomp
    obtain ⟨_, ⟨w, -, rfl⟩, φ, hφ, hlim⟩ := hseq
      (x := fun k ↦ toWeakSpace ℝ (Lp ℝ 2 (μ m)) ((hg_loc (τ k) m).toLp (g (τ k))))
      (fun k ↦ ⟨(hg_loc (τ k) m).toLp (g (τ k)),
        by simpa [mem_closedBall, dist_zero_right] using hR (τ k), rfl⟩)
    exact ⟨φ, w, hφ, hlim⟩
  -- Step 2: Recursively refine subsequences `idx m` and weak limits `w m` via `Nat.rec`.
  let S : ℕ → Type _ := fun m ↦
    { p : (ℕ → ℕ) × Lp ℝ 2 (μ m) //
      StrictMono p.1 ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 (μ m)) ((hg_loc (p.1 k) m).toLp (g (p.1 k))))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (μ m)) p.2)) }
  let build : ∀ m : ℕ, S m :=
    Nat.rec
      (⟨(Classical.choose (hstep 0 id),
          Classical.choose (Classical.choose_spec (hstep 0 id))),
        Classical.choose_spec (Classical.choose_spec (hstep 0 id))⟩)
      (fun m prev ↦
        let h := hstep (m + 1) prev.1.1
        let φ := Classical.choose h
        let w := Classical.choose (Classical.choose_spec h)
        let hφw := Classical.choose_spec (Classical.choose_spec h)
        ⟨(prev.1.1 ∘ φ, w), prev.2.1.comp hφw.1, hφw.2⟩)
  let idx : ℕ → ℕ → ℕ := fun m ↦ (build m).1.1
  let w : ∀ m : ℕ, Lp ℝ 2 (μ m) := fun m ↦ (build m).1.2
  have hidx_mono (m : ℕ) : StrictMono (idx m) := (build m).2.1
  have hidx_lim (m : ℕ) :
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 (μ m)) ((hg_loc (idx m k) m).toLp (g (idx m k))))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (μ m)) (w m))) := (build m).2.2
  have hfactor_step (m : ℕ) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ idx (m + 1) = idx m ∘ φ :=
    ⟨Classical.choose (hstep (m + 1) (build m).1.1),
      (Classical.choose_spec (Classical.choose_spec (hstep (m + 1) (build m).1.1))).1, rfl⟩
  have hfactor (m : ℕ) : ∀ d : ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ idx (m + d) = idx m ∘ φ := by
    intro d; induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨φ₁, hφ₁, heq₁⟩ := ih
      obtain ⟨φ₂, hφ₂, heq₂⟩ := hfactor_step (m + d)
      exact ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, by rw [← add_assoc, heq₂, heq₁]; rfl⟩
  -- Diagonal subsequence `σ k := idx k k`.
  let σ : ℕ → ℕ := fun k ↦ idx k k
  have hσ_mono : StrictMono σ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    obtain ⟨φ, hφ, heq⟩ := hfactor_step k
    have hge : k + 1 ≤ φ (k + 1) := hφ.id_le (k + 1)
    have h1 : idx k k < idx k (φ (k + 1)) := hidx_mono k (by omega)
    simpa only [σ, heq, Function.comp_apply] using h1
  have hσ_sub (m : ℕ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k : ℕ, σ (k + m) = idx m (ψ k) := by
    have hψ_ex (k : ℕ) : ∃ j : ℕ, σ (k + m) = idx m j := by
      obtain ⟨φ, _, heq⟩ := hfactor m k
      refine ⟨φ (k + m), ?_⟩
      change idx (k + m) (k + m) = idx m (φ (k + m))
      rw [add_comm k m, heq]; rfl
    choose ψ hψ using hψ_ex
    refine ⟨ψ, ?_, hψ⟩
    intro a b hab
    have hlt : σ (a + m) < σ (b + m) := hσ_mono (by omega)
    rw [hψ a, hψ b] at hlt
    exact (hidx_mono m).lt_iff_lt.mp hlt
  -- Weak convergence along `σ` on each `B_m`.
  have hσ_weak (m : ℕ) {ψ : E → ℝ} (hψ : MemLp ψ 2 (μ m)) :
      Tendsto (fun k ↦ ∫ y in ball (0 : E) ((2 : ℝ) ^ m), g (σ k) y * ψ y)
        atTop (𝓝 (∫ y in ball (0 : E) ((2 : ℝ) ^ m), (w m : E → ℝ) y * ψ y)) := by
    let Λ : StrongDual ℝ (Lp ℝ 2 (μ m)) := innerSL ℝ (hψ.toLp ψ)
    have hΛ (h : E → ℝ) (hh : MemLp h 2 (μ m)) :
        Λ (hh.toLp h) = ∫ y in ball (0 : E) ((2 : ℝ) ^ m), h y * ψ y := by
      change ⟪hψ.toLp ψ, hh.toLp h⟫_ℝ = _
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hψ.coeFn_toLp, hh.coeFn_toLp] with y hy1 hy2
      rw [hy1, hy2, RCLike.inner_apply, conj_trivial]
    have hlim_idx : Tendsto (fun k ↦ Λ ((hg_loc (idx m k) m).toLp (g (idx m k))))
        atTop (𝓝 (Λ (w m))) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hidx_lim m) Λ
    have hΛw : Λ (w m) = ∫ y in ball (0 : E) ((2 : ℝ) ^ m), (w m : E → ℝ) y * ψ y := by
      change ⟪hψ.toLp ψ, w m⟫_ℝ = _
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hψ.coeFn_toLp] with y hy1
      rw [hy1, RCLike.inner_apply, conj_trivial]
    obtain ⟨ρ, hρ_mono, hρ_eq⟩ := hσ_sub m
    have hshift : Tendsto (fun k ↦ ∫ y in ball (0 : E) ((2 : ℝ) ^ m), g (σ (k + m)) y * ψ y)
        atTop (𝓝 (∫ y in ball (0 : E) ((2 : ℝ) ^ m), (w m : E → ℝ) y * ψ y)) := by
      have h1 := hlim_idx.comp hρ_mono.tendsto_atTop
      rw [hΛw] at h1
      refine h1.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [hΛ _ (hg_loc _ m), ← hρ_eq k]
    exact (tendsto_add_atTop_iff_nat m).mp hshift
  -- Compatibility: `w m =ᵐ[μ m] w m'` whenever `m ≤ m'`.
  have hcompat {m m' : ℕ} (hmm' : m ≤ m') : (w m : E → ℝ) =ᵐ[μ m] (w m' : E → ℝ) := by
    have hsub : ball (0 : E) ((2 : ℝ) ^ m) ⊆ ball (0 : E) ((2 : ℝ) ^ m') :=
      ball_subset_ball (pow_le_pow_right₀ one_le_two hmm')
    have hwm'_m : MemLp (w m' : E → ℝ) 2 (μ m) :=
      (Lp.memLp (w m')).mono_measure (Measure.restrict_mono hsub le_rfl)
    have hdiff_mem : MemLp (fun y ↦ (w m : E → ℝ) y - (w m' : E → ℝ) y) 2 (μ m) :=
      (Lp.memLp (w m)).sub hwm'_m
    let ψ : E → ℝ := (ball (0 : E) ((2 : ℝ) ^ m)).indicator
      (fun y ↦ (w m : E → ℝ) y - (w m' : E → ℝ) y)
    have hψ_m : MemLp ψ 2 (μ m) :=
      hdiff_mem.ae_eq (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ by simp [ψ, hy])
    have hψ_m' : MemLp ψ 2 (μ m') :=
      ((memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hdiff_mem).restrict _
    have h1 := hσ_weak m hψ_m
    have h2 := hσ_weak m' hψ_m'
    have heq_ind (h : E → ℝ) :
        ∫ y in ball (0 : E) ((2 : ℝ) ^ m), h y * ψ y =
          ∫ y in ball (0 : E) ((2 : ℝ) ^ m'), h y * ψ y := by
      rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ ball (0 : E) ((2 : ℝ) ^ m)
      · simp [hy, hsub hy]
      · by_cases hy' : y ∈ ball (0 : E) ((2 : ℝ) ^ m') <;> simp [ψ, hy, hy']
    simp_rw [heq_ind] at h1
    have hint_eq := tendsto_nhds_unique h1 h2
    rw [← heq_ind (w m), ← heq_ind (w m')] at hint_eq
    have hsq0 : ∫ y in ball (0 : E) ((2 : ℝ) ^ m),
        ((w m : E → ℝ) y - (w m' : E → ℝ) y) ^ 2 = 0 := by
      have hsub_int : ∫ y in ball (0 : E) ((2 : ℝ) ^ m),
            ((w m : E → ℝ) y * ψ y - (w m' : E → ℝ) y * ψ y) = 0 := by
        have hm1 : Integrable (fun y ↦ (w m : E → ℝ) y * ψ y) (μ m) :=
          (Lp.memLp (w m)).integrable_mul hψ_m
        have hm2 : Integrable (fun y ↦ (w m' : E → ℝ) y * ψ y) (μ m) :=
          hwm'_m.integrable_mul hψ_m
        rw [integral_sub hm1 hm2, hint_eq, sub_self]
      rw [← hsub_int]
      refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
      simp [ψ, hy]; ring
    have hzero_ae : (fun y ↦ ((w m : E → ℝ) y - (w m' : E → ℝ) y) ^ 2) =ᵐ[μ m] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
        hdiff_mem.integrable_sq).mp hsq0
    filter_upwards [hzero_ae] with y hy
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hy)
  -- Patch `w m` on the concentric shells `B_0`, `B_{m+1} \ B_m` into a global `g_lim : E → ℝ`.
  classical
  have hex_m (y : E) : ∃ m : ℕ, y ∈ ball (0 : E) ((2 : ℝ) ^ m) := by
    obtain ⟨m, hm⟩ := exists_nat_gt ‖y‖
    refine ⟨m, ?_⟩
    rw [mem_ball_zero_iff]
    exact hm.trans_le (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le)
  let mOf : E → ℕ := fun y ↦ Nat.find (hex_m y)
  let g_lim : E → ℝ := fun y ↦ (w (mOf y) : E → ℝ) y
  have hg_ae (m : ℕ) : g_lim =ᵐ[μ m] (w m : E → ℝ) := by
    have hall : ∀ᵐ y ∂(μ m), ∀ j : ℕ, j ≤ m →
        y ∈ ball (0 : E) ((2 : ℝ) ^ j) → (w j : E → ℝ) y = (w m : E → ℝ) y := by
      rw [ae_all_iff]
      intro j
      by_cases hjm : j ≤ m
      · have h1 := hcompat hjm
        have h2 : ∀ᵐ y ∂(volume.restrict (ball (0 : E) ((2 : ℝ) ^ m))),
            y ∈ ball (0 : E) ((2 : ℝ) ^ j) → (w j : E → ℝ) y = (w m : E → ℝ) y := by
          rw [← ae_restrict_iff' measurableSet_ball,
            Measure.restrict_restrict measurableSet_ball,
            inter_eq_left.mpr (ball_subset_ball (pow_le_pow_right₀ one_le_two hjm))]
          exact h1
        exact h2.mono fun y hy _ hj ↦ hy hj
      · exact .of_forall fun _ hj ↦ absurd hj hjm
    filter_upwards [ae_restrict_mem measurableSet_ball, hall] with y hym hEq
    have hspec : y ∈ ball (0 : E) ((2 : ℝ) ^ (mOf y)) := Nat.find_spec (hex_m y)
    have hle_m : mOf y ≤ m := Nat.find_min' (hex_m y) hym
    exact hEq (mOf y) hle_m hspec
  have hg_meas : AEStronglyMeasurable g_lim volume := by
    have hcov : (⋃ m : ℕ, ball (0 : E) ((2 : ℝ) ^ m)) = Set.univ := by
      ext y; simp only [mem_iUnion, mem_univ, iff_true]; exact hex_m y
    rw [← Measure.restrict_univ (μ := (volume : Measure E)), ← hcov,
      aestronglyMeasurable_iUnion_iff]
    intro m
    exact (Lp.aestronglyMeasurable (w m)).congr (hg_ae m).symm
  have hg_mem (m : ℕ) : MemLp g_lim 2 (μ m) := (Lp.memLp (w m)).ae_eq (hg_ae m).symm
  refine ⟨σ, g_lim, hσ_mono, hg_meas, hg_mem, fun m {ψ} hψ ↦ ?_⟩
  have heq_lim : ∫ y in ball (0 : E) ((2 : ℝ) ^ m), (w m : E → ℝ) y * ψ y =
      ∫ y in ball (0 : E) ((2 : ℝ) ^ m), g_lim y * ψ y := by
    refine integral_congr_ae ?_
    filter_upwards [hg_ae m] with y hy
    rw [hy]
  rw [← heq_lim]
  exact hσ_weak m hψ

/-- Any continuous function `h : E → ℝ` is in `L²(ball x₀ R)`. -/
private lemma continuous_memLp_two_ball {h : E → ℝ} (hh : Continuous h) (x₀ : E) (R : ℝ) :
    MemLp h 2 (volume.restrict (ball x₀ R)) := by
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨B, hB⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hh.continuousOn
  exact (memLp_top_of_bound hh.aestronglyMeasurable B
    (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦
      hB y (ball_subset_closedBall hy))).mono_exponent le_top

/-- Equality of `ℝ≥0∞` values from equality of their squares. -/
private lemma ennreal_eq_of_sq_eq {a b : ℝ≥0∞} (h : a ^ 2 = b ^ 2) : a = b := by
  have h1 := congrArg (fun x : ℝ≥0∞ ↦ x ^ (1 / 2 : ℝ)) h
  simpa only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by push_cast; norm_num, ENNReal.rpow_one] using h1

/-- Adding a constant preserves the square Campanato seminorm of a locally integrable function. -/
private lemma squareCampanatoSeminorm_add_const [Nontrivial E] {α : ℝ} {h : E → ℝ}
    (hh : ∀ (x₀ : E) (r : ℝ), IntegrableOn h (ball x₀ r) volume) (c : ℝ) :
    squareCampanatoSeminorm α (fun y ↦ h y + c) = squareCampanatoSeminorm α h := by
  refine ennreal_eq_of_sq_eq ?_
  rw [squareCampanatoSeminorm_sq_eq_iSup_ball, squareCampanatoSeminorm_sq_eq_iSup_ball]
  refine iSup_congr fun x₀ ↦ iSup_congr fun r ↦ iSup_congr fun hr ↦ ?_
  congr 1
  refine setLIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
  have havg : ⨍ z in ball x₀ r, (h z + c) = (⨍ z in ball x₀ r, h z) + c := by
    have hvol_pos : volume.real (ball x₀ r) ≠ 0 :=
      (ENNReal.toReal_pos (measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne).ne'
    rw [setAverage_eq, setAverage_eq,
      integral_add (hh x₀ r) (integrableOn_const measure_ball_lt_top.ne), setIntegral_const]
    simp only [smul_eq_mul]
    field_simp
  rw [havg, show h y + c - ((⨍ z in ball x₀ r, h z) + c) =
    h y - ⨍ z in ball x₀ r, h z by ring]

/-- **Boundary trace existence and heat representation** (`\label{thm:uhc-caloric-trace}`(i)):
for `[Nontrivial E]` and `α ∈ (-1, 1)`, every `u ∈ T^{α, 2}(E × (0, ∞))` is the heat extension
of some `f ∈ ℒ_{2, n + 2α}(E)`. -/
theorem exists_memSquareCampanato_heatExtension_eq_of_memCaloricCarleson [Nontrivial E]
    {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) {u : E → ℝ → ℝ} (hu : MemCaloricCarleson α u) :
    ∃ f : E → ℝ, MemSquareCampanato α f ∧
      ∀ x : E, ∀ {t : ℝ}, 0 < t → u x t = heatExtension f x t := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set vB : ℝ := volume.real (ball (0 : E) 1)
  have hvB : 0 < vB :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨C_conv, hC_conv, hbd_conv⟩ :=
    squareCampanatoSeminorm_le_caloricCarlesonSeminorm_heatExtension (E := E) hα_gt hα_lt
  obtain ⟨C_sh, hC_sh, hbd_sh⟩ := caloricCarlesonSeminorm_timeShift_le (E := E) hα_lt
  obtain ⟨C_d, hC_d, hbd_d⟩ := exists_norm_fderiv_heatKernel_le_rpow (E := E)
  obtain ⟨C_t, hC_t, hbd_t⟩ := setIntegral_dyadic_tail_le_of_memSquareCampanato (E := E) hα_lt
  -- Step 1: Approximating time slices `f_k x := u x ((k + 1)⁻²)` normalized on `ball 0 1`.
  let δ : ℕ → ℝ := fun k ↦ (((k : ℝ) + 1) ^ 2)⁻¹
  have hδ_pos (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_inv_atTop_zero.comp h1
  let fseq : ℕ → E → ℝ := fun k x ↦ u x (δ k)
  let cseq : ℕ → ℝ := fun k ↦ ⨍ z in ball (0 : E) 1, fseq k z
  let gseq : ℕ → E → ℝ := fun k x ↦ fseq k x - cseq k
  have hf_cont (k : ℕ) : Continuous (fseq k) :=
    (hu.1.1.comp_contDiff ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
      (contDiff_id.prodMk contDiff_const)) fun _ ↦ show 0 < δ k from hδ_pos k).continuous
  have hg_cont (k : ℕ) : Continuous (gseq k) := (hf_cont k).sub continuous_const
  have hf_loc2 (k : ℕ) (x₀ : E) (R : ℝ) : MemLp (fseq k) 2 (volume.restrict (ball x₀ R)) :=
    continuous_memLp_two_ball (hf_cont k) x₀ R
  have hg_loc2 (k : ℕ) (x₀ : E) (R : ℝ) : MemLp (gseq k) 2 (volume.restrict (ball x₀ R)) :=
    continuous_memLp_two_ball (hg_cont k) x₀ R
  -- Uniform Campanato bound on `gseq k`.
  set M : ℝ := C_conv * C_sh * (caloricCarlesonSeminorm α u).toReal
  have hM_nn : 0 ≤ M := by positivity
  have hg_camp_le (k : ℕ) : squareCampanatoSeminorm α (gseq k) ≤ ENNReal.ofReal M := by
    have hsub_eq : squareCampanatoSeminorm α (gseq k) = squareCampanatoSeminorm α (fseq k) := by
      have heq : gseq k = fun y ↦ fseq k y + (-cseq k) := by ext y; dsimp [gseq]; ring
      rw [heq]
      exact squareCampanatoSeminorm_add_const
        (fun x₀ r ↦ integrableOn_ball_of_memLp_two (hf_loc2 k x₀ r)) (-cseq k)
    rw [hsub_eq]
    have htail := integrable_tail_slice_of_memCaloricCarleson hα_lt hu (hδ_pos k)
    have h1 := hbd_conv (hf_cont k).aestronglyMeasurable (hf_loc2 k) htail
    have hshift_eq : caloricCarlesonSeminorm α (heatExtension (fseq k)) =
        caloricCarlesonSeminorm α (fun x t ↦ u x (t + δ k)) := by
      refine ennreal_eq_of_sq_eq ?_
      rw [caloricCarlesonSeminorm_sq, caloricCarlesonSeminorm_sq]
      refine iSup_congr fun x₀ ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
      congr 1
      refine setLIntegral_congr_fun measurableSet_ball fun x _ ↦
        setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have heq_fn : (fun z ↦ heatExtension (fseq k) z t) = fun z ↦ u z (t + δ k) :=
        funext fun z ↦
          (heatExtension_timeShift_eq_of_memCaloricCarleson hu (hδ_pos k) z ht.1).symm
      rw [spatialGradNormSq_def, spatialGradNormSq_def, heq_fn]
    rw [hshift_eq] at h1
    refine h1.trans ?_
    refine (mul_le_mul_right (hbd_sh hu (hδ_pos k)) _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hC_conv.le, ← ENNReal.ofReal_toReal hu.2.ne,
      ← ENNReal.ofReal_mul (by positivity)]
  have hg_mem_camp (k : ℕ) : MemSquareCampanato α (gseq k) :=
    ⟨(hg_cont k).locallyIntegrable, (hg_camp_le k).trans_lt ENNReal.ofReal_lt_top⟩
  have hg_camp_toReal (k : ℕ) : (squareCampanatoSeminorm α (gseq k)).toReal ≤ M :=
    (ENNReal.toReal_le_of_le_ofReal hM_nn (hg_camp_le k))
  have hg_avg0 (k : ℕ) : ⨍ z in ball (0 : E) 1, gseq k z = 0 := by
    have hint : IntegrableOn (fseq k) (ball (0 : E) 1) volume :=
      integrableOn_ball_of_memLp_two (hf_loc2 k 0 1)
    have hvol_pos : volume.real (ball (0 : E) 1) ≠ 0 := hvB.ne'
    dsimp only [gseq, cseq]
    rw [setAverage_eq, integral_sub hint (integrableOn_const measure_ball_lt_top.ne),
      setIntegral_const, setAverage_eq]
    simp only [smul_eq_mul]
    field_simp; ring
  -- Step 2: Uniform `L²(ball 0 (2^m))` norm bound on `gseq k`, and diagonal weak limit `g_lim`.
  have hg_ball_sq (k : ℕ) (x₀ : E) {r : ℝ} (hr : 0 < r) :
      ∫ y in ball x₀ r, (gseq k y - ⨍ z in ball x₀ r, gseq k z) ^ 2 ≤
        r ^ (n + 2 * α) * M ^ 2 := by
    set cm : ℝ := ⨍ z in ball x₀ r, gseq k z
    have hle := (le_squareCampanatoSeminorm_sq_ball (α := α) (f := gseq k) x₀ hr).trans
      (pow_le_pow_left' (hg_camp_le k) 2)
    have hmul := mul_le_mul_right hle (ENNReal.ofReal (r ^ (n + 2 * α)))
    have hcancel : ENNReal.ofReal (r ^ (n + 2 * α)) *
        ENNReal.ofReal (r ^ (-(n + 2 * α))) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr, add_neg_cancel,
        Real.rpow_zero, ENNReal.ofReal_one]
    rw [← mul_assoc, hcancel, one_mul, ← ENNReal.ofReal_pow hM_nn,
      ← ENNReal.ofReal_mul (by positivity)] at hmul
    have hsq_int : Integrable (fun y : E ↦ (gseq k y - cm) ^ 2) (volume.restrict (ball x₀ r)) := by
      have : IsFiniteMeasure (volume.restrict (ball x₀ r)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      exact ((hg_loc2 k x₀ r).sub (memLp_const cm)).integrable_sq
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _)]
    refine (lintegral_mono fun y ↦ ?_).trans hmul
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
      Real.rpow_two, sq_abs]
  have hg_L2_bd (m : ℕ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ k : ℕ,
      ‖(hg_loc2 k 0 ((2 : ℝ) ^ m)).toLp (gseq k)‖ ≤ R := by
    set Rm : ℝ := (2 : ℝ) ^ m
    have hRm : 0 < Rm := by positivity
    set vol_m : ℝ := volume.real (ball (0 : E) Rm)
    have hvol_m : 0 < vol_m :=
      ENNReal.toReal_pos (measure_ball_pos volume (0 : E) hRm).ne' measure_ball_lt_top.ne
    set B_avg : ℝ := (2 : ℝ) ^ (finrank ℝ E) * (M / Real.sqrt vB) *
      ∑ i ∈ Finset.range m, ((2 : ℝ) ^ (i + 1) * 1) ^ α
    set R : ℝ := Real.sqrt (Rm ^ (n + 2 * α) * M ^ 2) + Real.sqrt vol_m * B_avg
    have hB_nn : 0 ≤ B_avg :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    refine ⟨R, by positivity, fun k ↦ ?_⟩
    set cm : ℝ := ⨍ z in ball (0 : E) Rm, gseq k z
    have hcm_le : |cm| ≤ B_avg := by
      have h1 := abs_setAverage_ball_sub_setAverage_ball_two_pow_le (hg_mem_camp k) (0 : E)
        one_pos m
      rw [mul_one, hg_avg0 k, sub_zero] at h1
      refine h1.trans ?_
      dsimp only [B_avg]
      have hS := hg_camp_toReal k
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range m, ((2 : ℝ) ^ (i + 1) * 1) ^ α :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      gcongr
    have hLp_tri : ‖(hg_loc2 k 0 Rm).toLp (gseq k)‖ ≤
        Real.sqrt (∫ y in ball (0 : E) Rm, (gseq k y - cm) ^ 2) + Real.sqrt vol_m * |cm| := by
      have : IsFiniteMeasure (volume.restrict (ball (0 : E) Rm)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      have hsub_m : MemLp (fun y ↦ gseq k y - cm) 2 (volume.restrict (ball (0 : E) Rm)) :=
        (hg_loc2 k 0 Rm).sub (memLp_const cm)
      have hc_m : MemLp (fun _ : E ↦ cm) 2 (volume.restrict (ball (0 : E) Rm)) := memLp_const cm
      have hadd_lp : (hg_loc2 k 0 Rm).toLp (gseq k) = hsub_m.toLp (fun y ↦ gseq k y - cm) +
          hc_m.toLp (fun _ ↦ cm) := by
        ext1
        filter_upwards [(hg_loc2 k 0 Rm).coeFn_toLp,
          Lp.coeFn_add (hsub_m.toLp (fun y ↦ gseq k y - cm)) (hc_m.toLp (fun _ ↦ cm)),
          hsub_m.coeFn_toLp, hc_m.coeFn_toLp] with y hy1 hy2 hy3 hy4
        rw [hy1, hy2, Pi.add_apply, hy3, hy4]; ring
      have hn1 : ‖hsub_m.toLp (fun y ↦ gseq k y - cm)‖ =
          Real.sqrt (∫ y in ball (0 : E) Rm, (gseq k y - cm) ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        congr 1
        have h1 := L2.inner_def (𝕜 := ℝ) (hsub_m.toLp (fun y ↦ gseq k y - cm))
          (hsub_m.toLp (fun y ↦ gseq k y - cm))
        rw [real_inner_self_eq_norm_sq] at h1
        rw [h1]
        refine integral_congr_ae ?_
        filter_upwards [hsub_m.coeFn_toLp] with y hy
        rw [hy, RCLike.inner_apply, conj_trivial, sq]
      have hn2 : ‖hc_m.toLp (fun _ ↦ cm)‖ = Real.sqrt vol_m * |cm| := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        have h1 := L2.inner_def (𝕜 := ℝ) (hc_m.toLp (fun _ ↦ cm)) (hc_m.toLp (fun _ ↦ cm))
        rw [real_inner_self_eq_norm_sq] at h1
        rw [h1]
        have h2 : ∫ y in ball (0 : E) Rm, ⟪hc_m.toLp (fun _ ↦ cm) y, hc_m.toLp (fun _ ↦ cm) y⟫_ℝ =
            vol_m * |cm| ^ 2 := by
          have hcon : ∫ y in ball (0 : E) Rm,
                ⟪hc_m.toLp (fun _ ↦ cm) y, hc_m.toLp (fun _ ↦ cm) y⟫_ℝ =
              ∫ _ in ball (0 : E) Rm, |cm| ^ 2 := by
            refine integral_congr_ae ?_
            filter_upwards [hc_m.coeFn_toLp] with y hy
            rw [hy, RCLike.inner_apply, conj_trivial, sq_abs, sq]
          rw [hcon, setIntegral_const, smul_eq_mul]
        rw [h2, Real.sqrt_mul hvol_m.le, Real.sqrt_sq (abs_nonneg _)]
      rw [hadd_lp]
      exact (norm_add_le _ _).trans_eq (by rw [hn1, hn2])
    exact hLp_tri.trans (add_le_add (Real.sqrt_le_sqrt (hg_ball_sq k 0 hRm))
      (mul_le_mul_of_nonneg_left hcm_le (Real.sqrt_nonneg _)))
  obtain ⟨σ, g_lim, hσ_mono, hg_lim_meas, hg_lim_loc, hweak⟩ :=
    exists_weak_L2_subseq_on_balls (g := gseq) (fun k m ↦ hg_loc2 k 0 ((2 : ℝ) ^ m)) hg_L2_bd
  -- Step 3: Weak convergence on any ball `ball x₀ r` and `MemSquareCampanato α g_lim`.
  have hweak_ball (x₀ : E) {r : ℝ} (hr : 0 < r) {ψ : E → ℝ}
      (hψ : MemLp ψ 2 (volume.restrict (ball x₀ r))) :
      Tendsto (fun k ↦ ∫ y in ball x₀ r, gseq (σ k) y * ψ y)
        atTop (𝓝 (∫ y in ball x₀ r, g_lim y * ψ y)) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (‖x₀‖ + r)
    have hsub : ball x₀ r ⊆ ball (0 : E) ((2 : ℝ) ^ m) := fun y hy ↦ by
      rw [mem_ball_zero_iff]
      have h1 : ‖y - x₀‖ < r := mem_ball_iff_norm.mp hy
      have h2 : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
      linarith [norm_le_norm_sub_add y x₀]
    let ψ_ext : E → ℝ := (ball x₀ r).indicator ψ
    have hψ_ext : MemLp ψ_ext 2 (volume.restrict (ball (0 : E) ((2 : ℝ) ^ m))) :=
      ((memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hψ).restrict _
    have heq_ind (h : E → ℝ) : ∫ y in ball (0 : E) ((2 : ℝ) ^ m), h y * ψ_ext y =
        ∫ y in ball x₀ r, h y * ψ y := by
      rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ ball x₀ r
      · simp [ψ_ext, hy, hsub hy]
      · by_cases hy' : y ∈ ball (0 : E) ((2 : ℝ) ^ m) <;> simp [ψ_ext, hy, hy']
    simpa only [heq_ind] using hweak m hψ_ext
  have hg_lim_loc2 (x₀ : E) (r : ℝ) : MemLp g_lim 2 (volume.restrict (ball x₀ r)) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (‖x₀‖ + max r 1)
    have hsub : ball x₀ r ⊆ ball (0 : E) ((2 : ℝ) ^ m) := fun y hy ↦ by
      rw [mem_ball_zero_iff]
      have h1 : ‖y - x₀‖ < r := mem_ball_iff_norm.mp hy
      have h2 : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
      linarith [norm_le_norm_sub_add y x₀, le_max_left r 1]
    exact (hg_lim_loc m).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hg_lim_camp_le : squareCampanatoSeminorm α g_lim ≤ ENNReal.ofReal M := by
    have hsq : squareCampanatoSeminorm α g_lim ^ 2 ≤ ENNReal.ofReal (M ^ 2) := by
      rw [squareCampanatoSeminorm_sq_eq_iSup_ball]
      refine iSup₂_le fun x₀ r ↦ iSup_le fun hr ↦ ?_
      have : IsFiniteMeasure (volume.restrict (ball x₀ r)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      set cB : ℝ := ⨍ z in ball x₀ r, g_lim z
      set ψ : E → ℝ := fun y ↦ g_lim y - cB
      have hψ_mem2 : MemLp ψ 2 (volume.restrict (ball x₀ r)) :=
        (hg_lim_loc2 x₀ r).sub (memLp_const cB)
      have hψ_mean : ∫ y in ball x₀ r, ψ y = 0 := by
        have hint : IntegrableOn g_lim (ball x₀ r) volume :=
          integrableOn_ball_of_memLp_two (hg_lim_loc2 x₀ r)
        have hvol_pos : volume.real (ball x₀ r) ≠ 0 :=
          (ENNReal.toReal_pos (measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne).ne'
        dsimp only [ψ, cB]
        rw [integral_sub hint (integrableOn_const measure_ball_lt_top.ne),
          setIntegral_const, setAverage_eq]
        simp only [smul_eq_mul]
        field_simp; ring
      set A : ℝ := Real.sqrt (∫ y in ball x₀ r, ψ y ^ 2)
      have hA_sq : A ^ 2 = ∫ y in ball x₀ r, ψ y ^ 2 :=
        Real.sq_sqrt (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _)
      have hA_le : A ^ 2 ≤ r ^ (n + 2 * α) * M ^ 2 := by
        by_cases hA0 : A = 0
        · rw [hA0, zero_pow two_ne_zero]; positivity
        have hA_pos : 0 < A := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA0)
        have hlim : Tendsto (fun k ↦ ∫ y in ball x₀ r, gseq (σ k) y * ψ y)
            atTop (𝓝 (A ^ 2)) := by
          have h1 := hweak_ball x₀ hr hψ_mem2
          have hEq : ∫ y in ball x₀ r, g_lim y * ψ y = A ^ 2 := by
            rw [hA_sq]
            have hsub : ∫ y in ball x₀ r, (g_lim y * ψ y - ψ y ^ 2) = 0 := by
              have heq : (fun y ↦ g_lim y * ψ y - ψ y ^ 2) = fun y ↦ cB * ψ y := by
                ext y; dsimp only [ψ]; ring
              rw [heq, integral_const_mul, hψ_mean, mul_zero]
            have hint1 : Integrable (fun y ↦ g_lim y * ψ y) (volume.restrict (ball x₀ r)) :=
              (hg_lim_loc2 x₀ r).integrable_mul hψ_mem2
            have hint2 : Integrable (fun y ↦ ψ y ^ 2) (volume.restrict (ball x₀ r)) :=
              hψ_mem2.integrable_sq
            rw [integral_sub hint1 hint2] at hsub
            linarith
          rwa [hEq] at h1
        have hbound_k (k : ℕ) : ∫ y in ball x₀ r, gseq (σ k) y * ψ y ≤
            Real.sqrt (r ^ (n + 2 * α) * M ^ 2) * A := by
          set ck : ℝ := ⨍ z in ball x₀ r, gseq (σ k) z
          have hsub_eq : ∫ y in ball x₀ r, gseq (σ k) y * ψ y =
              ∫ y in ball x₀ r, (gseq (σ k) y - ck) * ψ y := by
            have hsub_int : ∫ y in ball x₀ r, (gseq (σ k) y - ck) * ψ y =
                (∫ y in ball x₀ r, gseq (σ k) y * ψ y) - ck * ∫ y in ball x₀ r, ψ y := by
              have hck_mem2 : MemLp (fun _ : E ↦ ck) 2 (volume.restrict (ball x₀ r)) :=
                memLp_const ck
              have hm1 : Integrable (fun y ↦ gseq (σ k) y * ψ y) (volume.restrict (ball x₀ r)) :=
                (hg_loc2 (σ k) x₀ r).integrable_mul hψ_mem2
              have hm2 : Integrable (fun y ↦ ck * ψ y) (volume.restrict (ball x₀ r)) :=
                hck_mem2.integrable_mul hψ_mem2
              have h1 := integral_sub hm1 hm2
              simp_rw [← sub_mul] at h1
              rw [h1, integral_const_mul]
            rw [hsub_int, hψ_mean, mul_zero, sub_zero]
          rw [hsub_eq]
          have hcs := integral_mul_le_sqrt_mul_sqrt (μ := volume.restrict (ball x₀ r))
            (.of_forall fun _ ↦ abs_nonneg _) (.of_forall fun _ ↦ abs_nonneg _)
            ((hg_loc2 (σ k) x₀ r).sub (memLp_const ck)).norm hψ_mem2.norm
          simp_rw [sq_abs] at hcs
          calc ∫ y in ball x₀ r, (gseq (σ k) y - ck) * ψ y
            _ ≤ ∫ y in ball x₀ r, |gseq (σ k) y - ck| * |ψ y| :=
                integral_mono (((hg_loc2 (σ k) x₀ r).sub (memLp_const ck)).integrable_mul hψ_mem2)
                  ((((hg_loc2 (σ k) x₀ r).sub (memLp_const ck)).norm).integrable_mul hψ_mem2.norm)
                  fun y ↦ by rw [← abs_mul]; exact le_abs_self _
            _ ≤ Real.sqrt (∫ y in ball x₀ r, (gseq (σ k) y - ck) ^ 2) * A := hcs
            _ ≤ Real.sqrt (r ^ (n + 2 * α) * M ^ 2) * A :=
                mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hg_ball_sq (σ k) x₀ hr))
                  (Real.sqrt_nonneg _)
        have hAsq_le : A ^ 2 ≤ Real.sqrt (r ^ (n + 2 * α) * M ^ 2) * A :=
          le_of_tendsto hlim (.of_forall hbound_k)
        have hA_le' : A ≤ Real.sqrt (r ^ (n + 2 * α) * M ^ 2) :=
          le_of_mul_le_mul_right (by simpa [sq] using hAsq_le) hA_pos
        exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) hA_le' 2).trans_eq
          (Real.sq_sqrt (by positivity))
      have hball_eq : ∫⁻ y in ball x₀ r, ‖g_lim y - cB‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (A ^ 2) := by
        rw [hA_sq, ofReal_integral_eq_lintegral_ofReal hψ_mem2.integrable_sq
          (.of_forall fun _ ↦ sq_nonneg _)]
        refine setLIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
          Real.rpow_two, sq_abs]
      rw [hball_eq, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hr_cancel : r ^ (-(n + 2 * α)) * r ^ (n + 2 * α) = 1 := by
        rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
      calc r ^ (-(n + 2 * α)) * A ^ 2
        _ ≤ r ^ (-(n + 2 * α)) * (r ^ (n + 2 * α) * M ^ 2) :=
            mul_le_mul_of_nonneg_left hA_le (by positivity)
        _ = (r ^ (-(n + 2 * α)) * r ^ (n + 2 * α)) * M ^ 2 := by ring
        _ = M ^ 2 := by rw [hr_cancel, one_mul]
    have hr := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
      ← Real.rpow_natCast M 2, ← Real.rpow_mul hM_nn,
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by push_cast; norm_num,
      ENNReal.rpow_one, Real.rpow_one] at hr
    exact hr
  have hg_lim_camp : MemSquareCampanato α g_lim :=
    ⟨fun x₀ ↦ ⟨ball x₀ 1, ball_mem_nhds x₀ one_pos,
        integrableOn_ball_of_memLp_two (hg_lim_loc2 x₀ 1)⟩,
      hg_lim_camp_le.trans_lt ENNReal.ofReal_lt_top⟩
  have hg_lim_camp_toReal : (squareCampanatoSeminorm α g_lim).toReal ≤ M :=
    ENNReal.toReal_le_of_le_ofReal hM_nn hg_lim_camp_le
  -- Step 4: Match spatial derivatives `fderiv (u · t) x = fderiv (heatExtension g_lim · t) x`.
  have hfderiv_ker_int (x : E) {t : ℝ} (ht : 0 < t) :
      Integrable (fun y : E ↦ fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)) volume ∧
      ∫ y : E, fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) = 0 := by
    have h1 := TauCeti.integrable_iteratedFDeriv_heatKernel (E := E) ht 1
    have hcont_fd : Continuous (fun z : E ↦ fderiv ℝ (TauCeti.heatKernel t : E → ℝ) z) :=
      (TauCeti.contDiff_heatKernel t (k := 1)).continuous_fderiv one_ne_zero
    have hint_z : Integrable (fun z : E ↦ fderiv ℝ (TauCeti.heatKernel t : E → ℝ) z) volume :=
      h1.norm.mono' hcont_fd.aestronglyMeasurable
        (.of_forall fun z ↦ by rw [norm_iteratedFDeriv_one])
    refine ⟨hint_z.comp_sub_left x, ?_⟩
    rw [integral_sub_left_eq_self _ volume x]
    ext v
    have hcomm := (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hint_z
    change (ContinuousLinearMap.apply ℝ ℝ v) (∫ z : E, fderiv ℝ (TauCeti.heatKernel t : E → ℝ) z)
      = 0
    rw [← hcomm]
    have heval : (fun z : E ↦ (ContinuousLinearMap.apply ℝ ℝ v)
          (fderiv ℝ (TauCeti.heatKernel t : E → ℝ) z)) =
        fun z ↦ iteratedFDeriv ℝ 1 (TauCeti.heatKernel t : E → ℝ) z (fun _ ↦ v) := by
      ext z; simp [iteratedFDeriv_one_apply]
    rw [heval, ← ContinuousMultilinearMap.integral_apply h1 (fun _ ↦ v),
      TauCeti.integral_iteratedFDeriv_heatKernel_eq_zero ht one_ne_zero]
    simp
  have hfderiv_eq (x : E) {t : ℝ} (ht : 0 < t) :
      fderiv ℝ (fun z ↦ u z t) x = fderiv ℝ (fun z ↦ heatExtension g_lim z t) x := by
    have hfd_sub_avg {h : E → ℝ} (hh_camp : MemSquareCampanato α h) (c : ℝ) :
        fderiv ℝ (fun z ↦ heatExtension h z t) x =
          ∫ y : E, (h y - c) • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) := by
      have htail := integrable_one_add_norm_rpow_mul_abs_of_memSquareCampanato hα_lt hh_camp
      have hfd := hasFDerivAt_heatExtension_spatial_of_tail hh_camp.1.aestronglyMeasurable
        htail x ht
      rw [hfd.2.fderiv]
      have hker_smul : Integrable
          (fun y : E ↦ c • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)) volume :=
        (hfderiv_ker_int x ht).1.smul c
      have hsub : ∫ y : E, (h y - c) • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) =
          (∫ y : E, h y • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)) -
            c • ∫ y : E, fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) := by
        simp_rw [sub_smul]
        rw [integral_sub hfd.1 hker_smul, integral_smul]
      rw [hsub, (hfderiv_ker_int x ht).2, smul_zero, sub_zero]
    suffices h0 : ‖fderiv ℝ (fun z ↦ u z t) x -
        fderiv ℝ (fun z ↦ heatExtension g_lim z t) x‖ ≤ 0 from
      sub_eq_zero.mp (norm_le_zero_iff.mp h0)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have htend_R : Tendsto (fun R : ℝ ↦
        (2 * C_d * (2 : ℝ) ^ (n + 1) * C_t * M) * R ^ (α - 1)) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_neg_atTop (show 0 < 1 - α by linarith)).const_mul
        (2 * C_d * (2 : ℝ) ^ (n + 1) * C_t * M)
      rw [mul_zero] at h1
      exact h1.congr fun R ↦ by congr 2; ring
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp ((tendsto_order.mp htend_R).2 ε hε)
    set R : ℝ := max (max R₀ (‖x‖ + 1)) 1
    have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hR_ge_R0 : R₀ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
    have hRx : ‖x‖ < R := by
      have h1 : ‖x‖ + 1 ≤ R := (le_max_right R₀ (‖x‖ + 1)).trans (le_max_left _ (1 : ℝ))
      linarith
    have hR_small : (2 * C_d * (2 : ℝ) ^ (n + 1) * C_t * M) * R ^ (α - 1) < ε :=
      hR₀ R hR_ge_R0
    -- Exterior tail bound for any `h ∈ ℒ_{2, n + 2α}` with seminorm `≤ M` on `(ball 0 (2R))ᶜ`.
    have hext_bd {h : E → ℝ} (hh : MemSquareCampanato α h)
        (hhM : (squareCampanatoSeminorm α h).toReal ≤ M) :
        ‖∫ y in (ball (0 : E) (2 * R))ᶜ,
          (h y - ⨍ z in ball (0 : E) (2 * R), h z) •
            fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)‖ ≤
          C_d * (2 : ℝ) ^ (n + 1) * C_t * M * R ^ (α - 1) := by
      set c2R : ℝ := ⨍ z in ball (0 : E) (2 * R), h z
      have htail := integrable_one_add_norm_rpow_mul_abs_of_memSquareCampanato hα_lt hh
      have hsub_tail := integrable_tail_sub_const hh.1.aestronglyMeasurable htail c2R
      have hfd_sub := hasFDerivAt_heatExtension_spatial_of_tail
        (hh.1.aestronglyMeasurable.sub aestronglyMeasurable_const) hsub_tail x ht
      have hint_w : IntegrableOn (fun y : E ↦ ‖y - 0‖ ^ (-(n + 1)) * |h y - c2R|)
          (ball (0 : E) (2 * R))ᶜ volume := by
        set K0 : ℝ := (1 + 2 * R) / (2 * R)
        have hK0 : 0 < K0 := by positivity
        have hcont_w : ContinuousOn (fun y : E ↦ ‖y - 0‖ ^ (-(n + 1))) (ball (0 : E) (2 * R))ᶜ :=
          ((continuous_id.sub continuous_const).norm.continuousOn.rpow_const fun y hy ↦
            Or.inl <| by
              have hge : 2 * R ≤ ‖y‖ := by simpa [mem_ball, dist_zero_right] using hy
              change ‖y - 0‖ ≠ 0; rw [sub_zero]; linarith)
        refine ((hsub_tail.const_mul (K0 ^ (n + 1))).integrableOn).mono'
          ((hcont_w.aestronglyMeasurable measurableSet_ball.compl).mul
            (hh.1.aestronglyMeasurable.restrict.sub aestronglyMeasurable_const).norm)
          (ae_restrict_of_forall_mem measurableSet_ball.compl fun y hy ↦ ?_)
        have hy2R : 2 * R ≤ ‖y‖ := by simpa [mem_ball, dist_zero_right] using hy
        have h1y : 1 + ‖y‖ ≤ K0 * ‖y - 0‖ := by
          rw [sub_zero]
          have hK1 : 1 ≤ K0 := (one_le_div (by positivity)).mpr (by linarith)
          have hKR : 1 + 2 * R = K0 * (2 * R) := (div_mul_cancel₀ _ (by positivity)).symm
          nlinarith [norm_nonneg y]
        rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) ((inv_mul_le_iff₀ hK0).mpr h1y)
          (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])).trans_eq ?_
        rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hK0.le,
          ← Real.rpow_neg hK0.le, neg_neg]
      calc ‖∫ y in (ball (0 : E) (2 * R))ᶜ,
              (h y - c2R) • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)‖
        _ ≤ ∫ y in (ball (0 : E) (2 * R))ᶜ,
              ‖(h y - c2R) • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y in (ball (0 : E) (2 * R))ᶜ,
              (C_d * (2 : ℝ) ^ (n + 1)) * (‖y - 0‖ ^ (-(n + 1)) * |h y - c2R|) := by
            refine setIntegral_mono_on hfd_sub.1.norm.integrableOn (hint_w.const_mul _)
              measurableSet_ball.compl fun y hy ↦ ?_
            have hy2R : 2 * R ≤ ‖y‖ := by simpa [mem_ball, dist_zero_right] using hy
            have hlow : (1 / 2 : ℝ) * ‖y‖ ≤ ‖x - y‖ := by
              have htri := norm_le_norm_sub_add y x
              rw [norm_sub_rev y x] at htri; linarith
            have hxy_ne : x - y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
            have hker : ‖fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)‖ ≤
                C_d * (2 : ℝ) ^ (n + 1) * ‖y - 0‖ ^ (-(n + 1)) := by
              rw [sub_zero]
              refine (hbd_d ht hxy_ne).trans ?_
              rw [mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ hC_d.le
              refine (Real.rpow_le_rpow_of_nonpos (by linarith) hlow
                (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])).trans_eq ?_
              rw [Real.mul_rpow (by positivity) (by positivity), one_div,
                Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg]
            rw [norm_smul, Real.norm_eq_abs]
            calc |h y - c2R| * ‖fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)‖
              _ ≤ |h y - c2R| * (C_d * (2 : ℝ) ^ (n + 1) * ‖y - 0‖ ^ (-(n + 1))) :=
                  mul_le_mul_of_nonneg_left hker (abs_nonneg _)
              _ = _ := by ring
        _ = (C_d * (2 : ℝ) ^ (n + 1)) *
              ∫ y in (ball (0 : E) (2 * R))ᶜ, ‖y - 0‖ ^ (-(n + 1)) * |h y - c2R| :=
            integral_const_mul _ _
        _ ≤ (C_d * (2 : ℝ) ^ (n + 1)) *
              (C_t * R ^ (α - 1) * (squareCampanatoSeminorm α h).toReal) :=
            mul_le_mul_of_nonneg_left (hbd_t hh 0 hR_pos) (by positivity)
        _ ≤ C_d * (2 : ℝ) ^ (n + 1) * C_t * M * R ^ (α - 1) := by
            have := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hhM (by positivity : 0 ≤ C_t * R ^ (α - 1)))
              (by positivity : 0 ≤ C_d * (2 : ℝ) ^ (n + 1))
            linarith
    -- Convergence of the `B(0, 2R)` integral as `k → ∞` via weak `L²(ball 0 (2R))` convergence.
    set B2R : Set E := ball (0 : E) (2 * R)
    set cg : ℝ := ⨍ z in B2R, g_lim z
    let ck_ball : ℕ → ℝ := fun k ↦ ⨍ z in B2R, gseq (σ k) z
    have hck_tendsto : Tendsto ck_ball atTop (𝓝 cg) := by
      have : IsFiniteMeasure (volume.restrict B2R) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      have h1 := hweak_ball (0 : E) (by positivity : 0 < 2 * R) (memLp_const (1 : ℝ))
      simp_rw [mul_one] at h1
      have h2 := h1.const_mul (volume.real B2R)⁻¹
      simpa only [ck_ball, cg, setAverage_eq, smul_eq_mul] using h2
    have hball_tendsto : Tendsto
        (fun k ↦ ∫ y in B2R, (gseq (σ k) y - ck_ball k) •
          fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y))
        atTop
        (𝓝 (∫ y in B2R, (g_lim y - cg) • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y))) := by
      let e := stdOrthonormalBasis ℝ E
      have hcoord (v : E) : Tendsto (fun k ↦
            (∫ y in B2R, (gseq (σ k) y - ck_ball k) •
              fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)) v)
          atTop (𝓝 ((∫ y in B2R, (g_lim y - cg) •
            fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)) v)) := by
        have hker_cont : Continuous (fun y : E ↦
            fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) v) :=
          ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
            (((TauCeti.contDiff_heatKernel t (k := 1)).continuous_fderiv one_ne_zero).comp
              (continuous_const.sub continuous_id)))
        have hker_L2 : MemLp (fun y : E ↦ fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) v) 2
            (volume.restrict B2R) := continuous_memLp_two_ball hker_cont 0 (2 * R)
        have hker_int : IntegrableOn (fun y : E ↦ fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) v)
            B2R volume := integrableOn_ball_of_memLp_two hker_L2
        have happly {h : E → ℝ} (hh : MemLp h 2 (volume.restrict B2R)) (c : ℝ) :
            (∫ y in B2R, (h y - c) • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)) v =
              (∫ y in B2R, h y * (fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) v)) -
                c * ∫ y in B2R, fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) v := by
          have hint_full : IntegrableOn (fun y : E ↦
              (h y - c) • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)) B2R volume := by
            have hker_c : Continuous
                (fun y : E ↦ fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)) :=
              ((TauCeti.contDiff_heatKernel t (k := 1)).continuous_fderiv one_ne_zero).comp
                (continuous_const.sub continuous_id)
            obtain ⟨B0, hB0⟩ := (isCompact_closedBall (0 : E) (2 * R)).exists_bound_of_continuousOn
              hker_c.continuousOn
            have hh_int : IntegrableOn (fun y ↦ h y - c) B2R volume :=
              (integrableOn_ball_of_memLp_two hh).sub (integrableOn_const measure_ball_lt_top.ne)
            refine (hh_int.norm.const_mul (max B0 0)).mono'
              (((hh.aestronglyMeasurable.sub aestronglyMeasurable_const).smul
                hker_c.aestronglyMeasurable))
              (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ ?_)
            rw [norm_smul, Real.norm_eq_abs, mul_comm]
            exact mul_le_mul_of_nonneg_right
              ((hB0 y (ball_subset_closedBall hy)).trans (le_max_left _ _)) (abs_nonneg _)
          have hcomm := (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hint_full
          change (ContinuousLinearMap.apply ℝ ℝ v)
            (∫ y in B2R, (h y - c) • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)) = _
          rw [← hcomm]
          have hrew : (fun y : E ↦ (ContinuousLinearMap.apply ℝ ℝ v) ((h y - c) •
                fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y))) =
              fun y ↦ h y * (fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) v) -
                c * (fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) v) := by
            ext y; simp [sub_mul]
          have hm1 : Integrable (fun y : E ↦
              h y * (fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) v)) (volume.restrict B2R) :=
            hh.integrable_mul hker_L2
          rw [hrew, integral_sub hm1 (hker_int.const_mul c), integral_const_mul]
        simp_rw [happly (hg_loc2 _ 0 (2 * R)), happly (hg_lim_loc2 0 (2 * R))]
        exact (hweak_ball 0 (by positivity) hker_L2).sub (hck_tendsto.mul_const _)
      -- Reconstruct norm convergence in `E →L[ℝ] ℝ` from coordinates on `stdOrthonormalBasis ℝ E`.
      have hrecon (L : E →L[ℝ] ℝ) :
          L = ∑ i : Fin (finrank ℝ E), L (e i) • (InnerProductSpace.toDual ℝ E (e i)) := by
        ext v
        have hv := (e.sum_repr' v).symm
        conv_lhs => rw [hv]
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
          InnerProductSpace.toDual_apply_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_comm]; ring
      have hsum_lim : Tendsto (fun k ↦ ∑ i : Fin (finrank ℝ E),
            ((∫ y in B2R, (gseq (σ k) y - ck_ball k) •
              fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)) (e i)) •
            (InnerProductSpace.toDual ℝ E (e i)))
          atTop (𝓝 (∑ i : Fin (finrank ℝ E),
            ((∫ y in B2R, (g_lim y - cg) •
              fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)) (e i)) •
            (InnerProductSpace.toDual ℝ E (e i)))) := by
        have hcont_sum : Continuous (fun a : Fin (finrank ℝ E) → ℝ ↦
            ∑ i : Fin (finrank ℝ E), a i • (InnerProductSpace.toDual ℝ E (e i))) := by
          refine Finset.univ.induction_on continuous_const fun j s hj ih ↦ ?_
          simp_rw [Finset.sum_insert hj]
          exact ((continuous_apply j).smul continuous_const).add ih
        have hpi : Tendsto (fun k (i : Fin (finrank ℝ E)) ↦
              (∫ y in B2R, (gseq (σ k) y - ck_ball k) •
                fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)) (e i))
            atTop (𝓝 (fun i : Fin (finrank ℝ E) ↦
              (∫ y in B2R, (g_lim y - cg) •
                fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)) (e i))) :=
          tendsto_pi_nhds.mpr fun i ↦ hcoord (e i)
        exact (hcont_sum.tendsto _).comp hpi
      rw [← hrecon (∫ y in B2R, (g_lim y - cg) •
        fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y))] at hsum_lim
      exact hsum_lim.congr fun k ↦ (hrecon _).symm
    -- Continuity of `s ↦ fderiv (u · s) x` at `t`.
    have hu_fd_tendsto : Tendsto (fun k ↦ fderiv ℝ (fun z ↦ u z (t + δ (σ k))) x)
        atTop (𝓝 (fderiv ℝ (fun z ↦ u z t) x)) := by
      let incl : E →L[ℝ] WithLp 2 (E × ℝ) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ E ℝ)
      have hfd_comp (s : ℝ) (hs : 0 < s) :
          fderiv ℝ (fun z ↦ u z s) x =
            (fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, s))).comp incl := by
        have hcd := hu.1.1.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
          (show WithLp.toLp 2 (x, s) ∈ upperHalfSpaceSet E from hs))
        have hmap : HasFDerivAt (fun z : E ↦ WithLp.toLp 2 (z, s)) incl x := by
          have h1 : (fun z : E ↦ WithLp.toLp 2 (z, s)) =
              fun z ↦ incl z + WithLp.toLp 2 ((0 : E), s) := by
            funext z
            apply (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).injective
            ext <;> simp [incl]
          rw [h1]
          exact incl.hasFDerivAt.add_const _
        exact ((hcd.differentiableAt (by norm_num)).hasFDerivAt.comp x hmap).fderiv
      have hcont_fd : ContinuousAt
          (fun s : ℝ ↦ (fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, s))).comp incl) t := by
        have hcd : ContinuousAt (fderiv ℝ (toUpperHalfSpace u)) (WithLp.toLp 2 (x, t)) :=
          (hu.1.1.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E)
            (by norm_num)).continuousAt ((isOpen_upperHalfSpaceSet E).mem_nhds
              (show WithLp.toLp 2 (x, t) ∈ upperHalfSpaceSet E from ht))
        have hmap : ContinuousAt (fun s : ℝ ↦ WithLp.toLp 2 (x, s)) t :=
          ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
            (continuous_const.prodMk continuous_id)).continuousAt
        have hcomp1 : ContinuousAt
            (fun s : ℝ ↦ fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, s))) t :=
          ContinuousAt.comp (g := fderiv ℝ (toUpperHalfSpace u)) hcd hmap
        exact ((ContinuousLinearMap.compL ℝ E (WithLp 2 (E × ℝ)) ℝ).flip incl
          |>.continuous.continuousAt).comp hcomp1
      have hseq : Tendsto (fun k : ℕ ↦ t + δ (σ k)) atTop (𝓝 t) := by
        simpa using tendsto_const_nhds.add (hδ_tendsto.comp hσ_mono.tendsto_atTop)
      have hlim := hcont_fd.tendsto.comp hseq
      rw [← hfd_comp t ht] at hlim
      refine hlim.congr fun k ↦ ?_
      exact (hfd_comp (t + δ (σ k)) (by linarith [hδ_pos (σ k)])).symm
    have hfd_shift (k : ℕ) :
        fderiv ℝ (fun z ↦ u z (t + δ (σ k))) x =
          fderiv ℝ (fun z ↦ heatExtension (gseq (σ k)) z t) x := by
      have heq : (fun z ↦ u z (t + δ (σ k))) =
          fun z ↦ heatExtension (gseq (σ k)) z t + cseq (σ k) := by
        ext z
        rw [heatExtension_timeShift_eq_of_memCaloricCarleson hu (hδ_pos (σ k)) z ht]
        have h1 := heatExtension_sub_const_of_tail (hf_cont (σ k)).aestronglyMeasurable
          (integrable_tail_slice_of_memCaloricCarleson hα_lt hu (hδ_pos (σ k)))
          (cseq (σ k)) z ht
        dsimp only [gseq, fseq] at h1 ⊢; linarith
      rw [heq, fderiv_add_const]
    have hnorm_k (k : ℕ) :
        ‖fderiv ℝ (fun z ↦ u z (t + δ (σ k))) x -
            fderiv ℝ (fun z ↦ heatExtension g_lim z t) x‖ ≤
          ‖(∫ y in B2R, (gseq (σ k) y - ck_ball k) •
              fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)) -
            (∫ y in B2R, (g_lim y - cg) •
              fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y))‖ +
          (2 * C_d * (2 : ℝ) ^ (n + 1) * C_t * M) * R ^ (α - 1) := by
      rw [hfd_shift k, hfd_sub_avg (hg_mem_camp (σ k)) (ck_ball k), hfd_sub_avg hg_lim_camp cg]
      have hint_k : Integrable (fun y : E ↦
          (gseq (σ k) y - ck_ball k) • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)) volume :=
        (hasFDerivAt_heatExtension_spatial_of_tail
          ((hg_cont (σ k)).aestronglyMeasurable.sub aestronglyMeasurable_const)
          (integrable_tail_sub_const (hg_cont (σ k)).aestronglyMeasurable
            (integrable_one_add_norm_rpow_mul_abs_of_memSquareCampanato hα_lt (hg_mem_camp (σ k)))
            (ck_ball k)) x ht).1
      have hint_g : Integrable (fun y : E ↦
          (g_lim y - cg) • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)) volume :=
        (hasFDerivAt_heatExtension_spatial_of_tail
          (hg_lim_meas.sub aestronglyMeasurable_const)
          (integrable_tail_sub_const hg_lim_meas
            (integrable_one_add_norm_rpow_mul_abs_of_memSquareCampanato hα_lt hg_lim_camp)
            cg) x ht).1
      rw [← integral_add_compl (s := B2R) measurableSet_ball hint_k,
        ← integral_add_compl (s := B2R) measurableSet_ball hint_g]
      let I_k_in := ∫ y in B2R, (gseq (σ k) y - ck_ball k) •
        fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)
      let I_k_out := ∫ y in B2Rᶜ, (gseq (σ k) y - ck_ball k) •
        fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)
      let I_g_in := ∫ y in B2R, (g_lim y - cg) •
        fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)
      let I_g_out := ∫ y in B2Rᶜ, (g_lim y - cg) •
        fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)
      change ‖(I_k_in + I_k_out) - (I_g_in + I_g_out)‖ ≤ ‖I_k_in - I_g_in‖ + _
      have hrew : (I_k_in + I_k_out) - (I_g_in + I_g_out) =
          (I_k_in - I_g_in) + (I_k_out - I_g_out) := by abel
      rw [hrew]
      have h1 := norm_add_le (I_k_in - I_g_in) (I_k_out - I_g_out)
      have h2 := norm_sub_le I_k_out I_g_out
      have h3 := hext_bd (hg_mem_camp (σ k)) (hg_camp_toReal (σ k))
      have h4 := hext_bd hg_lim_camp hg_lim_camp_toReal
      linarith
    have hlim_lhs : Tendsto (fun k ↦ ‖fderiv ℝ (fun z ↦ u z (t + δ (σ k))) x -
          fderiv ℝ (fun z ↦ heatExtension g_lim z t) x‖)
        atTop (𝓝 ‖fderiv ℝ (fun z ↦ u z t) x -
          fderiv ℝ (fun z ↦ heatExtension g_lim z t) x‖) :=
      (hu_fd_tendsto.sub tendsto_const_nhds).norm
    have hlim_rhs : Tendsto (fun k ↦
          ‖(∫ y in B2R, (gseq (σ k) y - ck_ball k) •
              fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)) -
            (∫ y in B2R, (g_lim y - cg) •
              fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y))‖ +
          (2 * C_d * (2 : ℝ) ^ (n + 1) * C_t * M) * R ^ (α - 1))
        atTop (𝓝 ((2 * C_d * (2 : ℝ) ^ (n + 1) * C_t * M) * R ^ (α - 1))) := by
      set L_lim := ∫ y in B2R, (g_lim y - cg) • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)
      have h0 : Tendsto (fun k ↦
            ‖(∫ y in B2R, (gseq (σ k) y - ck_ball k) •
                fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)) - L_lim‖)
          atTop (𝓝 0) := by
        have h1 := (hball_tendsto.sub (tendsto_const_nhds (x := L_lim))).norm
        rwa [sub_self, norm_zero] at h1
      simpa only [zero_add] using h0.add tendsto_const_nhds
    exact (le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (.of_forall hnorm_k)).trans hR_small.le
  -- Step 5: `w x t := u x t - heatExtension g_lim x t` is caloric with `∇_x w = 0`, hence constant.
  set w : E → ℝ → ℝ := fun x t ↦ u x t - heatExtension g_lim x t
  have hw_cal : IsCaloricOnUpperHalfSpace w :=
    hu.1.sub (isCaloricOnUpperHalfSpace_heatExtension hα_lt hg_lim_camp)
  have hw_fderiv0 (x : E) {t : ℝ} (ht : 0 < t) : fderiv ℝ (fun z ↦ w z t) x = 0 := by
    have hd1 : DifferentiableAt ℝ (fun z ↦ u z t) x :=
      ((hu.1.1.comp_contDiff ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
        (contDiff_id.prodMk contDiff_const)) fun _ ↦ show 0 < t from ht).differentiable
        (by norm_num)) x
    have hd2 : DifferentiableAt ℝ (fun z ↦ heatExtension g_lim z t) x :=
      (hasFDerivAt_heatExtension_spatial_of_tail hg_lim_meas
        (integrable_one_add_norm_rpow_mul_abs_of_memSquareCampanato hα_lt hg_lim_camp)
        x ht).2.differentiableAt
    rw [show (fun z ↦ w z t) = fun z ↦ u z t - heatExtension g_lim z t from rfl,
      fderiv_fun_sub hd1 hd2, hfderiv_eq x ht, sub_self]
  have hw_const_x (x : E) {t : ℝ} (ht : 0 < t) : w x t = w 0 t := by
    have hdiff : Differentiable ℝ (fun z : E ↦ w z t) :=
      (hw_cal.1.comp_contDiff ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
        (contDiff_id.prodMk contDiff_const)) fun _ ↦ show 0 < t from ht).differentiable
        (by norm_num)
    exact is_const_of_fderiv_eq_zero hdiff (fun z ↦ hw_fderiv0 z ht) x 0
  have hw_const_t {t : ℝ} (ht : 0 < t) : w 0 t = w 0 1 := by
    have hdiff : DifferentiableOn ℝ (fun s : ℝ ↦ w 0 s) (Ioi (0 : ℝ)) := by
      intro s hs
      have hcd := hw_cal.1.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
        (show WithLp.toLp 2 ((0 : E), s) ∈ upperHalfSpaceSet E from hs))
      have hmap : DifferentiableAt ℝ (fun τ : ℝ ↦ WithLp.toLp 2 ((0 : E), τ)) s :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.differentiableAt.comp
          s ((differentiableAt_const (0 : E)).prodMk differentiableAt_id)
      exact ((hcd.differentiableAt (by norm_num)).comp s hmap).differentiableWithinAt
    have hderiv0 : ∀ s ∈ Ioi (0 : ℝ), deriv (fun τ ↦ w 0 τ) s = 0 := fun s hs ↦ by
      rw [hw_cal.2 0 hs, TauCeti.laplacian_eq_traceL]
      have hfd0 : fderiv ℝ (fun z ↦ w z s) = fun _ ↦ (0 : E →L[ℝ] ℝ) :=
        funext fun z ↦ hw_fderiv0 z hs
      rw [hfd0, fderiv_const_apply, map_zero]
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hdiff hderiv0 ht one_pos
  -- Step 6: Set `f x := g_lim x + w 0 1`.
  set c₀ : ℝ := w 0 1
  refine ⟨fun x ↦ g_lim x + c₀, ?_, fun x {t} ht ↦ ?_⟩
  · refine ⟨hg_lim_camp.1.add (locallyIntegrable_const c₀), ?_⟩
    rw [squareCampanatoSeminorm_add_const
      (fun x₀ r ↦ integrableOn_ball_of_memLp_two (hg_lim_loc2 x₀ r)) c₀]
    exact hg_lim_camp.2
  · have hadd : heatExtension (fun y ↦ g_lim y + c₀) x t = heatExtension g_lim x t + c₀ := by
      have h1 := heatExtension_sub_const_of_tail hg_lim_meas
        (integrable_one_add_norm_rpow_mul_abs_of_memSquareCampanato hα_lt hg_lim_camp) (-c₀) x ht
      simpa only [sub_neg_eq_add] using h1
    have hw_eq : u x t - heatExtension g_lim x t = c₀ :=
      (hw_const_x x ht).trans (hw_const_t ht)
    linarith

/-- **Caloric Carleson–Campanato trace theorem** (`\label{thm:uhc-caloric-trace}`(i),
Theorem 3(i)): for `[Nontrivial E]` and `α ∈ (-1, 1)`, a function `u : E → ℝ → ℝ` belongs to
`T^{α, 2}(E × (0, ∞))` if and only if there exists `f ∈ ℒ_{2, n + 2α}(E)` such that
`u x t = heatExtension f x t` for all `x : E` and `t > 0`. -/
theorem memCaloricCarleson_iff_exists_memSquareCampanato [Nontrivial E]
    {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) {u : E → ℝ → ℝ} :
    MemCaloricCarleson α u ↔
      ∃ f : E → ℝ, MemSquareCampanato α f ∧
        ∀ x : E, ∀ {t : ℝ}, 0 < t → u x t = heatExtension f x t := by
  constructor
  · exact exists_memSquareCampanato_heatExtension_eq_of_memCaloricCarleson hα_gt hα_lt
  · rintro ⟨f, hf, hEq⟩
    have hcal_f := memCaloricCarleson_heatExtension hα_lt hf
    have hcal_u : IsCaloricOnUpperHalfSpace u := by
      refine ⟨?_, fun x {t} ht ↦ ?_⟩
      · refine hcal_f.1.1.congr fun z hz ↦ ?_
        simp only [toUpperHalfSpace_apply]
        exact hEq z.fst hz
      · have hdt : (fun s ↦ u x s) =ᶠ[𝓝 t] fun s ↦ heatExtension f x s :=
          Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hEq x hs
        have hdx : (fun y ↦ u y t) = fun y ↦ heatExtension f y t := funext fun y ↦ hEq y ht
        rw [hdt.deriv_eq, hdx]
        exact hcal_f.1.2 x ht
    have hsem_eq : caloricCarlesonSeminorm α u = caloricCarlesonSeminorm α (heatExtension f) := by
      refine ennreal_eq_of_sq_eq ?_
      rw [caloricCarlesonSeminorm_sq, caloricCarlesonSeminorm_sq]
      refine iSup_congr fun x₀ ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
      congr 1
      refine setLIntegral_congr_fun measurableSet_ball fun x _ ↦
        setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hdx : (fun y ↦ u y t) = fun y ↦ heatExtension f y t := funext fun y ↦ hEq y ht.1
      rw [spatialGradNormSq_def, spatialGradNormSq_def, hdx]
    exact ⟨hcal_u, hsem_eq.symm ▸ hcal_f.2⟩

end CaloricTraceExistence

end MeasureTheory
