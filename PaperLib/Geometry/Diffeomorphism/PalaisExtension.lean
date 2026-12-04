module

public import PaperLib.Geometry.Diffeomorphism.EuclideanWhitney
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.SmoothIsotopy.DiscTheorem
import TauCeti.Geometry.Manifold.SmoothIsotopy.Extension
import TauCeti.Geometry.Manifold.SmoothIsotopy.Shrinking

/-!
# Range-Controlled Reparametrizations and Palais's Extension Theorem

This module proves Palais's ambient diffeomorphism extension theorem for smooth embeddings into
Euclidean space (`EuclideanSpace.exists_diffeomorph_comp_padZeros_eqOn_of_open`) along with its
global, equal-dimensional closed-ball, and affine-plus-diffeotopy specializations.

## Main declarations

- `Real.exists_contDiff_strictMono_range_Ioo_eqOn_Icc`: for any `δ > 0`, constructs a $C^\infty$
  strictly increasing diffeomorphism `η : ℝ → ℝ` with `Set.range η = Set.Ioo (-δ) (1 + δ)`,
  `∀ t, 0 < deriv η t`, and `∀ t ∈ Set.Icc 0 1, η t = t`.
- `EuclideanSpace.exists_diffeomorph_comp_padZeros_eqOn_of_open`: Palais's theorem for `n ≤ m`:
  any $C^\infty$ smooth embedding `f` from an open neighborhood `U` of
  `EuclideanSpace.unitCube n` in `EuclideanSpace ℝ (Fin n)` into `EuclideanSpace ℝ (Fin m)` extends
  to a global $C^\infty$ diffeomorphism `F` of `EuclideanSpace ℝ (Fin m)` such that
  `F (EuclideanSpace.padZeros n m hnm x) = f ⟨x, hU hx⟩` for all `x ∈ EuclideanSpace.unitCube n`.
- `EuclideanSpace.exists_diffeomorph_comp_padZeros_eqOn`: global specialization for a $C^\infty$
  smooth embedding `EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` (`n ≤ m`).
- `EuclideanSpace.exists_affine_comp_diffeotopy_eqOn_closedBall_of_open`: equal-dimensional
  closed-ball decomposition expressing the extension as an invertible affine map followed by the
  final slice of a compactly supported $C^\infty$ diffeotopy.
- `EuclideanSpace.exists_diffeomorph_eqOn_closedBall_of_open`: equal-dimensional specialization
  extending a $C^\infty$ smooth embedding on an open neighborhood of
  `Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R` (`R > 0`) to a global $C^\infty$
  self-diffeomorphism of `EuclideanSpace ℝ (Fin d)`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

namespace Real

/-! ### 1. Range-Controlled Smooth Reparametrization of the Real Line -/

private def rightTailWeight (u : ℝ) : ℝ :=
  (1 - Real.smoothTransition u) + Real.smoothTransition u * Real.exp (-u)

private lemma contDiff_rightTailWeight : ContDiff ℝ ∞ rightTailWeight :=
  (contDiff_const.sub Real.smoothTransition.contDiff).add
    (Real.smoothTransition.contDiff.mul (Real.contDiff_exp.comp contDiff_neg))

private lemma rightTailWeight_nonpos {u : ℝ} (hu : u ≤ 0) : rightTailWeight u = 1 := by
  simp [rightTailWeight, Real.smoothTransition.zero_of_nonpos hu]

private lemma rightTailWeight_one_le {u : ℝ} (hu : 1 ≤ u) :
    rightTailWeight u = Real.exp (-u) := by
  simp [rightTailWeight, Real.smoothTransition.one_of_one_le hu]

private lemma rightTailWeight_pos (u : ℝ) : 0 < rightTailWeight u := by
  rcases le_or_gt u 0 with hu | hu
  · rw [rightTailWeight_nonpos hu]
    exact zero_lt_one
  · rcases le_or_gt 1 u with hu1 | hu1
    · rw [rightTailWeight_one_le hu1]
      exact Real.exp_pos (-u)
    · have h1 : 0 < 1 - Real.smoothTransition u :=
        sub_pos.2 (Real.smoothTransition.lt_one_of_lt_one hu1)
      have h2 : 0 ≤ Real.smoothTransition u * Real.exp (-u) :=
        mul_nonneg (Real.smoothTransition.nonneg u) (Real.exp_pos (-u)).le
      exact add_pos_of_pos_of_nonneg h1 h2

private lemma integral_rightTailWeight_eq {IPlus b : ℝ}
    (hI : IPlus = (∫ u in (0 : ℝ)..1, rightTailWeight u) + Real.exp (-1)) (hb : 1 ≤ b) :
    (∫ u in (0 : ℝ)..b, rightTailWeight u) = IPlus - Real.exp (-b) := by
  have hi1 : IntervalIntegrable rightTailWeight MeasureTheory.volume 0 1 :=
    contDiff_rightTailWeight.continuous.intervalIntegrable 0 1
  have hi2 : IntervalIntegrable rightTailWeight MeasureTheory.volume 1 b :=
    contDiff_rightTailWeight.continuous.intervalIntegrable 1 b
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hcongr : (∫ u in (1 : ℝ)..b, rightTailWeight u) = ∫ u in (1 : ℝ)..b, Real.exp (-u) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hb] at hu
    exact rightTailWeight_one_le hu.1
  have hexp : (∫ u in (1 : ℝ)..b, Real.exp (-u)) = Real.exp (-1) - Real.exp (-b) := by
    have hderiv : ∀ u ∈ Set.uIcc (1 : ℝ) b,
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-u)) u := fun u _ ↦ by
      simpa using ((hasDerivAt_neg u).exp).fun_neg
    have hint : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-u)) MeasureTheory.volume 1 b :=
      (Real.continuous_exp.comp continuous_neg).intervalIntegrable 1 b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  rw [hcongr, hexp, hI]
  ring

/-- For any `δ > 0`, there exists a $C^\infty$ strictly increasing diffeomorphism `η : ℝ → ℝ`
onto `Set.Ioo (-δ) (1 + δ)` with `∀ t, 0 < deriv η t` and `η t = t` for all `t ∈ Set.Icc 0 1`. -/
theorem exists_contDiff_strictMono_range_Ioo_eqOn_Icc {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ StrictMono η ∧
      Set.range η = Set.Ioo (-δ) (1 + δ) ∧ (∀ t, 0 < deriv η t) ∧
      ∀ t ∈ Set.Icc 0 1, η t = t := by
  let IPlus : ℝ := (∫ u in (0 : ℝ)..1, rightTailWeight u) + Real.exp (-1)
  have hIPlus_pos : 0 < IPlus := by
    have hnn : 0 ≤ ∫ u in (0 : ℝ)..1, rightTailWeight u :=
      intervalIntegral.integral_nonneg zero_le_one fun u _ ↦ (rightTailWeight_pos u).le
    exact add_pos_of_nonneg_of_pos hnn (Real.exp_pos (-1))
  let c : ℝ := IPlus / δ
  have hc_pos : 0 < c := div_pos hIPlus_pos hδ
  let w : ℝ → ℝ := fun s ↦ rightTailWeight (c * (s - 1)) + rightTailWeight (c * (-s)) - 1
  have hw_smooth : ContDiff ℝ ∞ w :=
    ((contDiff_rightTailWeight.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).add
      (contDiff_rightTailWeight.comp (contDiff_const.mul contDiff_neg))).sub contDiff_const
  have hw_Icc : ∀ s ∈ Set.Icc (0 : ℝ) 1, w s = 1 := fun s hs ↦ by
    have h1 : rightTailWeight (c * (s - 1)) = 1 :=
      rightTailWeight_nonpos (mul_nonpos_of_nonneg_of_nonpos hc_pos.le (sub_nonpos.2 hs.2))
    have h2 : rightTailWeight (c * (-s)) = 1 :=
      rightTailWeight_nonpos (mul_nonpos_of_nonneg_of_nonpos hc_pos.le (neg_nonpos.2 hs.1))
    dsimp only [w]
    rw [h1, h2]
    ring
  have hw_one_le : ∀ s : ℝ, 1 ≤ s → w s = rightTailWeight (c * (s - 1)) := fun s hs ↦ by
    have h2 : rightTailWeight (c * (-s)) = 1 :=
      rightTailWeight_nonpos (mul_nonpos_of_nonneg_of_nonpos hc_pos.le (by linarith))
    dsimp only [w]
    rw [h2]
    ring
  have hw_nonpos : ∀ s : ℝ, s ≤ 0 → w s = rightTailWeight (c * (-s)) := fun s hs ↦ by
    have h1 : rightTailWeight (c * (s - 1)) = 1 :=
      rightTailWeight_nonpos (mul_nonpos_of_nonneg_of_nonpos hc_pos.le (by linarith))
    dsimp only [w]
    rw [h1]
    ring
  have hw_pos : ∀ s : ℝ, 0 < w s := fun s ↦ by
    rcases le_or_gt s 0 with hs | hs
    · rw [hw_nonpos s hs]
      exact rightTailWeight_pos _
    · rcases le_or_gt s 1 with hs1 | hs1
      · rw [hw_Icc s ⟨hs.le, hs1⟩]
        exact zero_lt_one
      · rw [hw_one_le s hs1.le]
        exact rightTailWeight_pos _
  let η : ℝ → ℝ := fun t ↦ 1 / 2 + ∫ s in (1 / 2 : ℝ)..t, w s
  have hη_deriv : ∀ t : ℝ, HasDerivAt η (w t) t := fun t ↦
    (hw_smooth.continuous.integral_hasStrictDerivAt (1 / 2) t).hasDerivAt.const_add (1 / 2 : ℝ)
  have hη_smooth : ContDiff ℝ ∞ η :=
    contDiff_infty_iff_deriv.2 ⟨fun t ↦ (hη_deriv t).differentiableAt,
      (funext fun t ↦ (hη_deriv t).deriv) ▸ hw_smooth⟩
  have hη_deriv_pos : ∀ t : ℝ, 0 < deriv η t := fun t ↦ by
    rw [(hη_deriv t).deriv]
    exact hw_pos t
  have hη_strictMono : StrictMono η := strictMono_of_deriv_pos hη_deriv_pos
  have hη_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, η t = t := fun t ht ↦ by
    have hcongr : (∫ s in (1 / 2 : ℝ)..t, w s) = ∫ _ in (1 / 2 : ℝ)..t, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      exact hw_Icc s (Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ht hs)
    simp only [η, hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  have hη_top : ∀ t : ℝ, 1 + c⁻¹ ≤ t →
      η t = 1 + δ - (δ / IPlus) * Real.exp (-c * (t - 1)) := fun t ht ↦ by
    have ht1 : 1 ≤ t := by
      have : 0 < c⁻¹ := inv_pos.2 hc_pos
      linarith
    have hi1 : IntervalIntegrable w MeasureTheory.volume (1 / 2) 1 :=
      hw_smooth.continuous.intervalIntegrable (1 / 2) 1
    have hi2 : IntervalIntegrable w MeasureTheory.volume 1 t :=
      hw_smooth.continuous.intervalIntegrable 1 t
    have hη1 : η 1 = 1 := hη_Icc 1 ⟨zero_le_one, le_rfl⟩
    have hsplit : η t = 1 + ∫ s in (1 : ℝ)..t, w s := by
      dsimp only [η]
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have h1 : (1 : ℝ) / 2 + ∫ s in (1 / 2 : ℝ)..1, w s = 1 := hη1
      linarith
    have hcongr : (∫ s in (1 : ℝ)..t, w s) = ∫ s in (1 : ℝ)..t, rightTailWeight (c * s - c) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht1] at hs
      rw [hw_one_le s hs.1, mul_sub, mul_one]
    have hcomp : (∫ s in (1 : ℝ)..t, rightTailWeight (c * s - c)) =
        c⁻¹ * ∫ u in (0 : ℝ)..(c * (t - 1)), rightTailWeight u := by
      rw [intervalIntegral.integral_comp_mul_sub rightTailWeight hc_pos.ne', smul_eq_mul]
      ring_nf
    have hct : 1 ≤ c * (t - 1) := by
      calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc_pos.ne').symm
        _ ≤ c * (t - 1) := mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
    rw [hsplit, hcongr, hcomp, integral_rightTailWeight_eq rfl hct]
    have hc_inv : c⁻¹ = δ / IPlus := by
      simp [c, inv_div]
    rw [hc_inv]
    have hmul : (δ / IPlus) * IPlus = δ := div_mul_cancel₀ δ hIPlus_pos.ne'
    calc 1 + ((δ / IPlus) * (IPlus - Real.exp (-(c * (t - 1)))))
        = 1 + ((δ / IPlus) * IPlus - (δ / IPlus) * Real.exp (-c * (t - 1))) := by ring_nf
      _ = 1 + δ - (δ / IPlus) * Real.exp (-c * (t - 1)) := by rw [hmul]; ring
  have hη_bot : ∀ t : ℝ, t ≤ -c⁻¹ →
      η t = -δ + (δ / IPlus) * Real.exp (c * t) := fun t ht ↦ by
    have ht0 : t ≤ 0 := by
      have : 0 < c⁻¹ := inv_pos.2 hc_pos
      linarith
    have hi1 : IntervalIntegrable w MeasureTheory.volume t 0 :=
      hw_smooth.continuous.intervalIntegrable t 0
    have hi2 : IntervalIntegrable w MeasureTheory.volume 0 (1 / 2) :=
      hw_smooth.continuous.intervalIntegrable 0 (1 / 2)
    have hη0 : η 0 = 0 := hη_Icc 0 ⟨le_rfl, zero_le_one⟩
    have hsplit : η t = -(∫ s in t..0, w s) := by
      have h0 : 0 = 1 / 2 + ∫ s in (1 / 2 : ℝ)..0, w s := hη0.symm
      have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hsymm : (∫ s in (0 : ℝ)..(1 / 2 : ℝ), w s) = -(∫ s in (1 / 2 : ℝ)..0, w s) :=
        intervalIntegral.integral_symm (1 / 2) 0
      linarith [show η t = 1 / 2 - ∫ s in t..(1 / 2 : ℝ), w s by
        dsimp [η]
        rw [intervalIntegral.integral_symm (1 / 2) t]
        ring]
    have hcongr : (∫ s in t..0, w s) =
        ∫ s in t..0, rightTailWeight ((-c) * s - 0) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht0] at hs
      rw [hw_nonpos s hs.2]
      ring_nf
    have hcomp : (∫ s in t..0, rightTailWeight ((-c) * s - 0)) =
        c⁻¹ * ∫ u in (0 : ℝ)..(-c * t), rightTailWeight u := by
      rw [intervalIntegral.integral_comp_mul_sub rightTailWeight (neg_ne_zero.2 hc_pos.ne'),
        smul_eq_mul, intervalIntegral.integral_symm ((-c) * 0 - 0) ((-c) * t - 0)]
      ring_nf
    have hct : 1 ≤ -c * t := by
      calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc_pos.ne').symm
        _ ≤ c * (-t) := mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
        _ = -c * t := by ring
    rw [hsplit, hcongr, hcomp, integral_rightTailWeight_eq rfl hct]
    have hc_inv : c⁻¹ = δ / IPlus := by simp [c, inv_div]
    rw [hc_inv]
    have hmul : (δ / IPlus) * IPlus = δ := div_mul_cancel₀ δ hIPlus_pos.ne'
    calc -((δ / IPlus) * (IPlus - Real.exp (-(-c * t))))
        = -((δ / IPlus) * IPlus - (δ / IPlus) * Real.exp (c * t)) := by ring_nf
      _ = -δ + (δ / IPlus) * Real.exp (c * t) := by rw [hmul]; ring
  refine ⟨η, hη_smooth, hη_strictMono, ?_, hη_deriv_pos, hη_Icc⟩
  ext y
  rw [Set.mem_range, Set.mem_Ioo]
  constructor
  · rintro ⟨t, rfl⟩
    let t₁ : ℝ := max (t + 1) (1 + c⁻¹)
    let t₀ : ℝ := min (t - 1) (-c⁻¹)
    have ht₁ : η t < η t₁ := hη_strictMono (lt_of_lt_of_le (lt_add_one t) (le_max_left _ _))
    have ht₀ : η t₀ < η t := hη_strictMono (lt_of_le_of_lt (min_le_left _ _) (sub_one_lt t))
    rw [hη_top t₁ (le_max_right _ _)] at ht₁
    rw [hη_bot t₀ (min_le_right _ _)] at ht₀
    have hpos1 : 0 < (δ / IPlus) * Real.exp (-c * (t₁ - 1)) :=
      mul_pos (div_pos hδ hIPlus_pos) (Real.exp_pos _)
    have hpos0 : 0 < (δ / IPlus) * Real.exp (c * t₀) :=
      mul_pos (div_pos hδ hIPlus_pos) (Real.exp_pos _)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hy0, hy1⟩
    have hK : 0 < δ / IPlus := div_pos hδ hIPlus_pos
    obtain ⟨M₁, hM₁⟩ := (Filter.tendsto_atTop_atTop.1 Real.tendsto_exp_atTop)
      ((δ / IPlus) / (1 + δ - y) + 1)
    let t₁ : ℝ := max (1 + c⁻¹) (1 + c⁻¹ * max M₁ 0)
    have ht₁_ge : 1 + c⁻¹ ≤ t₁ := le_max_left _ _
    have ht₁_M : M₁ ≤ c * (t₁ - 1) := by
      have h1 : c⁻¹ * M₁ ≤ t₁ - 1 := by
        calc c⁻¹ * M₁ ≤ c⁻¹ * max M₁ 0 :=
              mul_le_mul_of_nonneg_left (le_max_left M₁ 0) (inv_pos.2 hc_pos).le
          _ ≤ t₁ - 1 := by linarith [le_max_right (1 + c⁻¹) (1 + c⁻¹ * max M₁ 0)]
      calc M₁ = c * (c⁻¹ * M₁) := by rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
        _ ≤ c * (t₁ - 1) := mul_le_mul_of_nonneg_left h1 hc_pos.le
    have hlt₁ : y < η t₁ := by
      rw [hη_top t₁ ht₁_ge]
      have hexp_ge : (δ / IPlus) / (1 + δ - y) + 1 ≤ Real.exp (c * (t₁ - 1)) := hM₁ _ ht₁_M
      have hexp_pos : 0 < Real.exp (c * (t₁ - 1)) := Real.exp_pos _
      have hlt_exp : (δ / IPlus) / (1 + δ - y) < Real.exp (c * (t₁ - 1)) := by linarith
      have hsub_pos : 0 < 1 + δ - y := by linarith
      have hprod : (δ / IPlus) * Real.exp (-c * (t₁ - 1)) < 1 + δ - y := by
        rw [show -c * (t₁ - 1) = -(c * (t₁ - 1)) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_lt_comm₀ hexp_pos hsub_pos]
        exact hlt_exp
      linarith
    obtain ⟨M₀, hM₀⟩ := (Filter.tendsto_atTop_atTop.1 Real.tendsto_exp_atTop)
      ((δ / IPlus) / (y + δ) + 1)
    let t₀ : ℝ := min (-c⁻¹) (-(c⁻¹ * max M₀ 0))
    have ht₀_le : t₀ ≤ -c⁻¹ := min_le_left _ _
    have ht₀_M : M₀ ≤ -c * t₀ := by
      have h0 : c⁻¹ * M₀ ≤ -t₀ := by
        calc c⁻¹ * M₀ ≤ c⁻¹ * max M₀ 0 :=
              mul_le_mul_of_nonneg_left (le_max_left M₀ 0) (inv_pos.2 hc_pos).le
          _ ≤ -t₀ := by linarith [min_le_right (-c⁻¹) (-(c⁻¹ * max M₀ 0))]
      calc M₀ = c * (c⁻¹ * M₀) := by rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
        _ ≤ c * (-t₀) := mul_le_mul_of_nonneg_left h0 hc_pos.le
        _ = -c * t₀ := by ring
    have hlt₀ : η t₀ < y := by
      rw [hη_bot t₀ ht₀_le]
      have hexp_ge : (δ / IPlus) / (y + δ) + 1 ≤ Real.exp (-c * t₀) := hM₀ _ ht₀_M
      have hexp_pos : 0 < Real.exp (-c * t₀) := Real.exp_pos _
      have hlt_exp : (δ / IPlus) / (y + δ) < Real.exp (-c * t₀) := by linarith
      have hadd_pos : 0 < y + δ := by linarith
      have hprod : (δ / IPlus) * Real.exp (c * t₀) < y + δ := by
        rw [show c * t₀ = -(-c * t₀) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_lt_comm₀ hexp_pos hadd_pos]
        exact hlt_exp
      linarith
    have ht₀₁ : t₀ ≤ t₁ := by
      have : 0 < c⁻¹ := inv_pos.2 hc_pos
      linarith
    obtain ⟨t, -, rfl⟩ := intermediate_value_Icc ht₀₁ hη_smooth.continuous.continuousOn
      ⟨hlt₀.le, hlt₁.le⟩
    exact ⟨t, rfl⟩

end Real

namespace EuclideanSpace

open TauCeti

/-! ### 2. Coordinatewise Box Diffeomorphisms and Local Thickening -/

private def openBox (d : ℕ) (a b : ℝ) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) where
  carrier := {x | ∀ i, x i ∈ Set.Ioo a b}
  is_open' := by
    have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioo a b} =
        ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Ioo a b := by
      ext x
      simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)

private lemma mem_openBox_iff {d : ℕ} {a b : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openBox d a b ↔ ∀ i, x i ∈ Set.Ioo a b :=
  Iff.rfl

private def closedBox (d : ℕ) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc a b}

private lemma isCompact_closedBox (d : ℕ) (a b : ℝ) : IsCompact (closedBox d a b) := by
  have himg : closedBox d a b =
      (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).symm ''
        (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc a b) := by
    ext x
    simp only [closedBox, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ,
      true_implies]
    refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact hy
  rw [himg]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).symm.continuous

private def coordProj (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ) :
      EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ))

/-- Upgrade a strictly increasing $C^\infty$ diffeomorphism `η : ℝ → ℝ` onto `Set.Ioo a b` with
everywhere positive derivative to a $C^\infty$ diffeomorphism
`EuclideanSpace ℝ (Fin d) ≃ₘ^∞ openBox d a b`. -/
private def boxDiffeomorphOfReal (d : ℕ) {a b : ℝ} (η : ℝ → ℝ)
    (hη_smooth : ContDiff ℝ ∞ η) (hη_mono : StrictMono η)
    (hη_range : Set.range η = Set.Ioo a b) (hη_deriv : ∀ t, 0 < deriv η t) :
    EuclideanSpace ℝ (Fin d) ≃ₘ^∞⟮
      𝓘(ℝ, EuclideanSpace ℝ (Fin d)), 𝓘(ℝ, EuclideanSpace ℝ (Fin d))⟯
      openBox d a b := by
  let e₁ : ℝ ≃o Set.Ioo a b :=
    { toEquiv := Equiv.ofBijective (fun t ↦ ⟨η t, hη_range ▸ Set.mem_range_self t⟩)
        ⟨fun _ _ hst ↦ hη_mono.injective (congrArg Subtype.val hst),
         fun ⟨y, hy⟩ ↦ by
           obtain ⟨t, rfl⟩ := hη_range.symm ▸ hy
           exact ⟨t, rfl⟩⟩
      map_rel_iff' := @fun _ _ ↦ hη_mono.le_iff_le }
  let ηInv : ℝ → ℝ := fun y ↦ if hy : y ∈ Set.Ioo a b then (e₁.symm ⟨y, hy⟩ : ℝ) else 0
  have hηInv_right : ∀ y ∈ Set.Ioo a b, η (ηInv y) = y := fun y hy ↦ by
    simp only [ηInv, hy, ↓reduceDIte]
    exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hy⟩)
  have hηInv_left : ∀ t : ℝ, ηInv (η t) = t := fun t ↦ by
    have ht : η t ∈ Set.Ioo a b := hη_range ▸ Set.mem_range_self t
    simp only [ηInv, ht, ↓reduceDIte]
    exact e₁.symm_apply_apply t
  have hηInv_smooth : ContDiffOn ℝ ∞ ηInv (Set.Ioo a b) := by
    intro y₀ hy₀
    let t₀ : ℝ := ηInv y₀
    have ht₀_eq : η t₀ = y₀ := hηInv_right y₀ hy₀
    let L₀ : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ
      (Units.mk0 (deriv η t₀) (hη_deriv t₀).ne')
    have hL₀ : (L₀ : ℝ →L[ℝ] ℝ) = fderiv ℝ η t₀ := by
      rw [(hη_smooth.differentiable (by simp) t₀).hasDerivAt.hasFDerivAt.fderiv]
      ext
      simp [L₀, ContinuousLinearEquiv.unitsEquivAut_apply, smul_eq_mul]
    obtain ⟨Θ, hΘ_coe, ht₀Θ, -, hΘ_symm⟩ :=
      TauCeti.ContDiffOn.exists_openPartialHomeomorph hη_smooth.contDiffOn isOpen_univ
        (Set.mem_univ t₀) (by simp) hL₀
    have hy₀_target : y₀ ∈ Θ.target := by
      rw [← ht₀_eq, ← hΘ_coe]
      exact Θ.map_source ht₀Θ
    have hcont_sub : Continuous (fun y : Set.Ioo a b ↦ (e₁.symm y : ℝ)) :=
      e₁.toHomeomorph.symm.continuous
    obtain ⟨U₀, hU₀_open, hU₀_eq⟩ := isOpen_induced_iff.1
      (Θ.open_source.preimage hcont_sub)
    let W : Set ℝ := (U₀ ∩ Set.Ioo a b) ∩ Θ.target
    have hW_open : IsOpen W := (hU₀_open.inter isOpen_Ioo).inter Θ.open_target
    have hy₀W : y₀ ∈ W := by
      refine ⟨⟨?_, hy₀⟩, hy₀_target⟩
      have ht₀_val : t₀ = (e₁.symm ⟨y₀, hy₀⟩ : ℝ) := by
        dsimp only [t₀, ηInv]
        split_ifs
        rfl
      have hmem : (⟨y₀, hy₀⟩ : Set.Ioo a b) ∈
          (fun y : Set.Ioo a b ↦ (e₁.symm y : ℝ)) ⁻¹' Θ.source := by
        change (e₁.symm ⟨y₀, hy₀⟩ : ℝ) ∈ Θ.source
        exact ht₀_val ▸ ht₀Θ
      rwa [← hU₀_eq] at hmem
    have hev : ηInv =ᶠ[𝓝 y₀] Θ.symm := by
      filter_upwards [hW_open.mem_nhds hy₀W] with y hy
      have hy_src : ηInv y ∈ Θ.source := by
        have hmem : (⟨y, hy.1.2⟩ : Set.Ioo a b) ∈
            (Subtype.val : Set.Ioo a b → ℝ) ⁻¹' U₀ := hy.1.1
        rw [hU₀_eq] at hmem
        have hy_val : ηInv y = (e₁.symm ⟨y, hy.1.2⟩ : ℝ) := by
          dsimp only [ηInv]
          split_ifs with h
          · rfl
          · exact absurd hy.1.2 h
        rw [hy_val]
        exact hmem
      have hΘ_app : Θ (ηInv y) = y := by
        rw [hΘ_coe]
        exact hηInv_right y hy.1.2
      calc ηInv y = Θ.symm (Θ (ηInv y)) := (Θ.left_inv hy_src).symm
        _ = Θ.symm y := by rw [hΘ_app]
    exact ((hΘ_symm.contDiffAt (Θ.open_target.mem_nhds hy₀_target)).congr_of_eventuallyEq
      hev).contDiffWithinAt
  let eBox : EuclideanSpace ℝ (Fin d) ≃ openBox d a b :=
    { toFun := fun x ↦ ⟨WithLp.toLp 2 (fun i ↦ η (x i)),
        mem_openBox_iff.2 fun i ↦ hη_range ▸ Set.mem_range_self (x i)⟩
      invFun := fun y ↦ WithLp.toLp 2 (fun i ↦ ηInv (y.1 i))
      left_inv := fun x ↦ by
        ext i
        exact hηInv_left (x i)
      right_inv := fun y ↦ by
        ext i
        exact hηInv_right (y.1 i) (y.2 i) }
  have h_toFun : ContMDiff
      𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
      (eBox : EuclideanSpace ℝ (Fin d) → openBox d a b) := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
    change ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
      (fun x : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (fun i ↦ η (x i)))
    rw [contMDiff_iff_contDiff]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.2 fun i ↦ hη_smooth.comp (coordProj d i).contDiff)
  have h_invFun : ContMDiff
      𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
      (eBox.symm : openBox d a b → EuclideanSpace ℝ (Fin d)) := by
    intro y
    let invFun : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ WithLp.toLp 2 (fun i ↦ ηInv (z i))
    have hcd : ContDiffOn ℝ ∞ invFun (openBox d a b) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.contDiff.comp_contDiffOn
        (contDiffOn_pi.2 fun i ↦
          hηInv_smooth.comp (coordProj d i).contDiff.contDiffOn fun z hz ↦ hz i)
    have hmdAt : ContMDiffAt
        𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
        invFun y.1 :=
      (contMDiffOn_iff_contDiffOn.2 hcd).contMDiffAt
        ((openBox d a b).isOpen.mem_nhds y.2)
    exact contMDiffAt_subtype_iff.2 hmdAt
  exact ⟨eBox, h_toFun, h_invFun⟩

private def splitPadEquiv (n m : ℕ) (hnm : n ≤ m) :
    EuclideanSpace ℝ (Fin m) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (m - n)) where
  toFun z :=
    (EuclideanSpace.projPrefix m n hnm z,
     WithLp.toLp 2 fun j : Fin (m - n) ↦ z ⟨n + j, by omega⟩)
  invFun p := WithLp.toLp 2 fun i : Fin m ↦
    if hi : (i : ℕ) < n then p.1 ⟨i, hi⟩ else p.2 ⟨i - n, by omega⟩
  left_inv z := by
    ext i
    simp only [EuclideanSpace.projPrefix_apply]
    split_ifs with hi
    · rfl
    · exact congrArg z (Fin.ext (by dsimp; omega))
  right_inv p := by
    refine Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_)
    · simp [i.isLt]
    · have hnot : ¬ (n + (i : ℕ) < n) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp; omega))
  map_add' x y := by
    refine Prod.ext (PiLp.ext fun i ↦ rfl) (PiLp.ext fun i ↦ rfl)
  map_smul' c x := by
    refine Prod.ext (PiLp.ext fun i ↦ rfl) (PiLp.ext fun i ↦ rfl)
  continuous_toFun :=
    (EuclideanSpace.projPrefix m n hnm).continuous.prodMk
      ((PiLp.uniformContinuous_toLp 2 _).continuous.comp
        (continuous_pi fun j ↦
          PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) ⟨n + j, by omega⟩))
  continuous_invFun := by
    refine (PiLp.uniformContinuous_toLp 2 _).continuous.comp (continuous_pi fun i ↦ ?_)
    split_ifs
    · exact (PiLp.continuous_apply 2 _ _).comp continuous_fst
    · exact (PiLp.continuous_apply 2 _ _).comp continuous_snd

private lemma splitPadEquiv_symm_padZeros (n m : ℕ) (hnm : n ≤ m)
    (x : EuclideanSpace ℝ (Fin n)) :
    (splitPadEquiv n m hnm).symm (x, 0) = EuclideanSpace.padZeros n m hnm x := by
  ext i
  by_cases hi : (i : ℕ) < n
  · have h1 : EuclideanSpace.padZeros n m hnm x i = x ⟨i, hi⟩ := by
      change EuclideanSpace.padZeros n m hnm x (Fin.castLE hnm ⟨i, hi⟩) = x ⟨i, hi⟩
      rw [EuclideanSpace.padZeros_apply_castLE]
    rw [h1]
    change (if h : (i : ℕ) < n then x ⟨i, h⟩ else
      (0 : EuclideanSpace ℝ (Fin (m - n))) ⟨i - n, by omega⟩) = x ⟨i, hi⟩
    split_ifs
    rfl
  · have h2 : EuclideanSpace.padZeros n m hnm x i = 0 :=
      EuclideanSpace.padZeros_apply_of_le n m hnm x (not_lt.1 hi)
    rw [h2]
    change (if h : (i : ℕ) < n then x ⟨i, h⟩ else
      (0 : EuclideanSpace ℝ (Fin (m - n))) ⟨i - n, by omega⟩) = 0
    split_ifs
    rfl

private def reflectFirstEquiv (m : ℕ) (hm : 0 < m) :
    EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun z := WithLp.toLp 2 fun i : Fin m ↦ if i = ⟨0, hm⟩ then -z i else z i
  invFun z := WithLp.toLp 2 fun i : Fin m ↦ if i = ⟨0, hm⟩ then -z i else z i
  left_inv z := by
    ext i
    dsimp only
    split_ifs <;> simp
  right_inv z := by
    ext i
    dsimp only
    split_ifs <;> simp
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring
  continuous_toFun := by
    refine (PiLp.uniformContinuous_toLp 2 _).continuous.comp (continuous_pi fun i ↦ ?_)
    split_ifs
    · exact (PiLp.continuous_apply 2 _ i).neg
    · exact PiLp.continuous_apply 2 _ i
  continuous_invFun := by
    refine (PiLp.uniformContinuous_toLp 2 _).continuous.comp (continuous_pi fun i ↦ ?_)
    split_ifs
    · exact (PiLp.continuous_apply 2 _ i).neg
    · exact PiLp.continuous_apply 2 _ i

private lemma det_reflectFirstEquiv (m : ℕ) (hm : 0 < m) :
    (reflectFirstEquiv m hm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)).det =
      -1 := by
  let b := PiLp.basisFun 2 ℝ (Fin m)
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b
      (reflectFirstEquiv m hm :
        EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)).toLinearMap =
      Matrix.diagonal (fun j : Fin m ↦ if j = ⟨0, hm⟩ then (-1 : ℝ) else 1) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearEquiv.coe_coe, reflectFirstEquiv, ContinuousLinearEquiv.coe_mk,
      b, PiLp.basisFun_apply, PiLp.basisFun_repr, Matrix.diagonal_apply]
    by_cases hj : j = ⟨0, hm⟩ <;> by_cases hij : i = j <;>
      by_cases hi : i = ⟨0, hm⟩ <;> simp [hj, hij, hi, eq_comm]
  rw [hmat, Matrix.det_diagonal, Finset.prod_eq_single ⟨0, hm⟩]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hmem
    exact (hmem (Finset.mem_univ (⟨0, hm⟩ : Fin m))).elim

private lemma norm_le_nat_mul_of_forall_abs_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {M : ℝ} (hM : 0 ≤ M) (hx : ∀ i : Fin d, |x i| ≤ M) :
    ‖x‖ ≤ (d : ℝ) * M := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
  have hd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast (Nat.le_self_pow two_ne_zero d)
  calc ∑ i : Fin d, (x i) ^ 2
      ≤ ∑ _ : Fin d, M ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ sq_le_sq' (abs_le.1 (hx i)).1 (abs_le.1 (hx i)).2
    _ = (d : ℝ) * M ^ 2 := by simp
    _ ≤ ((d : ℝ) * M) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg M]

private def openLiftCompEmbedding {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {U V : TopologicalSpace.Opens E} (e : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E)
    (he : ∀ x ∈ U, e x ∈ V)
    (f : SmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ V E') :
    SmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ U E' := by
  let φ : U → V := fun x ↦ ⟨e x.1, he x.1 x.2⟩
  have hcoe : (Subtype.val : V → E) ∘ φ = e ∘ Subtype.val := rfl
  have hcd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff, hcoe]
    exact e.contMDiff.comp contMDiff_subtype_val
  have himm_amb : Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      ((Subtype.val : V → E) ∘ φ) := by
    rw [hcoe]
    exact (Manifold.IsSmoothEmbedding.of_opens U).isImmersion.comp_diffeomorph e
  have himm_φ : Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ := by
    refine hcd.isImmersion_of_injective_mfderiv (by simp) fun x u v huv ↦ ?_
    refine himm_amb.mfderiv_injective (by simp) x ?_
    rw [TauCeti.Manifold.mfderiv_subtype_val_comp_apply,
      TauCeti.Manifold.mfderiv_subtype_val_comp_apply]
    exact huv
  have hemb_φ : IsEmbedding φ :=
    IsEmbedding.of_comp (f := φ) (g := Subtype.val)
      ((e.continuous.comp continuous_subtype_val).subtype_mk _)
      continuous_subtype_val
      (hcoe ▸ e.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal)
  have himm_comp : Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ (f ∘ φ) := by
    refine (f.contMDiff.comp hcd).isImmersion_of_injective_mfderiv (by simp) fun x u v huv ↦ ?_
    rw [mfderiv_comp x (f.contMDiff.mdifferentiableAt (by simp))
      (hcd.mdifferentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at huv
    exact himm_φ.mfderiv_injective (by simp) x
      (f.isImmersion.mfderiv_injective (by simp) (φ x) huv)
  exact SmoothEmbedding.ofIsSmoothEmbedding (f ∘ φ)
    ⟨himm_comp, f.isEmbedding.comp hemb_φ⟩

/-- Local normal-complement thickening and ambient disc alignment: given a $C^\infty$ embedding `f`
on an open neighborhood `U` of `EuclideanSpace.unitCube n` into `EuclideanSpace ℝ (Fin m)`
(`n ≤ m`), there exist `μ ∈ (0, 1)`, an invertible continuous linear map `L₁`, a translation `v₁`,
and a compactly supported $C^\infty$ diffeotopy `Φ₁` matching `f` along
`EuclideanSpace.padZeros n m hnm` on `[0, μ]^n`. -/
private lemma exists_local_thickening_diffeomorph {n m : ℕ} (hnm : n ≤ m)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hU : EuclideanSpace.unitCube n ⊆ U)
    (f : SmoothEmbedding
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      U (EuclideanSpace ℝ (Fin m))) :
    ∃ (μ : ℝ) (_ : 0 < μ) (hμ1 : μ < 1)
      (L₁ : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
      (v₁ : EuclideanSpace ℝ (Fin m))
      (Φ₁ : Diffeotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ (EuclideanSpace ℝ (Fin m)))
      (K₁ : Set (EuclideanSpace ℝ (Fin m))),
      IsCompact K₁ ∧ (∀ t, ∀ y ∉ K₁, Φ₁ (t, y) = y) ∧
        ∀ x (hx : x ∈ closedBox n 0 μ),
          Φ₁.final (L₁ (EuclideanSpace.padZeros n m hnm x) + v₁) = f ⟨x, hU fun i ↦
            ⟨(hx i).1, (hx i).2.trans hμ1.le⟩⟩ := by
  classical
  have h0U : (0 : EuclideanSpace ℝ (Fin n)) ∈ U := hU (EuclideanSpace.zero_mem_unitCube n)
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨1 / 2, by norm_num, by norm_num, ContinuousLinearEquiv.refl ℝ _, f ⟨0, h0U⟩,
      Diffeotopy.refl _ ∞ _, ∅, isCompact_empty, fun _ _ _ ↦ by simp [Diffeotopy.refl_apply],
      fun x hx ↦ ?_⟩
    have hx0 : x = 0 := PiLp.ext fun i ↦ Fin.elim0 i
    have hsub : (⟨x, hU fun i ↦ ⟨(hx i).1, (hx i).2.trans (by norm_num)⟩⟩ : U) = ⟨0, h0U⟩ :=
      Subtype.ext hx0
    rw [hsub, hx0]
    simp
  have hm_pos : 0 < m := hn_pos.trans_le hnm
  let gLoc : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    Subtype.val.extend (f : U → EuclideanSpace ℝ (Fin m)) (fun _ ↦ 0)
  have hgLoc_eq : ∀ x (hx : x ∈ U), gLoc x = f ⟨x, hx⟩ := fun x hx ↦
    Subtype.val_injective.extend_apply f _ ⟨x, hx⟩
  have hgLoc_smooth : ContDiffOn ℝ ∞ gLoc U :=
    contMDiffOn_iff_contDiffOn.1 fun x hx ↦
      ((f.contMDiff ⟨x, hx⟩).extend_subtypeVal _).contMDiffWithinAt
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) := fderiv ℝ gLoc 0
  have hT_inj : Function.Injective T := by
    have himm : Manifold.IsImmersionAt
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
        (gLoc ∘ (Subtype.val : U → EuclideanSpace ℝ (Fin n))) ⟨0, h0U⟩ := by
      have hcoe : (gLoc ∘ (Subtype.val : U → EuclideanSpace ℝ (Fin n))) = f :=
        funext fun x ↦ hgLoc_eq x.1 x.2
      rw [hcoe]
      exact f.isImmersion.isImmersionAt ⟨0, h0U⟩
    intro u v huv
    have hsub : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
        (gLoc ∘ (Subtype.val : U → EuclideanSpace ℝ (Fin n))) ⟨0, h0U⟩ u =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
        (gLoc ∘ (Subtype.val : U → EuclideanSpace ℝ (Fin n))) ⟨0, h0U⟩ v := by
      rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply (x := ⟨0, h0U⟩) u,
        TauCeti.Manifold.mfderiv_comp_subtype_val_apply (x := ⟨0, h0U⟩) v]
      have h0u : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
          gLoc 0 u = T u :=
        DFunLike.congr_fun mfderiv_eq_fderiv u
      have h0v : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
          gLoc 0 v = T v :=
        DFunLike.congr_fun mfderiv_eq_fderiv v
      exact h0u.trans (huv.trans h0v.symm)
    exact himm.mfderiv_injective (by simp) hsub
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := LinearMap.range T.toLinearMap
  have hV_dim : Module.finrank ℝ V = n := by
    rw [LinearMap.finrank_range_of_inj hT_inj, finrank_euclideanSpace_fin]
  have hV_orth_dim : Module.finrank ℝ Vᗮ = m - n := by
    have hsum := Submodule.finrank_add_finrank_orthogonal V
    rw [hV_dim, finrank_euclideanSpace_fin] at hsum
    omega
  let bOrth : OrthonormalBasis (Fin (m - n)) ℝ Vᗮ :=
    (stdOrthonormalBasis ℝ Vᗮ).reindex (finCongr hV_orth_dim)
  let Q : EuclideanSpace ℝ (Fin (m - n)) ≃ₗᵢ[ℝ] Vᗮ := bOrth.repr.symm
  let QL : EuclideanSpace ℝ (Fin (m - n)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    Vᗮ.subtypeL.comp Q.toLinearIsometry.toContinuousLinearMap
  let L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (m - n))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin m) := by
    let L₀ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (m - n))) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin m) :=
      { toFun := fun p ↦ T p.1 + QL p.2
        map_add' := fun p q ↦ by simp [map_add]; abel
        map_smul' := fun c p ↦ by simp [map_smul, smul_add] }
    have hL₀_inj : Function.Injective L₀ := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨x, y⟩ hxy
      have hTxV : T x ∈ V := LinearMap.mem_range_self T.toLinearMap x
      have hQyV : QL y ∈ Vᗮ := (Q y).2
      have horth : inner ℝ (T x) (QL y) = 0 :=
        Submodule.inner_right_of_mem_orthogonal hTxV hQyV
      have hsq : ‖T x + QL y‖ ^ 2 = ‖T x‖ ^ 2 + ‖QL y‖ ^ 2 := by
        rw [norm_add_sq_real, horth, mul_zero, add_zero]
      have hzero : ‖T x + QL y‖ ^ 2 = 0 := by
        change ‖L₀ (x, y)‖ ^ 2 = 0
        rw [hxy, norm_zero, sq, mul_zero]
      have hTx : T x = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1
        (by nlinarith [sq_nonneg (‖T x‖), sq_nonneg (‖QL y‖)]))
      have hQy : QL y = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1
        (by nlinarith [sq_nonneg (‖T x‖), sq_nonneg (‖QL y‖)]))
      have hx0 : x = 0 := hT_inj (hTx.trans (map_zero T).symm)
      have hy0 : y = 0 := Q.injective (Subtype.ext (hQy.trans (map_zero QL).symm))
      exact Prod.ext hx0 hy0
    have hdim_eq : Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (m - n))) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
      simp only [Module.finrank_prod, finrank_euclideanSpace_fin]
      omega
    exact (L₀.linearEquivOfInjective hL₀_inj hdim_eq).toContinuousLinearEquiv
  let H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (m - n)) →
      EuclideanSpace ℝ (Fin m) :=
    fun p ↦ gLoc p.1 + QL p.2
  have hH_smooth : ContDiffOn ℝ ∞ H (U ×ˢ Set.univ) :=
    (hgLoc_smooth.comp (contDiffOn_fst (s := (U : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Set.univ))
      fun _ hp ↦ hp.1).add (QL.contDiff.comp contDiff_snd).contDiffOn
  have hH_deriv : (L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (m - n))) →L[ℝ]
      EuclideanSpace ℝ (Fin m)) = fderiv ℝ H (0, 0) := by
    let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin (m - n)))
    let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin (m - n)))
    let p0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (m - n)) := (0, 0)
    have hg0 : HasFDerivAt gLoc T p0.1 :=
      ((hgLoc_smooth.contDiffAt (U.isOpen.mem_nhds h0U)).differentiableAt
        (by simp)).hasFDerivAt
    have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (m - n)) ↦
        gLoc p.1) (T.comp fstL) p0 :=
      hg0.comp p0
        (hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
          (F := EuclideanSpace ℝ (Fin (m - n))) (p := p0))
    have h2 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (m - n)) ↦
        QL p.2) (QL.comp sndL) p0 :=
      QL.hasFDerivAt.comp p0
        (hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
          (F := EuclideanSpace ℝ (Fin (m - n))) (p := p0))
    have hHd : fderiv ℝ H (0, 0) = T.comp fstL + QL.comp sndL := (h1.add h2).fderiv
    rw [hHd]
    exact ContinuousLinearMap.ext fun p ↦ rfl
  obtain ⟨Θ, hΘ_coe, h0Θ, hΘ_sub, hΘ_symm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hH_smooth
      (U.isOpen.prod isOpen_univ) ⟨h0U, Set.mem_univ _⟩ (by simp) hH_deriv
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.1 Θ.open_source (0, 0) h0Θ
  let μ : ℝ := min (1 / 2) (r₀ / (4 * (↑(m + 1) : ℝ)))
  have hμ_pos : 0 < μ := by positivity
  have hμ_lt : μ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨η, hη_smooth, hη_mono, hη_range, hη_deriv, hη_Icc⟩ :=
    Real.exists_contDiff_strictMono_range_Ioo_eqOn_Icc (δ := 1) one_pos
  let ημ : ℝ → ℝ := fun t ↦ μ * η (μ⁻¹ * t)
  have hημ_smooth : ContDiff ℝ ∞ ημ :=
    contDiff_const.mul (hη_smooth.comp (contDiff_const.mul contDiff_id))
  have hημ_mono : StrictMono ημ := fun s t hst ↦
    mul_lt_mul_of_pos_left (hη_mono (mul_lt_mul_of_pos_left hst (inv_pos.2 hμ_pos))) hμ_pos
  have hημ_range : Set.range ημ = Set.Ioo (-μ) (2 * μ) := by
    ext y
    rw [Set.mem_range, Set.mem_Ioo]
    constructor
    · rintro ⟨t, rfl⟩
      have hmem : η (μ⁻¹ * t) ∈ Set.Ioo (-1 : ℝ) (1 + 1) := hη_range ▸ Set.mem_range_self _
      rw [Set.mem_Ioo] at hmem
      dsimp only [ημ]
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hy1, hy2⟩
      have hm1 : -1 < μ⁻¹ * y := (lt_inv_mul_iff₀ hμ_pos).2 (by linarith)
      have hm2 : μ⁻¹ * y < 1 + 1 := (inv_mul_lt_iff₀ hμ_pos).2 (by linarith)
      have hmem : μ⁻¹ * y ∈ Set.range η := hη_range ▸ ⟨hm1, hm2⟩
      obtain ⟨s, hs⟩ := hmem
      refine ⟨μ * s, ?_⟩
      simp only [ημ]
      rw [← mul_assoc, inv_mul_cancel₀ hμ_pos.ne', one_mul, hs,
        mul_inv_cancel_left₀ hμ_pos.ne']
  have hημ_deriv : ∀ t : ℝ, 0 < deriv ημ t := fun t ↦ by
    have hd : HasDerivAt ημ (μ * (deriv η (μ⁻¹ * t) * μ⁻¹)) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ μ⁻¹ * x) μ⁻¹ t := by
        simpa using (hasDerivAt_id t).const_mul μ⁻¹
      exact ((hη_smooth.differentiable (by simp) _).hasDerivAt.comp t h1).const_mul μ
    rw [hd.deriv]
    exact mul_pos hμ_pos (mul_pos (hη_deriv _) (inv_pos.2 hμ_pos))
  have hημ_Icc : ∀ t ∈ Set.Icc 0 μ, ημ t = t := fun t ht ↦ by
    have hmem : μ⁻¹ * t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (inv_pos.2 hμ_pos).le ht.1,
       (inv_mul_le_iff₀ hμ_pos).2 (by simpa using ht.2)⟩
    simp only [ημ, hη_Icc _ hmem]
    exact mul_inv_cancel_left₀ hμ_pos.ne' t
  let Φm := boxDiffeomorphOfReal m ημ hημ_smooth hημ_mono hημ_range hημ_deriv
  let Φm_val : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun z ↦ (Φm z).1
  have hΦm_sub : ∀ z : EuclideanSpace ℝ (Fin m),
      splitPadEquiv n m hnm (Φm_val z) ∈ Θ.source := fun z ↦ by
    refine hr₀_ball ?_
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_zero,
      sub_zero]
    have hbox := (Φm z).2
    rw [mem_openBox_iff] at hbox
    have hcoord : ∀ j : Fin m, |(Φm_val z) j| < 2 * μ := fun j ↦ by
      rw [abs_lt]
      exact ⟨by linarith [(hbox j).1], (hbox j).2⟩
    have hn1 : ‖(splitPadEquiv n m hnm (Φm_val z)).1‖ ≤ (n : ℝ) * (2 * μ) :=
      norm_le_nat_mul_of_forall_abs_le _ (by positivity) fun i ↦ by
        simpa [splitPadEquiv] using (hcoord (Fin.castLE hnm i)).le
    have hn2 : ‖(splitPadEquiv n m hnm (Φm_val z)).2‖ ≤ ((m - n : ℕ) : ℝ) * (2 * μ) :=
      norm_le_nat_mul_of_forall_abs_le _ (by positivity) fun j ↦ by
        simpa [splitPadEquiv] using (hcoord ⟨n + j, by omega⟩).le
    have htot : ((n : ℝ) + ((m - n : ℕ) : ℝ)) * (2 * μ) < r₀ := by
      have hnm_real : (n : ℝ) + ((m - n : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast Nat.add_sub_of_le hnm
      rw [hnm_real]
      have hμ_bound : μ ≤ r₀ / (4 * ((m : ℝ) + 1)) := by simp [μ]
      calc (m : ℝ) * (2 * μ)
          ≤ (m : ℝ) * (2 * (r₀ / (4 * ((m : ℝ) + 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ_bound zero_le_two)
              (Nat.cast_nonneg m)
        _ < r₀ := by
            have hden : (0 : ℝ) < 4 * ((m : ℝ) + 1) := by positivity
            rw [← sub_pos]
            have hdiff : r₀ - (m : ℝ) * (2 * (r₀ / (4 * ((m : ℝ) + 1)))) =
                r₀ * ((2 * (m : ℝ) + 4) / (4 * ((m : ℝ) + 1))) := by
              field_simp
              ring
            rw [hdiff]
            positivity
    exact max_lt (lt_of_le_of_lt hn1 (by nlinarith)) (lt_of_le_of_lt hn2 (by nlinarith))
  let Gfun : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun z ↦ Θ (splitPadEquiv n m hnm (Φm_val z))
  have hΦ_smooth : ContDiff ℝ ∞ Φm_val :=
    contMDiff_iff_contDiff.1 (contMDiff_subtype_val.comp Φm.contMDiff)
  have hΦ_emb : IsEmbedding Φm_val :=
    IsEmbedding.subtypeVal.comp Φm.toHomeomorph.isEmbedding
  have hΦ_deriv_inj : ∀ z, Function.Injective (fderiv ℝ Φm_val z) := fun z u v huv ↦ by
    have huv' : fderiv ℝ Φm_val z (u - v) = 0 := by rw [map_sub, huv, sub_self]
    ext j
    rw [← sub_eq_zero]
    have hd1 := (coordProj m j).hasFDerivAt.comp z
      (hΦ_smooth.differentiable (by simp) z).hasFDerivAt
    have hd2 := (hημ_smooth.differentiable (by simp) (z j)).hasDerivAt.hasFDerivAt.comp z
      ((coordProj m j).hasFDerivAt (x := z))
    have heq : (coordProj m j) ∘ Φm_val = ημ ∘ (coordProj m j) := rfl
    have hcomp := congrArg (fun M : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ ↦ M (u - v))
      (hd1.unique (heq ▸ hd2))
    simp [huv'] at hcomp
    exact hcomp.resolve_right (hημ_deriv (z j)).ne'
  have hG_smooth : ContDiff ℝ ∞ Gfun := by
    refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    let S := (splitPadEquiv n m hnm :
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (m - n)))
    let p₀ := S (Φm_val z)
    have hΘ_at : ContDiffAt ℝ ∞ Θ p₀ := by
      rw [hΘ_coe]
      exact hH_smooth.contDiffAt ((U.isOpen.prod isOpen_univ).mem_nhds
        (hΘ_sub (hΦm_sub z)))
    exact hΘ_at.comp z (S.contDiff.contDiffAt.comp z hΦ_smooth.contDiffAt)
  have hG_emb : IsEmbedding Gfun := by
    let ψ : EuclideanSpace ℝ (Fin m) → Θ.source :=
      fun z ↦ ⟨splitPadEquiv n m hnm (Φm_val z), hΦm_sub z⟩
    have hψ_cont : Continuous ψ :=
      ((splitPadEquiv n m hnm).continuous.comp hΦ_emb.continuous).subtype_mk _
    have hψ_emb : IsEmbedding ψ :=
      IsEmbedding.of_comp (f := ψ) (g := Subtype.val) hψ_cont continuous_subtype_val
        ((splitPadEquiv n m hnm).toHomeomorph.isEmbedding.comp hΦ_emb)
    exact Θ.isOpenEmbedding_restrict.isEmbedding.comp hψ_emb
  have hG_fderiv_inj : ∀ z, Function.Injective (fderiv ℝ Gfun z) := fun z ↦ by
    let S := (splitPadEquiv n m hnm :
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (m - n)))
    let p₀ := S (Φm_val z)
    have hp₀_src : p₀ ∈ Θ.source := hΦm_sub z
    have hΘ_at : ContDiffAt ℝ ∞ Θ p₀ := by
      rw [hΘ_coe]
      exact hH_smooth.contDiffAt ((U.isOpen.prod isOpen_univ).mem_nhds
        (hΘ_sub hp₀_src))
    have hΘsymm_at : ContDiffAt ℝ ∞ Θ.symm (Θ p₀) :=
      hΘ_symm.contDiffAt (Θ.open_target.mem_nhds (Θ.map_source hp₀_src))
    have hid_ev : id =ᶠ[𝓝 p₀] Θ.symm ∘ Θ :=
      Filter.eventually_of_mem (Θ.open_source.mem_nhds hp₀_src) fun q hq ↦ (Θ.left_inv hq).symm
    have hcomp_deriv : HasFDerivAt (Θ.symm ∘ Θ)
        ((fderiv ℝ Θ.symm (Θ p₀)).comp (fderiv ℝ Θ p₀)) p₀ :=
      (hΘsymm_at.differentiableAt (by simp)).hasFDerivAt.comp p₀
        (hΘ_at.differentiableAt (by simp)).hasFDerivAt
    have hleft_inv : (fderiv ℝ Θ.symm (Θ p₀)).comp (fderiv ℝ Θ p₀) =
        ContinuousLinearMap.id ℝ _ :=
      (hcomp_deriv.congr_of_eventuallyEq hid_ev).unique (hasFDerivAt_id p₀)
    have hΘ_inj : Function.Injective (fderiv ℝ Θ p₀) :=
      Function.LeftInverse.injective fun v ↦ DFunLike.congr_fun hleft_inv v
    have hG_deriv : HasFDerivAt Gfun
        ((fderiv ℝ Θ p₀).comp (S.comp (fderiv ℝ Φm_val z))) z :=
      (hΘ_at.differentiableAt (by simp)).hasFDerivAt.comp z
        (S.hasFDerivAt.comp z (hΦ_smooth.differentiable (by simp) z).hasFDerivAt)
    rw [hG_deriv.fderiv]
    exact hΘ_inj.comp ((splitPadEquiv n m hnm).injective.comp (hΦ_deriv_inj z))
  have hG_imm : Manifold.IsImmersion
      𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Gfun :=
    isImmersion_iff_forall_isImmersionAt.2 fun z ↦
      (hG_smooth.contDiffOn.isImmersionAt_iff_injective_fderiv
        isOpen_univ (Set.mem_univ z) (by simp)).2 (hG_fderiv_inj z)
  let Gemb : SmoothEmbedding
      𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) :=
    SmoothEmbedding.ofIsSmoothEmbedding Gfun ⟨hG_imm, hG_emb⟩
  have hpad_box : ∀ x ∈ closedBox n 0 μ, EuclideanSpace.padZeros n m hnm x ∈ closedBox m 0 μ :=
    fun x hx j ↦ by
      by_cases hj : (j : ℕ) < n
      · simp only [EuclideanSpace.padZeros_def, PiLp.toLp_apply, hj, ↓reduceDIte]
        exact hx ⟨j, hj⟩
      · rw [EuclideanSpace.padZeros_apply_of_le n m hnm x (not_lt.1 hj)]
        exact ⟨le_rfl, hμ_pos.le⟩
  have hG_pad : ∀ x (hx : x ∈ closedBox n 0 μ),
      Gemb (EuclideanSpace.padZeros n m hnm x) =
        f ⟨x, hU fun i ↦ ⟨(hx i).1, (hx i).2.trans hμ_lt.le⟩⟩ := fun x hx ↦ by
    have hz_box := hpad_box x hx
    have hΦ_fix : Φm_val (EuclideanSpace.padZeros n m hnm x) =
        EuclideanSpace.padZeros n m hnm x := by
      ext j
      exact hημ_Icc _ (hz_box j)
    have hsplit : splitPadEquiv n m hnm (EuclideanSpace.padZeros n m hnm x) = (x, 0) := by
      rw [← splitPadEquiv_symm_padZeros]
      exact (splitPadEquiv n m hnm).apply_symm_apply (x, 0)
    simp only [Gemb, SmoothEmbedding.ofIsSmoothEmbedding_apply, Gfun, hΦ_fix, hsplit]
    rw [hΘ_coe]
    simp only [H, map_zero, add_zero]
    exact hgLoc_eq x (hU fun i ↦ ⟨(hx i).1, (hx i).2.trans hμ_lt.le⟩)
  let e₀ := LinearEquiv.ofInjectiveEndo (fderiv ℝ Gfun 0).toLinearMap (hG_fderiv_inj 0)
  have hdetG_ne : (fderiv ℝ Gfun 0).det ≠ 0 := by
    rw [ContinuousLinearMap.det,
      show (fderiv ℝ Gfun 0).toLinearMap = (e₀ : _ →ₗ[ℝ] _) from rfl,
      ← LinearEquiv.coe_det e₀]
    exact Units.ne_zero e₀.det
  let L₀ : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    if 0 < (fderiv ℝ Gfun 0).det then ContinuousLinearEquiv.refl ℝ _
    else reflectFirstEquiv m hm_pos
  let f₀D : EuclideanSpace ℝ (Fin m) ≃ₘ^∞⟮
      𝓘(ℝ, EuclideanSpace ℝ (Fin m)), 𝓘(ℝ, EuclideanSpace ℝ (Fin m))⟯
      EuclideanSpace ℝ (Fin m) :=
    L₀.toDiffeomorph.trans (Diffeomorph.smulAdd ∞ (1 : ℝ) (Gfun 0) one_ne_zero)
  let f₀ : SmoothEmbedding
      𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) :=
    SmoothEmbedding.ofDiffeomorph f₀D
  have hf₀0 : f₀ 0 = Gemb 0 := by
    simp [f₀, f₀D, Gemb]
  have hf₀_deriv : fderiv ℝ (chartAt (EuclideanSpace ℝ (Fin m)) (f₀ 0) ∘ f₀) 0 =
      (L₀ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) := by
    have hfun : (chartAt (EuclideanSpace ℝ (Fin m)) (f₀ 0) ∘ f₀) =
        fun z ↦ (L₀ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) z + Gfun 0 := by
      ext z
      simp [f₀, f₀D]
    rw [hfun]
    exact ((L₀ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)).hasFDerivAt.add_const
      (Gfun 0)).fderiv
  have hG_chart : (chartAt (EuclideanSpace ℝ (Fin m)) (f₀ 0) ∘ Gemb) = Gfun := by
    ext z
    simp [Gemb]
  have hdet_pos : 0 < (fderiv ℝ (chartAt (EuclideanSpace ℝ (Fin m)) (f₀ 0) ∘ f₀) 0).det *
      (fderiv ℝ (chartAt (EuclideanSpace ℝ (Fin m)) (f₀ 0) ∘ Gemb) 0).det := by
    rw [hf₀_deriv, hG_chart]
    dsimp only [L₀]
    split_ifs with hpos
    · have hid : (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin m)) :
          EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)).det = 1 := by
        rw [ContinuousLinearMap.det]
        exact LinearMap.det_id
      rw [hid, one_mul]
      exact hpos
    · have hneg : (fderiv ℝ Gfun 0).det < 0 := lt_of_le_of_ne (not_lt.1 hpos) hdetG_ne
      rw [det_reflectFirstEquiv m hm_pos]
      nlinarith
  obtain ⟨Φ, K₁, hK₁, hΦK₁, hΦ⟩ :=
    f₀.exists_diffeotopy_eqOn_of_det_chartAt_mul_pos Gemb hf₀0 hdet_pos (isCompact_closedBox m 0 μ)
  refine ⟨μ, hμ_pos, hμ_lt, L₀, Gfun 0, Φ, K₁, hK₁, hΦK₁, fun x hx ↦ ?_⟩
  have h1 := hΦ (hpad_box x hx)
  have h2 := hG_pad x hx
  simpa [f₀, f₀D, Gemb] using h1.trans h2

/-- Radial dilation isotopy: a global $C^\infty$ embedding `fHat : E_n → E_m` (`n ≤ m`) that agrees
with `EuclideanSpace.padZeros n m hnm` on `[0, μ]^n` (`0 < μ < 1`) is ambiently carried back to
`EuclideanSpace.padZeros n m hnm` on `EuclideanSpace.unitCube n` by a compactly supported
$C^\infty$ diffeotopy of `EuclideanSpace ℝ (Fin m)`. -/
private lemma exists_scaling_isotopy_diffeomorph {n m : ℕ} (hnm : n ≤ m)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (fHat : SmoothEmbedding
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))
    (hfHat : ∀ x ∈ closedBox n 0 μ, fHat x = EuclideanSpace.padZeros n m hnm x) :
    ∃ (Ψ : Diffeotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ (EuclideanSpace ℝ (Fin m)))
      (K₂ : Set (EuclideanSpace ℝ (Fin m))),
      IsCompact K₂ ∧ (∀ t, ∀ y ∉ K₂, Ψ (t, y) = y) ∧
        ∀ x ∈ EuclideanSpace.unitCube n,
          Ψ.final (fHat x) = EuclideanSpace.padZeros n m hnm x := by
  let c : ℝ → ℝ := fun t ↦ 1 + (μ - 1) * Real.smoothTransition t
  have hc_smooth : ContDiff ℝ ∞ c :=
    contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  have hc_ge : ∀ t : ℝ, μ ≤ c t := fun t ↦ by
    have hle := Real.smoothTransition.le_one t
    dsimp [c]
    nlinarith
  have hc_pos : ∀ t : ℝ, 0 < c t := fun t ↦ hμ0.trans_le (hc_ge t)
  have hc_ne : ∀ t : ℝ, c t ≠ 0 := fun t ↦ (hc_pos t).ne'
  have hc0 : c 0 = 1 := by simp [c]
  have hc1 : c 1 = μ := by simp [c]
  let K : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun q ↦ (c q.1)⁻¹ • fHat (c q.1 • q.2)
  have hfHat_cd : ContDiff ℝ ∞ fHat := contMDiff_iff_contDiff.1 fHat.contMDiff
  have hK_smooth : ContDiff ℝ ∞ K :=
    ((hc_smooth.inv hc_ne).comp contDiff_fst).smul
      (hfHat_cd.comp ((hc_smooth.comp contDiff_fst).smul contDiff_snd))
  have hemb : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ (fun x ↦ K (u, x)) := fun u _ ↦ by
    let φSrc := Diffeomorph.smulAdd ∞ (c u) (0 : EuclideanSpace ℝ (Fin n)) (hc_ne u)
    let φDst := Diffeomorph.smulAdd ∞ (c u)⁻¹ (0 : EuclideanSpace ℝ (Fin m))
      (inv_ne_zero (hc_ne u))
    have hcomp : (fun x ↦ K (u, x)) = φDst ∘ (fHat ∘ φSrc) := by
      ext x
      simp [K, φSrc, φDst]
    rw [hcomp]
    exact TauCeti.isSmoothEmbedding_diffeomorph_comp
      (TauCeti.isSmoothEmbedding_comp_diffeomorph φSrc fHat.isSmoothEmbedding) φDst
  let f₁ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), EuclideanSpace ℝ (Fin n);
      𝓘(ℝ, EuclideanSpace ℝ (Fin m)), EuclideanSpace ℝ (Fin m)⟯ :=
    ⟨fun x ↦ K (1, x), (hK_smooth.comp (contDiff_const.prodMk contDiff_id)).contMDiff⟩
  let Iso : SmoothIsotopy fHat.toContMDiffMap f₁ :=
    SmoothIsotopy.ofContDiff K hK_smooth (fun x ↦ by simp [K, hc0]) (fun _ ↦ rfl) hemb
  obtain ⟨Ψ, K₂, hK₂, hΨK₂, hΨ⟩ :=
    Iso.exists_diffeotopy_final_apply_eq (EuclideanSpace.isCompact_unitCube n) le_top le_top
  refine ⟨Ψ, K₂, hK₂, hΨK₂, fun x hx ↦ ?_⟩
  have hμx : μ • x ∈ closedBox n 0 μ := fun i ↦
    ⟨mul_nonneg hμ0.le (hx i).1, mul_le_of_le_one_right hμ0.le (hx i).2⟩
  have h1 : Ψ.final (fHat x) = K (1, x) := by
    simpa [f₁] using hΨ x hx
  rw [h1]
  simp only [K, hc1, hfHat (μ • x) hμx, map_smul, smul_smul, inv_mul_cancel₀ hμ0.ne', one_smul]

private lemma exists_openBox_subset_of_unitCube_subset (n : ℕ)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hU : EuclideanSpace.unitCube n ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ (openBox n (-δ) (1 + δ) : Set (EuclideanSpace ℝ (Fin n))) ⊆ U := by
  by_cases hC : (U : Set (EuclideanSpace ℝ (Fin n)))ᶜ.Nonempty
  · have hC_closed : IsClosed (U : Set (EuclideanSpace ℝ (Fin n)))ᶜ := U.isOpen.isClosed_compl
    obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
      (EuclideanSpace.isCompact_unitCube n).exists_isMinOn
        (EuclideanSpace.nonempty_unitCube n)
        (Metric.continuous_infDist_pt (U : Set (EuclideanSpace ℝ (Fin n)))ᶜ).continuousOn
    have hd₀_pos : 0 < Metric.infDist y₀ (U : Set (EuclideanSpace ℝ (Fin n)))ᶜ :=
      (hC_closed.notMem_iff_infDist_pos hC).1 (fun h ↦ h (hU hy₀_mem))
    let δ : ℝ := Metric.infDist y₀ (U : Set (EuclideanSpace ℝ (Fin n)))ᶜ / (2 * ((n : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    by_contra hxU
    have hy_ex : ∃ y ∈ EuclideanSpace.unitCube n, ∀ i : Fin n, |(x - y) i| ≤ δ := by
      let y : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 fun i : Fin n ↦ (Set.projIcc 0 1 zero_le_one (x i) : ℝ)
      refine ⟨y, fun i ↦ (Set.projIcc 0 1 zero_le_one (x i)).2, fun i ↦ ?_⟩
      have hsub_coord : (x - y) i = x i - (Set.projIcc 0 1 zero_le_one (x i) : ℝ) := rfl
      rw [hsub_coord, abs_le]
      have hxi := hx i
      rw [Set.mem_Ioo] at hxi
      rcases le_total (x i) 0 with h0 | h0
      · have hp : (Set.projIcc 0 1 zero_le_one (x i) : ℝ) = 0 :=
          congrArg Subtype.val (Set.projIcc_of_le_left zero_le_one h0)
        rw [hp]
        exact ⟨by linarith, by linarith⟩
      · rcases le_total (x i) 1 with h1 | h1
        · have hp : (Set.projIcc 0 1 zero_le_one (x i) : ℝ) = x i :=
            congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨h0, h1⟩)
          rw [hp]
          exact ⟨by linarith, by linarith⟩
        · have hp : (Set.projIcc 0 1 zero_le_one (x i) : ℝ) = 1 :=
            congrArg Subtype.val (Set.projIcc_of_right_le zero_le_one h1)
          rw [hp]
          exact ⟨by linarith, by linarith⟩
    obtain ⟨y, hy_cube, hcoord⟩ := hy_ex
    have hle_inf : Metric.infDist y (U : Set (EuclideanSpace ℝ (Fin n)))ᶜ ≤ dist y x :=
      Metric.infDist_le_dist_of_mem hxU
    have hdist : dist y x < Metric.infDist y (U : Set (EuclideanSpace ℝ (Fin n)))ᶜ := by
      rw [dist_comm]
      calc dist x y = ‖x - y‖ := dist_eq_norm x y
        _ ≤ (n : ℝ) * δ := norm_le_nat_mul_of_forall_abs_le (x - y) hδ.le hcoord
        _ < Metric.infDist y₀ (U : Set (EuclideanSpace ℝ (Fin n)))ᶜ := by
            simp only [δ]
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith
        _ ≤ Metric.infDist y (U : Set (EuclideanSpace ℝ (Fin n)))ᶜ := hy₀_min hy_cube
    exact hle_inf.not_gt hdist
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hC
    exact ⟨1, zero_lt_one, fun x _ ↦ hC ▸ Set.mem_univ x⟩

/-! ### 3. Palais's Extension Theorem and Specializations -/

private lemma exists_trans_transDiffeomorph_compactSupport {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin d))⟯ EuclideanSpace ℝ (Fin d))
    {Φ₁ Φ₂ : Diffeotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (EuclideanSpace ℝ (Fin d))}
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hK₁ : IsCompact K₁) (hΦ₁ : ∀ t, ∀ y ∉ K₁, Φ₁ (t, y) = y)
    (hK₂ : IsCompact K₂) (hΦ₂ : ∀ t, ∀ y ∉ K₂, Φ₂ (t, y) = y) :
    let Φ := (Φ₁.transDiffeomorph A).trans Φ₂
    ∃ K : Set (EuclideanSpace ℝ (Fin d)),
      IsCompact K ∧ (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧
        ∀ x, Φ.final (A x) = Φ₂.final (A (Φ₁.final x)) := by
  intro Φ
  refine ⟨(A '' K₁) ∪ K₂, (hK₁.image A.continuous).union hK₂, fun t y hy ↦ ?_, fun x ↦ ?_⟩
  · have hy₁ : A.symm y ∉ K₁ := fun h ↦ hy (Or.inl ⟨A.symm y, h, A.apply_symm_apply y⟩)
    have hy₂ : y ∉ K₂ := fun h ↦ hy (Or.inr h)
    have h1 : (Φ₁.transDiffeomorph A) (t, y) = y := by
      rw [Diffeotopy.transDiffeomorph_apply, hΦ₁ t _ hy₁, A.apply_symm_apply]
    rw [Diffeotopy.trans_apply, h1, hΦ₂ t y hy₂]
  · simp [Φ, Diffeotopy.final_trans, Diffeotopy.final_transDiffeomorph]

private lemma exists_affine_comp_diffeotopy_comp_padZeros_eqOn_of_open {n m : ℕ} (hnm : n ≤ m)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hU : EuclideanSpace.unitCube n ⊆ U)
    (f : SmoothEmbedding
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      U (EuclideanSpace ℝ (Fin m))) :
    ∃ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
      (v : EuclideanSpace ℝ (Fin m))
      (Φ : Diffeotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ (EuclideanSpace ℝ (Fin m)))
      (K : Set (EuclideanSpace ℝ (Fin m))),
      IsCompact K ∧ (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧
        ∀ x (hx : x ∈ EuclideanSpace.unitCube n),
          Φ.final (L (EuclideanSpace.padZeros n m hnm x) + v) = f ⟨x, hU hx⟩ := by
  obtain ⟨μ, hμ0, hμ1, L₁, v₁, Φ₁, K₁, hK₁, hΦ₁K, hΦ₁⟩ :=
    exists_local_thickening_diffeomorph hnm hU f
  let A₁ : EuclideanSpace ℝ (Fin m) ≃ₘ^∞⟮
      𝓘(ℝ, EuclideanSpace ℝ (Fin m)), 𝓘(ℝ, EuclideanSpace ℝ (Fin m))⟯
      EuclideanSpace ℝ (Fin m) :=
    L₁.toDiffeomorph.trans (_root_.Diffeomorph.smulAdd ∞ (1 : ℝ) v₁ one_ne_zero)
  let F₁ : EuclideanSpace ℝ (Fin m) ≃ₘ^∞⟮
      𝓘(ℝ, EuclideanSpace ℝ (Fin m)), 𝓘(ℝ, EuclideanSpace ℝ (Fin m))⟯
      EuclideanSpace ℝ (Fin m) :=
    A₁.trans Φ₁.final
  have hF₁ : ∀ x (hx : x ∈ closedBox n 0 μ),
      F₁ (EuclideanSpace.padZeros n m hnm x) =
        f ⟨x, hU fun i ↦ ⟨(hx i).1, (hx i).2.trans hμ1.le⟩⟩ := fun x hx ↦ by
    simpa [F₁, A₁] using hΦ₁ x hx
  obtain ⟨δ, hδ_pos, hBoxU⟩ := exists_openBox_subset_of_unitCube_subset n hU
  obtain ⟨η, hη_smooth, hη_mono, hη_range, hη_deriv, hη_Icc⟩ :=
    Real.exists_contDiff_strictMono_range_Ioo_eqOn_Icc hδ_pos
  let Φn := boxDiffeomorphOfReal n η hη_smooth hη_mono hη_range hη_deriv
  let inclF := openLiftCompEmbedding
    (_root_.Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ∞) hBoxU f
  let fHat : SmoothEmbedding
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) :=
    (inclF.compDiffeomorph Φn).transDiffeomorph F₁.symm
  have hΦn_val : ∀ x ∈ EuclideanSpace.unitCube n, (Φn x).1 = x := fun x hx ↦ by
    ext i
    exact hη_Icc (x i) (hx i)
  have hfHat_apply : ∀ x, fHat x = F₁.symm (f ⟨(Φn x).1, hBoxU (Φn x).2⟩) := fun x ↦ by
    simp [fHat, inclF, openLiftCompEmbedding]
  have hfHat_eq : ∀ x ∈ closedBox n 0 μ, fHat x = EuclideanSpace.padZeros n m hnm x :=
    fun x hx ↦ by
      have hx_cube : x ∈ EuclideanSpace.unitCube n := fun i ↦
        ⟨(hx i).1, (hx i).2.trans hμ1.le⟩
      have hsub : (⟨(Φn x).1, hBoxU (Φn x).2⟩ : U) =
          ⟨x, hU fun i ↦ ⟨(hx i).1, (hx i).2.trans (by linarith)⟩⟩ :=
        Subtype.ext (hΦn_val x hx_cube)
      rw [hfHat_apply, hsub, ← hF₁ x hx, Diffeomorph.symm_apply_apply]
  obtain ⟨Ψ, K₂, hK₂, hΨK₂, hΨ⟩ := exists_scaling_isotopy_diffeomorph hnm hμ0 hμ1 fHat hfHat_eq
  have hΨsymm : ∀ t, ∀ y ∉ K₂, Ψ.symm (t, y) = y := fun t y hy ↦
    (Diffeotopy.symm_apply_eq_self_iff Ψ).2 (hΨK₂ t y hy)
  obtain ⟨K, hK, hΦK, hfinal⟩ :=
    exists_trans_transDiffeomorph_compactSupport A₁ hK₂ hΨsymm hK₁ hΦ₁K
  refine ⟨L₁, v₁, (Ψ.symm.transDiffeomorph A₁).trans Φ₁, K, hK, hΦK, fun x hx ↦ ?_⟩
  have hsub : (⟨(Φn x).1, hBoxU (Φn x).2⟩ : U) = ⟨x, hU hx⟩ :=
    Subtype.ext (hΦn_val x hx)
  have hfHat_x : fHat x = F₁.symm (f ⟨x, hU hx⟩) := by
    rw [hfHat_apply, hsub]
  have hΨ_inv : Ψ.symm.final (EuclideanSpace.padZeros n m hnm x) = fHat x := by
    rw [Diffeotopy.final_symm, ← hΨ x hx, Diffeomorph.symm_apply_apply]
  have hA₁x : A₁ (EuclideanSpace.padZeros n m hnm x) =
      L₁ (EuclideanSpace.padZeros n m hnm x) + v₁ := by
    simp [A₁]
  rw [← hA₁x, hfinal, hΨ_inv, hfHat_x]
  change F₁ (F₁.symm (f ⟨x, hU hx⟩)) = f ⟨x, hU hx⟩
  exact F₁.apply_symm_apply _

/-- **Palais's ambient diffeomorphism extension theorem (1960, Theorem C).** Let `n ≤ m` and let
`f` be a $C^\infty$ smooth embedding from an open neighborhood `U` of `EuclideanSpace.unitCube n`
in `EuclideanSpace ℝ (Fin n)` into `EuclideanSpace ℝ (Fin m)`. Then there exists a global $C^\infty$
self-diffeomorphism `F` of `EuclideanSpace ℝ (Fin m)` such that
`F (EuclideanSpace.padZeros n m hnm x) = f ⟨x, hU hx⟩` for all `x ∈ EuclideanSpace.unitCube n`. -/
theorem exists_diffeomorph_comp_padZeros_eqOn_of_open {n m : ℕ} (hnm : n ≤ m)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hU : EuclideanSpace.unitCube n ⊆ U)
    (f : SmoothEmbedding
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      U (EuclideanSpace ℝ (Fin m))) :
    ∃ F : EuclideanSpace ℝ (Fin m) ≃ₘ^∞⟮
      𝓘(ℝ, EuclideanSpace ℝ (Fin m)), 𝓘(ℝ, EuclideanSpace ℝ (Fin m))⟯
      EuclideanSpace ℝ (Fin m),
      ∀ x (hx : x ∈ EuclideanSpace.unitCube n),
        F (EuclideanSpace.padZeros n m hnm x) = f ⟨x, hU hx⟩ := by
  obtain ⟨L, v, Φ, -, -, -, hΦ⟩ :=
    exists_affine_comp_diffeotopy_comp_padZeros_eqOn_of_open hnm hU f
  refine ⟨(L.toDiffeomorph.trans (_root_.Diffeomorph.smulAdd ∞ (1 : ℝ) v one_ne_zero)).trans
    Φ.final, fun x hx ↦ ?_⟩
  simpa using hΦ x hx

/-- Global specialization of Palais's extension theorem: any global $C^\infty$ smooth embedding
`EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` (`n ≤ m`) extends along
`EuclideanSpace.padZeros n m hnm` on `EuclideanSpace.unitCube n` to a global $C^\infty$
self-diffeomorphism of `EuclideanSpace ℝ (Fin m)`. -/
theorem exists_diffeomorph_comp_padZeros_eqOn {n m : ℕ} (hnm : n ≤ m)
    (f : SmoothEmbedding
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))) :
    ∃ F : EuclideanSpace ℝ (Fin m) ≃ₘ^∞⟮
      𝓘(ℝ, EuclideanSpace ℝ (Fin m)), 𝓘(ℝ, EuclideanSpace ℝ (Fin m))⟯
      EuclideanSpace ℝ (Fin m),
      ∀ x ∈ EuclideanSpace.unitCube n,
        F (EuclideanSpace.padZeros n m hnm x) = f x := by
  let UTop : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⊤
  have hTop : EuclideanSpace.unitCube n ⊆ UTop := fun _ _ ↦ Set.mem_univ _
  let fTop : SmoothEmbedding
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      UTop (EuclideanSpace ℝ (Fin m)) := by
    refine SmoothEmbedding.ofIsSmoothEmbedding (fun x : UTop ↦ f x.1) ⟨?_, ?_⟩
    · refine (f.contMDiff.comp contMDiff_subtype_val).isImmersion_of_injective_mfderiv
        (by simp) fun x u v huv ↦ ?_
      rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply u,
        TauCeti.Manifold.mfderiv_comp_subtype_val_apply v] at huv
      exact f.isImmersion.mfderiv_injective (by simp) x.1 huv
    · exact f.isEmbedding.comp IsEmbedding.subtypeVal
  obtain ⟨F, hF⟩ := exists_diffeomorph_comp_padZeros_eqOn_of_open hnm hTop fTop
  exact ⟨F, fun x hx ↦ by simpa [fTop] using hF x hx⟩

/-- Equal-dimensional affine-plus-diffeotopy decomposition on a closed ball: any $C^\infty$
smooth embedding `f` defined on an open neighborhood `U` of
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R` (`R > 0`) into `EuclideanSpace ℝ (Fin d)`
agrees on `Metric.closedBall 0 R` with the final slice of a compactly supported $C^\infty$
diffeotopy composed after an invertible affine map `x ↦ L x + v`. -/
theorem exists_affine_comp_diffeotopy_eqOn_closedBall_of_open (d : ℕ) {R : ℝ} (hR : 0 < R)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hU : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ⊆ U)
    (f : SmoothEmbedding
      𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
      U (EuclideanSpace ℝ (Fin d))) :
    ∃ (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
      (v : EuclideanSpace ℝ (Fin d))
      (Φ : Diffeotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (EuclideanSpace ℝ (Fin d)))
      (K : Set (EuclideanSpace ℝ (Fin d))),
      IsCompact K ∧ (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧
        ∀ x (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R),
          Φ.final (L x + v) = f ⟨x, hU hx⟩ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have h0U : (0 : EuclideanSpace ℝ (Fin 0)) ∈ U := hU (Metric.mem_closedBall_self hR.le)
    refine ⟨ContinuousLinearEquiv.refl ℝ _, f ⟨0, h0U⟩, Diffeotopy.refl _ ∞ _, ∅,
      isCompact_empty, fun _ _ _ ↦ by simp [Diffeotopy.refl_apply], fun x _ ↦ ?_⟩
    have hx0 : x = 0 := PiLp.ext fun i ↦ Fin.elim0 i
    subst hx0
    simp
  let b : ℝ := R / (2 * ((d : ℝ) + 1))
  let c : ℝ := b / R
  have hb_pos : 0 < b := by positivity
  have hb_lt : b < R := by
    rw [div_lt_iff₀ (by positivity)]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
    nlinarith
  have hc_pos : 0 < c := div_pos hb_pos hR
  have hc_lt : c < 1 := (div_lt_one hR).2 hb_lt
  let idEmb := SmoothEmbedding.id (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
    (n := ∞) (M := EuclideanSpace ℝ (Fin d))
  let S_iso := idEmb.shrinkingIsotopy hc_pos
  obtain ⟨ΦS, KS, hKS, hΦSK, hΦ_eq, hΦ_compl⟩ :=
    S_iso.exists_diffeotopy_apply_eq_of_forall_notMem
      (A₀ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
      (A := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
      (C := (U : Set (EuclideanSpace ℝ (Fin d)))ᶜ)
      (isCompact_closedBall 0 R) (isCompact_closedBall 0 R) U.isOpen.isClosed_compl
      (fun t x hx ↦ by
        rw [idEmb.shrinkingIsotopy_apply hc_pos, SmoothEmbedding.id_apply]
        have hs0 : 0 ≤ 1 - (t : ℝ) + (t : ℝ) * c := by
          have ht0 := t.2.1
          have ht1 := t.2.2
          nlinarith
        have hs1 : 1 - (t : ℝ) + (t : ℝ) * c ≤ 1 := by
          have ht0 := t.2.1
          have ht1 := t.2.2
          nlinarith
        have hmem : (1 - (t : ℝ) + (t : ℝ) * c) • x ∈
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
          rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
          rw [norm_smul, Real.norm_of_nonneg hs0]
          calc (1 - (t : ℝ) + (t : ℝ) * c) * ‖x‖ ≤ 1 * R :=
                mul_le_mul hs1 hx (norm_nonneg _) zero_le_one
            _ = R := one_mul R
        exact fun hnot ↦ hnot (hU hmem))
      (fun _ _ hx hx' ↦ (hx' hx).elim) le_top le_top
  let H : EuclideanSpace ℝ (Fin d) ≃ₘ^∞⟮
      𝓘(ℝ, EuclideanSpace ℝ (Fin d)), 𝓘(ℝ, EuclideanSpace ℝ (Fin d))⟯
      EuclideanSpace ℝ (Fin d) :=
    ΦS.final
  have hH_ball : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      H x = c • x := fun x hx ↦ by
    have h1 : (⟨Real.smoothTransition ((1 : unitInterval) : ℝ),
        Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ : unitInterval) = 1 :=
      Subtype.ext (by simp)
    have h2 := hΦ_eq 1 x hx
    rw [h1, idEmb.shrinkingIsotopy_apply hc_pos] at h2
    simp only [idEmb, SmoothEmbedding.id_apply] at h2
    simpa [H] using h2
  have hH_mem : ∀ z, H z ∈ U ↔ z ∈ U := fun z ↦ by
    constructor
    · intro hz
      by_contra hzU
      have hfix : H z = z := by
        simpa [H] using hΦ_compl 1 z hzU
      exact hzU (hfix ▸ hz)
    · intro hz
      by_contra hzU
      have hfix : H (H z) = H z := by
        simpa [H] using hΦ_compl 1 (H z) hzU
      exact hzU ((H.injective hfix).symm ▸ hz)
  have hHsymm_mem : ∀ z, H.symm z ∈ U ↔ z ∈ U := fun z ↦ by
    simpa using (hH_mem (H.symm z)).symm
  let v₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ b)
  let T := Diffeomorph.smulAdd ∞ (2 * b) (-v₀) (by positivity)
  let U' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨T ⁻¹' U, U.isOpen.preimage T.continuous⟩
  have hU' : EuclideanSpace.unitCube d ⊆ U' := fun y hy ↦ by
    apply hU
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcoord : ∀ i : Fin d, |T y i| ≤ b := fun i ↦ by
      simp only [T, Diffeomorph.smulAdd_apply, PiLp.add_apply, PiLp.smul_apply,
        PiLp.neg_apply, v₀, smul_eq_mul, abs_le]
      have hyi := hy i
      rw [Set.mem_Icc] at hyi
      exact ⟨by nlinarith, by nlinarith⟩
    calc ‖T y‖ ≤ (d : ℝ) * b := norm_le_nat_mul_of_forall_abs_le (T y) hb_pos.le hcoord
      _ ≤ R := by
          simp only [b]
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  let f' := openLiftCompEmbedding (U := U') (V := U) (T.trans H.symm)
    (fun z hz ↦ (hHsymm_mem (T z)).2 hz) f
  obtain ⟨L₀, v₀', Φ₀, K₀, hK₀, hΦ₀K, hΦ₀⟩ :=
    exists_affine_comp_diffeotopy_comp_padZeros_eqOn_of_open (hnm := le_rfl) hU' f'
  let L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ (2 * b)⁻¹ • L₀ x
      invFun := fun y ↦ (2 * b) • L₀.symm y
      left_inv := fun x ↦ by
        dsimp only
        rw [map_smul, L₀.symm_apply_apply, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
      right_inv := fun y ↦ by
        dsimp only
        rw [map_smul, L₀.apply_symm_apply, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      map_add' := fun x y ↦ by simp [map_add, smul_add]
      map_smul' := fun r x ↦ by simp [map_smul, smul_comm r]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let v : EuclideanSpace ℝ (Fin d) := L₀ ((2 * b)⁻¹ • v₀) + v₀'
  let A : EuclideanSpace ℝ (Fin d) ≃ₘ^∞⟮
      𝓘(ℝ, EuclideanSpace ℝ (Fin d)), 𝓘(ℝ, EuclideanSpace ℝ (Fin d))⟯
      EuclideanSpace ℝ (Fin d) :=
    L.toDiffeomorph.trans (_root_.Diffeomorph.smulAdd ∞ (1 : ℝ) v one_ne_zero)
  have hA_eq : ∀ y, A y = L₀ (T.symm y) + v₀' := fun y ↦ by
    have hTsymm : T.symm y = (2 * b)⁻¹ • y + (2 * b)⁻¹ • v₀ := by
      simp [T, Diffeomorph.smulAdd_symm_apply, sub_neg_eq_add, smul_add]
    simp only [A, Diffeomorph.coe_trans, Function.comp_apply,
      ContinuousLinearEquiv.coe_toDiffeomorph, Diffeomorph.smulAdd_apply, one_smul,
      hTsymm, map_add, map_smul, v]
    change (2 * b)⁻¹ • L₀ y + ((2 * b)⁻¹ • L₀ v₀ + v₀') =
      (2 * b)⁻¹ • L₀ y + (2 * b)⁻¹ • L₀ v₀ + v₀'
    abel
  obtain ⟨K, hK, hΦK, hfinal⟩ :=
    exists_trans_transDiffeomorph_compactSupport A hKS hΦSK hK₀ hΦ₀K
  refine ⟨L, v, (ΦS.transDiffeomorph A).trans Φ₀, K, hK, hΦK, fun x hx ↦ ?_⟩
  have hHx : H x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) b := by
    rw [hH_ball x hx]
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    calc c * ‖x‖ ≤ c * R := mul_le_mul_of_nonneg_left hx hc_pos.le
      _ = b := div_mul_cancel₀ b hR.ne'
  have hz_cube : T.symm (H x) ∈ EuclideanSpace.unitCube d := fun i ↦ by
    have hHx' : ‖H x‖ ≤ b := by simpa [Metric.mem_closedBall, dist_zero_right] using hHx
    have hwi : |H x i| ≤ b := (PiLp.norm_apply_le (H x) i).trans hHx'
    rw [abs_le] at hwi
    simp only [T, Diffeomorph.smulAdd_symm_apply, PiLp.smul_apply, PiLp.add_apply,
      v₀, smul_eq_mul, sub_neg_eq_add, Set.mem_Icc]
    exact ⟨mul_nonneg (inv_pos.2 (by positivity)).le (by linarith),
      (inv_mul_le_iff₀ (by positivity)).2 (by linarith)⟩
  have hstep := hΦ₀ (T.symm (H x)) hz_cube
  simp only [EuclideanSpace.padZeros_self] at hstep
  have hf'_eq : f' ⟨T.symm (H x), hU' hz_cube⟩ = f ⟨x, hU hx⟩ := by
    simp only [f', openLiftCompEmbedding, SmoothEmbedding.ofIsSmoothEmbedding_apply,
      Function.comp_apply, Diffeomorph.coe_trans, Diffeomorph.apply_symm_apply]
    exact congrArg f (Subtype.ext (H.symm_apply_apply x))
  have hAx : A x = L x + v := by simp [A]
  rw [← hAx, hfinal]
  change Φ₀.final (A (H x)) = f ⟨x, hU hx⟩
  rw [hA_eq, hstep, hf'_eq]

/-- Equal-dimensional closed-ball specialization of Palais's theorem: any $C^\infty$ smooth
embedding `f` defined on an open neighborhood `U` of
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R` (`R > 0`) into `EuclideanSpace ℝ (Fin d)`
extends to a global $C^\infty$ self-diffeomorphism `F` of `EuclideanSpace ℝ (Fin d)` agreeing with
`f` on `Metric.closedBall 0 R`. -/
theorem exists_diffeomorph_eqOn_closedBall_of_open (d : ℕ) {R : ℝ} (hR : 0 < R)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hU : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ⊆ U)
    (f : SmoothEmbedding
      𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
      U (EuclideanSpace ℝ (Fin d))) :
    ∃ F : EuclideanSpace ℝ (Fin d) ≃ₘ^∞⟮
      𝓘(ℝ, EuclideanSpace ℝ (Fin d)), 𝓘(ℝ, EuclideanSpace ℝ (Fin d))⟯
      EuclideanSpace ℝ (Fin d),
      ∀ x (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R),
        F x = f ⟨x, hU hx⟩ := by
  obtain ⟨L, v, Φ, -, -, -, hΦ⟩ :=
    exists_affine_comp_diffeotopy_eqOn_closedBall_of_open d hR hU f
  refine ⟨(L.toDiffeomorph.trans (_root_.Diffeomorph.smulAdd ∞ (1 : ℝ) v one_ne_zero)).trans
    Φ.final, fun x hx ↦ ?_⟩
  simpa using hΦ x hx

end EuclideanSpace
