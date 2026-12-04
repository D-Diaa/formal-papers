module

public import PaperLib.Geometry.FractionalPerimeter.GraphMeanCurvature

import PaperLib.Geometry.FractionalPerimeter.VerticalKernel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Euler--Lagrange Equation for Locally Fractional Minimal Graphs

This module derives the nonlocal Euler--Lagrange equation
`fractionalGraphMeanCurvature s u x = 0` on `(c₁, c₂)` for two-dimensional locally `0`-almost
minimal graphs (`0 < s < 1`) that are `C^{1,η}` on `[c₁, c₂]` with `s < η ≤ 1`.

## Main declarations

* `MeasureTheory.fractionalGraphMeanCurvature_eq_zero_of_isFractionalLocallyAlmostMinimal`:
  first-variation Euler--Lagrange equation `fractionalGraphMeanCurvature s u x = 0` on `(c₁, c₂)`
  for locally `0`-almost minimal graphs.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Measure Metric Set Topology
open scoped ENNReal NNReal Pointwise

/-! ### Slope antiderivative and bump-weighted second-difference estimates -/

section EulerLagrangeHelpers

private lemma slopeKernel_pos (s t : ℝ) : 0 < (1 + t ^ 2) ^ (-(2 + s) / 2) :=
  Real.rpow_pos_of_pos (by positivity) _

private lemma c1alpha_second_diff_bound {η c₁ c₂ : ℝ} (hη0 : 0 < η) {u : ℝ → ℝ}
    (hu_cd : ContDiffOn ℝ 1 u (Icc c₁ c₂))
    {C : ℝ≥0} (hu_hold : HolderOnWith C η.toNNReal (derivWithin u (Icc c₁ c₂)) (Icc c₁ c₂)) :
    ∀ x ∈ Icc c₁ c₂, ∀ h : ℝ, 0 < h → x + h ∈ Icc c₁ c₂ → x - h ∈ Icc c₁ c₂ →
      |(u x - u (x + h)) / h + (u x - u (x - h)) / h| ≤ 2 * (C : ℝ) * h ^ η := by
  intro x hx h hh hxh hxmh
  have hdiffOn : DifferentiableOn ℝ u (Icc c₁ c₂) := hu_cd.differentiableOn one_ne_zero
  have hcontOn : ContinuousOn u (Icc c₁ c₂) := hu_cd.continuousOn
  have hη_coe : (η.toNNReal : ℝ) = η := Real.coe_toNNReal η hη0.le
  have hhold_real : ∀ y ∈ Icc c₁ c₂, ∀ z ∈ Icc c₁ c₂,
      |derivWithin u (Icc c₁ c₂) y - derivWithin u (Icc c₁ c₂) z| ≤ (C : ℝ) * |y - z| ^ η := by
    intro y hy z hz
    have hxy := hu_hold y hy z hz
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), hη_coe] at hxy
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hxy
  have hderiv_eq : ∀ ξ ∈ Ioo c₁ c₂, derivWithin u (Icc c₁ c₂) ξ = deriv u ξ := fun ξ hξ ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hξ.1 hξ.2)
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := exists_deriv_eq_slope u (show x < x + h by linarith)
    (hcontOn.mono (Icc_subset_Icc hx.1 hxh.2))
    (hdiffOn.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc hx.1 hxh.2)))
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := exists_deriv_eq_slope u (show x - h < x by linarith)
    (hcontOn.mono (Icc_subset_Icc hxmh.1 hx.2))
    (hdiffOn.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc hxmh.1 hx.2)))
  have hξ₁_Icc : ξ₁ ∈ Icc c₁ c₂ := Ioo_subset_Icc_self (Ioo_subset_Ioo hx.1 hxh.2 hξ₁_mem)
  have hξ₂_Icc : ξ₂ ∈ Icc c₁ c₂ := Ioo_subset_Icc_self (Ioo_subset_Ioo hxmh.1 hx.2 hξ₂_mem)
  have h1 : |(u (x + h) - u x) / h - derivWithin u (Icc c₁ c₂) x| ≤ (C : ℝ) * h ^ η := by
    rw [show x + h - x = h by ring] at hξ₁_eq
    rw [← hξ₁_eq, ← hderiv_eq ξ₁ (Ioo_subset_Ioo hx.1 hxh.2 hξ₁_mem)]
    refine (hhold_real ξ₁ hξ₁_Icc x hx).trans ?_
    gcongr
    rw [abs_of_pos (sub_pos.mpr hξ₁_mem.1)]
    linarith [hξ₁_mem.2]
  have h2 : |(u x - u (x - h)) / h - derivWithin u (Icc c₁ c₂) x| ≤ (C : ℝ) * h ^ η := by
    rw [show x - (x - h) = h by ring] at hξ₂_eq
    rw [← hξ₂_eq, ← hderiv_eq ξ₂ (Ioo_subset_Ioo hxmh.1 hx.2 hξ₂_mem)]
    refine (hhold_real ξ₂ hξ₂_Icc x hx).trans ?_
    gcongr
    rw [abs_of_neg (sub_neg.mpr hξ₂_mem.2), neg_sub]
    linarith [hξ₂_mem.1]
  have hsum_eq : (u x - u (x + h)) / h + (u x - u (x - h)) / h =
      ((u x - u (x - h)) / h - derivWithin u (Icc c₁ c₂) x) -
      ((u (x + h) - u x) / h - derivWithin u (Icc c₁ c₂) x) := by ring
  rw [hsum_eq]
  exact (abs_sub _ _).trans (by linarith)

private lemma integrableOn_split_rpow_dominator {s η δ C₁ C₂ : ℝ} (hs0 : 0 < s) (hsη : s < η)
    (hδ : 0 < δ) :
    IntegrableOn (fun h : ℝ ↦ if h < δ then C₁ * h ^ (η - 1 - s) else C₂ * h ^ (-(1 + s)))
      (Ioi (0 : ℝ)) := by
  have hsplit : Ioi (0 : ℝ) = Ioo 0 δ ∪ Ici δ := by
    ext h; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    exact ⟨fun h0 ↦ lt_or_ge h δ |>.imp (fun h1 ↦ ⟨h0, h1⟩) id,
      fun h1 ↦ h1.elim (fun h2 ↦ h2.1) (fun h2 ↦ hδ.trans_le h2)⟩
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hcongr : EqOn (fun h : ℝ ↦ if h < δ then C₁ * h ^ (η - 1 - s) else C₂ * h ^ (-(1 + s)))
        (fun h : ℝ ↦ C₁ * h ^ (η - 1 - s)) (Ioo 0 δ) :=
      fun h hh ↦ ite_eq_left hh.2
    rw [integrableOn_congr_fun hcongr measurableSet_Ioo]
    exact ((intervalIntegral.intervalIntegrable_rpow'
      (by linarith : -1 < η - 1 - s)).1.mono_set Ioo_subset_Ioc_self).const_mul C₁
  · have hcongr : EqOn (fun h : ℝ ↦ if h < δ then C₁ * h ^ (η - 1 - s) else C₂ * h ^ (-(1 + s)))
        (fun h : ℝ ↦ C₂ * h ^ (-(1 + s))) (Ici δ) :=
      fun h hh ↦ ite_eq_right (not_lt.mpr hh)
    rw [integrableOn_congr_fun hcongr measurableSet_Ici]
    exact ((integrableOn_Ici_iff_integrableOn_Ioi).2
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + s) < -1) hδ)).const_mul C₂

private lemma nonlocalInteraction_sdiff_le_of_isFractionalAlmostMinimalOn {s : ℝ}
    {E F K : Set (WithLp 2 (ℝ × ℝ))} (hEF : E ⊆ F) (hsubK : F \ E ⊆ K)
    (hK_null : NullMeasurableSet K volume) (hF_null : NullMeasurableSet F volume)
    (hmin : IsFractionalAlmostMinimalOn s 0 K E) :
    nonlocalInteraction s (F \ E) E ≤ nonlocalInteraction s (F \ E) Fᶜ := by
  let A : Set (WithLp 2 (ℝ × ℝ)) := F \ E
  have hA_null : NullMeasurableSet A volume := hF_null.diff hmin.2.1
  have hagree : F \ K = E \ K := by
    ext p; simp only [Set.mem_sdiff]
    exact ⟨fun ⟨hpF, hpK⟩ ↦ ⟨by_contra fun hpE ↦ hpK (hsubK ⟨hpF, hpE⟩), hpK⟩,
      fun ⟨hpE, hpK⟩ ↦ ⟨hEF hpE, hpK⟩⟩
  have hPer_le : fractionalPerimeter s E K ≤ fractionalPerimeter s F K := by
    have h := hmin.2.2.2 F hF_null hagree
    rwa [ENNReal.ofReal_zero, zero_mul, add_zero] at h
  have hFK_eq : F ∩ K = (E ∩ K) ∪ A := by
    ext p; simp only [A, mem_inter_iff, mem_union, Set.mem_sdiff]
    exact ⟨fun ⟨hpF, hpK⟩ ↦ by_cases (fun hpE : p ∈ E ↦ Or.inl ⟨hpE, hpK⟩)
      (fun hpE ↦ Or.inr ⟨hpF, hpE⟩),
      fun h ↦ h.elim (fun ⟨hpE, hpK⟩ ↦ ⟨hEF hpE, hpK⟩) (fun hA ↦ ⟨hA.1, hsubK hA⟩)⟩
  have hFK_disj : Disjoint (E ∩ K) A := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.1
  have hEc_eq : Eᶜ = Fᶜ ∪ A := by
    ext p; simp only [A, mem_compl_iff, mem_union, Set.mem_sdiff]
    exact ⟨fun hpE ↦ by_cases (fun hpF : p ∈ F ↦ Or.inr ⟨hpF, hpE⟩) Or.inl,
      fun h ↦ h.elim (fun hpF hpE ↦ hpF (hEF hpE)) (fun hA ↦ hA.2)⟩
  have hEc_disj : Disjoint Fᶜ A := Set.disjoint_left.2 fun _ h1 h2 ↦ h1 h2.1
  have hEcK_eq : Eᶜ ∩ K = (Fᶜ ∩ K) ∪ A := by
    ext p; simp only [A, mem_inter_iff, mem_compl_iff, mem_union, Set.mem_sdiff]
    exact ⟨fun ⟨hpE, hpK⟩ ↦ by_cases (fun hpF : p ∈ F ↦ Or.inr ⟨hpF, hpE⟩)
      (fun hpF ↦ Or.inl ⟨hpF, hpK⟩),
      fun h ↦ h.elim (fun ⟨hpF, hpK⟩ ↦ ⟨fun hpE ↦ hpF (hEF hpE), hpK⟩)
        (fun hA ↦ ⟨hA.2, hsubK hA⟩)⟩
  have hEcK_disj : Disjoint (Fᶜ ∩ K) A := Set.disjoint_left.2 fun _ h1 h2 ↦ h1.1 h2.1
  have hE_eq : E = (E ∩ K) ∪ (E \ K) := (Set.inter_union_sdiff E K).symm
  have hE_disj : Disjoint (E ∩ K) (E \ K) := disjoint_inf_sdiff
  have hPerE : fractionalPerimeter s E K =
      (nonlocalInteraction s (E ∩ K) Fᶜ + nonlocalInteraction s (E \ K) (Fᶜ ∩ K)) +
        nonlocalInteraction s A E := by
    rw [fractionalPerimeter_def]
    have h1 : nonlocalInteraction s (E ∩ K) Eᶜ =
        nonlocalInteraction s (E ∩ K) Fᶜ + nonlocalInteraction s A (E ∩ K) := by
      conv_lhs => rhs; rw [hEc_eq]
      rw [nonlocalInteraction_disjoint_union_right s (E ∩ K) hA_null hEc_disj.aedisjoint,
        nonlocalInteraction_comm s (E ∩ K) A]
    have h2 : nonlocalInteraction s (E \ K) (Eᶜ ∩ K) =
        nonlocalInteraction s (E \ K) (Fᶜ ∩ K) + nonlocalInteraction s A (E \ K) := by
      conv_lhs => rhs; rw [hEcK_eq]
      rw [nonlocalInteraction_disjoint_union_right s (E \ K) hA_null hEcK_disj.aedisjoint,
        nonlocalInteraction_comm s (E \ K) A]
    have h3 : nonlocalInteraction s A E =
        nonlocalInteraction s A (E ∩ K) + nonlocalInteraction s A (E \ K) := by
      conv_lhs => rhs; rw [hE_eq]
      exact nonlocalInteraction_disjoint_union_right s A
        (hmin.2.1.diff hK_null) hE_disj.aedisjoint
    rw [h1, h2, h3]
    abel
  have hPerF : fractionalPerimeter s F K =
      (nonlocalInteraction s (E ∩ K) Fᶜ + nonlocalInteraction s (E \ K) (Fᶜ ∩ K)) +
        nonlocalInteraction s A Fᶜ := by
    rw [fractionalPerimeter_def, hFK_eq, hagree,
      nonlocalInteraction_disjoint_union_left s hA_null hFK_disj.aedisjoint Fᶜ]
    abel
  have hfin : nonlocalInteraction s (E ∩ K) Fᶜ + nonlocalInteraction s (E \ K) (Fᶜ ∩ K) < ⊤ := by
    have hle : nonlocalInteraction s (E ∩ K) Fᶜ + nonlocalInteraction s (E \ K) (Fᶜ ∩ K) ≤
        fractionalPerimeter s E K := by
      rw [hPerE]; exact le_self_add
    exact hle.trans_lt hmin.2.2.1
  rw [hPerE, hPerF] at hPer_le
  exact ENNReal.le_of_add_le_add_left hfin.ne hPer_le

private lemma measurable_slopeBumpFourSum {s ε : ℝ} {u ψ : ℝ → ℝ}
    (hu : Measurable u) (hψ : Measurable ψ) :
    Measurable fun q : (ℝ × ℝ) × ℝ ↦
      fractionalGraphSlope s ((u q.1.1 + q.2 * ε * ψ q.1.1 - u (q.1.1 + q.1.2)) / q.1.2) +
      fractionalGraphSlope s ((u q.1.1 + q.2 * ε * ψ q.1.1 -
        (u (q.1.1 + q.1.2) + ε * ψ (q.1.1 + q.1.2))) / q.1.2) +
      fractionalGraphSlope s ((u q.1.1 + q.2 * ε * ψ q.1.1 - u (q.1.1 - q.1.2)) / q.1.2) +
      fractionalGraphSlope s ((u q.1.1 + q.2 * ε * ψ q.1.1 -
        (u (q.1.1 - q.1.2) + ε * ψ (q.1.1 - q.1.2))) / q.1.2) := by
  have hs := (continuous_fractionalGraphSlope s).measurable
  refine Measurable.add (Measurable.add (Measurable.add ?_ ?_) ?_) ?_
  · exact hs.comp ((((hu.comp measurable_fst.fst).add
      ((measurable_snd.mul measurable_const).mul (hψ.comp measurable_fst.fst))).sub
      (hu.comp (measurable_fst.fst.add measurable_fst.snd))).div measurable_fst.snd)
  · exact hs.comp ((((hu.comp measurable_fst.fst).add
      ((measurable_snd.mul measurable_const).mul (hψ.comp measurable_fst.fst))).sub
      ((hu.comp (measurable_fst.fst.add measurable_fst.snd)).add
        (measurable_const.mul (hψ.comp (measurable_fst.fst.add measurable_fst.snd))))).div
      measurable_fst.snd)
  · exact hs.comp ((((hu.comp measurable_fst.fst).add
      ((measurable_snd.mul measurable_const).mul (hψ.comp measurable_fst.fst))).sub
      (hu.comp (measurable_fst.fst.sub measurable_fst.snd))).div measurable_fst.snd)
  · exact hs.comp ((((hu.comp measurable_fst.fst).add
      ((measurable_snd.mul measurable_const).mul (hψ.comp measurable_fst.fst))).sub
      ((hu.comp (measurable_fst.fst.sub measurable_fst.snd)).add
        (measurable_const.mul (hψ.comp (measurable_fst.fst.sub measurable_fst.snd))))).div
      measurable_fst.snd)

private lemma slopeTail_sub_nonneg {s : ℝ} (hs0 : 0 < s) (p : ℝ) :
    0 ≤ improperSlopeConst s - fractionalGraphSlope s p := by
  rw [← integral_Ioi_slopeKernel_from hs0]
  exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦ (slopeKernel_pos s t).le

private lemma slopeTail_add_nonneg {s : ℝ} (hs0 : 0 < s) (p : ℝ) :
    0 ≤ improperSlopeConst s + fractionalGraphSlope s p := by
  have heq : improperSlopeConst s + fractionalGraphSlope s p =
      improperSlopeConst s - fractionalGraphSlope s (-p) := by
    rw [fractionalGraphSlope_neg, sub_neg_eq_add]
  rw [heq]; exact slopeTail_sub_nonneg hs0 (-p)

private lemma smoothBumpFn_diff_div_le (x₀ : ℝ) {δ₀ h : ℝ} (hδ₀ : 0 < δ₀) (hh0 : 0 < h)
    {x x' : ℝ} (hd : |x' - x| = h) :
    |smoothBumpFn x₀ δ₀ x' - smoothBumpFn x₀ δ₀ x| / h ≤ 4 / δ₀ := by
  have hl := (lipschitzWith_smoothBumpFn x₀ hδ₀).dist_le_mul x' x
  rw [Real.dist_eq, Real.dist_eq, hd] at hl
  exact (div_le_iff₀ hh0).2 hl

private lemma abs_slopeBumpFourSum_le {s ε : ℝ} (hs0 : 0 < s) (u ψ : ℝ → ℝ) (x τ h : ℝ) :
    |fractionalGraphSlope s ((u x + τ * ε * ψ x - u (x + h)) / h) +
     fractionalGraphSlope s ((u x + τ * ε * ψ x - (u (x + h) + ε * ψ (x + h))) / h) +
     fractionalGraphSlope s ((u x + τ * ε * ψ x - u (x - h)) / h) +
     fractionalGraphSlope s ((u x + τ * ε * ψ x - (u (x - h) + ε * ψ (x - h))) / h)| ≤
      4 * (1 + 1 / (1 + s)) := by
  let a := fractionalGraphSlope s ((u x + τ * ε * ψ x - u (x + h)) / h)
  let b := fractionalGraphSlope s ((u x + τ * ε * ψ x - (u (x + h) + ε * ψ (x + h))) / h)
  let c := fractionalGraphSlope s ((u x + τ * ε * ψ x - u (x - h)) / h)
  let d := fractionalGraphSlope s ((u x + τ * ε * ψ x - (u (x - h) + ε * ψ (x - h))) / h)
  change |a + b + c + d| ≤ _
  linarith [abs_fractionalGraphSlope_le hs0 ((u x + τ * ε * ψ x - u (x + h)) / h),
    abs_fractionalGraphSlope_le hs0 ((u x + τ * ε * ψ x - (u (x + h) + ε * ψ (x + h))) / h),
    abs_fractionalGraphSlope_le hs0 ((u x + τ * ε * ψ x - u (x - h)) / h),
    abs_fractionalGraphSlope_le hs0 ((u x + τ * ε * ψ x - (u (x - h) + ε * ψ (x - h))) / h),
    abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]

private lemma holderOnWith_derivWithin_mono {η c₁ c₂ d₁ d₂ : ℝ} (hd12 : d₁ < d₂)
    (hsub : Icc d₁ d₂ ⊆ Icc c₁ c₂) {u : ℝ → ℝ} (hu_cd : ContDiffOn ℝ 1 u (Icc c₁ c₂))
    {C : ℝ≥0} (hC : HolderOnWith C η.toNNReal (derivWithin u (Icc c₁ c₂)) (Icc c₁ c₂)) :
    HolderOnWith C η.toNNReal (derivWithin u (Icc d₁ d₂)) (Icc d₁ d₂) := by
  intro y hy z hz
  have hderiv : ∀ w ∈ Icc d₁ d₂, derivWithin u (Icc d₁ d₂) w = derivWithin u (Icc c₁ c₂) w :=
    fun w hw ↦ ((hu_cd.differentiableOn one_ne_zero w (hsub hw)).hasDerivWithinAt.mono
      hsub).derivWithin (uniqueDiffOn_Icc hd12 w hw)
  rw [hderiv y hy, hderiv z hz]
  exact hC y (hsub hy) z (hsub hz)

private lemma c1alpha_diff_quotient_bound {η c₁ c₂ x₀ : ℝ} (hη0 : 0 < η) (hx₀ : x₀ ∈ Icc c₁ c₂)
    {u : ℝ → ℝ} (hu_cd : ContDiffOn ℝ 1 u (Icc c₁ c₂))
    {C : ℝ≥0} (hu_hold : HolderOnWith C η.toNNReal (derivWithin u (Icc c₁ c₂)) (Icc c₁ c₂)) :
    let L_u : ℝ := |derivWithin u (Icc c₁ c₂) x₀| + (C : ℝ) * (c₂ - c₁) ^ η
    ∀ x ∈ Icc c₁ c₂, ∀ h : ℝ, 0 < h →
      (x + h ∈ Icc c₁ c₂ → |(u (x + h) - u x) / h| ≤ L_u) ∧
      (x - h ∈ Icc c₁ c₂ → |(u x - u (x - h)) / h| ≤ L_u) := by
  intro L_u x hx h hh
  have hdiffOn : DifferentiableOn ℝ u (Icc c₁ c₂) := hu_cd.differentiableOn one_ne_zero
  have hcontOn : ContinuousOn u (Icc c₁ c₂) := hu_cd.continuousOn
  have hη_coe : (η.toNNReal : ℝ) = η := Real.coe_toNNReal η hη0.le
  have hhold_x0 : ∀ y ∈ Icc c₁ c₂, |derivWithin u (Icc c₁ c₂) y| ≤ L_u := by
    intro y hy
    have hxy := hu_hold y hy x₀ hx₀
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), hη_coe] at hxy
    have h1 : |derivWithin u (Icc c₁ c₂) y - derivWithin u (Icc c₁ c₂) x₀| ≤
        (C : ℝ) * |y - x₀| ^ η :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hxy
    have h2 : |y - x₀| ^ η ≤ (c₂ - c₁) ^ η :=
      Real.rpow_le_rpow (abs_nonneg _)
        (abs_sub_le_iff.2 ⟨by linarith [hy.2, hx₀.1], by linarith [hx₀.2, hy.1]⟩) hη0.le
    have h3 := mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg C)
    have htri := abs_add_le (derivWithin u (Icc c₁ c₂) y - derivWithin u (Icc c₁ c₂) x₀)
      (derivWithin u (Icc c₁ c₂) x₀)
    rw [sub_add_cancel] at htri
    dsimp only [L_u]; linarith
  refine ⟨fun hxh ↦ ?_, fun hxmh ↦ ?_⟩
  · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope u (show x < x + h by linarith)
      (hcontOn.mono (Icc_subset_Icc hx.1 hxh.2))
      (hdiffOn.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc hx.1 hxh.2)))
    have hξ_Ioo : ξ ∈ Ioo c₁ c₂ := Ioo_subset_Ioo hx.1 hxh.2 hξ_mem
    rw [show x + h - x = h by ring] at hξ_eq
    rw [← hξ_eq, ← derivWithin_of_mem_nhds (Icc_mem_nhds hξ_Ioo.1 hξ_Ioo.2)]
    exact hhold_x0 ξ (Ioo_subset_Icc_self hξ_Ioo)
  · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope u (show x - h < x by linarith)
      (hcontOn.mono (Icc_subset_Icc hxmh.1 hx.2))
      (hdiffOn.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc hxmh.1 hx.2)))
    have hξ_Ioo : ξ ∈ Ioo c₁ c₂ := Ioo_subset_Ioo hxmh.1 hx.2 hξ_mem
    rw [show x - (x - h) = h by ring] at hξ_eq
    rw [← hξ_eq, ← derivWithin_of_mem_nhds (Icc_mem_nhds hξ_Ioo.1 hξ_Ioo.2)]
    exact hhold_x0 ξ (Ioo_subset_Icc_self hξ_Ioo)

private def tailSlopeBoundConst (s L : ℝ) : ℝ :=
  max ((improperSlopeConst s + (1 + 1 / (1 + s))) * (2 * (L + 1)) ^ (1 + s))
    (2 ^ (1 + s) / (1 + s))

private lemma tailSlopeBoundConst_pos {s : ℝ} (hs0 : 0 < s) (L : ℝ) :
    0 < tailSlopeBoundConst s L :=
  lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos zero_lt_two _) (by linarith))
    (le_max_right _ _)

private lemma tail_slopeKernel_le_rpow {s L p : ℝ} (hs0 : 0 < s) (hL : 0 ≤ L) (hp : -L ≤ p) :
    improperSlopeConst s - fractionalGraphSlope s p ≤
      tailSlopeBoundConst s L * (p + L + 1) ^ (-(1 + s)) := by
  have hpL1 : 1 ≤ p + L + 1 := by linarith
  have hpL0 : 0 < p + L + 1 := zero_lt_one.trans_le hpL1
  rcases le_or_gt p (L + 1) with hp_le | hp_gt
  · let C₀ : ℝ := improperSlopeConst s + (1 + 1 / (1 + s))
    have hC₀_nn : 0 ≤ C₀ := by
      have hIC : 0 ≤ improperSlopeConst s := by simpa using slopeTail_sub_nonneg hs0 (0 : ℝ)
      positivity
    have h1 : improperSlopeConst s - fractionalGraphSlope s p ≤ C₀ := by
      dsimp only [C₀]
      linarith [neg_abs_le (fractionalGraphSlope s p), abs_fractionalGraphSlope_le hs0 p]
    have h2L_pos : 0 < 2 * (L + 1) := by linarith
    have hrpow : (2 * (L + 1)) ^ (-(1 + s)) ≤ (p + L + 1) ^ (-(1 + s)) :=
      Real.rpow_le_rpow_of_nonpos hpL0 (by linarith) (by linarith)
    have hone : 1 ≤ (2 * (L + 1)) ^ (1 + s) * (p + L + 1) ^ (-(1 + s)) := by
      calc
        (1 : ℝ) = (2 * (L + 1)) ^ (1 + s + -(1 + s)) := by rw [add_neg_cancel, Real.rpow_zero]
        _ = (2 * (L + 1)) ^ (1 + s) * (2 * (L + 1)) ^ (-(1 + s)) :=
          Real.rpow_add h2L_pos (1 + s) (-(1 + s))
        _ ≤ (2 * (L + 1)) ^ (1 + s) * (p + L + 1) ^ (-(1 + s)) :=
          mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg h2L_pos.le _)
    calc
      improperSlopeConst s - fractionalGraphSlope s p ≤ C₀ * 1 := by linarith
      _ ≤ C₀ * ((2 * (L + 1)) ^ (1 + s) * (p + L + 1) ^ (-(1 + s))) :=
        mul_le_mul_of_nonneg_left hone hC₀_nn
      _ = (C₀ * (2 * (L + 1)) ^ (1 + s)) * (p + L + 1) ^ (-(1 + s)) := by ring
      _ ≤ tailSlopeBoundConst s L * (p + L + 1) ^ (-(1 + s)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hpL0.le _)
  · have hp0 : 0 < p := by linarith
    rw [← integral_Ioi_slopeKernel_from hs0 p]
    have hint_dom : IntegrableOn (fun t : ℝ ↦ t ^ (-(2 + s))) (Ioi p) :=
      integrableOn_Ioi_rpow_of_lt (by linarith : -(2 + s) < -1) hp0
    have hpw : ∀ t ∈ Ioi p, (1 + t ^ 2) ^ (-(2 + s) / 2) ≤ t ^ (-(2 + s)) := by
      intro t ht
      have ht0 : 0 < t := hp0.trans ht
      calc
        (1 + t ^ 2) ^ (-(2 + s) / 2) ≤ (t ^ 2) ^ (-(2 + s) / 2) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ht0) (by linarith) (by linarith)
        _ = t ^ (-(2 + s)) := by
          rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring
    have hint_k : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(2 + s) / 2)) (Ioi p) := by
      refine hint_dom.mono' ?_ ?_
      · exact ((continuous_const.add (continuous_pow 2)).rpow_const fun t ↦
          Or.inl (by positivity : (0 : ℝ) < 1 + t ^ 2).ne').aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs, abs_of_pos (slopeKernel_pos s t)]
        exact hpw t ht
    have hint_le : (∫ t in Ioi p, (1 + t ^ 2) ^ (-(2 + s) / 2)) ≤
        p ^ (-(1 + s)) / (1 + s) := by
      refine (setIntegral_mono_on hint_k hint_dom measurableSet_Ioi hpw).trans_eq ?_
      rw [integral_Ioi_rpow_of_lt (by linarith : -(2 + s) < -1) hp0]
      have he : -(2 + s) + 1 = -(1 + s) := by ring
      have hs1' : (1 + s : ℝ) ≠ 0 := by linarith
      have hs2' : (-(1 + s) : ℝ) ≠ 0 := by linarith
      rw [he]; field_simp
    have hp_half : (2 : ℝ)⁻¹ * (p + L + 1) ≤ p := by linarith
    have hrpow_p : p ^ (-(1 + s)) ≤ 2 ^ (1 + s) * (p + L + 1) ^ (-(1 + s)) := by
      calc
        p ^ (-(1 + s)) ≤ ((2 : ℝ)⁻¹ * (p + L + 1)) ^ (-(1 + s)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hp_half (by linarith)
        _ = ((2 : ℝ)⁻¹) ^ (-(1 + s)) * (p + L + 1) ^ (-(1 + s)) :=
          Real.mul_rpow (by positivity) hpL0.le
        _ = 2 ^ (1 + s) * (p + L + 1) ^ (-(1 + s)) := by
          rw [Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg]
    calc
      (∫ t in Ioi p, (1 + t ^ 2) ^ (-(2 + s) / 2)) ≤ p ^ (-(1 + s)) / (1 + s) := hint_le
      _ ≤ (2 ^ (1 + s) * (p + L + 1) ^ (-(1 + s))) / (1 + s) :=
        div_le_div_of_nonneg_right hrpow_p (by linarith)
      _ = (2 ^ (1 + s) / (1 + s)) * (p + L + 1) ^ (-(1 + s)) := by ring
      _ ≤ tailSlopeBoundConst s L * (p + L + 1) ^ (-(1 + s)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hpL0.le _)

private lemma integral_Ioo_one_sub_mul_rpow_le {s a : ℝ} (hs0 : 0 < s) (ha : 0 < a) :
    (∫ τ in Ioo (0 : ℝ) 1, ((1 - τ) * a + 1) ^ (-(1 + s))) ≤ 1 / (s * a) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have heq : (fun τ : ℝ ↦ ((1 - τ) * a + 1) ^ (-(1 + s))) =
      fun τ : ℝ ↦ ((-a) * τ + (a + 1)) ^ (-(1 + s)) := by
    ext τ; congr 1; ring
  rw [heq, intervalIntegral.integral_comp_mul_add (f := fun t : ℝ ↦ t ^ (-(1 + s)))
    (neg_ne_zero.2 ha.ne') (a + 1)]
  have ha0 : (-a) * 0 + (a + 1) = a + 1 := by ring
  have ha1 : (-a) * 1 + (a + 1) = 1 := by ring
  rw [ha0, ha1, smul_eq_mul, integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
    rw [uIcc_of_ge (by linarith)] at h0; linarith [h0.1]⟩)]
  have hexp : -(1 + s) + 1 = -s := by ring
  rw [hexp, Real.one_rpow]
  have hval : (-a)⁻¹ * ((1 - (a + 1) ^ (-s)) / (-s)) =
      (1 - (a + 1) ^ (-s)) / (s * a) := by
    field_simp
  rw [hval]
  exact div_le_div_of_nonneg_right
    (sub_le_self 1 (Real.rpow_nonneg (by linarith) _)) (mul_pos hs0 ha).le

end EulerLagrangeHelpers

/-! ### Nonlocal Euler--Lagrange equation -/

section EulerLagrangeEquation

private lemma zero_le_integral_bump_mul_meanCurvature
    {s η a b' c₁ c₂ x₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hsη : s < η) (hη1 : η ≤ 1)
    (hc1 : a < c₁) (hc2 : c₂ < b') (hx₀ : x₀ ∈ Ioo c₁ c₂)
    {u w : ℝ → ℝ} (hu_cont : ContinuousOn u (Ioo a b')) (hw_cont : Continuous w)
    (hagree : ∀ x ∉ Ioo a b', u x = w x)
    (hu_cd : ContDiffOn ℝ 1 u (Icc c₁ c₂))
    (hu_hold : ∃ C : ℝ≥0, HolderOnWith C η.toNNReal (derivWithin u (Icc c₁ c₂)) (Icc c₁ c₂))
    (hmin : IsFractionalLocallyAlmostMinimal s 0 (WithLp.ofLp ⁻¹' (Ioo a b' ×ˢ univ))
      {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}) :
    let δ₀ : ℝ := min (x₀ - c₁) (c₂ - x₀) / 2
    0 ≤ ∫ x in Ioo (x₀ - δ₀) (x₀ + δ₀),
      smoothBumpFn x₀ δ₀ x * fractionalGraphMeanCurvature s u x := by
  intro δ₀
  have hδ₀ : 0 < δ₀ := by
    dsimp only [δ₀]
    exact half_pos (lt_min (sub_pos.2 hx₀.1) (sub_pos.2 hx₀.2))
  have hδ₀_le1 : δ₀ ≤ (x₀ - c₁) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
  have hδ₀_le2 : δ₀ ≤ (c₂ - x₀) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  rcases hu_hold with ⟨C_u, hCu⟩
  have hu_meas : Measurable u := by
    have heq : u = (Ioo a b').piecewise u w := by
      ext x; by_cases hx : x ∈ Ioo a b' <;> simp [Set.piecewise, hx, hagree]
    rw [heq]
    exact hu_cont.measurable_piecewise hw_cont.continuousOn measurableSet_Ioo
  obtain ⟨M', hM'⟩ := (isCompact_Icc.image_of_continuousOn hu_cd.continuousOn).bddAbove
  obtain ⟨m', hm'⟩ := (isCompact_Icc.image_of_continuousOn hu_cd.continuousOn).bddBelow
  let M : ℝ := max (max M' (-m')) 1
  have hu_bd : ∀ x ∈ Icc c₁ c₂, -M ≤ u x ∧ u x ≤ M := fun x hx ↦
    ⟨by linarith [hm' ⟨x, hx, rfl⟩, le_max_right M' (-m'), le_max_left (max M' (-m')) 1],
     (hM' ⟨x, hx, rfl⟩).trans ((le_max_left M' (-m')).trans (le_max_left _ _))⟩
  let ψ : ℝ → ℝ := smoothBumpFn x₀ δ₀
  have hψ_meas : Measurable ψ := (lipschitzWith_smoothBumpFn x₀ hδ₀).continuous.measurable
  let I_x : Set ℝ := Ioo (x₀ - δ₀) (x₀ + δ₀)
  have hIx_sub : I_x ⊆ Ioo c₁ c₂ := fun x hx ↦
    ⟨by linarith [hx.1, hδ₀_le1, hx₀.1], by linarith [hx.2, hδ₀_le2, hx₀.2]⟩
  let K : Set (WithLp 2 (ℝ × ℝ)) := WithLp.ofLp ⁻¹' (Ioo c₁ c₂ ×ˢ Ioo (-M - 2) (M + 2))
  have hK_open : IsOpen K :=
    (isOpen_Ioo.prod isOpen_Ioo).preimage (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_ball (0 : WithLp 2 (ℝ × ℝ))]
    refine ⟨max |c₁| |c₂| + (M + 2) + 2, fun p hp ↦ ?_⟩
    rw [mem_ball_zero_iff]
    have hx1 : |(WithLp.ofLp p).1| ≤ max |c₁| |c₂| := abs_le.2
      ⟨by linarith [hp.1.1, neg_abs_le c₁, le_max_left |c₁| |c₂|],
       by linarith [hp.1.2, le_abs_self c₂, le_max_right |c₁| |c₂|]⟩
    have hx2 : |(WithLp.ofLp p).2| ≤ M + 2 := abs_le.2
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    have hsq : ‖p‖ ^ 2 ≤ (max |c₁| |c₂| + (M + 2) + 1) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(WithLp.ofLp p).1‖ ^ 2 + ‖(WithLp.ofLp p).2‖ ^ 2 ≤ _
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [abs_nonneg (WithLp.ofLp p).1, abs_nonneg (WithLp.ofLp p).2]
    exact (le_of_sq_le_sq hsq (by positivity)).trans_lt (by linarith)
  have hK_sub : K ⊆ WithLp.ofLp ⁻¹' (Ioo a b' ×ˢ univ) := fun _ hp ↦
    ⟨⟨hc1.trans hp.1.1, hp.1.2.trans hc2⟩, mem_univ _⟩
  have hminK : IsFractionalAlmostMinimalOn s 0 K
      {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1} :=
    hmin.2.2 K hK_open hK_bdd hK_sub
  let E : Set (WithLp 2 (ℝ × ℝ)) :=
    {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}
  let δ₁ : ℝ := min δ₀ 1
  have hδ₁ : 0 < δ₁ := lt_min hδ₀ zero_lt_one
  let C_dom1 : ℝ := 4 * (C_u : ℝ) + 16 * (1 + 1 / (1 + s)) / δ₀
  let C_dom2 : ℝ := 4 * (1 + 1 / (1 + s))
  let dom_h : ℝ → ℝ := fun h ↦
    if h < δ₁ then C_dom1 * h ^ (η - 1 - s) else C_dom2 * h ^ (-(1 + s))
  have hdom_h_int : IntegrableOn dom_h (Ioi (0 : ℝ)) :=
    integrableOn_split_rpow_dominator hs0 hsη hδ₁
  let J : ℝ → ℝ → ℝ → ℝ := fun ε x h ↦
    h ^ (-(1 + s)) *
      ∫ τ in (0 : ℝ)..1,
        (fractionalGraphSlope s ((u x + τ * ε * ψ x - u (x + h)) / h) +
         fractionalGraphSlope s ((u x + τ * ε * ψ x - (u (x + h) + ε * ψ (x + h))) / h) +
         fractionalGraphSlope s ((u x + τ * ε * ψ x - u (x - h)) / h) +
         fractionalGraphSlope s ((u x + τ * ε * ψ x - (u (x - h) + ε * ψ (x - h))) / h))
  have hJ_bound : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ I_x, ∀ h ∈ Ioi (0 : ℝ),
      ψ x * |J ε x h| ≤ dom_h h := by
    intro ε hε x hx h hh
    have hε0 : 0 < ε := hε.1
    have hh0 : 0 < h := hh
    have hx_sub : x ∈ Ioo c₁ c₂ := hIx_sub hx
    have hψ0 : 0 ≤ ψ x := smoothBumpFn_nonneg x₀ δ₀ x
    have hψ1 : ψ x ≤ 1 := smoothBumpFn_le_one x₀ δ₀ x
    dsimp only [J, dom_h]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hh0 _), ← mul_assoc, mul_comm (ψ x), mul_assoc]
    split_ifs with hlt
    · have hxh_mem : x + h ∈ Icc c₁ c₂ :=
        ⟨by linarith [hx_sub.1], by linarith [hx.2, hlt, min_le_left δ₀ 1, hδ₀_le2, hx₀.2]⟩
      have hxmh_mem : x - h ∈ Icc c₁ c₂ :=
        ⟨by linarith [hx.1, hlt, min_le_left δ₀ 1, hδ₀_le1, hx₀.1], by linarith [hx_sub.2]⟩
      have hA_fold : |(u x - u (x + h)) / h + (u x - u (x - h)) / h| ≤ 2 * (C_u : ℝ) * h ^ η :=
        c1alpha_second_diff_bound (hs0.trans hsη) hu_cd hCu x (Ioo_subset_Icc_self hx_sub)
          h hh0 hxh_mem hxmh_mem
      have h_le1 : h ≤ 1 := hlt.le.trans (min_le_right _ _)
      have h_pow_ge : h ≤ h ^ η := by
        conv_lhs => rw [← Real.rpow_one h]
        exact Real.rpow_le_rpow_of_exponent_ge hh0 h_le1 hη1
      have hlip_p : |ε * ψ x / h - ε * ψ (x + h) / h| ≤ ε * (4 / δ₀) := by
        rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hε0, abs_of_pos hh0, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (smoothBumpFn_diff_div_le x₀ hδ₀ hh0
          (by rw [show x - (x + h) = -h by ring, abs_neg, abs_of_pos hh0])) hε0.le
      have hlip_m : |ε * ψ x / h - ε * ψ (x - h) / h| ≤ ε * (4 / δ₀) := by
        rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hε0, abs_of_pos hh0, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (smoothBumpFn_diff_div_le x₀ hδ₀ hh0
          (by rw [show x - (x - h) = h by ring, abs_of_pos hh0])) hε0.le
      have hfold := slope_bump_fold_bound hs0 hψ0 hψ1 hε0 hh0
        (by positivity : 0 ≤ 2 * (C_u : ℝ) * h ^ η) hA_fold hlip_p hlip_m
      dsimp only at hfold
      have heq1 (τ : ℝ) : (u x + τ * ε * ψ x - u (x + h)) / h =
          (u x - u (x + h)) / h + τ * (ε * ψ x / h) := by ring
      have heq2 (τ : ℝ) : (u x + τ * ε * ψ x - (u (x + h) + ε * ψ (x + h))) / h =
          (u x - u (x + h)) / h - (1 - τ) * (ε * ψ x / h) +
            (ε * ψ x / h - ε * ψ (x + h) / h) := by ring
      have heq3 (τ : ℝ) : (u x + τ * ε * ψ x - u (x - h)) / h =
          (u x - u (x - h)) / h + τ * (ε * ψ x / h) := by ring
      have heq4 (τ : ℝ) : (u x + τ * ε * ψ x - (u (x - h) + ε * ψ (x - h))) / h =
          (u x - u (x - h)) / h - (1 - τ) * (ε * ψ x / h) +
            (ε * ψ x / h - ε * ψ (x - h) / h) := by ring
      simp_rw [heq1, heq2, heq3, heq4]
      have hfold_η : 2 * (2 * (C_u : ℝ) * h ^ η) + 4 * (1 + 1 / (1 + s)) * (4 / δ₀) * h ≤
          C_dom1 * h ^ η := by
        have hmul_η : 4 * (1 + 1 / (1 + s)) * (4 / δ₀) * h ≤
            4 * (1 + 1 / (1 + s)) * (4 / δ₀) * h ^ η :=
          mul_le_mul_of_nonneg_left h_pow_ge (by positivity)
        have heq_dom : 2 * (2 * (C_u : ℝ) * h ^ η) + 4 * (1 + 1 / (1 + s)) * (4 / δ₀) * h ^ η =
            C_dom1 * h ^ η := by dsimp only [C_dom1]; ring
        linarith
      exact (mul_le_mul_of_nonneg_left (hfold.trans hfold_η) (Real.rpow_nonneg hh0.le _)).trans_eq
        (by rw [mul_left_comm, ← Real.rpow_add hh0]; congr 2; ring)
    · have hc : Continuous fun τ : ℝ ↦
          |fractionalGraphSlope s ((u x + τ * ε * ψ x - u (x + h)) / h) +
           fractionalGraphSlope s ((u x + τ * ε * ψ x - (u (x + h) + ε * ψ (x + h))) / h) +
           fractionalGraphSlope s ((u x + τ * ε * ψ x - u (x - h)) / h) +
           fractionalGraphSlope s ((u x + τ * ε * ψ x - (u (x - h) + ε * ψ (x - h))) / h)| := by
        have hs := continuous_fractionalGraphSlope s; fun_prop
      have hb_int : |∫ τ in (0 : ℝ)..1,
          (fractionalGraphSlope s ((u x + τ * ε * ψ x - u (x + h)) / h) +
           fractionalGraphSlope s ((u x + τ * ε * ψ x - (u (x + h) + ε * ψ (x + h))) / h) +
           fractionalGraphSlope s ((u x + τ * ε * ψ x - u (x - h)) / h) +
           fractionalGraphSlope s ((u x + τ * ε * ψ x - (u (x - h) + ε * ψ (x - h))) / h))| ≤
          C_dom2 :=
        (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
          ((intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable 0 1)
            intervalIntegrable_const fun τ _ ↦ abs_slopeBumpFourSum_le hs0 u ψ x τ h).trans_eq
            (by simp [C_dom2]))
      have hψ_hb := (mul_le_mul hψ1 hb_int (abs_nonneg _) zero_le_one).trans_eq (one_mul C_dom2)
      exact (mul_le_mul_of_nonneg_left hψ_hb (Real.rpow_nonneg hh0.le _)).trans_eq (by ring)
  have hvar : ∀ ε ∈ Ioc (0 : ℝ) 1, 0 ≤ ∫ x in I_x, ψ x * ∫ h in Ioi (0 : ℝ), J ε x h := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    let uε : ℝ → ℝ := fun x ↦ u x + ε * ψ x
    have huε_meas : Measurable uε := hu_meas.add (measurable_const.mul hψ_meas)
    let F : Set (WithLp 2 (ℝ × ℝ)) :=
      {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < uε (WithLp.ofLp x).1}
    have hF_null : NullMeasurableSet F volume := by
      let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < uε p.1}
      have hBm : MeasurableSet B := measurableSet_lt measurable_snd (huε_meas.comp measurable_fst)
      have heq : F = (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ) ⁻¹' B := rfl
      rw [heq]
      exact (hBm.preimage
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous.measurable).nullMeasurableSet
    have hEF : E ⊆ F := fun p hp ↦ lt_of_lt_of_le hp
      (le_add_of_nonneg_right (mul_nonneg hε0.le (smoothBumpFn_nonneg x₀ δ₀ _)))
    have hsubK : F \ E ⊆ K := by
      rintro p ⟨hpF, hpE⟩
      have hlt : (WithLp.ofLp p).2 < u (WithLp.ofLp p).1 + ε * ψ (WithLp.ofLp p).1 := hpF
      have hge : u (WithLp.ofLp p).1 ≤ (WithLp.ofLp p).2 := not_lt.1 hpE
      have hx_mem : (WithLp.ofLp p).1 ∈ I_x := by
        by_contra hnot
        have h0 : ψ (WithLp.ofLp p).1 = 0 := smoothBumpFn_eq_zero_of_notMem_Ioo hnot
        rw [h0, mul_zero, add_zero] at hlt
        linarith
      have hxIcc : (WithLp.ofLp p).1 ∈ Icc c₁ c₂ := Ioo_subset_Icc_self (hIx_sub hx_mem)
      have hmul : ε * ψ (WithLp.ofLp p).1 ≤ 1 :=
        (mul_le_mul hε.2 (smoothBumpFn_le_one x₀ δ₀ _)
          (smoothBumpFn_nonneg x₀ δ₀ _) zero_le_one).trans_eq (one_mul 1)
      exact ⟨hIx_sub hx_mem,
        ⟨by linarith [(hu_bd _ hxIcc).1], by linarith [(hu_bd _ hxIcc).2]⟩⟩
    have hnl_le : nonlocalInteraction s (F \ E) E ≤ nonlocalInteraction s (F \ E) Fᶜ :=
      nonlocalInteraction_sdiff_le_of_isFractionalAlmostMinimalOn hEF hsubK
        hK_open.measurableSet.nullMeasurableSet hF_null hminK
    let A' : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ I_x ∧ u p.1 ≤ p.2 ∧ p.2 < uε p.1}
    have hA'_eq : F \ E = (WithLp.ofLp (p := 2)) ⁻¹' A' := by
      ext p
      constructor
      · rintro ⟨hpF, hpE⟩
        have hlt : (WithLp.ofLp p).2 < uε (WithLp.ofLp p).1 := hpF
        have hge : u (WithLp.ofLp p).1 ≤ (WithLp.ofLp p).2 := not_lt.1 hpE
        have hx : (WithLp.ofLp p).1 ∈ I_x := by
          by_contra hnot
          have h0 : ψ (WithLp.ofLp p).1 = 0 := smoothBumpFn_eq_zero_of_notMem_Ioo hnot
          dsimp only [uε] at hlt; rw [h0, mul_zero, add_zero] at hlt; linarith
        exact ⟨hx, hge, hlt⟩
      · rintro ⟨_, h1, h2⟩; exact ⟨h2, not_lt.2 h1⟩
    let E' : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 < u q.1}
    let Fc' : Set (ℝ × ℝ) := {q : ℝ × ℝ | uε q.1 ≤ q.2}
    have hE_eq : E = (WithLp.ofLp (p := 2)) ⁻¹' E' := rfl
    have hFc_eq : Fᶜ = (WithLp.ofLp (p := 2)) ⁻¹' Fc' := by ext q; simp [F, Fc', not_lt]
    let gE : ℝ → ℝ → ℝ → ℝ := fun x y h ↦
      h ^ (-(1 + s)) *
        ((improperSlopeConst s - fractionalGraphSlope s ((y - u (x + h)) / h)) +
         (improperSlopeConst s - fractionalGraphSlope s ((y - u (x - h)) / h)))
    let gF : ℝ → ℝ → ℝ → ℝ := fun x y h ↦
      h ^ (-(1 + s)) *
        ((improperSlopeConst s + fractionalGraphSlope s ((y - uε (x + h)) / h)) +
         (improperSlopeConst s + fractionalGraphSlope s ((y - uε (x - h)) / h)))
    have hgE_nn : ∀ x y : ℝ, ∀ h ∈ Ioi (0 : ℝ), 0 ≤ gE x y h := fun x y h hh ↦
      mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hh).le _)
        (add_nonneg (slopeTail_sub_nonneg hs0 _) (slopeTail_sub_nonneg hs0 _))
    have hgF_nn : ∀ x y : ℝ, ∀ h ∈ Ioi (0 : ℝ), 0 ≤ gF x y h := fun x y h hh ↦
      mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hh).le _)
        (add_nonneg (slopeTail_add_nonneg hs0 _) (slopeTail_add_nonneg hs0 _))
    have hkern : Measurable fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (ENNReal.ofReal √((z.1.1 - z.2.1) ^ 2 + (z.1.2 - z.2.2) ^ 2))⁻¹ ^ (2 + s) := by
      have hrad : Measurable fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦
          (z.1.1 - z.2.1) ^ 2 + (z.1.2 - z.2.2) ^ 2 :=
        ((measurable_fst.fst.sub measurable_snd.fst).pow_const 2).add
          ((measurable_fst.snd.sub measurable_snd.snd).pow_const 2)
      exact ((Real.continuous_sqrt.measurable.comp hrad).ennreal_ofReal.inv).pow_const (2 + s)
    have hInteraction_eq (S : Set (WithLp 2 (ℝ × ℝ))) (S' : Set (ℝ × ℝ))
        (hS_eq : S = (WithLp.ofLp (p := 2)) ⁻¹' S') (hS'm : MeasurableSet S')
        (G : ℝ → ℝ → ℝ → ℝ)
        (hG_fold : ∀ x y : ℝ,
          (∫⁻ q in S', (ENNReal.ofReal √((x - q.1) ^ 2 + (y - q.2) ^ 2))⁻¹ ^ (2 + s)) =
            ∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal (G x y h)) :
        nonlocalInteraction s (F \ E) S =
          ∫⁻ x in I_x, ∫⁻ y in Ico (u x) (uε x),
            ∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal (G x y h) := by
      rw [nonlocalInteraction_comm, hS_eq, hA'_eq, nonlocalInteraction_withLp_eq]
      have hA'm : MeasurableSet A' :=
        (measurableSet_Ioo.preimage measurable_fst).inter
          ((measurableSet_le (hu_meas.comp measurable_fst) measurable_snd).inter
            (measurableSet_lt measurable_snd (huε_meas.comp measurable_fst)))
      have hslice_m : Measurable fun p : ℝ × ℝ ↦
          ∫⁻ q in S', (ENNReal.ofReal √((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2))⁻¹ ^ (2 + s) := by
        have heq_ind : (fun p : ℝ × ℝ ↦
            ∫⁻ q in S', (ENNReal.ofReal √((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2))⁻¹ ^ (2 + s)) =
            fun p : ℝ × ℝ ↦ ∫⁻ q : ℝ × ℝ, S'.indicator
              (fun q' ↦ (ENNReal.ofReal √((q'.1 - p.1) ^ 2 + (q'.2 - p.2) ^ 2))⁻¹ ^ (2 + s)) q := by
          ext p; exact (lintegral_indicator hS'm _).symm
        rw [heq_ind]
        have hm2 : Measurable fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ S'.indicator
            (fun q' ↦
              (ENNReal.ofReal √((q'.1 - z.1.1) ^ 2 + (q'.2 - z.1.2) ^ 2))⁻¹ ^ (2 + s)) z.2 := by
          have heq2 : (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ S'.indicator
              (fun q' ↦
                (ENNReal.ofReal √((q'.1 - z.1.1) ^ 2 + (q'.2 - z.1.2) ^ 2))⁻¹ ^ (2 + s)) z.2) =
              (univ ×ˢ S').indicator fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦
                (ENNReal.ofReal √((z.2.1 - z.1.1) ^ 2 + (z.2.2 - z.1.2) ^ 2))⁻¹ ^ (2 + s) := by
            ext ⟨p, q⟩; by_cases hq : q ∈ S' <;> simp [hq]
          rw [heq2]
          exact (hkern.comp (measurable_snd.prodMk measurable_fst)).indicator
            (MeasurableSet.univ.prod hS'm)
        exact hm2.lintegral_prod_right'
      rw [← lintegral_indicator hA'm]
      nth_rw 1 [Measure.volume_eq_prod]
      rw [lintegral_prod _ (hslice_m.indicator hA'm).aemeasurable,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ I_x
      · rw [indicator_of_mem hx, ← lintegral_indicator measurableSet_Ico]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ Ico (u x) (uε x)
        · have hxy : (x, y) ∈ A' := ⟨hx, hy.1, hy.2⟩
          rw [indicator_of_mem hy, indicator_of_mem hxy]
          have hsym : ∀ q : ℝ × ℝ,
              (q.1 - x) ^ 2 + (q.2 - y) ^ 2 = (x - q.1) ^ 2 + (y - q.2) ^ 2 := fun _ ↦ by ring
          simp_rw [hsym]; exact hG_fold x y
        · rw [indicator_of_notMem hy,
            indicator_of_notMem (fun h : (x, y) ∈ A' ↦ hy ⟨h.2.1, h.2.2⟩)]
      · rw [indicator_of_notMem hx]
        have h0 : ∀ y : ℝ, A'.indicator (fun p : ℝ × ℝ ↦ ∫⁻ q in S',
            (ENNReal.ofReal √((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2))⁻¹ ^ (2 + s)) (x, y) = 0 :=
          fun y ↦ indicator_of_notMem (fun h : (x, y) ∈ A' ↦ hx h.1) _
        simp [h0]
    have hE'm : MeasurableSet E' := measurableSet_lt measurable_snd (hu_meas.comp measurable_fst)
    have hFc'm : MeasurableSet Fc' := measurableSet_le (huε_meas.comp measurable_fst) measurable_snd
    have hkern_xy (x y : ℝ) : Measurable fun q : ℝ × ℝ ↦
        (ENNReal.ofReal √((x - q.1) ^ 2 + (y - q.2) ^ 2))⁻¹ ^ (2 + s) :=
      (((Real.continuous_sqrt.measurable.comp
        (((measurable_const.sub measurable_fst).pow_const 2).add
          ((measurable_const.sub measurable_snd).pow_const 2))).ennreal_ofReal.inv).pow_const
        (2 + s))
    have hFold_eq (S : Set (WithLp 2 (ℝ × ℝ))) (S' : Set (ℝ × ℝ))
        (hS_eq : S = (WithLp.ofLp (p := 2)) ⁻¹' S') (hS'm : MeasurableSet S')
        (sliceSet : ℝ → Set ℝ) (hslice_ms : ∀ x', MeasurableSet (sliceSet x'))
        (hmem_S' : ∀ x' y', (x', y') ∈ S' ↔ y' ∈ sliceSet x')
        (k : ℝ → ℝ → ℝ → ℝ)
        (hk_meas : ∀ x y, Measurable fun x' : ℝ ↦ ENNReal.ofReal (k x y x'))
        (hk_nn : ∀ x y x', 0 < |x - x'| → 0 ≤ k x y x')
        (hrpow_eq : ∀ x y x', 0 < |x - x'| →
          (∫⁻ y' in sliceSet x',
            (ENNReal.ofReal √(|x - x'| ^ 2 + (y - y') ^ 2))⁻¹ ^ (2 + s)) =
            ENNReal.ofReal (k x y x'))
        (G : ℝ → ℝ → ℝ → ℝ)
        (hG_eq : ∀ x y h, 0 < h → k x y (x + h) + k x y (x - h) = G x y h) :
        nonlocalInteraction s (F \ E) S =
          ∫⁻ x in I_x, ∫⁻ y in Ico (u x) (uε x),
            ∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal (G x y h) := by
      refine hInteraction_eq S S' hS_eq hS'm G fun x y ↦ ?_
      rw [← lintegral_indicator hS'm, Measure.volume_eq_prod, lintegral_prod _
        ((hkern_xy x y).indicator hS'm).aemeasurable]
      have hinner : ∀ x' : ℝ,
          (∫⁻ y' : ℝ, S'.indicator (fun q ↦
            (ENNReal.ofReal √((x - q.1) ^ 2 + (y - q.2) ^ 2))⁻¹ ^ (2 + s)) (x', y')) =
            if x' = x then ∫⁻ y' in sliceSet x, (ENNReal.ofReal √((y - y') ^ 2))⁻¹ ^ (2 + s)
            else ENNReal.ofReal (k x y x') := by
        intro x'
        have hslice : (∫⁻ y' : ℝ, S'.indicator (fun q ↦
            (ENNReal.ofReal √((x - q.1) ^ 2 + (y - q.2) ^ 2))⁻¹ ^ (2 + s)) (x', y')) =
            ∫⁻ y' in sliceSet x',
              (ENNReal.ofReal √((x - x') ^ 2 + (y - y') ^ 2))⁻¹ ^ (2 + s) := by
          rw [← lintegral_indicator (hslice_ms x')]
          refine lintegral_congr fun y' ↦ ?_
          by_cases hy' : y' ∈ sliceSet x'
          · rw [indicator_of_mem ((hmem_S' x' y').2 hy'), indicator_of_mem hy']
          · rw [indicator_of_notMem (mt (hmem_S' x' y').1 hy'), indicator_of_notMem hy']
        rw [hslice]
        split_ifs with hxx'
        · subst hxx'; simp
        · have hr : 0 < |x - x'| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hxx'))
          have hsq : ∀ y' : ℝ, (x - x') ^ 2 + (y - y') ^ 2 = |x - x'| ^ 2 + (y - y') ^ 2 :=
            fun _ ↦ by rw [sq_abs]
          simp_rw [hsq]; exact hrpow_eq x y x' hr
      simp_rw [hinner]
      have hae_ne : (fun x' : ℝ ↦
          if x' = x then ∫⁻ y' in sliceSet x, (ENNReal.ofReal √((y - y') ^ 2))⁻¹ ^ (2 + s)
          else ENNReal.ofReal (k x y x')) =ᵐ[volume] fun x' : ℝ ↦ ENNReal.ofReal (k x y x') := by
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton x)] with x' hx'
        exact ite_eq_right hx'
      rw [lintegral_congr_ae hae_ne, lintegral_real_fold (hk_meas x y) x,
        ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun h ↦ ?_
      by_cases hh : h ∈ Ioi (0 : ℝ)
      · have hh0 : 0 < h := hh
        have ha1 : 0 < |x - (x + h)| := by
          rw [show x - (x + h) = -h by ring, abs_neg, abs_of_pos hh0]; exact hh0
        have ha2 : 0 < |x - (x - h)| := by
          rw [show x - (x - h) = h by ring, abs_of_pos hh0]; exact hh0
        rw [indicator_of_mem hh, indicator_of_mem hh,
          ← ENNReal.ofReal_add (hk_nn x y (x + h) ha1) (hk_nn x y (x - h) ha2), hG_eq x y h hh0]
      · rw [indicator_of_notMem hh, indicator_of_notMem hh]
    have hFE_eq : nonlocalInteraction s (F \ E) E =
        ∫⁻ x in I_x, ∫⁻ y in Ico (u x) (uε x),
          ∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal (gE x y h) :=
      hFold_eq E E' hE_eq hE'm (fun x' ↦ Iio (u x')) (fun _ ↦ measurableSet_Iio)
        (fun _ _ ↦ Iff.rfl)
        (fun x y x' ↦ |x - x'| ^ (-(1 + s)) *
          (improperSlopeConst s - fractionalGraphSlope s ((y - u x') / |x - x'|)))
        (fun x y ↦ ENNReal.measurable_ofReal.comp
          (((continuous_abs.measurable.comp (measurable_const.sub measurable_id)).pow_const _).mul
            (measurable_const.sub ((continuous_fractionalGraphSlope s).measurable.comp
              ((measurable_const.sub hu_meas).div
                (continuous_abs.measurable.comp (measurable_const.sub measurable_id)))))))
        (fun _ _ _ hr ↦ mul_nonneg (Real.rpow_nonneg hr.le _) (slopeTail_sub_nonneg hs0 _))
        (fun _ _ _ hr ↦ lintegral_Iio_rpow_sq hs0 hr) gE fun x y h hh0 ↦ by
          rw [show x - (x + h) = -h by ring, abs_neg, abs_of_pos hh0,
            show x - (x - h) = h by ring, abs_of_pos hh0]
          dsimp only [gE]; ring
    have hFFc_eq : nonlocalInteraction s (F \ E) Fᶜ =
        ∫⁻ x in I_x, ∫⁻ y in Ico (u x) (uε x),
          ∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal (gF x y h) :=
      hFold_eq Fᶜ Fc' hFc_eq hFc'm (fun x' ↦ Ici (uε x')) (fun _ ↦ measurableSet_Ici)
        (fun _ _ ↦ Iff.rfl)
        (fun x y x' ↦ |x - x'| ^ (-(1 + s)) *
          (improperSlopeConst s + fractionalGraphSlope s ((y - uε x') / |x - x'|)))
        (fun x y ↦ ENNReal.measurable_ofReal.comp
          (((continuous_abs.measurable.comp (measurable_const.sub measurable_id)).pow_const _).mul
            (measurable_const.add ((continuous_fractionalGraphSlope s).measurable.comp
              ((measurable_const.sub huε_meas).div
                (continuous_abs.measurable.comp (measurable_const.sub measurable_id)))))))
        (fun _ _ _ hr ↦ mul_nonneg (Real.rpow_nonneg hr.le _) (slopeTail_add_nonneg hs0 _))
        (fun _ _ _ hr ↦ lintegral_Ici_rpow_sq hs0 hr) gF fun x y h hh0 ↦ by
          rw [show x - (x + h) = -h by ring, abs_neg, abs_of_pos hh0,
            show x - (x - h) = h by ring, abs_of_pos hh0]
          dsimp only [gF]; ring
    have hchange_y : ∀ (G : ℝ → ℝ → ℝ → ℝ),
        (∀ x y : ℝ, ∀ h ∈ Ioi (0 : ℝ), 0 ≤ G x y h) →
        (Measurable fun z : (ℝ × ℝ) × ℝ ↦ G z.1.1 z.1.2 z.2) →
        (∫⁻ x in I_x, ∫⁻ y in Ico (u x) (uε x), ∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal (G x y h)) =
          ENNReal.ofReal ε * ∫⁻ x in I_x, ∫⁻ τ in Ioo (0 : ℝ) 1, ∫⁻ h in Ioi (0 : ℝ),
            ENNReal.ofReal (ψ x * G x (u x + τ * ε * ψ x) h) := by
      intro G _ hG_meas
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hψx : 0 < ψ x := smoothBumpFn_pos_of_mem_Ioo hx
      have hlen : 0 < ε * ψ x := mul_pos hε0 hψx
      have hIco_ae : Ico (u x) (uε x) =ᵐ[volume] Ioo (u x) (uε x) := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun z hz ↦ ?_) (measure_singleton (u x)),
          measure_mono_null (fun _ hz ↦ False.elim (hz.2 (Ioo_subset_Ico_self hz.1)))
            measure_empty⟩
        simp only [Set.mem_sdiff, mem_Ico, mem_Ioo, not_and, not_lt] at hz
        exact mem_singleton_iff.2 (le_antisymm (by_contra fun hgt ↦
          not_le.2 hz.1.2 (hz.2 (lt_of_not_ge hgt))) hz.1.1)
      rw [Measure.restrict_congr_set hIco_ae]
      have hm_aff : Measurable (fun τ : ℝ ↦ u x + τ * ε * ψ x) :=
        measurable_const.add ((measurable_id.mul measurable_const).mul measurable_const)
      have hmap : (volume : Measure ℝ).map (fun τ : ℝ ↦ u x + τ * ε * ψ x) =
          ENNReal.ofReal (ε * ψ x)⁻¹ • volume := by
        have hIoc : ∀ a₁ b₁ : ℝ,
            ((volume : Measure ℝ).map (fun τ : ℝ ↦ u x + τ * ε * ψ x)) (Ioc a₁ b₁) =
              (ENNReal.ofReal (ε * ψ x)⁻¹ • volume) (Ioc a₁ b₁) := by
          intro a₁ b₁
          rw [Measure.map_apply hm_aff measurableSet_Ioc, smul_apply, smul_eq_mul,
            Real.volume_Ioc]
          have hpre1 : (fun τ : ℝ ↦ u x + τ * ε * ψ x) ⁻¹' Ioc a₁ b₁ =
              Ioc ((a₁ - u x) / (ε * ψ x)) ((b₁ - u x) / (ε * ψ x)) := by
            ext τ; simp only [mem_preimage, mem_Ioc]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(div_lt_iff₀ hlen).2 (by linarith),
                (le_div_iff₀ hlen).2 (by linarith)⟩,
              fun ⟨h1, h2⟩ ↦ ⟨by have := (div_lt_iff₀ hlen).1 h1; linarith,
                by have := (le_div_iff₀ hlen).1 h2; linarith⟩⟩
          rw [hpre1, Real.volume_Ioc, ← ENNReal.ofReal_mul (inv_nonneg.2 hlen.le)]
          congr 1; field_simp; ring
        have : IsLocallyFiniteMeasure
            ((volume : Measure ℝ).map (fun τ : ℝ ↦ u x + τ * ε * ψ x)) := by
          refine ⟨fun z ↦ ⟨Ioc (z - 1) (z + 1), Ioc_mem_nhds (by linarith) (by linarith), ?_⟩⟩
          rw [hIoc]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioc_lt_top
        exact Measure.ext_of_Ioc _ _ fun a₁ b₁ _ ↦ hIoc a₁ b₁
      have hvol_eq : (volume : Measure ℝ) =
          ENNReal.ofReal (ε * ψ x) •
            ((volume : Measure ℝ).map (fun τ : ℝ ↦ u x + τ * ε * ψ x)) := by
        rw [hmap, smul_smul, ← ENNReal.ofReal_mul hlen.le, mul_inv_cancel₀ hlen.ne',
          ENNReal.ofReal_one, one_smul]
      have hpre : (fun τ : ℝ ↦ u x + τ * ε * ψ x) ⁻¹' Ioo (u x) (uε x) = Ioo (0 : ℝ) 1 := by
        ext τ; simp only [mem_preimage, mem_Ioo, uε]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨pos_of_mul_pos_left (by linarith : 0 < τ * (ε * ψ x)) hlen.le,
            lt_of_mul_lt_mul_right (by linarith : τ * (ε * ψ x) < 1 * (ε * ψ x)) hlen.le⟩
        · rintro ⟨h0, h1⟩
          have hm1 : 0 < τ * (ε * ψ x) := mul_pos h0 hlen
          have hm2 : τ * (ε * ψ x) < 1 * (ε * ψ x) := mul_lt_mul_of_pos_right h1 hlen
          exact ⟨by linarith, by linarith⟩
      let H : ℝ → ℝ≥0∞ := fun y ↦ ∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal (G x y h)
      have hH_meas : Measurable H := by
        have hm_sub : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (G x p.1 p.2) :=
          ENNReal.measurable_ofReal.comp
            (hG_meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
        exact hm_sub.lintegral_prod_right'
      rw [← lintegral_indicator measurableSet_Ioo]
      nth_rw 1 [hvol_eq]
      rw [lintegral_smul_measure, smul_eq_mul,
        lintegral_map (hH_meas.indicator measurableSet_Ioo) hm_aff,
        ENNReal.ofReal_mul hε0.le, mul_assoc]
      congr 1
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun τ ↦ ?_
      by_cases hτ : τ ∈ Ioo (0 : ℝ) 1
      · have hτ' : u x + τ * ε * ψ x ∈ Ioo (u x) (uε x) := by
          change τ ∈ (fun t : ℝ ↦ u x + t * ε * ψ x) ⁻¹' Ioo (u x) (uε x)
          rwa [hpre]
        rw [indicator_of_mem hτ', indicator_of_mem hτ]
        dsimp only [H]
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun h _ ↦ ?_
        rw [ENNReal.ofReal_mul hψx.le]
      · have hτ' : u x + τ * ε * ψ x ∉ Ioo (u x) (uε x) := by
          change τ ∉ (fun t : ℝ ↦ u x + t * ε * ψ x) ⁻¹' Ioo (u x) (uε x)
          rwa [hpre]
        rw [indicator_of_notMem hτ', indicator_of_notMem hτ, mul_zero]
    have hgE_meas : Measurable fun z : (ℝ × ℝ) × ℝ ↦ gE z.1.1 z.1.2 z.2 := by
      refine (measurable_snd.pow_const _).mul (Measurable.add ?_ ?_)
      · exact measurable_const.sub ((continuous_fractionalGraphSlope s).measurable.comp
          ((measurable_fst.snd.sub (hu_meas.comp
            (measurable_fst.fst.add measurable_snd))).div measurable_snd))
      · exact measurable_const.sub ((continuous_fractionalGraphSlope s).measurable.comp
          ((measurable_fst.snd.sub (hu_meas.comp
            (measurable_fst.fst.sub measurable_snd))).div measurable_snd))
    have hgF_meas : Measurable fun z : (ℝ × ℝ) × ℝ ↦ gF z.1.1 z.1.2 z.2 := by
      refine (measurable_snd.pow_const _).mul (Measurable.add ?_ ?_)
      · exact measurable_const.add ((continuous_fractionalGraphSlope s).measurable.comp
          ((measurable_fst.snd.sub (huε_meas.comp
            (measurable_fst.fst.add measurable_snd))).div measurable_snd))
      · exact measurable_const.add ((continuous_fractionalGraphSlope s).measurable.comp
          ((measurable_fst.snd.sub (huε_meas.comp
            (measurable_fst.fst.sub measurable_snd))).div measurable_snd))
    rw [hFE_eq, hFFc_eq, hchange_y gE hgE_nn hgE_meas,
      hchange_y gF hgF_nn hgF_meas] at hnl_le
    have hlint_le :
        (∫⁻ x in I_x, ∫⁻ τ in Ioo (0 : ℝ) 1, ∫⁻ h in Ioi (0 : ℝ),
          ENNReal.ofReal (ψ x * gE x (u x + τ * ε * ψ x) h)) ≤
        ∫⁻ x in I_x, ∫⁻ τ in Ioo (0 : ℝ) 1, ∫⁻ h in Ioi (0 : ℝ),
          ENNReal.ofReal (ψ x * gF x (u x + τ * ε * ψ x) h) :=
      (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hε0).ne' ENNReal.ofReal_ne_top).1 hnl_le
    have hswap_lint (G : ℝ → ℝ → ℝ → ℝ)
        (hG_meas : Measurable fun z : (ℝ × ℝ) × ℝ ↦ G z.1.1 z.1.2 z.2) (x : ℝ) :
        (∫⁻ τ in Ioo (0 : ℝ) 1, ∫⁻ h in Ioi (0 : ℝ),
          ENNReal.ofReal (ψ x * G x (u x + τ * ε * ψ x) h)) =
        ∫⁻ h in Ioi (0 : ℝ), ∫⁻ τ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (ψ x * G x (u x + τ * ε * ψ x) h) := by
      have hG1 : Measurable fun p : ℝ × ℝ ↦ G x (u x + p.1 * ε * ψ x) p.2 := by
        have hlin : Measurable fun p : ℝ × ℝ ↦ u x + p.1 * ε * ψ x :=
          measurable_const.add ((measurable_fst.mul measurable_const).mul measurable_const)
        exact hG_meas.comp ((measurable_const.prodMk hlin).prodMk measurable_snd)
      have hm : Measurable (Function.uncurry fun τ h : ℝ ↦
          ENNReal.ofReal (ψ x * G x (u x + τ * ε * ψ x) h)) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul hG1)
      exact lintegral_lintegral_swap hm.aemeasurable
    simp_rw [hswap_lint gE hgE_meas, hswap_lint gF hgF_meas] at hlint_le
    let C_F2 : ℝ := (improperSlopeConst s + (1 + 1 / (1 + s))) +
      (improperSlopeConst s + (1 + 1 / (1 + s)))
    have hgE_ub : ∀ x y : ℝ, ∀ h ∈ Ioi (0 : ℝ), gE x y h ≤ h ^ (-(1 + s)) * C_F2 := by
      intro x y h hh
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.rpow_nonneg (mem_Ioi.mp hh).le _)
      · linarith [neg_abs_le (fractionalGraphSlope s ((y - u (x + h)) / h)),
          abs_fractionalGraphSlope_le hs0 ((y - u (x + h)) / h)]
      · linarith [neg_abs_le (fractionalGraphSlope s ((y - u (x - h)) / h)),
          abs_fractionalGraphSlope_le hs0 ((y - u (x - h)) / h)]
    have hgF_ub : ∀ x y : ℝ, ∀ h ∈ Ioi (0 : ℝ), gF x y h ≤ h ^ (-(1 + s)) * C_F2 := by
      intro x y h hh
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.rpow_nonneg (mem_Ioi.mp hh).le _)
      · linarith [(le_abs_self (fractionalGraphSlope s ((y - uε (x + h)) / h))).trans
          (abs_fractionalGraphSlope_le hs0 _)]
      · linarith [(le_abs_self (fractionalGraphSlope s ((y - uε (x - h)) / h))).trans
          (abs_fractionalGraphSlope_le hs0 _)]
    have hslice_int (G : ℝ → ℝ → ℝ → ℝ)
        (hG_meas : Measurable fun z : (ℝ × ℝ) × ℝ ↦ G z.1.1 z.1.2 z.2)
        (hG_nn : ∀ x y : ℝ, ∀ h ∈ Ioi (0 : ℝ), 0 ≤ G x y h)
        (hG_ub : ∀ x y : ℝ, ∀ h ∈ Ioi (0 : ℝ), G x y h ≤ h ^ (-(1 + s)) * C_F2)
        (x h : ℝ) (hh : h ∈ Ioi (0 : ℝ)) :
        IntegrableOn (fun τ : ℝ ↦ ψ x * G x (u x + τ * ε * ψ x) h) (Ioo (0 : ℝ) 1) := by
      refine (integrableOn_const (hs := measure_Ioo_lt_top.ne)
        (C := 1 * (h ^ (-(1 + s)) * C_F2))).mono' ?_ ?_
      · have hlin : Measurable fun τ : ℝ ↦ u x + τ * ε * ψ x :=
          measurable_const.add ((measurable_id.mul measurable_const).mul measurable_const)
        have hG2 : Measurable fun τ : ℝ ↦ G x (u x + τ * ε * ψ x) h :=
          hG_meas.comp ((measurable_const.prodMk hlin).prodMk measurable_const)
        exact (measurable_const.mul hG2).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ _
        rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (smoothBumpFn_nonneg x₀ δ₀ x) (hG_nn _ _ h hh))]
        exact mul_le_mul (smoothBumpFn_le_one x₀ δ₀ x) (hG_ub x _ h hh)
          (hG_nn _ _ h hh) zero_le_one
    have hlint_finF :
        (∫⁻ x in I_x, ∫⁻ h in Ioi (0 : ℝ), ∫⁻ τ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (ψ x * gF x (u x + τ * ε * ψ x) h)) < ⊤ := by
      let L_u : ℝ := |derivWithin u (Icc c₁ c₂) x₀| + (C_u : ℝ) * (c₂ - c₁) ^ η
      have hL_u_nn : 0 ≤ L_u := by
        have hc12 : 0 ≤ c₂ - c₁ := by linarith [hx₀.1, hx₀.2]
        positivity
      let L : ℝ := L_u + 4 / δ₀
      have hL_nn : 0 ≤ L := by positivity
      let C_F1 : ℝ := 2 * tailSlopeBoundConst s L / (s * ε)
      let dom_F : ℝ → ℝ := fun h ↦
        if h < δ₁ then C_F1 * h ^ (1 - 1 - s) else C_F2 * h ^ (-(1 + s))
      have hdom_F_int : IntegrableOn dom_F (Ioi (0 : ℝ)) :=
        integrableOn_split_rpow_dominator hs0 hs1 hδ₁
      have hdom_F_nn : ∀ h ∈ Ioi (0 : ℝ), 0 ≤ dom_F h := by
        intro h hh
        have hh0 : 0 < h := hh
        have hIC : 0 ≤ improperSlopeConst s := by
          simpa using slopeTail_sub_nonneg hs0 (0 : ℝ)
        have hCF1 : 0 < C_F1 := div_pos (mul_pos zero_lt_two (tailSlopeBoundConst_pos hs0 L))
          (mul_pos hs0 hε0)
        dsimp only [dom_F, C_F2]; split_ifs <;> positivity
      have hτ_le : ∀ x ∈ I_x, ∀ h ∈ Ioi (0 : ℝ),
          (∫⁻ τ in Ioo (0 : ℝ) 1, ENNReal.ofReal (ψ x * gF x (u x + τ * ε * ψ x) h)) ≤
            ENNReal.ofReal (dom_F h) := by
        intro x hx h hh
        have hh0 : 0 < h := hh
        have hψx : 0 < ψ x := smoothBumpFn_pos_of_mem_Ioo hx
        have hψ1 : ψ x ≤ 1 := smoothBumpFn_le_one x₀ δ₀ x
        have hτ_int := hslice_int gF hgF_meas hgF_nn hgF_ub x h hh
        rw [← ofReal_integral_eq_lintegral_ofReal hτ_int
          (ae_of_all _ fun τ ↦ mul_nonneg hψx.le (hgF_nn _ _ h hh))]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [dom_F]
        split_ifs with hlt
        · have hx_sub : x ∈ Ioo c₁ c₂ := hIx_sub hx
          have hxh_mem : x + h ∈ Icc c₁ c₂ :=
            ⟨by linarith [hx_sub.1], by linarith [hx.2, hlt, min_le_left δ₀ 1, hδ₀_le2, hx₀.2]⟩
          have hxmh_mem : x - h ∈ Icc c₁ c₂ :=
            ⟨by linarith [hx.1, hlt, min_le_left δ₀ 1, hδ₀_le1, hx₀.1], by linarith [hx_sub.2]⟩
          have hquot := c1alpha_diff_quotient_bound (hs0.trans hsη) (Ioo_subset_Icc_self hx₀)
            hu_cd hCu x (Ioo_subset_Icc_self hx_sub) h hh0
          have hdu_p : |(u (x + h) - u x) / h| ≤ L_u := hquot.1 hxh_mem
          have hdu_m' : |(u (x - h) - u x) / h| ≤ L_u := by
            rw [show (u (x - h) - u x) / h = -((u x - u (x - h)) / h) by ring, abs_neg]
            exact hquot.2 hxmh_mem
          have hdψ_p : |(ψ (x + h) - ψ x) / h| ≤ 4 / δ₀ := by
            rw [abs_div, abs_of_pos hh0]
            exact smoothBumpFn_diff_div_le x₀ hδ₀ hh0 (by rw [add_sub_cancel_left, abs_of_pos hh0])
          have hdψ_m : |(ψ (x - h) - ψ x) / h| ≤ 4 / δ₀ := by
            rw [abs_div, abs_of_pos hh0]
            exact smoothBumpFn_diff_div_le x₀ hδ₀ hh0
              (by rw [show x - h - x = -h by ring, abs_neg, abs_of_pos hh0])
          let a_x : ℝ := ε * ψ x / h
          have hax : 0 < a_x := div_pos (mul_pos hε0 hψx) hh0
          have hterm_le : ∀ x' : ℝ, |(u x' - u x) / h| ≤ L_u → |(ψ x' - ψ x) / h| ≤ 4 / δ₀ →
              ∀ τ ∈ Ioo (0 : ℝ) 1,
                improperSlopeConst s +
                  fractionalGraphSlope s ((u x + τ * ε * ψ x - uε x') / h) ≤
                  tailSlopeBoundConst s L * ((1 - τ) * a_x + 1) ^ (-(1 + s)) := by
            intro x' hdu hdψ τ hτ
            have hduε : |(uε x' - uε x) / h| ≤ L := by
              have htri := abs_add_le ((u x' - u x) / h) (ε * ((ψ x' - ψ x) / h))
              rw [show (u x' - u x) / h + ε * ((ψ x' - ψ x) / h) = (uε x' - uε x) / h by
                dsimp only [uε]; ring, abs_mul, abs_of_pos hε0] at htri
              have hε_ψ := mul_le_mul hε.2 hdψ (abs_nonneg _) zero_le_one
              dsimp only [L]; linarith
            have hp_ge : (1 - τ) * a_x - L ≤ -((u x + τ * ε * ψ x - uε x') / h) := by
              rw [show -((u x + τ * ε * ψ x - uε x') / h) =
                (uε x' - uε x) / h + (1 - τ) * a_x by dsimp only [uε, a_x]; ring]
              linarith [(abs_le.mp hduε).1]
            have hmono := sub_le_sub_left
              ((strictMono_fractionalGraphSlope (s := s)).monotone hp_ge) (improperSlopeConst s)
            have hnn_tau : 0 ≤ (1 - τ) * a_x := mul_nonneg (by linarith [hτ.2]) hax.le
            have htail := tail_slopeKernel_le_rpow hs0 hL_nn (by linarith : -L ≤ (1 - τ) * a_x - L)
            rw [show (1 - τ) * a_x - L + L + 1 = (1 - τ) * a_x + 1 by ring] at htail
            rw [fractionalGraphSlope_neg, sub_neg_eq_add] at hmono
            exact hmono.trans htail
          have hpw_gF : ∀ τ ∈ Ioo (0 : ℝ) 1,
              ψ x * gF x (u x + τ * ε * ψ x) h ≤
                (ψ x * h ^ (-(1 + s)) * (2 * tailSlopeBoundConst s L)) *
                  ((1 - τ) * a_x + 1) ^ (-(1 + s)) := by
            intro τ hτ
            have ht := add_le_add (hterm_le (x + h) hdu_p hdψ_p τ hτ)
              (hterm_le (x - h) hdu_m' hdψ_m τ hτ)
            dsimp only [gF]
            exact (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hh0.le _)) hψx.le).trans_eq (by ring)
          have hrpow_int : IntegrableOn
              (fun τ : ℝ ↦ ((1 - τ) * a_x + 1) ^ (-(1 + s))) (Ioo (0 : ℝ) 1) := by
            refine ((((continuous_const.sub continuous_id).mul continuous_const).add
              continuous_const).continuousOn.rpow_const fun τ hτ ↦
              Or.inl (by nlinarith [hτ.1, hτ.2, hax] :
                (0 : ℝ) < (1 - τ) * a_x + 1).ne').integrableOn_Icc.mono_set Ioo_subset_Icc_self
          have hint_mono := setIntegral_mono_on hτ_int
            (hrpow_int.const_mul (ψ x * h ^ (-(1 + s)) * (2 * tailSlopeBoundConst s L)))
            measurableSet_Ioo hpw_gF
          conv at hint_mono => rhs; rw [integral_const_mul]
          have hKpos := tailSlopeBoundConst_pos hs0 L
          calc
            (∫ τ in Ioo (0 : ℝ) 1, ψ x * gF x (u x + τ * ε * ψ x) h)
                ≤ (ψ x * h ^ (-(1 + s)) * (2 * tailSlopeBoundConst s L)) * (1 / (s * a_x)) :=
              hint_mono.trans (mul_le_mul_of_nonneg_left
                (integral_Ioo_one_sub_mul_rpow_le hs0 hax) (by positivity))
            _ = C_F1 * (h ^ (-(1 + s)) * h) := by
              dsimp only [C_F1, a_x]
              have := hψx.ne'; have := hh0.ne'; have := hs0.ne'; have := hε0.ne'
              field_simp
            _ = C_F1 * h ^ (1 - 1 - s) := by
              rw [← Real.rpow_add_one hh0.ne']; congr 2; ring
        · have hpw_far : ∀ τ ∈ Ioo (0 : ℝ) 1,
              ψ x * gF x (u x + τ * ε * ψ x) h ≤ C_F2 * h ^ (-(1 + s)) := fun τ _ ↦
            (mul_le_mul hψ1 (hgF_ub x _ h hh) (hgF_nn _ _ h hh) zero_le_one).trans_eq (by ring)
          exact (setIntegral_mono_on hτ_int
            (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo hpw_far).trans_eq
            (by simp)
      have hdom_F_lint_fin : (∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal (dom_F h)) < ⊤ := by
        have heq_enorm : (∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal (dom_F h)) =
            ∫⁻ h in Ioi (0 : ℝ), ‖dom_F h‖ₑ :=
          setLIntegral_congr_fun measurableSet_Ioi fun h hh ↦ by
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hdom_F_nn h hh)]
        rw [heq_enorm]; exact hdom_F_int.2
      refine (setLIntegral_mono' measurableSet_Ioo fun x hx ↦
        setLIntegral_mono' measurableSet_Ioi fun h hh ↦ hτ_le x hx h hh).trans_lt ?_
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top hdom_F_lint_fin measure_Ioo_lt_top
    have hlint_finE :
        (∫⁻ x in I_x, ∫⁻ h in Ioi (0 : ℝ), ∫⁻ τ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (ψ x * gE x (u x + τ * ε * ψ x) h)) < ⊤ :=
      hlint_le.trans_lt hlint_finF
    let IE : ℝ × ℝ → ℝ := fun p ↦
      ∫ τ in Ioo (0 : ℝ) 1, ψ p.1 * gE p.1 (u p.1 + τ * ε * ψ p.1) p.2
    let IF : ℝ × ℝ → ℝ := fun p ↦
      ∫ τ in Ioo (0 : ℝ) 1, ψ p.1 * gF p.1 (u p.1 + τ * ε * ψ p.1) p.2
    let Q : Set (ℝ × ℝ) := I_x ×ˢ Ioi (0 : ℝ)
    have hQm : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_Ioi
    have hprod_Q (Φ : ℝ × ℝ → ℝ) (hΦm : Measurable Φ) :
        (∫⁻ p in Q, ENNReal.ofReal (Φ p)) =
          ∫⁻ x in I_x, ∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal (Φ (x, h)) := by
      have hΦ_of : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (Φ p) :=
        ENNReal.measurable_ofReal.comp hΦm
      rw [← lintegral_indicator hQm, Measure.volume_eq_prod,
        lintegral_prod _ (hΦ_of.indicator hQm).aemeasurable,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ I_x
      · rw [indicator_of_mem hx, ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun h ↦ ?_
        by_cases hh : h ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem hh, indicator_of_mem (show (x, h) ∈ Q from ⟨hx, hh⟩)]
        · rw [indicator_of_notMem hh, indicator_of_notMem (fun hm : (x, h) ∈ Q ↦ hh hm.2)]
      · rw [indicator_of_notMem hx]
        have h0 : ∀ h : ℝ, Q.indicator (fun p ↦ ENNReal.ofReal (Φ p)) (x, h) = 0 :=
          fun h ↦ indicator_of_notMem (fun hm : (x, h) ∈ Q ↦ hx hm.1) _
        simp [h0]
    have hI_props (G : ℝ → ℝ → ℝ → ℝ)
        (hG_meas : Measurable fun z : (ℝ × ℝ) × ℝ ↦ G z.1.1 z.1.2 z.2)
        (hG_nn : ∀ x y : ℝ, ∀ h ∈ Ioi (0 : ℝ), 0 ≤ G x y h)
        (hG_ub : ∀ x y : ℝ, ∀ h ∈ Ioi (0 : ℝ), G x y h ≤ h ^ (-(1 + s)) * C_F2)
        (hG_fin : (∫⁻ x in I_x, ∫⁻ h in Ioi (0 : ℝ), ∫⁻ τ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (ψ x * G x (u x + τ * ε * ψ x) h)) < ⊤) :
        let IG : ℝ × ℝ → ℝ := fun p ↦
          ∫ τ in Ioo (0 : ℝ) 1, ψ p.1 * G p.1 (u p.1 + τ * ε * ψ p.1) p.2
        (∀ x h : ℝ, h ∈ Ioi (0 : ℝ) →
          IntegrableOn (fun τ : ℝ ↦ ψ x * G x (u x + τ * ε * ψ x) h) (Ioo (0 : ℝ) 1)) ∧
        IntegrableOn IG Q ∧
        (∫ p in Q, IG p) = (∫⁻ x in I_x, ∫⁻ h in Ioi (0 : ℝ), ∫⁻ τ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (ψ x * G x (u x + τ * ε * ψ x) h)).toReal := by
      intro IG
      have hIG_meas : Measurable IG := by
        have hG1 : Measurable fun q : (ℝ × ℝ) × ℝ ↦
            G q.1.1 (u q.1.1 + q.2 * ε * ψ q.1.1) q.1.2 :=
          hG_meas.comp (((measurable_fst.fst.prodMk
            ((hu_meas.comp measurable_fst.fst).add
              ((measurable_snd.mul measurable_const).mul
                (hψ_meas.comp measurable_fst.fst)))).prodMk measurable_fst.snd))
        have hψ1_m : Measurable fun q : (ℝ × ℝ) × ℝ ↦ ψ q.1.1 := hψ_meas.comp measurable_fst.fst
        exact (hψ1_m.mul hG1).stronglyMeasurable.integral_prod_right'.measurable
      have hlint : (∫⁻ x in I_x, ∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal (IG (x, h))) =
          ∫⁻ x in I_x, ∫⁻ h in Ioi (0 : ℝ), ∫⁻ τ in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (ψ x * G x (u x + τ * ε * ψ x) h) :=
        setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦
          setLIntegral_congr_fun measurableSet_Ioi fun h hh ↦
            ofReal_integral_eq_lintegral_ofReal (hslice_int G hG_meas hG_nn hG_ub x h hh)
              (ae_of_all _ fun τ ↦ mul_nonneg (smoothBumpFn_nonneg x₀ δ₀ x) (hG_nn _ _ h hh))
      have hIG_nn : ∀ p ∈ Q, 0 ≤ IG p := fun p hp ↦
        setIntegral_nonneg measurableSet_Ioo fun τ _ ↦
          mul_nonneg (smoothBumpFn_nonneg x₀ δ₀ p.1) (hG_nn _ _ p.2 hp.2)
      have hIG_intQ : IntegrableOn IG Q := by
        refine ⟨hIG_meas.aestronglyMeasurable, ?_⟩
        have heq : (∫⁻ p in Q, ‖IG p‖ₑ) = ∫⁻ p in Q, ENNReal.ofReal (IG p) :=
          setLIntegral_congr_fun hQm fun p hp ↦ by
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hIG_nn p hp)]
        change (∫⁻ p in Q, ‖IG p‖ₑ) < ⊤
        rwa [heq, hprod_Q IG hIG_meas, hlint]
      have hIG_eq : (∫ p in Q, IG p) = (∫⁻ x in I_x, ∫⁻ h in Ioi (0 : ℝ), ∫⁻ τ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (ψ x * G x (u x + τ * ε * ψ x) h)).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem hQm hIG_nn)
          hIG_meas.aestronglyMeasurable, hprod_Q IG hIG_meas, hlint]
      exact ⟨hslice_int G hG_meas hG_nn hG_ub, hIG_intQ, hIG_eq⟩
    obtain ⟨hIE_slice_int, hIE_intQ, hIE_eq⟩ := hI_props gE hgE_meas hgE_nn hgE_ub hlint_finE
    obtain ⟨hIF_slice_int, hIF_intQ, hIF_eq⟩ := hI_props gF hgF_meas hgF_nn hgF_ub hlint_finF
    have hQ_le : (∫ p in Q, IE p) ≤ ∫ p in Q, IF p := by
      rw [hIE_eq, hIF_eq, ENNReal.toReal_le_toReal hlint_finE.ne hlint_finF.ne]
      exact hlint_le
    have hQ_sub : 0 ≤ ∫ p in Q, (IF p - IE p) := by
      rw [integral_sub hIF_intQ hIE_intQ]; linarith
    have hrest_Q :
        volume.restrict Q = (volume.restrict I_x).prod (volume.restrict (Ioi (0 : ℝ))) := by
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ,
        Measure.prod_restrict]
    have hiterQ :
        (∫ p in Q, (IF p - IE p)) = ∫ x in I_x, ∫ h in Ioi (0 : ℝ), (IF (x, h) - IE (x, h)) := by
      have hint1 : Integrable (fun p ↦ IF p - IE p)
          ((volume.restrict I_x).prod (volume.restrict (Ioi (0 : ℝ)))) := by
        have hsubQ := hIF_intQ.sub hIE_intQ
        rw [IntegrableOn] at hsubQ
        rwa [← hrest_Q]
      rw [hrest_Q, integral_prod _ hint1]
    rw [hiterQ] at hQ_sub
    refine hQ_sub.trans_eq (setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_)
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun h hh ↦ ?_
    dsimp only [IF, IE, J]
    rw [← integral_sub (hIF_slice_int x h hh) (hIE_slice_int x h hh),
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    dsimp only [gF, gE, uε]; ring
  let J₀ : ℝ → ℝ → ℝ := fun x h ↦
    2 * (h ^ (-(1 + s)) *
      (fractionalGraphSlope s ((u x - u (x + h)) / h) +
       fractionalGraphSlope s ((u x - u (x - h)) / h)))
  have hJ_meas2 (ε : ℝ) : Measurable fun p : ℝ × ℝ ↦ J ε p.1 p.2 := by
    have hm_four := measurable_slopeBumpFourSum (s := s) (ε := ε) hu_meas hψ_meas
    have hint_m : Measurable fun p : ℝ × ℝ ↦ ∫ τ in Ioc (0 : ℝ) 1,
        (fractionalGraphSlope s ((u p.1 + τ * ε * ψ p.1 - u (p.1 + p.2)) / p.2) +
         fractionalGraphSlope s ((u p.1 + τ * ε * ψ p.1 -
           (u (p.1 + p.2) + ε * ψ (p.1 + p.2))) / p.2) +
         fractionalGraphSlope s ((u p.1 + τ * ε * ψ p.1 - u (p.1 - p.2)) / p.2) +
         fractionalGraphSlope s ((u p.1 + τ * ε * ψ p.1 -
           (u (p.1 - p.2) + ε * ψ (p.1 - p.2))) / p.2)) :=
      hm_four.stronglyMeasurable.integral_prod_right'.measurable
    have heq : (fun p : ℝ × ℝ ↦ J ε p.1 p.2) = fun p : ℝ × ℝ ↦
        p.2 ^ (-(1 + s)) * ∫ τ in Ioc (0 : ℝ) 1,
          (fractionalGraphSlope s ((u p.1 + τ * ε * ψ p.1 - u (p.1 + p.2)) / p.2) +
           fractionalGraphSlope s ((u p.1 + τ * ε * ψ p.1 -
             (u (p.1 + p.2) + ε * ψ (p.1 + p.2))) / p.2) +
           fractionalGraphSlope s ((u p.1 + τ * ε * ψ p.1 - u (p.1 - p.2)) / p.2) +
           fractionalGraphSlope s ((u p.1 + τ * ε * ψ p.1 -
             (u (p.1 - p.2) + ε * ψ (p.1 - p.2))) / p.2)) := by
      ext p; dsimp only [J]; rw [intervalIntegral.integral_of_le zero_le_one]
    rw [heq]
    exact (measurable_snd.pow_const _).mul hint_m
  have hJ_meas (ε x : ℝ) : Measurable (J ε x) :=
    (hJ_meas2 ε).comp (measurable_const.prodMk measurable_id)
  have hJ_tendsto : ∀ x ∈ I_x, ∀ h ∈ Ioi (0 : ℝ),
      Tendsto (fun ε ↦ J ε x h) (𝓝[Ioc (0 : ℝ) 1] 0) (𝓝 (J₀ x h)) := by
    intro x _ h _
    have hs := continuous_fractionalGraphSlope s
    have hinner_tendsto : Tendsto (fun ε : ℝ ↦ ∫ τ in (0 : ℝ)..1,
        (fractionalGraphSlope s ((u x + τ * ε * ψ x - u (x + h)) / h) +
         fractionalGraphSlope s ((u x + τ * ε * ψ x - (u (x + h) + ε * ψ (x + h))) / h) +
         fractionalGraphSlope s ((u x + τ * ε * ψ x - u (x - h)) / h) +
         fractionalGraphSlope s ((u x + τ * ε * ψ x - (u (x - h) + ε * ψ (x - h))) / h)))
        (𝓝[Ioc (0 : ℝ) 1] 0)
        (𝓝 (∫ _ in (0 : ℝ)..1,
          (2 * fractionalGraphSlope s ((u x - u (x + h)) / h) +
           2 * fractionalGraphSlope s ((u x - u (x - h)) / h)))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ : ℝ ↦ C_dom2) ?_ ?_ intervalIntegrable_const ?_
      · refine Eventually.of_forall fun ε ↦ ?_
        have hc : Continuous fun τ : ℝ ↦
            fractionalGraphSlope s ((u x + τ * ε * ψ x - u (x + h)) / h) +
            fractionalGraphSlope s ((u x + τ * ε * ψ x - (u (x + h) + ε * ψ (x + h))) / h) +
            fractionalGraphSlope s ((u x + τ * ε * ψ x - u (x - h)) / h) +
            fractionalGraphSlope s ((u x + τ * ε * ψ x - (u (x - h) + ε * ψ (x - h))) / h) := by
          fun_prop
        exact hc.aestronglyMeasurable
      · refine Eventually.of_forall fun ε ↦ Eventually.of_forall fun τ _ ↦ ?_
        rw [Real.norm_eq_abs]; exact abs_slopeBumpFourSum_le hs0 u ψ x τ h
      · refine Eventually.of_forall fun τ _ ↦ ?_
        have hc_eps : Continuous fun ε : ℝ ↦
            fractionalGraphSlope s ((u x + τ * ε * ψ x - u (x + h)) / h) +
            fractionalGraphSlope s ((u x + τ * ε * ψ x - (u (x + h) + ε * ψ (x + h))) / h) +
            fractionalGraphSlope s ((u x + τ * ε * ψ x - u (x - h)) / h) +
            fractionalGraphSlope s ((u x + τ * ε * ψ x - (u (x - h) + ε * ψ (x - h))) / h) := by
          fun_prop
        have hval0 :
            fractionalGraphSlope s ((u x + τ * 0 * ψ x - u (x + h)) / h) +
            fractionalGraphSlope s ((u x + τ * 0 * ψ x - (u (x + h) + 0 * ψ (x + h))) / h) +
            fractionalGraphSlope s ((u x + τ * 0 * ψ x - u (x - h)) / h) +
            fractionalGraphSlope s ((u x + τ * 0 * ψ x - (u (x - h) + 0 * ψ (x - h))) / h) =
            2 * fractionalGraphSlope s ((u x - u (x + h)) / h) +
            2 * fractionalGraphSlope s ((u x - u (x - h)) / h) := by
          simp; ring
        rw [← hval0]
        exact (hc_eps.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hconst_int : (∫ _ in (0 : ℝ)..1,
        (2 * fractionalGraphSlope s ((u x - u (x + h)) / h) +
         2 * fractionalGraphSlope s ((u x - u (x - h)) / h))) =
        2 * (fractionalGraphSlope s ((u x - u (x + h)) / h) +
         fractionalGraphSlope s ((u x - u (x - h)) / h)) := by
      simp [two_mul, add_assoc, add_left_comm]
    rw [hconst_int] at hinner_tendsto
    have hmul := tendsto_const_nhds (x := h ^ (-(1 + s))).mul hinner_tendsto
    simpa [J, J₀, mul_left_comm, mul_assoc] using hmul
  have hInner_tendsto : ∀ x ∈ I_x,
      Tendsto (fun ε ↦ ∫ h in Ioi (0 : ℝ), J ε x h) (𝓝[Ioc (0 : ℝ) 1] 0)
        (𝓝 (2 * fractionalGraphMeanCurvature s u x)) := by
    intro x hx
    have hψ_pos : 0 < ψ x := smoothBumpFn_pos_of_mem_Ioo hx
    have heq_J₀ : (∫ h in Ioi (0 : ℝ), J₀ x h) = 2 * fractionalGraphMeanCurvature s u x := by
      rw [fractionalGraphMeanCurvature_def]
      dsimp only [J₀]
      exact integral_const_mul 2 _
    rw [← heq_J₀]
    refine tendsto_integral_filter_of_dominated_convergence (fun h ↦ (ψ x)⁻¹ * dom_h h)
      (Eventually.of_forall fun ε ↦ (hJ_meas ε x).aestronglyMeasurable) ?_
      (hdom_h_int.const_mul (ψ x)⁻¹) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
      rw [Real.norm_eq_abs, le_inv_mul_iff₀ hψ_pos]
      exact hJ_bound ε hε x hx h hh
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
      exact hJ_tendsto x hx h hh
  have hOuter_tendsto :
      Tendsto (fun ε ↦ ∫ x in I_x, ψ x * ∫ h in Ioi (0 : ℝ), J ε x h)
        (𝓝[Ioc (0 : ℝ) 1] 0)
        (𝓝 (∫ x in I_x, ψ x * (2 * fractionalGraphMeanCurvature s u x))) := by
    let C_outer : ℝ := ∫ h in Ioi (0 : ℝ), dom_h h
    have hIx_fin : volume I_x < ⊤ := measure_Ioo_lt_top
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ C_outer) ?_ ?_
      (integrableOn_const (hs := hIx_fin.ne) (C := C_outer)) ?_
    · refine Eventually.of_forall fun ε ↦ (hψ_meas.mul
        (hJ_meas2 ε).stronglyMeasurable.integral_prod_right'.measurable).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le hdom_h_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (smoothBumpFn_nonneg x₀ δ₀ x)]
      exact hJ_bound ε hε x hx h hh
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact tendsto_const_nhds.mul (hInner_tendsto x hx)
  have : NeBot (𝓝[Ioc (0 : ℝ) 1] 0) := nhdsWithin_neBot.2 fun t ht ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ht
    refine ⟨min (r / 2) 1, hball ?_, lt_min (half_pos hr) zero_lt_one, min_le_right _ _⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (lt_min (half_pos hr) zero_lt_one)]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  have hlim_nn : 0 ≤ ∫ x in I_x, ψ x * (2 * fractionalGraphMeanCurvature s u x) :=
    ge_of_tendsto hOuter_tendsto (eventually_mem_nhdsWithin.mono fun ε hε ↦ hvar ε hε)
  have hmul2 : (∫ x in I_x, ψ x * (2 * fractionalGraphMeanCurvature s u x)) =
      2 * ∫ x in I_x, ψ x * fractionalGraphMeanCurvature s u x := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by ring
  rw [hmul2] at hlim_nn
  linarith

/-- **Nonlocal Euler--Lagrange equation for locally `s`-minimal graphs**: if `u` is continuous on
`(a, b')`, agrees with a continuous exterior datum `w` outside `(a, b')`, is `C^{1,η}` on
`[c₁, c₂] ⊆ (a, b')` with `s < η ≤ 1`, and has subgraph locally `0`-almost minimal on
`(a, b') × ℝ`, then `fractionalGraphMeanCurvature s u x = 0` for all `x ∈ (c₁, c₂)`. -/
theorem fractionalGraphMeanCurvature_eq_zero_of_isFractionalLocallyAlmostMinimal
    {s η a b' c₁ c₂ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hsη : s < η) (hη1 : η ≤ 1)
    (hc1 : a < c₁) (hc2 : c₂ < b')
    {u w : ℝ → ℝ} (hu_cont : ContinuousOn u (Ioo a b')) (hw_cont : Continuous w)
    (hagree : ∀ x ∉ Ioo a b', u x = w x)
    (hu_cd : ContDiffOn ℝ 1 u (Icc c₁ c₂))
    (hu_hold : ∃ C : ℝ≥0, HolderOnWith C η.toNNReal (derivWithin u (Icc c₁ c₂)) (Icc c₁ c₂))
    (hmin : IsFractionalLocallyAlmostMinimal s 0 (WithLp.ofLp ⁻¹' (Ioo a b' ×ˢ univ))
      {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}) :
    ∀ x ∈ Ioo c₁ c₂, fractionalGraphMeanCurvature s u x = 0 := by
  rcases hu_hold with ⟨C, hC⟩
  have hu_meas : Measurable u := by
    have heq : u = (Ioo a b').piecewise u w := by
      ext x; by_cases hx : x ∈ Ioo a b' <;> simp [Set.piecewise, hx, hagree]
    rw [heq]
    exact hu_cont.measurable_piecewise hw_cont.continuousOn measurableSet_Ioo
  have hH_cont : ContinuousOn (fractionalGraphMeanCurvature s u) (Ioo c₁ c₂) := by
    intro x hx
    let r : ℝ := min (x - c₁) (c₂ - x) / 2
    have hr : 0 < r := half_pos (lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2))
    have hr_le1 : r ≤ (x - c₁) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have hr_le2 : r ≤ (c₂ - x) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    have hsub : Icc (x - r - r) (x + r + r) ⊆ Icc c₁ c₂ := fun y hy ↦
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hsub_nhds : Icc (x - r) (x + r) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
    have hC_sub := holderOnWith_derivWithin_mono (by linarith : x - r - r < x + r + r)
      hsub hu_cd hC
    have hc_on := fractionalGraphMeanCurvature_continuousOn hs0 hsη hr hu_meas
      (hu_cd.mono hsub) ⟨C, hC_sub⟩
    exact ((hc_on.continuousWithinAt ⟨by linarith, by linarith⟩).continuousAt
      hsub_nhds).continuousWithinAt
  have hH_neg (x : ℝ) :
      fractionalGraphMeanCurvature s (-u) x = -fractionalGraphMeanCurvature s u x := by
    rw [fractionalGraphMeanCurvature_def, fractionalGraphMeanCurvature_def, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun h _ ↦ ?_
    have h1 : (-u x - -u (x + h)) / h = -((u x - u (x + h)) / h) := by ring
    have h2 : (-u x - -u (x - h)) / h = -((u x - u (x - h)) / h) := by ring
    change h ^ (-(1 + s)) *
        (fractionalGraphSlope s ((-u x - -u (x + h)) / h) +
         fractionalGraphSlope s ((-u x - -u (x - h)) / h)) = _
    rw [h1, h2, fractionalGraphSlope_neg, fractionalGraphSlope_neg]
    ring
  have hboth_nn : ∀ (d₁ d₂ x₀ : ℝ), a < d₁ → d₂ < b' → x₀ ∈ Ioo d₁ d₂ →
      Icc d₁ d₂ ⊆ Icc c₁ c₂ →
      let δ₀ : ℝ := min (x₀ - d₁) (d₂ - x₀) / 2
      (0 ≤ ∫ x in Ioo (x₀ - δ₀) (x₀ + δ₀),
        smoothBumpFn x₀ δ₀ x * fractionalGraphMeanCurvature s u x) ∧
      (0 ≤ ∫ x in Ioo (x₀ - δ₀) (x₀ + δ₀),
        smoothBumpFn x₀ δ₀ x * (-fractionalGraphMeanCurvature s u x)) := by
    intro d₁ d₂ x₀ hd₁ hd₂ hx₀ hsub'
    dsimp only
    have hd12 : d₁ < d₂ := hx₀.1.trans hx₀.2
    have hC_sub' := holderOnWith_derivWithin_mono hd12 hsub' hu_cd hC
    have h1 := zero_le_integral_bump_mul_meanCurvature hs0 hs1 hsη hη1 hd₁ hd₂ hx₀
      hu_cont hw_cont hagree (hu_cd.mono hsub') ⟨C, hC_sub'⟩ hmin
    have hderiv_neg : ∀ y ∈ Icc d₁ d₂,
        derivWithin (-u) (Icc d₁ d₂) y = -derivWithin u (Icc d₁ d₂) y := by
      intro y hy
      have hd : HasDerivWithinAt u (derivWithin u (Icc d₁ d₂) y) (Icc d₁ d₂) y :=
        ((hu_cd.mono hsub').differentiableOn one_ne_zero y hy).hasDerivWithinAt
      exact hd.neg.derivWithin (uniqueDiffOn_Icc hd12 y hy)
    have hC_neg : HolderOnWith C η.toNNReal (derivWithin (-u) (Icc d₁ d₂)) (Icc d₁ d₂) := by
      intro y hy z hz
      rw [hderiv_neg y hy, hderiv_neg z hz, edist_neg_neg]
      exact hC_sub' y hy z hz
    have h2 := zero_le_integral_bump_mul_meanCurvature hs0 hs1 hsη hη1 hd₁ hd₂ hx₀
      hu_cont.neg hw_cont.neg (fun x hx ↦ by simp [hagree x hx])
      (hu_cd.mono hsub').neg ⟨C, hC_neg⟩
      (isFractionalLocallyAlmostMinimal_subgraph_neg hu_meas hmin)
    simp_rw [hH_neg] at h2
    exact ⟨h1, h2⟩
  intro x₀ hx₀
  have hH_at : ContinuousAt (fractionalGraphMeanCurvature s u) x₀ :=
    (hH_cont.continuousWithinAt hx₀).continuousAt (Ioo_mem_nhds hx₀.1 hx₀.2)
  have hno_pos_sign : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ¬ (0 < σ * fractionalGraphMeanCurvature s u x₀) := by
    intro σ hσ hpos
    have hcont_σ : ContinuousAt (fun x ↦ σ * fractionalGraphMeanCurvature s u x) x₀ :=
      continuousAt_const.mul hH_at
    obtain ⟨r₀, hr₀, hpos_ball⟩ := Metric.continuousAt_iff.1 hcont_σ
      (σ * fractionalGraphMeanCurvature s u x₀ / 2) (half_pos hpos)
    let r : ℝ := min (min (x₀ - c₁) (c₂ - x₀)) r₀ / 2
    have hr : 0 < r := half_pos (lt_min (lt_min (sub_pos.2 hx₀.1) (sub_pos.2 hx₀.2)) hr₀)
    have hr1 : r ≤ (x₀ - c₁) / 2 :=
      div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) zero_le_two
    have hr2 : r ≤ (c₂ - x₀) / 2 :=
      div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) zero_le_two
    have hr3 : r ≤ r₀ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    have hsub' : Icc (x₀ - r) (x₀ + r) ⊆ Icc c₁ c₂ := fun y hy ↦
      ⟨by linarith [hy.1, hx₀.1], by linarith [hy.2, hx₀.2]⟩
    have hδ_eq : min (x₀ - (x₀ - r)) ((x₀ + r) - x₀) / 2 = r / 2 := by
      have h1 : x₀ - (x₀ - r) = r := by ring
      have h2 : (x₀ + r) - x₀ = r := by ring
      rw [h1, h2, min_self]
    have hpair := hboth_nn (x₀ - r) (x₀ + r) x₀ (by linarith [hx₀.1]) (by linarith [hx₀.2])
      ⟨by linarith, by linarith⟩ hsub'
    dsimp only at hpair
    rw [hδ_eq] at hpair
    let I_r : Set ℝ := Ioo (x₀ - r / 2) (x₀ + r / 2)
    have hpos_on : ∀ x ∈ I_r,
        0 < smoothBumpFn x₀ (r / 2) x * (σ * fractionalGraphMeanCurvature s u x) := by
      intro x hx
      have hdist : dist x x₀ < r₀ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hd_val := hpos_ball hdist
      rw [Real.dist_eq] at hd_val
      have hgt : 0 < σ * fractionalGraphMeanCurvature s u x := by
        linarith [(abs_lt.mp hd_val).1]
      exact mul_pos (smoothBumpFn_pos_of_mem_Ioo hx) hgt
    have hint_pos : IntegrableOn
        (fun x ↦ smoothBumpFn x₀ (r / 2) x * (σ * fractionalGraphMeanCurvature s u x)) I_r := by
      have hc_bump : Continuous (smoothBumpFn x₀ (r / 2)) :=
        (lipschitzWith_smoothBumpFn x₀ (half_pos hr)).continuous
      have hc_on : ContinuousOn
          (fun x ↦ smoothBumpFn x₀ (r / 2) x * (σ * fractionalGraphMeanCurvature s u x))
          (Icc (x₀ - r / 2) (x₀ + r / 2)) :=
        hc_bump.continuousOn.mul (continuousOn_const.mul (hH_cont.mono (fun y hy ↦
          ⟨by linarith [hy.1, hx₀.1], by linarith [hy.2, hx₀.2]⟩)))
      exact hc_on.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hpos_int :
        0 < ∫ x in I_r, smoothBumpFn x₀ (r / 2) x * (σ * fractionalGraphMeanCurvature s u x) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ (hpos_on x hx).le) hint_pos]
      have hsub_supp : I_r ⊆ Function.support
          (fun x ↦ smoothBumpFn x₀ (r / 2) x * (σ * fractionalGraphMeanCurvature s u x)) ∩ I_r :=
        fun x hx ↦ ⟨Function.mem_support.2 (hpos_on x hx).ne', hx⟩
      refine lt_of_lt_of_le ?_ (measure_mono hsub_supp)
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.2 (by linarith)
    rcases hσ with rfl | rfl
    · have heq1 :
          (∫ x in I_r, smoothBumpFn x₀ (r / 2) x * (1 * fractionalGraphMeanCurvature s u x)) =
          ∫ x in I_r, smoothBumpFn x₀ (r / 2) x * fractionalGraphMeanCurvature s u x :=
        setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by ring
      linarith [hpair.2,
        show (∫ x in I_r, smoothBumpFn x₀ (r / 2) x * (-fractionalGraphMeanCurvature s u x)) =
          -(∫ x in I_r, smoothBumpFn x₀ (r / 2) x * fractionalGraphMeanCurvature s u x) by
          rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by ring]
    · have heq2 :
          (∫ x in I_r, smoothBumpFn x₀ (r / 2) x * (-1 * fractionalGraphMeanCurvature s u x)) =
          ∫ x in I_r, smoothBumpFn x₀ (r / 2) x * (-fractionalGraphMeanCurvature s u x) :=
        setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by ring
      linarith [hpair.1,
        show (∫ x in I_r, smoothBumpFn x₀ (r / 2) x * (-fractionalGraphMeanCurvature s u x)) =
          -(∫ x in I_r, smoothBumpFn x₀ (r / 2) x * fractionalGraphMeanCurvature s u x) by
          rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by ring]
  rcases lt_trichotomy (fractionalGraphMeanCurvature s u x₀) 0 with hlt | heq | hgt
  · exact absurd (by linarith : 0 < (-1 : ℝ) * fractionalGraphMeanCurvature s u x₀)
      (hno_pos_sign (-1) (Or.inr rfl))
  · exact heq
  · exact absurd (by linarith : 0 < (1 : ℝ) * fractionalGraphMeanCurvature s u x₀)
      (hno_pos_sign 1 (Or.inl rfl))

end EulerLagrangeEquation

end MeasureTheory

end
