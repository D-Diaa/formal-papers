/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ParabolicCauchyRegularity.DivergenceSystem
public import PaperLib.Analysis.ParabolicCauchyRegularity.ParabolicCalculus
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Mollification
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Integral conversions and smooth nonnegative density in `X_d`

This module provides integral formulas and seminorm inequalities for `weightedSpaceLNorm 1` and
`parabolicInitialSpaceNorm`, together with smooth, compactly supported, pointwise nonnegative
approximation in the positive cone of $X_d = L^1_1(\mathbb{R}^d) \cap H^1(\mathbb{R}^d)$.

## Main declarations

- `TauCeti.PDE.gradient_inner_eq_fderiv`: identifies `inner ℝ (gradient f x) w` with
  `fderiv ℝ f x w` for differentiable `f`.
- `TauCeti.PDE.lpNorm_one_eq_integral_abs`, `TauCeti.PDE.lpNorm_weighted_one_eq_integral`,
  `TauCeti.PDE.lpNorm_two_sq_eq_integral_norm_sq`, `TauCeti.PDE.lpNorm_two_sq_eq_integral_sq`,
  `TauCeti.PDE.lpNorm_gradient_sq_eq_integral_sum_partialDeriv_sq`,
  `TauCeti.PDE.weightedSpaceLNorm_one_eq_integrals`,
  `TauCeti.PDE.parabolicInitialSpaceNorm_sub_eq_integrals`: integral representations of $L^1$,
  weighted $L^1_1$, $L^2$, weak-gradient, and $X_d$ norms.
- `TauCeti.PDE.weightedSpaceLNorm_one_add_le`, `TauCeti.PDE.weightedSpaceLNorm_one_neg`,
  `TauCeti.PDE.weightedSpaceLNorm_one_sub_le`, `TauCeti.PDE.parabolicInitialSpaceNorm_neg`,
  `TauCeti.PDE.parabolicInitialSpaceNorm_sub_le`,
  `TauCeti.PDE.weightedSpaceLNorm_one_le_parabolicInitialSpaceNorm`: triangle, negation, and
  monotonicity inequalities for `weightedSpaceLNorm 1` and `parabolicInitialSpaceNorm`.
- `TauCeti.PDE.exists_smooth_nonneg_approx_parabolicInitialSpace`: density of smooth, compactly
  supported, pointwise nonnegative functions in the nonnegative cone of $X_d$.
-/

public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology Convolution InnerProductSpace

/-! ### 1. Integral conversions and seminorm inequalities on `X_d` -/

/-- For a function `f : EuclideanSpace ℝ (Fin d) → ℝ` differentiable at `x`, the inner product of
`gradient f x` with any vector `w` equals the Fréchet derivative `fderiv ℝ f x w`. -/
theorem gradient_inner_eq_fderiv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (gradient f x) w = fderiv ℝ f x w :=
  (DFunLike.congr_fun (HasFDerivAt.fderiv hf.hasGradientAt) w).symm

private lemma ae_restrict_top_of_ae' {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ : Measure α} {p : α → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂(μ.restrict ((⊤ : Opens α) : Set α)), p x := by
  rwa [Opens.coe_top, Measure.restrict_univ]

private lemma ae_of_ae_restrict_top' {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ : Measure α} {p : α → Prop} (h : ∀ᵐ x ∂(μ.restrict ((⊤ : Opens α) : Set α)), p x) :
    ∀ᵐ x ∂μ, p x := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

/-- For an integrable real-valued function on `ℝ^d`, its `L¹` norm `lpNorm f 1 volume` equals the
integral of `|f|`. -/
theorem lpNorm_one_eq_integral_abs {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f volume) :
    lpNorm f 1 volume = ∫ v, |f v| := by
  rw [lpNorm, eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable]
  simp only [Real.norm_eq_abs]

/-- For `f` in the first-order weighted `L¹` space `MemWeightedL1 1`, the weighted `L¹` norm
equals `∫ v, japaneseBracket v * |f v|`. -/
theorem lpNorm_weighted_one_eq_integral {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemWeightedL1 1 f) :
    lpNorm (fun v ↦ japaneseBracket v ^ (1 : ℝ) * f v) 1 volume =
      ∫ v, japaneseBracket v * |f v| := by
  rw [lpNorm_one_eq_integral_abs hf]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [Real.rpow_one, abs_mul, abs_of_nonneg (japaneseBracket_nonneg v)]

/-- For an `L²` function `f : EuclideanSpace ℝ (Fin d) → E` valued in a normed additive commutative
group, the squared `L²` norm `lpNorm f 2 volume ^ 2` equals `∫ v, ‖f v‖ ^ 2`. -/
theorem lpNorm_two_sq_eq_integral_norm_sq {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : MemLp f 2 volume) :
    lpNorm f 2 volume ^ 2 = ∫ v, ‖f v‖ ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofNat]
  simp_rw [Real.rpow_two]
  rw [← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- For a real-valued `L²` function on `ℝ^d`, the squared `L²` norm `lpNorm f 2 volume ^ 2`
equals `∫ v, (f v) ^ 2`. -/
theorem lpNorm_two_sq_eq_integral_sq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 volume) :
    lpNorm f 2 volume ^ 2 = ∫ v, (f v) ^ 2 := by
  rw [lpNorm_two_sq_eq_integral_norm_sq hf]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma lpNorm_two_eq_sqrt_integral_sq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 volume) :
    lpNorm f 2 volume = Real.sqrt (∫ v, (f v) ^ 2) := by
  rw [← lpNorm_two_sq_eq_integral_sq hf, Real.sqrt_sq lpNorm_nonneg]

/-- For a `C¹` function in the whole-space Sobolev space `H¹(ℝ^d)`, the squared `L²` norm of its
weak gradient equals the integral of the sum of squared coordinate partial derivatives. -/
theorem lpNorm_gradient_sq_eq_integral_sum_partialDeriv_sq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hf_H1 : MemWholeSpaceSobolevH1 f) :
    lpNorm (wholeSpaceWeakGradient f) 2 volume ^ 2 =
      ∫ v, ∑ k : Fin d, (partialDeriv k f v) ^ 2 := by
  rw [lpNorm_two_sq_eq_integral_norm_sq hf_H1.memLp_wholeSpaceWeakGradient]
  refine integral_congr_ae ((wholeSpaceWeakGradient_of_contDiff_ae hf_cd).mono fun v hv ↦ ?_)
  dsimp only
  rw [hv, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  have hdiff : DifferentiableAt ℝ f v := (hf_cd.differentiable one_ne_zero) v
  have hk : gradient f v k = partialDeriv k f v := by
    rw [partialDeriv_apply, ← gradient_inner_eq_fderiv hdiff,
      EuclideanSpace.inner_single_right]
    simp
  rw [hk]

/-- Expresses the `L¹₁ ∩ L²` norm `weightedSpaceLNorm 1 f` of `f ∈ MemWeightedSpaceL 1` as the
sum of the weighted `L¹` integral and the square root of the `L²` integral. -/
theorem weightedSpaceLNorm_one_eq_integrals {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemWeightedSpaceL 1 f) :
    weightedSpaceLNorm 1 f =
      (∫ v, japaneseBracket v * |f v|) + Real.sqrt (∫ v, (f v) ^ 2) := by
  rw [weightedSpaceLNorm_apply, lpNorm_weighted_one_eq_integral hf.1,
    lpNorm_two_eq_sqrt_integral_sq hf.2]

/-- Triangle inequality for the weighted `L¹₁ ∩ L²` norm `weightedSpaceLNorm 1` on
`MemWeightedSpaceL 1`. -/
theorem weightedSpaceLNorm_one_add_le {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemWeightedSpaceL 1 f) (hg : MemWeightedSpaceL 1 g) :
    weightedSpaceLNorm 1 (f + g) ≤ weightedSpaceLNorm 1 f + weightedSpaceLNorm 1 g := by
  have he : weightedSpaceLENorm 1 (f + g) ≤
      weightedSpaceLENorm 1 f + weightedSpaceLENorm 1 g := by
    rw [weightedSpaceLENorm_apply, weightedSpaceLENorm_apply, weightedSpaceLENorm_apply]
    have hw : (fun v ↦ japaneseBracket v ^ (1 : ℝ) * (f + g) v) =
        (fun v ↦ japaneseBracket v ^ (1 : ℝ) * f v) +
        (fun v ↦ japaneseBracket v ^ (1 : ℝ) * g v) := by
      ext v; simp [mul_add]
    have h1 : eLpNorm (fun v ↦ japaneseBracket v ^ (1 : ℝ) * (f + g) v) 1 volume ≤
        eLpNorm (fun v ↦ japaneseBracket v ^ (1 : ℝ) * f v) 1 volume +
        eLpNorm (fun v ↦ japaneseBracket v ^ (1 : ℝ) * g v) 1 volume := by
      rw [hw]
      exact eLpNorm_add_le le_rfl
    have h2 : eLpNorm (f + g) 2 volume ≤ eLpNorm f 2 volume + eLpNorm g 2 volume :=
      eLpNorm_add_le one_le_two
    calc eLpNorm (fun v ↦ japaneseBracket v ^ (1 : ℝ) * (f + g) v) 1 volume +
          eLpNorm (f + g) 2 volume
        ≤ (eLpNorm (fun v ↦ japaneseBracket v ^ (1 : ℝ) * f v) 1 volume +
            eLpNorm (fun v ↦ japaneseBracket v ^ (1 : ℝ) * g v) 1 volume) +
          (eLpNorm f 2 volume + eLpNorm g 2 volume) := add_le_add h1 h2
      _ = (eLpNorm (fun v ↦ japaneseBracket v ^ (1 : ℝ) * f v) 1 volume + eLpNorm f 2 volume) +
          (eLpNorm (fun v ↦ japaneseBracket v ^ (1 : ℝ) * g v) 1 volume + eLpNorm g 2 volume) := by
            ac_rfl
  rw [(hf.add hg).weightedSpaceLNorm_eq_toReal, hf.weightedSpaceLNorm_eq_toReal,
    hg.weightedSpaceLNorm_eq_toReal,
    ← ENNReal.toReal_add hf.weightedSpaceLENorm_lt_top.ne hg.weightedSpaceLENorm_lt_top.ne]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hf.weightedSpaceLENorm_lt_top.ne, hg.weightedSpaceLENorm_lt_top.ne⟩) he

/-- Negation invariance of `weightedSpaceLNorm 1`. -/
theorem weightedSpaceLNorm_one_neg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    weightedSpaceLNorm 1 (-f) = weightedSpaceLNorm 1 f := by
  have hw : (fun v ↦ japaneseBracket v ^ (1 : ℝ) * (-f) v) =
      -(fun v ↦ japaneseBracket v ^ (1 : ℝ) * f v) := by
    ext v; simp
  rw [weightedSpaceLNorm_apply, weightedSpaceLNorm_apply, lpNorm, lpNorm, lpNorm, lpNorm, hw,
    eLpNorm_neg, eLpNorm_neg]

/-- Subadditivity of `weightedSpaceLNorm 1` for differences of functions in
`MemWeightedSpaceL 1`. -/
theorem weightedSpaceLNorm_one_sub_le {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemWeightedSpaceL 1 f) (hg : MemWeightedSpaceL 1 g) :
    weightedSpaceLNorm 1 (f - g) ≤ weightedSpaceLNorm 1 f + weightedSpaceLNorm 1 g := by
  rw [sub_eq_add_neg]
  exact (weightedSpaceLNorm_one_add_le hf hg.neg).trans_eq (by rw [weightedSpaceLNorm_one_neg])

/-- Negation invariance of the `X_d` norm `parabolicInitialSpaceNorm` for functions in
`MemWholeSpaceSobolevH1`. -/
theorem parabolicInitialSpaceNorm_neg {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemWholeSpaceSobolevH1 f) :
    parabolicInitialSpaceNorm (-f) = parabolicInitialSpaceNorm f := by
  have hg : wholeSpaceWeakGradient (-f) =ᵐ[volume] -wholeSpaceWeakGradient f := by
    have h := wholeSpaceWeakGradient_smul_ae (-1 : ℝ) hf
    simpa [neg_one_smul] using h
  rw [parabolicInitialSpaceNorm_apply, parabolicInitialSpaceNorm_apply,
    weightedSpaceLNorm_one_neg, lpNorm, lpNorm, eLpNorm_congr_ae hg, eLpNorm_neg]

/-- Subadditivity of `parabolicInitialSpaceNorm` for differences of functions in
`MemParabolicInitialSpace`. -/
theorem parabolicInitialSpaceNorm_sub_le {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemParabolicInitialSpace f) (hg : MemParabolicInitialSpace g) :
    parabolicInitialSpaceNorm (f - g) ≤
      parabolicInitialSpaceNorm f + parabolicInitialSpaceNorm g := by
  rw [sub_eq_add_neg]
  exact (parabolicInitialSpaceNorm_add_le hf hg.neg).trans_eq
    (by rw [parabolicInitialSpaceNorm_neg hg.2])

/-- Monotonicity bound `weightedSpaceLNorm 1 f ≤ parabolicInitialSpaceNorm f` dropping the `H¹`
weak-gradient seminorm term. -/
theorem weightedSpaceLNorm_one_le_parabolicInitialSpaceNorm {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    weightedSpaceLNorm 1 f ≤ parabolicInitialSpaceNorm f := by
  rw [parabolicInitialSpaceNorm_apply]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- Expresses the `X_d` distance `parabolicInitialSpaceNorm (f - g)` between two `C¹` functions in
`MemParabolicInitialSpace` via explicit weighted `L¹`, `L²`, and coordinate-derivative integrals. -/
theorem parabolicInitialSpaceNorm_sub_eq_integrals {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hg_cd : ContDiff ℝ 1 g)
    (hf : MemParabolicInitialSpace f) (hg : MemParabolicInitialSpace g) :
    parabolicInitialSpaceNorm (f - g) =
      (∫ v, japaneseBracket v * |f v - g v|) +
      Real.sqrt (∫ v, (f v - g v) ^ 2) +
      Real.sqrt (∫ v, ∑ k : Fin d, (partialDeriv k f v - partialDeriv k g v) ^ 2) := by
  have hsub := hf.sub hg
  rw [parabolicInitialSpaceNorm_apply, weightedSpaceLNorm_one_eq_integrals hsub.1]
  congr 1
  have hsq := lpNorm_gradient_sq_eq_integral_sum_partialDeriv_sq
    (show ContDiff ℝ 1 (f - g) from hf_cd.sub hg_cd) hsub.2
  have hpd : ∀ k v, partialDeriv k (f - g) v = partialDeriv k f v - partialDeriv k g v :=
    fun k v ↦ partialDeriv_sub k ((hf_cd.differentiable one_ne_zero) v)
      ((hg_cd.differentiable one_ne_zero) v)
  simp_rw [hpd] at hsq
  rw [← hsq, Real.sqrt_sq lpNorm_nonneg]

/-! ### 2. Smooth compactly supported nonnegative density in `X_d` -/

private lemma normedBumpL_value_ae_eq_conv {d : ℕ}
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume)
    (huf : (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] f) :
    (W1p.value (W1p.normedBumpL (by norm_num) φ u) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) := by
  have h1 := W1p.value_normedBumpL (mu := volume) (p := 2) (by norm_num) φ u
  have htop : (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hf_res : MemLp f 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) := by
    rwa [htop]
  have heq_lp : W1p.value u = hf_res.toLp f := by
    apply Lp.ext
    filter_upwards [ae_restrict_top_of_ae' huf, hf_res.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
  have hconv := normedBumpLp_ae_eq_convolution (p := 2) (by norm_num) φ hf_res
  rw [← heq_lp, ← h1] at hconv
  have hconv_eq : (φ.normed ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))))
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
        (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))] f) =
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) := by
    rw [htop]
  rw [hconv_eq] at hconv
  exact ae_of_ae_restrict_top' hconv

private lemma exists_compactSupport_nonneg_approx_eps {d : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : MemParabolicInitialSpace u₀) (hnn : ∀ᵐ v ∂volume, 0 ≤ u₀ v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (u_w1p : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2) (R : ℝ),
      0 < R ∧ (∀ x, 2 * R ≤ ‖x‖ → f x = 0) ∧ (∀ x, 0 ≤ f x) ∧
      (W1p.value u_w1p : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] f ∧
      MemParabolicInitialSpace f ∧ parabolicInitialSpaceNorm (f - u₀) < ε := by
  obtain ⟨u_w1p, hu_val, hu_grad⟩ := hu₀.2.exists_w1p
  -- Smooth radial cutoff `χ_n(x) = unitBump ((n + 1)⁻¹ • x)`.
  let unitBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hgrad_unit_cont : Continuous (fun x ↦ ‖gradient (unitBump : _ → ℝ) x‖) :=
    ((unitBump.contDiff (n := (⊤ : ℕ∞))).continuous_gradient (by simp)).norm
  have hgrad_unit_zero : ∀ x, x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2 →
      gradient (unitBump : _ → ℝ) x = 0 := fun x hx ↦ by
    have hnhds : (unitBump : _ → ℝ) =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2)ᶜ :=
        Metric.isClosed_closedBall.isOpen_compl
      filter_upwards [hopen.mem_nhds hx] with y hy
      have hle : (2 : ℝ) ≤ dist y 0 := le_of_not_ge (by simpa [Metric.mem_closedBall] using hy)
      exact unitBump.zero_of_le_dist hle
    have hf0 : fderiv ℝ (unitBump : _ → ℝ) x = 0 := by
      simpa [fderiv_const] using hnhds.fderiv_eq
    rw [gradient, hf0, map_zero]
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 2).exists_bound_of_continuousOn
      hgrad_unit_cont.continuousOn
  set M : ℝ := max 1 (max M₀ 0)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_nn : 0 ≤ M := by positivity
  have hgrad_unit_le : ∀ x, ‖gradient (unitBump : _ → ℝ) x‖ ≤ M := fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2
    · have h1 := hM₀ x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [hgrad_unit_zero x hx, norm_zero]; exact hM_nn
  let χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦
    unitBump (((n : ℝ) + 1)⁻¹ • x)
  have hχ_cd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n) := fun n ↦
    (unitBump.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.const_smul _)
  have hχ_nn : ∀ n x, 0 ≤ χ n x := fun n x ↦ unitBump.nonneg
  have hχ_le1 : ∀ n x, χ n x ≤ 1 := fun n x ↦ unitBump.le_one
  have hχ_abs : ∀ n x, |χ n x| ≤ M := fun n x ↦ by
    rw [abs_of_nonneg (hχ_nn n x)]; exact (hχ_le1 n x).trans hM_ge1
  have hχ_grad_eq : ∀ n x,
      gradient (χ n) x = ((n : ℝ) + 1)⁻¹ • gradient (unitBump : _ → ℝ) (((n : ℝ) + 1)⁻¹ • x) := by
    intro n x
    have hRpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hd1 : HasFDerivAt (unitBump : _ → ℝ) (fderiv ℝ (unitBump : _ → ℝ) (((n : ℝ) + 1)⁻¹ • x))
        (((n : ℝ) + 1)⁻¹ • x) :=
      (((unitBump.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)) _).hasFDerivAt
    have hd2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ((n : ℝ) + 1)⁻¹ • y)
        (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ _) x :=
      (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt
    have hfd : fderiv ℝ (χ n) x =
        (fderiv ℝ (unitBump : _ → ℝ) (((n : ℝ) + 1)⁻¹ • x)).comp
          (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ _) := (hd1.comp x hd2).fderiv
    apply ext_inner_right ℝ
    intro w
    rw [inner_smul_left, RCLike.conj_to_real,
      gradient_inner_eq_fderiv ((hχ_cd n).differentiable (by simp) x),
      gradient_inner_eq_fderiv (((unitBump.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)) _),
      hfd, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  have hχ_grad_le : ∀ n x, ‖gradient (χ n) x‖ ≤ M := fun n x ↦ by
    have hR1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [hχ_grad_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ((n : ℝ) + 1)⁻¹ * ‖gradient (unitBump : _ → ℝ) (((n : ℝ) + 1)⁻¹ • x)‖
        ≤ 1 * M := mul_le_mul hR1 (hgrad_unit_le _) (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hχ_one_ev : ∀ x, ∀ᶠ n in atTop, χ n x = 1 ∧ gradient (χ n) x = 0 := fun x ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hxlt : ‖((n : ℝ) + 1)⁻¹ • x‖ < 1 := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_lt_iff₀ hpos]
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have h1 : χ n x = 1 :=
      unitBump.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_eq_norm] using hxlt.le)
    have hnhds : χ n =ᶠ[𝓝 x] 1 := by
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin d) | ‖((n : ℝ) + 1)⁻¹ • y‖ < 1} :=
        isOpen_lt (by fun_prop) continuous_const
      filter_upwards [hopen.mem_nhds hxlt] with y hy
      exact unitBump.one_of_mem_closedBall
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy.le)
    have hfd : fderiv ℝ (χ n) x = 0 := by
      simpa [fderiv_const] using hnhds.fderiv_eq
    exact ⟨h1, by rw [gradient, hfd, map_zero]⟩
  let u_trunc : ℕ → W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2 := fun n ↦
    W1p.contDiffSMul (χ n) (hχ_cd n) hM_nn (fun x _ ↦ hχ_abs n x) (fun x _ ↦ hχ_grad_le n x) u_w1p
  let f_trunc : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦ χ n x * max (u₀ x) 0
  have hf_trunc_ae : ∀ n, (W1p.value (u_trunc n) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      f_trunc n := fun n ↦ by
    filter_upwards [ae_of_ae_restrict_top' (W1p.value_contDiffSMul_ae (hχ_cd n) hM_nn
        (fun x _ ↦ hχ_abs n x) (fun x _ ↦ hχ_grad_le n x) u_w1p), hu_val, hnn] with x hx1 hx2 hnx
    simp only [u_trunc, f_trunc, hx1, smul_eq_mul, hx2, max_eq_left hnx]
  have hf_trunc_grad_ae : ∀ n, wholeSpaceWeakGradient (f_trunc n) =ᵐ[volume]
      fun x ↦ χ n x • wholeSpaceWeakGradient u₀ x + u₀ x • gradient (χ n) x := fun n ↦ by
    have h1 : wholeSpaceWeakGradient (f_trunc n) =ᵐ[volume]
        (W1p.gradient (u_trunc n) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
      (wholeSpaceWeakGradient_congr_ae (hf_trunc_ae n).symm).trans
        (wholeSpaceWeakGradient_ae_eq_of_hasWeakFDerivOn (W1p.hasWeakFDerivOn (u_trunc n)))
    filter_upwards [h1, ae_of_ae_restrict_top' (W1p.gradient_contDiffSMul_ae (hχ_cd n) hM_nn
        (fun x _ ↦ hχ_abs n x) (fun x _ ↦ hχ_grad_le n x) u_w1p), hu_val, hu_grad]
      with x hx1 hx2 hx3 hx4
    rw [hx1, hx2, hx3, hx4]
  have hf_trunc_mem : ∀ n, MemParabolicInitialSpace (f_trunc n) := fun n ↦ by
    have hH1 : MemWholeSpaceSobolevH1 (f_trunc n) :=
      (memWholeSpaceSobolevH1_w1p_value (u_trunc n)).congr_ae (hf_trunc_ae n)
    have hL1 : MemWeightedL1 1 (f_trunc n) := by
      refine hu₀.1.1.mono' ?_ ?_
      · exact ((continuous_japaneseBracket_rpow 1).aestronglyMeasurable.mul
          ((hχ_cd n).continuous.aestronglyMeasurable.mul
            (hu₀.1.2.aestronglyMeasurable.sup aestronglyMeasurable_const)))
      · filter_upwards [hnn] with x hnx
        simp only [f_trunc, Real.norm_eq_abs, Real.rpow_one, max_eq_left hnx]
        rw [abs_mul, abs_of_nonneg (japaneseBracket_nonneg x), abs_mul,
          abs_of_nonneg (hχ_nn n x), abs_of_nonneg hnx]
        exact mul_le_mul_of_nonneg_left (by nlinarith [hχ_le1 n x, hnx])
          (japaneseBracket_nonneg x)
    exact ⟨⟨hL1, hH1.memLp_two⟩, hH1⟩
  -- Dominated convergence for `f_trunc n → u₀` in `X_d`.
  have htend_L1 : Tendsto (fun n ↦ ∫ x, japaneseBracket x * |f_trunc n x - u₀ x|) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ japaneseBracket x * |u₀ x|) ?_ ?_ ?_ ?_
    · intro n
      exact ((continuous_japaneseBracket.aestronglyMeasurable).mul
        (continuous_abs.comp_aestronglyMeasurable
          ((hf_trunc_mem n).1.2.aestronglyMeasurable.sub hu₀.1.2.aestronglyMeasurable)))
    · refine hu₀.1.1.norm.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, Real.rpow_one, abs_mul, abs_of_nonneg (japaneseBracket_nonneg x)]
    · intro n
      filter_upwards [hnn] with x hnx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (japaneseBracket_nonneg x) (abs_nonneg _))]
      have hdiff : |f_trunc n x - u₀ x| = (1 - χ n x) * u₀ x := by
        simp only [f_trunc, max_eq_left hnx]
        rw [show χ n x * u₀ x - u₀ x = -((1 - χ n x) * u₀ x) by ring, abs_neg,
          abs_of_nonneg (mul_nonneg (by linarith [hχ_le1 n x]) hnx)]
      rw [hdiff, abs_of_nonneg hnx]
      have h1 : 1 - χ n x ≤ 1 := by linarith [hχ_nn n x]
      exact mul_le_mul_of_nonneg_left
        (by simpa using mul_le_mul_of_nonneg_right h1 hnx) (japaneseBracket_nonneg x)
    · filter_upwards [hnn] with x hnx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hχ_one_ev x] with n hn
      simp [f_trunc, hn.1, max_eq_left hnx]
  have htend_L2 : Tendsto (fun n ↦ ∫ x, (f_trunc n x - u₀ x) ^ 2) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (u₀ x) ^ 2) ?_ ?_ ?_ ?_
    · intro n
      exact ((hf_trunc_mem n).1.2.aestronglyMeasurable.sub hu₀.1.2.aestronglyMeasurable).pow 2
    · exact ((memLp_two_iff_integrable_sq_norm hu₀.1.2.aestronglyMeasurable).mp hu₀.1.2).congr
        (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
    · intro n
      filter_upwards [hnn] with x hnx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hdiff : f_trunc n x - u₀ x = -(1 - χ n x) * u₀ x := by
        simp only [f_trunc, max_eq_left hnx]; ring
      rw [hdiff]
      have h1 : (1 - χ n x) ^ 2 ≤ 1 := by nlinarith [hχ_nn n x, hχ_le1 n x]
      nlinarith [sq_nonneg (u₀ x)]
    · filter_upwards [hnn] with x hnx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hχ_one_ev x] with n hn
      simp [f_trunc, hn.1, max_eq_left hnx]
  have htend_H1 : Tendsto
      (fun n ↦ ∫ x, ‖wholeSpaceWeakGradient (f_trunc n) x - wholeSpaceWeakGradient u₀ x‖ ^ 2)
      atTop (𝓝 0) := by
    have heq_int : ∀ n,
        ∫ x, ‖wholeSpaceWeakGradient (f_trunc n) x - wholeSpaceWeakGradient u₀ x‖ ^ 2 =
        ∫ x, ‖(χ n x - 1) • wholeSpaceWeakGradient u₀ x + u₀ x • gradient (χ n) x‖ ^ 2 := fun n ↦ by
      refine integral_congr_ae ((hf_trunc_grad_ae n).mono fun x hx ↦ ?_)
      dsimp only
      rw [hx]
      congr 2
      module
    simp_rw [heq_int]
    have h0 : (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ 2 * ‖wholeSpaceWeakGradient u₀ x‖ ^ 2 + 2 * M ^ 2 * (u₀ x) ^ 2) ?_ ?_ ?_ ?_
    · intro n
      exact ((((hχ_cd n).continuous.sub continuous_const).aestronglyMeasurable.smul
          hu₀.2.memLp_wholeSpaceWeakGradient.aestronglyMeasurable).add
        (hu₀.1.2.aestronglyMeasurable.smul
          ((hχ_cd n).continuous_gradient (by simp)).aestronglyMeasurable)).norm.pow 2
    · have hi1 : Integrable (fun x ↦ ‖wholeSpaceWeakGradient u₀ x‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm
          hu₀.2.memLp_wholeSpaceWeakGradient.aestronglyMeasurable).mp
          hu₀.2.memLp_wholeSpaceWeakGradient
      have hi2 : Integrable (fun x ↦ (u₀ x) ^ 2) volume :=
        ((memLp_two_iff_integrable_sq_norm hu₀.1.2.aestronglyMeasurable).mp hu₀.1.2).congr
          (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
      exact (hi1.const_mul 2).add (hi2.const_mul (2 * M ^ 2))
    · intro n
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have htri : ‖(χ n x - 1) • wholeSpaceWeakGradient u₀ x + u₀ x • gradient (χ n) x‖ ≤
          ‖(χ n x - 1) • wholeSpaceWeakGradient u₀ x‖ + ‖u₀ x • gradient (χ n) x‖ :=
        norm_add_le _ _
      have hsq : ‖(χ n x - 1) • wholeSpaceWeakGradient u₀ x + u₀ x • gradient (χ n) x‖ ^ 2 ≤
          2 * ‖(χ n x - 1) • wholeSpaceWeakGradient u₀ x‖ ^ 2 +
          2 * ‖u₀ x • gradient (χ n) x‖ ^ 2 := by
        nlinarith [htri, sq_nonneg (‖(χ n x - 1) • wholeSpaceWeakGradient u₀ x‖ -
          ‖u₀ x • gradient (χ n) x‖), norm_nonneg ((χ n x - 1) • wholeSpaceWeakGradient u₀ x +
          u₀ x • gradient (χ n) x)]
      have h1 : ‖(χ n x - 1) • wholeSpaceWeakGradient u₀ x‖ ^ 2 ≤
          ‖wholeSpaceWeakGradient u₀ x‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have : (χ n x - 1) ^ 2 ≤ 1 := by nlinarith [hχ_nn n x, hχ_le1 n x]
        nlinarith [sq_nonneg ‖wholeSpaceWeakGradient u₀ x‖]
      have h2 : ‖u₀ x • gradient (χ n) x‖ ^ 2 ≤ M ^ 2 * (u₀ x) ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have : ‖gradient (χ n) x‖ ^ 2 ≤ M ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hχ_grad_le n x) 2
        nlinarith [sq_nonneg (u₀ x)]
      linarith
    · refine Eventually.of_forall fun x ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hχ_one_ev x] with n hn
      simp [hn.1, hn.2]
  have htend_X : Tendsto (fun n ↦ parabolicInitialSpaceNorm (f_trunc n - u₀)) atTop (𝓝 0) := by
    have heq : ∀ n, parabolicInitialSpaceNorm (f_trunc n - u₀) =
        (∫ x, japaneseBracket x * |f_trunc n x - u₀ x|) +
        Real.sqrt (∫ x, (f_trunc n x - u₀ x) ^ 2) +
        Real.sqrt (∫ x, ‖wholeSpaceWeakGradient (f_trunc n) x -
          wholeSpaceWeakGradient u₀ x‖ ^ 2) := fun n ↦ by
      have hsub := (hf_trunc_mem n).sub hu₀
      rw [parabolicInitialSpaceNorm_apply, weightedSpaceLNorm_one_eq_integrals hsub.1]
      congr 1
      have hgr_eq : lpNorm (wholeSpaceWeakGradient (f_trunc n - u₀)) 2 volume =
          lpNorm (wholeSpaceWeakGradient (f_trunc n) - wholeSpaceWeakGradient u₀) 2 volume := by
        rw [lpNorm, lpNorm, eLpNorm_congr_ae (wholeSpaceWeakGradient_sub_ae
          (hf_trunc_mem n).2 hu₀.2)]
      rw [hgr_eq, ← Real.sqrt_sq lpNorm_nonneg,
        lpNorm_two_sq_eq_integral_norm_sq
          ((hf_trunc_mem n).2.memLp_wholeSpaceWeakGradient.sub hu₀.2.memLp_wholeSpaceWeakGradient)]
      rfl
    simp_rw [heq]
    have hsum := (htend_L1.add (Real.continuous_sqrt.tendsto 0 |>.comp htend_L2)).add
      (Real.continuous_sqrt.tendsto 0 |>.comp htend_H1)
    simpa [Function.comp_def] using hsum
  obtain ⟨n, hn_eps⟩ := (Metric.tendsto_atTop.mp htend_X ε hε)
  have hn_lt : parabolicInitialSpaceNorm (f_trunc n - u₀) < ε := by
    have h := hn_eps n le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (parabolicInitialSpaceNorm_nonneg _)] at h
    exact h
  set R : ℝ := (n : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  refine ⟨f_trunc n, u_trunc n, R, hR_pos, fun x hx ↦ ?_,
    fun x ↦ mul_nonneg (hχ_nn n x) (le_max_right _ _),
    hf_trunc_ae n, hf_trunc_mem n, hn_lt⟩
  have hle : (2 : ℝ) ≤ dist (R⁻¹ • x) 0 := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le),
      le_inv_mul_iff₀ hR_pos]
    linarith
  simp [f_trunc, χ, R, unitBump.zero_of_le_dist hle]

private lemma parabolicInitialSpaceNorm_conv_sub_le {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {u_trunc w : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2} {R : ℝ}
    (hf_supp : ∀ x, 2 * R ≤ ‖x‖ → f x = 0)
    (hg_supp : ∀ x, 2 * R + 1 < ‖x‖ → g x = 0)
    (hf_ae : (W1p.value u_trunc : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] f)
    (hg_ae : (W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] g)
    (hg_grad_ae : wholeSpaceWeakGradient g =ᵐ[volume]
      (W1p.gradient w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (hf_mem : MemParabolicInitialSpace f) (hg_mem : MemParabolicInitialSpace g)
    (hB_br_memLp : MemLp ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R + 1)).indicator
      (fun x : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket x)) 2 volume) :
    parabolicInitialSpaceNorm (g - f) ≤
      (lpNorm ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R + 1)).indicator
        (fun x : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket x)) 2 volume + 2) *
        ‖w - u_trunc‖ := by
  set B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (2 * R + 1)
  set C_B : ℝ := lpNorm (B.indicator (fun x : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket x))
    2 volume
  have hval_eq : lpNorm (g - f) 2 volume = ‖W1p.value (w - u_trunc)‖ := by
    rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply, Lp.norm_def, lpNorm]
    congr 1
    have h1 : eLpNorm (g - f) 2
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
            ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) =
        eLpNorm (⇑(W1p.value w - W1p.value u_trunc)) 2
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
            ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (W1p.value w) (W1p.value u_trunc),
        ae_restrict_top_of_ae' hg_ae, ae_restrict_top_of_ae' hf_ae] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, Pi.sub_apply, h1, h2]
    rw [← h1, Opens.coe_top, Measure.restrict_univ]
  have hgrad_eq : lpNorm (wholeSpaceWeakGradient (g - f)) 2 volume =
      ‖W1p.gradient (w - u_trunc)‖ := by
    rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply,
      Lp.norm_def, lpNorm]
    congr 1
    have hgr_u : wholeSpaceWeakGradient f =ᵐ[volume]
        (W1p.gradient u_trunc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
      (wholeSpaceWeakGradient_congr_ae hf_ae.symm).trans
        (wholeSpaceWeakGradient_ae_eq_of_hasWeakFDerivOn (W1p.hasWeakFDerivOn u_trunc))
    have h1 : eLpNorm (wholeSpaceWeakGradient (g - f)) 2
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
            ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) =
        eLpNorm (⇑(W1p.gradient w - W1p.gradient u_trunc)) 2
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
            ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (W1p.gradient w) (W1p.gradient u_trunc),
        ae_restrict_top_of_ae' (wholeSpaceWeakGradient_sub_ae hg_mem.2 hf_mem.2),
        ae_restrict_top_of_ae' hg_grad_ae, ae_restrict_top_of_ae' hgr_u] with x hsub hdiff h1 h2
      rw [hsub, hdiff, Pi.sub_apply, Pi.sub_apply, h1, h2]
    rw [← h1, Opens.coe_top, Measure.restrict_univ]
  have hval_le : ‖W1p.value (w - u_trunc)‖ ≤ ‖w - u_trunc‖ := by
    have hsq := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (w - u_trunc)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by nlinarith [sq_nonneg ‖W1p.gradient (w - u_trunc)‖])
  have hgrad_le : ‖W1p.gradient (w - u_trunc)‖ ≤ ‖w - u_trunc‖ := by
    have hsq := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (w - u_trunc)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by nlinarith [sq_nonneg ‖W1p.value (w - u_trunc)‖])
  have hL1_le : ∫ x, japaneseBracket x * |g x - f x| ≤ C_B * lpNorm (g - f) 2 volume := by
    have hpt : ∀ x, japaneseBracket x * |g x - f x| =
        B.indicator (fun y ↦ japaneseBracket y) x * |g x - f x| := fun x ↦ by
      by_cases hx : x ∈ B
      · simp [hx]
      · have hxgt : 2 * R + 1 < ‖x‖ :=
          lt_of_not_ge (by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hx)
        simp [hx, hg_supp x hxgt, hf_supp x (by linarith)]
    simp_rw [hpt]
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      Real.HolderConjugate.two_two
      (Eventually.of_forall fun x ↦ indicator_nonneg (fun y _ ↦ japaneseBracket_nonneg y) x)
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (by simpa using hB_br_memLp)
      (by simpa [Real.norm_eq_abs] using (hg_mem.1.2.sub hf_mem.1.2).norm)
    have h1 : (∫ x, B.indicator (fun y ↦ japaneseBracket y) x ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
        C_B := by
      have hsq := lpNorm_two_sq_eq_integral_sq hB_br_memLp
      simp_rw [Real.rpow_two]
      rw [← hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq lpNorm_nonneg]
    have h2 : (∫ x, |g x - f x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = lpNorm (g - f) 2 volume := by
      have hsq := lpNorm_two_sq_eq_integral_sq (hg_mem.1.2.sub hf_mem.1.2)
      simp only [Pi.sub_apply] at hsq
      simp_rw [Real.rpow_two, sq_abs]
      rw [← hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq lpNorm_nonneg]
    rwa [h1, h2] at hcs
  rw [parabolicInitialSpaceNorm_apply, weightedSpaceLNorm_apply,
    lpNorm_weighted_one_eq_integral (hg_mem.1.1.sub hf_mem.1.1), hgrad_eq]
  have hCB_nn : 0 ≤ C_B := lpNorm_nonneg
  have hL1_le' : ∫ x, japaneseBracket x * |g x - f x| ≤ C_B * ‖w - u_trunc‖ :=
    hL1_le.trans (by rw [hval_eq]; exact mul_le_mul_of_nonneg_left hval_le hCB_nn)
  rw [hval_eq]
  simp only [Pi.sub_apply]
  linarith

private lemma exists_smooth_nonneg_approx_of_compactSupport {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {u_trunc : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2} {R : ℝ}
    (hf_supp : ∀ x, 2 * R ≤ ‖x‖ → f x = 0) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_ae : (W1p.value u_trunc : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] f)
    (hf_mem : MemParabolicInitialSpace f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ (∀ v, 0 ≤ g v) ∧
      MemParabolicInitialSpace g ∧ parabolicInitialSpaceNorm (g - f) < ε := by
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := fun k ↦
    { rIn := (1 / ((k : ℝ) + 1)) / 2
      rOut := 1 / ((k : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := half_lt_self (by positivity) }
  let g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k ↦
    (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have h2ne : (2 : ENNReal) ≠ ⊤ := by norm_num
  let w : ℕ → W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2 := fun k ↦
    W1p.normedBumpL h2ne (φ k) u_trunc
  have hg_supp : ∀ k x, 2 * R + 1 < ‖x‖ → g k x = 0 := fun k x hx ↦ by
    change ∫ y, (φ k).normed volume y * f (x - y) = 0
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : ‖y‖ < 1
    · have hxy : 2 * R ≤ ‖x - y‖ := by
        have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
          simpa [sub_add_cancel] using norm_add_le (x - y) y
        linarith
      simp [hf_supp (x - y) hxy]
    · have hrout : (φ k).rOut ≤ dist y 0 := by
        have hle1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
        have h1y : 1 ≤ ‖y‖ := not_lt.mp hy
        simpa [φ, dist_zero_right] using hle1.trans h1y
      have hzero : (φ k).normed volume y = 0 := by
        rw [ContDiffBump.normed_def, (φ k).zero_of_le_dist hrout, zero_div]
      simp [hzero]
  have hg_cd : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k) := fun k ↦
    (φ k).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ k).contDiff_normed (hf_mem.1.2.locallyIntegrable one_le_two)
  have hg_cpt : ∀ k, HasCompactSupport (g k) := fun k ↦
    HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R + 1))
      fun x hx ↦ hg_supp k x
        (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx))
  have hg_nn : ∀ k x, 0 ≤ g k x := fun k x ↦
    integral_nonneg fun y ↦ mul_nonneg ((φ k).nonneg_normed y) (hf_nn (x - y))
  have hg_ae : ∀ k, (W1p.value (w k) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] g k := fun k ↦
    normedBumpL_value_ae_eq_conv (φ k) hf_mem.1.2 hf_ae
  have hg_grad_ae : ∀ k, wholeSpaceWeakGradient (g k) =ᵐ[volume]
      (W1p.gradient (w k) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := fun k ↦
    (wholeSpaceWeakGradient_congr_ae (hg_ae k).symm).trans
      (wholeSpaceWeakGradient_ae_eq_of_hasWeakFDerivOn (W1p.hasWeakFDerivOn _))
  have hg_mem : ∀ k, MemParabolicInitialSpace (g k) := fun k ↦ by
    have hH1 : MemWholeSpaceSobolevH1 (g k) :=
      (memWholeSpaceSobolevH1_w1p_value _).congr_ae (hg_ae k)
    have hL1 : MemWeightedL1 1 (g k) :=
      ((continuous_japaneseBracket_rpow 1).mul (hg_cd k).continuous).integrable_of_hasCompactSupport
        ((hg_cpt k).mul_left)
    exact ⟨⟨hL1, hH1.memLp_two⟩, hH1⟩
  have hphi_tend : Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hw1p_tend : Tendsto w atTop (𝓝 u_trunc) :=
    W1p.tendsto_normedBumpL h2ne hphi_tend u_trunc
  have hw1p_norm_tend : Tendsto (fun k ↦ ‖w k - u_trunc‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hw1p_tend
  set B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (2 * R + 1)
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_br_memLp : MemLp (B.indicator (fun x : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket x))
      2 volume := by
    have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket x) B :=
      continuous_japaneseBracket.continuousOn
    have hcomp : IsCompact B := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R + 1)
    exact (memLp_two_iff_integrable_sq_norm
      (continuous_japaneseBracket.aestronglyMeasurable.indicator hB_meas)).mpr
      (((integrable_indicator_iff hB_meas).mpr
        ((hcont.norm.pow 2).integrableOn_compact (μ := volume) hcomp)).congr
        (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ B <;> simp [hx]))
  set C_B : ℝ := lpNorm (B.indicator (fun x : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket x))
    2 volume
  have hgk_bound : ∀ k, parabolicInitialSpaceNorm (g k - f) ≤
      (C_B + 2) * ‖w k - u_trunc‖ := fun k ↦
    parabolicInitialSpaceNorm_conv_sub_le hf_supp (hg_supp k) hf_ae (hg_ae k)
      (hg_grad_ae k) hf_mem (hg_mem k) hB_br_memLp
  have htend_gk : Tendsto (fun k ↦ parabolicInitialSpaceNorm (g k - f)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ parabolicInitialSpaceNorm_nonneg _) hgk_bound
      (by simpa using hw1p_norm_tend.const_mul (C_B + 2))
  obtain ⟨k, hk_eps⟩ := Metric.tendsto_atTop.mp htend_gk ε hε
  have hk_lt : parabolicInitialSpaceNorm (g k - f) < ε := by
    have h := hk_eps k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (parabolicInitialSpaceNorm_nonneg _)] at h
    exact h
  exact ⟨g k, hg_cd k, hg_cpt k, hg_nn k, hg_mem k, hk_lt⟩

private lemma exists_smooth_nonneg_approx_eps {d : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : MemParabolicInitialSpace u₀) (hnn : ∀ᵐ v ∂volume, 0 ≤ u₀ v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ (∀ v, 0 ≤ g v) ∧
      MemParabolicInitialSpace g ∧ parabolicInitialSpaceNorm (g - u₀) < ε := by
  obtain ⟨f, u_trunc, R, _, hf_supp, hf_nn, hf_ae, hf_mem, hf_lt⟩ :=
    exists_compactSupport_nonneg_approx_eps hu₀ hnn (half_pos hε)
  obtain ⟨g, hg_cd, hg_cpt, hg_nn, hg_mem, hg_lt⟩ :=
    exists_smooth_nonneg_approx_of_compactSupport hf_supp hf_nn hf_ae hf_mem (half_pos hε)
  refine ⟨g, hg_cd, hg_cpt, hg_nn, hg_mem, ?_⟩
  have hsplit : g - u₀ = (g - f) + (f - u₀) := by ext x; simp
  rw [hsplit]
  exact (parabolicInitialSpaceNorm_add_le (hg_mem.sub hf_mem) (hf_mem.sub hu₀)).trans_lt
    (by linarith)

/-- Smooth, compactly supported, pointwise nonnegative approximation in `X_d` for any
almost-everywhere nonnegative `u₀ ∈ X_d`. -/
theorem exists_smooth_nonneg_approx_parabolicInitialSpace {d : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : MemParabolicInitialSpace u₀) (hnn : ∀ᵐ v ∂volume, 0 ≤ u₀ v) :
    ∃ g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (g n)) ∧ (∀ n, HasCompactSupport (g n)) ∧
      (∀ n v, 0 ≤ g n v) ∧ (∀ n, MemParabolicInitialSpace (g n)) ∧
      Tendsto (fun n ↦ parabolicInitialSpaceNorm (g n - u₀)) atTop (𝓝 0) := by
  have hex : ∀ n : ℕ, ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ (∀ v, 0 ≤ g v) ∧
      MemParabolicInitialSpace g ∧ parabolicInitialSpaceNorm (g - u₀) < 1 / ((n : ℝ) + 1) :=
    fun n ↦ exists_smooth_nonneg_approx_eps hu₀ hnn (by positivity)
  choose g hcd hcpt hgnn hmem hlt using hex
  refine ⟨g, hcd, hcpt, hgnn, hmem, ?_⟩
  exact squeeze_zero (fun _ ↦ parabolicInitialSpaceNorm_nonneg _)
    (fun n ↦ (hlt n).le) tendsto_one_div_add_atTop_nhds_zero_nat

end TauCeti.PDE
