module

public import PaperLib.Analysis.ParabolicDirichlet.BackwardDuhamel
public import PaperLib.Analysis.ParabolicDirichlet.LeviHolder
public import PaperLib.Analysis.ParabolicDirichlet.LeviVolterraSeries
public import TauCeti.Analysis.PDE.HeatKernel.Basic
public import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Backward Levi Semigroup Action and Maximum-Principle Helpers

Backward Duhamel semigroup action `leviSemigroup` associated to `leviResolvent`, its Fubini
integral representation, its classical `C^{1, 2}` backward penalized drift-diffusion PDE, and
pointwise matrix-Laplacian and tent-function helpers for whole-space parabolic comparison.

## Main declarations

* `TauCeti.PDE.heatKernel_half_le_mul`,
  `TauCeti.PDE.integrable_and_abs_duhamel_leviResolvent_le`,
  `TauCeti.PDE.hasDerivAt_and_contDiff_backwardHeatHalf`.
* `TauCeti.PDE.leviSemigroup`, `TauCeti.PDE.leviSemigroup_def`,
  `TauCeti.PDE.leviSemigroup_of_le`, `TauCeti.PDE.leviSemigroup_of_lt`,
  `TauCeti.PDE.leviSemigroup_eq_integral_add`,
  `TauCeti.PDE.solvesPenalizedBackwardPDE_leviSemigroup`.
* `TauCeti.PDE.half_laplacian_eq_sum_fderiv_fderiv`,
  `TauCeti.PDE.half_one_toQuadraticForm_nonneg`,
  `TauCeti.PDE.half_one_trace_le`,
  `TauCeti.PDE.nonneg_of_integral_mul_tent_nonneg`.
-/

@[expose] public section

noncomputable section

open Bornology ContinuousLinearMap Filter InnerProductSpace Laplacian Matrix MeasureTheory Metric
  Module Real Set Topology
open scoped Convolution ContDiff ENNReal NNReal

namespace TauCeti.PDE

/-! ### 1. Half-Time Heat Kernel Bounds and Backward Heat Kernel PDE -/

/-- Doubling-time Gaussian comparison `heatKernel (τ / 2) ξ ≤ 2 ^ (d / 2) * heatKernel τ ξ`. -/
theorem heatKernel_half_le_mul {ι : Type*} [Fintype ι]
    {τ : ℝ} (hτ : 0 < τ) (ξ : EuclideanSpace ℝ ι) :
    TauCeti.heatKernel (τ / 2) ξ ≤
      2 ^ ((Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) / 2) * TauCeti.heatKernel τ ξ := by
  have hc := TauCeti.heatKernel_le_mul_heatKernel (half_pos hτ) (by linarith : τ / 2 ≤ τ) ξ
  have hdiv : τ / (τ / 2) = 2 := by field_simp [hτ.ne']
  rwa [hdiv] at hc

/-- Integrability and Gaussian upper bound for the backward Duhamel integral against
`leviResolvent`. -/
theorem integrable_and_abs_duhamel_leviResolvent_le {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V)
    {B₁ B₂ μ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hμ : 0 ≤ μ)
    (hΦ_bd : ∀ ⦃s u : ℝ⦄, s < u → ∀ z y,
      |leviResolvent b V s z u y| ≤
        (B₁ * (u - s) ^ (-1 / 2 : ℝ) + B₂) * exp (μ * (u - s)) *
          TauCeti.heatKernel (u - s) (y - z))
    {t u : ℝ} (htu : t < u) (x y : EuclideanSpace ℝ ι) :
    (∀ ⦃s : ℝ⦄, s ∈ Ioo t u →
      Integrable (fun z ↦ TauCeti.heatKernel ((s - t) / 2) (z - x) * leviResolvent b V s z u y)) ∧
      IntegrableOn
        (fun s ↦ ∫ z, TauCeti.heatKernel ((s - t) / 2) (z - x) * leviResolvent b V s z u y)
        (Ioo t u) ∧
      |∫ s in Ioo t u, ∫ z,
          TauCeti.heatKernel ((s - t) / 2) (z - x) * leviResolvent b V s z u y| ≤
        2 ^ ((Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) / 2) *
          (2 * B₁ * √(u - t) + B₂ * (u - t)) * exp (μ * (u - t)) *
          TauCeti.heatKernel (u - t) (y - x) := by
  set d : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ)
  have hm_K : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ TauCeti.heatKernel p.1 p.2) := by
    simp only [TauCeti.heatKernel_apply]
    fun_prop
  have hm_Φ := measurable_leviResolvent hbV
  set K_fac : ℝ := 2 ^ (d / 2) * exp (μ * (u - t)) * TauCeti.heatKernel (u - t) (y - x)
  have hinner : ∀ ⦃s : ℝ⦄, s ∈ Ioo t u →
      Integrable (fun z ↦ TauCeti.heatKernel ((s - t) / 2) (z - x) * leviResolvent b V s z u y) ∧
      ‖∫ z, TauCeti.heatKernel ((s - t) / 2) (z - x) * leviResolvent b V s z u y‖ ≤
        K_fac * (B₁ * (u - s) ^ (-1 / 2 : ℝ) + B₂) := by
    intro s hs
    have hts_pos : 0 < s - t := sub_pos.mpr hs.1
    have hsu_pos : 0 < u - s := sub_pos.mpr hs.2
    set c_s : ℝ := 2 ^ (d / 2) * ((B₁ * (u - s) ^ (-1 / 2 : ℝ) + B₂) * exp (μ * (u - t)))
    have hz_dom := (integrable_heatKernel_mul_heatKernel hts_pos hsu_pos x y).const_mul c_s
    have hpt : ∀ z, ‖TauCeti.heatKernel ((s - t) / 2) (z - x) * leviResolvent b V s z u y‖ ≤
        c_s * (TauCeti.heatKernel (s - t) (z - x) * TauCeti.heatKernel (u - s) (y - z)) := by
      intro z
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos (half_pos hts_pos) _)]
      have hKh := heatKernel_half_le_mul hts_pos (z - x)
      have hexp_le : exp (μ * (u - s)) ≤ exp (μ * (u - t)) :=
        exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hμ)
      have hΦ_z : |leviResolvent b V s z u y| ≤
          (B₁ * (u - s) ^ (-1 / 2 : ℝ) + B₂) * exp (μ * (u - t)) *
            TauCeti.heatKernel (u - s) (y - z) :=
        (hΦ_bd hs.2 z y).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_le (by positivity))
          (TauCeti.heatKernel_pos hsu_pos _).le)
      have hK1_nn : 0 ≤ 2 ^ (d / 2) * TauCeti.heatKernel (s - t) (z - x) :=
        mul_nonneg (by positivity) (TauCeti.heatKernel_pos hts_pos _).le
      refine (mul_le_mul hKh hΦ_z (abs_nonneg _) hK1_nn).trans_eq ?_
      simp only [c_s]
      ring
    have hm1 : Measurable (fun z : EuclideanSpace ℝ ι ↦ ((s - t) / 2, z - x)) :=
      measurable_const.prodMk (measurable_id.sub measurable_const)
    have hm2 : Measurable (fun z : EuclideanSpace ℝ ι ↦ ((s, z), (u, y))) :=
      (measurable_const.prodMk measurable_id).prodMk measurable_const
    refine ⟨hz_dom.mono' ((hm_K.comp hm1).mul (hm_Φ.comp hm2)).aestronglyMeasurable
      (ae_of_all _ hpt), ?_⟩
    refine (norm_integral_le_of_norm_le hz_dom (ae_of_all _ hpt)).trans_eq ?_
    rw [integral_const_mul, integral_heatKernel_mul_heatKernel hts_pos hsu_pos x y,
      show (s - t) + (u - s) = u - t by ring]
    simp only [c_s, K_fac]
    ring
  have hm_prod1 : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ ((p.1 - t) / 2, p.2 - x)) :=
    ((measurable_fst.sub measurable_const).div_const 2).prodMk (measurable_snd.sub measurable_const)
  have hm_prod2 : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ (p, (u, y))) :=
    measurable_id.prodMk measurable_const
  have hsm : StronglyMeasurable (fun s : ℝ ↦
      ∫ z, TauCeti.heatKernel ((s - t) / 2) (z - x) * leviResolvent b V s z u y) :=
    ((hm_K.comp hm_prod1).mul (hm_Φ.comp hm_prod2)).stronglyMeasurable.integral_prod_right'
      (ν := volume)
  have hint1 : Integrable (fun s : ℝ ↦ B₁ * (u - s) ^ (-1 / 2 : ℝ))
      (volume.restrict (Ioo t u)) :=
    (integral_Ioo_sub_rpow_neg_half htu).1.const_mul B₁
  have hint2 : Integrable (fun _ : ℝ ↦ B₂) (volume.restrict (Ioo t u)) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := B₂)
  have hdom_s : Integrable (fun s : ℝ ↦ K_fac * (B₁ * (u - s) ^ (-1 / 2 : ℝ) + B₂))
      (volume.restrict (Ioo t u)) :=
    (Integrable.add hint1 hint2).const_mul K_fac
  have hint_s : IntegrableOn
      (fun s ↦ ∫ z, TauCeti.heatKernel ((s - t) / 2) (z - x) * leviResolvent b V s z u y)
      (Ioo t u) :=
    hdom_s.mono' hsm.aestronglyMeasurable
      (ae_restrict_mem measurableSet_Ioo |>.mono fun s hs ↦ (hinner hs).2)
  refine ⟨fun s hs ↦ (hinner hs).1, hint_s, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hdom_s
    (ae_restrict_mem measurableSet_Ioo |>.mono fun s hs ↦ (hinner hs).2)).trans_eq ?_
  rw [integral_const_mul,
    integral_add (f := fun s : ℝ ↦ B₁ * (u - s) ^ (-1 / 2 : ℝ)) (g := fun _ : ℝ ↦ B₂)
      hint1 hint2,
    integral_const_mul, (integral_Ioo_sub_rpow_neg_half htu).2]
  simp only [MeasureTheory.setIntegral_const, Real.volume_real_Ioo_of_le htu.le, smul_eq_mul,
    K_fac]
  ring

/-- Spatial `C²` regularity and backward heat equation for
`(s, z) ↦ heatKernel ((u - s) / 2) (y - z)` at `(t, x)` with `t < u`. -/
theorem hasDerivAt_and_contDiff_backwardHeatHalf {ι : Type*} [Fintype ι]
    {t u : ℝ} (htu : t < u) (x y : EuclideanSpace ℝ ι) :
    ContDiff ℝ 2 (fun z ↦ TauCeti.heatKernel ((u - t) / 2) (y - z)) ∧
      HasDerivAt (fun s ↦ TauCeti.heatKernel ((u - s) / 2) (y - x))
        (-(1 / 2 : ℝ) * Δ (fun z ↦ TauCeti.heatKernel ((u - t) / 2) (y - z)) x) t := by
  set τ : ℝ := (u - t) / 2
  have hτ : 0 < τ := half_pos (sub_pos.mpr htu)
  have hslice_eq : (fun z : EuclideanSpace ℝ ι ↦ TauCeti.heatKernel τ (y - z)) =
      fun z : EuclideanSpace ℝ ι ↦ TauCeti.heatKernel τ (z + (-y)) := by
    ext z
    rw [← TauCeti.heatKernel_neg τ (y - z), neg_sub, sub_eq_add_neg]
  have hcd : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ ι ↦ TauCeti.heatKernel τ (y - z)) := by
    rw [hslice_eq]
    exact (TauCeti.contDiff_heatKernel τ (k := 2)).comp (contDiff_id.add contDiff_const)
  have hlap : Δ (fun z : EuclideanSpace ℝ ι ↦ TauCeti.heatKernel τ (y - z)) x =
      Δ (TauCeti.heatKernel τ : EuclideanSpace ℝ ι → ℝ) (y - x) := by
    rw [hslice_eq, TauCeti.laplacian_comp_add_right]
    dsimp only
    rw [TauCeti.laplacian_heatKernel, TauCeti.laplacian_heatKernel]
    have hnorm : ‖x + -y‖ = ‖y - x‖ := by
      rw [← norm_neg (x + -y)]
      congr 1
      abel
    have hkern : TauCeti.heatKernel τ (x + -y) = TauCeti.heatKernel τ (y - x) := by
      rw [← TauCeti.heatKernel_neg τ (x + -y)]
      congr 1
      abel
    rw [hnorm, hkern]
  have hlin : HasDerivAt (fun s : ℝ ↦ (u - s) / 2) (-1 / 2 : ℝ) t := by
    refine (((hasDerivAt_const t u).sub (hasDerivAt_id t)).div_const 2).congr_deriv ?_
    ring
  have hdt : HasDerivAt (fun s ↦ TauCeti.heatKernel ((u - s) / 2) (y - x))
      (-(1 / 2 : ℝ) * Δ (fun z ↦ TauCeti.heatKernel τ (y - z)) x) t := by
    refine ((TauCeti.hasDerivAt_heatKernel hτ (y - x)).comp t hlin).congr_deriv ?_
    rw [← hlap]
    ring
  exact ⟨hcd, hdt⟩

/-- Joint continuity of the half-time backward heat kernel on `{q | q.1.1 < q.2.1}`. -/
theorem continuousOn_backwardHeatHalf {ι : Type*} [Fintype ι] :
    ContinuousOn
      (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
        TauCeti.heatKernel ((q.2.1 - q.1.1) / 2) (q.2.2 - q.1.2))
      {q | q.1.1 < q.2.1} := by
  have hdt : Continuous (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
      (q.2.1 - q.1.1) / 2) :=
    ((continuous_fst.comp continuous_snd).sub (continuous_fst.comp continuous_fst)).div_const 2
  have hdx : Continuous (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
      q.2.2 - q.1.2) :=
    (continuous_snd.comp continuous_snd).sub (continuous_snd.comp continuous_fst)
  have hrpow : ContinuousOn (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
      (4 * π * ((q.2.1 - q.1.1) / 2)) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) / 2))
      {q | q.1.1 < q.2.1} :=
    (continuous_const.mul hdt).continuousOn.rpow_const fun q hq ↦ Or.inl (by
      have hpos : 0 < (q.2.1 - q.1.1) / 2 := half_pos (sub_pos.mpr hq)
      exact (by positivity : (0 : ℝ) < 4 * π * ((q.2.1 - q.1.1) / 2)).ne')
  have hexp : ContinuousOn (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
      exp (-‖q.2.2 - q.1.2‖ ^ 2 / (4 * ((q.2.1 - q.1.1) / 2))))
      {q | q.1.1 < q.2.1} :=
    Real.continuous_exp.comp_continuousOn
      (((hdx.norm.pow 2).neg).continuousOn.div (continuous_const.mul hdt).continuousOn fun q hq ↦ by
        have hpos : 0 < (q.2.1 - q.1.1) / 2 := half_pos (sub_pos.mpr hq)
        exact (by positivity : (0 : ℝ) < 4 * ((q.2.1 - q.1.1) / 2)).ne')
  exact (hrpow.mul hexp).congr fun q _ ↦
    TauCeti.heatKernel_apply ((q.2.1 - q.1.1) / 2) (q.2.2 - q.1.2)

/-- Uniform integrable Gaussian dominator for `heatKernel τ (y - x)` over `τ ∈ [δ₀, T₁]` and
`dist x x₁ ≤ 1`. -/
theorem heatKernel_le_dom_of_mem_Icc_of_ball {ι : Type*} [Fintype ι]
    {δ₀ T₁ τ : ℝ} (hδ₀ : 0 < δ₀) (hτ_ge : δ₀ ≤ τ) (hτ_le : τ ≤ T₁)
    {x₁ x y : EuclideanSpace ℝ ι} (hx : x ∈ Metric.ball x₁ 1) :
    TauCeti.heatKernel τ (y - x) ≤
      (2 * T₁ / δ₀) ^ ((Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) / 2) *
        exp (1 / (4 * δ₀)) * TauCeti.heatKernel (2 * T₁) (y - x₁) := by
  set d : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ)
  have hτ_pos : 0 < τ := hδ₀.trans_le hτ_ge
  have hT₁ : 0 < T₁ := hτ_pos.trans_le hτ_le
  rw [show y - x = (y - x₁) + (x₁ - x) by abel]
  have hc1 := TauCeti.heatKernel_le_mul_heatKernel hτ_pos hτ_le (y - x₁ + (x₁ - x))
  have hdiv1 : T₁ / τ ≤ T₁ / δ₀ := div_le_div_of_nonneg_left hT₁.le hδ₀ hτ_ge
  have hc2 := TauCeti.heatKernel_add_le hT₁ (y - x₁) (x₁ - x)
  have hn2 : ‖x₁ - x‖ ^ 2 / (4 * T₁) ≤ 1 / (4 * δ₀) := by
    have hn1 : ‖x₁ - x‖ ≤ 1 := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact (Metric.mem_ball.mp hx).le
    have hsq1 : ‖x₁ - x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x₁ - x)]
    exact (div_le_div_of_nonneg_right hsq1 (by positivity)).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
  have hprod_rpow : (T₁ / δ₀) ^ (d / 2) * 2 ^ (d / 2) = (2 * T₁ / δ₀) ^ (d / 2) := by
    rw [← mul_rpow (by positivity) zero_le_two, show T₁ / δ₀ * 2 = 2 * T₁ / δ₀ by ring]
  calc TauCeti.heatKernel τ (y - x₁ + (x₁ - x))
      ≤ (T₁ / δ₀) ^ (d / 2) * TauCeti.heatKernel T₁ (y - x₁ + (x₁ - x)) :=
        hc1.trans (mul_le_mul_of_nonneg_right
          (rpow_le_rpow (by positivity) hdiv1 (by positivity))
          (TauCeti.heatKernel_pos hT₁ _).le)
    _ ≤ (T₁ / δ₀) ^ (d / 2) *
          (2 ^ (d / 2) * exp (1 / (4 * δ₀)) * TauCeti.heatKernel (2 * T₁) (y - x₁)) :=
        mul_le_mul_of_nonneg_left
          (hc2.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hn2) (by positivity))
            (TauCeti.heatKernel_pos (by positivity) _).le))
          (by positivity)
    _ = ((T₁ / δ₀) ^ (d / 2) * 2 ^ (d / 2)) * exp (1 / (4 * δ₀)) *
          TauCeti.heatKernel (2 * T₁) (y - x₁) := by ring
    _ = _ := by rw [hprod_rpow]

/-! ### 2. Backward Levi Semigroup Action and Classical Backward PDE -/

/-- Backward Levi semigroup action on a terminal datum `φ` at terminal time `u`:
`(heatKernel ((u - t) / 2) ⋆ φ) x + backwardDuhamel ...` for `t < u`, and `φ x` for `u ≤ t`. -/
def leviSemigroup {ι : Type*} [Fintype ι]
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (V : ℝ → EuclideanSpace ℝ ι → ℝ)
    (u : ℝ) (φ : EuclideanSpace ℝ ι → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  if t < u then
    (TauCeti.heatKernel ((u - t) / 2) ⋆ φ) x +
      backwardDuhamel (fun s z ↦ ∫ y, leviResolvent b V s z u y * φ y) t x u
  else φ x

/-- Definitional unfolding of `leviSemigroup`. -/
theorem leviSemigroup_def {ι : Type*} [Fintype ι]
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (V : ℝ → EuclideanSpace ℝ ι → ℝ)
    (u : ℝ) (φ : EuclideanSpace ℝ ι → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) :
    leviSemigroup b V u φ t x =
      if t < u then
        (TauCeti.heatKernel ((u - t) / 2) ⋆ φ) x +
          backwardDuhamel (fun s z ↦ ∫ y, leviResolvent b V s z u y * φ y) t x u
      else φ x :=
  rfl

/-- `leviSemigroup b V u φ t x = φ x` whenever `u ≤ t`. -/
@[simp]
theorem leviSemigroup_of_le {ι : Type*} [Fintype ι]
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    {u t : ℝ} {φ : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hut : u ≤ t) :
    leviSemigroup b V u φ t x = φ x := by
  simp [leviSemigroup_def, not_lt.mpr hut]

/-- Unfolding of `leviSemigroup` for `t < u`. -/
theorem leviSemigroup_of_lt {ι : Type*} [Fintype ι]
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    {u t : ℝ} {φ : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (htu : t < u) :
    leviSemigroup b V u φ t x =
      (TauCeti.heatKernel ((u - t) / 2) ⋆ φ) x +
        backwardDuhamel (fun s z ↦ ∫ y, leviResolvent b V s z u y * φ y) t x u := by
  simp [leviSemigroup_def, htu]

/-- Fubini representation of `leviSemigroup b V u φ t x` as spatial integrals over `y`
for `t < u`. -/
theorem leviSemigroup_eq_integral_add {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V)
    {t u M_φ : ℝ} (htu : t < u) (x : EuclideanSpace ℝ ι)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ_cont : Continuous φ) (hφ_bd : ∀ y, |φ y| ≤ M_φ) :
    Integrable (fun y ↦ TauCeti.heatKernel ((u - t) / 2) (y - x) * φ y) ∧
      Integrable (fun y ↦
        (∫ s in Ioo t u, ∫ z,
          TauCeti.heatKernel ((s - t) / 2) (z - x) * leviResolvent b V s z u y) * φ y) ∧
      leviSemigroup b V u φ t x =
        (∫ y, TauCeti.heatKernel ((u - t) / 2) (y - x) * φ y) +
          ∫ y, (∫ s in Ioo t u, ∫ z,
            TauCeti.heatKernel ((s - t) / 2) (z - x) * leviResolvent b V s z u y) * φ y := by
  obtain ⟨C_Φ, hCΦ, hΦ_bd⟩ := exists_abs_leviResolvent_le hbV
  set d : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ)
  have hτ_pos : 0 < u - t := sub_pos.mpr htu
  have hφ_norm : ∀ y, ‖φ y‖ ≤ M_φ := fun y ↦ by
    rw [Real.norm_eq_abs]
    exact hφ_bd y
  have hm_Φ := measurable_leviResolvent hbV
  have hm_K : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ TauCeti.heatKernel p.1 p.2) := by
    simp only [TauCeti.heatKernel_apply]
    fun_prop
  have hK_int : Integrable (fun y ↦ TauCeti.heatKernel ((u - t) / 2) (y - x) * φ y) :=
    (((TauCeti.integrable_heatKernel (half_pos hτ_pos)).comp_sub_right x).bdd_mul
      hφ_cont.aestronglyMeasurable (ae_of_all _ hφ_norm)).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hduh_each := fun y ↦ integrable_and_abs_duhamel_leviResolvent_le hbV hCΦ.le hCΦ.le hCΦ.le
    (fun s u' hsu z y' ↦ (hΦ_bd hsu z y').trans_eq (by ring)) htu x y
  have hm_ys : StronglyMeasurable (fun p : EuclideanSpace ℝ ι × ℝ ↦
      (∫ z, TauCeti.heatKernel ((p.2 - t) / 2) (z - x) * leviResolvent b V p.2 z u p.1) *
        φ p.1) := by
    have hm_in : Measurable
        (fun q : (EuclideanSpace ℝ ι × ℝ) × EuclideanSpace ℝ ι ↦
          TauCeti.heatKernel ((q.1.2 - t) / 2) (q.2 - x) *
            leviResolvent b V q.1.2 q.2 u q.1.1) :=
      (hm_K.comp (((measurable_fst.snd.sub measurable_const).div_const 2).prodMk
        (measurable_snd.sub measurable_const))).mul
        (hm_Φ.comp ((measurable_fst.snd.prodMk measurable_snd).prodMk
          (measurable_const.prodMk measurable_fst.fst)))
    exact (hm_in.stronglyMeasurable.integral_prod_right' (ν := volume)).mul
      (hφ_cont.measurable.comp measurable_fst).stronglyMeasurable
  have hprod_ys : Integrable
      (Function.uncurry fun y s ↦
        (∫ z, TauCeti.heatKernel ((s - t) / 2) (z - x) * leviResolvent b V s z u y) * φ y)
      (volume.prod (volume.restrict (Ioo t u))) := by
    refine (integrable_prod_iff hm_ys.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact ae_of_all _ fun y ↦ ((hduh_each y).2.1).mul_const (φ y)
    · set c_y : ℝ := M_φ * (2 ^ (d / 2) *
        (2 * C_Φ * √(u - t) + C_Φ * (u - t)) * exp (C_Φ * (u - t)))
      have hy_dom := ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ ι)
        hτ_pos).comp_sub_right x).const_mul c_y
      refine hy_dom.mono'
        (hm_ys.norm.integral_prod_right'
          (ν := volume.restrict (Ioo t u))).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      dsimp only [Function.uncurry_apply_pair]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      set K_y : ℝ := 2 ^ (d / 2) * exp (C_Φ * (u - t)) *
        TauCeti.heatKernel (u - t) (y - x) * M_φ
      have hint1 : Integrable (fun s : ℝ ↦ C_Φ * (u - s) ^ (-1 / 2 : ℝ))
          (volume.restrict (Ioo t u)) :=
        (integral_Ioo_sub_rpow_neg_half htu).1.const_mul C_Φ
      have hint2 : Integrable (fun _ : ℝ ↦ C_Φ) (volume.restrict (Ioo t u)) :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := C_Φ)
      have hs_dom : Integrable (fun s : ℝ ↦ K_y * (C_Φ * (u - s) ^ (-1 / 2 : ℝ) + C_Φ))
          (volume.restrict (Ioo t u)) :=
        (Integrable.add hint1 hint2).const_mul K_y
      refine (integral_mono_ae (((hduh_each y).2.1).mul_const (φ y)).norm hs_dom ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [norm_mul, Real.norm_eq_abs (φ y)]
        have hts_pos : 0 < s - t := sub_pos.mpr hs.1
        have hsu_pos : 0 < u - s := sub_pos.mpr hs.2
        set c_z : ℝ := 2 ^ (d / 2) *
          ((C_Φ * (u - s) ^ (-1 / 2 : ℝ) + C_Φ) * exp (C_Φ * (u - t)))
        have hz_dom := (integrable_heatKernel_mul_heatKernel hts_pos hsu_pos x y).const_mul c_z
        have hz_le : ‖∫ z, TauCeti.heatKernel ((s - t) / 2) (z - x) *
            leviResolvent b V s z u y‖ ≤
            2 ^ (d / 2) * exp (C_Φ * (u - t)) * TauCeti.heatKernel (u - t) (y - x) *
              (C_Φ * (u - s) ^ (-1 / 2 : ℝ) + C_Φ) := by
          refine (norm_integral_le_of_norm_le hz_dom (ae_of_all _ fun z ↦ ?_)).trans_eq ?_
          · rw [Real.norm_eq_abs, abs_mul,
              abs_of_pos (TauCeti.heatKernel_pos (half_pos hts_pos) _)]
            have hKh := heatKernel_half_le_mul hts_pos (z - x)
            have hexp_le : exp (C_Φ * (u - s)) ≤ exp (C_Φ * (u - t)) :=
              exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hCΦ.le)
            have hΦ_z : |leviResolvent b V s z u y| ≤
                (C_Φ * (u - s) ^ (-1 / 2 : ℝ) + C_Φ) * exp (C_Φ * (u - t)) *
                  TauCeti.heatKernel (u - s) (y - z) :=
              (hΦ_bd hs.2 z y).trans (mul_le_mul_of_nonneg_right
                (mul_le_mul (by linarith) hexp_le (exp_pos _).le (by positivity))
                (TauCeti.heatKernel_pos hsu_pos _).le)
            have hK1_nn : 0 ≤ 2 ^ (d / 2) * TauCeti.heatKernel (s - t) (z - x) :=
              mul_nonneg (by positivity) (TauCeti.heatKernel_pos hts_pos _).le
            refine (mul_le_mul hKh hΦ_z (abs_nonneg _) hK1_nn).trans_eq ?_
            simp only [c_z]
            ring
          · rw [integral_const_mul, integral_heatKernel_mul_heatKernel hts_pos hsu_pos x y,
              show (s - t) + (u - s) = u - t by ring]
            simp only [c_z]
            ring
        have hz_rhs_nn : 0 ≤ 2 ^ (d / 2) * exp (C_Φ * (u - t)) *
            TauCeti.heatKernel (u - t) (y - x) * (C_Φ * (u - s) ^ (-1 / 2 : ℝ) + C_Φ) :=
          mul_nonneg (mul_nonneg (by positivity) (TauCeti.heatKernel_pos hτ_pos _).le)
            (by positivity)
        refine (mul_le_mul hz_le (hφ_bd y) (abs_nonneg _) hz_rhs_nn).trans_eq ?_
        simp only [K_y]
        ring
      · rw [integral_const_mul,
          integral_add (f := fun s : ℝ ↦ C_Φ * (u - s) ^ (-1 / 2 : ℝ)) (g := fun _ : ℝ ↦ C_Φ)
            hint1 hint2,
          integral_const_mul, (integral_Ioo_sub_rpow_neg_half htu).2]
        simp only [MeasureTheory.setIntegral_const, Real.volume_real_Ioo_of_le htu.le,
          smul_eq_mul, K_y, c_y]
        ring
  have hduh_y_int : Integrable (fun y ↦
      (∫ s in Ioo t u, ∫ z,
        TauCeti.heatKernel ((s - t) / 2) (z - x) * leviResolvent b V s z u y) * φ y) := by
    refine hprod_ys.integral_prod_left.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [Function.uncurry_apply_pair]
    exact integral_mul_const (φ y) _
  refine ⟨hK_int, hduh_y_int, ?_⟩
  rw [leviSemigroup_of_lt htu, heatKernel_convolution_eq_integral_sub, backwardDuhamel_of_lt htu]
  congr 1
  symm
  have hpull1 : (fun y ↦ (∫ s in Ioo t u, ∫ z,
        TauCeti.heatKernel ((s - t) / 2) (z - x) * leviResolvent b V s z u y) * φ y) =
      fun y ↦ ∫ s in Ioo t u,
        (∫ z, TauCeti.heatKernel ((s - t) / 2) (z - x) * leviResolvent b V s z u y) * φ y :=
    funext fun y ↦ (integral_mul_const (φ y) _).symm
  rw [hpull1, MeasureTheory.integral_integral_swap hprod_ys]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hpull2 : (fun y ↦
        (∫ z, TauCeti.heatKernel ((s - t) / 2) (z - x) * leviResolvent b V s z u y) * φ y) =
      fun y ↦ ∫ z,
        (TauCeti.heatKernel ((s - t) / 2) (z - x) * leviResolvent b V s z u y) * φ y :=
    funext fun y ↦ (integral_mul_const (φ y) _).symm
  rw [hpull2, MeasureTheory.integral_integral_swap]
  · refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    have hpull3 : (fun y ↦
          (TauCeti.heatKernel ((s - t) / 2) (z - x) * leviResolvent b V s z u y) * φ y) =
        fun y ↦ TauCeti.heatKernel ((s - t) / 2) (z - x) *
          (leviResolvent b V s z u y * φ y) :=
      funext fun y ↦ by ring
    rw [hpull3, integral_const_mul]
  · have hts_pos : 0 < s - t := sub_pos.mpr hs.1
    have hsu_pos : 0 < u - s := sub_pos.mpr hs.2
    have hm_yz : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        (TauCeti.heatKernel ((s - t) / 2) (p.2 - x) * leviResolvent b V s p.2 u p.1) *
          φ p.1) :=
      ((hm_K.comp (measurable_const.prodMk (measurable_snd.sub measurable_const))).mul
        (hm_Φ.comp ((measurable_const.prodMk measurable_snd).prodMk
          (measurable_const.prodMk measurable_fst)))).mul
        (hφ_cont.measurable.comp measurable_fst)
    refine (integrable_prod_iff hm_yz.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact ae_of_all _ fun y ↦ ((hduh_each y).1 hs).mul_const (φ y)
    · set c_yz : ℝ := M_φ * 2 ^ (d / 2) *
        (C_Φ * ((u - s) ^ (-1 / 2 : ℝ) + 1) * exp (C_Φ * (u - s)))
      have hy_dom := ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ ι)
        hτ_pos).comp_sub_right x).const_mul c_yz
      refine hy_dom.mono'
        (hm_yz.norm.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      dsimp only [Function.uncurry_apply_pair]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hz_dom := (integrable_heatKernel_mul_heatKernel hts_pos hsu_pos x y).const_mul c_yz
      refine (integral_mono_ae (((hduh_each y).1 hs).mul_const (φ y)).norm hz_dom
        (ae_of_all _ fun z ↦ ?_)).trans_eq ?_
      · dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (TauCeti.heatKernel_pos (half_pos hts_pos) _)]
        have hKh := heatKernel_half_le_mul hts_pos (z - x)
        have hK1_nn : 0 ≤ 2 ^ (d / 2) * TauCeti.heatKernel (s - t) (z - x) :=
          mul_nonneg (by positivity) (TauCeti.heatKernel_pos hts_pos _).le
        have h12 := mul_le_mul hKh (hΦ_bd hs.2 z y) (abs_nonneg _) hK1_nn
        have h12_nn : 0 ≤ (2 ^ (d / 2) * TauCeti.heatKernel (s - t) (z - x)) *
            (C_Φ * ((u - s) ^ (-1 / 2 : ℝ) + 1) * exp (C_Φ * (u - s)) *
              TauCeti.heatKernel (u - s) (y - z)) :=
          mul_nonneg hK1_nn
            (mul_nonneg (by positivity) (TauCeti.heatKernel_pos hsu_pos _).le)
        refine (mul_le_mul h12 (hφ_bd y) (abs_nonneg _) h12_nn).trans_eq ?_
        simp only [c_yz]
        ring
      · rw [integral_const_mul, integral_heatKernel_mul_heatKernel hts_pos hsu_pos x y,
          show (s - t) + (u - s) = u - t by ring]

/-- Classical `C^{1, 2}` backward penalized drift-diffusion PDE for `leviSemigroup b V u φ` at
`(t, x)` with `t < u`. -/
theorem solvesPenalizedBackwardPDE_leviSemigroup {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V)
    {t u M_φ : ℝ} (htu : t < u) (x : EuclideanSpace ℝ ι)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ_cont : Continuous φ)
    (hMφ_nn : 0 ≤ M_φ) (hφ_bd : ∀ y, |φ y| ≤ M_φ) :
    ∃ v_t : ℝ,
      HasDerivAt (fun s ↦ leviSemigroup b V u φ s x) v_t t ∧
      ContDiffAt ℝ 2 (leviSemigroup b V u φ t) x ∧
      v_t + (1 / 2 : ℝ) * Δ (leviSemigroup b V u φ t) x +
        fderiv ℝ (leviSemigroup b V u φ t) x (b t x) -
        V t x * leviSemigroup b V u φ t x = 0 := by
  obtain ⟨C_Φ, hCΦ, hΦ_bd⟩ := exists_abs_leviResolvent_le hbV
  set d : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ)
  have hφ_norm : ∀ y, ‖φ y‖ ≤ M_φ := fun y ↦ by
    rw [Real.norm_eq_abs]
    exact hφ_bd y
  let Ψ_φ : ℝ → EuclideanSpace ℝ ι → ℝ := fun s z ↦
    ∫ y, leviResolvent b V s z u y * φ y
  have hm_Φ := measurable_leviResolvent hbV
  have hm_K : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ TauCeti.heatKernel p.1 p.2) := by
    simp only [TauCeti.heatKernel_apply]
    fun_prop
  have hΨ_int_bd : ∀ ⦃s : ℝ⦄, s < u → ∀ z : EuclideanSpace ℝ ι,
      Integrable (fun y ↦ leviResolvent b V s z u y * φ y) ∧
      |Ψ_φ s z| ≤ M_φ * C_Φ * ((u - s) ^ (-1 / 2 : ℝ) + 1) * exp (C_Φ * (u - s)) := by
    intro s hsu z
    have hsu_pos : 0 < u - s := sub_pos.mpr hsu
    set c_s : ℝ := M_φ * C_Φ * ((u - s) ^ (-1 / 2 : ℝ) + 1) * exp (C_Φ * (u - s))
    have hy_dom := ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ ι)
      hsu_pos).comp_sub_right z).const_mul c_s
    have hm_y : Measurable (fun y ↦ leviResolvent b V s z u y * φ y) :=
      (hm_Φ.comp ((measurable_const (a := (s, z))).prodMk
        (measurable_const.prodMk measurable_id))).mul hφ_cont.measurable
    have hpt : ∀ y, ‖leviResolvent b V s z u y * φ y‖ ≤
        c_s * TauCeti.heatKernel (u - s) (y - z) := fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hK_nn : 0 ≤ C_Φ * ((u - s) ^ (-1 / 2 : ℝ) + 1) * exp (C_Φ * (u - s)) *
          TauCeti.heatKernel (u - s) (y - z) :=
        mul_nonneg (by positivity) (TauCeti.heatKernel_pos hsu_pos _).le
      refine (mul_le_mul (hΦ_bd hsu z y) (hφ_bd y) (abs_nonneg _) hK_nn).trans_eq ?_
      simp only [c_s]
      ring
    refine ⟨hy_dom.mono' hm_y.aestronglyMeasurable (ae_of_all _ hpt), ?_⟩
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hy_dom (ae_of_all _ hpt)).trans_eq ?_
    rw [integral_const_mul, integral_sub_right_eq_self _ z,
      TauCeti.integral_heatKernel hsu_pos, mul_one]
  -- Check hypotheses of `hasDerivAt_and_contDiffAt_backwardDuhamel` for `Ψ_φ`
  have hΨφ_meas : Measurable (Function.uncurry Ψ_φ) := by
    have hm_in : Measurable (fun q : (ℝ × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι ↦
        leviResolvent b V q.1.1 q.1.2 u q.2 * φ q.2) :=
      (hm_Φ.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).mul
        (hφ_cont.measurable.comp measurable_snd)
    exact (hm_in.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have ht₁u : (t + u) / 2 < u := by linarith
  have hΨφ_cont_t : ContinuousAt (fun s ↦ Ψ_φ s x) t := by
    set δ₀ : ℝ := u - (t + u) / 2
    have hδ₀ : 0 < δ₀ := sub_pos.mpr ht₁u
    set T₁ : ℝ := u - (t - 1)
    have hT₁ : 0 < T₁ := by
      simp only [T₁]
      linarith
    set c_dom : ℝ := M_φ * C_Φ * (δ₀ ^ (-1 / 2 : ℝ) + 1) * exp (C_Φ * T₁) * (T₁ / δ₀) ^ (d / 2)
    have hdom_y : Integrable (fun y : EuclideanSpace ℝ ι ↦
        c_dom * TauCeti.heatKernel T₁ (y - x)) :=
      ((TauCeti.integrable_heatKernel hT₁).comp_sub_right x).const_mul c_dom
    refine MeasureTheory.continuousAt_of_dominated ?_ ?_ hdom_y ?_
    · filter_upwards [Ioo_mem_nhds (by linarith : t - 1 < t) (by linarith : t < (t + u) / 2)]
        with s _
      exact ((hm_Φ.comp ((measurable_const (a := (s, x))).prodMk
        (measurable_const.prodMk measurable_id))).mul hφ_cont.measurable).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhds (by linarith : t - 1 < t) (by linarith : t < (t + u) / 2)]
        with s hs
      refine ae_of_all _ fun y ↦ ?_
      have hsu : s < u := hs.2.trans ht₁u
      have hsu_pos : 0 < u - s := sub_pos.mpr hsu
      have hus_ge : δ₀ ≤ u - s := by
        simp only [δ₀]
        linarith [hs.2]
      have hus_le : u - s ≤ T₁ := by
        simp only [T₁]
        linarith [hs.1]
      have hK_step : TauCeti.heatKernel (u - s) (y - x) ≤
          (T₁ / δ₀) ^ (d / 2) * TauCeti.heatKernel T₁ (y - x) :=
        (TauCeti.heatKernel_le_mul_heatKernel hsu_pos hus_le (y - x)).trans
          (mul_le_mul_of_nonneg_right
            (rpow_le_rpow (by positivity)
              (div_le_div_of_nonneg_left hT₁.le hδ₀ hus_ge) (by positivity))
            (TauCeti.heatKernel_pos hT₁ _).le)
      have hrp_le : (u - s) ^ (-1 / 2 : ℝ) + 1 ≤ δ₀ ^ (-1 / 2 : ℝ) + 1 :=
        add_le_add_left (rpow_le_rpow_of_nonpos hδ₀ hus_ge (by norm_num)) 1
      have hΦ_y : |leviResolvent b V s x u y| ≤
          C_Φ * (δ₀ ^ (-1 / 2 : ℝ) + 1) * exp (C_Φ * T₁) *
            ((T₁ / δ₀) ^ (d / 2) * TauCeti.heatKernel T₁ (y - x)) :=
        (hΦ_bd hsu x y).trans (mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hrp_le hCΦ.le)
            (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hus_le hCΦ.le))
            (by positivity) (by positivity))
          hK_step (TauCeti.heatKernel_pos hsu_pos _).le (by positivity))
      rw [Real.norm_eq_abs, abs_mul]
      have hKT₁_nn : 0 ≤ C_Φ * (δ₀ ^ (-1 / 2 : ℝ) + 1) * exp (C_Φ * T₁) *
          ((T₁ / δ₀) ^ (d / 2) * TauCeti.heatKernel T₁ (y - x)) :=
        mul_nonneg (by positivity)
          (mul_nonneg (by positivity) (TauCeti.heatKernel_pos hT₁ _).le)
      refine (mul_le_mul hΦ_y (hφ_bd y) (abs_nonneg _) hKT₁_nn).trans_eq ?_
      simp only [c_dom]
      ring
    · refine ae_of_all _ fun y ↦ ?_
      have hopen : IsOpen
          {q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) | q.1.1 < q.2.1} :=
        isOpen_lt (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)
      have hca := (continuousOn_leviResolvent hbV).continuousAt
        (hopen.mem_nhds (x := ((t, x), (u, y))) htu)
      have hg_ca : ContinuousAt (fun s : ℝ ↦ ((s, x), (u, y))) t :=
        ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousAt
      exact (Filter.Tendsto.comp hca hg_ca).mul continuousAt_const
  have hΨφ_near : ∃ (B : ℝ) (H : ℝ≥0), 0 ≤ B ∧
      (∀ s ∈ Icc (t - 1) ((t + u) / 2), ∀ z, |Ψ_φ s z| ≤ B) ∧
      (∀ s ∈ Icc (t - 1) ((t + u) / 2), HolderWith H (1 / 2 : ℝ≥0) (Ψ_φ s)) := by
    obtain ⟨H₀, hH₀, hΦ_sub⟩ :=
      exists_abs_leviResolvent_sub_space_le hbV (t₀ := t - 1) ht₁u
    set δ₀ : ℝ := u - (t + u) / 2
    have hδ₀ : 0 < δ₀ := sub_pos.mpr ht₁u
    set T₀ : ℝ := max (u - (t - 1)) 1
    set B : ℝ := M_φ * C_Φ * (δ₀ ^ (-1 / 2 : ℝ) + 1) * exp (C_Φ * T₀)
    set H_r : ℝ := 2 * M_φ * H₀
    have hHr_nn : 0 ≤ H_r := by positivity
    set H_nn : ℝ≥0 := ⟨H_r, hHr_nn⟩
    refine ⟨B, H_nn, by positivity, fun s hs z ↦ ?_, fun s hs ↦ ?_⟩
    · have hsu : s < u := hs.2.trans_lt ht₁u
      have hus_ge : δ₀ ≤ u - s := by
        simp only [δ₀]
        linarith [hs.2]
      have hus_le : u - s ≤ T₀ := (sub_le_sub_left hs.1 u).trans (le_max_left _ _)
      exact ((hΨ_int_bd hsu z).2).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left
          (add_le_add_left (rpow_le_rpow_of_nonpos hδ₀ hus_ge (by norm_num)) 1)
          (by positivity))
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hus_le hCΦ.le))
        (exp_pos _).le (by positivity))
    · intro z₁ z₂
      rw [edist_dist, edist_dist,
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg (1 / 2 : ℝ≥0).coe_nonneg,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul H_nn.coe_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsu : s < u := hs.2.trans_lt ht₁u
      have h2su_pos : 0 < 2 * (u - s) := by linarith [sub_pos.mpr hsu]
      have hH_coe : (H_nn : ℝ) = H_r := rfl
      rw [Real.dist_eq, dist_eq_norm, ← Real.norm_eq_abs, hH_coe]
      simp only [Ψ_φ, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      rw [← integral_sub (hΨ_int_bd hsu z₁).1 (hΨ_int_bd hsu z₂).1]
      have hk1 := (TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ ι)
        h2su_pos).comp_sub_right z₁
      have hk2 := (TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ ι)
        h2su_pos).comp_sub_right z₂
      have hk12 : Integrable (fun y ↦ TauCeti.heatKernel (2 * (u - s)) (y - z₁) +
          TauCeti.heatKernel (2 * (u - s)) (y - z₂)) := hk1.add hk2
      have hy_dom := hk12.const_mul (M_φ * H₀ * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ))
      refine (norm_integral_le_of_norm_le hy_dom (ae_of_all _ fun y ↦ ?_)).trans_eq ?_
      · rw [← sub_mul, Real.norm_eq_abs, abs_mul]
        have hKs_nn : 0 ≤ H₀ * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) *
            (TauCeti.heatKernel (2 * (u - s)) (y - z₁) +
              TauCeti.heatKernel (2 * (u - s)) (y - z₂)) :=
          mul_nonneg (by positivity)
            (add_nonneg (TauCeti.heatKernel_pos h2su_pos _).le
              (TauCeti.heatKernel_pos h2su_pos _).le)
        refine (mul_le_mul (hΦ_sub hs z₁ z₂ y) (hφ_bd y) (abs_nonneg _) hKs_nn).trans_eq ?_
        ring
      · rw [integral_const_mul, integral_add hk1 hk2,
          integral_sub_right_eq_self _ z₁, integral_sub_right_eq_self _ z₂,
          TauCeti.integral_heatKernel h2su_pos]
        simp only [H_r]
        ring
  have hΨφ_tail : ∀ ⦃δ : ℝ⦄, 0 < δ → ∃ C_δ ≥ 0, ∀ ⦃s : ℝ⦄, s ∈ Ioo ((t + u) / 2) u →
      ∀ ⦃σ : ℝ⦄, δ ≤ σ → ∀ w : EuclideanSpace ℝ ι,
        Integrable (fun z ↦ TauCeti.heatKernel σ (z - w) * |Ψ_φ s z|) ∧
          (∫ z, TauCeti.heatKernel σ (z - w) * |Ψ_φ s z|) ≤ C_δ * ((u - s) ^ (-1 / 2 : ℝ) + 1) := by
    intro δ hδ
    set C_δ : ℝ := M_φ * C_Φ * exp (C_Φ * (u - t))
    refine ⟨C_δ, by positivity, fun s hs σ hσ w ↦ ?_⟩
    have hσ_pos : 0 < σ := hδ.trans_le hσ
    have hsu_pos : 0 < u - s := sub_pos.mpr hs.2
    have hus_le : u - s ≤ u - t := by linarith [hs.1]
    have hΨ_s : ∀ z, |Ψ_φ s z| ≤ C_δ * ((u - s) ^ (-1 / 2 : ℝ) + 1) := fun z ↦ by
      refine ((hΨ_int_bd hs.2 z).2).trans ?_
      calc M_φ * C_Φ * ((u - s) ^ (-1 / 2 : ℝ) + 1) * exp (C_Φ * (u - s))
          ≤ M_φ * C_Φ * ((u - s) ^ (-1 / 2 : ℝ) + 1) * exp (C_Φ * (u - t)) :=
            mul_le_mul_of_nonneg_left
              (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hus_le hCΦ.le)) (by positivity)
        _ = C_δ * ((u - s) ^ (-1 / 2 : ℝ) + 1) := by
            simp only [C_δ]
            ring
    have hz_dom := ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ ι)
      hσ_pos).comp_sub_right w).mul_const (C_δ * ((u - s) ^ (-1 / 2 : ℝ) + 1))
    have hm_z : Measurable (fun z ↦ TauCeti.heatKernel σ (z - w) * |Ψ_φ s z|) :=
      (hm_K.comp (measurable_const.prodMk (measurable_id.sub measurable_const))).mul
        (continuous_abs.measurable.comp (hΨφ_meas.comp (measurable_const.prodMk measurable_id)))
    have hz_int := hz_dom.mono' hm_z.aestronglyMeasurable (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (TauCeti.heatKernel_pos hσ_pos _).le (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hΨ_s z) (TauCeti.heatKernel_pos hσ_pos _).le)
    refine ⟨hz_int, (integral_mono_ae hz_int hz_dom (ae_of_all _ fun z ↦
      mul_le_mul_of_nonneg_left (hΨ_s z) (TauCeti.heatKernel_pos hσ_pos _).le)).trans_eq ?_⟩
    rw [integral_mul_const, integral_sub_right_eq_self _ w,
      TauCeti.integral_heatKernel hσ_pos, one_mul]
  obtain ⟨hcd_W, hd_W, hfderiv_W, hint_grad_W⟩ :=
    hasDerivAt_and_contDiffAt_backwardDuhamel htu x hΨφ_meas hΨφ_cont_t hΨφ_near hΨφ_tail
  have hτ_pos : 0 < (u - t) / 2 := half_pos (sub_pos.mpr htu)
  have hcd_K : ContDiff ℝ 2 (TauCeti.heatKernel ((u - t) / 2) ⋆ φ) :=
    (TauCeti.contDiff_heatKernel_convolution hτ_pos
      (ae_of_all _ hφ_norm)).of_le (by simp)
  have hd_K : HasDerivAt (fun s' ↦ (TauCeti.heatKernel ((u - s') / 2) ⋆ φ) x)
      (-(1 / 2 : ℝ) * Δ (TauCeti.heatKernel ((u - t) / 2) ⋆ φ) x) t := by
    have hlin : HasDerivAt (fun s' : ℝ ↦ (u - s') / 2) (-1 / 2 : ℝ) t := by
      refine (((hasDerivAt_const t u).sub (hasDerivAt_id t)).div_const 2).congr_deriv ?_
      ring
    refine ((TauCeti.hasDerivAt_heatKernel_convolution hτ_pos
      (ae_of_all _ hφ_norm) x).comp t hlin).congr_deriv ?_
    ring
  have hu_eq_t : leviSemigroup b V u φ t =
      (TauCeti.heatKernel ((u - t) / 2) ⋆ φ) + fun z ↦ backwardDuhamel Ψ_φ t z u :=
    funext fun z ↦ leviSemigroup_of_lt htu
  have hcd_u : ContDiff ℝ 2 (leviSemigroup b V u φ t) := by
    rw [hu_eq_t]
    exact hcd_K.add hcd_W
  set v_t : ℝ := -(1 / 2 : ℝ) * Δ (leviSemigroup b V u φ t) x - Ψ_φ t x
  have hd_u : HasDerivAt (fun s' ↦ leviSemigroup b V u φ s' x) v_t t := by
    have hlap_add : Δ (leviSemigroup b V u φ t) x =
        Δ (TauCeti.heatKernel ((u - t) / 2) ⋆ φ) x +
          Δ (fun z ↦ backwardDuhamel Ψ_φ t z u) x := by
      rw [hu_eq_t]
      exact hcd_K.contDiffAt.laplacian_add hcd_W.contDiffAt
    refine ((hd_K.add hd_W).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [v_t]
      rw [hlap_add]
      ring
    · filter_upwards [Iio_mem_nhds htu] with s' hs'
      dsimp only [Pi.add_apply]
      exact leviSemigroup_of_lt hs'
  -- Gradient of `(heatKernel ((u - t) / 2) ⋆ φ)` at `x`
  have hfderiv_K : fderiv ℝ (TauCeti.heatKernel ((u - t) / 2) ⋆ φ) x (b t x) -
      V t x * (TauCeti.heatKernel ((u - t) / 2) ⋆ φ) x =
      ∫ y, leviSeed b V t x u y * φ y := by
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ ι) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ ι) ℝ ![b t x]
    have hconv := TauCeti.iteratedFDeriv_heatKernel_convolution hτ_pos hφ_cont.aestronglyMeasurable
      (ae_of_all _ hφ_norm) 1 x
    have hint_sm : Integrable (fun y : EuclideanSpace ℝ ι ↦
        (iteratedFDeriv ℝ 1 (TauCeti.heatKernel ((u - t) / 2)) y).smulRight (φ (x - y))) := by
      simpa only [MeasureTheory.ConvolutionExistsAt,
        ContinuousMultilinearMap.smulRightL_apply] using
        MeasureTheory.convolutionExists_of_integrable_of_ae_norm_le
          (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ ι) ℝ)
          (TauCeti.integrable_iteratedFDeriv_heatKernel hτ_pos 1) hφ_cont.aestronglyMeasurable
          (ae_of_all _ hφ_norm) x
    have hev := congrArg ev hconv
    rw [ContinuousMultilinearMap.apply_apply, iteratedFDeriv_one_apply, Matrix.cons_val_zero,
      ← ev.integral_comp_comm hint_sm,
      ← integral_sub_left_eq_self (fun y : EuclideanSpace ℝ ι ↦
        ev ((iteratedFDeriv ℝ 1 (TauCeti.heatKernel ((u - t) / 2)) y).smulRight
          (φ (x - y)))) volume x] at hev
    have hint_dK : Integrable (fun y : EuclideanSpace ℝ ι ↦
        fderiv ℝ (fun z' ↦ TauCeti.heatKernel ((u - t) / 2) (y - z')) x (b t x) * φ y) := by
      refine ((ev.integrable_comp hint_sm).comp_sub_left x).congr (ae_of_all _ fun y ↦ ?_)
      dsimp only [ev, Function.comp_apply]
      rw [ContinuousMultilinearMap.apply_apply, ContinuousMultilinearMap.smulRight_apply,
        iteratedFDeriv_one_apply, Matrix.cons_val_zero, smul_eq_mul, sub_sub_cancel,
        fderiv_heatKernel_sub_eq]
    have hev' : fderiv ℝ (TauCeti.heatKernel ((u - t) / 2) ⋆ φ) x (b t x) =
        ∫ y, fderiv ℝ (fun z' ↦ TauCeti.heatKernel ((u - t) / 2) (y - z')) x (b t x) * φ y := by
      rw [hev]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [ev]
      rw [ContinuousMultilinearMap.apply_apply, ContinuousMultilinearMap.smulRight_apply,
        iteratedFDeriv_one_apply, Matrix.cons_val_zero, smul_eq_mul, sub_sub_cancel,
        fderiv_heatKernel_sub_eq]
    have hK_φ_int : Integrable (fun y ↦ TauCeti.heatKernel ((u - t) / 2) (y - x) * φ y) :=
      (((TauCeti.integrable_heatKernel hτ_pos).comp_sub_right x).bdd_mul
        hφ_cont.aestronglyMeasurable (ae_of_all _ hφ_norm)).congr
        (ae_of_all _ fun _ ↦ mul_comm _ _)
    rw [hev', heatKernel_convolution_eq_integral_sub, ← integral_const_mul,
      ← integral_sub hint_dK (hK_φ_int.const_mul (V t x))]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [leviSeed_of_lt htu]
    ring
  obtain ⟨A_seed, _, hseed_bd⟩ := exists_abs_leviSeed_le ι M K_V
    hbV.drift_bound_nonneg hbV.pot_bound_nonneg
  have hduh_Ψ_int : (∀ ⦃s : ℝ⦄, s ∈ Ioo t u →
      Integrable (fun z ↦ TauCeti.heatKernel ((s - t) / 2) (z - x) * Ψ_φ s z)) ∧
      IntegrableOn (fun s ↦ ∫ z, TauCeti.heatKernel ((s - t) / 2) (z - x) * Ψ_φ s z) (Ioo t u) := by
    have hinner : ∀ ⦃s : ℝ⦄, s ∈ Ioo t u →
        Integrable (fun z ↦ TauCeti.heatKernel ((s - t) / 2) (z - x) * Ψ_φ s z) ∧
        ‖∫ z, TauCeti.heatKernel ((s - t) / 2) (z - x) * Ψ_φ s z‖ ≤
          M_φ * C_Φ * exp (C_Φ * (u - t)) * ((u - s) ^ (-1 / 2 : ℝ) + 1) := by
      intro s hs
      have hss_pos : 0 < (s - t) / 2 := half_pos (sub_pos.mpr hs.1)
      have hsu_pos : 0 < u - s := sub_pos.mpr hs.2
      have hus_le : u - s ≤ u - t := by linarith [hs.1]
      set c_s : ℝ := M_φ * C_Φ * exp (C_Φ * (u - t)) * ((u - s) ^ (-1 / 2 : ℝ) + 1)
      have hz_dom := ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ ι)
        hss_pos).comp_sub_right x).mul_const c_s
      have hm_z : Measurable (fun z ↦ TauCeti.heatKernel ((s - t) / 2) (z - x) * Ψ_φ s z) :=
        (hm_K.comp (measurable_const.prodMk (measurable_id.sub measurable_const))).mul
          (hΨφ_meas.comp (measurable_const.prodMk measurable_id))
      have hpt : ∀ z, ‖TauCeti.heatKernel ((s - t) / 2) (z - x) * Ψ_φ s z‖ ≤
          TauCeti.heatKernel ((s - t) / 2) (z - x) * c_s := fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hss_pos _)]
        have hΨ_le : |Ψ_φ s z| ≤ c_s :=
          ((hΨ_int_bd hs.2 z).2).trans (by
            have hex := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hus_le hCΦ.le)
            refine (mul_le_mul_of_nonneg_left hex (by positivity)).trans_eq ?_
            simp only [c_s]
            ring)
        exact mul_le_mul_of_nonneg_left hΨ_le (TauCeti.heatKernel_pos hss_pos _).le
      refine ⟨hz_dom.mono' hm_z.aestronglyMeasurable (ae_of_all _ hpt), ?_⟩
      refine (norm_integral_le_of_norm_le hz_dom (ae_of_all _ hpt)).trans_eq ?_
      rw [integral_mul_const, integral_sub_right_eq_self _ x,
        TauCeti.integral_heatKernel hss_pos, one_mul]
    refine ⟨fun s hs ↦ (hinner hs).1, ?_⟩
    have hm1 : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ ((p.1 - t) / 2, p.2 - x)) :=
      ((measurable_fst.sub measurable_const).div_const 2).prodMk
        (measurable_snd.sub measurable_const)
    have hsm := ((hm_K.comp hm1).mul hΨφ_meas).stronglyMeasurable.integral_prod_right'
      (ν := volume)
    have hdom_s := ((integral_Ioo_sub_rpow_neg_half htu).1.add
      (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ)))).const_mul
      (M_φ * C_Φ * exp (C_Φ * (u - t)))
    exact hdom_s.mono' hsm.aestronglyMeasurable
      (ae_restrict_mem measurableSet_Ioo |>.mono fun s hs ↦ (hinner hs).2)
  have hgrad_Ψ_int : ∀ ⦃s : ℝ⦄, s ∈ Ioo t u →
      Integrable (fun z ↦
        fderiv ℝ (fun z' ↦ TauCeti.heatKernel ((s - t) / 2) (z - z')) x (b t x) * Ψ_φ s z) := by
    intro s hs
    obtain ⟨A_v, _, hAv_bd⟩ := exists_abs_leviSeed_zero_le ι ‖b t x‖ (norm_nonneg _)
    have hts_pos : 0 < s - t := sub_pos.mpr hs.1
    set c_z : ℝ := A_v * (s - t) ^ (-1 / 2 : ℝ) *
      (M_φ * C_Φ * ((u - s) ^ (-1 / 2 : ℝ) + 1) * exp (C_Φ * (u - s)))
    have hz_dom := ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ ι)
      hts_pos).comp_sub_right x).const_mul c_z
    have hm_Kv : Measurable (fun z : EuclideanSpace ℝ ι ↦
        leviSeed (fun _ _ ↦ b t x) 0 t x s z * Ψ_φ s z) :=
      ((measurable_leviSeed (b := fun _ _ ↦ b t x) (V := 0) continuous_const continuous_const).comp
        ((measurable_const (a := (t, x))).prodMk (measurable_const.prodMk measurable_id))).mul
        (hΨφ_meas.comp (measurable_const.prodMk measurable_id))
    refine (hz_dom.mono' hm_Kv.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)).congr
      (ae_of_all _ fun z ↦ by
        dsimp only
        simp [leviSeed_of_lt hs.1])
    rw [Real.norm_eq_abs, abs_mul]
    have hb1 := hAv_bd (fun _ _ ↦ le_rfl) hs.1 x z
    have hK1_nn : 0 ≤ A_v * (s - t) ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (s - t) (z - x) :=
      mul_nonneg (by positivity) (TauCeti.heatKernel_pos hts_pos _).le
    refine (mul_le_mul hb1 (hΨ_int_bd hs.2 z).2 (abs_nonneg _) hK1_nn).trans_eq ?_
    simp only [c_z]
    ring
  have hduh_comb : fderiv ℝ (fun z ↦ backwardDuhamel Ψ_φ t z u) x (b t x) -
      V t x * backwardDuhamel Ψ_φ t x u =
      ∫ s in Ioo t u, ∫ z, leviSeed b V t x s z * Ψ_φ s z := by
    rw [hfderiv_W (b t x), backwardDuhamel_of_lt htu, ← integral_const_mul,
      ← integral_sub (hint_grad_W (b t x)) (hduh_Ψ_int.2.const_mul (V t x))]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [← integral_const_mul, ← integral_sub (hgrad_Ψ_int hs) ((hduh_Ψ_int.1 hs).const_mul (V t x))]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [leviSeed_of_lt hs.1]
    ring
  -- Integrated resolvent equation for `Ψ_φ`
  have hΨφ_eq : Ψ_φ t x = (∫ y, leviSeed b V t x u y * φ y) +
      ∫ s in Ioo t u, ∫ z, leviSeed b V t x s z * Ψ_φ s z := by
    have hseed_φ_int : Integrable (fun y ↦ leviSeed b V t x u y * φ y) := by
      have hu_pos : 0 < u - t := sub_pos.mpr htu
      set c_0 : ℝ := M_φ * (A_seed * exp (u - t) * (u - t) ^ (-1 / 2 : ℝ))
      have hdom0 := ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ ι)
        hu_pos).comp_sub_right x).const_mul c_0
      have hm0 : Measurable (fun y ↦ leviSeed b V t x u y * φ y) :=
        ((measurable_leviSeed hbV.continuous_drift hbV.continuous_pot).comp
          ((measurable_const (a := (t, x))).prodMk
            (measurable_const.prodMk measurable_id))).mul hφ_cont.measurable
      refine hdom0.mono' hm0.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hK_u_nn : 0 ≤ A_seed * exp (u - t) * (u - t) ^ (-1 / 2 : ℝ) *
          TauCeti.heatKernel (u - t) (y - x) :=
        mul_nonneg (by positivity) (TauCeti.heatKernel_pos hu_pos _).le
      refine (mul_le_mul (hseed_bd hbV.norm_drift_le hbV.abs_pot_le htu x y)
        (hφ_bd y) (abs_nonneg _) hK_u_nn).trans_eq ?_
      simp only [c_0]
      ring
    have hrem_φ_int : Integrable (fun y ↦
        (∫ s in Ioo t u, ∫ z, leviSeed b V t x s z * leviResolvent b V s z u y) * φ y) := by
      refine ((hΨ_int_bd htu x).1.sub hseed_φ_int).congr (ae_of_all _ fun y ↦ ?_)
      dsimp only [Pi.sub_apply]
      rw [leviResolvent_eq_add_integral hbV htu x y]
      ring
    have heq_y : ∀ y, leviResolvent b V t x u y * φ y =
        leviSeed b V t x u y * φ y +
          (∫ s in Ioo t u, ∫ z, leviSeed b V t x s z * leviResolvent b V s z u y) * φ y :=
      fun y ↦ by
        rw [leviResolvent_eq_add_integral hbV htu x y]
        ring
    dsimp only [Ψ_φ]
    simp_rw [heq_y]
    rw [integral_add hseed_φ_int hrem_φ_int]
    congr 1
    obtain ⟨A₁, _, hA₁, _, _, hseed1, _, _⟩ := exists_leviIter_gaussian_bound hbV
    have hm_s1 := measurable_leviSeed hbV.continuous_drift hbV.continuous_pot
    have hpair_int : ∀ y : EuclideanSpace ℝ ι,
        (∀ ⦃s : ℝ⦄, s ∈ Ioo t u →
          Integrable (fun z ↦ leviSeed b V t x s z * leviResolvent b V s z u y) ∧
          ‖∫ z, leviSeed b V t x s z * leviResolvent b V s z u y‖ ≤
            (A₁ * C_Φ * exp ((1 + C_Φ) * (u - t)) * TauCeti.heatKernel (u - t) (y - x)) *
              ((s - t) ^ (1 / 2 - 1 : ℝ) * (u - s) ^ (1 / 2 - 1 : ℝ) +
                (s - t) ^ (1 / 2 - 1 : ℝ) * (u - s) ^ (1 - 1 : ℝ))) ∧
        IntegrableOn (fun s ↦ ∫ z, leviSeed b V t x s z * leviResolvent b V s z u y) (Ioo t u) := by
      intro y
      have hinner : ∀ ⦃s : ℝ⦄, s ∈ Ioo t u →
          Integrable (fun z ↦ leviSeed b V t x s z * leviResolvent b V s z u y) ∧
          ‖∫ z, leviSeed b V t x s z * leviResolvent b V s z u y‖ ≤
            (A₁ * C_Φ * exp ((1 + C_Φ) * (u - t)) * TauCeti.heatKernel (u - t) (y - x)) *
              ((s - t) ^ (1 / 2 - 1 : ℝ) * (u - s) ^ (1 / 2 - 1 : ℝ) +
                (s - t) ^ (1 / 2 - 1 : ℝ) * (u - s) ^ (1 - 1 : ℝ)) := by
        intro s hs
        have hts_pos : 0 < s - t := sub_pos.mpr hs.1
        have hsu_pos : 0 < u - s := sub_pos.mpr hs.2
        set c_z : ℝ := A₁ * exp (s - t) * (s - t) ^ (-1 / 2 : ℝ) *
          (C_Φ * ((u - s) ^ (-1 / 2 : ℝ) + 1) * exp (C_Φ * (u - s)))
        have hz_dom := (integrable_heatKernel_mul_heatKernel hts_pos hsu_pos x y).const_mul c_z
        have hpt : ∀ z, ‖leviSeed b V t x s z * leviResolvent b V s z u y‖ ≤
            c_z * (TauCeti.heatKernel (s - t) (z - x) * TauCeti.heatKernel (u - s) (y - z)) := by
          intro z
          rw [Real.norm_eq_abs, abs_mul]
          have hK1_nn : 0 ≤ A₁ * exp (s - t) * (s - t) ^ (-1 / 2 : ℝ) *
              TauCeti.heatKernel (s - t) (z - x) :=
            mul_nonneg (by positivity) (TauCeti.heatKernel_pos hts_pos _).le
          refine (mul_le_mul (hseed1 hs.1 x z) (hΦ_bd hs.2 z y) (abs_nonneg _) hK1_nn).trans_eq ?_
          simp only [c_z]
          ring
        have hm1 : Measurable (fun z : EuclideanSpace ℝ ι ↦ ((t, x), (s, z))) :=
          measurable_const.prodMk (measurable_const.prodMk measurable_id)
        have hm2 : Measurable (fun z : EuclideanSpace ℝ ι ↦ ((s, z), (u, y))) :=
          (measurable_const.prodMk measurable_id).prodMk measurable_const
        refine ⟨hz_dom.mono' ((hm_s1.comp hm1).mul (hm_Φ.comp hm2)).aestronglyMeasurable
          (ae_of_all _ hpt), ?_⟩
        refine (norm_integral_le_of_norm_le hz_dom (ae_of_all _ hpt)).trans ?_
        rw [integral_const_mul, integral_heatKernel_mul_heatKernel hts_pos hsu_pos x y,
          show (s - t) + (u - s) = u - t by ring]
        have hexp_le : exp (s - t) * exp (C_Φ * (u - s)) ≤ exp ((1 + C_Φ) * (u - t)) := by
          rw [← exp_add]
          exact exp_le_exp.mpr (by nlinarith [hs.1, hs.2, hCΦ])
        have hr_eq : (s - t) ^ (1 / 2 - 1 : ℝ) * (u - s) ^ (1 / 2 - 1 : ℝ) +
            (s - t) ^ (1 / 2 - 1 : ℝ) * (u - s) ^ (1 - 1 : ℝ) =
            (s - t) ^ (-1 / 2 : ℝ) * ((u - s) ^ (-1 / 2 : ℝ) + 1) := by
          rw [sub_self, rpow_zero, show (1 / 2 - 1 : ℝ) = -1 / 2 by norm_num]
          ring
        rw [hr_eq]
        calc c_z * TauCeti.heatKernel (u - t) (y - x)
            = A₁ * C_Φ * (exp (s - t) * exp (C_Φ * (u - s))) *
                ((s - t) ^ (-1 / 2 : ℝ) * ((u - s) ^ (-1 / 2 : ℝ) + 1)) *
                TauCeti.heatKernel (u - t) (y - x) := by
              simp only [c_z]
              ring
          _ ≤ (A₁ * C_Φ * exp ((1 + C_Φ) * (u - t)) * TauCeti.heatKernel (u - t) (y - x)) *
                ((s - t) ^ (-1 / 2 : ℝ) * ((u - s) ^ (-1 / 2 : ℝ) + 1)) := by
              refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_le (by positivity))
                (by positivity)) (TauCeti.heatKernel_pos (sub_pos.mpr htu) _).le).trans_eq ?_
              ring
      refine ⟨hinner, ?_⟩
      have hm1 : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ ((t, x), p)) :=
        measurable_const.prodMk measurable_id
      have hm2 : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ (p, (u, y))) :=
        measurable_id.prodMk measurable_const
      have hsm := ((hm_s1.comp hm1).mul (hm_Φ.comp hm2)).stronglyMeasurable.integral_prod_right'
        (ν := volume)
      refine (((integrableOn_Ioo_sub_rpow_mul_sub_rpow htu
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)).add
        (integrableOn_Ioo_sub_rpow_mul_sub_rpow htu
          (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one)).const_mul
        (A₁ * C_Φ * exp ((1 + C_Φ) * (u - t)) * TauCeti.heatKernel (u - t) (y - x))).mono'
        hsm.aestronglyMeasurable
        (ae_restrict_mem measurableSet_Ioo |>.mono fun s hs ↦ (hinner hs).2)
    have hp1 : (fun y ↦
          (∫ s in Ioo t u, ∫ z, leviSeed b V t x s z * leviResolvent b V s z u y) * φ y) =
        fun y ↦ ∫ s in Ioo t u,
          (∫ z, leviSeed b V t x s z * leviResolvent b V s z u y) * φ y :=
      funext fun y ↦ (integral_mul_const (φ y) _).symm
    rw [hp1, MeasureTheory.integral_integral_swap]
    · refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hp2 : (fun y ↦
            (∫ z, leviSeed b V t x s z * leviResolvent b V s z u y) * φ y) =
          fun y ↦ ∫ z, (leviSeed b V t x s z * leviResolvent b V s z u y) * φ y :=
        funext fun y ↦ (integral_mul_const (φ y) _).symm
      rw [hp2, MeasureTheory.integral_integral_swap]
      · refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        have hp3 : (fun y ↦ (leviSeed b V t x s z * leviResolvent b V s z u y) * φ y) =
            fun y ↦ leviSeed b V t x s z * (leviResolvent b V s z u y * φ y) :=
          funext fun y ↦ by ring
        rw [hp3, integral_const_mul]
      · have hts_pos : 0 < s - t := sub_pos.mpr hs.1
        have hsu_pos : 0 < u - s := sub_pos.mpr hs.2
        have hm_yz : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
            (leviSeed b V t x s p.2 * leviResolvent b V s p.2 u p.1) * φ p.1) :=
          ((hm_s1.comp ((measurable_const (a := (t, x))).prodMk
            (measurable_const.prodMk measurable_snd))).mul
            (hm_Φ.comp ((measurable_const.prodMk measurable_snd).prodMk
              (measurable_const.prodMk measurable_fst)))).mul
            (hφ_cont.measurable.comp measurable_fst)
        refine (integrable_prod_iff hm_yz.aestronglyMeasurable).mpr ⟨?_, ?_⟩
        · exact ae_of_all _ fun y ↦ (((hpair_int y).1 hs).1).mul_const (φ y)
        · set c_yz : ℝ := M_φ * (A₁ * exp (s - t) * (s - t) ^ (-1 / 2 : ℝ) *
            (C_Φ * ((u - s) ^ (-1 / 2 : ℝ) + 1) * exp (C_Φ * (u - s))))
          have hy_dom := ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ ι)
            (sub_pos.mpr htu)).comp_sub_right x).const_mul c_yz
          refine hy_dom.mono'
            (hm_yz.norm.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable
            (ae_of_all _ fun y ↦ ?_)
          dsimp only [Function.uncurry_apply_pair]
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          have hz_dom := (integrable_heatKernel_mul_heatKernel hts_pos hsu_pos x y).const_mul c_yz
          refine (integral_mono_ae ((((hpair_int y).1 hs).1).mul_const (φ y)).norm hz_dom
            (ae_of_all _ fun z ↦ ?_)).trans_eq ?_
          · dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            have hK1_nn : 0 ≤ A₁ * exp (s - t) * (s - t) ^ (-1 / 2 : ℝ) *
                TauCeti.heatKernel (s - t) (z - x) :=
              mul_nonneg (by positivity) (TauCeti.heatKernel_pos hts_pos _).le
            have h12 := mul_le_mul (hseed1 hs.1 x z) (hΦ_bd hs.2 z y) (abs_nonneg _) hK1_nn
            have h12_nn : 0 ≤ (A₁ * exp (s - t) * (s - t) ^ (-1 / 2 : ℝ) *
                TauCeti.heatKernel (s - t) (z - x)) *
                (C_Φ * ((u - s) ^ (-1 / 2 : ℝ) + 1) * exp (C_Φ * (u - s)) *
                  TauCeti.heatKernel (u - s) (y - z)) :=
              mul_nonneg hK1_nn
                (mul_nonneg (by positivity) (TauCeti.heatKernel_pos hsu_pos _).le)
            refine (mul_le_mul h12 (hφ_bd y) (abs_nonneg _) h12_nn).trans_eq ?_
            simp only [c_yz]
            ring
          · rw [integral_const_mul, integral_heatKernel_mul_heatKernel hts_pos hsu_pos x y,
              show (s - t) + (u - s) = u - t by ring]
    · have hm_ys : StronglyMeasurable (fun p : EuclideanSpace ℝ ι × ℝ ↦
          (∫ z, leviSeed b V t x p.2 z * leviResolvent b V p.2 z u p.1) * φ p.1) := by
        have hm_in : Measurable
            (fun q : (EuclideanSpace ℝ ι × ℝ) × EuclideanSpace ℝ ι ↦
              leviSeed b V t x q.1.2 q.2 * leviResolvent b V q.1.2 q.2 u q.1.1) :=
          (hm_s1.comp ((measurable_const (a := (t, x))).prodMk
            (measurable_fst.snd.prodMk measurable_snd))).mul
            (hm_Φ.comp ((measurable_fst.snd.prodMk measurable_snd).prodMk
              (measurable_const.prodMk measurable_fst.fst)))
        exact (hm_in.stronglyMeasurable.integral_prod_right' (ν := volume)).mul
          (hφ_cont.measurable.comp measurable_fst).stronglyMeasurable
      refine (integrable_prod_iff hm_ys.aestronglyMeasurable).mpr ⟨?_, ?_⟩
      · exact ae_of_all _ fun y ↦ ((hpair_int y).2).mul_const (φ y)
      · have hi1 : Integrable (fun s : ℝ ↦ (s - t) ^ (1 / 2 - 1 : ℝ) * (u - s) ^ (1 / 2 - 1 : ℝ))
            (volume.restrict (Ioo t u)) :=
          integrableOn_Ioo_sub_rpow_mul_sub_rpow htu
            (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
        have hi2 : Integrable (fun s : ℝ ↦ (s - t) ^ (1 / 2 - 1 : ℝ) * (u - s) ^ (1 - 1 : ℝ))
            (volume.restrict (Ioo t u)) :=
          integrableOn_Ioo_sub_rpow_mul_sub_rpow htu
            (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
        set I_s : ℝ := ∫ s in Ioo t u,
          ((s - t) ^ (1 / 2 - 1 : ℝ) * (u - s) ^ (1 / 2 - 1 : ℝ) +
            (s - t) ^ (1 / 2 - 1 : ℝ) * (u - s) ^ (1 - 1 : ℝ))
        set c_y : ℝ := M_φ * (A₁ * C_Φ * exp ((1 + C_Φ) * (u - t))) * I_s
        have hy_dom := ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ ι)
          (sub_pos.mpr htu)).comp_sub_right x).const_mul c_y
        refine hy_dom.mono'
          (hm_ys.norm.integral_prod_right'
            (ν := volume.restrict (Ioo t u))).aestronglyMeasurable
          (ae_of_all _ fun y ↦ ?_)
        dsimp only [Function.uncurry_apply_pair]
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        set K_y : ℝ := M_φ * (A₁ * C_Φ * exp ((1 + C_Φ) * (u - t))) *
          TauCeti.heatKernel (u - t) (y - x)
        have hs_dom : Integrable (fun s : ℝ ↦ K_y *
            ((s - t) ^ (1 / 2 - 1 : ℝ) * (u - s) ^ (1 / 2 - 1 : ℝ) +
              (s - t) ^ (1 / 2 - 1 : ℝ) * (u - s) ^ (1 - 1 : ℝ)))
            (volume.restrict (Ioo t u)) :=
          (Integrable.add hi1 hi2).const_mul K_y
        refine (integral_mono_ae (((hpair_int y).2).mul_const (φ y)).norm hs_dom ?_).trans_eq ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hts_pos : 0 < s - t := sub_pos.mpr hs.1
          have hsu_pos : 0 < u - s := sub_pos.mpr hs.2
          have hpair_nn : 0 ≤ (A₁ * C_Φ * exp ((1 + C_Φ) * (u - t)) *
              TauCeti.heatKernel (u - t) (y - x)) *
              ((s - t) ^ (1 / 2 - 1 : ℝ) * (u - s) ^ (1 / 2 - 1 : ℝ) +
                (s - t) ^ (1 / 2 - 1 : ℝ) * (u - s) ^ (1 - 1 : ℝ)) :=
            mul_nonneg
              (mul_nonneg (by positivity) (TauCeti.heatKernel_pos (sub_pos.mpr htu) _).le)
              (by positivity)
          rw [norm_mul, Real.norm_eq_abs (φ y)]
          refine (mul_le_mul (((hpair_int y).1 hs).2) (hφ_bd y) (abs_nonneg _)
            hpair_nn).trans_eq ?_
          simp only [K_y]
          ring
        · rw [integral_const_mul]
          simp only [K_y, c_y, I_s]
          ring
  refine ⟨v_t, hd_u, hcd_u.contDiffAt, ?_⟩
  have hfderiv_u : fderiv ℝ (leviSemigroup b V u φ t) x (b t x) =
      fderiv ℝ (TauCeti.heatKernel ((u - t) / 2) ⋆ φ) x (b t x) +
        fderiv ℝ (fun z ↦ backwardDuhamel Ψ_φ t z u) x (b t x) := by
    rw [hu_eq_t, fderiv_add (hcd_K.differentiable (by norm_num) x)
      (hcd_W.differentiable (by norm_num) x), add_apply]
  have hval_u : leviSemigroup b V u φ t x =
      (TauCeti.heatKernel ((u - t) / 2) ⋆ φ) x + backwardDuhamel Ψ_φ t x u :=
    leviSemigroup_of_lt htu
  simp only [v_t]
  rw [hfderiv_u, hval_u]
  linarith [hfderiv_K, hduh_comb, hΨφ_eq]

/-! ### 3. Matrix-Laplacian and Tent-Function Comparison Helpers -/

/-- Coordinate Hessian representation of `(1 / 2) * Δ g x` with matrix `(1 / 2) • 1`. -/
theorem half_laplacian_eq_sum_fderiv_fderiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    (1 / 2 : ℝ) * Δ g x =
      ∑ i, ∑ j, ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)) i j *
        fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun ι ℝ),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply]
  simp [Matrix.one_apply, mul_ite, ite_mul]

/-- Nonnegativity of the quadratic form attached to `(1 / 2) • 1`. -/
theorem half_one_toQuadraticForm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ξ : EuclideanSpace ℝ ι) :
    0 ≤ ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).toQuadraticForm' ξ := by
  rw [Matrix.toQuadraticForm'_smul, smul_apply, Matrix.toQuadraticForm'_apply,
    Matrix.one_mulVec, smul_eq_mul]
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ i))

/-- Trace upper bound for `(1 / 2) • 1`. -/
theorem half_one_trace_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) :
    ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).trace ≤
      (Fintype.card ι : ℝ) * (1 + ‖x‖ ^ 2) := by
  rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  have hc : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  nlinarith [sq_nonneg ‖x‖, mul_nonneg hc (sq_nonneg ‖x‖)]

/-- Pointwise nonnegativity at `y₀` from nonnegativity of `∫ y, g y * φ y` against continuous
`[0, 1]`-valued test functions. -/
theorem nonneg_of_integral_mul_tent_nonneg {ι : Type*} [Fintype ι]
    {g : EuclideanSpace ℝ ι → ℝ} (hg_int : Integrable g)
    {y₀ : EuclideanSpace ℝ ι} (hg_cont : ContinuousAt g y₀)
    (htest : ∀ φ : EuclideanSpace ℝ ι → ℝ, Continuous φ → (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) →
      0 ≤ ∫ y, g y * φ y) :
    0 ≤ g y₀ := by
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.continuousAt_iff.mp hg_cont (-g y₀ / 2) (by linarith)
  let φ : EuclideanSpace ℝ ι → ℝ := fun y ↦ max 0 (1 - dist y y₀ / r)
  have hφ_cont : Continuous φ :=
    continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const r))
  have hφ_01 : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1 := fun y ↦ by
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    linarith [div_nonneg (dist_nonneg (x := y) (y := y₀)) hr_pos.le]
  have hge0 := htest φ hφ_cont hφ_01
  have hg_neg_r : ∀ y ∈ Metric.ball y₀ r, g y ≤ g y₀ / 2 := fun y hy ↦ by
    have hd := hr_ball hy
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hgφ_nonpos : ∀ y, g y * φ y ≤ 0 := fun y ↦ by
    by_cases hy : y ∈ Metric.ball y₀ r
    · exact mul_nonpos_of_nonpos_of_nonneg ((hg_neg_r y hy).trans (by linarith)) (hφ_01 y).1
    · have hge_r : r ≤ dist y y₀ := not_lt.mp (by simpa [Metric.mem_ball] using hy)
      have hφ0 : φ y = 0 := max_eq_left (by
        have h1 : 1 ≤ dist y y₀ / r := (le_div_iff₀ hr_pos).mpr (by linarith)
        linarith)
      rw [hφ0, mul_zero]
  have hB2_meas : MeasurableSet (Metric.ball y₀ (r / 2)) := measurableSet_ball
  have hgφ_int : Integrable (fun y ↦ g y * φ y) :=
    (hg_int.bdd_mul hφ_cont.aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (hφ_01 y).1]
      exact (hφ_01 y).2)).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hle_set : (∫ y, g y * φ y) ≤ ∫ y in Metric.ball y₀ (r / 2), g y * φ y := by
    rw [← integral_add_compl hB2_meas hgφ_int]
    have hcompl_le : (∫ y in (Metric.ball y₀ (r / 2))ᶜ, g y * φ y) ≤ 0 :=
      integral_nonpos hgφ_nonpos
    linarith
  have hset_le : (∫ y in Metric.ball y₀ (r / 2), g y * φ y) ≤
      (g y₀ / 4) * volume.real (Metric.ball y₀ (r / 2)) := by
    have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ ι ↦ g y₀ / 4)
        (Metric.ball y₀ (r / 2)) :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    refine (integral_mono_ae hgφ_int.integrableOn hconst_int ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem hB2_meas] with y hy
      have hy_r : y ∈ Metric.ball y₀ r := Metric.ball_subset_ball (by linarith) hy
      have hφ_half : (1 / 2 : ℝ) ≤ φ y := by
        refine le_trans ?_ (le_max_right _ _)
        have hd2 : dist y y₀ < r / 2 := hy
        have hdiv : dist y y₀ / r ≤ 1 / 2 := (div_le_iff₀ hr_pos).mpr (by linarith)
        linarith
      have hgy := hg_neg_r y hy_r
      nlinarith [(hφ_01 y).1]
    · simp [smul_eq_mul, mul_comm]
  have hvol_pos : 0 < volume.real (Metric.ball y₀ (r / 2)) :=
    ENNReal.toReal_pos (measure_ball_pos volume y₀ (half_pos hr_pos)).ne' measure_ball_lt_top.ne
  have hprod_neg : (g y₀ / 4) * volume.real (Metric.ball y₀ (r / 2)) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hvol_pos
  linarith

/-- Right-multiplication integrability `Integrable (fun y ↦ g y * φ y)` for bounded continuous
`φ`. -/
theorem integrable_mul_of_continuous_of_abs_le {ι : Type*} [Fintype ι]
    {g φ : EuclideanSpace ℝ ι → ℝ} (hg : Integrable g) (hφ : Continuous φ)
    {M : ℝ} (hbd : ∀ y, |φ y| ≤ M) :
    Integrable (fun y ↦ g y * φ y) :=
  (hg.bdd_mul hφ.aestronglyMeasurable (ae_of_all _ fun y ↦ by
    rw [Real.norm_eq_abs]
    exact hbd y)).congr (ae_of_all _ fun _ ↦ mul_comm _ _)

end TauCeti.PDE
