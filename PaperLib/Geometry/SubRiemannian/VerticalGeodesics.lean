module

public import PaperLib.Geometry.Metric.HopfRinow
public import PaperLib.Geometry.SubRiemannian.HeisenbergMetric

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Fourier.Wirtinger
import TauCeti.MeasureTheory.Function.LocallyIntegrable

import all TauCeti.Geometry.Manifold.Riemannian.Nil.Basic

/-!
# Exact Vertical Sub-Riemannian Distance and Circular Spiral Geodesics on `Nil`

Exact Carnot–Carathéodory distance along the vertical center of Thurston's model space
`TauCeti.Nil`, explicit $S^1$-families of horizontal circular spiral geodesics joining vertically
aligned points, infinite multiplicity of vertical geodesics and metric midpoints, and local
failure of midpoint uniqueness in every metric ball of `TauCeti.Nil.WithSubRiemannianMetric`.

## Main declarations

- `TauCeti.Nil.sqrt_four_pi_mul_abs_le_subRiemannianEDist_one_mk_zero_zero`: sharp isoperimetric
  vertical lower bound `√(4 * π * |z|) ≤ d_CC(1, mk 0 0 z)` via `TauCeti.Analysis.Fourier.Wirtinger`
  applied to regularized arc-length reparametrizations of horizontal `C¹` loops.
- `TauCeti.Nil.verticalSpiralFromOne`, `TauCeti.Nil.contMDiff_verticalSpiralFromOne`,
  `TauCeti.Nil.isHorizontalCurve_verticalSpiralFromOne`,
  `TauCeti.Nil.pathELength_verticalSpiralFromOne`,
  `TauCeti.Nil.balancedZ_toHeisenberg_verticalSpiralFromOne`: smooth horizontal circular spirals
  starting at `1` with constant horizontal speed `√(4 * π * |z|)` and their balanced Heisenberg
  vertical coordinate formula.
- `TauCeti.Nil.subRiemannianEDist_one_mk_zero_zero`, `TauCeti.Nil.subRiemannianEDist_mk_vertical`,
  `TauCeti.Nil.dist_toSubRiemannian_one_mk_zero_zero`,
  `TauCeti.Nil.dist_toSubRiemannian_mk_vertical`: exact vertical Carnot–Carathéodory distance
  `d_CC((x₀, y₀, z₁), (x₀, y₀, z₂)) = √(4 * π * |z₂ - z₁|)`.
- `TauCeti.Nil.verticalSpiral`, `TauCeti.Nil.isGeodesicSegment_verticalSpiral`,
  `TauCeti.Nil.isMetricMidpoint_verticalSpiral_half`, `TauCeti.Nil.injOn_verticalSpiral_half`,
  `TauCeti.Nil.infinite_vertical_metricMidpoints`, `TauCeti.Nil.infinite_vertical_geodesicSegments`,
  `TauCeti.Nil.infinite_restrict_vertical_geodesicSegments`: left-translated horizontal spiral
  geodesics and infinitely many distinct geodesic segments and metric midpoints for every vertical
  pair with `z₁ ≠ z₂`.
- `TauCeti.Nil.exists_ne_isMetricMidpoint_mem_ball`,
  `TauCeti.Nil.exists_ne_isMetricMidpoint_mem_closedBall`,
  `TauCeti.Nil.vertical_metricMidpoints_eq_singleton_self`: local failure of midpoint uniqueness
  in every open and closed ball of `Nil.WithSubRiemannianMetric`, contrasted with degenerate
  midpoint uniqueness when `z₁ = z₂`.
-/

@[expose] public section

open Bundle Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

noncomputable section

namespace TauCeti.Nil

section VerticalIsoperimetricLowerBound

private lemma tangentSpaceCastModel_mfderiv_toProd_symm_apply (r : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) r) :
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toProd.symm r)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) toProd.symm r v) =
      NormedSpace.fromTangentSpace r v :=
  congrArg (fun L ↦ L v) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)).mfderiv_eq

private lemma tangentSpaceCastModel_curveVelocity_toProd_symm_comp {g : ℝ → ℝ × ℝ × ℝ}
    {w : ℝ × ℝ × ℝ} {t : ℝ} (hg : HasDerivAt g w t) :
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toProd.symm (g t))
      (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) (toProd.symm ∘ g) t) = w := by
  have hsymm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) toProd.symm (g t) := by
    rw [← coe_toProdDiffeomorph_symm]
    exact (toProdDiffeomorph.symm.mdifferentiable (by simp)) (g t)
  have hcast := congrArg (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toProd.symm (g t)))
    (hsymm.curveVelocity_comp_mfderiv hg)
  exact hcast.trans ((tangentSpaceCastModel_mfderiv_toProd_symm_apply (g t) _).trans
    (NormedSpace.fromTangentSpace_apply (g t) _))

private lemma deriv_toProd_comp {γ : ℝ → Nil} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ t) :
    deriv (toProd ∘ γ) t =
      tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)
        (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ t) := by
  have hp : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) toProd (γ t) := by
    rw [← coe_toProdDiffeomorph]; exact (toProdDiffeomorph.mdifferentiable (by simp)) (γ t)
  have hmap := TauCeti.Manifold.curveVelocityWithin_map hp uniqueDiffWithinAt_univ
    hγ.mdifferentiableWithinAt
  rw [TauCeti.Manifold.curveVelocityWithin_univ, TauCeti.Manifold.curveVelocityWithin_univ,
    TauCeti.Manifold.curveVelocity_eq_deriv, mfderiv_toProd_apply] at hmap
  exact (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) (toProd (γ t)) _).symm.trans
    ((congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (toProd (γ t))) hmap).trans
      (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) (toProd (γ t)) _))

private def symplecticLinear : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun w₁ w₂ : ℂ ↦ w₁.re * w₂.im - w₁.im * w₂.re)
    (fun w₁ w₂ w₃ ↦ by simp; ring)
    (fun c w₁ w₂ ↦ by simp; ring)
    (fun w₁ w₂ w₃ ↦ by simp; ring)
    (fun c w₁ w₂ ↦ by simp; ring)

private lemma norm_symplecticLinear_le (w₁ w₂ : ℂ) :
    ‖symplecticLinear w₁ w₂‖ ≤ 1 * ‖w₁‖ * ‖w₂‖ := by
  rw [one_mul, Real.norm_eq_abs]
  have hsq : (w₁.re * w₂.im - w₁.im * w₂.re) ^ 2 ≤ (‖w₁‖ * ‖w₂‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    nlinarith [sq_nonneg (w₁.re * w₂.re + w₁.im * w₂.im)]
  have hle := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (norm_nonneg w₁) (norm_nonneg w₂))] at hle

private def symplecticBilinear : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  symplecticLinear.mkContinuous₂ 1 norm_symplecticLinear_le

private lemma symplecticBilinear_apply (w₁ w₂ : ℂ) :
    symplecticBilinear w₁ w₂ = w₁.re * w₂.im - w₁.im * w₂.re := rfl

private lemma norm_symplecticBilinear_le_one : ‖symplecticBilinear‖ ≤ 1 :=
  symplecticLinear.mkContinuous₂_norm_le zero_le_one norm_symplecticLinear_le

private lemma exists_integral_orderIso {v : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hv : Continuous v)
    (hge : ∀ t, ε ≤ v t) :
    ∃ e : ℝ ≃o ℝ, (∀ t, e t = ∫ u in (0 : ℝ)..t, v u) ∧ (∀ t, HasDerivAt e (v t) t) ∧
      (∀ s, HasDerivAt e.symm (v (e.symm s))⁻¹ s) ∧ Continuous e.symm := by
  let S : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, v u
  have hS_deriv (t : ℝ) : HasDerivAt S (v t) t :=
    intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 t)
      (hv.stronglyMeasurableAtFilter volume (𝓝 t)) hv.continuousAt
  have hS_cont : Continuous S := continuous_iff_continuousAt.mpr fun t ↦ (hS_deriv t).continuousAt
  have hS_strict : StrictMono S := strictMono_of_deriv_pos fun t ↦ by
    rw [(hS_deriv t).deriv]; exact hε.trans_le (hge t)
  have hmono {a b : ℝ} (hab : a ≤ b) : ε * (b - a) ≤ ∫ u in a..b, v u := by
    calc ε * (b - a) = ∫ _ in a..b, ε := by simp [mul_comm]
      _ ≤ ∫ u in a..b, v u := intervalIntegral.integral_mono_on hab intervalIntegrable_const
          (hv.intervalIntegrable a b) fun u _ ↦ hge u
  have hS_surj : Function.Surjective S := fun y ↦ by
    let t₁ : ℝ := min 0 (y / ε) - 1; let t₂ : ℝ := max 0 (y / ε) + 1
    have ht₁ : t₁ ≤ 0 := by linarith [min_le_left 0 (y / ε)]
    have ht₂ : 0 ≤ t₂ := by linarith [le_max_left 0 (y / ε)]
    have hSt₁ : S t₁ ≤ y := by
      have h1 : ε * (0 - t₁) ≤ ∫ u in t₁..0, v u := hmono ht₁
      have h2 : ε * t₁ ≤ y := by
        have h3 : ε * t₁ ≤ ε * (y / ε) :=
          mul_le_mul_of_nonneg_left (by linarith [min_le_right 0 (y / ε)]) hε.le
        rwa [mul_div_cancel₀ y hε.ne'] at h3
      rw [show S t₁ = -(∫ u in t₁..0, v u) from intervalIntegral.integral_symm t₁ 0]; linarith
    have hSt₂ : y ≤ S t₂ := by
      have h1 : ε * (t₂ - 0) ≤ S t₂ := hmono ht₂
      have h2 : y ≤ ε * t₂ := by
        have h3 : ε * (y / ε) ≤ ε * t₂ :=
          mul_le_mul_of_nonneg_left (by linarith [le_max_right 0 (y / ε)]) hε.le
        rwa [mul_div_cancel₀ y hε.ne'] at h3
      linarith
    obtain ⟨t, -, rfl⟩ := intermediate_value_Icc (ht₁.trans ht₂) hS_cont.continuousOn ⟨hSt₁, hSt₂⟩
    exact ⟨t, rfl⟩
  let e : ℝ ≃o ℝ := hS_strict.orderIsoOfSurjective S hS_surj
  have hτ_cont : Continuous e.symm := e.toHomeomorph.symm.continuous
  refine ⟨e, fun _ ↦ rfl, hS_deriv, fun s ↦ ?_, hτ_cont⟩
  exact (hS_deriv (e.symm s)).of_local_left_inverse hτ_cont.continuousAt
    (hε.trans_le (hge (e.symm s))).ne' (Eventually.of_forall e.apply_symm_apply)

private lemma isoperimetric_loop_bound {gx gy gz : ℝ → ℝ} {z L : ℝ}
    (hgx : ContDiff ℝ 1 gx) (hgy : ContDiff ℝ 1 gy) (hgz : ContDiff ℝ 1 gz)
    (hx0 : gx 0 = 0) (hy0 : gy 0 = 0) (hz0 : gz 0 = 0)
    (hx1 : gx 1 = 0) (hy1 : gy 1 = 0) (hz1 : gz 1 = z)
    (hhor : ∀ t, deriv gz t = gx t * deriv gy t) (hL : 0 ≤ L)
    (hlen : ∫ t in (0 : ℝ)..1, √(deriv gx t ^ 2 + deriv gy t ^ 2) ≤ L) :
    √(4 * Real.pi * |z|) ≤ L := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set vx : ℝ → ℝ := deriv gx; set vy : ℝ → ℝ := deriv gy; set vz : ℝ → ℝ := deriv gz
  have hvx_cont : Continuous vx := hgx.continuous_deriv le_rfl
  have hvy_cont : Continuous vy := hgy.continuous_deriv le_rfl
  have hvz_cont : Continuous vz := hgz.continuous_deriv le_rfl
  let vε : ℝ → ℝ := fun t ↦ √(vx t ^ 2 + vy t ^ 2 + ε ^ 2)
  have hvε_cont : Continuous vε := by dsimp [vε]; fun_prop
  have hvε_ge (t : ℝ) : ε ≤ vε t := le_of_sq_le_sq
    (by rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg (vx t), sq_nonneg (vy t)])
    (Real.sqrt_nonneg _)
  have hvε_pos (t : ℝ) : 0 < vε t := hε.trans_le (hvε_ge t)
  obtain ⟨e, he_eq, hS_deriv, hτ_deriv, hτ_cont⟩ := exists_integral_orderIso hε hvε_cont hvε_ge
  let τ : ℝ → ℝ := e.symm; let Lε : ℝ := e 1
  have hS0 : e 0 = 0 := by rw [he_eq, intervalIntegral.integral_same]
  have hLε_pos : 0 < Lε := by
    have h1 : ε ≤ ∫ u in (0 : ℝ)..1, vε u := by
      simpa using intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        intervalIntegrable_const (hvε_cont.intervalIntegrable 0 1) fun u _ ↦ hvε_ge u
    rw [show Lε = ∫ u in (0 : ℝ)..1, vε u from he_eq 1]; linarith
  have hLε_le : Lε ≤ L + ε := by
    have hpt (u : ℝ) : vε u ≤ √(vx u ^ 2 + vy u ^ 2) + ε := le_of_sq_le_sq
      (by rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (by positivity)]
          nlinarith [Real.sqrt_nonneg (vx u ^ 2 + vy u ^ 2)]) (by positivity)
    have hspd_cont : Continuous (fun u ↦ √(vx u ^ 2 + vy u ^ 2)) := by fun_prop
    calc Lε = ∫ u in (0 : ℝ)..1, vε u := he_eq 1
      _ ≤ ∫ u in (0 : ℝ)..1, (√(vx u ^ 2 + vy u ^ 2) + ε) :=
        intervalIntegral.integral_mono_on zero_le_one (hvε_cont.intervalIntegrable 0 1)
          ((hspd_cont.add continuous_const).intervalIntegrable 0 1) fun u _ ↦ hpt u
      _ = (∫ u in (0 : ℝ)..1, √(vx u ^ 2 + vy u ^ 2)) + ∫ _ in (0 : ℝ)..1, ε :=
        intervalIntegral.integral_add (hspd_cont.intervalIntegrable 0 1) intervalIntegrable_const
      _ ≤ L + ε := by
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]; linarith
  let f : ℝ → ℂ := fun s ↦ Complex.ofReal (gx (τ s)) + Complex.I * Complex.ofReal (gy (τ s))
  let f' : ℝ → ℂ := fun s ↦
    Complex.ofReal (vx (τ s) * (vε (τ s))⁻¹) + Complex.I * Complex.ofReal (vy (τ s) * (vε (τ s))⁻¹)
  have hf_deriv (s : ℝ) : HasDerivAt f (f' s) s :=
    ((hgx.differentiable one_ne_zero (τ s)).hasDerivAt.comp s (hτ_deriv s)).ofReal_comp.add
      (((hgy.differentiable one_ne_zero (τ s)).hasDerivAt.comp s
        (hτ_deriv s)).ofReal_comp.const_mul Complex.I)
  have hfab : f 0 = f Lε := by
    have hτ0 : τ 0 = 0 := by simpa [τ, hS0] using e.symm_apply_apply 0
    simp [f, hτ0, show τ Lε = 1 from e.symm_apply_apply 1, hx0, hy0, hx1, hy1]
  have hinv_cont : Continuous (fun s ↦ (vε (τ s))⁻¹) :=
    (hvε_cont.comp hτ_cont).inv₀ fun s ↦ (hvε_pos _).ne'
  have hf'_cont : Continuous f' := by
    dsimp [f']
    exact (Complex.continuous_ofReal.comp ((hvx_cont.comp hτ_cont).mul hinv_cont)).add
      (continuous_const.mul
        (Complex.continuous_ofReal.comp ((hvy_cont.comp hτ_cont).mul hinv_cont)))
  have hf'_memLp : MemLp f' 2 (volume.restrict (Ioc 0 Lε)) :=
    (hf'_cont.continuousOn (s := Icc 0 Lε)).memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioc Ioc_subset_Icc_self 2
  have hwirt := ContinuousLinearMap.norm_integral_apply_apply_le symplecticBilinear hLε_pos
    (fun s _ ↦ hf_deriv s) hfab hf'_memLp
  have henergy_le : ∫ s in (0 : ℝ)..Lε, ‖f' s‖ ^ 2 ≤ Lε := by
    have hpt (s : ℝ) : ‖f' s‖ ^ 2 ≤ 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [f', Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
        Complex.mul_im, zero_mul, sub_zero, add_zero, one_mul, zero_add]
      have hrew : vx (τ s) * (vε (τ s))⁻¹ * (vx (τ s) * (vε (τ s))⁻¹) +
          vy (τ s) * (vε (τ s))⁻¹ * (vy (τ s) * (vε (τ s))⁻¹) =
          (vx (τ s) ^ 2 + vy (τ s) ^ 2) / vε (τ s) ^ 2 := by ring
      rw [hrew, div_le_one (sq_pos_of_pos (hvε_pos (τ s))), Real.sq_sqrt (by positivity)]
      linarith [sq_nonneg ε]
    simpa using intervalIntegral.integral_mono_on (μ := volume) hLε_pos.le
      ((hf'_cont.norm.pow 2).intervalIntegrable 0 Lε) intervalIntegrable_const fun s _ ↦ hpt s
  have hcov : ∫ s in (0 : ℝ)..Lε, symplecticBilinear (f s) (f' s) = 2 * z := by
    have hcont_g : Continuous (fun s ↦ symplecticBilinear (f s) (f' s)) := by
      have : Continuous f := (Complex.continuous_ofReal.comp (hgx.continuous.comp hτ_cont)).add
        (continuous_const.mul (Complex.continuous_ofReal.comp (hgy.continuous.comp hτ_cont)))
      exact (symplecticBilinear.isBoundedBilinearMap.continuous).comp (this.prodMk hf'_cont)
    have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
      (fun t _ ↦ hS_deriv t) hvε_cont.continuousOn hcont_g
    rw [hS0] at hsub; rw [← hsub]
    have hsimp : (fun t ↦ ((fun s ↦ symplecticBilinear (f s) (f' s)) ∘ e) t * vε t) =
        fun t ↦ 2 * vz t - (vx t * gy t + gx t * vy t) := by
      funext t; dsimp only [Function.comp_apply]
      rw [symplecticBilinear_apply]; simp only [f, f', Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
        Complex.mul_im, zero_mul, sub_zero, add_zero, one_mul, zero_add]
      rw [show τ (e t) = t from e.symm_apply_apply t, hhor t]
      have hne : vε t ≠ 0 := (hvε_pos t).ne'; field_simp; ring
    rw [hsimp]
    have hF_deriv (t : ℝ) : HasDerivAt (fun u ↦ 2 * gz u - gx u * gy u)
        (2 * vz t - (vx t * gy t + gx t * vy t)) t :=
      ((hgz.differentiable one_ne_zero t).hasDerivAt.const_mul 2).sub
        ((hgx.differentiable one_ne_zero t).hasDerivAt.mul
          (hgy.differentiable one_ne_zero t).hasDerivAt)
    have hcont_rhs : Continuous (fun t ↦ 2 * vz t - (vx t * gy t + gx t * vy t)) := by
      have := hgx.continuous; have := hgy.continuous; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_deriv t)
      (hcont_rhs.intervalIntegrable 0 1), hx0, hy0, hz0, hx1, hy1, hz1]; ring
  rw [hcov, Real.norm_eq_abs, abs_mul, abs_two, sub_zero] at hwirt
  have hpi : 0 < Real.pi := Real.pi_pos
  have henergy_nn : 0 ≤ ∫ s in (0 : ℝ)..Lε, ‖f' s‖ ^ 2 :=
    intervalIntegral.integral_nonneg hLε_pos.le fun _ _ ↦ sq_nonneg _
  have h2z_le : 2 * |z| ≤ Lε ^ 2 / (2 * Real.pi) := calc
    2 * |z| ≤ ‖symplecticBilinear‖ * (Lε / (2 * Real.pi)) * ∫ s in (0 : ℝ)..Lε, ‖f' s‖ ^ 2 := hwirt
    _ ≤ 1 * (Lε / (2 * Real.pi)) * Lε := by gcongr; exact norm_symplecticBilinear_le_one
    _ = Lε ^ 2 / (2 * Real.pi) := by ring
  have h4pi : 4 * Real.pi * |z| ≤ (L + ε) ^ 2 :=
    (by linarith [(le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp h2z_le] :
      4 * Real.pi * |z| ≤ Lε ^ 2).trans (pow_le_pow_left₀ hLε_pos.le hLε_le 2)
  exact (Real.sqrt_le_sqrt h4pi).trans_eq (Real.sqrt_sq (by linarith))

/-- **Sharp vertical isoperimetric lower bound on `Nil`**: for every `z : ℝ`, the
Carnot–Carathéodory distance from `1` to `mk 0 0 z` is at least `√(4 * π * |z|)`. -/
theorem sqrt_four_pi_mul_abs_le_subRiemannianEDist_one_mk_zero_zero (z : ℝ) :
    ENNReal.ofReal √(4 * Real.pi * |z|) ≤ subRiemannianEDist 1 (mk 0 0 z) := by
  refine le_of_forall_gt fun b hb ↦ ?_
  obtain ⟨r, hlt_r, hr_b⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  obtain ⟨η, h0, h1, hη, hhor, hlen, -⟩ :=
    Manifold.exists_isHorizontalCurve_lt_of_carnotCaratheodoryEDist_lt hlt_r
  let g : ℝ → ℝ × ℝ × ℝ := toProd ∘ η
  have hp_s : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 toProd := by
    rw [← coe_toProdDiffeomorph]; exact toProdDiffeomorph.contMDiff.of_le (by simp)
  have hg_c1 : ContDiff ℝ 1 g := (hp_s.comp hη).contDiff
  have hgx : ContDiff ℝ 1 (fun t ↦ (g t).1) := contDiff_fst.comp hg_c1
  have hgy : ContDiff ℝ 1 (fun t ↦ (g t).2.1) := contDiff_fst.comp (contDiff_snd.comp hg_c1)
  have hgz : ContDiff ℝ 1 (fun t ↦ (g t).2.2) := contDiff_snd.comp (contDiff_snd.comp hg_c1)
  have hηd : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) η := hη.mdifferentiable one_ne_zero
  have hderiv_g (t : ℝ) : deriv g t =
      (deriv (fun u ↦ (g u).1) t, deriv (fun u ↦ (g u).2.1) t, deriv (fun u ↦ (g u).2.2) t) :=
    ((hgx.differentiable one_ne_zero t).hasDerivAt.prodMk
      ((hgy.differentiable one_ne_zero t).hasDerivAt.prodMk
        (hgz.differentiable one_ne_zero t).hasDerivAt)).deriv
  have hhor_eq (t : ℝ) : deriv (fun u ↦ (g u).2.2) t = (g t).1 * deriv (fun u ↦ (g u).2.1) t := by
    have hm := mem_horizontalDistribution_iff.mp
      (Manifold.isHorizontalCurve_iff_curveVelocity.mp hhor t)
    rw [← deriv_toProd_comp (hηd t)] at hm
    change (deriv g t).2.2 = (η t).x * (deriv g t).2.1 at hm; rwa [hderiv_g t] at hm
  let spd : ℝ → ℝ := fun t ↦ √(deriv (fun u ↦ (g u).1) t ^ 2 + deriv (fun u ↦ (g u).2.1) t ^ 2)
  have hspd_cont : Continuous spd := by
    have := hgx.continuous_deriv le_rfl; have := hgy.continuous_deriv le_rfl; dsimp [spd]; fun_prop
  have hspd_eq (t : ℝ) : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) η t 1‖ = spd t := by
    change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) η t (1 : ℝ)‖ = spd t
    rw [← TauCeti.Manifold.curveVelocity_apply,
      norm_of_mem_horizontalDistribution (Manifold.isHorizontalCurve_iff_curveVelocity.mp hhor t),
      ← deriv_toProd_comp (hηd t)]
    change √((deriv g t).1 ^ 2 + (deriv g t).2.1 ^ 2) = spd t; rw [hderiv_g t]
  have hint_spd : ∫ t in (0 : ℝ)..1, spd t ≤ (r : ℝ) := by
    have h_ofReal : ENNReal.ofReal (∫ t in (0 : ℝ)..1, spd t) =
        Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) η 0 1 := by
      rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc,
        ofReal_integral_eq_lintegral_ofReal hspd_cont.integrableOn_Icc
          (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _),
        Manifold.pathELength_eq_lintegral_mfderiv_Icc]
      exact lintegral_congr fun t ↦ by rw [← hspd_eq t, ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal_iff r.coe_nonneg).mp
      (h_ofReal.trans_le (hlen.le.trans_eq ENNReal.ofReal_coe_nnreal.symm))
  have hbound := isoperimetric_loop_bound (z := z) hgx hgy hgz
    (by simp [g, h0]) (by simp [g, h0]) (by simp [g, h0])
    (by simp [g, h1]) (by simp [g, h1]) (by simp [g, h1]) hhor_eq r.coe_nonneg hint_spd
  exact ((ENNReal.ofReal_le_ofReal hbound).trans_eq ENNReal.ofReal_coe_nnreal).trans_lt hr_b

end VerticalIsoperimetricLowerBound

section VerticalCircularSpirals

private def signDir (z : ℝ) : ℝ := if 0 ≤ z then 1 else -1

private lemma signDir_sq (z : ℝ) : signDir z ^ 2 = 1 := by unfold signDir; split_ifs <;> norm_num

private lemma signDir_mul_abs (z : ℝ) : signDir z * |z| = z := by
  unfold signDir; split_ifs with hz
  · rw [one_mul, abs_of_nonneg hz]
  · rw [abs_of_neg (lt_of_not_ge hz)]; ring

private lemma cos_add_signDir_two_pi (z θ : ℝ) :
    Real.cos (θ + signDir z * (2 * Real.pi)) = Real.cos θ := by
  unfold signDir; split_ifs
  · simp [Real.cos_add_two_pi]
  · rw [show θ + -1 * (2 * Real.pi) = θ - 2 * Real.pi by ring, Real.cos_sub_two_pi]

private lemma sin_add_signDir_two_pi (z θ : ℝ) :
    Real.sin (θ + signDir z * (2 * Real.pi)) = Real.sin θ := by
  unfold signDir; split_ifs
  · simp [Real.sin_add_two_pi]
  · rw [show θ + -1 * (2 * Real.pi) = θ - 2 * Real.pi by ring, Real.sin_sub_two_pi]

private lemma cos_add_signDir_pi (z θ : ℝ) :
    Real.cos (θ + signDir z * Real.pi) = -Real.cos θ := by
  unfold signDir; split_ifs
  · simp [Real.cos_add_pi]
  · rw [show θ + -1 * Real.pi = θ - Real.pi by ring, Real.cos_sub_pi]

private lemma sin_add_signDir_pi (z θ : ℝ) :
    Real.sin (θ + signDir z * Real.pi) = -Real.sin θ := by
  unfold signDir; split_ifs
  · simp [Real.sin_add_pi]
  · rw [show θ + -1 * Real.pi = θ - Real.pi by ring, Real.sin_sub_pi]

/-- Explicit smooth horizontal circular spiral in `TauCeti.Nil` starting at `1` and ending at
`mk 0 0 z` at `t = 1`, with initial planar direction angle `θ : ℝ` and constant horizontal speed
`√(4 * π * |z|)`. -/
def verticalSpiralFromOne (z θ t : ℝ) : Nil :=
  let r : ℝ := √(|z| / Real.pi)
  let σ : ℝ := if 0 ≤ z then 1 else -1
  mk (r * (Real.cos (2 * Real.pi * σ * t + θ) - Real.cos θ))
    (r * (Real.sin (2 * Real.pi * σ * t + θ) - Real.sin θ))
    (r ^ 2 * (Real.pi * σ * t +
      (Real.sin (4 * Real.pi * σ * t + 2 * θ) - Real.sin (2 * θ)) / 4 -
      Real.cos θ * (Real.sin (2 * Real.pi * σ * t + θ) - Real.sin θ)))

/-- Definitional unfolding of `TauCeti.Nil.verticalSpiralFromOne`. -/
lemma verticalSpiralFromOne_def (z θ t : ℝ) :
    verticalSpiralFromOne z θ t =
      let r : ℝ := √(|z| / Real.pi)
      let σ : ℝ := if 0 ≤ z then 1 else -1
      mk (r * (Real.cos (2 * Real.pi * σ * t + θ) - Real.cos θ))
        (r * (Real.sin (2 * Real.pi * σ * t + θ) - Real.sin θ))
        (r ^ 2 * (Real.pi * σ * t +
          (Real.sin (4 * Real.pi * σ * t + 2 * θ) - Real.sin (2 * θ)) / 4 -
          Real.cos θ * (Real.sin (2 * Real.pi * σ * t + θ) - Real.sin θ))) := rfl

/-- First coordinate of `Nil.verticalSpiralFromOne`. -/
@[simp, grind =] lemma x_verticalSpiralFromOne (z θ t : ℝ) :
    (verticalSpiralFromOne z θ t).x =
      √(|z| / Real.pi) * (Real.cos (2 * Real.pi * (if 0 ≤ z then (1 : ℝ) else -1) * t + θ) -
        Real.cos θ) := by simp [verticalSpiralFromOne]

/-- Second coordinate of `Nil.verticalSpiralFromOne`. -/
@[simp, grind =] lemma y_verticalSpiralFromOne (z θ t : ℝ) :
    (verticalSpiralFromOne z θ t).y =
      √(|z| / Real.pi) * (Real.sin (2 * Real.pi * (if 0 ≤ z then (1 : ℝ) else -1) * t + θ) -
        Real.sin θ) := by simp [verticalSpiralFromOne]

/-- Third coordinate of `Nil.verticalSpiralFromOne`. -/
@[simp, grind =] lemma z_verticalSpiralFromOne (z θ t : ℝ) :
    (verticalSpiralFromOne z θ t).z =
      √(|z| / Real.pi) ^ 2 *
        (Real.pi * (if 0 ≤ z then (1 : ℝ) else -1) * t +
          (Real.sin (4 * Real.pi * (if 0 ≤ z then (1 : ℝ) else -1) * t + 2 * θ) -
            Real.sin (2 * θ)) / 4 -
          Real.cos θ * (Real.sin (2 * Real.pi * (if 0 ≤ z then (1 : ℝ) else -1) * t + θ) -
            Real.sin θ)) := by simp [verticalSpiralFromOne]

/-- For `z = 0`, `Nil.verticalSpiralFromOne 0 θ` is the constant curve at `1`. -/
@[simp] lemma verticalSpiralFromOne_zero_param (θ t : ℝ) : verticalSpiralFromOne 0 θ t = 1 := by
  ext <;> simp

/-- `Nil.verticalSpiralFromOne z θ` starts at `1` at `t = 0`. -/
@[simp] lemma verticalSpiralFromOne_apply_zero (z θ : ℝ) : verticalSpiralFromOne z θ 0 = 1 := by
  ext <;> simp

/-- `Nil.verticalSpiralFromOne z θ` arrives at `mk 0 0 z` at `t = 1`. -/
@[simp] lemma verticalSpiralFromOne_apply_one (z θ : ℝ) :
    verticalSpiralFromOne z θ 1 = mk 0 0 z := by
  have hc : Real.cos (2 * Real.pi * signDir z * 1 + θ) = Real.cos θ := by
    rw [show 2 * Real.pi * signDir z * 1 + θ = θ + signDir z * (2 * Real.pi) by ring,
      cos_add_signDir_two_pi]
  have hs : Real.sin (2 * Real.pi * signDir z * 1 + θ) = Real.sin θ := by
    rw [show 2 * Real.pi * signDir z * 1 + θ = θ + signDir z * (2 * Real.pi) by ring,
      sin_add_signDir_two_pi]
  have hs4 : Real.sin (4 * Real.pi * signDir z * 1 + 2 * θ) = Real.sin (2 * θ) := by
    rw [show 4 * Real.pi * signDir z * 1 + 2 * θ =
        (2 * θ + signDir z * (2 * Real.pi)) + signDir z * (2 * Real.pi) by ring,
      sin_add_signDir_two_pi, sin_add_signDir_two_pi]
  ext
  · change √(|z| / Real.pi) * (Real.cos (2 * Real.pi * signDir z * 1 + θ) - Real.cos θ) = 0
    rw [hc, sub_self, mul_zero]
  · change √(|z| / Real.pi) * (Real.sin (2 * Real.pi * signDir z * 1 + θ) - Real.sin θ) = 0
    rw [hs, sub_self, mul_zero]
  · change √(|z| / Real.pi) ^ 2 * (Real.pi * signDir z * 1 +
      (Real.sin (4 * Real.pi * signDir z * 1 + 2 * θ) - Real.sin (2 * θ)) / 4 -
      Real.cos θ * (Real.sin (2 * Real.pi * signDir z * 1 + θ) - Real.sin θ)) = z
    rw [hs4, hs, sub_self, sub_self, zero_div, add_zero, mul_zero, sub_zero, mul_one,
      Real.sq_sqrt (div_nonneg (abs_nonneg z) Real.pi_pos.le)]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    calc |z| / Real.pi * (Real.pi * signDir z) = signDir z * |z| := by field_simp
      _ = z := signDir_mul_abs z

/-- First coordinate of `Nil.verticalSpiralFromOne z θ` at `t = 1 / 2`. -/
lemma x_verticalSpiralFromOne_half (z θ : ℝ) :
    (verticalSpiralFromOne z θ (1 / 2)).x = -2 * √(|z| / Real.pi) * Real.cos θ := by
  change √(|z| / Real.pi) * (Real.cos (2 * Real.pi * signDir z * (1 / 2) + θ) - Real.cos θ) = _
  rw [show 2 * Real.pi * signDir z * (1 / 2) + θ = θ + signDir z * Real.pi by ring,
    cos_add_signDir_pi]; ring

/-- Second coordinate of `Nil.verticalSpiralFromOne z θ` at `t = 1 / 2`. -/
lemma y_verticalSpiralFromOne_half (z θ : ℝ) :
    (verticalSpiralFromOne z θ (1 / 2)).y = -2 * √(|z| / Real.pi) * Real.sin θ := by
  change √(|z| / Real.pi) * (Real.sin (2 * Real.pi * signDir z * (1 / 2) + θ) - Real.sin θ) = _
  rw [show 2 * Real.pi * signDir z * (1 / 2) + θ = θ + signDir z * Real.pi by ring,
    sin_add_signDir_pi]; ring

/-- Third coordinate of `Nil.verticalSpiralFromOne z θ` at `t = 1 / 2`. -/
lemma z_verticalSpiralFromOne_half (z θ : ℝ) :
    (verticalSpiralFromOne z θ (1 / 2)).z =
      z / 2 + 2 * (|z| / Real.pi) * Real.cos θ * Real.sin θ := by
  change √(|z| / Real.pi) ^ 2 * (Real.pi * signDir z * (1 / 2) +
    (Real.sin (4 * Real.pi * signDir z * (1 / 2) + 2 * θ) - Real.sin (2 * θ)) / 4 -
    Real.cos θ * (Real.sin (2 * Real.pi * signDir z * (1 / 2) + θ) - Real.sin θ)) = _
  rw [show 4 * Real.pi * signDir z * (1 / 2) + 2 * θ = 2 * θ + signDir z * (2 * Real.pi) by ring,
    show 2 * Real.pi * signDir z * (1 / 2) + θ = θ + signDir z * Real.pi by ring,
    sin_add_signDir_two_pi, sin_add_signDir_pi, sub_self, zero_div, add_zero,
    Real.sq_sqrt (div_nonneg (abs_nonneg z) Real.pi_pos.le)]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hz : signDir z * |z| = z := signDir_mul_abs z
  field_simp; linear_combination Real.pi * hz

/-- Balanced Heisenberg vertical coordinate `ζ = z - x y / 2` along `Nil.verticalSpiralFromOne`:
independent of the angle `θ`, it equals `(z / (2 * π)) * (2 * π * t - sin (2 * π * t))`. -/
theorem balancedZ_toHeisenberg_verticalSpiralFromOne (z θ t : ℝ) :
    HeisenbergGroup.balancedZ (toHeisenberg (verticalSpiralFromOne z θ t)) =
      z / (2 * Real.pi) * (2 * Real.pi * t - Real.sin (2 * Real.pi * t)) := by
  rw [HeisenbergGroup.balancedZ_def, z_toHeisenberg, x_toHeisenberg, y_toHeisenberg]
  set r : ℝ := √(|z| / Real.pi); set α : ℝ := 2 * Real.pi * signDir z * t + θ
  have hr2 : r ^ 2 = |z| / Real.pi := Real.sq_sqrt (div_nonneg (abs_nonneg z) Real.pi_pos.le)
  have hsin_diff : Real.sin α * Real.cos θ - Real.cos α * Real.sin θ =
      signDir z * Real.sin (2 * Real.pi * t) := by
    rw [← Real.sin_sub, show α - θ = 2 * Real.pi * signDir z * t by dsimp [α]; ring]
    unfold signDir; split_ifs
    · simp
    · rw [show 2 * Real.pi * -1 * t = -(2 * Real.pi * t) by ring, Real.sin_neg]; ring
  change r ^ 2 * (Real.pi * signDir z * t +
      (Real.sin (4 * Real.pi * signDir z * t + 2 * θ) - Real.sin (2 * θ)) / 4 -
      Real.cos θ * (Real.sin α - Real.sin θ)) -
    r * (Real.cos α - Real.cos θ) * (r * (Real.sin α - Real.sin θ)) / 2 = _
  rw [show 4 * Real.pi * signDir z * t + 2 * θ = 2 * α by dsimp [α]; ring,
    Real.sin_two_mul α, Real.sin_two_mul θ,
    show r ^ 2 * (Real.pi * signDir z * t +
        (2 * Real.sin α * Real.cos α - 2 * Real.sin θ * Real.cos θ) / 4 -
        Real.cos θ * (Real.sin α - Real.sin θ)) -
      r * (Real.cos α - Real.cos θ) * (r * (Real.sin α - Real.sin θ)) / 2 =
      r ^ 2 * (Real.pi * signDir z * t -
        (Real.sin α * Real.cos θ - Real.cos α * Real.sin θ) / 2) by ring,
    hsin_diff, hr2]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hz : signDir z * |z| = z := signDir_mul_abs z
  field_simp; linear_combination (2 * Real.pi * t - Real.sin (Real.pi * t * 2)) * hz

private lemma hasDerivAt_toProd_verticalSpiralFromOne (z θ t : ℝ) :
    let r : ℝ := √(|z| / Real.pi); let σ : ℝ := signDir z; let α : ℝ := 2 * Real.pi * σ * t + θ
    HasDerivAt (toProd ∘ verticalSpiralFromOne z θ)
      (-2 * Real.pi * σ * r * Real.sin α, 2 * Real.pi * σ * r * Real.cos α,
        r * (Real.cos α - Real.cos θ) * (2 * Real.pi * σ * r * Real.cos α)) t := by
  intro r σ α
  have hα : HasDerivAt (fun u ↦ 2 * Real.pi * σ * u + θ) (2 * Real.pi * σ) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi * σ)).add_const θ
  have h2α : HasDerivAt (fun u ↦ 4 * Real.pi * σ * u + 2 * θ) (4 * Real.pi * σ) t := by
    simpa using ((hasDerivAt_id t).const_mul (4 * Real.pi * σ)).add_const (2 * θ)
  have hx : HasDerivAt (fun u ↦ (verticalSpiralFromOne z θ u).x)
      (-2 * Real.pi * σ * r * Real.sin α) t :=
    ((hα.cos.sub_const (Real.cos θ)).const_mul r).congr_deriv (by ring)
  have hy : HasDerivAt (fun u ↦ (verticalSpiralFromOne z θ u).y)
      (2 * Real.pi * σ * r * Real.cos α) t :=
    ((hα.sin.sub_const (Real.sin θ)).const_mul r).congr_deriv (by ring)
  have hz : HasDerivAt (fun u ↦ (verticalSpiralFromOne z θ u).z)
      (r * (Real.cos α - Real.cos θ) * (2 * Real.pi * σ * r * Real.cos α)) t := by
    have ht1 : HasDerivAt (fun u ↦ Real.pi * σ * u) (Real.pi * σ) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.pi * σ)
    have ht2 : HasDerivAt
        (fun u ↦ (Real.sin (4 * Real.pi * σ * u + 2 * θ) - Real.sin (2 * θ)) / 4)
        (Real.pi * σ * Real.cos (2 * α)) t :=
      ((h2α.sin.sub_const (Real.sin (2 * θ))).div_const 4).congr_deriv (by
        rw [show 4 * Real.pi * σ * t + 2 * θ = 2 * α by dsimp [α]; ring]; ring)
    have ht3 : HasDerivAt
        (fun u ↦ Real.cos θ * (Real.sin (2 * Real.pi * σ * u + θ) - Real.sin θ))
        (2 * Real.pi * σ * Real.cos θ * Real.cos α) t :=
      ((hα.sin.sub_const (Real.sin θ)).const_mul (Real.cos θ)).congr_deriv (by ring)
    exact (((ht1.add ht2).sub ht3).const_mul (r ^ 2)).congr_deriv (by rw [Real.cos_two_mul]; ring)
  exact hx.prodMk (hy.prodMk hz)

/-- Every horizontal circular spiral `Nil.verticalSpiralFromOne z θ` is `C^n` smooth (`n : ℕ∞ω`). -/
theorem contMDiff_verticalSpiralFromOne {n : ℕ∞ω} (z θ : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) n (verticalSpiralFromOne z θ) :=
  (show ContDiff ℝ n (toProd ∘ verticalSpiralFromOne z θ) by
    change ContDiff ℝ n fun t : ℝ ↦
      ((verticalSpiralFromOne z θ t).x, (verticalSpiralFromOne z θ t).y,
        (verticalSpiralFromOne z θ t).z)
    simp only [x_verticalSpiralFromOne, y_verticalSpiralFromOne, z_verticalSpiralFromOne]
    fun_prop).contMDiff

/-- Every circular spiral `Nil.verticalSpiralFromOne z θ` is globally horizontal for
`Nil.horizontalDistribution`. -/
theorem isHorizontalCurve_verticalSpiralFromOne (z θ : ℝ) :
    Manifold.IsHorizontalCurve 𝓘(ℝ, ℝ × ℝ × ℝ) horizontalDistribution
      (verticalSpiralFromOne z θ) :=
  Manifold.isHorizontalCurve_iff_curveVelocity.mpr fun t ↦ by
    rw [mem_horizontalDistribution_iff]
    have hvel := tangentSpaceCastModel_curveVelocity_toProd_symm_comp
      (hasDerivAt_toProd_verticalSpiralFromOne z θ t)
    change tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (verticalSpiralFromOne z θ t)
        (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) (verticalSpiralFromOne z θ) t) = _ at hvel
    rw [hvel]; rfl

private lemma norm_mfderiv_verticalSpiralFromOne (z θ t : ℝ) :
    ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (verticalSpiralFromOne z θ) t 1‖ =
      √(4 * Real.pi * |z|) := by
  change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (verticalSpiralFromOne z θ) t (1 : ℝ)‖ = _
  rw [← TauCeti.Manifold.curveVelocity_apply,
    norm_of_mem_horizontalDistribution (Manifold.isHorizontalCurve_iff_curveVelocity.mp
      (isHorizontalCurve_verticalSpiralFromOne z θ) t)]
  have hvel := tangentSpaceCastModel_curveVelocity_toProd_symm_comp
    (hasDerivAt_toProd_verticalSpiralFromOne z θ t)
  change tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (verticalSpiralFromOne z θ t)
      (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) (verticalSpiralFromOne z θ) t) = _ at hvel
  rw [hvel]; dsimp only; congr 1
  set α : ℝ := 2 * Real.pi * signDir z * t + θ
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  calc (-2 * Real.pi * signDir z * √(|z| / Real.pi) * Real.sin α) ^ 2 +
        (2 * Real.pi * signDir z * √(|z| / Real.pi) * Real.cos α) ^ 2
      = 4 * Real.pi ^ 2 * signDir z ^ 2 * √(|z| / Real.pi) ^ 2 *
          (Real.sin α ^ 2 + Real.cos α ^ 2) := by ring
    _ = 4 * Real.pi * |z| := by
        rw [signDir_sq, Real.sq_sqrt (div_nonneg (abs_nonneg z) Real.pi_pos.le),
          Real.sin_sq_add_cos_sq]; field_simp

/-- Exact sub-Riemannian path length of `Nil.verticalSpiralFromOne z θ` on `[s, t]`:
`ENNReal.ofReal ((t - s) * √(4 * π * |z|))`. -/
theorem pathELength_verticalSpiralFromOne (z θ s t : ℝ) :
    Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) (verticalSpiralFromOne z θ) s t =
      ENNReal.ofReal ((t - s) * √(4 * Real.pi * |z|)) := by
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  simp_rw [← ofReal_norm, norm_mfderiv_verticalSpiralFromOne]
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_comm]

/-- Upper bound `subRiemannianEDist 1 (mk 0 0 z) ≤ ENNReal.ofReal √(4 * π * |z|)` via the circular
spiral `Nil.verticalSpiralFromOne z 0`. -/
theorem subRiemannianEDist_one_mk_zero_zero_le_sqrt_four_pi (z : ℝ) :
    subRiemannianEDist 1 (mk 0 0 z) ≤ ENNReal.ofReal √(4 * Real.pi * |z|) := by
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 (verticalSpiralFromOne z 0) :=
    contMDiff_verticalSpiralFromOne z 0
  rw [subRiemannianEDist_def, ← show Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ)
      (verticalSpiralFromOne z 0) 0 1 = ENNReal.ofReal √(4 * Real.pi * |z|) by
    simpa using pathELength_verticalSpiralFromOne z 0 0 1]
  exact Manifold.carnotCaratheodoryEDist_le_pathELength hγ.contMDiffOn
    ((isHorizontalCurve_verticalSpiralFromOne z 0).isHorizontalCurveOn
      (hγ.mdifferentiable one_ne_zero) (Icc 0 1))
    (verticalSpiralFromOne_apply_zero z 0) (verticalSpiralFromOne_apply_one z 0) zero_le_one

end VerticalCircularSpirals

section ExactVerticalDistance

/-- **Exact vertical Carnot–Carathéodory extended distance from `1`**:
`subRiemannianEDist 1 (mk 0 0 z) = ENNReal.ofReal √(4 * π * |z|)`. -/
theorem subRiemannianEDist_one_mk_zero_zero (z : ℝ) :
    subRiemannianEDist 1 (mk 0 0 z) = ENNReal.ofReal √(4 * Real.pi * |z|) :=
  le_antisymm (subRiemannianEDist_one_mk_zero_zero_le_sqrt_four_pi z)
    (sqrt_four_pi_mul_abs_le_subRiemannianEDist_one_mk_zero_zero z)

/-- **Exact vertical Carnot–Carathéodory extended distance between vertically aligned points**:
`subRiemannianEDist (mk x₀ y₀ z₁) (mk x₀ y₀ z₂) = ENNReal.ofReal √(4 * π * |z₂ - z₁|)`. -/
theorem subRiemannianEDist_mk_vertical (x₀ y₀ z₁ z₂ : ℝ) :
    subRiemannianEDist (mk x₀ y₀ z₁) (mk x₀ y₀ z₂) =
      ENNReal.ofReal √(4 * Real.pi * |z₂ - z₁|) := by
  rw [subRiemannianEDist_eq_one_inv_mul,
    show (mk x₀ y₀ z₁)⁻¹ * mk x₀ y₀ z₂ = mk 0 0 (z₂ - z₁) by ext <;> simp; ring,
    subRiemannianEDist_one_mk_zero_zero]

/-- Exact real-valued distance from `toSubRiemannian 1` to `toSubRiemannian (mk 0 0 z)` in
`Nil.WithSubRiemannianMetric`. -/
theorem dist_toSubRiemannian_one_mk_zero_zero (z : ℝ) :
    dist (toSubRiemannian 1) (toSubRiemannian (mk 0 0 z)) = √(4 * Real.pi * |z|) := by
  rw [dist_toSubRiemannian, subRiemannianEDist_one_mk_zero_zero,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- Exact real-valued distance between vertically aligned points `mk x₀ y₀ z₁` and `mk x₀ y₀ z₂`
in `Nil.WithSubRiemannianMetric`. -/
theorem dist_toSubRiemannian_mk_vertical (x₀ y₀ z₁ z₂ : ℝ) :
    dist (toSubRiemannian (mk x₀ y₀ z₁)) (toSubRiemannian (mk x₀ y₀ z₂)) =
      √(4 * Real.pi * |z₂ - z₁|) := by
  rw [dist_toSubRiemannian, subRiemannianEDist_mk_vertical,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

end ExactVerticalDistance

section VerticalGeodesicsAndNonUniqueness

/-- Left-translated horizontal circular spiral geodesic in `Nil.WithSubRiemannianMetric` joining
`toSubRiemannian (mk x₀ y₀ z₁)` to `toSubRiemannian (mk x₀ y₀ z₂)` with initial angle `θ : ℝ`. -/
def verticalSpiral (x₀ y₀ z₁ z₂ θ t : ℝ) : WithSubRiemannianMetric :=
  toSubRiemannian (mk x₀ y₀ z₁ * verticalSpiralFromOne (z₂ - z₁) θ t)

/-- Definitional unfolding of `TauCeti.Nil.verticalSpiral`. -/
lemma verticalSpiral_def (x₀ y₀ z₁ z₂ θ t : ℝ) :
    verticalSpiral x₀ y₀ z₁ z₂ θ t =
      toSubRiemannian (mk x₀ y₀ z₁ * verticalSpiralFromOne (z₂ - z₁) θ t) := rfl

/-- First coordinate of `ofSubRiemannian (verticalSpiral x₀ y₀ z₁ z₂ θ t)`. -/
@[simp, grind =] lemma x_ofSubRiemannian_verticalSpiral (x₀ y₀ z₁ z₂ θ t : ℝ) :
    (ofSubRiemannian (verticalSpiral x₀ y₀ z₁ z₂ θ t)).x =
      x₀ + (verticalSpiralFromOne (z₂ - z₁) θ t).x := by simp [verticalSpiral]

/-- Second coordinate of `ofSubRiemannian (verticalSpiral x₀ y₀ z₁ z₂ θ t)`. -/
@[simp, grind =] lemma y_ofSubRiemannian_verticalSpiral (x₀ y₀ z₁ z₂ θ t : ℝ) :
    (ofSubRiemannian (verticalSpiral x₀ y₀ z₁ z₂ θ t)).y =
      y₀ + (verticalSpiralFromOne (z₂ - z₁) θ t).y := by simp [verticalSpiral]

/-- Third coordinate of `ofSubRiemannian (verticalSpiral x₀ y₀ z₁ z₂ θ t)`. -/
@[simp, grind =] lemma z_ofSubRiemannian_verticalSpiral (x₀ y₀ z₁ z₂ θ t : ℝ) :
    (ofSubRiemannian (verticalSpiral x₀ y₀ z₁ z₂ θ t)).z =
      z₁ + (verticalSpiralFromOne (z₂ - z₁) θ t).z +
        x₀ * (verticalSpiralFromOne (z₂ - z₁) θ t).y := by simp [verticalSpiral]

/-- Initial endpoint of `Nil.verticalSpiral` at `t = 0`. -/
@[simp] lemma verticalSpiral_apply_zero (x₀ y₀ z₁ z₂ θ : ℝ) :
    verticalSpiral x₀ y₀ z₁ z₂ θ 0 = toSubRiemannian (mk x₀ y₀ z₁) := by simp [verticalSpiral]

/-- Terminal endpoint of `Nil.verticalSpiral` at `t = 1`. -/
@[simp] lemma verticalSpiral_apply_one (x₀ y₀ z₁ z₂ θ : ℝ) :
    verticalSpiral x₀ y₀ z₁ z₂ θ 1 = toSubRiemannian (mk x₀ y₀ z₂) := by
  rw [verticalSpiral, verticalSpiralFromOne_apply_one]; congr 1; ext <;> simp

/-- When `z₁ = z₂`, `Nil.verticalSpiral` collapses to the constant curve at `mk x₀ y₀ z`. -/
lemma verticalSpiral_eq_const_of_eq (x₀ y₀ z θ t : ℝ) :
    verticalSpiral x₀ y₀ z z θ t = toSubRiemannian (mk x₀ y₀ z) := by simp [verticalSpiral]

/-- First coordinate of the midpoint `verticalSpiral x₀ y₀ z₁ z₂ θ (1 / 2)`. -/
lemma x_ofSubRiemannian_verticalSpiral_half (x₀ y₀ z₁ z₂ θ : ℝ) :
    (ofSubRiemannian (verticalSpiral x₀ y₀ z₁ z₂ θ (1 / 2))).x =
      x₀ - 2 * √(|z₂ - z₁| / Real.pi) * Real.cos θ := by
  rw [x_ofSubRiemannian_verticalSpiral, x_verticalSpiralFromOne_half]; ring

/-- Second coordinate of the midpoint `verticalSpiral x₀ y₀ z₁ z₂ θ (1 / 2)`. -/
lemma y_ofSubRiemannian_verticalSpiral_half (x₀ y₀ z₁ z₂ θ : ℝ) :
    (ofSubRiemannian (verticalSpiral x₀ y₀ z₁ z₂ θ (1 / 2))).y =
      y₀ - 2 * √(|z₂ - z₁| / Real.pi) * Real.sin θ := by
  rw [y_ofSubRiemannian_verticalSpiral, y_verticalSpiralFromOne_half]; ring

/-- Every circular spiral `Nil.verticalSpiralFromOne z θ` is a constant-speed geodesic segment in
`Nil.WithSubRiemannianMetric` from `toSubRiemannian 1` to `toSubRiemannian (mk 0 0 z)`. -/
theorem isGeodesicSegment_verticalSpiralFromOne (z θ : ℝ) :
    TauCeti.IsGeodesicSegment (fun t ↦ toSubRiemannian (verticalSpiralFromOne z θ t))
      (toSubRiemannian 1) (toSubRiemannian (mk 0 0 z)) := by
  refine TauCeti.isGeodesicSegment_of_dist_le (by simp) (by simp) fun s _ t _ hst ↦ ?_
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 (verticalSpiralFromOne z θ) :=
    contMDiff_verticalSpiralFromOne z θ
  have hed : subRiemannianEDist (verticalSpiralFromOne z θ s) (verticalSpiralFromOne z θ t) ≤
      ENNReal.ofReal ((t - s) * √(4 * Real.pi * |z|)) := by
    rw [subRiemannianEDist_def, ← pathELength_verticalSpiralFromOne z θ s t]
    exact Manifold.carnotCaratheodoryEDist_le_pathELength hγ.contMDiffOn
      ((isHorizontalCurve_verticalSpiralFromOne z θ).isHorizontalCurveOn
        (hγ.mdifferentiable one_ne_zero) (Icc s t)) rfl rfl hst
  rw [dist_toSubRiemannian, dist_toSubRiemannian_one_mk_zero_zero]
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
  rwa [ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hst) (Real.sqrt_nonneg _))] at htr

/-- Every left-translated circular spiral `Nil.verticalSpiral x₀ y₀ z₁ z₂ θ` is a constant-speed
geodesic segment in `Nil.WithSubRiemannianMetric` joining `toSubRiemannian (mk x₀ y₀ z₁)` to
`toSubRiemannian (mk x₀ y₀ z₂)`. -/
theorem isGeodesicSegment_verticalSpiral (x₀ y₀ z₁ z₂ θ : ℝ) :
    TauCeti.IsGeodesicSegment (verticalSpiral x₀ y₀ z₁ z₂ θ)
      (toSubRiemannian (mk x₀ y₀ z₁)) (toSubRiemannian (mk x₀ y₀ z₂)) := by
  have hcomp := (isGeodesicSegment_verticalSpiralFromOne (z₂ - z₁) θ).comp_isometry
    (isometry_mul_left_withSubRiemannianMetric (mk x₀ y₀ z₁))
  have h0 : toSubRiemannian (mk x₀ y₀ z₁ * ofSubRiemannian (toSubRiemannian 1)) =
      toSubRiemannian (mk x₀ y₀ z₁) := by simp
  have h1 : toSubRiemannian (mk x₀ y₀ z₁ * ofSubRiemannian (toSubRiemannian (mk 0 0 (z₂ - z₁)))) =
      toSubRiemannian (mk x₀ y₀ z₂) := by congr 1; ext <;> simp
  rwa [h0, h1] at hcomp

/-- The midpoint `verticalSpiral x₀ y₀ z₁ z₂ θ (1 / 2)` is a metric midpoint of
`toSubRiemannian (mk x₀ y₀ z₁)` and `toSubRiemannian (mk x₀ y₀ z₂)`. -/
theorem isMetricMidpoint_verticalSpiral_half (x₀ y₀ z₁ z₂ θ : ℝ) :
    Metric.IsMetricMidpoint (toSubRiemannian (mk x₀ y₀ z₁))
      (verticalSpiral x₀ y₀ z₁ z₂ θ (1 / 2)) (toSubRiemannian (mk x₀ y₀ z₂)) :=
  (isGeodesicSegment_verticalSpiral x₀ y₀ z₁ z₂ θ).isMetricMidpoint_apply_half

/-- Whenever `z₁ ≠ z₂`, the midpoint map `θ ↦ verticalSpiral x₀ y₀ z₁ z₂ θ (1 / 2)` is injective on
`[0, 2 * π)`. -/
theorem injOn_verticalSpiral_half (x₀ y₀ : ℝ) {z₁ z₂ : ℝ} (hz : z₁ ≠ z₂) :
    Set.InjOn (fun θ ↦ verticalSpiral x₀ y₀ z₁ z₂ θ (1 / 2)) (Ico 0 (2 * Real.pi)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  have hr_pos : 0 < √(|z₂ - z₁| / Real.pi) :=
    Real.sqrt_pos.mpr (div_pos (abs_pos.mpr (sub_ne_zero.mpr hz.symm)) Real.pi_pos)
  have hx := congrArg (fun p ↦ (ofSubRiemannian p).x) heq
  have hy := congrArg (fun p ↦ (ofSubRiemannian p).y) heq
  rw [x_ofSubRiemannian_verticalSpiral_half, x_ofSubRiemannian_verticalSpiral_half] at hx
  rw [y_ofSubRiemannian_verticalSpiral_half, y_ofSubRiemannian_verticalSpiral_half] at hy
  have h2r : 2 * √(|z₂ - z₁| / Real.pi) ≠ 0 := (mul_pos zero_lt_two hr_pos).ne'
  have hcos : Real.cos θ₁ = Real.cos θ₂ := mul_left_cancel₀ h2r (by linarith)
  have hsin : Real.sin θ₁ = Real.sin θ₂ := mul_left_cancel₀ h2r (by linarith)
  have hcos_sub : Real.cos (θ₁ - θ₂) = 1 := by
    rw [Real.cos_sub, hcos, hsin, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  have hzero : θ₁ - θ₂ = 0 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hθ₁.1, hθ₂.2])
    (by linarith [hθ₁.2, hθ₂.1])).mp hcos_sub
  linarith

/-- Whenever `z₁ ≠ z₂`, distinct angles `θ₁, θ₂ ∈ [0, 2 * π)` yield distinct midpoints at
`t = 1 / 2`. -/
theorem verticalSpiral_half_ne_of_ne (x₀ y₀ : ℝ) {z₁ z₂ θ₁ θ₂ : ℝ} (hz : z₁ ≠ z₂)
    (hθ₁ : θ₁ ∈ Ico 0 (2 * Real.pi)) (hθ₂ : θ₂ ∈ Ico 0 (2 * Real.pi)) (hθ : θ₁ ≠ θ₂) :
    verticalSpiral x₀ y₀ z₁ z₂ θ₁ (1 / 2) ≠ verticalSpiral x₀ y₀ z₁ z₂ θ₂ (1 / 2) :=
  fun heq ↦ hθ (injOn_verticalSpiral_half x₀ y₀ hz hθ₁ hθ₂ heq)

/-- Whenever `z₁ ≠ z₂`, distinct angles `θ₁, θ₂ ∈ [0, 2 * π)` yield distinct geodesic curves on
`[0, 1]`. -/
theorem not_eqOn_verticalSpiral_of_ne (x₀ y₀ : ℝ) {z₁ z₂ θ₁ θ₂ : ℝ} (hz : z₁ ≠ z₂)
    (hθ₁ : θ₁ ∈ Ico 0 (2 * Real.pi)) (hθ₂ : θ₂ ∈ Ico 0 (2 * Real.pi)) (hθ : θ₁ ≠ θ₂) :
    ¬ EqOn (verticalSpiral x₀ y₀ z₁ z₂ θ₁) (verticalSpiral x₀ y₀ z₁ z₂ θ₂) (Icc 0 1) := fun hEq ↦
  verticalSpiral_half_ne_of_ne x₀ y₀ hz hθ₁ hθ₂ hθ (hEq ⟨by norm_num, by norm_num⟩)

/-- Whenever `z₁ ≠ z₂`, the opposite spiral midpoints at `θ = 0` and `θ = π` are distinct. -/
theorem verticalSpiral_half_zero_ne_pi (x₀ y₀ : ℝ) {z₁ z₂ : ℝ} (hz : z₁ ≠ z₂) :
    verticalSpiral x₀ y₀ z₁ z₂ 0 (1 / 2) ≠ verticalSpiral x₀ y₀ z₁ z₂ Real.pi (1 / 2) :=
  verticalSpiral_half_ne_of_ne x₀ y₀ hz ⟨le_rfl, Real.two_pi_pos⟩
    ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩ Real.pi_pos.ne

/-- Whenever `z₁ ≠ z₂`, the metric midpoint set between `mk x₀ y₀ z₁` and `mk x₀ y₀ z₂` is not a
subsingleton. -/
theorem not_subsingleton_vertical_metricMidpoints (x₀ y₀ : ℝ) {z₁ z₂ : ℝ} (hz : z₁ ≠ z₂) :
    ¬ {m : WithSubRiemannianMetric |
        Metric.IsMetricMidpoint (toSubRiemannian (mk x₀ y₀ z₁)) m
          (toSubRiemannian (mk x₀ y₀ z₂))}.Subsingleton := fun hsub ↦
  verticalSpiral_half_zero_ne_pi x₀ y₀ hz
    (hsub (isMetricMidpoint_verticalSpiral_half x₀ y₀ z₁ z₂ 0)
      (isMetricMidpoint_verticalSpiral_half x₀ y₀ z₁ z₂ Real.pi))

/-- **Infinitely many vertical metric midpoints**: whenever `z₁ ≠ z₂`, the set of metric midpoints
between `toSubRiemannian (mk x₀ y₀ z₁)` and `toSubRiemannian (mk x₀ y₀ z₂)` is infinite. -/
theorem infinite_vertical_metricMidpoints (x₀ y₀ : ℝ) {z₁ z₂ : ℝ} (hz : z₁ ≠ z₂) :
    {m : WithSubRiemannianMetric |
      Metric.IsMetricMidpoint (toSubRiemannian (mk x₀ y₀ z₁)) m
        (toSubRiemannian (mk x₀ y₀ z₂))}.Infinite := by
  refine ((Set.Ico_infinite Real.two_pi_pos).image (injOn_verticalSpiral_half x₀ y₀ hz)).mono ?_
  rintro _ ⟨θ, -, rfl⟩; exact isMetricMidpoint_verticalSpiral_half x₀ y₀ z₁ z₂ θ

/-- **Infinitely many vertical geodesic segments**: whenever `z₁ ≠ z₂`, the set of geodesic segments
joining `toSubRiemannian (mk x₀ y₀ z₁)` and `toSubRiemannian (mk x₀ y₀ z₂)` is infinite. -/
theorem infinite_vertical_geodesicSegments (x₀ y₀ : ℝ) {z₁ z₂ : ℝ} (hz : z₁ ≠ z₂) :
    {γ : ℝ → WithSubRiemannianMetric |
      TauCeti.IsGeodesicSegment γ (toSubRiemannian (mk x₀ y₀ z₁))
        (toSubRiemannian (mk x₀ y₀ z₂))}.Infinite := by
  have hinj : Set.InjOn (fun θ ↦ verticalSpiral x₀ y₀ z₁ z₂ θ) (Ico 0 (2 * Real.pi)) :=
    fun θ₁ hθ₁ θ₂ hθ₂ heq ↦ injOn_verticalSpiral_half x₀ y₀ hz hθ₁ hθ₂ (congrFun heq (1 / 2))
  refine ((Set.Ico_infinite Real.two_pi_pos).image hinj).mono ?_
  rintro _ ⟨θ, -, rfl⟩; exact isGeodesicSegment_verticalSpiral x₀ y₀ z₁ z₂ θ

/-- **Infinitely many `[0, 1]`-distinct vertical geodesic segments**: whenever `z₁ ≠ z₂`, the
restrictions to `[0, 1]` of the geodesic segments joining `toSubRiemannian (mk x₀ y₀ z₁)` and
`toSubRiemannian (mk x₀ y₀ z₂)` form an infinite set. -/
theorem infinite_restrict_vertical_geodesicSegments (x₀ y₀ : ℝ) {z₁ z₂ : ℝ} (hz : z₁ ≠ z₂) :
    ((Icc (0 : ℝ) 1).domRestrict ''
      {γ : ℝ → WithSubRiemannianMetric |
        TauCeti.IsGeodesicSegment γ (toSubRiemannian (mk x₀ y₀ z₁))
          (toSubRiemannian (mk x₀ y₀ z₂))}).Infinite := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hinj : Set.InjOn (fun θ ↦ (Icc (0 : ℝ) 1).domRestrict (verticalSpiral x₀ y₀ z₁ z₂ θ))
      (Ico 0 (2 * Real.pi)) := fun θ₁ hθ₁ θ₂ hθ₂ heq ↦
    injOn_verticalSpiral_half x₀ y₀ hz hθ₁ hθ₂ (congrFun heq ⟨1 / 2, hhalf⟩)
  refine ((Set.Ico_infinite Real.two_pi_pos).image hinj).mono ?_
  rintro _ ⟨θ, -, rfl⟩
  exact ⟨verticalSpiral x₀ y₀ z₁ z₂ θ, isGeodesicSegment_verticalSpiral x₀ y₀ z₁ z₂ θ, rfl⟩

/-- **Local midpoint non-uniqueness at every point**: for every `p : WithSubRiemannianMetric` and
`δ > 0`, there exist `y, m₁, m₂ ∈ Metric.ball p δ` with `m₁ ≠ m₂` such that both `m₁` and `m₂` are
metric midpoints of `p` and `y`. -/
theorem exists_ne_isMetricMidpoint_of_pos (p : WithSubRiemannianMetric) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y ∈ Metric.ball p δ, ∃ m₁ ∈ Metric.ball p δ, ∃ m₂ ∈ Metric.ball p δ,
      m₁ ≠ m₂ ∧ Metric.IsMetricMidpoint p m₁ y ∧ Metric.IsMetricMidpoint p m₂ y := by
  let p₀ : Nil := ofSubRiemannian p; let z : ℝ := δ ^ 2 / (16 * Real.pi)
  have hz_pos : 0 < z := div_pos (sq_pos_of_pos hδ) (by positivity)
  have hp_eq : toSubRiemannian (mk p₀.x p₀.y p₀.z) = p := by
    rw [mk_x_y_z, toSubRiemannian_ofSubRiemannian]
  let y : WithSubRiemannianMetric := toSubRiemannian (mk p₀.x p₀.y (p₀.z + z))
  let m₁ : WithSubRiemannianMetric := verticalSpiral p₀.x p₀.y p₀.z (p₀.z + z) 0 (1 / 2)
  let m₂ : WithSubRiemannianMetric := verticalSpiral p₀.x p₀.y p₀.z (p₀.z + z) Real.pi (1 / 2)
  have hdist_py : dist p y = δ / 2 := by
    rw [← hp_eq]
    change dist (toSubRiemannian (mk p₀.x p₀.y p₀.z))
      (toSubRiemannian (mk p₀.x p₀.y (p₀.z + z))) = δ / 2
    rw [dist_toSubRiemannian_mk_vertical, add_sub_cancel_left, abs_of_pos hz_pos]
    have h4pi : 4 * Real.pi * z = (δ / 2) ^ 2 := by
      dsimp [z]; have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp; ring
    rw [h4pi, Real.sqrt_sq (by positivity)]
  have hm₁ : Metric.IsMetricMidpoint p m₁ y :=
    hp_eq ▸ isMetricMidpoint_verticalSpiral_half p₀.x p₀.y p₀.z (p₀.z + z) 0
  have hm₂ : Metric.IsMetricMidpoint p m₂ y :=
    hp_eq ▸ isMetricMidpoint_verticalSpiral_half p₀.x p₀.y p₀.z (p₀.z + z) Real.pi
  refine ⟨y, ?_, m₁, ?_, m₂, ?_, verticalSpiral_half_zero_ne_pi p₀.x p₀.y (by linarith), hm₁, hm₂⟩
  · rw [Metric.mem_ball, dist_comm, hdist_py]; linarith
  · rw [Metric.mem_ball, dist_comm, hm₁.dist_left, hdist_py]; linarith
  · rw [Metric.mem_ball, dist_comm, hm₂.dist_left, hdist_py]; linarith

/-- **Local midpoint non-uniqueness in every open ball**: for every `p : WithSubRiemannianMetric`
and `δ > 0`, `Metric.ball p δ` contains two points admitting two distinct metric midpoints inside
`Metric.ball p δ`. -/
theorem exists_ne_isMetricMidpoint_mem_ball (p : WithSubRiemannianMetric) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x ∈ Metric.ball p δ, ∃ y ∈ Metric.ball p δ,
      ∃ m₁ ∈ Metric.ball p δ, ∃ m₂ ∈ Metric.ball p δ,
        m₁ ≠ m₂ ∧ Metric.IsMetricMidpoint x m₁ y ∧ Metric.IsMetricMidpoint x m₂ y := by
  obtain ⟨y, hy, m₁, hm₁, m₂, hm₂, hne, hmid₁, hmid₂⟩ := exists_ne_isMetricMidpoint_of_pos p hδ
  exact ⟨p, Metric.mem_ball_self hδ, y, hy, m₁, hm₁, m₂, hm₂, hne, hmid₁, hmid₂⟩

/-- **Local midpoint non-uniqueness in every closed ball**: for every `p : WithSubRiemannianMetric`
and `δ > 0`, `Metric.closedBall p δ` contains two points admitting two distinct metric midpoints
inside `Metric.closedBall p δ`. -/
theorem exists_ne_isMetricMidpoint_mem_closedBall (p : WithSubRiemannianMetric) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ x ∈ Metric.closedBall p δ, ∃ y ∈ Metric.closedBall p δ,
      ∃ m₁ ∈ Metric.closedBall p δ, ∃ m₂ ∈ Metric.closedBall p δ,
        m₁ ≠ m₂ ∧ Metric.IsMetricMidpoint x m₁ y ∧ Metric.IsMetricMidpoint x m₂ y := by
  obtain ⟨x, hx, y, hy, m₁, hm₁, m₂, hm₂, hne, hmid₁, hmid₂⟩ :=
    exists_ne_isMetricMidpoint_mem_ball p hδ
  exact ⟨x, Metric.ball_subset_closedBall hx, y, Metric.ball_subset_closedBall hy,
    m₁, Metric.ball_subset_closedBall hm₁, m₂, Metric.ball_subset_closedBall hm₂,
    hne, hmid₁, hmid₂⟩

/-- Degenerate midpoint uniqueness on `Nil.WithSubRiemannianMetric`: the only metric midpoint of
`p` and `p` is `p` itself. -/
@[simp] theorem isMetricMidpoint_self_iff {p m : WithSubRiemannianMetric} :
    Metric.IsMetricMidpoint p m p ↔ m = p :=
  ⟨fun hm ↦ (dist_eq_zero.mp (by simpa [dist_self] using hm.dist_left)).symm,
    fun h ↦ h ▸ Metric.isMetricMidpoint_self p⟩

/-- Degenerate contrast to `infinite_vertical_metricMidpoints`: when `z₁ = z₂`, the vertical metric
midpoint set collapses to the singleton `{toSubRiemannian (mk x₀ y₀ z)}`. -/
theorem vertical_metricMidpoints_eq_singleton_self (x₀ y₀ z : ℝ) :
    {m : WithSubRiemannianMetric |
      Metric.IsMetricMidpoint (toSubRiemannian (mk x₀ y₀ z)) m
        (toSubRiemannian (mk x₀ y₀ z))} = {toSubRiemannian (mk x₀ y₀ z)} := by ext m; simp

end VerticalGeodesicsAndNonUniqueness

end TauCeti.Nil
