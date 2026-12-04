/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.SobolevScale

import PaperLib.Analysis.PolyhedralSteklovRegularity.FractionalHardyInequality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.Trace.Continuous

/-!
# Smooth Fractional Trace Inequality on Lipschitz Epigraphs

Proves `PolyhedralSteklovRegularity.EpigraphSmoothTrace.epigraph_smooth_trace_slobodeckij_le`,
the fractional Sobolev trace inequality on the strict epigraph `TauCeti.normalEpigraph φ`
of a globally `K`-Lipschitz function `φ : C(E, ℝ)` for `C¹` functions `v : WithLp 2 (ℝ × E) → ℝ`
representing a Sobolev function `u ∈ W^{1,2}(normalEpigraph φ)`: for `0 < r < 1/2`,

`[v(φ(·), ·)]_{H^{1/2+r}(E)}² ≤ C · domainH1PlusSEnergy (normalEpigraph φ) r u`.

The far-field region `‖h‖ ≥ 1` uses the `H¹ → L²` epigraph trace bound and a radial tail
integral, while the near-field region `0 < ‖h‖ < 1` averages a three-leg path
`(φ(x), x) → (φ(x)+u, x) → (φ(y)+u, y) → (φ(y), y)` over `u ∈ ((K+1)‖x-y‖, 2(K+1)‖x-y‖)` and
applies the epigraph fractional Hardy inequality under standard Lean axioms.
-/

public section
noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace PolyhedralSteklovRegularity.EpigraphSmoothTrace

open PaperLib TauCeti

section EpigraphSmoothTrace

/-! ### Elementary 1D Cauchy–Schwarz and segment gradient bounds -/

/-- Cauchy–Schwarz inequality on a real interval `[a, b]` for a continuous function. -/
private theorem sq_intervalIntegral_le_mul_intervalIntegral_sq {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, (f t) ^ 2 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hL : 0 < b - a := sub_pos.2 hlt
  set c : ℝ := (∫ t in a..b, f t) / (b - a)
  have hf_int : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
  have hf2_int : IntervalIntegrable (fun t ↦ (f t) ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have h1_int : IntervalIntegrable (fun _ : ℝ ↦ c ^ 2) volume a b := intervalIntegrable_const
  have hsub_int : IntervalIntegrable (fun t ↦ (f t - c) ^ 2) volume a b :=
    ((hf.sub continuousOn_const).pow 2).intervalIntegrable_of_Icc hab
  have hnn : 0 ≤ ∫ t in a..b, (f t - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hexp : ∫ t in a..b, (f t - c) ^ 2 =
      (∫ t in a..b, (f t) ^ 2) - 2 * c * (∫ t in a..b, f t) + (b - a) * c ^ 2 := by
    have hfun : (fun t ↦ (f t - c) ^ 2) =
        fun t ↦ ((f t) ^ 2 - (2 * c) * f t) + c ^ 2 := by
      funext t; ring
    rw [hfun,
      intervalIntegral.integral_add (hf2_int.sub (hf_int.const_mul (2 * c))) h1_int,
      intervalIntegral.integral_sub hf2_int (hf_int.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  have hmul : 0 ≤ (b - a) * ((∫ t in a..b, (f t) ^ 2) -
      2 * c * (∫ t in a..b, f t) + (b - a) * c ^ 2) :=
    mul_nonneg hL.le (hexp ▸ hnn)
  have halg : (b - a) * ((∫ t in a..b, (f t) ^ 2) -
      2 * c * (∫ t in a..b, f t) + (b - a) * c ^ 2) =
      (b - a) * (∫ t in a..b, (f t) ^ 2) - (∫ t in a..b, f t) ^ 2 := by
    simp only [c]
    field_simp [hL.ne']
    ring
  linarith

/-- Continuity of the classical gradient of a `C¹` function on an inner product space. -/
private theorem continuous_gradient_of_contDiff
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {v : X → ℝ} (hv : ContDiff ℝ 1 v) : Continuous (∇ v) :=
  (InnerProductSpace.toDual ℝ X).symm.continuous.comp (hv.continuous_fderiv one_ne_zero)

/-- Fundamental theorem of calculus + Cauchy–Schwarz along a straight segment `[p, q]`. -/
private theorem abs_sub_sq_le_segment_lintegral
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {v : X → ℝ} (hv : ContDiff ℝ 1 v) (p q : X) :
    ENNReal.ofReal (|v q - v p| ^ 2) ≤
      ENNReal.ofReal (‖q - p‖ ^ 2) *
        ∫⁻ θ in Ioo (0 : ℝ) 1, ENNReal.ofReal (‖∇ v (p + θ • (q - p))‖ ^ 2) ∂volume := by
  let γ : ℝ → X := fun θ ↦ p + θ • (q - p)
  have hγ_cont : Continuous γ := by fun_prop
  have hgv_cont : Continuous (fun θ ↦ ∇ v (γ θ)) :=
    (continuous_gradient_of_contDiff hv).comp hγ_cont
  have hderiv : ∀ θ : ℝ, HasDerivAt (v ∘ γ) (⟪∇ v (γ θ), q - p⟫_ℝ) θ := by
    intro θ
    have hγd : HasDerivAt γ (q - p) θ := by
      simpa only [γ, id_eq, one_smul] using ((hasDerivAt_id θ).smul_const (q - p)).const_add p
    have hfd : HasFDerivAt v (fderiv ℝ v (γ θ)) (γ θ) :=
      (hv.differentiable one_ne_zero (γ θ)).hasFDerivAt
    have hc := hfd.comp_hasDerivAt θ hγd
    rwa [← inner_gradient_left] at hc
  have hint_d : IntervalIntegrable (fun θ ↦ ⟪∇ v (γ θ), q - p⟫_ℝ) volume 0 1 :=
    (hgv_cont.inner continuous_const).intervalIntegrable 0 1
  have hftc : ∫ θ in (0 : ℝ)..1, ⟪∇ v (γ θ), q - p⟫_ℝ = v q - v p := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ) hint_d
    simpa [γ] using h
  have habs : |v q - v p| ≤ ‖q - p‖ * ∫ θ in (0 : ℝ)..1, ‖∇ v (γ θ)‖ := by
    rw [← hftc, ← intervalIntegral.integral_const_mul]
    calc |∫ θ in (0 : ℝ)..1, ⟪∇ v (γ θ), q - p⟫_ℝ|
        ≤ ∫ θ in (0 : ℝ)..1, |⟪∇ v (γ θ), q - p⟫_ℝ| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ θ in (0 : ℝ)..1, ‖q - p‖ * ‖∇ v (γ θ)‖ := by
          refine intervalIntegral.integral_mono_on zero_le_one
            ((hgv_cont.inner continuous_const).abs.intervalIntegrable 0 1)
            ((continuous_const.mul hgv_cont.norm).intervalIntegrable 0 1) fun θ _ ↦ ?_
          rw [mul_comm]
          exact abs_real_inner_le_norm _ _
  have hsq : |v q - v p| ^ 2 ≤ ‖q - p‖ ^ 2 * ∫ θ in (0 : ℝ)..1, ‖∇ v (γ θ)‖ ^ 2 := by
    have hcs := sq_intervalIntegral_le_mul_intervalIntegral_sq zero_le_one
      hgv_cont.norm.continuousOn
    rw [sub_zero, one_mul] at hcs
    calc |v q - v p| ^ 2
        ≤ (‖q - p‖ * ∫ θ in (0 : ℝ)..1, ‖∇ v (γ θ)‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = ‖q - p‖ ^ 2 * (∫ θ in (0 : ℝ)..1, ‖∇ v (γ θ)‖) ^ 2 := mul_pow _ _ 2
      _ ≤ ‖q - p‖ ^ 2 * ∫ θ in (0 : ℝ)..1, ‖∇ v (γ θ)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
  have hint_sq : IntegrableOn (fun θ ↦ ‖∇ v (γ θ)‖ ^ 2) (Ioc (0 : ℝ) 1) volume :=
    ((hgv_cont.norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hlint : ENNReal.ofReal (∫ θ in (0 : ℝ)..1, ‖∇ v (γ θ)‖ ^ 2) =
      ∫⁻ θ in Ioo (0 : ℝ) 1, ENNReal.ofReal (‖∇ v (γ θ)‖ ^ 2) ∂volume := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      ofReal_integral_eq_lintegral_ofReal hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  rw [← hlint, ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hsq

/-- Fundamental theorem of calculus + Cauchy–Schwarz along a unit-speed ray `p + s • e1`. -/
private theorem abs_sub_sq_ray_le_lintegral
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {v : X → ℝ} (hv : ContDiff ℝ 1 v) (p e1 : X) (he1 : ‖e1‖ = 1) {u : ℝ} (hu : 0 < u) :
    ENNReal.ofReal (|v (p + u • e1) - v p| ^ 2) ≤
      ENNReal.ofReal u *
        ∫⁻ s in Ioo (0 : ℝ) u, ENNReal.ofReal (‖∇ v (p + s • e1)‖ ^ 2) ∂volume := by
  let γ : ℝ → X := fun s ↦ p + s • e1
  have hγ_cont : Continuous γ := by fun_prop
  have hgv_cont : Continuous (fun s ↦ ∇ v (γ s)) :=
    (continuous_gradient_of_contDiff hv).comp hγ_cont
  have hderiv : ∀ s : ℝ, HasDerivAt (v ∘ γ) (⟪∇ v (γ s), e1⟫_ℝ) s := by
    intro s
    have hγd : HasDerivAt γ e1 s := by
      simpa only [γ, id_eq, one_smul] using ((hasDerivAt_id s).smul_const e1).const_add p
    have hfd : HasFDerivAt v (fderiv ℝ v (γ s)) (γ s) :=
      (hv.differentiable one_ne_zero (γ s)).hasFDerivAt
    have hc := hfd.comp_hasDerivAt s hγd
    rwa [← inner_gradient_left] at hc
  have hint_d : IntervalIntegrable (fun s ↦ ⟪∇ v (γ s), e1⟫_ℝ) volume 0 u :=
    (hgv_cont.inner continuous_const).intervalIntegrable 0 u
  have hftc : ∫ s in (0 : ℝ)..u, ⟪∇ v (γ s), e1⟫_ℝ = v (p + u • e1) - v p := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) hint_d
    simpa [γ] using h
  have habs : |v (p + u • e1) - v p| ≤ ∫ s in (0 : ℝ)..u, ‖∇ v (γ s)‖ := by
    rw [← hftc]
    calc |∫ s in (0 : ℝ)..u, ⟪∇ v (γ s), e1⟫_ℝ|
        ≤ ∫ s in (0 : ℝ)..u, |⟪∇ v (γ s), e1⟫_ℝ| :=
          intervalIntegral.abs_integral_le_integral_abs hu.le
      _ ≤ ∫ s in (0 : ℝ)..u, ‖∇ v (γ s)‖ := by
          refine intervalIntegral.integral_mono_on hu.le
            ((hgv_cont.inner continuous_const).abs.intervalIntegrable 0 u)
            (hgv_cont.norm.intervalIntegrable 0 u) fun s _ ↦ ?_
          simpa [he1] using abs_real_inner_le_norm (∇ v (γ s)) e1
  have hsq : |v (p + u • e1) - v p| ^ 2 ≤ u * ∫ s in (0 : ℝ)..u, ‖∇ v (γ s)‖ ^ 2 := by
    have hcs := sq_intervalIntegral_le_mul_intervalIntegral_sq hu.le hgv_cont.norm.continuousOn
    rw [sub_zero] at hcs
    exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans hcs
  have hint_sq : IntegrableOn (fun s ↦ ‖∇ v (γ s)‖ ^ 2) (Ioc (0 : ℝ) u) volume :=
    ((hgv_cont.norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hlint : ENNReal.ofReal (∫ s in (0 : ℝ)..u, ‖∇ v (γ s)‖ ^ 2) =
      ∫⁻ s in Ioo (0 : ℝ) u, ENNReal.ofReal (‖∇ v (γ s)‖ ^ 2) ∂volume := by
    rw [intervalIntegral.integral_of_le hu.le,
      ofReal_integral_eq_lintegral_ofReal hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  rw [← hlint, ← ENNReal.ofReal_mul hu.le]
  exact ENNReal.ofReal_le_ofReal hsq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Fundamental theorem of calculus + Cauchy–Schwarz along a vertical segment
`(a, x) → (a + u, x)` of length `u > 0`. -/
private theorem abs_sub_sq_vertical_le_lintegral {v : WithLp 2 (ℝ × E) → ℝ}
    (hv : ContDiff ℝ 1 v) (x : E) (a : ℝ) {u : ℝ} (hu : 0 < u) :
    ENNReal.ofReal (|v (WithLp.toLp 2 (a + u, x)) - v (WithLp.toLp 2 (a, x))| ^ 2) ≤
      ENNReal.ofReal u *
        ∫⁻ s in Ioo (0 : ℝ) u, ENNReal.ofReal (‖∇ v (WithLp.toLp 2 (a + s, x))‖ ^ 2) ∂volume := by
  let e1 : WithLp 2 (ℝ × E) := WithLp.toLp 2 (1, (0 : E))
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have hray : ∀ s : ℝ, WithLp.toLp 2 (a, x) + s • e1 = WithLp.toLp 2 (a + s, x) := fun s ↦ by
    refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_) <;> simp [e1]
  simpa only [hray] using
    abs_sub_sq_ray_le_lintegral hv (WithLp.toLp 2 (a, x)) e1 he1_norm hu

/-! ### Stage 4a: Smooth epigraph trace estimate -/

/-- Averaging the middle leg of the 3-leg epigraph path over `u_ht ∈ (A ‖h‖, 2 A ‖h‖)`. -/
private theorem epigraph_smooth_mid_int_le
    {φ : C(E, ℝ)} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    {Φg : ℝ → E → ℝ≥0∞} (hΦg_meas : Measurable (Function.uncurry Φg))
    (x h : E) :
    ∫⁻ u_ht in Ioo (((K : ℝ) + 1) * ‖h‖) (2 * ((K : ℝ) + 1) * ‖h‖),
        (∫⁻ θ in Ioo (0 : ℝ) 1,
          Φg (u_ht + ((1 - θ) * φ x + θ * φ (x + h) - φ (x + θ • h))) (x + θ • h) ∂volume)
        ∂volume ≤
      ∫⁻ θ in Ioo (0 : ℝ) 1,
        (∫⁻ s in Ioo (0 : ℝ) (3 * ((K : ℝ) + 1) * ‖h‖), Φg s (x + θ • h) ∂volume) ∂volume := by
  set A : ℝ := (K : ℝ) + 1
  set ρ : ℝ := ‖h‖
  set y : E := x + h
  let shift : ℝ → ℝ := fun θ ↦ (1 - θ) * φ x + θ * φ y - φ (x + θ • h)
  have hm_shift : Measurable shift := by
    have h1 : Measurable fun θ : ℝ ↦ (1 - θ) * φ x + θ * φ y :=
      ((measurable_const.sub measurable_id).mul measurable_const).add
        (measurable_id.mul measurable_const)
    have h2 : Measurable fun θ : ℝ ↦ φ (x + θ • h) :=
      φ.continuous.measurable.comp (measurable_const.add (measurable_id.smul measurable_const))
    exact h1.sub h2
  have hm_uθ : Measurable fun p : ℝ × ℝ ↦ Φg (p.1 + shift p.2) (x + p.2 • h) :=
    hΦg_meas.comp
      ((measurable_fst.add (hm_shift.comp measurable_snd)).prodMk
        (measurable_const.add (measurable_snd.smul measurable_const)))
  rw [lintegral_lintegral_swap hm_uθ.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioo fun θ hθ ↦ ?_
  have hcθ_abs : |shift θ| ≤ (K : ℝ) * ρ := by
    have h1 : |φ x - φ (x + θ • h)| ≤ (K : ℝ) * ρ := by
      rw [← Real.dist_eq]
      calc dist (φ x) (φ (x + θ • h))
          ≤ (K : ℝ) * dist x (x + θ • h) := hφ.dist_le_mul _ _
        _ = (K : ℝ) * (θ * ρ) := by
            rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
              abs_of_pos hθ.1]
        _ ≤ (K : ℝ) * (1 * ρ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hθ.2.le (norm_nonneg h))
              K.coe_nonneg
        _ = (K : ℝ) * ρ := by rw [one_mul]
    have h2 : |φ y - φ (x + θ • h)| ≤ (K : ℝ) * ρ := by
      rw [← Real.dist_eq]
      calc dist (φ y) (φ (x + θ • h))
          ≤ (K : ℝ) * dist y (x + θ • h) := hφ.dist_le_mul _ _
        _ = (K : ℝ) * ((1 - θ) * ρ) := by
            have hsub : y - (x + θ • h) = (1 - θ) • h := by
              simp only [y, sub_smul, one_smul]; abel
            rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
              abs_of_pos (sub_pos.2 hθ.2)]
        _ ≤ (K : ℝ) * (1 * ρ) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by linarith [hθ.1]) (norm_nonneg h)) K.coe_nonneg
        _ = (K : ℝ) * ρ := by rw [one_mul]
    have hrew : shift θ = (1 - θ) * (φ x - φ (x + θ • h)) + θ * (φ y - φ (x + θ • h)) := by
      simp only [shift]; ring
    rw [hrew]
    calc |(1 - θ) * (φ x - φ (x + θ • h)) + θ * (φ y - φ (x + θ • h))|
        ≤ |(1 - θ) * (φ x - φ (x + θ • h))| + |θ * (φ y - φ (x + θ • h))| := abs_add_le _ _
      _ = (1 - θ) * |φ x - φ (x + θ • h)| + θ * |φ y - φ (x + θ • h)| := by
          rw [abs_mul, abs_mul, abs_of_pos (sub_pos.2 hθ.2), abs_of_pos hθ.1]
      _ ≤ (1 - θ) * ((K : ℝ) * ρ) + θ * ((K : ℝ) * ρ) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (sub_pos.2 hθ.2).le)
            (mul_le_mul_of_nonneg_left h2 hθ.1.le)
      _ = (K : ℝ) * ρ := by ring
  have hsub_pre : Ioo (A * ρ) (2 * A * ρ) ⊆ (· + shift θ) ⁻¹' Ioo (0 : ℝ) (3 * A * ρ) := by
    intro u_ht hu
    have hlo : -((K : ℝ) * ρ) ≤ shift θ := neg_le_of_abs_le hcθ_abs
    have hhi : shift θ ≤ (K : ℝ) * ρ := le_of_abs_le hcθ_abs
    have hρ_nn : 0 ≤ ρ := norm_nonneg h
    refine ⟨?_, ?_⟩
    · have hu1 : ((K : ℝ) + 1) * ρ < u_ht := hu.1
      linarith
    · have hu2 : u_ht < 2 * ((K : ℝ) + 1) * ρ := hu.2
      change u_ht + shift θ < 3 * ((K : ℝ) + 1) * ρ
      linarith
  calc ∫⁻ u_ht in Ioo (A * ρ) (2 * A * ρ), Φg (u_ht + shift θ) (x + θ • h) ∂volume
      ≤ ∫⁻ u_ht in (· + shift θ) ⁻¹' Ioo (0 : ℝ) (3 * A * ρ),
          Φg (u_ht + shift θ) (x + θ • h) ∂volume := lintegral_mono_set hsub_pre
    _ = ∫⁻ s in Ioo (0 : ℝ) (3 * A * ρ), Φg s (x + θ • h) ∂volume :=
        (measurePreserving_add_right (volume : Measure ℝ)
          (shift θ)).setLIntegral_comp_preimage_emb
          (measurableEmbedding_addRight (shift θ)) (fun s ↦ Φg s (x + θ • h)) _

/-- Pointwise 3-leg averaged gradient bound for a smooth function on the graph of `φ`. -/
private theorem epigraph_smooth_pt_x_le
    {φ : C(E, ℝ)} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    {v : WithLp 2 (ℝ × E) → ℝ} (hv : ContDiff ℝ 1 v) {h : E} (hh_pos : 0 < ‖h‖) (x : E) :
    ENNReal.ofReal (|v (WithLp.toLp 2 (φ x, x)) - v (WithLp.toLp 2 (φ (x + h), x + h))| ^ 2) ≤
      ENNReal.ofReal (6 * ((K : ℝ) + 1) * ‖h‖) *
        (∫⁻ s in Ioo (0 : ℝ) (3 * ((K : ℝ) + 1) * ‖h‖),
          ENNReal.ofReal (‖∇ v (WithLp.toLp 2 (φ x + s, x))‖ ^ 2) ∂volume) +
      ENNReal.ofReal (3 * ((K : ℝ) + 1) * ‖h‖) *
        (∫⁻ θ in Ioo (0 : ℝ) 1,
          (∫⁻ s in Ioo (0 : ℝ) (3 * ((K : ℝ) + 1) * ‖h‖),
            ENNReal.ofReal (‖∇ v (WithLp.toLp 2 (φ (x + θ • h) + s, x + θ • h))‖ ^ 2) ∂volume)
          ∂volume) +
      ENNReal.ofReal (6 * ((K : ℝ) + 1) * ‖h‖) *
        (∫⁻ s in Ioo (0 : ℝ) (3 * ((K : ℝ) + 1) * ‖h‖),
          ENNReal.ofReal (‖∇ v (WithLp.toLp 2 (φ (x + h) + s, x + h))‖ ^ 2) ∂volume) := by
  set A : ℝ := (K : ℝ) + 1
  have hA_pos : 0 < A := by positivity
  set ρ : ℝ := ‖h‖
  have hAρ : 0 < A * ρ := mul_pos hA_pos hh_pos
  set y : E := x + h
  set Px : WithLp 2 (ℝ × E) := WithLp.toLp 2 (φ x, x)
  set Py : WithLp 2 (ℝ × E) := WithLp.toLp 2 (φ y, y)
  let Φg : ℝ → E → ℝ≥0∞ := fun s z ↦ ENNReal.ofReal (‖∇ v (WithLp.toLp 2 (φ z + s, z))‖ ^ 2)
  have hΦg_meas : Measurable (Function.uncurry Φg) := by
    have hmap : Continuous fun p : ℝ × E ↦ WithLp.toLp 2 (φ p.2 + p.1, p.2) :=
      (WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp
        (((φ.continuous.comp continuous_snd).add continuous_fst).prodMk continuous_snd)
    exact (ENNReal.continuous_ofReal.comp
      (((continuous_gradient_of_contDiff hv).comp hmap).norm.pow 2)).measurable
  let shift : ℝ → ℝ := fun θ ↦ (1 - θ) * φ x + θ * φ y - φ (x + θ • h)
  have h3leg : ∀ u_ht ∈ Ioo (A * ρ) (2 * A * ρ),
      ENNReal.ofReal (|v Px - v Py| ^ 2) ≤
        ENNReal.ofReal (6 * A * ρ) * (∫⁻ s in Ioo (0 : ℝ) (3 * A * ρ), Φg s x ∂volume) +
        ENNReal.ofReal (3 * (A * ρ) ^ 2) *
          (∫⁻ θ in Ioo (0 : ℝ) 1, Φg (u_ht + shift θ) (x + θ • h) ∂volume) +
        ENNReal.ofReal (6 * A * ρ) * (∫⁻ s in Ioo (0 : ℝ) (3 * A * ρ), Φg s y ∂volume) := by
    intro u_ht hu
    have hu_pos : 0 < u_ht := lt_trans hAρ hu.1
    have hu_lt3 : u_ht ≤ 3 * A * ρ := by linarith [hu.2, show 2 * A * ρ + A * ρ = 3 * A * ρ by ring]
    set Qx : WithLp 2 (ℝ × E) := WithLp.toLp 2 (φ x + u_ht, x)
    set Qy : WithLp 2 (ℝ × E) := WithLp.toLp 2 (φ y + u_ht, y)
    have htri : |v Px - v Py| ^ 2 ≤
        3 * |v Qx - v Px| ^ 2 + 3 * |v Qy - v Qx| ^ 2 + 3 * |v Qy - v Py| ^ 2 := by
      have hsum : v Px - v Py = -(v Qx - v Px) - (v Qy - v Qx) + (v Qy - v Py) := by ring
      rw [hsum, sq_abs]
      set a1 := v Qx - v Px
      set a2 := v Qy - v Qx
      set a3 := v Qy - v Py
      nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a2 + a3), sq_nonneg (a3 + a1),
        sq_abs a1, sq_abs a2, sq_abs a3]
    have htri_e : ENNReal.ofReal (|v Px - v Py| ^ 2) ≤
        ENNReal.ofReal 3 * ENNReal.ofReal (|v Qx - v Px| ^ 2) +
        ENNReal.ofReal 3 * ENNReal.ofReal (|v Qy - v Qx| ^ 2) +
        ENNReal.ofReal 3 * ENNReal.ofReal (|v Qy - v Py| ^ 2) := by
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal htri
    have hleg1 : ENNReal.ofReal 3 * ENNReal.ofReal (|v Qx - v Px| ^ 2) ≤
        ENNReal.ofReal (6 * A * ρ) * (∫⁻ s in Ioo (0 : ℝ) (3 * A * ρ), Φg s x ∂volume) := by
      calc _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal u_ht *
              ∫⁻ s in Ioo (0 : ℝ) u_ht, Φg s x ∂volume) :=
            mul_le_mul_right (abs_sub_sq_vertical_le_lintegral hv x (φ x) hu_pos) _
        _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal (2 * A * ρ) *
              ∫⁻ s in Ioo (0 : ℝ) (3 * A * ρ), Φg s x ∂volume) := by
            gcongr
            exact hu.2.le
        _ = ENNReal.ofReal (6 * A * ρ) * (∫⁻ s in Ioo (0 : ℝ) (3 * A * ρ), Φg s x ∂volume) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
            congr 2; ring
    have hleg3 : ENNReal.ofReal 3 * ENNReal.ofReal (|v Qy - v Py| ^ 2) ≤
        ENNReal.ofReal (6 * A * ρ) * (∫⁻ s in Ioo (0 : ℝ) (3 * A * ρ), Φg s y ∂volume) := by
      calc _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal u_ht *
              ∫⁻ s in Ioo (0 : ℝ) u_ht, Φg s y ∂volume) :=
            mul_le_mul_right (abs_sub_sq_vertical_le_lintegral hv y (φ y) hu_pos) _
        _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal (2 * A * ρ) *
              ∫⁻ s in Ioo (0 : ℝ) (3 * A * ρ), Φg s y ∂volume) := by
            gcongr
            exact hu.2.le
        _ = ENNReal.ofReal (6 * A * ρ) * (∫⁻ s in Ioo (0 : ℝ) (3 * A * ρ), Φg s y ∂volume) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
            congr 2; ring
    have hleg2 : ENNReal.ofReal 3 * ENNReal.ofReal (|v Qy - v Qx| ^ 2) ≤
        ENNReal.ofReal (3 * (A * ρ) ^ 2) *
          (∫⁻ θ in Ioo (0 : ℝ) 1, Φg (u_ht + shift θ) (x + θ • h) ∂volume) := by
      have hnorm_Q : ‖Qy - Qx‖ ≤ A * ρ := by
        have h1 : ‖Qy - Qx‖ ≤ ‖(Qy - Qx).fst‖ + ‖(Qy - Qx).snd‖ :=
          withLp_norm_le_norm_fst_add_norm_snd (Qy - Qx)
        have hfst : ‖(Qy - Qx).fst‖ ≤ (K : ℝ) * ρ := by
          have heq : (Qy - Qx).fst = φ y - φ x := by simp [Qx, Qy]
          rw [heq, Real.norm_eq_abs, ← Real.dist_eq]
          calc dist (φ y) (φ x) ≤ (K : ℝ) * dist y x := hφ.dist_le_mul y x
            _ = (K : ℝ) * ρ := by simp [y, ρ, dist_eq_norm]
        have hsnd : ‖(Qy - Qx).snd‖ = ρ := by simp [Qx, Qy, y, ρ]
        calc ‖Qy - Qx‖ ≤ (K : ℝ) * ρ + ρ := by linarith
          _ = A * ρ := by simp only [A]; ring
      have hpt_seg : ∀ θ : ℝ, Qx + θ • (Qy - Qx) =
          WithLp.toLp 2 (φ (x + θ • h) + (u_ht + shift θ), x + θ • h) := by
        intro θ
        refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_)
        · simp [Qx, Qy, shift]; ring
        · simp [Qx, Qy, y]
      calc _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal (‖Qy - Qx‖ ^ 2) *
              ∫⁻ θ in Ioo (0 : ℝ) 1,
                ENNReal.ofReal (‖∇ v (Qx + θ • (Qy - Qx))‖ ^ 2) ∂volume) :=
            mul_le_mul_right (abs_sub_sq_le_segment_lintegral hv Qx Qy) _
        _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal ((A * ρ) ^ 2) *
              ∫⁻ θ in Ioo (0 : ℝ) 1, Φg (u_ht + shift θ) (x + θ • h) ∂volume) := by
            have hcongr : ∫⁻ θ in Ioo (0 : ℝ) 1,
                  ENNReal.ofReal (‖∇ v (Qx + θ • (Qy - Qx))‖ ^ 2) ∂volume =
                ∫⁻ θ in Ioo (0 : ℝ) 1, Φg (u_ht + shift θ) (x + θ • h) ∂volume := by
              refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
              simp only [Φg, hpt_seg]
            rw [hcongr]
            gcongr
        _ = ENNReal.ofReal (3 * (A * ρ) ^ 2) *
              (∫⁻ θ in Ioo (0 : ℝ) 1, Φg (u_ht + shift θ) (x + θ • h) ∂volume) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    exact htri_e.trans (add_le_add (add_le_add hleg1 hleg2) hleg3)
  have hvol_u : volume (Ioo (A * ρ) (2 * A * ρ)) = ENNReal.ofReal (A * ρ) := by
    rw [Real.volume_Ioo]; congr 1; ring
  have hmid_int := epigraph_smooth_mid_int_le hφ hΦg_meas x h
  set L1 : ℝ≥0∞ :=
    ENNReal.ofReal (6 * A * ρ) * (∫⁻ s in Ioo (0 : ℝ) (3 * A * ρ), Φg s x ∂volume)
  set L3 : ℝ≥0∞ :=
    ENNReal.ofReal (6 * A * ρ) * (∫⁻ s in Ioo (0 : ℝ) (3 * A * ρ), Φg s y ∂volume)
  set M2 : ℝ≥0∞ := ∫⁻ θ in Ioo (0 : ℝ) 1,
    (∫⁻ s in Ioo (0 : ℝ) (3 * A * ρ), Φg s (x + θ • h) ∂volume) ∂volume
  have hint_u : ENNReal.ofReal (A * ρ) * ENNReal.ofReal (|v Px - v Py| ^ 2) ≤
      ENNReal.ofReal (A * ρ) * (L1 + ENNReal.ofReal (3 * A * ρ) * M2 + L3) := by
    calc ENNReal.ofReal (A * ρ) * ENNReal.ofReal (|v Px - v Py| ^ 2)
        = ∫⁻ _ in Ioo (A * ρ) (2 * A * ρ), ENNReal.ofReal (|v Px - v Py| ^ 2) ∂volume := by
          rw [setLIntegral_const, hvol_u, mul_comm]
      _ ≤ ∫⁻ u_ht in Ioo (A * ρ) (2 * A * ρ),
            (L1 + ENNReal.ofReal (3 * (A * ρ) ^ 2) *
              (∫⁻ θ in Ioo (0 : ℝ) 1, Φg (u_ht + shift θ) (x + θ • h) ∂volume) + L3) ∂volume :=
          setLIntegral_mono' measurableSet_Ioo h3leg
      _ = ENNReal.ofReal (A * ρ) * L1 + ENNReal.ofReal (3 * (A * ρ) ^ 2) *
            (∫⁻ u_ht in Ioo (A * ρ) (2 * A * ρ),
              (∫⁻ θ in Ioo (0 : ℝ) 1, Φg (u_ht + shift θ) (x + θ • h) ∂volume) ∂volume) +
          ENNReal.ofReal (A * ρ) * L3 := by
          rw [lintegral_add_right _ measurable_const, lintegral_add_left measurable_const,
            setLIntegral_const, setLIntegral_const, hvol_u,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            mul_comm L1, mul_comm L3]
      _ ≤ ENNReal.ofReal (A * ρ) * L1 + ENNReal.ofReal (3 * (A * ρ) ^ 2) * M2 +
            ENNReal.ofReal (A * ρ) * L3 :=
          add_le_add (add_le_add_right (mul_le_mul_right hmid_int _) _) le_rfl
      _ = ENNReal.ofReal (A * ρ) * (L1 + ENNReal.ofReal (3 * A * ρ) * M2 + L3) := by
          rw [mul_add, mul_add]
          congr 1; congr 1
          rw [← mul_assoc, ← ENNReal.ofReal_mul hAρ.le]
          congr 2; ring
  have hinv := mul_le_mul_right hint_u (ENNReal.ofReal (A * ρ))⁻¹
  rwa [← mul_assoc, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hAρ).ne' ENNReal.ofReal_ne_top,
    one_mul, one_mul] at hinv

/-- Integrating a translation-invariant three-leg bound over `x : E`. -/
private theorem epigraph_smooth_integrate_x_le
    {f : E → ℝ≥0∞} {Φg : ℝ → E → ℝ≥0∞} (hΦg_meas : Measurable (Function.uncurry Φg))
    {c1 c2 c3 : ℝ≥0∞} (hc1 : c1 ≠ ⊤) (hc2 : c2 ≠ ⊤) (hc3 : c3 ≠ ⊤) (h : E) (R : ℝ)
    (hpt : ∀ x : E, f x ≤
      c1 * (∫⁻ s in Ioo (0 : ℝ) R, Φg s x ∂volume) +
      c2 * (∫⁻ θ in Ioo (0 : ℝ) 1,
        (∫⁻ s in Ioo (0 : ℝ) R, Φg s (x + θ • h) ∂volume) ∂volume) +
      c3 * (∫⁻ s in Ioo (0 : ℝ) R, Φg s (x + h) ∂volume)) :
    ∫⁻ x : E, f x ∂volume ≤
      (c1 + c2 + c3) * ∫⁻ s in Ioo (0 : ℝ) R, (∫⁻ z : E, Φg s z ∂volume) ∂volume := by
  let Hs : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ z : E, Φg s z ∂volume
  have hterm1 : ∫⁻ x : E, (∫⁻ s in Ioo (0 : ℝ) R, Φg s x ∂volume) ∂volume =
      ∫⁻ s in Ioo (0 : ℝ) R, Hs s ∂volume :=
    lintegral_lintegral_swap (hΦg_meas.comp measurable_swap).aemeasurable
  have hshift_int : ∀ v : E,
      ∫⁻ x : E, (∫⁻ s in Ioo (0 : ℝ) R, Φg s (x + v) ∂volume) ∂volume =
        ∫⁻ s in Ioo (0 : ℝ) R, Hs s ∂volume := fun v ↦ by
    rw [(measurePreserving_add_right (volume : Measure E) v).lintegral_comp_emb
      (measurableEmbedding_addRight v) (fun x ↦ ∫⁻ s in Ioo (0 : ℝ) R, Φg s x ∂volume)]
    exact hterm1
  have hm3 : Measurable fun q : (E × ℝ) × ℝ ↦ Φg q.2 (q.1.1 + q.1.2 • h) :=
    hΦg_meas.comp (measurable_snd.prodMk
      ((measurable_fst.comp measurable_fst).add
        ((measurable_snd.comp measurable_fst).smul measurable_const)))
  have hm_xθ : Measurable fun p : E × ℝ ↦
      ∫⁻ s in Ioo (0 : ℝ) R, Φg s (p.1 + p.2 • h) ∂volume :=
    hm3.lintegral_prod_right'
  have hterm2 : ∫⁻ x : E, (∫⁻ θ in Ioo (0 : ℝ) 1,
        (∫⁻ s in Ioo (0 : ℝ) R, Φg s (x + θ • h) ∂volume) ∂volume) ∂volume =
      ∫⁻ s in Ioo (0 : ℝ) R, Hs s ∂volume := by
    rw [lintegral_lintegral_swap hm_xθ.aemeasurable]
    simp_rw [hshift_int, setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
  have hm1 : Measurable fun x : E ↦ c1 * (∫⁻ s in Ioo (0 : ℝ) R, Φg s x ∂volume) :=
    ((hΦg_meas.comp measurable_swap).lintegral_prod_right').const_mul _
  have hm2 : Measurable fun x : E ↦ c2 *
      (∫⁻ θ in Ioo (0 : ℝ) 1, (∫⁻ s in Ioo (0 : ℝ) R, Φg s (x + θ • h) ∂volume) ∂volume) :=
    hm_xθ.lintegral_prod_right'.const_mul _
  have hm12 : Measurable fun x : E ↦
      c1 * (∫⁻ s in Ioo (0 : ℝ) R, Φg s x ∂volume) +
      c2 * (∫⁻ θ in Ioo (0 : ℝ) 1, (∫⁻ s in Ioo (0 : ℝ) R, Φg s (x + θ • h) ∂volume) ∂volume) :=
    hm1.add hm2
  calc ∫⁻ x : E, f x ∂volume
      ≤ ∫⁻ x : E,
          (c1 * (∫⁻ s in Ioo (0 : ℝ) R, Φg s x ∂volume) +
            c2 * (∫⁻ θ in Ioo (0 : ℝ) 1,
              (∫⁻ s in Ioo (0 : ℝ) R, Φg s (x + θ • h) ∂volume) ∂volume) +
            c3 * (∫⁻ s in Ioo (0 : ℝ) R, Φg s (x + h) ∂volume)) ∂volume :=
        lintegral_mono hpt
    _ = c1 * (∫⁻ s in Ioo (0 : ℝ) R, Hs s ∂volume) +
        c2 * (∫⁻ s in Ioo (0 : ℝ) R, Hs s ∂volume) +
        c3 * (∫⁻ s in Ioo (0 : ℝ) R, Hs s ∂volume) := by
        rw [lintegral_add_left hm12, lintegral_add_left hm1,
          lintegral_const_mul' _ _ hc1, lintegral_const_mul' _ _ hc2,
          lintegral_const_mul' _ _ hc3, hterm1, hterm2, hshift_int h]
    _ = (c1 + c2 + c3) * ∫⁻ s in Ioo (0 : ℝ) R, Hs s ∂volume := by
        rw [← add_mul, ← add_mul]

/-- Three-leg path averaging bound for a single shift `h ≠ 0` on the graph of `φ`. -/
private theorem epigraph_smooth_near_diff_le
    {φ : C(E, ℝ)} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    {v : WithLp 2 (ℝ × E) → ℝ} (hv : ContDiff ℝ 1 v) {h : E} (hh_pos : 0 < ‖h‖) :
    ∫⁻ x : E, ENNReal.ofReal
        (|v (WithLp.toLp 2 (φ x, x)) - v (WithLp.toLp 2 (φ (x + h), x + h))| ^ 2) ∂volume ≤
      ENNReal.ofReal (15 * ((K : ℝ) + 1) * ‖h‖) *
        ∫⁻ s in Ioo (0 : ℝ) (3 * ((K : ℝ) + 1) * ‖h‖),
          (∫⁻ z : E, ENNReal.ofReal (‖∇ v (WithLp.toLp 2 (φ z + s, z))‖ ^ 2) ∂volume) ∂volume := by
  set A : ℝ := (K : ℝ) + 1
  have hA_pos : 0 < A := by positivity
  set ρ : ℝ := ‖h‖
  let Φg : ℝ → E → ℝ≥0∞ := fun s z ↦
    ENNReal.ofReal (‖∇ v (WithLp.toLp 2 (φ z + s, z))‖ ^ 2)
  have hΦg_meas : Measurable (Function.uncurry Φg) := by
    have hmap : Continuous fun p : ℝ × E ↦ WithLp.toLp 2 (φ p.2 + p.1, p.2) :=
      (WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp
        (((φ.continuous.comp continuous_snd).add continuous_fst).prodMk continuous_snd)
    exact (ENNReal.continuous_ofReal.comp
      (((continuous_gradient_of_contDiff hv).comp hmap).norm.pow 2)).measurable
  have hres := epigraph_smooth_integrate_x_le hΦg_meas ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top h (3 * A * ρ) (epigraph_smooth_pt_x_le hφ hv hh_pos)
  have hcoeff : ENNReal.ofReal (6 * A * ρ) + ENNReal.ofReal (3 * A * ρ) +
      ENNReal.ofReal (6 * A * ρ) = ENNReal.ofReal (15 * A * ρ) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rwa [hcoeff] at hres

/-- **Smooth epigraph fractional trace bound**: for `0 < r < 1/2` and a `K`-Lipschitz graph
`φ : C(E, ℝ)`, there exists `C ≥ 0` depending only on `(E, K, r)` such that for every
`v ∈ C¹(ℝ × E)` representing a Sobolev function `u ∈ W^{1,2}(normalEpigraph φ)`,
`[v(φ(·), ·)]_{H^{1/2+r}(E)}² ≤ C · domainH1PlusSEnergy (normalEpigraph φ) r u`. -/
theorem epigraph_smooth_trace_slobodeckij_le [Nontrivial E]
    {φ : C(E, ℝ)} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    {r : ℝ} (hr0 : 0 < r) (hrhalf : r < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (v : WithLp 2 (ℝ × E) → ℝ) (_ : ContDiff ℝ 1 v) (u : W1p volume (normalEpigraph φ) 2),
        W1p.value u =ᵐ[volume.restrict (normalEpigraph φ)] v →
        W1p.gradient u =ᵐ[volume.restrict (normalEpigraph φ)] ∇ v →
        ∫⁻ x : E, (∫⁻ y : E, ENNReal.ofReal
            (|v (WithLp.toLp 2 (φ x, x)) - v (WithLp.toLp 2 (φ y, y))| ^ 2 /
              ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * (1 / 2 + r))) ∂volume) ∂volume ≤
          ENNReal.ofReal C *
            domainH1PlusSEnergy (normalEpigraph φ) r hr0 (by linarith : r < 1) u := by
  set n : ℕ := Module.finrank ℝ E
  set d : ℕ := Module.finrank ℝ (WithLp 2 (ℝ × E))
  have hd_eq : d = n + 1 := finrank_withLp_prod_real E
  set A : ℝ := (K : ℝ) + 1
  have hA_pos : 0 < A := by positivity
  set v₀ : ℝ := (volume (Metric.ball (0 : E) 1)).toReal
  have hv₀ : 0 ≤ v₀ := ENNReal.toReal_nonneg
  have hα1 : 0 < 1 + 2 * r := by linarith
  have hα2 : 0 < 2 * r := by linarith
  have h1α1 : 0 < 1 - (2 : ℝ) ^ (-(1 + 2 * r)) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have h1α2 : 0 < 1 - (2 : ℝ) ^ (-(2 * r)) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  set Ctail1 : ℝ := (2 : ℝ) ^ n * v₀ / (1 - (2 : ℝ) ^ (-(1 + 2 * r)))
  set Ctail2 : ℝ := (2 : ℝ) ^ n * v₀ / (1 - (2 : ℝ) ^ (-(2 * r)))
  obtain ⟨Chardy, hChardy_nn, hHardy⟩ :=
    epigraph_fractional_hardy_le (Y := WithLp 2 (ℝ × E)) hφ hr0 hrhalf (R := 3 * A) (by positivity)
  set Cfar : ℝ := 4 * (1 + (K : ℝ)) ^ 2 * Ctail1
  set Cnear : ℝ := 15 * A * Ctail2 * (3 * A) ^ (2 * r) * Chardy
  refine ⟨Cfar + Cnear, by positivity, fun v hv u hu_val hu_grad ↦ ?_⟩
  have hexp_eq : (n : ℝ) + 2 * (1 / 2 + r) = (n : ℝ) + (1 + 2 * r) := by ring
  let g : E → ℝ := fun x ↦ v (WithLp.toLp 2 (φ x, x))
  have hg_cont : Continuous g := hv.continuous.comp
    ((WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp (φ.continuous.prodMk continuous_id))
  -- Change variable `y = x + h` and swap `x` and `h`.
  have hswap : ∫⁻ x : E, (∫⁻ y : E, ENNReal.ofReal
        (|g x - g y| ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * (1 / 2 + r))) ∂volume) ∂volume =
      ∫⁻ h : E, (∫⁻ x : E, ENNReal.ofReal
        (|g x - g (x + h)| ^ 2 / ‖h‖ ^ ((n : ℝ) + 2 * (1 / 2 + r))) ∂volume) ∂volume := by
    calc _ = ∫⁻ x : E, (∫⁻ h : E, ENNReal.ofReal
          (|g x - g (x + h)| ^ 2 / ‖h‖ ^ ((n : ℝ) + 2 * (1 / 2 + r))) ∂volume) ∂volume := by
          refine lintegral_congr fun x ↦ ?_
          rw [← (measurePreserving_add_left (volume : Measure E) x).lintegral_comp_emb
            (measurableEmbedding_addLeft x)]
          refine lintegral_congr fun h ↦ ?_
          rw [sub_add_cancel_left, norm_neg]
      _ = _ := by
          refine lintegral_lintegral_swap ?_
          have hm1 : Measurable fun p : E × E ↦ g p.1 := hg_cont.measurable.comp measurable_fst
          have hm2 : Measurable fun p : E × E ↦ g (p.1 + p.2) :=
            hg_cont.measurable.comp (measurable_fst.add measurable_snd)
          have hm3 : Measurable fun p : E × E ↦ ‖p.2‖ ^ ((n : ℝ) + 2 * (1 / 2 + r)) :=
            (continuous_norm.measurable.comp measurable_snd).pow_const _
          exact (((continuous_abs.measurable.comp (hm1.sub hm2)).pow_const 2).div
            hm3).ennreal_ofReal.aemeasurable
  rw [show (∫⁻ x : E, (∫⁻ y : E, ENNReal.ofReal
        (|v (WithLp.toLp 2 (φ x, x)) - v (WithLp.toLp 2 (φ y, y))| ^ 2 /
          ‖x - y‖ ^ ((n : ℝ) + 2 * (1 / 2 + r))) ∂volume) ∂volume) =
      ∫⁻ x : E, (∫⁻ y : E, ENNReal.ofReal
        (|g x - g y| ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * (1 / 2 + r))) ∂volume) ∂volume from rfl,
    hswap]
  have hs_meas : MeasurableSet {h : E | ‖h‖ < 1} :=
    measurableSet_lt continuous_norm.measurable measurable_const
  have hcompl : ({h : E | ‖h‖ < 1} : Set E)ᶜ = {h : E | 1 ≤ ‖h‖} := by
    ext h; simp
  rw [← lintegral_add_compl _ hs_meas, hcompl]
  -- **Far-field region `1 ≤ ‖h‖`** using the `H¹ → L²` epigraph trace bound.
  have hL2_g : ∫⁻ x : E, ENNReal.ofReal (|g x| ^ 2) ∂volume ≤
      ENNReal.ofReal ((1 + (K : ℝ)) ^ 2 * ‖u‖ ^ 2) := by
    have htr_ae : (W1p.normalEpigraphTrace ENNReal.ofNat_ne_top hφ u : E → ℝ) =ᵐ[volume] g := by
      filter_upwards [W1p.normalEpigraphTrace_apply_ae_of_continuousOn ENNReal.ofNat_ne_top hφ
        hv.continuous.continuousOn hu_val] with x hx
      have hγ : normalGraphEmbedding φ x = WithLp.toLp 2 (φ x, x) :=
        (WithLp.ext_iff 2).2
          (Prod.ext (normalGraphEmbedding_fst φ x) (normalGraphEmbedding_snd φ x))
      rw [hx, hγ]
    have hcongr : (fun x ↦ ENNReal.ofReal (|g x| ^ 2)) =ᵐ[volume]
        fun x ↦ ENNReal.ofReal (‖W1p.normalEpigraphTrace ENNReal.ofNat_ne_top hφ u x‖ ^ 2) :=
      htr_ae.symm.mono fun _ hx ↦ by dsimp only; rw [hx, Real.norm_eq_abs]
    rw [lintegral_congr_ae hcongr, lintegral_ofReal_norm_sq_lp_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖W1p.normalEpigraphTrace ENNReal.ofNat_ne_top hφ u‖ ^ 2
        ≤ ((1 + (K : ℝ)) * ‖u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (W1p.norm_normalEpigraphTrace_two_le hφ u) 2
      _ = (1 + (K : ℝ)) ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ 2
  have hIfar : ∫⁻ h in {h : E | 1 ≤ ‖h‖},
      (∫⁻ x : E, ENNReal.ofReal (|g x - g (x + h)| ^ 2 /
        ‖h‖ ^ ((n : ℝ) + 2 * (1 / 2 + r))) ∂volume) ∂volume ≤
      ENNReal.ofReal Cfar *
        domainH1PlusSEnergy (normalEpigraph φ) r hr0 (by linarith : r < 1) u := by
    have hstep_far : ∀ h ∈ {h : E | 1 ≤ ‖h‖},
        ∫⁻ x : E, ENNReal.ofReal (|g x - g (x + h)| ^ 2 /
          ‖h‖ ^ ((n : ℝ) + 2 * (1 / 2 + r))) ∂volume ≤
        ENNReal.ofReal (4 * (1 + (K : ℝ)) ^ 2 * ‖u‖ ^ 2) *
          ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + (1 + 2 * r))) := by
      intro h hh
      have hpos : 0 < ‖h‖ := lt_of_lt_of_le zero_lt_one hh
      have hpull : ∫⁻ x : E, ENNReal.ofReal (|g x - g (x + h)| ^ 2 /
            ‖h‖ ^ ((n : ℝ) + 2 * (1 / 2 + r))) ∂volume =
          ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + (1 + 2 * r))) *
            ∫⁻ x : E, ENNReal.ofReal (|g x - g (x + h)| ^ 2) ∂volume := by
        rw [hexp_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]
      have hdiff_g : ∫⁻ x : E, ENNReal.ofReal (|g x - g (x + h)| ^ 2) ∂volume ≤
          ENNReal.ofReal (4 * (1 + (K : ℝ)) ^ 2 * ‖u‖ ^ 2) := by
        have hshift : ∫⁻ x : E, ENNReal.ofReal (|g (x + h)| ^ 2) ∂volume =
            ∫⁻ x : E, ENNReal.ofReal (|g x| ^ 2) ∂volume :=
          (measurePreserving_add_right (volume : Measure E) h).lintegral_comp_emb
            (measurableEmbedding_addRight h) (fun x ↦ ENNReal.ofReal (|g x| ^ 2))
        calc ∫⁻ x : E, ENNReal.ofReal (|g x - g (x + h)| ^ 2) ∂volume
            ≤ ∫⁻ x : E, (ENNReal.ofReal 2 * ENNReal.ofReal (|g x| ^ 2) +
                ENNReal.ofReal 2 * ENNReal.ofReal (|g (x + h)| ^ 2)) ∂volume := by
              refine lintegral_mono fun x ↦ ?_
              rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              nlinarith [sq_nonneg (g x + g (x + h)), sq_abs (g x - g (x + h)),
                sq_abs (g x), sq_abs (g (x + h))]
          _ = ENNReal.ofReal 2 * ∫⁻ x : E, ENNReal.ofReal (|g x| ^ 2) ∂volume +
                ENNReal.ofReal 2 * ∫⁻ x : E, ENNReal.ofReal (|g (x + h)| ^ 2) ∂volume := by
              rw [lintegral_add_left, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact (((continuous_abs.measurable.comp
                hg_cont.measurable).pow_const 2).ennreal_ofReal).const_mul _
          _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal ((1 + (K : ℝ)) ^ 2 * ‖u‖ ^ 2) +
                ENNReal.ofReal 2 * ENNReal.ofReal ((1 + (K : ℝ)) ^ 2 * ‖u‖ ^ 2) := by
              rw [hshift]
              gcongr
          _ = ENNReal.ofReal (4 * (1 + (K : ℝ)) ^ 2 * ‖u‖ ^ 2) := by
              rw [← ENNReal.ofReal_mul (by norm_num),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1
              ring
      rw [hpull, mul_comm (ENNReal.ofReal (4 * (1 + (K : ℝ)) ^ 2 * ‖u‖ ^ 2))]
      gcongr
    calc ∫⁻ h in {h : E | 1 ≤ ‖h‖},
          (∫⁻ x : E, ENNReal.ofReal (|g x - g (x + h)| ^ 2 /
            ‖h‖ ^ ((n : ℝ) + 2 * (1 / 2 + r))) ∂volume) ∂volume
        ≤ ∫⁻ h in {h : E | 1 ≤ ‖h‖},
            ENNReal.ofReal (4 * (1 + (K : ℝ)) ^ 2 * ‖u‖ ^ 2) *
              ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + (1 + 2 * r))) ∂volume :=
          setLIntegral_mono' (measurableSet_le measurable_const continuous_norm.measurable)
            hstep_far
      _ = ENNReal.ofReal (4 * (1 + (K : ℝ)) ^ 2 * ‖u‖ ^ 2) *
            ∫⁻ h in {h : E | 1 ≤ ‖h‖},
              ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + (1 + 2 * r))) ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (4 * (1 + (K : ℝ)) ^ 2 * ‖u‖ ^ 2) *
            ENNReal.ofReal (Ctail1 * (1 : ℝ) ^ (-(1 + 2 * r))) := by
          gcongr
          exact lintegral_inv_norm_rpow_tail_le (V := E) hα1 zero_lt_one
      _ = ENNReal.ofReal Cfar * ENNReal.ofReal (‖u‖ ^ 2) := by
          rw [Real.one_rpow, mul_one, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          simp only [Cfar]
          ring
      _ ≤ ENNReal.ofReal Cfar *
            domainH1PlusSEnergy (normalEpigraph φ) r hr0 (by linarith : r < 1) u := by
          rw [domainH1PlusSEnergy_def]
          exact mul_le_mul_right le_self_add _
  -- **Near-field region `‖h‖ < 1`** via 3-leg averaging and the epigraph Hardy inequality.
  have hInear : ∫⁻ h in {h : E | ‖h‖ < 1},
      (∫⁻ x : E, ENNReal.ofReal (|g x - g (x + h)| ^ 2 /
        ‖h‖ ^ ((n : ℝ) + 2 * (1 / 2 + r))) ∂volume) ∂volume ≤
      ENNReal.ofReal Cnear *
        domainH1PlusSEnergy (normalEpigraph φ) r hr0 (by linarith : r < 1) u := by
    let Φg : ℝ → E → ℝ≥0∞ := fun s z ↦
      ENNReal.ofReal (‖∇ v (WithLp.toLp 2 (φ z + s, z))‖ ^ 2)
    have hΦg_cont : Continuous (Function.uncurry Φg) := by
      have hmap : Continuous fun p : ℝ × E ↦ WithLp.toLp 2 (φ p.2 + p.1, p.2) :=
        (WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp
          (((φ.continuous.comp continuous_snd).add continuous_fst).prodMk continuous_snd)
      exact ENNReal.continuous_ofReal.comp
        (((continuous_gradient_of_contDiff hv).comp hmap).norm.pow 2)
    let Hs : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ z : E, Φg s z ∂volume
    have hHs_meas : Measurable Hs := hΦg_cont.measurable.lintegral_prod_right'
    have hzero : volume ({(0 : E)} : Set E) = 0 := by simp
    have hrm0 : ∫⁻ h in {h : E | ‖h‖ < 1},
        (∫⁻ x : E, ENNReal.ofReal (|g x - g (x + h)| ^ 2 /
          ‖h‖ ^ ((n : ℝ) + 2 * (1 / 2 + r))) ∂volume) ∂volume =
        ∫⁻ h in {h : E | 0 < ‖h‖ ∧ ‖h‖ < 1},
          (∫⁻ x : E, ENNReal.ofReal (|g x - g (x + h)| ^ 2 /
            ‖h‖ ^ ((n : ℝ) + 2 * (1 / 2 + r))) ∂volume) ∂volume := by
      have hae_set : ({h : E | ‖h‖ < 1} : Set E) =ᵐ[volume] {h : E | 0 < ‖h‖ ∧ ‖h‖ < 1} := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun h hh ↦ ?_) hzero, measure_mono_null (fun h hh ↦ ?_) hzero⟩
        · rcases hh with ⟨h1, h2⟩
          have h0 : ‖h‖ = 0 := le_antisymm (not_lt.1 fun hpos ↦ h2 ⟨hpos, h1⟩) (norm_nonneg h)
          exact mem_singleton_iff.2 (norm_eq_zero.1 h0)
        · exact absurd hh.1.2 hh.2
      rw [Measure.restrict_congr_set hae_set]
    rw [hrm0]
    have hnear_swap : ∫⁻ h in {h : E | 0 < ‖h‖ ∧ ‖h‖ < 1},
        (∫⁻ x : E, ENNReal.ofReal (|g x - g (x + h)| ^ 2 /
          ‖h‖ ^ ((n : ℝ) + 2 * (1 / 2 + r))) ∂volume) ∂volume ≤
        ENNReal.ofReal (15 * A * Ctail2 * (3 * A) ^ (2 * r)) *
          ∫⁻ s in Ioo (0 : ℝ) (3 * A), ENNReal.ofReal (s ^ (-2 * r)) * Hs s ∂volume := by
      have hset_meas : MeasurableSet {h : E | 0 < ‖h‖ ∧ ‖h‖ < 1} :=
        (measurableSet_lt measurable_const continuous_norm.measurable).inter
          (measurableSet_lt continuous_norm.measurable measurable_const)
      have h1 : ∫⁻ h in {h : E | 0 < ‖h‖ ∧ ‖h‖ < 1},
            (∫⁻ x : E, ENNReal.ofReal (|g x - g (x + h)| ^ 2 /
              ‖h‖ ^ ((n : ℝ) + 2 * (1 / 2 + r))) ∂volume) ∂volume ≤
          ENNReal.ofReal (15 * A) *
            ∫⁻ h in {h : E | 0 < ‖h‖ ∧ ‖h‖ < 1},
              (∫⁻ s in Ioo (0 : ℝ) (3 * A),
                (if s < 3 * A * ‖h‖
                  then ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + 2 * r)) * Hs s else 0) ∂volume)
              ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' hset_meas fun h hh ↦ ?_
        have hpos : 0 < ‖h‖ := hh.1
        have hpull : ∫⁻ x : E, ENNReal.ofReal (|g x - g (x + h)| ^ 2 /
              ‖h‖ ^ ((n : ℝ) + 2 * (1 / 2 + r))) ∂volume =
            ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + 2 * (1 / 2 + r))) *
              ∫⁻ x : E, ENNReal.ofReal (|g x - g (x + h)| ^ 2) ∂volume := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun x ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]
        have hsimp_pow : (1 / ‖h‖ ^ ((n : ℝ) + 2 * (1 / 2 + r))) * (15 * A * ‖h‖) =
            (15 * A) * (1 / ‖h‖ ^ ((n : ℝ) + 2 * r)) := by
          have hexp : (n : ℝ) + 2 * (1 / 2 + r) = ((n : ℝ) + 2 * r) + 1 := by ring
          rw [hexp, Real.rpow_add hpos, Real.rpow_one]
          have hne : ‖h‖ ^ ((n : ℝ) + 2 * r) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
          field_simp [hpos.ne', hne]
        calc _ = ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + 2 * (1 / 2 + r))) *
                ∫⁻ x : E, ENNReal.ofReal (|g x - g (x + h)| ^ 2) ∂volume := hpull
          _ ≤ ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + 2 * (1 / 2 + r))) *
                (ENNReal.ofReal (15 * A * ‖h‖) *
                  ∫⁻ s in Ioo (0 : ℝ) (3 * A * ‖h‖), Hs s ∂volume) :=
              mul_le_mul_right (epigraph_smooth_near_diff_le hφ hv hpos) _
          _ = ENNReal.ofReal (15 * A) *
                (ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + 2 * r)) *
                  ∫⁻ s in Ioo (0 : ℝ) (3 * A * ‖h‖), Hs s ∂volume) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hsimp_pow,
                ENNReal.ofReal_mul (by positivity), mul_assoc]
          _ = ENNReal.ofReal (15 * A) *
                ∫⁻ s in Ioo (0 : ℝ) (3 * A),
                  (if s < 3 * A * ‖h‖
                    then ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + 2 * r)) * Hs s else 0) ∂volume := by
              congr 1
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                ← lintegral_indicator measurableSet_Ioo]
              have hsub : Ioo (0 : ℝ) (3 * A * ‖h‖) ⊆ Ioo (0 : ℝ) (3 * A) :=
                Ioo_subset_Ioo_right (by nlinarith [hh.2])
              rw [← setLIntegral_eq_of_support_subset
                (fun s hs ↦ hsub (support_indicator_subset hs))]
              refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
              by_cases hlt : s < 3 * A * ‖h‖
              · have hmem : s ∈ Ioo (0 : ℝ) (3 * A * ‖h‖) := ⟨hs.1, hlt⟩
                simp only [hlt, ↓reduceIte, indicator_of_mem hmem]
              · have hnot : s ∉ Ioo (0 : ℝ) (3 * A * ‖h‖) := fun hmem ↦ hlt hmem.2
                simp only [hlt, ↓reduceIte, indicator_of_notMem hnot]
      have hm_hs : Measurable fun p : E × ℝ ↦
          if p.2 < 3 * A * ‖p.1‖
            then ENNReal.ofReal (1 / ‖p.1‖ ^ ((n : ℝ) + 2 * r)) * Hs p.2 else 0 := by
        refine Measurable.ite ?_ ?_ measurable_const
        · exact measurableSet_lt measurable_snd
            ((continuous_norm.measurable.comp measurable_fst).const_mul _)
        · have h1m : Measurable fun p : E × ℝ ↦ ‖p.1‖ ^ ((n : ℝ) + 2 * r) :=
            (continuous_norm.measurable.comp measurable_fst).pow_const ((n : ℝ) + 2 * r)
          exact ((measurable_const.div h1m).ennreal_ofReal).mul (hHs_meas.comp measurable_snd)
      refine h1.trans ?_
      rw [lintegral_lintegral_swap hm_hs.aemeasurable,
        show ENNReal.ofReal (15 * A * Ctail2 * (3 * A) ^ (2 * r)) =
          ENNReal.ofReal (15 * A) * ENNReal.ofReal (Ctail2 * (3 * A) ^ (2 * r)) by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring,
        mul_assoc]
      refine mul_le_mul_right ?_ _
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
      have hs_pos : 0 < s := hs.1
      have hR_pos : 0 < s / (3 * A) := by positivity
      have hinner_h : ∫⁻ h in {h : E | 0 < ‖h‖ ∧ ‖h‖ < 1},
            (if s < 3 * A * ‖h‖
              then ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + 2 * r)) * Hs s else 0) ∂volume ≤
          (∫⁻ h in {h : E | s / (3 * A) ≤ ‖h‖},
            ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + 2 * r)) ∂volume) * Hs s := by
        have hmeas_k : Measurable fun h : E ↦
            ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + 2 * r)) :=
          (measurable_const.div (continuous_norm.measurable.pow_const _)).ennreal_ofReal
        rw [← lintegral_mul_const _ hmeas_k]
        rw [← lintegral_indicator hset_meas,
          ← lintegral_indicator (measurableSet_le measurable_const continuous_norm.measurable)]
        refine lintegral_mono fun h ↦ ?_
        by_cases hh : h ∈ {h : E | 0 < ‖h‖ ∧ ‖h‖ < 1}
        · rw [indicator_of_mem hh]
          by_cases hlt : s < 3 * A * ‖h‖
          · have hge : h ∈ {h : E | s / (3 * A) ≤ ‖h‖} := by
              rw [mem_ofPred_eq, div_le_iff₀ (show (0 : ℝ) < 3 * A by positivity)]
              linarith
            simp only [hlt, ↓reduceIte, indicator_of_mem hge, le_rfl]
          · simp only [hlt, ↓reduceIte, zero_le]
        · rw [indicator_of_notMem hh]
          exact zero_le
      calc _ ≤ (∫⁻ h in {h : E | s / (3 * A) ≤ ‖h‖},
              ENNReal.ofReal (1 / ‖h‖ ^ ((n : ℝ) + 2 * r)) ∂volume) * Hs s := hinner_h
        _ ≤ ENNReal.ofReal (Ctail2 * (s / (3 * A)) ^ (-(2 * r))) * Hs s := by
            gcongr
            exact lintegral_inv_norm_rpow_tail_le (V := E) hα2 hR_pos
        _ = ENNReal.ofReal (Ctail2 * (3 * A) ^ (2 * r)) *
              (ENNReal.ofReal (s ^ (-2 * r)) * Hs s) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            rw [Real.div_rpow hs_pos.le (by positivity), div_eq_mul_inv,
              ← Real.rpow_neg (by positivity), neg_neg, show -(2 * r) = -2 * r by ring]
            ring
    have hhardy_v := hHardy (∇ v) (continuous_gradient_of_contDiff hv).measurable
    have hHs_eq : ∫⁻ s in Ioo (0 : ℝ) (3 * A), ENNReal.ofReal (s ^ (-2 * r)) * Hs s ∂volume =
        ∫⁻ s in Ioo (0 : ℝ) (3 * A),
          (∫⁻ x : E, ENNReal.ofReal (s ^ (-2 * r) *
            ‖∇ v (WithLp.toLp 2 (φ x + s, x))‖ ^ 2) ∂volume) ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _)]
    have hL2_grad : ∫⁻ p in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))),
        ENNReal.ofReal (‖∇ v p‖ ^ 2) ∂volume ≤ ENNReal.ofReal (‖u‖ ^ 2) := by
      have hae : (fun p ↦ ENNReal.ofReal (‖∇ v p‖ ^ 2)) =ᵐ[volume.restrict (normalEpigraph φ)]
          fun p ↦ ENNReal.ofReal (‖W1p.gradient u p‖ ^ 2) :=
        hu_grad.symm.mono fun _ hx ↦ by dsimp only; rw [hx]
      rw [lintegral_congr_ae hae, lintegral_ofReal_norm_sq_lp_eq]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (W1p.norm_gradient_le u) 2)
    have hSlob_grad : ∫⁻ p in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))),
        (∫⁻ q in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))),
          ENNReal.ofReal (‖∇ v p - ∇ v q‖ ^ 2 / ‖p - q‖ ^ ((d : ℝ) + 2 * r)) ∂volume) ∂volume =
        ∫⁻ p in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))),
          (∫⁻ q in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))),
            ENNReal.ofReal (‖W1p.gradient u p - W1p.gradient u q‖ ^ 2 /
              ‖p - q‖ ^ ((d : ℝ) + 2 * r)) ∂volume) ∂volume := by
      refine lintegral_congr_ae ?_
      filter_upwards [hu_grad] with p hp
      refine lintegral_congr_ae ?_
      filter_upwards [hu_grad] with q hq
      rw [← hp, ← hq]
    calc _ ≤ ENNReal.ofReal (15 * A * Ctail2 * (3 * A) ^ (2 * r)) *
            ∫⁻ s in Ioo (0 : ℝ) (3 * A), ENNReal.ofReal (s ^ (-2 * r)) * Hs s ∂volume := hnear_swap
      _ ≤ ENNReal.ofReal (15 * A * Ctail2 * (3 * A) ^ (2 * r)) *
            (ENNReal.ofReal Chardy *
              (∫⁻ p in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))),
                  ENNReal.ofReal (‖∇ v p‖ ^ 2) ∂volume +
                ∫⁻ p in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))),
                  (∫⁻ q in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))),
                    ENNReal.ofReal (‖∇ v p - ∇ v q‖ ^ 2 / ‖p - q‖ ^ ((d : ℝ) + 2 * r)) ∂volume)
                  ∂volume)) := by
          rw [hHs_eq]
          exact mul_le_mul_right hhardy_v _
      _ ≤ ENNReal.ofReal (15 * A * Ctail2 * (3 * A) ^ (2 * r)) *
            (ENNReal.ofReal Chardy *
              domainH1PlusSEnergy (normalEpigraph φ) r hr0 (by linarith : r < 1) u) := by
          rw [hSlob_grad, domainH1PlusSEnergy_def]
          gcongr
      _ = ENNReal.ofReal Cnear *
            domainH1PlusSEnergy (normalEpigraph φ) r hr0 (by linarith : r < 1) u := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  calc _ ≤ ENNReal.ofReal Cnear *
          domainH1PlusSEnergy (normalEpigraph φ) r hr0 (by linarith : r < 1) u +
        ENNReal.ofReal Cfar *
          domainH1PlusSEnergy (normalEpigraph φ) r hr0 (by linarith : r < 1) u :=
        add_le_add hInear hIfar
    _ = ENNReal.ofReal (Cfar + Cnear) *
          domainH1PlusSEnergy (normalEpigraph φ) r hr0 (by linarith : r < 1) u := by
        rw [← add_mul, add_comm (ENNReal.ofReal Cnear),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

end EpigraphSmoothTrace

end PolyhedralSteklovRegularity.EpigraphSmoothTrace
