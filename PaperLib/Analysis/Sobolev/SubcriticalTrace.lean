/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.WeightedRobinSteklov.Trace

import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
import TauCeti.Analysis.Sobolev.Trace.Estimate
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Subcritical Boundary Trace Compactness on Bounded Lipschitz Domains

Under standard Lean axioms, this module proves subcritical boundary trace compactness on bounded
Lipschitz domains $\Omega \subseteq \mathbb{R}^N$ ($2 \le N$, $1 < p < N$, $1 \le r < p_*$) via
one-dimensional slicing, epigraph Fubini integration, Lipschitz chart surface bounds, and Hölder
interpolation at $\mu_s = (s - 1) p / (p - 1) \in (p, p^*)$, establishing cross-exponent
compatibility and identification with `Sobolev.euclideanFrontierTraceL` at $r = p$.

## Main declarations

* `Sobolev.subcriticalBoundaryTraceL`, `Sobolev.isCompactOperator_subcriticalBoundaryTraceL`,
  `Sobolev.subcriticalBoundaryTraceL_restrictL_ofTestFunction_ae`,
  `Sobolev.subcriticalBoundaryTraceL_eq_euclideanFrontierTraceL`,
  `Sobolev.subcriticalBoundaryTraceL_ae_eq_of_le`,
  `Sobolev.subcriticalBoundaryTraceL_ae_eq_euclideanFrontierTraceL`,
  `Sobolev.subcriticalBoundaryTraceL_ae_eq_of_continuousOn`,
  `Sobolev.isCompactOperator_subcriticalBoundaryTraceL_unitBall_three`.
-/

public section

noncomputable section

namespace Sobolev

open Bornology Filter MeasureTheory Metric Module PaperLib.Analysis.Sobolev Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Finite-Measure $L^p$ Inclusion and Test-Function Transport Helpers -/

section Helpers

private def lpOfExponentLECLM {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] (hq : q₁ ≤ q₂) :
    Lp ℝ q₂ μ →L[ℝ] Lp ℝ q₁ μ := by
  let toLinear : Lp ℝ q₂ μ →ₗ[ℝ] Lp ℝ q₁ μ :=
    { toFun := fun f ↦ ⟨f.1, Lp.antitone hq f.2⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  have hexp : 0 ≤ 1 / q₁.toReal - 1 / q₂.toReal := by
    rcases eq_or_ne q₂ ∞ with rfl | hq₂
    · simp only [ENNReal.toReal_top, div_zero, sub_zero]; positivity
    · exact sub_nonneg.mpr (one_div_le_one_div_of_le
        (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' (ne_top_of_le_ne_top hq₂ hq))
        (ENNReal.toReal_mono hq₂ hq))
  refine LinearMap.mkContinuous toLinear ((μ univ ^ (1 / q₁.toReal - 1 / q₂.toReal)).toReal)
    fun f ↦ ?_
  have hcoe : (toLinear f : α → ℝ) = f := rfl
  calc ‖toLinear f‖ = (eLpNorm (toLinear f) q₁ μ).toReal := Lp.norm_def _
    _ = (eLpNorm f q₁ μ).toReal := by rw [hcoe]
    _ ≤ (eLpNorm f q₂ μ * μ univ ^ (1 / q₁.toReal - 1 / q₂.toReal)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f)
          (ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top μ univ)))
          (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq (Lp.aestronglyMeasurable f))
    _ = (μ univ ^ (1 / q₁.toReal - 1 / q₂.toReal)).toReal * ‖f‖ := by
        rw [ENNReal.toReal_mul, Lp.norm_def, mul_comm]

private theorem coeFn_lpOfExponentLECLM {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] (hq : q₁ ≤ q₂)
    (f : Lp ℝ q₂ μ) : (lpOfExponentLECLM μ hq f : α → ℝ) = f := rfl

private theorem norm_rpow_eq_integral_abs_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : ℝ} (hs0 : 0 < s) (f : Lp ℝ (ENNReal.ofReal s) μ) :
    ‖f‖ ^ s = ∫ x, |f x| ^ s ∂μ := by
  have h := Lp.integral_norm_rpow_eq_norm_rpow
    (ENNReal.ofReal_pos.mpr hs0).ne' ENNReal.ofReal_ne_top f
  rw [ENNReal.toReal_ofReal hs0.le] at h
  simpa only [Real.norm_eq_abs] using h.symm

private def pushforwardTestFunction {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (φ : 𝓓((⊤ : Opens E), ℝ)) : 𝓓((⊤ : Opens F), ℝ) :=
  e.toContinuousLinearEquiv.transportTestFunction
    (V := (⊤ : Opens E)) (Ω := (⊤ : Opens F)) (mapsTo_univ _ _) φ

private theorem pushforwardTestFunction_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (φ : 𝓓((⊤ : Opens E), ℝ)) (x : E) :
    pushforwardTestFunction e φ (e x) = φ x := by
  dsimp only [pushforwardTestFunction]; rw [ContinuousLinearEquiv.transportTestFunction_apply]
  exact congrArg φ (e.symm_apply_apply x)

private theorem norm_fderiv_pushforwardTestFunction_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (φ : 𝓓((⊤ : Opens E), ℝ)) (x : E) :
    ‖fderiv ℝ (pushforwardTestFunction e φ : F → ℝ) (e x)‖ = ‖fderiv ℝ (φ : E → ℝ) x‖ := by
  dsimp only [pushforwardTestFunction]; rw [ContinuousLinearEquiv.fderiv_transportTestFunction]
  rw [show e.toContinuousLinearEquiv.symm (e x) = x from e.symm_apply_apply x]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ e.symm

private theorem exists_compact_extendOfNorm {D E F G : Type*}
    [AddCommGroup D] [Module ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (Bₗ : D →ₗ[ℝ] F) (Rₗ : D →ₗ[ℝ] E) (S : E →L[ℝ] G)
    (hdense : DenseRange Rₗ) (hS : IsCompactOperator S) {C s : ℝ} (hC : 0 ≤ C) (hs : 1 < s)
    (hmult : ∀ φ : D, ‖Bₗ φ‖ ≤ C * ‖S (Rₗ φ)‖ ^ (1 - 1 / s) * ‖Rₗ φ‖ ^ (1 / s)) :
    ∃ T : E →L[ℝ] F, IsCompactOperator T ∧ ∀ φ : D, T (Rₗ φ) = Bₗ φ := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hθ0 : 0 ≤ 1 / s := by positivity
  have hθ1 : 1 / s < 1 := (div_lt_one hs0).mpr hs
  have h1m : 0 ≤ 1 - 1 / s := sub_nonneg.mpr hθ1.le
  have hlin : ∀ φ : D, ‖Bₗ φ‖ ≤ (C * ‖S‖ ^ (1 - 1 / s)) * ‖Rₗ φ‖ := fun φ ↦ by
    have hS_le : ‖S (Rₗ φ)‖ ^ (1 - 1 / s) ≤ ‖S‖ ^ (1 - 1 / s) * ‖Rₗ φ‖ ^ (1 - 1 / s) := by
      rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (S.le_opNorm _) h1m
    calc ‖Bₗ φ‖ ≤ C * ‖S (Rₗ φ)‖ ^ (1 - 1 / s) * ‖Rₗ φ‖ ^ (1 / s) := hmult φ
      _ ≤ C * (‖S‖ ^ (1 - 1 / s) * ‖Rₗ φ‖ ^ (1 - 1 / s)) * ‖Rₗ φ‖ ^ (1 / s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_le hC) (by positivity)
      _ = (C * ‖S‖ ^ (1 - 1 / s)) * (‖Rₗ φ‖ ^ (1 - 1 / s) * ‖Rₗ φ‖ ^ (1 / s)) := by ring
      _ = (C * ‖S‖ ^ (1 - 1 / s)) * ‖Rₗ φ‖ := by
          rw [← Real.rpow_add' (norm_nonneg _) (by linarith), sub_add_cancel, Real.rpow_one]
  let T := Bₗ.extendOfNorm Rₗ
  have hT_eq : ∀ φ : D, T (Rₗ φ) = Bₗ φ := Bₗ.extendOfNorm_eq hdense ⟨_, hlin⟩
  have hT_mult : ∀ u : E, ‖T u‖ ≤ C * ‖S u‖ ^ (1 - 1 / s) * ‖u‖ ^ (1 / s) := fun u ↦
    hdense.induction_on u (isClosed_le T.continuous.norm (((continuous_const.mul
      (S.continuous.norm.rpow_const fun _ ↦ Or.inr h1m)).mul
      (continuous_norm.rpow_const fun _ ↦ Or.inr hθ0))))
      fun φ ↦ (congrArg norm (hT_eq φ)).trans_le (hmult φ)
  exact ⟨T, hS.of_norm_le_mul_rpow_mul_rpow (T₀ := S.toLinearMap) (T := T.toLinearMap) (C := C)
    (ContinuousLinearMap.id ℝ E) hθ0 hθ1 hT_mult, hT_eq⟩

end Helpers

/-! ### 2. Multiplicative Boundary Trace Estimate and Subcritical Trace Compactness -/

section SubcriticalBoundaryTrace

private theorem abs_rpow_le_integral_Ioi_mul_deriv {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hsupp : HasCompactSupport h) (a : ℝ) {s : ℝ} (hs : 1 < s) :
    |h a| ^ s ≤ ∫ t in Ioi a, s * |h t| ^ (s - 1) * |deriv h t| := by
  have hs0 : s ≠ 0 := (zero_lt_one.trans hs).ne'
  have hv : ContDiff ℝ 1 (fun t ↦ ‖h t‖ ^ s) := hh.norm_rpow hs
  have hvs : HasCompactSupport (fun t ↦ ‖h t‖ ^ s) :=
    hsupp.mono fun t ht hzero ↦ ht (by simp [hzero, hs0])
  have hi := hvs.integral_Ioi_deriv_eq hv a
  have hdv : Integrable (fun t ↦ deriv (fun t ↦ ‖h t‖ ^ s) t) volume :=
    (hv.continuous_deriv le_rfl).integrable_of_hasCompactSupport hvs.deriv
  have hrhs_cont : Continuous (fun t ↦ s * |h t| ^ (s - 1) * |deriv h t|) :=
    (continuous_const.mul (hh.continuous.abs.rpow_const
      fun _ ↦ Or.inr (sub_nonneg.mpr hs.le))).mul (hh.continuous_deriv le_rfl).abs
  have hrhs_supp : HasCompactSupport (fun t ↦ s * |h t| ^ (s - 1) * |deriv h t|) :=
    hsupp.deriv.mono fun t ht hz ↦ ht (by simp [hz])
  have hrhs_int : Integrable (fun t ↦ s * |h t| ^ (s - 1) * |deriv h t|) volume :=
    hrhs_cont.integrable_of_hasCompactSupport hrhs_supp
  calc |h a| ^ s = ∫ t in Ioi a, -deriv (fun t ↦ ‖h t‖ ^ s) t := by
        rw [integral_neg, hi, neg_neg, Real.norm_eq_abs]
    _ ≤ ∫ t in Ioi a, s * |h t| ^ (s - 1) * |deriv h t| := by
        refine integral_mono hdv.neg.integrableOn hrhs_int.integrableOn fun t ↦ ?_
        have hd := norm_fderiv_norm_rpow_le (hh.differentiable one_ne_zero) (x := t) hs
        rw [← norm_deriv_eq_norm_fderiv, ← norm_deriv_eq_norm_fderiv] at hd
        simp only [Real.norm_eq_abs] at hd
        exact (neg_le_abs _).trans hd

private theorem integral_graph_abs_rpow_le_integral_epigraph
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Φ : WithLp 2 (ℝ × E) → ℝ} (hΦ : ContDiff ℝ 1 Φ) (hsupp : HasCompactSupport Φ)
    {φ : E → ℝ} (hφ : Continuous φ) {s : ℝ} (hs : 1 < s) :
    (∫ y : E, |Φ (WithLp.toLp 2 (φ y, y))| ^ s) ≤
      ∫ z : WithLp 2 (ℝ × E) in {z | φ z.snd < z.fst},
        s * |Φ z| ^ (s - 1) * ‖fderiv ℝ Φ z‖ := by
  set F : WithLp 2 (ℝ × E) → ℝ := fun z ↦ s * |Φ z| ^ (s - 1) * ‖fderiv ℝ Φ z‖
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  have hFc : Continuous F :=
    (continuous_const.mul (hΦ.continuous.abs.rpow_const fun _ ↦ Or.inr hs1.le)).mul
      (hΦ.continuous_fderiv one_ne_zero).norm
  have hFs : HasCompactSupport F :=
    (hsupp.fderiv ℝ).mono fun z hz h0 ↦ hz (by simp [F, h0])
  have hint : Integrable F volume := hFc.integrable_of_hasCompactSupport hFs
  let U : Set (WithLp 2 (ℝ × E)) := {z | φ z.snd < z.fst}
  have hU_open : IsOpen U :=
    isOpen_lt (hφ.comp (WithLp.continuous_snd 2 ℝ E)) (WithLp.continuous_fst 2 ℝ E)
  have hintU : Integrable (U.indicator F) volume := hint.indicator hU_open.measurableSet
  have hprod : Integrable (fun w : ℝ × E ↦ U.indicator F (WithLp.toLp 2 w))
      (volume.prod volume) :=
    (WithLp.volume_preserving_toLp ℝ E).integrable_comp hintU.aestronglyMeasurable |>.mpr hintU
  have hn1 : ‖(WithLp.toLp 2 (1, (0 : E)) : WithLp 2 (ℝ × E))‖ = 1 := by
    have hsq : ‖(WithLp.toLp 2 (1, (0 : E)) : WithLp 2 (ℝ × E))‖ ^ 2 = 1 ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hline (y : E) : |Φ (WithLp.toLp 2 (φ y, y))| ^ s ≤
      ∫ t : ℝ, U.indicator F (WithLp.toLp 2 (t, y)) := by
    have hiso : Isometry (fun t : ℝ ↦ WithLp.toLp 2 (t, y)) :=
      Isometry.of_dist_eq fun t₁ t₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        have hsq : ‖WithLp.toLp 2 (t₁, y) - WithLp.toLp 2 (t₂, y)‖ ^ 2 = ‖t₁ - t₂‖ ^ 2 := by
          rw [← WithLp.toLp_sub, WithLp.prod_norm_sq_eq_of_L2]; simp
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have he : Topology.IsClosedEmbedding (fun t : ℝ ↦ WithLp.toLp 2 (t, y)) :=
      hiso.isClosedEmbedding
    have hpath : ContDiff ℝ 1 (fun t : ℝ ↦ WithLp.toLp 2 (t, y)) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff).comp
        (contDiff_id.prodMk contDiff_const)
    have hg := hΦ.comp hpath
    have hgs := hsupp.comp_isClosedEmbedding he
    have hd (t : ℝ) : deriv (Φ ∘ fun r : ℝ ↦ WithLp.toLp 2 (r, y)) t =
        fderiv ℝ Φ (WithLp.toLp 2 (t, y)) (WithLp.toLp 2 (1, (0 : E))) := by
      have hp_deriv : HasDerivAt (fun r : ℝ ↦ WithLp.toLp 2 (r, y))
          (WithLp.toLp 2 (1, (0 : E))) t :=
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt).comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
      exact ((hΦ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hp_deriv).deriv
    have hslice : (∫ t : ℝ in Ioi (φ y), F (WithLp.toLp 2 (t, y))) =
        ∫ t : ℝ, U.indicator F (WithLp.toLp 2 (t, y)) := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      by_cases ht : φ y < t
      · rw [indicator_of_mem ht, indicator_of_mem (show WithLp.toLp 2 (t, y) ∈ U from ht)]
      · rw [indicator_of_notMem ht, indicator_of_notMem (show WithLp.toLp 2 (t, y) ∉ U from ht)]
    rw [← hslice]
    refine (abs_rpow_le_integral_Ioi_mul_deriv hg hgs (φ y) hs).trans
      (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
        ((hFc.comp he.continuous).integrable_of_hasCompactSupport
          (hFs.comp_isClosedEmbedding he)).integrableOn
        (Filter.Eventually.of_forall fun t ↦ ?_))
    have hb := (fderiv ℝ Φ (WithLp.toLp 2 (t, y))).le_opNorm (WithLp.toLp 2 (1, (0 : E)))
    rw [hn1, mul_one, Real.norm_eq_abs] at hb
    dsimp only [F, Function.comp_apply]; rw [hd t]; gcongr
  calc (∫ y : E, |Φ (WithLp.toLp 2 (φ y, y))| ^ s)
      ≤ ∫ y : E, ∫ t : ℝ, U.indicator F (WithLp.toLp 2 (t, y)) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
          hprod.integral_prod_right (Filter.Eventually.of_forall hline)
    _ = ∫ w : ℝ × E, U.indicator F (WithLp.toLp 2 w) ∂(volume.prod volume) :=
        (integral_prod_symm _ hprod).symm
    _ = ∫ z : WithLp 2 (ℝ × E), U.indicator F z := by
        simpa only [Measure.volume_eq_prod] using
          (WithLp.volume_preserving_toLp ℝ E).integral_comp
            (MeasurableEquiv.toLp 2 (ℝ × E)).measurableEmbedding (U.indicator F)
    _ = ∫ z : WithLp 2 (ℝ × E) in U, F z := integral_indicator hU_open.measurableSet

private theorem integral_chart_frontier_rpow_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω' : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b M : ℝ}
    (hchart : (Ω' : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    (hs_supp : tsupport ψ ⊆ e ⁻¹' TauCeti.normalCylinder a b)
    {s : ℝ} (hs : 1 < s) (χ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    (∫ x, |ψ x * χ x| ^ s ∂(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω' : Set (WithLp 2 (ℝ × E))))) ≤
      ((L : ℝ) + 1) ^ finrank ℝ E * s * M ^ s *
        ∫ x in (Ω' : Set (WithLp 2 (ℝ × E))),
          |χ x| ^ (s - 1) * (|χ x| + ‖fderiv ℝ (χ : WithLp 2 (ℝ × E) → ℝ) x‖) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  let g : WithLp 2 (ℝ × E) → ℝ := fun x ↦ ψ x * χ x
  let Φ : WithLp 2 (ℝ × E) → ℝ := fun z ↦ g (e.symm z)
  let L_symm : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) := e.symm.linearIsometryEquiv
  have he_symm_eq : (e.symm : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =
      fun w ↦ L_symm w + e.symm 0 :=
    funext fun w ↦ by simpa [L_symm] using e.symm.map_vadd 0 w
  have hg_cd : ContDiff ℝ 1 g := (hψ.of_le (by simp)).mul (χ.contDiff.of_le (by simp))
  have hg_supp : HasCompactSupport g :=
    χ.hasCompactSupport.mono fun x hx h0 ↦ hx (by simp [g, h0])
  have he_symm_cd : ContDiff ℝ 1 (e.symm : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) := by
    rw [he_symm_eq]; exact L_symm.contDiff.add contDiff_const
  have hΦ_cd : ContDiff ℝ 1 Φ := hg_cd.comp he_symm_cd
  have hΦ_supp : HasCompactSupport Φ := hg_supp.comp_homeomorph e.symm.toHomeomorph
  have hge_eq : ∀ y, TauCeti.normalGraphEmbedding φ y = WithLp.toLp 2 (φ y, y) := fun y ↦
    (WithLp.ext_iff 2).mpr
      (Prod.ext (TauCeti.normalGraphEmbedding_fst φ y) (TauCeti.normalGraphEmbedding_snd φ y))
  let P : Set (WithLp 2 (ℝ × E)) :=
    frontier (Ω' : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' TauCeti.normalCylinder a b
  have hP_meas : MeasurableSet P :=
    TauCeti.measurableSet_frontier_inter_preimage_normalCylinder (Ω' : Set _) e a b
  let H_real : E → ℝ := fun y ↦ |Φ (TauCeti.normalGraphEmbedding φ y)| ^ s
  have hge_closed : Topology.IsClosedEmbedding (TauCeti.normalGraphEmbedding φ) := by
    let homeo : E ≃ₜ {z : WithLp 2 (ℝ × E) | z.fst = φ z.snd} :=
      { toFun := fun y ↦ ⟨TauCeti.normalGraphEmbedding φ y,
          (TauCeti.normalGraphEmbedding_fst φ y).trans
            (congrArg φ (TauCeti.normalGraphEmbedding_snd φ y).symm)⟩
        invFun := fun z ↦ z.1.snd
        left_inv := fun y ↦ TauCeti.normalGraphEmbedding_snd φ y
        right_inv := fun ⟨z, hz⟩ ↦ Subtype.ext <| (WithLp.ext_iff 2).mpr <|
          Prod.ext ((TauCeti.normalGraphEmbedding_fst φ z.snd).trans hz.symm)
            (TauCeti.normalGraphEmbedding_snd φ z.snd)
        continuous_toFun := (hchart.lipschitzWith.normalGraphEmbedding.continuous).subtype_mk _
        continuous_invFun := (WithLp.continuous_snd 2 ℝ E).comp continuous_subtype_val }
    exact (isClosed_eq (WithLp.continuous_fst 2 ℝ E)
      (hchart.lipschitzWith.continuous.comp
        (WithLp.continuous_snd 2 ℝ E))).isClosedEmbedding_subtypeVal.comp homeo.isClosedEmbedding
  have hH_int : Integrable H_real volume :=
    ((hΦ_cd.continuous.comp hge_closed.continuous).abs.rpow_const
      fun _ ↦ Or.inr hs0.le).integrable_of_hasCompactSupport
      ((hΦ_supp.comp_isClosedEmbedding hge_closed).mono fun y hy h0 ↦
        hy (by dsimp only [H_real, Function.comp_apply] at h0 ⊢; simp [h0, hs0.ne']))
  have hlin_surf :
      (∫⁻ x in frontier (Ω' : Set (WithLp 2 (ℝ × E))),
        ENNReal.ofReal (|g x| ^ s) ∂(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E)))) ≤
      ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ finrank ℝ E * ∫⁻ y : E, ENNReal.ofReal (H_real y) := by
    have hrestr : (∫⁻ x in frontier (Ω' : Set _), ENNReal.ofReal (|g x| ^ s) ∂μHE[finrank ℝ E]) =
        ∫⁻ x in P, ENNReal.ofReal (H_real (e x).snd) ∂μHE[finrank ℝ E] := by
      rw [← lintegral_indicator isClosed_frontier.measurableSet, ← lintegral_indicator hP_meas]
      congr 1; ext x
      by_cases hxP : x ∈ P
      · rw [indicator_of_mem hxP, indicator_of_mem hxP.1]
        obtain ⟨y, _, hyx⟩ := hchart.image_boundaryParametrization.symm.subset hxP
        dsimp only at hyx
        have hysnd : (e x).snd = y := by
          rw [← hyx, e.apply_symm_apply, TauCeti.normalGraphEmbedding_snd]
        have hx_eq : x = e.symm (TauCeti.normalGraphEmbedding φ (e x).snd) := by
          rw [hysnd, hyx]
        simp only [H_real, Φ]; rw [← hx_eq]
      · rw [indicator_of_notMem hxP]
        by_cases hxF : x ∈ frontier (Ω' : Set _)
        · have hnotC : x ∉ e ⁻¹' TauCeti.normalCylinder a b := fun hc ↦ hxP ⟨hxF, hc⟩
          have hnotS : x ∉ tsupport ψ := fun hsx ↦ hnotC (hs_supp hsx)
          rw [indicator_of_mem hxF]; simp [g, image_eq_zero_of_notMem_tsupport hnotS, hs0.ne']
        · rw [indicator_of_notMem hxF]
    rw [hrestr]
    have hmeas_H : Measurable (fun y : E ↦ ENNReal.ofReal (H_real y)) :=
      ((hΦ_cd.continuous.comp hge_closed.continuous).abs.rpow_const
        fun _ ↦ Or.inr hs0.le).measurable.ennreal_ofReal
    rw [← lintegral_map hmeas_H e.measurable_snd_apply]
    exact (lintegral_mono' hchart.map_snd_euclideanHausdorffMeasure_frontier_inter_le
      le_rfl).trans_eq (lintegral_smul_measure _ _)
  have hsurf_le :
      (∫ x, |g x| ^ s ∂(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω' : Set (WithLp 2 (ℝ × E))))) ≤
      ((L : ℝ) + 1) ^ finrank ℝ E * ∫ y : E, H_real y := by
    have hcont_g : Continuous (fun x ↦ |g x| ^ s) :=
      hg_cd.continuous.abs.rpow_const fun _ ↦ Or.inr hs0.le
    have hfin_rhs : ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ finrank ℝ E *
        ∫⁻ y : E, ENNReal.ofReal (H_real y) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
        (by rw [← ofReal_integral_eq_lintegral_ofReal hH_int
          (Filter.Eventually.of_forall fun _ ↦ by positivity)]; exact ENNReal.ofReal_ne_top)
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ by positivity)
      hcont_g.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ by positivity)
        hH_int.aestronglyMeasurable]
    have htr := ENNReal.toReal_mono hfin_rhs hlin_surf
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, NNReal.coe_add,
      NNReal.coe_one] at htr
    exact htr
  have hepi : (∫ y : E, H_real y) ≤
      ∫ z : WithLp 2 (ℝ × E) in {z | φ z.snd < z.fst},
        s * |Φ z| ^ (s - 1) * ‖fderiv ℝ Φ z‖ := by
    have hH_eq : H_real = fun y ↦ |Φ (WithLp.toLp 2 (φ y, y))| ^ s :=
      funext fun y ↦ by dsimp only [H_real]; rw [hge_eq y]
    rw [hH_eq]
    exact integral_graph_abs_rpow_le_integral_epigraph hΦ_cd hΦ_supp
      hchart.lipschitzWith.continuous hs
  have hchange :
      (∫ z : WithLp 2 (ℝ × E) in {z | φ z.snd < z.fst},
        s * |Φ z| ^ (s - 1) * ‖fderiv ℝ Φ z‖) ≤
      s * M ^ s * ∫ x in (Ω' : Set (WithLp 2 (ℝ × E))),
        |χ x| ^ (s - 1) * (|χ x| + ‖fderiv ℝ (χ : WithLp 2 (ℝ × E) → ℝ) x‖) := by
    let G : WithLp 2 (ℝ × E) → ℝ := fun x ↦ s * |g x| ^ (s - 1) * ‖fderiv ℝ g x‖
    have hG_cont : Continuous G :=
      (continuous_const.mul (hg_cd.continuous.abs.rpow_const fun _ ↦ Or.inr hs1.le)).mul
        (hg_cd.continuous_fderiv one_ne_zero).norm
    have hG_supp : HasCompactSupport G :=
      (hg_supp.fderiv ℝ).mono fun x hx h0 ↦ hx (by simp [G, h0])
    have hG_int : Integrable G volume := hG_cont.integrable_of_hasCompactSupport hG_supp
    have hfderiv_Φ (z : WithLp 2 (ℝ × E)) : ‖fderiv ℝ Φ z‖ = ‖fderiv ℝ g (e.symm z)‖ := by
      have hfd : HasFDerivAt Φ ((fderiv ℝ g (e.symm z)).comp L_symm) z := by
        refine (hg_cd.differentiable one_ne_zero (e.symm z)).hasFDerivAt.comp z ?_
        rw [he_symm_eq]; exact L_symm.hasFDerivAt.add_const _
      rw [hfd.fderiv]
      exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv
        (fderiv ℝ g (e.symm z)) e.symm.linearIsometryEquiv
    have hset_eq : {z : WithLp 2 (ℝ × E) | φ z.snd < z.fst} =
        e.symm ⁻¹' (TauCeti.chartEpigraph e hchart.lipschitzWith.continuous : Set _) :=
      (TauCeti.coe_normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩).symm.trans
        (TauCeti.coe_normalEpigraph_eq_preimage e hchart.lipschitzWith.continuous)
    have he_mp : MeasurePreserving e.symm volume volume := by
      rw [he_symm_eq]
      exact (measurePreserving_add_right volume (e.symm 0)).comp
        e.symm.linearIsometryEquiv.measurePreserving
    have h1 : (∫ z in {z | φ z.snd < z.fst}, s * |Φ z| ^ (s - 1) * ‖fderiv ℝ Φ z‖) =
        ∫ x in (TauCeti.chartEpigraph e hchart.lipschitzWith.continuous : Set _), G x := by
      simp_rw [hfderiv_Φ]; rw [hset_eq]
      exact he_mp.setIntegral_preimage_emb e.symm.toHomeomorph.measurableEmbedding G _
    have h2 : (∫ x in (TauCeti.chartEpigraph e hchart.lipschitzWith.continuous : Set _), G x) ≤
        ∫ x in (Ω' : Set _), G x := by
      have hEm := (TauCeti.chartEpigraph e hchart.lipschitzWith.continuous).isOpen.measurableSet
      rw [← integral_indicator hEm, ← integral_indicator Ω'.isOpen.measurableSet]
      refine integral_mono (hG_int.indicator hEm)
        (hG_int.indicator Ω'.isOpen.measurableSet) fun x ↦ ?_
      by_cases hxE : x ∈ (TauCeti.chartEpigraph e hchart.lipschitzWith.continuous : Set _)
      · rw [indicator_of_mem hxE]
        by_cases hxΩ : x ∈ (Ω' : Set _)
        · rw [indicator_of_mem hxΩ]
        · rw [indicator_of_notMem hxΩ]
          have hnotS : x ∉ tsupport ψ := fun hsx ↦
            hxΩ (TauCeti.chartEpigraph_inter_tsupport_subset hchart hs_supp ⟨hxE, hsx⟩)
          have hzero : g =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnotS] with y hy
            simp [g, image_eq_zero_of_notMem_tsupport hy]
          have hg0 : g x = 0 := hzero.eq_of_nhds
          have hfd0 : fderiv ℝ g x = 0 := by rw [Filter.EventuallyEq.fderiv_eq hzero]; simp
          simp [G, hg0, hfd0]
      · rw [indicator_of_notMem hxE]; exact indicator_nonneg (fun _ _ ↦ by positivity) x
    let R : WithLp 2 (ℝ × E) → ℝ :=
      fun x ↦ |χ x| ^ (s - 1) * (|χ x| + ‖fderiv ℝ (χ : WithLp 2 (ℝ × E) → ℝ) x‖)
    have hR_cont : Continuous R :=
      (χ.continuous.abs.rpow_const fun _ ↦ Or.inr hs1.le).mul
        (χ.continuous.abs.add ((χ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).norm)
    have hR_supp : HasCompactSupport R :=
      χ.hasCompactSupport.mono fun x hx h0 ↦ hx (by simp [R, h0, hs1.ne'])
    have hR_int : Integrable R volume := hR_cont.integrable_of_hasCompactSupport hR_supp
    have h3 : (∫ x in (Ω' : Set _), G x) ≤ s * M ^ s * ∫ x in (Ω' : Set _), R x := by
      rw [← integral_const_mul]
      refine integral_mono hG_int.integrableOn (hR_int.const_mul _).integrableOn fun x ↦ ?_
      have hfd_prod : fderiv ℝ g x =
          ψ x • fderiv ℝ (χ : WithLp 2 (ℝ × E) → ℝ) x + χ x • fderiv ℝ ψ x :=
        (((hψ.of_le (by simp) : ContDiff ℝ 1 ψ).differentiable one_ne_zero x).hasFDerivAt.mul
          ((χ.contDiff.of_le (by simp) : ContDiff ℝ 1 (χ : _ → ℝ)).differentiable
            one_ne_zero x).hasFDerivAt).fderiv
      have hnorm_fd : ‖fderiv ℝ g x‖ ≤
          M * (|χ x| + ‖fderiv ℝ (χ : WithLp 2 (ℝ × E) → ℝ) x‖) := by
        rw [hfd_prod]
        have hgrad_ψ : ‖fderiv ℝ ψ x‖ ≤ M := by
          rw [← TauCeti.norm_gradient_eq_norm_fderiv]; exact hgM x
        calc ‖ψ x • fderiv ℝ (χ : _ → ℝ) x + χ x • fderiv ℝ ψ x‖
            ≤ ‖ψ x • fderiv ℝ (χ : _ → ℝ) x‖ + ‖χ x • fderiv ℝ ψ x‖ := norm_add_le _ _
          _ = |ψ x| * ‖fderiv ℝ (χ : _ → ℝ) x‖ + |χ x| * ‖fderiv ℝ ψ x‖ := by
              simp [norm_smul, Real.norm_eq_abs]
          _ ≤ M * ‖fderiv ℝ (χ : _ → ℝ) x‖ + |χ x| * M :=
              add_le_add (mul_le_mul_of_nonneg_right (hψM x) (norm_nonneg _))
                (mul_le_mul_of_nonneg_left hgrad_ψ (abs_nonneg _))
          _ = M * (|χ x| + ‖fderiv ℝ (χ : _ → ℝ) x‖) := by ring
      have habs_g : |g x| ^ (s - 1) ≤ M ^ (s - 1) * |χ x| ^ (s - 1) := by
        dsimp only [g]; rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hψM x) hs1.le)
          (by positivity)
      have hMs : M ^ (s - 1) * M = M ^ s := by
        rcases hM.eq_or_lt with rfl | hMpos
        · rw [mul_zero, Real.zero_rpow hs0.ne']
        · rw [← Real.rpow_add_one hMpos.ne', sub_add_cancel]
      calc G x = s * (|g x| ^ (s - 1) * ‖fderiv ℝ g x‖) := by dsimp [G]; ring
        _ ≤ s * ((M ^ (s - 1) * |χ x| ^ (s - 1)) *
            (M * (|χ x| + ‖fderiv ℝ (χ : _ → ℝ) x‖))) := by gcongr
        _ = s * (M ^ (s - 1) * M) * R x := by dsimp [R]; ring
        _ = s * M ^ s * R x := by rw [hMs]
    exact h1.trans_le (h2.trans h3)
  calc (∫ x, |g x| ^ s ∂(μHE[finrank ℝ E] : Measure _).restrict (frontier (Ω' : Set _)))
      ≤ ((L : ℝ) + 1) ^ finrank ℝ E * ∫ y : E, H_real y := hsurf_le
    _ ≤ ((L : ℝ) + 1) ^ finrank ℝ E *
          (s * M ^ s * ∫ x in (Ω' : Set _),
            |χ x| ^ (s - 1) * (|χ x| + ‖fderiv ℝ (χ : _ → ℝ) x‖)) :=
        mul_le_mul_of_nonneg_left (hepi.trans hchange) (by positivity)
    _ = ((L : ℝ) + 1) ^ finrank ℝ E * s * M ^ s *
          ∫ x in (Ω' : Set _),
            |χ x| ^ (s - 1) * (|χ x| + ‖fderiv ℝ (χ : _ → ℝ) x‖) := by ring

private theorem integral_testFunction_rpow_mul_le_norm {N : ℕ} {p s : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal ((s - 1) * p / (p - 1)))]
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hp : 1 < p) (hpN : p < (N : ℝ))
    (hps : p < s) (hs_sub : s < traceCriticalExp N p)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ)) :
    let μ_s := (s - 1) * p / (p - 1)
    let hμ1 : 1 ≤ μ_s := (hp.trans (lt_traceAuxExp hp hps)).le
    let hμ_sub : μ_s < sobolevCriticalExp N p := traceAuxExp_lt_sobolevCriticalExp hN hp hpN hs_sub
    let w := TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) φ)
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      |φ x| ^ (s - 1) * (|φ x| + ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖)) ≤
      2 * ‖subcriticalInteriorEmbeddingL Ω hΩ hN hp hpN hμ1 hμ_sub w‖ ^ (s - 1) * ‖w‖ := by
  intro μ_s hμ1 hμ_sub w
  have hs : 1 < s := hp.trans hps
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hμ0 : 0 < μ_s := zero_lt_one.trans_le hμ1
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let p' : ℝ := p / (p - 1)
  have hp'1 : 1 < p' := by dsimp [p']; rw [one_lt_div hp1]; linarith
  have hconj : p'.HolderConjugate p := by
    rw [Real.holderConjugate_iff]
    exact ⟨hp'1, by dsimp [p']; field_simp [hp0.ne', hp1.ne']; ring⟩
  let f₁ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun x ↦ ‖(φ x : ℝ)‖ₑ ^ (s - 1)
  let f₂ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (|φ x| + ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖)
  have hf₁_meas : AEMeasurable f₁ ν :=
    ((φ.continuous.measurable.eNorm).pow_const (s - 1)).aemeasurable
  have hf₂_cont : Continuous (fun x ↦ |φ x| + ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖) :=
    φ.continuous.abs.add ((φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).norm
  have hf₂_meas : AEMeasurable f₂ ν := hf₂_cont.measurable.ennreal_ofReal.aemeasurable
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj hf₁_meas hf₂_meas
  have hexp_mul : (s - 1) * p' = μ_s := by dsimp [μ_s, p']; ring
  have hexp_div : 1 / p' = (1 / μ_s) * (s - 1) := by
    dsimp [μ_s, p']; field_simp [hp0.ne', hp1.ne', hs1.ne']
  have hfac1 : (∫⁻ x, f₁ x ^ p' ∂ν) ^ (1 / p') =
      ‖subcriticalInteriorEmbeddingL Ω hΩ hN hp hpN hμ1 hμ_sub w‖ₑ ^ (s - 1) := by
    have hpow : ∀ x, f₁ x ^ p' = ‖(φ x : ℝ)‖ₑ ^ μ_s := fun x ↦ by
      dsimp [f₁]; rw [← ENNReal.rpow_mul, hexp_mul]
    simp_rw [hpow]
    have heLp : eLpNorm (φ : EuclideanSpace ℝ (Fin N) → ℝ) (ENNReal.ofReal μ_s) ν =
        (∫⁻ x, ‖(φ x : ℝ)‖ₑ ^ μ_s ∂ν) ^ (1 / μ_s) := by
      have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := ν)
        (ENNReal.ofReal_pos.mpr hμ0).ne' ENNReal.ofReal_ne_top φ.continuous.aestronglyMeasurable
      simpa [ENNReal.toReal_ofReal hμ0.le] using h
    have hae : (subcriticalInteriorEmbeddingL Ω hΩ hN hp hpN hμ1 hμ_sub w : _ → ℝ) =ᵐ[ν] φ :=
      (subcriticalInteriorEmbeddingL_ae_eq_value Ω hΩ hN hp hpN hμ1 hμ_sub w).trans
        (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (le_top : Ω ≤ ⊤) φ)
    rw [Lp.eNorm_def, eLpNorm_congr_ae hae, heLp, ← ENNReal.rpow_mul, ← hexp_div]
  have hfac2 : (∫⁻ x, f₂ x ^ p ∂ν) ^ (1 / p) ≤ 2 * ‖w‖ₑ := by
    have hf₂_eq : ∀ x, f₂ x = ‖(|φ x| + ‖fderiv ℝ (φ : _ → ℝ) x‖ : ℝ)‖ₑ := fun x ↦ by
      dsimp [f₂]; rw [Real.eNorm_of_nonneg (by positivity)]
    simp_rw [hf₂_eq]
    have heLp : (∫⁻ x, ‖(|φ x| + ‖fderiv ℝ (φ : _ → ℝ) x‖ : ℝ)‖ₑ ^ p ∂ν) ^ (1 / p) =
        eLpNorm (fun x ↦ |φ x| + ‖fderiv ℝ (φ : _ → ℝ) x‖) (ENNReal.ofReal p) ν := by
      have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := ν)
        (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hf₂_cont.aestronglyMeasurable
      simpa [ENNReal.toReal_ofReal hp0.le] using h.symm
    rw [heLp]
    have hadd := eLpNorm_add_le
      (f := fun x ↦ |φ x|) (g := fun x ↦ ‖fderiv ℝ (φ : _ → ℝ) x‖) (μ := ν)
      (Fact.out : 1 ≤ ENNReal.ofReal p)
    have hv_ae : TauCeti.W1p.value w =ᵐ[ν] φ :=
      TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (le_top : Ω ≤ ⊤) φ
    have hg_ae : TauCeti.W1p.gradient w =ᵐ[ν] ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) := by
      refine (TauCeti.W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) _).trans ?_
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      have h := TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (ENNReal.ofReal p) φ
      simp only [Opens.coe_top, Measure.restrict_univ] at h
      exact h.filter_mono (ae_mono Measure.restrict_le_self)
    have hv_eq : eLpNorm (fun x ↦ |φ x|) (ENNReal.ofReal p) ν = ‖TauCeti.W1p.value w‖ₑ := by
      rw [Lp.eNorm_def, eLpNorm_congr_ae hv_ae]
      exact eLpNorm_congr_eNorm_ae φ.continuous.abs.aestronglyMeasurable
        φ.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by simp)
    have hg_eq : eLpNorm (fun x ↦ ‖fderiv ℝ (φ : _ → ℝ) x‖) (ENNReal.ofReal p) ν =
        ‖TauCeti.W1p.gradient w‖ₑ := by
      rw [Lp.eNorm_def, eLpNorm_congr_ae hg_ae]
      refine eLpNorm_congr_eNorm_ae
        ((φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
        ((Lp.aestronglyMeasurable (TauCeti.W1p.gradient w)).congr hg_ae)
        (Filter.Eventually.of_forall fun x ↦ by
          rw [← TauCeti.norm_gradient_eq_norm_fderiv, eNorm_norm])
    calc eLpNorm (fun x ↦ |φ x| + ‖fderiv ℝ (φ : _ → ℝ) x‖) (ENNReal.ofReal p) ν
        ≤ eLpNorm (fun x ↦ |φ x|) (ENNReal.ofReal p) ν +
            eLpNorm (fun x ↦ ‖fderiv ℝ (φ : _ → ℝ) x‖) (ENNReal.ofReal p) ν := hadd
      _ = ‖TauCeti.W1p.value w‖ₑ + ‖TauCeti.W1p.gradient w‖ₑ := by rw [hv_eq, hg_eq]
      _ ≤ ‖w‖ₑ + ‖w‖ₑ := add_le_add
          (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (TauCeti.W1p.norm_value_le w))
          (by simpa only [ofReal_norm] using
            ENNReal.ofReal_le_ofReal (TauCeti.W1p.norm_gradient_le w))
      _ = 2 * ‖w‖ₑ := (two_mul _).symm
  have hint_prod :
      Integrable (fun x ↦ |φ x| ^ (s - 1) * (|φ x| + ‖fderiv ℝ (φ : _ → ℝ) x‖)) ν :=
    (((φ.continuous.abs.rpow_const fun _ ↦ Or.inr hs1.le).mul
      hf₂_cont).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.mono fun x hx h0 ↦ hx (by simp [h0, hs1.ne']))).integrableOn
  have hprod_eq : (∫⁻ x, (f₁ * f₂) x ∂ν) =
      ENNReal.ofReal (∫ x, |φ x| ^ (s - 1) * (|φ x| + ‖fderiv ℝ (φ : _ → ℝ) x‖) ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_prod
      (Filter.Eventually.of_forall fun _ ↦ by positivity)]
    refine lintegral_congr fun x ↦ ?_
    dsimp [f₁, f₂]
    rw [ENNReal.ofReal_mul (by positivity), Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs1.le]
  rw [hprod_eq, hfac1] at hholder
  have hle_enn : ENNReal.ofReal (∫ x, |φ x| ^ (s - 1) * (|φ x| + ‖fderiv ℝ (φ : _ → ℝ) x‖) ∂ν) ≤
      ‖subcriticalInteriorEmbeddingL Ω hΩ hN hp hpN hμ1 hμ_sub w‖ₑ ^ (s - 1) * (2 * ‖w‖ₑ) :=
    hholder.trans (by gcongr)
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hs1.le eNorm_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top eNorm_ne_top)) hle_enn
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity), ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_ofNat, toReal_eNorm,
    toReal_eNorm] at htr
  linarith

private theorem exists_strictSubcriticalBoundaryTraceL {N : ℕ} {p s : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal s)]
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hp : 1 < p) (hpN : p < (N : ℝ))
    (hps : p < s) (hs_sub : s < traceCriticalExp N p) :
    ∃ T : TauCeti.W1p volume Ω (ENNReal.ofReal p) →L[ℝ] Lp ℝ (ENNReal.ofReal s)
          (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))),
      IsCompactOperator T ∧ ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ),
        T (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
          (TauCeti.W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) φ)) =ᵐ[
            TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))] φ := by
  have hd : 0 < N := by omega
  have hs : 1 < s := hp.trans hps
  have hs0 : 0 < s := zero_lt_one.trans hs
  let σ := TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have _instFinSurf : IsFiniteMeasure σ := isFiniteMeasure_euclideanSurfaceMeasure hΩ
  let μ_s : ℝ := (s - 1) * p / (p - 1)
  have hμ1 : 1 ≤ μ_s := (hp.trans (lt_traceAuxExp hp hps)).le
  have _instFactMu : Fact (1 ≤ ENNReal.ofReal μ_s) := ⟨ENNReal.one_le_ofReal.mpr hμ1⟩
  have hμ_sub : μ_s < sobolevCriticalExp N p := traceAuxExp_lt_sobolevCriticalExp hN hp hpN hs_sub
  let S_μ := subcriticalInteriorEmbeddingL Ω hΩ hN hp hpN hμ1 hμ_sub
  obtain ⟨L, hLD, hbdd⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  rw [← coe_euclideanSplitOpens hd Ω] at hLD hbdd
  obtain ⟨t, ch_e, ch_φ, ch_a, ch_b, ψ₀, ψ, M, hchart, ⟨-, -, hψ₀Ω⟩, hψ_all, hsum⟩ :=
    hLD.exists_lipschitzChart_cutoffs hbdd
  choose hψ hM hψM hgM hs_supp using hψ_all
  have hsumF : ∀ z ∈ frontier (euclideanSplitOpens hd Ω : Set _), ∑ i, ψ i z = 1 := fun z hz ↦ by
    have hz₀ : ψ₀ z = 0 := image_eq_zero_of_notMem_tsupport fun hzs ↦
      ((euclideanSplitOpens hd Ω).isOpen.frontier_eq ▸ hz).2 (hψ₀Ω hzs)
    rw [← hsum z (frontier_subset_closure hz), hz₀, zero_add]
  have hmem_surf : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ),
      MemLp (φ : EuclideanSpace ℝ (Fin N) → ℝ) (ENNReal.ofReal s) σ := fun φ ↦ by
    obtain ⟨Cφ, hCφ⟩ := φ.continuous.norm.bddAbove_range_of_hasCompactSupport
      φ.hasCompactSupport.norm
    exact MemLp.of_bound φ.continuous.aestronglyMeasurable Cφ
      (Filter.Eventually.of_forall fun x ↦ hCφ ⟨x, rfl⟩)
  let Bₗ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ) →ₗ[ℝ] Lp ℝ (ENNReal.ofReal s) σ :=
    { toFun := fun φ ↦ (hmem_surf φ).toLp φ
      map_add' := fun _ _ ↦ by
        rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun _ ↦ rfl) }
  let Rₗ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ) →ₗ[ℝ]
      TauCeti.W1p volume Ω (ENNReal.ofReal p) :=
    (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)).toLinearMap.comp
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p))
  let K_sum : ℝ := ∑ i : t, (((L : ℝ) + 1) ^ finrank ℝ (EuclideanSpace ℝ (Fin (N - 1))) *
      s * (M i) ^ s) ^ (1 / s)
  have hK_nonneg : 0 ≤ K_sum := Finset.sum_nonneg fun i _ ↦ by have := hM i; positivity
  let C_mult : ℝ := K_sum * (2 : ℝ) ^ (1 / s) + 1
  have hC_nonneg : 0 ≤ C_mult := by dsimp [C_mult]; positivity
  have hmult_test : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ),
      ‖Bₗ φ‖ ≤ C_mult * ‖S_μ (Rₗ φ)‖ ^ (1 - 1 / s) * ‖Rₗ φ‖ ^ (1 / s) := by
    intro φ
    let χ := pushforwardTestFunction (TauCeti.PDE.euclideanSplitEquiv hd) φ
    let σ' := (μHE[finrank ℝ (EuclideanSpace ℝ (Fin (N - 1)))] :
      Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))))).restrict
      (frontier (euclideanSplitOpens hd Ω : Set _))
    have hmp_surf := measurePreserving_euclideanSplitEquiv_surface hd Ω
    have _instFinSurf' : IsFiniteMeasure σ' := ⟨by
      dsimp only [σ']
      rw [← hmp_surf.map_eq, Measure.map_apply hmp_surf.measurable MeasurableSet.univ]
      exact measure_lt_top σ _⟩
    have hmem_χ : MemLp (χ : _ → ℝ) (ENNReal.ofReal s) σ' := by
      obtain ⟨Cχ, hCχ⟩ := χ.continuous.norm.bddAbove_range_of_hasCompactSupport
        χ.hasCompactSupport.norm
      exact MemLp.of_bound χ.continuous.aestronglyMeasurable Cχ
        (Filter.Eventually.of_forall fun z ↦ hCχ ⟨z, rfl⟩)
    have hmem_i : ∀ i : t, MemLp (fun z ↦ ψ i z * χ z) (ENNReal.ofReal s) σ' := fun i ↦
      hmem_χ.of_le_mul (c := M i) ((hψ i).continuous.mul χ.continuous).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hψM i z) (abs_nonneg _))
    have hB_eq : ‖Bₗ φ‖ = ‖hmem_χ.toLp χ‖ := by
      have hlhs : ‖Bₗ φ‖ ^ s = ∫ x, |φ x| ^ s ∂σ := by
        rw [norm_rpow_eq_integral_abs_rpow hs0 (Bₗ φ)]
        exact integral_congr_ae (((hmem_surf φ).coeFn_toLp).mono fun x hx ↦
          congrArg (fun r ↦ |r| ^ s) hx)
      have hrhs : ‖hmem_χ.toLp χ‖ ^ s = ∫ z, |χ z| ^ s ∂σ' := by
        rw [norm_rpow_eq_integral_abs_rpow hs0 (hmem_χ.toLp χ)]
        exact integral_congr_ae (hmem_χ.coeFn_toLp.mono fun z hz ↦ congrArg (fun r ↦ |r| ^ s) hz)
      have hint_eq : (∫ z, |χ z| ^ s ∂σ') = ∫ x, |φ x| ^ s ∂σ := by
        rw [← hmp_surf.integral_comp
          (TauCeti.PDE.euclideanSplitEquiv hd).toHomeomorph.measurableEmbedding (fun z ↦ |χ z| ^ s)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          dsimp only [Function.comp_apply]
          rw [pushforwardTestFunction_apply (TauCeti.PDE.euclideanSplitEquiv hd) φ x])
      exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hs0.ne').mp
        (hlhs.trans (hint_eq.symm.trans hrhs.symm))
    have hχ_sum : hmem_χ.toLp χ = ∑ i : t, (hmem_i i).toLp (fun z ↦ ψ i z * χ z) := by
      apply Lp.ext
      filter_upwards [hmem_χ.coeFn_toLp,
        Lp.coeFn_finsetSum Finset.univ (fun i : t ↦ (hmem_i i).toLp (fun z ↦ ψ i z * χ z)),
        ae_all_iff.mpr (fun i : t ↦ (hmem_i i).coeFn_toLp),
        ae_restrict_mem isClosed_frontier.measurableSet] with z hz hsum_lp hi hzF
      rw [hz, hsum_lp, Finset.sum_apply]; simp only [hi, ← Finset.sum_mul, hsumF z hzF, one_mul]
    have hint_Ω'_eq :
        (∫ z in (euclideanSplitOpens hd Ω : Set _),
          |χ z| ^ (s - 1) * (|χ z| + ‖fderiv ℝ (χ : _ → ℝ) z‖)) =
        ∫ x in (Ω : Set _), |φ x| ^ (s - 1) * (|φ x| + ‖fderiv ℝ (φ : _ → ℝ) x‖) := by
      rw [← (measurePreserving_euclideanSplitEquiv_restrict hd Ω).integral_comp
        (TauCeti.PDE.euclideanSplitEquiv hd).toHomeomorph.measurableEmbedding
        (fun z ↦ |χ z| ^ (s - 1) * (|χ z| + ‖fderiv ℝ (χ : _ → ℝ) z‖))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [pushforwardTestFunction_apply (TauCeti.PDE.euclideanSplitEquiv hd) φ x,
        norm_fderiv_pushforwardTestFunction_apply (TauCeti.PDE.euclideanSplitEquiv hd) φ x]
    set I_Ω : ℝ := ∫ x in (Ω : Set _), |φ x| ^ (s - 1) * (|φ x| + ‖fderiv ℝ (φ : _ → ℝ) x‖)
    have hI_nonneg : 0 ≤ I_Ω := integral_nonneg fun _ ↦ by positivity
    have hnorm_i (i : t) : ‖(hmem_i i).toLp (fun z ↦ ψ i z * χ z)‖ ≤
        (((L : ℝ) + 1) ^ finrank ℝ (EuclideanSpace ℝ (Fin (N - 1))) *
          s * (M i) ^ s) ^ (1 / s) * I_Ω ^ (1 / s) := by
      have hpow_i : ‖(hmem_i i).toLp (fun z ↦ ψ i z * χ z)‖ ^ s = ∫ z, |ψ i z * χ z| ^ s ∂σ' := by
        rw [norm_rpow_eq_integral_abs_rpow hs0]
        exact integral_congr_ae ((hmem_i i).coeFn_toLp.mono fun z hz ↦
          congrArg (fun r ↦ |r| ^ s) hz)
      have hchart_le := integral_chart_frontier_rpow_le (hchart i) (hψ i) (hM i) (hψM i) (hgM i)
        (hs_supp i) hs χ
      rw [← hpow_i, hint_Ω'_eq] at hchart_le
      have hM_i := hM i
      have h1 := Real.rpow_le_rpow (by positivity) hchart_le (one_div_nonneg.mpr hs0.le)
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hs0.ne', Real.rpow_one,
        Real.mul_rpow (by positivity) hI_nonneg] at h1
    have hI_bound : I_Ω ≤ 2 * ‖S_μ (Rₗ φ)‖ ^ (s - 1) * ‖Rₗ φ‖ :=
      integral_testFunction_rpow_mul_le_norm Ω hΩ hN hp hpN hps hs_sub φ
    have hI_rpow : I_Ω ^ (1 / s) ≤
        (2 : ℝ) ^ (1 / s) * ‖S_μ (Rₗ φ)‖ ^ (1 - 1 / s) * ‖Rₗ φ‖ ^ (1 / s) := by
      have h1 := Real.rpow_le_rpow hI_nonneg hI_bound (one_div_nonneg.mpr hs0.le)
      rwa [Real.mul_rpow (by positivity) (norm_nonneg _),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (norm_nonneg _),
        show (s - 1) * (1 / s) = 1 - 1 / s by field_simp [hs0.ne']] at h1
    calc ‖Bₗ φ‖ = ‖∑ i : t, (hmem_i i).toLp (fun z ↦ ψ i z * χ z)‖ := by rw [hB_eq, hχ_sum]
      _ ≤ ∑ i : t, ‖(hmem_i i).toLp (fun z ↦ ψ i z * χ z)‖ := norm_sum_le _ _
      _ ≤ ∑ i : t, (((L : ℝ) + 1) ^ finrank ℝ (EuclideanSpace ℝ (Fin (N - 1))) *
            s * (M i) ^ s) ^ (1 / s) * I_Ω ^ (1 / s) := Finset.sum_le_sum fun i _ ↦ hnorm_i i
      _ = K_sum * I_Ω ^ (1 / s) := (Finset.sum_mul _ _ _).symm
      _ ≤ K_sum * ((2 : ℝ) ^ (1 / s) * ‖S_μ (Rₗ φ)‖ ^ (1 - 1 / s) * ‖Rₗ φ‖ ^ (1 / s)) :=
          mul_le_mul_of_nonneg_left hI_rpow hK_nonneg
      _ ≤ C_mult * ‖S_μ (Rₗ φ)‖ ^ (1 - 1 / s) * ‖Rₗ φ‖ ^ (1 / s) := by
          have hp_prod : 0 ≤ ‖S_μ (Rₗ φ)‖ ^ (1 - 1 / s) * ‖Rₗ φ‖ ^ (1 / s) := by positivity
          have hid : C_mult * ‖S_μ (Rₗ φ)‖ ^ (1 - 1 / s) * ‖Rₗ φ‖ ^ (1 / s) =
              K_sum * ((2 : ℝ) ^ (1 / s) * ‖S_μ (Rₗ φ)‖ ^ (1 - 1 / s) * ‖Rₗ φ‖ ^ (1 / s)) +
                ‖S_μ (Rₗ φ)‖ ^ (1 - 1 / s) * ‖Rₗ φ‖ ^ (1 / s) := by dsimp [C_mult]; ring
          linarith
  obtain ⟨T, hK_T, hT_eq⟩ := exists_compact_extendOfNorm Bₗ Rₗ S_μ
    (denseRange_restrictL_ofTestFunction_of_isBoundedLipschitzDomain
      ENNReal.ofReal_ne_top Ω hΩ)
    (isCompactOperator_subcriticalInteriorEmbeddingL Ω hΩ hN hp hpN hμ1 hμ_sub)
    hC_nonneg hs hmult_test
  exact ⟨T, hK_T, fun φ ↦
    (Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ _ σ ↦ (f : _ → ℝ)) (hT_eq φ))).trans
      (hmem_surf φ).coeFn_toLp⟩

private theorem exists_subcriticalBoundaryTraceL {N : ℕ} {p r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal r)]
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hp : 1 < p) (hpN : p < (N : ℝ))
    (hr : 1 ≤ r) (hr_sub : r < traceCriticalExp N p) :
    ∃ T : TauCeti.W1p volume Ω (ENNReal.ofReal p) →L[ℝ] Lp ℝ (ENNReal.ofReal r)
          (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))),
      IsCompactOperator T ∧ ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ),
        T (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
          (TauCeti.W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) φ)) =ᵐ[
            TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))] φ := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have _instFinSurf : IsFiniteMeasure σ := isFiniteMeasure_euclideanSurfaceMeasure hΩ
  have hp_tr : p < traceCriticalExp N p := lt_traceCriticalExp hN hp hpN
  let s : ℝ := max r ((p + traceCriticalExp N p) / 2)
  have hps : p < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hs_sub : s < traceCriticalExp N p := max_lt hr_sub (by linarith)
  have hrs : r ≤ s := le_max_left _ _
  have _instFactS : Fact (1 ≤ ENNReal.ofReal s) := ⟨ENNReal.one_le_ofReal.mpr (hr.trans hrs)⟩
  obtain ⟨T_s, hK_s, hT_s⟩ := exists_strictSubcriticalBoundaryTraceL Ω hΩ hN hp hpN hps hs_sub
  let incl := lpOfExponentLECLM σ (ENNReal.ofReal_le_ofReal hrs)
  exact ⟨incl.comp T_s,
    hK_s.of_forall_ae_eq_of_le (ENNReal.ofReal_le_ofReal hrs) fun u ↦
      Filter.EventuallyEq.of_eq (coeFn_lpOfExponentLECLM σ (ENNReal.ofReal_le_ofReal hrs) (T_s u)),
    fun φ ↦ (Filter.EventuallyEq.of_eq
      (coeFn_lpOfExponentLECLM σ (ENNReal.ofReal_le_ofReal hrs) _)).trans (hT_s φ)⟩

/-- Canonical subcritical boundary trace operator
$W^{1,p}(\Omega) \to L^r(\partial\Omega, \sigma)$ on a bounded Lipschitz domain
$\Omega \subseteq \mathbb{R}^N$ ($2 \le N$, $1 < p < N$, $1 \le r < p_*$). -/
def subcriticalBoundaryTraceL {N : ℕ} {p r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal r)]
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hp : 1 < p) (hpN : p < (N : ℝ))
    (hr : 1 ≤ r) (hr_sub : r < traceCriticalExp N p) :
    TauCeti.W1p volume Ω (ENNReal.ofReal p) →L[ℝ] Lp ℝ (ENNReal.ofReal r)
      (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  (exists_subcriticalBoundaryTraceL Ω hΩ hN hp hpN hr hr_sub).choose

/-- **Compactness of the subcritical boundary trace**: for $2 \le N$, $1 < p < N$, and
$1 \le r < p_* = (N - 1) p / (N - p)$, `subcriticalBoundaryTraceL` is a compact linear
operator. -/
theorem isCompactOperator_subcriticalBoundaryTraceL {N : ℕ} {p r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal r)]
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hp : 1 < p) (hpN : p < (N : ℝ))
    (hr : 1 ≤ r) (hr_sub : r < traceCriticalExp N p) :
    IsCompactOperator (subcriticalBoundaryTraceL Ω hΩ hN hp hpN hr hr_sub) :=
  (exists_subcriticalBoundaryTraceL Ω hΩ hN hp hpN hr hr_sub).choose_spec.1

/-- On smooth compactly supported test functions, `subcriticalBoundaryTraceL` agrees almost
everywhere on $\partial\Omega$ with pointwise restriction. -/
theorem subcriticalBoundaryTraceL_restrictL_ofTestFunction_ae {N : ℕ} {p r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal r)]
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hp : 1 < p) (hpN : p < (N : ℝ))
    (hr : 1 ≤ r) (hr_sub : r < traceCriticalExp N p)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ)) :
    subcriticalBoundaryTraceL Ω hΩ hN hp hpN hr hr_sub
        (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
          (TauCeti.W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) φ)) =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))] φ :=
  (exists_subcriticalBoundaryTraceL Ω hΩ hN hp hpN hr hr_sub).choose_spec.2 φ

/-- At target exponent $r = p$, `subcriticalBoundaryTraceL` coincides as a continuous linear
operator with `euclideanFrontierTraceL`. -/
theorem subcriticalBoundaryTraceL_eq_euclideanFrontierTraceL {N : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hp : 1 < p) (hpN : p < (N : ℝ)) :
    subcriticalBoundaryTraceL Ω hΩ hN hp hpN hp.le (lt_traceCriticalExp hN hp hpN) =
      euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ :=
  eq_euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ _
    (subcriticalBoundaryTraceL_restrictL_ofTestFunction_ae Ω hΩ hN hp hpN hp.le
      (lt_traceCriticalExp hN hp hpN))

/-- **Exponent compatibility across $1 \le r_1 \le r_2 < p_*$**: for every $u \in W^{1,p}(\Omega)$,
the boundary traces at $r_1$ and $r_2$ agree almost everywhere with respect to
`TauCeti.PDE.euclideanSurfaceMeasure`. -/
theorem subcriticalBoundaryTraceL_ae_eq_of_le {N : ℕ} {p r₁ r₂ : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal r₁)] [Fact (1 ≤ ENNReal.ofReal r₂)]
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hp : 1 < p) (hpN : p < (N : ℝ))
    (hr₁ : 1 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂_sub : r₂ < traceCriticalExp N p)
    (u : TauCeti.W1p volume Ω (ENNReal.ofReal p)) :
    (subcriticalBoundaryTraceL Ω hΩ hN hp hpN hr₁ (hr₁₂.trans_lt hr₂_sub) u :
      EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[
        TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      subcriticalBoundaryTraceL Ω hΩ hN hp hpN (hr₁.trans hr₁₂) hr₂_sub u := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have _instFinSurf : IsFiniteMeasure σ := isFiniteMeasure_euclideanSurfaceMeasure hΩ
  let incl := lpOfExponentLECLM σ (ENNReal.ofReal_le_ofReal hr₁₂)
  let T₁ := subcriticalBoundaryTraceL Ω hΩ hN hp hpN hr₁ (hr₁₂.trans_lt hr₂_sub)
  let T₂ := subcriticalBoundaryTraceL Ω hΩ hN hp hpN (hr₁.trans hr₁₂) hr₂_sub
  have heq : T₁ = incl.comp T₂ := by
    refine DFunLike.coe_injective <|
      (denseRange_restrictL_ofTestFunction_of_isBoundedLipschitzDomain
        ENNReal.ofReal_ne_top Ω hΩ).equalizer
        T₁.continuous (incl.comp T₂).continuous (funext fun φ ↦ Lp.ext ?_)
    exact (subcriticalBoundaryTraceL_restrictL_ofTestFunction_ae Ω hΩ hN hp hpN hr₁
      (hr₁₂.trans_lt hr₂_sub) φ).trans ((Filter.EventuallyEq.of_eq
        (coeFn_lpOfExponentLECLM σ (ENNReal.ofReal_le_ofReal hr₁₂) _)).trans
        (subcriticalBoundaryTraceL_restrictL_ofTestFunction_ae Ω hΩ hN hp hpN
          (hr₁.trans hr₁₂) hr₂_sub φ)).symm
  exact (Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ _ σ ↦ (f : _ → ℝ))
    (congrArg (· u) heq))).trans
    (Filter.EventuallyEq.of_eq (coeFn_lpOfExponentLECLM σ (ENNReal.ofReal_le_ofReal hr₁₂) (T₂ u)))

/-- For every $1 \le r < p_*$ and every $u \in W^{1,p}(\Omega)$, `subcriticalBoundaryTraceL`
agrees almost everywhere on $\partial\Omega$ with `euclideanFrontierTraceL`. -/
theorem subcriticalBoundaryTraceL_ae_eq_euclideanFrontierTraceL {N : ℕ} {p r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal r)]
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hp : 1 < p) (hpN : p < (N : ℝ))
    (hr : 1 ≤ r) (hr_sub : r < traceCriticalExp N p)
    (u : TauCeti.W1p volume Ω (ENNReal.ofReal p)) :
    (subcriticalBoundaryTraceL Ω hΩ hN hp hpN hr hr_sub u :
      EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[
        TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      euclideanFrontierTraceLpL ENNReal.ofReal_ne_top Ω hΩ u := by
  rw [← subcriticalBoundaryTraceL_eq_euclideanFrontierTraceL Ω hΩ hN hp hpN]
  rcases le_total r p with hrp | hpr
  · exact subcriticalBoundaryTraceL_ae_eq_of_le Ω hΩ hN hp hpN hr hrp
      (lt_traceCriticalExp hN hp hpN) u
  · exact (subcriticalBoundaryTraceL_ae_eq_of_le Ω hΩ hN hp hpN hp.le hpr hr_sub u).symm

/-- If $u \in W^{1,p}(\Omega)$ agrees almost everywhere on $\Omega$ with a function $f$ continuous
on $\overline{\Omega}$, then `subcriticalBoundaryTraceL` agrees almost everywhere with $f$ on
$\partial\Omega$ for every $1 \le r < p_*$. -/
theorem subcriticalBoundaryTraceL_ae_eq_of_continuousOn {N : ℕ} {p r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal r)]
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hN : 2 ≤ N) (hp : 1 < p) (hpN : p < (N : ℝ))
    (hr : 1 ≤ r) (hr_sub : r < traceCriticalExp N p)
    {u : TauCeti.W1p volume Ω (ENNReal.ofReal p)} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hu : TauCeti.W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] f) :
    subcriticalBoundaryTraceL Ω hΩ hN hp hpN hr hr_sub u =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))] f :=
  (subcriticalBoundaryTraceL_ae_eq_euclideanFrontierTraceL Ω hΩ hN hp hpN hr hr_sub u).trans
    (euclideanFrontierTraceLpL_ae_eq_of_continuousOn ENNReal.ofReal_ne_top Ω hΩ hf hu)

end SubcriticalBoundaryTrace

/-! ### 3. Concrete Non-Vacuity Witness on the Unit Ball in $\mathbb{R}^3$ -/

section Witness

local instance instFactTwoSubcrit : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) :=
  ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩

local instance instFactThreeHalvesSubcrit : Fact (1 ≤ ENNReal.ofReal ((3 : ℝ) / 2)) :=
  ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩

/-- Concrete intended-domain non-vacuity witness: on the open unit ball
$B(0, 1) \subset \mathbb{R}^3$ with $p = 2 < 3$ ($p_* = 4$, $p^* = 6$) and subcritical target
exponent $r = 3 / 2 < 4$, both the interior Sobolev embedding and the boundary trace embedding
are compact linear operators, and $\partial B(0, 1)$ has strictly positive surface measure. -/
theorem isCompactOperator_subcriticalBoundaryTraceL_unitBall_three :
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball 0 1, isOpen_ball⟩
    let hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 3))) :=
      (TauCeti.PDE.isBoundedCkHolderDomain_ball (d := 3) (k := 1) (γ := 0)
        (by omega) le_rfl le_rfl zero_le_one zero_lt_one 0).isBoundedLipschitzDomain
    IsCompactOperator (subcriticalBoundaryTraceL (p := 2) (r := 3 / 2) Ω hΩ
      (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by rw [traceCriticalExp_def]; norm_num)) ∧
    IsCompactOperator (subcriticalInteriorEmbeddingL (p := 2) (r := 3 / 2) Ω hΩ
      (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by rw [sobolevCriticalExp_def]; norm_num)) ∧
    0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 3)))
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin 3)))) := by
  intro Ω hΩ
  exact ⟨isCompactOperator_subcriticalBoundaryTraceL (p := 2) (r := 3 / 2) Ω hΩ
      (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by rw [traceCriticalExp_def]; norm_num),
    isCompactOperator_subcriticalInteriorEmbeddingL (p := 2) (r := 3 / 2) Ω hΩ
      (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by rw [sobolevCriticalExp_def]; norm_num),
    TauCeti.PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ
      ⟨0, mem_ball_self zero_lt_one⟩⟩

end Witness

end Sobolev
