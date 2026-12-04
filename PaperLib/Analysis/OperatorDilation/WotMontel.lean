/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
public import Mathlib.Analysis.InnerProductSpace.l2Space

import PaperLib.Analysis.SeveralComplexVariablesDbar.RangeNormalFamily
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Integral.Circle.Integral
import TauCeti.Topology.Compactness.SigmaCompact

/-!
# WOT-Holomorphy Criterion and WOT-Montel Compactness for Operator-Valued Holomorphic Maps

This module develops normal-family and holomorphy principles for bounded Hilbert-space-operator
maps `f : G → (H →L[ℂ] H)` in one and finitely many complex variables:

1. **WOT-holomorphy criterion**: if `f` is locally bounded in operator norm on an open domain and
   every matrix coefficient `z ↦ ⟪k, f z h⟫_ℂ` is holomorphic, then `f` is continuous and Fréchet
   holomorphic in operator norm (`norm_sub_le_of_sphere_bound_inner_complex`,
   `differentiableOn_of_locallyBounded_inner_complex`, `differentiableOn_of_locallyBounded_inner`,
   `differentiableOn_iff_locallyBounded_inner`).
2. **WOT-Montel compactness**: any uniformly norm-bounded sequence `F n : G → (H →L[ℂ] H)` of
   holomorphic maps on an open subset `G` of a finite-dimensional complex normed space `V` into
   bounded operators on a separable complex Hilbert space `H` admits a subsequence `F ∘ φ` and a
   holomorphic limit `f` with the same norm bound whose matrix coefficients converge uniformly on
   compact subsets of `G` (`exists_subseq_tendstoUniformlyOn_wot_of_bounded`,
   `tendsto_wot_of_tendstoUniformlyOn_inner`, `exists_subseq_tendsto_wot_of_bounded`).
3. **Concrete positive and sharpness witnesses**: an explicit non-scalar holomorphic sequence on
   `EuclideanSpace ℂ (Fin 2)` and sharpness counterexamples showing that WOT-holomorphy, domain
   openness, the uniform norm bound, and the WOT topology in Montel's theorem are each essential.

## Main declarations

* `OperatorDilation.norm_sub_le_of_sphere_bound_inner_complex`,
  `OperatorDilation.continuousOn_of_locallyBounded_inner_complex`,
  `OperatorDilation.differentiableOn_of_locallyBounded_inner_complex`,
  `OperatorDilation.differentiableOn_iff_locallyBounded_inner_complex`
* `OperatorDilation.norm_sub_le_of_ball_bound_inner`,
  `OperatorDilation.continuousOn_of_locallyBounded_inner`,
  `OperatorDilation.differentiableOn_of_locallyBounded_inner`,
  `OperatorDilation.differentiableOn_iff_locallyBounded_inner`
* `OperatorDilation.exists_subseq_tendstoUniformlyOn_wot_of_bounded`,
  `OperatorDilation.tendsto_wot_of_tendstoUniformlyOn_inner`,
  `OperatorDilation.tendstoLocallyUniformlyOn_inner_of_tendstoUniformlyOn_compact`,
  `OperatorDilation.exists_subseq_tendsto_wot_of_bounded`
* `OperatorDilation.witnessUpperShiftSeq`,
  `OperatorDilation.exists_wot_subseq_witnessUpperShiftSeq`,
  `OperatorDilation.not_differentiableOn_conj_smul_id`,
  `OperatorDilation.not_differentiableOn_nonOpen_lp_seq`,
  `OperatorDilation.not_exists_wot_subseq_nat_smul_id`,
  `OperatorDilation.not_exists_norm_subseq_coordProj_lp`
-/

@[expose] public section

open Complex Filter Metric Set TopologicalSpace Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace OperatorDilation

/-! ### Section 1: Inner-Product Norm Control and One-Variable WOT-Holomorphy -/

section OneVariableWotHolomorphy

private lemma opNorm_le_of_forall_norm_inner_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x y : H, ‖⟪y, T x⟫_ℂ‖ ≤ C * ‖x‖ * ‖y‖) :
    ‖T‖ ≤ C := by
  refine T.opNorm_le_bound hC fun x ↦ ?_
  rcases eq_or_ne (T x) 0 with hx | hx
  · rw [hx, norm_zero]; exact mul_nonneg hC (norm_nonneg x)
  · refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hx)
    calc ‖T x‖ * ‖T x‖ = ‖T x‖ ^ 2 := (sq ‖T x‖).symm
      _ = RCLike.re ⟪T x, T x⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) (T x)).symm
      _ ≤ ‖⟪T x, T x⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ C * ‖x‖ * ‖T x‖ := h x (T x)

private noncomputable def innerApplyCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (h k : H) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  (innerSL ℂ k).comp (ContinuousLinearMap.apply ℂ H h)

@[simp]
private lemma innerApplyCLM_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (h k : H) (T : H →L[ℂ] H) : innerApplyCLM h k T = ⟪k, T h⟫_ℂ := rfl

private lemma continuousAt_of_eventually_norm_sub_le
    {V E : Type*} [NormedAddCommGroup V] [NormedAddCommGroup E]
    {f : V → E} {c : V} (L : ℝ) (h : ∀ᶠ z in 𝓝 c, ‖f z - f c‖ ≤ L * ‖z - c‖) :
    ContinuousAt f c := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) h ?_
  have h0 : Tendsto (fun z : V ↦ L * ‖z - c‖) (𝓝 c) (𝓝 (L * ‖c - c‖)) :=
    ((continuous_id.sub continuous_const).norm.const_mul L).tendsto c
  simpa using h0

/-- **Cauchy-integral local Lipschitz estimate for WOT-holomorphic operator families.**
If `f : ℂ → H →L[ℂ] H` has holomorphic matrix coefficients on `U`, `closedBall c R ⊆ U` with
`0 ≤ r < R`, and `‖f ζ‖ ≤ M` on `sphere c R`, then `‖f z - f w‖ ≤ M * R / (R - r) ^ 2 * ‖z - w‖`
for all `z, w ∈ closedBall c r`. -/
theorem norm_sub_le_of_sphere_bound_inner_complex
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : Set ℂ} {f : ℂ → H →L[ℂ] H} {c : ℂ} {r R M : ℝ}
    (hr0 : 0 ≤ r) (hrR : r < R) (hRU : closedBall c R ⊆ U)
    (hM : ∀ ζ ∈ sphere c R, ‖f ζ‖ ≤ M)
    (hholo : ∀ h k : H, DifferentiableOn ℂ (fun ζ ↦ ⟪k, f ζ h⟫_ℂ) U)
    {z w : ℂ} (hz : z ∈ closedBall c r) (hw : w ∈ closedBall c r) :
    ‖f z - f w‖ ≤ M * R / (R - r) ^ 2 * ‖z - w‖ := by
  have hR0 : 0 < R := hr0.trans_lt hrR
  have hRr : 0 < R - r := sub_pos.mpr hrR
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (circleMap_mem_sphere c hR0.le 0))
  refine opNorm_le_of_forall_norm_inner_le (by positivity) fun h k ↦ ?_
  let g : ℂ → ℂ := fun ζ ↦ ⟪k, f ζ h⟫_ℂ
  have hg_dc : DiffContOnCl ℂ g (ball c R) :=
    ((hholo h k).mono ((closure_ball c hR0.ne').trans_subset hRU)).diffContOnCl
  have hg_cont : ContinuousOn g (sphere c R) :=
    (hholo h k).continuousOn.mono (sphere_subset_closedBall.trans hRU)
  have hdist_lb : ∀ u ∈ closedBall c r, ∀ ζ ∈ sphere c R, R - r ≤ ‖ζ - u‖ := by
    intro u hu ζ hζ
    have h1 : R ≤ dist ζ u + dist u c := by simpa [mem_sphere.mp hζ] using dist_triangle ζ u c
    rw [dist_eq_norm] at h1
    linarith [mem_closedBall.mp hu]
  have hint_pt : ∀ u ∈ closedBall c r, CircleIntegrable (fun ζ ↦ (ζ - u)⁻¹ * g ζ) c R := by
    intro u hu
    have hne : ∀ ζ ∈ sphere c R, ζ - u ≠ 0 :=
      fun ζ hζ ↦ norm_pos_iff.mp (hRr.trans_le (hdist_lb u hu ζ hζ))
    exact (((continuousOn_id.sub continuousOn_const).inv₀ hne).mul hg_cont).circleIntegrable hR0.le
  have hz_eq : (2 * Real.pi * I : ℂ)⁻¹ * (∮ ζ in C(c, R), (ζ - z)⁻¹ * g ζ) = g z := by
    simpa [smul_eq_mul] using
      hg_dc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (closedBall_subset_ball hrR hz)
  have hw_eq : (2 * Real.pi * I : ℂ)⁻¹ * (∮ ζ in C(c, R), (ζ - w)⁻¹ * g ζ) = g w := by
    simpa [smul_eq_mul] using
      hg_dc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (closedBall_subset_ball hrR hw)
  have hsub_eq : g z - g w =
      (2 * Real.pi * I : ℂ)⁻¹ * ∮ ζ in C(c, R), ((ζ - z)⁻¹ - (ζ - w)⁻¹) * g ζ := by
    rw [← hz_eq, ← hw_eq, ← mul_sub, ← circleIntegral.integral_sub (hint_pt z hz) (hint_pt w hw)]
    exact congrArg _ (circleIntegral.integral_congr hR0.le fun _ _ ↦ by ring)
  have hint_bound : ‖∮ ζ in C(c, R), ((ζ - z)⁻¹ - (ζ - w)⁻¹) * g ζ‖ ≤
      2 * Real.pi * R * (‖z - w‖ / (R - r) ^ 2 * (M * ‖h‖ * ‖k‖)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hR0.le fun ζ hζ ↦ ?_
    have hζz : R - r ≤ ‖ζ - z‖ := hdist_lb z hz ζ hζ
    have hζw : R - r ≤ ‖ζ - w‖ := hdist_lb w hw ζ hζ
    have hne_z : ζ - z ≠ 0 := norm_pos_iff.mp (hRr.trans_le hζz)
    have hne_w : ζ - w ≠ 0 := norm_pos_iff.mp (hRr.trans_le hζw)
    have hinv : (ζ - z)⁻¹ - (ζ - w)⁻¹ = (z - w) / ((ζ - z) * (ζ - w)) := by field_simp; ring
    have hgζ : ‖g ζ‖ ≤ M * ‖h‖ * ‖k‖ := by
      calc ‖g ζ‖ ≤ ‖k‖ * ‖f ζ h‖ := norm_inner_le_norm _ _
        _ ≤ ‖k‖ * (M * ‖h‖) := by gcongr; exact (f ζ).le_of_opNorm_le (hM ζ hζ) h
        _ = M * ‖h‖ * ‖k‖ := by ring
    have hprod_lb : (R - r) ^ 2 ≤ ‖ζ - z‖ * ‖ζ - w‖ := by
      rw [sq]; exact mul_le_mul hζz hζw hRr.le (hRr.le.trans hζz)
    rw [hinv, norm_mul, norm_div, norm_mul]
    exact mul_le_mul (div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hRr) hprod_lb)
      hgζ (norm_nonneg _) (by positivity)
  rw [sub_apply, inner_sub_right]
  change ‖g z - g w‖ ≤ _
  rw [hsub_eq, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_two,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(c, R), ((ζ - z)⁻¹ - (ζ - w)⁻¹) * g ζ‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R * (‖z - w‖ / (R - r) ^ 2 * (M * ‖h‖ * ‖k‖))) := by
        gcongr
    _ = M * R / (R - r) ^ 2 * ‖z - w‖ * ‖h‖ * ‖k‖ := by
        have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
        field_simp [hpi]

/-- **One-variable WOT-holomorphy implies operator-norm continuity.**
If `U ⊆ ℂ` is open, `f : ℂ → H →L[ℂ] H` is locally bounded on `U`, and every matrix coefficient
`z ↦ ⟪k, f z h⟫_ℂ` is holomorphic on `U`, then `f` is continuous in operator norm on `U`. -/
theorem continuousOn_of_locallyBounded_inner_complex
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → H →L[ℂ] H}
    (hbdd : ∀ z ∈ U, ∃ s ∈ 𝓝 z, ∃ C : ℝ, ∀ w ∈ s, ‖f w‖ ≤ C)
    (hholo : ∀ h k : H, DifferentiableOn ℂ (fun z ↦ ⟪k, f z h⟫_ℂ) U) :
    ContinuousOn f U := by
  intro c hc
  obtain ⟨s, hs, C, hC⟩ := hbdd c hc
  obtain ⟨R, hR, hRsub⟩ := nhds_basis_closedBall.mem_iff.mp (Filter.inter_mem hs (hU.mem_nhds hc))
  have hRU : closedBall c R ⊆ U := fun w hw ↦ (hRsub hw).2
  have hCsphere : ∀ ζ ∈ sphere c R, ‖f ζ‖ ≤ C :=
    fun ζ hζ ↦ hC ζ (hRsub (sphere_subset_closedBall hζ)).1
  refine (continuousAt_of_eventually_norm_sub_le (C * R / (R - R / 2) ^ 2) ?_).continuousWithinAt
  filter_upwards [closedBall_mem_nhds c (half_pos hR)] with z hz
  exact norm_sub_le_of_sphere_bound_inner_complex (by positivity) (half_lt_self hR) hRU hCsphere
    hholo hz (mem_closedBall_self (by positivity))

/-- **One-variable WOT-holomorphy criterion.**
Let `H` be a complex Hilbert space and `U ⊆ ℂ` an open set. If `f : ℂ → H →L[ℂ] H` is locally
bounded in operator norm on `U` and every matrix coefficient `z ↦ ⟪k, f z h⟫_ℂ` is holomorphic on
`U`, then `f` is holomorphic in operator norm on `U`. -/
theorem differentiableOn_of_locallyBounded_inner_complex
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → H →L[ℂ] H}
    (hbdd : ∀ z ∈ U, ∃ s ∈ 𝓝 z, ∃ C : ℝ, ∀ w ∈ s, ‖f w‖ ≤ C)
    (hholo : ∀ h k : H, DifferentiableOn ℂ (fun z ↦ ⟪k, f z h⟫_ℂ) U) :
    DifferentiableOn ℂ f U := by
  have hcont : ContinuousOn f U := continuousOn_of_locallyBounded_inner_complex hU hbdd hholo
  intro c hc
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU c hc
  obtain ⟨R, hR, hRε⟩ : ∃ R : ℝ≥0, 0 < R ∧ (R : ℝ) < ε :=
    ⟨(ε / 2).toNNReal, by simpa using hε, by rw [Real.coe_toNNReal _ (by positivity)]; linarith⟩
  have hRU : closedBall c R ⊆ U := (closedBall_subset_ball hRε).trans hεU
  have hsphere : sphere c (R : ℝ) ⊆ U := sphere_subset_closedBall.trans hRU
  have heq : ∀ z ∈ ball c (R : ℝ),
      (2 * Real.pi * I : ℂ)⁻¹ • (∮ w in C(c, R), (w - z)⁻¹ • f w) = f z := by
    intro z hz
    have hne : ∀ w ∈ sphere c (R : ℝ), w - z ≠ 0 := fun w hw ↦
      sub_ne_zero.mpr fun h ↦ (mem_ball.mp hz).ne (h ▸ mem_sphere.mp hw)
    have hint : CircleIntegrable (fun w ↦ (w - z)⁻¹ • f w) c R :=
      (((continuousOn_id.sub continuousOn_const).inv₀ hne).smul
        (hcont.mono hsphere)).circleIntegrable R.coe_nonneg
    ext h
    refine ext_inner_left ℂ fun k ↦ ?_
    change innerApplyCLM h k ((2 * Real.pi * I : ℂ)⁻¹ • ∮ w in C(c, R), (w - z)⁻¹ • f w) =
      ⟪k, f z h⟫_ℂ
    rw [map_smul, ← (innerApplyCLM h k).circleIntegral_comp_comm hint]
    simp only [map_smul, innerApplyCLM_apply]
    exact ((hholo h k).mono ((closure_ball c (NNReal.coe_ne_zero.mpr hR.ne')).trans_subset
      hRU)).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz
  have hps := hasFPowerSeriesOn_cauchy_integral
    ((hcont.mono hsphere).circleIntegrable R.coe_nonneg) hR
  refine (hps.analyticAt.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (NNReal.coe_pos.mpr hR))] with z hz
  exact (heq z hz).symm

/-- **One-variable WOT-holomorphy equivalence.**
On an open set `U ⊆ ℂ`, an operator-valued map `f : ℂ → H →L[ℂ] H` into bounded operators on a
complex Hilbert space `H` is holomorphic if and only if it is locally bounded on `U` and all its
matrix coefficients `z ↦ ⟪k, f z h⟫_ℂ` are holomorphic on `U`. -/
theorem differentiableOn_iff_locallyBounded_inner_complex
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → H →L[ℂ] H} :
    DifferentiableOn ℂ f U ↔
      (∀ z ∈ U, ∃ s ∈ 𝓝 z, ∃ C : ℝ, ∀ w ∈ s, ‖f w‖ ≤ C) ∧
        ∀ h k : H, DifferentiableOn ℂ (fun z ↦ ⟪k, f z h⟫_ℂ) U := by
  refine ⟨fun hf ↦ ⟨fun z hz ↦ ?_,
      fun h k ↦ (innerApplyCLM h k).differentiable.comp_differentiableOn hf⟩,
    fun ⟨hbdd, hholo⟩ ↦ differentiableOn_of_locallyBounded_inner_complex hU hbdd hholo⟩
  have hcont : ContinuousAt f z := (hf.differentiableAt (hU.mem_nhds hz)).continuousAt
  exact ⟨{w | ‖f w‖ < ‖f z‖ + 1}, hcont.norm.eventually_lt_const (lt_add_one ‖f z‖),
    ‖f z‖ + 1, fun _ hw ↦ le_of_lt hw⟩

end OneVariableWotHolomorphy

/-! ### Section 2: Several-Variable WOT-Holomorphy on Finite-Dimensional Normed Spaces -/

section SeveralVariableWotHolomorphy

/-- **Local Lipschitz bound at the center of a ball for WOT-holomorphic maps.**
On an open ball `ball c R` in any complex normed space `V`, if `‖f w‖ ≤ M` on `ball c R` and every
matrix coefficient `w ↦ ⟪k, f w h⟫_ℂ` is Fréchet holomorphic on `ball c R`, then
`‖f z - f c‖ ≤ 2 * M / R * ‖z - c‖` for all `z ∈ ball c R`. -/
theorem norm_sub_le_of_ball_bound_inner
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f : V → H →L[ℂ] H} {c z : V} {R M : ℝ}
    (hz : z ∈ ball c R) (hM : ∀ w ∈ ball c R, ‖f w‖ ≤ M)
    (hholo : ∀ h k : H, DifferentiableOn ℂ (fun w ↦ ⟪k, f w h⟫_ℂ) (ball c R)) :
    ‖f z - f c‖ ≤ 2 * M / R * ‖z - c‖ := by
  have hR : 0 < R := nonempty_ball.mp ⟨z, hz⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c (mem_ball_self hR))
  refine opNorm_le_of_forall_norm_inner_le (by positivity) fun h k ↦ ?_
  let g : V → ℂ := fun w ↦ ⟪k, f w h⟫_ℂ
  have hmaps : MapsTo g (ball c R) (closedBall (g c) (2 * M * ‖h‖ * ‖k‖)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    have hbd : ∀ u ∈ ball c R, ‖g u‖ ≤ M * ‖h‖ * ‖k‖ := fun u hu ↦ by
      calc ‖g u‖ ≤ ‖k‖ * ‖f u h‖ := norm_inner_le_norm _ _
        _ ≤ ‖k‖ * (M * ‖h‖) := by gcongr; exact (f u).le_of_opNorm_le (hM u hu) h
        _ = M * ‖h‖ * ‖k‖ := by ring
    calc ‖g w - g c‖ ≤ ‖g w‖ + ‖g c‖ := norm_sub_le _ _
      _ ≤ M * ‖h‖ * ‖k‖ + M * ‖h‖ * ‖k‖ := add_le_add (hbd w hw) (hbd c (mem_ball_self hR))
      _ = 2 * M * ‖h‖ * ‖k‖ := by ring
  have hschwarz := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hholo h k) hmaps hz
  rw [sub_apply, inner_sub_right]
  calc ‖g z - g c‖ = dist (g z) (g c) := (dist_eq_norm _ _).symm
    _ ≤ 2 * M * ‖h‖ * ‖k‖ / R * dist z c := hschwarz
    _ = 2 * M / R * ‖z - c‖ * ‖h‖ * ‖k‖ := by rw [dist_eq_norm]; ring

/-- **Multivariable WOT-holomorphy implies operator-norm continuity.**
On an open subset `G` of any complex normed space `V`, if `f : V → H →L[ℂ] H` is locally bounded
on `G` and every matrix coefficient `z ↦ ⟪k, f z h⟫_ℂ` is holomorphic on `G`, then `f` is
continuous in operator norm on `G`. -/
theorem continuousOn_of_locallyBounded_inner
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {G : Set V} (hG : IsOpen G) {f : V → H →L[ℂ] H}
    (hbdd : ∀ z ∈ G, ∃ s ∈ 𝓝 z, ∃ C : ℝ, ∀ w ∈ s, ‖f w‖ ≤ C)
    (hholo : ∀ h k : H, DifferentiableOn ℂ (fun z ↦ ⟪k, f z h⟫_ℂ) G) :
    ContinuousOn f G := by
  intro c hc
  obtain ⟨s, hs, C, hC⟩ := hbdd c hc
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs (hG.mem_nhds hc))
  refine (continuousAt_of_eventually_norm_sub_le (2 * C / R) ?_).continuousWithinAt
  filter_upwards [ball_mem_nhds c hR] with z hz
  exact norm_sub_le_of_ball_bound_inner hz (fun w hw ↦ hC w (hRsub hw).1)
    fun h k ↦ (hholo h k).mono fun w hw ↦ (hRsub hw).2

/-- **Multivariable WOT-holomorphy criterion on finite-dimensional complex normed spaces.**
Let `V` be a finite-dimensional complex normed space, `H` a complex Hilbert space, and `G ⊆ V` an
open set. If `f : V → H →L[ℂ] H` is locally bounded in operator norm on `G` and every matrix
coefficient `z ↦ ⟪k, f z h⟫_ℂ` is holomorphic on `G`, then `f` is holomorphic in operator norm on
`G`. -/
theorem differentiableOn_of_locallyBounded_inner
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Set V} (hG : IsOpen G) {f : V → H →L[ℂ] H}
    (hbdd : ∀ z ∈ G, ∃ s ∈ 𝓝 z, ∃ C : ℝ, ∀ w ∈ s, ‖f w‖ ≤ C)
    (hholo : ∀ h k : H, DifferentiableOn ℂ (fun z ↦ ⟪k, f z h⟫_ℂ) G) :
    DifferentiableOn ℂ f G := by
  have hcont : ContinuousOn f G := continuousOn_of_locallyBounded_inner hG hbdd hholo
  let e := (Module.finBasis ℂ V).equivFunL
  let U : Set (Fin (Module.finrank ℂ V) → ℂ) := e.symm ⁻¹' G
  have hU_open : IsOpen U := hG.preimage e.symm.continuous
  let F : (Fin (Module.finrank ℂ V) → ℂ) → H →L[ℂ] H := f ∘ e.symm
  have hF_cont : ContinuousOn F U := hcont.comp e.symm.continuous.continuousOn (mapsTo_preimage _ _)
  have hF_slice : ∀ y ∈ U, ∀ i, DifferentiableAt ℂ (fun x ↦ F (Function.update y i x)) (y i) := by
    intro y hy i
    let φ : ℂ → (Fin (Module.finrank ℂ V) → ℂ) := fun x ↦ Function.update y i x
    have hφ_diff : Differentiable ℂ φ := by
      rw [differentiable_pi]; intro j
      by_cases hj : j = i
      · subst hj; simp [φ]
      · simp [φ, Function.update_of_ne hj]
    let W : Set ℂ := φ ⁻¹' U
    have hW_open : IsOpen W := hU_open.preimage hφ_diff.continuous
    have hyW : y i ∈ W := by change Function.update y i (y i) ∈ U; simpa using hy
    have hψ_diff : Differentiable ℂ (fun x ↦ e.symm (φ x)) := e.symm.differentiable.comp hφ_diff
    have hW_bdd : ∀ x ∈ W, ∃ s ∈ 𝓝 x, ∃ C : ℝ, ∀ w ∈ s, ‖F (φ w)‖ ≤ C := by
      intro x hx
      obtain ⟨s, hs, C, hC⟩ := hbdd (e.symm (φ x)) hx
      exact ⟨(fun w ↦ e.symm (φ w)) ⁻¹' s, hψ_diff.continuous.continuousAt.preimage_mem_nhds hs,
        C, fun w hw ↦ hC _ hw⟩
    have hW_holo : ∀ h k : H, DifferentiableOn ℂ (fun x ↦ ⟪k, F (φ x) h⟫_ℂ) W := fun h k ↦
      (hholo h k).comp hψ_diff.differentiableOn fun _ hx ↦ hx
    exact (differentiableOn_of_locallyBounded_inner_complex hW_open hW_bdd hW_holo).differentiableAt
      (hW_open.mem_nhds hyW)
  have hF_anal : AnalyticOnNhd ℂ F U :=
    hF_cont.analyticOnNhd_of_differentiableAt_update hU_open hF_slice
  have hf_eq : f = F ∘ e := by ext z x; simp [F]
  rw [hf_eq]
  exact hF_anal.differentiableOn.comp e.differentiableOn fun z hz ↦ by simp [U, hz]

/-- **Multivariable WOT-holomorphy equivalence on finite-dimensional complex normed spaces.**
On an open subset `G` of a finite-dimensional complex normed space `V`, an operator-valued map
`f : V → H →L[ℂ] H` into bounded operators on a complex Hilbert space `H` is holomorphic if and
only if it is locally bounded on `G` and every matrix coefficient `z ↦ ⟪k, f z h⟫_ℂ` is
holomorphic on `G`. -/
theorem differentiableOn_iff_locallyBounded_inner
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Set V} (hG : IsOpen G) {f : V → H →L[ℂ] H} :
    DifferentiableOn ℂ f G ↔
      (∀ z ∈ G, ∃ s ∈ 𝓝 z, ∃ C : ℝ, ∀ w ∈ s, ‖f w‖ ≤ C) ∧
        ∀ h k : H, DifferentiableOn ℂ (fun z ↦ ⟪k, f z h⟫_ℂ) G := by
  refine ⟨fun hf ↦ ⟨fun z hz ↦ ?_,
      fun h k ↦ (innerApplyCLM h k).differentiable.comp_differentiableOn hf⟩,
    fun ⟨hbdd, hholo⟩ ↦ differentiableOn_of_locallyBounded_inner hG hbdd hholo⟩
  have hcont : ContinuousAt f z := (hf.differentiableAt (hG.mem_nhds hz)).continuousAt
  exact ⟨{w | ‖f w‖ < ‖f z‖ + 1}, hcont.norm.eventually_lt_const (lt_add_one ‖f z‖),
    ‖f z‖ + 1, fun _ hw ↦ le_of_lt hw⟩

end SeveralVariableWotHolomorphy

/-! ### Section 3: WOT-Montel Compactness for Bounded Holomorphic Operator Sequences -/

section WotMontel

private lemma exists_relCompact_open_exhaustion
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {G : Set V} (hG : IsOpen G) :
    ∃ U : ℕ → Set V, (∀ m, IsOpen (U m)) ∧ (∀ m, IsCompact (closure (U m))) ∧
      (∀ m, closure (U m) ⊆ G) ∧ ∀ K : Set V, IsCompact K → K ⊆ G → ∃ m, K ⊆ U m := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have : SecondCountableTopology V :=
    (Module.finBasis ℂ V).equivFunL.toHomeomorph.secondCountableTopology
  have : LocallyCompactSpace G := hG.locallyCompactSpace
  obtain ⟨L, hL_cpt, hL_sub, -, hL_exh⟩ :=
    hG.exists_monotone_isCompact_subset_forall_isCompact_subset_exists_subset
  have hthick : ∀ m : ℕ, ∃ W : Set V,
      L m ⊆ W ∧ IsOpen W ∧ IsCompact (closure W) ∧ closure W ⊆ G := by
    intro m
    choose r hr_pos hr_sub using fun x : L m ↦
      nhds_basis_closedBall.mem_iff.mp (hG.mem_nhds (hL_sub m x.2))
    obtain ⟨s, hs⟩ := (hL_cpt m).elim_finite_subcover (fun x : L m ↦ ball (x : V) (r x))
      (fun _ ↦ isOpen_ball) fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr_pos ⟨x, hx⟩)⟩
    refine ⟨⋃ x ∈ s, ball (x : V) (r x), hs, isOpen_biUnion fun _ _ ↦ isOpen_ball, ?_, ?_⟩
    · refine (s.isCompact_biUnion fun x _ ↦ isCompact_closedBall (x : V) (r x)).of_isClosed_subset
        isClosed_closure ?_
      rw [Finset.closure_biUnion]
      exact iUnion₂_mono fun _ _ ↦ closure_ball_subset_closedBall
    · rw [Finset.closure_biUnion]
      exact iUnion₂_subset fun x _ ↦ closure_ball_subset_closedBall.trans (hr_sub x)
  choose U hLU hU_open hU_cpt hU_sub using hthick
  refine ⟨U, hU_open, hU_cpt, hU_sub, fun K hK hKG ↦ ?_⟩
  obtain ⟨m, hm⟩ := hL_exh K hK hKG
  exact ⟨m, hm.trans (hLU m)⟩

private lemma exists_cantor_diagonal_subseq {P : ℕ → (ℕ → ℕ) → Prop}
    (hextract : ∀ q (α : ℕ → ℕ), StrictMono α → ∃ θ : ℕ → ℕ, StrictMono θ ∧ P q (α ∘ θ))
    (hcomp : ∀ q (α β : ℕ → ℕ), StrictMono β → P q α → P q (α ∘ β))
    (htail : ∀ q (α : ℕ → ℕ), P q (fun r ↦ α (r + q)) → P q α) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ q, P q φ := by
  let stepθ : (q : ℕ) → (α : ℕ → ℕ) → StrictMono α → ℕ → ℕ :=
    fun q α hα ↦ Classical.choose (hextract q α hα)
  have hstep : ∀ q α (hα : StrictMono α),
      StrictMono (stepθ q α hα) ∧ P q (α ∘ stepθ q α hα) :=
    fun q α hα ↦ Classical.choose_spec (hextract q α hα)
  let seq : ℕ → { α : ℕ → ℕ // StrictMono α } := Nat.rec
    ⟨stepθ 0 id strictMono_id, (hstep 0 id strictMono_id).1⟩
    fun q prev ↦ ⟨prev.1 ∘ stepθ (q + 1) prev.1 prev.2,
      prev.2.comp (hstep (q + 1) prev.1 prev.2).1⟩
  have hseqP : ∀ q, P q (seq q).1 := fun q ↦ by
    cases q with
    | zero => exact (hstep 0 id strictMono_id).2
    | succ q => exact (hstep (q + 1) (seq q).1 (seq q).2).2
  let φ : ℕ → ℕ := fun n ↦ (seq n).1 n
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ (seq n).2
    ((Nat.lt_succ_self n).trans_le ((hstep (n + 1) (seq n).1 (seq n).2).1.id_le (n + 1)))
  refine ⟨φ, hφ_strict, fun q ↦ htail q φ ?_⟩
  let η : ℕ → { γ : ℕ → ℕ // StrictMono γ } := Nat.rec ⟨id, strictMono_id⟩ fun r prev ↦
    ⟨prev.1 ∘ stepθ (q + r + 1) (seq (q + r)).1 (seq (q + r)).2,
      prev.2.comp (hstep (q + r + 1) (seq (q + r)).1 (seq (q + r)).2).1⟩
  have hη_eq : ∀ r, (seq (q + r)).1 = (seq q).1 ∘ (η r).1 := fun r ↦ by
    induction r with
    | zero => rfl
    | succ r ih => exact congrArg (· ∘ stepθ (q + r + 1) (seq (q + r)).1 (seq (q + r)).2) ih
  let β : ℕ → ℕ := fun r ↦ (η r).1 (r + q)
  have hβ_strict : StrictMono β := strictMono_nat_of_lt_succ fun r ↦ (η r).2
    ((Nat.add_lt_add_right (Nat.lt_succ_self r) q).trans_le
      ((hstep (q + r + 1) (seq (q + r)).1 (seq (q + r)).2).1.id_le (r + 1 + q)))
  have hφ_tail : (fun r ↦ φ (r + q)) = (seq q).1 ∘ β := by
    funext r; change (seq (r + q)).1 (r + q) = (seq q).1 ((η r).1 (r + q))
    rw [Nat.add_comm r q, hη_eq r]; rfl
  rw [hφ_tail]
  exact hcomp q (seq q).1 β hβ_strict (hseqP q)

private lemma norm_inner_apply_lt_of_opNorm_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} {B ε : ℝ} {x y : H}
    (hB0 : 0 ≤ B) (hT : ‖T‖ ≤ B) (hx : ‖x‖ < ε / (6 * (B + 1) * (‖y‖ + 1))) :
    ‖⟪y, T x⟫_ℂ‖ < ε / 6 := by
  have hden : 0 < (B + 1) * (‖y‖ + 1) := by positivity
  calc ‖⟪y, T x⟫_ℂ‖ ≤ ‖y‖ * (B * ‖x‖) := by
        refine (norm_inner_le_norm _ _).trans ?_
        gcongr; exact T.le_of_opNorm_le hT x
    _ ≤ ((B + 1) * (‖y‖ + 1)) * ‖x‖ := by nlinarith [norm_nonneg x, norm_nonneg y]
    _ < ((B + 1) * (‖y‖ + 1)) * (ε / (6 * (B + 1) * (‖y‖ + 1))) := mul_lt_mul_of_pos_left hx hden
    _ = ε / 6 := by have hne := hden.ne'; field_simp [hne]

/-- **WOT-Montel compactness for bounded holomorphic operator sequences.**
Let `V` be a finite-dimensional complex normed space, `H` a separable complex Hilbert space, and
`G ⊆ V` an open set. Any sequence `F : ℕ → V → H →L[ℂ] H` of holomorphic operator-valued maps on
`G` uniformly bounded in operator norm by `B` admits a strictly monotone index map `φ : ℕ → ℕ` and
a holomorphic map `f : V → H →L[ℂ] H` on `G` bounded by `B` such that for every compact subset
`K ⊆ G` and all `h, k : H`, `z ↦ ⟪k, F (φ n) z h⟫_ℂ` converges uniformly on `K` to
`z ↦ ⟪k, f z h⟫_ℂ`. -/
theorem exists_subseq_tendstoUniformlyOn_wot_of_bounded
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] {G : Set V} (hG : IsOpen G) {B : ℝ} {F : ℕ → V → H →L[ℂ] H}
    (hF_holo : ∀ n, DifferentiableOn ℂ (F n) G) (hF_bdd : ∀ n, ∀ z ∈ G, ‖F n z‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (f : V → H →L[ℂ] H),
      StrictMono φ ∧ DifferentiableOn ℂ f G ∧ (∀ z ∈ G, ‖f z‖ ≤ B) ∧
        ∀ (K : Set V), IsCompact K → K ⊆ G → ∀ h k : H,
          TendstoUniformlyOn (fun n z ↦ ⟪k, F (φ n) z h⟫_ℂ) (fun z ↦ ⟪k, f z h⟫_ℂ) atTop K := by
  classical
  rcases G.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · refine ⟨id, 0, strictMono_id, differentiableOn_empty, fun _ hz ↦ False.elim hz,
      fun K _ hK _ _ ↦ ?_⟩
    rw [subset_empty_iff.mp hK]; exact tendstoUniformlyOn_empty
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hF_bdd 0 z₀ hz₀)
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq H
  obtain ⟨U, hU_open, hU_cpt, hU_sub, hU_exh⟩ := exists_relCompact_open_exhaustion hG
  let decode : ℕ → ℕ × ℕ × ℕ := fun q ↦ (q.unpair.1, q.unpair.2.unpair.1, q.unpair.2.unpair.2)
  let P : ℕ → (ℕ → ℕ) → Prop := fun q α ↦
    let (m, i, j) := decode q
    ∃ g : V → ℂ, TendstoUniformlyOn (fun n z ↦ ⟪d j, F (α n) z (d i)⟫_ℂ) g atTop (U m)
  obtain ⟨φ, hφ_strict, hφP⟩ := exists_cantor_diagonal_subseq (P := P)
    (fun q α _ ↦ by
      dsimp only [P]
      set m := (decode q).1; set i := (decode q).2.1; set j := (decode q).2.2
      have hh_holo : ∀ r, DifferentiableOn ℂ (fun z ↦ ⟪d j, F (α r) z (d i)⟫_ℂ) G := fun r ↦
        (innerApplyCLM (d i) (d j)).differentiable.comp_differentiableOn (hF_holo (α r))
      have hh_bdd : ∀ r, ∀ z ∈ G, ‖⟪d j, F (α r) z (d i)⟫_ℂ‖ ≤ B * ‖d i‖ * ‖d j‖ := fun r z hz ↦ by
        calc ‖⟪d j, F (α r) z (d i)⟫_ℂ‖ ≤ ‖d j‖ * ‖F (α r) z (d i)‖ := norm_inner_le_norm _ _
          _ ≤ ‖d j‖ * (B * ‖d i‖) := by gcongr; exact (F (α r) z).le_of_opNorm_le (hF_bdd _ z hz) _
          _ = B * ‖d i‖ * ‖d j‖ := by ring
      obtain ⟨θ, g, hθ, -, hg_unif⟩ :=
        Complex.exists_subseq_tendstoUniformlyOn_of_bounded_holomorphic
          (hU_open m) hG (hU_cpt m) (hU_sub m) hh_holo hh_bdd
      exact ⟨θ, hθ, g, hg_unif⟩)
    (fun q α β hβ ⟨g, hg⟩ ↦ ⟨g, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      hβ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hg ε hε)⟩)
    (fun q α ⟨g, hg⟩ ↦ by
      refine ⟨g, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hg ε hε)
      refine eventually_atTop.mpr ⟨N + q, fun n hn z hz ↦ ?_⟩
      simpa [Nat.sub_add_cancel (Nat.le_of_add_left_le hn)] using
        hN (n - q) (Nat.le_sub_of_add_le hn) z hz)
  have hd_unif : ∀ m i j : ℕ, ∃ g : V → ℂ,
      TendstoUniformlyOn (fun n z ↦ ⟪d j, F (φ n) z (d i)⟫_ℂ) g atTop (U m) := fun m i j ↦ by
    simpa only [P, decode, Nat.unpair_pair] using hφP (Nat.pair m (Nat.pair i j))
  have hcauchy_K : ∀ (K : Set V), IsCompact K → K ⊆ G → ∀ h k : H,
      UniformCauchySeqOn (fun n z ↦ ⟪k, F (φ n) z h⟫_ℂ) atTop K := by
    intro K hK hKG h k
    obtain ⟨m, hm⟩ := hU_exh K hK hKG
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨i, hi⟩ :=
      Metric.denseRange_iff.mp hd_dense h (ε / (6 * (B + 1) * (‖k‖ + 1))) (by positivity)
    obtain ⟨j, hj⟩ :=
      Metric.denseRange_iff.mp hd_dense k (ε / (6 * (B + 1) * (‖d i‖ + 1))) (by positivity)
    have happrox : ∀ n : ℕ, ∀ z ∈ G,
        dist ⟪k, F (φ n) z h⟫_ℂ ⟪d j, F (φ n) z (d i)⟫_ℂ < ε / 3 := by
      intro n z hz
      rw [dist_eq_norm]
      have hsplit : ⟪k, F (φ n) z h⟫_ℂ - ⟪d j, F (φ n) z (d i)⟫_ℂ =
          ⟪k, F (φ n) z (h - d i)⟫_ℂ + ⟪k - d j, F (φ n) z (d i)⟫_ℂ := by
        rw [map_sub, inner_sub_right, inner_sub_left]; ring
      have h1 : ‖⟪k, F (φ n) z (h - d i)⟫_ℂ‖ < ε / 6 :=
        norm_inner_apply_lt_of_opNorm_le hB0 (hF_bdd (φ n) z hz) (by simpa [dist_eq_norm] using hi)
      have h2 : ‖⟪k - d j, F (φ n) z (d i)⟫_ℂ‖ < ε / 6 := by
        have hkj : ‖k - d j‖ < ε / (6 * (B + 1) * (‖d i‖ + 1)) := by simpa [dist_eq_norm] using hj
        have hden : 0 < (B + 1) * (‖d i‖ + 1) := by positivity
        calc ‖⟪k - d j, F (φ n) z (d i)⟫_ℂ‖
            ≤ ‖k - d j‖ * (B * ‖d i‖) := (norm_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left ((F (φ n) z).le_of_opNorm_le (hF_bdd _ z hz) _)
                (norm_nonneg _))
          _ ≤ ((B + 1) * (‖d i‖ + 1)) * ‖k - d j‖ := by
              nlinarith [norm_nonneg (d i), norm_nonneg (k - d j)]
          _ < ((B + 1) * (‖d i‖ + 1)) * (ε / (6 * (B + 1) * (‖d i‖ + 1))) :=
              mul_lt_mul_of_pos_left hkj hden
          _ = ε / 6 := by have hne := hden.ne'; field_simp [hne]
      rw [hsplit]
      linarith [norm_add_le ⟪k, F (φ n) z (h - d i)⟫_ℂ ⟪k - d j, F (φ n) z (d i)⟫_ℂ]
    obtain ⟨g, hg⟩ := hd_unif m i j
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hg (ε / 6) (by positivity))
    refine ⟨N, fun a ha b hb z hzK ↦ ?_⟩
    have ha_app := happrox a z (hKG hzK)
    have hb_app : dist ⟪d j, F (φ b) z (d i)⟫_ℂ ⟪k, F (φ b) z h⟫_ℂ < ε / 3 := by
      rw [dist_comm]; exact happrox b z (hKG hzK)
    have ha_g : dist ⟪d j, F (φ a) z (d i)⟫_ℂ (g z) < ε / 6 := by
      rw [dist_comm]; exact hN a ha z (hm hzK)
    have hb_g : dist (g z) ⟪d j, F (φ b) z (d i)⟫_ℂ < ε / 6 := hN b hb z (hm hzK)
    linarith [dist_triangle4 ⟪k, F (φ a) z h⟫_ℂ ⟪d j, F (φ a) z (d i)⟫_ℂ
        ⟪d j, F (φ b) z (d i)⟫_ℂ ⟪k, F (φ b) z h⟫_ℂ,
      dist_triangle ⟪d j, F (φ a) z (d i)⟫_ℂ (g z) ⟪d j, F (φ b) z (d i)⟫_ℂ]
  have hpt_exists : ∀ z ∈ G, ∃ T : H →L[ℂ] H, ‖T‖ ≤ B ∧
      Tendsto (fun n ↦ ContinuousLinearMapWOT.ofCLM (F (φ n) z)) atTop
        (𝓝 (ContinuousLinearMapWOT.ofCLM T)) := fun z hz ↦
    ContinuousLinearMapWOT.exists_norm_le_tendsto_of_tendsto_inner
      (Eventually.of_forall fun n ↦ hF_bdd (φ n) z hz) fun h k ↦
        cauchy_map_iff_exists_tendsto.mp
          ((hcauchy_K {z} isCompact_singleton (singleton_subset_iff.mpr hz) h k).cauchy_map
            (mem_singleton z))
  let f : V → H →L[ℂ] H := fun z ↦ if hz : z ∈ G then Classical.choose (hpt_exists z hz) else 0
  have hf_bdd : ∀ z ∈ G, ‖f z‖ ≤ B := fun z hz ↦ by
    simp only [f, hz, ↓reduceDIte]; exact (Classical.choose_spec (hpt_exists z hz)).1
  have hf_pt : ∀ z ∈ G, ∀ h k : H,
      Tendsto (fun n ↦ ⟪k, F (φ n) z h⟫_ℂ) atTop (𝓝 ⟪k, f z h⟫_ℂ) := by
    intro z hz h k
    have hwot : Tendsto (fun n ↦ ContinuousLinearMapWOT.ofCLM (F (φ n) z)) atTop
        (𝓝 (ContinuousLinearMapWOT.ofCLM (f z))) := by
      simp only [f, hz, ↓reduceDIte]; exact (Classical.choose_spec (hpt_exists z hz)).2
    exact ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp hwot h k
  have hf_unif : ∀ (K : Set V), IsCompact K → K ⊆ G → ∀ h k : H,
      TendstoUniformlyOn (fun n z ↦ ⟪k, F (φ n) z h⟫_ℂ) (fun z ↦ ⟪k, f z h⟫_ℂ) atTop K :=
    fun K hK hKG h k ↦
      (hcauchy_K K hK hKG h k).tendstoUniformlyOn_of_tendsto fun z hz ↦ hf_pt z (hKG hz) h k
  have hf_holo : DifferentiableOn ℂ f G := by
    have : ProperSpace V := FiniteDimensional.proper ℂ V
    refine differentiableOn_of_locallyBounded_inner hG
      (fun z hz ↦ ⟨G, hG.mem_nhds hz, B, fun w hw ↦ hf_bdd w hw⟩) fun h k z hz ↦ ?_
    obtain ⟨r, hr, hrG⟩ := nhds_basis_closedBall.mem_iff.mp (hG.mem_nhds hz)
    have hunif_ball :=
      (hf_unif (closedBall z r) (isCompact_closedBall z r) hrG h k).mono ball_subset_closedBall
    have hdiff_ball : DifferentiableOn ℂ (fun w ↦ ⟪k, f w h⟫_ℂ) (ball z r) :=
      hunif_ball.differentiableOn
        (Eventually.of_forall fun n ↦
          ((innerApplyCLM h k).differentiable.comp_differentiableOn (hF_holo (φ n))).mono
            (ball_subset_closedBall.trans hrG))
        isOpen_ball
    exact
      (hdiff_ball.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableWithinAt
  exact ⟨φ, f, hφ_strict, hf_holo, hf_bdd, hf_unif⟩

/-- **Pointwise WOT convergence from compact-uniform matrix-coefficient convergence.**
If the matrix coefficients of `F (φ n)` converge uniformly on compact subsets of `G` to those of
`f`, then at every `z ∈ G` the operators `F (φ n) z` converge to `f z` in `H →WOT[ℂ] H`. -/
theorem tendsto_wot_of_tendstoUniformlyOn_inner
    {V : Type*} [TopologicalSpace V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Set V} {F : ℕ → V → H →L[ℂ] H} {φ : ℕ → ℕ} {f : V → H →L[ℂ] H}
    (hunif : ∀ (K : Set V), IsCompact K → K ⊆ G → ∀ h k : H,
      TendstoUniformlyOn (fun n z ↦ ⟪k, F (φ n) z h⟫_ℂ) (fun z ↦ ⟪k, f z h⟫_ℂ) atTop K) :
    ∀ z ∈ G, Tendsto (fun n ↦ ContinuousLinearMapWOT.ofCLM (F (φ n) z)) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM (f z))) := fun z hz ↦
  ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr fun h k ↦
    (hunif {z} isCompact_singleton (singleton_subset_iff.mpr hz) h k).tendsto_at (mem_singleton z)

/-- **Locally uniform matrix-coefficient convergence on `G` from compact-uniform convergence.** -/
theorem tendstoLocallyUniformlyOn_inner_of_tendstoUniformlyOn_compact
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {G : Set V} (hG : IsOpen G) {F : ℕ → V → H →L[ℂ] H} {φ : ℕ → ℕ} {f : V → H →L[ℂ] H}
    (hunif : ∀ (K : Set V), IsCompact K → K ⊆ G → ∀ h k : H,
      TendstoUniformlyOn (fun n z ↦ ⟪k, F (φ n) z h⟫_ℂ) (fun z ↦ ⟪k, f z h⟫_ℂ) atTop K)
    (h k : H) :
    TendstoLocallyUniformlyOn (fun n z ↦ ⟪k, F (φ n) z h⟫_ℂ) (fun z ↦ ⟪k, f z h⟫_ℂ) atTop G := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hG).mpr fun K hKG hK ↦ hunif K hK hKG h k

/-- **Pointwise WOT-Montel corollary.**
Under the hypotheses of `exists_subseq_tendstoUniformlyOn_wot_of_bounded`, there exist a strictly
monotone subsequence `φ : ℕ → ℕ` and a holomorphic map `f : V → H →L[ℂ] H` bounded by `B` on `G`
such that `F (φ n) z` converges to `f z` in `H →WOT[ℂ] H` for every `z ∈ G`. -/
theorem exists_subseq_tendsto_wot_of_bounded
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] {G : Set V} (hG : IsOpen G) {B : ℝ} {F : ℕ → V → H →L[ℂ] H}
    (hF_holo : ∀ n, DifferentiableOn ℂ (F n) G) (hF_bdd : ∀ n, ∀ z ∈ G, ‖F n z‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (f : V → H →L[ℂ] H),
      StrictMono φ ∧ DifferentiableOn ℂ f G ∧ (∀ z ∈ G, ‖f z‖ ≤ B) ∧
        ∀ z ∈ G, Tendsto (fun n ↦ ContinuousLinearMapWOT.ofCLM (F (φ n) z)) atTop
          (𝓝 (ContinuousLinearMapWOT.ofCLM (f z))) := by
  obtain ⟨φ, f, hφ, hf_holo, hf_bdd, hunif⟩ :=
    exists_subseq_tendstoUniformlyOn_wot_of_bounded hG hF_holo hF_bdd
  exact ⟨φ, f, hφ, hf_holo, hf_bdd, tendsto_wot_of_tendstoUniformlyOn_inner hunif⟩

end WotMontel

/-! ### Section 4: Concrete Positive Witness and Hypothesis-Sharpness Counterexamples -/

section Witnesses

/-- Explicit non-scalar holomorphic operator sequence on `EuclideanSpace ℂ (Fin 2)` combining
diagonal coordinate multiplication and a damped nilpotent rank-one upper-triangular term. -/
noncomputable def witnessUpperShiftSeq (n : ℕ) (z : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  z.ofLp 0 • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) +
    ((n + 1 : ℂ)⁻¹ * z.ofLp 1) •
      InnerProductSpace.rankOne ℂ
        (EuclideanSpace.single 0 (1 : ℂ)) (EuclideanSpace.single 1 (1 : ℂ))

/-- Definitional formula for `OperatorDilation.witnessUpperShiftSeq`. -/
theorem witnessUpperShiftSeq_def (n : ℕ) (z : EuclideanSpace ℂ (Fin 2)) :
    witnessUpperShiftSeq n z =
      z.ofLp 0 • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) +
        ((n + 1 : ℂ)⁻¹ * z.ofLp 1) •
          InnerProductSpace.rankOne ℂ
            (EuclideanSpace.single 0 (1 : ℂ)) (EuclideanSpace.single 1 (1 : ℂ)) := rfl

@[simp, grind =]
theorem witnessUpperShiftSeq_apply (n : ℕ) (z x : EuclideanSpace ℂ (Fin 2)) :
    witnessUpperShiftSeq n z x =
      z.ofLp 0 • x +
        ((n + 1 : ℂ)⁻¹ * z.ofLp 1) •
          InnerProductSpace.rankOne ℂ
            (EuclideanSpace.single 0 (1 : ℂ)) (EuclideanSpace.single 1 (1 : ℂ)) x := rfl

/-- **Positive witness on `EuclideanSpace ℂ (Fin 2)`.**
`witnessUpperShiftSeq` is non-scalar (`witnessUpperShiftSeq 0 (single 1 1)` swaps coordinates
asymmetrically), holomorphic on the open unit ball `ball 0 1 ⊆ ℂ²` via
`differentiableOn_of_locallyBounded_inner`, uniformly bounded by `2`, and admits a WOT-Montel
convergent subsequence via `exists_subseq_tendstoUniformlyOn_wot_of_bounded`. -/
theorem exists_wot_subseq_witnessUpperShiftSeq :
    (∀ c : ℂ, witnessUpperShiftSeq 0 (EuclideanSpace.single 1 (1 : ℂ)) ≠
      c • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) ∧
    (∀ n, DifferentiableOn ℂ (witnessUpperShiftSeq n)
      (ball (0 : EuclideanSpace ℂ (Fin 2)) 1)) ∧
    (∀ n, ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) 1, ‖witnessUpperShiftSeq n z‖ ≤ 2) ∧
    ∃ (φ : ℕ → ℕ) (f : EuclideanSpace ℂ (Fin 2) →
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      StrictMono φ ∧
      DifferentiableOn ℂ f (ball (0 : EuclideanSpace ℂ (Fin 2)) 1) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) 1, ‖f z‖ ≤ 2) ∧
      ∀ (K : Set (EuclideanSpace ℂ (Fin 2))),
        IsCompact K → K ⊆ ball (0 : EuclideanSpace ℂ (Fin 2)) 1 →
        ∀ h k : EuclideanSpace ℂ (Fin 2),
          TendstoUniformlyOn (fun n z ↦ ⟪k, witnessUpperShiftSeq (φ n) z h⟫_ℂ)
            (fun z ↦ ⟪k, f z h⟫_ℂ) atTop K := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hnonscalar : ∀ c : ℂ, witnessUpperShiftSeq 0 e₁ ≠
      c • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := fun c hc ↦ by
    have h0 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      (T e₀).ofLp 0) hc
    have h1 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      (T e₁).ofLp 0) hc
    have hc0 : c = 0 := by
      simpa [witnessUpperShiftSeq_apply, e₀, e₁, InnerProductSpace.rankOne_apply,
        EuclideanSpace.inner_single_right] using h0.symm
    subst hc0; simp [witnessUpperShiftSeq_apply, e₁, InnerProductSpace.rankOne_apply] at h1
  have hbdd : ∀ n, ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) 1,
      ‖witnessUpperShiftSeq n z‖ ≤ 2 := fun n z hz ↦ by
    have hz_norm : ‖z‖ < 1 := by simpa using hz
    have hz0 : ‖z.ofLp 0‖ ≤ 1 := (PiLp.norm_apply_le z 0).trans hz_norm.le
    have hz1 : ‖z.ofLp 1‖ ≤ 1 := (PiLp.norm_apply_le z 1).trans hz_norm.le
    have hn_inv : ‖((n + 1 : ℂ))⁻¹‖ ≤ 1 := by
      rw [norm_inv]; refine inv_le_one_of_one_le₀ ?_
      rw [← Nat.cast_add_one, Complex.norm_natCast]; exact_mod_cast Nat.succ_pos n
    have hrank_norm : ‖InnerProductSpace.rankOne ℂ e₀ e₁‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [InnerProductSpace.rankOne_apply, norm_smul, he₀_norm, mul_one, one_mul]
      exact (norm_inner_le_norm _ _).trans (by rw [he₁_norm, one_mul])
    calc ‖witnessUpperShiftSeq n z‖
        ≤ ‖z.ofLp 0‖ * ‖ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))‖ +
            (‖((n + 1 : ℂ))⁻¹‖ * ‖z.ofLp 1‖) * ‖InnerProductSpace.rankOne ℂ e₀ e₁‖ := by
          simpa only [witnessUpperShiftSeq_def, norm_smul, norm_mul, e₀, e₁] using norm_add_le
            (z.ofLp 0 • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)))
            ((((n + 1 : ℂ))⁻¹ * z.ofLp 1) • InnerProductSpace.rankOne ℂ e₀ e₁)
      _ ≤ 1 * 1 + (1 * 1) * 1 := by gcongr; exact ContinuousLinearMap.norm_id_le
      _ = 2 := by norm_num
  have hholo : ∀ n, DifferentiableOn ℂ (witnessUpperShiftSeq n)
      (ball (0 : EuclideanSpace ℂ (Fin 2)) 1) := fun n ↦ by
    refine differentiableOn_of_locallyBounded_inner isOpen_ball
      (fun z hz ↦ ⟨ball 0 1, isOpen_ball.mem_nhds hz, 2, fun w hw ↦ hbdd n w hw⟩) fun h k ↦ ?_
    have h0 : Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin 2) ↦ z.ofLp 0) :=
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).differentiable
    have h1 : Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin 2) ↦ z.ofLp 1) :=
      (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).differentiable
    have h_eq : (fun z : EuclideanSpace ℂ (Fin 2) ↦ ⟪k, witnessUpperShiftSeq n z h⟫_ℂ) =
        fun z ↦ z.ofLp 0 * ⟪k, h⟫_ℂ +
          ((n + 1 : ℂ)⁻¹ * z.ofLp 1) * ⟪k, InnerProductSpace.rankOne ℂ e₀ e₁ h⟫_ℂ := by
      funext z; simp [witnessUpperShiftSeq_apply, inner_add_right, inner_smul_right, e₀, e₁]
    rw [h_eq]; exact ((h0.mul_const _).add ((h1.const_mul _).mul_const _)).differentiableOn
  exact ⟨hnonscalar, hholo, hbdd,
    exists_subseq_tendstoUniformlyOn_wot_of_bounded isOpen_ball hholo hbdd⟩

/-- **Sharpness of WOT-holomorphy in `differentiableOn_of_locallyBounded_inner_complex`.**
On any nontrivial complex Hilbert space `H`, `z ↦ conj z • id` is norm-continuous and bounded by
`1` on `ball (0 : ℂ) 1`, yet fails to be complex differentiable on `ball (0 : ℂ) 1`. -/
theorem not_differentiableOn_conj_smul_id
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H] :
    (∀ z ∈ ball (0 : ℂ) 1, ‖(conj z) • ContinuousLinearMap.id ℂ H‖ ≤ 1) ∧
    ContinuousOn (fun z : ℂ ↦ (conj z) • ContinuousLinearMap.id ℂ H) (ball (0 : ℂ) 1) ∧
    ¬ DifferentiableOn ℂ (fun z : ℂ ↦ (conj z) • ContinuousLinearMap.id ℂ H) (ball (0 : ℂ) 1) := by
  refine ⟨fun z hz ↦ ?_, (continuous_star.smul continuous_const).continuousOn, fun hdiff ↦ ?_⟩
  · rw [norm_smul, RCLike.norm_conj]
    calc ‖z‖ * ‖ContinuousLinearMap.id ℂ H‖
        ≤ 1 * 1 := mul_le_mul (mem_ball_zero_iff.mp hz).le ContinuousLinearMap.norm_id_le
            (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  · obtain ⟨h, hh⟩ := exists_ne (0 : H)
    have hh_sq : (‖h‖ : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hh))
    have hdiff0 : DifferentiableAt ℂ (fun z : ℂ ↦ ⟪h, ((conj z) • ContinuousLinearMap.id ℂ H) h⟫_ℂ)
        0 := ((innerApplyCLM h h).differentiable.comp_differentiableOn hdiff).differentiableAt
          (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hconj_diff : DifferentiableAt ℂ (fun z : ℂ ↦ conj z) 0 := by
      have hmul : DifferentiableAt ℂ (fun z : ℂ ↦ conj z * (‖h‖ : ℂ) ^ 2) 0 :=
        hdiff0.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
          simp [inner_smul_right, inner_self_eq_norm_sq_to_K])
      exact (hmul.div_const ((‖h‖ : ℂ) ^ 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ (mul_div_cancel_right₀ _ hh_sq).symm)
    have hEq : (fderiv ℂ (fun z : ℂ ↦ conj z) 0).restrictScalars ℝ =
        Complex.conjCLE.toContinuousLinearMap :=
      (hconj_diff.hasFDerivAt.restrictScalars ℝ).unique Complex.conjCLE.hasFDerivAt
    have h1 : fderiv ℂ (fun z : ℂ ↦ conj z) 0 1 = 1 := by simpa using DFunLike.congr_fun hEq 1
    have hI : fderiv ℂ (fun z : ℂ ↦ conj z) 0 I = -I := by simpa using DFunLike.congr_fun hEq I
    have hI' : fderiv ℂ (fun z : ℂ ↦ conj z) 0 I = I := by
      calc fderiv ℂ (fun z : ℂ ↦ conj z) 0 I
          = fderiv ℂ (fun z : ℂ ↦ conj z) 0 (I • (1 : ℂ)) := by rw [smul_eq_mul, mul_one]
        _ = I • fderiv ℂ (fun z : ℂ ↦ conj z) 0 1 := map_smul _ I 1
        _ = I := by rw [h1, smul_eq_mul, mul_one]
    have hIm := congrArg Complex.im (hI'.symm.trans hI)
    norm_num at hIm

private noncomputable def lpCoordBasis (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.single 2 n (1 : ℂ)

private lemma norm_lpCoordBasis (n : ℕ) : ‖lpCoordBasis n‖ = 1 := by
  simp [lpCoordBasis]

private noncomputable def lpCoordProj (n : ℕ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  InnerProductSpace.rankOne ℂ (lpCoordBasis n) (lpCoordBasis n)

private lemma norm_lpCoordProj_le (n : ℕ) : ‖lpCoordProj n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [lpCoordProj, InnerProductSpace.rankOne_apply, norm_smul, norm_lpCoordBasis n, mul_one,
    one_mul]
  exact (norm_inner_le_norm _ _).trans (by rw [norm_lpCoordBasis n, one_mul])

private lemma norm_lpCoordProj_sub_ge_one {m n : ℕ} (hmn : m ≠ n) :
    1 ≤ ‖lpCoordProj m - lpCoordProj n‖ := by
  have hPm : lpCoordProj m (lpCoordBasis m) = lpCoordBasis m := by
    rw [lpCoordProj, InnerProductSpace.rankOne_apply,
      inner_self_eq_one_of_norm_eq_one (norm_lpCoordBasis m), one_smul]
  have hPn : lpCoordProj n (lpCoordBasis m) = 0 := by
    rw [lpCoordProj, InnerProductSpace.rankOne_apply]
    have hinner : ⟪lpCoordBasis n, lpCoordBasis m⟫_ℂ = 0 := by
      rw [lpCoordBasis, lpCoordBasis, lp.inner_single_left, lp.single_apply,
        Pi.single_eq_of_ne hmn.symm, inner_zero_right]
    rw [hinner, zero_smul]
  calc (1 : ℝ) = ‖lpCoordBasis m‖ := (norm_lpCoordBasis m).symm
    _ = ‖(lpCoordProj m - lpCoordProj n) (lpCoordBasis m)‖ := by rw [sub_apply, hPm, hPn, sub_zero]
    _ ≤ ‖lpCoordProj m - lpCoordProj n‖ * ‖lpCoordBasis m‖ :=
        (lpCoordProj m - lpCoordProj n).le_opNorm _
    _ = ‖lpCoordProj m - lpCoordProj n‖ := by rw [norm_lpCoordBasis m, mul_one]

/-- **Sharpness of domain openness `IsOpen U` on `lp (fun _ : ℕ ↦ ℂ) 2`.**
On the non-open compact subset `S = insert 0 (range fun n : ℕ ↦ ((n + 1 : ℂ))⁻¹)` of `ℂ`, there
exists an operator map `f : ℂ → (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)` globally
bounded by `1` such that `z ↦ ⟪k, f z h⟫_ℂ` is `ℂ`-differentiable on `S` for all `h, k`, yet `f`
is not `ℂ`-differentiable on `S` in operator norm. -/
theorem not_differentiableOn_nonOpen_lp_seq :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let S : Set ℂ := insert 0 (range fun n : ℕ ↦ ((n + 1 : ℂ))⁻¹)
    ∃ f : ℂ → H →L[ℂ] H,
      (∀ w : ℂ, ‖f w‖ ≤ 1) ∧
      (∀ h k : H, DifferentiableOn ℂ (fun z ↦ ⟪k, f z h⟫_ℂ) S) ∧
      ¬ DifferentiableOn ℂ f S := by
  classical
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  let S : Set ℂ := insert 0 (range fun n : ℕ ↦ ((n + 1 : ℂ))⁻¹)
  let zseq : ℕ → ℂ := fun n ↦ ((n + 1 : ℂ))⁻¹
  have hzseq_ne : ∀ n, zseq n ≠ 0 := fun n ↦ inv_ne_zero (Nat.cast_add_one_ne_zero n)
  have hzseq_norm : ∀ n, ‖zseq n‖ = ((n + 1 : ℝ))⁻¹ := fun n ↦ by
    dsimp only [zseq]; rw [norm_inv, ← Nat.cast_add_one, Complex.norm_natCast]; simp
  have hzseq_inj : Function.Injective zseq := fun m n hmn ↦ by
    have h1 : ((m + 1 : ℕ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by simpa using inv_injective hmn
    exact Nat.add_right_cancel (Nat.cast_injective h1)
  let f : ℂ → H →L[ℂ] H := fun z ↦
    if hz : ∃ n : ℕ, z = zseq n then z • lpCoordProj (Classical.choose hz) else 0
  have hf_zero : f 0 = 0 := by simp [f]
  have hf_zseq : ∀ n, f (zseq n) = zseq n • lpCoordProj n := fun n ↦ by
    have hex : ∃ m : ℕ, zseq n = zseq m := ⟨n, rfl⟩
    simp [f, hex, hzseq_inj (Classical.choose_spec hex).symm]
  refine ⟨f, fun w ↦ ?_, fun h k z hz ↦ ?_, fun hdiff ↦ ?_⟩
  · by_cases hw : ∃ n : ℕ, w = zseq n
    · obtain ⟨n, rfl⟩ := hw
      rw [hf_zseq n, norm_smul, hzseq_norm n]
      calc ((n + 1 : ℝ))⁻¹ * ‖lpCoordProj n‖
          ≤ 1 * 1 := mul_le_mul (inv_le_one_of_one_le₀ (by linarith)) (norm_lpCoordProj_le n)
              (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    · simp [f, hw]
  · rcases hz with rfl | ⟨n, rfl⟩
    · have hd0 : HasDerivWithinAt (fun z ↦ ⟪k, f z h⟫_ℂ) 0 S 0 := by
        rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        have hsq_zero : ∀ x : H, Tendsto (fun m : ℕ ↦ ‖x m‖ ^ 2) atTop (𝓝 0) := fun x ↦
          (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x).summable.tendsto_atTop_zero.congr
            fun _ ↦ by norm_num
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (hsq_zero h) ε hε)
        obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (hsq_zero k) ε hε)
        let N := max N₁ N₂
        refine ⟨((N + 1 : ℝ))⁻¹, by positivity, fun w hw hw_dist ↦ ?_⟩
        rcases hw.1 with rfl | ⟨m, rfl⟩
        · exact False.elim (hw.2 rfl)
        · have hm_lt : ((m + 1 : ℝ))⁻¹ < ((N + 1 : ℝ))⁻¹ := by
            change dist (zseq m) 0 < ((N + 1 : ℝ))⁻¹ at hw_dist
            rwa [dist_zero_right, hzseq_norm m] at hw_dist
          have hNm : N ≤ m := by
            have h1 := (inv_lt_inv₀ (by positivity) (by positivity)).mp hm_lt
            exact (by exact_mod_cast (by linarith : (N : ℝ) < (m : ℝ)) : N < m).le
          have h_hm : ‖h m‖ ^ 2 < ε := by
            simpa [Real.dist_eq, abs_of_nonneg (sq_nonneg ‖h m‖)] using
              hN₁ m ((le_max_left _ _).trans hNm)
          have h_km : ‖k m‖ ^ 2 < ε := by
            simpa [Real.dist_eq, abs_of_nonneg (sq_nonneg ‖k m‖)] using
              hN₂ m ((le_max_right _ _).trans hNm)
          have hslope_eq : slope (fun u ↦ ⟪k, f u h⟫_ℂ) 0 (zseq m) = h m * conj (k m) := by
            rw [slope_def_field, hf_zero, zero_apply, inner_zero_right, sub_zero, sub_zero,
              hf_zseq m, smul_apply, inner_smul_right, mul_div_cancel_left₀ _ (hzseq_ne m),
              lpCoordProj, InnerProductSpace.rankOne_apply, inner_smul_right, lpCoordBasis,
              lp.inner_single_left, lp.inner_single_right]
            simp [mul_comm]
          rw [dist_zero_right, hslope_eq, norm_mul, RCLike.norm_conj]
          nlinarith [sq_nonneg (‖h m‖ - ‖k m‖)]
      exact hd0.differentiableWithinAt
    · have hdn : HasDerivWithinAt (fun z ↦ ⟪k, f z h⟫_ℂ) 0 S (zseq n) := by
        rw [hasDerivWithinAt_iff_tendsto_slope]
        have hbot : 𝓝[S \ {zseq n}] (zseq n) = ⊥ := by
          rw [← empty_mem_iff_bot, mem_nhdsWithin_iff_exists_mem_nhds_inter]
          refine ⟨{0}ᶜ ∩ (Inv.inv ⁻¹' ball (n + 1 : ℂ) 1), Filter.inter_mem
            (isOpen_compl_singleton.mem_nhds (hzseq_ne n)) ?_, ?_⟩
          · have hball : ball (n + 1 : ℂ) 1 ∈ 𝓝 (zseq n)⁻¹ := by
              simpa [zseq] using ball_mem_nhds (n + 1 : ℂ) zero_lt_one
            exact (continuousAt_inv₀ (hzseq_ne n)).preimage_mem_nhds hball
          · rintro w ⟨⟨hw0, hw_inv⟩, hwS, hw_ne⟩
            rcases hwS with rfl | ⟨m, rfl⟩
            · exact hw0 rfl
            · have hdist : |(m : ℝ) - (n : ℝ)| < 1 := by
                have hc : ‖((m : ℂ) - (n : ℂ))‖ < 1 := by
                  simpa [zseq, mem_ball, dist_eq_norm, add_sub_add_right_eq_sub] using hw_inv
                rwa [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
                  Complex.norm_real, Real.norm_eq_abs] at hc
              rw [abs_lt] at hdist
              have hm_le : m < n + 1 := by exact_mod_cast (by linarith : (m : ℝ) < (n : ℝ) + 1)
              have hn_le : n < m + 1 := by exact_mod_cast (by linarith : (n : ℝ) < (m : ℝ) + 1)
              exact hw_ne (congrArg zseq (by omega))
        rw [hbot]; exact tendsto_bot
      exact hdn.differentiableWithinAt
  · have hD1 : HasDerivWithinAt f (derivWithin f S 0) S 0 :=
      (hdiff 0 (mem_insert 0 _)).hasDerivWithinAt
    have hzseq_nhds : Tendsto zseq atTop (𝓝[S \ {0}] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦
        ⟨mem_insert_of_mem _ ⟨n, rfl⟩, hzseq_ne n⟩⟩
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      rw [sub_zero, hzseq_norm n]; exact le_rfl
    have hlimP : Tendsto lpCoordProj atTop (𝓝 (derivWithin f S 0)) :=
      ((hasDerivWithinAt_iff_tendsto_slope.mp hD1).comp hzseq_nhds).congr fun n ↦ by
        rw [Function.comp_apply, slope_def_module, hf_zero, sub_zero, sub_zero, hf_zseq n,
          inv_smul_smul₀ (hzseq_ne n)]
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlimP.cauchySeq 1 zero_lt_one
    have hlt1 : ‖lpCoordProj (N + 1) - lpCoordProj N‖ < 1 := by
      simpa [dist_eq_norm] using hN (N + 1) (Nat.le_succ N) N le_rfl
    linarith [norm_lpCoordProj_sub_ge_one (Nat.succ_ne_self N)]

/-- **Sharpness of the uniform bound `B` in `exists_subseq_tendstoUniformlyOn_wot_of_bounded`.**
On any nontrivial complex Hilbert space `H`, the sequence of entire constant operator maps
`F n z = (n : ℂ) • id` on `ball (0 : ℂ) 1` admits no WOT-convergent subsequence at `0`. -/
theorem not_exists_wot_subseq_nat_smul_id
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] :
    let F : ℕ → ℂ → H →L[ℂ] H := fun n _ ↦ (n : ℂ) • ContinuousLinearMap.id ℂ H
    (∀ n, DifferentiableOn ℂ (F n) (ball (0 : ℂ) 1)) ∧
    ¬ ∃ (φ : ℕ → ℕ) (T : H →L[ℂ] H),
        StrictMono φ ∧
        Tendsto (fun n ↦ ContinuousLinearMapWOT.ofCLM (F (φ n) 0)) atTop
          (𝓝 (ContinuousLinearMapWOT.ofCLM T)) := by
  refine ⟨fun _ ↦ differentiableOn_const _, fun ⟨φ, T, hφ, hwot⟩ ↦ ?_⟩
  obtain ⟨h, hh⟩ := exists_ne (0 : H)
  have hinner := (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp hwot h h).norm
  have hnorm_eq : (fun n ↦ ‖⟪h, (ContinuousLinearMapWOT.ofCLM
        (((φ n : ℂ) • ContinuousLinearMap.id ℂ H))) h⟫_ℂ‖) = fun n ↦ (φ n : ℝ) * ‖h‖ ^ 2 := by
    funext n; change ‖⟪h, ((φ n : ℂ) • ContinuousLinearMap.id ℂ H) h⟫_ℂ‖ = (φ n : ℝ) * ‖h‖ ^ 2
    rw [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
      inner_self_eq_norm_sq_to_K, norm_mul, Complex.norm_natCast]
    norm_cast; rw [abs_of_nonneg (sq_nonneg ‖h‖)]
  rw [hnorm_eq] at hinner
  exact not_tendsto_nhds_of_tendsto_atTop
    ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_mul_const
      (sq_pos_of_pos (norm_pos_iff.mpr hh))) _ hinner

/-- **Failure of operator-norm Montel compactness on `lp (fun _ : ℕ ↦ ℂ) 2`.**
The sequence of constant rank-one coordinate projections on `lp (fun _ : ℕ ↦ ℂ) 2` is holomorphic
and uniformly bounded by `1` on `ball (0 : ℂ) 1`, hence admits a WOT-Montel subsequence by
`exists_subseq_tendsto_wot_of_bounded`, yet admits no operator-norm convergent subsequence at
`0`. -/
theorem not_exists_norm_subseq_coordProj_lp :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let e : ℕ → H := fun n ↦ lp.single 2 n (1 : ℂ)
    let F : ℕ → ℂ → H →L[ℂ] H := fun n _ ↦ InnerProductSpace.rankOne ℂ (e n) (e n)
    (∀ n, DifferentiableOn ℂ (F n) (ball (0 : ℂ) 1)) ∧
    (∀ n, ∀ z ∈ ball (0 : ℂ) 1, ‖F n z‖ ≤ 1) ∧
    (∃ (φ : ℕ → ℕ) (f : ℂ → H →L[ℂ] H),
      StrictMono φ ∧ DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ ContinuousLinearMapWOT.ofCLM (F (φ n) z)) atTop
        (𝓝 (ContinuousLinearMapWOT.ofCLM (f z)))) ∧
    ¬ ∃ (φ : ℕ → ℕ) (T : H →L[ℂ] H), StrictMono φ ∧ Tendsto (fun n ↦ F (φ n) 0) atTop (𝓝 T) := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  let F : ℕ → ℂ → H →L[ℂ] H := fun n _ ↦ lpCoordProj n
  have : SeparableSpace H := lp.separableSpace ENNReal.ofNat_ne_top
  have hholo : ∀ n, DifferentiableOn ℂ (F n) (ball (0 : ℂ) 1) := fun _ ↦ differentiableOn_const _
  have hbdd : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ‖F n z‖ ≤ 1 := fun n _ _ ↦ norm_lpCoordProj_le n
  refine ⟨hholo, hbdd, exists_subseq_tendsto_wot_of_bounded isOpen_ball hholo hbdd,
    fun ⟨φ, T, hφ, hlim⟩ ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq 1 zero_lt_one
  have hlt1 : ‖lpCoordProj (φ (N + 1)) - lpCoordProj (φ N)‖ < 1 := by
    simpa [F, lpCoordProj, lpCoordBasis, dist_eq_norm] using hN (N + 1) (Nat.le_succ N) N le_rfl
  linarith [norm_lpCoordProj_sub_ge_one (hφ.injective.ne (Nat.succ_ne_self N))]

end Witnesses

end OperatorDilation
