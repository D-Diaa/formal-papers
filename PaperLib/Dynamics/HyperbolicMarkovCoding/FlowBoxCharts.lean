module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.FlowLocalCharts

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Chart-Level Hyperbolic Splitting and Local Flow-Box Coordinates

Building on `Dynamics.FlowAtlas` and `Dynamics.banachInv` from `FlowLocalCharts`, this module
constructs:

1. **Chart-level splitting projections**: `chartX`, `chartProjS`, `chartProjU`, `chartTimeForm`,
   and `chartProjH`, with uniform operator-norm bounds and uniform continuity on `Λ ∩ midSet a`.
2. **Local flow boxes (`Dynamics.flowBox`, `Dynamics.flowBoxChart`, `Dynamics.flowBoxInv`)**:
   exact flow-straightening `flowBox (w + t • chartX) = φ t (flowBox w)`, uniform `C¹` closeness
   of `flowBoxChart` to `id_E`, transverse disks `Dynamics.transDisk`, uniform local flow
   injectivity, and uniform `C¹` derivative approximation of chart-level flow transitions.
-/

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

/-! ### 4. Chart-Level Splitting Maps and Uniform Continuity -/

section ChartSplitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}

/-- Chart-level generating vector field `chartX 𝒜 X a x = d(e_a)_x (X x) ∈ E`. -/
@[expose] public noncomputable def chartX (𝒜 : FlowAtlas gRiem Λ)
    (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (a : Fin 𝒜.L) (x : M) : E :=
  dChart 𝒜 a x (X x)

omit [FiniteDimensional ℝ E] in
@[simp] public lemma chartX_eq (𝒜 : FlowAtlas gRiem Λ)
    (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (a : Fin 𝒜.L) (x : M) :
    chartX 𝒜 X a x = dChart 𝒜 a x (X x) := rfl

/-- Chart-level stable projection `E →L[ℝ] E` at `x ∈ Λ` (zero outside `Λ`). -/
public noncomputable def chartProjS
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (a : Fin 𝒜.L) (x : M) : E →L[ℝ] E :=
  @dite _ (x ∈ Λ) (Classical.propDecidable _)
    (fun hx ↦ LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ dChart 𝒜 a x (splitProjS Es Eu X x (dChartSymm 𝒜 a x w))
        map_add' := fun w₁ w₂ ↦ by rw [map_add, h.splitProjS_add hx, map_add]
        map_smul' := fun c w ↦ by rw [map_smul, h.splitProjS_smul hx, map_smul]; rfl })
    (fun _ ↦ 0)

/-- Chart-level unstable projection `E →L[ℝ] E` at `x ∈ Λ` (zero outside `Λ`). -/
public noncomputable def chartProjU
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (a : Fin 𝒜.L) (x : M) : E →L[ℝ] E :=
  @dite _ (x ∈ Λ) (Classical.propDecidable _)
    (fun hx ↦ LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ dChart 𝒜 a x (splitProjU Es Eu X x (dChartSymm 𝒜 a x w))
        map_add' := fun w₁ w₂ ↦ by rw [map_add, h.splitProjU_add hx, map_add]
        map_smul' := fun c w ↦ by rw [map_smul, h.splitProjU_smul hx, map_smul]; rfl })
    (fun _ ↦ 0)

/-- Chart-level time form `E →L[ℝ] ℝ` at `x ∈ Λ` (zero outside `Λ`). -/
public noncomputable def chartTimeForm
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (a : Fin 𝒜.L) (x : M) : E →L[ℝ] ℝ :=
  @dite _ (x ∈ Λ) (Classical.propDecidable _)
    (fun hx ↦ LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ splitTimeForm Es Eu X x (dChartSymm 𝒜 a x w)
        map_add' := fun w₁ w₂ ↦ by rw [map_add, h.splitTimeForm_add hx]
        map_smul' := fun c w ↦ by rw [map_smul, h.splitTimeForm_smul hx]; rfl })
    (fun _ ↦ 0)

/-- Chart-level transverse projection `chartProjH = chartProjS + chartProjU`. -/
@[expose] public noncomputable def chartProjH
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (a : Fin 𝒜.L) (x : M) : E →L[ℝ] E :=
  chartProjS h 𝒜 a x + chartProjU h 𝒜 a x

public lemma chartProjS_apply
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (a : Fin 𝒜.L) {x : M} (hx : x ∈ Λ) (w : E) :
    chartProjS h 𝒜 a x w = dChart 𝒜 a x (splitProjS Es Eu X x (dChartSymm 𝒜 a x w)) := by
  simp only [chartProjS, hx, ↓reduceDIte, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]

public lemma chartProjU_apply
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (a : Fin 𝒜.L) {x : M} (hx : x ∈ Λ) (w : E) :
    chartProjU h 𝒜 a x w = dChart 𝒜 a x (splitProjU Es Eu X x (dChartSymm 𝒜 a x w)) := by
  simp only [chartProjU, hx, ↓reduceDIte, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]

public lemma chartTimeForm_apply
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (a : Fin 𝒜.L) {x : M} (hx : x ∈ Λ) (w : E) :
    chartTimeForm h 𝒜 a x w = splitTimeForm Es Eu X x (dChartSymm 𝒜 a x w) := by
  simp only [chartTimeForm, hx, ↓reduceDIte, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]

@[simp] public lemma chartProjH_apply
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (a : Fin 𝒜.L) (x : M) (w : E) :
    chartProjH h 𝒜 a x w = chartProjS h 𝒜 a x w + chartProjU h 𝒜 a x w := rfl

public lemma chartProjH_apply_eq
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (a : Fin 𝒜.L) {x : M} (hx : x ∈ Λ) (w : E) :
    chartProjH h 𝒜 a x w = dChart 𝒜 a x (splitProjH Es Eu X x (dChartSymm 𝒜 a x w)) := by
  rw [chartProjH_apply, chartProjS_apply h 𝒜 a hx, chartProjU_apply h 𝒜 a hx, ← map_add]
  rfl

public lemma chart_decomp
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {a : Fin 𝒜.L} {x : M} (hx : x ∈ Λ) (hxsrc : x ∈ (𝒜.chart a).source)
    (w : E) :
    chartProjH h 𝒜 a x w + chartTimeForm h 𝒜 a x w • chartX 𝒜 X a x = w := by
  rw [chartProjH_apply_eq h 𝒜 a hx, chartTimeForm_apply h 𝒜 a hx, chartX_eq, ← map_smul, ← map_add]
  change dChart 𝒜 a x (splitProjS Es Eu X x (dChartSymm 𝒜 a x w) +
    splitProjU Es Eu X x (dChartSymm 𝒜 a x w) +
    splitTimeForm Es Eu X x (dChartSymm 𝒜 a x w) • X x) = w
  rw [h.split_decomp hx, dChart_dChartSymm 𝒜 hxsrc]

public lemma chartProjS_chartX
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {a : Fin 𝒜.L} {x : M} (hx : x ∈ Λ) (hxsrc : x ∈ (𝒜.chart a).source) :
    chartProjS h 𝒜 a x (chartX 𝒜 X a x) = 0 := by
  rw [chartProjS_apply h 𝒜 a hx, chartX_eq, dChartSymm_dChart 𝒜 hxsrc]
  have ht := h.splitTriple_vectorField hx
  have h0 : splitProjS Es Eu X x (X x) = 0 := congrArg Prod.fst ht
  rw [h0, map_zero]

public lemma chartProjU_chartX
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {a : Fin 𝒜.L} {x : M} (hx : x ∈ Λ) (hxsrc : x ∈ (𝒜.chart a).source) :
    chartProjU h 𝒜 a x (chartX 𝒜 X a x) = 0 := by
  rw [chartProjU_apply h 𝒜 a hx, chartX_eq, dChartSymm_dChart 𝒜 hxsrc]
  have ht := h.splitTriple_vectorField hx
  have h0 : splitProjU Es Eu X x (X x) = 0 := congrArg (fun p ↦ p.2.1) ht
  rw [h0, map_zero]

public lemma chartProjH_chartX
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {a : Fin 𝒜.L} {x : M} (hx : x ∈ Λ) (hxsrc : x ∈ (𝒜.chart a).source) :
    chartProjH h 𝒜 a x (chartX 𝒜 X a x) = 0 := by
  rw [chartProjH_apply, chartProjS_chartX h 𝒜 hx hxsrc, chartProjU_chartX h 𝒜 hx hxsrc, add_zero]

public lemma chartTimeForm_chartX
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {a : Fin 𝒜.L} {x : M} (hx : x ∈ Λ) (hxsrc : x ∈ (𝒜.chart a).source) :
    chartTimeForm h 𝒜 a x (chartX 𝒜 X a x) = 1 := by
  rw [chartTimeForm_apply h 𝒜 a hx, chartX_eq, dChartSymm_dChart 𝒜 hxsrc]
  exact congrArg (fun p ↦ p.2.2) (h.splitTriple_vectorField hx)

public lemma chartTimeForm_chartProjH
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {a : Fin 𝒜.L} {x : M} (hx : x ∈ Λ) (hxsrc : x ∈ (𝒜.chart a).source)
    (w : E) :
    chartTimeForm h 𝒜 a x (chartProjH h 𝒜 a x w) = 0 := by
  rw [chartTimeForm_apply h 𝒜 a hx, chartProjH_apply_eq h 𝒜 a hx, dChartSymm_dChart 𝒜 hxsrc]
  exact h.splitTimeForm_of_mem_H hx (h.splitProjH_mem hx _)

public lemma chartProjH_of_timeForm_zero
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {a : Fin 𝒜.L} {x : M} (hx : x ∈ Λ) (hxsrc : x ∈ (𝒜.chart a).source)
    {w : E} (hw : chartTimeForm h 𝒜 a x w = 0) :
    chartProjH h 𝒜 a x w = w := by
  have hd := chart_decomp h 𝒜 hx hxsrc w
  rw [hw, zero_smul, add_zero] at hd
  exact hd

public lemma chartProjS_idem
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {a : Fin 𝒜.L} {x : M} (hx : x ∈ Λ) (hxsrc : x ∈ (𝒜.chart a).source)
    (w : E) :
    chartProjS h 𝒜 a x (chartProjS h 𝒜 a x w) = chartProjS h 𝒜 a x w := by
  rw [chartProjS_apply h 𝒜 a hx, chartProjS_apply h 𝒜 a hx, dChartSymm_dChart 𝒜 hxsrc,
    h.splitProjS_of_mem_Es hx (h.splitProjS_mem hx _)]

public lemma chartProjU_idem
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {a : Fin 𝒜.L} {x : M} (hx : x ∈ Λ) (hxsrc : x ∈ (𝒜.chart a).source)
    (w : E) :
    chartProjU h 𝒜 a x (chartProjU h 𝒜 a x w) = chartProjU h 𝒜 a x w := by
  rw [chartProjU_apply h 𝒜 a hx, chartProjU_apply h 𝒜 a hx, dChartSymm_dChart 𝒜 hxsrc,
    h.splitProjU_of_mem_Eu hx (h.splitProjU_mem hx _)]

public lemma chartProjS_chartProjU
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {a : Fin 𝒜.L} {x : M} (hx : x ∈ Λ) (hxsrc : x ∈ (𝒜.chart a).source)
    (w : E) :
    chartProjS h 𝒜 a x (chartProjU h 𝒜 a x w) = 0 := by
  rw [chartProjS_apply h 𝒜 a hx, chartProjU_apply h 𝒜 a hx, dChartSymm_dChart 𝒜 hxsrc,
    h.splitProjS_of_mem_Eu hx (h.splitProjU_mem hx _), map_zero]

public lemma chartProjU_chartProjS
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {a : Fin 𝒜.L} {x : M} (hx : x ∈ Λ) (hxsrc : x ∈ (𝒜.chart a).source)
    (w : E) :
    chartProjU h 𝒜 a x (chartProjS h 𝒜 a x w) = 0 := by
  rw [chartProjU_apply h 𝒜 a hx, chartProjS_apply h 𝒜 a hx, dChartSymm_dChart 𝒜 hxsrc,
    h.splitProjU_of_mem_Es hx (h.splitProjS_mem hx _), map_zero]

/-- Uniform operator-norm bounds for `chartProjS`, `chartProjU`, `chartProjH`, `chartTimeForm`,
and `chartX` across all charts `a` and points `x ∈ Λ ∩ 𝒜.outerSet a`. -/
public theorem exists_chartSplitting_bounds
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) :
    ∃ BCh : ℝ, 0 < BCh ∧
      ∀ (a : Fin 𝒜.L) (x : M), x ∈ Λ → x ∈ 𝒜.outerSet a →
        ‖chartProjS h 𝒜 a x‖ ≤ BCh ∧
        ‖chartProjU h 𝒜 a x‖ ≤ BCh ∧
        ‖chartProjH h 𝒜 a x‖ ≤ BCh ∧
        ‖chartTimeForm h 𝒜 a x‖ ≤ BCh ∧
        ‖chartX 𝒜 X a x‖ ≤ BCh := by
  obtain ⟨B, hBpos, hB⟩ := h.exists_splitting_bounds
  obtain ⟨mX, MX, hmXpos, hmXle, hMX⟩ := h.exists_vectorField_bounds
  let BCh : ℝ := max (2 * (B * 𝒜.CNorm / 𝒜.cNorm)) (max (B * 𝒜.CNorm) (MX / 𝒜.cNorm)) + 1
  have hBCh_pos : 0 < BCh := by
    have h1 : 0 ≤ 2 * (B * 𝒜.CNorm / 𝒜.cNorm) := by
      have := 𝒜.cNorm_pos; have := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm; positivity
    linarith [le_max_left (2 * (B * 𝒜.CNorm / 𝒜.cNorm)) (max (B * 𝒜.CNorm) (MX / 𝒜.cNorm))]
  refine ⟨BCh, hBCh_pos, fun a x hx hxo ↦ ?_⟩
  have hS : ‖chartProjS h 𝒜 a x‖ ≤ B * 𝒜.CNorm / 𝒜.cNorm := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by
      have := 𝒜.cNorm_pos; have := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm; positivity) fun w ↦ ?_
    rw [chartProjS_apply h 𝒜 a hx]
    have h1 := (𝒜.norm_bounds_pt hxo (splitProjS Es Eu X x (dChartSymm 𝒜 a x w))).1
    have h2 := (hB x hx (dChartSymm 𝒜 a x w)).1
    have h3 := (𝒜.norm_dChartSymm_bounds hxo w).2
    rw [div_mul_eq_mul_div, le_div_iff₀' 𝒜.cNorm_pos]
    calc 𝒜.cNorm * ‖dChart 𝒜 a x (splitProjS Es Eu X x (dChartSymm 𝒜 a x w))‖
        ≤ riemannianNorm gRiem x (splitProjS Es Eu X x (dChartSymm 𝒜 a x w)) := h1
      _ ≤ B * riemannianNorm gRiem x (dChartSymm 𝒜 a x w) := h2
      _ ≤ B * (𝒜.CNorm * ‖w‖) := mul_le_mul_of_nonneg_left h3 hBpos.le
      _ = B * 𝒜.CNorm * ‖w‖ := by ring
  have hU : ‖chartProjU h 𝒜 a x‖ ≤ B * 𝒜.CNorm / 𝒜.cNorm := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by
      have := 𝒜.cNorm_pos; have := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm; positivity) fun w ↦ ?_
    rw [chartProjU_apply h 𝒜 a hx]
    have h1 := (𝒜.norm_bounds_pt hxo (splitProjU Es Eu X x (dChartSymm 𝒜 a x w))).1
    have h2 := (hB x hx (dChartSymm 𝒜 a x w)).2.1
    have h3 := (𝒜.norm_dChartSymm_bounds hxo w).2
    rw [div_mul_eq_mul_div, le_div_iff₀' 𝒜.cNorm_pos]
    calc 𝒜.cNorm * ‖dChart 𝒜 a x (splitProjU Es Eu X x (dChartSymm 𝒜 a x w))‖
        ≤ riemannianNorm gRiem x (splitProjU Es Eu X x (dChartSymm 𝒜 a x w)) := h1
      _ ≤ B * riemannianNorm gRiem x (dChartSymm 𝒜 a x w) := h2
      _ ≤ B * (𝒜.CNorm * ‖w‖) := mul_le_mul_of_nonneg_left h3 hBpos.le
      _ = B * 𝒜.CNorm * ‖w‖ := by ring
  have hH : ‖chartProjH h 𝒜 a x‖ ≤ 2 * (B * 𝒜.CNorm / 𝒜.cNorm) := by
    calc ‖chartProjS h 𝒜 a x + chartProjU h 𝒜 a x‖
        ≤ ‖chartProjS h 𝒜 a x‖ + ‖chartProjU h 𝒜 a x‖ := norm_add_le _ _
      _ ≤ 2 * (B * 𝒜.CNorm / 𝒜.cNorm) := by linarith
  have hα : ‖chartTimeForm h 𝒜 a x‖ ≤ B * 𝒜.CNorm := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by
      have := 𝒜.cNorm_pos; have := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm; positivity) fun w ↦ ?_
    rw [chartTimeForm_apply h 𝒜 a hx, Real.norm_eq_abs]
    have h2 := (hB x hx (dChartSymm 𝒜 a x w)).2.2
    have h3 := (𝒜.norm_dChartSymm_bounds hxo w).2
    calc |splitTimeForm Es Eu X x (dChartSymm 𝒜 a x w)|
        ≤ B * riemannianNorm gRiem x (dChartSymm 𝒜 a x w) := h2
      _ ≤ B * (𝒜.CNorm * ‖w‖) := mul_le_mul_of_nonneg_left h3 hBpos.le
      _ = B * 𝒜.CNorm * ‖w‖ := by ring
  have hX : ‖chartX 𝒜 X a x‖ ≤ MX / 𝒜.cNorm := by
    have h1 := (𝒜.norm_bounds_pt hxo (X x)).1
    have h2 := (hMX x hx).2
    rw [le_div_iff₀' 𝒜.cNorm_pos]
    exact h1.trans h2
  have h1le : B * 𝒜.CNorm / 𝒜.cNorm ≤ BCh := by
    have hnn : 0 ≤ B * 𝒜.CNorm / 𝒜.cNorm := by
      have := 𝒜.cNorm_pos; have := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm; positivity
    have := le_max_left (2 * (B * 𝒜.CNorm / 𝒜.cNorm)) (max (B * 𝒜.CNorm) (MX / 𝒜.cNorm))
    linarith
  have h2le : 2 * (B * 𝒜.CNorm / 𝒜.cNorm) ≤ BCh := by
    linarith [le_max_left (2 * (B * 𝒜.CNorm / 𝒜.cNorm)) (max (B * 𝒜.CNorm) (MX / 𝒜.cNorm))]
  have h3le : B * 𝒜.CNorm ≤ BCh := by
    have := (le_max_left (B * 𝒜.CNorm) (MX / 𝒜.cNorm)).trans
      (le_max_right (2 * (B * 𝒜.CNorm / 𝒜.cNorm)) _)
    linarith
  have h4le : MX / 𝒜.cNorm ≤ BCh := by
    have := (le_max_right (B * 𝒜.CNorm) (MX / 𝒜.cNorm)).trans
      (le_max_right (2 * (B * 𝒜.CNorm / 𝒜.cNorm)) _)
    linarith
  exact ⟨hS.trans h1le, hU.trans h1le, hH.trans h2le, hα.trans h3le, hX.trans h4le⟩

omit [FiniteDimensional ℝ E] in
/-- Continuity of `dChart 𝒜 a` as a map from `{z : TM | z.proj ∈ (𝒜.chart a).source}` to `E`. -/
private lemma continuousOn_dChart_total (𝒜 : FlowAtlas gRiem Λ) (a : Fin 𝒜.L) :
    ContinuousOn (fun z : TangentBundle 𝓘(ℝ, E) M ↦ dChart 𝒜 a z.proj z.2)
      {z : TangentBundle 𝓘(ℝ, E) M | z.proj ∈ (𝒜.chart a).source} := by
  let tr := trivializationAt E (TangentSpace 𝓘(ℝ, E)) (𝒜.q a)
  have hcont : ContinuousOn (fun z : TangentBundle 𝓘(ℝ, E) M ↦ (tr z).2) tr.source :=
    continuous_snd.comp_continuousOn tr.continuousOn
  have hsrc : tr.source = {z : TangentBundle 𝓘(ℝ, E) M | z.proj ∈ (𝒜.chart a).source} := by
    ext z
    simp [tr, FlowAtlas.chart_eq]
  rw [hsrc] at hcont
  refine hcont.congr fun ⟨x, v⟩ hz ↦ ?_
  have hz' : x ∈ (chartAt E (𝒜.q a)).source := by
    simpa [FlowAtlas.chart_eq, extChartAt_source] using hz
  have htr := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓘(ℝ, E)) (𝕜 := ℝ) hz'
  have heval := DFunLike.congr_fun htr v
  rw [Trivialization.continuousLinearMapAt_apply,
    Trivialization.linearMapAt_def_of_mem _ (by simpa [tr] using hz')] at heval
  rw [dChart_apply, FlowAtlas.chart_eq]
  simp only [LinearEquiv.coe_coe, Trivialization.linearEquivAt_apply] at heval
  exact heval.symm

/-- Continuity of `chartProjS`, `chartProjU`, `chartProjH`, `chartTimeForm`, and `chartX` on
`Λ ∩ 𝒜.midSet a`. -/
public theorem continuousOn_chartSplitting
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (a : Fin 𝒜.L) :
    ContinuousOn (chartProjS h 𝒜 a) (Λ ∩ 𝒜.midSet a) ∧
    ContinuousOn (chartProjU h 𝒜 a) (Λ ∩ 𝒜.midSet a) ∧
    ContinuousOn (chartProjH h 𝒜 a) (Λ ∩ 𝒜.midSet a) ∧
    ContinuousOn (chartTimeForm h 𝒜 a) (Λ ∩ 𝒜.midSet a) ∧
    ContinuousOn (chartX 𝒜 X a) (Λ ∩ 𝒜.midSet a) := by
  let K : Set M := Λ ∩ 𝒜.midSet a
  have hKsrc : K ⊆ (𝒜.chart a).source := fun x hx ↦ 𝒜.midSet_sub_source a hx.2
  have hsymm_cont : ContinuousOn (fun p : M × E ↦
      TotalSpace.mk' E p.1 (dChartSymm 𝒜 a p.1 p.2)) (K ×ˢ Set.univ) := by
    have hmap : ContinuousOn (fun p : M × E ↦ (𝒜.chart a p.1, p.2)) (K ×ˢ Set.univ) :=
      (((continuousOn_extChartAt (𝒜.q a)).mono hKsrc).comp continuousOn_fst
        (fun (p : M × E) (hp : p ∈ K ×ˢ Set.univ) ↦ hp.1)).prodMk continuousOn_snd
    have hcomp := (continuousOn_tangentMap_extChartAt_symm (𝒜.q a)).comp hmap
      (fun p hp ↦ ⟨(𝒜.chart a).map_source (hKsrc hp.1), Set.mem_univ _⟩)
    refine hcomp.congr fun p hp ↦ ?_
    have hlinv : (extChartAt 𝓘(ℝ, E) (𝒜.q a)).symm (extChartAt 𝓘(ℝ, E) (𝒜.q a) p.1) = p.1 :=
      (𝒜.chart a).left_inv (hKsrc hp.1)
    refine TotalSpace.ext hlinv.symm ?_
    dsimp only [Function.comp_apply, dChartSymm_apply, FlowAtlas.chart_eq]
    revert hlinv
    generalize (extChartAt 𝓘(ℝ, E) (𝒜.q a)).symm (extChartAt 𝓘(ℝ, E) (𝒜.q a) p.1) = y
    rintro rfl
    exact HEq.rfl
  have hsp := h.continuousOn_splitting.comp hsymm_cont (fun _ hp ↦ hp.1.1)
  have hS_joint : ContinuousOn (fun p : M × E ↦ chartProjS h 𝒜 a p.1 p.2) (K ×ˢ Set.univ) := by
    have h1 := (continuousOn_dChart_total 𝒜 a).comp (continuous_fst.comp_continuousOn hsp)
      (fun p hp ↦ hKsrc hp.1)
    exact h1.congr fun p hp ↦ chartProjS_apply h 𝒜 a hp.1.1 p.2
  have hU_joint : ContinuousOn (fun p : M × E ↦ chartProjU h 𝒜 a p.1 p.2) (K ×ˢ Set.univ) := by
    have h1 := (continuousOn_dChart_total 𝒜 a).comp
      ((continuous_fst.comp continuous_snd).comp_continuousOn hsp)
      (fun p hp ↦ hKsrc hp.1)
    exact h1.congr fun p hp ↦ chartProjU_apply h 𝒜 a hp.1.1 p.2
  have hα_joint : ContinuousOn (fun p : M × E ↦ chartTimeForm h 𝒜 a p.1 p.2) (K ×ˢ Set.univ) := by
    have h1 := (continuous_snd.comp continuous_snd).comp_continuousOn hsp
    exact h1.congr fun p hp ↦ chartTimeForm_apply h 𝒜 a hp.1.1 p.2
  have hS := continuousOn_clm_of_joint_continuousOn hS_joint
  have hU := continuousOn_clm_of_joint_continuousOn hU_joint
  have hα := continuousOn_clm_of_joint_continuousOn hα_joint
  have hX : ContinuousOn (chartX 𝒜 X a) K :=
    (continuousOn_dChart_total 𝒜 a).comp h.1.continuous_vectorField.continuousOn
      (fun _ hx ↦ hKsrc hx)
  exact ⟨hS, hU, hS.add hU, hα, hX⟩

/-- Uniform continuity of all chart-level splitting maps across all charts `a : Fin 𝒜.L` and
points `x, y ∈ Λ ∩ 𝒜.midSet a`. -/
public theorem exists_chartSplitting_uniformContinuous
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a : Fin 𝒜.L) (x y : M),
      x ∈ Λ ∩ 𝒜.midSet a → y ∈ Λ ∩ 𝒜.midSet a → dist x y < δ →
        ‖chartProjS h 𝒜 a x - chartProjS h 𝒜 a y‖ ≤ ε ∧
        ‖chartProjU h 𝒜 a x - chartProjU h 𝒜 a y‖ ≤ ε ∧
        ‖chartProjH h 𝒜 a x - chartProjH h 𝒜 a y‖ ≤ ε ∧
        ‖chartTimeForm h 𝒜 a x - chartTimeForm h 𝒜 a y‖ ≤ ε ∧
        ‖chartX 𝒜 X a x - chartX 𝒜 X a y‖ ≤ ε := by
  have hper : ∀ a : Fin 𝒜.L, ∃ δa : ℝ, 0 < δa ∧ ∀ x y : M,
      x ∈ Λ ∩ 𝒜.midSet a → y ∈ Λ ∩ 𝒜.midSet a → dist x y < δa →
        ‖chartProjS h 𝒜 a x - chartProjS h 𝒜 a y‖ ≤ ε ∧
        ‖chartProjU h 𝒜 a x - chartProjU h 𝒜 a y‖ ≤ ε ∧
        ‖chartProjH h 𝒜 a x - chartProjH h 𝒜 a y‖ ≤ ε ∧
        ‖chartTimeForm h 𝒜 a x - chartTimeForm h 𝒜 a y‖ ≤ ε ∧
        ‖chartX 𝒜 X a x - chartX 𝒜 X a y‖ ≤ ε := by
    intro a
    have hKc : IsCompact (Λ ∩ 𝒜.midSet a) :=
      h.2.1.inter_right (𝒜.isCompact_midSet a).isClosed
    have hcont := continuousOn_chartSplitting h 𝒜 a
    have huS := Metric.uniformContinuousOn_iff.mp
      (hKc.uniformContinuousOn_of_continuous hcont.1) ε hε
    have huU := Metric.uniformContinuousOn_iff.mp
      (hKc.uniformContinuousOn_of_continuous hcont.2.1) ε hε
    have huH := Metric.uniformContinuousOn_iff.mp
      (hKc.uniformContinuousOn_of_continuous hcont.2.2.1) ε hε
    have huα := Metric.uniformContinuousOn_iff.mp
      (hKc.uniformContinuousOn_of_continuous hcont.2.2.2.1) ε hε
    have huX := Metric.uniformContinuousOn_iff.mp
      (hKc.uniformContinuousOn_of_continuous hcont.2.2.2.2) ε hε
    obtain ⟨δ1, hδ1, h1⟩ := huS
    obtain ⟨δ2, hδ2, h2⟩ := huU
    obtain ⟨δ3, hδ3, h3⟩ := huH
    obtain ⟨δ4, hδ4, h4⟩ := huα
    obtain ⟨δ5, hδ5, h5⟩ := huX
    refine ⟨min δ1 (min δ2 (min δ3 (min δ4 δ5))), by positivity, fun x y hx hy hxy ↦ ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [dist_eq_norm] using (h1 x hx y hy (lt_of_lt_of_le hxy (min_le_left _ _))).le
    · simpa [dist_eq_norm] using (h2 x hx y hy
        (lt_of_lt_of_le hxy ((min_le_right _ _).trans (min_le_left _ _)))).le
    · simpa [dist_eq_norm] using (h3 x hx y hy
        (lt_of_lt_of_le hxy ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))).le
    · simpa [dist_eq_norm] using (h4 x hx y hy
        (lt_of_lt_of_le hxy ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))).le
    · rw [← dist_eq_norm]
      exact (h5 x hx y hy
        (lt_of_lt_of_le hxy ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))).le
  choose δa hδa_pos hδa using hper
  have hneL : (Finset.univ : Finset (Fin 𝒜.L)).Nonempty := ⟨⟨0, 𝒜.L_pos⟩, Finset.mem_univ _⟩
  let δ : ℝ := Finset.univ.inf' hneL δa
  have hδpos : 0 < δ := (Finset.lt_inf'_iff hneL).mpr fun a _ ↦ hδa_pos a
  exact ⟨δ, hδpos, fun a x y hx hy hxy ↦
    hδa a x y hx hy (lt_of_lt_of_le hxy (Finset.inf'_le δa (Finset.mem_univ a)))⟩

end ChartSplitting

/-! ### 5. Local Flow Boxes, Quantitative Inverse, and Local Flow Injectivity -/

section FlowBoxes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}

/-- Local flow-box map sending `w ∈ E` to `φ (α_x w) (e_a⁻¹ (e_a x + P_H^x w)) ∈ M`. -/
@[expose] public noncomputable def flowBox
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (a : Fin 𝒜.L) (x : M) (w : E) : M :=
  φ (chartTimeForm h 𝒜 a x w) ((𝒜.chart a).symm (𝒜.chart a x + chartProjH h 𝒜 a x w))

/-- Chart-level flow-box map `e_a ∘ flowBox h 𝒜 a x : E → E`. -/
@[expose] public noncomputable def flowBoxChart
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (a : Fin 𝒜.L) (x : M) (w : E) : E :=
  𝒜.chart a (flowBox h 𝒜 a x w)

/-- Proof-independent local inverse of `flowBoxChart h 𝒜 a x` on `closedBall 0 ρ`. -/
@[expose] public noncomputable def flowBoxInv
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (a : Fin 𝒜.L) (x : M) (ρ : ℝ) (y : E) : E :=
  banachInv (flowBoxChart h 𝒜 a x) ρ y

@[simp] public lemma flowBoxInv_eq
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (a : Fin 𝒜.L) (x : M) (ρ : ℝ) (y : E) :
    flowBoxInv h 𝒜 a x ρ y = banachInv (flowBoxChart h 𝒜 a x) ρ y := rfl

/-- Local transverse disk of Euclidean radius `ρ` at `x` in chart `a`. -/
@[expose] public noncomputable def transDisk
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (a : Fin 𝒜.L) (x : M) (ρ : ℝ) : Set M :=
  (fun v : E ↦ (𝒜.chart a).symm (𝒜.chart a x + v)) ''
    {v : E | chartTimeForm h 𝒜 a x v = 0 ∧ ‖v‖ ≤ ρ}

public lemma flowBox_zero
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {a : Fin 𝒜.L} {x : M} (hxsrc : x ∈ (𝒜.chart a).source) :
    flowBox h 𝒜 a x 0 = x := by
  simp only [flowBox, map_zero, add_zero, (𝒜.chart a).left_inv hxsrc, h.1.zero_apply]

public lemma flowBoxChart_zero
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {a : Fin 𝒜.L} {x : M} (hxsrc : x ∈ (𝒜.chart a).source) :
    flowBoxChart h 𝒜 a x 0 = 𝒜.chart a x := by
  simp only [flowBoxChart, flowBox_zero h 𝒜 hxsrc]

/-- Exact global flow-straightening identity: translating along `chartX 𝒜 X a x` equals
flowing by `φ t`. -/
public lemma flowBox_add_smul_chartX
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {a : Fin 𝒜.L} {x : M} (hx : x ∈ Λ) (hxsrc : x ∈ (𝒜.chart a).source)
    (w : E) (t : ℝ) :
    flowBox h 𝒜 a x (w + t • chartX 𝒜 X a x) = φ t (flowBox h 𝒜 a x w) := by
  simp only [flowBox, map_add, map_smul, chartTimeForm_chartX h 𝒜 hx hxsrc,
    chartProjH_chartX h 𝒜 hx hxsrc, smul_zero, add_zero, smul_eq_mul, mul_one]
  rw [add_comm _ t, h.1.add_apply]

/-- On transverse vectors (`chartTimeForm = 0`), `flowBox` reduces to the flat chart slice
`e_a⁻¹(e_a x + v)`. -/
public lemma flowBox_of_timeForm_zero
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {a : Fin 𝒜.L} {x : M} (hx : x ∈ Λ) (hxsrc : x ∈ (𝒜.chart a).source)
    {v : E} (hv : chartTimeForm h 𝒜 a x v = 0) :
    flowBox h 𝒜 a x v = (𝒜.chart a).symm (𝒜.chart a x + v) := by
  simp only [flowBox, hv, h.1.zero_apply, chartProjH_of_timeForm_zero h 𝒜 hx hxsrc hv]

omit [FiniteDimensional ℝ E] in
/-- Derivative of the chart-level flow map `Ψ (t, z) = e_b (φ t (e_a⁻¹ z))` with respect to
`z` at `(t, e_a x)` is `d(e_b)_{φ t x} ∘ d(φ t)_x ∘ d(e_a⁻¹)_{e_a x}`. -/
private lemma hasFDerivAt_chartFlow_space
    (hcr : IsCrFlow r φ X) (𝒜 : FlowAtlas gRiem Λ) (a b : Fin 𝒜.L)
    {t : ℝ} {x : M} (hxsrc : x ∈ (𝒜.chart a).source) (hφsrc : φ t x ∈ (𝒜.chart b).source) :
    HasFDerivAt (fun z : E ↦ 𝒜.chart b (φ t ((𝒜.chart a).symm z)))
      ((dChart 𝒜 b (φ t x)).comp
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x).comp (dChartSymm 𝒜 a x)))
      (𝒜.chart a x) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (𝒜.chart a).symm (𝒜.chart a x) (dChartSymm 𝒜 a x) := by
    have hmd := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, E))
      ((𝒜.chart a).map_source hxsrc)
    rw [modelWithCornersSelf_coe, range_id, mdifferentiableWithinAt_univ] at hmd
    exact hmd.hasMFDerivAt
  have hlinv : (𝒜.chart a).symm (𝒜.chart a x) = x := (𝒜.chart a).left_inv hxsrc
  have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) ((𝒜.chart a).symm (𝒜.chart a x))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x) := by
    rw [hlinv]; exact ((hcr.mdifferentiable_apply t) x).hasMFDerivAt
  have h3 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (𝒜.chart b) (φ t ((𝒜.chart a).symm (𝒜.chart a x)))
      (dChart 𝒜 b (φ t x)) := by
    rw [hlinv]
    exact (mdifferentiableAt_extChartAt
      (by simpa [FlowAtlas.chart_eq, extChartAt_source] using hφsrc)).hasMFDerivAt
  exact hasMFDerivAt_iff_hasFDerivAt.mp (h3.comp (𝒜.chart a x) (h2.comp (𝒜.chart a x) h1))

omit [FiniteDimensional ℝ E] in
/-- Derivative of `Ψ_a (t, z) = e_a (φ t (e_a⁻¹ z))` at `(0, e_a x)` applied to `(τ, u)` is
`τ • chartX 𝒜 X a x + u`. -/
private lemma fderiv_chartFlow_zero
    (hcr : IsCrFlow r φ X) (𝒜 : FlowAtlas gRiem Λ) (a : Fin 𝒜.L)
    {x : M} (hxsrc : x ∈ (𝒜.chart a).source)
    (hdiff : DifferentiableAt ℝ (fun p : ℝ × E ↦ 𝒜.chart a (φ p.1 ((𝒜.chart a).symm p.2)))
      (0, 𝒜.chart a x)) (τ : ℝ) (u : E) :
    fderiv ℝ (fun p : ℝ × E ↦ 𝒜.chart a (φ p.1 ((𝒜.chart a).symm p.2))) (0, 𝒜.chart a x) (τ, u) =
      τ • chartX 𝒜 X a x + u := by
  let Ψ : ℝ × E → E := fun p ↦ 𝒜.chart a (φ p.1 ((𝒜.chart a).symm p.2))
  have hdiffΨ : HasFDerivAt Ψ (fderiv ℝ Ψ (0, 𝒜.chart a x)) (0, 𝒜.chart a x) :=
    hdiff.hasFDerivAt
  have hsplit : (τ, u) = (τ, (0 : E)) + ((0 : ℝ), u) := by simp
  rw [show fderiv ℝ Ψ (0, 𝒜.chart a x) (τ, u) =
      fderiv ℝ Ψ (0, 𝒜.chart a x) (τ, 0) + fderiv ℝ Ψ (0, 𝒜.chart a x) (0, u) by
    rw [← map_add, ← hsplit]]
  -- Time slice derivative at 0:
  have ht_slice : HasFDerivAt (fun s : ℝ ↦ Ψ (s, 𝒜.chart a x))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (chartX 𝒜 X a x)) 0 := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ ↦ φ s x) 0
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (X x)) := hcr.hasMFDerivAt_zero x
    have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (𝒜.chart a) (φ 0 x) (dChart 𝒜 a x) := by
      rw [hcr.zero_apply x]
      exact (mdifferentiableAt_extChartAt
        (by simpa [FlowAtlas.chart_eq, extChartAt_source] using hxsrc)).hasMFDerivAt
    have h3 := (h2.comp 0 h1)
    have h4 : HasFDerivAt (fun s : ℝ ↦ 𝒜.chart a (φ s x))
        ((dChart 𝒜 a x).comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (X x))) 0 := by
      rw [hasMFDerivAt_iff_hasFDerivAt] at h3
      exact h3
    have hlinv : (𝒜.chart a).symm (𝒜.chart a x) = x := (𝒜.chart a).left_inv hxsrc
    have hfun : (fun s : ℝ ↦ Ψ (s, 𝒜.chart a x)) = (fun s : ℝ ↦ 𝒜.chart a (φ s x)) := by
      funext s; simp only [Ψ, hlinv]
    rw [hfun]
    convert h4 using 1
    ext
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul,
      ContinuousLinearMap.comp_apply, chartX_eq]
  have ht_line : HasFDerivAt (fun s : ℝ ↦ (s, 𝒜.chart a x))
      (ContinuousLinearMap.inl ℝ ℝ E) (0 : ℝ) :=
    (hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const (𝒜.chart a x) (0 : ℝ))
  have ht_chain : HasFDerivAt (fun s : ℝ ↦ Ψ (s, 𝒜.chart a x))
      ((fderiv ℝ Ψ (0, 𝒜.chart a x)).comp (ContinuousLinearMap.inl ℝ ℝ E)) 0 :=
    HasFDerivAt.comp (g := Ψ) (0 : ℝ) hdiffΨ ht_line
  have ht_eq : fderiv ℝ Ψ (0, 𝒜.chart a x) (τ, 0) = τ • chartX 𝒜 X a x := by
    have heq := ht_chain.unique ht_slice
    have := DFunLike.congr_fun heq τ
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self] using this
  -- Space slice derivative at `e_a x`:
  have hs_slice : HasFDerivAt (fun z : E ↦ Ψ (0, z))
      (ContinuousLinearMap.id ℝ E) (𝒜.chart a x) := by
    have hev : (fun z : E ↦ Ψ (0, z)) =ᶠ[𝓝 (𝒜.chart a x)] id := by
      refine Filter.eventuallyEq_of_mem
        ((isOpen_extChartAt_target (𝒜.q a)).mem_nhds ((𝒜.chart a).map_source hxsrc))
        fun z hz ↦ ?_
      simp only [Ψ, hcr.zero_apply, id, (𝒜.chart a).right_inv hz]
    exact (hasFDerivAt_id (𝒜.chart a x)).congr_of_eventuallyEq hev
  have hs_chain : HasFDerivAt (fun z : E ↦ Ψ (0, z))
      ((fderiv ℝ Ψ (0, 𝒜.chart a x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) (𝒜.chart a x) :=
    HasFDerivAt.comp (g := Ψ) (𝒜.chart a x) hdiffΨ
      ((hasFDerivAt_const (0 : ℝ) (𝒜.chart a x)).prodMk (hasFDerivAt_id (𝒜.chart a x)))
  have hs_eq : fderiv ℝ Ψ (0, 𝒜.chart a x) (0, u) = u := by
    have heq := hs_chain.unique hs_slice
    have := DFunLike.congr_fun heq u
    simpa using this
  rw [ht_eq, hs_eq]

omit [FiniteDimensional ℝ E] in
/-- Chart-level flow map `Ψ_{a,b}(t, z) = e_b (φ t (e_a⁻¹ z))` is `C¹` on its open domain. -/
private lemma contDiffOn_chartFlow (hcr : IsCrFlow r φ X) (𝒜 : FlowAtlas gRiem Λ)
    (a b : Fin 𝒜.L) :
    IsOpen {p : ℝ × E | p.2 ∈ (𝒜.chart a).target ∧
        φ p.1 ((𝒜.chart a).symm p.2) ∈ (𝒜.chart b).source} ∧
    ContDiffOn ℝ 1 (fun p : ℝ × E ↦ 𝒜.chart b (φ p.1 ((𝒜.chart a).symm p.2)))
      {p : ℝ × E | p.2 ∈ (𝒜.chart a).target ∧
        φ p.1 ((𝒜.chart a).symm p.2) ∈ (𝒜.chart b).source} := by
  let Ω : Set (ℝ × E) :=
    {p : ℝ × E | p.2 ∈ (𝒜.chart a).target ∧ φ p.1 ((𝒜.chart a).symm p.2) ∈ (𝒜.chart b).source}
  have hΩ_open : IsOpen Ω := by
    have h1 : IsOpen {p : ℝ × E | p.2 ∈ (𝒜.chart a).target} :=
      (isOpen_extChartAt_target (𝒜.q a)).preimage continuous_snd
    have hcont : ContinuousOn (fun p : ℝ × E ↦ φ p.1 ((𝒜.chart a).symm p.2))
        {p : ℝ × E | p.2 ∈ (𝒜.chart a).target} :=
      hcr.contMDiff.continuous.comp_continuousOn
        (continuousOn_fst.prodMk
          ((continuousOn_extChartAt_symm (𝒜.q a)).comp continuousOn_snd fun _ hp ↦ hp))
    exact hcont.isOpen_inter_preimage h1 (isOpen_extChartAt_source (𝒜.q b))
  have hfst : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) 1 (Prod.fst : ℝ × E → ℝ) Ω :=
    (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffOn
  have hsnd : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) 1 (Prod.snd : ℝ × E → E) Ω :=
    (contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffOn
  have hmd : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) 1
      (fun p : ℝ × E ↦ 𝒜.chart b (φ p.1 ((𝒜.chart a).symm p.2))) Ω := by
    have hsymm : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 1
        (fun p : ℝ × E ↦ (p.1, (𝒜.chart a).symm p.2)) Ω :=
      hfst.prodMk
        (((contMDiffOn_extChartAt_symm (n := ∞) (𝒜.q a)).of_le
          (WithTop.coe_le_coe.mpr le_top)).comp hsnd fun _ hp ↦ hp.1)
    have hflow : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) 1
        (fun p : ℝ × E ↦ φ p.1 ((𝒜.chart a).symm p.2)) Ω :=
      (hcr.contMDiff.of_le hcr.one_le).comp_contMDiffOn hsymm
    exact ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := 𝒜.q b)).of_le
      (WithTop.coe_le_coe.mpr le_top)).comp hflow
      fun _ hp ↦ by simpa [FlowAtlas.chart_eq, extChartAt_source] using hp.2
  exact ⟨hΩ_open, contMDiffOn_iff_contDiffOn.mp hmd⟩

/-- Uniform flow-box derivative closeness to `id_E`: for any `η > 0`, there is a uniform radius
`rBox > 0` such that for every chart `a` and point `x ∈ Λ ∩ 𝒜.midSet a`, on `closedBall 0 rBox`,
`flowBox h 𝒜 a x w ∈ (𝒜.chart a).source`, `flowBoxChart h 𝒜 a x` is differentiable, and
`‖fderiv ℝ (flowBoxChart h 𝒜 a x) w - id_E‖ ≤ η`. -/
public theorem exists_flowBox_params
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {η : ℝ} (hη : 0 < η) :
    ∃ rBox : ℝ, 0 < rBox ∧ rBox ≤ 𝒜.rCh ∧
      ∀ (a : Fin 𝒜.L) (x : M), x ∈ Λ → x ∈ 𝒜.midSet a →
        ∀ w ∈ Metric.closedBall (0 : E) rBox,
          flowBox h 𝒜 a x w ∈ (𝒜.chart a).source ∧
          DifferentiableAt ℝ (flowBoxChart h 𝒜 a x) w ∧
          ‖fderiv ℝ (flowBoxChart h 𝒜 a x) w - ContinuousLinearMap.id ℝ E‖ ≤ η := by
  obtain ⟨BCh, hBCh_pos, hBCh⟩ := exists_chartSplitting_bounds h 𝒜
  have hper : ∀ a : Fin 𝒜.L, ∃ ra : ℝ, 0 < ra ∧
      ∀ z₀ ∈ Metric.closedBall (𝒜.center a) (2 * 𝒜.R a),
        Metric.closedBall ((0 : ℝ), z₀) ra ⊆
          {p : ℝ × E | p.2 ∈ (𝒜.chart a).target ∧
            φ p.1 ((𝒜.chart a).symm p.2) ∈ (𝒜.chart a).source} ∧
        ∀ q ∈ Metric.closedBall ((0 : ℝ), z₀) ra,
          ‖fderiv ℝ (fun p : ℝ × E ↦ 𝒜.chart a (φ p.1 ((𝒜.chart a).symm p.2))) q -
            fderiv ℝ (fun p : ℝ × E ↦ 𝒜.chart a (φ p.1 ((𝒜.chart a).symm p.2))) (0, z₀)‖ ≤
            η / BCh := by
    intro a
    obtain ⟨hΩo, hcd⟩ := contDiffOn_chartFlow h.1 𝒜 a a
    let K : Set (ℝ × E) := {(0 : ℝ)} ×ˢ Metric.closedBall (𝒜.center a) (2 * 𝒜.R a)
    have hKc : IsCompact K := isCompact_singleton.prod (isCompact_closedBall _ _)
    have hKΩ : K ⊆ {p : ℝ × E | p.2 ∈ (𝒜.chart a).target ∧
        φ p.1 ((𝒜.chart a).symm p.2) ∈ (𝒜.chart a).source} := by
      rintro ⟨t, z⟩ ⟨ht, hz⟩
      rw [Set.mem_singleton_iff] at ht
      subst ht
      have hzt : z ∈ (𝒜.chart a).target := 𝒜.closedBall_two_sub_target a hz
      refine ⟨hzt, ?_⟩
      rw [h.1.zero_apply]
      exact (𝒜.chart a).map_target hzt
    obtain ⟨ra, hra_pos, hra⟩ :=
      exists_uniform_fderiv_close_on_compact hΩo hKc hKΩ hcd (div_pos hη hBCh_pos)
    exact ⟨ra, hra_pos, fun z₀ hz₀ ↦ hra (0, z₀) ⟨rfl, hz₀⟩⟩
  choose ra hra_pos hra using hper
  have hneL : (Finset.univ : Finset (Fin 𝒜.L)).Nonempty := ⟨⟨0, 𝒜.L_pos⟩, Finset.mem_univ _⟩
  let r₀ : ℝ := Finset.univ.inf' hneL ra
  have hr₀_pos : 0 < r₀ := (Finset.lt_inf'_iff hneL).mpr fun a _ ↦ hra_pos a
  let rBox : ℝ := min 𝒜.rCh (r₀ / BCh)
  have hrBox_pos : 0 < rBox := lt_min 𝒜.rCh_pos (div_pos hr₀_pos hBCh_pos)
  refine ⟨rBox, hrBox_pos, min_le_left _ _, fun a x hx hxmid w hw ↦ ?_⟩
  let Ψ : ℝ × E → E := fun p ↦ 𝒜.chart a (φ p.1 ((𝒜.chart a).symm p.2))
  let Lx : E →L[ℝ] ℝ × E := (chartTimeForm h 𝒜 a x).prod (chartProjH h 𝒜 a x)
  have hxsrc : x ∈ (𝒜.chart a).source := 𝒜.midSet_sub_source a hxmid
  have hz₀ : 𝒜.chart a x ∈ Metric.closedBall (𝒜.center a) (2 * 𝒜.R a) :=
    𝒜.chart_mem_closedBall_two hxmid
  have hbd := hBCh a x hx (𝒜.midSet_sub_outerSet a hxmid)
  have hLx_norm : ‖Lx‖ ≤ BCh := ContinuousLinearMap.opNorm_le_bound _ hBCh_pos.le fun u ↦ by
    rw [Prod.norm_def, ContinuousLinearMap.prod_apply]
    exact max_le
      ((ContinuousLinearMap.le_opNorm _ u).trans
        (mul_le_mul_of_nonneg_right hbd.2.2.2.1 (norm_nonneg u)))
      ((ContinuousLinearMap.le_opNorm _ u).trans
        (mul_le_mul_of_nonneg_right hbd.2.2.1 (norm_nonneg u)))
  have hw_le : ‖w‖ ≤ rBox := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have hp_in : (chartTimeForm h 𝒜 a x w, 𝒜.chart a x + chartProjH h 𝒜 a x w) ∈
      Metric.closedBall ((0 : ℝ), 𝒜.chart a x) (ra a) := by
    rw [Metric.mem_closedBall, Prod.dist_eq]
    dsimp only
    rw [dist_zero_right, dist_eq_norm, add_sub_cancel_left]
    have hrle : rBox ≤ r₀ / BCh := min_le_right _ _
    have hr0a : r₀ ≤ ra a := Finset.inf'_le ra (Finset.mem_univ a)
    have hprod_le : BCh * ‖w‖ ≤ ra a := by
      have h1 : BCh * ‖w‖ ≤ BCh * (r₀ / BCh) :=
        mul_le_mul_of_nonneg_left (hw_le.trans hrle) hBCh_pos.le
      rw [mul_div_cancel₀ r₀ hBCh_pos.ne'] at h1
      exact h1.trans hr0a
    exact max_le
      ((ContinuousLinearMap.le_opNorm _ w).trans
        ((mul_le_mul_of_nonneg_right hbd.2.2.2.1 (norm_nonneg w)).trans hprod_le))
      ((ContinuousLinearMap.le_opNorm _ w).trans
        ((mul_le_mul_of_nonneg_right hbd.2.2.1 (norm_nonneg w)).trans hprod_le))
  obtain ⟨hΩo, hcd⟩ := contDiffOn_chartFlow h.1 𝒜 a a
  have hsub := (hra a (𝒜.chart a x) hz₀).1
  have hmemΩ : (chartTimeForm h 𝒜 a x w, 𝒜.chart a x + chartProjH h 𝒜 a x w) ∈
      {p : ℝ × E | p.2 ∈ (𝒜.chart a).target ∧ φ p.1 ((𝒜.chart a).symm p.2) ∈ (𝒜.chart a).source} :=
    hsub hp_in
  have hmem0 : ((0 : ℝ), 𝒜.chart a x) ∈
      {p : ℝ × E | p.2 ∈ (𝒜.chart a).target ∧ φ p.1 ((𝒜.chart a).symm p.2) ∈ (𝒜.chart a).source} :=
    hsub (Metric.mem_closedBall_self (hra_pos a).le)
  have hdiffΨw : DifferentiableAt ℝ Ψ
      (chartTimeForm h 𝒜 a x w, 𝒜.chart a x + chartProjH h 𝒜 a x w) :=
    (hcd.contDiffAt (hΩo.mem_nhds hmemΩ)).differentiableAt one_ne_zero
  have hdiffΨ0 : DifferentiableAt ℝ Ψ (0, 𝒜.chart a x) :=
    (hcd.contDiffAt (hΩo.mem_nhds hmem0)).differentiableAt one_ne_zero
  have haff2 : HasFDerivAt (fun u : E ↦ 𝒜.chart a x + chartProjH h 𝒜 a x u)
      (chartProjH h 𝒜 a x) w :=
    (chartProjH h 𝒜 a x).hasFDerivAt.const_add (𝒜.chart a x)
  have haff : HasFDerivAt
      (fun u : E ↦ (chartTimeForm h 𝒜 a x u, 𝒜.chart a x + chartProjH h 𝒜 a x u))
      Lx w :=
    (chartTimeForm h 𝒜 a x).hasFDerivAt.prodMk haff2
  have hcomp : HasFDerivAt (flowBoxChart h 𝒜 a x)
      ((fderiv ℝ Ψ (chartTimeForm h 𝒜 a x w, 𝒜.chart a x + chartProjH h 𝒜 a x w)).comp Lx) w := by
    change HasFDerivAt (Ψ ∘ fun u : E ↦
      (chartTimeForm h 𝒜 a x u, 𝒜.chart a x + chartProjH h 𝒜 a x u)) _ w
    exact hdiffΨw.hasFDerivAt.comp w haff
  have hid0 : (fderiv ℝ Ψ (0, 𝒜.chart a x)).comp Lx = ContinuousLinearMap.id ℝ E := by
    ext u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Lx,
      ContinuousLinearMap.prod_apply]
    rw [fderiv_chartFlow_zero h.1 𝒜 a hxsrc hdiffΨ0, add_comm]
    exact chart_decomp h 𝒜 hx hxsrc u
  refine ⟨hmemΩ.2, hcomp.differentiableAt, ?_⟩
  rw [hcomp.fderiv, ← hid0, ← ContinuousLinearMap.sub_comp]
  calc ‖(fderiv ℝ Ψ (chartTimeForm h 𝒜 a x w, 𝒜.chart a x + chartProjH h 𝒜 a x w) -
          fderiv ℝ Ψ (0, 𝒜.chart a x)).comp Lx‖
      ≤ ‖fderiv ℝ Ψ (chartTimeForm h 𝒜 a x w, 𝒜.chart a x + chartProjH h 𝒜 a x w) -
          fderiv ℝ Ψ (0, 𝒜.chart a x)‖ * ‖Lx‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (η / BCh) * BCh :=
        mul_le_mul ((hra a (𝒜.chart a x) hz₀).2 _ hp_in) hLx_norm (norm_nonneg _) (by positivity)
    _ = η := div_mul_cancel₀ η hBCh_pos.ne'

/-- Uniform local flow injectivity on `Λ`: no point of `Λ` can return to itself in arbitrarily
small nonzero time. -/
public theorem exists_local_flow_injective
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) :
    ∃ tInj : ℝ, 0 < tInj ∧ ∀ x ∈ Λ, ∀ t : ℝ, |t| ≤ tInj → φ t x = x → t = 0 := by
  obtain ⟨BCh, hBCh_pos, hBCh⟩ := exists_chartSplitting_bounds h 𝒜
  obtain ⟨rBox, hrBox_pos, _, hbox⟩ := exists_flowBox_params h 𝒜 (η := 1 / 4) (by norm_num)
  refine ⟨rBox / BCh, div_pos hrBox_pos hBCh_pos, fun x hx t ht hφeq ↦ ?_⟩
  obtain ⟨a, ha⟩ := 𝒜.lebesgue x hx
  have hx_inner : x ∈ 𝒜.innerSet a := ha (Metric.mem_ball_self 𝒜.δAt_pos)
  have hx_mid : x ∈ 𝒜.midSet a := 𝒜.innerSet_sub_midSet a hx_inner
  have hxsrc : x ∈ (𝒜.chart a).source := 𝒜.midSet_sub_source a hx_mid
  have hXbd : ‖chartX 𝒜 X a x‖ ≤ BCh := (hBCh a x hx (𝒜.midSet_sub_outerSet a hx_mid)).2.2.2.2
  let w : E := t • chartX 𝒜 X a x
  have hw : w ∈ Metric.closedBall (0 : E) rBox := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
    calc |t| * ‖chartX 𝒜 X a x‖ ≤ (rBox / BCh) * BCh :=
          mul_le_mul ht hXbd (norm_nonneg _) (by positivity)
      _ = rBox := div_mul_cancel₀ rBox hBCh_pos.ne'
  have hF0 : flowBoxChart h 𝒜 a x 0 = 𝒜.chart a x := flowBoxChart_zero h 𝒜 hxsrc
  have hFw : flowBoxChart h 𝒜 a x w = 𝒜.chart a x := by
    have h1 : flowBox h 𝒜 a x w = φ t x := by
      simpa [w, flowBox_zero h 𝒜 hxsrc] using flowBox_add_smul_chartX h 𝒜 hx hxsrc 0 t
    rw [flowBoxChart, h1, hφeq]
  have hfwd := banach_forward_bounds
    (fun u hu ↦ (hbox a x hx hx_mid u hu).2.1)
    (fun u hu ↦ (hbox a x hx hx_mid u hu).2.2)
    hw (Metric.mem_closedBall_self hrBox_pos.le)
  rw [hFw, hF0, sub_self, norm_zero, sub_zero] at hfwd
  have hw0 : w = 0 := norm_le_zero_iff.mp (by linarith [hfwd.2.1])
  have hXne : chartX 𝒜 X a x ≠ 0 := fun hzero ↦ by
    have := dChartSymm_dChart 𝒜 hxsrc (X x)
    rw [← chartX_eq, hzero, map_zero] at this
    exact h.2.2.2.2.1 x hx this.symm
  exact (smul_eq_zero.mp hw0).resolve_right hXne

/-- Uniform `C¹` derivative approximation for chart-level flow maps `z ↦ e_b (φ t (e_a⁻¹ z))`
over `t ∈ [-tMax, tMax]`. -/
public theorem exists_chartFlow_deriv_close
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (tMax : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 𝒜.rCh / 2 ∧
      ∀ (a b : Fin 𝒜.L) (t : ℝ), t ∈ Set.Icc (-tMax) tMax →
      ∀ x ∈ Λ, x ∈ 𝒜.innerSet a → φ t x ∈ 𝒜.midSet b →
      ∀ z₁ ∈ Metric.closedBall (𝒜.chart a x) ρ,
      ∀ z₂ ∈ Metric.closedBall (𝒜.chart a x) ρ,
        φ t ((𝒜.chart a).symm z₁) ∈ (𝒜.chart b).source ∧
        ‖𝒜.chart b (φ t ((𝒜.chart a).symm z₁)) - 𝒜.chart b (φ t ((𝒜.chart a).symm z₂)) -
          (dChart 𝒜 b (φ t x)).comp
            ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x).comp (dChartSymm 𝒜 a x)) (z₁ - z₂)‖ ≤
          ε * ‖z₁ - z₂‖ := by
  have hper : ∀ p : Fin 𝒜.L × Fin 𝒜.L, ∃ rp : ℝ, 0 < rp ∧
      ∀ (t : ℝ) (z₀ : E),
        t ∈ Set.Icc (-tMax) tMax →
        z₀ ∈ Metric.closedBall (𝒜.center p.1) (𝒜.R p.1) →
        φ t ((𝒜.chart p.1).symm z₀) ∈ 𝒜.midSet p.2 →
          Metric.closedBall (t, z₀) rp ⊆
            {q : ℝ × E | q.2 ∈ (𝒜.chart p.1).target ∧
              φ q.1 ((𝒜.chart p.1).symm q.2) ∈ (𝒜.chart p.2).source} ∧
          ∀ q ∈ Metric.closedBall (t, z₀) rp,
            ‖fderiv ℝ (fun u : ℝ × E ↦ 𝒜.chart p.2 (φ u.1 ((𝒜.chart p.1).symm u.2))) q -
              fderiv ℝ (fun u : ℝ × E ↦ 𝒜.chart p.2 (φ u.1 ((𝒜.chart p.1).symm u.2))) (t, z₀)‖ ≤
              ε := by
    intro ⟨a, b⟩
    obtain ⟨hΩo, hcd⟩ := contDiffOn_chartFlow h.1 𝒜 a b
    let B : Set (ℝ × E) := Set.Icc (-tMax) tMax ×ˢ Metric.closedBall (𝒜.center a) (𝒜.R a)
    have hBc : IsCompact B := isCompact_Icc.prod (isCompact_closedBall _ _)
    have hBsub : B ⊆ {q : ℝ × E | q.2 ∈ (𝒜.chart a).target} := fun q hq ↦
      (Metric.closedBall_subset_closedBall (by linarith [𝒜.R_pos a])).trans (𝒜.target_sub a) hq.2
    have hcont : ContinuousOn (fun q : ℝ × E ↦ φ q.1 ((𝒜.chart a).symm q.2)) B :=
      h.1.contMDiff.continuous.comp_continuousOn
        (continuousOn_fst.prodMk
          (((continuousOn_extChartAt_symm (𝒜.q a)).comp continuousOn_snd hBsub)))
    let K : Set (ℝ × E) := {q ∈ B | φ q.1 ((𝒜.chart a).symm q.2) ∈ 𝒜.midSet b}
    have hKc : IsCompact K := by
      have hcl : IsClosed (B ∩ (fun q : ℝ × E ↦ φ q.1 ((𝒜.chart a).symm q.2)) ⁻¹' 𝒜.midSet b) :=
        hcont.preimage_isClosed_of_isClosed hBc.isClosed (𝒜.isCompact_midSet b).isClosed
      exact hBc.of_isClosed_subset hcl (fun _ hq ↦ hq.1)
    have hKΩ : K ⊆ {q : ℝ × E | q.2 ∈ (𝒜.chart a).target ∧
        φ q.1 ((𝒜.chart a).symm q.2) ∈ (𝒜.chart b).source} :=
      fun q hq ↦ ⟨hBsub hq.1, 𝒜.midSet_sub_source b hq.2⟩
    obtain ⟨rp, hrp_pos, hrp⟩ := exists_uniform_fderiv_close_on_compact hΩo hKc hKΩ hcd hε
    exact ⟨rp, hrp_pos, fun t z₀ ht hz₀ hmid ↦ hrp (t, z₀) ⟨⟨ht, hz₀⟩, hmid⟩⟩
  choose rp hrp_pos hrp using hper
  have hneP : (Finset.univ : Finset (Fin 𝒜.L × Fin 𝒜.L)).Nonempty :=
    ⟨(⟨0, 𝒜.L_pos⟩, ⟨0, 𝒜.L_pos⟩), Finset.mem_univ _⟩
  let ρ₀ : ℝ := Finset.univ.inf' hneP rp
  have hρ₀_pos : 0 < ρ₀ := (Finset.lt_inf'_iff hneP).mpr fun p _ ↦ hrp_pos p
  let ρ : ℝ := min (𝒜.rCh / 2) ρ₀
  have hρ_pos : 0 < ρ := lt_min (half_pos 𝒜.rCh_pos) hρ₀_pos
  refine ⟨ρ, hρ_pos, min_le_left _ _, fun a b t ht x _ hx_in hφ_mid z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  let Ψ : ℝ × E → E := fun u ↦ 𝒜.chart b (φ u.1 ((𝒜.chart a).symm u.2))
  let g : E → E := fun z ↦ Ψ (t, z)
  let A : E →L[ℝ] E := (dChart 𝒜 b (φ t x)).comp
    ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x).comp (dChartSymm 𝒜 a x))
  have hxsrc : x ∈ (𝒜.chart a).source := hx_in.1
  have hφsrc : φ t x ∈ (𝒜.chart b).source := 𝒜.midSet_sub_source b hφ_mid
  have hz₀ : 𝒜.chart a x ∈ Metric.closedBall (𝒜.center a) (𝒜.R a) :=
    Metric.ball_subset_closedBall hx_in.2
  have hmid0 : φ t ((𝒜.chart a).symm (𝒜.chart a x)) ∈ 𝒜.midSet b := by
    rwa [(𝒜.chart a).left_inv hxsrc]
  have hrp_le : ρ ≤ rp (a, b) :=
    (min_le_right _ _).trans (Finset.inf'_le rp (Finset.mem_univ (a, b)))
  have hsub := (hrp (a, b) t (𝒜.chart a x) ht hz₀ hmid0).1
  have hest := (hrp (a, b) t (𝒜.chart a x) ht hz₀ hmid0).2
  obtain ⟨hΩo, hcd⟩ := contDiffOn_chartFlow h.1 𝒜 a b
  have hball_in : ∀ z ∈ Metric.closedBall (𝒜.chart a x) ρ,
      (t, z) ∈ Metric.closedBall (t, 𝒜.chart a x) (rp (a, b)) := fun z hz ↦ by
    rw [Metric.mem_closedBall, Prod.dist_eq, dist_self]
    rw [Metric.mem_closedBall] at hz
    exact max_le (hrp_pos (a, b)).le (hz.trans hrp_le)
  have hg_diff : ∀ z ∈ Metric.closedBall (𝒜.chart a x) ρ, DifferentiableAt ℝ g z := fun z hz ↦ by
    have hmemΩ := hsub (hball_in z hz)
    have hΨd : DifferentiableAt ℝ Ψ (t, z) :=
      (hcd.contDiffAt (hΩo.mem_nhds hmemΩ)).differentiableAt one_ne_zero
    exact hΨd.comp z ((differentiableAt_const t).prodMk differentiableAt_id)
  have hA_eq : fderiv ℝ g (𝒜.chart a x) = A :=
    (hasFDerivAt_chartFlow_space h.1 𝒜 a b hxsrc hφsrc).fderiv
  have hg_close : ∀ z ∈ Metric.closedBall (𝒜.chart a x) ρ, ‖fderiv ℝ g z - A‖ ≤ ε := fun z hz ↦ by
    have hΨdz : DifferentiableAt ℝ Ψ (t, z) :=
      (hcd.contDiffAt (hΩo.mem_nhds (hsub (hball_in z hz)))).differentiableAt one_ne_zero
    have hΨd0 : DifferentiableAt ℝ Ψ (t, 𝒜.chart a x) :=
      (hcd.contDiffAt
        (hΩo.mem_nhds (hsub (Metric.mem_closedBall_self (hrp_pos (a, b)).le)))).differentiableAt
        one_ne_zero
    have hfgz : fderiv ℝ g z = (fderiv ℝ Ψ (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
      (hΨdz.hasFDerivAt.comp z
        ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))).fderiv
    have hfg0 : fderiv ℝ g (𝒜.chart a x) =
        (fderiv ℝ Ψ (t, 𝒜.chart a x)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
      (hΨd0.hasFDerivAt.comp (𝒜.chart a x)
        ((hasFDerivAt_const t (𝒜.chart a x)).prodMk (hasFDerivAt_id (𝒜.chart a x)))).fderiv
    rw [← hA_eq, hfgz, hfg0, ← ContinuousLinearMap.sub_comp]
    have hinr : ‖ContinuousLinearMap.inr ℝ ℝ E‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by simp
    calc ‖(fderiv ℝ Ψ (t, z) - fderiv ℝ Ψ (t, 𝒜.chart a x)).comp (ContinuousLinearMap.inr ℝ ℝ E)‖
        ≤ ‖fderiv ℝ Ψ (t, z) - fderiv ℝ Ψ (t, 𝒜.chart a x)‖ * ‖ContinuousLinearMap.inr ℝ ℝ E‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ε * 1 := mul_le_mul (hest (t, z) (hball_in z hz)) hinr (norm_nonneg _) hε.le
      _ = ε := mul_one ε
  refine ⟨(hsub (hball_in z₁ hz₁)).2, ?_⟩
  exact (convex_closedBall (𝒜.chart a x) ρ).norm_image_sub_le_of_norm_fderiv_le'
    hg_diff hg_close hz₂ hz₁

end FlowBoxes

end Dynamics
