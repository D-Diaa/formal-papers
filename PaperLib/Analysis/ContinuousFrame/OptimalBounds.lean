module

public import PaperLib.Analysis.ContinuousFrame.Defs
public import PaperLib.Analysis.ContinuousFrame.Measurable

import Mathlib.Topology.Sequences

/-!
# Optimal Bounds, Dense Bessel Extensions, and Canonical Duals for Continuous Frames

Extends `PaperLib.Analysis.ContinuousFrame.Defs` and
`PaperLib.Analysis.ContinuousFrame.Measurable` with structural bridges between weak-measurability
and abstract continuous frame predicates, Fatou dense-subset Bessel extension, bound-independence of
`analysisCLM`/`frameCLM`/`frameEquiv`, optimal upper and lower operator-norm formulas, bounded
invertibility characterizations, and the scalar canonical dual continuous frame over an arbitrary
measure space `(X, μ)` in a Hilbert space `H` over `𝕜` (`[RCLike 𝕜]`).

## Main declarations

- **Bridges and Fatou dense-subset extension** (`PaperLib.InnerProductSpace`,
  `InnerProductSpace`):
  `IsMeasurableContinuousBesselWithBound.isContinuousBesselWithBound`,
  `isMeasurableContinuousBesselWithBound_iff_isContinuousBesselWithBound`,
  `IsMeasurableContinuousBessel.isContinuousBessel`,
  `IsMeasurableContinuousFrameWithBounds.isContinuousFrameWithBounds`,
  `isMeasurableContinuousFrameWithBounds_iff_isContinuousFrameWithBounds`,
  `IsMeasurableContinuousFrame.isContinuousFrame`,
  `isMeasurableContinuousFrame_iff_isContinuousFrame`,
  `isMeasurableContinuousFrame_iff_exists_bessel_and_lower`,
  `isMeasurableContinuousBesselWithBound_of_dense`,
  `isMeasurableContinuousBesselWithBound_of_dense_ofReal`,
  `isMeasurableContinuousBesselWithBound_of_dense_integral`.
- **Bound-independence, optimal norms, and invertibility** (`InnerProductSpace`,
  `PaperLib.InnerProductSpace`):
  `analysisCLM_eq_of_isMeasurableContinuousBesselWithBound`,
  `frameCLM_eq_of_isMeasurableContinuousBesselWithBound`,
  `frameEquiv_eq_of_isMeasurableContinuousFrameWithBounds`,
  `IsMeasurableContinuousBesselWithBound.opNorm_frameCLM_eq_sq`,
  `IsMeasurableContinuousBesselWithBound.besselWithBound_opNorm_analysisCLM_sq`,
  `IsMeasurableContinuousBesselWithBound.besselWithBound_opNorm_frameCLM`,
  `IsMeasurableContinuousBesselWithBound.norm_frameCLM_le_of_bessel`,
  `IsMeasurableContinuousBesselWithBound.opNorm_frameCLM`,
  `IsMeasurableContinuousBesselWithBound.opNorm_analysisCLM_sq`,
  `IsMeasurableContinuousBesselWithBound.isUnit_frameCLM_iff_exists_pos`,
  `IsMeasurableContinuousBesselWithBound.isUnit_frameCLM_iff`,
  `IsMeasurableContinuousFrameWithBounds.frameWithBounds_optimal`,
  `IsMeasurableContinuousFrameWithBounds.opNorm_frameEquiv_symm`.
- **Canonical dual continuous frame and resolution of identity** (`PaperLib.InnerProductSpace`):
  `IsMeasurableContinuousFrameWithBounds.canonicalDual`,
  `IsMeasurableContinuousFrameWithBounds.canonicalDual_def`,
  `IsMeasurableContinuousFrameWithBounds.canonicalDual_apply`,
  `IsMeasurableContinuousFrameWithBounds.inner_eq_integral_canonicalDual`,
  `IsMeasurableContinuousFrameWithBounds.frameWithBounds_canonicalDual`,
  `IsMeasurableContinuousFrameWithBounds.frame_canonicalDual`.
- **Concrete non-vacuity and sharpness lemmas** (`InnerProductSpace`):
  `isUnit_frameCLM_continuousParsevalUnit`, `opNorm_frameCLM_continuousParsevalUnit`,
  `not_isUnit_frameCLM_rankOneUnit`, `opNorm_frameCLM_mercedesBenz_count`,
  `opNorm_frameEquiv_symm_anisotropic_two`.

Following S. T. Ali, J.-P. Antoine, and J.-P. Gazeau,
*Coherent States, Wavelets and Their Generalizations* (Springer, 2000), Chapter 5, and H. Führ,
*Abstract Harmonic Analysis of Continuous Wavelet Transforms* (Springer LNM 1863, 2005),
Section 2.2:

- `\label{cf-optimal:bridges-dense}`:
  in `PaperLib.InnerProductSpace`:
  `IsMeasurableContinuousBesselWithBound.isContinuousBesselWithBound`,
  `IsMeasurableContinuousBessel.isContinuousBessel`,
  `IsMeasurableContinuousFrameWithBounds.isContinuousFrameWithBounds`,
  `IsMeasurableContinuousFrame.isContinuousFrame`;
  in `InnerProductSpace`:
  `isMeasurableContinuousBesselWithBound_iff_isContinuousBesselWithBound`,
  `isMeasurableContinuousFrameWithBounds_iff_isContinuousFrameWithBounds`,
  `isMeasurableContinuousFrame_iff_isContinuousFrame`,
  `isMeasurableContinuousFrame_iff_exists_bessel_and_lower`,
  `isMeasurableContinuousBesselWithBound_of_dense`,
  `isMeasurableContinuousBesselWithBound_of_dense_ofReal`,
  `isMeasurableContinuousBesselWithBound_of_dense_integral`.
- `\label{cf-optimal:optimal-bounds}`:
  in `InnerProductSpace`:
  `analysisCLM_eq_of_isMeasurableContinuousBesselWithBound`,
  `frameCLM_eq_of_isMeasurableContinuousBesselWithBound`,
  `frameEquiv_eq_of_isMeasurableContinuousFrameWithBounds`;
  in `PaperLib.InnerProductSpace`:
  `IsMeasurableContinuousBesselWithBound.opNorm_frameCLM_eq_sq`,
  `IsMeasurableContinuousBesselWithBound.besselWithBound_opNorm_analysisCLM_sq`,
  `IsMeasurableContinuousBesselWithBound.besselWithBound_opNorm_frameCLM`,
  `IsMeasurableContinuousBesselWithBound.norm_frameCLM_le_of_bessel`,
  `IsMeasurableContinuousBesselWithBound.opNorm_frameCLM`,
  `IsMeasurableContinuousBesselWithBound.opNorm_analysisCLM_sq`,
  `IsMeasurableContinuousBesselWithBound.isUnit_frameCLM_iff_exists_pos`,
  `IsMeasurableContinuousBesselWithBound.isUnit_frameCLM_iff`,
  `IsMeasurableContinuousFrameWithBounds.frameWithBounds_optimal`,
  `IsMeasurableContinuousFrameWithBounds.opNorm_frameEquiv_symm`.
- `\label{cf-optimal:canonical-dual}` (`PaperLib.InnerProductSpace`):
  `IsMeasurableContinuousFrameWithBounds.canonicalDual`,
  `IsMeasurableContinuousFrameWithBounds.canonicalDual_def`,
  `IsMeasurableContinuousFrameWithBounds.canonicalDual_apply`,
  `IsMeasurableContinuousFrameWithBounds.inner_eq_integral_canonicalDual`,
  `IsMeasurableContinuousFrameWithBounds.frameWithBounds_canonicalDual`,
  `IsMeasurableContinuousFrameWithBounds.frame_canonicalDual`.
- `\label{cf-optimal:witnesses}` (`InnerProductSpace`):
  `isUnit_frameCLM_continuousParsevalUnit`,
  `opNorm_frameCLM_continuousParsevalUnit`,
  `not_isUnit_frameCLM_rankOneUnit`,
  `opNorm_frameCLM_mercedesBenz_count`,
  `opNorm_frameEquiv_symm_anisotropic_two`.
-/

public noncomputable section

open Filter MeasureTheory Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

/-! ### Bridges and Fatou Dense-Subset Extension -/

namespace PaperLib.InnerProductSpace

open _root_.InnerProductSpace

section BridgesAndDenseDot

variable {𝕜 H X : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace X]

/-- Every measurable continuous `B`-Bessel family is an abstract continuous `B`-Bessel family. -/
theorem IsMeasurableContinuousBesselWithBound.isContinuousBesselWithBound
    {u : X → H} {μ : Measure X} {B : ℝ}
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) :
    IsContinuousBesselWithBound 𝕜 μ u B :=
  ⟨hu.nonneg, fun v ↦ ⟨hu.integrable v, hu.integral_le v⟩⟩

/-- Every measurable continuous Bessel family is an abstract continuous Bessel family. -/
theorem IsMeasurableContinuousBessel.isContinuousBessel {u : X → H} {μ : Measure X}
    (hu : IsMeasurableContinuousBessel 𝕜 u μ) :
    IsContinuousBessel 𝕜 μ u :=
  let ⟨B, hB⟩ := isMeasurableContinuousBessel_iff.mp hu
  isContinuousBessel_iff.mpr ⟨B, hB.isContinuousBesselWithBound⟩

/-- Every measurable continuous `(A, B)`-frame is an abstract continuous `(A, B)`-frame. -/
theorem IsMeasurableContinuousFrameWithBounds.isContinuousFrameWithBounds
    {u : X → H} {μ : Measure X} {A B : ℝ}
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) :
    IsContinuousFrameWithBounds 𝕜 μ u A B :=
  ⟨hf.lower_pos, hf.le, fun v ↦ ⟨hf.integrable v, hf.lower_le v, hf.le_upper v⟩⟩

/-- Every measurable continuous frame is an abstract continuous frame. -/
theorem IsMeasurableContinuousFrame.isContinuousFrame {u : X → H} {μ : Measure X}
    (hf : IsMeasurableContinuousFrame 𝕜 u μ) :
    IsContinuousFrame 𝕜 μ u :=
  let ⟨A, B, hAB⟩ := isMeasurableContinuousFrame_iff.mp hf
  isContinuousFrame_iff.mpr ⟨A, B, hAB.isContinuousFrameWithBounds⟩

end BridgesAndDenseDot

end PaperLib.InnerProductSpace

namespace InnerProductSpace

open PaperLib.InnerProductSpace

section BridgesAndDense

variable {𝕜 H X : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace X]

/-- Characterization of `IsMeasurableContinuousBesselWithBound` via weak measurability and
`IsContinuousBesselWithBound`. -/
theorem isMeasurableContinuousBesselWithBound_iff_isContinuousBesselWithBound
    {u : X → H} {μ : Measure X} {B : ℝ} :
    IsMeasurableContinuousBesselWithBound 𝕜 u μ B ↔
      (∀ v : H, Measurable fun x ↦ ⟪u x, v⟫_𝕜) ∧ IsContinuousBesselWithBound 𝕜 μ u B := by
  rw [isMeasurableContinuousBesselWithBound_iff, isContinuousBesselWithBound_iff]
  tauto

/-- Characterization of `IsMeasurableContinuousFrameWithBounds` via weak measurability and
`IsContinuousFrameWithBounds`. -/
theorem isMeasurableContinuousFrameWithBounds_iff_isContinuousFrameWithBounds
    {u : X → H} {μ : Measure X} {A B : ℝ} :
    IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B ↔
      (∀ v : H, Measurable fun x ↦ ⟪u x, v⟫_𝕜) ∧ IsContinuousFrameWithBounds 𝕜 μ u A B := by
  rw [isMeasurableContinuousFrameWithBounds_iff, isContinuousFrameWithBounds_iff]
  tauto

/-- Under weak measurability of `x ↦ ⟪u x, v⟫_𝕜`, measurable and abstract continuous frames
coincide. -/
theorem isMeasurableContinuousFrame_iff_isContinuousFrame {u : X → H} {μ : Measure X}
    (hmeas : ∀ v : H, Measurable fun x ↦ ⟪u x, v⟫_𝕜) :
    IsMeasurableContinuousFrame 𝕜 u μ ↔ IsContinuousFrame 𝕜 μ u := by
  refine ⟨IsMeasurableContinuousFrame.isContinuousFrame, fun hf ↦ ?_⟩
  obtain ⟨A, B, hAB⟩ := isContinuousFrame_iff.mp hf
  rw [isContinuousFrameWithBounds_iff] at hAB
  exact isMeasurableContinuousFrame_iff.mpr ⟨A, B, isMeasurableContinuousFrameWithBounds_iff.mpr
    ⟨hAB.1, hAB.2.1, hmeas, hAB.2.2⟩⟩

/-- Equivalence between `IsMeasurableContinuousFrame` and having both a measurable continuous
Bessel bound and an independent positive lower bound `A > 0`. -/
theorem isMeasurableContinuousFrame_iff_exists_bessel_and_lower {u : X → H} {μ : Measure X} :
    IsMeasurableContinuousFrame 𝕜 u μ ↔
      IsMeasurableContinuousBessel 𝕜 u μ ∧
        ∃ A > 0, ∀ v : H, A * ‖v‖ ^ 2 ≤ ∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ := by
  refine ⟨fun hf ↦ ?_, fun ⟨hb, A, hA, hlow⟩ ↦ ?_⟩
  · obtain ⟨A, _, hf'⟩ := isMeasurableContinuousFrame_iff.mp hf
    exact ⟨hf'.isMeasurableContinuousBessel, A, hf'.lower_pos, hf'.lower_le⟩
  · obtain ⟨B₀, hB₀⟩ := isMeasurableContinuousBessel_iff.mp hb
    have hB' := hB₀.mono (le_max_right A B₀)
    exact isMeasurableContinuousFrame_iff.mpr ⟨A, max A B₀,
      isMeasurableContinuousFrameWithBounds_iff.mpr
        ⟨hA, le_max_left A B₀, hB₀.measurable, fun v ↦
          ⟨hB'.integrable v, hlow v, hB'.integral_le v⟩⟩⟩

private lemma enorm_sq_eq_ofReal_norm_sq (z : 𝕜) :
    ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg z), ofReal_norm]

/-- Dense-subset extension for measurable continuous Bessel families: if `x ↦ ⟪u x, v⟫_𝕜` is
measurable on all of `H` and satisfies the `lintegral` Bessel bound with constant `B ≥ 0` on a
dense subset `S ⊆ H`, then `u` is a measurable continuous `B`-Bessel family on all of `H` by
Fatou's lemma. -/
theorem isMeasurableContinuousBesselWithBound_of_dense {u : X → H} {μ : Measure X} {B : ℝ}
    (hB : 0 ≤ B) {S : Set H} (hS : Dense S)
    (hmeas : ∀ v : H, Measurable fun x ↦ ⟪u x, v⟫_𝕜)
    (hdense : ∀ v ∈ S, ∫⁻ x, ‖⟪u x, v⟫_𝕜‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (B * ‖v‖ ^ 2)) :
    IsMeasurableContinuousBesselWithBound 𝕜 u μ B := by
  rw [isMeasurableContinuousBesselWithBound_iff_lintegral]
  refine ⟨hB, hmeas, fun v ↦ ?_⟩
  obtain ⟨seq, hseqS, hseq⟩ := mem_closure_iff_seq_limit.mp (hS v)
  let f : ℕ → X → ℝ≥0∞ := fun n x ↦ ‖⟪u x, seq n⟫_𝕜‖ₑ ^ 2
  have hf_meas : ∀ n : ℕ, AEMeasurable (f n) μ := fun n ↦
    ((hmeas (seq n)).eNorm.pow_const 2).aemeasurable
  have hf_lim : ∀ x : X, Tendsto (fun n ↦ f n x) atTop (𝓝 (‖⟪u x, v⟫_𝕜‖ₑ ^ 2)) := by
    intro x
    have h_in : Tendsto (fun n ↦ ⟪u x, seq n⟫_𝕜) atTop (𝓝 ⟪u x, v⟫_𝕜) :=
      (continuous_const.inner continuous_id).continuousAt.tendsto.comp hseq
    dsimp only [f]
    simp_rw [enorm_sq_eq_ofReal_norm_sq]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((h_in.norm).pow 2)
  have h_rhs : Tendsto (fun n ↦ ENNReal.ofReal (B * ‖seq n‖ ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (B * ‖v‖ ^ 2))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul ((hseq.norm).pow 2))
  calc ∫⁻ x, ‖⟪u x, v⟫_𝕜‖ₑ ^ 2 ∂μ
      = ∫⁻ x, liminf (fun n ↦ f n x) atTop ∂μ := by
        congr 1 with x
        exact (hf_lim x).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ x, f n x ∂μ) atTop := lintegral_liminf_le' hf_meas
    _ ≤ liminf (fun n ↦ ENNReal.ofReal (B * ‖seq n‖ ^ 2)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun n ↦ hdense (seq n) (hseqS n))
    _ = ENNReal.ofReal (B * ‖v‖ ^ 2) := h_rhs.liminf_eq

/-- `ENNReal.ofReal` form of `isMeasurableContinuousBesselWithBound_of_dense`. -/
theorem isMeasurableContinuousBesselWithBound_of_dense_ofReal {u : X → H} {μ : Measure X} {B : ℝ}
    (hB : 0 ≤ B) {S : Set H} (hS : Dense S)
    (hmeas : ∀ v : H, Measurable fun x ↦ ⟪u x, v⟫_𝕜)
    (hdense : ∀ v ∈ S,
      ∫⁻ x, ENNReal.ofReal (‖⟪u x, v⟫_𝕜‖ ^ 2) ∂μ ≤ ENNReal.ofReal (B * ‖v‖ ^ 2)) :
    IsMeasurableContinuousBesselWithBound 𝕜 u μ B := by
  refine isMeasurableContinuousBesselWithBound_of_dense hB hS hmeas fun v hv ↦ ?_
  simpa only [enorm_sq_eq_ofReal_norm_sq] using hdense v hv

/-- Bochner-integral form of `isMeasurableContinuousBesselWithBound_of_dense`. -/
theorem isMeasurableContinuousBesselWithBound_of_dense_integral {u : X → H} {μ : Measure X} {B : ℝ}
    (hB : 0 ≤ B) {S : Set H} (hS : Dense S)
    (hmeas : ∀ v : H, Measurable fun x ↦ ⟪u x, v⟫_𝕜)
    (hdense : ∀ v ∈ S, Integrable (fun x ↦ ‖⟪u x, v⟫_𝕜‖ ^ 2) μ ∧
      (∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖v‖ ^ 2) :
    IsMeasurableContinuousBesselWithBound 𝕜 u μ B :=
  isMeasurableContinuousBesselWithBound_of_dense_ofReal hB hS hmeas fun v hv ↦ by
    have hnn : 0 ≤ᵐ[μ] fun x ↦ ‖⟪u x, v⟫_𝕜‖ ^ 2 := Eventually.of_forall fun _ ↦ sq_nonneg _
    rw [← ofReal_integral_eq_lintegral_ofReal (hdense v hv).1 hnn]
    exact ENNReal.ofReal_le_ofReal (hdense v hv).2

end BridgesAndDense

/-! ### Optimal Operator Norms, Invertibility, and Frame Bounds -/

section BoundIndependence

variable {𝕜 H X : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace X] {u : X → H} {μ : Measure X}

/-- The analysis operator `hu.analysisCLM` is independent of the choice of Bessel bound `B`. -/
theorem analysisCLM_eq_of_isMeasurableContinuousBesselWithBound {B B' : ℝ}
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B)
    (hu' : IsMeasurableContinuousBesselWithBound 𝕜 u μ B') :
    hu.analysisCLM = hu'.analysisCLM := by
  ext1 v
  refine Lp.ext ?_
  exact (hu.coeFn_analysisCLM v).trans (hu'.coeFn_analysisCLM v).symm

variable [CompleteSpace H]

/-- The continuous frame operator `hu.frameCLM` is independent of the choice of Bessel bound `B`.
-/
theorem frameCLM_eq_of_isMeasurableContinuousBesselWithBound {B B' : ℝ}
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B)
    (hu' : IsMeasurableContinuousBesselWithBound 𝕜 u μ B') :
    hu.frameCLM = hu'.frameCLM := by
  have ha := analysisCLM_eq_of_isMeasurableContinuousBesselWithBound hu hu'
  simp only [IsMeasurableContinuousBesselWithBound.frameCLM_def,
    IsMeasurableContinuousBesselWithBound.synthesisCLM_def, ha]

/-- The frame operator isomorphism `hf.frameEquiv` is independent of the choice of bounds
`(A, B)`. -/
theorem frameEquiv_eq_of_isMeasurableContinuousFrameWithBounds {A B A' B' : ℝ}
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B)
    (hf' : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A' B') :
    hf.frameEquiv = hf'.frameEquiv := by
  ext v
  rw [hf.frameEquiv_apply, hf'.frameEquiv_apply]
  exact congrArg (· v) (frameCLM_eq_of_isMeasurableContinuousBesselWithBound
    hf.isMeasurableContinuousBesselWithBound hf'.isMeasurableContinuousBesselWithBound)

end BoundIndependence

end InnerProductSpace

namespace PaperLib.InnerProductSpace

open _root_.InnerProductSpace

section OptimalBounds

variable {𝕜 H X : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace X] {u : X → H} {μ : Measure X}

/-- The squared analysis operator norm `‖hu.analysisCLM‖ ^ 2` is a continuous Bessel bound for
`u`. -/
theorem IsMeasurableContinuousBesselWithBound.besselWithBound_opNorm_analysisCLM_sq
    {B : ℝ} (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) :
    IsMeasurableContinuousBesselWithBound 𝕜 u μ (‖hu.analysisCLM‖ ^ 2) := by
  refine isMeasurableContinuousBesselWithBound_iff.mpr
    ⟨sq_nonneg _, hu.measurable, fun v ↦ ⟨hu.integrable v, ?_⟩⟩
  rw [← hu.norm_analysisCLM_apply_sq v, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hu.analysisCLM.le_opNorm v) 2

variable [CompleteSpace H]

/-- C*-norm identity `‖hu.frameCLM‖ = ‖hu.analysisCLM‖ ^ 2`. -/
theorem IsMeasurableContinuousBesselWithBound.opNorm_frameCLM_eq_sq {B : ℝ}
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) :
    ‖hu.frameCLM‖ = ‖hu.analysisCLM‖ ^ 2 := by
  rw [hu.frameCLM_def, hu.synthesisCLM_def, ContinuousLinearMap.norm_adjoint_comp_self, sq]

/-- Optimality of `‖hu.frameCLM‖` as a continuous Bessel bound for `u`. -/
theorem IsMeasurableContinuousBesselWithBound.besselWithBound_opNorm_frameCLM
    {B : ℝ} (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) :
    IsMeasurableContinuousBesselWithBound 𝕜 u μ ‖hu.frameCLM‖ := by
  rw [hu.opNorm_frameCLM_eq_sq]
  exact hu.besselWithBound_opNorm_analysisCLM_sq

/-- Operator norm bound `‖hu.frameCLM‖ ≤ B'` against any measurable continuous Bessel bound `B'`
of `u`. -/
theorem IsMeasurableContinuousBesselWithBound.norm_frameCLM_le_of_bessel {B B' : ℝ}
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B)
    (hu' : IsMeasurableContinuousBesselWithBound 𝕜 u μ B') :
    ‖hu.frameCLM‖ ≤ B' := by
  rw [frameCLM_eq_of_isMeasurableContinuousBesselWithBound hu hu']
  exact hu'.norm_frameCLM_le

/-- Exact operator norm formula
`‖hu.frameCLM‖ = sInf {B' : ℝ | IsMeasurableContinuousBesselWithBound 𝕜 u μ B'}`. -/
theorem IsMeasurableContinuousBesselWithBound.opNorm_frameCLM {B : ℝ}
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) :
    ‖hu.frameCLM‖ = sInf {B' : ℝ | IsMeasurableContinuousBesselWithBound 𝕜 u μ B'} := by
  have hleast : IsLeast {B' : ℝ | IsMeasurableContinuousBesselWithBound 𝕜 u μ B'} ‖hu.frameCLM‖ :=
    ⟨hu.besselWithBound_opNorm_frameCLM, fun _ hB' ↦ hu.norm_frameCLM_le_of_bessel hB'⟩
  exact hleast.csInf_eq.symm

/-- Exact squared analysis operator norm formula
`‖hu.analysisCLM‖ ^ 2 = sInf {B' : ℝ | IsMeasurableContinuousBesselWithBound 𝕜 u μ B'}`. -/
theorem IsMeasurableContinuousBesselWithBound.opNorm_analysisCLM_sq {B : ℝ}
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) :
    ‖hu.analysisCLM‖ ^ 2 = sInf {B' : ℝ | IsMeasurableContinuousBesselWithBound 𝕜 u μ B'} := by
  rw [← hu.opNorm_frameCLM_eq_sq, hu.opNorm_frameCLM]

/-- Bounded invertibility characterization of `hu.frameCLM` via a positive lower energy bound. -/
theorem IsMeasurableContinuousBesselWithBound.isUnit_frameCLM_iff_exists_pos {B : ℝ}
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) :
    IsUnit hu.frameCLM ↔ ∃ A > 0, ∀ v : H, A * ‖v‖ ^ 2 ≤ ∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ := by
  refine ⟨fun hunit ↦ ?_, fun ⟨A, hA, hlow⟩ ↦ ?_⟩
  · let e := hunit.unit
    let S_inv : H →L[𝕜] H := ↑e⁻¹
    let V := hu.analysisCLM
    let M : ℝ := max (‖S_inv‖ * ‖V‖) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
    refine ⟨(M ^ 2)⁻¹, inv_pos.mpr hM2_pos, fun v ↦ ?_⟩
    have hleft : S_inv (V.adjoint (V v)) = v := by
      rw [← hu.synthesisCLM_def, ← hu.frameCLM_apply]
      exact ContinuousLinearMap.ext_iff.mp e.inv_mul v
    have hnorm : ‖v‖ ≤ M * ‖V v‖ := by
      calc ‖v‖ = ‖S_inv (V.adjoint (V v))‖ := by rw [hleft]
        _ ≤ ‖S_inv‖ * ‖V.adjoint (V v)‖ := S_inv.le_opNorm _
        _ ≤ ‖S_inv‖ * (‖V.adjoint‖ * ‖V v‖) :=
            mul_le_mul_of_nonneg_left (V.adjoint.le_opNorm _) (norm_nonneg _)
        _ = (‖S_inv‖ * ‖V‖) * ‖V v‖ := by rw [LinearIsometryEquiv.norm_map, mul_assoc]
        _ ≤ M * ‖V v‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have hsq : ‖v‖ ^ 2 ≤ M ^ 2 * ∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ := by
      calc ‖v‖ ^ 2 ≤ (M * ‖V v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hnorm 2
        _ = M ^ 2 * ‖V v‖ ^ 2 := mul_pow M ‖V v‖ 2
        _ = M ^ 2 * ∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ := by rw [hu.norm_analysisCLM_apply_sq]
    exact (inv_mul_le_iff₀ hM2_pos).mpr hsq
  · refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map hu.frameCLM
        (c := ⟨A, hA.le⟩) (by exact_mod_cast hA) fun v ↦ ?_
    calc ‖v‖ ^ 2 * (⟨A, hA.le⟩ : ℝ≥0) = A * ‖v‖ ^ 2 := by simp [mul_comm]
      _ ≤ ∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ := hlow v
      _ = RCLike.re ⟪hu.frameCLM v, v⟫_𝕜 := (hu.re_inner_frameCLM_self v).symm
      _ ≤ ‖⟪hu.frameCLM v, v⟫_𝕜‖ := RCLike.re_le_norm _

/-- Bounded invertibility criterion for continuous frames: for any measurable continuous `B`-Bessel
family `u`, `hu.frameCLM` is invertible in `H →L[𝕜] H` if and only if `u` is a measurable
continuous frame. -/
theorem IsMeasurableContinuousBesselWithBound.isUnit_frameCLM_iff {B : ℝ}
    (hu : IsMeasurableContinuousBesselWithBound 𝕜 u μ B) :
    IsUnit hu.frameCLM ↔ IsMeasurableContinuousFrame 𝕜 u μ := by
  rw [hu.isUnit_frameCLM_iff_exists_pos, isMeasurableContinuousFrame_iff_exists_bessel_and_lower]
  exact ⟨fun hlow ↦ ⟨hu.isMeasurableContinuousBessel, hlow⟩, And.right⟩

private theorem norm_apply_sq_le_of_isPositive {T : H →L[𝕜] H}
    (hT : ContinuousLinearMap.IsPositive T) (ψ : H) :
    ‖T ψ‖ ^ 2 ≤ ‖T‖ * RCLike.re ⟪T ψ, ψ⟫_𝕜 := by
  by_cases hM : ‖T‖ = 0
  · have hT0 : T = 0 := norm_eq_zero.mp hM
    simp [hT0]
  have hM_pos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hM)
  let M : ℝ := ‖T‖
  let z : H := (M : 𝕜) • ψ - T ψ
  have hsymm : ⟪T (T ψ), ψ⟫_𝕜 = ⟪T ψ, T ψ⟫_𝕜 :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT.isSelfAdjoint (T ψ) ψ
  have hz_nn : 0 ≤ RCLike.re ⟪T z, z⟫_𝕜 := hT.re_inner_nonneg_left z
  have hexp : RCLike.re ⟪T z, z⟫_𝕜 =
      M ^ 2 * RCLike.re ⟪T ψ, ψ⟫_𝕜 - 2 * M * ‖T ψ‖ ^ 2 + RCLike.re ⟪T (T ψ), T ψ⟫_𝕜 := by
    simp only [z, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, hsymm, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im,
      zero_mul, sub_zero]
    ring
  have hTT : RCLike.re ⟪T (T ψ), T ψ⟫_𝕜 ≤ M * ‖T ψ‖ ^ 2 := by
    calc RCLike.re ⟪T (T ψ), T ψ⟫_𝕜 ≤ ‖T (T ψ)‖ * ‖T ψ‖ :=
          (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ (M * ‖T ψ‖) * ‖T ψ‖ :=
          mul_le_mul_of_nonneg_right (T.le_opNorm (T ψ)) (norm_nonneg _)
      _ = M * ‖T ψ‖ ^ 2 := by ring
  have hprod : 0 ≤ M * (M * RCLike.re ⟪T ψ, ψ⟫_𝕜 - ‖T ψ‖ ^ 2) := by
    nlinarith [hz_nn, hexp, hTT]
  have hsub : 0 ≤ M * RCLike.re ⟪T ψ, ψ⟫_𝕜 - ‖T ψ‖ ^ 2 :=
    nonneg_of_mul_nonneg_right hprod hM_pos
  linarith

private theorem norm_frameEquiv_symm_le_of_lower {A B : ℝ}
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) {A' : ℝ} (hA' : 0 < A')
    (hlow : ∀ v : H, A' * ‖v‖ ^ 2 ≤ ∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ) :
    ‖(hf.frameEquiv.symm : H →L[𝕜] H)‖ ≤ A'⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hA'.le) fun v ↦ ?_
  change ‖hf.frameEquiv.symm v‖ ≤ A'⁻¹ * ‖v‖
  set y := hf.frameEquiv.symm v
  by_cases hy0 : y = 0
  · rw [hy0, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hA'.le) (norm_nonneg v)
  have hSy : hf.isMeasurableContinuousBesselWithBound.frameCLM y = v :=
    hf.frameCLM_frameEquiv_symm v
  have h1 : A' * ‖y‖ * ‖y‖ ≤ ‖v‖ * ‖y‖ := by
    calc A' * ‖y‖ * ‖y‖ = A' * ‖y‖ ^ 2 := by ring
      _ ≤ ∫ x, ‖⟪u x, y⟫_𝕜‖ ^ 2 ∂μ := hlow y
      _ = RCLike.re ⟪hf.isMeasurableContinuousBesselWithBound.frameCLM y, y⟫_𝕜 :=
          (hf.isMeasurableContinuousBesselWithBound.re_inner_frameCLM_self y).symm
      _ = RCLike.re ⟪v, y⟫_𝕜 := by rw [hSy]
      _ ≤ ‖v‖ * ‖y‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm v y)
  exact (le_inv_mul_iff₀ hA').mpr (le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hy0))

/-- Optimal frame bounds on a nontrivial Hilbert space: every measurable continuous `(A, B)`-frame
`u` is a measurable continuous `(‖S_u⁻¹‖⁻¹, ‖S_u‖)`-frame. -/
theorem IsMeasurableContinuousFrameWithBounds.frameWithBounds_optimal
    [Nontrivial H] {A B : ℝ} (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) :
    IsMeasurableContinuousFrameWithBounds 𝕜 u μ
      ‖(hf.frameEquiv.symm : H →L[𝕜] H)‖⁻¹
      ‖hf.isMeasurableContinuousBesselWithBound.frameCLM‖ := by
  let T : H →L[𝕜] H := hf.frameEquiv.symm
  have hT_ne : T ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    intro h0
    apply hv
    calc v = T (hf.frameEquiv v) := (hf.frameEquiv.symm_apply_apply v).symm
      _ = 0 := by simp [h0]
  have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT_ne
  have hlow : ∀ v : H, ‖T‖⁻¹ * ‖v‖ ^ 2 ≤ ∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ := fun v ↦ by
    have hcs := norm_apply_sq_le_of_isPositive hf.isPositive_frameEquiv_symm (hf.frameEquiv v)
    have hTe : T (hf.frameEquiv v) = v := hf.frameEquiv.symm_apply_apply v
    rw [hTe] at hcs
    have hre : RCLike.re ⟪v, hf.frameEquiv v⟫_𝕜 = ∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ := by
      rw [inner_re_symm, hf.frameEquiv_apply,
        hf.isMeasurableContinuousBesselWithBound.re_inner_frameCLM_self]
    rw [hre] at hcs
    exact (inv_mul_le_iff₀ hT_pos).mpr hcs
  have hS_bessel := hf.isMeasurableContinuousBesselWithBound.besselWithBound_opNorm_frameCLM
  have hAB : ‖T‖⁻¹ ≤ ‖hf.isMeasurableContinuousBesselWithBound.frameCLM‖ := by
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    exact le_of_mul_le_mul_right ((hlow v).trans (hS_bessel.integral_le v)) hv2
  exact isMeasurableContinuousFrameWithBounds_iff.mpr
    ⟨inv_pos.mpr hT_pos, hAB, hf.measurable, fun v ↦
      ⟨hf.integrable v, hlow v, hS_bessel.integral_le v⟩⟩

/-- Exact inverse frame-operator norm formula on a nontrivial Hilbert space:
`‖S_u⁻¹‖ = (sSup {A' : ℝ | 0 ≤ A' ∧ ∀ v : H, A' * ‖v‖ ^ 2 ≤ ∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ})⁻¹`. -/
theorem IsMeasurableContinuousFrameWithBounds.opNorm_frameEquiv_symm [Nontrivial H] {A B : ℝ}
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) :
    ‖(hf.frameEquiv.symm : H →L[𝕜] H)‖ =
      (sSup {A' : ℝ | 0 ≤ A' ∧ ∀ v : H, A' * ‖v‖ ^ 2 ≤ ∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ})⁻¹ := by
  let T : H →L[𝕜] H := hf.frameEquiv.symm
  have hopt := hf.frameWithBounds_optimal
  have hT_pos : 0 < ‖T‖ := inv_pos.mp hopt.lower_pos
  have hgreat : IsGreatest
      {A' : ℝ | 0 ≤ A' ∧ ∀ v : H, A' * ‖v‖ ^ 2 ≤ ∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ} ‖T‖⁻¹ := by
    refine ⟨⟨hopt.lower_pos.le, hopt.lower_le⟩, fun A' hA' ↦ ?_⟩
    rcases eq_or_lt_of_le hA'.1 with rfl | hA'_pos
    · exact inv_nonneg.mpr hT_pos.le
    · have hle : ‖T‖ ≤ A'⁻¹ := norm_frameEquiv_symm_le_of_lower hf hA'_pos hA'.2
      exact (le_inv_comm₀ hA'_pos hT_pos).mpr hle
  rw [hgreat.csSup_eq, inv_inv]

end OptimalBounds

/-! ### Canonical Dual Continuous Frame and Resolution of Identity -/

section CanonicalDual

variable {𝕜 H X : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace X] {u : X → H} {μ : Measure X}

/-- Canonical dual continuous frame `x ↦ S_u⁻¹ (u x)` associated to a measurable continuous
`(A, B)`-frame `u`. -/
def IsMeasurableContinuousFrameWithBounds.canonicalDual {A B : ℝ}
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) (x : X) : H :=
  hf.frameEquiv.symm (u x)

/-- Definitional equation for `IsMeasurableContinuousFrameWithBounds.canonicalDual`. -/
theorem IsMeasurableContinuousFrameWithBounds.canonicalDual_def {A B : ℝ}
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) :
    hf.canonicalDual = fun x ↦ hf.frameEquiv.symm (u x) := by
  funext x
  rw [canonicalDual]

/-- Pointwise evaluation of `IsMeasurableContinuousFrameWithBounds.canonicalDual`. -/
@[simp, grind =]
theorem IsMeasurableContinuousFrameWithBounds.canonicalDual_apply {A B : ℝ}
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) (x : X) :
    hf.canonicalDual x = hf.frameEquiv.symm (u x) := by
  rw [canonicalDual]

/-- Weak resolution of the identity via the canonical dual continuous frame:
`⟪v, w⟫_𝕜 = ∫ x, ⟪v, hf.canonicalDual x⟫_𝕜 * ⟪u x, w⟫_𝕜 ∂μ`. -/
theorem IsMeasurableContinuousFrameWithBounds.inner_eq_integral_canonicalDual {A B : ℝ}
    (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) (v w : H) :
    ⟪v, w⟫_𝕜 = ∫ x, ⟪v, hf.canonicalDual x⟫_𝕜 * ⟪u x, w⟫_𝕜 ∂μ := by
  have hsymm := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    hf.isSelfAdjoint_frameEquiv_symm
  have hS := hf.isMeasurableContinuousBesselWithBound.inner_frameCLM_left
    (hf.frameEquiv.symm v) w
  rw [hf.frameCLM_frameEquiv_symm, L2.inner_def] at hS
  have hae : (fun x ↦
      ⟪(hf.isMeasurableContinuousBesselWithBound.analysisCLM (hf.frameEquiv.symm v)) x,
        (hf.isMeasurableContinuousBesselWithBound.analysisCLM w) x⟫_𝕜) =ᵐ[μ]
      fun x ↦ ⟪v, hf.canonicalDual x⟫_𝕜 * ⟪u x, w⟫_𝕜 := by
    filter_upwards [hf.isMeasurableContinuousBesselWithBound.coeFn_analysisCLM
        (hf.frameEquiv.symm v),
      hf.isMeasurableContinuousBesselWithBound.coeFn_analysisCLM w] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, inner_conj_symm, mul_comm, hf.canonicalDual_apply]
    exact congrArg (· * ⟪u x, w⟫_𝕜) (hsymm v (u x))
  exact hS.trans (integral_congr_ae hae)

/-- The canonical dual family `S_u⁻¹ ∘ u` of a measurable continuous `(A, B)`-frame is a measurable
continuous `(B⁻¹, A⁻¹)`-frame. -/
theorem IsMeasurableContinuousFrameWithBounds.frameWithBounds_canonicalDual
    {A B : ℝ} (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) :
    IsMeasurableContinuousFrameWithBounds 𝕜 hf.canonicalDual μ B⁻¹ A⁻¹ := by
  let T : H →L[𝕜] H := hf.frameEquiv.symm
  have hsymm := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    hf.isSelfAdjoint_frameEquiv_symm
  have hinner : ∀ (v : H) (x : X), ⟪hf.canonicalDual x, v⟫_𝕜 = ⟪u x, T v⟫_𝕜 := fun v x ↦ by
    rw [hf.canonicalDual_apply]
    exact hsymm (u x) v
  have hB_pos : 0 < B := hf.upper_pos
  have hA_pos : 0 < A := hf.lower_pos
  have hBA : B⁻¹ ≤ A⁻¹ := inv_anti₀ hA_pos hf.le
  have hT_le : ‖T‖ ≤ A⁻¹ := hf.norm_frameEquiv_symm_le
  have hV_le : ‖hf.isMeasurableContinuousBesselWithBound.analysisCLM‖ ≤ √B :=
    hf.isMeasurableContinuousBesselWithBound.norm_analysisCLM_le
  let V := hf.isMeasurableContinuousBesselWithBound.analysisCLM
  refine isMeasurableContinuousFrameWithBounds_iff.mpr ⟨inv_pos.mpr hB_pos, hBA, fun v ↦ ?_,
    fun v ↦ ?_⟩
  · simp_rw [hinner v]
    exact hf.measurable (T v)
  · simp_rw [hinner v]
    have hSy : hf.isMeasurableContinuousBesselWithBound.frameCLM (T v) = v :=
      hf.frameCLM_frameEquiv_symm v
    have hlow : B⁻¹ * ‖v‖ ^ 2 ≤ ∫ x, ‖⟪u x, T v⟫_𝕜‖ ^ 2 ∂μ := by
      have hnorm : ‖v‖ ≤ √B * ‖V (T v)‖ := by
        calc ‖v‖ = ‖V.adjoint (V (T v))‖ := by
              rw [← hf.isMeasurableContinuousBesselWithBound.synthesisCLM_def,
                ← hf.isMeasurableContinuousBesselWithBound.frameCLM_apply, hSy]
          _ ≤ ‖V.adjoint‖ * ‖V (T v)‖ := V.adjoint.le_opNorm _
          _ = ‖V‖ * ‖V (T v)‖ := by rw [LinearIsometryEquiv.norm_map]
          _ ≤ √B * ‖V (T v)‖ := mul_le_mul_of_nonneg_right hV_le (norm_nonneg _)
      have hsq : ‖v‖ ^ 2 ≤ B * ∫ x, ‖⟪u x, T v⟫_𝕜‖ ^ 2 ∂μ := by
        calc ‖v‖ ^ 2 ≤ (√B * ‖V (T v)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hnorm 2
          _ = B * ‖V (T v)‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hB_pos.le]
          _ = B * ∫ x, ‖⟪u x, T v⟫_𝕜‖ ^ 2 ∂μ := by
              rw [hf.isMeasurableContinuousBesselWithBound.norm_analysisCLM_apply_sq]
      exact (inv_mul_le_iff₀ hB_pos).mpr hsq
    have hup : ∫ x, ‖⟪u x, T v⟫_𝕜‖ ^ 2 ∂μ ≤ A⁻¹ * ‖v‖ ^ 2 := by
      calc (∫ x, ‖⟪u x, T v⟫_𝕜‖ ^ 2 ∂μ)
          = RCLike.re ⟪hf.isMeasurableContinuousBesselWithBound.frameCLM (T v), T v⟫_𝕜 :=
            (hf.isMeasurableContinuousBesselWithBound.re_inner_frameCLM_self (T v)).symm
        _ = RCLike.re ⟪v, T v⟫_𝕜 := by rw [hSy]
        _ ≤ ‖v‖ * ‖T v‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm v (T v))
        _ ≤ ‖v‖ * (A⁻¹ * ‖v‖) :=
            mul_le_mul_of_nonneg_left
              ((T.le_opNorm v).trans (mul_le_mul_of_nonneg_right hT_le (norm_nonneg v)))
              (norm_nonneg v)
        _ = A⁻¹ * ‖v‖ ^ 2 := by ring
    exact ⟨hf.integrable (T v), hlow, hup⟩

/-- The canonical dual family of any measurable continuous `(A, B)`-frame is a measurable
continuous frame. -/
theorem IsMeasurableContinuousFrameWithBounds.frame_canonicalDual
    {A B : ℝ} (hf : IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B) :
    IsMeasurableContinuousFrame 𝕜 hf.canonicalDual μ :=
  hf.frameWithBounds_canonicalDual.isMeasurableContinuousFrame

end CanonicalDual

end PaperLib.InnerProductSpace

/-! ### Concrete Non-Vacuity and Sharpness Lemmas -/

namespace InnerProductSpace

open PaperLib.InnerProductSpace

section ConcreteWitnesses

/-- The continuous frame operator of `continuousParsevalUnit` is invertible on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem isUnit_frameCLM_continuousParsevalUnit :
    IsUnit
      (IsMeasurableContinuousParsevalFrame.isMeasurableContinuousBesselWithBound
        Examples.isMeasurableContinuousParsevalFrame_continuousParsevalUnit).frameCLM := by
  let hp := Examples.isMeasurableContinuousParsevalFrame_continuousParsevalUnit
  exact hp.isMeasurableContinuousBesselWithBound.isUnit_frameCLM_iff.mpr
    hp.isMeasurableContinuousFrame

/-- The continuous frame operator of `continuousParsevalUnit` has operator norm `1`. -/
theorem opNorm_frameCLM_continuousParsevalUnit :
    ‖(IsMeasurableContinuousParsevalFrame.isMeasurableContinuousBesselWithBound
        Examples.isMeasurableContinuousParsevalFrame_continuousParsevalUnit).frameCLM‖ = 1 := by
  rw [frameCLM_eq_id_of_isMeasurableContinuousParsevalFrame
    Examples.isMeasurableContinuousParsevalFrame_continuousParsevalUnit,
    ContinuousLinearMap.norm_id]

/-- The continuous frame operator of the degenerate rank-one family `rankOneUnit` is not
invertible on `EuclideanSpace ℂ (Fin 2)`. -/
theorem not_isUnit_frameCLM_rankOneUnit :
    ¬ IsUnit Examples.isMeasurableContinuousBesselWithBound_rankOneUnit.frameCLM := by
  rw [Examples.isMeasurableContinuousBesselWithBound_rankOneUnit.isUnit_frameCLM_iff]
  exact Examples.not_isMeasurableContinuousFrame_rankOneUnit

/-- Exact frame-operator norm `‖S‖ = 3 / 2` for `mercedesBenzFrame` under counting measure. -/
theorem opNorm_frameCLM_mercedesBenz_count :
    ‖(IsMeasurableContinuousTightFrameWithBound.isMeasurableContinuousBesselWithBound
        Examples.isMeasurableContinuousTightFrameWithBound_mercedesBenz_count).frameCLM‖ =
      3 / 2 := by
  let mb := Examples.isMeasurableContinuousTightFrameWithBound_mercedesBenz_count
  have hle : ‖mb.isMeasurableContinuousBesselWithBound.frameCLM‖ ≤ 3 / 2 :=
    mb.isMeasurableContinuousBesselWithBound.norm_frameCLM_le
  have hge : (3 / 2 : ℝ) ≤ ‖mb.isMeasurableContinuousBesselWithBound.frameCLM‖ := by
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    have hnorm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0
    have hint := mb.integral_eq e₀
    have hbnd :=
      mb.isMeasurableContinuousBesselWithBound.besselWithBound_opNorm_frameCLM.integral_le e₀
    rw [hint, hnorm, one_pow, mul_one, mul_one] at hbnd
    exact hbnd
  exact le_antisymm hle hge

/-- Sharp anisotropic frame witness on `EuclideanSpace ℂ (Fin 2)` with respect to `Measure.count`,
scaling basis vectors by `1` and `2` to attain distinct exact bounds `‖S‖ = 4` and
`‖S⁻¹‖ = 1`. -/
theorem opNorm_frameEquiv_symm_anisotropic_two :
    let u : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![EuclideanSpace.single 0 1, (2 : ℂ) • EuclideanSpace.single 1 1]
    ∃ hf : IsMeasurableContinuousFrameWithBounds ℂ u Measure.count 1 4,
      ‖hf.isMeasurableContinuousBesselWithBound.frameCLM‖ = 4 ∧
        ‖(hf.frameEquiv.symm : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ = 1 := by
  intro u
  have hint_eq (v : EuclideanSpace ℂ (Fin 2)) :
      (∫ i : Fin 2, ‖⟪u i, v⟫_ℂ‖ ^ 2 ∂Measure.count) = ‖v 0‖ ^ 2 + 4 * ‖v 1‖ ^ 2 := by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul, u,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, inner_smul_left,
      EuclideanSpace.inner_single_left, map_one, map_ofNat, one_mul, norm_mul,
      RCLike.norm_ofNat, mul_pow]
    ring
  have hnorm_sq (v : EuclideanSpace ℂ (Fin 2)) : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hf : IsMeasurableContinuousFrameWithBounds ℂ u Measure.count 1 4 := by
    refine isMeasurableContinuousFrameWithBounds_iff.mpr
      ⟨zero_lt_one, by norm_num, fun _ ↦ measurable_of_countable _, fun v ↦
        ⟨Integrable.of_finite, ?_, ?_⟩⟩
    · rw [hint_eq, hnorm_sq]; nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
    · rw [hint_eq, hnorm_sq]; nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
  refine ⟨hf, ?_, ?_⟩
  · have hle : ‖hf.isMeasurableContinuousBesselWithBound.frameCLM‖ ≤ 4 :=
      hf.isMeasurableContinuousBesselWithBound.norm_frameCLM_le
    have hge : 4 ≤ ‖hf.isMeasurableContinuousBesselWithBound.frameCLM‖ := by
      let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
      have hn : ‖e₁‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 1
      have h1 :=
        hf.isMeasurableContinuousBesselWithBound.besselWithBound_opNorm_frameCLM.integral_le e₁
      rw [hint_eq, hn, one_pow, mul_one] at h1
      have he1 : ‖e₁ 0‖ ^ 2 + 4 * ‖e₁ 1‖ ^ 2 = 4 := by simp [e₁]
      linarith
    exact le_antisymm hle hge
  · have hle : ‖(hf.frameEquiv.symm :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ ≤ 1 := by
      simpa using hf.norm_frameEquiv_symm_le
    have hopt := hf.frameWithBounds_optimal
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    have hn : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0
    have h0 := hopt.lower_le e₀
    have hint0 : (∫ i : Fin 2, ‖⟪u i, e₀⟫_ℂ‖ ^ 2 ∂Measure.count) = 1 := by
      rw [hint_eq]; simp [e₀]
    rw [hint0, hn, one_pow, mul_one] at h0
    have hpos : 0 < ‖(hf.frameEquiv.symm :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ :=
      inv_pos.mp hopt.lower_pos
    have hge : 1 ≤ ‖(hf.frameEquiv.symm :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ :=
      (inv_le_one₀ hpos).mp h0
    exact le_antisymm hle hge

end ConcreteWitnesses

end InnerProductSpace
