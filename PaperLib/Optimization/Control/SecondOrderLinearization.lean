module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosDef

/-!
# Pointwise Second-Order Linearization and Local Quadratic Fixed-Point Convergence

Pointwise second-order Taylor linearization (`Optimization.HasSecondOrderLinearization`), pointwise
local Lipschitz continuity (`Optimization.LocallyLipschitzAtPt`), their algebraic, bilinear, and
matrix/`EuclideanSpace` calculus on real normed spaces, and Banach fixed-point local quadratic
convergence for iteration operators with vanishing first-order linearization.

## Main declarations

- **Core predicates**: `Optimization.HasSecondOrderLinearization`,
  `Optimization.LocallyLipschitzAtPt`, `Optimization.hasSecondOrderLinearization_iff_isBigO`,
  `Optimization.locallyLipschitzAtPt_iff_isBigO`,
  `Optimization.HasSecondOrderLinearization.congr_of_eventuallyEq`,
  `Optimization.LocallyLipschitzAtPt.congr_of_eventuallyEq`.
- **Derivative identification and $C^1$/$C^2$ bridges**:
  `Optimization.HasSecondOrderLinearization.hasFDerivAt`,
  `Optimization.HasSecondOrderLinearization.fderiv_eq`,
  `Optimization.HasSecondOrderLinearization.unique`,
  `Optimization.HasSecondOrderLinearization.locallyLipschitzAtPt`,
  `Optimization.LocallyLipschitzAtPt.continuousAt`,
  `Optimization.hasSecondOrderLinearization_const`, `Optimization.locallyLipschitzAtPt_const`,
  `Optimization.ContinuousLinearMap.hasSecondOrderLinearization`,
  `Optimization.ContinuousLinearMap.locallyLipschitzAtPt`,
  `Optimization.ContDiffAt.locallyLipschitzAtPt`,
  `Optimization.ContDiffAt.hasSecondOrderLinearization`.
- **Algebraic, tuple, composition, and bilinear rules**:
  `Optimization.HasSecondOrderLinearization.add`, `Optimization.HasSecondOrderLinearization.sub`,
  `Optimization.HasSecondOrderLinearization.neg`, `Optimization.HasSecondOrderLinearization.smul`,
  `Optimization.HasSecondOrderLinearization.sum`, `Optimization.HasSecondOrderLinearization.prodMk`,
  `Optimization.HasSecondOrderLinearization.pi`, `Optimization.hasSecondOrderLinearization_pi_iff`,
  `Optimization.HasSecondOrderLinearization.comp`,
  `Optimization.ContinuousLinearMap.comp_hasSecondOrderLinearization`,
  `Optimization.LocallyLipschitzAtPt.add`, `Optimization.LocallyLipschitzAtPt.sub`,
  `Optimization.LocallyLipschitzAtPt.neg`, `Optimization.LocallyLipschitzAtPt.smul`,
  `Optimization.LocallyLipschitzAtPt.sum`, `Optimization.LocallyLipschitzAtPt.prodMk`,
  `Optimization.LocallyLipschitzAtPt.pi`, `Optimization.locallyLipschitzAtPt_pi_iff`,
  `Optimization.LocallyLipschitzAtPt.comp`,
  `Optimization.ContinuousLinearMap.hasSecondOrderLinearization_bilin_of_zero_right`,
  `Optimization.ContinuousLinearMap.hasSecondOrderLinearization_bilin`,
  `Optimization.ContinuousLinearMap.locallyLipschitzAtPt_bilin`.
- **Matrix and `EuclideanSpace` calculus, inversion, and positive definiteness**:
  `Optimization.matrixEntryCLM`, `Optimization.matrixOfCLM`, `Optimization.matrixTransposeCLM`,
  `Optimization.matrixMulRightCLM`, `Optimization.matrixMulLeftCLM`,
  `Optimization.matrixMulVecRightCLM`, `Optimization.matrixMulVecLeftCLM`,
  `Optimization.euclideanMatrixMulVecRightCLM`, `Optimization.euclideanMatrixMulVecLeftCLM`,
  `Optimization.locallyLipschitzAtPt_matrix_iff`,
  `Optimization.hasSecondOrderLinearization_matrix_iff`,
  `Optimization.HasSecondOrderLinearization.matrix`,
  `Optimization.LocallyLipschitzAtPt.matrix_transpose`,
  `Optimization.HasSecondOrderLinearization.matrix_transpose`,
  `Optimization.LocallyLipschitzAtPt.matrix_mul`,
  `Optimization.HasSecondOrderLinearization.matrix_mul`,
  `Optimization.HasSecondOrderLinearization.matrix_mul_of_zero_right`,
  `Optimization.LocallyLipschitzAtPt.matrix_mulVec`,
  `Optimization.HasSecondOrderLinearization.matrix_mulVec`,
  `Optimization.HasSecondOrderLinearization.matrix_mulVec_of_zero_right`,
  `Optimization.LocallyLipschitzAtPt.euclidean_matrix_mulVec`,
  `Optimization.HasSecondOrderLinearization.euclidean_matrix_mulVec`,
  `Optimization.HasSecondOrderLinearization.euclidean_matrix_mulVec_of_zero_right`,
  `Optimization.LocallyLipschitzAtPt.matrix_inv`,
  `Optimization.ContinuousAt.eventually_posDef`,
  `Optimization.LocallyLipschitzAtPt.eventually_posDef`.
- **Quadratic fixed-point convergence and witnesses**:
  `Optimization.HasSecondOrderLinearization.exists_quadratic_convergence_of_mem_nhds`,
  `Optimization.HasSecondOrderLinearization.exists_quadratic_convergence`,
  `Optimization.HasSecondOrderLinearization.exists_norm_sub_le_sq_on_compact`,
  `Optimization.hasSecondOrderLinearization_newton_quad_step`,
  `Optimization.exists_quadratic_convergence_newton_quad_step`,
  `Optimization.not_exists_quadratic_convergence_half_smul`,
  `Optimization.not_tendsto_neg_cube_iterate_one`.
-/

public section

namespace Optimization

open Filter Asymptotics
open scoped Topology Matrix

attribute [scoped instance]
  Matrix.seminormedAddCommGroup Matrix.normedAddCommGroup
  Matrix.normedSpace Matrix.isBoundedSMul Matrix.normSMulClass

/-! ### Pointwise second-order linearization and local Lipschitzness -/

section Defs

variable {E W : Type*} [NormedAddCommGroup E] [NormedAddCommGroup W]

/-- A map `A : E → W` is **locally Lipschitz at `uStar`** if there exist `r > 0` and `M ≥ 0` such
that `‖A u - A uStar‖ ≤ M * ‖u - uStar‖` for all `u` with `‖u - uStar‖ < r`. -/
def LocallyLipschitzAtPt (A : E → W) (uStar : E) : Prop :=
  ∃ r > 0, ∃ M ≥ 0, ∀ u : E, ‖u - uStar‖ < r → ‖A u - A uStar‖ ≤ M * ‖u - uStar‖

/-- Definitional unfolding of `Optimization.LocallyLipschitzAtPt`. -/
theorem locallyLipschitzAtPt_def (A : E → W) (uStar : E) :
    LocallyLipschitzAtPt A uStar =
      (∃ r > 0, ∃ M ≥ 0, ∀ u : E, ‖u - uStar‖ < r → ‖A u - A uStar‖ ≤ M * ‖u - uStar‖) := by
  unfold LocallyLipschitzAtPt; rfl

@[simp, grind =]
lemma locallyLipschitzAtPt_iff {A : E → W} {uStar : E} :
    LocallyLipschitzAtPt A uStar ↔
      ∃ r > 0, ∃ M ≥ 0, ∀ u : E, ‖u - uStar‖ < r → ‖A u - A uStar‖ ≤ M * ‖u - uStar‖ := by
  unfold LocallyLipschitzAtPt; rfl

/-- Asymptotic `IsBigO` characterization of `Optimization.LocallyLipschitzAtPt`. -/
theorem locallyLipschitzAtPt_iff_isBigO {A : E → W} {uStar : E} :
    LocallyLipschitzAtPt A uStar ↔
      (fun u ↦ A u - A uStar) =O[𝓝 uStar] (fun u ↦ u - uStar) := by
  constructor
  · rintro ⟨r, hr, M, -, hM⟩
    refine isBigO_iff.mpr ⟨M, ?_⟩
    filter_upwards [Metric.ball_mem_nhds uStar hr] with u hu; exact hM u (mem_ball_iff_norm.mp hu)
  · intro hO
    rcases isBigO_iff'.mp hO with ⟨M, hM_pos, hev⟩
    rcases Metric.eventually_nhds_iff_ball.mp hev with ⟨r, hr, hball⟩
    exact ⟨r, hr, M, hM_pos.le, fun u hu ↦ hball u (mem_ball_iff_norm.mpr hu)⟩

/-- `LocallyLipschitzAtPt` depends only on the germ of `A` at `𝓝 uStar`. -/
theorem LocallyLipschitzAtPt.congr_of_eventuallyEq {A A₁ : E → W} {uStar : E}
    (hA : LocallyLipschitzAtPt A uStar) (heq : A₁ =ᶠ[𝓝 uStar] A) :
    LocallyLipschitzAtPt A₁ uStar := by
  rw [locallyLipschitzAtPt_iff_isBigO] at hA ⊢
  refine hA.congr' ?_ EventuallyEq.rfl
  filter_upwards [heq] with u hu; rw [hu, heq.eq_of_nhds]

/-- Equivalence of `LocallyLipschitzAtPt` for maps that agree eventually near `uStar`. -/
theorem locallyLipschitzAtPt_congr_of_eventuallyEq {A₁ A₂ : E → W} {uStar : E}
    (heq : A₁ =ᶠ[𝓝 uStar] A₂) :
    LocallyLipschitzAtPt A₁ uStar ↔ LocallyLipschitzAtPt A₂ uStar :=
  ⟨fun h₁ ↦ h₁.congr_of_eventuallyEq heq.symm, fun h₂ ↦ h₂.congr_of_eventuallyEq heq⟩

/-- Every map that is locally Lipschitz at `uStar` is continuous at `uStar`. -/
theorem LocallyLipschitzAtPt.continuousAt {A : E → W} {uStar : E}
    (hA : LocallyLipschitzAtPt A uStar) : ContinuousAt A uStar := by
  rw [locallyLipschitzAtPt_iff_isBigO] at hA
  have hsub : Tendsto (fun u : E ↦ u - uStar) (𝓝 uStar) (𝓝 0) := by
    simpa [sub_self] using (tendsto_id (x := 𝓝 uStar)).sub (tendsto_const_nhds (x := uStar))
  simpa [ContinuousAt, sub_add_cancel] using
    (hA.trans_tendsto hsub).add (tendsto_const_nhds (x := A uStar))

/-- Every constant map is locally Lipschitz at `uStar`. -/
theorem locallyLipschitzAtPt_const (c : W) (uStar : E) :
    LocallyLipschitzAtPt (fun _ : E ↦ c) uStar := ⟨1, one_pos, 0, le_rfl, fun _ _ ↦ by simp⟩

end Defs

section SecondOrderDefs

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A continuous linear map `L : E →L[ℝ] W` is a **second-order linearization** of `h : E → W` at
`uStar` if there exist `r > 0` and `C ≥ 0` such that
`‖h u - h uStar - L (u - uStar)‖ ≤ C * ‖u - uStar‖ ^ 2` whenever `‖u - uStar‖ < r`. -/
def HasSecondOrderLinearization (h : E → W) (L : E →L[ℝ] W) (uStar : E) : Prop :=
  ∃ r > 0, ∃ C ≥ 0, ∀ u : E, ‖u - uStar‖ < r →
    ‖h u - h uStar - L (u - uStar)‖ ≤ C * ‖u - uStar‖ ^ 2

/-- Definitional unfolding of `Optimization.HasSecondOrderLinearization`. -/
theorem hasSecondOrderLinearization_def (h : E → W) (L : E →L[ℝ] W) (uStar : E) :
    HasSecondOrderLinearization h L uStar =
      (∃ r > 0, ∃ C ≥ 0, ∀ u : E, ‖u - uStar‖ < r →
        ‖h u - h uStar - L (u - uStar)‖ ≤ C * ‖u - uStar‖ ^ 2) := by
  unfold HasSecondOrderLinearization; rfl

@[simp, grind =]
lemma hasSecondOrderLinearization_iff {h : E → W} {L : E →L[ℝ] W} {uStar : E} :
    HasSecondOrderLinearization h L uStar ↔
      ∃ r > 0, ∃ C ≥ 0, ∀ u : E, ‖u - uStar‖ < r →
        ‖h u - h uStar - L (u - uStar)‖ ≤ C * ‖u - uStar‖ ^ 2 := by
  unfold HasSecondOrderLinearization; rfl

/-- Asymptotic `IsBigO` characterization of `Optimization.HasSecondOrderLinearization`. -/
theorem hasSecondOrderLinearization_iff_isBigO {h : E → W} {L : E →L[ℝ] W} {uStar : E} :
    HasSecondOrderLinearization h L uStar ↔
      (fun u ↦ h u - h uStar - L (u - uStar)) =O[𝓝 uStar] (fun u ↦ ‖u - uStar‖ ^ 2) := by
  constructor
  · rintro ⟨r, hr, C, -, hC⟩
    refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [Metric.ball_mem_nhds uStar hr] with u hu
    simpa [Real.norm_of_nonneg (sq_nonneg ‖u - uStar‖)] using hC u (mem_ball_iff_norm.mp hu)
  · intro hO
    rcases isBigO_iff'.mp hO with ⟨C, hC_pos, hev⟩
    rcases Metric.eventually_nhds_iff_ball.mp hev with ⟨r, hr, hball⟩
    refine ⟨r, hr, C, hC_pos.le, fun u hu ↦ ?_⟩
    simpa [Real.norm_of_nonneg (sq_nonneg ‖u - uStar‖)] using hball u (mem_ball_iff_norm.mpr hu)

/-- `HasSecondOrderLinearization` depends only on the germ of `h` at `𝓝 uStar`. -/
theorem HasSecondOrderLinearization.congr_of_eventuallyEq {h h₁ : E → W} {L : E →L[ℝ] W}
    {uStar : E} (hh : HasSecondOrderLinearization h L uStar) (heq : h₁ =ᶠ[𝓝 uStar] h) :
    HasSecondOrderLinearization h₁ L uStar := by
  rw [hasSecondOrderLinearization_iff_isBigO] at hh ⊢
  refine hh.congr' ?_ EventuallyEq.rfl
  filter_upwards [heq] with u hu; rw [hu, heq.eq_of_nhds]

/-- Equivalence of `HasSecondOrderLinearization` for maps agreeing eventually near `uStar`. -/
theorem hasSecondOrderLinearization_congr_of_eventuallyEq {h₁ h₂ : E → W} {L : E →L[ℝ] W}
    {uStar : E} (heq : h₁ =ᶠ[𝓝 uStar] h₂) :
    HasSecondOrderLinearization h₁ L uStar ↔ HasSecondOrderLinearization h₂ L uStar :=
  ⟨fun hh₁ ↦ hh₁.congr_of_eventuallyEq heq.symm, fun hh₂ ↦ hh₂.congr_of_eventuallyEq heq⟩

/-! ### Fréchet derivative identification, uniqueness, and $C^1$/$C^2$ regularity -/

/-- Any second-order linearization of `h` at `uStar` is the Fréchet derivative of `h` at `uStar`. -/
theorem HasSecondOrderLinearization.hasFDerivAt {h : E → W} {L : E →L[ℝ] W} {uStar : E}
    (hh : HasSecondOrderLinearization h L uStar) : HasFDerivAt h L uStar := by
  rw [hasFDerivAt_iff_isLittleO]
  rcases hh with ⟨r, hr, C, hC, hbound⟩
  refine isLittleO_iff.mpr fun ε hε ↦ ?_
  let δ := min r (ε / (C + 1))
  have hδ : 0 < δ := lt_min hr (div_pos hε (by positivity))
  filter_upwards [Metric.ball_mem_nhds uStar hδ] with u hu
  have hu_norm : ‖u - uStar‖ < δ := mem_ball_iff_norm.mp hu
  have hu_ε : (C + 1) * ‖u - uStar‖ ≤ ε :=
    (mul_le_mul_of_nonneg_left (hu_norm.le.trans (min_le_right _ _)) (by positivity)).trans_eq
      (mul_div_cancel₀ ε (by positivity))
  calc ‖h u - h uStar - L (u - uStar)‖
      ≤ C * ‖u - uStar‖ ^ 2 := hbound u (hu_norm.trans_le (min_le_left _ _))
    _ ≤ (C + 1) * ‖u - uStar‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = (C + 1) * ‖u - uStar‖ * ‖u - uStar‖ := by ring
    _ ≤ ε * ‖u - uStar‖ := mul_le_mul_of_nonneg_right hu_ε (norm_nonneg _)

/-- A map admitting a second-order linearization at `uStar` is Fréchet differentiable at `uStar`. -/
theorem HasSecondOrderLinearization.differentiableAt {h : E → W} {L : E →L[ℝ] W} {uStar : E}
    (hh : HasSecondOrderLinearization h L uStar) : DifferentiableAt ℝ h uStar :=
  hh.hasFDerivAt.differentiableAt

/-- If `L` is a second-order linearization of `h` at `uStar`, then `fderiv ℝ h uStar = L`. -/
theorem HasSecondOrderLinearization.fderiv_eq {h : E → W} {L : E →L[ℝ] W} {uStar : E}
    (hh : HasSecondOrderLinearization h L uStar) : fderiv ℝ h uStar = L := hh.hasFDerivAt.fderiv

/-- Uniqueness of the second-order linearization at a point. -/
theorem HasSecondOrderLinearization.unique {h : E → W} {L₁ L₂ : E →L[ℝ] W} {uStar : E}
    (h₁ : HasSecondOrderLinearization h L₁ uStar) (h₂ : HasSecondOrderLinearization h L₂ uStar) :
    L₁ = L₂ := h₁.hasFDerivAt.unique h₂.hasFDerivAt

/-- Any map admitting a second-order linearization at `uStar` is locally Lipschitz at `uStar`. -/
theorem HasSecondOrderLinearization.locallyLipschitzAtPt {h : E → W} {L : E →L[ℝ] W} {uStar : E}
    (hh : HasSecondOrderLinearization h L uStar) : LocallyLipschitzAtPt h uStar := by
  rcases hh with ⟨r, hr, C, hC, hbound⟩
  refine ⟨r, hr, ‖L‖ + C * r, by positivity, fun u hu ↦ ?_⟩
  calc ‖h u - h uStar‖
      = ‖L (u - uStar) + (h u - h uStar - L (u - uStar))‖ := by congr 1; abel
    _ ≤ ‖L (u - uStar)‖ + ‖h u - h uStar - L (u - uStar)‖ := norm_add_le _ _
    _ ≤ ‖L‖ * ‖u - uStar‖ + C * ‖u - uStar‖ ^ 2 := add_le_add (L.le_opNorm _) (hbound u hu)
    _ ≤ ‖L‖ * ‖u - uStar‖ + C * r * ‖u - uStar‖ := by
        rw [sq, ← mul_assoc]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hu.le hC) (norm_nonneg _))
    _ = (‖L‖ + C * r) * ‖u - uStar‖ := by ring

/-- Any map admitting a second-order linearization at `uStar` is continuous at `uStar`. -/
theorem HasSecondOrderLinearization.continuousAt {h : E → W} {L : E →L[ℝ] W} {uStar : E}
    (hh : HasSecondOrderLinearization h L uStar) : ContinuousAt h uStar :=
  hh.locallyLipschitzAtPt.continuousAt

/-- Every constant map has second-order linearization `0` at `uStar`. -/
theorem hasSecondOrderLinearization_const (c : W) (uStar : E) :
    HasSecondOrderLinearization (fun _ : E ↦ c) 0 uStar :=
  ⟨1, one_pos, 0, le_rfl, fun _ _ ↦ by simp⟩

/-- Every continuous linear map `L : E →L[ℝ] W` has itself as second-order linearization. -/
theorem ContinuousLinearMap.hasSecondOrderLinearization (L : E →L[ℝ] W) (uStar : E) :
    HasSecondOrderLinearization L L uStar := ⟨1, one_pos, 0, le_rfl, fun u _ ↦ by simp [← map_sub]⟩

/-- Every continuous linear map `L : E →L[ℝ] W` is locally Lipschitz at `uStar`. -/
theorem ContinuousLinearMap.locallyLipschitzAtPt (L : E →L[ℝ] W) (uStar : E) :
    LocallyLipschitzAtPt L uStar :=
  (ContinuousLinearMap.hasSecondOrderLinearization L uStar).locallyLipschitzAtPt

/-- The identity map on `E` has second-order linearization `ContinuousLinearMap.id ℝ E`. -/
theorem hasSecondOrderLinearization_id (uStar : E) :
    HasSecondOrderLinearization (id : E → E) (ContinuousLinearMap.id ℝ E) uStar :=
  ContinuousLinearMap.hasSecondOrderLinearization (ContinuousLinearMap.id ℝ E) uStar

/-- Every map Fréchet differentiable at `uStar` is locally Lipschitz at `uStar`. -/
theorem DifferentiableAt.locallyLipschitzAtPt {A : E → W} {uStar : E}
    (hA : DifferentiableAt ℝ A uStar) : LocallyLipschitzAtPt A uStar :=
  locallyLipschitzAtPt_iff_isBigO.mpr hA.isBigO_sub

/-- Every map that is $C^1$ at `uStar` (`ContDiffAt ℝ 1 A uStar`) is locally Lipschitz at
`uStar`. -/
theorem ContDiffAt.locallyLipschitzAtPt {A : E → W} {uStar : E}
    (hA : ContDiffAt ℝ 1 A uStar) : LocallyLipschitzAtPt A uStar :=
  DifferentiableAt.locallyLipschitzAtPt hA.differentiableAt_one

/-- Every map that is $C^2$ at `uStar` (`ContDiffAt ℝ 2 h uStar`) admits `fderiv ℝ h uStar` as a
second-order linearization at `uStar`. -/
theorem ContDiffAt.hasSecondOrderLinearization {h : E → W} {uStar : E}
    (hh : ContDiffAt ℝ 2 h uStar) : HasSecondOrderLinearization h (fderiv ℝ h uStar) uStar := by
  have hh' : ContDiffAt ℝ ((1 : ℕ) + 1) h uStar := hh
  rcases contDiffAt_succ_iff_hasFDerivAt.mp hh' with ⟨h', ⟨V, hV, hderiv⟩, hh'_c1⟩
  rcases Metric.mem_nhds_iff.mp hV with ⟨r₁, hr₁, hballV⟩
  rcases ContDiffAt.locallyLipschitzAtPt hh'_c1 with ⟨r₂, hr₂, C, hC, hlip⟩
  rw [(hderiv uStar (hballV (Metric.mem_ball_self hr₁))).fderiv]
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, C, hC, fun u hu ↦ ?_⟩
  have hseg_sub : segment ℝ uStar u ⊆ Metric.ball uStar (min r₁ r₂) :=
    (convex_ball uStar (min r₁ r₂)).segment_subset
      (Metric.mem_ball_self (lt_min hr₁ hr₂)) (mem_ball_iff_norm.mpr hu)
  let g : E → W := fun z ↦ h z - h' uStar (z - uStar)
  have hg_deriv : ∀ z ∈ segment ℝ uStar u,
      HasFDerivWithinAt g (h' z - h' uStar) (segment ℝ uStar u) z := fun z hz ↦ by
    have hzV : z ∈ V := hballV (Metric.ball_subset_ball (min_le_left _ _) (hseg_sub hz))
    have hL : HasFDerivAt (fun w ↦ h' uStar (w - uStar)) (h' uStar) z := by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
        (h' uStar).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const uStar)
    exact ((hderiv z hzV).sub hL).hasFDerivWithinAt
  have hg_bound : ∀ z ∈ segment ℝ uStar u, ‖h' z - h' uStar‖ ≤ C * ‖u - uStar‖ := by
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    have hzu : a • uStar + b • u - uStar = b • (u - uStar) := by
      calc a • uStar + b • u - uStar = a • uStar + b • u - (a + b) • uStar := by rw [hab, one_smul]
        _ = b • (u - uStar) := by rw [add_smul, smul_sub]; abel
    have hznorm : ‖a • uStar + b • u - uStar‖ ≤ ‖u - uStar‖ := by
      rw [hzu, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    exact (hlip _ (hznorm.trans_lt (hu.trans_le (min_le_right _ _)))).trans
      (mul_le_mul_of_nonneg_left hznorm hC)
  have hmvt := (convex_segment uStar u).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hg_deriv hg_bound (left_mem_segment ℝ uStar u) (right_mem_segment ℝ uStar u)
  have heq_g : g u - g uStar = h u - h uStar - h' uStar (u - uStar) := by
    simp only [g, sub_self, map_zero, sub_zero]; abel
  rwa [heq_g, mul_assoc, ← sq] at hmvt

/-- Variant of `ContDiffAt.hasSecondOrderLinearization` supplying a known Fréchet derivative `L`. -/
theorem ContDiffAt.hasSecondOrderLinearization_of_hasFDerivAt {h : E → W} {L : E →L[ℝ] W}
    {uStar : E} (hh : ContDiffAt ℝ 2 h uStar) (hL : HasFDerivAt h L uStar) :
    HasSecondOrderLinearization h L uStar :=
  hL.fderiv ▸ ContDiffAt.hasSecondOrderLinearization hh

end SecondOrderDefs

/-! ### Linear combinations, finite sums, products, `Pi` tuples, and compositions -/

section LipAlgebra

variable {E F W W₁ W₂ : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup W] [NormedAddCommGroup W₁] [NormedAddCommGroup W₂]

/-- Pointwise sum of two maps locally Lipschitz at `uStar`. -/
theorem LocallyLipschitzAtPt.add {A₁ A₂ : E → W} {uStar : E}
    (h₁ : LocallyLipschitzAtPt A₁ uStar) (h₂ : LocallyLipschitzAtPt A₂ uStar) :
    LocallyLipschitzAtPt (fun u ↦ A₁ u + A₂ u) uStar := by
  rw [locallyLipschitzAtPt_iff_isBigO] at h₁ h₂ ⊢
  exact (h₁.add h₂).congr' (Eventually.of_forall fun u ↦ by dsimp only [Pi.add_apply]; abel)
    EventuallyEq.rfl

/-- Pointwise negation of a map locally Lipschitz at `uStar`. -/
theorem LocallyLipschitzAtPt.neg {A : E → W} {uStar : E}
    (hA : LocallyLipschitzAtPt A uStar) : LocallyLipschitzAtPt (fun u ↦ -A u) uStar := by
  rw [locallyLipschitzAtPt_iff_isBigO] at hA ⊢
  exact hA.neg_left.congr' (Eventually.of_forall fun u ↦ by dsimp only [Pi.neg_apply]; abel)
    EventuallyEq.rfl

/-- Pointwise difference of two maps locally Lipschitz at `uStar`. -/
theorem LocallyLipschitzAtPt.sub {A₁ A₂ : E → W} {uStar : E}
    (h₁ : LocallyLipschitzAtPt A₁ uStar) (h₂ : LocallyLipschitzAtPt A₂ uStar) :
    LocallyLipschitzAtPt (fun u ↦ A₁ u - A₂ u) uStar := by
  rw [locallyLipschitzAtPt_iff_isBigO] at h₁ h₂ ⊢
  exact (h₁.sub h₂).congr' (Eventually.of_forall fun u ↦ by dsimp only [Pi.sub_apply]; abel)
    EventuallyEq.rfl

/-- Finite sum of maps locally Lipschitz at `uStar`. -/
theorem LocallyLipschitzAtPt.sum {ι : Type*} {s : Finset ι} {f : ι → E → W} {uStar : E}
    (hf : ∀ i ∈ s, LocallyLipschitzAtPt (f i) uStar) :
    LocallyLipschitzAtPt (fun u ↦ ∑ i ∈ s, f i u) uStar := by
  rw [locallyLipschitzAtPt_iff_isBigO]
  exact (IsBigO.sum fun i hi ↦ locallyLipschitzAtPt_iff_isBigO.mp (hf i hi)).congr'
    (Eventually.of_forall fun u ↦ by simp only [Finset.sum_apply, Finset.sum_sub_distrib])
    EventuallyEq.rfl

/-- Product pairing `(A₁, A₂) : E → W₁ × W₂` of maps locally Lipschitz at `uStar`. -/
theorem LocallyLipschitzAtPt.prodMk {A₁ : E → W₁} {A₂ : E → W₂} {uStar : E}
    (h₁ : LocallyLipschitzAtPt A₁ uStar) (h₂ : LocallyLipschitzAtPt A₂ uStar) :
    LocallyLipschitzAtPt (fun u ↦ (A₁ u, A₂ u)) uStar := by
  rw [locallyLipschitzAtPt_iff_isBigO] at h₁ h₂ ⊢; exact isBigO_prod_left.mpr ⟨h₁, h₂⟩

/-- Coordinatewise characterization of `LocallyLipschitzAtPt` into a finite `Pi` space. -/
theorem locallyLipschitzAtPt_pi_iff {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, NormedAddCommGroup (W i)] {f : E → ∀ i, W i} {uStar : E} :
    LocallyLipschitzAtPt f uStar ↔ ∀ i, LocallyLipschitzAtPt (fun u ↦ f u i) uStar := by
  rw [locallyLipschitzAtPt_iff_isBigO, isBigO_pi]
  exact forall_congr' fun _ ↦ locallyLipschitzAtPt_iff_isBigO.symm

/-- Finite `Pi` tuple of maps locally Lipschitz at `uStar`. -/
theorem LocallyLipschitzAtPt.pi {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, NormedAddCommGroup (W i)] {f : ∀ i, E → W i} {uStar : E}
    (hf : ∀ i, LocallyLipschitzAtPt (f i) uStar) :
    LocallyLipschitzAtPt (fun u i ↦ f i u) uStar := locallyLipschitzAtPt_pi_iff.mpr hf

/-- Composition `g ∘ h` of maps locally Lipschitz at `h uStar` and `uStar`. -/
theorem LocallyLipschitzAtPt.comp {g : F → W} {h : E → F} {uStar : E}
    (hg : LocallyLipschitzAtPt g (h uStar)) (hh : LocallyLipschitzAtPt h uStar) :
    LocallyLipschitzAtPt (g ∘ h) uStar := by
  rcases hg with ⟨rg, hrg, Mg, hMg, hboundg⟩
  rcases hh with ⟨rh, hrh, Mh, hMh, hboundh⟩
  refine ⟨min rh (rg / (Mh + 1)), lt_min hrh (div_pos hrg (by positivity)), Mg * Mh,
    by positivity, fun u hu ↦ ?_⟩
  have hurh : ‖u - uStar‖ < rh := hu.trans_le (min_le_left _ _)
  have hurg : ‖h u - h uStar‖ < rg := by
    calc ‖h u - h uStar‖ ≤ Mh * ‖u - uStar‖ := hboundh u hurh
      _ ≤ (Mh + 1) * ‖u - uStar‖ := by gcongr; linarith
      _ < (Mh + 1) * (rg / (Mh + 1)) :=
          mul_lt_mul_of_pos_left (hu.trans_le (min_le_right _ _)) (by positivity)
      _ = rg := mul_div_cancel₀ rg (by positivity)
  calc ‖g (h u) - g (h uStar)‖ ≤ Mg * ‖h u - h uStar‖ := hboundg (h u) hurg
    _ ≤ Mg * (Mh * ‖u - uStar‖) := mul_le_mul_of_nonneg_left (hboundh u hurh) hMg
    _ = Mg * Mh * ‖u - uStar‖ := by ring

end LipAlgebra

section LipSmul

variable {E W : Type*} [NormedAddCommGroup E] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Scalar multiplication of a map locally Lipschitz at `uStar`. -/
theorem LocallyLipschitzAtPt.smul (c : ℝ) {A : E → W} {uStar : E}
    (hA : LocallyLipschitzAtPt A uStar) : LocallyLipschitzAtPt (fun u ↦ c • A u) uStar := by
  rw [locallyLipschitzAtPt_iff_isBigO] at hA ⊢
  exact (hA.const_smul_left c).congr'
    (Eventually.of_forall fun u ↦ by simp only [Pi.smul_apply, smul_sub]) EventuallyEq.rfl

end LipSmul

section LinAlgebra

variable {E F W W₁ W₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
  [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]

/-- Pointwise sum of maps with second-order linearizations `L₁` and `L₂` at `uStar`. -/
theorem HasSecondOrderLinearization.add {h₁ h₂ : E → W} {L₁ L₂ : E →L[ℝ] W} {uStar : E}
    (hh₁ : HasSecondOrderLinearization h₁ L₁ uStar)
    (hh₂ : HasSecondOrderLinearization h₂ L₂ uStar) :
    HasSecondOrderLinearization (fun u ↦ h₁ u + h₂ u) (L₁ + L₂) uStar := by
  rw [hasSecondOrderLinearization_iff_isBigO] at hh₁ hh₂ ⊢
  exact (hh₁.add hh₂).congr'
    (Eventually.of_forall fun u ↦ by dsimp only [Pi.add_apply]; simp only [add_apply]; abel)
    EventuallyEq.rfl

/-- Pointwise negation of a map with second-order linearization `L` at `uStar`. -/
theorem HasSecondOrderLinearization.neg {h : E → W} {L : E →L[ℝ] W} {uStar : E}
    (hh : HasSecondOrderLinearization h L uStar) :
    HasSecondOrderLinearization (fun u ↦ -h u) (-L) uStar := by
  rw [hasSecondOrderLinearization_iff_isBigO] at hh ⊢
  exact hh.neg_left.congr'
    (Eventually.of_forall fun u ↦ by dsimp only [Pi.neg_apply]; simp only [neg_apply]; abel)
    EventuallyEq.rfl

/-- Pointwise difference of maps with second-order linearizations `L₁` and `L₂` at `uStar`. -/
theorem HasSecondOrderLinearization.sub {h₁ h₂ : E → W} {L₁ L₂ : E →L[ℝ] W} {uStar : E}
    (hh₁ : HasSecondOrderLinearization h₁ L₁ uStar)
    (hh₂ : HasSecondOrderLinearization h₂ L₂ uStar) :
    HasSecondOrderLinearization (fun u ↦ h₁ u - h₂ u) (L₁ - L₂) uStar := by
  rw [hasSecondOrderLinearization_iff_isBigO] at hh₁ hh₂ ⊢
  exact (hh₁.sub hh₂).congr'
    (Eventually.of_forall fun u ↦ by dsimp only [Pi.sub_apply]; simp only [sub_apply]; abel)
    EventuallyEq.rfl

/-- Scalar multiple `c • h` of a map with second-order linearization `L` at `uStar`. -/
theorem HasSecondOrderLinearization.smul (c : ℝ) {h : E → W} {L : E →L[ℝ] W} {uStar : E}
    (hh : HasSecondOrderLinearization h L uStar) :
    HasSecondOrderLinearization (fun u ↦ c • h u) (c • L) uStar := by
  rw [hasSecondOrderLinearization_iff_isBigO] at hh ⊢
  exact (hh.const_smul_left c).congr'
    (Eventually.of_forall fun u ↦ by simp only [Pi.smul_apply, smul_apply, smul_sub])
    EventuallyEq.rfl

/-- Finite sum of maps with second-order linearizations `L i` at `uStar`. -/
theorem HasSecondOrderLinearization.sum {ι : Type*} {s : Finset ι} {f : ι → E → W}
    {L : ι → E →L[ℝ] W} {uStar : E}
    (hf : ∀ i ∈ s, HasSecondOrderLinearization (f i) (L i) uStar) :
    HasSecondOrderLinearization (fun u ↦ ∑ i ∈ s, f i u) (∑ i ∈ s, L i) uStar := by
  rw [hasSecondOrderLinearization_iff_isBigO]
  exact (IsBigO.sum fun i hi ↦ hasSecondOrderLinearization_iff_isBigO.mp (hf i hi)).congr'
    (Eventually.of_forall fun u ↦ by
      simp only [FunLike.coe_sum, Finset.sum_apply, Finset.sum_sub_distrib])
    EventuallyEq.rfl

/-- Product pairing `(h₁, h₂) : E → W₁ × W₂` has second-order linearization `L₁.prod L₂`. -/
theorem HasSecondOrderLinearization.prodMk {h₁ : E → W₁} {h₂ : E → W₂}
    {L₁ : E →L[ℝ] W₁} {L₂ : E →L[ℝ] W₂} {uStar : E}
    (hh₁ : HasSecondOrderLinearization h₁ L₁ uStar)
    (hh₂ : HasSecondOrderLinearization h₂ L₂ uStar) :
    HasSecondOrderLinearization (fun u ↦ (h₁ u, h₂ u)) (L₁.prod L₂) uStar := by
  rw [hasSecondOrderLinearization_iff_isBigO] at hh₁ hh₂ ⊢; exact isBigO_prod_left.mpr ⟨hh₁, hh₂⟩

/-- Coordinatewise characterization of `HasSecondOrderLinearization` into a finite `Pi` space. -/
theorem hasSecondOrderLinearization_pi_iff {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    {f : E → ∀ i, W i} {L : E →L[ℝ] ∀ i, W i} {uStar : E} :
    HasSecondOrderLinearization f L uStar ↔
      ∀ i, HasSecondOrderLinearization (fun u ↦ f u i)
        ((ContinuousLinearMap.proj i).comp L) uStar := by
  rw [hasSecondOrderLinearization_iff_isBigO, isBigO_pi]
  refine forall_congr' fun i ↦ ?_
  rw [hasSecondOrderLinearization_iff_isBigO]; exact Iff.rfl

/-- Finite `Pi` tuple `fun u i ↦ f i u` has second-order linearization
`ContinuousLinearMap.pi L`. -/
theorem HasSecondOrderLinearization.pi {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    {f : ∀ i, E → W i} {L : ∀ i, E →L[ℝ] W i} {uStar : E}
    (hf : ∀ i, HasSecondOrderLinearization (f i) (L i) uStar) :
    HasSecondOrderLinearization (fun u i ↦ f i u) (ContinuousLinearMap.pi L) uStar := by
  rw [hasSecondOrderLinearization_pi_iff]
  exact fun i ↦ by simpa only [ContinuousLinearMap.proj_pi] using hf i

/-- Chain rule for second-order linearizations: if `h : E → F` has second-order linearization `Lh`
at `uStar` and `g : F → W` has second-order linearization `Lg` at `h uStar`, then `g ∘ h` has
second-order linearization `Lg.comp Lh` at `uStar`. -/
theorem HasSecondOrderLinearization.comp {g : F → W} {h : E → F}
    {Lg : F →L[ℝ] W} {Lh : E →L[ℝ] F} {uStar : E}
    (hg : HasSecondOrderLinearization g Lg (h uStar))
    (hh : HasSecondOrderLinearization h Lh uStar) :
    HasSecondOrderLinearization (g ∘ h) (Lg.comp Lh) uStar := by
  rcases hh.locallyLipschitzAtPt with ⟨rl, hrl, Mh, hMh, hliph⟩
  rcases hg with ⟨rg, hrg, Cg, hCg, hboundg⟩
  rcases hh with ⟨rh, hrh, Ch, hCh, hboundh⟩
  refine ⟨min (min rh rl) (rg / (Mh + 1)), lt_min (lt_min hrh hrl) (div_pos hrg (by positivity)),
    Cg * Mh ^ 2 + ‖Lg‖ * Ch, by positivity, fun u hu ↦ ?_⟩
  have hurh : ‖u - uStar‖ < rh := hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hurl : ‖u - uStar‖ < rl := hu.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hurg : ‖h u - h uStar‖ < rg := by
    calc ‖h u - h uStar‖ ≤ Mh * ‖u - uStar‖ := hliph u hurl
      _ ≤ (Mh + 1) * ‖u - uStar‖ := by gcongr; linarith
      _ < (Mh + 1) * (rg / (Mh + 1)) :=
          mul_lt_mul_of_pos_left (hu.trans_le (min_le_right _ _)) (by positivity)
      _ = rg := mul_div_cancel₀ rg (by positivity)
  have hsplit : g (h u) - g (h uStar) - (Lg.comp Lh) (u - uStar) =
      (g (h u) - g (h uStar) - Lg (h u - h uStar)) + Lg (h u - h uStar - Lh (u - uStar)) := by
    simp only [ContinuousLinearMap.comp_apply, map_sub]; abel
  calc ‖(g ∘ h) u - (g ∘ h) uStar - (Lg.comp Lh) (u - uStar)‖
      ≤ ‖g (h u) - g (h uStar) - Lg (h u - h uStar)‖ +
          ‖Lg (h u - h uStar - Lh (u - uStar))‖ := by
        dsimp only [Function.comp_apply]; rw [hsplit]; exact norm_add_le _ _
    _ ≤ Cg * ‖h u - h uStar‖ ^ 2 + ‖Lg‖ * ‖h u - h uStar - Lh (u - uStar)‖ :=
        add_le_add (hboundg (h u) hurg) (Lg.le_opNorm _)
    _ ≤ Cg * (Mh * ‖u - uStar‖) ^ 2 + ‖Lg‖ * (Ch * ‖u - uStar‖ ^ 2) := by
        gcongr
        · exact hliph u hurl
        · exact hboundh u hurh
    _ = (Cg * Mh ^ 2 + ‖Lg‖ * Ch) * ‖u - uStar‖ ^ 2 := by ring

/-- Post-composition with a continuous linear map `T : W₁ →L[ℝ] W₂` preserves second-order
linearizations. -/
theorem ContinuousLinearMap.comp_hasSecondOrderLinearization (T : W₁ →L[ℝ] W₂)
    {h : E → W₁} {L : E →L[ℝ] W₁} {uStar : E} (hh : HasSecondOrderLinearization h L uStar) :
    HasSecondOrderLinearization (fun u ↦ T (h u)) (T.comp L) uStar :=
  (ContinuousLinearMap.hasSecondOrderLinearization T (h uStar)).comp hh

end LinAlgebra

/-! ### Continuous bilinear products -/

section BilinearLip

variable {E W₁ W₂ W₃ : Type*} [NormedAddCommGroup E]
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
  [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
  [NormedAddCommGroup W₃] [NormedSpace ℝ W₃]

/-- Pointwise local Lipschitzness is preserved under continuous bilinear maps. -/
theorem ContinuousLinearMap.locallyLipschitzAtPt_bilin
    (B_map : W₁ →L[ℝ] W₂ →L[ℝ] W₃) {A : E → W₁} {B : E → W₂} {uStar : E}
    (hA : LocallyLipschitzAtPt A uStar) (hB : LocallyLipschitzAtPt B uStar) :
    LocallyLipschitzAtPt (fun u ↦ B_map (A u) (B u)) uStar := by
  rcases hA with ⟨rA, hrA, MA, hMA, hlipA⟩
  rcases hB with ⟨rB, hrB, MB, hMB, hlipB⟩
  let r := min rA rB
  refine ⟨r, lt_min hrA hrB, ‖B_map‖ * (MA * (‖B uStar‖ + MB * r) + ‖A uStar‖ * MB),
    by positivity, fun u hu ↦ ?_⟩
  have hurA : ‖u - uStar‖ < rA := hu.trans_le (min_le_left _ _)
  have hurB : ‖u - uStar‖ < rB := hu.trans_le (min_le_right _ _)
  have hBu : ‖B u‖ ≤ ‖B uStar‖ + MB * r := by
    calc ‖B u‖ ≤ ‖B uStar‖ + ‖B u - B uStar‖ := norm_le_insert' (B u) (B uStar)
      _ ≤ ‖B uStar‖ + MB * ‖u - uStar‖ := by gcongr; exact hlipB u hurB
      _ ≤ ‖B uStar‖ + MB * r := by gcongr
  have hsplit : B_map (A u) (B u) - B_map (A uStar) (B uStar) =
      B_map (A u - A uStar) (B u) + B_map (A uStar) (B u - B uStar) := by
    simp only [map_sub, sub_apply]; abel
  calc ‖B_map (A u) (B u) - B_map (A uStar) (B uStar)‖
      ≤ ‖B_map (A u - A uStar) (B u)‖ + ‖B_map (A uStar) (B u - B uStar)‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ ‖B_map‖ * ‖A u - A uStar‖ * ‖B u‖ + ‖B_map‖ * ‖A uStar‖ * ‖B u - B uStar‖ :=
        add_le_add (B_map.le_opNorm₂ _ _) (B_map.le_opNorm₂ _ _)
    _ ≤ ‖B_map‖ * (MA * ‖u - uStar‖) * (‖B uStar‖ + MB * r) +
          ‖B_map‖ * ‖A uStar‖ * (MB * ‖u - uStar‖) := by
        gcongr
        · exact hlipA u hurA
        · exact hlipB u hurB
    _ = ‖B_map‖ * (MA * (‖B uStar‖ + MB * r) + ‖A uStar‖ * MB) * ‖u - uStar‖ := by ring

/-- Pointwise scalar-vector product `f u • g u` preserves `LocallyLipschitzAtPt`. -/
theorem LocallyLipschitzAtPt.smul_fun {f : E → ℝ} {g : E → W₁} {uStar : E}
    (hf : LocallyLipschitzAtPt f uStar) (hg : LocallyLipschitzAtPt g uStar) :
    LocallyLipschitzAtPt (fun u ↦ f u • g u) uStar :=
  ContinuousLinearMap.locallyLipschitzAtPt_bilin (ContinuousLinearMap.lsmul ℝ ℝ) hf hg

end BilinearLip

section BilinearLin

variable {E W₁ W₂ W₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
  [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
  [NormedAddCommGroup W₃] [NormedSpace ℝ W₃]

/-- A continuous bilinear map applied to `A` (locally Lipschitz at `uStar`) and `B` (having
second-order linearization `LB` at `uStar` with `B uStar = 0`) has second-order linearization
`(B_map (A uStar)).comp LB` at `uStar`. -/
theorem ContinuousLinearMap.hasSecondOrderLinearization_bilin_of_zero_right
    (B_map : W₁ →L[ℝ] W₂ →L[ℝ] W₃) {A : E → W₁} {B : E → W₂} {LB : E →L[ℝ] W₂} {uStar : E}
    (hA : LocallyLipschitzAtPt A uStar) (hB : HasSecondOrderLinearization B LB uStar)
    (hB0 : B uStar = 0) :
    HasSecondOrderLinearization (fun u ↦ B_map (A u) (B u))
      ((B_map (A uStar)).comp LB) uStar := by
  rcases hA with ⟨rA, hrA, MA, hMA, hlipA⟩
  rcases hB.locallyLipschitzAtPt with ⟨rBl, hrBl, MB, hMB, hlipB⟩
  rcases hB with ⟨rB, hrB, CB, hCB, hboundB⟩
  refine ⟨min rA (min rBl rB), lt_min hrA (lt_min hrBl hrB),
    ‖B_map‖ * (MA * MB + ‖A uStar‖ * CB), by positivity, fun u hu ↦ ?_⟩
  have hurA : ‖u - uStar‖ < rA := hu.trans_le (min_le_left _ _)
  have hBu_norm : ‖B u‖ ≤ MB * ‖u - uStar‖ := by
    simpa [hB0] using hlipB u (hu.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hremB : ‖B u - LB (u - uStar)‖ ≤ CB * ‖u - uStar‖ ^ 2 := by
    simpa [hB0] using hboundB u (hu.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hsplit : B_map (A u) (B u) - B_map (A uStar) (B uStar) -
      ((B_map (A uStar)).comp LB) (u - uStar) =
      B_map (A u - A uStar) (B u) + B_map (A uStar) (B u - LB (u - uStar)) := by
    simp only [hB0, map_zero, sub_zero, ContinuousLinearMap.comp_apply, map_sub, sub_apply]; abel
  calc ‖B_map (A u) (B u) - B_map (A uStar) (B uStar) - ((B_map (A uStar)).comp LB) (u - uStar)‖
      ≤ ‖B_map (A u - A uStar) (B u)‖ + ‖B_map (A uStar) (B u - LB (u - uStar))‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ ‖B_map‖ * ‖A u - A uStar‖ * ‖B u‖ + ‖B_map‖ * ‖A uStar‖ * ‖B u - LB (u - uStar)‖ :=
        add_le_add (B_map.le_opNorm₂ _ _) (B_map.le_opNorm₂ _ _)
    _ ≤ ‖B_map‖ * (MA * ‖u - uStar‖) * (MB * ‖u - uStar‖) +
          ‖B_map‖ * ‖A uStar‖ * (CB * ‖u - uStar‖ ^ 2) := by gcongr; exact hlipA u hurA
    _ = ‖B_map‖ * (MA * MB + ‖A uStar‖ * CB) * ‖u - uStar‖ ^ 2 := by ring

/-- Symmetric left-vanishing bilinear rule when `A uStar = 0`, `A` has second-order linearization
`LA`, and `B` is locally Lipschitz at `uStar`. -/
theorem ContinuousLinearMap.hasSecondOrderLinearization_bilin_of_zero_left
    (B_map : W₁ →L[ℝ] W₂ →L[ℝ] W₃) {A : E → W₁} {B : E → W₂} {LA : E →L[ℝ] W₁} {uStar : E}
    (hA : HasSecondOrderLinearization A LA uStar) (hB : LocallyLipschitzAtPt B uStar)
    (hA0 : A uStar = 0) :
    HasSecondOrderLinearization (fun u ↦ B_map (A u) (B u))
      ((B_map.flip (B uStar)).comp LA) uStar :=
  ContinuousLinearMap.hasSecondOrderLinearization_bilin_of_zero_right B_map.flip hB hA hA0

/-- Leibniz rule for second-order linearizations under a continuous bilinear map `B_map`. -/
theorem ContinuousLinearMap.hasSecondOrderLinearization_bilin
    (B_map : W₁ →L[ℝ] W₂ →L[ℝ] W₃) {A : E → W₁} {B : E → W₂}
    {LA : E →L[ℝ] W₁} {LB : E →L[ℝ] W₂} {uStar : E}
    (hA : HasSecondOrderLinearization A LA uStar)
    (hB : HasSecondOrderLinearization B LB uStar) :
    HasSecondOrderLinearization (fun u ↦ B_map (A u) (B u))
      ((B_map.flip (B uStar)).comp LA + (B_map (A uStar)).comp LB) uStar := by
  have hB_sub : HasSecondOrderLinearization (fun u ↦ B u - B uStar) LB uStar := by
    have h := hB.sub (hasSecondOrderLinearization_const (B uStar) uStar); rwa [sub_zero] at h
  have h1 := ContinuousLinearMap.hasSecondOrderLinearization_bilin_of_zero_right B_map
    hA.locallyLipschitzAtPt hB_sub (sub_self _)
  have h2 := ContinuousLinearMap.comp_hasSecondOrderLinearization (B_map.flip (B uStar)) hA
  exact (h2.add h1).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
    simp only [ContinuousLinearMap.flip_apply, map_sub, add_sub_cancel])

/-- Pointwise scalar-vector product `f u • g u` satisfies the Leibniz second-order linearization
rule `Lf.smulRight (g uStar) + f uStar • Lg`. -/
theorem HasSecondOrderLinearization.smul_fun {f : E → ℝ} {g : E → W₁}
    {Lf : E →L[ℝ] ℝ} {Lg : E →L[ℝ] W₁} {uStar : E}
    (hf : HasSecondOrderLinearization f Lf uStar)
    (hg : HasSecondOrderLinearization g Lg uStar) :
    HasSecondOrderLinearization (fun u ↦ f u • g u)
      (Lf.smulRight (g uStar) + f uStar • Lg) uStar := by
  have h := ContinuousLinearMap.hasSecondOrderLinearization_bilin
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] W₁ →L[ℝ] W₁) hf hg
  have heq : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] W₁ →L[ℝ] W₁).flip (g uStar) ∘SL Lf +
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] W₁ →L[ℝ] W₁) (f uStar) ∘SL Lg =
      Lf.smulRight (g uStar) + f uStar • Lg := by ext w; simp
  rwa [heq] at h

end BilinearLin

/-! ### Matrix and `EuclideanSpace` calculus, matrix inversion, and openness of `Matrix.PosDef` -/

section MatrixCLM

/-- Matrix `(i, j)`-entry evaluation as a continuous linear functional. -/
noncomputable def matrixEntryCLM (m n : Type*) (i : m) (j : n) : Matrix m n ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ (n → ℝ)) i)

/-- Definitional characterization of `Optimization.matrixEntryCLM`. -/
theorem matrixEntryCLM_def (m n : Type*) (i : m) (j : n) :
    matrixEntryCLM m n i j =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ (n → ℝ)) i) := by
  unfold matrixEntryCLM; rfl

@[simp, grind =]
lemma matrixEntryCLM_apply {m n : Type*} (i : m) (j : n) (M : Matrix m n ℝ) :
    matrixEntryCLM m n i j M = M i j := by unfold matrixEntryCLM; rfl

/-- Assemble a continuous linear map into `Matrix m n ℝ` from entrywise continuous linear maps. -/
def matrixOfCLM {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (m n : Type*) (LA : m → n → E →L[ℝ] ℝ) : E →L[ℝ] Matrix m n ℝ :=
  ContinuousLinearMap.pi (φ := fun _ : m ↦ (n → ℝ)) fun i ↦
    ContinuousLinearMap.pi (φ := fun _ : n ↦ ℝ) (LA i)

/-- Definitional characterization of `Optimization.matrixOfCLM`. -/
theorem matrixOfCLM_def {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (m n : Type*) (LA : m → n → E →L[ℝ] ℝ) :
    matrixOfCLM m n LA =
      ContinuousLinearMap.pi (φ := fun _ : m ↦ (n → ℝ)) fun i ↦
        ContinuousLinearMap.pi (φ := fun _ : n ↦ ℝ) (LA i) := by unfold matrixOfCLM; rfl

@[simp, grind =]
lemma matrixOfCLM_apply {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {m n : Type*} (LA : m → n → E →L[ℝ] ℝ) (w : E) (i : m) (j : n) :
    matrixOfCLM m n LA w i j = LA i j w := by unfold matrixOfCLM; rfl

/-- Matrix transpose `(·)ᵀ` as a continuous linear map. -/
noncomputable def matrixTransposeCLM (m n : Type*) : Matrix m n ℝ →L[ℝ] Matrix n m ℝ :=
  matrixOfCLM n m fun i j ↦ matrixEntryCLM m n j i

/-- Definitional characterization of `Optimization.matrixTransposeCLM`. -/
theorem matrixTransposeCLM_def (m n : Type*) :
    matrixTransposeCLM m n = matrixOfCLM n m fun i j ↦ matrixEntryCLM m n j i := by
  unfold matrixTransposeCLM; rfl

@[simp, grind =]
lemma matrixTransposeCLM_apply {m n : Type*} (M : Matrix m n ℝ) :
    matrixTransposeCLM m n M = Mᵀ := by ext i j; rfl

/-- Left matrix multiplication `B ↦ A₀ * B` as a continuous linear map. -/
noncomputable def matrixMulRightCLM {l m : Type*} (n : Type*) [Fintype m]
    (A₀ : Matrix l m ℝ) : Matrix m n ℝ →L[ℝ] Matrix l n ℝ :=
  matrixOfCLM l n fun i k ↦ ∑ j : m, A₀ i j • matrixEntryCLM m n j k

/-- Definitional characterization of `Optimization.matrixMulRightCLM`. -/
theorem matrixMulRightCLM_def {l m : Type*} (n : Type*) [Fintype m] (A₀ : Matrix l m ℝ) :
    matrixMulRightCLM n A₀ =
      matrixOfCLM l n fun i k ↦ ∑ j : m, A₀ i j • matrixEntryCLM m n j k := by
  unfold matrixMulRightCLM; rfl

@[simp, grind =]
lemma matrixMulRightCLM_apply {l m n : Type*} [Fintype m]
    (A₀ : Matrix l m ℝ) (B : Matrix m n ℝ) :
    matrixMulRightCLM n A₀ B = A₀ * B := by ext i k; simp [matrixMulRightCLM_def, Matrix.mul_apply]

/-- Right matrix multiplication `A ↦ A * B₀` as a continuous linear map. -/
noncomputable def matrixMulLeftCLM (l : Type*) {m n : Type*} [Fintype m]
    (B₀ : Matrix m n ℝ) : Matrix l m ℝ →L[ℝ] Matrix l n ℝ :=
  matrixOfCLM l n fun i k ↦ ∑ j : m, B₀ j k • matrixEntryCLM l m i j

/-- Definitional characterization of `Optimization.matrixMulLeftCLM`. -/
theorem matrixMulLeftCLM_def (l : Type*) {m n : Type*} [Fintype m] (B₀ : Matrix m n ℝ) :
    matrixMulLeftCLM l B₀ =
      matrixOfCLM l n fun i k ↦ ∑ j : m, B₀ j k • matrixEntryCLM l m i j := by
  unfold matrixMulLeftCLM; rfl

@[simp, grind =]
lemma matrixMulLeftCLM_apply {l m n : Type*} [Fintype m]
    (B₀ : Matrix m n ℝ) (A : Matrix l m ℝ) :
    matrixMulLeftCLM l B₀ A = A * B₀ := by
  ext i k; simp [matrixMulLeftCLM_def, Matrix.mul_apply, mul_comm]

/-- Left matrix-vector multiplication `v ↦ A₀ *ᵥ v` as a continuous linear map. -/
noncomputable def matrixMulVecRightCLM {m n : Type*} [Fintype n]
    (A₀ : Matrix m n ℝ) : (n → ℝ) →L[ℝ] (m → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ∑ j : n, A₀ i j • ContinuousLinearMap.proj j

/-- Definitional characterization of `Optimization.matrixMulVecRightCLM`. -/
theorem matrixMulVecRightCLM_def {m n : Type*} [Fintype n] (A₀ : Matrix m n ℝ) :
    matrixMulVecRightCLM A₀ =
      ContinuousLinearMap.pi fun i ↦ ∑ j : n, A₀ i j • ContinuousLinearMap.proj j := by
  unfold matrixMulVecRightCLM; rfl

@[simp, grind =]
lemma matrixMulVecRightCLM_apply {m n : Type*} [Fintype n]
    (A₀ : Matrix m n ℝ) (v : n → ℝ) : matrixMulVecRightCLM A₀ v = A₀ *ᵥ v := by
  ext i; simp [matrixMulVecRightCLM_def, Matrix.mulVec, dotProduct]

/-- Right matrix-vector evaluation `A ↦ A *ᵥ v₀` as a continuous linear map. -/
noncomputable def matrixMulVecLeftCLM (m : Type*) {n : Type*} [Fintype n]
    (v₀ : n → ℝ) : Matrix m n ℝ →L[ℝ] (m → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ∑ j : n, v₀ j • matrixEntryCLM m n i j

/-- Definitional characterization of `Optimization.matrixMulVecLeftCLM`. -/
theorem matrixMulVecLeftCLM_def (m : Type*) {n : Type*} [Fintype n] (v₀ : n → ℝ) :
    matrixMulVecLeftCLM m v₀ =
      ContinuousLinearMap.pi fun i ↦ ∑ j : n, v₀ j • matrixEntryCLM m n i j := by
  unfold matrixMulVecLeftCLM; rfl

@[simp, grind =]
lemma matrixMulVecLeftCLM_apply {m n : Type*} [Fintype n]
    (v₀ : n → ℝ) (A : Matrix m n ℝ) : matrixMulVecLeftCLM m v₀ A = A *ᵥ v₀ := by
  ext i; simp [matrixMulVecLeftCLM_def, Matrix.mulVec, dotProduct, mul_comm]

/-- Left `EuclideanSpace` matrix-vector multiplication `v ↦ WithLp.toLp 2 (A₀ *ᵥ v.ofLp)` as a
continuous linear map. -/
noncomputable def euclideanMatrixMulVecRightCLM {m n : Type*} [Fintype n]
    (A₀ : Matrix m n ℝ) : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : m ↦ ℝ)).symm.toContinuousLinearMap.comp
    (matrixMulVecRightCLM A₀)).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)).toContinuousLinearMap

/-- Definitional characterization of `Optimization.euclideanMatrixMulVecRightCLM`. -/
theorem euclideanMatrixMulVecRightCLM_def {m n : Type*} [Fintype n]
    (A₀ : Matrix m n ℝ) :
    euclideanMatrixMulVecRightCLM A₀ =
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : m ↦ ℝ)).symm.toContinuousLinearMap.comp
        (matrixMulVecRightCLM A₀)).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)).toContinuousLinearMap := by
  unfold euclideanMatrixMulVecRightCLM; rfl

@[simp, grind =]
lemma euclideanMatrixMulVecRightCLM_apply {m n : Type*} [Fintype n]
    (A₀ : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    euclideanMatrixMulVecRightCLM A₀ v = WithLp.toLp 2 (A₀ *ᵥ v.ofLp) := by
  ext i; simp [euclideanMatrixMulVecRightCLM_def, PiLp.coe_continuousLinearEquiv]

/-- Right `EuclideanSpace` matrix-vector evaluation `A ↦ WithLp.toLp 2 (A *ᵥ v₀.ofLp)` as a
continuous linear map. -/
noncomputable def euclideanMatrixMulVecLeftCLM (m : Type*) {n : Type*} [Fintype n]
    (v₀ : EuclideanSpace ℝ n) : Matrix m n ℝ →L[ℝ] EuclideanSpace ℝ m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : m ↦ ℝ)).symm.toContinuousLinearMap.comp
    (matrixMulVecLeftCLM m v₀.ofLp)

/-- Definitional characterization of `Optimization.euclideanMatrixMulVecLeftCLM`. -/
theorem euclideanMatrixMulVecLeftCLM_def (m : Type*) {n : Type*} [Fintype n]
    (v₀ : EuclideanSpace ℝ n) :
    euclideanMatrixMulVecLeftCLM m v₀ =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : m ↦ ℝ)).symm.toContinuousLinearMap.comp
        (matrixMulVecLeftCLM m v₀.ofLp) := by
  unfold euclideanMatrixMulVecLeftCLM; rfl

@[simp, grind =]
lemma euclideanMatrixMulVecLeftCLM_apply {m n : Type*} [Fintype n]
    (v₀ : EuclideanSpace ℝ n) (A : Matrix m n ℝ) :
    euclideanMatrixMulVecLeftCLM m v₀ A = WithLp.toLp 2 (A *ᵥ v₀.ofLp) := by
  ext i; simp [euclideanMatrixMulVecLeftCLM_def]

end MatrixCLM

section MatrixLip

variable {E : Type*} [NormedAddCommGroup E]

/-- Entrywise characterization of `LocallyLipschitzAtPt` for matrix-valued maps under the
elementwise supremum (`Pi`-of-`Pi`) norm. -/
theorem locallyLipschitzAtPt_matrix_iff {m n : Type*} [Fintype m] [Fintype n]
    {A : E → Matrix m n ℝ} {uStar : E} :
    LocallyLipschitzAtPt A uStar ↔ ∀ i j, LocallyLipschitzAtPt (fun u ↦ A u i j) uStar := by
  have hnorm : LocallyLipschitzAtPt A uStar ↔
      LocallyLipschitzAtPt (fun u (i : m) (j : n) ↦ A u i j) uStar := Iff.rfl
  rw [hnorm, locallyLipschitzAtPt_pi_iff]; exact forall_congr' fun _ ↦ locallyLipschitzAtPt_pi_iff

/-- Matrix transpose preserves `LocallyLipschitzAtPt`. -/
theorem LocallyLipschitzAtPt.matrix_transpose {m n : Type*} [Fintype m] [Fintype n]
    {A : E → Matrix m n ℝ} {uStar : E} (hA : LocallyLipschitzAtPt A uStar) :
    LocallyLipschitzAtPt (fun u ↦ (A u)ᵀ) uStar :=
  locallyLipschitzAtPt_matrix_iff.mpr fun i j ↦ (locallyLipschitzAtPt_matrix_iff.mp hA) j i

private lemma locallyLipschitzAtPt_real_mul {f g : E → ℝ} {uStar : E}
    (hf : LocallyLipschitzAtPt f uStar) (hg : LocallyLipschitzAtPt g uStar) :
    LocallyLipschitzAtPt (fun u ↦ f u * g u) uStar :=
  ContinuousLinearMap.locallyLipschitzAtPt_bilin (ContinuousLinearMap.mul ℝ ℝ) hf hg

private lemma locallyLipschitzAtPt_real_prod {ι : Type*} {s : Finset ι} {f : ι → E → ℝ}
    {uStar : E} (hf : ∀ i ∈ s, LocallyLipschitzAtPt (f i) uStar) :
    LocallyLipschitzAtPt (fun u ↦ ∏ i ∈ s, f i u) uStar := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using locallyLipschitzAtPt_const (1 : ℝ) uStar
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact locallyLipschitzAtPt_real_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma locallyLipschitzAtPt_real_inv {f : E → ℝ} {uStar : E}
    (hf : LocallyLipschitzAtPt f uStar) (h0 : f uStar ≠ 0) :
    (∃ r > 0, ∀ u, ‖u - uStar‖ < r → f u ≠ 0) ∧
      LocallyLipschitzAtPt (fun u ↦ (f u)⁻¹) uStar := by
  rcases hf with ⟨rf, hrf, M, hM, hlip⟩
  have ha : 0 < |f uStar| := abs_pos.mpr h0
  let r := min rf (|f uStar| / (2 * (M + 1)))
  have hr : 0 < r := lt_min hrf (div_pos ha (by positivity))
  have hlower : ∀ u, ‖u - uStar‖ < r → |f uStar| / 2 ≤ |f u| := fun u hu ↦ by
    have hdiff : |f u - f uStar| < |f uStar| / 2 := by
      calc |f u - f uStar|
          ≤ M * ‖u - uStar‖ := by
            simpa [Real.norm_eq_abs] using hlip u (hu.trans_le (min_le_left _ _))
        _ ≤ (M + 1) * ‖u - uStar‖ := by gcongr; linarith
        _ < (M + 1) * (|f uStar| / (2 * (M + 1))) :=
            mul_lt_mul_of_pos_left (hu.trans_le (min_le_right _ _)) (by positivity)
        _ = |f uStar| / 2 := by field_simp
    have htri : |f uStar| - |f u| ≤ |f u - f uStar| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub (f uStar) (f u)
    linarith
  have hne : ∀ u, ‖u - uStar‖ < r → f u ≠ 0 := fun u hu hfu ↦ by
    have := hlower u hu; simp [hfu] at this; linarith
  refine ⟨⟨r, hr, hne⟩, r, hr, 2 * M / |f uStar| ^ 2, by positivity, fun u hu ↦ ?_⟩
  have hfu0 : f u ≠ 0 := hne u hu
  have hprod : |f uStar| ^ 2 / 2 ≤ |f u| * |f uStar| := by
    calc |f uStar| ^ 2 / 2 = (|f uStar| / 2) * |f uStar| := by ring
      _ ≤ |f u| * |f uStar| := mul_le_mul_of_nonneg_right (hlower u hu) ha.le
  rw [Real.norm_eq_abs, inv_sub_inv hfu0 h0, abs_div, abs_mul, abs_sub_comm]
  calc |f u - f uStar| / (|f u| * |f uStar|)
      ≤ |f u - f uStar| / (|f uStar| ^ 2 / 2) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hprod
    _ = 2 / |f uStar| ^ 2 * |f u - f uStar| := by ring
    _ ≤ 2 / |f uStar| ^ 2 * (M * ‖u - uStar‖) := by
        gcongr; simpa [Real.norm_eq_abs] using hlip u (hu.trans_le (min_le_left _ _))
    _ = 2 * M / |f uStar| ^ 2 * ‖u - uStar‖ := by ring

/-- Matrix multiplication preserves `LocallyLipschitzAtPt`. -/
theorem LocallyLipschitzAtPt.matrix_mul {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    {A : E → Matrix l m ℝ} {B : E → Matrix m n ℝ} {uStar : E}
    (hA : LocallyLipschitzAtPt A uStar) (hB : LocallyLipschitzAtPt B uStar) :
    LocallyLipschitzAtPt (fun u ↦ A u * B u) uStar :=
  locallyLipschitzAtPt_matrix_iff.mpr fun i k ↦ LocallyLipschitzAtPt.sum fun j _ ↦
    locallyLipschitzAtPt_real_mul ((locallyLipschitzAtPt_matrix_iff.mp hA) i j)
      ((locallyLipschitzAtPt_matrix_iff.mp hB) j k)

/-- Matrix-vector multiplication `(A u *ᵥ v u)` preserves `LocallyLipschitzAtPt`. -/
theorem LocallyLipschitzAtPt.matrix_mulVec {m n : Type*} [Fintype m] [Fintype n]
    {A : E → Matrix m n ℝ} {v : E → n → ℝ} {uStar : E}
    (hA : LocallyLipschitzAtPt A uStar) (hv : LocallyLipschitzAtPt v uStar) :
    LocallyLipschitzAtPt (fun u ↦ A u *ᵥ v u) uStar :=
  locallyLipschitzAtPt_pi_iff.mpr fun i ↦ LocallyLipschitzAtPt.sum fun j _ ↦
    locallyLipschitzAtPt_real_mul ((locallyLipschitzAtPt_matrix_iff.mp hA) i j)
      ((locallyLipschitzAtPt_pi_iff.mp hv) j)

/-- Matrix-vector multiplication `WithLp.toLp 2 (A u *ᵥ (v u).ofLp)` on `EuclideanSpace` preserves
`LocallyLipschitzAtPt`. -/
theorem LocallyLipschitzAtPt.euclidean_matrix_mulVec {m n : Type*} [Fintype m] [Fintype n]
    {A : E → Matrix m n ℝ} {v : E → EuclideanSpace ℝ n} {uStar : E}
    (hA : LocallyLipschitzAtPt A uStar) (hv : LocallyLipschitzAtPt v uStar) :
    LocallyLipschitzAtPt (fun u ↦ WithLp.toLp 2 (A u *ᵥ (v u).ofLp)) uStar := by
  let e_n : EuclideanSpace ℝ n →L[ℝ] (n → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)).toContinuousLinearMap
  let e_m : (m → ℝ) →L[ℝ] EuclideanSpace ℝ m :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : m ↦ ℝ)).symm.toContinuousLinearMap
  exact (ContinuousLinearMap.locallyLipschitzAtPt e_m _).comp
    (hA.matrix_mulVec ((ContinuousLinearMap.locallyLipschitzAtPt e_n (v uStar)).comp hv))

/-- Matrix determinant preserves `LocallyLipschitzAtPt`. -/
theorem LocallyLipschitzAtPt.matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : E → Matrix ι ι ℝ} {uStar : E} (hA : LocallyLipschitzAtPt A uStar) :
    LocallyLipschitzAtPt (fun u ↦ (A u).det) uStar := by
  have h_eq : (fun u ↦ (A u).det) = fun u ↦
      ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) • ∏ i : ι, A u (σ i) i := by
    ext u; simp [Matrix.det_apply']
  rw [h_eq]
  exact LocallyLipschitzAtPt.sum fun σ _ ↦ LocallyLipschitzAtPt.smul _
    (locallyLipschitzAtPt_real_prod fun i _ ↦ (locallyLipschitzAtPt_matrix_iff.mp hA) (σ i) i)

/-- Matrix adjugate preserves `LocallyLipschitzAtPt`. -/
theorem LocallyLipschitzAtPt.matrix_adjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : E → Matrix ι ι ℝ} {uStar : E} (hA : LocallyLipschitzAtPt A uStar) :
    LocallyLipschitzAtPt (fun u ↦ (A u).adjugate) uStar := by
  rw [locallyLipschitzAtPt_matrix_iff]; intro i j
  have h_eq : (fun u ↦ (A u).adjugate i j) =
      fun u ↦ ((A u).updateRow j (Pi.single i (1 : ℝ))).det := by
    ext u; exact Matrix.adjugate_apply (A u) i j
  rw [h_eq]
  refine LocallyLipschitzAtPt.matrix_det (locallyLipschitzAtPt_matrix_iff.mpr fun k l ↦ ?_)
  by_cases hkj : k = j
  · subst hkj
    simpa [Matrix.updateRow_self] using
      locallyLipschitzAtPt_const (Pi.single (M := fun _ : ι ↦ ℝ) i (1 : ℝ) l) uStar
  · simpa [Matrix.updateRow_ne hkj] using (locallyLipschitzAtPt_matrix_iff.mp hA) k l

/-- **Local Lipschitz stability of matrix inversion**: if `A : E → Matrix ι ι ℝ` is locally
Lipschitz at `uStar` and `A uStar` has invertible determinant, then `A u` remains nonsingular on an
open ball around `uStar` and `u ↦ (A u)⁻¹` is locally Lipschitz at `uStar`. -/
theorem LocallyLipschitzAtPt.matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : E → Matrix ι ι ℝ} {uStar : E} (hA : LocallyLipschitzAtPt A uStar)
    (hdet : IsUnit (A uStar).det) :
    (∃ r > 0, ∀ u, ‖u - uStar‖ < r → IsUnit (A u).det) ∧
      LocallyLipschitzAtPt (fun u ↦ (A u)⁻¹) uStar := by
  rcases locallyLipschitzAtPt_real_inv hA.matrix_det hdet.ne_zero with ⟨⟨r, hr, hne⟩, hdet_inv⟩
  refine ⟨⟨r, hr, fun u hu ↦ isUnit_iff_ne_zero.mpr (hne u hu)⟩, ?_⟩
  have h_cramer : (fun u ↦ (A u)⁻¹) = fun u ↦ ((A u).det)⁻¹ • (A u).adjugate := by
    ext u i j; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h_cramer, locallyLipschitzAtPt_matrix_iff]
  exact fun i j ↦ locallyLipschitzAtPt_real_mul hdet_inv
    ((locallyLipschitzAtPt_matrix_iff.mp hA.matrix_adjugate) i j)

/-- **Openness of `Matrix.PosDef` along symmetric continuous families**: if `A` is continuous at
`uStar`, symmetric on a neighborhood of `uStar`, and `(A uStar).PosDef`, then `(A u).PosDef` holds
for all `u` in an open ball around `uStar`. -/
theorem ContinuousAt.eventually_posDef {ι : Type*} [Finite ι]
    {A : E → Matrix ι ι ℝ} {uStar : E} (hA : ContinuousAt A uStar)
    (hsymm : ∀ᶠ u in 𝓝 uStar, (A u).IsSymm) (hpos : (A uStar).PosDef) :
    ∃ r > 0, ∀ u, ‖u - uStar‖ < r → (A u).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hopen := TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := ι) (𝕜 := ℝ)
  have hmem : A uStar ∈
      {M : Matrix ι ι ℝ | ∀ x : ι → ℝ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ M *ᵥ x)} :=
    fun x hx ↦ hpos.re_dotProduct_pos hx
  have hev : ∀ᶠ u in 𝓝 uStar, (A u).PosDef := by
    filter_upwards [hsymm, hA.eventually (hopen.mem_nhds hmem)] with u hu_symm hu_pos
    exact Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hu_symm)
      fun x hx ↦ by simpa only [RCLike.re_to_real] using hu_pos x hx
  rcases Metric.eventually_nhds_iff_ball.mp hev with ⟨r, hr, hball⟩
  exact ⟨r, hr, fun u hu ↦ hball u (mem_ball_iff_norm.mpr hu)⟩

/-- Specialization of `ContinuousAt.eventually_posDef` to maps locally Lipschitz at `uStar`. -/
theorem LocallyLipschitzAtPt.eventually_posDef {ι : Type*} [Fintype ι]
    {A : E → Matrix ι ι ℝ} {uStar : E} (hA : LocallyLipschitzAtPt A uStar)
    (hsymm : ∀ᶠ u in 𝓝 uStar, (A u).IsSymm) (hpos : (A uStar).PosDef) :
    ∃ r > 0, ∀ u, ‖u - uStar‖ < r → (A u).PosDef :=
  ContinuousAt.eventually_posDef hA.continuousAt hsymm hpos

end MatrixLip

section MatrixLin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Entrywise characterization of `HasSecondOrderLinearization` for matrix-valued maps under the
elementwise supremum (`Pi`-of-`Pi`) norm. -/
theorem hasSecondOrderLinearization_matrix_iff {m n : Type*} [Fintype m] [Fintype n]
    {A : E → Matrix m n ℝ} {L : E →L[ℝ] Matrix m n ℝ} {uStar : E} :
    HasSecondOrderLinearization A L uStar ↔
      ∀ i j, HasSecondOrderLinearization (fun u ↦ A u i j)
        ((matrixEntryCLM m n i j).comp L) uStar := by
  have hpi : HasSecondOrderLinearization A L uStar ↔
      HasSecondOrderLinearization (fun u (i : m) (j : n) ↦ A u i j)
        (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
          (matrixEntryCLM m n i j).comp L) uStar := Iff.rfl
  rw [hpi, hasSecondOrderLinearization_pi_iff]
  refine forall_congr' fun i ↦ ?_
  rw [hasSecondOrderLinearization_pi_iff]
  exact forall_congr' fun j ↦ by simp only [ContinuousLinearMap.proj_pi]

/-- Assemble a matrix second-order linearization from entrywise second-order linearizations. -/
theorem HasSecondOrderLinearization.matrix {m n : Type*} [Fintype m] [Fintype n]
    {A : E → Matrix m n ℝ} {LA : m → n → E →L[ℝ] ℝ} {uStar : E}
    (hA : ∀ i j, HasSecondOrderLinearization (fun u ↦ A u i j) (LA i j) uStar) :
    HasSecondOrderLinearization A (matrixOfCLM m n LA) uStar := by
  rw [hasSecondOrderLinearization_matrix_iff]; intro i j
  have h_eq : (matrixEntryCLM m n i j).comp (matrixOfCLM m n LA) = LA i j := by ext; rfl
  rw [h_eq]; exact hA i j

/-- Matrix transpose preserves `HasSecondOrderLinearization`. -/
theorem HasSecondOrderLinearization.matrix_transpose {m n : Type*} [Fintype m] [Fintype n]
    {A : E → Matrix m n ℝ} {LA : E →L[ℝ] Matrix m n ℝ} {uStar : E}
    (hA : HasSecondOrderLinearization A LA uStar) :
    HasSecondOrderLinearization (fun u ↦ (A u)ᵀ) ((matrixTransposeCLM m n).comp LA) uStar := by
  rw [hasSecondOrderLinearization_matrix_iff]; intro i j
  have h_eq : (matrixEntryCLM n m i j).comp ((matrixTransposeCLM m n).comp LA) =
      (matrixEntryCLM m n j i).comp LA := by ext w; rfl
  rw [h_eq]; exact (hasSecondOrderLinearization_matrix_iff.mp hA) j i

/-- Right-vanishing second-order linearization rule for matrix multiplication `A u * B u` when
`A` is locally Lipschitz at `uStar` and `B uStar = 0`. -/
theorem HasSecondOrderLinearization.matrix_mul_of_zero_right {l m n : Type*}
    [Fintype l] [Fintype m] [Fintype n]
    {A : E → Matrix l m ℝ} {B : E → Matrix m n ℝ} {LB : E →L[ℝ] Matrix m n ℝ} {uStar : E}
    (hA : LocallyLipschitzAtPt A uStar) (hB : HasSecondOrderLinearization B LB uStar)
    (hB0 : B uStar = 0) :
    HasSecondOrderLinearization (fun u ↦ A u * B u)
      ((matrixMulRightCLM n (A uStar)).comp LB) uStar := by
  rw [hasSecondOrderLinearization_matrix_iff]; intro i k
  have hentry : ∀ j : m, HasSecondOrderLinearization (fun u ↦ A u i j * B u j k)
      (A uStar i j • ((matrixEntryCLM m n j k).comp LB)) uStar := fun j ↦ by
    have h := ContinuousLinearMap.hasSecondOrderLinearization_bilin_of_zero_right
      (ContinuousLinearMap.mul ℝ ℝ) ((locallyLipschitzAtPt_matrix_iff.mp hA) i j)
      ((hasSecondOrderLinearization_matrix_iff.mp hB) j k) (by simp [hB0])
    have heq : (ContinuousLinearMap.mul ℝ ℝ) (A uStar i j) ∘SL (matrixEntryCLM m n j k ∘SL LB) =
        A uStar i j • (matrixEntryCLM m n j k ∘SL LB) := by ext w; simp
    rwa [heq] at h
  have hsum := HasSecondOrderLinearization.sum (s := Finset.univ) fun j _ ↦ hentry j
  have heq2 : (∑ j : m, A uStar i j • (matrixEntryCLM m n j k ∘SL LB)) =
      (matrixEntryCLM l n i k).comp ((matrixMulRightCLM n (A uStar)).comp LB) := by
    ext w; simp [Matrix.mul_apply]
  rwa [heq2] at hsum

/-- Leibniz rule for matrix multiplication `A u * B u` of maps with second-order linearizations. -/
theorem HasSecondOrderLinearization.matrix_mul {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    {A : E → Matrix l m ℝ} {B : E → Matrix m n ℝ}
    {LA : E →L[ℝ] Matrix l m ℝ} {LB : E →L[ℝ] Matrix m n ℝ} {uStar : E}
    (hA : HasSecondOrderLinearization A LA uStar)
    (hB : HasSecondOrderLinearization B LB uStar) :
    HasSecondOrderLinearization (fun u ↦ A u * B u)
      ((matrixMulLeftCLM l (B uStar)).comp LA + (matrixMulRightCLM n (A uStar)).comp LB) uStar := by
  have hB_sub : HasSecondOrderLinearization (fun u ↦ B u - B uStar) LB uStar := by
    rw [hasSecondOrderLinearization_matrix_iff]; intro i j
    have h := ((hasSecondOrderLinearization_matrix_iff.mp hB) i j).sub
      (hasSecondOrderLinearization_const (B uStar i j) uStar)
    rwa [sub_zero] at h
  have h1 := HasSecondOrderLinearization.matrix_mul_of_zero_right hA.locallyLipschitzAtPt
    hB_sub (sub_self _)
  have h2 : HasSecondOrderLinearization (fun u ↦ A u * B uStar)
      ((matrixMulLeftCLM l (B uStar)).comp LA) uStar := by
    rw [hasSecondOrderLinearization_matrix_iff]; intro i k
    have hsum := HasSecondOrderLinearization.sum (s := Finset.univ) fun j _ ↦
      ((hasSecondOrderLinearization_matrix_iff.mp hA) i j).smul (B uStar j k)
    have heq : (∑ j : m, B uStar j k • (matrixEntryCLM l m i j ∘SL LA)) =
        (matrixEntryCLM l n i k).comp ((matrixMulLeftCLM l (B uStar)).comp LA) := by
      ext w; simp [Matrix.mul_apply, mul_comm]
    rw [heq] at hsum
    exact hsum.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp [Matrix.mul_apply, mul_comm])
  exact (h2.add h1).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by simp [Matrix.mul_sub])

/-- Right-vanishing second-order linearization rule for `A u *ᵥ v u` when `A` is locally Lipschitz
at `uStar` and `v uStar = 0`. -/
theorem HasSecondOrderLinearization.matrix_mulVec_of_zero_right {m n : Type*}
    [Fintype m] [Fintype n]
    {A : E → Matrix m n ℝ} {v : E → n → ℝ} {Lv : E →L[ℝ] (n → ℝ)} {uStar : E}
    (hA : LocallyLipschitzAtPt A uStar) (hv : HasSecondOrderLinearization v Lv uStar)
    (hv0 : v uStar = 0) :
    HasSecondOrderLinearization (fun u ↦ A u *ᵥ v u)
      ((matrixMulVecRightCLM (A uStar)).comp Lv) uStar := by
  rw [hasSecondOrderLinearization_pi_iff]; intro i
  have hentry : ∀ j : n, HasSecondOrderLinearization (fun u ↦ A u i j * v u j)
      (A uStar i j • ((ContinuousLinearMap.proj j).comp Lv)) uStar := fun j ↦ by
    have h := ContinuousLinearMap.hasSecondOrderLinearization_bilin_of_zero_right
      (ContinuousLinearMap.mul ℝ ℝ) ((locallyLipschitzAtPt_matrix_iff.mp hA) i j)
      ((hasSecondOrderLinearization_pi_iff.mp hv) j) (by simp [hv0])
    have heq : (ContinuousLinearMap.mul ℝ ℝ) (A uStar i j) ∘SL (ContinuousLinearMap.proj j ∘SL Lv) =
        A uStar i j • (ContinuousLinearMap.proj j ∘SL Lv) := by ext w; simp
    rwa [heq] at h
  have hsum := HasSecondOrderLinearization.sum (s := Finset.univ) fun j _ ↦ hentry j
  have heq2 : (∑ j : n, A uStar i j • (ContinuousLinearMap.proj j ∘SL Lv)) =
      (ContinuousLinearMap.proj i).comp ((matrixMulVecRightCLM (A uStar)).comp Lv) := by
    ext w; simp [Matrix.mulVec, dotProduct]
  rwa [heq2] at hsum

/-- Leibniz rule for matrix-vector multiplication `A u *ᵥ v u`. -/
theorem HasSecondOrderLinearization.matrix_mulVec {m n : Type*} [Fintype m] [Fintype n]
    {A : E → Matrix m n ℝ} {v : E → n → ℝ}
    {LA : E →L[ℝ] Matrix m n ℝ} {Lv : E →L[ℝ] (n → ℝ)} {uStar : E}
    (hA : HasSecondOrderLinearization A LA uStar)
    (hv : HasSecondOrderLinearization v Lv uStar) :
    HasSecondOrderLinearization (fun u ↦ A u *ᵥ v u)
      ((matrixMulVecLeftCLM m (v uStar)).comp LA +
        (matrixMulVecRightCLM (A uStar)).comp Lv) uStar := by
  have hv_sub : HasSecondOrderLinearization (fun u ↦ v u - v uStar) Lv uStar := by
    have h := hv.sub (hasSecondOrderLinearization_const (v uStar) uStar); rwa [sub_zero] at h
  have h1 := HasSecondOrderLinearization.matrix_mulVec_of_zero_right hA.locallyLipschitzAtPt
    hv_sub (sub_self _)
  have h2 : HasSecondOrderLinearization (fun u ↦ A u *ᵥ v uStar)
      ((matrixMulVecLeftCLM m (v uStar)).comp LA) uStar := by
    rw [hasSecondOrderLinearization_pi_iff]; intro i
    have hsum := HasSecondOrderLinearization.sum (s := Finset.univ) fun j _ ↦
      ((hasSecondOrderLinearization_matrix_iff.mp hA) i j).smul (v uStar j)
    have heq : (∑ j : n, v uStar j • (matrixEntryCLM m n i j ∘SL LA)) =
        (ContinuousLinearMap.proj i).comp ((matrixMulVecLeftCLM m (v uStar)).comp LA) := by
      ext w; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [heq] at hsum
    exact hsum.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp [Matrix.mulVec, dotProduct, mul_comm])
  exact (h2.add h1).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by simp [Matrix.mulVec_sub])

/-- Right-vanishing second-order linearization rule for `WithLp.toLp 2 (A u *ᵥ (v u).ofLp)` when
`A` is locally Lipschitz at `uStar` and `v uStar = 0`. -/
theorem HasSecondOrderLinearization.euclidean_matrix_mulVec_of_zero_right {m n : Type*}
    [Fintype m] [Fintype n]
    {A : E → Matrix m n ℝ} {v : E → EuclideanSpace ℝ n}
    {Lv : E →L[ℝ] EuclideanSpace ℝ n} {uStar : E}
    (hA : LocallyLipschitzAtPt A uStar) (hv : HasSecondOrderLinearization v Lv uStar)
    (hv0 : v uStar = 0) :
    HasSecondOrderLinearization (fun u ↦ WithLp.toLp 2 (A u *ᵥ (v u).ofLp))
      ((euclideanMatrixMulVecRightCLM (A uStar)).comp Lv) uStar := by
  let e_n : EuclideanSpace ℝ n →L[ℝ] (n → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)).toContinuousLinearMap
  let e_m : (m → ℝ) →L[ℝ] EuclideanSpace ℝ m :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : m ↦ ℝ)).symm.toContinuousLinearMap
  have hc := ContinuousLinearMap.comp_hasSecondOrderLinearization e_m
    (HasSecondOrderLinearization.matrix_mulVec_of_zero_right hA
      (ContinuousLinearMap.comp_hasSecondOrderLinearization e_n hv) (by simp [hv0]))
  have heq : e_m ∘SL (matrixMulVecRightCLM (A uStar) ∘SL (e_n ∘SL Lv)) =
      (euclideanMatrixMulVecRightCLM (A uStar)).comp Lv := by
    ext w i; simp [e_m, e_n, PiLp.coe_continuousLinearEquiv]
  rwa [heq] at hc

/-- Leibniz rule for `EuclideanSpace` matrix-vector multiplication
`WithLp.toLp 2 (A u *ᵥ (v u).ofLp)`. -/
theorem HasSecondOrderLinearization.euclidean_matrix_mulVec {m n : Type*} [Fintype m] [Fintype n]
    {A : E → Matrix m n ℝ} {v : E → EuclideanSpace ℝ n}
    {LA : E →L[ℝ] Matrix m n ℝ} {Lv : E →L[ℝ] EuclideanSpace ℝ n} {uStar : E}
    (hA : HasSecondOrderLinearization A LA uStar)
    (hv : HasSecondOrderLinearization v Lv uStar) :
    HasSecondOrderLinearization (fun u ↦ WithLp.toLp 2 (A u *ᵥ (v u).ofLp))
      ((euclideanMatrixMulVecLeftCLM m (v uStar)).comp LA +
        (euclideanMatrixMulVecRightCLM (A uStar)).comp Lv) uStar := by
  let e_n : EuclideanSpace ℝ n →L[ℝ] (n → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)).toContinuousLinearMap
  let e_m : (m → ℝ) →L[ℝ] EuclideanSpace ℝ m :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : m ↦ ℝ)).symm.toContinuousLinearMap
  have hc := ContinuousLinearMap.comp_hasSecondOrderLinearization e_m
    (hA.matrix_mulVec (ContinuousLinearMap.comp_hasSecondOrderLinearization e_n hv))
  have heq : e_m ∘SL ((matrixMulVecLeftCLM m (e_n (v uStar))).comp LA +
      (matrixMulVecRightCLM (A uStar)).comp (e_n.comp Lv)) =
      (euclideanMatrixMulVecLeftCLM m (v uStar)).comp LA +
        (euclideanMatrixMulVecRightCLM (A uStar)).comp Lv := by
    ext w i; simp [e_m, e_n, PiLp.coe_continuousLinearEquiv]
  rwa [heq] at hc

end MatrixLin

/-! ### Banach fixed-point local quadratic convergence and compact-set global constant -/

section QuadraticConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Banach fixed-point local quadratic convergence inside a prescribed neighborhood**: if
`Φ uStar = uStar`, `Φ` has second-order linearization `0` at `uStar`, and `U ∈ 𝓝 uStar`, then
there exist `δ > 0` with `Metric.ball uStar δ ⊆ U` and `c > 0` such that all iterates starting in
`Metric.ball uStar δ` remain in `Metric.ball uStar δ` and converge quadratically to `uStar`. -/
theorem HasSecondOrderLinearization.exists_quadratic_convergence_of_mem_nhds
    {Φ : E → E} {uStar : E} {U : Set E}
    (hlin : HasSecondOrderLinearization Φ 0 uStar) (hfix : Φ uStar = uStar) (hU : U ∈ 𝓝 uStar) :
    ∃ δ > 0, Metric.ball uStar δ ⊆ U ∧ ∃ c > 0, ∀ u₀ : E, ‖u₀ - uStar‖ < δ →
      (∀ i : ℕ, ‖Φ^[i] u₀ - uStar‖ < δ) ∧
      (∀ i : ℕ, ‖Φ^[i + 1] u₀ - uStar‖ ≤ c * ‖Φ^[i] u₀ - uStar‖ ^ 2) ∧
      (∀ i : ℕ, ‖Φ^[i] u₀ - uStar‖ ≤ (2 : ℝ)⁻¹ ^ i * ‖u₀ - uStar‖) ∧
      (∀ i : ℕ, c * ‖Φ^[i] u₀ - uStar‖ ≤ (c * ‖u₀ - uStar‖) ^ (2 ^ i)) ∧
      Tendsto (fun i ↦ Φ^[i] u₀) atTop (𝓝 uStar) := by
  rcases hlin with ⟨r₁, hr₁, C, hC, hbound⟩
  rcases Metric.mem_nhds_iff.mp hU with ⟨r₂, hr₂, hballU⟩
  let c := max C 1
  have hc_pos : 0 < c := lt_of_lt_of_le one_pos (le_max_right C 1)
  let δ := min (min r₁ r₂) (1 / (2 * c))
  have hδ : 0 < δ := lt_min (lt_min hr₁ hr₂) (div_pos one_pos (by positivity))
  have hsubU : Metric.ball uStar δ ⊆ U :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hballU
  have hstep : ∀ u : E, ‖u - uStar‖ < δ →
      ‖Φ u - uStar‖ ≤ c * ‖u - uStar‖ ^ 2 ∧ ‖Φ u - uStar‖ ≤ (2 : ℝ)⁻¹ * ‖u - uStar‖ ∧
        ‖Φ u - uStar‖ < δ := fun u hu ↦ by
    have hcu : c * ‖u - uStar‖ ≤ (2 : ℝ)⁻¹ :=
      (mul_le_mul_of_nonneg_left (hu.le.trans (min_le_right _ _)) hc_pos.le).trans_eq
        (by field_simp)
    have hq : ‖Φ u - uStar‖ ≤ c * ‖u - uStar‖ ^ 2 := by
      calc ‖Φ u - uStar‖ = ‖Φ u - Φ uStar - (0 : E →L[ℝ] E) (u - uStar)‖ := by simp [hfix]
        _ ≤ C * ‖u - uStar‖ ^ 2 :=
            hbound u (hu.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        _ ≤ c * ‖u - uStar‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left C 1) (sq_nonneg _)
    have hlin_step : ‖Φ u - uStar‖ ≤ (2 : ℝ)⁻¹ * ‖u - uStar‖ := by
      calc ‖Φ u - uStar‖ ≤ c * ‖u - uStar‖ * ‖u - uStar‖ := by simpa [sq, mul_assoc] using hq
        _ ≤ (2 : ℝ)⁻¹ * ‖u - uStar‖ := mul_le_mul_of_nonneg_right hcu (norm_nonneg _)
    refine ⟨hq, hlin_step, ?_⟩
    calc ‖Φ u - uStar‖ ≤ (2 : ℝ)⁻¹ * ‖u - uStar‖ := hlin_step
      _ ≤ 1 * ‖u - uStar‖ := mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
      _ < δ := by simpa using hu
  refine ⟨δ, hδ, hsubU, c, hc_pos, fun u₀ hu₀ ↦ ?_⟩
  have hmain : ∀ i : ℕ,
      ‖Φ^[i] u₀ - uStar‖ < δ ∧ ‖Φ^[i] u₀ - uStar‖ ≤ (2 : ℝ)⁻¹ ^ i * ‖u₀ - uStar‖ := by
    intro i; induction i with
    | zero => simp [hu₀]
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      rcases hstep (Φ^[i] u₀) ih.1 with ⟨-, hhalf, hlt⟩
      refine ⟨hlt, hhalf.trans ?_⟩
      calc (2 : ℝ)⁻¹ * ‖Φ^[i] u₀ - uStar‖
          ≤ (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ i * ‖u₀ - uStar‖) :=
            mul_le_mul_of_nonneg_left ih.2 (by positivity)
        _ = (2 : ℝ)⁻¹ ^ (i + 1) * ‖u₀ - uStar‖ := by rw [pow_succ']; ring
  have hquad_step : ∀ i : ℕ, ‖Φ^[i + 1] u₀ - uStar‖ ≤ c * ‖Φ^[i] u₀ - uStar‖ ^ 2 := fun i ↦ by
    rw [Function.iterate_succ_apply']; exact (hstep (Φ^[i] u₀) (hmain i).1).1
  have hsuper : ∀ i : ℕ, c * ‖Φ^[i] u₀ - uStar‖ ≤ (c * ‖u₀ - uStar‖) ^ (2 ^ i) := by
    intro i; induction i with
    | zero => simp
    | succ i ih =>
      calc c * ‖Φ^[i + 1] u₀ - uStar‖
          ≤ c * (c * ‖Φ^[i] u₀ - uStar‖ ^ 2) := mul_le_mul_of_nonneg_left (hquad_step i) hc_pos.le
        _ = (c * ‖Φ^[i] u₀ - uStar‖) ^ 2 := by ring
        _ ≤ ((c * ‖u₀ - uStar‖) ^ (2 ^ i)) ^ 2 := pow_le_pow_left₀ (by positivity) ih 2
        _ = (c * ‖u₀ - uStar‖) ^ (2 ^ (i + 1)) := by rw [← pow_mul, ← pow_succ]
  refine ⟨fun i ↦ (hmain i).1, hquad_step, fun i ↦ (hmain i).2, hsuper, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ (hmain i).2) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
    (by positivity) (by norm_num)).mul_const ‖u₀ - uStar‖

/-- **Banach fixed-point local quadratic convergence**: if `Φ uStar = uStar` and `Φ` has
second-order linearization `0` at `uStar`, then there exist `δ > 0` and `c > 0` such that every
initial point `u₀` with `‖u₀ - uStar‖ < δ` generates iterates `Φ^[i] u₀` remaining in the
`δ`-ball and converging quadratically to `uStar`. -/
theorem HasSecondOrderLinearization.exists_quadratic_convergence
    {Φ : E → E} {uStar : E}
    (hlin : HasSecondOrderLinearization Φ 0 uStar) (hfix : Φ uStar = uStar) :
    ∃ δ > 0, ∃ c > 0, ∀ u₀ : E, ‖u₀ - uStar‖ < δ →
      (∀ i : ℕ, ‖Φ^[i] u₀ - uStar‖ < δ) ∧
      (∀ i : ℕ, ‖Φ^[i + 1] u₀ - uStar‖ ≤ c * ‖Φ^[i] u₀ - uStar‖ ^ 2) ∧
      (∀ i : ℕ, ‖Φ^[i] u₀ - uStar‖ ≤ (2 : ℝ)⁻¹ ^ i * ‖u₀ - uStar‖) ∧
      (∀ i : ℕ, c * ‖Φ^[i] u₀ - uStar‖ ≤ (c * ‖u₀ - uStar‖) ^ (2 ^ i)) ∧
      Tendsto (fun i ↦ Φ^[i] u₀) atTop (𝓝 uStar) := by
  rcases hlin.exists_quadratic_convergence_of_mem_nhds hfix univ_mem with ⟨δ, hδ, -, hc⟩
  exact ⟨δ, hδ, hc⟩

/-- **Global quadratic remainder bound on compact sets**: if `K : Set E` is compact, `Φ` is
continuous on `K`, `Φ uStar = uStar`, and `Φ` has second-order linearization `0` at `uStar`, then
there exists `c > 0` such that `‖Φ u - uStar‖ ≤ c * ‖u - uStar‖ ^ 2` for every `u ∈ K`. -/
theorem HasSecondOrderLinearization.exists_norm_sub_le_sq_on_compact
    {Φ : E → E} {uStar : E} {K : Set E}
    (hlin : HasSecondOrderLinearization Φ 0 uStar) (hfix : Φ uStar = uStar)
    (hK : IsCompact K) (hcont : ContinuousOn Φ K) :
    ∃ c > 0, ∀ u ∈ K, ‖Φ u - uStar‖ ≤ c * ‖u - uStar‖ ^ 2 := by
  rcases hlin with ⟨r, hr, C, hC, hbound⟩
  let K' : Set E := K ∩ (Metric.ball uStar r)ᶜ
  have hK' : IsCompact K' := hK.inter_right Metric.isOpen_ball.isClosed_compl
  have hcont_norm : ContinuousOn (fun u ↦ ‖Φ u - uStar‖) K' :=
    ((hcont.mono Set.inter_subset_left).sub continuousOn_const).norm
  rcases (hK'.image_of_continuousOn hcont_norm).isBounded.exists_norm_le with ⟨R, hR⟩
  let B := max R 0
  have hB : 0 ≤ B := le_max_right R 0
  let c := max C (B / r ^ 2) + 1
  refine ⟨c, by positivity, fun u huK ↦ ?_⟩
  by_cases hur : ‖u - uStar‖ < r
  · exact (by simpa [hfix] using hbound u hur : ‖Φ u - uStar‖ ≤ C * ‖u - uStar‖ ^ 2).trans
      (mul_le_mul_of_nonneg_right
        ((le_max_left C _).trans (le_add_of_nonneg_right zero_le_one)) (sq_nonneg _))
  · push Not at hur
    have huK' : u ∈ K' := ⟨huK, fun hmem ↦ hur.not_gt (mem_ball_iff_norm.mp hmem)⟩
    have hnormB : ‖Φ u - uStar‖ ≤ B := by
      have h1 := hR ‖Φ u - uStar‖ ⟨u, huK', rfl⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1; exact h1.trans (le_max_left R 0)
    calc ‖Φ u - uStar‖ ≤ B := hnormB
      _ = B / r ^ 2 * r ^ 2 := by field_simp
      _ ≤ B / r ^ 2 * ‖u - uStar‖ ^ 2 := by gcongr
      _ ≤ c * ‖u - uStar‖ ^ 2 := mul_le_mul_of_nonneg_right
        ((le_max_right C _).trans (le_add_of_nonneg_right zero_le_one)) (sq_nonneg _)

end QuadraticConvergence

/-! ### Concrete non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Concrete non-vacuity witness: the rational scalar Newton step `Φ u = u ^ 2 / (1 + 2 * u)` for
`g(u) = u + u ^ 2` (which has a pole at `u = -1/2` and is not globally smooth) fixes `0` and has
second-order linearization `0` at `0`. -/
theorem hasSecondOrderLinearization_newton_quad_step :
    HasSecondOrderLinearization (fun u : ℝ ↦ u ^ 2 / (1 + 2 * u)) 0 0 := by
  refine ⟨(4 : ℝ)⁻¹, by positivity, 2, by positivity, fun u hu ↦ ?_⟩
  have hu_abs : |u| < (4 : ℝ)⁻¹ := by simpa [Real.norm_eq_abs] using hu
  have hden_pos : (2 : ℝ)⁻¹ < 1 + 2 * u := by linarith [neg_lt_of_abs_lt hu_abs]
  have hden_abs : |1 + 2 * u| = 1 + 2 * u := abs_of_pos (by linarith)
  simp only [zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero, zero_apply,
    Real.norm_eq_abs, abs_div, abs_sq, hden_abs, sq_abs]
  calc u ^ 2 / (1 + 2 * u)
      ≤ u ^ 2 / (2 : ℝ)⁻¹ := div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) hden_pos.le
    _ = 2 * u ^ 2 := by ring

/-- The rational Newton iteration `Φ u = u ^ 2 / (1 + 2 * u)` is non-identically zero and admits a
nontrivial local quadratic convergence basin around `0`. -/
theorem exists_quadratic_convergence_newton_quad_step :
    (let Φ : ℝ → ℝ := fun u ↦ u ^ 2 / (1 + 2 * u)
     Φ ((4 : ℝ)⁻¹) ≠ 0 ∧ ∃ δ > 0, ∃ c > 0, ∀ u₀ : ℝ, ‖u₀‖ < δ →
      (∀ i : ℕ, ‖Φ^[i + 1] u₀‖ ≤ c * ‖Φ^[i] u₀‖ ^ 2) ∧
      Tendsto (fun i ↦ Φ^[i] u₀) atTop (𝓝 0)) := by
  dsimp only
  rcases hasSecondOrderLinearization_newton_quad_step.exists_quadratic_convergence (by norm_num)
    with ⟨δ, hδ, c, hc, hconv⟩
  refine ⟨by norm_num, δ, hδ, c, hc, fun u₀ hu₀ ↦ ?_⟩
  rcases hconv u₀ (by simpa using hu₀) with ⟨-, hq, -, -, htend⟩
  exact ⟨fun i ↦ by simpa using hq i, htend⟩

/-- Sharpness of `L = 0` in `exists_quadratic_convergence`: the contractive map `Ψ u = 2⁻¹ * u`
fixes `0` and converges globally to `0`, yet its second-order linearization at `0` is
`2⁻¹ • id ≠ 0` (so `¬ HasSecondOrderLinearization Ψ 0 0`), and no `δ > 0`, `c > 0` can satisfy the
quadratic step bound `‖Ψ^[i + 1] u₀‖ ≤ c * ‖Ψ^[i] u₀‖ ^ 2` on `‖u₀‖ < δ`. -/
theorem not_exists_quadratic_convergence_half_smul :
    (let Ψ : ℝ → ℝ := fun u ↦ (2 : ℝ)⁻¹ * u
     HasSecondOrderLinearization Ψ ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ) 0 ∧
      ¬ HasSecondOrderLinearization Ψ 0 0 ∧
      ¬ ∃ δ > 0, ∃ c > 0, ∀ u₀ : ℝ, ‖u₀‖ < δ →
        ∀ i : ℕ, ‖Ψ^[i + 1] u₀‖ ≤ c * ‖Ψ^[i] u₀‖ ^ 2) := by
  dsimp only
  have hhalf : HasSecondOrderLinearization (fun u : ℝ ↦ (2 : ℝ)⁻¹ * u)
      ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ) 0 := by
    simpa [smul_eq_mul] using (hasSecondOrderLinearization_id (0 : ℝ)).smul (2 : ℝ)⁻¹
  refine ⟨hhalf, fun hzero ↦ ?_, ?_⟩
  · have h1 := ContinuousLinearMap.ext_iff.mp (hhalf.unique hzero) 1; norm_num at h1
  · rintro ⟨δ, hδ, c, hc, hbound⟩
    let u₀ := min (δ / 2) (1 / (4 * c))
    have hu₀_pos : 0 < u₀ := lt_min (by positivity) (by positivity)
    have hu₀_δ : ‖u₀‖ < δ := by
      rw [Real.norm_of_nonneg hu₀_pos.le]; exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have h0 := hbound u₀ hu₀_δ 0
    simp only [Function.iterate_zero, id_eq, zero_add, Function.iterate_one,
      Real.norm_of_nonneg hu₀_pos.le,
      Real.norm_of_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹) hu₀_pos.le)] at h0
    have hcu₀ : c * u₀ ≤ (4 : ℝ)⁻¹ :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le).trans_eq (by field_simp)
    have hstrict : c * u₀ ^ 2 < (2 : ℝ)⁻¹ * u₀ := by
      calc c * u₀ ^ 2 = (c * u₀) * u₀ := by ring
        _ ≤ (4 : ℝ)⁻¹ * u₀ := mul_le_mul_of_nonneg_right hcu₀ hu₀_pos.le
        _ < (2 : ℝ)⁻¹ * u₀ := mul_lt_mul_of_pos_right (by norm_num) hu₀_pos
    linarith

/-- Sharpness of the local radius `δ` in `exists_quadratic_convergence`: the map `Φ u = -u ^ 3`
(arising as the unregularized DDP operator on `J(u) = √(1 + u ^ 2)`) fixes `0` and satisfies
`HasSecondOrderLinearization Φ 0 0`, yet starting at `u₀ = 1` produces the non-convergent `2`-cycle
`Φ^[i] 1 = (-1) ^ i`. -/
theorem not_tendsto_neg_cube_iterate_one :
    (let Φ : ℝ → ℝ := fun u ↦ -u ^ 3
     HasSecondOrderLinearization Φ 0 0 ∧
      (∀ i : ℕ, Φ^[i] 1 = (-1 : ℝ) ^ i) ∧
      ¬ Tendsto (fun i : ℕ ↦ Φ^[i] 1) atTop (𝓝 0)) := by
  dsimp only
  have hlin : HasSecondOrderLinearization (fun u : ℝ ↦ -u ^ 3) 0 0 := by
    refine ⟨1, one_pos, 1, zero_le_one, fun u hu ↦ ?_⟩
    have hu_le : |u| ≤ 1 := by simpa [Real.norm_eq_abs] using hu.le
    simp only [zero_pow (by decide : 3 ≠ 0), neg_zero, sub_zero, zero_apply,
      Real.norm_eq_abs, abs_neg, abs_pow, one_mul]
    calc |u| ^ 3 = |u| * |u| ^ 2 := by ring
      _ ≤ 1 * |u| ^ 2 := mul_le_mul_of_nonneg_right hu_le (sq_nonneg _)
      _ = |u| ^ 2 := one_mul _
  have hiter : ∀ i : ℕ, (fun u : ℝ ↦ -u ^ 3)^[i] 1 = (-1 : ℝ) ^ i := fun i ↦ by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ]
      have hsq : ((-1 : ℝ) ^ i) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc -((-1 : ℝ) ^ i) ^ 3 = -(((-1 : ℝ) ^ i) ^ 2 * (-1 : ℝ) ^ i) := by ring
        _ = (-1 : ℝ) ^ i * (-1) := by rw [hsq]; ring
  refine ⟨hlin, hiter, fun htend ↦ ?_⟩
  have hnorm := htend.norm
  have hconst : (fun i : ℕ ↦ ‖(fun u : ℝ ↦ -u ^ 3)^[i] 1‖) = fun _ ↦ (1 : ℝ) := by
    ext i; rw [hiter i, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow]
  rw [hconst, norm_zero] at hnorm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)

end Witnesses

end Optimization
