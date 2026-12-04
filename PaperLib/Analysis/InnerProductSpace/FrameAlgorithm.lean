module

public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import PaperLib.Analysis.InnerProductSpace.MinimalFrame

/-!
# Tight Frame Reconstruction, Adjoint Duality, and Frame Algorithm

Infinite- and finite-dimensional Hilbert frame reconstruction and iterative approximation over
`𝕜` (`[RCLike 𝕜]`): Christensen's tight-frame reconstruction formula, adjoint duality for Bessel
reconstructing pairs, the frame width `frameWidth A B := (B - A) / (B + A)` and damped
Richardson iteration `frameAlgIter` with geometric convergence rate `(frameWidth A B) ^ k` for
both `IsHilbertFrame` and `FiniteFrame.HasBounds`, and concrete witnesses on
`EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- Tight-frame reconstruction (`InnerProductSpace`): `IsTightFrame.isHilbertFrame`,
  `IsTightFrame.pos`, `IsTightFrame.tsum_norm_inner_sq`, `IsBesselFamily.hasSum_frameCLM`,
  `IsTightFrame.frameCLM_eq_smul_one`, `IsTightFrame.frameCLM_apply`,
  `IsTightFrame.frameEquiv_symm_apply`, `IsTightFrame.dualFamily_apply_eq`,
  `IsTightFrame.hasSum_inner_smul_eq`, `IsTightFrame.hasSum_inner_smul`,
  `IsParsevalFrame.hasSum_inner_smul`.
- Bessel adjoint duality (`InnerProductSpace`):
  `IsBesselFamily.synthesisCLM_comp_analysisCLM_eq_one_iff`,
  `hasSum_inner_smul_eq_iff_adjoint`.
- Frame width and Frame Algorithm (`InnerProductSpace`, `FiniteFrame`): `frameWidth`,
  `frameWidth_def`, `frameWidth_self`, `frameWidth_nonneg`, `frameWidth_lt_one`,
  `frameWidth_eq_zero_iff`, `frameWidth_mono`, `frameAlgIter`, `frameAlgIter_zero`,
  `frameAlgIter_succ`, `opNorm_one_sub_smul_le_frameWidth`,
  `norm_sub_frameAlgIter_le_of_form_bounds`, `tendsto_frameAlgIter_of_form_bounds`,
  `IsHilbertFrame.opNorm_one_sub_smul_frameCLM_le`, `IsHilbertFrame.norm_sub_frameAlgIter_le`,
  `IsHilbertFrame.tendsto_frameAlgIter`, `FiniteFrame.HasBounds.opNorm_one_sub_smul_frameOp_le`,
  `FiniteFrame.HasBounds.norm_sub_frameAlgIter_le`, `FiniteFrame.HasBounds.tendsto_frameAlgIter`.
- Concrete witnesses (`InnerProductSpace`): `anisoComplexFinTwo`, `anisoDualComplexFinTwo`,
  `hasBounds_anisoComplexFinTwo`, `isHilbertFrame_anisoComplexFinTwo`,
  `isHilbertFrame_anisoDualComplexFinTwo`, `frameWidth_anisoComplexFinTwo`,
  `norm_sub_frameAlgIter_anisoComplexFinTwo_le`, `tendsto_frameAlgIter_anisoComplexFinTwo`,
  `norm_sub_frameAlgIter_anisoComplexFinTwo_one_eq`, `hasSum_mercedesBenzFrame_tight`,
  `hasSum_anisoComplexFinTwo_dual`, `hasSum_anisoDualComplexFinTwo_dual`.
-/

public section
noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate lp

namespace InnerProductSpace

/-! ### Tight frame reconstruction -/

section TightFrameReconstruction

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- An `A`-tight frame is an `(A, A)`-Hilbert frame. -/
theorem IsTightFrame.isHilbertFrame {v : ι → H} {A : ℝ} (hv : IsTightFrame 𝕜 v A) :
    IsHilbertFrame 𝕜 v A A :=
  isTightFrame_iff.mp hv

/-- Strict positivity of the tight frame constant `A`. -/
theorem IsTightFrame.pos {v : ι → H} {A : ℝ} (hv : IsTightFrame 𝕜 v A) : 0 < A :=
  (isHilbertFrame_iff.mp hv.isHilbertFrame).1

/-- Exact quadratic identity `(∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) = A * ‖x‖ ^ 2` for an `A`-tight frame. -/
theorem IsTightFrame.tsum_norm_inner_sq {v : ι → H} {A : ℝ} (hv : IsTightFrame 𝕜 v A) (x : H) :
    (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) = A * ‖x‖ ^ 2 :=
  le_antisymm ((isHilbertFrame_iff.mp hv.isHilbertFrame).2.2 x).2.2
    ((isHilbertFrame_iff.mp hv.isHilbertFrame).2.2 x).2.1

variable [CompleteSpace H]

/-- Unconditional `HasSum` expansion `∑' i, ⟪v i, x⟫_𝕜 • v i = hv.frameCLM x` for a Bessel
family. -/
theorem IsBesselFamily.hasSum_frameCLM {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) (x : H) :
    HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • v i) (hv.frameCLM x) := by
  simpa only [IsBesselFamily.analysisCLM_apply, IsBesselFamily.frameCLM_apply] using
    hv.hasSum_synthesisCLM (hv.analysisCLM x)

/-- The frame operator of an `A`-tight frame in a complete Hilbert space equals `(A : 𝕜) • 1`. -/
theorem IsTightFrame.frameCLM_eq_smul_one {v : ι → H} {A : ℝ} (hv : IsTightFrame 𝕜 v A) :
    hv.isHilbertFrame.isBesselFamily.frameCLM = (A : 𝕜) • (1 : H →L[𝕜] H) := by
  set T : H →L[𝕜] H := hv.isHilbertFrame.isBesselFamily.frameCLM - (A : 𝕜) • (1 : H →L[𝕜] H)
  have hT_sym : (T : H →ₗ[𝕜] H).IsSymmetric := fun x y ↦ by
    change ⟪hv.isHilbertFrame.isBesselFamily.frameCLM x - (A : 𝕜) • x, y⟫_𝕜 =
      ⟪x, hv.isHilbertFrame.isBesselFamily.frameCLM y - (A : 𝕜) • y⟫_𝕜
    have hSxy := hv.isHilbertFrame.isBesselFamily.isSelfAdjoint_frameCLM.isSymmetric x y
    rw [ContinuousLinearMap.coe_coe] at hSxy
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
      hSxy]
  have hT_re : ∀ y : H, RCLike.re ⟪T y, y⟫_𝕜 = 0 := fun y ↦ by
    change RCLike.re ⟪hv.isHilbertFrame.isBesselFamily.frameCLM y - (A : 𝕜) • y, y⟫_𝕜 = 0
    rw [inner_sub_left, map_sub, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul,
      inner_self_eq_norm_sq, hv.isHilbertFrame.isBesselFamily.re_inner_frameCLM_self,
      hv.tsum_norm_inner_sq, sub_self]
  have hT_norm : ‖T‖ = 0 := by
    rw [T.norm_eq_iSup_rayleighQuotient hT_sym]
    refine le_antisymm (ciSup_le fun y ↦ ?_)
      (le_ciSup_of_le T.bddAbove_rayleighQuotient 0 (abs_nonneg _))
    simp [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      hT_re y]
  exact sub_eq_zero.mp (norm_eq_zero.mp hT_norm)

/-- Pointwise evaluation `S_v x = (A : 𝕜) • x` for an `A`-tight frame. -/
theorem IsTightFrame.frameCLM_apply {v : ι → H} {A : ℝ} (hv : IsTightFrame 𝕜 v A) (x : H) :
    hv.isHilbertFrame.isBesselFamily.frameCLM x = (A : 𝕜) • x := by
  rw [hv.frameCLM_eq_smul_one, smul_apply, one_apply_eq_self]

/-- Inverse frame operator evaluation `S_v⁻¹ x = ((A⁻¹ : ℝ) : 𝕜) • x` for an `A`-tight frame. -/
theorem IsTightFrame.frameEquiv_symm_apply {v : ι → H} {A : ℝ} (hv : IsTightFrame 𝕜 v A) (x : H) :
    hv.isHilbertFrame.frameEquiv.symm x = ((A⁻¹ : ℝ) : 𝕜) • x := by
  have hx : hv.isHilbertFrame.isBesselFamily.frameCLM (((A⁻¹ : ℝ) : 𝕜) • x) = x := by
    rw [hv.frameCLM_apply, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hv.pos.ne',
      RCLike.ofReal_one, one_smul]
  calc hv.isHilbertFrame.frameEquiv.symm x
      = hv.isHilbertFrame.frameEquiv.symm
          (hv.isHilbertFrame.isBesselFamily.frameCLM (((A⁻¹ : ℝ) : 𝕜) • x)) := by rw [hx]
    _ = ((A⁻¹ : ℝ) : 𝕜) • x := hv.isHilbertFrame.frameEquiv_symm_frameCLM _

/-- Canonical dual vector `ṽ i = ((A⁻¹ : ℝ) : 𝕜) • v i` for an `A`-tight frame. -/
theorem IsTightFrame.dualFamily_apply_eq {v : ι → H} {A : ℝ} (hv : IsTightFrame 𝕜 v A) (i : ι) :
    hv.isHilbertFrame.dualFamily i = ((A⁻¹ : ℝ) : 𝕜) • v i := by
  rw [IsHilbertFrame.dualFamily_apply, hv.frameEquiv_symm_apply]

/-- Unconditional tight-frame expansion `∑' i, ⟪v i, x⟫_𝕜 • v i = (A : 𝕜) • x`. -/
theorem IsTightFrame.hasSum_inner_smul_eq {v : ι → H} {A : ℝ} (hv : IsTightFrame 𝕜 v A) (x : H) :
    HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • v i) ((A : 𝕜) • x) := by
  simpa only [hv.frameCLM_apply x] using hv.isHilbertFrame.isBesselFamily.hasSum_frameCLM x

/-- **Christensen's tight-frame reconstruction formula**: for an `A`-tight frame `v` in a complete
Hilbert space `H`, `∑' i, ((A⁻¹ : ℝ) : 𝕜) • ⟪v i, x⟫_𝕜 • v i = x` unconditionally. -/
theorem IsTightFrame.hasSum_inner_smul {v : ι → H} {A : ℝ} (hv : IsTightFrame 𝕜 v A) (x : H) :
    HasSum (fun i ↦ ((A⁻¹ : ℝ) : 𝕜) • ⟪v i, x⟫_𝕜 • v i) x := by
  have h := (hv.hasSum_inner_smul_eq x).const_smul ((A⁻¹ : ℝ) : 𝕜)
  rwa [smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ hv.pos.ne', RCLike.ofReal_one,
    one_smul] at h

/-- Parseval frame reconstruction formula `∑' i, ⟪v i, x⟫_𝕜 • v i = x`. -/
theorem IsParsevalFrame.hasSum_inner_smul {v : ι → H} (hv : IsParsevalFrame 𝕜 v) (x : H) :
    HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • v i) x := by
  have ht : IsTightFrame 𝕜 v 1 := isTightFrame_iff.mpr (isParsevalFrame_iff.mp hv)
  simpa only [RCLike.ofReal_one, one_smul] using ht.hasSum_inner_smul_eq x

end TightFrameReconstruction

/-! ### Adjoint duality for Bessel reconstructing pairs -/

section BesselAdjointDuality

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- For Bessel families `v` and `w`, `T_w^* ∘ T_v = 1` holds if and only if
`∑' i, ⟪v i, x⟫_𝕜 • w i = x` unconditionally for every `x : H`. -/
theorem IsBesselFamily.synthesisCLM_comp_analysisCLM_eq_one_iff {v w : ι → H} {B₁ B₂ : ℝ}
    (hv : IsBesselFamily 𝕜 v B₁) (hw : IsBesselFamily 𝕜 w B₂) :
    hw.synthesisCLM.comp hv.analysisCLM = 1 ↔
      ∀ x : H, HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • w i) x := by
  have hsum : ∀ x : H,
      HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • w i) ((hw.synthesisCLM.comp hv.analysisCLM) x) := fun x ↦ by
    simpa only [IsBesselFamily.analysisCLM_apply, ContinuousLinearMap.comp_apply] using
      hw.hasSum_synthesisCLM (hv.analysisCLM x)
  refine ⟨fun h x ↦ by simpa [h] using hsum x, fun h ↦ ?_⟩
  ext1 x; exact (hsum x).unique (h x)

/-- **Adjoint duality for Bessel reconstruction**: for two Bessel families `v` and `w` in a
complete Hilbert space, `∑' i, ⟪v i, x⟫_𝕜 • w i = x` for all `x` if and only if
`∑' i, ⟪w i, x⟫_𝕜 • v i = x` for all `x`. -/
theorem hasSum_inner_smul_eq_iff_adjoint {v w : ι → H} {B₁ B₂ : ℝ}
    (hv : IsBesselFamily 𝕜 v B₁) (hw : IsBesselFamily 𝕜 w B₂) :
    (∀ x : H, HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • w i) x) ↔
      (∀ x : H, HasSum (fun i ↦ ⟪w i, x⟫_𝕜 • v i) x) := by
  rw [← hv.synthesisCLM_comp_analysisCLM_eq_one_iff hw,
    ← hw.synthesisCLM_comp_analysisCLM_eq_one_iff hv]
  have hadj : (hw.synthesisCLM.comp hv.analysisCLM).adjoint =
      hv.synthesisCLM.comp hw.analysisCLM := by
    rw [ContinuousLinearMap.adjoint_comp, hw.adjoint_synthesisCLM, ← hv.synthesisCLM_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrArg ContinuousLinearMap.adjoint h
    rwa [hadj, ContinuousLinearMap.adjoint_one] at h1
  · have h1 := congrArg ContinuousLinearMap.adjoint h
    rw [ContinuousLinearMap.adjoint_comp, hv.adjoint_synthesisCLM, ← hw.synthesisCLM_def,
      ContinuousLinearMap.adjoint_one] at h1
    exact h1

end BesselAdjointDuality

/-! ### Frame width and Frame Algorithm -/

section FrameAlgorithm

/-- The frame width `(B - A) / (B + A)` associated to frame bounds `(A, B)`. -/
def frameWidth (A B : ℝ) : ℝ :=
  (B - A) / (B + A)

/-- Definitional equation for `InnerProductSpace.frameWidth`. -/
theorem frameWidth_def (A B : ℝ) : frameWidth A B = (B - A) / (B + A) := by
  rfl

/-- The frame width of identical bounds `(A, A)` is `0`. -/
@[simp]
theorem frameWidth_self (A : ℝ) : frameWidth A A = 0 := by
  simp [frameWidth_def]

/-- Nonnegativity of `frameWidth A B` for `0 < A ≤ B`. -/
theorem frameWidth_nonneg {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) : 0 ≤ frameWidth A B :=
  div_nonneg (sub_nonneg.mpr hAB) (by linarith)

/-- Strict upper bound `frameWidth A B < 1` for `0 < A ≤ B`. -/
theorem frameWidth_lt_one {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) : frameWidth A B < 1 :=
  (div_lt_one (by linarith)).mpr (by linarith)

/-- For `0 < A ≤ B`, `frameWidth A B = 0` holds if and only if `A = B`. -/
theorem frameWidth_eq_zero_iff {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    frameWidth A B = 0 ↔ A = B := by
  rw [frameWidth_def, div_eq_zero_iff]
  simp [(by linarith : B + A ≠ 0), sub_eq_zero, eq_comm]

/-- Monotonicity of `frameWidth` under widening `[A, B] ⊆ [A', B']` (`0 < A' ≤ A`, `0 ≤ B ≤ B'`). -/
theorem frameWidth_mono {A B A' B' : ℝ} (hA' : 0 < A') (hAA' : A' ≤ A) (hB : 0 ≤ B)
    (hBB' : B ≤ B') : frameWidth A B ≤ frameWidth A' B' := by
  rw [frameWidth_def, frameWidth_def, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Iterates of the **Frame Algorithm** (damped Richardson iteration) for a frame operator
`S : H →L[𝕜] H`, frame bounds `(A, B)`, and target vector `φ : H`:
`ψ_0 = 0` and `ψ_{k+1} = ψ_k + (2 / (B + A)) • S (φ - ψ_k)`. -/
def frameAlgIter (S : H →L[𝕜] H) (A B : ℝ) (φ : H) : ℕ → H
  | 0 => 0
  | k + 1 =>
    let ψ := frameAlgIter S A B φ k
    ψ + ((2 / (B + A) : ℝ) : 𝕜) • S (φ - ψ)

/-- Initial iterate `frameAlgIter S A B φ 0 = 0`. -/
@[simp, grind =]
theorem frameAlgIter_zero (S : H →L[𝕜] H) (A B : ℝ) (φ : H) :
    frameAlgIter S A B φ 0 = 0 := by
  rfl

/-- Recurrence step for `frameAlgIter`. -/
@[simp, grind =]
theorem frameAlgIter_succ (S : H →L[𝕜] H) (A B : ℝ) (φ : H) (k : ℕ) :
    frameAlgIter S A B φ (k + 1) =
      frameAlgIter S A B φ k + ((2 / (B + A) : ℝ) : 𝕜) • S (φ - frameAlgIter S A B φ k) := by
  rfl

/-- Operator norm contraction bound `‖1 - (2 / (B + A)) • S‖ ≤ frameWidth A B` for any symmetric
bounded operator `S` satisfying `A * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜 ≤ B * ‖x‖ ^ 2` with
`0 < A ≤ B`. -/
theorem opNorm_one_sub_smul_le_frameWidth {S : H →L[𝕜] H} {A B : ℝ}
    (hS : (S : H →ₗ[𝕜] H).IsSymmetric) (hA : 0 < A) (hAB : A ≤ B)
    (hlo : ∀ x : H, A * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜)
    (hhi : ∀ x : H, RCLike.re ⟪S x, x⟫_𝕜 ≤ B * ‖x‖ ^ 2) :
    ‖1 - ((2 / (B + A) : ℝ) : 𝕜) • S‖ ≤ frameWidth A B := by
  set c : ℝ := 2 / (B + A)
  set R : H →L[𝕜] H := 1 - (c : 𝕜) • S
  have hc_pos : 0 < c := div_pos zero_lt_two (by linarith)
  have hden : B + A ≠ 0 := by linarith
  have hR_sym : (R : H →ₗ[𝕜] H).IsSymmetric := fun x y ↦ by
    change ⟪x - (c : 𝕜) • S x, y⟫_𝕜 = ⟪x, y - (c : 𝕜) • S y⟫_𝕜
    have hSxy : ⟪S x, y⟫_𝕜 = ⟪x, S y⟫_𝕜 := hS x y
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
      hSxy]
  rw [R.norm_eq_iSup_rayleighQuotient hR_sym]
  refine ciSup_le fun x ↦ ?_
  by_cases hx : x = 0
  · simp [hx, frameWidth_nonneg hA hAB]
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hre : RCLike.re ⟪R x, x⟫_𝕜 = ‖x‖ ^ 2 - c * RCLike.re ⟪S x, x⟫_𝕜 := by
    change RCLike.re ⟪x - (c : 𝕜) • S x, x⟫_𝕜 = _
    rw [inner_sub_left, map_sub, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul,
      inner_self_eq_norm_sq]
  have h1 : 1 - c * B = -frameWidth A B := by simp only [c, frameWidth_def]; field_simp [hden]; ring
  have h2 : 1 - c * A = frameWidth A B := by simp only [c, frameWidth_def]; field_simp [hden]; ring
  have hlow := mul_le_mul_of_nonneg_left (hhi x) hc_pos.le
  have hup := mul_le_mul_of_nonneg_left (hlo x) hc_pos.le
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    abs_div, abs_sq, div_le_iff₀ hx_pos, abs_le]
  exact ⟨by rw [hre, ← neg_mul, ← h1]; linarith, by rw [hre, ← h2]; linarith⟩

/-- Geometric error bound `‖φ - frameAlgIter S A B φ k‖ ≤ (frameWidth A B) ^ k * ‖φ‖` for any
symmetric operator `S` satisfying two-sided quadratic-form bounds `(A, B)` with `0 < A ≤ B`. -/
theorem norm_sub_frameAlgIter_le_of_form_bounds {S : H →L[𝕜] H} {A B : ℝ}
    (hS : (S : H →ₗ[𝕜] H).IsSymmetric) (hA : 0 < A) (hAB : A ≤ B)
    (hlo : ∀ x : H, A * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜)
    (hhi : ∀ x : H, RCLike.re ⟪S x, x⟫_𝕜 ≤ B * ‖x‖ ^ 2) (φ : H) (k : ℕ) :
    ‖φ - frameAlgIter S A B φ k‖ ≤ (frameWidth A B) ^ k * ‖φ‖ := by
  have hop := opNorm_one_sub_smul_le_frameWidth hS hA hAB hlo hhi
  have hw_nn : 0 ≤ frameWidth A B := frameWidth_nonneg hA hAB
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : φ - frameAlgIter S A B φ (k + 1) =
        (1 - ((2 / (B + A) : ℝ) : 𝕜) • S) (φ - frameAlgIter S A B φ k) := by
      rw [frameAlgIter_succ, sub_apply, one_apply_eq_self, smul_apply]; abel
    rw [hstep]
    calc ‖(1 - ((2 / (B + A) : ℝ) : 𝕜) • S) (φ - frameAlgIter S A B φ k)‖
        ≤ ‖1 - ((2 / (B + A) : ℝ) : 𝕜) • S‖ * ‖φ - frameAlgIter S A B φ k‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ frameWidth A B * ((frameWidth A B) ^ k * ‖φ‖) :=
          mul_le_mul hop ih (norm_nonneg _) hw_nn
      _ = (frameWidth A B) ^ (k + 1) * ‖φ‖ := by rw [pow_succ']; ring

/-- Norm convergence `frameAlgIter S A B φ k → φ` as `k → ∞` for any symmetric operator `S`
satisfying two-sided quadratic-form bounds `(A, B)` with `0 < A ≤ B`. -/
theorem tendsto_frameAlgIter_of_form_bounds {S : H →L[𝕜] H} {A B : ℝ}
    (hS : (S : H →ₗ[𝕜] H).IsSymmetric) (hA : 0 < A) (hAB : A ≤ B)
    (hlo : ∀ x : H, A * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜)
    (hhi : ∀ x : H, RCLike.re ⟪S x, x⟫_𝕜 ≤ B * ‖x‖ ^ 2) (φ : H) :
    Tendsto (frameAlgIter S A B φ) atTop (𝓝 φ) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hrate : Tendsto (fun k : ℕ ↦ (frameWidth A B) ^ k * ‖φ‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (frameWidth_nonneg hA hAB)
      (frameWidth_lt_one hA hAB)).mul_const ‖φ‖
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrate
    (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
  rw [dist_eq_norm, norm_sub_rev]
  exact norm_sub_frameAlgIter_le_of_form_bounds hS hA hAB hlo hhi φ k

section HilbertFrameAlg

variable {ι : Type*} [CompleteSpace H]

private lemma frameCLM_form_bounds {v : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 v A B) :
    0 < A ∧ A ≤ B ∧
      (∀ x : H, A * ‖x‖ ^ 2 ≤ RCLike.re ⟪hf.isBesselFamily.frameCLM x, x⟫_𝕜) ∧
      (∀ x : H, RCLike.re ⟪hf.isBesselFamily.frameCLM x, x⟫_𝕜 ≤ B * ‖x‖ ^ 2) :=
  ⟨(isHilbertFrame_iff.mp hf).1, (isHilbertFrame_iff.mp hf).2.1,
    fun x ↦ by
      rw [hf.isBesselFamily.re_inner_frameCLM_self]; exact ((isHilbertFrame_iff.mp hf).2.2 x).2.1,
    fun x ↦ by
      rw [hf.isBesselFamily.re_inner_frameCLM_self]; exact ((isHilbertFrame_iff.mp hf).2.2 x).2.2⟩

/-- Contraction bound `‖1 - (2 / (B + A)) • S_v‖ ≤ frameWidth A B` for the frame operator of an
`(A, B)`-Hilbert frame. -/
private theorem IsHilbertFrame.opNorm_one_sub_smul_frameCLM_le {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) :
    ‖1 - ((2 / (B + A) : ℝ) : 𝕜) • hf.isBesselFamily.frameCLM‖ ≤ frameWidth A B :=
  let ⟨hA, hAB, hlo, hhi⟩ := frameCLM_form_bounds hf
  opNorm_one_sub_smul_le_frameWidth hf.isBesselFamily.isSelfAdjoint_frameCLM.isSymmetric
    hA hAB hlo hhi

/-- Geometric error estimate for the Frame Algorithm applied to an `(A, B)`-Hilbert frame:
`‖φ - frameAlgIter hf.isBesselFamily.frameCLM A B φ k‖ ≤ (frameWidth A B) ^ k * ‖φ‖`. -/
theorem IsHilbertFrame.norm_sub_frameAlgIter_le {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (φ : H) (k : ℕ) :
    ‖φ - frameAlgIter hf.isBesselFamily.frameCLM A B φ k‖ ≤ (frameWidth A B) ^ k * ‖φ‖ :=
  let ⟨hA, hAB, hlo, hhi⟩ := frameCLM_form_bounds hf
  norm_sub_frameAlgIter_le_of_form_bounds hf.isBesselFamily.isSelfAdjoint_frameCLM.isSymmetric
    hA hAB hlo hhi φ k

/-- Strong convergence `frameAlgIter hf.isBesselFamily.frameCLM A B φ k → φ` of the Frame
Algorithm for any `(A, B)`-Hilbert frame in a complete Hilbert space. -/
theorem IsHilbertFrame.tendsto_frameAlgIter {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (φ : H) :
    Tendsto (frameAlgIter hf.isBesselFamily.frameCLM A B φ) atTop (𝓝 φ) :=
  let ⟨hA, hAB, hlo, hhi⟩ := frameCLM_form_bounds hf
  tendsto_frameAlgIter_of_form_bounds hf.isBesselFamily.isSelfAdjoint_frameCLM.isSymmetric
    hA hAB hlo hhi φ

end HilbertFrameAlg

end FrameAlgorithm

end InnerProductSpace

namespace FiniteFrame

open Filter Topology

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- Contraction bound `‖1 - (2 / (B + A)) • frameOp 𝕜 Φ‖ ≤ InnerProductSpace.frameWidth A B`
for a finite frame with bounds `(A, B)`. -/
theorem HasBounds.opNorm_one_sub_smul_frameOp_le {A B : ℝ} {Φ : ι → E} (h : HasBounds 𝕜 A B Φ) :
    ‖1 - ((2 / (B + A) : ℝ) : 𝕜) • frameOp 𝕜 Φ‖ ≤ InnerProductSpace.frameWidth A B :=
  InnerProductSpace.opNorm_one_sub_smul_le_frameWidth (isSymmetric_frameOp Φ)
    h.pos_lower h.lower_le_upper
    (fun x ↦ by rw [re_inner_frameOp_self]; exact h.lower_bound x)
    (fun x ↦ by rw [re_inner_frameOp_self]; exact h.upper_bound x)

/-- Geometric error estimate for the Frame Algorithm specialized to `FiniteFrame.frameOp 𝕜 Φ`. -/
theorem HasBounds.norm_sub_frameAlgIter_le {A B : ℝ} {Φ : ι → E} (h : HasBounds 𝕜 A B Φ)
    (φ : E) (k : ℕ) :
    ‖φ - InnerProductSpace.frameAlgIter (frameOp 𝕜 Φ) A B φ k‖ ≤
      (InnerProductSpace.frameWidth A B) ^ k * ‖φ‖ :=
  InnerProductSpace.norm_sub_frameAlgIter_le_of_form_bounds (isSymmetric_frameOp Φ)
    h.pos_lower h.lower_le_upper
    (fun x ↦ by rw [re_inner_frameOp_self]; exact h.lower_bound x)
    (fun x ↦ by rw [re_inner_frameOp_self]; exact h.upper_bound x)
    φ k

/-- Strong convergence `InnerProductSpace.frameAlgIter (frameOp 𝕜 Φ) A B φ k → φ` for any finite
frame with bounds `(A, B)`. -/
theorem HasBounds.tendsto_frameAlgIter {A B : ℝ} {Φ : ι → E} (h : HasBounds 𝕜 A B Φ) (φ : E) :
    Tendsto (InnerProductSpace.frameAlgIter (frameOp 𝕜 Φ) A B φ) atTop (𝓝 φ) :=
  InnerProductSpace.tendsto_frameAlgIter_of_form_bounds (isSymmetric_frameOp Φ)
    h.pos_lower h.lower_le_upper
    (fun x ↦ by rw [re_inner_frameOp_self]; exact h.lower_bound x)
    (fun x ↦ by rw [re_inner_frameOp_self]; exact h.upper_bound x)
    φ

end FiniteFrame

namespace InnerProductSpace

/-! ### Nontrivial witnesses and sharpness counterexamples on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- Anisotropic orthogonal frame `(e₀, 2 e₁)` on `EuclideanSpace ℂ (Fin 2)`. -/
def anisoComplexFinTwo : Fin 2 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 2]

/-- First coordinate vector `e₀` of `anisoComplexFinTwo`. -/
@[simp, grind =]
theorem anisoComplexFinTwo_zero : anisoComplexFinTwo 0 = WithLp.toLp 2 ![1, 0] := by rfl

/-- Second coordinate vector `2 e₁` of `anisoComplexFinTwo`. -/
@[simp, grind =]
theorem anisoComplexFinTwo_one : anisoComplexFinTwo 1 = WithLp.toLp 2 ![0, 2] := by rfl

/-- Canonical dual `(e₀, (1 / 2) e₁)` of `anisoComplexFinTwo` on `EuclideanSpace ℂ (Fin 2)`. -/
def anisoDualComplexFinTwo : Fin 2 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, (1 / 2 : ℂ)]

/-- First coordinate vector `e₀` of `anisoDualComplexFinTwo`. -/
@[simp, grind =]
theorem anisoDualComplexFinTwo_zero : anisoDualComplexFinTwo 0 = WithLp.toLp 2 ![1, 0] := by rfl

/-- Second coordinate vector `(1 / 2) e₁` of `anisoDualComplexFinTwo`. -/
@[simp, grind =]
theorem anisoDualComplexFinTwo_one :
    anisoDualComplexFinTwo 1 = WithLp.toLp 2 ![0, (1 / 2 : ℂ)] := by rfl

private lemma inner_anisoComplex_zero (x : EuclideanSpace ℂ (Fin 2)) :
    ⟪anisoComplexFinTwo 0, x⟫_ℂ = x 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]

private lemma inner_anisoComplex_one (x : EuclideanSpace ℂ (Fin 2)) :
    ⟪anisoComplexFinTwo 1, x⟫_ℂ = 2 * x 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, map_ofNat]; ring

/-- `anisoDualComplexFinTwo` is a `(1 / 4, 1)`-Hilbert frame on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isHilbertFrame_anisoDualComplexFinTwo :
    IsHilbertFrame ℂ anisoDualComplexFinTwo (1 / 4) 1 := by
  refine isHilbertFrame_iff.mpr ⟨by norm_num, by norm_num, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
  rw [tsum_fintype, Fin.sum_univ_two]
  have h0 : ⟪anisoDualComplexFinTwo 0, x⟫_ℂ = x 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  have h1 : ⟪anisoDualComplexFinTwo 1, x⟫_ℂ = (1 / 2 : ℂ) * x 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, map_ofNat]; ring
  rw [h0, h1, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, mul_pow,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  norm_num
  constructor <;> nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]

/-- `anisoComplexFinTwo` has finite frame bounds `(1, 4)` on `EuclideanSpace ℂ (Fin 2)`. -/
theorem hasBounds_anisoComplexFinTwo : FiniteFrame.HasBounds ℂ 1 4 anisoComplexFinTwo :=
  FiniteFrame.hasBounds_iff.mpr ⟨by norm_num, by norm_num, fun x ↦ by
    rw [Fin.sum_univ_two, inner_anisoComplex_zero, inner_anisoComplex_one, norm_mul,
      RCLike.norm_ofNat, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num; constructor <;> nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]⟩

/-- `anisoComplexFinTwo` is a `(1, 4)`-Hilbert frame on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isHilbertFrame_anisoComplexFinTwo : IsHilbertFrame ℂ anisoComplexFinTwo 1 4 :=
  FiniteFrame.hasBounds_iff_isHilbertFrame.mp hasBounds_anisoComplexFinTwo

/-- The frame width of `(1, 4)` equals `3 / 5`. -/
theorem frameWidth_anisoComplexFinTwo : frameWidth 1 4 = 3 / 5 := by
  rw [frameWidth_def]; norm_num

/-- Explicit geometric rate bound `(3 / 5) ^ k` for the Frame Algorithm on `anisoComplexFinTwo`. -/
theorem norm_sub_frameAlgIter_anisoComplexFinTwo_le (φ : EuclideanSpace ℂ (Fin 2)) (k : ℕ) :
    ‖φ - frameAlgIter (FiniteFrame.frameOp ℂ anisoComplexFinTwo) 1 4 φ k‖ ≤
      (3 / 5 : ℝ) ^ k * ‖φ‖ := by
  simpa only [frameWidth_anisoComplexFinTwo] using
    hasBounds_anisoComplexFinTwo.norm_sub_frameAlgIter_le φ k

/-- Convergence of the Frame Algorithm on `anisoComplexFinTwo` for every `φ`. -/
theorem tendsto_frameAlgIter_anisoComplexFinTwo (φ : EuclideanSpace ℂ (Fin 2)) :
    Tendsto (frameAlgIter (FiniteFrame.frameOp ℂ anisoComplexFinTwo) 1 4 φ) atTop (𝓝 φ) :=
  hasBounds_anisoComplexFinTwo.tendsto_frameAlgIter φ

/-- Sharpness of the Frame Algorithm rate `3 / 5`: at `φ = (1, 1)` and `k = 1`,
`‖φ - ψ₁‖ = (3 / 5) * ‖φ‖`. -/
theorem norm_sub_frameAlgIter_anisoComplexFinTwo_one_eq :
    let φ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
    ‖φ - frameAlgIter (FiniteFrame.frameOp ℂ anisoComplexFinTwo) 1 4 φ 1‖ = (3 / 5 : ℝ) * ‖φ‖ := by
  intro φ
  have hS : FiniteFrame.frameOp ℂ anisoComplexFinTwo φ = WithLp.toLp 2 ![1, 4] := by
    ext j
    rw [FiniteFrame.frameOp_apply, Fin.sum_univ_two, inner_anisoComplex_zero,
      inner_anisoComplex_one]
    fin_cases j <;> simp [φ]; norm_num
  have hψ1 : frameAlgIter (FiniteFrame.frameOp ℂ anisoComplexFinTwo) 1 4 φ 1 =
      WithLp.toLp 2 ![(2 / 5 : ℂ), (8 / 5 : ℂ)] := by
    rw [frameAlgIter_succ, frameAlgIter_zero, zero_add, sub_zero, hS]
    ext j; fin_cases j <;> simp <;> norm_num
  have hdiff : φ - frameAlgIter (FiniteFrame.frameOp ℂ anisoComplexFinTwo) 1 4 φ 1 =
      WithLp.toLp 2 ![(3 / 5 : ℂ), (-3 / 5 : ℂ)] := by
    rw [hψ1]; ext j; fin_cases j <;> simp [φ] <;> norm_num
  have hnorm_diff : ‖φ - frameAlgIter (FiniteFrame.frameOp ℂ anisoComplexFinTwo) 1 4 φ 1‖ ^ 2 =
      ((3 / 5 : ℝ) * ‖φ‖) ^ 2 := by
    rw [hdiff, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [φ, norm_neg]; norm_num
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hnorm_diff

/-- Tight-frame reconstruction witness on the Mercedes-Benz `(3 / 2)`-tight frame. -/
theorem hasSum_mercedesBenzFrame_tight (x : EuclideanSpace ℂ (Fin 2)) :
    HasSum (fun i : Fin 3 ↦ (((3 / 2 : ℝ)⁻¹ : ℝ) : ℂ) • ⟪mercedesBenzFrame i, x⟫_ℂ •
      mercedesBenzFrame i) x :=
  isTightFrame_mercedesBenzFrame.hasSum_inner_smul x

/-- Unconditional dual reconstruction for `(anisoComplexFinTwo, anisoDualComplexFinTwo)` on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem hasSum_anisoComplexFinTwo_dual (x : EuclideanSpace ℂ (Fin 2)) :
    HasSum (fun i : Fin 2 ↦ ⟪anisoComplexFinTwo i, x⟫_ℂ • anisoDualComplexFinTwo i) x := by
  have hsum : ∑ i : Fin 2, ⟪anisoComplexFinTwo i, x⟫_ℂ • anisoDualComplexFinTwo i = x := by
    ext j; rw [Fin.sum_univ_two, inner_anisoComplex_zero, inner_anisoComplex_one]
    fin_cases j <;> simp; ring
  simpa only [hsum] using
    hasSum_fintype (fun i : Fin 2 ↦ ⟪anisoComplexFinTwo i, x⟫_ℂ • anisoDualComplexFinTwo i)

/-- Transposed dual reconstruction for `(anisoDualComplexFinTwo, anisoComplexFinTwo)` via
adjoint duality (`hasSum_inner_smul_eq_iff_adjoint`). -/
theorem hasSum_anisoDualComplexFinTwo_dual (x : EuclideanSpace ℂ (Fin 2)) :
    HasSum (fun i : Fin 2 ↦ ⟪anisoDualComplexFinTwo i, x⟫_ℂ • anisoComplexFinTwo i) x :=
  (hasSum_inner_smul_eq_iff_adjoint isHilbertFrame_anisoComplexFinTwo.isBesselFamily
    isHilbertFrame_anisoDualComplexFinTwo.isBesselFamily).mp hasSum_anisoComplexFinTwo_dual x

end Witnesses

end InnerProductSpace
