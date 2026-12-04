module

public import PaperLib.Geometry.Finsler.LorentzFinsler.EulerHomogeneity
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Lorentz--Finsler Conic Lagrangians, Ray-Kernel Splitting, and Lorentzian Inertia

This module introduces the Finsler proper-time functional, future indicatrix, Lorentz--Finsler
conic Lagrangians on open positive cones of real normed spaces, their orthogonal ray-kernel
splitting, the exact Aczél--Lagrange transversal deficit identity, and Sylvester Lorentzian inertia:

- **Finsler proper-time functional, future indicatrix, and conic Lagrangians**:
  `LorentzFinsler.finslerLength` ($F_L(v) = \sqrt{2 L(v)}$), `LorentzFinsler.futureIndicatrix`,
  `LorentzFinsler.futureIndicatrixBody`, and `LorentzFinsler.IsLorentzFinslerConeLagrangian`.
- **Orthogonal ray-kernel splitting, Aczél--Lagrange deficit, and Lorentzian inertia**:
  `LorentzFinsler.transversePart` and `LorentzFinsler.transverseProj` decomposing
  $E = \mathbb{R} v \oplus \mathrm{ker}(DL_v)$, the deficit identity
  $2 L(v) g_v(w, w) - (DL_v(w))^2 = 2 L(v) g_v(w_\perp, w_\perp) \le 0$, dimension-free injectivity
  of $g_v$, and finite-dimensional invertibility, nondegeneracy, and inertia $(1, \dim E - 1)$.

## Main declarations

- `LorentzFinsler.finslerLength`, `LorentzFinsler.futureIndicatrix`,
  `LorentzFinsler.futureIndicatrixBody`, `LorentzFinsler.IsLorentzFinslerConeLagrangian`,
  `LorentzFinsler.transversePart`, `LorentzFinsler.transverseProj`.
- `LorentzFinsler.IsLorentzFinslerConeLagrangian.isCompl_span_ker_fderiv`,
  `LorentzFinsler.IsLorentzFinslerConeLagrangian.two_mul_fundamentalTensor_sub_sq_eq`,
  `LorentzFinsler.IsLorentzFinslerConeLagrangian.fundamentalTensor_injective`,
  `LorentzFinsler.IsLorentzFinslerConeLagrangian.sigPos_fundamentalTensor`,
  `LorentzFinsler.IsLorentzFinslerConeLagrangian.sigNeg_fundamentalTensor`.
-/

public section

open scoped ContDiff

namespace PaperLib.LorentzFinsler

/-! ### 1. Finsler Proper-Time Functional, Future Indicatrix, and Conic Lagrangians -/

section FinslerLengthDefs
variable {E : Type*}

/-- The *Finsler proper-time functional* `F_L(v) = √(2 L(v))` (`0` wherever `L v ≤ 0`). -/
@[expose] noncomputable def finslerLength (L : E → ℝ) (v : E) : ℝ := Real.sqrt (2 * L v)

/-- Definitional function-level formula for `LorentzFinsler.finslerLength`. -/
theorem finslerLength_def (L : E → ℝ) : finslerLength L = fun v ↦ Real.sqrt (2 * L v) := rfl

/-- Pointwise evaluation `finslerLength L v = √(2 * L v)`. -/
@[simp, grind =]
theorem finslerLength_apply (L : E → ℝ) (v : E) : finslerLength L v = Real.sqrt (2 * L v) := rfl

/-- `LorentzFinsler.finslerLength` is everywhere nonnegative. -/
theorem finslerLength_nonneg (L : E → ℝ) (v : E) : 0 ≤ finslerLength L v :=
  Real.sqrt_nonneg (2 * L v)

/-- When `0 ≤ L v`, squaring `finslerLength L v` recovers `2 * L v`. -/
theorem sq_finslerLength {L : E → ℝ} {v : E} (hL : 0 ≤ L v) : finslerLength L v ^ 2 = 2 * L v :=
  Real.sq_sqrt (mul_nonneg zero_le_two hL)

/-- When `0 < L v`, `finslerLength L v` is strictly positive. -/
theorem finslerLength_pos {L : E → ℝ} {v : E} (hL : 0 < L v) : 0 < finslerLength L v :=
  Real.sqrt_pos.mpr (mul_pos two_pos hL)

/-- The *future unit indicatrix* `𝒮_C(L) = {v ∈ C | F_L(v) = 1}` of `L` in `C`. -/
@[expose] def futureIndicatrix (C : Set E) (L : E → ℝ) : Set E := {v ∈ C | finslerLength L v = 1}

/-- Definitional formula for `LorentzFinsler.futureIndicatrix`. -/
theorem futureIndicatrix_def (C : Set E) (L : E → ℝ) :
    futureIndicatrix C L = {v ∈ C | finslerLength L v = 1} := rfl

/-- Membership in `futureIndicatrix C L` holds iff `v ∈ C` and `finslerLength L v = 1`. -/
@[simp, grind =]
theorem mem_futureIndicatrix_iff {C : Set E} {L : E → ℝ} {v : E} :
    v ∈ futureIndicatrix C L ↔ v ∈ C ∧ finslerLength L v = 1 := Iff.rfl

/-- The *future indicatrix body* `ℬ_C(L) = {v ∈ C | 1 ≤ F_L(v)}` of `L` in `C`. -/
@[expose] def futureIndicatrixBody (C : Set E) (L : E → ℝ) : Set E :=
  {v ∈ C | 1 ≤ finslerLength L v}

/-- Definitional formula for `LorentzFinsler.futureIndicatrixBody`. -/
theorem futureIndicatrixBody_def (C : Set E) (L : E → ℝ) :
    futureIndicatrixBody C L = {v ∈ C | 1 ≤ finslerLength L v} := rfl

/-- Membership in `futureIndicatrixBody C L` holds iff `v ∈ C` and `1 ≤ finslerLength L v`. -/
@[simp, grind =]
theorem mem_futureIndicatrixBody_iff {C : Set E} {L : E → ℝ} {v : E} :
    v ∈ futureIndicatrixBody C L ↔ v ∈ C ∧ 1 ≤ finslerLength L v := Iff.rfl

/-- The future unit indicatrix lies inside the future indicatrix body. -/
theorem futureIndicatrix_subset_futureIndicatrixBody (C : Set E) (L : E → ℝ) :
    futureIndicatrix C L ⊆ futureIndicatrixBody C L := fun _ ⟨hv, hlen⟩ ↦ ⟨hv, hlen.symm.le⟩

end FinslerLengthDefs

section FinslerLengthSMul
variable {E : Type*} [SMul ℝ E]

/-- `finslerLength L` is positively `1`-homogeneous on `C` for positively `2`-homogeneous `L`. -/
theorem isPosHomogeneousOn_finslerLength {C : Set E} {L : E → ℝ}
    (hhom : IsPosHomogeneousOn 2 C L) : IsPosHomogeneousOn 1 C (finslerLength L) := by
  rw [isPosHomogeneousOn_iff]; intro v hv t ht
  rw [finslerLength_apply, finslerLength_apply, hhom hv ht, Real.rpow_two, smul_eq_mul,
    Real.rpow_one, smul_eq_mul, show 2 * (t ^ 2 * L v) = t ^ 2 * (2 * L v) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]

/-- Radial normalization `(finslerLength L v)⁻¹ • v` projects any `v ∈ C` with `0 < L v` onto
`futureIndicatrix C L`. -/
theorem finslerLength_inv_smul_mem_futureIndicatrix {C : Set E} {L : E → ℝ}
    (hC : IsPosCone C) (hhom : IsPosHomogeneousOn 2 C L) {v : E} (hv : v ∈ C) (hpos : 0 < L v) :
    (finslerLength L v)⁻¹ • v ∈ futureIndicatrix C L := by
  have hinv : 0 < (finslerLength L v)⁻¹ := inv_pos.mpr (finslerLength_pos hpos)
  refine ⟨hC hv hinv, ?_⟩
  rw [finslerLength_apply, hhom hv hinv, Real.rpow_two, smul_eq_mul, inv_pow,
    sq_finslerLength hpos.le, show 2 * ((2 * L v)⁻¹ * L v) = (2 * L v) * (2 * L v)⁻¹ by ring,
    mul_inv_cancel₀ (mul_pos two_pos hpos).ne', Real.sqrt_one]

end FinslerLengthSMul

section FinslerLengthCalculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fréchet derivative of `finslerLength L` at `v` with `0 < L v`: `D(F_L)_v = F_L(v)⁻¹ • DL_v`. -/
theorem hasFDerivAt_finslerLength {L : E → ℝ} {f' : E →L[ℝ] ℝ} {v : E}
    (hL : HasFDerivAt L f' v) (hpos : 0 < L v) :
    HasFDerivAt (finslerLength L) ((finslerLength L v)⁻¹ • f') v := by
  refine ((hL.const_mul 2).sqrt (mul_pos two_pos hpos).ne').congr_fderiv ?_
  ext w; simp only [finslerLength_apply, smul_apply, smul_eq_mul]
  field_simp [(Real.sqrt_pos.mpr (mul_pos two_pos hpos)).ne']

/-- When `L` is differentiable at `v` and `0 < L v`,
`fderiv ℝ (finslerLength L) v = (finslerLength L v)⁻¹ • fderiv ℝ L v`. -/
theorem fderiv_finslerLength {L : E → ℝ} {v : E} (hd : DifferentiableAt ℝ L v) (hpos : 0 < L v) :
    fderiv ℝ (finslerLength L) v = (finslerLength L v)⁻¹ • fderiv ℝ L v :=
  (hasFDerivAt_finslerLength hd.hasFDerivAt hpos).fderiv

/-- On any subset `C` where `L` is `C^n` and strictly positive, `finslerLength L` is `C^n`. -/
theorem contDiffOn_finslerLength {n : WithTop ℕ∞} {C : Set E} {L : E → ℝ}
    (hL : ContDiffOn ℝ n L C) (hpos : ∀ v ∈ C, 0 < L v) : ContDiffOn ℝ n (finslerLength L) C :=
  (contDiffOn_const.mul hL).sqrt fun v hv ↦ (mul_pos two_pos (hpos v hv)).ne'

/-- `L : E → ℝ` is a *Lorentz--Finsler conic Lagrangian* on `C` if `C` is an open positive cone
and `L` is `C^2`, positively `2`-homogeneous, strictly positive on `C`, and strictly negative
definite on `ker (fderiv ℝ L v) \ {0}` at every `v ∈ C`. -/
@[expose] def IsLorentzFinslerConeLagrangian (C : Set E) (L : E → ℝ) : Prop :=
  IsOpen C ∧ IsPosCone C ∧ ContDiffOn ℝ 2 L C ∧ IsPosHomogeneousOn 2 C L ∧ (∀ v ∈ C, 0 < L v) ∧
    ∀ v ∈ C, ∀ w ∈ LinearMap.ker (fderiv ℝ L v).toLinearMap, w ≠ 0 → fundamentalTensor L v w w < 0

/-- Definitional formula for `LorentzFinsler.IsLorentzFinslerConeLagrangian`. -/
theorem isLorentzFinslerConeLagrangian_def (C : Set E) (L : E → ℝ) :
    IsLorentzFinslerConeLagrangian C L =
      (IsOpen C ∧ IsPosCone C ∧ ContDiffOn ℝ 2 L C ∧ IsPosHomogeneousOn 2 C L ∧
        (∀ v ∈ C, 0 < L v) ∧ ∀ v ∈ C, ∀ w ∈ LinearMap.ker (fderiv ℝ L v).toLinearMap,
          w ≠ 0 → fundamentalTensor L v w w < 0) := rfl

/-- Unfolded conjunction characterizing `LorentzFinsler.IsLorentzFinslerConeLagrangian C L`. -/
@[grind =]
theorem isLorentzFinslerConeLagrangian_iff {C : Set E} {L : E → ℝ} :
    IsLorentzFinslerConeLagrangian C L ↔
      IsOpen C ∧ IsPosCone C ∧ ContDiffOn ℝ 2 L C ∧ IsPosHomogeneousOn 2 C L ∧
        (∀ v ∈ C, 0 < L v) ∧ ∀ v ∈ C, ∀ w ∈ LinearMap.ker (fderiv ℝ L v).toLinearMap,
          w ≠ 0 → fundamentalTensor L v w w < 0 := Iff.rfl

namespace IsLorentzFinslerConeLagrangian
variable {C : Set E} {L : E → ℝ}

/-- Openness of the velocity cone `C`. -/
theorem isOpen (h : IsLorentzFinslerConeLagrangian C L) : IsOpen C := h.1

/-- Positive-cone scaling invariance of `C`. -/
theorem isPosCone (h : IsLorentzFinslerConeLagrangian C L) : IsPosCone C := h.2.1

/-- `C^2` regularity of `L` on `C`. -/
theorem contDiffOn (h : IsLorentzFinslerConeLagrangian C L) : ContDiffOn ℝ 2 L C := h.2.2.1

/-- Degree-`2` positive homogeneity of `L` on `C`. -/
theorem isPosHomogeneousOn (h : IsLorentzFinslerConeLagrangian C L) : IsPosHomogeneousOn 2 C L :=
  h.2.2.2.1

/-- Strict positivity `0 < L v` for `v ∈ C`. -/
theorem pos (h : IsLorentzFinslerConeLagrangian C L) {v : E} (hv : v ∈ C) : 0 < L v :=
  h.2.2.2.2.1 v hv

/-- Strict negative definiteness of `fundamentalTensor L v` on `ker (fderiv ℝ L v) \ {0}`. -/
theorem transverse_neg (h : IsLorentzFinslerConeLagrangian C L) {v w : E} (hv : v ∈ C)
    (hw : w ∈ LinearMap.ker (fderiv ℝ L v).toLinearMap) (hw0 : w ≠ 0) :
    fundamentalTensor L v w w < 0 := h.2.2.2.2.2 v hv w hw hw0

/-- Pointwise `C^2` regularity of `L` at `v ∈ C`. -/
theorem contDiffAt (h : IsLorentzFinslerConeLagrangian C L) {v : E} (hv : v ∈ C) :
    ContDiffAt ℝ 2 L v := h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hv)

/-- Pointwise Fréchet differentiability of `L` at `v ∈ C`. -/
theorem differentiableAt (h : IsLorentzFinslerConeLagrangian C L) {v : E} (hv : v ∈ C) :
    DifferentiableAt ℝ L v :=
  (h.contDiffOn.differentiableOn two_ne_zero v hv).differentiableAt (h.isOpen.mem_nhds hv)

/-- For any Lorentz--Finsler conic Lagrangian on `C`, the origin `0` does not lie in `C`. -/
theorem zero_notMem (h : IsLorentzFinslerConeLagrangian C L) : (0 : E) ∉ C := fun h0 ↦ by
  have hscale := h.isPosHomogeneousOn h0 two_pos
  rw [smul_zero, Real.rpow_two, smul_eq_mul] at hscale; linarith [h.pos h0]

/-- Every vector `v ∈ C` is nonzero. -/
theorem ne_zero_of_mem (h : IsLorentzFinslerConeLagrangian C L) {v : E} (hv : v ∈ C) : v ≠ 0 :=
  fun hv0 ↦ h.zero_notMem (hv0 ▸ hv)

/-- Strict positivity `0 < finslerLength L v` for `v ∈ C`. -/
theorem finslerLength_pos (h : IsLorentzFinslerConeLagrangian C L) {v : E} (hv : v ∈ C) :
    0 < finslerLength L v := LorentzFinsler.finslerLength_pos (h.pos hv)

/-- Radial Euler contraction `fderiv ℝ L v v = 2 * L v` for `v ∈ C`. -/
theorem fderiv_apply_self_eq (h : IsLorentzFinslerConeLagrangian C L) {v : E} (hv : v ∈ C) :
    fderiv ℝ L v v = 2 * L v :=
  h.isPosHomogeneousOn.fderiv_apply_self_real hv (h.differentiableAt hv)

/-- Strict radial positivity `0 < fderiv ℝ L v v` for `v ∈ C`. -/
theorem fderiv_apply_self_pos (h : IsLorentzFinslerConeLagrangian C L) {v : E} (hv : v ∈ C) :
    0 < fderiv ℝ L v v := by rw [h.fderiv_apply_self_eq hv]; exact mul_pos two_pos (h.pos hv)

/-- `finslerLength L` is of class `C^2` on `C`. -/
theorem contDiffOn_finslerLength (h : IsLorentzFinslerConeLagrangian C L) :
    ContDiffOn ℝ 2 (finslerLength L) C :=
  LorentzFinsler.contDiffOn_finslerLength h.contDiffOn fun _ hv ↦ h.pos hv

/-- `finslerLength L` is positively `1`-homogeneous on `C`. -/
theorem isPosHomogeneousOn_finslerLength (h : IsLorentzFinslerConeLagrangian C L) :
    IsPosHomogeneousOn 1 C (finslerLength L) :=
  LorentzFinsler.isPosHomogeneousOn_finslerLength h.isPosHomogeneousOn

end IsLorentzFinslerConeLagrangian
end FinslerLengthCalculus

/-! ### 2. Orthogonal Ray-Kernel Splitting, Aczél--Lagrange Deficit, and Lorentzian Inertia -/

section SplittingAndSignature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The transverse component `w_⊥ = w - (DL_v(w) / (2 L(v))) • v` of `w` relative to `v`. -/
@[expose] noncomputable def transversePart (L : E → ℝ) (v w : E) : E :=
  w - (fderiv ℝ L v w / (2 * L v)) • v

/-- Definitional function-level formula for `LorentzFinsler.transversePart L v`. -/
theorem transversePart_def (L : E → ℝ) (v : E) :
    transversePart L v = fun w ↦ w - (fderiv ℝ L v w / (2 * L v)) • v := rfl

/-- Pointwise evaluation of `LorentzFinsler.transversePart L v w`. -/
@[simp, grind =]
theorem transversePart_apply (L : E → ℝ) (v w : E) :
    transversePart L v w = w - (fderiv ℝ L v w / (2 * L v)) • v := rfl

/-- Continuous linear projection `w ↦ w - (DL_v(w) / (2 L(v))) • v` onto `ker (DL_v)` along
`ℝ ∙ v`. -/
@[expose] noncomputable def transverseProj (L : E → ℝ) (v : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - ((2 * L v)⁻¹ • fderiv ℝ L v).smulRight v

/-- Definitional formula for the continuous linear map `LorentzFinsler.transverseProj L v`. -/
theorem transverseProj_def (L : E → ℝ) (v : E) :
    transverseProj L v = ContinuousLinearMap.id ℝ E - ((2 * L v)⁻¹ • fderiv ℝ L v).smulRight v :=
  rfl

/-- Applying `LorentzFinsler.transverseProj L v` to `w` computes `transversePart L v w`. -/
@[simp, grind =]
theorem transverseProj_apply (L : E → ℝ) (v w : E) :
    transverseProj L v w = transversePart L v w := by simp [transverseProj_def, div_eq_inv_mul]

/-- Every vector `w : E` decomposes as `(DL_v(w) / (2 L(v))) • v + transversePart L v w`. -/
theorem eq_smul_add_transversePart (L : E → ℝ) (v w : E) :
    w = (fderiv ℝ L v w / (2 * L v)) • v + transversePart L v w := by
  rw [transversePart_apply, add_sub_cancel]

namespace IsLorentzFinslerConeLagrangian
variable {C : Set E} {L : E → ℝ}

/-- For `v ∈ C`, `transversePart L v w` lies in `ker (fderiv ℝ L v)`. -/
theorem transversePart_mem_ker (h : IsLorentzFinslerConeLagrangian C L) {v : E} (hv : v ∈ C)
    (w : E) : transversePart L v w ∈ LinearMap.ker (fderiv ℝ L v).toLinearMap := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, transversePart_apply, map_sub, map_smul,
    h.fderiv_apply_self_eq hv, smul_eq_mul, div_mul_cancel₀ _ (mul_pos two_pos (h.pos hv)).ne',
    sub_self]

/-- `transversePart L v` annihilates the radial vector `v ∈ C`. -/
theorem transversePart_self (h : IsLorentzFinslerConeLagrangian C L) {v : E} (hv : v ∈ C) :
    transversePart L v v = 0 := by
  rw [transversePart_apply, h.fderiv_apply_self_eq hv,
    div_self (mul_pos two_pos (h.pos hv)).ne', one_smul, sub_self]

/-- Vectors in `ker (fderiv ℝ L v)` are fixed by `transversePart L v`. -/
theorem transversePart_eq_self_of_mem_ker {v w : E}
    (hw : w ∈ LinearMap.ker (fderiv ℝ L v).toLinearMap) : transversePart L v w = w := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw
  rw [transversePart_apply, hw, zero_div, zero_smul, sub_zero]

/-- Uniqueness of the decomposition `w = β • v + u` with `u ∈ ker (fderiv ℝ L v)`. -/
theorem eq_div_and_transversePart_of_mem_ker (h : IsLorentzFinslerConeLagrangian C L) {v w u : E}
    {β : ℝ} (hv : v ∈ C) (hu : u ∈ LinearMap.ker (fderiv ℝ L v).toLinearMap) (hw : w = β • v + u) :
    β = fderiv ℝ L v w / (2 * L v) ∧ u = transversePart L v w := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu
  have hβ : fderiv ℝ L v w = β * (2 * L v) := by
    rw [hw, map_add, map_smul, hu, add_zero, h.fderiv_apply_self_eq hv, smul_eq_mul]
  have hβ_eq : β = fderiv ℝ L v w / (2 * L v) :=
    (eq_div_iff (mul_pos two_pos (h.pos hv)).ne').mpr hβ.symm
  exact ⟨hβ_eq, by rw [transversePart_apply, ← hβ_eq, hw, add_sub_cancel_left]⟩

/-- `transversePart L v w = 0` if and only if `w ∈ ℝ ∙ v`. -/
theorem transversePart_eq_zero_iff (h : IsLorentzFinslerConeLagrangian C L) {v w : E}
    (hv : v ∈ C) : transversePart L v w = 0 ↔ w ∈ Submodule.span ℝ {v} := by
  rw [Submodule.mem_span_singleton]
  exact ⟨fun h0 ↦ ⟨fderiv ℝ L v w / (2 * L v), (sub_eq_zero.mp h0).symm⟩, fun ⟨c, hc⟩ ↦ by
    subst hc; rw [transversePart_apply, map_smul, h.fderiv_apply_self_eq hv, smul_eq_mul,
      mul_div_cancel_right₀ c (mul_pos two_pos (h.pos hv)).ne', sub_self]⟩

/-- **Ray-Kernel Direct-Sum Decomposition.** For `v ∈ C`, `E = (ℝ ∙ v) ⊕ ker (fderiv ℝ L v)`. -/
theorem isCompl_span_ker_fderiv (h : IsLorentzFinslerConeLagrangian C L) {v : E} (hv : v ∈ C) :
    IsCompl (Submodule.span ℝ {v}) (LinearMap.ker (fderiv ℝ L v).toLinearMap) := by
  refine IsCompl.of_eq ?_ (eq_top_iff.mpr fun w _ ↦ ?_)
  · rw [Submodule.eq_bot_iff]; intro w hw
    rcases Submodule.mem_span_singleton.mp hw.1 with ⟨c, rfl⟩
    have hker : fderiv ℝ L v (c • v) = 0 := hw.2
    rw [map_smul, h.fderiv_apply_self_eq hv, smul_eq_mul,
      mul_eq_zero_iff_right (mul_pos two_pos (h.pos hv)).ne'] at hker; simp [hker]
  · rw [eq_smul_add_transversePart L v w]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
      (h.transversePart_mem_ker hv w)

/-- **`g_v`-Orthogonality of the Ray-Kernel Splitting.** For `v ∈ C` and `u ∈ ker (fderiv ℝ L v)`,
`fundamentalTensor L v v u = 0`. -/
theorem fundamentalTensor_self_eq_zero_of_mem_ker (h : IsLorentzFinslerConeLagrangian C L)
    {v u : E} (hv : v ∈ C) (hu : u ∈ LinearMap.ker (fderiv ℝ L v).toLinearMap) :
    fundamentalTensor L v v u = 0 := by
  rw [fundamentalTensor_apply_self_left_apply h.isOpen h.isPosCone h.contDiffOn
    h.isPosHomogeneousOn hv u]; exact hu

/-- **Exact Aczél--Lagrange Transversal Deficit Identity.** For `v ∈ C` and every `w : E`,
`2 * L v * g_v(w, w) - (DL_v(w))^2 = 2 * L v * g_v(w_⊥, w_⊥)`. -/
theorem two_mul_fundamentalTensor_sub_sq_eq (h : IsLorentzFinslerConeLagrangian C L) {v : E}
    (hv : v ∈ C) (w : E) :
    2 * L v * fundamentalTensor L v w w - (fderiv ℝ L v w) ^ 2 =
      2 * L v * fundamentalTensor L v (transversePart L v w) (transversePart L v w) := by
  set α := fderiv ℝ L v w / (2 * L v)
  set u := transversePart L v w
  have hw : w = α • v + u := eq_smul_add_transversePart L v w
  have hvu : fundamentalTensor L v v u = 0 :=
    h.fundamentalTensor_self_eq_zero_of_mem_ker hv (h.transversePart_mem_ker hv w)
  have huv : fundamentalTensor L v u v = 0 := by
    rw [fundamentalTensor_symm (h.contDiffAt hv) u v, hvu]
  have hvv :=
    fundamentalTensor_apply_self_self h.isOpen h.isPosCone h.contDiffOn h.isPosHomogeneousOn hv
  have hgw : fundamentalTensor L v w w = α ^ 2 * (2 * L v) + fundamentalTensor L v u u := by
    nth_rw 1 [hw]; nth_rw 1 [hw]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hvv, hvu, huv]; ring
  rw [hgw]
  linear_combination ((α * (2 * L v) + fderiv ℝ L v w) *
    div_mul_cancel₀ (fderiv ℝ L v w) (mul_pos two_pos (h.pos hv)).ne')

/-- Nonpositivity of the Aczél--Lagrange transversal deficit:
`2 * L v * g_v(w, w) - (DL_v(w))^2 ≤ 0`. -/
theorem two_mul_fundamentalTensor_sub_sq_nonpos (h : IsLorentzFinslerConeLagrangian C L) {v : E}
    (hv : v ∈ C) (w : E) : 2 * L v * fundamentalTensor L v w w - (fderiv ℝ L v w) ^ 2 ≤ 0 := by
  rw [h.two_mul_fundamentalTensor_sub_sq_eq hv w]
  set u := transversePart L v w with hu_def
  rcases eq_or_ne u 0 with h0 | hne
  · rw [h0]; simp
  · exact mul_nonpos_of_nonneg_of_nonpos (mul_pos two_pos (h.pos hv)).le
      (h.transverse_neg hv (hu_def ▸ h.transversePart_mem_ker hv w) hne).le

/-- The transversal deficit vanishes if and only if `w ∈ ℝ ∙ v`. -/
theorem two_mul_fundamentalTensor_sub_sq_eq_zero_iff (h : IsLorentzFinslerConeLagrangian C L)
    {v w : E} (hv : v ∈ C) :
    2 * L v * fundamentalTensor L v w w - (fderiv ℝ L v w) ^ 2 = 0 ↔ w ∈ Submodule.span ℝ {v} := by
  rw [h.two_mul_fundamentalTensor_sub_sq_eq hv w,
    mul_eq_zero_iff_left (mul_pos two_pos (h.pos hv)).ne', ← h.transversePart_eq_zero_iff hv]
  set u := transversePart L v w with hu_def
  refine ⟨fun hg0 ↦ ?_, fun h0 ↦ by rw [h0]; simp⟩
  by_contra hne
  exact (h.transverse_neg hv (hu_def ▸ h.transversePart_mem_ker hv w) hne).ne hg0

/-- Strict negativity of the transversal deficit holds if and only if `w ∉ ℝ ∙ v`. -/
theorem two_mul_fundamentalTensor_sub_sq_neg_iff (h : IsLorentzFinslerConeLagrangian C L)
    {v w : E} (hv : v ∈ C) :
    2 * L v * fundamentalTensor L v w w - (fderiv ℝ L v w) ^ 2 < 0 ↔ w ∉ Submodule.span ℝ {v} := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun ⟨_, hne⟩ hmem ↦ hne ((h.two_mul_fundamentalTensor_sub_sq_eq_zero_iff hv).mpr hmem),
    fun hnot ↦ ⟨h.two_mul_fundamentalTensor_sub_sq_nonpos hv w,
      fun heq ↦ hnot ((h.two_mul_fundamentalTensor_sub_sq_eq_zero_iff hv).mp heq)⟩⟩

/-- **Dimension-Free Injectivity of the Fundamental Tensor.** At every `v ∈ C`,
`fundamentalTensor L v : E →L[ℝ] E →L[ℝ] ℝ` is injective on any normed space `E`. -/
theorem fundamentalTensor_injective (h : IsLorentzFinslerConeLagrangian C L) {v : E} (hv : v ∈ C) :
    Function.Injective (fundamentalTensor L v) := by
  change Function.Injective (fundamentalTensor L v).toLinearMap
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw
  have hdl : fderiv ℝ L v w = 0 := by
    rw [← fundamentalTensor_apply_self_right h.isOpen h.isPosCone h.contDiffOn
      h.isPosHomogeneousOn hv w, hw, zero_apply]
  by_contra hw0; have hneg := h.transverse_neg hv hdl hw0; simp [hw] at hneg

/-- The kernel of `fundamentalTensor L v` at any `v ∈ C` is trivial (`⊥`). -/
theorem ker_fundamentalTensor_eq_bot (h : IsLorentzFinslerConeLagrangian C L) {v : E} (hv : v ∈ C) :
    (fundamentalTensor L v).ker = ⊥ := LinearMap.ker_eq_bot.mpr (h.fundamentalTensor_injective hv)

/-- In finite dimensions, `fundamentalTensor L v : E →L[ℝ] E →L[ℝ] ℝ` is invertible for `v ∈ C`. -/
theorem isInvertible_fundamentalTensor [FiniteDimensional ℝ E]
    (h : IsLorentzFinslerConeLagrangian C L) {v : E} (hv : v ∈ C) :
    (fundamentalTensor L v).IsInvertible :=
  ContinuousLinearMap.isInvertible_of_injective (h.fundamentalTensor_injective hv)

/-- In finite dimensions, `(fundamentalTensor L v).toBilinForm` is nondegenerate for `v ∈ C`. -/
theorem nondegenerate_fundamentalTensor [FiniteDimensional ℝ E]
    (h : IsLorentzFinslerConeLagrangian C L) {v : E} (hv : v ∈ C) :
    (fundamentalTensor L v).toBilinForm.Nondegenerate :=
  ((fundamentalTensor L v).nondegenerate_toBilinForm_iff_injective).mpr
    (h.fundamentalTensor_injective hv)

/-- If a finite-dimensional normed space `E` admits a Lorentz--Finsler conic Lagrangian on `C` with
`v ∈ C`, then `1 ≤ Module.finrank ℝ E`. -/
theorem one_le_finrank_of_mem [FiniteDimensional ℝ E]
    (h : IsLorentzFinslerConeLagrangian C L) {v : E} (hv : v ∈ C) : 1 ≤ Module.finrank ℝ E := by
  have hcompl := Submodule.finrank_add_eq_of_isCompl (h.isCompl_span_ker_fderiv hv)
  rw [finrank_span_singleton (h.ne_zero_of_mem hv)] at hcompl; omega

/-- **Lorentzian Positive Inertia Index (`sigPos = 1`).** In finite dimensions, the quadratic form
of `fundamentalTensor L v` at any `v ∈ C` has positive Sylvester inertia index `1`. -/
theorem sigPos_fundamentalTensor [FiniteDimensional ℝ E]
    (h : IsLorentzFinslerConeLagrangian C L) {v : E} (hv : v ∈ C) :
    sigPos (fundamentalTensor L v).toBilinForm.toQuadraticMap = 1 := by
  set Q := (fundamentalTensor L v).toBilinForm.toQuadraticMap
  have hv0 : v ≠ 0 := h.ne_zero_of_mem hv
  have hpos_span : (Q.restrict (Submodule.span ℝ {v})).PosDef := by
    rintro ⟨w, hw⟩ hw0; rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    have hc0 : c ≠ 0 := fun hc ↦ Subtype.coe_ne_coe.mpr hw0 (by simp [hc])
    change 0 < fundamentalTensor L v (c • v) (c • v)
    rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
      fundamentalTensor_apply_self_self h.isOpen h.isPosCone h.contDiffOn h.isPosHomogeneousOn hv,
      ← mul_assoc]
    exact mul_pos (mul_self_pos.mpr hc0) (mul_pos two_pos (h.pos hv))
  have hle1 : 1 ≤ sigPos Q := by
    have hle := le_sigPos_of_posDef Q hpos_span; rwa [finrank_span_singleton hv0] at hle
  have hnonpos_ker : ∀ w ∈ LinearMap.ker (fderiv ℝ L v).toLinearMap, Q w ≤ 0 := fun w hw ↦ by
    rcases eq_or_ne w 0 with rfl | hw0; · simp
    · exact (h.transverse_neg hv hw hw0).le
  have hsum := QuadraticForm.sigPos_add_finrank_le_of_nonpos hnonpos_ker
  have hcompl := Submodule.finrank_add_eq_of_isCompl (h.isCompl_span_ker_fderiv hv)
  rw [finrank_span_singleton hv0] at hcompl; omega

/-- **Lorentzian Negative Inertia Index (`sigNeg = dim E - 1`).** In finite dimensions, the
quadratic form of `fundamentalTensor L v` at any `v ∈ C` has negative Sylvester inertia index
`Module.finrank ℝ E - 1`. -/
theorem sigNeg_fundamentalTensor [FiniteDimensional ℝ E]
    (h : IsLorentzFinslerConeLagrangian C L) {v : E} (hv : v ∈ C) :
    sigNeg (fundamentalTensor L v).toBilinForm.toQuadraticMap = Module.finrank ℝ E - 1 := by
  set Q := (fundamentalTensor L v).toBilinForm.toQuadraticMap
  have h2 : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hrad : Q.radical = ⊥ := by
    rw [QuadraticMap.radical_eq_ker_associated,
      QuadraticMap.associated_left_inverse ℝ (fundamentalTensor_symm (h.contDiffAt hv)),
      ContinuousLinearMap.ker_toBilinForm, h.ker_fundamentalTensor_eq_bot hv]
  have htot := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  rw [h.sigPos_fundamentalTensor hv, hrad, finrank_bot, add_zero] at htot; omega

end IsLorentzFinslerConeLagrangian
end SplittingAndSignature

end PaperLib.LorentzFinsler
