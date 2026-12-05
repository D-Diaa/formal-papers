module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Real.Sqrt

/-!
# Broken $L^2$ Spaces, Upwind Facet Traces, and the $H(\mathrm{div})$ Integration-by-Parts Identity

This module develops broken finite element $L^2$ inner products and norms, directional upwind and
downwind facet traces, Euclidean tensor jumps $\llbracket \mathbf{v} \otimes \mathbf{n} \rrbracket$
measured in the canonical `Matrix.Norms.Frobenius` norm from `TauCeti.Analysis.Matrix.Frobenius`,
spatially varying facet flux operators $P_F^+, P_F^- : L^2(F) \to L^2(F)$ representing
multiplication by $(\boldsymbol{\beta} \cdot \mathbf{n}_F)_+^{1/2}$ and
$(\boldsymbol{\beta} \cdot \mathbf{n}_F)_-^{1/2}$ (with constant-per-facet specialization
`constPosFluxOp`/`constNegFluxOp`), the upwind jump seminorm $|\mathbf{v}|_{\boldsymbol{\beta}}$,
the broken upwind integration-by-parts identity
$(\mathbf{v} \otimes \boldsymbol{\beta}, \nabla \mathbf{v})_h
  - \langle (\boldsymbol{\beta} \cdot \mathbf{n}) \hat{\mathbf{v}}, \mathbf{v} \rangle_h
  = -\frac{1}{2} |\mathbf{v}|_{\boldsymbol{\beta}}^2$,
and facet jump rewriting identities for upwind $H(\mathrm{div})$ error analysis.

## Main declarations

* `FiniteElement.brokenInner`, `FiniteElement.brokenNormSq`, `FiniteElement.brokenNorm`,
  `FiniteElement.brokenBdryInner`, `FiniteElement.abs_brokenInner_le`,
  `FiniteElement.brokenNorm_add_le`, `FiniteElement.brokenNorm_sub_le`.
* `FiniteElement.upwindTrace`, `FiniteElement.downwindTrace`,
  `FiniteElement.smul_upwindTrace_neg_swap`, `FiniteElement.inner_upwindTrace_two_sides`.
* `FiniteElement.outerProduct`, `FiniteElement.facetJump`, `FiniteElement.bdryFacetJump`,
  `FiniteElement.frobenius_norm_sq_outerProduct`,
  `FiniteElement.frobenius_norm_sq_facetJump_of_unit_normal`,
  `FiniteElement.frobenius_norm_sq_bdryFacetJump_of_unit_normal`.
* `FiniteElement.upwind_interior_facet_identity`, `FiniteElement.upwind_bdry_facet_identity`,
  `FiniteElement.upwind_interior_facet_tensorJump_identity`.
* `FiniteElement.constPosFluxOp`, `FiniteElement.constNegFluxOp`,
  `FiniteElement.norm_sq_constPosFluxOp_add_constNegFluxOp`,
  `FiniteElement.norm_sq_constPosFluxOp_sub_constNegFluxOp`,
  `FiniteElement.inner_constPosFluxOp_sub_constNegFluxOp_eq_upwindTrace`,
  `FiniteElement.upwind_interior_facet_op_identity`,
  `FiniteElement.upwind_bdry_facet_op_identity`.
* `FiniteElement.upwindJumpSeminormSq`, `FiniteElement.upwindJumpSeminorm`,
  `FiniteElement.upwindJumpSeminorm_add_le`, `FiniteElement.upwindJumpSeminormSq_constFlux`,
  `FiniteElement.upwindBdryInner`, `FiniteElement.upwindBdryInner_constFlux`.
* `FiniteElement.upwind_broken_ibp_identity`, `FiniteElement.upwind_broken_coercive_identity`,
  `FiniteElement.upwind_broken_ibp_identity_of_brokenBdryInner`,
  `FiniteElement.upwindBdryInner_sub_eq_sum_intFacet`,
  `FiniteElement.neg_upwindBdryInner_sub_eq_sum_intFacet`,
  `FiniteElement.upwindBdryInner_eq_zero_of_singleValued_right`,
  `FiniteElement.upwindBdryInner_eq_sub_singleValued_right`.
* `FiniteElement.exists_twoElement_upwind_ibp_pos_jump`,
  `FiniteElement.exists_twoElement_upwind_ibp_zero_jump`,
  `FiniteElement.exists_twoElement_signChanging_upwind_ibp`.
-/

public section

namespace FiniteElement

open scoped Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### 1. Broken Volume and Boundary $L^2$ Inner Products and Norms -/

section BrokenNorm

variable {Elem : Type*} [Fintype Elem] {V : Elem → Type*} [∀ T, NormedAddCommGroup (V T)]

/-- Squared broken volume $L^2$ norm `‖v‖_Ω^2 = ∑ T, ‖v T‖^2` across mesh elements. -/
@[expose]
def brokenNormSq (v : ∀ T : Elem, V T) : ℝ := ∑ T : Elem, ‖v T‖ ^ 2

/-- Broken volume $L^2$ norm `‖v‖_Ω = (∑ T, ‖v T‖^2)^{1/2}` across mesh elements. -/
@[expose]
noncomputable def brokenNorm (v : ∀ T : Elem, V T) : ℝ := Real.sqrt (brokenNormSq v)

theorem brokenNormSq_def (v : ∀ T : Elem, V T) : brokenNormSq v = ∑ T : Elem, ‖v T‖ ^ 2 := rfl

theorem brokenNorm_def (v : ∀ T : Elem, V T) : brokenNorm v = Real.sqrt (brokenNormSq v) := rfl

theorem brokenNormSq_nonneg (v : ∀ T : Elem, V T) : 0 ≤ brokenNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp] theorem brokenNormSq_zero : brokenNormSq (0 : ∀ T : Elem, V T) = 0 := by
  simp [brokenNormSq_def]

@[simp] theorem brokenNormSq_neg (v : ∀ T : Elem, V T) : brokenNormSq (-v) = brokenNormSq v := by
  simp [brokenNormSq_def]

theorem brokenNorm_nonneg (v : ∀ T : Elem, V T) : 0 ≤ brokenNorm v := Real.sqrt_nonneg _

@[simp] theorem brokenNorm_zero : brokenNorm (0 : ∀ T : Elem, V T) = 0 := by simp [brokenNorm_def]

@[simp] theorem brokenNorm_neg (v : ∀ T : Elem, V T) : brokenNorm (-v) = brokenNorm v := by
  simp [brokenNorm_def]

@[simp] theorem sq_brokenNorm (v : ∀ T : Elem, V T) : brokenNorm v ^ 2 = brokenNormSq v :=
  Real.sq_sqrt (brokenNormSq_nonneg v)

theorem brokenNorm_sub_comm (u v : ∀ T : Elem, V T) : brokenNorm (u - v) = brokenNorm (v - u) := by
  rw [← neg_sub v u, brokenNorm_neg]

theorem brokenNormSq_eq_zero_iff {v : ∀ T : Elem, V T} : brokenNormSq v = 0 ↔ v = 0 := by
  rw [brokenNormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h ↦ funext fun T ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (h T (Finset.mem_univ T))), ?_⟩
  rintro rfl T _; simp

theorem brokenNorm_eq_zero_iff {v : ∀ T : Elem, V T} : brokenNorm v = 0 ↔ v = 0 := by
  rw [brokenNorm_def, Real.sqrt_eq_zero (brokenNormSq_nonneg v), brokenNormSq_eq_zero_iff]

end BrokenNorm

section BrokenInner

variable {Elem : Type*} [Fintype Elem] {V : Elem → Type*}
  [∀ T, NormedAddCommGroup (V T)] [∀ T, InnerProductSpace ℝ (V T)]

/-- Broken volume $L^2$ inner product `(u, v)_h = ∑ T, ⟪u T, v T⟫` across mesh elements. -/
@[expose]
def brokenInner (u v : ∀ T : Elem, V T) : ℝ := ∑ T : Elem, ⟪u T, v T⟫

/-- Broken element-boundary $L^2$ inner product `⟨v, w⟩_h = ∑ T, ⟪v T, w T⟫` summed over the
boundaries `∂T` of all mesh elements; definitionally equal to `brokenInner` when instantiated
on element-boundary trace spaces `V T = L^2(∂T)`. -/
@[expose]
def brokenBdryInner (v w : ∀ T : Elem, V T) : ℝ := ∑ T : Elem, ⟪v T, w T⟫

theorem brokenInner_def (u v : ∀ T : Elem, V T) : brokenInner u v = ∑ T : Elem, ⟪u T, v T⟫ := rfl

theorem brokenBdryInner_def (v w : ∀ T : Elem, V T) :
    brokenBdryInner v w = ∑ T : Elem, ⟪v T, w T⟫ := rfl

theorem brokenBdryInner_eq_brokenInner (v w : ∀ T : Elem, V T) :
    brokenBdryInner v w = brokenInner v w := rfl

theorem brokenInner_self (v : ∀ T : Elem, V T) : brokenInner v v = brokenNormSq v := by
  simp only [brokenInner_def, brokenNormSq_def, real_inner_self_eq_norm_sq]

theorem brokenInner_comm (u v : ∀ T : Elem, V T) : brokenInner u v = brokenInner v u := by
  simp only [brokenInner_def, real_inner_comm]

@[simp] theorem brokenInner_zero_left (v : ∀ T : Elem, V T) : brokenInner 0 v = 0 := by
  simp [brokenInner_def]

@[simp] theorem brokenInner_zero_right (u : ∀ T : Elem, V T) : brokenInner u 0 = 0 := by
  simp [brokenInner_def]

theorem brokenInner_add_left (u₁ u₂ v : ∀ T : Elem, V T) :
    brokenInner (u₁ + u₂) v = brokenInner u₁ v + brokenInner u₂ v := by
  simp only [brokenInner_def, Pi.add_apply, inner_add_left, Finset.sum_add_distrib]

theorem brokenInner_add_right (u v₁ v₂ : ∀ T : Elem, V T) :
    brokenInner u (v₁ + v₂) = brokenInner u v₁ + brokenInner u v₂ := by
  simp only [brokenInner_def, Pi.add_apply, inner_add_right, Finset.sum_add_distrib]

theorem brokenInner_sub_left (u₁ u₂ v : ∀ T : Elem, V T) :
    brokenInner (u₁ - u₂) v = brokenInner u₁ v - brokenInner u₂ v := by
  simp only [brokenInner_def, Pi.sub_apply, inner_sub_left, Finset.sum_sub_distrib]

theorem brokenInner_sub_right (u v₁ v₂ : ∀ T : Elem, V T) :
    brokenInner u (v₁ - v₂) = brokenInner u v₁ - brokenInner u v₂ := by
  simp only [brokenInner_def, Pi.sub_apply, inner_sub_right, Finset.sum_sub_distrib]

@[simp] theorem brokenInner_neg_left (u v : ∀ T : Elem, V T) :
    brokenInner (-u) v = -brokenInner u v := by
  simp only [brokenInner_def, Pi.neg_apply, inner_neg_left, Finset.sum_neg_distrib]

@[simp] theorem brokenInner_neg_right (u v : ∀ T : Elem, V T) :
    brokenInner u (-v) = -brokenInner u v := by
  simp only [brokenInner_def, Pi.neg_apply, inner_neg_right, Finset.sum_neg_distrib]

theorem brokenInner_smul_left (c : ℝ) (u v : ∀ T : Elem, V T) :
    brokenInner (c • u) v = c * brokenInner u v := by
  simp only [brokenInner_def, Pi.smul_apply, real_inner_smul_left, Finset.mul_sum]

theorem brokenInner_smul_right (c : ℝ) (u v : ∀ T : Elem, V T) :
    brokenInner u (c • v) = c * brokenInner u v := by
  simp only [brokenInner_def, Pi.smul_apply, real_inner_smul_right, Finset.mul_sum]

theorem brokenNormSq_smul (c : ℝ) (v : ∀ T : Elem, V T) :
    brokenNormSq (c • v) = c ^ 2 * brokenNormSq v := by
  simp only [brokenNormSq_def, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Finset.mul_sum]

theorem brokenNorm_smul (c : ℝ) (v : ∀ T : Elem, V T) :
    brokenNorm (c • v) = |c| * brokenNorm v := by
  rw [brokenNorm_def, brokenNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← brokenNorm_def]

theorem brokenNormSq_add (u v : ∀ T : Elem, V T) :
    brokenNormSq (u + v) = brokenNormSq u + 2 * brokenInner u v + brokenNormSq v := by
  rw [← brokenInner_self, brokenInner_add_left, brokenInner_add_right, brokenInner_add_right,
    brokenInner_self, brokenInner_self, brokenInner_comm v u]; ring

theorem brokenNormSq_sub (u v : ∀ T : Elem, V T) :
    brokenNormSq (u - v) = brokenNormSq u - 2 * brokenInner u v + brokenNormSq v := by
  rw [← brokenInner_self, brokenInner_sub_left, brokenInner_sub_right, brokenInner_sub_right,
    brokenInner_self, brokenInner_self, brokenInner_comm v u]; ring

/-- Cauchy–Schwarz inequality for the broken volume $L^2$ inner product:
`|(u, v)_h| ≤ ‖u‖_Ω ‖v‖_Ω`. -/
theorem abs_brokenInner_le (u v : ∀ T : Elem, V T) :
    |brokenInner u v| ≤ brokenNorm u * brokenNorm v := by
  calc |brokenInner u v|
    _ ≤ ∑ T : Elem, |⟪u T, v T⟫| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ T : Elem, ‖u T‖ * ‖v T‖ :=
        Finset.sum_le_sum fun T _ ↦ abs_real_inner_le_norm (u T) (v T)
    _ ≤ Real.sqrt (∑ T : Elem, ‖u T‖ ^ 2) * Real.sqrt (∑ T : Elem, ‖v T‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun T ↦ ‖u T‖) (fun T ↦ ‖v T‖)
    _ = brokenNorm u * brokenNorm v := rfl

theorem brokenInner_le (u v : ∀ T : Elem, V T) :
    brokenInner u v ≤ brokenNorm u * brokenNorm v := (le_abs_self _).trans (abs_brokenInner_le u v)

/-- Triangle inequality for the broken volume $L^2$ norm: `‖u + v‖_Ω ≤ ‖u‖_Ω + ‖v‖_Ω`. -/
theorem brokenNorm_add_le (u v : ∀ T : Elem, V T) :
    brokenNorm (u + v) ≤ brokenNorm u + brokenNorm v := by
  have hsq : brokenNorm (u + v) ^ 2 ≤ (brokenNorm u + brokenNorm v) ^ 2 := by
    rw [sq_brokenNorm, brokenNormSq_add]
    nlinarith [brokenInner_le u v, sq_brokenNorm u, sq_brokenNorm v]
  exact le_of_sq_le_sq hsq (add_nonneg (brokenNorm_nonneg u) (brokenNorm_nonneg v))

theorem brokenNorm_sub_le (u v : ∀ T : Elem, V T) :
    brokenNorm (u - v) ≤ brokenNorm u + brokenNorm v := by
  rw [sub_eq_add_neg]; simpa only [brokenNorm_neg] using brokenNorm_add_le u (-v)

theorem abs_brokenNorm_sub_le (u v : ∀ T : Elem, V T) :
    |brokenNorm u - brokenNorm v| ≤ brokenNorm (u - v) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h := brokenNorm_add_le (u - v) v; rw [sub_add_cancel] at h; linarith
  · have h := brokenNorm_add_le (v - u) u; rw [sub_add_cancel, brokenNorm_sub_comm] at h; linarith

end BrokenInner

/-! ### 2. Directional Upwind Traces and Euclidean Tensor Jumps -/

section UpwindTraces

variable {E : Type*}

/-- Directional upwind trace `\hat{v} = v_β^-`: selects `vInt` on outflow (`0 ≤ βn`) and `vExt`
on inflow (`βn < 0`). -/
@[expose]
noncomputable def upwindTrace (βn : ℝ) (vInt vExt : E) : E := if 0 ≤ βn then vInt else vExt

/-- Directional downwind trace `v_β^+`: selects `vExt` on outflow (`0 ≤ βn`) and `vInt` on
inflow (`βn < 0`). -/
@[expose]
noncomputable def downwindTrace (βn : ℝ) (vInt vExt : E) : E := if 0 ≤ βn then vExt else vInt

theorem upwindTrace_def (βn : ℝ) (vInt vExt : E) :
    upwindTrace βn vInt vExt = if 0 ≤ βn then vInt else vExt := rfl

theorem downwindTrace_def (βn : ℝ) (vInt vExt : E) :
    downwindTrace βn vInt vExt = if 0 ≤ βn then vExt else vInt := rfl

@[simp] theorem upwindTrace_of_nonneg {βn : ℝ} (h : 0 ≤ βn) (vInt vExt : E) :
    upwindTrace βn vInt vExt = vInt := by simp [upwindTrace_def, h]

@[simp] theorem upwindTrace_of_neg {βn : ℝ} (h : βn < 0) (vInt vExt : E) :
    upwindTrace βn vInt vExt = vExt := by simp [upwindTrace_def, not_le.mpr h]

@[simp] theorem downwindTrace_of_nonneg {βn : ℝ} (h : 0 ≤ βn) (vInt vExt : E) :
    downwindTrace βn vInt vExt = vExt := by simp [downwindTrace_def, h]

@[simp] theorem downwindTrace_of_neg {βn : ℝ} (h : βn < 0) (vInt vExt : E) :
    downwindTrace βn vInt vExt = vInt := by simp [downwindTrace_def, not_le.mpr h]

@[simp, grind =] theorem upwindTrace_self (βn : ℝ) (v : E) : upwindTrace βn v v = v := by
  rw [upwindTrace_def, ite_self]

@[simp, grind =] theorem downwindTrace_self (βn : ℝ) (v : E) : downwindTrace βn v v = v := by
  rw [downwindTrace_def, ite_self]

theorem upwindTrace_neg_swap {βn : ℝ} (hβn : βn ≠ 0) (v₁ v₂ : E) :
    upwindTrace (-βn) v₂ v₁ = upwindTrace βn v₁ v₂ := by
  rcases lt_or_gt_of_ne hβn with hlt | hgt
  · rw [upwindTrace_of_neg hlt, upwindTrace_of_nonneg (neg_nonneg.mpr hlt.le)]
  · rw [upwindTrace_of_nonneg hgt.le, upwindTrace_of_neg (neg_lt_zero.mpr hgt)]

section Additive
variable [AddCommGroup E]
theorem upwindTrace_zero (βn : ℝ) : upwindTrace βn (0 : E) 0 = 0 := upwindTrace_self βn 0

theorem upwindTrace_add (βn : ℝ) (u₁ u₂ v₁ v₂ : E) :
    upwindTrace βn (u₁ + v₁) (u₂ + v₂) = upwindTrace βn u₁ u₂ + upwindTrace βn v₁ v₂ := by
  by_cases h : 0 ≤ βn <;> simp [upwindTrace_def, h]

theorem upwindTrace_sub (βn : ℝ) (u₁ u₂ v₁ v₂ : E) :
    upwindTrace βn (u₁ - v₁) (u₂ - v₂) = upwindTrace βn u₁ u₂ - upwindTrace βn v₁ v₂ := by
  by_cases h : 0 ≤ βn <;> simp [upwindTrace_def, h]

@[simp] theorem upwindTrace_neg (βn : ℝ) (v₁ v₂ : E) :
    upwindTrace βn (-v₁) (-v₂) = -upwindTrace βn v₁ v₂ := by
  by_cases h : 0 ≤ βn <;> simp [upwindTrace_def, h]

theorem upwindTrace_add_downwindTrace (βn : ℝ) (vInt vExt : E) :
    upwindTrace βn vInt vExt + downwindTrace βn vInt vExt = vInt + vExt := by
  by_cases h : 0 ≤ βn
  · rw [upwindTrace_of_nonneg h, downwindTrace_of_nonneg h]
  · rw [upwindTrace_of_neg (not_le.mp h), downwindTrace_of_neg (not_le.mp h), add_comm]
end Additive

section Module
variable [AddCommGroup E] [Module ℝ E]
theorem upwindTrace_smul (βn c : ℝ) (v₁ v₂ : E) :
    upwindTrace βn (c • v₁) (c • v₂) = c • upwindTrace βn v₁ v₂ := by
  by_cases h : 0 ≤ βn <;> simp [upwindTrace_def, h]

/-- Single-valuedness of the upwind normal flux across an interior facet: negating `βn` and
swapping the two sides negates `βn • upwindTrace βn v₁ v₂`. -/
theorem smul_upwindTrace_neg_swap (βn : ℝ) (v₁ v₂ : E) :
    (-βn) • upwindTrace (-βn) v₂ v₁ = -(βn • upwindTrace βn v₁ v₂) := by
  by_cases h0 : βn = 0
  · simp [h0]
  · rw [upwindTrace_neg_swap h0, neg_smul]
end Module

section Normed
variable [NormedAddCommGroup E]
theorem norm_upwindTrace_le (βn : ℝ) (vInt vExt : E) :
    ‖upwindTrace βn vInt vExt‖ ≤ max ‖vInt‖ ‖vExt‖ := by
  by_cases h : 0 ≤ βn
  · rw [upwindTrace_of_nonneg h]; exact le_max_left _ _
  · rw [upwindTrace_of_neg (not_le.mp h)]; exact le_max_right _ _
end Normed

section InnerProduct
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Combining both sides of an interior facet with opposite outward fluxes `βn` and `-βn` yields
a single pairing of the upwind trace against the jump `w₁ - w₂`. -/
theorem inner_upwindTrace_two_sides (βn : ℝ) (u₁ u₂ w₁ w₂ : E) :
    βn * ⟪upwindTrace βn u₁ u₂, w₁⟫ + (-βn) * ⟪upwindTrace (-βn) u₂ u₁, w₂⟫ =
      βn * ⟪upwindTrace βn u₁ u₂, w₁ - w₂⟫ := by
  by_cases h0 : βn = 0
  · simp [h0]
  · rw [upwindTrace_neg_swap h0, inner_sub_right]; ring

/-- Pointwise interior-facet upwind integration-by-parts identity in any real inner product space:
`(1/2) βn (‖v₁‖² - ‖v₂‖²) - (βn ⟪v̂₁, v₁⟫ - βn ⟪v̂₂, v₂⟫) = -(1/2) |βn| ‖v₁ - v₂‖²`. -/
theorem upwind_interior_facet_identity (βn : ℝ) (v₁ v₂ : E) :
    (1 / 2 : ℝ) * βn * (‖v₁‖ ^ 2 - ‖v₂‖ ^ 2) -
      (βn * ⟪upwindTrace βn v₁ v₂, v₁⟫ + (-βn) * ⟪upwindTrace (-βn) v₂ v₁, v₂⟫) =
      -(1 / 2 : ℝ) * |βn| * ‖v₁ - v₂‖ ^ 2 := by
  rw [inner_upwindTrace_two_sides, norm_sub_sq_real]
  by_cases h : 0 ≤ βn
  · rw [upwindTrace_of_nonneg h, abs_of_nonneg h, inner_sub_right, real_inner_self_eq_norm_sq]; ring
  · have hlt : βn < 0 := not_le.mp h
    rw [upwindTrace_of_neg hlt, abs_of_neg hlt, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_comm v₂ v₁]; ring

/-- Pointwise boundary-facet upwind integration-by-parts identity (with zero inflow exterior trace):
`(1/2) βn ‖v‖² - βn ⟪upwindTrace βn v 0, v⟫ = -(1/2) |βn| ‖v‖²`. -/
theorem upwind_bdry_facet_identity (βn : ℝ) (v : E) :
    (1 / 2 : ℝ) * βn * ‖v‖ ^ 2 - βn * ⟪upwindTrace βn v 0, v⟫ = -(1 / 2 : ℝ) * |βn| * ‖v‖ ^ 2 := by
  by_cases h : 0 ≤ βn
  · rw [upwindTrace_of_nonneg h, abs_of_nonneg h, real_inner_self_eq_norm_sq]; ring
  · have hlt : βn < 0 := not_le.mp h
    rw [upwindTrace_of_neg hlt, abs_of_neg hlt, inner_zero_left]; ring
end InnerProduct

end UpwindTraces

section EuclideanTensorJump
variable {d : ℕ}
/-- Outer product `v ⊗ n` of Euclidean vectors `v, n : EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def outerProduct (v n : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ v i * n j

/-- Interior facet tensor jump `⟦v ⊗ n⟧ = v₁ ⊗ n₁ + v₂ ⊗ n₂` across an interior facet. -/
@[expose]
def facetJump (v₁ n₁ v₂ n₂ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  outerProduct v₁ n₁ + outerProduct v₂ n₂

/-- Boundary facet tensor jump `⟦v ⊗ n⟧ = v ⊗ n` on a domain boundary facet. -/
@[expose]
def bdryFacetJump (v n : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ := outerProduct v n

theorem outerProduct_def (v n : EuclideanSpace ℝ (Fin d)) :
    outerProduct v n = Matrix.of fun i j ↦ v i * n j := rfl

@[simp, grind =] theorem outerProduct_apply (v n : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    outerProduct v n i j = v i * n j := rfl

theorem facetJump_def (v₁ n₁ v₂ n₂ : EuclideanSpace ℝ (Fin d)) :
    facetJump v₁ n₁ v₂ n₂ = outerProduct v₁ n₁ + outerProduct v₂ n₂ := rfl

theorem bdryFacetJump_def (v n : EuclideanSpace ℝ (Fin d)) :
    bdryFacetJump v n = outerProduct v n := rfl

@[simp] theorem outerProduct_zero_left (n : EuclideanSpace ℝ (Fin d)) :
    outerProduct (0 : EuclideanSpace ℝ (Fin d)) n = 0 := by ext i j; simp

@[simp] theorem outerProduct_zero_right (v : EuclideanSpace ℝ (Fin d)) :
    outerProduct v (0 : EuclideanSpace ℝ (Fin d)) = 0 := by ext i j; simp

theorem outerProduct_sub_left (v₁ v₂ n : EuclideanSpace ℝ (Fin d)) :
    outerProduct (v₁ - v₂) n = outerProduct v₁ n - outerProduct v₂ n := by ext i j; simp [sub_mul]

@[simp] theorem outerProduct_neg_right (v n : EuclideanSpace ℝ (Fin d)) :
    outerProduct v (-n) = -outerProduct v n := by ext i j; simp

/-- Squared Frobenius norm of an outer product: `‖v ⊗ n‖² = ‖v‖² ‖n‖²` under
`Matrix.Norms.Frobenius`. -/
theorem frobenius_norm_sq_outerProduct (v n : EuclideanSpace ℝ (Fin d)) :
    ‖outerProduct v n‖ ^ 2 = ‖v‖ ^ 2 * ‖n‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    EuclideanSpace.norm_sq_eq v, EuclideanSpace.norm_sq_eq n, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs]; ring

theorem facetJump_of_neg_normal {v₁ n₁ v₂ n₂ : EuclideanSpace ℝ (Fin d)} (hn : n₂ = -n₁) :
    facetJump v₁ n₁ v₂ n₂ = outerProduct (v₁ - v₂) n₁ := by
  rw [facetJump_def, hn, outerProduct_neg_right, outerProduct_sub_left, sub_eq_add_neg]

theorem facetJump_eq_zero_of_eq_of_neg_normal {v n₁ n₂ : EuclideanSpace ℝ (Fin d)}
    (hn : n₂ = -n₁) : facetJump v n₁ v n₂ = 0 := by
  rw [facetJump_of_neg_normal hn, sub_self, outerProduct_zero_left]

/-- For opposite unit normals `n₂ = -n₁`, `‖n₁‖ = 1`, `‖⟦v ⊗ n⟧‖² = ‖v₁ - v₂‖²` under
`Matrix.Norms.Frobenius`. -/
theorem frobenius_norm_sq_facetJump_of_unit_normal {v₁ n₁ v₂ n₂ : EuclideanSpace ℝ (Fin d)}
    (hunit : ‖n₁‖ = 1) (hneg : n₂ = -n₁) :
    ‖facetJump v₁ n₁ v₂ n₂‖ ^ 2 = ‖v₁ - v₂‖ ^ 2 := by
  rw [facetJump_of_neg_normal hneg, frobenius_norm_sq_outerProduct, hunit]; ring

/-- For a unit boundary normal `‖n‖ = 1`, `‖v ⊗ n‖² = ‖v‖²` under `Matrix.Norms.Frobenius`. -/
theorem frobenius_norm_sq_bdryFacetJump_of_unit_normal {v n : EuclideanSpace ℝ (Fin d)}
    (hunit : ‖n‖ = 1) : ‖bdryFacetJump v n‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [bdryFacetJump_def, frobenius_norm_sq_outerProduct, hunit]; ring

/-- Euclidean tensor-jump form of the pointwise interior-facet upwind identity for opposite unit
normals `n₂ = -n₁` with `‖n₁‖ = 1`, using the canonical `Matrix.Norms.Frobenius` norm. -/
theorem upwind_interior_facet_tensorJump_identity (βn : ℝ)
    {v₁ n₁ v₂ n₂ : EuclideanSpace ℝ (Fin d)} (hunit : ‖n₁‖ = 1) (hneg : n₂ = -n₁) :
    (1 / 2 : ℝ) * βn * (‖v₁‖ ^ 2 - ‖v₂‖ ^ 2) -
      (βn * ⟪upwindTrace βn v₁ v₂, v₁⟫ + (-βn) * ⟪upwindTrace (-βn) v₂ v₁, v₂⟫) =
      -(1 / 2 : ℝ) * |βn| * ‖facetJump v₁ n₁ v₂ n₂‖ ^ 2 := by
  rw [frobenius_norm_sq_facetJump_of_unit_normal hunit hneg]
  exact upwind_interior_facet_identity βn v₁ v₂
end EuclideanTensorJump

/-! ### 3. Spatially Varying Square-Root Flux Operators and Upwind Jump Seminorm -/

section UpwindOpFlux

section Linear
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Constant-per-facet positive square-root flux operator `(max βn 0)^{1/2} · id` on `E`. -/
@[expose]
noncomputable def constPosFluxOp (βn : ℝ) : E →ₗ[ℝ] E := Real.sqrt (max βn 0) • LinearMap.id

/-- Constant-per-facet negative square-root flux operator `(max (-βn) 0)^{1/2} · id` on `E`. -/
@[expose]
noncomputable def constNegFluxOp (βn : ℝ) : E →ₗ[ℝ] E := Real.sqrt (max (-βn) 0) • LinearMap.id

@[simp] theorem constPosFluxOp_apply (βn : ℝ) (v : E) :
    constPosFluxOp βn v = Real.sqrt (max βn 0) • v := rfl

@[simp] theorem constNegFluxOp_apply (βn : ℝ) (v : E) :
    constNegFluxOp βn v = Real.sqrt (max (-βn) 0) • v := rfl

@[simp] theorem constPosFluxOp_zero : constPosFluxOp (E := E) 0 = 0 := by ext v; simp

@[simp] theorem constNegFluxOp_zero : constNegFluxOp (E := E) 0 = 0 := by ext v; simp
end Linear

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Constant-flux specialization recovers `|βn| ‖v‖² = ‖Ppos v‖² + ‖Pneg v‖²`. -/
theorem norm_sq_constPosFluxOp_add_constNegFluxOp (βn : ℝ) (v : E) :
    ‖constPosFluxOp βn v‖ ^ 2 + ‖constNegFluxOp βn v‖ ^ 2 = |βn| * ‖v‖ ^ 2 := by
  simp only [constPosFluxOp_apply, constNegFluxOp_apply, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (le_max_right _ _)]
  rcases le_or_gt 0 βn with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]; ring
  · rw [max_eq_right h.le, max_eq_left (neg_nonneg.mpr h.le), abs_of_neg h]; ring

/-- Constant-flux specialization recovers `βn ‖v‖² = ‖Ppos v‖² - ‖Pneg v‖²`. -/
theorem norm_sq_constPosFluxOp_sub_constNegFluxOp (βn : ℝ) (v : E) :
    ‖constPosFluxOp βn v‖ ^ 2 - ‖constNegFluxOp βn v‖ ^ 2 = βn * ‖v‖ ^ 2 := by
  simp only [constPosFluxOp_apply, constNegFluxOp_apply, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (le_max_right _ _)]
  rcases le_or_gt 0 βn with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  · rw [max_eq_right h.le, max_eq_left (neg_nonneg.mpr h.le)]; ring
end Normed

section InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Constant-flux specialization recovers the scalar directional upwind inner product:
`⟪Ppos u₁, Ppos w⟫ - ⟪Pneg u₂, Pneg w⟫ = βn ⟪upwindTrace βn u₁ u₂, w⟫`. -/
theorem inner_constPosFluxOp_sub_constNegFluxOp_eq_upwindTrace (βn : ℝ) (u₁ u₂ w : E) :
    ⟪constPosFluxOp βn u₁, constPosFluxOp βn w⟫ - ⟪constNegFluxOp βn u₂, constNegFluxOp βn w⟫ =
      βn * ⟪upwindTrace βn u₁ u₂, w⟫ := by
  simp only [constPosFluxOp_apply, constNegFluxOp_apply, real_inner_smul_left,
    real_inner_smul_right]
  rcases le_or_gt 0 βn with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), Real.sqrt_zero, upwindTrace_of_nonneg h,
      ← mul_assoc (Real.sqrt βn), Real.mul_self_sqrt h]; ring
  · rw [max_eq_right h.le, max_eq_left (neg_nonneg.mpr h.le), Real.sqrt_zero, upwindTrace_of_neg h,
      ← mul_assoc (Real.sqrt (-βn)), Real.mul_self_sqrt (neg_nonneg.mpr h.le)]; ring

/-- Unconditional single-facet operator-flux interior upwind identity, valid for arbitrary
(possibly sign-changing spatially varying) linear flux operators `Ppos, Pneg : E →ₗ[ℝ] E`. -/
theorem upwind_interior_facet_op_identity (Ppos Pneg : E →ₗ[ℝ] E) (v₁ v₂ : E) :
    (1 / 2 : ℝ) * ((‖Ppos v₁‖ ^ 2 - ‖Pneg v₁‖ ^ 2) - (‖Ppos v₂‖ ^ 2 - ‖Pneg v₂‖ ^ 2)) -
      (⟪Ppos v₁, Ppos (v₁ - v₂)⟫ - ⟪Pneg v₂, Pneg (v₁ - v₂)⟫) =
      -(1 / 2 : ℝ) * (‖Ppos (v₁ - v₂)‖ ^ 2 + ‖Pneg (v₁ - v₂)‖ ^ 2) := by
  rw [map_sub, map_sub, norm_sub_sq_real (Ppos v₁) (Ppos v₂), norm_sub_sq_real (Pneg v₁) (Pneg v₂),
    inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm (Pneg v₂) (Pneg v₁)]; ring

/-- Unconditional single-facet operator-flux boundary upwind identity (with zero inflow exterior
trace), valid for arbitrary linear flux operators `Ppos, Pneg : E →ₗ[ℝ] E`. -/
theorem upwind_bdry_facet_op_identity (Ppos Pneg : E →ₗ[ℝ] E) (v : E) :
    (1 / 2 : ℝ) * (‖Ppos v‖ ^ 2 - ‖Pneg v‖ ^ 2) - ⟪Ppos v, Ppos v⟫ =
      -(1 / 2 : ℝ) * (‖Ppos v‖ ^ 2 + ‖Pneg v‖ ^ 2) := by rw [real_inner_self_eq_norm_sq]; ring
end InnerProduct
end UpwindOpFlux

section UpwindSeminorm
variable {IntFacet BdryFacet : Type*} [Fintype IntFacet] [Fintype BdryFacet]
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
variable {L2Int : IntFacet → Type*} [∀ F, NormedAddCommGroup (L2Int F)] [∀ F, Module ℝ (L2Int F)]
variable {L2Bdry : BdryFacet → Type*} [∀ F, NormedAddCommGroup (L2Bdry F)]
  [∀ F, Module ℝ (L2Bdry F)]

/-- Squared upwind jump seminorm for spatially varying facet square-root flux operators
`P_F^+ = (β·n_F)_+^{1/2}` and `P_F^- = (β·n_F)_-^{1/2}`. -/
@[expose]
def upwindJumpSeminormSq (sqrtPosInt sqrtNegInt : ∀ F : IntFacet, L2Int F →ₗ[ℝ] L2Int F)
    (sqrtPosBdry sqrtNegBdry : ∀ F : BdryFacet, L2Bdry F →ₗ[ℝ] L2Bdry F)
    (jumpInt : ∀ F : IntFacet, W →ₗ[ℝ] L2Int F)
    (traceBdry : ∀ F : BdryFacet, W →ₗ[ℝ] L2Bdry F) (v : W) : ℝ :=
  (∑ F : IntFacet, (‖sqrtPosInt F (jumpInt F v)‖ ^ 2 + ‖sqrtNegInt F (jumpInt F v)‖ ^ 2)) +
    (∑ F : BdryFacet, (‖sqrtPosBdry F (traceBdry F v)‖ ^ 2 + ‖sqrtNegBdry F (traceBdry F v)‖ ^ 2))

/-- Upwind jump seminorm `|v|_β = (|v|_β²)^{1/2}`. -/
@[expose]
noncomputable def upwindJumpSeminorm
    (sqrtPosInt sqrtNegInt : ∀ F : IntFacet, L2Int F →ₗ[ℝ] L2Int F)
    (sqrtPosBdry sqrtNegBdry : ∀ F : BdryFacet, L2Bdry F →ₗ[ℝ] L2Bdry F)
    (jumpInt : ∀ F : IntFacet, W →ₗ[ℝ] L2Int F)
    (traceBdry : ∀ F : BdryFacet, W →ₗ[ℝ] L2Bdry F) (v : W) : ℝ :=
  Real.sqrt (upwindJumpSeminormSq sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry v)

variable (sqrtPosInt sqrtNegInt : ∀ F : IntFacet, L2Int F →ₗ[ℝ] L2Int F)
  (sqrtPosBdry sqrtNegBdry : ∀ F : BdryFacet, L2Bdry F →ₗ[ℝ] L2Bdry F)
  (jumpInt : ∀ F : IntFacet, W →ₗ[ℝ] L2Int F) (traceBdry : ∀ F : BdryFacet, W →ₗ[ℝ] L2Bdry F)

theorem upwindJumpSeminormSq_def (v : W) :
    upwindJumpSeminormSq sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry v =
      (∑ F : IntFacet, (‖sqrtPosInt F (jumpInt F v)‖ ^ 2 + ‖sqrtNegInt F (jumpInt F v)‖ ^ 2)) +
        (∑ F : BdryFacet,
          (‖sqrtPosBdry F (traceBdry F v)‖ ^ 2 + ‖sqrtNegBdry F (traceBdry F v)‖ ^ 2)) := rfl

theorem upwindJumpSeminorm_def (v : W) :
    upwindJumpSeminorm sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry v =
      Real.sqrt (upwindJumpSeminormSq sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry
        jumpInt traceBdry v) := rfl

theorem upwindJumpSeminormSq_nonneg (v : W) :
    0 ≤ upwindJumpSeminormSq sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry v :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem upwindJumpSeminorm_nonneg (v : W) :
    0 ≤ upwindJumpSeminorm sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry v :=
  Real.sqrt_nonneg _

@[simp] theorem sq_upwindJumpSeminorm (v : W) :
    upwindJumpSeminorm sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry v ^ 2 =
      upwindJumpSeminormSq sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry v :=
  Real.sq_sqrt (upwindJumpSeminormSq_nonneg ..)

@[simp] theorem upwindJumpSeminormSq_zero :
    upwindJumpSeminormSq sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry 0 = 0 := by
  simp [upwindJumpSeminormSq_def]

@[simp] theorem upwindJumpSeminorm_zero :
    upwindJumpSeminorm sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry 0 = 0 := by
  simp [upwindJumpSeminorm_def]

@[simp] theorem upwindJumpSeminormSq_neg (v : W) :
    upwindJumpSeminormSq sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry (-v) =
      upwindJumpSeminormSq sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry v := by
  simp [upwindJumpSeminormSq_def]

@[simp] theorem upwindJumpSeminorm_neg (v : W) :
    upwindJumpSeminorm sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry (-v) =
      upwindJumpSeminorm sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry v := by
  simp [upwindJumpSeminorm_def]

theorem upwindJumpSeminormSq_of_bdry_zero
    {sqrtPosBdry sqrtNegBdry : ∀ F : BdryFacet, L2Bdry F →ₗ[ℝ] L2Bdry F}
    (hPosBdry : ∀ F : BdryFacet, sqrtPosBdry F = 0)
    (hNegBdry : ∀ F : BdryFacet, sqrtNegBdry F = 0) (v : W) :
    upwindJumpSeminormSq sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry v =
      ∑ F : IntFacet, (‖sqrtPosInt F (jumpInt F v)‖ ^ 2 + ‖sqrtNegInt F (jumpInt F v)‖ ^ 2) := by
  simp [upwindJumpSeminormSq_def, hPosBdry, hNegBdry]

theorem upwindJumpSeminormSq_eq_zero_of_continuous
    {sqrtPosBdry sqrtNegBdry : ∀ F : BdryFacet, L2Bdry F →ₗ[ℝ] L2Bdry F} {v : W}
    (hInt : ∀ F : IntFacet, jumpInt F v = 0) (hPosBdry : ∀ F : BdryFacet, sqrtPosBdry F = 0)
    (hNegBdry : ∀ F : BdryFacet, sqrtNegBdry F = 0) :
    upwindJumpSeminormSq sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry v = 0 := by
  simp [upwindJumpSeminormSq_def, hInt, hPosBdry, hNegBdry]

private lemma norm_op_add_sq_le {X : Type*} [NormedAddCommGroup X] [Module ℝ X]
    (P : X →ₗ[ℝ] X) (T : W →ₗ[ℝ] X) (u v : W) :
    ‖P (T (u + v))‖ ^ 2 ≤ (‖P (T u)‖ + ‖P (T v)‖) ^ 2 := by
  rw [map_add, map_add]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2

/-- Triangle inequality for the upwind jump seminorm: `|u + v|_β ≤ |u|_β + |v|_β`. -/
theorem upwindJumpSeminorm_add_le (u v : W) :
    upwindJumpSeminorm sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry (u + v) ≤
      upwindJumpSeminorm sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry u +
        upwindJumpSeminorm sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry v := by
  let eval : W → (IntFacet ⊕ BdryFacet) × Bool → ℝ := fun w x ↦ match x with
    | (Sum.inl F, false) => ‖sqrtPosInt F (jumpInt F w)‖
    | (Sum.inl F, true)  => ‖sqrtNegInt F (jumpInt F w)‖
    | (Sum.inr F, false) => ‖sqrtPosBdry F (traceBdry F w)‖
    | (Sum.inr F, true)  => ‖sqrtNegBdry F (traceBdry F w)‖
  have hsq : ∀ w : W, ∑ x : (IntFacet ⊕ BdryFacet) × Bool, eval w x ^ 2 =
      upwindJumpSeminormSq sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry w := by
    intro w; rw [Fintype.sum_prod_type, Fintype.sum_sum_type, upwindJumpSeminormSq_def]
    congr 1 <;> refine Finset.sum_congr rfl fun F _ ↦ by simp [eval, add_comm]
  have hsum : upwindJumpSeminormSq sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry
        jumpInt traceBdry (u + v) ≤
      ∑ x : (IntFacet ⊕ BdryFacet) × Bool, (eval u x + eval v x) ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type, upwindJumpSeminormSq_def]
    refine add_le_add (Finset.sum_le_sum fun F _ ↦ ?_) (Finset.sum_le_sum fun F _ ↦ ?_)
    · simp only [Fintype.sum_bool, eval]
      linarith [norm_op_add_sq_le (sqrtPosInt F) (jumpInt F) u v,
        norm_op_add_sq_le (sqrtNegInt F) (jumpInt F) u v]
    · simp only [Fintype.sum_bool, eval]
      linarith [norm_op_add_sq_le (sqrtPosBdry F) (traceBdry F) u v,
        norm_op_add_sq_le (sqrtNegBdry F) (traceBdry F) u v]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt
    (Finset.univ : Finset ((IntFacet ⊕ BdryFacet) × Bool)) (eval u) (eval v)
  have hexp : ∑ x : (IntFacet ⊕ BdryFacet) × Bool, (eval u x + eval v x) ^ 2 =
      (∑ x, eval u x ^ 2) + 2 * (∑ x, eval u x * eval v x) + (∑ x, eval v x ^ 2) := by
    rw [Finset.sum_congr rfl fun x _ ↦ show (eval u x + eval v x) ^ 2 =
      eval u x ^ 2 + 2 * (eval u x * eval v x) + eval v x ^ 2 by ring]
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hexp, hsq u, hsq v] at hsum; rw [hsq u, hsq v] at hcs
  rw [upwindJumpSeminorm_def, upwindJumpSeminorm_def, upwindJumpSeminorm_def]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  nlinarith [Real.sq_sqrt (upwindJumpSeminormSq_nonneg sqrtPosInt sqrtNegInt sqrtPosBdry
    sqrtNegBdry jumpInt traceBdry u), Real.sq_sqrt (upwindJumpSeminormSq_nonneg sqrtPosInt
    sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry v)]

theorem upwindJumpSeminorm_sub_le (u v : W) :
    upwindJumpSeminorm sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry (u - v) ≤
      upwindJumpSeminorm sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry u +
        upwindJumpSeminorm sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry v := by
  rw [sub_eq_add_neg]; simpa only [upwindJumpSeminorm_neg] using
    upwindJumpSeminorm_add_le sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry u (-v)
end UpwindSeminorm

section UpwindSeminormNormedSpace
variable {IntFacet BdryFacet : Type*} [Fintype IntFacet] [Fintype BdryFacet]
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
variable {L2Int : IntFacet → Type*} [∀ F, NormedAddCommGroup (L2Int F)]
  [∀ F, NormedSpace ℝ (L2Int F)]
variable {L2Bdry : BdryFacet → Type*} [∀ F, NormedAddCommGroup (L2Bdry F)]
  [∀ F, NormedSpace ℝ (L2Bdry F)]
variable (sqrtPosInt sqrtNegInt : ∀ F : IntFacet, L2Int F →ₗ[ℝ] L2Int F)
  (sqrtPosBdry sqrtNegBdry : ∀ F : BdryFacet, L2Bdry F →ₗ[ℝ] L2Bdry F)
  (jumpInt : ∀ F : IntFacet, W →ₗ[ℝ] L2Int F) (traceBdry : ∀ F : BdryFacet, W →ₗ[ℝ] L2Bdry F)

/-- Constant-per-facet specialization of `upwindJumpSeminormSq` recovers the scalar weighted sum
`∑_{F ∈ E_h^i} |βnInt F| ‖jumpInt F v‖² + ∑_{F ∈ E_h^∂} |βnBdry F| ‖traceBdry F v‖²`. -/
theorem upwindJumpSeminormSq_constFlux (βnInt : IntFacet → ℝ) (βnBdry : BdryFacet → ℝ) (v : W) :
    upwindJumpSeminormSq (fun F ↦ constPosFluxOp (βnInt F)) (fun F ↦ constNegFluxOp (βnInt F))
        (fun F ↦ constPosFluxOp (βnBdry F)) (fun F ↦ constNegFluxOp (βnBdry F))
        jumpInt traceBdry v =
      (∑ F : IntFacet, |βnInt F| * ‖jumpInt F v‖ ^ 2) +
        (∑ F : BdryFacet, |βnBdry F| * ‖traceBdry F v‖ ^ 2) := by
  rw [upwindJumpSeminormSq_def]
  congr 1 <;> refine Finset.sum_congr rfl fun F _ ↦ norm_sq_constPosFluxOp_add_constNegFluxOp ..

theorem upwindJumpSeminormSq_smul (c : ℝ) (v : W) :
    upwindJumpSeminormSq sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry (c • v) =
      c ^ 2 *
        upwindJumpSeminormSq sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry v := by
  simp only [upwindJumpSeminormSq_def, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    mul_add, Finset.mul_sum]

theorem upwindJumpSeminorm_smul (c : ℝ) (v : W) :
    upwindJumpSeminorm sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry (c • v) =
      |c| *
        upwindJumpSeminorm sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry jumpInt traceBdry v := by
  rw [upwindJumpSeminorm_def, upwindJumpSeminormSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, ← upwindJumpSeminorm_def]
end UpwindSeminormNormedSpace

section UpwindBdryForm
variable {IntFacet BdryFacet : Type*} [Fintype IntFacet] [Fintype BdryFacet]
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
variable {L2Int : IntFacet → Type*} [∀ F, NormedAddCommGroup (L2Int F)]
  [∀ F, InnerProductSpace ℝ (L2Int F)]
variable {L2Bdry : BdryFacet → Type*} [∀ F, NormedAddCommGroup (L2Bdry F)]
  [∀ F, InnerProductSpace ℝ (L2Bdry F)]

/-- Upwind element-boundary bilinear form for spatially varying facet square-root flux operators
`P_F^+ = (β·n_F)_+^{1/2}` and `P_F^- = (β·n_F)_-^{1/2}`. -/
@[expose]
def upwindBdryInner (sqrtPosInt sqrtNegInt : ∀ F : IntFacet, L2Int F →ₗ[ℝ] L2Int F)
    (sqrtPosBdry : ∀ F : BdryFacet, L2Bdry F →ₗ[ℝ] L2Bdry F)
    (trace₁ trace₂ : ∀ F : IntFacet, W →ₗ[ℝ] L2Int F)
    (traceBdry : ∀ F : BdryFacet, W →ₗ[ℝ] L2Bdry F) (u w : W) : ℝ :=
  (∑ F : IntFacet,
      (⟪sqrtPosInt F (trace₁ F u), sqrtPosInt F (trace₁ F w - trace₂ F w)⟫ -
        ⟪sqrtNegInt F (trace₂ F u), sqrtNegInt F (trace₁ F w - trace₂ F w)⟫)) +
    (∑ F : BdryFacet, ⟪sqrtPosBdry F (traceBdry F u), sqrtPosBdry F (traceBdry F w)⟫)

variable (sqrtPosInt sqrtNegInt : ∀ F : IntFacet, L2Int F →ₗ[ℝ] L2Int F)
  (sqrtPosBdry : ∀ F : BdryFacet, L2Bdry F →ₗ[ℝ] L2Bdry F)
  (trace₁ trace₂ : ∀ F : IntFacet, W →ₗ[ℝ] L2Int F) (traceBdry : ∀ F : BdryFacet, W →ₗ[ℝ] L2Bdry F)

theorem upwindBdryInner_def (u w : W) :
    upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry u w =
      (∑ F : IntFacet,
          (⟪sqrtPosInt F (trace₁ F u), sqrtPosInt F (trace₁ F w - trace₂ F w)⟫ -
            ⟪sqrtNegInt F (trace₂ F u), sqrtNegInt F (trace₁ F w - trace₂ F w)⟫)) +
        (∑ F : BdryFacet, ⟪sqrtPosBdry F (traceBdry F u), sqrtPosBdry F (traceBdry F w)⟫) := rfl

@[simp] theorem upwindBdryInner_zero_left (w : W) :
    upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry 0 w = 0 := by
  simp [upwindBdryInner_def]

@[simp] theorem upwindBdryInner_zero_right (u : W) :
    upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry u 0 = 0 := by
  simp [upwindBdryInner_def]

theorem upwindBdryInner_of_bdry_zero {sqrtPosBdry : ∀ F : BdryFacet, L2Bdry F →ₗ[ℝ] L2Bdry F}
    (hPosBdry : ∀ F : BdryFacet, sqrtPosBdry F = 0) (u w : W) :
    upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry u w =
      ∑ F : IntFacet,
        (⟪sqrtPosInt F (trace₁ F u), sqrtPosInt F (trace₁ F w - trace₂ F w)⟫ -
          ⟪sqrtNegInt F (trace₂ F u), sqrtNegInt F (trace₁ F w - trace₂ F w)⟫) := by
  simp [upwindBdryInner_def, hPosBdry]

/-- Constant-per-facet specialization of `upwindBdryInner` recovers the scalar `upwindTrace`
form. -/
theorem upwindBdryInner_constFlux (βnInt : IntFacet → ℝ) (βnBdry : BdryFacet → ℝ) (u w : W) :
    upwindBdryInner (fun F ↦ constPosFluxOp (βnInt F)) (fun F ↦ constNegFluxOp (βnInt F))
        (fun F ↦ constPosFluxOp (βnBdry F)) trace₁ trace₂ traceBdry u w =
      (∑ F : IntFacet,
          βnInt F * ⟪upwindTrace (βnInt F) (trace₁ F u) (trace₂ F u), trace₁ F w - trace₂ F w⟫) +
        (∑ F : BdryFacet,
          βnBdry F * ⟪upwindTrace (βnBdry F) (traceBdry F u) 0, traceBdry F w⟫) := by
  rw [upwindBdryInner_def]; congr 1
  · exact Finset.sum_congr rfl fun F _ ↦ inner_constPosFluxOp_sub_constNegFluxOp_eq_upwindTrace ..
  · exact Finset.sum_congr rfl fun F _ ↦ by
      simpa [map_zero, inner_zero_left, sub_zero] using
        inner_constPosFluxOp_sub_constNegFluxOp_eq_upwindTrace (βnBdry F) (traceBdry F u) 0
          (traceBdry F w)

/-- Element-by-element two-sided expansion of `upwindBdryInner`, matching
`∑_{T ∈ T_h} ∫_{∂T} (β·n_T) û · w ds`. -/
theorem upwindBdryInner_eq_two_sides (u w : W) :
    upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry u w =
      (∑ F : IntFacet,
          ((⟪sqrtPosInt F (trace₁ F u), sqrtPosInt F (trace₁ F w)⟫ -
              ⟪sqrtNegInt F (trace₂ F u), sqrtNegInt F (trace₁ F w)⟫) +
            (⟪sqrtNegInt F (trace₂ F u), sqrtNegInt F (trace₂ F w)⟫ -
              ⟪sqrtPosInt F (trace₁ F u), sqrtPosInt F (trace₂ F w)⟫))) +
        (∑ F : BdryFacet, ⟪sqrtPosBdry F (traceBdry F u), sqrtPosBdry F (traceBdry F w)⟫) := by
  rw [upwindBdryInner_def]; congr 1
  exact Finset.sum_congr rfl fun F _ ↦ by simp only [map_sub, inner_sub_right]; ring

theorem upwindBdryInner_add_left (u₁ u₂ w : W) :
    upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry (u₁ + u₂) w =
      upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry u₁ w +
        upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry u₂ w := by
  simp only [upwindBdryInner_def, map_add, inner_add_left, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]; ring

theorem upwindBdryInner_add_right (u w₁ w₂ : W) :
    upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry u (w₁ + w₂) =
      upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry u w₁ +
        upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry u w₂ := by
  simp only [upwindBdryInner_def, map_add]
  have hI : ∀ F : IntFacet, trace₁ F w₁ + trace₁ F w₂ - (trace₂ F w₁ + trace₂ F w₂) =
      (trace₁ F w₁ - trace₂ F w₁) + (trace₁ F w₂ - trace₂ F w₂) := fun _ ↦ by abel
  simp only [hI, map_add, inner_add_right, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring

theorem upwindBdryInner_sub_left (u₁ u₂ w : W) :
    upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry (u₁ - u₂) w =
      upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry u₁ w -
        upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry u₂ w := by
  have h := upwindBdryInner_add_left sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry
    (u₁ - u₂) u₂ w
  rw [sub_add_cancel] at h; linarith

theorem upwindBdryInner_sub_right (u w₁ w₂ : W) :
    upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry u (w₁ - w₂) =
      upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry u w₁ -
        upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry u w₂ := by
  have h := upwindBdryInner_add_right sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry
    u (w₁ - w₂) w₂
  rw [sub_add_cancel] at h; linarith

@[simp] theorem upwindBdryInner_neg_left (u w : W) :
    upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry (-u) w =
      -upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry u w := by
  simpa only [zero_sub, upwindBdryInner_zero_left] using
    upwindBdryInner_sub_left sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry 0 u w

@[simp] theorem upwindBdryInner_neg_right (u w : W) :
    upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry u (-w) =
      -upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry u w := by
  simpa only [zero_sub, upwindBdryInner_zero_right] using
    upwindBdryInner_sub_right sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry u 0 w

theorem upwindBdryInner_smul_left (c : ℝ) (u w : W) :
    upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry (c • u) w =
      c * upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry u w := by
  simp only [upwindBdryInner_def, map_smul, real_inner_smul_left, mul_add, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem upwindBdryInner_smul_right (c : ℝ) (u w : W) :
    upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry u (c • w) =
      c * upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry u w := by
  simp only [upwindBdryInner_def, map_smul, ← smul_sub, real_inner_smul_right, mul_add,
    Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### 4. Broken Upwind Integration-by-Parts Identity and Facet Rewriting Identities -/

/-- Broken upwind integration-by-parts identity for spatially varying facet square-root flux
operators: `(v ⊗ β, ∇ v)_h - ⟨(β·n) v̂, v⟩_h = -(1/2) |v|_β²`. -/
theorem upwind_broken_ibp_identity (sqrtNegBdry : ∀ F : BdryFacet, L2Bdry F →ₗ[ℝ] L2Bdry F)
    {advectionTerm : ℝ} {v : W}
    (hIBP : advectionTerm = (1 / 2 : ℝ) *
      ((∑ F : IntFacet, ((‖sqrtPosInt F (trace₁ F v)‖ ^ 2 - ‖sqrtNegInt F (trace₁ F v)‖ ^ 2) -
          (‖sqrtPosInt F (trace₂ F v)‖ ^ 2 - ‖sqrtNegInt F (trace₂ F v)‖ ^ 2))) +
        (∑ F : BdryFacet,
          (‖sqrtPosBdry F (traceBdry F v)‖ ^ 2 - ‖sqrtNegBdry F (traceBdry F v)‖ ^ 2)))) :
    advectionTerm - upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry v v =
      -(1 / 2 : ℝ) * upwindJumpSeminormSq sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry
          (fun F ↦ trace₁ F - trace₂ F) traceBdry v := by
  rw [hIBP, upwindBdryInner_def, upwindJumpSeminormSq_def]
  have hInt :
      (1 / 2 : ℝ) * (∑ F : IntFacet,
          ((‖sqrtPosInt F (trace₁ F v)‖ ^ 2 - ‖sqrtNegInt F (trace₁ F v)‖ ^ 2) -
            (‖sqrtPosInt F (trace₂ F v)‖ ^ 2 - ‖sqrtNegInt F (trace₂ F v)‖ ^ 2))) -
        ∑ F : IntFacet, (⟪sqrtPosInt F (trace₁ F v), sqrtPosInt F (trace₁ F v - trace₂ F v)⟫ -
            ⟪sqrtNegInt F (trace₂ F v), sqrtNegInt F (trace₁ F v - trace₂ F v)⟫) =
      -(1 / 2 : ℝ) * ∑ F : IntFacet,
        (‖sqrtPosInt F ((trace₁ F - trace₂ F) v)‖ ^ 2 +
          ‖sqrtNegInt F ((trace₁ F - trace₂ F) v)‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun F _ ↦ by
      have hF := upwind_interior_facet_op_identity (sqrtPosInt F) (sqrtNegInt F)
        (trace₁ F v) (trace₂ F v)
      simp only [LinearMap.sub_apply]; linarith
  have hBdry :
      (1 / 2 : ℝ) * (∑ F : BdryFacet,
          (‖sqrtPosBdry F (traceBdry F v)‖ ^ 2 - ‖sqrtNegBdry F (traceBdry F v)‖ ^ 2)) -
        ∑ F : BdryFacet, ⟪sqrtPosBdry F (traceBdry F v), sqrtPosBdry F (traceBdry F v)⟫ =
      -(1 / 2 : ℝ) * ∑ F : BdryFacet,
        (‖sqrtPosBdry F (traceBdry F v)‖ ^ 2 + ‖sqrtNegBdry F (traceBdry F v)‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun F _ ↦ by
      linarith [upwind_bdry_facet_op_identity (sqrtPosBdry F) (sqrtNegBdry F) (traceBdry F v)]
  linarith

/-- Coercive sign form: `-(v ⊗ β, ∇ v)_h + ⟨(β·n) v̂, v⟩_h = (1/2) |v|_β²`. -/
theorem upwind_broken_coercive_identity (sqrtNegBdry : ∀ F : BdryFacet, L2Bdry F →ₗ[ℝ] L2Bdry F)
    {advectionTerm : ℝ} {v : W}
    (hIBP : advectionTerm = (1 / 2 : ℝ) *
      ((∑ F : IntFacet, ((‖sqrtPosInt F (trace₁ F v)‖ ^ 2 - ‖sqrtNegInt F (trace₁ F v)‖ ^ 2) -
          (‖sqrtPosInt F (trace₂ F v)‖ ^ 2 - ‖sqrtNegInt F (trace₂ F v)‖ ^ 2))) +
        (∑ F : BdryFacet,
          (‖sqrtPosBdry F (traceBdry F v)‖ ^ 2 - ‖sqrtNegBdry F (traceBdry F v)‖ ^ 2)))) :
    -advectionTerm + upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry v v =
      (1 / 2 : ℝ) * upwindJumpSeminormSq sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry
          (fun F ↦ trace₁ F - trace₂ F) traceBdry v := by
  linarith [upwind_broken_ibp_identity sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry
    sqrtNegBdry hIBP]

/-- Broken upwind IBP identity derived from an elementwise `brokenBdryInner` formula and facet
reassembly across interior and boundary facets. -/
theorem upwind_broken_ibp_identity_of_brokenBdryInner {Elem : Type*} [Fintype Elem]
    {B : Elem → Type*} [∀ T, NormedAddCommGroup (B T)] [∀ T, InnerProductSpace ℝ (B T)]
    (sqrtNegBdry : ∀ F : BdryFacet, L2Bdry F →ₗ[ℝ] L2Bdry F)
    {advectionTerm : ℝ} {v : W} {βnV bdryV : ∀ T : Elem, B T}
    (hElemIBP : advectionTerm = (1 / 2 : ℝ) * brokenBdryInner βnV bdryV)
    (hReassemble : brokenBdryInner βnV bdryV =
      (∑ F : IntFacet, ((‖sqrtPosInt F (trace₁ F v)‖ ^ 2 - ‖sqrtNegInt F (trace₁ F v)‖ ^ 2) -
          (‖sqrtPosInt F (trace₂ F v)‖ ^ 2 - ‖sqrtNegInt F (trace₂ F v)‖ ^ 2))) +
        (∑ F : BdryFacet,
          (‖sqrtPosBdry F (traceBdry F v)‖ ^ 2 - ‖sqrtNegBdry F (traceBdry F v)‖ ^ 2))) :
    advectionTerm - upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry v v =
      -(1 / 2 : ℝ) * upwindJumpSeminormSq sqrtPosInt sqrtNegInt sqrtPosBdry sqrtNegBdry
          (fun F ↦ trace₁ F - trace₂ F) traceBdry v :=
  upwind_broken_ibp_identity sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry sqrtNegBdry
    (hElemIBP.trans (congrArg ((1 / 2 : ℝ) * ·) hReassemble))

/-- Facet-jump rewriting of `⟨(β·n)(u - ŵ), e⟩_h` for single-valued `u` when `P_F^+ = 0` on
`∂Ω`. -/
theorem upwindBdryInner_sub_eq_sum_intFacet
    {sqrtPosBdry : ∀ F : BdryFacet, L2Bdry F →ₗ[ℝ] L2Bdry F}
    (hPosBdry : ∀ F : BdryFacet, sqrtPosBdry F = 0)
    {u w e : W} (hu : ∀ F : IntFacet, trace₁ F u = trace₂ F u) :
    upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry (u - w) e =
      ∑ F : IntFacet,
        (⟪sqrtPosInt F (trace₁ F u - trace₁ F w), sqrtPosInt F (trace₁ F e - trace₂ F e)⟫ -
          ⟪sqrtNegInt F (trace₁ F u - trace₂ F w), sqrtNegInt F (trace₁ F e - trace₂ F e)⟫) := by
  rw [upwindBdryInner_of_bdry_zero sqrtPosInt sqrtNegInt trace₁ trace₂ traceBdry hPosBdry]
  exact Finset.sum_congr rfl fun F _ ↦ by rw [map_sub (trace₁ F), map_sub (trace₂ F), ← hu F]

/-- Negated facet-jump rewriting `-⟨(β·n)(u - ŵ), e⟩_h` for single-valued `u` when `P_F^+ = 0` on
`∂Ω`. -/
theorem neg_upwindBdryInner_sub_eq_sum_intFacet
    {sqrtPosBdry : ∀ F : BdryFacet, L2Bdry F →ₗ[ℝ] L2Bdry F}
    (hPosBdry : ∀ F : BdryFacet, sqrtPosBdry F = 0)
    {u w e : W} (hu : ∀ F : IntFacet, trace₁ F u = trace₂ F u) :
    -upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry (u - w) e =
      ∑ F : IntFacet,
        (⟪sqrtPosInt F (trace₁ F u - trace₁ F w), sqrtPosInt F (trace₂ F e - trace₁ F e)⟫ -
          ⟪sqrtNegInt F (trace₁ F u - trace₂ F w), sqrtNegInt F (trace₂ F e - trace₁ F e)⟫) := by
  rw [upwindBdryInner_sub_eq_sum_intFacet sqrtPosInt sqrtNegInt trace₁ trace₂ traceBdry hPosBdry hu,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun F _ ↦ by
    rw [show trace₂ F e - trace₁ F e = -(trace₁ F e - trace₂ F e) by abel,
      map_neg, map_neg, inner_neg_right, inner_neg_right]; ring

/-- Vanishing of `⟨(β·n) ĝ, v_p⟩_h` against any single-valued `v_p` when `P_F^+ = 0` on `∂Ω`. -/
theorem upwindBdryInner_eq_zero_of_singleValued_right
    {sqrtPosBdry : ∀ F : BdryFacet, L2Bdry F →ₗ[ℝ] L2Bdry F}
    (hPosBdry : ∀ F : BdryFacet, sqrtPosBdry F = 0)
    (g : W) {vp : W} (hvp : ∀ F : IntFacet, trace₁ F vp = trace₂ F vp) :
    upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry g vp = 0 := by
  rw [upwindBdryInner_of_bdry_zero sqrtPosInt sqrtNegInt trace₁ trace₂ traceBdry hPosBdry]
  exact Finset.sum_eq_zero fun F _ ↦ by simp [hvp F]

/-- Subtraction of a single-valued `v_p` in the second argument of `upwindBdryInner` when
`P_F^+ = 0` on `∂Ω`: `⟨(β·n) ĝ, w⟩_h = ⟨(β·n) ĝ, w - v_p⟩_h`. -/
theorem upwindBdryInner_eq_sub_singleValued_right
    {sqrtPosBdry : ∀ F : BdryFacet, L2Bdry F →ₗ[ℝ] L2Bdry F}
    (hPosBdry : ∀ F : BdryFacet, sqrtPosBdry F = 0)
    (g w : W) {vp : W} (hvp : ∀ F : IntFacet, trace₁ F vp = trace₂ F vp) :
    upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry g w =
      upwindBdryInner sqrtPosInt sqrtNegInt sqrtPosBdry trace₁ trace₂ traceBdry g (w - vp) := by
  rw [upwindBdryInner_sub_right,
    upwindBdryInner_eq_zero_of_singleValued_right sqrtPosInt sqrtNegInt trace₁ trace₂ traceBdry
      hPosBdry g hvp, sub_zero]
end UpwindBdryForm

/-! ### 5. Concrete Two-Element Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section TwoElementWitness
private noncomputable def e0Vec : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]

private noncomputable def e1Vec : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]

private lemma norm_e0Vec : ‖e0Vec‖ = 1 := by
  have hsq : ‖e0Vec‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e0Vec, Fin.sum_univ_two]
  nlinarith [norm_nonneg e0Vec]

private lemma norm_e1Vec : ‖e1Vec‖ = 1 := by
  have hsq : ‖e1Vec‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e1Vec, Fin.sum_univ_two]
  nlinarith [norm_nonneg e1Vec]

private noncomputable def coordProj0 :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x 0, 0]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

private noncomputable def coordProj1 :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, x 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

/-- Concrete two-element witness in `ℝ²` demonstrating the broken upwind IBP identity with
strictly positive jump seminorm `|v|_β = 1 > 0` and nonvanishing tensor jump
`‖⟦v ⊗ n⟧‖² = 1` under `Matrix.Norms.Frobenius`. -/
theorem exists_twoElement_upwind_ibp_pos_jump :
    let p : Fin 2 → (Fin 2 → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ LinearMap.proj (R := ℝ) i
    let posInt := fun _ : Unit ↦ constPosFluxOp (E := EuclideanSpace ℝ (Fin 2)) 1
    let negInt := fun _ : Unit ↦ constNegFluxOp (E := EuclideanSpace ℝ (Fin 2)) 1
    let zB : Fin 2 → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    ∃ (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) (n₁ n₂ : EuclideanSpace ℝ (Fin 2)) (advTerm : ℝ),
      ‖n₁‖ = 1 ∧ n₂ = -n₁ ∧
      advTerm - upwindBdryInner posInt negInt zB (fun _ ↦ p 0) (fun _ ↦ p 1) p v v =
        -(1 / 2 : ℝ) * upwindJumpSeminormSq posInt negInt zB zB (fun _ ↦ p 0 - p 1) p v ∧
      0 < upwindJumpSeminorm posInt negInt zB zB (fun _ ↦ p 0 - p 1) p v ∧
      ‖facetJump (v 0) n₁ (v 1) n₂‖ ^ 2 = 1 := by
  intro p posInt negInt zB; let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e0Vec, 0]
  refine ⟨v, e0Vec, -e0Vec, 1 / 2, norm_e0Vec, rfl, ?_, ?_, ?_⟩
  · exact upwind_broken_ibp_identity posInt negInt zB (fun _ ↦ p 0) (fun _ ↦ p 1) p zB
      (by simp [p, posInt, negInt, zB, v, norm_e0Vec])
  · rw [upwindJumpSeminorm_def, upwindJumpSeminormSq_def]
    simp [p, posInt, negInt, zB, v, norm_e0Vec]
  · rw [frobenius_norm_sq_facetJump_of_unit_normal norm_e0Vec rfl]; simp [v, norm_e0Vec]

/-- Concrete two-element witness in `ℝ²` demonstrating that a continuous constant field satisfies
the broken upwind identity with vanishing jump seminorm `|u|_β = 0` and zero tensor jump. -/
theorem exists_twoElement_upwind_ibp_zero_jump :
    let p : Fin 2 → (Fin 2 → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ LinearMap.proj (R := ℝ) i
    let posInt := fun _ : Unit ↦ constPosFluxOp (E := EuclideanSpace ℝ (Fin 2)) 1
    let negInt := fun _ : Unit ↦ constNegFluxOp (E := EuclideanSpace ℝ (Fin 2)) 1
    let zB : Fin 2 → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    ∃ (u : Fin 2 → EuclideanSpace ℝ (Fin 2)) (n₁ n₂ : EuclideanSpace ℝ (Fin 2)),
      u ≠ 0 ∧ ‖n₁‖ = 1 ∧ n₂ = -n₁ ∧
      (0 : ℝ) - upwindBdryInner posInt negInt zB (fun _ ↦ p 0) (fun _ ↦ p 1) p u u =
        -(1 / 2 : ℝ) * upwindJumpSeminormSq posInt negInt zB zB (fun _ ↦ p 0 - p 1) p u ∧
      upwindJumpSeminorm posInt negInt zB zB (fun _ ↦ p 0 - p 1) p u = 0 ∧
      facetJump (u 0) n₁ (u 1) n₂ = 0 := by
  intro p posInt negInt zB; let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e0Vec
  refine ⟨u, e0Vec, -e0Vec, ?_, norm_e0Vec, rfl, ?_, ?_, ?_⟩
  · intro h; have hnorm : ‖e0Vec‖ = 0 := by simpa [u] using congrArg norm (congrFun h 0)
    linarith [norm_e0Vec]
  · exact upwind_broken_ibp_identity posInt negInt zB (fun _ ↦ p 0) (fun _ ↦ p 1) p zB
      (by simp [p, posInt, negInt, zB, u])
  · rw [upwindJumpSeminorm_def, upwindJumpSeminormSq_def]; simp [p, posInt, negInt, zB, u]
  · exact facetJump_eq_zero_of_eq_of_neg_normal rfl

/-- Concrete two-element witness with a **sign-changing spatially varying** facet normal flux
(outflow `+1` on coordinate 0 and inflow `-1` on coordinate 1 of `EuclideanSpace ℝ (Fin 2)`):
satisfies the broken upwind IBP identity with strictly positive positive-flux and negative-flux
jump contributions simultaneously, and is provably not representable by any constant scalar
`βn : ℝ` on the facet. -/
theorem exists_twoElement_signChanging_upwind_ibp :
    let p : Fin 2 → (Fin 2 → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ LinearMap.proj (R := ℝ) i
    let zB : Fin 2 → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    ∃ (posInt negInt : Unit → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) (advTerm : ℝ),
      (¬ ∃ c : ℝ, posInt () = constPosFluxOp c ∧ negInt () = constNegFluxOp c) ∧
      0 < ‖posInt () (v 0 - v 1)‖ ^ 2 ∧ 0 < ‖negInt () (v 0 - v 1)‖ ^ 2 ∧
      advTerm - upwindBdryInner posInt negInt zB (fun _ ↦ p 0) (fun _ ↦ p 1) p v v =
        -(1 / 2 : ℝ) * upwindJumpSeminormSq posInt negInt zB zB (fun _ ↦ p 0 - p 1) p v := by
  intro p zB; let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e0Vec, e1Vec]
  refine ⟨fun _ ↦ coordProj0, fun _ ↦ coordProj1, v, 1, ?_, ?_, ?_, ?_⟩
  · rintro ⟨c, hpos, hneg⟩
    have h0' : (1 : ℝ) = Real.sqrt (max c 0) := by
      have := congrArg
        (fun f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) ↦ (f e0Vec) 0) hpos
      simpa [coordProj0, e0Vec] using this
    have hc_pos : 0 < c := by
      by_contra hlt; rw [max_eq_right (not_lt.mp hlt), Real.sqrt_zero] at h0'; norm_num at h0'
    have h1 := congrArg
      (fun f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) ↦ (f e1Vec) 1) hneg
    simp [coordProj1, e1Vec, max_eq_right (neg_nonpos.mpr hc_pos.le)] at h1
  · have h : coordProj0 (v 0 - v 1) = e0Vec := by
      ext i; fin_cases i <;> simp [coordProj0, v, e0Vec, e1Vec]
    rw [h, norm_e0Vec]; norm_num
  · have h : coordProj1 (v 0 - v 1) = -e1Vec := by
      ext i; fin_cases i <;> simp [coordProj1, v, e0Vec, e1Vec]
    rw [h, norm_neg, norm_e1Vec]; norm_num
  · refine upwind_broken_ibp_identity (fun _ ↦ coordProj0) (fun _ ↦ coordProj1) zB
      (fun _ ↦ p 0) (fun _ ↦ p 1) p zB ?_
    have h00 : coordProj0 (v 0) = e0Vec := by ext i; fin_cases i <;> simp [coordProj0, v, e0Vec]
    have h10 : coordProj1 (v 0) = 0 := by ext i; fin_cases i <;> simp [coordProj1, v, e0Vec]
    have h01 : coordProj0 (v 1) = 0 := by ext i; fin_cases i <;> simp [coordProj0, v, e1Vec]
    have h11 : coordProj1 (v 1) = e1Vec := by ext i; fin_cases i <;> simp [coordProj1, v, e1Vec]
    simp [p, zB, h00, h10, h01, h11, norm_e0Vec, norm_e1Vec]; norm_num
end TwoElementWitness
end FiniteElement
