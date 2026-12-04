/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Planar Webs, Differential 1-Forms, and Abelian Relations

Foundational local theory of real-analytic (`ℝ`) and holomorphic (`ℂ`) planar `k`-webs over an
arbitrary `[RCLike 𝕜]`, built on Mathlib's canonical differential 1-form carrier
`(𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜`, exterior derivative `extDeriv`, and `Filter.Germ`.

## Main declarations

* `PaperLib.PlanarWeb.dxForm`, `PaperLib.PlanarWeb.dyForm`, `PaperLib.PlanarWeb.coeffX`,
  `PaperLib.PlanarWeb.coeffY`, `PaperLib.PlanarWeb.mkOneForm`,
  `PaperLib.PlanarWeb.analyticAt_oneForm_iff`, `PaperLib.PlanarWeb.det2`,
  `PaperLib.PlanarWeb.det2_eq_zero_iff_not_linearIndependent`,
  `PaperLib.PlanarWeb.det2_compContinuousLinearMap`.
* `PaperLib.PlanarWeb.partialX`, `PaperLib.PlanarWeb.partialY`, `PaperLib.PlanarWeb.diffForm`,
  `PaperLib.PlanarWeb.extDeriv_oneForm_apply_basis`,
  `PaperLib.PlanarWeb.extDeriv_oneForm_eq_zero_iff`,
  `PaperLib.PlanarWeb.extDeriv_mkOneForm_eq_zero_iff`, `PaperLib.PlanarWeb.pullbackOneForm`,
  `PaperLib.PlanarWeb.extDeriv_diffForm_eq_zero`, `PaperLib.PlanarWeb.analyticAt_pullbackOneForm`,
  `PaperLib.PlanarWeb.extDeriv_pullbackOneForm_eq_zero`,
  `PaperLib.PlanarWeb.AnalyticAt.extDeriv_pullbackOneForm_eq_zero`.
* `PaperLib.PlanarWeb`, `PaperLib.PlanarWeb.ofFirstIntegrals`, `PaperLib.PlanarWeb.permute`,
  `PaperLib.PlanarWeb.subweb`, `PaperLib.PlanarWeb.pullback`, `PaperLib.PlanarWeb.rescale`,
  `PaperLib.PlanarWeb.IsOrderedIso`, `PaperLib.PlanarWeb.IsIso`.
* `PaperLib.PlanarWeb.abelianRelationSpace`, `PaperLib.PlanarWeb.rank`,
  `PaperLib.PlanarWeb.IsIso.abelianRelationEquiv`, `PaperLib.PlanarWeb.IsIso.rank_eq`,
  `PaperLib.PlanarWeb.mem_abelianRelationSpace_ofFirstIntegrals`,
  `PaperLib.PlanarWeb.mem_abelianRelationSpace_ofFirstIntegrals_iff`,
  `PaperLib.PlanarWeb.firstIntegralRelationSpace`, `PaperLib.PlanarWeb.standardHexagonalWeb`,
  `PaperLib.PlanarWeb.abelianRelationEquivFirstIntegrals`, `PaperLib.PlanarWeb.standardTwoWeb`,
  `PaperLib.PlanarWeb.rank_standardHexagonalWeb`, `PaperLib.PlanarWeb.rank_standardTwoWeb`,
  `PaperLib.PlanarWeb.one_le_rank_standardHexagonalWeb`.

## References

* W. Blaschke and G. Bol, *Geometrie der Gewebe*, Springer, Berlin, 1938.
* A. Hénaut, *On planar web geometry through abelian relations and connections*,
  Ann. of Math. **159** (2004), 425–440, doi:10.4007/annals.2004.159.425.
* J. V. Pereira and L. Pirio, *An Invitation to Web Geometry*, IMPA Monographs 2,
  Springer, Cham, 2015, doi:10.1007/978-3-319-14562-4.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, New York, 2012, doi:10.1007/978-1-4419-9982-5.
-/

public section

noncomputable section

open Filter Topology
open scoped BigOperators

namespace PaperLib.PlanarWeb

section OneForms
/-- The constant coordinate 1-form `dx` on `𝕜 × 𝕜`. -/
def dxForm (𝕜 : Type*) [RCLike 𝕜] : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜 :=
  fun _ ↦ ContinuousAlternatingMap.ofSubsingleton 𝕜 (𝕜 × 𝕜) 𝕜 0 (.fst 𝕜 𝕜 𝕜)
/-- The constant coordinate 1-form `dy` on `𝕜 × 𝕜`. -/
def dyForm (𝕜 : Type*) [RCLike 𝕜] : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜 :=
  fun _ ↦ ContinuousAlternatingMap.ofSubsingleton 𝕜 (𝕜 × 𝕜) 𝕜 0 (.snd 𝕜 𝕜 𝕜)
variable {𝕜 : Type*} [RCLike 𝕜]
/-- Definitional unfolding of `dxForm`. -/
theorem dxForm_def : dxForm 𝕜 =
    fun _ ↦ ContinuousAlternatingMap.ofSubsingleton 𝕜 (𝕜 × 𝕜) 𝕜 0 (.fst 𝕜 𝕜 𝕜) := by rfl
/-- Definitional unfolding of `dyForm`. -/
theorem dyForm_def : dyForm 𝕜 =
    fun _ ↦ ContinuousAlternatingMap.ofSubsingleton 𝕜 (𝕜 × 𝕜) 𝕜 0 (.snd 𝕜 𝕜 𝕜) := by rfl
@[simp, grind =] theorem dxForm_apply (p : 𝕜 × 𝕜) (v : Fin 1 → 𝕜 × 𝕜) :
    dxForm 𝕜 p v = (v 0).1 := by rfl
@[simp, grind =] theorem dyForm_apply (p : 𝕜 × 𝕜) (v : Fin 1 → 𝕜 × 𝕜) :
    dyForm 𝕜 p v = (v 0).2 := by rfl
@[simp] theorem dxForm_ne_zero (p : 𝕜 × 𝕜) : dxForm 𝕜 p ≠ 0 := fun h ↦
  (one_ne_zero (α := 𝕜)) <| by simpa using DFunLike.congr_fun h ![((1 : 𝕜), 0)]
@[simp] theorem dyForm_ne_zero (p : 𝕜 × 𝕜) : dyForm 𝕜 p ≠ 0 := fun h ↦
  (one_ne_zero (α := 𝕜)) <| by simpa using DFunLike.congr_fun h ![(0, (1 : 𝕜))]
/-- The `dx`-coefficient function of a planar 1-form `ω`. -/
def coeffX (ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) (p : 𝕜 × 𝕜) : 𝕜 := ω p ![((1 : 𝕜), 0)]
/-- The `dy`-coefficient function of a planar 1-form `ω`. -/
def coeffY (ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) (p : 𝕜 × 𝕜) : 𝕜 := ω p ![(0, (1 : 𝕜))]
/-- Definitional unfolding of `coeffX`. -/
theorem coeffX_def (ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) (p : 𝕜 × 𝕜) :
    coeffX ω p = ω p ![((1 : 𝕜), 0)] := by rfl
/-- Definitional unfolding of `coeffY`. -/
theorem coeffY_def (ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) (p : 𝕜 × 𝕜) :
    coeffY ω p = ω p ![(0, (1 : 𝕜))] := by rfl
@[simp] theorem coeffX_zero : coeffX (0 : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) = 0 := by rfl
@[simp] theorem coeffY_zero : coeffY (0 : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) = 0 := by rfl
@[simp] theorem coeffX_add (ω₁ ω₂ : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    coeffX (ω₁ + ω₂) = coeffX ω₁ + coeffX ω₂ := by rfl
@[simp] theorem coeffY_add (ω₁ ω₂ : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    coeffY (ω₁ + ω₂) = coeffY ω₁ + coeffY ω₂ := by rfl
@[simp] theorem coeffX_neg (ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    coeffX (-ω) = -coeffX ω := by rfl
@[simp] theorem coeffY_neg (ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    coeffY (-ω) = -coeffY ω := by rfl
@[simp] theorem coeffX_smul (c : 𝕜) (ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    coeffX (c • ω) = c • coeffX ω := by rfl
@[simp] theorem coeffY_smul (c : 𝕜) (ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    coeffY (c • ω) = c • coeffY ω := by rfl
@[simp] theorem coeffX_dxForm (p : 𝕜 × 𝕜) : coeffX (dxForm 𝕜) p = 1 := by rfl
@[simp] theorem coeffY_dxForm (p : 𝕜 × 𝕜) : coeffY (dxForm 𝕜) p = 0 := by rfl
@[simp] theorem coeffX_dyForm (p : 𝕜 × 𝕜) : coeffX (dyForm 𝕜) p = 0 := by rfl
@[simp] theorem coeffY_dyForm (p : 𝕜 × 𝕜) : coeffY (dyForm 𝕜) p = 1 := by rfl
/-- Construct the planar 1-form `A dx + B dy` from scalar coefficient functions `A` and `B`. -/
def mkOneForm (A B : (𝕜 × 𝕜) → 𝕜) (p : 𝕜 × 𝕜) : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜 :=
  A p • dxForm 𝕜 p + B p • dyForm 𝕜 p
/-- Definitional unfolding of `mkOneForm`. -/
theorem mkOneForm_def (A B : (𝕜 × 𝕜) → 𝕜) (p : 𝕜 × 𝕜) :
    mkOneForm A B p = A p • dxForm 𝕜 p + B p • dyForm 𝕜 p := by rfl
@[simp, grind =] theorem mkOneForm_apply (A B : (𝕜 × 𝕜) → 𝕜) (p : 𝕜 × 𝕜) (v : Fin 1 → 𝕜 × 𝕜) :
    mkOneForm A B p v = A p * (v 0).1 + B p * (v 0).2 := by rfl
@[simp, grind =] theorem coeffX_mkOneForm (A B : (𝕜 × 𝕜) → 𝕜) : coeffX (mkOneForm A B) = A := by
  ext p; simp [coeffX_def]
@[simp, grind =] theorem coeffY_mkOneForm (A B : (𝕜 × 𝕜) → 𝕜) : coeffY (mkOneForm A B) = B := by
  ext p; simp [coeffY_def]
/-- Every alternating 1-form `α` on `𝕜 × 𝕜` decomposes as
`(v 0).1 * α ![((1:𝕜), 0)] + (v 0).2 * α ![(0, (1:𝕜))]`. -/
theorem oneForm_eval_eq (α : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) (v : Fin 1 → 𝕜 × 𝕜) :
    α v = (v 0).1 * α ![((1 : 𝕜), 0)] + (v 0).2 * α ![(0, (1 : 𝕜))] := by
  let L : (𝕜 × 𝕜) →L[𝕜] 𝕜 := (ContinuousAlternatingMap.ofSubsingleton 𝕜 (𝕜 × 𝕜) 𝕜 0).symm α
  have hα (w : Fin 1 → 𝕜 × 𝕜) : α w = L (w 0) := (DFunLike.congr_fun
    ((ContinuousAlternatingMap.ofSubsingleton 𝕜 (𝕜 × 𝕜) 𝕜 0).apply_symm_apply α) w).symm
  have hv0 : v 0 = (v 0).1 • ((1 : 𝕜), 0) + (v 0).2 • (0, (1 : 𝕜)) := by ext <;> simp
  calc α v = L (v 0) := hα v
    _ = L ((v 0).1 • ((1 : 𝕜), 0) + (v 0).2 • (0, (1 : 𝕜))) := congrArg L hv0
    _ = (v 0).1 * L ((1 : 𝕜), 0) + (v 0).2 * L (0, (1 : 𝕜)) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    _ = (v 0).1 * α ![((1 : 𝕜), 0)] + (v 0).2 * α ![(0, (1 : 𝕜))] := by
      rw [hα ![((1 : 𝕜), 0)], hα ![(0, (1 : 𝕜))]]; rfl
@[simp, grind =] theorem mkOneForm_coeffX_coeffY (ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    mkOneForm (coeffX ω) (coeffY ω) = ω := by
  ext p v; rw [mkOneForm_apply, coeffX_def, coeffY_def, oneForm_eval_eq (ω p) v,
    mul_comm (v 0).1, mul_comm (v 0).2]
/-- A planar 1-form `ω` is differentiable at `p` iff both `coeffX ω` and `coeffY ω` are. -/
theorem differentiableAt_oneForm_iff {ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜} {p : 𝕜 × 𝕜} :
    DifferentiableAt 𝕜 ω p ↔
      DifferentiableAt 𝕜 (coeffX ω) p ∧ DifferentiableAt 𝕜 (coeffY ω) p := by
  refine ⟨fun hω ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  · exact (ContinuousAlternatingMap.apply 𝕜 (𝕜 × 𝕜) 𝕜 ![((1 : 𝕜), 0)]).differentiableAt.comp p hω
  · exact (ContinuousAlternatingMap.apply 𝕜 (𝕜 × 𝕜) 𝕜 ![(0, (1 : 𝕜))]).differentiableAt.comp p hω
  · rw [← mkOneForm_coeffX_coeffY ω]
    exact (hx.smul (differentiableAt_const _)).add (hy.smul (differentiableAt_const _))
/-- A planar 1-form `ω` is analytic at `p` iff both `coeffX ω` and `coeffY ω` are analytic. -/
theorem analyticAt_oneForm_iff {ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜} {p : 𝕜 × 𝕜} :
    AnalyticAt 𝕜 ω p ↔ AnalyticAt 𝕜 (coeffX ω) p ∧ AnalyticAt 𝕜 (coeffY ω) p := by
  refine ⟨fun hω ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  · exact ((ContinuousAlternatingMap.apply 𝕜 (𝕜 × 𝕜) 𝕜 ![((1 : 𝕜), 0)]).analyticAt _).comp hω
  · exact ((ContinuousAlternatingMap.apply 𝕜 (𝕜 × 𝕜) 𝕜 ![(0, (1 : 𝕜))]).analyticAt _).comp hω
  · rw [← mkOneForm_coeffX_coeffY ω]
    exact (hx.smul analyticAt_const).add (hy.smul analyticAt_const)
/-- `mkOneForm A B` is analytic at `p` when `A` and `B` are analytic at `p`. -/
theorem analyticAt_mkOneForm {A B : (𝕜 × 𝕜) → 𝕜} {p : 𝕜 × 𝕜}
    (hA : AnalyticAt 𝕜 A p) (hB : AnalyticAt 𝕜 B p) : AnalyticAt 𝕜 (mkOneForm A B) p :=
  analyticAt_oneForm_iff.mpr ⟨by simpa using hA, by simpa using hB⟩
end OneForms
section Det2
variable {𝕜 : Type*} [RCLike 𝕜]
/-- The 2-determinant (wedge coefficient) of two constant-point planar 1-forms `α` and `β`. -/
def det2 (α β : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) : 𝕜 :=
  α ![((1 : 𝕜), 0)] * β ![(0, (1 : 𝕜))] - α ![(0, (1 : 𝕜))] * β ![((1 : 𝕜), 0)]
/-- Definitional unfolding of `det2`. -/
theorem det2_def (α β : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) : det2 α β =
    α ![((1 : 𝕜), 0)] * β ![(0, (1 : 𝕜))] - α ![(0, (1 : 𝕜))] * β ![((1 : 𝕜), 0)] := by rfl
@[simp, grind =] theorem det2_self (α : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) : det2 α α = 0 := by
  simp [det2_def, mul_comm]
/-- `det2` is antisymmetric in its two 1-form arguments. -/
theorem det2_antisymm (α β : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) : det2 α β = -det2 β α := by
  simp [det2_def]; ring
@[simp, grind =] theorem det2_zero_left (β : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) : det2 0 β = 0 := by
  simp [det2_def]
@[simp, grind =] theorem det2_zero_right (α : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) : det2 α 0 = 0 := by
  simp [det2_def]
@[simp, grind =] theorem det2_smul_left (c : 𝕜) (α β : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    det2 (c • α) β = c * det2 α β := by simp [det2_def]; ring
@[simp, grind =] theorem det2_smul_right (c : 𝕜) (α β : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    det2 α (c • β) = c * det2 α β := by simp [det2_def]; ring
@[simp] theorem det2_neg_left (α β : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) : det2 (-α) β = -det2 α β := by
  simp [det2_def]; ring
@[simp] theorem det2_neg_right (α β : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) : det2 α (-β) = -det2 α β := by
  simp [det2_def]; ring
@[simp] theorem det2_dxForm_dyForm (p q : 𝕜 × 𝕜) : det2 (dxForm 𝕜 p) (dyForm 𝕜 q) = 1 := by
  simp [det2_def]
/-- `det2` is additive in its first argument. -/
theorem det2_add_left (α₁ α₂ β : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    det2 (α₁ + α₂) β = det2 α₁ β + det2 α₂ β := by simp [det2_def]; ring
/-- `det2` is additive in its second argument. -/
theorem det2_add_right (α β₁ β₂ : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    det2 α (β₁ + β₂) = det2 α β₁ + det2 α β₂ := by simp [det2_def]; ring
private lemma det2_eq_zero_rel {α β : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜}
    (hdet : det2 α β = 0) (w : Fin 1 → 𝕜 × 𝕜) : β w • α + (-α w) • β = 0 := by
  ext v; simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply, smul_eq_mul]
  rw [oneForm_eval_eq α v, oneForm_eval_eq β v, oneForm_eval_eq α w, oneForm_eval_eq β w]
  have hid : ((w 0).1 * β ![((1 : 𝕜), 0)] + (w 0).2 * β ![(0, (1 : 𝕜))]) *
      ((v 0).1 * α ![((1 : 𝕜), 0)] + (v 0).2 * α ![(0, (1 : 𝕜))]) +
    -((w 0).1 * α ![((1 : 𝕜), 0)] + (w 0).2 * α ![(0, (1 : 𝕜))]) *
      ((v 0).1 * β ![((1 : 𝕜), 0)] + (v 0).2 * β ![(0, (1 : 𝕜))]) =
    ((w 0).1 * (v 0).2 - (w 0).2 * (v 0).1) *
      (α ![(0, (1 : 𝕜))] * β ![((1 : 𝕜), 0)] - α ![((1 : 𝕜), 0)] * β ![(0, (1 : 𝕜))]) := by ring
  rw [hid, sub_eq_zero.mp hdet, sub_self, mul_zero]
private lemma smul_eq_neg_div_smul {α β : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜} {a b : 𝕜}
    (ha : a ≠ 0) (hab : a • α + b • β = 0) : α = (-(b / a)) • β := by
  rw [← inv_smul_smul₀ ha α, eq_neg_of_add_eq_zero_left hab]
  ext v; simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply,
    smul_eq_mul]; field_simp [ha]
/-- Two planar 1-forms `α` and `β` have `det2 α β = 0` iff `![α, β]` is linearly dependent. -/
theorem det2_eq_zero_iff_not_linearIndependent (α β : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    det2 α β = 0 ↔ ¬ LinearIndependent 𝕜 ![α, β] := by
  constructor
  · intro hdet hli; rw [Fintype.linearIndependent_iff] at hli
    by_cases hα : α = 0
    · exact one_ne_zero ((hli ![1, 0] (by simp [hα])) 0)
    · have ha : α ![((1 : 𝕜), 0)] ≠ 0 ∨ α ![(0, (1 : 𝕜))] ≠ 0 := by
        by_contra hcon; push Not at hcon
        exact hα (by ext v; rw [oneForm_eval_eq α v, hcon.1, hcon.2]; simp)
      rcases ha with ha1 | ha2
      · exact ha1 (neg_eq_zero.mp ((hli ![β ![((1 : 𝕜), 0)], -α ![((1 : 𝕜), 0)]]
          (by rw [Fin.sum_univ_two]; exact det2_eq_zero_rel hdet ![((1 : 𝕜), 0)])) 1))
      · exact ha2 (neg_eq_zero.mp ((hli ![β ![(0, (1 : 𝕜))], -α ![(0, (1 : 𝕜))]]
          (by rw [Fin.sum_univ_two]; exact det2_eq_zero_rel hdet ![(0, (1 : 𝕜))])) 1))
  · intro hnli; rw [Fintype.linearIndependent_iff] at hnli; push Not at hnli
    obtain ⟨c, hsum, i, hci⟩ := hnli; rw [Fin.sum_univ_two] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    fin_cases i <;> dsimp at hci
    · rw [smul_eq_neg_div_smul hci hsum, det2_smul_left, det2_self, mul_zero]
    · rw [smul_eq_neg_div_smul (α := β) (β := α) hci (by rw [add_comm]; exact hsum),
        det2_smul_right, det2_self, mul_zero]
/-- Two planar 1-forms `α` and `β` have `det2 α β ≠ 0` iff `![α, β]` is linearly independent. -/
theorem det2_ne_zero_iff_linearIndependent (α β : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    det2 α β ≠ 0 ↔ LinearIndependent 𝕜 ![α, β] := by
  simpa using (det2_eq_zero_iff_not_linearIndependent α β).not
/-- Explicit `2 × 2` determinant formula for a continuous linear endomorphism of `𝕜 × 𝕜`. -/
theorem linearMap_det_prod (T : (𝕜 × 𝕜) →L[𝕜] (𝕜 × 𝕜)) :
    LinearMap.det (T : (𝕜 × 𝕜) →ₗ[𝕜] (𝕜 × 𝕜)) =
      (T (1, 0)).1 * (T (0, 1)).2 - (T (0, 1)).1 * (T (1, 0)).2 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd 𝕜), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr]
/-- Pullback along a continuous linear endomorphism `T` multiplies `det2` by `det T`. -/
theorem det2_compContinuousLinearMap (T : (𝕜 × 𝕜) →L[𝕜] (𝕜 × 𝕜))
    (α β : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    det2 (α.compContinuousLinearMap T) (β.compContinuousLinearMap T) =
      LinearMap.det (T : (𝕜 × 𝕜) →ₗ[𝕜] (𝕜 × 𝕜)) * det2 α β := by
  rw [linearMap_det_prod, det2_def, det2_def]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [show T ∘ ![((1 : 𝕜), 0)] = ![T (1, 0)] from funext fun i ↦ by fin_cases i; rfl,
    show T ∘ ![(0, (1 : 𝕜))] = ![T (0, 1)] from funext fun i ↦ by fin_cases i; rfl,
    oneForm_eval_eq α ![T (1, 0)], oneForm_eval_eq α ![T (0, 1)],
    oneForm_eval_eq β ![T (1, 0)], oneForm_eval_eq β ![T (0, 1)]]
  simp only [Matrix.cons_val_zero]; ring
/-- A continuous linear endomorphism of `𝕜 × 𝕜` is invertible iff its `2 × 2` determinant is
nonzero. -/
theorem isInvertible_prod_iff_det_ne_zero (T : (𝕜 × 𝕜) →L[𝕜] (𝕜 × 𝕜)) :
    T.IsInvertible ↔ (T (1, 0)).1 * (T (0, 1)).2 - (T (0, 1)).1 * (T (1, 0)).2 ≠ 0 := by
  rw [← linearMap_det_prod, ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det]
  refine ⟨fun ⟨e, he⟩ ↦ isUnit_iff_exists.mpr ⟨(e.symm : (𝕜 × 𝕜) →ₗ[𝕜] (𝕜 × 𝕜)),
    LinearMap.ext fun p ↦ by simp [← he], LinearMap.ext fun p ↦ by simp [← he]⟩, fun h ↦ ?_⟩
  obtain ⟨S, hTS, hST⟩ := isUnit_iff_exists.mp h
  exact ContinuousLinearMap.IsInvertible.of_inverse (g := S.toContinuousLinearMap)
    (ContinuousLinearMap.ext fun p ↦ LinearMap.congr_fun hTS p)
    (ContinuousLinearMap.ext fun p ↦ LinearMap.congr_fun hST p)
end Det2

section ExteriorDerivative
variable {𝕜 : Type*} [RCLike 𝕜]
/-- Horizontal partial derivative `∂_x f(p)` along the first coordinate slice. -/
def partialX {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (f : 𝕜 × 𝕜 → E) (p : 𝕜 × 𝕜) : E := deriv (fun x ↦ f (x, p.2)) p.1
/-- Vertical partial derivative `∂_y f(p)` along the second coordinate slice. -/
def partialY {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (f : 𝕜 × 𝕜 → E) (p : 𝕜 × 𝕜) : E := deriv (fun y ↦ f (p.1, y)) p.2
/-- Definitional unfolding of `partialX`. -/
theorem partialX_def {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (f : 𝕜 × 𝕜 → E) (p : 𝕜 × 𝕜) : partialX f p = deriv (fun x ↦ f (x, p.2)) p.1 := by rfl
/-- Definitional unfolding of `partialY`. -/
theorem partialY_def {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (f : 𝕜 × 𝕜 → E) (p : 𝕜 × 𝕜) : partialY f p = deriv (fun y ↦ f (p.1, y)) p.2 := by rfl
/-- At a differentiable point `p`, `partialX f p` equals `fderiv 𝕜 f p (1, 0)`. -/
theorem partialX_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 × 𝕜 → E} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p) :
    partialX f p = fderiv 𝕜 f p (1, 0) := (hf.hasFDerivAt.comp_hasDerivAt p.1
    (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))).deriv
/-- At a differentiable point `p`, `partialY f p` equals `fderiv 𝕜 f p (0, 1)`. -/
theorem partialY_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 × 𝕜 → E} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p) :
    partialY f p = fderiv 𝕜 f p (0, 1) := (hf.hasFDerivAt.comp_hasDerivAt p.2
    (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))).deriv
/-- Expansion of `fderiv 𝕜 f p v` in terms of `partialX` and `partialY`. -/
theorem fderiv_eq_partialX_add_partialY {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 × 𝕜 → E} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p) (v : 𝕜 × 𝕜) :
    fderiv 𝕜 f p v = v.1 • partialX f p + v.2 • partialY f p := by
  conv_lhs => rw [show v = v.1 • ((1 : 𝕜), 0) + v.2 • (0, (1 : 𝕜)) by ext <;> simp]
  rw [map_add, map_smul, map_smul, partialX_eq_fderiv hf, partialY_eq_fderiv hf]
/-- Evaluation of `extDeriv ω p` on the standard basis `![((1:𝕜), 0), (0, (1:𝕜))]`. -/
theorem extDeriv_oneForm_apply_basis {ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜} {p : 𝕜 × 𝕜}
    (hω : DifferentiableAt 𝕜 ω p) :
    extDeriv ω p ![((1 : 𝕜), 0), (0, (1 : 𝕜))] = partialX (coeffY ω) p - partialY (coeffX ω) p := by
  rw [extDeriv_apply hω, Fin.sum_univ_two]
  have hrm0 : (0 : Fin 2).removeNth ![((1 : 𝕜), 0), (0, (1 : 𝕜))] = ![(0, (1 : 𝕜))] := by
    ext i : 1; fin_cases i; rfl
  have hrm1 : (1 : Fin 2).removeNth ![((1 : 𝕜), 0), (0, (1 : 𝕜))] = ![((1 : 𝕜), 0)] := by
    ext i : 1; fin_cases i; rfl
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, hrm0, hrm1]
  rw [show (fun x ↦ ω x ![(0, (1 : 𝕜))]) = coeffY ω from rfl,
    show (fun x ↦ ω x ![((1 : 𝕜), 0)]) = coeffX ω from rfl,
    ← partialX_eq_fderiv (differentiableAt_oneForm_iff.mp hω).2,
    ← partialY_eq_fderiv (differentiableAt_oneForm_iff.mp hω).1, sub_eq_add_neg]
/-- A differentiable planar 1-form `ω` has `extDeriv ω p = 0` iff
`partialX (coeffY ω) p = partialY (coeffX ω) p`. -/
theorem extDeriv_oneForm_eq_zero_iff {ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜} {p : 𝕜 × 𝕜}
    (hω : DifferentiableAt 𝕜 ω p) :
    extDeriv ω p = 0 ↔ partialX (coeffY ω) p = partialY (coeffX ω) p := by
  have hvec : ⇑(Module.Basis.finTwoProd 𝕜) = ![((1 : 𝕜), 0), (0, (1 : 𝕜))] := by
    ext i : 1; fin_cases i <;> simp [Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]
  have hbasis : (extDeriv ω p).toAlternatingMap (Module.Basis.finTwoProd 𝕜) =
      extDeriv ω p ![((1 : 𝕜), 0), (0, (1 : 𝕜))] := congrArg (extDeriv ω p).toAlternatingMap hvec
  rw [← sub_eq_zero (a := partialX (coeffY ω) p), ← extDeriv_oneForm_apply_basis hω, ← hbasis,
    AlternatingMap.map_basis_eq_zero_iff]
  exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ ContinuousAlternatingMap.toAlternatingMap_injective h⟩
/-- For differentiable `A` and `B`, `extDeriv (mkOneForm A B) p = 0` iff
`partialX B p = partialY A p`. -/
theorem extDeriv_mkOneForm_eq_zero_iff {A B : (𝕜 × 𝕜) → 𝕜} {p : 𝕜 × 𝕜}
    (hA : DifferentiableAt 𝕜 A p) (hB : DifferentiableAt 𝕜 B p) :
    extDeriv (mkOneForm A B) p = 0 ↔ partialX B p = partialY A p := by
  rw [extDeriv_oneForm_eq_zero_iff (differentiableAt_oneForm_iff.mpr
    ⟨by simpa using hA, by simpa using hB⟩), coeffX_mkOneForm, coeffY_mkOneForm]
@[simp] theorem extDeriv_dxForm (p : 𝕜 × 𝕜) : extDeriv (dxForm 𝕜) p = 0 := by
  rw [extDeriv_oneForm_eq_zero_iff (by rw [dxForm_def]; exact differentiableAt_const _)]
  simp [partialX_def, partialY_def]
@[simp] theorem extDeriv_dyForm (p : 𝕜 × 𝕜) : extDeriv (dyForm 𝕜) p = 0 := by
  rw [extDeriv_oneForm_eq_zero_iff (by rw [dyForm_def]; exact differentiableAt_const _)]
  simp [partialX_def, partialY_def]
/-- The exterior differential `df` of a scalar function `f : 𝕜 × 𝕜 → 𝕜` as a planar 1-form. -/
def diffForm (f : 𝕜 × 𝕜 → 𝕜) (p : 𝕜 × 𝕜) : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜 :=
  ContinuousAlternatingMap.ofSubsingleton 𝕜 (𝕜 × 𝕜) 𝕜 0 (fderiv 𝕜 f p)
/-- Definitional unfolding of `diffForm`. -/
theorem diffForm_def (f : 𝕜 × 𝕜 → 𝕜) (p : 𝕜 × 𝕜) :
    diffForm f p = ContinuousAlternatingMap.ofSubsingleton 𝕜 (𝕜 × 𝕜) 𝕜 0 (fderiv 𝕜 f p) := by rfl
@[simp, grind =] theorem diffForm_apply (f : 𝕜 × 𝕜 → 𝕜) (p : 𝕜 × 𝕜) (v : Fin 1 → 𝕜 × 𝕜) :
    diffForm f p v = fderiv 𝕜 f p (v 0) := by rfl
/-- `coeffX (diffForm f) p = partialX f p` when `f` is differentiable at `p`. -/
theorem coeffX_diffForm {f : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p) :
    coeffX (diffForm f) p = partialX f p := by
  rw [coeffX_def, diffForm_apply, Matrix.cons_val_zero, partialX_eq_fderiv hf]
/-- `coeffY (diffForm f) p = partialY f p` when `f` is differentiable at `p`. -/
theorem coeffY_diffForm {f : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p) :
    coeffY (diffForm f) p = partialY f p := by
  rw [coeffY_def, diffForm_apply, Matrix.cons_val_zero, partialY_eq_fderiv hf]
/-- Coordinate expansion of `diffForm f` when `f` is differentiable at `p`. -/
theorem diffForm_eq_mkOneForm {f : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜} (hf : DifferentiableAt 𝕜 f p) :
    diffForm f p = mkOneForm (partialX f) (partialY f) p := by
  ext v; rw [diffForm_apply, mkOneForm_apply, fderiv_eq_partialX_add_partialY hf, smul_eq_mul,
    smul_eq_mul, mul_comm _ (partialX f p), mul_comm _ (partialY f p)]
/-- `diffForm` is additive on differentiable functions. -/
theorem diffForm_add {f g : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜}
    (hf : DifferentiableAt 𝕜 f p) (hg : DifferentiableAt 𝕜 g p) :
    diffForm (fun q ↦ f q + g q) p = diffForm f p + diffForm g p := by
  ext v; simp [diffForm_apply, fderiv_fun_add hf hg]
/-- `diffForm` preserves constant scalar multiplication. -/
theorem diffForm_const_smul (c : 𝕜) (f : 𝕜 × 𝕜 → 𝕜) (p : 𝕜 × 𝕜) :
    diffForm (fun q ↦ c * f q) p = c • diffForm f p := by
  ext v
  rw [show (fun q ↦ c * f q) = c • f from rfl, diffForm_apply, fderiv_const_smul_field]
  simp [diffForm_apply]
/-- Chain rule for `diffForm` composed with a univariate function. -/
theorem diffForm_comp_univariate {a : 𝕜 → 𝕜} {f : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜}
    (ha : DifferentiableAt 𝕜 a (f p)) (hf : DifferentiableAt 𝕜 f p) :
    diffForm (fun q ↦ a (f q)) p = deriv a (f p) • diffForm f p := by
  ext v; rw [show (fun q ↦ a (f q)) = a ∘ f from rfl, diffForm_apply,
    (ha.hasDerivAt.comp_hasFDerivAt p hf.hasFDerivAt).fderiv]; simp [diffForm_apply]
/-- `diffForm f` is analytic at `p` whenever `f` is analytic at `p`. -/
theorem analyticAt_diffForm {f : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜} (hf : AnalyticAt 𝕜 f p) :
    AnalyticAt 𝕜 (diffForm f) p := ((ContinuousAlternatingMap.ofSubsingletonLIE 0 :
    ((𝕜 × 𝕜) →L[𝕜] 𝕜) ≃ₗᵢ[𝕜] ((𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜)).toContinuousLinearEquiv.analyticAt
    _).comp hf.fderiv
/-- `extDeriv (diffForm f) p = 0` at any point where `f` is analytic, by Schwarz symmetry. -/
theorem extDeriv_diffForm_eq_zero {f : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜} (hf : AnalyticAt 𝕜 f p) :
    extDeriv (diffForm f) p = 0 := by
  have hd := (analyticAt_diffForm hf).differentiableAt
  rw [extDeriv_oneForm_eq_zero_iff hd]
  have hf_diff := hf.eventually_analyticAt.mono fun _ ↦ AnalyticAt.differentiableAt
  have hcy : coeffY (diffForm f) =ᶠ[𝓝 p] fun q ↦ fderiv 𝕜 f q (0, 1) :=
    hf_diff.mono fun q hq ↦ by rw [coeffY_diffForm hq, partialY_eq_fderiv hq]
  have hcx : coeffX (diffForm f) =ᶠ[𝓝 p] fun q ↦ fderiv 𝕜 f q (1, 0) :=
    hf_diff.mono fun q hq ↦ by rw [coeffX_diffForm hq, partialX_eq_fderiv hq]
  rw [partialX_eq_fderiv (differentiableAt_oneForm_iff.mp hd).2,
    partialY_eq_fderiv (differentiableAt_oneForm_iff.mp hd).1, hcy.fderiv_eq, hcx.fderiv_eq]
  have hev (v w : 𝕜 × 𝕜) :
      fderiv 𝕜 (fun q ↦ fderiv 𝕜 f q v) p w = fderiv 𝕜 (fderiv 𝕜 f) p w v := by
    rw [show (fun q ↦ fderiv 𝕜 f q v) = (ContinuousLinearMap.apply 𝕜 𝕜 v) ∘ fderiv 𝕜 f from rfl]
    simpa using DFunLike.congr_fun ((ContinuousLinearMap.apply 𝕜 𝕜 v).hasFDerivAt.comp p
      hf.fderiv.differentiableAt.hasFDerivAt).fderiv w
  rw [hev (0, 1) (1, 0), hev (1, 0) (0, 1)]
  exact ((hf.contDiffAt (n := ⊤)).isSymmSndFDerivAt le_top).eq (1, 0) (0, 1)

end ExteriorDerivative

section PullbackOneForm
variable {𝕜 : Type*} [RCLike 𝕜]
/-- Pullback of a planar 1-form `ω` along a map `Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜`. -/
def pullbackOneForm (Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜) (ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜)
    (p : 𝕜 × 𝕜) : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜 := (ω (Φ p)).compContinuousLinearMap (fderiv 𝕜 Φ p)
/-- Definitional unfolding of `pullbackOneForm`. -/
theorem pullbackOneForm_def (Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜) (ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜)
    (p : 𝕜 × 𝕜) :
    pullbackOneForm Φ ω p = (ω (Φ p)).compContinuousLinearMap (fderiv 𝕜 Φ p) := by rfl
@[simp, grind =] theorem pullbackOneForm_apply (Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜)
    (ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) (p : 𝕜 × 𝕜) (v : Fin 1 → 𝕜 × 𝕜) :
    pullbackOneForm Φ ω p v = ω (Φ p) (fderiv 𝕜 Φ p ∘ v) := by rfl
@[simp] theorem pullbackOneForm_zero (Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜) :
    pullbackOneForm Φ (0 : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) = 0 := by ext p v; simp
@[simp] theorem pullbackOneForm_neg (Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜)
    (ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    pullbackOneForm Φ (-ω) = -pullbackOneForm Φ ω := by ext p v; simp
@[simp] theorem pullbackOneForm_const_smul (Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜) (c : 𝕜)
    (ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    pullbackOneForm Φ (c • ω) = c • pullbackOneForm Φ ω := by ext p v; simp
@[simp] theorem pullbackOneForm_id (ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    pullbackOneForm id ω = ω := by ext p v; simp
/-- Pullback distributes over addition of planar 1-forms. -/
theorem pullbackOneForm_add (Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜)
    (ω₁ ω₂ : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) (p : 𝕜 × 𝕜) :
    pullbackOneForm Φ (ω₁ + ω₂) p = pullbackOneForm Φ ω₁ p + pullbackOneForm Φ ω₂ p := by
  ext v; simp
/-- Pullback commutes with scalar function multiplication. -/
theorem pullbackOneForm_smul (Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜) (u : (𝕜 × 𝕜) → 𝕜)
    (ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) (p : 𝕜 × 𝕜) :
    pullbackOneForm Φ (fun q ↦ u q • ω q) p = u (Φ p) • pullbackOneForm Φ ω p := by
  ext v; simp
/-- Pullback is contravariant under composition at differentiable points. -/
theorem pullbackOneForm_comp {Φ Ψ : 𝕜 × 𝕜 → 𝕜 × 𝕜}
    {ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜} {p : 𝕜 × 𝕜}
    (hΦ : DifferentiableAt 𝕜 Φ (Ψ p)) (hΨ : DifferentiableAt 𝕜 Ψ p) :
    pullbackOneForm (Φ ∘ Ψ) ω p = pullbackOneForm Ψ (pullbackOneForm Φ ω) p := by
  ext v; simp only [pullbackOneForm_apply]; rw [fderiv_comp p hΦ hΨ]; simp [Function.comp_def]
/-- Pullback depends only on the germs of `Φ` at `p` and `ω` at `Φ₁ p`. -/
theorem pullbackOneForm_congr {Φ₁ Φ₂ : 𝕜 × 𝕜 → 𝕜 × 𝕜}
    {ω₁ ω₂ : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜} {p : 𝕜 × 𝕜}
    (hΦ : Φ₁ =ᶠ[𝓝 p] Φ₂) (hΦ1 : ContinuousAt Φ₁ p) (hω : ω₁ =ᶠ[𝓝 (Φ₁ p)] ω₂) :
    pullbackOneForm Φ₁ ω₁ =ᶠ[𝓝 p] pullbackOneForm Φ₂ ω₂ := by
  have hfd : fderiv 𝕜 Φ₁ =ᶠ[𝓝 p] fderiv 𝕜 Φ₂ := hΦ.fderiv
  filter_upwards [hΦ, hfd, hΦ1.tendsto.eventually hω] with q hq hdq hωq
  ext v; rw [pullbackOneForm_apply, pullbackOneForm_apply, ← hq, hωq, hdq]
/-- Pullback commutes with `diffForm` at differentiable points. -/
theorem pullbackOneForm_diffForm {Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜} {f : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜}
    (hΦ : DifferentiableAt 𝕜 Φ p) (hf : DifferentiableAt 𝕜 f (Φ p)) :
    pullbackOneForm Φ (diffForm f) p = diffForm (f ∘ Φ) p := by
  ext v; simp [pullbackOneForm_apply, diffForm_apply, fderiv_comp p hf hΦ]
/-- Pullback along an analytic map preserves analyticity of planar 1-forms. -/
theorem analyticAt_pullbackOneForm {Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜}
    {ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜} {p : 𝕜 × 𝕜}
    (hΦ : AnalyticAt 𝕜 Φ p) (hω : AnalyticAt 𝕜 ω (Φ p)) :
    AnalyticAt 𝕜 (pullbackOneForm Φ ω) p := by
  rw [analyticAt_oneForm_iff]
  have hx := (analyticAt_oneForm_iff.mp hω).1.comp hΦ
  have hy := (analyticAt_oneForm_iff.mp hω).2.comp hΦ
  have hform (w : 𝕜 × 𝕜) : AnalyticAt 𝕜 (fun q ↦ ω (Φ q) ![fderiv 𝕜 Φ q w]) p := by
    have hd : AnalyticAt 𝕜 (fun q ↦ fderiv 𝕜 Φ q w) p := by
      rw [show (fun q ↦ fderiv 𝕜 Φ q w) =
        (ContinuousLinearMap.apply 𝕜 (𝕜 × 𝕜) w) ∘ fderiv 𝕜 Φ from rfl]
      exact ((ContinuousLinearMap.apply 𝕜 (𝕜 × 𝕜) w).analyticAt _).comp hΦ.fderiv
    rw [show (fun q ↦ ω (Φ q) ![fderiv 𝕜 Φ q w]) = fun q ↦
      (fderiv 𝕜 Φ q w).1 * coeffX ω (Φ q) + (fderiv 𝕜 Φ q w).2 * coeffY ω (Φ q) from
        funext fun q ↦ by rw [oneForm_eval_eq (ω (Φ q)) ![fderiv 𝕜 Φ q w]]; rfl]
    exact (((ContinuousLinearMap.fst 𝕜 𝕜 𝕜).analyticAt _ |>.comp hd).mul hx).add
      (((ContinuousLinearMap.snd 𝕜 𝕜 𝕜).analyticAt _ |>.comp hd).mul hy)
  have hfx : coeffX (pullbackOneForm Φ ω) = fun q ↦ ω (Φ q) ![fderiv 𝕜 Φ q (1, 0)] :=
    funext fun q ↦ congrArg (ω (Φ q)) (funext fun i ↦ by fin_cases i; rfl)
  have hfy : coeffY (pullbackOneForm Φ ω) = fun q ↦ ω (Φ q) ![fderiv 𝕜 Φ q (0, 1)] :=
    funext fun q ↦ congrArg (ω (Φ q)) (funext fun i ↦ by fin_cases i; rfl)
  exact ⟨hfx ▸ hform (1, 0), hfy ▸ hform (0, 1)⟩
/-- Pointwise commutation of `extDeriv` with `pullbackOneForm`. -/
theorem extDeriv_pullbackOneForm {Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜}
    {ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜} {p : 𝕜 × 𝕜}
    (hω : DifferentiableAt 𝕜 ω (Φ p)) (hΦ : AnalyticAt 𝕜 Φ p) :
    extDeriv (pullbackOneForm Φ ω) p = (extDeriv ω (Φ p)).compContinuousLinearMap (fderiv 𝕜 Φ p) :=
  extDeriv_pullback hω (hΦ.contDiffAt (n := ⊤)) le_top

/-- Pulling back a closed differentiable 1-form germ along an analytic map yields a closed 1-form
germ. -/
theorem extDeriv_pullbackOneForm_eq_zero {Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜}
    {ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜} {p : 𝕜 × 𝕜}
    (hω : ∀ᶠ y in 𝓝 (Φ p), DifferentiableAt 𝕜 ω y) (hΦ : AnalyticAt 𝕜 Φ p)
    (hdω : extDeriv ω =ᶠ[𝓝 (Φ p)] 0) : extDeriv (pullbackOneForm Φ ω) =ᶠ[𝓝 p] 0 := by
  filter_upwards [hΦ.eventually_analyticAt, hΦ.continuousAt.tendsto.eventually hω,
    hΦ.continuousAt.tendsto.eventually hdω] with q hΦq hωq hdωq
  rw [extDeriv_pullbackOneForm hωq hΦq, hdωq]; ext _; simp

/-- Analytic-form specialization of `extDeriv_pullbackOneForm_eq_zero`. -/
theorem AnalyticAt.extDeriv_pullbackOneForm_eq_zero {Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜}
    {ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜} {p : 𝕜 × 𝕜}
    (hω : AnalyticAt 𝕜 ω (Φ p)) (hΦ : AnalyticAt 𝕜 Φ p)
    (hdω : extDeriv ω =ᶠ[𝓝 (Φ p)] 0) : extDeriv (pullbackOneForm Φ ω) =ᶠ[𝓝 p] 0 :=
  PaperLib.PlanarWeb.extDeriv_pullbackOneForm_eq_zero
    (hω.eventually_analyticAt.mono fun _ ↦ AnalyticAt.differentiableAt) hΦ hdω

end PullbackOneForm
end PaperLib.PlanarWeb
namespace PaperLib
section PlanarWebStruct
open PlanarWeb
/-- A planar `k`-web germ at `(0, 0) ∈ 𝕜 × 𝕜`, given by `k` analytic 1-forms nonvanishing and
pairwise transverse at `(0, 0)`. Works uniformly over `[RCLike 𝕜]` for `ℝ` and `ℂ`. -/
@[ext]
structure PlanarWeb (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) where
  /-- The `k` defining analytic 1-forms of the web. -/
  form : Fin k → (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜
  /-- Each defining 1-form is analytic at `(0, 0)`. -/
  analyticAt' : ∀ i, AnalyticAt 𝕜 (form i) (0, 0)
  /-- Each defining 1-form is nonzero at `(0, 0)`. -/
  ne_zero' : ∀ i, form i (0, 0) ≠ 0
  /-- Distinct defining 1-forms are pairwise transverse at `(0, 0)`. -/
  transverse' : ∀ i j, i ≠ j → det2 (form i (0, 0)) (form j (0, 0)) ≠ 0
end PlanarWebStruct
end PaperLib
namespace PaperLib.PlanarWeb
section WebOperations
variable {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
/-- Each defining 1-form of `W : PlanarWeb 𝕜 k` is analytic at `(0, 0)`. -/
theorem analyticAt (W : PlanarWeb 𝕜 k) (i : Fin k) : AnalyticAt 𝕜 (W.form i) (0, 0) :=
  W.analyticAt' i
/-- Each defining 1-form of `W : PlanarWeb 𝕜 k` is nonzero at `(0, 0)`. -/
theorem ne_zero (W : PlanarWeb 𝕜 k) (i : Fin k) : W.form i (0, 0) ≠ 0 := W.ne_zero' i
/-- Distinct defining 1-forms of `W : PlanarWeb 𝕜 k` have nonzero `det2` at `(0, 0)`. -/
theorem transverse (W : PlanarWeb 𝕜 k) {i j : Fin k} (hij : i ≠ j) :
    det2 (W.form i (0, 0)) (W.form j (0, 0)) ≠ 0 := W.transverse' i j hij
/-- Distinct defining 1-forms of `W : PlanarWeb 𝕜 k` are linearly independent at `(0, 0)`. -/
theorem linearIndependent (W : PlanarWeb 𝕜 k) {i j : Fin k} (hij : i ≠ j) :
    LinearIndependent 𝕜 ![W.form i (0, 0), W.form j (0, 0)] :=
  (det2_ne_zero_iff_linearIndependent _ _).mp (W.transverse hij)
/-- Each defining 1-form of `W : PlanarWeb 𝕜 k` is eventually nonzero near `(0, 0)`. -/
theorem eventually_ne_zero (W : PlanarWeb 𝕜 k) (i : Fin k) :
    ∀ᶠ p in 𝓝 ((0 : 𝕜), (0 : 𝕜)), W.form i p ≠ 0 :=
  (W.analyticAt i).continuousAt.eventually_ne (W.ne_zero i)

/-- Construct a planar `k`-web from analytic first integrals `f : Fin k → (𝕜 × 𝕜) → 𝕜`. -/
def ofFirstIntegrals (f : Fin k → (𝕜 × 𝕜) → 𝕜)
    (hf : ∀ i, AnalyticAt 𝕜 (f i) (0, 0)) (hdf : ∀ i, fderiv 𝕜 (f i) (0, 0) ≠ 0)
    (htrans : ∀ i j, i ≠ j → det2 (diffForm (f i) (0, 0)) (diffForm (f j) (0, 0)) ≠ 0) :
    PlanarWeb 𝕜 k where
  form i := diffForm (f i)
  analyticAt' i := analyticAt_diffForm (hf i)
  ne_zero' i h := hdf i (ContinuousAlternatingMap.ofSubsingleton 𝕜 (𝕜 × 𝕜) 𝕜 0 |>.injective h)
  transverse' := htrans
@[simp, grind =] theorem ofFirstIntegrals_form (f : Fin k → (𝕜 × 𝕜) → 𝕜)
    (hf : ∀ i, AnalyticAt 𝕜 (f i) (0, 0)) (hdf : ∀ i, fderiv 𝕜 (f i) (0, 0) ≠ 0)
    (htrans : ∀ i j, i ≠ j → det2 (diffForm (f i) (0, 0)) (diffForm (f j) (0, 0)) ≠ 0)
    (i : Fin k) : (ofFirstIntegrals f hf hdf htrans).form i = diffForm (f i) := by rfl
/-- Permute the foliations of a planar `k`-web by `σ : Equiv.Perm (Fin k)`. -/
def permute (W : PlanarWeb 𝕜 k) (σ : Equiv.Perm (Fin k)) : PlanarWeb 𝕜 k :=
  ⟨fun i ↦ W.form (σ i), fun i ↦ W.analyticAt (σ i), fun i ↦ W.ne_zero (σ i),
    fun _ _ hij ↦ W.transverse (σ.injective.ne hij)⟩
@[simp, grind =] theorem permute_form (W : PlanarWeb 𝕜 k) (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    (W.permute σ).form i = W.form (σ i) := by rfl
@[simp] theorem permute_one (W : PlanarWeb 𝕜 k) : W.permute 1 = W := by ext i; rfl
/-- Repeated permutations compose in order on the indices. -/
theorem permute_mul (W : PlanarWeb 𝕜 k) (σ τ : Equiv.Perm (Fin k)) :
    (W.permute σ).permute τ = W.permute (σ * τ) := by ext i; rfl
/-- Subweb obtained by dropping the `j`-th foliation of an `(n + 1)`-web via `Fin.succAbove j`. -/
def subweb {n : ℕ} (W : PlanarWeb 𝕜 (n + 1)) (j : Fin (n + 1)) : PlanarWeb 𝕜 n :=
  ⟨fun i ↦ W.form (j.succAbove i), fun i ↦ W.analyticAt (j.succAbove i),
    fun i ↦ W.ne_zero (j.succAbove i),
    fun _ _ hab ↦ W.transverse (j.succAbove_right_injective.ne hab)⟩
@[simp, grind =] theorem subweb_form {n : ℕ} (W : PlanarWeb 𝕜 (n + 1)) (j : Fin (n + 1))
    (i : Fin n) : (W.subweb j).form i = W.form (j.succAbove i) := by rfl
/-- Pullback of a planar `k`-web along an analytic local diffeomorphism fixing `(0, 0)`. -/
def pullback (W : PlanarWeb 𝕜 k) (Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜) (hΦ0 : Φ (0, 0) = (0, 0))
    (hΦ : AnalyticAt 𝕜 Φ (0, 0)) (hinv : (fderiv 𝕜 Φ (0, 0)).IsInvertible) : PlanarWeb 𝕜 k where
  form i := pullbackOneForm Φ (W.form i)
  analyticAt' i := analyticAt_pullbackOneForm hΦ (by rw [hΦ0]; exact W.analyticAt i)
  ne_zero' i h := by
    apply W.ne_zero i; ext v; obtain ⟨L, hL⟩ := hinv
    have hq := DFunLike.congr_fun h (L.symm ∘ v)
    simp only [pullbackOneForm_apply, hΦ0, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at hq
    simpa [show fderiv 𝕜 Φ (0, 0) ∘ (L.symm ∘ v) = v from funext fun j ↦ by simp [← hL]] using hq
  transverse' i j hij := by
    rw [pullbackOneForm_def, pullbackOneForm_def, hΦ0, det2_compContinuousLinearMap]
    obtain ⟨L, hL⟩ := hinv
    exact mul_ne_zero (by rw [← hL]; exact (LinearEquiv.isUnit_det'
      (L : (𝕜 × 𝕜) ≃ₗ[𝕜] (𝕜 × 𝕜))).ne_zero) (W.transverse hij)
@[simp, grind =] theorem pullback_form (W : PlanarWeb 𝕜 k) (Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜)
    (hΦ0 : Φ (0, 0) = (0, 0)) (hΦ : AnalyticAt 𝕜 Φ (0, 0))
    (hinv : (fderiv 𝕜 Φ (0, 0)).IsInvertible) (i : Fin k) :
    (W.pullback Φ hΦ0 hΦ hinv).form i = pullbackOneForm Φ (W.form i) := by rfl
/-- Rescale each defining 1-form of a planar `k`-web by a nonvanishing analytic function. -/
def rescale (W : PlanarWeb 𝕜 k) (lam : Fin k → (𝕜 × 𝕜) → 𝕜)
    (hlam : ∀ i, AnalyticAt 𝕜 (lam i) (0, 0)) (hlam0 : ∀ i, lam i (0, 0) ≠ 0) : PlanarWeb 𝕜 k :=
  ⟨fun i p ↦ lam i p • W.form i p, fun i ↦ (hlam i).smul (W.analyticAt i),
    fun i ↦ smul_ne_zero (hlam0 i) (W.ne_zero i), fun i j hij ↦ by
      rw [det2_smul_left, det2_smul_right]
      exact mul_ne_zero (hlam0 i) (mul_ne_zero (hlam0 j) (W.transverse hij))⟩
@[simp, grind =] theorem rescale_form (W : PlanarWeb 𝕜 k) (lam : Fin k → (𝕜 × 𝕜) → 𝕜)
    (hlam : ∀ i, AnalyticAt 𝕜 (lam i) (0, 0)) (hlam0 : ∀ i, lam i (0, 0) ≠ 0) (i : Fin k) :
    (W.rescale lam hlam hlam0).form i = fun p ↦ lam i p • W.form i p := by rfl
/-- Two planar `k`-web germs `W₁` and `W₂` are *ordered isomorphic* if there exist an analytic local
diffeomorphism `Φ` fixing `(0, 0)` and nonvanishing analytic multipliers `u i` such that
`pullbackOneForm Φ (W₂.form i) =ᶠ[𝓝 (0, 0)] fun p ↦ u i p • W₁.form i p` for every `i`. -/
def IsOrderedIso (W₁ W₂ : PlanarWeb 𝕜 k) : Prop :=
  ∃ (Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜) (u : Fin k → (𝕜 × 𝕜) → 𝕜),
    Φ (0, 0) = (0, 0) ∧ AnalyticAt 𝕜 Φ (0, 0) ∧ (fderiv 𝕜 Φ (0, 0)).IsInvertible ∧
      (∀ i, AnalyticAt 𝕜 (u i) (0, 0)) ∧ (∀ i, u i (0, 0) ≠ 0) ∧
      ∀ i, pullbackOneForm Φ (W₂.form i) =ᶠ[𝓝 (0, 0)] fun p ↦ u i p • W₁.form i p
/-- Definitional unfolding of `IsOrderedIso`. -/
theorem isOrderedIso_def (W₁ W₂ : PlanarWeb 𝕜 k) :
    W₁.IsOrderedIso W₂ ↔
      ∃ (Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜) (u : Fin k → (𝕜 × 𝕜) → 𝕜),
        Φ (0, 0) = (0, 0) ∧ AnalyticAt 𝕜 Φ (0, 0) ∧ (fderiv 𝕜 Φ (0, 0)).IsInvertible ∧
          (∀ i, AnalyticAt 𝕜 (u i) (0, 0)) ∧ (∀ i, u i (0, 0) ≠ 0) ∧
          ∀ i, pullbackOneForm Φ (W₂.form i) =ᶠ[𝓝 (0, 0)] fun p ↦ u i p • W₁.form i p := Iff.rfl
/-- Characterization of `IsOrderedIso` via `pullback` and `rescale` up to germ equality. -/
theorem isOrderedIso_iff (W₁ W₂ : PlanarWeb 𝕜 k) :
    W₁.IsOrderedIso W₂ ↔
      ∃ (Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜) (hΦ0 : Φ (0, 0) = (0, 0)) (hΦ : AnalyticAt 𝕜 Φ (0, 0))
        (hinv : (fderiv 𝕜 Φ (0, 0)).IsInvertible) (u : Fin k → (𝕜 × 𝕜) → 𝕜)
        (hu : ∀ i, AnalyticAt 𝕜 (u i) (0, 0)) (hu0 : ∀ i, u i (0, 0) ≠ 0),
        ∀ i, (W₂.pullback Φ hΦ0 hΦ hinv).form i =ᶠ[𝓝 (0, 0)] (W₁.rescale u hu hu0).form i :=
  ⟨fun ⟨Φ, u, hΦ0, hΦ, hinv, hu, hu0, h⟩ ↦ ⟨Φ, hΦ0, hΦ, hinv, u, hu, hu0, h⟩,
   fun ⟨Φ, hΦ0, hΦ, hinv, u, hu, hu0, h⟩ ↦ ⟨Φ, u, hΦ0, hΦ, hinv, hu, hu0, h⟩⟩
/-- Ordered web isomorphism is reflexive. -/
theorem IsOrderedIso.refl (W : PlanarWeb 𝕜 k) : W.IsOrderedIso W :=
  ⟨id, fun _ _ ↦ 1, rfl, analyticAt_id, ⟨ContinuousLinearEquiv.refl 𝕜 (𝕜 × 𝕜), by simp⟩,
    fun _ ↦ analyticAt_const, fun _ ↦ one_ne_zero, fun _ ↦ .of_forall fun _ ↦ by simp⟩

/-- Local analytic inverse map `Ψ` around `(0, 0)` for a planar map `Φ` with invertible
derivative. -/
theorem exists_localInverse_analyticAt {Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜}
    (hΦ0 : Φ (0, 0) = (0, 0)) (hΦ : AnalyticAt 𝕜 Φ (0, 0))
    (hinv : (fderiv 𝕜 Φ (0, 0)).IsInvertible) :
    ∃ Ψ : 𝕜 × 𝕜 → 𝕜 × 𝕜, Ψ (0, 0) = (0, 0) ∧ AnalyticAt 𝕜 Ψ (0, 0) ∧
      (fderiv 𝕜 Ψ (0, 0)).IsInvertible ∧ Ψ ∘ Φ =ᶠ[𝓝 (0, 0)] id ∧ Φ ∘ Ψ =ᶠ[𝓝 (0, 0)] id := by
  obtain ⟨L, hL⟩ := hinv
  obtain ⟨Θ, hΘ, h0, -, -, hsymm⟩ := hΦ.exists_openPartialHomeomorph hL.symm Filter.univ_mem
  have h0t : (0, 0) ∈ Θ.target := by have hm := Θ.map_source h0; rwa [hΘ, hΦ0] at hm
  have hΨ_an : AnalyticAt 𝕜 Θ.symm (0, 0) := hsymm (0, 0) h0t
  have hΨ0 : Θ.symm (0, 0) = (0, 0) := by have hl := Θ.left_inv h0; rwa [hΘ, hΦ0] at hl
  have hleft : Θ.symm ∘ Φ =ᶠ[𝓝 (0, 0)] id := by
    filter_upwards [Θ.open_source.mem_nhds h0] with p hp; simpa [hΘ] using Θ.left_inv hp
  have hright : Φ ∘ Θ.symm =ᶠ[𝓝 (0, 0)] id := by
    filter_upwards [Θ.open_target.mem_nhds h0t] with q hq; simpa [hΘ] using Θ.right_inv hq
  refine ⟨Θ.symm, hΨ0, hΨ_an, ContinuousLinearMap.IsInvertible.of_inverse
    (g := fderiv 𝕜 Φ (0, 0)) ?_ ?_, hleft, hright⟩
  · have hΨd : DifferentiableAt 𝕜 Θ.symm (Φ (0, 0)) := by rw [hΦ0]; exact hΨ_an.differentiableAt
    have hfc := fderiv_comp (0, 0) hΨd hΦ.differentiableAt
    have hfe : fderiv 𝕜 (Θ.symm ∘ Φ) (0, 0) = fderiv 𝕜 id (0, 0) := hleft.fderiv_eq (𝕜 := 𝕜)
    rw [hΦ0] at hfc; rw [← hfc, hfe]; exact fderiv_id
  · have hΦd : DifferentiableAt 𝕜 Φ (Θ.symm (0, 0)) := by rw [hΨ0]; exact hΦ.differentiableAt
    have hfc := fderiv_comp (0, 0) hΦd hΨ_an.differentiableAt
    have hfe : fderiv 𝕜 (Φ ∘ Θ.symm) (0, 0) = fderiv 𝕜 id (0, 0) := hright.fderiv_eq (𝕜 := 𝕜)
    rw [hΨ0] at hfc; rw [← hfc, hfe]; exact fderiv_id
private lemma pullbackOneForm_comp_eventually {Φ Ψ : 𝕜 × 𝕜 → 𝕜 × 𝕜}
    (_hΦ0 : Φ (0, 0) = (0, 0)) (hΨ0 : Ψ (0, 0) = (0, 0))
    (hΦ : AnalyticAt 𝕜 Φ (0, 0)) (hΨ : AnalyticAt 𝕜 Ψ (0, 0))
    (hinv : Φ ∘ Ψ =ᶠ[𝓝 (0, 0)] id) (ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    pullbackOneForm Ψ (pullbackOneForm Φ ω) =ᶠ[𝓝 (0, 0)] ω := by
  have hΦd := (hΨ.continuousAt.tendsto.eventually
    (by rw [hΨ0]; exact hΦ.eventually_analyticAt)).mono fun _ ↦ AnalyticAt.differentiableAt
  have hcomp : pullbackOneForm Ψ (pullbackOneForm Φ ω) =ᶠ[𝓝 (0, 0)]
      pullbackOneForm (Φ ∘ Ψ) ω := by
    filter_upwards [hΦd, hΨ.eventually_analyticAt] with q h1 h2
    exact (pullbackOneForm_comp h1 h2.differentiableAt).symm
  have hcg := pullbackOneForm_congr (ω₁ := ω) (ω₂ := ω) hinv
    (hΦ.comp_of_eq hΨ hΨ0).continuousAt (.of_forall fun _ ↦ rfl)
  exact hcomp.trans (by simpa using hcg)
private lemma pullback_inverse_rel {W₁ W₂ : PlanarWeb 𝕜 k} {Φ Ψ : 𝕜 × 𝕜 → 𝕜 × 𝕜}
    {u : Fin k → (𝕜 × 𝕜) → 𝕜} (hΦ0 : Φ (0, 0) = (0, 0)) (hΨ0 : Ψ (0, 0) = (0, 0))
    (hΦ : AnalyticAt 𝕜 Φ (0, 0)) (hΨ : AnalyticAt 𝕜 Ψ (0, 0))
    (hright : Φ ∘ Ψ =ᶠ[𝓝 (0, 0)] id) (hu : ∀ i, AnalyticAt 𝕜 (u i) (0, 0))
    (hu0 : ∀ i, u i (0, 0) ≠ 0)
    (heq : ∀ i, pullbackOneForm Φ (W₂.form i) =ᶠ[𝓝 (0, 0)] fun p ↦ u i p • W₁.form i p)
    (i : Fin k) :
    pullbackOneForm Ψ (W₁.form i) =ᶠ[𝓝 (0, 0)] fun q ↦ (u i (Ψ q))⁻¹ • W₂.form i q := by
  have hne := hΨ.continuousAt.tendsto.eventually
    (by rw [hΨ0]; exact (hu i).continuousAt.eventually_ne (hu0 i))
  filter_upwards [pullbackOneForm_comp_eventually hΦ0 hΨ0 hΦ hΨ hright (W₂.form i),
    hΨ.continuousAt.tendsto.eventually (by rw [hΨ0]; exact heq i), hne] with q hcq hq hnq
  have h1 : pullbackOneForm Ψ (pullbackOneForm Φ (W₂.form i)) q =
      u i (Ψ q) • pullbackOneForm Ψ (W₁.form i) q := by
    ext v; simpa [pullbackOneForm_apply] using DFunLike.congr_fun hq (fderiv 𝕜 Ψ q ∘ v)
  rw [← hcq, h1, smul_smul, inv_mul_cancel₀ hnq, one_smul]
/-- Ordered web isomorphism is symmetric. -/
theorem IsOrderedIso.symm {W₁ W₂ : PlanarWeb 𝕜 k} (h : W₁.IsOrderedIso W₂) :
    W₂.IsOrderedIso W₁ := by
  obtain ⟨Φ, u, hΦ0, hΦ, hinv, hu, hu0, heq⟩ := h
  obtain ⟨Ψ, hΨ0, hΨ, hΨinv, -, hright⟩ := exists_localInverse_analyticAt hΦ0 hΦ hinv
  exact ⟨Ψ, fun i q ↦ (u i (Ψ q))⁻¹, hΨ0, hΨ, hΨinv,
    fun i ↦ ((hu i).comp_of_eq hΨ hΨ0).inv (by simp [hΨ0, hu0 i]),
    fun i ↦ by simp [hΨ0, hu0 i], pullback_inverse_rel hΦ0 hΨ0 hΦ hΨ hright hu hu0 heq⟩
/-- Ordered web isomorphism is transitive. -/
theorem IsOrderedIso.trans {W₁ W₂ W₃ : PlanarWeb 𝕜 k}
    (h₁₂ : W₁.IsOrderedIso W₂) (h₂₃ : W₂.IsOrderedIso W₃) : W₁.IsOrderedIso W₃ := by
  obtain ⟨Φ₁₂, u₁₂, h12_0, h12_an, h12_inv, hu12, hu12_0, heq12⟩ := h₁₂
  obtain ⟨Φ₂₃, u₂₃, h23_0, h23_an, h23_inv, hu23, hu23_0, heq23⟩ := h₂₃
  refine ⟨Φ₂₃ ∘ Φ₁₂, fun i p ↦ u₂₃ i (Φ₁₂ p) * u₁₂ i p, by simp [h12_0, h23_0],
    h23_an.comp_of_eq h12_an h12_0, ?_, fun i ↦ ((hu23 i).comp_of_eq h12_an h12_0).mul (hu12 i),
    fun i ↦ mul_ne_zero (by simp [h12_0, hu23_0 i]) (hu12_0 i), fun i ↦ ?_⟩
  · rw [fderiv_comp (0, 0) (by rw [h12_0]; exact h23_an.differentiableAt) h12_an.differentiableAt,
      h12_0]; exact h23_inv.comp h12_inv
  · have hΦ₂₃ := (h12_an.continuousAt.tendsto.eventually
      (by rw [h12_0]; exact h23_an.eventually_analyticAt)).mono fun _ ↦ AnalyticAt.differentiableAt
    filter_upwards [hΦ₂₃, h12_an.eventually_analyticAt,
      h12_an.continuousAt.tendsto.eventually (by rw [h12_0]; exact heq23 i), heq12 i] with
        p h1 h2 h23p h12p
    rw [pullbackOneForm_comp h1 h2.differentiableAt]
    have hp1 : pullbackOneForm Φ₁₂ (pullbackOneForm Φ₂₃ (W₃.form i)) p =
        u₂₃ i (Φ₁₂ p) • pullbackOneForm Φ₁₂ (W₂.form i) p := by
      ext v; simpa [pullbackOneForm_apply] using DFunLike.congr_fun h23p (fderiv 𝕜 Φ₁₂ p ∘ v)
    rw [hp1, h12p, smul_smul]

/-- Ordered web isomorphism is preserved under simultaneous index permutation. -/
theorem IsOrderedIso.permute {W₁ W₂ : PlanarWeb 𝕜 k} (h : W₁.IsOrderedIso W₂)
    (σ : Equiv.Perm (Fin k)) : (W₁.permute σ).IsOrderedIso (W₂.permute σ) := by
  obtain ⟨Φ, u, hΦ0, hΦ, hinv, hu, hu0, heq⟩ := h
  exact ⟨Φ, fun i ↦ u (σ i), hΦ0, hΦ, hinv, fun i ↦ hu (σ i), fun i ↦ hu0 (σ i),
    fun i ↦ heq (σ i)⟩
/-- Pulling back a web produces an ordered isomorphic web. -/
theorem isOrderedIso_pullback (W : PlanarWeb 𝕜 k) (Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜) (hΦ0 : Φ (0, 0) = (0, 0))
    (hΦ : AnalyticAt 𝕜 Φ (0, 0)) (hinv : (fderiv 𝕜 Φ (0, 0)).IsInvertible) :
    (W.pullback Φ hΦ0 hΦ hinv).IsOrderedIso W :=
  ⟨Φ, fun _ _ ↦ 1, hΦ0, hΦ, hinv, fun _ ↦ analyticAt_const, fun _ ↦ one_ne_zero,
    fun _ ↦ .of_forall fun _ ↦ by simp⟩
/-- Rescaling a web by nonvanishing analytic functions produces an ordered isomorphic web. -/
theorem isOrderedIso_rescale (W : PlanarWeb 𝕜 k) (lam : Fin k → (𝕜 × 𝕜) → 𝕜)
    (hlam : ∀ i, AnalyticAt 𝕜 (lam i) (0, 0)) (hlam0 : ∀ i, lam i (0, 0) ≠ 0) :
    (W.rescale lam hlam hlam0).IsOrderedIso W :=
  IsOrderedIso.symm ⟨id, lam, rfl, analyticAt_id, ⟨ContinuousLinearEquiv.refl 𝕜 (𝕜 × 𝕜), by simp⟩,
    hlam, hlam0, fun _ ↦ .of_forall fun _ ↦ by simp⟩
/-- Two planar `k`-web germs `W₁` and `W₂` are *isomorphic* if they are ordered isomorphic after
permuting the indices of `W₂`. -/
def IsIso (W₁ W₂ : PlanarWeb 𝕜 k) : Prop :=
  ∃ σ : Equiv.Perm (Fin k), W₁.IsOrderedIso (W₂.permute σ)
/-- Definitional unfolding of `IsIso`. -/
theorem isIso_def (W₁ W₂ : PlanarWeb 𝕜 k) :
    W₁.IsIso W₂ ↔ ∃ σ : Equiv.Perm (Fin k), W₁.IsOrderedIso (W₂.permute σ) := Iff.rfl
/-- Characterization of `IsIso` via explicit permutation, local diffeomorphism, and multipliers. -/
theorem isIso_iff (W₁ W₂ : PlanarWeb 𝕜 k) :
    W₁.IsIso W₂ ↔
      ∃ (σ : Equiv.Perm (Fin k)) (Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜) (u : Fin k → (𝕜 × 𝕜) → 𝕜),
        Φ (0, 0) = (0, 0) ∧ AnalyticAt 𝕜 Φ (0, 0) ∧ (fderiv 𝕜 Φ (0, 0)).IsInvertible ∧
          (∀ i, AnalyticAt 𝕜 (u i) (0, 0)) ∧ (∀ i, u i (0, 0) ≠ 0) ∧
          ∀ i, pullbackOneForm Φ (W₂.form (σ i)) =ᶠ[𝓝 (0, 0)] fun p ↦ u i p • W₁.form i p := Iff.rfl

/-- An ordered isomorphism is a web isomorphism. -/
theorem IsIso.of_isOrderedIso {W₁ W₂ : PlanarWeb 𝕜 k} (h : W₁.IsOrderedIso W₂) :
    W₁.IsIso W₂ := ⟨1, by simpa using h⟩
/-- Web isomorphism is reflexive. -/
theorem IsIso.refl (W : PlanarWeb 𝕜 k) : W.IsIso W := IsIso.of_isOrderedIso (.refl W)
/-- Web isomorphism is symmetric. -/
theorem IsIso.symm {W₁ W₂ : PlanarWeb 𝕜 k} (h : W₁.IsIso W₂) : W₂.IsIso W₁ := by
  obtain ⟨σ, hσ⟩ := h; refine ⟨σ⁻¹, ?_⟩
  have h1 := (hσ.permute σ⁻¹).symm; rwa [permute_mul, mul_inv_cancel, permute_one] at h1
/-- Web isomorphism is transitive. -/
theorem IsIso.trans {W₁ W₂ W₃ : PlanarWeb 𝕜 k} (h₁₂ : W₁.IsIso W₂) (h₂₃ : W₂.IsIso W₃) :
    W₁.IsIso W₃ := by
  obtain ⟨σ, hσ⟩ := h₁₂; obtain ⟨τ, hτ⟩ := h₂₃
  exact ⟨τ * σ, hσ.trans (by simpa [permute_mul] using hτ.permute σ)⟩
/-- Permuting a web produces an isomorphic web. -/
theorem isIso_permute (W : PlanarWeb 𝕜 k) (σ : Equiv.Perm (Fin k)) : (W.permute σ).IsIso W :=
  ⟨σ, .refl _⟩
/-- Pulling back a web produces an isomorphic web. -/
theorem isIso_pullback (W : PlanarWeb 𝕜 k) (Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜) (hΦ0 : Φ (0, 0) = (0, 0))
    (hΦ : AnalyticAt 𝕜 Φ (0, 0)) (hinv : (fderiv 𝕜 Φ (0, 0)).IsInvertible) :
    (W.pullback Φ hΦ0 hΦ hinv).IsIso W := .of_isOrderedIso (isOrderedIso_pullback W Φ hΦ0 hΦ hinv)
/-- Rescaling a web produces an isomorphic web. -/
theorem isIso_rescale (W : PlanarWeb 𝕜 k) (lam : Fin k → (𝕜 × 𝕜) → 𝕜)
    (hlam : ∀ i, AnalyticAt 𝕜 (lam i) (0, 0)) (hlam0 : ∀ i, lam i (0, 0) ≠ 0) :
    (W.rescale lam hlam hlam0).IsIso W := .of_isOrderedIso (isOrderedIso_rescale W lam hlam hlam0)

end WebOperations
section AbelianRelations
variable {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
private lemma extDeriv_zero_form :
    extDeriv (0 : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) = 0 := by
  ext p v; simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
private lemma fun_add_smul_form (u v : 𝕜 × 𝕜 → 𝕜) (ω : 𝕜 × 𝕜 → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    (fun q ↦ (u + v) q • ω q) = (fun q ↦ u q • ω q) + (fun q ↦ v q • ω q) := by
  ext q w; simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]; ring
/-- The `𝕜`-vector space of abelian relations of a planar `k`-web `W`: tuples of closed analytic
1-form germs `(u_i W.form_i)_{i < k}` at `(0, 0)` whose sum is zero. -/
def abelianRelationSpace (W : PlanarWeb 𝕜 k) :
    Submodule 𝕜 (Fin k → Filter.Germ (𝓝 ((0 : 𝕜), (0 : 𝕜))) ((𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜)) where
  carrier := {α | (∀ i, ∃ u : 𝕜 × 𝕜 → 𝕜, AnalyticAt 𝕜 u (0, 0) ∧
    α i = ↑(fun p ↦ u p • W.form i p) ∧
    extDeriv (fun p ↦ u p • W.form i p) =ᶠ[𝓝 (0, 0)] 0) ∧ ∑ i, α i = 0}
  zero_mem' := ⟨fun i ↦ ⟨fun _ ↦ 0, analyticAt_const, by
    rw [show (fun p ↦ (0 : 𝕜) • W.form i p) = 0 from by ext p v; simp, Pi.zero_apply,
      Filter.Germ.coe_zero],
    by rw [show (fun p ↦ (0 : 𝕜) • W.form i p) = 0 from by ext p v; simp]
       exact Filter.EventuallyEq.of_eq extDeriv_zero_form⟩, by simp⟩
  add_mem' := by
    rintro α β ⟨hα, hαsum⟩ ⟨hβ, hβsum⟩
    refine ⟨fun i ↦ ?_, by simp [Finset.sum_add_distrib, hαsum, hβsum]⟩
    obtain ⟨u, hu, hαi, hdu⟩ := hα i; obtain ⟨v, hv, hβi, hdv⟩ := hβ i
    refine ⟨u + v, hu.add hv, ?_, ?_⟩
    · rw [Pi.add_apply, hαi, hβi, ← Filter.Germ.coe_add, fun_add_smul_form]
    · have hu_d : ∀ᶠ p in 𝓝 ((0 : 𝕜), (0 : 𝕜)), DifferentiableAt 𝕜 (fun q ↦ u q • W.form i q) p :=
        ((hu.smul (W.analyticAt i)).eventually_analyticAt).mono fun _ h ↦ h.differentiableAt
      have hv_d : ∀ᶠ p in 𝓝 ((0 : 𝕜), (0 : 𝕜)), DifferentiableAt 𝕜 (fun q ↦ v q • W.form i q) p :=
        ((hv.smul (W.analyticAt i)).eventually_analyticAt).mono fun _ h ↦ h.differentiableAt
      filter_upwards [hu_d, hv_d, hdu, hdv] with p hp1 hp2 hd1 hd2
      rw [fun_add_smul_form, extDeriv_add hp1 hp2, hd1, hd2]; simp
  smul_mem' := by
    rintro c α ⟨hα, hαsum⟩
    refine ⟨fun i ↦ ?_, by simp [← Finset.smul_sum, hαsum]⟩
    obtain ⟨u, hu, hαi, hdu⟩ := hα i
    refine ⟨c • u, analyticAt_const.smul hu, ?_, ?_⟩
    · rw [Pi.smul_apply, hαi, ← Filter.Germ.coe_smul]; congr 1; ext p w; simp [smul_smul]
    · rw [show (fun q ↦ (c • u) q • W.form i q) = c • (fun q ↦ u q • W.form i q) from by
        ext q w; simp [smul_smul]]
      exact hdu.mono fun p hdp ↦ by simp [extDeriv_smul, hdp]
/-- Membership criterion for `W.abelianRelationSpace`. -/
theorem mem_abelianRelationSpace_iff (W : PlanarWeb 𝕜 k)
    (α : Fin k → Filter.Germ (𝓝 ((0 : 𝕜), (0 : 𝕜))) ((𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜)) :
    α ∈ W.abelianRelationSpace ↔
      (∀ i, ∃ u : 𝕜 × 𝕜 → 𝕜, AnalyticAt 𝕜 u (0, 0) ∧
        α i = ↑(fun p ↦ u p • W.form i p) ∧
        extDeriv (fun p ↦ u p • W.form i p) =ᶠ[𝓝 (0, 0)] 0) ∧ ∑ i, α i = 0 := Iff.rfl
/-- The rank of a planar `k`-web `W`: the `𝕜`-dimension of its space of abelian relations. -/
def rank (W : PlanarWeb 𝕜 k) : ℕ := Module.finrank 𝕜 W.abelianRelationSpace
/-- Definitional unfolding of `PlanarWeb.rank`. -/
theorem rank_def (W : PlanarWeb 𝕜 k) : W.rank = Module.finrank 𝕜 W.abelianRelationSpace := by rfl

private noncomputable def pullbackGermAtZeroFun (Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜) (hΦ0 : Φ (0, 0) = (0, 0))
    (hΦ : ContinuousAt Φ (0, 0))
    (γ : Filter.Germ (𝓝 ((0 : 𝕜), (0 : 𝕜))) ((𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜)) :
    Filter.Germ (𝓝 ((0 : 𝕜), (0 : 𝕜))) ((𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :=
  γ.liftOn (fun ω ↦ (↑(pullbackOneForm Φ ω) : Filter.Germ (𝓝 ((0 : 𝕜), (0 : 𝕜))) _))
    fun _ _ h ↦ Filter.Germ.coe_eq.mpr (pullbackOneForm_congr .rfl hΦ (by rw [hΦ0]; exact h))
private lemma pullbackGermAtZeroFun_coe (Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜) (hΦ0 : Φ (0, 0) = (0, 0))
    (hΦ : ContinuousAt Φ (0, 0)) (ω : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    pullbackGermAtZeroFun Φ hΦ0 hΦ ↑ω = ↑(pullbackOneForm Φ ω) := rfl
private noncomputable def pullbackGermAtZero (Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜) (hΦ0 : Φ (0, 0) = (0, 0))
    (hΦ : ContinuousAt Φ (0, 0)) :
    Filter.Germ (𝓝 ((0 : 𝕜), (0 : 𝕜))) ((𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) →ₗ[𝕜]
      Filter.Germ (𝓝 ((0 : 𝕜), (0 : 𝕜))) ((𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) where
  toFun := pullbackGermAtZeroFun Φ hΦ0 hΦ
  map_add' γ₁ γ₂ := Filter.Germ.inductionOn₂ γ₁ γ₂ fun ω₁ ω₂ ↦ by
    rw [← Filter.Germ.coe_add, pullbackGermAtZeroFun_coe, pullbackGermAtZeroFun_coe,
      pullbackGermAtZeroFun_coe, ← Filter.Germ.coe_add]
    exact Filter.Germ.coe_eq.mpr (.of_forall fun q ↦ pullbackOneForm_add Φ ω₁ ω₂ q)
  map_smul' c γ := Filter.Germ.inductionOn γ fun ω ↦ by
    rw [← Filter.Germ.coe_smul, RingHom.id_apply, pullbackGermAtZeroFun_coe,
      pullbackGermAtZeroFun_coe, ← Filter.Germ.coe_smul, pullbackOneForm_const_smul]
private lemma pullbackAbelian_mem {W₁ W₂ : PlanarWeb 𝕜 k} {Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜}
    {u : Fin k → (𝕜 × 𝕜) → 𝕜} (hΦ0 : Φ (0, 0) = (0, 0)) (hΦ : AnalyticAt 𝕜 Φ (0, 0))
    (hu : ∀ i, AnalyticAt 𝕜 (u i) (0, 0))
    (heq : ∀ i, pullbackOneForm Φ (W₂.form i) =ᶠ[𝓝 (0, 0)] fun p ↦ u i p • W₁.form i p)
    {α : Fin k → Filter.Germ (𝓝 ((0 : 𝕜), (0 : 𝕜))) ((𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜)}
    (hα : α ∈ W₂.abelianRelationSpace) :
    (fun i ↦ pullbackGermAtZero Φ hΦ0 hΦ.continuousAt (α i)) ∈ W₁.abelianRelationSpace := by
  rw [mem_abelianRelationSpace_iff] at hα ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · obtain ⟨v, hv, hαi, hdv⟩ := hα.1 i
    have heq_f : (fun p ↦ (v (Φ p) * u i p) • W₁.form i p) =ᶠ[𝓝 (0, 0)]
        pullbackOneForm Φ (fun q ↦ v q • W₂.form i q) :=
      (heq i).mono fun p hp ↦ by rw [pullbackOneForm_smul, hp, smul_smul]
    have hvw : AnalyticAt 𝕜 (fun q ↦ v q • W₂.form i q) (Φ (0, 0)) := by
      rw [hΦ0]; exact hv.smul (W₂.analyticAt i)
    refine ⟨fun p ↦ v (Φ p) * u i p, (hv.comp_of_eq hΦ hΦ0).mul (hu i), ?_,
      (Filter.EventuallyEq.extDeriv heq_f).trans
        (AnalyticAt.extDeriv_pullbackOneForm_eq_zero hvw hΦ (by rw [hΦ0]; exact hdv))⟩
    rw [hαi]; exact Filter.Germ.coe_eq.mpr heq_f.symm
  · have hlin := map_sum (pullbackGermAtZero Φ hΦ0 hΦ.continuousAt) α Finset.univ
    rw [← hlin, hα.2, map_zero]
/-- An ordered isomorphism `W₁.IsOrderedIso W₂` induces a linear equivalence between their abelian
relation spaces. -/
theorem IsOrderedIso.abelianRelationEquiv {W₁ W₂ : PlanarWeb 𝕜 k} (h : W₁.IsOrderedIso W₂) :
    Nonempty (W₂.abelianRelationSpace ≃ₗ[𝕜] W₁.abelianRelationSpace) := by
  obtain ⟨Φ, u, hΦ0, hΦ, hinv, hu, hu0, heq⟩ := h
  obtain ⟨Ψ, hΨ0, hΨ, -, hleft, hright⟩ := exists_localInverse_analyticAt hΦ0 hΦ hinv
  refine ⟨{
    toFun := fun α ↦ ⟨fun i ↦ pullbackGermAtZero Φ hΦ0 hΦ.continuousAt (α.1 i),
      pullbackAbelian_mem hΦ0 hΦ hu heq α.2⟩
    invFun := fun β ↦ ⟨fun i ↦ pullbackGermAtZero Ψ hΨ0 hΨ.continuousAt (β.1 i),
      pullbackAbelian_mem hΨ0 hΨ (fun i ↦ ((hu i).comp_of_eq hΨ hΨ0).inv (by simp [hΨ0, hu0 i]))
        (pullback_inverse_rel hΦ0 hΨ0 hΦ hΨ hright hu hu0 heq) β.2⟩
    map_add' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by
      simp only [Submodule.coe_add, Pi.add_apply, map_add]
    map_smul' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by
      simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, map_smul]
    left_inv := fun α ↦ Subtype.ext <| funext fun i ↦ by
      dsimp only
      refine Filter.Germ.inductionOn (α.1 i) fun ω ↦ ?_
      exact Filter.Germ.coe_eq.mpr (pullbackOneForm_comp_eventually hΦ0 hΨ0 hΦ hΨ hright ω)
    right_inv := fun β ↦ Subtype.ext <| funext fun i ↦ by
      dsimp only
      refine Filter.Germ.inductionOn (β.1 i) fun ω ↦ ?_
      exact Filter.Germ.coe_eq.mpr (pullbackOneForm_comp_eventually hΨ0 hΦ0 hΨ hΦ hleft ω) }⟩
/-- Permuting the web foliations induces a canonical linear equivalence on abelian relations. -/
def permuteAbelianRelationEquiv (W : PlanarWeb 𝕜 k) (σ : Equiv.Perm (Fin k)) :
    (W.permute σ).abelianRelationSpace ≃ₗ[𝕜] W.abelianRelationSpace where
  toFun α := ⟨fun i ↦ α.1 (σ⁻¹ i), by
    have hα := (mem_abelianRelationSpace_iff _ _).mp α.2; rw [mem_abelianRelationSpace_iff]
    exact ⟨fun i ↦ let ⟨u, hu, h1, h2⟩ := hα.1 (σ⁻¹ i)
      ⟨u, hu, by simpa using h1, by simpa using h2⟩, by simpa [Equiv.sum_comp] using hα.2⟩⟩
  invFun β := ⟨fun i ↦ β.1 (σ i), by
    have hβ := (mem_abelianRelationSpace_iff _ _).mp β.2; rw [mem_abelianRelationSpace_iff]
    exact ⟨fun i ↦ hβ.1 (σ i), by simpa [Equiv.sum_comp] using hβ.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Subtype.ext <| funext fun _ ↦ by simp
  right_inv _ := Subtype.ext <| funext fun _ ↦ by simp

/-- Isomorphic planar `k`-webs have linearly equivalent abelian relation spaces. -/
theorem IsIso.abelianRelationEquiv {W₁ W₂ : PlanarWeb 𝕜 k} (h : W₁.IsIso W₂) :
    Nonempty (W₂.abelianRelationSpace ≃ₗ[𝕜] W₁.abelianRelationSpace) := by
  obtain ⟨σ, hσ⟩ := h; obtain ⟨e⟩ := hσ.abelianRelationEquiv
  exact ⟨(permuteAbelianRelationEquiv W₂ σ).symm.trans e⟩
/-- Isomorphic planar `k`-webs have equal rank. -/
theorem IsIso.rank_eq {W₁ W₂ : PlanarWeb 𝕜 k} (h : W₁.IsIso W₂) : W₁.rank = W₂.rank := by
  obtain ⟨e⟩ := h.abelianRelationEquiv; exact e.finrank_eq.symm
end AbelianRelations
section FirstIntegralCharacterization
variable {𝕜 : Type*} [RCLike 𝕜]
/-- A function analytic at `x₀` whose Fréchet derivative vanishes near `x₀` is locally constant. -/
theorem eq_const_eventually_of_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace ℝ E] {g : E → 𝕜} {x₀ : E} (hg : AnalyticAt 𝕜 g x₀)
    (hfd : fderiv 𝕜 g =ᶠ[𝓝 x₀] 0) : g =ᶠ[𝓝 x₀] fun _ ↦ g x₀ := by
  obtain ⟨r, hr_pos, hr_an⟩ := hg.exists_ball_analyticOnNhd
  obtain ⟨r', hr'_pos, hr'⟩ := Metric.eventually_nhds_iff_ball.mp hfd
  let R : ℝ := min r r'; have hR_pos : 0 < R := lt_min hr_pos hr'_pos
  have hdiff : DifferentiableOn 𝕜 g (Metric.ball x₀ R) :=
    (hr_an.mono (Metric.ball_subset_ball (min_le_left _ _))).differentiableOn
  have hderiv : ∀ x ∈ Metric.ball x₀ R, fderivWithin 𝕜 g (Metric.ball x₀ R) x = 0 := fun x hx ↦ by
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hx]
    exact hr' x (Metric.ball_subset_ball (min_le_right _ _) hx)
  filter_upwards [Metric.ball_mem_nhds x₀ hR_pos] with x hx
  exact (convex_ball x₀ R).is_const_of_fderivWithin_eq_zero hdiff hderiv hx
    (Metric.mem_ball_self hR_pos)
/-- A planar analytic function whose coordinate partial derivatives vanish near `p₀` is locally
constant. -/
theorem eq_const_eventually_of_partials_eq_zero {g : 𝕜 × 𝕜 → 𝕜} {p₀ : 𝕜 × 𝕜}
    (hg : AnalyticAt 𝕜 g p₀) (hx : partialX g =ᶠ[𝓝 p₀] 0) (hy : partialY g =ᶠ[𝓝 p₀] 0) :
    g =ᶠ[𝓝 p₀] fun _ ↦ g p₀ := by
  refine eq_const_eventually_of_fderiv_eq_zero hg ?_
  filter_upwards [hg.eventually_analyticAt, hx, hy] with p hp hpx hpy
  apply ContinuousLinearMap.ext; intro v
  simp [fderiv_eq_partialX_add_partialY hp.differentiableAt, hpx, hpy]

/-- Every univariate function `b` analytic at `z₀` admits a local analytic antiderivative
vanishing at `z₀`. -/
theorem exists_analyticAt_antideriv {b : 𝕜 → 𝕜} {z₀ : 𝕜} (hb : AnalyticAt 𝕜 b z₀) :
    ∃ a : 𝕜 → 𝕜, AnalyticAt 𝕜 a z₀ ∧ a z₀ = 0 ∧ deriv a =ᶠ[𝓝 z₀] b := by
  obtain ⟨p, r, hp⟩ := hb
  let c : ℕ → 𝕜 := fun n ↦ p.coeff n
  let d : ℕ → 𝕜 := fun n ↦ match n with | 0 => 0 | m + 1 => c m / ((m : 𝕜) + 1)
  let q : FormalMultilinearSeries 𝕜 𝕜 𝕜 := FormalMultilinearSeries.ofScalars 𝕜 d
  have hrq : r ≤ q.radius := ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ by
    obtain ⟨C, _, hC⟩ := p.norm_mul_pow_le_of_lt_radius (hρ.trans_le hp.r_le)
    refine FormalMultilinearSeries.le_radius_of_bound q (max C 0 * (ρ : ℝ)) fun n ↦ ?_
    rcases n with _ | m
    · simp only [q, FormalMultilinearSeries.ofScalars_norm, d, norm_zero, pow_zero, mul_one]
      positivity
    · have hm1 : ‖((m : 𝕜) + 1)‖ = (m : ℝ) + 1 := by
        rw [show ((m : 𝕜) + 1) = (((m : ℝ) + 1 : ℝ) : 𝕜) by push_cast; rfl,
          RCLike.norm_ofReal, abs_of_pos (by positivity)]
      have hcn : ‖c m‖ ≤ ‖p m‖ := by
        calc ‖c m‖ = ‖p m (fun _ ↦ (1 : 𝕜))‖ := rfl
          _ ≤ ‖p m‖ * ∏ _ : Fin m, ‖(1 : 𝕜)‖ := (p m).le_opNorm _
          _ = ‖p m‖ := by simp only [norm_one, Finset.prod_const_one, mul_one]
      have hle : ‖c m‖ / ((m : ℝ) + 1) ≤ ‖p m‖ :=
        (div_le_div_of_nonneg_right hcn (by positivity)).trans
          (div_le_self (norm_nonneg _) (by linarith))
      rw [FormalMultilinearSeries.ofScalars_norm]; simp only [d, norm_div, hm1]
      calc (‖c m‖ / ((m : ℝ) + 1)) * (ρ : ℝ) ^ (m + 1)
          = (‖c m‖ / ((m : ℝ) + 1)) * (ρ : ℝ) ^ m * (ρ : ℝ) := by ring
        _ ≤ ‖p m‖ * (ρ : ℝ) ^ m * (ρ : ℝ) := by gcongr
        _ ≤ max C 0 * (ρ : ℝ) := by gcongr; exact (hC m).trans (le_max_left _ _)
  have hq := (q.hasFPowerSeriesOnBall (hp.r_pos.trans_le hrq)).mono hp.r_pos hrq
  let a : 𝕜 → 𝕜 := fun z ↦ q.sum (z - z₀)
  refine ⟨a, hq.analyticAt.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self z₀), ?_, ?_⟩
  · have hq0 : q.sum 0 = 0 := by
      rw [← hq.coeff_zero (fun _ ↦ (0 : 𝕜))]; simp [q, d]
    simpa [a] using hq0
  · filter_upwards [Metric.eball_mem_nhds z₀ hp.r_pos] with z hz
    have hy : ‖z - z₀‖ₑ < r := by simpa [Metric.mem_eball, eDist_eq_eNorm_sub] using hz
    have hqd := (hq.analyticAt_of_mem (by simpa [edist_zero_right] using hy)).differentiableAt
    rw [show deriv a z = deriv q.sum (z - z₀) from by
      change deriv (q.sum ∘ fun w ↦ w - z₀) z = deriv q.sum (z - z₀)
      simpa using (hqd.hasDerivAt.comp z ((hasDerivAt_id z).sub_const z₀)).deriv,
      ← iteratedDeriv_one, hq.iteratedDeriv_eq_tsum_descFactorial_mul_pow hy 1]
    have hsum_b : HasSum (fun m : ℕ ↦ c m * (z - z₀) ^ m) (b z) := by
      have hpb := hp.hasSum (by simpa [Metric.mem_eball, eDist_eq_eNorm_sub] using hz)
      rw [add_sub_cancel] at hpb
      exact hpb.congr_fun fun m ↦ by
        rw [show (fun _ : Fin m ↦ z - z₀) = fun _ ↦ (z - z₀) • (1 : 𝕜) from by simp,
          (p m).map_smul_univ, Finset.prod_const, Finset.card_fin, smul_eq_mul, mul_comm]; rfl
    refine HasSum.tsum_eq ?_; rw [← hasSum_nat_add_iff' 1]
    rw [Finset.sum_range_one, show ↑(Nat.descFactorial 0 1) * d 0 * (z - z₀) ^ (0 - 1) = 0 from by
      simp [d], sub_zero]
    exact hsum_b.congr_fun fun m ↦ by
      simp only [Nat.add_sub_cancel, Nat.descFactorial_one, Nat.cast_add, Nat.cast_one, d]
      rw [mul_div_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero m)]
private lemma exists_analyticAt_univariate_of_extDeriv_smul_diffForm_eq_zero {f u : 𝕜 × 𝕜 → 𝕜}
    (hf : AnalyticAt 𝕜 f (0, 0)) (hdf : fderiv 𝕜 f (0, 0) ≠ 0) (hu : AnalyticAt 𝕜 u (0, 0))
    (hclosed : extDeriv (fun p ↦ u p • diffForm f p) =ᶠ[𝓝 (0, 0)] 0) :
    ∃ a : 𝕜 → 𝕜, AnalyticAt 𝕜 a (f (0, 0)) ∧ a (f (0, 0)) = 0 ∧
      (fun p ↦ u p • diffForm f p) =ᶠ[𝓝 (0, 0)] diffForm (fun p ↦ a (f p)) := by classical
  let proj : 𝕜 × 𝕜 →L[𝕜] 𝕜 := if partialX f (0, 0) ≠ 0 then .snd 𝕜 𝕜 𝕜 else .fst 𝕜 𝕜 𝕜
  let Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜 := fun p ↦ (f p - f (0, 0), proj p)
  have hΦ0 : Φ (0, 0) = (0, 0) := by dsimp [Φ, proj]; split_ifs <;> simp
  have hΦ_an : AnalyticAt 𝕜 Φ (0, 0) := (hf.sub analyticAt_const).prod (proj.analyticAt _)
  have hf_d := hf.differentiableAt
  have hΦ_inv : (fderiv 𝕜 Φ (0, 0)).IsInvertible := by
    rw [isInvertible_prod_iff_det_ne_zero,
      ((hf_d.hasFDerivAt.sub_const (f (0, 0))).prodMk proj.hasFDerivAt).fderiv]
    dsimp only [proj]; split_ifs with hfx
    · simpa [← partialX_eq_fderiv hf_d] using hfx
    · have hfy : partialY f (0, 0) ≠ 0 := fun h0 ↦ hdf <| ContinuousLinearMap.ext fun v ↦ by
        rw [fderiv_eq_partialX_add_partialY hf_d, not_ne_iff.mp hfx, h0]; simp
      simpa [← partialY_eq_fderiv hf_d] using hfy
  obtain ⟨Ψ, hΨ0, hΨ_an, -, hleft, hright⟩ := exists_localInverse_analyticAt hΦ0 hΦ_an hΦ_inv
  let v : 𝕜 × 𝕜 → 𝕜 := u ∘ Ψ
  have hv_an : AnalyticAt 𝕜 v (0, 0) := hu.comp_of_eq hΨ_an hΨ0
  have hfΨ : (fun q ↦ f (Ψ q)) =ᶠ[𝓝 (0, 0)] fun q ↦ f (0, 0) + q.1 :=
    hright.mono fun q hq ↦ eq_add_of_sub_eq' (by simpa [Φ] using congrArg Prod.fst hq)
  have hpb_form : pullbackOneForm Ψ (fun p ↦ u p • diffForm f p) =ᶠ[𝓝 (0, 0)]
      fun q ↦ v q • dxForm 𝕜 q := by
    have hf_d_Ψ := (hΨ_an.continuousAt.tendsto.eventually
      (by rw [hΨ0]; exact hf.eventually_analyticAt)).mono fun _ ↦ AnalyticAt.differentiableAt
    have hd_fΨ : diffForm (f ∘ Ψ) =ᶠ[𝓝 (0, 0)] dxForm 𝕜 := by
      filter_upwards [hfΨ.fderiv (𝕜 := 𝕜)] with q hfq; ext w
      rw [diffForm_apply, show f ∘ Ψ = fun q ↦ f (Ψ q) from rfl, hfq,
        (hasFDerivAt_fst.const_add (f (0, 0))).fderiv]; rfl
    filter_upwards [hΨ_an.eventually_analyticAt, hf_d_Ψ, hd_fΨ] with q hΨq hfΨq hdfq
    rw [pullbackOneForm_smul, pullbackOneForm_diffForm hΨq.differentiableAt hfΨq, hdfq]; rfl
  have hvy_zero : partialY v =ᶠ[𝓝 (0, 0)] 0 := by
    have hv_cl : extDeriv (fun q ↦ v q • dxForm 𝕜 q) =ᶠ[𝓝 (0, 0)] 0 :=
      (Filter.EventuallyEq.extDeriv hpb_form.symm).trans
        (AnalyticAt.extDeriv_pullbackOneForm_eq_zero
          (by rw [hΨ0]; exact hu.smul (analyticAt_diffForm hf))
          hΨ_an (by rw [hΨ0]; exact hclosed))
    filter_upwards [hv_an.eventually_analyticAt, hv_cl] with q hq hdq
    have hd1 : extDeriv (mkOneForm v (fun _ ↦ 0)) q = 0 := by
      rw [show mkOneForm v (fun _ ↦ 0) = fun p ↦ v p • dxForm 𝕜 p from by ext p w; simp [mkOneForm]]
      exact hdq
    rw [extDeriv_mkOneForm_eq_zero_iff hq.differentiableAt (differentiableAt_const _),
      partialX_def, deriv_const'] at hd1; exact hd1.symm
  obtain ⟨r, hr_pos, hr_an⟩ := hv_an.exists_ball_analyticOnNhd
  obtain ⟨r', hr'_pos, hr'⟩ := Metric.eventually_nhds_iff_ball.mp hvy_zero
  let R : ℝ := min r r'; have hR_pos : 0 < R := lt_min hr_pos hr'_pos
  have hv_const : ∀ q ∈ Metric.ball ((0 : 𝕜), (0 : 𝕜)) R, v q = v (q.1, 0) := fun q hq ↦ by
    rw [Metric.mem_ball, show ((0 : 𝕜), (0 : 𝕜)) = 0 from rfl, dist_zero_right] at hq
    have hmem {s : ℝ} (hs : R ≤ s) {y : 𝕜} (hy : y ∈ Metric.ball 0 R) :
        (q.1, y) ∈ Metric.ball ((0 : 𝕜), (0 : 𝕜)) s := by
      rw [Metric.mem_ball, show ((0 : 𝕜), (0 : 𝕜)) = 0 from rfl, dist_zero_right, Prod.norm_def]
      exact max_lt (lt_of_lt_of_le (lt_of_le_of_lt (norm_fst_le q) hq) hs)
        (lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hy) hs)
    have hdiff_sl : DifferentiableOn 𝕜 (fun y ↦ v (q.1, y)) (Metric.ball 0 R) := fun y hy ↦
      ((hr_an (q.1, y) (hmem (min_le_left _ _) hy)).differentiableAt.comp y
        ((differentiableAt_const q.1).prodMk differentiableAt_id)).differentiableWithinAt
    have hderiv_zero : ∀ y ∈ Metric.ball (0 : 𝕜) R,
        fderivWithin 𝕜 (fun t ↦ v (q.1, t)) (Metric.ball 0 R) y = 0 := fun y hy ↦ by
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hy]
      have hd_sl := (hdiff_sl y hy).differentiableAt (Metric.isOpen_ball.mem_nhds hy)
      have hpy : deriv (fun s ↦ v (q.1, s)) y = 0 := hr' (q.1, y) (hmem (min_le_right _ _) hy)
      apply ContinuousLinearMap.ext; intro t
      have ht := congrArg (· t) hd_sl.hasDerivAt.hasFDerivAt.fderiv
      rw [ht]; simp [hpy]
    exact (convex_ball (0 : 𝕜) R).is_const_of_fderivWithin_eq_zero hdiff_sl hderiv_zero
      (by simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt (norm_snd_le q) hq)
      (Metric.mem_ball_self hR_pos)
  let b : 𝕜 → 𝕜 := fun z ↦ v (z - f (0, 0), 0)
  obtain ⟨a, ha_an, ha0, ha_deriv⟩ := exists_analyticAt_antideriv
    (hv_an.comp_of_eq ((analyticAt_id.sub analyticAt_const).prod analyticAt_const) (by simp) :
      AnalyticAt 𝕜 b (f (0, 0)))
  refine ⟨a, ha_an, ha0, ?_⟩
  filter_upwards [hleft, hΦ_an.continuousAt.tendsto
      (by rw [hΦ0]; exact Metric.ball_mem_nhds _ hR_pos),
    hf.continuousAt.tendsto.eventually ha_deriv, hf.eventually_analyticAt,
    hf.continuousAt.tendsto.eventually
      (ha_an.eventually_analyticAt.mono fun _ ↦ AnalyticAt.differentiableAt)] with
      p hp_inv hp_ball hdp hfp hap
  have hup : u p = deriv a (f p) := by
    have h2 : v (Φ p) = u p := by change u (Ψ (Φ p)) = u p; rw [show Ψ (Φ p) = p from hp_inv]
    have hb_eq : b (f p) = deriv a (f p) := Eq.symm hdp
    rw [← h2, hv_const (Φ p) hp_ball]; exact hb_eq
  rw [hup, diffForm_comp_univariate hap hfp.differentiableAt]

/-- If a univariate analytic function `a` vanishes at `f (0, 0)` and `da(f) df = 0` near
`(0, 0)` where `df (0, 0) ≠ 0`, then `a` vanishes near `f (0, 0)`. -/
theorem exists_deriv_eq_zero_of_smul_diffForm_eq_zero {f : 𝕜 × 𝕜 → 𝕜} {a : 𝕜 → 𝕜}
    (hf : AnalyticAt 𝕜 f (0, 0)) (hdf : fderiv 𝕜 f (0, 0) ≠ 0)
    (ha : AnalyticAt 𝕜 a (f (0, 0))) (ha0 : a (f (0, 0)) = 0)
    (hzero : (fun p ↦ deriv a (f p) • diffForm f p) =ᶠ[𝓝 (0, 0)] 0) :
    a =ᶠ[𝓝 (f (0, 0))] 0 := by
  have hne : ∀ᶠ p in 𝓝 ((0 : 𝕜), (0 : 𝕜)), diffForm f p ≠ 0 :=
    (analyticAt_diffForm hf).continuousAt.eventually_ne fun h ↦
      hdf ((ContinuousAlternatingMap.ofSubsingleton 𝕜 (𝕜 × 𝕜) 𝕜 0).injective h)
  have hda := (hzero.and hne).mono fun _ ⟨hp, hne_p⟩ ↦ (smul_eq_zero.mp hp).resolve_right hne_p
  classical
  let γ : 𝕜 → 𝕜 × 𝕜 := if partialX f (0, 0) ≠ 0 then fun t ↦ (t, 0) else fun t ↦ (0, t)
  have hγ0 : γ 0 = (0, 0) := by dsimp [γ]; split_ifs <;> simp
  have hγ_an : AnalyticAt 𝕜 γ 0 := by
    dsimp only [γ]; split_ifs <;>
      [exact analyticAt_id.prod analyticAt_const; exact analyticAt_const.prod analyticAt_id]
  have hg_deriv : deriv (fun t ↦ f (γ t)) 0 ≠ 0 := by
    dsimp only [γ]; split_ifs with hfx
    · exact hfx
    · exact fun h0 ↦ hdf <| ContinuousLinearMap.ext fun v ↦ by
        change partialY f (0, 0) = 0 at h0
        rw [fderiv_eq_partialX_add_partialY hf.differentiableAt, not_ne_iff.mp hfx, h0]; simp
  let F : 𝕜 × 𝕜 → 𝕜 := fun p ↦ f (γ p.2) - p.1
  obtain ⟨σ, hσ_an, hσ0, hσ_eq, -⟩ :=
    ((hf.comp_of_eq (hγ_an.comp_of_eq analyticAt_snd rfl) (by simp [hγ0])).sub analyticAt_fst :
      AnalyticAt 𝕜 F (f (0, 0), 0)).exists_analyticAt_eventually_eq_zero_iff
      (by dsimp [F]; simp [hγ0]) (by simpa [F, deriv_sub_const] using hg_deriv)
  change AnalyticAt 𝕜 σ (f (0, 0)) at hσ_an; change σ (f (0, 0)) = 0 at hσ0
  change ∀ᶠ w in 𝓝 (f (0, 0)), F (w, σ w) = 0 at hσ_eq
  have hda_w : ∀ᶠ w in 𝓝 (f (0, 0)), deriv a w = 0 := by
    have hc : ContinuousAt (γ ∘ σ) (f (0, 0)) :=
      hγ_an.continuousAt.comp_of_eq hσ_an.continuousAt hσ0
    have hcomp : ∀ᶠ w in 𝓝 (f (0, 0)), deriv a (f (γ (σ w))) = 0 :=
      hc.tendsto.eventually (by rw [Function.comp_apply, hσ0, hγ0]; exact hda)
    filter_upwards [hσ_eq, hcomp] with w hw hdw
    have hfw : f (γ (σ w)) = w := sub_eq_zero.mp hw
    rwa [← hfw]
  have hfda : fderiv 𝕜 a =ᶠ[𝓝 (f (0, 0))] 0 := by
    filter_upwards [ha.eventually_analyticAt, hda_w] with w hw hdw
    apply ContinuousLinearMap.ext; intro t
    have ht := congrArg (· t) hw.differentiableAt.hasDerivAt.hasFDerivAt.fderiv
    rw [ht]; simp [hdw]
  filter_upwards [eq_const_eventually_of_fderiv_eq_zero ha hfda] with w hw; rwa [ha0] at hw
private lemma diffForm_comp_univariate_eventually {a : 𝕜 → 𝕜} {f : 𝕜 × 𝕜 → 𝕜}
    (hf : AnalyticAt 𝕜 f (0, 0)) (ha : AnalyticAt 𝕜 a (f (0, 0))) :
    diffForm (fun p ↦ a (f p)) =ᶠ[𝓝 (0, 0)] fun p ↦ deriv a (f p) • diffForm f p := by
  filter_upwards [hf.continuousAt.tendsto.eventually
    (ha.eventually_analyticAt.mono fun _ ↦ AnalyticAt.differentiableAt),
    hf.eventually_analyticAt] with p hap hfp
  exact diffForm_comp_univariate hap hfp.differentiableAt
private lemma diffForm_sum_eventually {k : ℕ} {f : Fin k → (𝕜 × 𝕜) → 𝕜} {a : Fin k → 𝕜 → 𝕜}
    (hf : ∀ i, AnalyticAt 𝕜 (f i) (0, 0)) (ha : ∀ i, AnalyticAt 𝕜 (a i) (f i (0, 0))) :
    diffForm (fun p ↦ ∑ i, a i (f i p)) =ᶠ[𝓝 (0, 0)]
      fun p ↦ ∑ i, diffForm (fun q ↦ a i (f i q)) p := by
  have hdiff_i := Filter.eventually_all.mpr fun i ↦
    (((ha i).comp_of_eq (hf i) rfl).eventually_analyticAt).mono fun _ ↦ AnalyticAt.differentiableAt
  refine hdiff_i.mono fun p hp ↦ ?_; ext v
  have hs := fderiv_sum (u := Finset.univ) (A := fun i q ↦ a i (f i q)) (x := p) fun i _ ↦ hp i
  rw [diffForm_apply, show (fun p ↦ ∑ i, a i (f i p)) = ∑ i, fun q ↦ a i (f i q) from by
    ext q; simp, hs]
  simp [diffForm_apply]
private lemma germ_finset_sum {α M : Type*} [AddCommMonoid M] {ι : Type*}
    (l : Filter α) (s : Finset ι) (g : ι → α → M) :
    ∑ i ∈ s, (↑(g i) : Filter.Germ l M) = ↑(fun p ↦ ∑ i ∈ s, g i p) := by classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | @insert a s has ih =>
    rw [Finset.sum_insert has, ih, ← Filter.Germ.coe_add]
    congr 1; funext p; dsimp only [Pi.add_apply]
    exact (Finset.sum_insert (f := fun i ↦ g i p) has).symm
/-- Abelian relation constructed from univariate analytic functions `a i` whose composition sum
`∑ i, a i (f i p)` is locally constant near `(0, 0)`. -/
theorem mem_abelianRelationSpace_ofFirstIntegrals {k : ℕ} (f : Fin k → (𝕜 × 𝕜) → 𝕜)
    (hf : ∀ i, AnalyticAt 𝕜 (f i) (0, 0)) (hdf : ∀ i, fderiv 𝕜 (f i) (0, 0) ≠ 0)
    (htrans : ∀ i j, i ≠ j → det2 (diffForm (f i) (0, 0)) (diffForm (f j) (0, 0)) ≠ 0)
    (a : Fin k → 𝕜 → 𝕜) (ha : ∀ i, AnalyticAt 𝕜 (a i) (f i (0, 0)))
    (hc : ∃ c : 𝕜, (fun p ↦ ∑ i, a i (f i p)) =ᶠ[𝓝 (0, 0)] fun _ ↦ c) :
    (fun i ↦ (↑(fun p ↦ deriv (a i) (f i p) •
        (ofFirstIntegrals f hf hdf htrans).form i p) :
      Filter.Germ (𝓝 ((0 : 𝕜), (0 : 𝕜))) ((𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜))) ∈
      (ofFirstIntegrals f hf hdf htrans).abelianRelationSpace := by
  let W := ofFirstIntegrals f hf hdf htrans
  rw [mem_abelianRelationSpace_iff]
  refine ⟨fun i ↦ ⟨fun p ↦ deriv (a i) (f i p), (ha i).deriv.comp_of_eq (hf i) rfl, rfl,
    (Filter.EventuallyEq.extDeriv (diffForm_comp_univariate_eventually (hf i) (ha i)).symm).trans
      ((((ha i).comp_of_eq (hf i) rfl).eventually_analyticAt).mono fun _ hp ↦
        extDeriv_diffForm_eq_zero hp)⟩, ?_⟩
  obtain ⟨c, hc⟩ := hc
  have hsum_eq : (fun p ↦ ∑ i, deriv (a i) (f i p) • W.form i p) =ᶠ[𝓝 (0, 0)] 0 := by
    filter_upwards [Filter.eventually_all.mpr fun i ↦
      (diffForm_comp_univariate_eventually (hf i) (ha i)).symm,
      diffForm_sum_eventually hf ha, hc.fderiv (𝕜 := 𝕜)] with p hp_c hp_s hfc
    have hs1 : (∑ i, deriv (a i) (f i p) • W.form i p) =
        diffForm (fun q ↦ ∑ i, a i (f i q)) p := by
      have hwf (i : Fin k) : W.form i p = diffForm (f i) p := rfl
      simp_rw [hwf, hp_c]; exact hp_s.symm
    rw [hs1]; ext v; simp [diffForm_apply, hfc]
  rw [germ_finset_sum]; exact Filter.Germ.coe_eq.mpr hsum_eq
/-- Exact first-integral characterization of `abelianRelationSpace`. -/
theorem mem_abelianRelationSpace_ofFirstIntegrals_iff {k : ℕ} (f : Fin k → (𝕜 × 𝕜) → 𝕜)
    (hf : ∀ i, AnalyticAt 𝕜 (f i) (0, 0)) (hdf : ∀ i, fderiv 𝕜 (f i) (0, 0) ≠ 0)
    (htrans : ∀ i j, i ≠ j → det2 (diffForm (f i) (0, 0)) (diffForm (f j) (0, 0)) ≠ 0)
    (α : Fin k → Filter.Germ (𝓝 ((0 : 𝕜), (0 : 𝕜))) ((𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜)) :
    α ∈ (ofFirstIntegrals f hf hdf htrans).abelianRelationSpace ↔
      ∃ a : Fin k → 𝕜 → 𝕜, (∀ i, AnalyticAt 𝕜 (a i) (f i (0, 0)) ∧ a i (f i (0, 0)) = 0) ∧
        (fun p ↦ ∑ i, a i (f i p)) =ᶠ[𝓝 (0, 0)] 0 ∧
        ∀ i, α i = ↑(fun p ↦ deriv (a i) (f i p) • diffForm (f i) p) := by
  let W := ofFirstIntegrals f hf hdf htrans
  constructor
  · intro hα; rw [mem_abelianRelationSpace_iff] at hα
    have hex (i : Fin k) : ∃ a : 𝕜 → 𝕜, AnalyticAt 𝕜 a (f i (0, 0)) ∧ a (f i (0, 0)) = 0 ∧
        (α i = ↑(fun p ↦ deriv a (f i p) • diffForm (f i) p) ∧
          α i = ↑(diffForm (fun p ↦ a (f i p)))) := by
      obtain ⟨u, hu, hαi, hdu⟩ := hα.1 i
      obtain ⟨a, ha_an, ha0, ha_eq⟩ :=
        exists_analyticAt_univariate_of_extDeriv_smul_diffForm_eq_zero (hf i) (hdf i) hu hdu
      refine ⟨a, ha_an, ha0, ⟨?_, ?_⟩⟩
      · rw [hαi]; exact Filter.Germ.coe_eq.mpr
          (ha_eq.trans (diffForm_comp_univariate_eventually (hf i) ha_an))
      · rw [hαi]; exact Filter.Germ.coe_eq.mpr ha_eq
    choose a ha_an ha0 hα_deriv hα_df using hex
    refine ⟨a, fun i ↦ ⟨ha_an i, ha0 i⟩, ?_, hα_deriv⟩
    have hsum_df : (↑(diffForm (fun p ↦ ∑ i, a i (f i p))) :
        Filter.Germ (𝓝 ((0 : 𝕜), (0 : 𝕜))) ((𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜)) = 0 := by
      refine (Filter.Germ.coe_eq.mpr (diffForm_sum_eventually hf ha_an)).trans ?_
      rw [← germ_finset_sum]; simpa [← hα_df] using hα.2
    have hF_an : AnalyticAt 𝕜 (fun p ↦ ∑ i, a i (f i p)) (0, 0) :=
      Finset.analyticAt_fun_sum _ fun i _ ↦ (ha_an i).comp_of_eq (hf i) rfl
    have hfd_zero : fderiv 𝕜 (fun p ↦ ∑ i, a i (f i p)) =ᶠ[𝓝 (0, 0)] 0 :=
      (Filter.Germ.coe_eq.mp hsum_df).mono fun _ hp ↦
        (ContinuousAlternatingMap.ofSubsingleton 𝕜 (𝕜 × 𝕜) 𝕜 0).injective hp
    exact (eq_const_eventually_of_fderiv_eq_zero hF_an hfd_zero).mono fun _ hp ↦ by
      simpa [ha0] using hp
  · rintro ⟨a, ha, hsum, hα⟩
    exact (show α = fun i ↦ ↑(fun p ↦ deriv (a i) (f i p) • W.form i p) from funext hα) ▸
      mem_abelianRelationSpace_ofFirstIntegrals f hf hdf htrans a (fun i ↦ (ha i).1) ⟨0, hsum⟩
/-- The `𝕜`-submodule of univariate analytic first-integral relation germs `(a_i)_{i < k}`
vanishing at `f_i (0, 0)` with `∑ i, a_i ∘ f_i =ᶠ 0` near `(0, 0)`. -/
def firstIntegralRelationSpace {k : ℕ} (f : Fin k → (𝕜 × 𝕜) → 𝕜) :
    Submodule 𝕜 (∀ i : Fin k, Filter.Germ (𝓝 (f i (0, 0))) 𝕜) where
  carrier := {g | ∃ a : Fin k → 𝕜 → 𝕜,
    (∀ i, AnalyticAt 𝕜 (a i) (f i (0, 0)) ∧ a i (f i (0, 0)) = 0 ∧
      g i = (a i : Filter.Germ (𝓝 (f i (0, 0))) 𝕜)) ∧
    (fun p ↦ ∑ i, a i (f i p)) =ᶠ[𝓝 (0, 0)] 0}
  zero_mem' := ⟨fun _ _ ↦ 0, fun _ ↦ ⟨analyticAt_const, rfl, rfl⟩, .of_forall fun _ ↦ by simp⟩
  add_mem' := by
    rintro g₁ g₂ ⟨a₁, ha₁, hs₁⟩ ⟨a₂, ha₂, hs₂⟩
    refine ⟨fun i ↦ a₁ i + a₂ i, fun i ↦ ⟨(ha₁ i).1.add (ha₂ i).1,
      by simp [(ha₁ i).2.1, (ha₂ i).2.1], ?_⟩, ?_⟩
    · rw [Pi.add_apply, (ha₁ i).2.2, (ha₂ i).2.2, ← Filter.Germ.coe_add]
    · filter_upwards [hs₁, hs₂] with p h1 h2; simp [Finset.sum_add_distrib, h1, h2]
  smul_mem' := by
    rintro c g ⟨a, ha, hs⟩
    refine ⟨fun i ↦ c • a i, fun i ↦ ⟨analyticAt_const.smul (ha i).1,
      by simp [(ha i).2.1], ?_⟩, ?_⟩
    · rw [Pi.smul_apply, (ha i).2.2, ← Filter.Germ.coe_smul]
    · filter_upwards [hs] with p hp; simp [smul_eq_mul, ← Finset.mul_sum, hp]
/-- Linear equivalence between univariate first-integral relations and `abelianRelationSpace`. -/
def abelianRelationEquivFirstIntegrals {k : ℕ} (f : Fin k → (𝕜 × 𝕜) → 𝕜)
    (hf : ∀ i, AnalyticAt 𝕜 (f i) (0, 0)) (hdf : ∀ i, fderiv 𝕜 (f i) (0, 0) ≠ 0)
    (htrans : ∀ i j, i ≠ j → det2 (diffForm (f i) (0, 0)) (diffForm (f j) (0, 0)) ≠ 0) :
    firstIntegralRelationSpace f ≃ₗ[𝕜] (ofFirstIntegrals f hf hdf htrans).abelianRelationSpace := by
  let W := ofFirstIntegrals f hf hdf htrans; classical
  let rep (g : firstIntegralRelationSpace f) := Classical.choose g.2
  have hrep (g : firstIntegralRelationSpace f) := Classical.choose_spec g.2
  have hcompat {i : Fin k} {a b : 𝕜 → 𝕜}
      (h : (a : Filter.Germ (𝓝 (f i (0, 0))) 𝕜) = ↑b) :
      (↑(fun p ↦ deriv a (f i p) • diffForm (f i) p) :
        Filter.Germ (𝓝 ((0 : 𝕜), (0 : 𝕜))) ((𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜)) =
      ↑(fun p ↦ deriv b (f i p) • diffForm (f i) p) :=
    Filter.Germ.coe_eq.mpr <| ((hf i).continuousAt.tendsto.eventually
      (Filter.Germ.coe_eq.mp h).deriv).mono fun p hp ↦ by simp [hp]
  let φ : firstIntegralRelationSpace f →ₗ[𝕜] W.abelianRelationSpace :=
    { toFun := fun g ↦ ⟨fun i ↦ ↑(fun p ↦ deriv (rep g i) (f i p) • W.form i p),
        mem_abelianRelationSpace_ofFirstIntegrals f hf hdf htrans (rep g)
          (fun i ↦ (hrep g).1 i |>.1) ⟨0, (hrep g).2⟩⟩
      map_add' := fun g₁ g₂ ↦ Subtype.ext <| funext fun i ↦ by
        have hg : (rep (g₁ + g₂) i : Filter.Germ (𝓝 (f i (0, 0))) 𝕜) =
            ↑(rep g₁ i + rep g₂ i) := by
          have h12 := (hrep (g₁ + g₂)).1 i |>.2.2
          have h1 := (hrep g₁).1 i |>.2.2
          have h2 := (hrep g₂).1 i |>.2.2
          rw [← h12, Submodule.coe_add, Pi.add_apply, Filter.Germ.coe_add, ← h1, ← h2]
        have hhd := (((hrep g₁).1 i).1.eventually_analyticAt.and
          ((hrep g₂).1 i).1.eventually_analyticAt).mono fun _ ⟨h1, h2⟩ ↦
            deriv_add h1.differentiableAt h2.differentiableAt
        change (↑(fun p ↦ deriv (rep (g₁ + g₂) i) (f i p) • diffForm (f i) p) :
            Filter.Germ (𝓝 ((0 : 𝕜), (0 : 𝕜))) ((𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜)) =
            ↑(fun p ↦ deriv (rep g₁ i) (f i p) • diffForm (f i) p) +
            ↑(fun p ↦ deriv (rep g₂ i) (f i p) • diffForm (f i) p)
        rw [hcompat hg, ← Filter.Germ.coe_add]
        exact Filter.Germ.coe_eq.mpr (((hf i).continuousAt.tendsto.eventually hhd).mono fun p hp ↦
          by ext v; dsimp only [Pi.add_apply]; rw [hp]; simp [smul_eq_mul]; ring)
      map_smul' := fun c g ↦ Subtype.ext <| funext fun i ↦ by
        have hg : (rep (c • g) i : Filter.Germ (𝓝 (f i (0, 0))) 𝕜) = ↑(c • rep g i) := by
          have hcg := (hrep (c • g)).1 i |>.2.2
          have hg0 := (hrep g).1 i |>.2.2
          rw [← hcg, Submodule.coe_smul, Pi.smul_apply, hg0, ← Filter.Germ.coe_smul]
        change (↑(fun p ↦ deriv (rep (c • g) i) (f i p) • diffForm (f i) p) :
            Filter.Germ (𝓝 ((0 : 𝕜), (0 : 𝕜))) ((𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜)) =
            c • ↑(fun p ↦ deriv (rep g i) (f i p) • diffForm (f i) p)
        rw [hcompat hg, ← Filter.Germ.coe_smul]
        congr 1; ext p v
        simp only [deriv_const_smul_field, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
          smul_eq_mul, mul_assoc] }
  refine LinearEquiv.ofBijective φ ⟨fun g₁ g₂ heq ↦ ?_, fun α ↦ ?_⟩
  · rw [← sub_eq_zero]; have h0 : φ (g₁ - g₂) = 0 := by rw [map_sub, heq, sub_self]
    refine Subtype.ext <| funext fun i ↦ ?_
    have hi : (fun p ↦ deriv (rep (g₁ - g₂) i) (f i p) • diffForm (f i) p) =ᶠ[𝓝 (0, 0)] 0 :=
      Filter.Germ.coe_eq.mp (congrFun (congrArg Subtype.val h0) i)
    rw [((hrep (g₁ - g₂)).1 i).2.2]
    exact Filter.Germ.coe_eq.mpr (exists_deriv_eq_zero_of_smul_diffForm_eq_zero (hf i) (hdf i)
      ((hrep (g₁ - g₂)).1 i).1 ((hrep (g₁ - g₂)).1 i).2.1 hi)
  · obtain ⟨a, ha, hsum, hα⟩ :=
      (mem_abelianRelationSpace_ofFirstIntegrals_iff f hf hdf htrans α.1).mp α.2
    let g : firstIntegralRelationSpace f :=
      ⟨fun i ↦ ↑(a i), ⟨a, fun i ↦ ⟨(ha i).1, (ha i).2, rfl⟩, hsum⟩⟩
    exact ⟨g, Subtype.ext <| funext fun i ↦ (hcompat (((hrep g).1 i).2.2.symm)).trans (hα i).symm⟩
end FirstIntegralCharacterization
section Witnesses
/-- The standard hexagonal 3-web `(dx, dy, dy - dx)` over `[RCLike 𝕜]`. -/
def standardHexagonalWeb (𝕜 : Type*) [RCLike 𝕜] : PlanarWeb 𝕜 3 where
  form := ![dxForm 𝕜, dyForm 𝕜, fun p ↦ dyForm 𝕜 p - dxForm 𝕜 p]
  analyticAt' i := by fin_cases i <;> [exact analyticAt_const; exact analyticAt_const;
    exact analyticAt_const.sub analyticAt_const]
  ne_zero' i := by
    fin_cases i
    · exact dxForm_ne_zero (0, 0)
    · exact dyForm_ne_zero (0, 0)
    · intro h; exact (one_ne_zero (α := 𝕜)) <| by simpa using DFunLike.congr_fun h ![(0, (1 : 𝕜))]
  transverse' i j hij := by fin_cases i <;> fin_cases j <;> simp_all [det2_def]
/-- The canonical nonzero abelian relation `dx - dy + (dy - dx) = 0` of `standardHexagonalWeb 𝕜`. -/
def standardHexagonalRel (𝕜 : Type*) [RCLike 𝕜] :
    Fin 3 → Filter.Germ (𝓝 ((0 : 𝕜), (0 : 𝕜))) ((𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :=
  ![↑(dxForm 𝕜), ↑(-dyForm 𝕜), ↑(fun p ↦ dyForm 𝕜 p - dxForm 𝕜 p)]
/-- The standard coordinate 2-web `(dx, dy)` over `[RCLike 𝕜]`. -/
def standardTwoWeb (𝕜 : Type*) [RCLike 𝕜] : PlanarWeb 𝕜 2 where
  form := ![dxForm 𝕜, dyForm 𝕜]
  analyticAt' i := by fin_cases i <;> exact analyticAt_const
  ne_zero' i := by
    fin_cases i <;> dsimp <;> [exact dxForm_ne_zero (0, 0); exact dyForm_ne_zero (0, 0)]
  transverse' i j hij := by fin_cases i <;> fin_cases j <;> simp_all [det2_def]
variable {𝕜 : Type*} [RCLike 𝕜]
@[simp] theorem standardHexagonalWeb_form_zero : (standardHexagonalWeb 𝕜).form 0 = dxForm 𝕜 := by
  rfl
@[simp] theorem standardHexagonalWeb_form_one : (standardHexagonalWeb 𝕜).form 1 = dyForm 𝕜 := by rfl
@[simp] theorem standardHexagonalWeb_form_two :
    (standardHexagonalWeb 𝕜).form 2 = fun p ↦ dyForm 𝕜 p - dxForm 𝕜 p := by rfl
/-- `standardHexagonalRel 𝕜` belongs to `(standardHexagonalWeb 𝕜).abelianRelationSpace`. -/
theorem standardHexagonalRel_mem_abelianRelationSpace :
    standardHexagonalRel 𝕜 ∈ (standardHexagonalWeb 𝕜).abelianRelationSpace := by
  rw [mem_abelianRelationSpace_iff]
  let u : Fin 3 → 𝕜 × 𝕜 → 𝕜 := ![fun _ ↦ 1, fun _ ↦ -1, fun _ ↦ 1]
  refine ⟨fun i ↦ ⟨u i, by fin_cases i <;> exact analyticAt_const, ?_, ?_⟩, ?_⟩
  · fin_cases i
    · dsimp [standardHexagonalRel, u]; simp
    · exact Filter.Germ.coe_eq.mpr (.of_forall fun p ↦ by ext _; simp [u])
    · dsimp [standardHexagonalRel, u]; simp
  · rw [show (fun p ↦ u i p • (standardHexagonalWeb 𝕜).form i p) =
      fun _ ↦ u i (0, 0) • (standardHexagonalWeb 𝕜).form i (0, 0) from by
        ext p v; fin_cases i <;> simp [u]]
    exact .of_forall fun _ ↦ by
      ext _; simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  · rw [Fin.sum_univ_three]
    change (↑(dxForm 𝕜) + ↑(-dyForm 𝕜) + ↑(fun p ↦ dyForm 𝕜 p - dxForm 𝕜 p) :
      Filter.Germ (𝓝 ((0 : 𝕜), (0 : 𝕜))) ((𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜)) = 0
    rw [← Filter.Germ.coe_add, ← Filter.Germ.coe_add]
    exact Filter.Germ.coe_eq.mpr <| .of_forall fun p ↦ by ext v; simp; ring
/-- `standardHexagonalRel 𝕜` is nonzero. -/
theorem standardHexagonalRel_ne_zero : standardHexagonalRel 𝕜 ≠ 0 := fun h ↦
  dxForm_ne_zero (0, 0) (Filter.Germ.coe_eq.mp (by
    simpa [standardHexagonalRel] using congrFun h 0 :
      (↑(dxForm 𝕜) : Filter.Germ (𝓝 ((0 : 𝕜), (0 : 𝕜))) ((𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜)) =
        ↑(0 : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜))).self_of_nhds
/-- Linear equivalence `(standardHexagonalWeb 𝕜).abelianRelationSpace ≃ₗ[𝕜] 𝕜` showing that the
hexagonal 3-web has 1-dimensional abelian relation space. -/
def standardHexagonalWebAbelianRelationEquiv :
    (standardHexagonalWeb 𝕜).abelianRelationSpace ≃ₗ[𝕜] 𝕜 := by
  let x₀ : (standardHexagonalWeb 𝕜).abelianRelationSpace :=
    ⟨standardHexagonalRel 𝕜, standardHexagonalRel_mem_abelianRelationSpace⟩
  have hx₀ : x₀ ≠ 0 := fun h ↦ standardHexagonalRel_ne_zero (𝕜 := 𝕜) (congrArg Subtype.val h)
  let φ : 𝕜 →ₗ[𝕜] (standardHexagonalWeb 𝕜).abelianRelationSpace :=
    { toFun := fun c ↦ c • x₀, map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ x₀,
      map_smul' := fun c₁ c₂ ↦ smul_assoc c₁ c₂ x₀ }
  refine LinearEquiv.symm <| LinearEquiv.ofBijective φ ⟨fun c₁ c₂ hc ↦ ?_, fun α ↦ ?_⟩
  · have hsub : (c₁ - c₂) • x₀ = 0 := by
      change φ (c₁ - c₂) = 0; rw [map_sub, hc, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx₀)
  · have hα := (mem_abelianRelationSpace_iff _ _).mp α.2
    obtain ⟨u₀, -, hα₀, hd₀⟩ := hα.1 0; obtain ⟨u₁, -, hα₁, hd₁⟩ := hα.1 1
    obtain ⟨u₂, hu₂, hα₂, _⟩ := hα.1 2
    have hsum : (fun p ↦ u₀ p • dxForm 𝕜 p + u₁ p • dyForm 𝕜 p +
        u₂ p • (dyForm 𝕜 p - dxForm 𝕜 p)) =ᶠ[𝓝 (0, 0)] 0 := by
      have h3 := hα.2
      rw [Fin.sum_univ_three, hα₀, hα₁, hα₂, ← Filter.Germ.coe_add, ← Filter.Germ.coe_add] at h3
      exact Filter.Germ.coe_eq.mp h3
    have hu02 : u₀ =ᶠ[𝓝 (0, 0)] u₂ := hsum.mono fun p hp ↦
      sub_eq_zero.mp (by simpa [sub_eq_add_neg] using DFunLike.congr_fun hp ![((1 : 𝕜), 0)])
    have hu12 : u₁ =ᶠ[𝓝 (0, 0)] -u₂ := hsum.mono fun p hp ↦
      eq_neg_of_add_eq_zero_left (by simpa using DFunLike.congr_fun hp ![(0, (1 : 𝕜))])
    have hpy2 : partialY u₂ =ᶠ[𝓝 (0, 0)] 0 := by
      have heq0 : (fun p ↦ u₂ p • dxForm 𝕜 p) =ᶠ[𝓝 (0, 0)]
          fun p ↦ u₀ p • (standardHexagonalWeb 𝕜).form 0 p := hu02.mono fun p hp ↦ by simp [hp]
      have hcl : extDeriv (mkOneForm u₂ (fun _ ↦ 0)) =ᶠ[𝓝 (0, 0)] 0 := by
        rw [show mkOneForm u₂ (fun _ ↦ 0) = fun p ↦ u₂ p • dxForm 𝕜 p from by
          ext p v; simp [mkOneForm]]
        exact (Filter.EventuallyEq.extDeriv heq0).trans hd₀
      filter_upwards [hu₂.eventually_analyticAt, hcl] with p hp hdp
      have hdp' : extDeriv (mkOneForm u₂ (fun _ ↦ 0)) p = 0 := hdp
      rw [extDeriv_mkOneForm_eq_zero_iff hp.differentiableAt (differentiableAt_const _),
        partialX_def, deriv_const'] at hdp'; exact hdp'.symm
    have hpx2 : partialX u₂ =ᶠ[𝓝 (0, 0)] 0 := by
      have heq1 : (fun p ↦ (-u₂ p) • dyForm 𝕜 p) =ᶠ[𝓝 (0, 0)]
          fun p ↦ u₁ p • (standardHexagonalWeb 𝕜).form 1 p := hu12.mono fun p hp ↦ by simp [hp]
      have hcl : extDeriv (mkOneForm (fun _ ↦ 0) (-u₂)) =ᶠ[𝓝 (0, 0)] 0 := by
        rw [show mkOneForm (fun _ ↦ 0) (-u₂) = fun p ↦ (-u₂ p) • dyForm 𝕜 p from by
          ext p v; simp [mkOneForm]]
        exact (Filter.EventuallyEq.extDeriv heq1).trans hd₁
      filter_upwards [hu₂.eventually_analyticAt, hcl] with p hp hdp
      have hdp' : extDeriv (mkOneForm (fun _ ↦ 0) (-u₂)) p = 0 := hdp
      rw [extDeriv_mkOneForm_eq_zero_iff (differentiableAt_const _) hp.neg.differentiableAt,
        partialY_def, deriv_const'] at hdp'; simpa [partialX_def, deriv.neg'] using hdp'
    have hu2_c := eq_const_eventually_of_partials_eq_zero hu₂ hpx2 hpy2
    refine ⟨u₂ (0, 0), Subtype.ext <| funext fun i ↦ ?_⟩
    change u₂ (0, 0) • standardHexagonalRel 𝕜 i = α.1 i
    fin_cases i <;> dsimp [standardHexagonalRel]
    · rw [hα₀, ← Filter.Germ.coe_smul]
      exact Filter.Germ.coe_eq.mpr ((hu02.trans hu2_c).mono fun p hp ↦ by simp [hp])
    · rw [hα₁, smul_neg, ← Filter.Germ.coe_smul, ← Filter.Germ.coe_neg]
      exact Filter.Germ.coe_eq.mpr ((hu12.trans hu2_c.neg).mono fun p hp ↦ by ext _; simp [hp])
    · rw [hα₂, ← Filter.Germ.coe_smul]
      exact Filter.Germ.coe_eq.mpr (hu2_c.mono fun p hp ↦ by simp [hp])
/-- The standard hexagonal 3-web has rank `1`. -/
theorem rank_standardHexagonalWeb : (standardHexagonalWeb 𝕜).rank = 1 := by
  rw [rank_def, standardHexagonalWebAbelianRelationEquiv.finrank_eq, CommSemiring.finrank_self]
/-- The standard hexagonal 3-web has rank at least `1`. -/
theorem one_le_rank_standardHexagonalWeb : 1 ≤ (standardHexagonalWeb 𝕜).rank := by
  rw [rank_standardHexagonalWeb]
/-- Negative witness: `y dx` is not closed (`extDeriv (y dx) = -dx ∧ dy ≠ 0`). -/
theorem extDeriv_y_smul_dxForm_apply (p : 𝕜 × 𝕜) :
    extDeriv (fun q ↦ q.2 • dxForm 𝕜 q) p ![((1 : 𝕜), 0), (0, (1 : 𝕜))] = -1 := by
  have hmk : (fun q : 𝕜 × 𝕜 ↦ q.2 • dxForm 𝕜 q) = mkOneForm (fun q ↦ q.2) (fun _ ↦ 0) := by
    ext q v; simp [mkOneForm]
  have hd : DifferentiableAt 𝕜 (fun q : 𝕜 × 𝕜 ↦ q.2 • dxForm 𝕜 q) p := by
    rw [hmk]; exact differentiableAt_oneForm_iff.mpr ⟨by simp, by simp⟩
  rw [extDeriv_oneForm_apply_basis hd, hmk, coeffX_mkOneForm, coeffY_mkOneForm]
  simp [partialX_def, partialY_def, deriv_const', deriv_id'']
/-- Negative witness: a non-closed candidate relation summing to zero fails membership in
`abelianRelationSpace`. -/
theorem nonClosed_not_mem_abelianRelationSpace :
    let β : Fin 3 → Filter.Germ (𝓝 ((0 : 𝕜), (0 : 𝕜))) ((𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :=
      ![↑(fun p ↦ p.2 • dxForm 𝕜 p), ↑(fun p ↦ (-p.2) • dyForm 𝕜 p),
        ↑(fun p ↦ p.2 • (dyForm 𝕜 p - dxForm 𝕜 p))]
    ∑ i, β i = 0 ∧ β ∉ (standardHexagonalWeb 𝕜).abelianRelationSpace := by
  intro β; refine ⟨?_, fun hmem ↦ ?_⟩
  · rw [Fin.sum_univ_three]
    change (↑(fun p ↦ p.2 • dxForm 𝕜 p) + ↑(fun p ↦ (-p.2) • dyForm 𝕜 p) +
      ↑(fun p ↦ p.2 • (dyForm 𝕜 p - dxForm 𝕜 p)) :
      Filter.Germ (𝓝 ((0 : 𝕜), (0 : 𝕜))) ((𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜)) = 0
    rw [← Filter.Germ.coe_add, ← Filter.Germ.coe_add]
    exact Filter.Germ.coe_eq.mpr <| .of_forall fun p ↦ by ext v; simp; ring
  · obtain ⟨u, -, h0, hdu⟩ := ((mem_abelianRelationSpace_iff _ _).mp hmem).1 0
    have heq : (fun p ↦ u p • dxForm 𝕜 p) =ᶠ[𝓝 (0, 0)] fun p ↦ p.2 • dxForm 𝕜 p :=
      Filter.Germ.coe_eq.mp (by simpa [β] using h0.symm)
    have hd0 := ((Filter.EventuallyEq.extDeriv heq.symm).trans hdu).self_of_nhds
    have hcontra :=
      congrArg (fun α : (𝕜 × 𝕜) [⋀^Fin 2]→L[𝕜] 𝕜 ↦ α ![((1 : 𝕜), 0), (0, (1 : 𝕜))]) hd0
    rw [extDeriv_y_smul_dxForm_apply] at hcontra; simp at hcontra
/-- The standard 2-web `(dx, dy)` has rank `0`. -/
theorem rank_standardTwoWeb : (standardTwoWeb 𝕜).rank = 0 := by
  have hbot : (standardTwoWeb 𝕜).abelianRelationSpace = ⊥ := by
    rw [eq_bot_iff]; intro α hα
    obtain ⟨h1, hsum⟩ := (mem_abelianRelationSpace_iff _ _).mp hα
    obtain ⟨u₀, -, h0, -⟩ := h1 0; obtain ⟨u₁, -, h1', -⟩ := h1 1
    have hsum' : (fun p ↦ u₀ p • dxForm 𝕜 p + u₁ p • dyForm 𝕜 p) =ᶠ[𝓝 (0, 0)] 0 := by
      rw [Fin.sum_univ_two, h0, h1', ← Filter.Germ.coe_add] at hsum
      exact Filter.Germ.coe_eq.mp hsum
    ext i; fin_cases i <;> dsimp
    · rw [h0]; exact Filter.Germ.coe_eq.mpr (hsum'.mono fun p hp ↦ by
        ext _; simp [show u₀ p = 0 from by simpa using DFunLike.congr_fun hp ![((1 : 𝕜), 0)]])
    · rw [h1']; exact Filter.Germ.coe_eq.mpr (hsum'.mono fun p hp ↦ by
        ext _; simp [show u₁ p = 0 from by simpa using DFunLike.congr_fun hp ![(0, (1 : 𝕜))]])
  rw [rank_def, hbot, finrank_bot]
end Witnesses
end PaperLib.PlanarWeb
