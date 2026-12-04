/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.EuclideanHessian
public import TauCeti.Analysis.Convex.Conjugate

import PaperLib.Analysis.Convex.LegendreHessian
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Smooth Legendre Transformation on Open Convex Euclidean Domains

First- and second-order Legendre duality on open convex domains `D ⊆ EuclideanSpace ℝ (Fin m)`:

1. **Legendre map, inverse gradient map, and Legendre transform**: `PaperLib.Convex.legendreMap`,
   `PaperLib.Convex.legendreDomain`, `PaperLib.Convex.legendreInvMap`,
   `PaperLib.Convex.legendreTransform`, and `PaperLib.Convex.concaveLegendreTransform`.
2. **First-order duality**: injectivity and bijectivity of `gradient φ` for differentiable strictly
   convex `φ` on open convex `D`, the local Fenchel–Young inequality, strict convexity of
   `legendreTransform` on every convex subset `W ⊆ legendreDomain φ D`, and strict concavity of
   `concaveLegendreTransform`.
3. **Second-order $C^2$ duality and Hessian inversion**: openness of `legendreDomain φ D`,
   $C^1$ regularity of `legendreInvMap`, `gradient (legendreTransform φ D) = legendreInvMap φ D`,
   $C^2$ regularity and involutivity of `legendreTransform`, exact Hessian inverse identity
   `hessianMat (legendreTransform φ D) (gradient φ u) = (hessianMat φ u)⁻¹`, positive convexity of
   `legendreTransform`, negative concavity of `concaveLegendreTransform`, and bridge to
   `TauCeti.fenchelConjugate` on `Set.univ`.
4. **Sharpness witnesses**: a $C^\infty$ uniformly positive convex cubic potential on an open
   triangle whose gradient image `legendreDomain` is not convex, and non-differentiability of the
   inverse gradient map of `u ↦ u ^ 4` at `0`.

## Formalization notes

None.
-/

public section

open Filter Set
open scoped Topology InnerProductSpace Matrix

namespace PaperLib

namespace Convex

section FirstOrderLegendre

variable {m : ℕ} {D W : Set (EuclideanSpace ℝ (Fin m))} {φ : EuclideanSpace ℝ (Fin m) → ℝ}

/-- The Legendre gradient map `u ↦ gradient φ u`. -/
noncomputable def legendreMap (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  gradient φ u

theorem legendreMap_def (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    legendreMap φ = gradient φ := by ext u; rw [legendreMap]

@[simp, grind =] theorem legendreMap_apply (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : legendreMap φ u = gradient φ u := by rw [legendreMap]

/-- The Legendre dual domain `gradient φ '' D`. -/
noncomputable def legendreDomain (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin m))) : Set (EuclideanSpace ℝ (Fin m)) :=
  gradient φ '' D

theorem legendreDomain_def (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin m))) : legendreDomain φ D = gradient φ '' D := by
  rw [legendreDomain]

@[grind =] theorem mem_legendreDomain_iff (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin m))) (w : EuclideanSpace ℝ (Fin m)) :
    w ∈ legendreDomain φ D ↔ ∃ u ∈ D, gradient φ u = w := by
  rw [legendreDomain]; rfl

/-- Right-inverse selection for `gradient φ` on `D`, returning a preimage in `D` for every
`w ∈ legendreDomain φ D`. -/
noncomputable def legendreInvMap (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin m))) (w : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  Function.invFunOn (gradient φ) D w

theorem legendreInvMap_def (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin m))) (w : EuclideanSpace ℝ (Fin m)) :
    legendreInvMap φ D w = Function.invFunOn (gradient φ) D w := by
  rw [legendreInvMap]

/-- The smooth Legendre transform $\psi(\mathbf{w}) = \langle \mathbf{w}, \mathbf{u}(\mathbf{w})
\rangle - \varphi(\mathbf{u}(\mathbf{w}))$ associated to `φ` on `D`. -/
noncomputable def legendreTransform (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin m))) (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⟪w, legendreInvMap φ D w⟫_ℝ - φ (legendreInvMap φ D w)

theorem legendreTransform_def (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin m))) (w : EuclideanSpace ℝ (Fin m)) :
    legendreTransform φ D w = ⟪w, legendreInvMap φ D w⟫_ℝ - φ (legendreInvMap φ D w) := by
  rw [legendreTransform]

/-- The concave Legendre transform $\widetilde{\psi}(\mathbf{w}) =
\varphi(\mathbf{u}(\mathbf{w})) - \langle \mathbf{w}, \mathbf{u}(\mathbf{w}) \rangle =
-\psi(\mathbf{w})$. -/
noncomputable def concaveLegendreTransform (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin m))) (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  φ (legendreInvMap φ D w) - ⟪w, legendreInvMap φ D w⟫_ℝ

theorem concaveLegendreTransform_def (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin m))) (w : EuclideanSpace ℝ (Fin m)) :
    concaveLegendreTransform φ D w =
      φ (legendreInvMap φ D w) - ⟪w, legendreInvMap φ D w⟫_ℝ := by
  rw [concaveLegendreTransform]

@[simp] theorem concaveLegendreTransform_eq_neg (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin m))) (w : EuclideanSpace ℝ (Fin m)) :
    concaveLegendreTransform φ D w = -legendreTransform φ D w := by
  rw [concaveLegendreTransform_def, legendreTransform_def]; ring

/-- The Legendre gradient map `legendreMap φ` is injective on an open convex domain `D` where `φ`
is differentiable and strictly convex. -/
theorem injOn_legendreMap (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : DifferentiableOn ℝ φ D) (hsc : StrictConvexOn ℝ D φ) :
    Set.InjOn (legendreMap φ) D :=
  injOn_gradient_of_strictConvexOn hD_open hD_conv hφ hsc

/-- The Legendre gradient map `legendreMap φ` is a bijection from `D` onto `legendreDomain φ D`
when `φ` is differentiable and strictly convex on open convex `D`. -/
theorem bijOn_legendreMap (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : DifferentiableOn ℝ φ D) (hsc : StrictConvexOn ℝ D φ) :
    Set.BijOn (legendreMap φ) D (legendreDomain φ D) :=
  bijOn_gradient_image_of_strictConvexOn hD_open hD_conv hφ hsc

/-- For any `w ∈ legendreDomain φ D`, the selected preimage `legendreInvMap φ D w` lies in `D`. -/
theorem legendreInvMap_mem {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ legendreDomain φ D) :
    legendreInvMap φ D w ∈ D := by
  classical
  rw [legendreInvMap_def]
  exact Function.invFunOn_mem (f := gradient φ) (s := D) (by simpa [legendreDomain_def] using hw)

/-- Right-inverse identity: `legendreMap φ (legendreInvMap φ D w) = w` on `legendreDomain φ D`. -/
theorem legendreMap_legendreInvMap {w : EuclideanSpace ℝ (Fin m)}
    (hw : w ∈ legendreDomain φ D) : legendreMap φ (legendreInvMap φ D w) = w := by
  classical
  rw [legendreMap_apply, legendreInvMap_def]
  exact Function.invFunOn_eq (f := gradient φ) (s := D) (by simpa [legendreDomain_def] using hw)

/-- Left-inverse identity: `legendreInvMap φ D (legendreMap φ u) = u` on `D` when `φ` is
differentiable and strictly convex on open convex `D`. -/
theorem legendreInvMap_legendreMap (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : DifferentiableOn ℝ φ D) (hsc : StrictConvexOn ℝ D φ)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ D) :
    legendreInvMap φ D (legendreMap φ u) = u := by
  have hinj := injOn_legendreMap hD_open hD_conv hφ hsc
  have hmem : legendreInvMap φ D (legendreMap φ u) ∈ D :=
    legendreInvMap_mem ⟨u, hu, rfl⟩
  have heq : legendreMap φ (legendreInvMap φ D (legendreMap φ u)) = legendreMap φ u :=
    legendreMap_legendreInvMap ⟨u, hu, rfl⟩
  exact hinj hmem hu heq

/-- Value of `legendreTransform φ D` at `gradient φ u` for `u ∈ D`. -/
theorem legendreTransform_apply_gradient (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : DifferentiableOn ℝ φ D) (hsc : StrictConvexOn ℝ D φ)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ D) :
    legendreTransform φ D (gradient φ u) = ⟪gradient φ u, u⟫_ℝ - φ u := by
  rw [legendreTransform_def, ← legendreMap_apply φ u,
    legendreInvMap_legendreMap hD_open hD_conv hφ hsc hu]

/-- Local Fenchel–Young inequality on `D × legendreDomain φ D` with strict inequality away from
`u = legendreInvMap φ D w`. -/
theorem inner_sub_lt_legendreTransform (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : DifferentiableOn ℝ φ D) (hsc : StrictConvexOn ℝ D φ)
    {u w : EuclideanSpace ℝ (Fin m)} (hu : u ∈ D) (hw : w ∈ legendreDomain φ D)
    (hne : u ≠ legendreInvMap φ D w) :
    ⟪w, u⟫_ℝ - φ u < legendreTransform φ D w := by
  set uw := legendreInvMap φ D w
  have huw : uw ∈ D := legendreInvMap_mem hw
  have hgrad : gradient φ uw = w := legendreMap_legendreInvMap hw
  have hgt := (strictConvexOn_iff_forall_sub_gt_inner_gradient hD_open hD_conv hφ).mp
    hsc u hu uw huw hne
  rw [hgrad, inner_sub_right] at hgt
  rw [legendreTransform_def]; linarith

/-- Non-strict local Fenchel–Young inequality `⟪w, u⟫_ℝ - φ u ≤ legendreTransform φ D w` on
`D × legendreDomain φ D`. -/
theorem inner_sub_le_legendreTransform (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : DifferentiableOn ℝ φ D) (hsc : StrictConvexOn ℝ D φ)
    {u w : EuclideanSpace ℝ (Fin m)} (hu : u ∈ D) (hw : w ∈ legendreDomain φ D) :
    ⟪w, u⟫_ℝ - φ u ≤ legendreTransform φ D w := by
  by_cases h : u = legendreInvMap φ D w
  · rw [h, legendreTransform_def]
  · exact (inner_sub_lt_legendreTransform hD_open hD_conv hφ hsc hu hw h).le

/-- Strict convexity of `legendreTransform φ D` on any convex subset `W ⊆ legendreDomain φ D`. -/
theorem strictConvexOn_legendreTransform (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : DifferentiableOn ℝ φ D) (hsc : StrictConvexOn ℝ D φ)
    (hW_conv : Convex ℝ W) (hW_sub : W ⊆ legendreDomain φ D) :
    StrictConvexOn ℝ W (legendreTransform φ D) := by
  refine ⟨hW_conv, fun w₁ hw₁ w₂ hw₂ hne a b ha hb hab ↦ ?_⟩
  set w := a • w₁ + b • w₂
  have hw : w ∈ legendreDomain φ D := hW_sub (hW_conv hw₁ hw₂ ha.le hb.le hab)
  set u := legendreInvMap φ D w
  have hu : u ∈ D := legendreInvMap_mem hw
  have h1 : ⟪w₁, u⟫_ℝ - φ u ≤ legendreTransform φ D w₁ :=
    inner_sub_le_legendreTransform hD_open hD_conv hφ hsc hu (hW_sub hw₁)
  have h2 : ⟪w₂, u⟫_ℝ - φ u ≤ legendreTransform φ D w₂ :=
    inner_sub_le_legendreTransform hD_open hD_conv hφ hsc hu (hW_sub hw₂)
  have hneq12 : u ≠ legendreInvMap φ D w₁ ∨ u ≠ legendreInvMap φ D w₂ := by
    by_contra hboth; push Not at hboth
    have heq1 := congrArg (legendreMap φ) hboth.1
    have heq2 := congrArg (legendreMap φ) hboth.2
    rw [legendreMap_legendreInvMap hw, legendreMap_legendreInvMap (hW_sub hw₁)] at heq1
    rw [legendreMap_legendreInvMap hw, legendreMap_legendreInvMap (hW_sub hw₂)] at heq2
    exact hne (heq1.symm.trans heq2)
  have hlt : a * (⟪w₁, u⟫_ℝ - φ u) + b * (⟪w₂, u⟫_ℝ - φ u) <
      a * legendreTransform φ D w₁ + b * legendreTransform φ D w₂ := by
    rcases hneq12 with hne1 | hne2
    · exact add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left
          (inner_sub_lt_legendreTransform hD_open hD_conv hφ hsc hu (hW_sub hw₁) hne1) ha)
        (mul_le_mul_of_nonneg_left h2 hb.le)
    · exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left h1 ha.le)
        (mul_lt_mul_of_pos_left
          (inner_sub_lt_legendreTransform hD_open hD_conv hφ hsc hu (hW_sub hw₂) hne2) hb)
  have hid : a * (⟪w₁, u⟫_ℝ - φ u) + b * (⟪w₂, u⟫_ℝ - φ u) = legendreTransform φ D w := by
    rw [legendreTransform_def]
    calc a * (⟪w₁, u⟫_ℝ - φ u) + b * (⟪w₂, u⟫_ℝ - φ u)
        = (a * ⟪w₁, u⟫_ℝ + b * ⟪w₂, u⟫_ℝ) - (a + b) * φ u := by ring
      _ = ⟪a • w₁ + b • w₂, u⟫_ℝ - 1 * φ u := by
          rw [hab, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      _ = ⟪w, u⟫_ℝ - φ u := by simp [w]
  simpa only [smul_eq_mul, hid] using hlt

/-- Strict concavity of `concaveLegendreTransform φ D` on any convex `W ⊆ legendreDomain φ D`. -/
theorem strictConcaveOn_concaveLegendreTransform (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : DifferentiableOn ℝ φ D) (hsc : StrictConvexOn ℝ D φ)
    (hW_conv : Convex ℝ W) (hW_sub : W ⊆ legendreDomain φ D) :
    StrictConcaveOn ℝ W (concaveLegendreTransform φ D) := by
  have hsc_tr := strictConvexOn_legendreTransform hD_open hD_conv hφ hsc hW_conv hW_sub
  rw [show concaveLegendreTransform φ D = -legendreTransform φ D from
    funext (concaveLegendreTransform_eq_neg φ D)]
  exact hsc_tr.neg

/-- Bridge to `TauCeti.fenchelConjugate` when `D = Set.univ`. -/
theorem legendreTransform_eq_fenchelConjugate_toReal
    (hφ : Differentiable ℝ φ) (hsc : StrictConvexOn ℝ Set.univ φ)
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ legendreDomain φ Set.univ) :
    legendreTransform φ Set.univ w =
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
        (fun z ↦ (φ z : EReal)) w).toReal := by
  set u := legendreInvMap φ Set.univ w
  have hu_grad : gradient φ u = w := by
    simpa [legendreMap_apply] using legendreMap_legendreInvMap hw
  have hfy := (hsc.fenchelConjugate_eq_iff_gradient_eq (hφ u)).mpr hu_grad
  rw [legendreTransform_def, hfy, EReal.toReal_coe, real_inner_comm]

end FirstOrderLegendre

section SecondOrderLegendre

variable {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))} {φ : EuclideanSpace ℝ (Fin m) → ℝ}

/-- The invertible `ContinuousLinearEquiv` induced by `fderiv ℝ (gradient φ) u` when `φ` is $C^2$
at `u` and `(hessianMat φ u).PosDef`. -/
noncomputable def hessianCLE {u : EuclideanSpace ℝ (Fin m)}
    (hφ_at : ContDiffAt ℝ 2 φ u) (hpos : (hessianMat φ u).PosDef) :
    EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
  let H := hessianMat φ u
  have hunit : IsUnit H.det := hpos.det_pos.ne'.isUnit
  let eLin : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun v ↦ WithLp.toLp 2 (H *ᵥ v.ofLp)
      invFun := fun y ↦ WithLp.toLp 2 (H⁻¹ *ᵥ y.ofLp)
      left_inv := fun v ↦ by
        ext i; simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hunit]
      right_inv := fun y ↦ by
        ext i; simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hunit]
      map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by ext i; simp [Matrix.mulVec_smul] }
  let e := eLin.toContinuousLinearEquiv
  have he : (e : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) =
    fderiv ℝ (gradient φ) u :=
    ContinuousLinearMap.ext fun v ↦ by
      change WithLp.toLp 2 (hessianMat φ u *ᵥ v.ofLp) = fderiv ℝ (gradient φ) u v
      exact (fderiv_gradient_eq_toLp_hessianMat_mulVec hφ_at v).symm
  ContinuousLinearEquiv.mk
    { toLinearMap := (fderiv ℝ (gradient φ) u).toLinearMap
      invFun := e.symm
      left_inv := fun v ↦ by
        change e.symm (fderiv ℝ (gradient φ) u v) = v
        rw [← he]; exact e.symm_apply_apply v
      right_inv := fun y ↦ by
        change fderiv ℝ (gradient φ) u (e.symm y) = y
        rw [← he]; exact e.apply_symm_apply y }
    (fderiv ℝ (gradient φ) u).continuous e.symm.continuous

@[simp] theorem coe_hessianCLE {u : EuclideanSpace ℝ (Fin m)}
    (hφ_at : ContDiffAt ℝ 2 φ u) (hpos : (hessianMat φ u).PosDef) :
    ((hessianCLE hφ_at hpos :
      EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) :
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) =
      fderiv ℝ (gradient φ) u := by
  rw [hessianCLE]; rfl

private lemma contDiffAt_gradient_of_two {u : EuclideanSpace ℝ (Fin m)}
    (hφ_at : ContDiffAt ℝ 2 φ u) : ContDiffAt ℝ 1 (gradient φ) u := by
  let S : (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.toLinearEquiv :
      (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) ≃ₗ[ℝ]
        EuclideanSpace ℝ (Fin m)).toContinuousLinearEquiv
  have heq : gradient φ = fun x ↦ S (fderiv ℝ φ x) := by
    ext x i; rfl
  rw [heq]
  exact S.contDiff.contDiffAt.comp u (hφ_at.fderiv_right (m := 1) (by norm_num))

private lemma hasStrictFDerivAt_gradient_of_two {u : EuclideanSpace ℝ (Fin m)}
    (hφ_at : ContDiffAt ℝ 2 φ u) :
    HasStrictFDerivAt (gradient φ) (fderiv ℝ (gradient φ) u) u :=
  (contDiffAt_gradient_of_two hφ_at).hasStrictFDerivAt_fderiv (by norm_num)

private lemma localHomeo_legendre (hD_open : IsOpen D)
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : IsPosConvexOn D φ) {u : EuclideanSpace ℝ (Fin m)}
    (hu : u ∈ D) :
    HasStrictFDerivAt (gradient φ)
      ((hessianCLE (hφ.contDiffAt (hD_open.mem_nhds hu)) (isPosConvexOn_iff.mp hpos u hu) :
        EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) :
        EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) u := by
  rw [coe_hessianCLE]
  exact hasStrictFDerivAt_gradient_of_two (hφ.contDiffAt (hD_open.mem_nhds hu))

/-- Openness of `legendreDomain φ D` when `φ` is $C^2$ and positive convex on open `D`. -/
theorem isOpen_legendreDomain (hD_open : IsOpen D)
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : IsPosConvexOn D φ) :
    IsOpen (legendreDomain φ D) := by
  rw [Metric.isOpen_iff]
  rintro _ ⟨u, hu, rfl⟩
  have hstr := localHomeo_legendre hD_open hφ hpos hu
  set Φ := hstr.toOpenPartialHomeomorph (gradient φ)
  have hsrc : Φ.source ∩ D ∈ 𝓝 u :=
    Filter.inter_mem (Φ.open_source.mem_nhds hstr.mem_toOpenPartialHomeomorph_source)
      (hD_open.mem_nhds hu)
  have htgt_in : gradient φ u ∈ Φ.target := hstr.image_mem_toOpenPartialHomeomorph_target
  have hcont_symm : ContinuousAt Φ.symm (gradient φ u) :=
    Φ.continuousOn_symm.continuousAt (Φ.open_target.mem_nhds htgt_in)
  have hleft : Φ.symm (gradient φ u) = u := Φ.left_inv hstr.mem_toOpenPartialHomeomorph_source
  have htgt : Φ.symm ⁻¹' (Φ.source ∩ D) ∈ 𝓝 (gradient φ u) :=
    hcont_symm.preimage_mem_nhds (by rw [hleft]; exact hsrc)
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem htgt (Φ.open_target.mem_nhds htgt_in))
  refine ⟨r, hr_pos, fun w hw ↦ ?_⟩
  have hmem := hr_ball hw
  exact ⟨Φ.symm w, hmem.1.2, Φ.right_inv hmem.2⟩

/-- Strict derivative of `legendreInvMap φ D` at `gradient φ u` equals
`(fderiv ℝ (gradient φ) u)⁻¹`. -/
theorem hasStrictFDerivAt_legendreInvMap (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : IsPosConvexOn D φ)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ D) :
    HasStrictFDerivAt (legendreInvMap φ D)
      ((hessianCLE (hφ.contDiffAt (hD_open.mem_nhds hu))
        (isPosConvexOn_iff.mp hpos u hu)).symm :
        EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
      (gradient φ u) := by
  have hstr := localHomeo_legendre hD_open hφ hpos hu
  have hsc := strictConvexOn_of_isPosConvexOn hD_open hD_conv hφ hpos
  have hdiff := hφ.differentiableOn two_ne_zero
  have hev : ∀ᶠ x in 𝓝 u, legendreInvMap φ D (gradient φ x) = x :=
    Filter.Eventually.mono (hD_open.mem_nhds hu) fun x hx ↦
      legendreInvMap_legendreMap hD_open hD_conv hdiff hsc hx
  exact hstr.to_local_left_inverse hev

/-- The inverse gradient map `legendreInvMap φ D` is $C^1$ on `legendreDomain φ D`. -/
theorem contDiffOn_legendreInvMap (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : IsPosConvexOn D φ) :
    ContDiffOn ℝ 1 (legendreInvMap φ D) (legendreDomain φ D) := by
  rintro _ ⟨u, hu, rfl⟩
  have hcd_grad : ContDiffAt ℝ 1 (gradient φ) u :=
    contDiffAt_gradient_of_two (hφ.contDiffAt (hD_open.mem_nhds hu))
  have hstr := localHomeo_legendre hD_open hφ hpos hu
  have hinv_loc := hcd_grad.to_localInverse hstr.hasFDerivAt one_ne_zero
  have hsc := strictConvexOn_of_isPosConvexOn hD_open hD_conv hφ hpos
  have hdiff := hφ.differentiableOn two_ne_zero
  have hev_left : ∀ᶠ x in 𝓝 u, legendreInvMap φ D (gradient φ x) = x :=
    Filter.Eventually.mono (hD_open.mem_nhds hu) fun x hx ↦
      legendreInvMap_legendreMap hD_open hD_conv hdiff hsc hx
  have hev_eq : legendreInvMap φ D =ᶠ[𝓝 (gradient φ u)]
      hcd_grad.localInverse hstr.hasFDerivAt one_ne_zero :=
    HasStrictFDerivAt.localInverse_unique hstr hev_left
  exact (hinv_loc.congr_of_eventuallyEq hev_eq).contDiffWithinAt

@[simp] theorem ofLp_hessianCLE_apply {u v : EuclideanSpace ℝ (Fin m)}
    (hφ_at : ContDiffAt ℝ 2 φ u) (hpos : (hessianMat φ u).PosDef) :
    (hessianCLE hφ_at hpos v).ofLp = hessianMat φ u *ᵥ v.ofLp := by
  have he : ((hessianCLE hφ_at hpos :
      EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) :
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) v =
      fderiv ℝ (gradient φ) u v := by
    rw [coe_hessianCLE]
  change (((hessianCLE hφ_at hpos :
      EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) :
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) v).ofLp = _
  rw [he]
  exact ofLp_fderiv_gradient_eq_hessianMat_mulVec hφ_at v

@[simp] theorem ofLp_hessianCLE_symm_apply {u v : EuclideanSpace ℝ (Fin m)}
    (hφ_at : ContDiffAt ℝ 2 φ u) (hpos : (hessianMat φ u).PosDef) :
    ((hessianCLE hφ_at hpos).symm v).ofLp = (hessianMat φ u)⁻¹ *ᵥ v.ofLp := by
  let e := hessianCLE hφ_at hpos
  let H := hessianMat φ u
  have hunit : IsUnit H.det := hpos.det_pos.ne'.isUnit
  let y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (H⁻¹ *ᵥ v.ofLp)
  have hey : e y = v := by
    ext i
    change (e y).ofLp i = v.ofLp i
    rw [ofLp_hessianCLE_apply hφ_at hpos]
    simp [y, H, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hunit]
  have hsymm : e.symm v = y := by
    conv_lhs => rw [← hey]
    exact e.symm_apply_apply y
  rw [hsymm]

private lemma fderiv_eq_toDual_gradient {u : EuclideanSpace ℝ (Fin m)}
    (hφ : DifferentiableAt ℝ φ u) :
    fderiv ℝ φ u =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (gradient φ u) :
        EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := by
  have hg : HasGradientAt φ (gradient φ u) u := hφ.hasGradientAt
  exact (hasGradientAt_iff_hasFDerivAt.mp hg).fderiv

/-- The Fréchet derivative of `legendreTransform φ D` at `w ∈ legendreDomain φ D` is
`⟪legendreInvMap φ D w, ·⟫_ℝ`. -/
theorem hasFDerivAt_legendreTransform (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : IsPosConvexOn D φ)
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ legendreDomain φ D) :
    HasFDerivAt (legendreTransform φ D)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (legendreInvMap φ D w) :
        EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) w := by
  obtain ⟨u, hu, huw⟩ := (mem_legendreDomain_iff φ D w).mp hw
  have hsc := strictConvexOn_of_isPosConvexOn hD_open hD_conv hφ hpos
  have hdiff := hφ.differentiableOn two_ne_zero
  have hinv_u : legendreInvMap φ D w = u := by
    rw [← huw, ← legendreMap_apply φ u]
    exact legendreInvMap_legendreMap hD_open hD_conv hdiff hsc hu
  have hstr_inv := hasStrictFDerivAt_legendreInvMap hD_open hD_conv hφ hpos hu
  rw [huw] at hstr_inv
  have hfd_inv := hstr_inv.hasFDerivAt
  have hfd_inner :=
    ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).hasFDerivAt (x := w)).inner ℝ
      hfd_inv
  have hφ_at : DifferentiableAt ℝ φ u :=
    (hdiff u hu).differentiableAt (hD_open.mem_nhds hu)
  have hφ_dual : HasFDerivAt φ
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (gradient φ u) :
        EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) u :=
    hφ_at.hasFDerivAt.congr_fderiv (fderiv_eq_toDual_gradient hφ_at)
  have hfd_comp : HasFDerivAt (fun t ↦ φ (legendreInvMap φ D t))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (gradient φ u) :
        EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).comp
        ((hessianCLE (hφ.contDiffAt (hD_open.mem_nhds hu))
          (isPosConvexOn_iff.mp hpos u hu)).symm :
          EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))) w :=
    HasFDerivAt.comp w (by simpa [hinv_u] using hφ_dual) hfd_inv
  have hfd_sub := hfd_inner.sub hfd_comp
  have htr_eq : legendreTransform φ D =
      (fun t ↦ ⟪t, legendreInvMap φ D t⟫_ℝ) - (fun t ↦ φ (legendreInvMap φ D t)) := by
    ext t; exact legendreTransform_def φ D t
  rw [htr_eq]
  refine hfd_sub.congr_fderiv ?_
  ext y
  have hg : gradient φ u = w := huw
  simp only [sub_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, hinv_u,
    InnerProductSpace.toDual_apply_apply, hg, real_inner_comm]
  ring

/-- The gradient of `legendreTransform φ D` at `w ∈ legendreDomain φ D` is
`legendreInvMap φ D w`. -/
theorem hasGradientAt_legendreTransform (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : IsPosConvexOn D φ)
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ legendreDomain φ D) :
    HasGradientAt (legendreTransform φ D) (legendreInvMap φ D w) w :=
  hasGradientAt_iff_hasFDerivAt.mpr
    (hasFDerivAt_legendreTransform hD_open hD_conv hφ hpos hw)

/-- Explicit gradient formula `gradient (legendreTransform φ D) w = legendreInvMap φ D w` on
`legendreDomain φ D`. -/
theorem gradient_legendreTransform (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : IsPosConvexOn D φ)
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ legendreDomain φ D) :
    gradient (legendreTransform φ D) w = legendreInvMap φ D w :=
  (hasGradientAt_legendreTransform hD_open hD_conv hφ hpos hw).gradient

/-- When `φ` is $C^2$ and positive convex on open convex `D`, `legendreTransform φ D` is $C^2$ on
`legendreDomain φ D`. -/
theorem contDiffOn_legendreTransform (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : IsPosConvexOn D φ) :
    ContDiffOn ℝ 2 (legendreTransform φ D) (legendreDomain φ D) := by
  have hopen := isOpen_legendreDomain hD_open hφ hpos
  rw [hopen.contDiffOn_iff]
  intro w hw
  rw [show (2 : WithTop ℕ∞) = ↑(1 : ℕ) + 1 by norm_num, contDiffAt_succ_iff_hasFDerivAt]
  let S : EuclideanSpace ℝ (Fin m) →L[ℝ] (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).toLinearEquiv.toContinuousLinearEquiv
  refine ⟨fun z ↦ S (legendreInvMap φ D z),
    ⟨legendreDomain φ D, hopen.mem_nhds hw, fun z hz ↦ ?_⟩, ?_⟩
  · exact hasFDerivAt_legendreTransform hD_open hD_conv hφ hpos hz
  · have hinv_at : ContDiffAt ℝ 1 (legendreInvMap φ D) w :=
      (contDiffOn_legendreInvMap hD_open hD_conv hφ hpos w hw).contDiffAt (hopen.mem_nhds hw)
    exact (S.contDiff.contDiffAt (x := legendreInvMap φ D w)).comp w hinv_at

/-- Exact inverse Hessian identity: `hessianMat (legendreTransform φ D) (gradient φ u) =
(hessianMat φ u)⁻¹`. -/
theorem hessianMat_legendreTransform (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : IsPosConvexOn D φ)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ D) :
    hessianMat (legendreTransform φ D) (gradient φ u) = (hessianMat φ u)⁻¹ := by
  have hopen := isOpen_legendreDomain hD_open hφ hpos
  have hw : gradient φ u ∈ legendreDomain φ D := ⟨u, hu, rfl⟩
  have hψ_at : ContDiffAt ℝ 2 (legendreTransform φ D) (gradient φ u) :=
    (contDiffOn_legendreTransform hD_open hD_conv hφ hpos _ hw).contDiffAt (hopen.mem_nhds hw)
  have hev : gradient (legendreTransform φ D) =ᶠ[𝓝 (gradient φ u)] legendreInvMap φ D :=
    Filter.Eventually.mono (hopen.mem_nhds hw) fun z hz ↦
      gradient_legendreTransform hD_open hD_conv hφ hpos hz
  have hfderiv_eq : fderiv ℝ (gradient (legendreTransform φ D)) (gradient φ u) =
      (hessianCLE (hφ.contDiffAt (hD_open.mem_nhds hu)) (isPosConvexOn_iff.mp hpos u hu)).symm := by
    rw [hev.fderiv_eq]
    exact (hasStrictFDerivAt_legendreInvMap hD_open hD_conv hφ hpos hu).hasFDerivAt.fderiv
  ext i j
  have hv := congrFun (congrArg WithLp.ofLp
    (congrArg (fun f : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) ↦
      f (EuclideanSpace.single j 1)) hfderiv_eq)) i
  rw [ofLp_fderiv_gradient_eq_hessianMat_mulVec hψ_at,
    ContinuousLinearEquiv.coe_coe,
    ofLp_hessianCLE_symm_apply (hφ.contDiffAt (hD_open.mem_nhds hu))
      (isPosConvexOn_iff.mp hpos u hu)] at hv
  have hmul : ∀ (A : Matrix (Fin m) (Fin m) ℝ),
      (A *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i = A i j := fun A ↦ by
    rw [Matrix.mulVec, dotProduct]
    change ∑ k : Fin m, A i k * (EuclideanSpace.single j (1 : ℝ)).ofLp k = A i j
    simp [EuclideanSpace.single]
  rwa [hmul, hmul] at hv

/-- Positive convexity of `legendreTransform φ D` on `legendreDomain φ D`. -/
theorem isPosConvexOn_legendreTransform (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : IsPosConvexOn D φ) :
    IsPosConvexOn (legendreDomain φ D) (legendreTransform φ D) := by
  rw [isPosConvexOn_iff]
  rintro _ ⟨u, hu, rfl⟩
  rw [hessianMat_legendreTransform hD_open hD_conv hφ hpos hu]
  exact (isPosConvexOn_iff.mp hpos u hu).inv

/-- Negative concavity of `concaveLegendreTransform φ D` on `legendreDomain φ D`. -/
theorem isNegConcaveOn_concaveLegendreTransform (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : IsPosConvexOn D φ) :
    IsNegConcaveOn (legendreDomain φ D) (concaveLegendreTransform φ D) := by
  have hneg_eq : concaveLegendreTransform φ D = -legendreTransform φ D :=
    funext (concaveLegendreTransform_eq_neg φ D)
  rw [hneg_eq, isNegConcaveOn_neg_iff]
  exact isPosConvexOn_legendreTransform hD_open hD_conv hφ hpos

/-- Involutivity of the $C^2$ Legendre transform on open convex `D`:
`legendreTransform (legendreTransform φ D) (legendreDomain φ D) u = φ u` for all `u ∈ D`. -/
theorem legendreTransform_involutive (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : IsPosConvexOn D φ)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ D) :
    legendreTransform (legendreTransform φ D) (legendreDomain φ D) u = φ u := by
  have hsc := strictConvexOn_of_isPosConvexOn hD_open hD_conv hφ hpos
  have hdiff := hφ.differentiableOn two_ne_zero
  let ψ := legendreTransform φ D
  let D' := legendreDomain φ D
  have hgrad_ψ : ∀ w ∈ D', gradient ψ w = legendreInvMap φ D w := fun w hw ↦
    gradient_legendreTransform hD_open hD_conv hφ hpos hw
  have hinj_ψ : Set.InjOn (gradient ψ) D' := fun w₁ hw₁ w₂ hw₂ heq ↦ by
    rw [hgrad_ψ w₁ hw₁, hgrad_ψ w₂ hw₂] at heq
    have h1 := congrArg (legendreMap φ) heq
    rwa [legendreMap_legendreInvMap hw₁, legendreMap_legendreInvMap hw₂] at h1
  have hw_in : gradient φ u ∈ D' := ⟨u, hu, rfl⟩
  have hgrad_at : gradient ψ (gradient φ u) = u := by
    rw [hgrad_ψ _ hw_in, ← legendreMap_apply φ u]
    exact legendreInvMap_legendreMap hD_open hD_conv hdiff hsc hu
  have hdom : u ∈ legendreDomain ψ D' := ⟨gradient φ u, hw_in, hgrad_at⟩
  have hinv_u : legendreInvMap ψ D' u = gradient φ u := by
    have hmem := legendreInvMap_mem hdom
    have heq : gradient ψ (legendreInvMap ψ D' u) = u := by
      simpa [legendreMap_apply] using legendreMap_legendreInvMap hdom
    exact hinj_ψ hmem hw_in (heq.trans hgrad_at.symm)
  rw [legendreTransform_def, hinv_u, legendreTransform_apply_gradient hD_open hD_conv hdiff hsc hu]
  rw [real_inner_comm]
  ring

end SecondOrderLegendre

section SharpnessWitnesses

/-- Open triangle `{(x, y) | 0 < x ∧ 0 < y ∧ x + y < 2}` in `EuclideanSpace ℝ (Fin 2)`. -/
def openUnitTriangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | 0 < u.ofLp 0 ∧ 0 < u.ofLp 1 ∧ u.ofLp 0 + u.ofLp 1 < 2}

theorem mem_openUnitTriangle_iff (u : EuclideanSpace ℝ (Fin 2)) :
    u ∈ openUnitTriangle ↔ 0 < u.ofLp 0 ∧ 0 < u.ofLp 1 ∧ u.ofLp 0 + u.ofLp 1 < 2 := by
  rw [openUnitTriangle]; rfl

/-- Smooth cubic potential `(x, y) ↦ (x + 1)^3 + (y + 1)^3`. -/
def cubicTrianglePotential (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (u.ofLp 0 + 1) ^ 3 + (u.ofLp 1 + 1) ^ 3

@[simp, grind =] theorem cubicTrianglePotential_apply (u : EuclideanSpace ℝ (Fin 2)) :
    cubicTrianglePotential u = (u.ofLp 0 + 1) ^ 3 + (u.ofLp 1 + 1) ^ 3 := by
  rw [cubicTrianglePotential]

/-- Sharpness witness for non-convex dual domains: `cubicTrianglePotential` is $C^\infty$ and
uniformly positive convex on the open convex triangle `openUnitTriangle`, yet its Legendre dual
domain `legendreDomain cubicTrianglePotential openUnitTriangle` is not convex. -/
theorem not_convex_legendreDomain_cubic_triangle :
    IsOpen openUnitTriangle ∧ Convex ℝ openUnitTriangle ∧
      ContDiff ℝ ⊤ cubicTrianglePotential ∧
      IsUnifPosConvexOn openUnitTriangle cubicTrianglePotential ∧
      ¬ Convex ℝ (legendreDomain cubicTrianglePotential openUnitTriangle) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hopen : IsOpen openUnitTriangle := by
    have h0 : IsOpen {u : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) < p0 u} :=
      isOpen_lt continuous_const p0.continuous
    have h1 : IsOpen {u : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) < p1 u} :=
      isOpen_lt continuous_const p1.continuous
    have h2 : IsOpen {u : EuclideanSpace ℝ (Fin 2) | p0 u + p1 u < 2} :=
      isOpen_lt (p0.continuous.add p1.continuous) continuous_const
    have heq : openUnitTriangle = ({u | 0 < p0 u} ∩ {u | 0 < p1 u}) ∩ {u | p0 u + p1 u < 2} := by
      ext u; simp [mem_openUnitTriangle_iff, p0, p1, and_assoc]
    rw [heq]
    exact (h0.inter h1).inter h2
  have hconv : Convex ℝ openUnitTriangle := by
    intro u hu v hv a b ha hb hab
    rw [mem_openUnitTriangle_iff] at hu hv ⊢
    refine ⟨?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith [hv.1]
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hu.1) (mul_nonneg hb hv.1.le)
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith [hv.2.1]
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hu.2.1) (mul_nonneg hb hv.2.1.le)
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hsum : a * u.ofLp 0 + b * v.ofLp 0 + (a * u.ofLp 1 + b * v.ofLp 1) =
          a * (u.ofLp 0 + u.ofLp 1) + b * (v.ofLp 0 + v.ofLp 1) := by ring
      rw [hsum]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith [hv.2.2]
      · have h1 : a * (u.ofLp 0 + u.ofLp 1) < a * 2 := mul_lt_mul_of_pos_left hu.2.2 ha'
        have h2 : b * (v.ofLp 0 + v.ofLp 1) ≤ b * 2 := mul_le_mul_of_nonneg_left hv.2.2.le hb
        linarith
  have hpot_eq : cubicTrianglePotential =
      fun u ↦ (p0 u + 1) ^ 3 + (p1 u + 1) ^ 3 := by
    ext u; rw [cubicTrianglePotential_apply]; rfl
  have hsmooth : ContDiff ℝ ⊤ cubicTrianglePotential := by
    rw [hpot_eq]
    exact ((p0.contDiff.add contDiff_const).pow 3).add
      ((p1.contDiff.add contDiff_const).pow 3)
  have hfderiv1 : ∀ u : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ cubicTrianglePotential u =
        (3 * (p0 u + 1) ^ 2) • p0 + (3 * (p1 u + 1) ^ 2) • p1 := fun u ↦ by
    have hd0 : HasFDerivAt (fun x ↦ (p0 x + 1) ^ 3) ((3 * (p0 u + 1) ^ 2) • p0) u := by
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * (p0 u + 1) ^ 2) (p0 u + 1) := by
        simpa using hasDerivAt_pow 3 (p0 u + 1)
      exact hpow.comp_hasFDerivAt u (p0.hasFDerivAt.add_const 1)
    have hd1 : HasFDerivAt (fun x ↦ (p1 x + 1) ^ 3) ((3 * (p1 u + 1) ^ 2) • p1) u := by
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * (p1 u + 1) ^ 2) (p1 u + 1) := by
        simpa using hasDerivAt_pow 3 (p1 u + 1)
      exact hpow.comp_hasFDerivAt u (p1.hasFDerivAt.add_const 1)
    rw [hpot_eq]
    exact (hd0.add hd1).fderiv
  have hfderiv2 : ∀ u v w : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fderiv ℝ cubicTrianglePotential) u v w =
        6 * (u.ofLp 0 + 1) * (v.ofLp 0 * w.ofLp 0) +
          6 * (u.ofLp 1 + 1) * (v.ofLp 1 * w.ofLp 1) := fun u v w ↦ by
    have hp2_0 : HasFDerivAt (fun x ↦ (3 * (p0 x + 1) ^ 2) • p0)
        ((6 * (p0 u + 1)) • (p0.smulRight p0)) u := by
      have hpow : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (6 * (p0 u + 1)) (p0 u + 1) := by
        convert (hasDerivAt_pow 2 (p0 u + 1)).const_mul 3 using 1; ring
      have hcomp := hpow.comp_hasFDerivAt u (p0.hasFDerivAt.add_const 1)
      have hsm := hcomp.smul_const p0
      have hclm : ((6 * (p0 u + 1)) • p0).smulRight p0 = (6 * (p0 u + 1)) • p0.smulRight p0 := by
        ext x y; simp [smul_apply, ContinuousLinearMap.smulRight_apply]; ring
      rwa [hclm] at hsm
    have hp2_1 : HasFDerivAt (fun x ↦ (3 * (p1 x + 1) ^ 2) • p1)
        ((6 * (p1 u + 1)) • (p1.smulRight p1)) u := by
      have hpow : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (6 * (p1 u + 1)) (p1 u + 1) := by
        convert (hasDerivAt_pow 2 (p1 u + 1)).const_mul 3 using 1; ring
      have hcomp := hpow.comp_hasFDerivAt u (p1.hasFDerivAt.add_const 1)
      have hsm := hcomp.smul_const p1
      have hclm : ((6 * (p1 u + 1)) • p1).smulRight p1 = (6 * (p1 u + 1)) • p1.smulRight p1 := by
        ext x y; simp [smul_apply, ContinuousLinearMap.smulRight_apply]; ring
      rwa [hclm] at hsm
    have hfd2 : fderiv ℝ (fderiv ℝ cubicTrianglePotential) u =
        (6 * (p0 u + 1)) • (p0.smulRight p0) + (6 * (p1 u + 1)) • (p1.smulRight p1) := by
      rw [funext hfderiv1]
      exact (hp2_0.add hp2_1).fderiv
    rw [hfd2]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    change 6 * (u.ofLp 0 + 1) * (v.ofLp 0 * w.ofLp 0) +
        6 * (u.ofLp 1 + 1) * (v.ofLp 1 * w.ofLp 1) = _
    ring
  have hunif : IsUnifPosConvexOn openUnitTriangle cubicTrianglePotential := by
    rw [isUnifPosConvexOn_iff]
    refine ⟨fun u _ ↦ hessianMat_isSymm (hsmooth.contDiffAt.of_le (by norm_num)), 6, by norm_num,
      fun u hu x ↦ ?_⟩
    rw [← fderiv_fderiv_eq_dotProduct_hessianMat, hfderiv2]
    rw [mem_openUnitTriangle_iff] at hu
    have hnorm : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1), hu.1, hu.2.1]
  refine ⟨hopen, hconv, hsmooth, hunif, fun hdom_conv ↦ ?_⟩
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![9 / 5, 1 / 10]
  let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 10, 9 / 5]
  have hu₁ : u₁ ∈ openUnitTriangle := by
    rw [mem_openUnitTriangle_iff]; norm_num [u₁]
  have hu₂ : u₂ ∈ openUnitTriangle := by
    rw [mem_openUnitTriangle_iff]; norm_num [u₂]
  have hw₁ : gradient cubicTrianglePotential u₁ ∈
      legendreDomain cubicTrianglePotential openUnitTriangle := ⟨u₁, hu₁, rfl⟩
  have hw₂ : gradient cubicTrianglePotential u₂ ∈
      legendreDomain cubicTrianglePotential openUnitTriangle := ⟨u₂, hu₂, rfl⟩
  have hmid := hdom_conv hw₁ hw₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  obtain ⟨u, hu, hu_eq⟩ := (mem_legendreDomain_iff _ _ _).mp hmid
  have hgrad_comp : ∀ z : EuclideanSpace ℝ (Fin 2), ∀ i : Fin 2,
      (gradient cubicTrianglePotential z).ofLp i = 3 * (z.ofLp i + 1) ^ 2 := fun z i ↦ by
    have h1 : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (gradient cubicTrianglePotential z)) (EuclideanSpace.single i 1) =
        ⟪gradient cubicTrianglePotential z, EuclideanSpace.single i 1⟫_ℝ :=
      InnerProductSpace.toDual_apply_apply
    have h2 : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (gradient cubicTrianglePotential z)) (EuclideanSpace.single i 1) =
        fderiv ℝ cubicTrianglePotential z (EuclideanSpace.single i 1) := by
      rw [← fderiv_eq_toDual_gradient (hsmooth.differentiable (by simp) z)]
    rw [h1] at h2
    have h3 : ⟪gradient cubicTrianglePotential z, EuclideanSpace.single i 1⟫_ℝ =
        (gradient cubicTrianglePotential z).ofLp i := by
      rw [EuclideanSpace.inner_single_right]; simp
    rw [h3, hfderiv1 z] at h2
    fin_cases i
    · simpa [p0, p1] using h2
    · simpa [p0, p1] using h2
  have hc0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hu_eq
  have hc1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) hu_eq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hgrad_comp] at hc0 hc1
  have hu₁0 : u₁.ofLp 0 = 9 / 5 := rfl
  have hu₁1 : u₁.ofLp 1 = 1 / 10 := rfl
  have hu₂0 : u₂.ofLp 0 = 1 / 10 := rfl
  have hu₂1 : u₂.ofLp 1 = 9 / 5 := rfl
  rw [hu₁0, hu₂0] at hc0
  rw [hu₁1, hu₂1] at hc1
  rw [mem_openUnitTriangle_iff] at hu
  have hgt0 : 4 < (u.ofLp 0 + 1) ^ 2 := by linarith
  have hgt1 : 4 < (u.ofLp 1 + 1) ^ 2 := by linarith
  have hpos0 : 2 < u.ofLp 0 + 1 := by nlinarith [hu.1, hgt0]
  have hpos1 : 2 < u.ofLp 1 + 1 := by nlinarith [hu.2.1, hgt1]
  linarith [hu.2.2]

/-- Sharpness witness for degenerate Hessians: `quarticCounterexample` (`u ↦ u 0 ^ 4`) has `0` in
its Legendre domain, yet `legendreInvMap quarticCounterexample Set.univ` is not differentiable at
`0`. -/
theorem not_differentiableAt_legendreInvMap_quartic :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ legendreDomain quarticCounterexample Set.univ ∧
      ¬ DifferentiableAt ℝ (legendreInvMap quarticCounterexample Set.univ) 0 := by
  have hq_smooth := quarticCounterexample_strictConvexOn_not_isPosConvexOn.1
  have hq_sc := quarticCounterexample_strictConvexOn_not_isPosConvexOn.2.1
  have hq_diff : Differentiable ℝ quarticCounterexample :=
    hq_smooth.differentiable (by simp)
  have hgrad_at : ∀ t : ℝ,
      gradient quarticCounterexample (WithLp.toLp 2 ![t]) = WithLp.toLp 2 ![4 * t ^ 3] := fun t ↦ by
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![t]
    let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hq_eq : quarticCounterexample = (fun s : ℝ ↦ s ^ 4) ∘ p0 := by
      ext x; rw [quarticCounterexample_apply]; rfl
    have hfd : HasFDerivAt quarticCounterexample (((4 : ℝ) * (p0 u) ^ 3) • p0) u := by
      rw [hq_eq]
      exact (by simpa using hasDerivAt_pow 4 (p0 u) :
        HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * (p0 u) ^ 3) (p0 u)).comp_hasFDerivAt u p0.hasFDerivAt
    have hdual : (((4 : ℝ) * t ^ 3) • p0) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 ![4 * t ^ 3]) :
          EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
      ext v
      simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
      change (4 * t ^ 3) * v.ofLp 0 = v.ofLp 0 * star (4 * t ^ 3)
      simp [mul_comm]
    have hgr : HasGradientAt quarticCounterexample (WithLp.toLp 2 ![4 * t ^ 3]) u := by
      rw [hasGradientAt_iff_hasFDerivAt, ← hdual]
      simpa [p0, u] using hfd
    exact hgr.gradient
  have hmem0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ legendreDomain quarticCounterexample Set.univ := by
    refine ⟨0, mem_univ _, ?_⟩
    simpa [show (WithLp.toLp 2 ![(0 : ℝ)] : EuclideanSpace ℝ (Fin 1)) = 0 from by
      ext i; fin_cases i; rfl] using hgrad_at 0
  refine ⟨hmem0, fun hdiff0 ↦ ?_⟩
  let g := legendreInvMap quarticCounterexample Set.univ
  have hg0 : g 0 = 0 := by
    have heq := legendreInvMap_legendreMap isOpen_univ convex_univ hq_diff.differentiableOn hq_sc
      (mem_univ (0 : EuclideanSpace ℝ (Fin 1)))
    have hgrad0 : legendreMap quarticCounterexample 0 = 0 := by
      rw [legendreMap_apply]
      simpa [show (WithLp.toLp 2 ![(0 : ℝ)] : EuclideanSpace ℝ (Fin 1)) = 0 from by
        ext i; fin_cases i; rfl] using hgrad_at 0
    rwa [hgrad0] at heq
  have hO := hdiff0.isBigO_sub
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  have hC_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hC
  let t : ℝ := min (r / 8) (1 / (8 * (max C 1 + 1)))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  let w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![4 * t ^ 3]
  have hnorm_w : ‖w‖ = 4 * t ^ 3 := by
    rw [EuclideanSpace.norm_eq]
    simp only [w, Fin.sum_univ_one, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_sq (by positivity)
  have hw_lt : dist w 0 < r := by
    rw [dist_zero_right, hnorm_w]
    have ht_le1 : t ≤ r / 8 := min_le_left _ _
    have ht_le2 : t ≤ 1 / (8 * (max C 1 + 1)) := min_le_right _ _
    have ht_lt1 : t < 1 := lt_of_le_of_lt ht_le2 (by
      rw [div_lt_one (by positivity)]
      linarith [le_max_right C 1])
    have ht3 : t ^ 3 ≤ t := by
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht_pos.le, ht_lt1.le]
      nlinarith [ht_pos.le, ht2]
    linarith
  have hbound := hr hw_lt
  have hgw : g w = WithLp.toLp 2 ![t] := by
    have heq := legendreInvMap_legendreMap isOpen_univ convex_univ hq_diff.differentiableOn hq_sc
      (mem_univ (WithLp.toLp 2 ![t] : EuclideanSpace ℝ (Fin 1)))
    rw [legendreMap_apply, hgrad_at t] at heq
    exact heq
  change ‖g w - g 0‖ ≤ C * ‖w - 0‖ at hbound
  rw [hg0, sub_zero, sub_zero, hgw] at hbound
  have hnorm_lhs : ‖(WithLp.toLp 2 ![t] : EuclideanSpace ℝ (Fin 1))‖ = t := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_sq ht_pos.le
  rw [hnorm_lhs, hnorm_w] at hbound
  have hbound' : t ≤ (max C 1) * (4 * t ^ 3) :=
    hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have ht_le2 : t ≤ 1 / (8 * (max C 1 + 1)) := min_le_right _ _
  have ht_mul : (max C 1) * (4 * t ^ 2) < 1 := by
    have ht2 : t ≤ 1 := le_of_lt (lt_of_le_of_lt ht_le2 (by
      rw [div_lt_one (by positivity)]; linarith [le_max_right C 1]))
    have h4t : 4 * (max C 1) * t ≤ 1 / 2 := by
      have h1 : t * (8 * (max C 1 + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp ht_le2
      nlinarith [le_max_right C 1]
    nlinarith [ht_pos.le, ht2]
  have hlt_strict : (max C 1) * (4 * t ^ 3) < t := by
    calc (max C 1) * (4 * t ^ 3) = ((max C 1) * (4 * t ^ 2)) * t := by ring
      _ < 1 * t := mul_lt_mul_of_pos_right ht_mul ht_pos
      _ = t := one_mul t
  linarith

end SharpnessWitnesses

end Convex

end PaperLib
