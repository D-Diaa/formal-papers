module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Exterior, interior, and Lie calculus for `𝕜`-linear differential forms

This module develops the exterior derivative, interior product, and Lie derivative calculus for
differential forms with values in a normed space `F` on boundaryless manifolds modelled over a
field `𝕜` satisfying `[IsRCLikeNormedField 𝕜]`, unifying real `C^∞` / `C^ω` differential forms
and complex holomorphic `ℂ`-forms.

## Main declarations

* `DifferentialGeometry.RoughFormK`: rough `k`-forms over `𝕜` on a manifold `M`.
* `DifferentialGeometry.RoughFormK.inChart`, `DifferentialGeometry.RoughFormK.inChartAt`: coordinate
  expression of a form in an atlas chart or in the preferred chart at a point.
* `DifferentialGeometry.mextDerivK`: manifold exterior derivative in charts.
* `DifferentialGeometry.interiorK`: interior product (insertion into the first slot).
* `DifferentialGeometry.mlieDerivFormK`: manifold Lie derivative of a form along a vector field.
* `DifferentialGeometry.IsContMDiffFormK`: `C^r` regularity predicate for `𝕜`-linear forms.
* `DifferentialGeometry.mextDerivK_add`, `DifferentialGeometry.mextDerivK_smul`,
  `DifferentialGeometry.mextDerivK_congr_of_eventuallyEq`,
  `DifferentialGeometry.mlieDerivFormK_add_right`, `DifferentialGeometry.mlieDerivFormK_smul_right`,
  `DifferentialGeometry.mlieDerivFormK_congr_of_eventuallyEq`,
  `DifferentialGeometry.interiorK_self`, `DifferentialGeometry.interiorK_apply`: linearity,
  locality, and interior-product laws.
* `DifferentialGeometry.IsContMDiffFormK.mextDerivK`,
  `DifferentialGeometry.IsContMDiffFormK.mlieDerivFormK`: regularity theorems showing that exterior
  and Lie differentiation lose at most one derivative.
* `DifferentialGeometry.mlieDerivFormK_eq_interiorK_mextDerivK_add`: Cartan's magic formula.
* `DifferentialGeometry.mlieDerivFormK_apply_vectorField`: the Lie-bracket evaluation formula.
* `DifferentialGeometry.mextDerivK_in_chart`, `DifferentialGeometry.inChart_mextDerivK`:
  coordinate-independence of `mextDerivK` across maximal-atlas charts.
* `DifferentialGeometry.mextDerivK_eq_zero_of_top`,
  `DifferentialGeometry.curryLeft_injective_of_finrank_eq`,
  `DifferentialGeometry.curryLeft_surjective_of_ne_zero`,
  `DifferentialGeometry.curryLeft_surjective_zero_of_ne_zero`,
  `DifferentialGeometry.mlieDerivFormK_eq_interiorK_mextDerivK_of_semiBasic`,
  `DifferentialGeometry.mlieDerivFormK_eq_zero_iff_mextDerivK_eq_zero_of_semiBasic`: top-degree
  form identities and semi-basic reduction.
* `DifferentialGeometry.mextDerivK_real_eq_mextDeriv`,
  `DifferentialGeometry.mlieDerivFormK_real_eq_mlieDerivForm`: bridges to `TauCeti.mextDeriv` and
  `TauCeti.mlieDerivForm` when `𝕜 = ℝ`.
* Concrete real and holomorphic witnesses on `EuclideanSpace ℝ (Fin 2)` and `Fin 2 → ℂ`.
-/

@[expose] public section

noncomputable section

open Bundle Filter Set TauCeti VectorField
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry

/-! ### Rough `𝕜`-linear differential forms and chart expressions -/

section Definitions

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] (k : ℕ)

/-- A rough `𝕜`-linear differential `k`-form on `M` with values in `F`. -/
abbrev RoughFormK : Type _ :=
  (x : M) → TangentSpace I x [⋀^Fin k]→L[𝕜] F

end Definitions

namespace RoughFormK

section ChartExpr

variable {𝕜 E H M F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {k : ℕ}

/-- Coordinate expression of a rough `𝕜`-linear form in an open partial homeomorphism chart `e`,
obtained by pulling back along `(e.extend I).symm`. -/
def inChart (φ : RoughFormK 𝕜 I M F k) (e : OpenPartialHomeomorph M H) :
    E → E [⋀^Fin k]→L[𝕜] F :=
  fun z ↦ (φ ((e.extend I).symm z)).compContinuousLinearMap
    (mfderivWithin 𝓘(𝕜, E) I (e.extend I).symm (range I) z)

/-- Definitional characterization of `RoughFormK.inChart`. -/
theorem inChart_def (φ : RoughFormK 𝕜 I M F k) (e : OpenPartialHomeomorph M H) :
    φ.inChart e = fun z ↦ (φ ((e.extend I).symm z)).compContinuousLinearMap
      (mfderivWithin 𝓘(𝕜, E) I (e.extend I).symm (range I) z) :=
  rfl

@[simp]
theorem inChart_apply (φ : RoughFormK 𝕜 I M F k) (e : OpenPartialHomeomorph M H)
    (z : E) (v : Fin k → E) :
    φ.inChart e z v =
      φ ((e.extend I).symm z)
        (fun i ↦ mfderivWithin 𝓘(𝕜, E) I (e.extend I).symm (range I) z (v i)) :=
  rfl

/-- Coordinate expression of a rough `𝕜`-linear form in the preferred extended chart at `x₀`,
matching `TauCeti.RoughForm.inChartAt`. -/
def inChartAt (φ : RoughFormK 𝕜 I M F k) (x₀ : M) : E → E [⋀^Fin k]→L[𝕜] F :=
  φ.inChart (chartAt H x₀)

/-- Definitional characterization of `RoughFormK.inChartAt`. -/
theorem inChartAt_def (φ : RoughFormK 𝕜 I M F k) (x₀ : M) :
    φ.inChartAt x₀ = fun z ↦ (φ ((extChartAt I x₀).symm z)).compContinuousLinearMap
      (mfderivWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm (range I) z) :=
  rfl

@[simp]
theorem inChartAt_apply (φ : RoughFormK 𝕜 I M F k) (x₀ : M) (z : E) (v : Fin k → E) :
    φ.inChartAt x₀ z v =
      φ ((extChartAt I x₀).symm z)
        (fun i ↦ mfderivWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm (range I) z (v i)) :=
  rfl

@[simp]
theorem inChartAt_zero (x₀ : M) :
    (0 : RoughFormK 𝕜 I M F k).inChartAt x₀ = 0 := by
  ext z v
  simp only [inChartAt_apply, Pi.zero_apply]
  rfl

@[simp]
theorem inChartAt_add [ContinuousAdd F] (φ₁ φ₂ : RoughFormK 𝕜 I M F k) (x₀ : M) :
    (φ₁ + φ₂).inChartAt x₀ = φ₁.inChartAt x₀ + φ₂.inChartAt x₀ := by
  ext z v
  simp only [inChartAt_apply, Pi.add_apply, ContinuousAlternatingMap.add_apply]

@[simp]
theorem inChartAt_smul {S : Type*} [Monoid S] [DistribMulAction S F] [ContinuousConstSMul S F]
    [SMulCommClass 𝕜 S F] (c : S) (φ : RoughFormK 𝕜 I M F k) (x₀ : M) :
    (c • φ).inChartAt x₀ = c • φ.inChartAt x₀ := by
  ext z v
  simp only [inChartAt_apply, Pi.smul_apply, ContinuousAlternatingMap.smul_apply]

@[simp]
theorem inChartAt_neg [IsTopologicalAddGroup F] (φ : RoughFormK 𝕜 I M F k) (x₀ : M) :
    (-φ).inChartAt x₀ = -φ.inChartAt x₀ := by
  ext z v
  simp only [inChartAt_apply, Pi.neg_apply, ContinuousAlternatingMap.neg_apply]

@[simp]
theorem inChartAt_sub [IsTopologicalAddGroup F] (φ₁ φ₂ : RoughFormK 𝕜 I M F k) (x₀ : M) :
    (φ₁ - φ₂).inChartAt x₀ = φ₁.inChartAt x₀ - φ₂.inChartAt x₀ := by
  ext z v
  simp only [inChartAt_apply, Pi.sub_apply, ContinuousAlternatingMap.sub_apply]

/-- At the center of its own preferred chart, the coordinate expression of `φ` equals `φ x`. -/
theorem inChartAt_extChartAt_self [IsManifold I 1 M] (φ : RoughFormK 𝕜 I M F k) (x : M) :
    φ.inChartAt x (extChartAt I x x) = φ x := by
  ext v
  rw [inChartAt_apply, mfderivWithin_range_extChartAt_symm, extChartAt_to_inv]
  rfl

@[simp]
theorem inChartAt_modelSpace (φ : RoughFormK 𝕜 𝓘(𝕜, E) E F k) (x : E) :
    φ.inChartAt x = φ := by
  funext z
  ext v
  rw [inChartAt_apply, extChartAt_model_space_eq_id]
  simp only [PartialEquiv.refl_symm, PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id,
    mfderivWithin_univ, mfderiv_id]
  rfl

end ChartExpr

end RoughFormK

/-! ### Exterior derivative, interior product, Lie derivative, and regularity predicate -/

section Operators

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E H M F : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H) [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ}

/-- The exterior derivative of a rough `𝕜`-linear differential `k`-form at `x`, defined via
`extDeriv` of its coordinate expression in the preferred extended chart `extChartAt I x`. -/
def mextDerivK (φ : RoughFormK 𝕜 I M F k) (x : M) :
    TangentSpace I x [⋀^Fin (k + 1)]→L[𝕜] F :=
  extDeriv (𝕜 := 𝕜) (E := E) (φ.inChartAt x) (extChartAt I x x)

/-- The Lie derivative of a rough `𝕜`-linear `k`-form along a vector field `V` at `x`, defined via
`TauCeti.lieDerivForm` of `φ.inChartAt x` along
`VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V`. -/
def mlieDerivFormK (V : (x : M) → TangentSpace I x) (φ : RoughFormK 𝕜 I M F k) (x : M) :
    TangentSpace I x [⋀^Fin k]→L[𝕜] F :=
  lieDerivForm (E := E)
    (VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V : E → E)
    (φ.inChartAt x) (extChartAt I x x)

end Operators

section InteriorDef

variable {𝕜 E H M F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ}

/-- The interior product (contraction into the first slot) of a rough `𝕜`-linear `(k + 1)`-form
with a vector field `X`. -/
def interiorK (X : (x : M) → TangentSpace I x) (φ : RoughFormK 𝕜 I M F (k + 1)) (x : M) :
    TangentSpace I x [⋀^Fin k]→L[𝕜] F :=
  ContinuousAlternatingMap.curryLeft (E := E) (φ x) (X x)

end InteriorDef

section RegularityDef

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Regularity predicate for rough `𝕜`-linear `k`-forms: `φ` is `C^r` when its graph is a `C^r`
section of the alternating tangent bundle `TangentSpace I · [⋀^Fin k]→L[𝕜] F`. -/
def IsContMDiffFormK (r : ℕ∞ω) (k : ℕ) (φ : RoughFormK 𝕜 I M F k) : Prop :=
  ContMDiff I (I.prod 𝓘(𝕜, E [⋀^Fin k]→L[𝕜] F)) r
    (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[𝕜] F) x (φ x))

end RegularityDef

section BasicAPI

variable {𝕜 E H M F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ}

/-- Definitional characterization of `mextDerivK`. -/
theorem mextDerivK_def (φ : RoughFormK 𝕜 I M F k) (x : M) :
    mextDerivK 𝕜 I φ x = extDeriv (𝕜 := 𝕜) (E := E) (φ.inChartAt x) (extChartAt I x x) :=
  rfl

/-- Definitional characterization of `interiorK`. -/
theorem interiorK_def (X : (x : M) → TangentSpace I x)
    (φ : RoughFormK 𝕜 I M F (k + 1)) (x : M) :
    interiorK X φ x = ContinuousAlternatingMap.curryLeft (E := E) (φ x) (X x) :=
  rfl

@[simp]
theorem interiorK_apply (X : (x : M) → TangentSpace I x)
    (φ : RoughFormK 𝕜 I M F (k + 1)) (x : M) (v : Fin k → TangentSpace I x) :
    interiorK X φ x v = φ x (Matrix.vecCons (X x) v) :=
  rfl

/-- Definitional characterization of `mlieDerivFormK`. -/
theorem mlieDerivFormK_def (V : (x : M) → TangentSpace I x)
    (φ : RoughFormK 𝕜 I M F k) (x : M) :
    mlieDerivFormK 𝕜 I V φ x =
      lieDerivForm (E := E)
        (VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V : E → E)
        (φ.inChartAt x) (extChartAt I x x) :=
  rfl

/-- Definitional characterization of `IsContMDiffFormK`. -/
theorem isContMDiffFormK_def [IsManifold I 1 M] (r : ℕ∞ω) (φ : RoughFormK 𝕜 I M F k) :
    IsContMDiffFormK 𝕜 I M F r k φ ↔
      ContMDiff I (I.prod 𝓘(𝕜, E [⋀^Fin k]→L[𝕜] F)) r
        (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[𝕜] F) x (φ x)) :=
  Iff.rfl

@[simp]
theorem interiorK_zero_field (φ : RoughFormK 𝕜 I M F (k + 1)) :
    interiorK (0 : (x : M) → TangentSpace I x) φ = 0 := by
  ext x v
  simp only [interiorK_apply, Pi.zero_apply]
  exact (φ x).map_coord_zero 0 (by simp)

@[simp]
theorem interiorK_zero (X : (x : M) → TangentSpace I x) :
    interiorK X (0 : RoughFormK 𝕜 I M F (k + 1)) = 0 := by
  ext x v
  simp

@[simp]
theorem interiorK_add (X : (x : M) → TangentSpace I x)
    (φ₁ φ₂ : RoughFormK 𝕜 I M F (k + 1)) :
    interiorK X (φ₁ + φ₂) = interiorK X φ₁ + interiorK X φ₂ := by
  ext x v
  simp

@[simp]
theorem interiorK_smul (c : 𝕜) (X : (x : M) → TangentSpace I x)
    (φ : RoughFormK 𝕜 I M F (k + 1)) :
    interiorK X (c • φ) = c • interiorK X φ := by
  ext x v
  simp

@[simp]
theorem interiorK_add_field (X Y : (x : M) → TangentSpace I x)
    (φ : RoughFormK 𝕜 I M F (k + 1)) :
    interiorK (X + Y) φ = interiorK X φ + interiorK Y φ := by
  ext x v
  simp only [interiorK_apply, Pi.add_apply, ContinuousAlternatingMap.add_apply]
  exact (φ x).toAlternatingMap.map_vecCons_add v (X x) (Y x)

@[simp]
theorem interiorK_smul_field (c : M → 𝕜) (X : (x : M) → TangentSpace I x)
    (φ : RoughFormK 𝕜 I M F (k + 1)) :
    interiorK (fun x ↦ c x • X x) φ = fun x ↦ c x • interiorK X φ x := by
  ext x v
  simp only [interiorK_apply, ContinuousAlternatingMap.smul_apply]
  exact (φ x).toAlternatingMap.map_vecCons_smul v (c x) (X x)

@[simp]
theorem interiorK_self (X : (x : M) → TangentSpace I x)
    (φ : RoughFormK 𝕜 I M F (k + 2)) :
    interiorK X (interiorK X φ) = 0 := by
  ext x v
  simp only [interiorK_apply, Pi.zero_apply]
  exact (φ x).map_eq_zero_of_eq _ (by simp) Fin.zero_ne_one

/-- Interior products with two vector fields anticommute. -/
theorem interiorK_swap (X Y : (x : M) → TangentSpace I x)
    (φ : RoughFormK 𝕜 I M F (k + 2)) :
    interiorK X (interiorK Y φ) = -interiorK Y (interiorK X φ) := by
  ext x v
  simpa only [interiorK_apply, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
    Matrix.cons_cons_comp_swap_zero_one, ContinuousAlternatingMap.coe_toAlternatingMap] using
    (φ x).map_swap (Matrix.vecCons (X x) (Matrix.vecCons (Y x) v)) Fin.zero_ne_one

end BasicAPI

/-! ### Linearity and locality of `mextDerivK` and `mlieDerivFormK` -/

section LinearityLocality

variable {𝕜 E H M F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ}

@[simp]
theorem mextDerivK_zero :
    mextDerivK 𝕜 I (0 : RoughFormK 𝕜 I M F k) = 0 := by
  funext x
  rw [mextDerivK_def, RoughFormK.inChartAt_zero]
  exact congrFun (ContinuousAlternatingMap.extDeriv_const (0 : E [⋀^Fin k]→L[𝕜] F)) _

/-- Additivity of `mextDerivK` at a point where both chart expressions are differentiable. -/
theorem mextDerivK_add {φ₁ φ₂ : RoughFormK 𝕜 I M F k} {x : M}
    (hφ₁ : DifferentiableAt 𝕜 (φ₁.inChartAt x) (extChartAt I x x))
    (hφ₂ : DifferentiableAt 𝕜 (φ₂.inChartAt x) (extChartAt I x x)) :
    mextDerivK 𝕜 I (φ₁ + φ₂) x = mextDerivK 𝕜 I φ₁ x + mextDerivK 𝕜 I φ₂ x := by
  rw [mextDerivK_def, RoughFormK.inChartAt_add]
  exact extDeriv_add hφ₁ hφ₂

/-- Scalar homogeneity of `mextDerivK` over `𝕜`. -/
@[simp]
theorem mextDerivK_smul (c : 𝕜) (φ : RoughFormK 𝕜 I M F k) :
    mextDerivK 𝕜 I (c • φ) = c • mextDerivK 𝕜 I φ := by
  funext x
  rw [mextDerivK_def, RoughFormK.inChartAt_smul]
  exact extDeriv_smul c (φ.inChartAt x)

@[simp]
theorem mextDerivK_neg (φ : RoughFormK 𝕜 I M F k) :
    mextDerivK 𝕜 I (-φ) = -mextDerivK 𝕜 I φ := by
  rw [← neg_one_smul 𝕜 φ, mextDerivK_smul, neg_one_smul]

/-- Locality of `mextDerivK`: forms agreeing on a neighborhood of `x` have the same exterior
derivative at `x`. -/
theorem mextDerivK_congr_of_eventuallyEq {φ₁ φ₂ : RoughFormK 𝕜 I M F k} {x : M}
    (h : ∀ᶠ y in 𝓝 x, φ₁ y = φ₂ y) :
    mextDerivK 𝕜 I φ₁ x = mextDerivK 𝕜 I φ₂ x := by
  rw [mextDerivK_def, mextDerivK_def]
  apply Filter.EventuallyEq.extDeriv_eq
  have hsymm : ∀ᶠ z in 𝓝 (extChartAt I x x),
      φ₁ ((extChartAt I x).symm z) = φ₂ ((extChartAt I x).symm z) := by
    have ht := (continuousAt_extChartAt_symm (I := I) x).tendsto
    rw [extChartAt_to_inv] at ht
    exact ht.eventually h
  filter_upwards [hsymm] with z hz
  ext v
  simp only [RoughFormK.inChartAt_apply]
  rw [hz]

@[simp]
theorem mlieDerivFormK_zero_right (V : (x : M) → TangentSpace I x) :
    mlieDerivFormK 𝕜 I V (0 : RoughFormK 𝕜 I M F k) = 0 := by
  funext x
  rw [mlieDerivFormK_def, RoughFormK.inChartAt_zero]
  exact congrFun (lieDerivForm_zero _) _

/-- Additivity of `mlieDerivFormK` in the form argument where both chart expressions are
differentiable. -/
theorem mlieDerivFormK_add_right (V : (x : M) → TangentSpace I x)
    {φ₁ φ₂ : RoughFormK 𝕜 I M F k} {x : M}
    (hφ₁ : DifferentiableAt 𝕜 (φ₁.inChartAt x) (extChartAt I x x))
    (hφ₂ : DifferentiableAt 𝕜 (φ₂.inChartAt x) (extChartAt I x x)) :
    mlieDerivFormK 𝕜 I V (φ₁ + φ₂) x =
      mlieDerivFormK 𝕜 I V φ₁ x + mlieDerivFormK 𝕜 I V φ₂ x := by
  rw [mlieDerivFormK_def, RoughFormK.inChartAt_add]
  exact lieDerivForm_add hφ₁ hφ₂

/-- Scalar homogeneity of `mlieDerivFormK` in the form argument. -/
@[simp]
theorem mlieDerivFormK_smul_right (V : (x : M) → TangentSpace I x) (c : 𝕜)
    (φ : RoughFormK 𝕜 I M F k) :
    mlieDerivFormK 𝕜 I V (c • φ) = c • mlieDerivFormK 𝕜 I V φ := by
  funext x
  rw [mlieDerivFormK_def, RoughFormK.inChartAt_smul]
  exact congrFun (lieDerivForm_smul c (φ.inChartAt x)) _

@[simp]
theorem mlieDerivFormK_neg_right (V : (x : M) → TangentSpace I x)
    (φ : RoughFormK 𝕜 I M F k) :
    mlieDerivFormK 𝕜 I V (-φ) = -mlieDerivFormK 𝕜 I V φ := by
  rw [← neg_one_smul 𝕜 φ, mlieDerivFormK_smul_right, neg_one_smul]

/-- Additivity of `mlieDerivFormK` in the vector field where both pulled-back fields are
differentiable. -/
theorem mlieDerivFormK_add_left {V W : (x : M) → TangentSpace I x}
    (φ : RoughFormK 𝕜 I M F k) {x : M}
    (hV : DifferentiableAt 𝕜 (VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V : E → E)
      (extChartAt I x x))
    (hW : DifferentiableAt 𝕜 (VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I x).symm W : E → E)
      (extChartAt I x x)) :
    mlieDerivFormK 𝕜 I (V + W) φ x =
      mlieDerivFormK 𝕜 I V φ x + mlieDerivFormK 𝕜 I W φ x := by
  let V' : E → E := VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V
  let W' : E → E := VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I x).symm W
  have hVW : (VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I x).symm (V + W) : E → E) = V' + W' :=
    VectorField.mpullback_add
  rw [mlieDerivFormK_def, mlieDerivFormK_def, mlieDerivFormK_def, hVW]
  exact lieDerivForm_add_left (φ.inChartAt x) hV hW

/-- Locality of `mlieDerivFormK`: if vector fields `V, W` and forms `φ, η` agree on a neighborhood
of `x`, then `mlieDerivFormK 𝕜 I V φ x = mlieDerivFormK 𝕜 I W η x`. -/
theorem mlieDerivFormK_congr_of_eventuallyEq
    {V W : (x : M) → TangentSpace I x} {φ η : RoughFormK 𝕜 I M F k} {x : M}
    (hV : ∀ᶠ y in 𝓝 x, V y = W y) (hφ : ∀ᶠ y in 𝓝 x, φ y = η y) :
    mlieDerivFormK 𝕜 I V φ x = mlieDerivFormK 𝕜 I W η x := by
  have ht := (continuousAt_extChartAt_symm (I := I) x).tendsto
  rw [extChartAt_to_inv] at ht
  have hφ_chart : φ.inChartAt x =ᶠ[𝓝 (extChartAt I x x)] η.inChartAt x := by
    filter_upwards [ht.eventually hφ] with z hz
    ext v
    simp only [RoughFormK.inChartAt_apply]
    rw [hz]
  let V' : E → E := VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V
  let W' : E → E := VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I x).symm W
  have hV_chart : V' =ᶠ[𝓝 (extChartAt I x x)] W' := by
    filter_upwards [ht.eventually hV] with z hz
    simp only [V', W', VectorField.mpullback_apply]
    rw [hz]
  have hφ_pt : φ.inChartAt x (extChartAt I x x) = η.inChartAt x (extChartAt I x x) :=
    hφ_chart.self_of_nhds
  have hV_pt : V' (extChartAt I x x) = W' (extChartAt I x x) := hV_chart.self_of_nhds
  change lieDerivForm V' (φ.inChartAt x) (extChartAt I x x) =
    lieDerivForm W' (η.inChartAt x) (extChartAt I x x)
  rw [lieDerivForm_def, lieDerivForm_def, hφ_chart.fderiv_eq, hV_chart.fderiv_eq, hV_pt, hφ_pt]

/-- On the model space `𝓘(𝕜, E)`, `mextDerivK` coincides with `extDeriv`. -/
theorem mextDerivK_modelSpace (φ : RoughFormK 𝕜 𝓘(𝕜, E) E F k) (x : E) :
    mextDerivK 𝕜 𝓘(𝕜, E) φ x = extDeriv (𝕜 := 𝕜) (E := E) (F := F) φ x := by
  rw [mextDerivK_def, RoughFormK.inChartAt_modelSpace]
  rfl

/-- On the model space `𝓘(𝕜, E)`, `mlieDerivFormK` coincides with `TauCeti.lieDerivForm`. -/
theorem mlieDerivFormK_modelSpace (V : (x : E) → TangentSpace 𝓘(𝕜, E) x)
    (φ : RoughFormK 𝕜 𝓘(𝕜, E) E F k) (x : E) :
    mlieDerivFormK 𝕜 𝓘(𝕜, E) V φ x = lieDerivForm (𝕜 := 𝕜) (E := E) (F := F) V φ x := by
  rw [mlieDerivFormK_def, RoughFormK.inChartAt_modelSpace]
  have hV : (VectorField.mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) (extChartAt 𝓘(𝕜, E) x).symm V : E → E) = V := by
    ext y
    simp [VectorField.mpullback_apply]
  rw [hV]
  rfl

end LinearityLocality

/-! ### Chart trivializations, regularity conversions, and chart invariance -/

section ChartBridge

variable {𝕜 E H M F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [IsManifold I 1 M] {k : ℕ}

private theorem inChartAt_eq_trivializationAt (φ : RoughFormK 𝕜 I M F k) (α : M) {z : E}
    (hz : z ∈ (extChartAt I α).target) :
    φ.inChartAt α z =
      (trivializationAt (E [⋀^Fin k]→L[𝕜] F)
        (fun x ↦ TangentSpace I x [⋀^Fin k]→L[𝕜] F) α
          ⟨(extChartAt I α).symm z, φ ((extChartAt I α).symm z)⟩).2 := by
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd]
  have hy : (extChartAt I α).symm z ∈ (chartAt H α).source := by
    simpa only [extChartAt_source] using (extChartAt I α).map_target hz
  rw [TangentBundle.symmL_trivializationAt hy, (extChartAt I α).right_inv hz]
  rfl

private theorem trivializationAt_snd_comp_eventuallyEq_inChartAt [I.Boundaryless]
    (φ : RoughFormK 𝕜 I M F k) (α : M) :
    (fun z ↦ (trivializationAt (E [⋀^Fin k]→L[𝕜] F)
      (fun x ↦ TangentSpace I x [⋀^Fin k]→L[𝕜] F) α
        ⟨(extChartAt I α).symm z, φ ((extChartAt I α).symm z)⟩).2) =ᶠ[𝓝 (extChartAt I α α)]
      φ.inChartAt α := by
  filter_upwards [extChartAt_target_mem_nhds (I := I) α] with z hz
  exact (inChartAt_eq_trivializationAt φ α hz).symm

/-- On a boundaryless manifold, a differential form differentiable as a bundle section at `x` has
differentiable chart expression at `extChartAt I x x`. -/
theorem RoughFormK.differentiableAt_inChartAt [I.Boundaryless]
    (φ : RoughFormK 𝕜 I M F k) {x : M}
    (hφ : MDifferentiableAt I (I.prod 𝓘(𝕜, E [⋀^Fin k]→L[𝕜] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[𝕜] F) y (φ y)) x) :
    DifferentiableAt 𝕜 (φ.inChartAt x) (extChartAt I x x) := by
  have hc := ((mdifferentiableAt_section (IB := I)
    (s := fun y ↦ (φ y : TangentSpace I y [⋀^Fin k]→L[𝕜] F))).mp hφ)
    |>.differentiableAt_comp_extChartAt_symm
  have heq := trivializationAt_snd_comp_eventuallyEq_inChartAt φ x
  exact hc.congr_of_eventuallyEq heq.symm

/-- On a boundaryless manifold, a `C^r` form at `x` has `C^r` chart expression at
`extChartAt I x x`, and conversely. -/
theorem RoughFormK.contDiffAt_inChartAt_iff [I.Boundaryless] {r : ℕ∞ω}
    (φ : RoughFormK 𝕜 I M F k) (x : M) :
    ContMDiffAt I (I.prod 𝓘(𝕜, E [⋀^Fin k]→L[𝕜] F)) r
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[𝕜] F) y (φ y)) x ↔
      ContDiffAt 𝕜 r (φ.inChartAt x) (extChartAt I x x) := by
  rw [contMDiffAt_section_iff (IB := I) (s := fun y ↦ (φ y : TangentSpace I y [⋀^Fin k]→L[𝕜] F)) x,
    TauCeti.contMDiffAt_iff_contDiffAt_comp_extChartAt_symm]
  have heq := trivializationAt_snd_comp_eventuallyEq_inChartAt φ x
  exact ⟨fun h ↦ h.congr_of_eventuallyEq heq.symm, fun h ↦ h.congr_of_eventuallyEq heq⟩

/-- A `C^r` form (`1 ≤ r`) has differentiable chart expression at every point. -/
theorem IsContMDiffFormK.differentiableAt_inChartAt [I.Boundaryless] {r : ℕ∞ω}
    (hr : 1 ≤ r) {φ : RoughFormK 𝕜 I M F k} (hφ : IsContMDiffFormK 𝕜 I M F r k φ) (x : M) :
    DifferentiableAt 𝕜 (φ.inChartAt x) (extChartAt I x x) :=
  φ.differentiableAt_inChartAt ((hφ x).mdifferentiableAt (ENat.one_le_iff_ne_zero_withTop.mp hr))

/-- Additivity of `mextDerivK` for bundle-differentiable forms. -/
theorem mextDerivK_add_of_mdifferentiableAt [I.Boundaryless]
    {φ₁ φ₂ : RoughFormK 𝕜 I M F k} {x : M}
    (hφ₁ : MDifferentiableAt I (I.prod 𝓘(𝕜, E [⋀^Fin k]→L[𝕜] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[𝕜] F) y (φ₁ y)) x)
    (hφ₂ : MDifferentiableAt I (I.prod 𝓘(𝕜, E [⋀^Fin k]→L[𝕜] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[𝕜] F) y (φ₂ y)) x) :
    mextDerivK 𝕜 I (φ₁ + φ₂) x = mextDerivK 𝕜 I φ₁ x + mextDerivK 𝕜 I φ₂ x :=
  mextDerivK_add (φ₁.differentiableAt_inChartAt hφ₁) (φ₂.differentiableAt_inChartAt hφ₂)

/-- Additivity of `mlieDerivFormK` in the form argument for bundle-differentiable forms. -/
theorem mlieDerivFormK_add_right_of_mdifferentiableAt [I.Boundaryless]
    (V : (x : M) → TangentSpace I x) {φ₁ φ₂ : RoughFormK 𝕜 I M F k} {x : M}
    (hφ₁ : MDifferentiableAt I (I.prod 𝓘(𝕜, E [⋀^Fin k]→L[𝕜] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[𝕜] F) y (φ₁ y)) x)
    (hφ₂ : MDifferentiableAt I (I.prod 𝓘(𝕜, E [⋀^Fin k]→L[𝕜] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[𝕜] F) y (φ₂ y)) x) :
    mlieDerivFormK 𝕜 I V (φ₁ + φ₂) x =
      mlieDerivFormK 𝕜 I V φ₁ x + mlieDerivFormK 𝕜 I V φ₂ x :=
  mlieDerivFormK_add_right V (φ₁.differentiableAt_inChartAt hφ₁)
    (φ₂.differentiableAt_inChartAt hφ₂)

omit [IsManifold I 1 M] in
private theorem mpullback_extChartAt_symm_eq_mpullbackWithin [I.Boundaryless]
    (V : (x : M) → TangentSpace I x) (x : M) :
    (VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V : E → E) =
      VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I) := by
  rw [I.range_eq_univ, VectorField.mpullbackWithin_univ]

private theorem differentiableAt_mpullback_extChartAt_symm [I.Boundaryless]
    {V : (x : M) → TangentSpace I x} {x : M}
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (V y : TangentBundle I M)) x) :
    DifferentiableAt 𝕜 (VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V : E → E)
      (extChartAt I x x) := by
  let V' : E → E := VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V
  have h := (hV.mdifferentiableWithinAt (s := univ))
    |>.differentiableWithinAt_mpullbackWithin_extChartAt_symm
  rw [preimage_univ, univ_inter, I.range_eq_univ, VectorField.mpullbackWithin_univ] at h
  have h' : DifferentiableWithinAt 𝕜 V' univ (extChartAt I x x) := by
    convert h
  exact differentiableWithinAt_univ.mp h'

private theorem inChartAt_interiorK_eventuallyEq [I.Boundaryless]
    (X : (x : M) → TangentSpace I x) (φ : RoughFormK 𝕜 I M F (k + 1)) (x : M) :
    RoughFormK.inChartAt (interiorK X φ) x =ᶠ[𝓝 (extChartAt I x x)] fun z ↦
      (φ.inChartAt x z).curryLeft
        (VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I x).symm X z) := by
  filter_upwards [extChartAt_target_mem_nhds (I := I) x] with z hz
  ext v
  let xz : E := VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I x).symm X z
  change RoughFormK.inChartAt (interiorK X φ) x z v = (φ.inChartAt x z).curryLeft xz v
  rw [ContinuousAlternatingMap.curryLeft_apply_apply, RoughFormK.inChartAt_apply,
    RoughFormK.inChartAt_apply, interiorK_apply]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero =>
    change X ((extChartAt I x).symm z) =
      (mfderivWithin 𝓘(𝕜, E) I (extChartAt I x).symm (range I) z) xz
    simp only [xz, VectorField.mpullback_apply]
    have hinv := (isInvertible_mfderivWithin_extChartAt_symm hz).self_apply_inverse
      (X ((extChartAt I x).symm z))
    rw [I.range_eq_univ, mfderivWithin_univ] at hinv ⊢
    exact hinv.symm
  | succ i => rfl

end ChartBridge

section ChartInvariance

variable {𝕜 E H M F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ}

omit [IsRCLikeNormedField 𝕜] [IsManifold I 2 M] in
private theorem continuousAt_extend_symm
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 2 M)
    {u : E} (hu : u ∈ (e.extend I).target) :
    ContinuousAt (e.extend I).symm u := by
  have hc := (contMDiffOn_extend_symm (I := I) (n := 2) he).continuousOn
  have hmem : u ∈ I '' e.target := by
    rw [I.image_eq, ← e.extend_target]
    exact hu
  have hopen : IsOpen (I '' e.target) := by
    rw [I.image_eq, ← e.extend_target]
    exact e.isOpen_extend_target
  exact hc.continuousAt (hopen.mem_nhds hmem)

omit [IsRCLikeNormedField 𝕜] [IsManifold I 2 M] in
private theorem inChart_eq_pullback_inChart
    (φ : RoughFormK 𝕜 I M F k) {e₁ e₂ : OpenPartialHomeomorph M H}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I 2 M) (he₂ : e₂ ∈ IsManifold.maximalAtlas I 2 M)
    {x : M} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) :
    φ.inChart e₁ =ᶠ[𝓝 (e₁.extend I x)] fun u ↦
      (φ.inChart e₂ ((e₂.extend I ∘ (e₁.extend I).symm) u)).compContinuousLinearMap
        (fderiv 𝕜 (e₂.extend I ∘ (e₁.extend I).symm) u) := by
  have hmem1 : e₁ ∈ IsManifold.maximalAtlas I 1 M :=
    StructureGroupoid.maximalAtlas_mono (contDiffGroupoid_le (by norm_num)) he₁
  have hmem2 : e₂ ∈ IsManifold.maximalAtlas I 1 M :=
    StructureGroupoid.maximalAtlas_mono (contDiffGroupoid_le (by norm_num)) he₂
  have hx₁' : e₁.extend I x ∈ (e₁.extend I).target :=
    (e₁.extend I).map_source (by simpa [e₁.extend_source] using hx₁)
  have htgt : (e₁.extend I).target ∈ 𝓝 (e₁.extend I x) :=
    e₁.isOpen_extend_target.mem_nhds hx₁'
  have hpre : (e₁.extend I).symm ⁻¹' e₂.source ∈ 𝓝 (e₁.extend I x) := by
    apply (continuousAt_extend_symm he₁ hx₁').preimage_mem_nhds
    rw [(e₁.extend I).left_inv (by simpa [e₁.extend_source] using hx₁)]
    exact e₂.open_source.mem_nhds hx₂
  filter_upwards [htgt, hpre] with u hu hu₂
  have hT_coord : ((e₂.extend I).symm ∘ (e₂.extend I ∘ (e₁.extend I).symm)) =ᶠ[𝓝 u]
      (e₁.extend I).symm := by
    have hu_pre : (e₁.extend I).symm ⁻¹' e₂.source ∈ 𝓝 u :=
      (continuousAt_extend_symm he₁ hu).preimage_mem_nhds (e₂.open_source.mem_nhds hu₂)
    filter_upwards [hu_pre] with w hw
    exact (e₂.extend I).left_inv (by simpa [e₂.extend_source] using hw)
  have hT_diff : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E) (e₂.extend I ∘ (e₁.extend I).symm) u := by
    have hinv : MDifferentiableAt 𝓘(𝕜, E) I (e₁.extend I).symm u := by
      have h := mdifferentiableWithinAt_extend_symm (I := I) hmem1 hu
      rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at h
    exact (e₂.mdifferentiableAt_extend hmem2 hu₂).comp u hinv
  have hinv2 :
      MDifferentiableAt 𝓘(𝕜, E) I (e₂.extend I).symm
        (e₂.extend I ((e₁.extend I).symm u)) := by
    have h := mdifferentiableWithinAt_extend_symm (I := I) hmem2
      ((e₂.extend I).map_source (by simpa [e₂.extend_source] using hu₂))
    rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at h
  have hcomp := mfderiv_comp u hinv2 hT_diff
  rw [hT_coord.mfderiv_eq] at hcomp
  have hleft : (e₂.extend I).symm (e₂.extend I ((e₁.extend I).symm u)) = (e₁.extend I).symm u :=
    (e₂.extend I).left_inv (by simpa [e₂.extend_source] using hu₂)
  have hcomp_v (w : E) :
      mfderiv 𝓘(𝕜, E) I (e₁.extend I).symm u w =
        mfderiv 𝓘(𝕜, E) I (e₂.extend I).symm ((e₂.extend I ∘ (e₁.extend I).symm) u)
          (fderiv 𝕜 (e₂.extend I ∘ (e₁.extend I).symm) u w) := by
    let w' : TangentSpace 𝓘(𝕜, E) u := w
    have hc := congrArg (fun L : TangentSpace 𝓘(𝕜, E) u →L[𝕜]
        TangentSpace I ((e₁.extend I).symm u) ↦ L w') hcomp
    have hmf : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (e₂.extend I ∘ (e₁.extend I).symm) u w' =
        fderiv 𝕜 (e₂.extend I ∘ (e₁.extend I).symm) u w := by
      rw [mfderiv_eq_fderiv]
      rfl
    change tangentSpaceCast I _ _ ((mfderiv 𝓘(𝕜, E) I (e₁.extend I).symm u) w') =
      (mfderiv 𝓘(𝕜, E) I (e₂.extend I).symm ((e₂.extend I ∘ (e₁.extend I).symm) u))
        ((mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (e₂.extend I ∘ (e₁.extend I).symm) u) w') at hc
    rw [hmf] at hc
    exact hc
  ext v
  simp only [RoughFormK.inChart_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_apply, I.range_eq_univ, mfderivWithin_univ]
  have hargs : (fun i ↦ mfderiv 𝓘(𝕜, E) I (e₁.extend I).symm u (v i)) =
      fun i ↦ mfderiv 𝓘(𝕜, E) I (e₂.extend I).symm (e₂.extend I ((e₁.extend I).symm u))
        ((fderiv 𝕜 (e₂.extend I ∘ (e₁.extend I).symm) u) (v i)) :=
    funext fun i ↦ hcomp_v (v i)
  rw [hargs]
  clear hcomp_v hargs
  generalize fderiv 𝕜 (e₂.extend I ∘ (e₁.extend I).symm) u = D
  rw [hleft]

omit [IsRCLikeNormedField 𝕜] [IsManifold I 2 M] in
private theorem contDiffAt_extend_comp_extend_symm
    {e₁ e₂ : OpenPartialHomeomorph M H}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I 2 M) (he₂ : e₂ ∈ IsManifold.maximalAtlas I 2 M)
    {x : M} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) :
    ContDiffAt 𝕜 2 (e₂.extend I ∘ (e₁.extend I).symm) (e₁.extend I x) := by
  have hmem : e₁.extend I x ∈ I '' e₁.target := by
    rw [I.image_eq, ← e₁.extend_target]
    exact (e₁.extend I).map_source (by simpa [e₁.extend_source] using hx₁)
  have hopen : IsOpen (I '' e₁.target) := by
    rw [I.image_eq, ← e₁.extend_target]
    exact e₁.isOpen_extend_target
  have hc1 : ContMDiffAt 𝓘(𝕜, E) I 2 (e₁.extend I).symm (e₁.extend I x) :=
    (contMDiffOn_extend_symm (I := I) (n := 2) he₁).contMDiffAt (hopen.mem_nhds hmem)
  have hc2 : ContMDiffAt I 𝓘(𝕜, E) 2 (e₂.extend I) ((e₁.extend I).symm (e₁.extend I x)) := by
    rw [(e₁.extend I).left_inv (by simpa [e₁.extend_source] using hx₁)]
    exact e₂.contMDiffAt_extend he₂ hx₂
  exact contMDiffAt_iff_contDiffAt.mp (hc2.comp _ hc1)

omit [IsRCLikeNormedField 𝕜] in
private theorem differentiableAt_pullback_chart
    {η : E → E [⋀^Fin k]→L[𝕜] F} {T : E → E} {z : E}
    (hη : DifferentiableAt 𝕜 η (T z)) (hT : ContDiffAt 𝕜 2 T z) :
    DifferentiableAt 𝕜 (fun u ↦ (η (T u)).compContinuousLinearMap (fderiv 𝕜 T u)) z := by
  have hT1 : DifferentiableAt 𝕜 T z := hT.differentiableAt (by norm_num)
  have hT2 : DifferentiableAt 𝕜 (fderiv 𝕜 T) z :=
    (hT.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact (((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := 𝕜) (E := E) (F := E) (G := F) (ι := Fin k) 1).contDiffAt.differentiableAt
    one_ne_zero).comp _ hT2).clm_apply (hη.comp _ hT1)

/-- **Chart invariance of `mextDerivK` (chart pullback form).** In any chart `e` of the `C^2`
maximal atlas containing `x`, reading `mextDerivK 𝕜 I φ` in `e` equals the flat exterior derivative
`extDeriv` of `φ` read in `e`. -/
theorem inChart_mextDerivK {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I 2 M) (φ : RoughFormK 𝕜 I M F k) {x : M}
    (hx : x ∈ e.source) :
    RoughFormK.inChart (mextDerivK 𝕜 I φ) e (e.extend I x) =
      extDeriv (φ.inChart e) (e.extend I x) := by
  let e₀ := chartAt H x
  have he₀ : e₀ ∈ IsManifold.maximalAtlas I 2 M := IsManifold.chart_mem_maximalAtlas x
  have hx₀ : x ∈ e₀.source := mem_chart_source H x
  let T := e.extend I ∘ (e₀.extend I).symm
  let S := e₀.extend I ∘ (e.extend I).symm
  have hT_cont : ContDiffAt 𝕜 2 T (e₀.extend I x) :=
    contDiffAt_extend_comp_extend_symm he₀ he hx₀ hx
  have hS_cont : ContDiffAt 𝕜 2 S (e.extend I x) :=
    contDiffAt_extend_comp_extend_symm he he₀ hx hx₀
  have hpull1 := inChart_eq_pullback_inChart φ he₀ he hx₀ hx
  have hpull2 := inChart_eq_pullback_inChart φ he he₀ hx hx₀
  have hTS : T (e₀.extend I x) = e.extend I x := by
    simp only [T, Function.comp_apply,
      (e₀.extend I).left_inv (by simpa [e₀.extend_source] using hx₀)]
  have hST : S (e.extend I x) = e₀.extend I x := by
    simp only [S, Function.comp_apply,
      (e.extend I).left_inv (by simpa [e.extend_source] using hx)]
  have hdiff_iff :
      DifferentiableAt 𝕜 (φ.inChartAt x) (e₀.extend I x) ↔
        DifferentiableAt 𝕜 (φ.inChart e) (e.extend I x) :=
    ⟨fun h ↦ (differentiableAt_pullback_chart (by rwa [hST]) hS_cont).congr_of_eventuallyEq
      (by simpa only [RoughFormK.inChartAt] using hpull2),
     fun h ↦ (differentiableAt_pullback_chart (by rwa [hTS]) hT_cont).congr_of_eventuallyEq
      (by simpa only [RoughFormK.inChartAt] using hpull1)⟩
  have hmem1 : e ∈ IsManifold.maximalAtlas I 1 M :=
    StructureGroupoid.maximalAtlas_mono (contDiffGroupoid_le (by norm_num)) he
  have hinv_comp :
      (fderiv 𝕜 T (e₀.extend I x)).comp
        (mfderivWithin 𝓘(𝕜, E) I (e.extend I).symm (range I) (e.extend I x)) =
        ContinuousLinearMap.id 𝕜 E := by
    have hT_mf : fderiv 𝕜 T (e₀.extend I x) = mfderiv I 𝓘(𝕜, E) (e.extend I) x := by
      have h1 : fderiv 𝕜 T (extChartAt I x x) = mvfderiv I (e.extend I) x :=
        (TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm (I := I)
          (f := e.extend I) (x := x)).symm
      ext v
      let v' : TangentSpace I x := v
      have hv := congrArg (fun L : TangentSpace I x →L[𝕜] E ↦ L v') h1
      rw [mvfderiv_apply_eq_mfderiv_apply] at hv
      exact hv
    have hcomp := mfderiv_extend_comp_mfderivWithin_extend_symm' hmem1
      (by simpa [e.extend_source] using hx)
    change (mfderiv I 𝓘(𝕜, E) (e.extend I) x).comp
      (mfderivWithin 𝓘(𝕜, E) I (e.extend I).symm (range I) (e.extend I x)) =
      ContinuousLinearMap.id 𝕜 E at hcomp
    rw [← hT_mf] at hcomp
    exact hcomp
  by_cases hd : DifferentiableAt 𝕜 (φ.inChart e) (e.extend I x)
  · have hflat := extDeriv_pullback (by rwa [hTS]) hT_cont (by simp)
    rw [← hpull1.extDeriv_eq, hTS] at hflat
    ext v
    rw [RoughFormK.inChart_apply, (e.extend I).left_inv (by simpa [e.extend_source] using hx)]
    change mextDerivK 𝕜 I φ x
      (fun i ↦ mfderivWithin 𝓘(𝕜, E) I (e.extend I).symm (range I) (e.extend I x) (v i)) = _
    rw [mextDerivK_def]
    have hflat_apply :
        (extDeriv (φ.inChart e₀) (e₀.extend I x))
          (fun i ↦ mfderivWithin 𝓘(𝕜, E) I (e.extend I).symm (range I) (e.extend I x) (v i)) =
          (extDeriv (φ.inChart e) (e.extend I x))
            (fun i ↦ (fderiv 𝕜 T (e₀.extend I x))
              (mfderivWithin 𝓘(𝕜, E) I (e.extend I).symm (range I) (e.extend I x) (v i))) := by
      rw [hflat]
      rfl
    refine hflat_apply.trans ?_
    congr 1
    funext i
    exact congrArg (fun L : E →L[𝕜] E ↦ L (v i)) hinv_comp
  · have hd₀ : ¬ DifferentiableAt 𝕜 (φ.inChartAt x) (e₀.extend I x) := by rwa [hdiff_iff]
    rw [extDeriv_zero_of_not_differentiableAt hd]
    ext v
    rw [RoughFormK.inChart_apply, (e.extend I).left_inv (by simpa [e.extend_source] using hx)]
    change mextDerivK 𝕜 I φ x _ = 0
    rw [mextDerivK_def, show extChartAt I x x = e₀.extend I x from rfl,
      extDeriv_zero_of_not_differentiableAt hd₀]
    rfl

/-- **Coordinate-independence of `mextDerivK`.** In any chart `e` of the `C^2` maximal atlas
containing `x`, `mextDerivK 𝕜 I φ x` is the pullback along `e.extend I` of the flat exterior
derivative `extDeriv` of `φ` read in `e`. -/
theorem mextDerivK_in_chart {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I 2 M) (φ : RoughFormK 𝕜 I M F k) {x : M}
    (hx : x ∈ e.source) :
    mextDerivK 𝕜 I φ x =
      (extDeriv (φ.inChart e) (e.extend I x)).compContinuousLinearMap
        (mfderiv I 𝓘(𝕜, E) (e.extend I) x : TangentSpace I x →L[𝕜] E) := by
  have h := inChart_mextDerivK he φ hx
  have hmem1 : e ∈ IsManifold.maximalAtlas I 1 M :=
    StructureGroupoid.maximalAtlas_mono (contDiffGroupoid_le (by norm_num)) he
  have hcomp :
      (mfderivWithin 𝓘(𝕜, E) I (e.extend I).symm (range I) (e.extend I x)).comp
        (mfderiv I 𝓘(𝕜, E) (e.extend I) x) = ContinuousLinearMap.id 𝕜 (TangentSpace I x) :=
    mfderivWithin_extend_symm_comp_mfderiv_extend' hmem1 hx
  let D : TangentSpace I x →L[𝕜] E := mfderiv I 𝓘(𝕜, E) (e.extend I) x
  change mextDerivK 𝕜 I φ x = (extDeriv (φ.inChart e) (e.extend I x)).compContinuousLinearMap D
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, ← h, RoughFormK.inChart_apply,
    (e.extend I).left_inv (by simpa [e.extend_source] using hx)]
  congr 1
  funext i
  exact (congrArg (fun L : TangentSpace I x →L[𝕜] TangentSpace I x ↦ L (v i)) hcomp).symm

end ChartInvariance

/-! ### Regularity of `IsContMDiffFormK`, Cartan's magic formula, and bracket formula -/

section Regularity

variable {𝕜 E H M F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ}

/-- A `C^r` form defines a `C^r` section of the alternating tangent bundle. -/
theorem IsContMDiffFormK.contMDiff [IsManifold I 1 M] {r : ℕ∞ω}
    {φ : RoughFormK 𝕜 I M F k} (hφ : IsContMDiffFormK 𝕜 I M F r k φ) :
    ContMDiff I (I.prod 𝓘(𝕜, E [⋀^Fin k]→L[𝕜] F)) r
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[𝕜] F) x (φ x)) :=
  hφ

/-- A `C^s` form is `C^r` for every `r ≤ s`. -/
theorem IsContMDiffFormK.of_le [IsManifold I 1 M] {r s : ℕ∞ω} (hrs : r ≤ s)
    {φ : RoughFormK 𝕜 I M F k} (hφ : IsContMDiffFormK 𝕜 I M F s k φ) :
    IsContMDiffFormK 𝕜 I M F r k φ :=
  hφ.contMDiff.of_le hrs

/-- The zero differential form is `C^r` for every order `r`. -/
theorem IsContMDiffFormK.zero [IsManifold I 1 M] (r : ℕ∞ω) :
    IsContMDiffFormK 𝕜 I M F r k (0 : RoughFormK 𝕜 I M F k) :=
  contMDiff_zeroSection 𝕜 (fun x ↦ TangentSpace I x [⋀^Fin k]→L[𝕜] F)

/-- Sums of `C^r` differential forms are `C^r`. -/
theorem IsContMDiffFormK.add [IsManifold I 1 M] {r : ℕ∞ω}
    {φ₁ φ₂ : RoughFormK 𝕜 I M F k}
    (hφ₁ : IsContMDiffFormK 𝕜 I M F r k φ₁) (hφ₂ : IsContMDiffFormK 𝕜 I M F r k φ₂) :
    IsContMDiffFormK 𝕜 I M F r k (φ₁ + φ₂) :=
  hφ₁.contMDiff.add_section hφ₂.contMDiff

/-- Scalar multiples of `C^r` differential forms are `C^r`. -/
theorem IsContMDiffFormK.smul [IsManifold I 1 M] {r : ℕ∞ω} (c : 𝕜)
    {φ : RoughFormK 𝕜 I M F k} (hφ : IsContMDiffFormK 𝕜 I M F r k φ) :
    IsContMDiffFormK 𝕜 I M F r k (c • φ) :=
  hφ.contMDiff.const_smul_section

/-- Over the model space `𝓘(𝕜, E)`, a rough form is `C^r` iff it is `C^r` as a map into
`E [⋀^Fin k]→L[𝕜] F`. -/
theorem isContMDiffFormK_modelSpace_iff {r : ℕ∞ω} {φ : RoughFormK 𝕜 𝓘(𝕜, E) E F k} :
    IsContMDiffFormK 𝕜 𝓘(𝕜, E) E F r k φ ↔
      ContDiff 𝕜 (E := E) (F := E [⋀^Fin k]→L[𝕜] F) r φ := by
  rw [isContMDiffFormK_def]
  refine ⟨fun h ↦ contDiff_iff_contDiffAt.mpr fun x ↦ ?_,
    fun h x ↦ (φ.contDiffAt_inChartAt_iff x).mpr ?_⟩
  · have hx := (φ.contDiffAt_inChartAt_iff x).mp (h x)
    rw [RoughFormK.inChartAt_modelSpace] at hx
    exact hx
  · rw [RoughFormK.inChartAt_modelSpace]
    exact h.contDiffAt

/-- The interior product of a `C^r` vector field and a `C^r` form is `C^r`. -/
theorem IsContMDiffFormK.interiorK [I.Boundaryless] [IsManifold I 1 M] {r : ℕ∞ω}
    {X : (x : M) → TangentSpace I x} {φ : RoughFormK 𝕜 I M F (k + 1)}
    (hφ : IsContMDiffFormK 𝕜 I M F r (k + 1) φ)
    (hX : ContMDiff I I.tangent r (fun y ↦ (X y : TangentBundle I M))) :
    IsContMDiffFormK 𝕜 I M F r k (interiorK X φ) := by
  intro x
  rw [RoughFormK.contDiffAt_inChartAt_iff]
  have hφc : ContDiffAt 𝕜 r (φ.inChartAt x) (extChartAt I x x) :=
    (φ.contDiffAt_inChartAt_iff x).mp (hφ x)
  let X' : E → E := VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I x).symm X
  have hXc : ContDiffAt 𝕜 r X' (extChartAt I x x) := by
    have hX' := (hX x).contMDiffWithinAt (s := univ)
      |>.contDiffWithinAt_mpullbackWithin_extChartAt_symm
    rw [preimage_univ, univ_inter, I.range_eq_univ, VectorField.mpullbackWithin_univ] at hX'
    have hX'' : ContDiffWithinAt 𝕜 r X' univ (extChartAt I x x) := by
      convert hX'
    exact contDiffWithinAt_univ.mp hX''
  have hL : ContDiffAt 𝕜 r (fun z ↦ (φ.inChartAt x z).curryLeft (X' z)) (extChartAt I x x) :=
    ((ContinuousAlternatingMap.curryLeftLI (𝕜 := 𝕜) (E := E) (F := F)
      (n := k)).toContinuousLinearMap.contDiff.contDiffAt.comp _ hφc).clm_apply hXc
  exact hL.congr_of_eventuallyEq (inChartAt_interiorK_eventuallyEq X φ x)

/-- The exterior derivative of a `C^(r + 1)` form on a `C^2` boundaryless manifold over
`[IsRCLikeNormedField 𝕜]` is `C^r`. -/
theorem IsContMDiffFormK.mextDerivK [IsRCLikeNormedField 𝕜] [I.Boundaryless] [IsManifold I 2 M]
    {r : ℕ∞ω} {φ : RoughFormK 𝕜 I M F k} (hφ : IsContMDiffFormK 𝕜 I M F (r + 1) k φ) :
    IsContMDiffFormK 𝕜 I M F r (k + 1) (DifferentialGeometry.mextDerivK 𝕜 I φ) := by
  intro x
  rw [RoughFormK.contDiffAt_inChartAt_iff]
  have hφc : ContDiffAt 𝕜 (r + 1) (φ.inChartAt x) (extChartAt I x x) :=
    (φ.contDiffAt_inChartAt_iff x).mp (hφ x)
  have hd : ContDiffAt 𝕜 r (extDeriv (𝕜 := 𝕜) (E := E) (φ.inChartAt x)) (extChartAt I x x) :=
    contDiffAt_extDeriv hφc le_rfl
  have heq : RoughFormK.inChartAt (DifferentialGeometry.mextDerivK 𝕜 I φ) x =ᶠ[𝓝 (extChartAt I x x)]
      extDeriv (𝕜 := 𝕜) (E := E) (φ.inChartAt x) := by
    filter_upwards [extChartAt_target_mem_nhds (I := I) x] with z hz
    have hmem : (extChartAt I x).symm z ∈ (chartAt H x).source := by
      simpa only [extChartAt_source] using (extChartAt I x).map_target hz
    have hinv := inChart_mextDerivK (e := chartAt H x) (IsManifold.chart_mem_maximalAtlas x) φ hmem
    simpa only [RoughFormK.inChartAt, show (chartAt H x).extend I = extChartAt I x from rfl,
      (extChartAt I x).right_inv hz] using hinv
  exact hd.congr_of_eventuallyEq heq

end Regularity

section CartanAndBracket

variable {𝕜 E H M F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ}

omit [IsManifold I 1 M] in
/-- **Cartan's magic formula in degree zero**: `L_V f = ι_V df` holds unconditionally. -/
theorem mlieDerivFormK_eq_interiorK_mextDerivK (V : (x : M) → TangentSpace I x)
    (φ : RoughFormK 𝕜 I M F 0) (x : M) :
    mlieDerivFormK 𝕜 I V φ x = interiorK V (mextDerivK 𝕜 I φ) x := by
  let V' : E → E := VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V
  change lieDerivForm V' (φ.inChartAt x) (extChartAt I x x) = _
  rw [lieDerivForm_eq_curryLeft_extDeriv]
  have hVx : V' (extChartAt I x x) = V x := by
    simp only [V', mpullback_extChartAt_symm_eq_mpullbackWithin]
    exact VectorField.mpullbackWithin_extChartAt_symm_self V x
  rw [hVx]
  rfl

/-- **Cartan's magic formula** at a point: when `φ` and `V` are differentiable at `x`,
`mlieDerivFormK 𝕜 I V φ x = interiorK V (mextDerivK 𝕜 I φ) x + mextDerivK 𝕜 I (interiorK V φ) x`. -/
theorem mlieDerivFormK_eq_interiorK_mextDerivK_add
    {V : (x : M) → TangentSpace I x} {φ : RoughFormK 𝕜 I M F (k + 1)} {x : M}
    (hφ : MDifferentiableAt I (I.prod 𝓘(𝕜, E [⋀^Fin (k + 1)]→L[𝕜] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[𝕜] F) y (φ y)) x)
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (V y : TangentBundle I M)) x) :
    mlieDerivFormK 𝕜 I V φ x =
      interiorK V (mextDerivK 𝕜 I φ) x + mextDerivK 𝕜 I (interiorK V φ) x := by
  let V' : E → E := VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V
  have hV' : DifferentiableAt 𝕜 V' (extChartAt I x x) :=
    differentiableAt_mpullback_extChartAt_symm hV
  change lieDerivForm V' (φ.inChartAt x) (extChartAt I x x) = _
  rw [lieDerivForm_eq_curryLeft_extDeriv_add (φ.differentiableAt_inChartAt hφ) hV']
  have hVx : V' (extChartAt I x x) = V x := by
    simp only [V', mpullback_extChartAt_symm_eq_mpullbackWithin]
    exact VectorField.mpullbackWithin_extChartAt_symm_self V x
  rw [hVx]
  congr 1
  exact (inChartAt_interiorK_eventuallyEq V φ x).symm.extDeriv_eq

/-- Global form of **Cartan's magic formula** for `C^1` forms and vector fields. -/
theorem mlieDerivFormK_eq_interiorK_mextDerivK_add_of_isContMDiff {r s : ℕ∞ω}
    (hr : 1 ≤ r) (hs : 1 ≤ s) {V : (x : M) → TangentSpace I x}
    {φ : RoughFormK 𝕜 I M F (k + 1)}
    (hφ : IsContMDiffFormK 𝕜 I M F r (k + 1) φ)
    (hV : ContMDiff I I.tangent s (fun y ↦ (V y : TangentBundle I M))) :
    mlieDerivFormK 𝕜 I V φ =
      interiorK V (mextDerivK 𝕜 I φ) + mextDerivK 𝕜 I (interiorK V φ) :=
  funext fun x ↦ mlieDerivFormK_eq_interiorK_mextDerivK_add
    ((hφ x).mdifferentiableAt (ENat.one_le_iff_ne_zero_withTop.mp hr))
    ((hV x).mdifferentiableAt (ENat.one_le_iff_ne_zero_withTop.mp hs))

/-- **The bracket formula** for `mlieDerivFormK`: evaluated on differentiable vector fields
`X₀, …, Xₖ₋₁`, the Lie derivative of a differentiable form is the derivative of `φ (X₀, …, Xₖ₋₁)`
along `V` minus the evaluations of `φ` with `Xᵢ` replaced by `[V, Xᵢ]`. -/
theorem mlieDerivFormK_apply_vectorField
    {V : (y : M) → TangentSpace I y} {φ : RoughFormK 𝕜 I M F k}
    {X : Fin k → (y : M) → TangentSpace I y} {x : M}
    (hφ : MDifferentiableAt I (I.prod 𝓘(𝕜, E [⋀^Fin k]→L[𝕜] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[𝕜] F) y (φ y)) x)
    (hX : ∀ i, MDifferentiableAt I I.tangent (fun y ↦ (X i y : TangentBundle I M)) x) :
    mlieDerivFormK 𝕜 I V φ x (X · x) =
      mvfderiv I (fun y ↦ φ y (X · y)) x (V x) -
        ∑ i, φ x (Function.update (X · x) i (mlieBracket I V (X i) x)) := by
  let V' : E → E := VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V
  let X' : Fin k → E → E := fun i ↦
    VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I x).symm (X i)
  have hφ' := φ.differentiableAt_inChartAt hφ
  have hX' : ∀ i, DifferentiableAt 𝕜 (X' i) (extChartAt I x x) :=
    fun i ↦ differentiableAt_mpullback_extChartAt_symm (hX i)
  have hXval : (X' · (extChartAt I x x)) = (X · x) := funext fun i ↦ by
    simp only [X', mpullback_extChartAt_symm_eq_mpullbackWithin]
    exact VectorField.mpullbackWithin_extChartAt_symm_self (X i) x
  have hVval : V' (extChartAt I x x) = V x := by
    simp only [V', mpullback_extChartAt_symm_eq_mpullbackWithin]
    exact VectorField.mpullbackWithin_extChartAt_symm_self V x
  have heval : (fun z ↦ φ.inChartAt x z (X' · z)) =ᶠ[𝓝 (extChartAt I x x)]
      (fun y ↦ φ y (X · y)) ∘ (extChartAt I x).symm := by
    filter_upwards [extChartAt_target_mem_nhds (I := I) x] with z hz
    rw [Function.comp_apply, RoughFormK.inChartAt_apply]
    congr 1
    funext i
    simp only [X', VectorField.mpullback_apply]
    have hinv := isInvertible_mfderivWithin_extChartAt_symm hz
    rw [I.range_eq_univ, mfderivWithin_univ] at hinv ⊢
    exact hinv.self_apply_inverse _
  have hfderiv : fderiv 𝕜 (fun z ↦ φ.inChartAt x z (X' · z)) (extChartAt I x x) (V x) =
      mvfderiv I (fun y ↦ φ y (X · y)) x (V x) := by
    rw [heval.fderiv_eq, ← TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]
    rfl
  have hbracket (i : Fin k) :
      lieBracket 𝕜 V' (X' i) (extChartAt I x x) = mlieBracket I V (X i) x := by
    let V'' : E → E :=
      VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I)
    let Xi'' : E → E :=
      VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm (X i) (range I)
    have hb : lieBracketWithin 𝕜 V'' Xi'' (range I) (extChartAt I x x) =
        mlieBracket I V (X i) x := by
      have h0 := VectorField.lieBracketWithin_mpullbackWithin_extChartAt_symm V (X i) univ x
      rw [preimage_univ, univ_inter, mlieBracketWithin_univ] at h0
      exact h0
    have hV'' : V' = V'' := mpullback_extChartAt_symm_eq_mpullbackWithin V x
    have hXi'' : X' i = Xi'' := mpullback_extChartAt_symm_eq_mpullbackWithin (X i) x
    rw [← lieBracketWithin_univ, ← I.range_eq_univ, hV'', hXi'']
    exact hb
  have hflat := lieDerivForm_apply_vectorField (V := V') X' hφ' hX'
  rw [hXval, hVval, hfderiv] at hflat
  change lieDerivForm V' (φ.inChartAt x) (extChartAt I x x) (X · x) = _
  refine hflat.trans ?_
  rw [RoughFormK.inChartAt_extChartAt_self]
  simp only [hbracket]
  rfl

end CartanAndBracket

section LieDerivRegularity

variable {𝕜 E H M F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ}

/-- The Lie derivative of a `C^(r + 1)` form along a `C^(r + 1)` vector field on a `C^2`
boundaryless manifold over `[IsRCLikeNormedField 𝕜]` is `C^r`. -/
theorem IsContMDiffFormK.mlieDerivFormK [IsRCLikeNormedField 𝕜] [IsManifold I 2 M]
    {r : ℕ∞ω} {V : (x : M) → TangentSpace I x} {φ : RoughFormK 𝕜 I M F k}
    (hφ : IsContMDiffFormK 𝕜 I M F (r + 1) k φ)
    (hV : ContMDiff I I.tangent (r + 1) (fun y ↦ (V y : TangentBundle I M))) :
    IsContMDiffFormK 𝕜 I M F r k (mlieDerivFormK 𝕜 I V φ) := by
  have hVr : ContMDiff I I.tangent r (fun y ↦ (V y : TangentBundle I M)) := hV.of_le le_self_add
  cases k with
  | zero =>
    rw [show DifferentialGeometry.mlieDerivFormK 𝕜 I V φ =
        DifferentialGeometry.interiorK V (DifferentialGeometry.mextDerivK 𝕜 I φ) from
      funext (mlieDerivFormK_eq_interiorK_mextDerivK V φ)]
    exact hφ.mextDerivK.interiorK hVr
  | succ k =>
    rw [mlieDerivFormK_eq_interiorK_mextDerivK_add_of_isContMDiff le_add_self le_add_self hφ hV]
    exact (hφ.mextDerivK.interiorK hVr).add (hφ.interiorK hV).mextDerivK

end LieDerivRegularity

/-! ### Top-degree form identities and semi-basic reduction -/

section TopDegree

section LinearAlgebra

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma exists_dual_eq_one [IsRCLikeNormedField 𝕜] {v : E} (hv : v ≠ 0) :
    ∃ θ : E →L[𝕜] 𝕜, θ v = 1 := by
  let hrclike : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  obtain ⟨g, _, hgv⟩ := exists_dual_vector 𝕜 v (norm_ne_zero_iff.mpr hv)
  have hnv : (‖v‖ : 𝕜) ≠ 0 := by
    rw [RCLike.ofReal_ne_zero]
    exact norm_ne_zero_iff.mpr hv
  refine ⟨((‖v‖ : 𝕜)⁻¹) • g, ?_⟩
  simp [hgv, inv_mul_cancel₀ hnv]

/-- In top degree `n = m + 1`, contraction `curryLeft · v` with a nonzero vector `v ≠ 0` is
injective on continuous alternating `(m + 1)`-forms. -/
theorem curryLeft_injective_of_finrank_eq [FiniteDimensional 𝕜 E] {m : ℕ}
    (hm : Module.finrank 𝕜 E = m + 1) {v : E} (hv : v ≠ 0) :
    Function.Injective (fun α : E [⋀^Fin (m + 1)]→L[𝕜] F ↦ α.curryLeft v) := by
  intro α β hαβ
  have hzero : (α - β).curryLeft v = 0 := by
    ext w
    have hw := DFunLike.congr_fun hαβ w
    simp only [ContinuousAlternatingMap.curryLeft_apply_apply] at hw
    simp [ContinuousAlternatingMap.sub_apply, hw]
  suffices h : α - β = 0 from sub_eq_zero.mp h
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (𝕜 ∙ v)
  have hdimK : Module.finrank 𝕜 K = m := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hK
    rw [finrank_span_singleton hv, hm] at hsum
    omega
  let bK : Module.Basis (Fin m) 𝕜 K := Module.finBasisOfFinrankEq 𝕜 K hdimK
  let f : Fin (m + 1) → E := Matrix.vecCons v (fun i ↦ (bK i : E))
  have hlin : LinearIndependent 𝕜 f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_succ] at hc
    have hc' : c 0 • v + ∑ j : Fin m, c j.succ • (bK j : E) = 0 := hc
    have h1 : c 0 • v ∈ 𝕜 ∙ v := Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    have h2 : ∑ j : Fin m, c j.succ • (bK j : E) ∈ K :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bK j).2
    have h12 : c 0 • v = -(∑ j : Fin m, c j.succ • (bK j : E)) := eq_neg_of_add_eq_zero_left hc'
    have hmem : c 0 • v ∈ (𝕜 ∙ v) ⊓ K := ⟨h1, h12 ▸ Submodule.neg_mem _ h2⟩
    rw [hK.inf_eq_bot, Submodule.mem_bot] at hmem
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hmem).resolve_right hv
    rw [hmem, zero_add] at hc'
    have hsum0 : ∑ j : Fin m, c j.succ • bK j = 0 := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using hc'
    have hcj : ∀ j : Fin m, c j.succ = 0 :=
      (Fintype.linearIndependent_iff.mp bK.linearIndependent) _ hsum0
    cases i using Fin.cases with
    | zero => exact hc0
    | succ j => exact hcj j
  let b : Module.Basis (Fin (m + 1)) 𝕜 E :=
    basisOfLinearIndependentOfCardEqFinrank hlin (by simp [hm])
  have hbf : (b : Fin (m + 1) → E) = f := coe_basisOfLinearIndependentOfCardEqFinrank hlin _
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply AlternatingMap.coe_multilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ ↦ b)
  intro g
  change (α - β) (fun j ↦ b (g j)) = 0
  by_cases hg : Function.Injective g
  · let σ : Equiv.Perm (Fin (m + 1)) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
    have hperm : (fun j ↦ b (g j)) = ⇑b ∘ ⇑σ := rfl
    rw [hperm]
    change (α - β).toAlternatingMap (⇑b ∘ ⇑σ) = 0
    rw [(α - β).toAlternatingMap.map_perm b σ]
    have h0 : (α - β) b = 0 := by
      rw [hbf]
      exact DFunLike.congr_fun hzero (fun i ↦ (bK i : E))
    change (Equiv.Perm.sign σ • ((α - β) b)) = 0
    simp [h0]
  · simp only [Function.Injective, not_forall] at hg
    obtain ⟨i, j, hij, hne⟩ := hg
    exact (α - β).map_eq_zero_of_eq _ (by simp [hij]) hne

/-- In positive degree `m + 1`, contraction `curryLeft · v` with `v ≠ 0` over
`[IsRCLikeNormedField 𝕜]` surjects onto `{ η : E [⋀^Fin (m + 1)]→L[𝕜] F | η.curryLeft v = 0 }`. -/
theorem curryLeft_surjective_of_ne_zero [IsRCLikeNormedField 𝕜] {m : ℕ} {v : E} (hv : v ≠ 0)
    {η : E [⋀^Fin (m + 1)]→L[𝕜] F} (hη : η.curryLeft v = 0) :
    ∃ α : E [⋀^Fin (m + 2)]→L[𝕜] F, α.curryLeft v = η := by
  obtain ⟨θ, hθv⟩ := exists_dual_eq_one (𝕜 := 𝕜) hv
  refine ⟨ContinuousAlternatingMap.alternatizeUncurryFin (θ.smulRight η), ?_⟩
  ext w
  rw [ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ]
  have hrem0 : (0 : Fin (m + 2)).removeNth (Matrix.vecCons v w) = w := rfl
  have h0 : (-1 : ℤ) ^ (0 : Fin (m + 2)).val • (θ.smulRight η) (Matrix.vecCons v w 0)
      ((0 : Fin (m + 2)).removeNth (Matrix.vecCons v w)) = η w := by
    rw [hrem0]
    simp [hθv]
  have htail : ∀ j : Fin (m + 1),
      (-1 : ℤ) ^ j.succ.val • (θ.smulRight η) (Matrix.vecCons v w j.succ)
        (j.succ.removeNth (Matrix.vecCons v w)) = 0 := fun j ↦ by
    have hrem : j.succ.removeNth (Matrix.vecCons v w) = Matrix.vecCons v (j.removeNth w) := by
      ext l
      cases l using Fin.cases with
      | zero => simp [Fin.removeNth]
      | succ l => simp [Fin.removeNth, Fin.succ_succAbove_succ]
    have hzero : η (j.succ.removeNth (Matrix.vecCons v w)) = 0 := by
      rw [hrem]
      exact DFunLike.congr_fun hη (j.removeNth w)
    simp [ContinuousLinearMap.smulRight_apply, hzero]
  rw [h0, Finset.sum_eq_zero fun j _ ↦ htail j, add_zero]

/-- In degree `1`, contraction `curryLeft · v` with `v ≠ 0` over `[IsRCLikeNormedField 𝕜]` is
surjective onto all `0`-forms. -/
theorem curryLeft_surjective_zero_of_ne_zero [IsRCLikeNormedField 𝕜] {v : E} (hv : v ≠ 0)
    (η : E [⋀^Fin 0]→L[𝕜] F) :
    ∃ α : E [⋀^Fin 1]→L[𝕜] F, α.curryLeft v = η := by
  obtain ⟨θ, hθv⟩ := exists_dual_eq_one (𝕜 := 𝕜) hv
  refine ⟨ContinuousAlternatingMap.ofSubsingleton 𝕜 E F 0 (θ.smulRight (η 0)), ?_⟩
  ext w
  rw [ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  simp [ContinuousLinearMap.smulRight_apply, hθv, Subsingleton.elim w 0]

end LinearAlgebra

section ManifoldTopForm

variable {𝕜 E H M F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **(a) Top-degree forms are closed.** When `Module.finrank 𝕜 E = n` (with
`[FiniteDimensional 𝕜 E]`), `mextDerivK` vanishes on every `n`-form. -/
theorem mextDerivK_eq_zero_of_top [FiniteDimensional 𝕜 E] {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) (φ : RoughFormK 𝕜 I M F n) :
    mextDerivK 𝕜 I φ = 0 := by
  funext x
  let α : E [⋀^Fin (n + 1)]→L[𝕜] F := mextDerivK 𝕜 I φ x
  exact ContinuousAlternatingMap.eq_zero_of_finrank_lt α (by
    rw [Fintype.card_fin, hn]
    exact Nat.lt_succ_self n)

/-- **(b) Top-form interior-product injectivity on tangent fibers.** If
`Module.finrank 𝕜 E = n + 1` and `V x ≠ 0`, `ContinuousAlternatingMap.curryLeft (E := E) · (V x)`
is injective on `(n + 1)`-forms at `x`. -/
theorem curryLeft_tangent_injective_of_finrank_eq [FiniteDimensional 𝕜 E] {n : ℕ}
    (hn : Module.finrank 𝕜 E = n + 1) {V : (y : M) → TangentSpace I y} {x : M} (hVx : V x ≠ 0) :
    Function.Injective
      (fun α : TangentSpace I x [⋀^Fin (n + 1)]→L[𝕜] F ↦
        ContinuousAlternatingMap.curryLeft (E := E) α (V x)) :=
  curryLeft_injective_of_finrank_eq (E := E) hn hVx

/-- **(c) Semi-basic reduction in degree `k + 1`.** If `φ` and `V` are differentiable at `x` and
`φ` is `V`-semi-basic near `x` (`interiorK V φ = 0` near `x`), then
`mlieDerivFormK 𝕜 I V φ x = interiorK V (mextDerivK 𝕜 I φ) x`. -/
theorem mlieDerivFormK_eq_interiorK_mextDerivK_of_semiBasic [I.Boundaryless] [IsManifold I 1 M]
    {k : ℕ} {V : (y : M) → TangentSpace I y} {φ : RoughFormK 𝕜 I M F (k + 1)} {x : M}
    (hφ : MDifferentiableAt I (I.prod 𝓘(𝕜, E [⋀^Fin (k + 1)]→L[𝕜] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[𝕜] F) y (φ y)) x)
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (V y : TangentBundle I M)) x)
    (hsemi : ∀ᶠ y in 𝓝 x, interiorK V φ y = 0) :
    mlieDerivFormK 𝕜 I V φ x = interiorK V (mextDerivK 𝕜 I φ) x := by
  have hd0 : mextDerivK 𝕜 I (interiorK V φ) x = 0 := by
    rw [mextDerivK_congr_of_eventuallyEq hsemi]
    exact congrFun mextDerivK_zero x
  rw [mlieDerivFormK_eq_interiorK_mextDerivK_add hφ hV, hd0, add_zero]

/-- **(c) Semi-basic invariance vs closedness.** When `Module.finrank 𝕜 E = m + 2`, `V x ≠ 0`, `φ`
and `V` are differentiable at `x`, and `φ` is a `V`-semi-basic `(m + 1)`-form near `x`,
`mlieDerivFormK 𝕜 I V φ x = 0` if and only if `mextDerivK 𝕜 I φ x = 0`. -/
theorem mlieDerivFormK_eq_zero_iff_mextDerivK_eq_zero_of_semiBasic
    [I.Boundaryless] [IsManifold I 1 M] [FiniteDimensional 𝕜 E] {m : ℕ}
    (hm : Module.finrank 𝕜 E = m + 2) {V : (y : M) → TangentSpace I y}
    {φ : RoughFormK 𝕜 I M F (m + 1)} {x : M}
    (hφ : MDifferentiableAt I (I.prod 𝓘(𝕜, E [⋀^Fin (m + 1)]→L[𝕜] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (m + 1)]→L[𝕜] F) y (φ y)) x)
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (V y : TangentBundle I M)) x)
    (hVx : V x ≠ 0) (hsemi : ∀ᶠ y in 𝓝 x, interiorK V φ y = 0) :
    mlieDerivFormK 𝕜 I V φ x = 0 ↔ mextDerivK 𝕜 I φ x = 0 := by
  rw [mlieDerivFormK_eq_interiorK_mextDerivK_of_semiBasic hφ hV hsemi, interiorK_def]
  have hinj := curryLeft_tangent_injective_of_finrank_eq (I := I) (F := F) hm hVx
  have hzero : ContinuousAlternatingMap.curryLeft (E := E) (0 : E [⋀^Fin (m + 2)]→L[𝕜] F)
      (V x) = 0 := by
    rw [ContinuousAlternatingMap.curryLeft_zero]
    rfl
  exact ⟨fun h ↦ hinj (h.trans hzero.symm), fun h ↦ by rw [h]; exact hzero⟩

/-- **(c) Degree-zero semi-basic case (`dim E = 1`).** When `Module.finrank 𝕜 E = 1` and `V x ≠ 0`,
a `0`-form `φ` satisfies `mlieDerivFormK 𝕜 I V φ x = 0 ↔ mextDerivK 𝕜 I φ x = 0`. -/
theorem mlieDerivFormK_eq_zero_iff_mextDerivK_eq_zero_dim_one
    [I.Boundaryless] [FiniteDimensional 𝕜 E] (hdim : Module.finrank 𝕜 E = 1)
    {V : (y : M) → TangentSpace I y} (φ : RoughFormK 𝕜 I M F 0) {x : M} (hVx : V x ≠ 0) :
    mlieDerivFormK 𝕜 I V φ x = 0 ↔ mextDerivK 𝕜 I φ x = 0 := by
  rw [mlieDerivFormK_eq_interiorK_mextDerivK, interiorK_def]
  have hinj := curryLeft_tangent_injective_of_finrank_eq (I := I) (F := F) hdim hVx
  have hzero : ContinuousAlternatingMap.curryLeft (E := E) (0 : E [⋀^Fin 1]→L[𝕜] F)
      (V x) = 0 := by
    rw [ContinuousAlternatingMap.curryLeft_zero]
    rfl
  exact ⟨fun h ↦ hinj (h.trans hzero.symm), fun h ↦ by rw [h]; exact hzero⟩

end ManifoldTopForm

end TopDegree

/-! ### Bridges to `TauCeti` real differential forms (`𝕜 = ℝ`) -/

section RealBridge

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- When `𝕜 = ℝ` on a boundaryless manifold, `mextDerivK` agrees with `TauCeti.mextDeriv`. -/
theorem mextDerivK_real_eq_mextDeriv (φ : RoughForm I M F k) (x : M) :
    mextDerivK ℝ I φ x = mextDeriv φ x := by
  have hin : RoughFormK.inChartAt (𝕜 := ℝ) φ x = RoughForm.inChartAt φ x := by
    ext z v
    rw [RoughFormK.inChartAt_apply, RoughForm.inChartAt_apply]
  rw [mextDerivK_def, mextDeriv_def, hin, I.range_eq_univ, extDerivWithin_univ]

/-- When `𝕜 = ℝ` on a boundaryless manifold, `mlieDerivFormK` agrees with
`TauCeti.mlieDerivForm`. -/
theorem mlieDerivFormK_real_eq_mlieDerivForm (V : (x : M) → TangentSpace I x)
    (φ : RoughForm I M F k) (x : M) :
    mlieDerivFormK ℝ I V φ x = mlieDerivForm V φ x := by
  have hin : RoughFormK.inChartAt (𝕜 := ℝ) φ x = RoughForm.inChartAt φ x := by
    ext z v
    rw [RoughFormK.inChartAt_apply, RoughForm.inChartAt_apply]
  let V' : E → E := VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V
  let W' : E → E := VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm V (range I)
  have hVW : V' = W' := by
    change (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V : E → E) =
      VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm V (range I)
    rw [I.range_eq_univ, VectorField.mpullbackWithin_univ]
  rw [mlieDerivFormK_def, mlieDerivForm_def]
  change lieDerivForm V' (RoughFormK.inChartAt (𝕜 := ℝ) φ x) (extChartAt I x x) =
    lieDerivFormWithin W' (RoughForm.inChartAt φ x) (range I) (extChartAt I x x)
  rw [I.range_eq_univ, lieDerivFormWithin_univ, hin, hVW]

omit [I.Boundaryless] in
/-- When `𝕜 = ℝ`, `IsContMDiffFormK` coincides with `TauCeti.IsSmoothForm`. -/
theorem isContMDiffFormK_real_iff_isSmoothForm [IsManifold I 1 M] (r : ℕ∞ω)
    (φ : RoughForm I M F k) :
    IsContMDiffFormK ℝ I M F r k φ ↔ IsSmoothForm I r φ := by
  rw [isContMDiffFormK_def, isSmoothForm_def]

end RealBridge

/-! ### Concrete witnesses on `EuclideanSpace ℝ (Fin 2)` and `Fin 2 → ℂ` -/

section Witnesses

/-- Underlying continuous linear map of the sample real `1`-form `x₀ dx₁`. -/
def realTwoPlaneCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ) :=
  (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).smulRight
    (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 2)) ℝ 0
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1))

/-- Sample real `1`-form `x₀ dx₁` on `EuclideanSpace ℝ (Fin 2)`. -/
def realTwoPlaneForm :
    RoughFormK ℝ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ 1 :=
  fun x ↦ realTwoPlaneCLM x

/-- Sample constant coordinate vector field `∂/∂x₀` on `EuclideanSpace ℝ (Fin 2)`. -/
def realTwoPlaneField :
    (x : EuclideanSpace ℝ (Fin 2)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
  fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)

/-- Concrete non-degenerate real `C^ω` witness on `EuclideanSpace ℝ (Fin 2)`: the `1`-form
`φ = x₀ dx₁` is semi-basic for `V = ∂/∂x₀`, satisfies `dφ(e₀, e₁) = 1 ≠ 0`,
`L_V φ = ι_V dφ = dx₁ ≠ 0`, and `d(dφ) = 0`. -/
theorem witness_euclideanSpace_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    IsContMDiffFormK ℝ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ ω 1
        realTwoPlaneForm ∧
      interiorK realTwoPlaneField realTwoPlaneForm = 0 ∧
      mextDerivK ℝ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) realTwoPlaneForm x
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] = 1 ∧
      mlieDerivFormK ℝ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) realTwoPlaneField realTwoPlaneForm x
        ![EuclideanSpace.single 1 1] = 1 ∧
      mextDerivK ℝ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (mextDerivK ℝ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) realTwoPlaneForm) = 0 := by
  have hsmooth : IsContMDiffFormK ℝ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      ℝ ω 1 realTwoPlaneForm :=
    isContMDiffFormK_modelSpace_iff.mpr realTwoPlaneCLM.contDiff
  have hsemi : interiorK realTwoPlaneField realTwoPlaneForm = 0 := by
    ext y v
    simp only [interiorK_apply, realTwoPlaneForm, realTwoPlaneCLM, realTwoPlaneField,
      ContinuousLinearMap.smulRight_apply, Pi.zero_apply]
    change (y 0) * ((EuclideanSpace.single (𝕜 := ℝ) 0 (1 : ℝ)) 1) = 0
    simp
  have hd : mextDerivK ℝ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) realTwoPlaneForm x
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] = 1 := by
    rw [mextDerivK_modelSpace]
    change extDeriv (E := EuclideanSpace ℝ (Fin 2)) realTwoPlaneCLM x
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] = 1
    rw [realTwoPlaneCLM.extDeriv_eq, ContinuousAlternatingMap.alternatizeUncurryFin_apply_pair]
    simp only [realTwoPlaneCLM, ContinuousLinearMap.smulRight_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
    change ((EuclideanSpace.single (𝕜 := ℝ) 0 (1 : ℝ) 0) *
      (EuclideanSpace.single (𝕜 := ℝ) 1 (1 : ℝ) 1)) -
      ((EuclideanSpace.single (𝕜 := ℝ) 1 (1 : ℝ) 0) *
        (EuclideanSpace.single (𝕜 := ℝ) 0 (1 : ℝ) 1)) = 1
    simp
  have hV : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).tangent
      (fun y ↦ (realTwoPlaneField y :
        TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))) x :=
    (contMDiff_vectorSpace_iff_contDiff (n := 1).mpr contDiff_const).mdifferentiableAt one_ne_zero
  have hL_val : mlieDerivFormK ℝ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      realTwoPlaneField realTwoPlaneForm x ![EuclideanSpace.single 1 1] = 1 := by
    rw [mlieDerivFormK_eq_interiorK_mextDerivK_of_semiBasic
      ((hsmooth x).mdifferentiableAt (by simp)) hV
      (Eventually.of_forall fun y ↦ congrFun hsemi y)]
    simpa [interiorK_apply, realTwoPlaneField] using hd
  have htop : mextDerivK ℝ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (mextDerivK ℝ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) realTwoPlaneForm) = 0 :=
    mextDerivK_eq_zero_of_top (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) _
  exact ⟨hsmooth, hsemi, hd, hL_val, htop⟩

/-- Underlying continuous linear map of the sample holomorphic `1`-form `z₀ dz₁`. -/
def complexTwoPlaneCLM :
    (Fin 2 → ℂ) →L[ℂ] ((Fin 2 → ℂ) [⋀^Fin 1]→L[ℂ] ℂ) :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).smulRight
    (ContinuousAlternatingMap.ofSubsingleton ℂ (Fin 2 → ℂ) ℂ 0
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1))

/-- Sample holomorphic `1`-form `z₀ dz₁` on `Fin 2 → ℂ`. -/
def complexTwoPlaneForm :
    RoughFormK ℂ 𝓘(ℂ, Fin 2 → ℂ) (Fin 2 → ℂ) ℂ 1 :=
  fun z ↦ complexTwoPlaneCLM z

/-- Sample holomorphic coordinate vector field `∂/∂z₀` on `Fin 2 → ℂ`. -/
def complexTwoPlaneField :
    (z : Fin 2 → ℂ) → TangentSpace 𝓘(ℂ, Fin 2 → ℂ) z :=
  fun _ ↦ Pi.single 0 (1 : ℂ)

/-- Concrete non-degenerate holomorphic `ℂ`-form witness on `Fin 2 → ℂ`: the holomorphic `1`-form
`φ = z₀ dz₁` is semi-basic for `V = ∂/∂z₀`, satisfies `dφ(e₀, e₁) = 1 ≠ 0`,
`L_V φ = ι_V dφ = dz₁ ≠ 0`, and `d(dφ) = 0`. -/
theorem witness_complex_fin_two (z : Fin 2 → ℂ) :
    IsContMDiffFormK ℂ 𝓘(ℂ, Fin 2 → ℂ) (Fin 2 → ℂ) ℂ ω 1 complexTwoPlaneForm ∧
      interiorK complexTwoPlaneField complexTwoPlaneForm = 0 ∧
      mextDerivK ℂ 𝓘(ℂ, Fin 2 → ℂ) complexTwoPlaneForm z
        ![Pi.single 0 1, Pi.single 1 1] = 1 ∧
      mlieDerivFormK ℂ 𝓘(ℂ, Fin 2 → ℂ) complexTwoPlaneField complexTwoPlaneForm z
        ![Pi.single 1 1] = 1 ∧
      mextDerivK ℂ 𝓘(ℂ, Fin 2 → ℂ)
        (mextDerivK ℂ 𝓘(ℂ, Fin 2 → ℂ) complexTwoPlaneForm) = 0 := by
  have hholo : IsContMDiffFormK ℂ 𝓘(ℂ, Fin 2 → ℂ) (Fin 2 → ℂ) ℂ ω 1 complexTwoPlaneForm :=
    isContMDiffFormK_modelSpace_iff.mpr complexTwoPlaneCLM.contDiff
  have hsemi : interiorK complexTwoPlaneField complexTwoPlaneForm = 0 := by
    ext w v
    simp only [interiorK_apply, complexTwoPlaneForm, complexTwoPlaneCLM, complexTwoPlaneField,
      ContinuousLinearMap.smulRight_apply, Pi.zero_apply]
    change (w 0) * ((Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) 1) = 0
    simp
  have hd : mextDerivK ℂ 𝓘(ℂ, Fin 2 → ℂ) complexTwoPlaneForm z
      ![Pi.single 0 1, Pi.single 1 1] = 1 := by
    rw [mextDerivK_modelSpace]
    change extDeriv (E := Fin 2 → ℂ) complexTwoPlaneCLM z ![Pi.single 0 1, Pi.single 1 1] = 1
    rw [complexTwoPlaneCLM.extDeriv_eq, ContinuousAlternatingMap.alternatizeUncurryFin_apply_pair]
    simp [complexTwoPlaneCLM]
  have hV : MDifferentiableAt 𝓘(ℂ, Fin 2 → ℂ) (𝓘(ℂ, Fin 2 → ℂ)).tangent
      (fun w ↦ (complexTwoPlaneField w : TangentBundle 𝓘(ℂ, Fin 2 → ℂ) (Fin 2 → ℂ))) z :=
    (contMDiff_vectorSpace_iff_contDiff (n := 1).mpr contDiff_const).mdifferentiableAt one_ne_zero
  have hL_val : mlieDerivFormK ℂ 𝓘(ℂ, Fin 2 → ℂ)
      complexTwoPlaneField complexTwoPlaneForm z ![Pi.single 1 1] = 1 := by
    rw [mlieDerivFormK_eq_interiorK_mextDerivK_of_semiBasic
      ((hholo z).mdifferentiableAt (by simp)) hV
      (Eventually.of_forall fun w ↦ congrFun hsemi w), interiorK_apply]
    exact hd
  have htop : mextDerivK ℂ 𝓘(ℂ, Fin 2 → ℂ)
      (mextDerivK ℂ 𝓘(ℂ, Fin 2 → ℂ) complexTwoPlaneForm) = 0 :=
    mextDerivK_eq_zero_of_top (Module.finrank_fin_fun ℂ) _
  exact ⟨hholo, hsemi, hd, hL_val, htop⟩

end Witnesses

end DifferentialGeometry

