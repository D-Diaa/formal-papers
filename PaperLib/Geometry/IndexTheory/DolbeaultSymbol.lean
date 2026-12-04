/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.DolbeaultAlgebra
public import PaperLib.Analysis.Pseudodifferential.SobolevCalculus.Elliptic
public import TauCeti.Analysis.Pseudodifferential.DifferentialSymbol
public import TauCeti.Analysis.Pseudodifferential.Symbol.Frequency
public import TauCeti.Analysis.Calculus.CoordinateDeriv
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Model Dolbeault Clifford Algebra, Differential Symbols, and Divergence-Form Ellipticity

Builds the Euclidean/Hilbert-space layer for local elliptic analysis of the Dolbeault Laplacian:
model `(0, q)`-form Clifford algebra (`modelWedge`, `modelInterior`), `IsPosDefHermitian`,
second-order classical differential symbols (`coordFreqSymbol`, `secondOrderSymbol`),
divergence-form operators (`divFormOp`, `divFormSymbol`), and the metric-weighted model Dolbeault
Laplacians (`modelLaplacianOpZero`, `modelLaplacianOpSucc`, `modelLaplacianSymbolZero`,
`modelLaplacianSymbolSucc`) with ellipticity and flat-metric reduction to `-½ ∑_j ∂_j²`.
-/

public section

noncomputable section

open scoped InnerProductSpace ContDiff SchwartzMap
open MeasureTheory

namespace TauCeti

/-! ### Model `(0, q)`-form Clifford algebra -/

section ModelClifford

private theorem wedgeZeroOne_add_u {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {J : V →L[ℝ] V} {k : ℕ} (u₁ u₂ : V) (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    wedgeZeroOne J (u₁ + u₂) α = wedgeZeroOne J u₁ α + wedgeZeroOne J u₂ α := by
  ext v
  simp only [wedgeZeroOne_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
    wedgeLeftC_apply, map_add, inner_add_left, Complex.ofReal_add, smul_eq_mul]
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  ring

private theorem wedgeZeroOne_smul_u {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {J : V →L[ℝ] V} {k : ℕ} (r : ℝ) (u : V)
    (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    wedgeZeroOne J (r • u) α = (r : ℂ) • wedgeZeroOne J u α := by
  ext v
  simp only [wedgeZeroOne_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sub_apply, wedgeLeftC_apply, map_smul, real_inner_smul_left,
    Complex.ofReal_mul, smul_eq_mul]
  have h1 : ∀ i : Fin (k + 1),
      (-1 : ℂ) ^ (i : ℕ) * ((r : ℂ) * (⟪u, v i⟫_ℝ : ℂ)) * α (Fin.removeNth i v) =
        (r : ℂ) * ((-1 : ℂ) ^ (i : ℕ) * (⟪u, v i⟫_ℝ : ℂ) * α (Fin.removeNth i v)) := fun i ↦ by
    ring
  have h2 : ∀ i : Fin (k + 1),
      (-1 : ℂ) ^ (i : ℕ) * ((r : ℂ) * (⟪J u, v i⟫_ℝ : ℂ)) * α (Fin.removeNth i v) =
        (r : ℂ) * ((-1 : ℂ) ^ (i : ℕ) * (⟪J u, v i⟫_ℝ : ℂ) * α (Fin.removeNth i v)) := fun i ↦ by
    ring
  simp only [h1, h2, ← Finset.mul_sum]
  ring

private theorem interiorZeroOne_add_u {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {J : V →L[ℝ] V} {k : ℕ} (u₁ u₂ : V) (α : V [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    interiorZeroOne J (u₁ + u₂) α = interiorZeroOne J u₁ α + interiorZeroOne J u₂ α := by
  ext v
  simp only [interiorZeroOne_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, interiorLeftC_apply, map_add, smul_eq_mul]
  have h1 : α (Fin.cons (u₁ + u₂) v) = α (Fin.cons u₁ v) + α (Fin.cons u₂ v) := by
    simpa [Function.update_self] using α.map_update_add (Fin.cons u₁ v) 0 u₁ u₂
  have h2 : α (Fin.cons (J u₁ + J u₂) v) = α (Fin.cons (J u₁) v) + α (Fin.cons (J u₂) v) := by
    simpa [Function.update_self] using α.map_update_add (Fin.cons (J u₁) v) 0 (J u₁) (J u₂)
  rw [h1, h2]
  ring

private theorem interiorZeroOne_smul_u {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {J : V →L[ℝ] V} {k : ℕ} (r : ℝ) (u : V) (α : V [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    interiorZeroOne J (r • u) α = (r : ℂ) • interiorZeroOne J u α := by
  ext v
  simp only [interiorZeroOne_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, interiorLeftC_apply, map_smul, smul_eq_mul]
  have h1 : α (Fin.cons (r • u) v) = (r : ℂ) * α (Fin.cons u v) := by
    simpa [Function.update_self, Complex.real_smul] using α.map_update_smul (Fin.cons u v) 0 r u
  have h2 : α (Fin.cons (r • J u) v) = (r : ℂ) * α (Fin.cons (J u) v) := by
    simpa [Function.update_self, Complex.real_smul] using
      α.map_update_smul (Fin.cons (J u) v) 0 r (J u)
  rw [h1, h2]
  ring

/-- The `(0, 1)` exterior multiplication operator on the model `(0, q)`-form Hilbert space. -/
def modelWedge (n q : ℕ) (v : CoordinateSpace (2 * n)) :
    ↥(zeroQSubmodule n q) →L[ℂ] ↥(zeroQSubmodule n (q + 1)) :=
  ((formToZeroQ n (q + 1)).comp
    ((wedgeZeroOne (stdComplexStruct n) v).comp (zeroQToForm n q))).toContinuousLinearMap

/-- The `(0, 1)` interior contraction operator on the model `(0, q + 1)`-form Hilbert space. -/
def modelInterior (n q : ℕ) (v : CoordinateSpace (2 * n)) :
    ↥(zeroQSubmodule n (q + 1)) →L[ℂ] ↥(zeroQSubmodule n q) :=
  ((formToZeroQ n q).comp
    ((interiorZeroOne (stdComplexStruct n) v).comp (zeroQToForm n (q + 1)))).toContinuousLinearMap

theorem zeroQToForm_modelWedge (n q : ℕ) (v : CoordinateSpace (2 * n))
    (x : ↥(zeroQSubmodule n q)) :
    zeroQToForm n (q + 1) (modelWedge n q v x) =
      wedgeZeroOne (stdComplexStruct n) v (zeroQToForm n q x) := by
  have htype := isOfType_wedgeZeroOne (stdComplexStruct_sq n) (stdComplexStruct_inner n)
    (zeroQToForm_isOfType n q x) v
  simp only [modelWedge, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    zeroQToForm_formToZeroQ]
  exact htype.typeProjection_self

theorem zeroQToForm_modelInterior (n q : ℕ) (v : CoordinateSpace (2 * n))
    (y : ↥(zeroQSubmodule n (q + 1))) :
    zeroQToForm n q (modelInterior n q v y) =
      interiorZeroOne (stdComplexStruct n) v (zeroQToForm n (q + 1) y) := by
  have htype := isOfType_interiorZeroOne (stdComplexStruct_sq n) (stdComplexStruct_inner n)
    (zeroQToForm_isOfType n (q + 1) y) v
  simp only [modelInterior, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    zeroQToForm_formToZeroQ]
  exact htype.typeProjection_self

private theorem zeroQToForm_injective (n q : ℕ) : Function.Injective (zeroQToForm n q) :=
  Function.LeftInverse.injective (formToZeroQ_zeroQToForm n q)

theorem modelWedge_add (n q : ℕ) (u v : CoordinateSpace (2 * n)) :
    modelWedge n q (u + v) = modelWedge n q u + modelWedge n q v := by
  refine ContinuousLinearMap.ext fun x ↦ zeroQToForm_injective n (q + 1) ?_
  simp only [add_apply, map_add, zeroQToForm_modelWedge, wedgeZeroOne_add_u]

theorem modelWedge_smul (n q : ℕ) (r : ℝ) (v : CoordinateSpace (2 * n)) :
    modelWedge n q (r • v) = (r : ℂ) • modelWedge n q v := by
  refine ContinuousLinearMap.ext fun x ↦ zeroQToForm_injective n (q + 1) ?_
  simp only [smul_apply, map_smul, zeroQToForm_modelWedge, wedgeZeroOne_smul_u]

theorem modelWedge_zero (n q : ℕ) : modelWedge n q 0 = 0 := by
  simpa using modelWedge_smul n q 0 0

theorem modelWedge_sum {ι : Type*} (n q : ℕ) (s : Finset ι) (v : ι → CoordinateSpace (2 * n)) :
    modelWedge n q (∑ i ∈ s, v i) = ∑ i ∈ s, modelWedge n q (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [modelWedge_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, modelWedge_add, ih]

theorem modelWedge_eq_sum_single (n q : ℕ) (ξ : CoordinateSpace (2 * n)) :
    modelWedge n q ξ =
      ∑ j : Fin (2 * n), (ξ j : ℂ) • modelWedge n q (EuclideanSpace.single j 1) := by
  have hξ : ξ = ∑ j : Fin (2 * n), ξ j • EuclideanSpace.single j (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin (2 * n)) ℝ).sum_repr ξ).symm
  conv_lhs => rw [hξ, modelWedge_sum]
  exact Finset.sum_congr rfl fun j _ ↦ modelWedge_smul n q (ξ j) _

theorem modelInterior_add (n q : ℕ) (u v : CoordinateSpace (2 * n)) :
    modelInterior n q (u + v) = modelInterior n q u + modelInterior n q v := by
  refine ContinuousLinearMap.ext fun y ↦ zeroQToForm_injective n q ?_
  simp only [add_apply, map_add, zeroQToForm_modelInterior, interiorZeroOne_add_u]

theorem modelInterior_smul (n q : ℕ) (r : ℝ) (v : CoordinateSpace (2 * n)) :
    modelInterior n q (r • v) = (r : ℂ) • modelInterior n q v := by
  refine ContinuousLinearMap.ext fun y ↦ zeroQToForm_injective n q ?_
  simp only [smul_apply, map_smul, zeroQToForm_modelInterior, interiorZeroOne_smul_u]

theorem modelInterior_zero (n q : ℕ) : modelInterior n q 0 = 0 := by
  simpa using modelInterior_smul n q 0 0

theorem modelInterior_sum {ι : Type*} (n q : ℕ) (s : Finset ι)
    (v : ι → CoordinateSpace (2 * n)) :
    modelInterior n q (∑ i ∈ s, v i) = ∑ i ∈ s, modelInterior n q (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [modelInterior_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, modelInterior_add, ih]

theorem modelInterior_eq_sum_single (n q : ℕ) (ξ : CoordinateSpace (2 * n)) :
    modelInterior n q ξ =
      ∑ j : Fin (2 * n), (ξ j : ℂ) • modelInterior n q (EuclideanSpace.single j 1) := by
  have hξ : ξ = ∑ j : Fin (2 * n), ξ j • EuclideanSpace.single j (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin (2 * n)) ℝ).sum_repr ξ).symm
  conv_lhs => rw [hξ, modelInterior_sum]
  exact Finset.sum_congr rfl fun j _ ↦ modelInterior_smul n q (ξ j) _

theorem inner_modelWedge (n q : ℕ) (v : CoordinateSpace (2 * n))
    (x : ↥(zeroQSubmodule n q)) (y : ↥(zeroQSubmodule n (q + 1))) :
    ⟪modelWedge n q v x, y⟫_ℂ = ⟪x, modelInterior n q v y⟫_ℂ := by
  rw [inner_zeroQ, inner_zeroQ, zeroQToForm_modelWedge, zeroQToForm_modelInterior]
  exact hermitianFormInner_wedgeZeroOne (stdComplexStruct n) v (zeroQToForm n q x)
    (zeroQToForm n (q + 1) y)

@[simp]
theorem adjoint_modelWedge (n q : ℕ) (v : CoordinateSpace (2 * n)) :
    ContinuousLinearMap.adjoint (modelWedge n q v) = modelInterior n q v := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_modelWedge]

@[simp]
theorem adjoint_modelInterior (n q : ℕ) (v : CoordinateSpace (2 * n)) :
    ContinuousLinearMap.adjoint (modelInterior n q v) = modelWedge n q v := by
  rw [← adjoint_modelWedge, ContinuousLinearMap.adjoint_adjoint]

theorem modelInterior_modelWedge_zero_polarized (n : ℕ) (u v : CoordinateSpace (2 * n)) :
    (modelInterior n 0 v).comp (modelWedge n 0 u) +
      (modelInterior n 0 u).comp (modelWedge n 0 v) =
      (⟪u, v⟫_ℝ : ℂ) • ContinuousLinearMap.id ℂ ↥(zeroQSubmodule n 0) := by
  refine ContinuousLinearMap.ext fun x ↦ zeroQToForm_injective n 0 ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_add, map_smul, zeroQToForm_modelInterior, zeroQToForm_modelWedge]
  exact interiorZeroOne_wedgeZeroOne_zero_polarized (stdComplexStruct_sq n)
    (stdComplexStruct_inner n) u v (zeroQToForm n 0 x)

theorem modelInterior_modelWedge_zero (n : ℕ) (v : CoordinateSpace (2 * n)) :
    (modelInterior n 0 v).comp (modelWedge n 0 v) =
      (((2 : ℝ)⁻¹ * ‖v‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ↥(zeroQSubmodule n 0) := by
  refine ContinuousLinearMap.ext fun x ↦ zeroQToForm_injective n 0 ?_
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul,
    zeroQToForm_modelInterior, zeroQToForm_modelWedge]
  exact interiorZeroOne_wedgeZeroOne_zero (stdComplexStruct_sq n) (stdComplexStruct_inner n) v
    (zeroQToForm n 0 x)

theorem modelWedge_modelInterior_add_polarized (n q : ℕ) (u v : CoordinateSpace (2 * n)) :
    ((modelWedge n q u).comp (modelInterior n q v) +
        (modelInterior n (q + 1) v).comp (modelWedge n (q + 1) u)) +
      ((modelWedge n q v).comp (modelInterior n q u) +
        (modelInterior n (q + 1) u).comp (modelWedge n (q + 1) v)) =
      (⟪u, v⟫_ℝ : ℂ) • ContinuousLinearMap.id ℂ ↥(zeroQSubmodule n (q + 1)) := by
  refine ContinuousLinearMap.ext fun x ↦ zeroQToForm_injective n (q + 1) ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_add, map_smul, zeroQToForm_modelWedge, zeroQToForm_modelInterior]
  exact wedgeZeroOne_interiorZeroOne_polarized (stdComplexStruct_sq n) (stdComplexStruct_inner n)
    u v (zeroQToForm n (q + 1) x)

theorem modelWedge_modelInterior_add (n q : ℕ) (v : CoordinateSpace (2 * n)) :
    (modelWedge n q v).comp (modelInterior n q v) +
      (modelInterior n (q + 1) v).comp (modelWedge n (q + 1) v) =
      (((2 : ℝ)⁻¹ * ‖v‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ↥(zeroQSubmodule n (q + 1)) := by
  refine ContinuousLinearMap.ext fun x ↦ zeroQToForm_injective n (q + 1) ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_add, map_smul, zeroQToForm_modelWedge, zeroQToForm_modelInterior]
  exact wedgeZeroOne_interiorZeroOne_add (stdComplexStruct_sq n) (stdComplexStruct_inner n) v
    (zeroQToForm n (q + 1) x)

end ModelClifford

/-! ### Positive-definite Hermitian operators and metric-weighted ellipticity -/

section PosDefMetric

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- A self-adjoint, strictly positive-definite complex linear operator on a finite-dimensional
complex Hilbert space. -/
def IsPosDefHermitian (H : V →L[ℂ] V) : Prop :=
  IsSelfAdjoint H ∧ ∀ v : V, v ≠ 0 → 0 < (⟪v, H v⟫_ℂ).re

theorem isPosDefHermitian_iff {H : V →L[ℂ] V} :
    IsPosDefHermitian H ↔ IsSelfAdjoint H ∧ ∀ v : V, v ≠ 0 → 0 < (⟪v, H v⟫_ℂ).re := Iff.rfl

theorem IsPosDefHermitian.selfAdjoint {H : V →L[ℂ] V} (hH : IsPosDefHermitian H) :
    IsSelfAdjoint H := hH.1
theorem IsPosDefHermitian.adjoint_eq {H : V →L[ℂ] V} (hH : IsPosDefHermitian H) :
    ContinuousLinearMap.adjoint H = H := hH.1
theorem IsPosDefHermitian.inner_pos {H : V →L[ℂ] V} (hH : IsPosDefHermitian H)
    {v : V} (hv : v ≠ 0) : 0 < (⟪v, H v⟫_ℂ).re := hH.2 v hv
theorem IsPosDefHermitian.inner_nonneg {H : V →L[ℂ] V} (hH : IsPosDefHermitian H) (v : V) :
    0 ≤ (⟪v, H v⟫_ℂ).re := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (hH.2 v hv).le
theorem IsPosDefHermitian.inner_eq_left {H : V →L[ℂ] V} (hH : IsPosDefHermitian H) (u v : V) :
    ⟪H u, v⟫_ℂ = ⟪u, H v⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, hH.adjoint_eq]

theorem IsPosDefHermitian.id : IsPosDefHermitian (ContinuousLinearMap.id ℂ V) :=
  ⟨ContinuousLinearMap.adjoint_id, fun v hv ↦ by
    rw [ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K]
    norm_cast
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)⟩

theorem IsPosDefHermitian.injective {H : V →L[ℂ] V} (hH : IsPosDefHermitian H) :
    Function.Injective H := by
  intro u v huv
  by_contra hne
  have h0 : H (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have hpos := hH.2 (u - v) (sub_ne_zero.mpr hne)
  simp [h0] at hpos

theorem IsPosDefHermitian.isInvertible {H : V →L[ℂ] V} (hH : IsPosDefHermitian H) :
    H.IsInvertible := by
  have hbij : Function.Bijective H.toLinearMap :=
    ⟨hH.injective, LinearMap.injective_iff_surjective.mp hH.injective⟩
  exact ⟨(LinearEquiv.ofBijective H.toLinearMap hbij).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ ↦ rfl⟩

theorem IsPosDefHermitian.inverse {H : V →L[ℂ] V} (hH : IsPosDefHermitian H) :
    IsPosDefHermitian H.inverse := by
  have hinv := hH.isInvertible
  have hsa : IsSelfAdjoint H.inverse := by
    change ContinuousLinearMap.adjoint H.inverse = H.inverse
    refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    calc ⟪H.inverse u, v⟫_ℂ
        = ⟪H.inverse u, H (H.inverse v)⟫_ℂ := by rw [hinv.self_apply_inverse]
      _ = ⟪H (H.inverse u), H.inverse v⟫_ℂ := (hH.inner_eq_left _ _).symm
      _ = ⟪u, H.inverse v⟫_ℂ := by rw [hinv.self_apply_inverse]
  refine ⟨hsa, fun v hv ↦ ?_⟩
  have hw : H.inverse v ≠ 0 := fun h0 ↦
    hv (by rw [← hinv.self_apply_inverse v, h0, map_zero])
  have heq : (⟪H.inverse v, H (H.inverse v)⟫_ℂ).re = (⟪v, H.inverse v⟫_ℂ).re := by
    calc (⟪H.inverse v, H (H.inverse v)⟫_ℂ).re
        = ((starRingEnd ℂ) ⟪H (H.inverse v), H.inverse v⟫_ℂ).re := by rw [inner_conj_symm]
      _ = (⟪H (H.inverse v), H.inverse v⟫_ℂ).re := Complex.conj_re _
      _ = (⟪v, H.inverse v⟫_ℂ).re := by rw [hinv.self_apply_inverse]
  rw [← heq]
  exact hH.2 (H.inverse v) hw

theorem IsPosDefHermitian.add {H₁ H₂ : V →L[ℂ] V} (h₁ : IsPosDefHermitian H₁)
    (h₂ : IsPosDefHermitian H₂) : IsPosDefHermitian (H₁ + H₂) :=
  ⟨h₁.1.add h₂.1, fun v hv ↦ by
    simpa [inner_add_right] using add_pos (h₁.2 v hv) (h₂.2 v hv)⟩

theorem IsPosDefHermitian.smul_real {r : ℝ} (hr : 0 < r) {H : V →L[ℂ] V}
    (hH : IsPosDefHermitian H) : IsPosDefHermitian ((r : ℂ) • H) := by
  refine ⟨?_, fun v hv ↦ ?_⟩
  · change ContinuousLinearMap.adjoint ((r : ℂ) • H) = (r : ℂ) • H
    rw [map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal, hH.adjoint_eq]
  · simp only [smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hr (hH.2 v hv)

/-- Convex blend `t • H₁ + (1 - t) • H₂` is positive-definite Hermitian whenever `0 ≤ t ≤ 1`,
`H₂` is positive-definite Hermitian, and `H₁` is positive-definite Hermitian whenever `t ≠ 0`. -/
theorem IsPosDefHermitian.convexBlend {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {H₁ H₂ : V →L[ℂ] V} (h₁ : t ≠ 0 → IsPosDefHermitian H₁) (h₂ : IsPosDefHermitian H₂) :
    IsPosDefHermitian ((t : ℂ) • H₁ + ((1 - t : ℝ) : ℂ) • H₂) := by
  rcases eq_or_lt_of_le ht0 with rfl | htp
  · simpa using h₂
  · rcases eq_or_lt_of_le ht1 with rfl | htlt
    · simpa using h₁ (ne_of_gt htp)
    · exact (h₁ (ne_of_gt htp)).smul_real htp |>.add (h₂.smul_real (sub_pos.mpr htlt))

theorem isSelfAdjoint_comp_adjoint_left {H : W →L[ℂ] W} (hH : IsSelfAdjoint H) (A : V →L[ℂ] W) :
    IsSelfAdjoint ((ContinuousLinearMap.adjoint A).comp (H.comp A)) := by
  have hH' : ContinuousLinearMap.adjoint H = H := hH
  change ContinuousLinearMap.adjoint ((ContinuousLinearMap.adjoint A).comp (H.comp A)) = _
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, hH', ContinuousLinearMap.comp_assoc]

theorem inner_comp_adjoint_left {H : W →L[ℂ] W} (A : V →L[ℂ] W) (v : V) :
    ⟪v, ((ContinuousLinearMap.adjoint A).comp (H.comp A)) v⟫_ℂ = ⟪A v, H (A v)⟫_ℂ := by
  simp [ContinuousLinearMap.adjoint_inner_right]

/-- Metric-weighted principal symbol in degree `(0, 0)` is positive-definite Hermitian
for `ξ ≠ 0`. -/
theorem isPosDefHermitian_principal_zero {n : ℕ}
    {H₁ : ↥(zeroQSubmodule n 1) →L[ℂ] ↥(zeroQSubmodule n 1)}
    (hH₁ : IsPosDefHermitian H₁) {ξ : CoordinateSpace (2 * n)} (hξ : ξ ≠ 0) :
    IsPosDefHermitian ((modelInterior n 0 ξ).comp (H₁.comp (modelWedge n 0 ξ))) := by
  rw [← adjoint_modelWedge]
  refine ⟨isSelfAdjoint_comp_adjoint_left hH₁.1 _, fun v hv ↦ ?_⟩
  rw [inner_comp_adjoint_left]
  refine hH₁.2 _ fun h0 ↦ hv ?_
  have hcl := congrArg (fun L : ↥(zeroQSubmodule n 0) →L[ℂ] ↥(zeroQSubmodule n 0) ↦ L v)
    (modelInterior_modelWedge_zero n ξ)
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, h0,
    map_zero] at hcl
  have hcoeff : (((2 : ℝ)⁻¹ * ‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hξ))).ne'
  exact (smul_eq_zero.mp hcl.symm).resolve_left hcoeff

/-- Metric-weighted principal symbol in degree `(0, q + 1)` is positive-definite Hermitian
for `ξ ≠ 0`. -/
theorem isPosDefHermitian_principal_succ {n q : ℕ}
    {H₀ : ↥(zeroQSubmodule n q) →L[ℂ] ↥(zeroQSubmodule n q)}
    {H₁ : ↥(zeroQSubmodule n (q + 1)) →L[ℂ] ↥(zeroQSubmodule n (q + 1))}
    {H₂ : ↥(zeroQSubmodule n (q + 2)) →L[ℂ] ↥(zeroQSubmodule n (q + 2))}
    (hH₀ : IsPosDefHermitian H₀) (hH₁ : IsPosDefHermitian H₁) (hH₂ : IsPosDefHermitian H₂)
    {ξ : CoordinateSpace (2 * n)} (hξ : ξ ≠ 0) :
    IsPosDefHermitian
      ((modelInterior n (q + 1) ξ).comp (H₂.comp (modelWedge n (q + 1) ξ)) +
        H₁.comp ((modelWedge n q ξ).comp
          (H₀.inverse.comp ((modelInterior n q ξ).comp H₁)))) := by
  set A₁ := modelWedge n (q + 1) ξ
  set A₂ := (modelInterior n q ξ).comp H₁
  have hA₁_adj : ContinuousLinearMap.adjoint A₁ = modelInterior n (q + 1) ξ :=
    adjoint_modelWedge n (q + 1) ξ
  have hA₂_adj : ContinuousLinearMap.adjoint A₂ = H₁.comp (modelWedge n q ξ) := by
    rw [ContinuousLinearMap.adjoint_comp, hH₁.adjoint_eq, adjoint_modelInterior]
  have hT_eq :
      (modelInterior n (q + 1) ξ).comp (H₂.comp (modelWedge n (q + 1) ξ)) +
        H₁.comp ((modelWedge n q ξ).comp
          (H₀.inverse.comp ((modelInterior n q ξ).comp H₁))) =
      (ContinuousLinearMap.adjoint A₁).comp (H₂.comp A₁) +
        (ContinuousLinearMap.adjoint A₂).comp (H₀.inverse.comp A₂) := by
    rw [hA₁_adj, hA₂_adj]
    exact ContinuousLinearMap.ext fun v ↦ by simp [A₁, A₂]
  rw [hT_eq]
  refine ⟨(isSelfAdjoint_comp_adjoint_left hH₂.1 A₁).add
    (isSelfAdjoint_comp_adjoint_left hH₀.inverse.1 A₂), fun v hv ↦ ?_⟩
  rw [add_apply, inner_add_right, Complex.add_re, inner_comp_adjoint_left,
    inner_comp_adjoint_left]
  by_cases h1 : A₁ v ≠ 0
  · exact add_pos_of_pos_of_nonneg (hH₂.2 _ h1) (hH₀.inverse.inner_nonneg _)
  · push Not at h1
    have h2 : A₂ v ≠ 0 := by
      intro h2
      have hcl := congrArg
        (fun L : ↥(zeroQSubmodule n (q + 1)) →L[ℂ] ↥(zeroQSubmodule n (q + 1)) ↦ L v)
        (modelWedge_modelInterior_add n q ξ)
      simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, show modelWedge n (q + 1) ξ v = 0 from h1,
        map_zero, add_zero] at hcl
      have hinner : ⟪(((2 : ℝ)⁻¹ * ‖ξ‖ ^ 2 : ℝ) : ℂ) • v, H₁ v⟫_ℂ = 0 := by
        rw [← hcl, inner_modelWedge]
        have h2' : modelInterior n q ξ (H₁ v) = 0 := h2
        rw [h2', inner_zero_right]
      rw [inner_smul_left, Complex.conj_ofReal] at hinner
      have hcoeff : (((2 : ℝ)⁻¹ * ‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hξ))).ne'
      have hvH : ⟪v, H₁ v⟫_ℂ = 0 := (mul_eq_zero.mp hinner).resolve_left hcoeff
      have hpos := hH₁.2 v hv
      simp [hvH] at hpos
    exact add_pos_of_nonneg_of_pos (hH₂.inner_nonneg _) (hH₀.inverse.2 _ h2)

end PosDefMetric

/-! ### Second-order classical differential symbols -/

section DiffSymbol

variable {m : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

variable (m V) in
private theorem contDiff_coordFreq (j : Fin m) :
    ContDiff ℝ ∞
      (fun p : CoordinateSpace m × CoordinateSpace m ↦
        (Complex.I * (⟪p.2, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℂ)) •
          ContinuousLinearMap.id ℂ V) :=
  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (contDiff_snd.inner ℝ contDiff_const))).smul contDiff_const

variable (m V) in
/-- The first-order classical symbol `(x, ξ) ↦ (i ξ_j) • Id_V`, whose Kohn–Nirenberg quantization
is the coordinate derivative `∂_j`. -/
def coordFreqSymbol (j : Fin m) : ClassicalSymbol m V V 1 where
  toSymbol := Complex.I • Symbol.ofInner (EuclideanSpace.single j (1 : ℝ))
  term
    | 0 => (HomogeneousSymbol.mk' (m := 1)
        (fun p : CoordinateSpace m × CoordinateSpace m ↦
          (Complex.I * (⟪p.2, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℂ)) •
            ContinuousLinearMap.id ℂ V)
        (contDiff_coordFreq m V j).contDiffOn
        (fun _ ξ t ht _ ↦ by
          simp only [Real.rpow_one, real_inner_smul_left, Complex.ofReal_mul]
          rw [← Complex.coe_smul, smul_smul]
          congr 1
          ring)).castDegree (by simp)
    | _ + 1 => 0
  exists_remainder' := ⟨default, fun
    | 0 => ⟨Symbol.inclusion (by simp)
        (Complex.I • Symbol.ofInner (EuclideanSpace.single j (1 : ℝ))),
        fun p ↦ by simp⟩
    | N + 1 => ⟨Symbol.ofBoundedFrequencySupport
        (fun p : CoordinateSpace m × CoordinateSpace m ↦
          (1 - (default : FrequencyCutoff (CoordinateSpace m)) p.2) •
            ((Complex.I * (⟪p.2, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℂ)) •
              ContinuousLinearMap.id ℂ V))
        (((contDiff_const.sub (FrequencyCutoff.contDiff default)).comp contDiff_snd).smul
          (contDiff_coordFreq m V j))
        2
        (fun x ξ hξ ↦ by
          rw [FrequencyCutoff.apply_eq_one_of_two_le_norm default hξ, sub_self, zero_smul]),
        fun ⟨x, ξ⟩ ↦ by
          rw [Symbol.coefficient_ofBoundedFrequencySupport, Finset.sum_range_succ']
          simp only [HomogeneousSymbol.coefficient_zero, Pi.zero_apply, smul_zero,
            Finset.sum_const_zero, zero_add, HomogeneousSymbol.coefficient_castDegree,
            Symbol.coefficient_smul, Pi.smul_apply, Symbol.coefficient_ofInner]
          rcases eq_or_ne ξ 0 with rfl | hξ
          · simp
          · rw [HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hξ]
            simp only [← Complex.coe_smul, smul_smul, Complex.ofReal_sub, Complex.ofReal_one]
            rw [← sub_smul]
            congr 1
            ring⟩⟩

@[simp]
theorem coefficient_toSymbol_coordFreqSymbol (j : Fin m)
    (p : CoordinateSpace m × CoordinateSpace m) :
    (coordFreqSymbol m V j).toSymbol.coefficient p =
      (Complex.I * (p.2 j : ℂ)) • ContinuousLinearMap.id ℂ V := by
  simp only [coordFreqSymbol, Symbol.coefficient_smul, Pi.smul_apply, Symbol.coefficient_ofInner,
    EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial, smul_smul]

@[simp]
theorem coefficient_principal_coordFreqSymbol_of_ne_zero (j : Fin m)
    (x : CoordinateSpace m) {ξ : CoordinateSpace m} (hξ : ξ ≠ 0) :
    (coordFreqSymbol m V j).principal.coefficient (x, ξ) =
      (Complex.I * (ξ j : ℂ)) • ContinuousLinearMap.id ℂ V := by
  rw [ClassicalSymbol.coefficient_principal, coordFreqSymbol,
    HomogeneousSymbol.coefficient_castDegree,
    HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hξ]
  simp

/-- A general smooth second-order differential operator
`u ↦ ∑_{j,k} A_{jk}(x) (∂_j ∂_k u)(x) + ∑_j B_j(x) (∂_j u)(x) + C(x) (u x)` as an order-`2`
classical symbol. -/
def secondOrderSymbol
    (A : Fin m → Fin m → CoordinateSpace m → V →L[ℂ] W) (hA : ∀ j k, ContDiff ℝ ∞ (A j k))
    (B : Fin m → CoordinateSpace m → V →L[ℂ] W) (hB : ∀ j, ContDiff ℝ ∞ (B j))
    (C : CoordinateSpace m → V →L[ℂ] W) (hC : ContDiff ℝ ∞ C) :
    ClassicalSymbol m V W 2 :=
  (∑ j : Fin m, ∑ k : Fin m,
    ClassicalSymbol.inclusion 0 (by norm_num)
      (((ClassicalSymbol.ofSpatial (A j k) (hA j k)).comp
        (coordFreqSymbol m V j)).comp (coordFreqSymbol m V k))) +
  ClassicalSymbol.inclusion (m' := 1) 1 (by norm_num)
    (∑ j : Fin m,
      ClassicalSymbol.inclusion 0 (by norm_num)
        ((ClassicalSymbol.ofSpatial (B j) (hB j)).comp (coordFreqSymbol m V j))) +
  ClassicalSymbol.inclusion (m' := 0) 2 (by norm_num) (ClassicalSymbol.ofSpatial C hC)

theorem coefficient_toSymbol_secondOrderSymbol
    (A : Fin m → Fin m → CoordinateSpace m → V →L[ℂ] W) (hA : ∀ j k, ContDiff ℝ ∞ (A j k))
    (B : Fin m → CoordinateSpace m → V →L[ℂ] W) (hB : ∀ j, ContDiff ℝ ∞ (B j))
    (C : CoordinateSpace m → V →L[ℂ] W) (hC : ContDiff ℝ ∞ C)
    (p : CoordinateSpace m × CoordinateSpace m) :
    (secondOrderSymbol A hA B hB C hC).toSymbol.coefficient p =
      (∑ j : Fin m, ∑ k : Fin m,
        ((Complex.I * (p.2 j : ℂ)) * (Complex.I * (p.2 k : ℂ))) • A j k p.1) +
      (∑ j : Fin m, (Complex.I * (p.2 j : ℂ)) • B j p.1) + C p.1 := by
  simp only [secondOrderSymbol, ClassicalSymbol.toSymbol_add, ClassicalSymbol.toSymbol_sum,
    ClassicalSymbol.toSymbol_inclusion, ClassicalSymbol.toSymbol_comp,
    ClassicalSymbol.toSymbol_ofSpatial, Symbol.coefficient_add, Symbol.coefficient_sum,
    Symbol.coefficient_inclusion, Symbol.coefficient_comp, Symbol.coefficient_ofSpatial,
    Pi.add_apply, Finset.sum_apply, coefficient_toSymbol_coordFreqSymbol,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm]

theorem coefficient_principal_secondOrderSymbol_of_ne_zero
    (A : Fin m → Fin m → CoordinateSpace m → V →L[ℂ] W) (hA : ∀ j k, ContDiff ℝ ∞ (A j k))
    (B : Fin m → CoordinateSpace m → V →L[ℂ] W) (hB : ∀ j, ContDiff ℝ ∞ (B j))
    (C : CoordinateSpace m → V →L[ℂ] W) (hC : ContDiff ℝ ∞ C)
    (x : CoordinateSpace m) {ξ : CoordinateSpace m} (hξ : ξ ≠ 0) :
    (secondOrderSymbol A hA B hB C hC).principal.coefficient (x, ξ) =
      - ∑ j : Fin m, ∑ k : Fin m, ((ξ j * ξ k : ℝ) : ℂ) • A j k x := by
  have hterm :
      (secondOrderSymbol A hA B hB C hC).principal =
        (∑ j : Fin m, ∑ k : Fin m,
          ClassicalSymbol.inclusion 0 (by norm_num)
            (((ClassicalSymbol.ofSpatial (A j k) (hA j k)).comp
              (coordFreqSymbol m V j)).comp (coordFreqSymbol m V k))).principal := by
    simp only [secondOrderSymbol, ClassicalSymbol.principal_add,
      ClassicalSymbol.principal_inclusion_succ _ 0, ClassicalSymbol.principal_inclusion_succ _ 1,
      add_zero]
  rw [hterm, ClassicalSymbol.coefficient_principal, ClassicalSymbol.term_sum,
    HomogeneousSymbol.coefficient_sum, Finset.sum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ClassicalSymbol.term_sum, HomogeneousSymbol.coefficient_sum, Finset.sum_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ClassicalSymbol.term_inclusion_zero, HomogeneousSymbol.coefficient_castDegree,
    ← ClassicalSymbol.coefficient_principal, ClassicalSymbol.principal_comp,
    ClassicalSymbol.principal_comp, HomogeneousSymbol.coefficient_comp,
    HomogeneousSymbol.coefficient_comp,
    ClassicalSymbol.coefficient_principal_ofSpatial_of_ne_zero _ _ x hξ,
    coefficient_principal_coordFreqSymbol_of_ne_zero j x hξ,
    coefficient_principal_coordFreqSymbol_of_ne_zero k x hξ]
  simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul, ← neg_smul]
  congr 1
  push_cast
  linear_combination (ξ j : ℂ) * (ξ k : ℂ) * Complex.I_sq

/-- Exact Kohn–Nirenberg quantization of `secondOrderSymbol` on Schwartz inputs in terms of
`coordinateDeriv`. -/
theorem quantizeSchwartzValue_secondOrderSymbol [CompleteSpace V] [CompleteSpace W]
    (A : Fin m → Fin m → CoordinateSpace m → V →L[ℂ] W) (hA : ∀ j k, ContDiff ℝ ∞ (A j k))
    (B : Fin m → CoordinateSpace m → V →L[ℂ] W) (hB : ∀ j, ContDiff ℝ ∞ (B j))
    (C : CoordinateSpace m → V →L[ℂ] W) (hC : ContDiff ℝ ∞ C)
    (u : 𝓢(CoordinateSpace m, V)) (x : CoordinateSpace m) :
    quantizeSchwartzValue (secondOrderSymbol A hA B hB C hC).toSymbol.coefficient u x =
      (∑ j : Fin m, ∑ k : Fin m, A j k x (coordinateDeriv [j, k] u x)) +
      (∑ j : Fin m, B j x (coordinateDeriv [j] u x)) + C x (u x) := by
  let ord : ((Fin m × Fin m) ⊕ (Fin m ⊕ Unit)) → ℕ
    | Sum.inl _ => 2
    | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr _) => 0
  let v : ∀ i : (Fin m × Fin m) ⊕ (Fin m ⊕ Unit), Fin (ord i) → CoordinateSpace m
    | Sum.inl jk => ![EuclideanSpace.single jk.1 (1 : ℝ), EuclideanSpace.single jk.2 (1 : ℝ)]
    | Sum.inr (Sum.inl j) => ![EuclideanSpace.single j (1 : ℝ)]
    | Sum.inr (Sum.inr _) => Fin.elim0
  let b : ((Fin m × Fin m) ⊕ (Fin m ⊕ Unit)) → CoordinateSpace m → V →L[ℂ] W
    | Sum.inl jk => A jk.1 jk.2
    | Sum.inr (Sum.inl j) => B j
    | Sum.inr (Sum.inr _) => C
  have hcoeff : (secondOrderSymbol A hA B hB C hC).toSymbol.coefficient =
      differentialSymbol (Finset.univ : Finset ((Fin m × Fin m) ⊕ (Fin m ⊕ Unit))) v b := by
    funext p
    rw [coefficient_toSymbol_secondOrderSymbol, differentialSymbol_def,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_unique (ι := Unit)]
    simp only [ord, v, b, Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.inner_single_right,
      one_mul, starRingEnd_apply, star_trivial, one_smul, add_assoc]
  rw [hcoeff, quantizeSchwartzValue_differentialSymbol_eq_sum_iteratedFDeriv,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_unique (ι := Unit)]
  simp only [ord, v, b, add_assoc]
  have hu2 : ContDiff ℝ (2 : ℕ) (u : CoordinateSpace m → V) := u.smooth 2
  have hu1 : ContDiff ℝ (1 : ℕ) (u : CoordinateSpace m → V) := u.smooth 1
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [coordinateDeriv_eq_iteratedFDeriv [j, k] hu2 x]
    congr 1
    funext i
    fin_cases i <;> rfl
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [coordinateDeriv_eq_iteratedFDeriv [j] hu1 x]
    congr 1
    funext i
    fin_cases i
    rfl

end DiffSymbol

/-! ### Divergence-form operators and formal self-adjointness -/

section DivForm

variable {m : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W]

private theorem hasCompactSupport_apply_right {α β γ : Type*} [TopologicalSpace α] [Zero β]
    [Zero γ] {F : α → β → γ} (hF : ∀ x, F x 0 = 0) {g : α → β} (hg : HasCompactSupport g) :
    HasCompactSupport (fun x ↦ F x (g x)) :=
  hg.mono fun x hx ↦ by
    simp only [Function.mem_support] at hx ⊢
    exact fun h0 ↦ hx (by rw [h0, hF])

private theorem hasCompactSupport_coordinateDeriv_singleton {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {f : CoordinateSpace m → A} (hf : HasCompactSupport f) (j : Fin m) :
    HasCompactSupport (coordinateDeriv [j] f) := by
  have heq : coordinateDeriv [j] f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1) :=
    funext fun y ↦ by simp [coordinateDeriv_cons]
  rw [heq]
  exact hf.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)

private theorem continuous_coordinateDeriv_singleton {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {f : CoordinateSpace m → A} (hf : ContDiff ℝ 1 f) (j : Fin m) :
    Continuous (coordinateDeriv [j] f) := by
  have heq : coordinateDeriv [j] f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1) :=
    funext fun y ↦ by simp [coordinateDeriv_cons]
  rw [heq]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem coordinateDeriv_singleton_clm_apply
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {T : CoordinateSpace m → A →L[ℂ] B} {u : CoordinateSpace m → A}
    (hT : ContDiff ℝ 1 T) (hu : ContDiff ℝ 1 u) (j : Fin m) (x : CoordinateSpace m) :
    coordinateDeriv [j] (fun y ↦ T y (u y)) x =
      coordinateDeriv [j] T x (u x) + T x (coordinateDeriv [j] u x) := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ A B ℝ ℝ
  have h1 := fderiv_clm_apply
    (c := ⇑R ∘ T) (u := u)
    (R.differentiable.comp (hT.differentiable one_ne_zero) x)
    (hu.differentiable one_ne_zero x)
  have h2 : fderiv ℝ (⇑R ∘ T) x = R.comp (fderiv ℝ T x) :=
    (R.hasFDerivAt.comp x (hT.differentiable one_ne_zero x).hasFDerivAt).fderiv
  have h3 := congrArg (fun L : CoordinateSpace m →L[ℝ] B ↦ L (EuclideanSpace.single j 1)) h1
  rw [h2] at h3
  rw [add_comm]
  simpa only [coordinateDeriv_cons, coordinateDeriv_nil, Function.comp_apply, add_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, R,
    ContinuousLinearMap.coe_restrict_scalarsL', ContinuousLinearMap.coe_restrictScalars'] using h3

/-- A second-order divergence-form operator:
`u ↦ - K(y) ∑_j P_j^* ∂_j (M(y) ∑_k P_k ∂_k (K u))`. -/
def divFormOp (P : Fin m → V →L[ℂ] W) (M : CoordinateSpace m → W →L[ℂ] W)
    (K : CoordinateSpace m → V →L[ℂ] V) (u : CoordinateSpace m → V)
    (y : CoordinateSpace m) : V :=
  - K y (∑ j : Fin m, (ContinuousLinearMap.adjoint (P j))
    (coordinateDeriv [j]
      (fun z ↦ M z (∑ k : Fin m, P k (coordinateDeriv [k] (fun w ↦ K w (u w)) z))) y))

theorem divFormOp_def (P : Fin m → V →L[ℂ] W) (M : CoordinateSpace m → W →L[ℂ] W)
    (K : CoordinateSpace m → V →L[ℂ] V) (u : CoordinateSpace m → V) (y : CoordinateSpace m) :
    divFormOp P M K u y = - K y (∑ j : Fin m, (ContinuousLinearMap.adjoint (P j))
      (coordinateDeriv [j]
        (fun z ↦ M z (∑ k : Fin m, P k (coordinateDeriv [k] (fun w ↦ K w (u w)) z))) y)) := by rfl

private theorem contDiff_clm_apply_complex
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] {r : WithTop ℕ∞}
    {T : CoordinateSpace m → A →L[ℂ] B} {u : CoordinateSpace m → A}
    (hT : ContDiff ℝ r T) (hu : ContDiff ℝ r u) :
    ContDiff ℝ r (fun y ↦ T y (u y)) := by
  have hR := (ContinuousLinearMap.restrictScalarsL ℂ A B ℝ ℝ).contDiff.comp hT
  simpa only [Function.comp_apply, ContinuousLinearMap.coe_restrict_scalarsL',
    ContinuousLinearMap.coe_restrictScalars'] using hR.clm_apply hu

private theorem contDiff_clm_comp_complex
    {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup C] [NormedSpace ℂ C]
    {r : WithTop ℕ∞}
    {f : CoordinateSpace m → B →L[ℂ] C} {g : CoordinateSpace m → A →L[ℂ] B}
    (hf : ContDiff ℝ r f) (hg : ContDiff ℝ r g) :
    ContDiff ℝ r (fun y ↦ (f y).comp (g y)) :=
  ((ContinuousLinearMap.compL ℂ A B C).bilinearRestrictScalars ℝ).isBoundedBilinearMap.contDiff.comp
    (hf.prodMk hg)

/-- The order-`2` classical symbol of `divFormOp P M K`. -/
def divFormSymbol (P : Fin m → V →L[ℂ] W) (M : CoordinateSpace m → W →L[ℂ] W)
    (hM : ContDiff ℝ ∞ M) (K : CoordinateSpace m → V →L[ℂ] V) (hK : ContDiff ℝ ∞ K) :
    ClassicalSymbol m V V 2 :=
  secondOrderSymbol
    (fun j k y ↦ -((K y).comp ((ContinuousLinearMap.adjoint (P j)).comp
      ((M y).comp ((P k).comp (K y))))))
    (fun _ _ ↦ (contDiff_clm_comp_complex hK (contDiff_clm_comp_complex contDiff_const
      (contDiff_clm_comp_complex hM (contDiff_clm_comp_complex contDiff_const hK)))).neg)
    (fun j y ↦ -((K y).comp (∑ i : Fin m,
      (((ContinuousLinearMap.adjoint (P i)).comp
        (((coordinateDeriv [i] M y).comp ((P j).comp (K y))) +
          ((M y).comp ((P j).comp (coordinateDeriv [i] K y))))) +
      ((ContinuousLinearMap.adjoint (P j)).comp
        ((M y).comp ((P i).comp (coordinateDeriv [i] K y))))))))
    (fun _ ↦ (contDiff_clm_comp_complex hK (ContDiff.sum fun i _ ↦
      (contDiff_clm_comp_complex contDiff_const
        ((contDiff_clm_comp_complex (hM.coordinateDeriv [i])
          (contDiff_clm_comp_complex contDiff_const hK)).add
        (contDiff_clm_comp_complex hM
          (contDiff_clm_comp_complex contDiff_const (hK.coordinateDeriv [i]))))).add
      (contDiff_clm_comp_complex contDiff_const
        (contDiff_clm_comp_complex hM
          (contDiff_clm_comp_complex contDiff_const (hK.coordinateDeriv [i])))))).neg)
    (fun y ↦ -((K y).comp (∑ i : Fin m, ∑ k : Fin m,
      (ContinuousLinearMap.adjoint (P i)).comp
        (((coordinateDeriv [i] M y).comp ((P k).comp (coordinateDeriv [k] K y))) +
          ((M y).comp ((P k).comp (coordinateDeriv [i, k] K y)))))))
    ((contDiff_clm_comp_complex hK (ContDiff.sum fun i _ ↦ ContDiff.sum fun k _ ↦
      contDiff_clm_comp_complex contDiff_const
        ((contDiff_clm_comp_complex (hM.coordinateDeriv [i])
          (contDiff_clm_comp_complex contDiff_const (hK.coordinateDeriv [k]))).add
        (contDiff_clm_comp_complex hM
          (contDiff_clm_comp_complex contDiff_const (hK.coordinateDeriv [i, k])))))).neg)

/-- Expansion of `divFormOp P M K u y` into second-order, first-order, and zeroth-order terms. -/
theorem divFormOp_expand (P : Fin m → V →L[ℂ] W)
    {M : CoordinateSpace m → W →L[ℂ] W} (hM : ContDiff ℝ 2 M)
    {K : CoordinateSpace m → V →L[ℂ] V} (hK : ContDiff ℝ 2 K)
    {u : CoordinateSpace m → V} (hu : ContDiff ℝ 2 u) (y : CoordinateSpace m) :
    divFormOp P M K u y =
      (∑ j : Fin m, ∑ k : Fin m,
        (-((K y).comp ((ContinuousLinearMap.adjoint (P j)).comp
          ((M y).comp ((P k).comp (K y)))))) (coordinateDeriv [j, k] u y)) +
      (∑ j : Fin m,
        (-((K y).comp (∑ i : Fin m,
          (((ContinuousLinearMap.adjoint (P i)).comp
            (((coordinateDeriv [i] M y).comp ((P j).comp (K y))) +
              ((M y).comp ((P j).comp (coordinateDeriv [i] K y))))) +
          ((ContinuousLinearMap.adjoint (P j)).comp
            ((M y).comp ((P i).comp (coordinateDeriv [i] K y)))))))) (coordinateDeriv [j] u y)) +
      (-((K y).comp (∑ i : Fin m, ∑ k : Fin m,
        (ContinuousLinearMap.adjoint (P i)).comp
          (((coordinateDeriv [i] M y).comp ((P k).comp (coordinateDeriv [k] K y))) +
            ((M y).comp ((P k).comp (coordinateDeriv [i, k] K y))))))) (u y) := by
  have hM1 : ContDiff ℝ 1 M := hM.of_le (by norm_num)
  have hK1 : ContDiff ℝ 1 K := hK.of_le (by norm_num)
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hKu : ContDiff ℝ 2 (fun w ↦ K w (u w)) := contDiff_clm_apply_complex hK hu
  have hsum_k_smooth :
      ContDiff ℝ 1 (fun z ↦ ∑ k : Fin m, P k (coordinateDeriv [k] (fun w ↦ K w (u w)) z)) :=
    ContDiff.sum fun k _ ↦
      ((P k).restrictScalars ℝ).contDiff.comp (hKu.coordinateDeriv_of_le [k] (by norm_num))
  have hdk_eq : ∀ k : Fin m,
      coordinateDeriv [k] (fun w ↦ K w (u w)) =
        fun z ↦ coordinateDeriv [k] K z (u z) + K z (coordinateDeriv [k] u z) := fun k ↦
    funext fun z ↦ coordinateDeriv_singleton_clm_apply hK1 hu1 k z
  have hinner_step : ∀ j : Fin m,
      coordinateDeriv [j]
        (fun z ↦ M z (∑ k : Fin m, P k (coordinateDeriv [k] (fun w ↦ K w (u w)) z))) y =
      ∑ k : Fin m,
        (coordinateDeriv [j] M y (P k (coordinateDeriv [k] K y (u y))) +
         coordinateDeriv [j] M y (P k (K y (coordinateDeriv [k] u y))) +
         M y (P k (coordinateDeriv [j, k] K y (u y))) +
         M y (P k (coordinateDeriv [k] K y (coordinateDeriv [j] u y))) +
         M y (P k (coordinateDeriv [j] K y (coordinateDeriv [k] u y))) +
         M y (P k (K y (coordinateDeriv [j, k] u y)))) := by
    intro j
    rw [coordinateDeriv_singleton_clm_apply hM1 hsum_k_smooth j y]
    have hdsum :
        coordinateDeriv [j]
          (fun z ↦ ∑ k : Fin m, P k (coordinateDeriv [k] (fun w ↦ K w (u w)) z)) y =
        ∑ k : Fin m,
          P k (coordinateDeriv [j, k] K y (u y) +
            coordinateDeriv [k] K y (coordinateDeriv [j] u y) +
            coordinateDeriv [j] K y (coordinateDeriv [k] u y) +
            K y (coordinateDeriv [j, k] u y)) := by
      have hfn :
          (fun z ↦ ∑ k : Fin m, P k (coordinateDeriv [k] (fun w ↦ K w (u w)) z)) =
            ∑ k : Fin m, ((P k).restrictScalars ℝ) ∘ coordinateDeriv [k] (fun w ↦ K w (u w)) := by
        funext z; simp
      rw [hfn, coordinateDeriv_sum [j] (fun k _ ↦
        ((P k).restrictScalars ℝ).contDiff.comp (hKu.coordinateDeriv_of_le [k] (by norm_num))),
        Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [((P k).restrictScalars ℝ).coordinateDeriv_comp_left [j]
        (hKu.coordinateDeriv_of_le [k] (by norm_num)) y]
      change P k (coordinateDeriv [j] (coordinateDeriv [k] (fun w ↦ K w (u w))) y) = _
      congr 1
      rw [hdk_eq k]
      have hadd_y := congrFun (coordinateDeriv_add [j]
        (f := fun z ↦ coordinateDeriv [k] K z (u z))
        (g := fun z ↦ K z (coordinateDeriv [k] u z))
        (contDiff_clm_apply_complex (hK.coordinateDeriv_of_le [k] (by norm_num)) hu1)
        (contDiff_clm_apply_complex hK1 (hu.coordinateDeriv_of_le [k] (by norm_num)))) y
      rw [Pi.add_apply] at hadd_y
      change coordinateDeriv [j]
        ((fun z ↦ coordinateDeriv [k] K z (u z)) + (fun z ↦ K z (coordinateDeriv [k] u z))) y = _
      rw [hadd_y,
        coordinateDeriv_singleton_clm_apply (hK.coordinateDeriv_of_le [k] (by norm_num)) hu1 j y,
        coordinateDeriv_singleton_clm_apply hK1 (hu.coordinateDeriv_of_le [k] (by norm_num)) j y]
      have hKjk : coordinateDeriv [j] (coordinateDeriv [k] K) y = coordinateDeriv [j, k] K y := by
        rw [← coordinateDeriv_append [j] [k]]; rfl
      have hujk : coordinateDeriv [j] (coordinateDeriv [k] u) y = coordinateDeriv [j, k] u y := by
        rw [← coordinateDeriv_append [j] [k]]; rfl
      rw [hKjk, hujk]
      abel
    rw [hdsum, map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hdk_eq k]
    simp only [map_add]
    abel
  rw [divFormOp]
  simp_rw [hinner_step]
  simp only [map_sum, map_add, neg_apply, ContinuousLinearMap.comp_apply, sum_apply, add_apply,
    Finset.sum_neg_distrib, neg_add, Finset.sum_add_distrib]
  have hswap1 :
      -(∑ j : Fin m, ∑ k : Fin m,
        K y ((ContinuousLinearMap.adjoint (P j))
          (coordinateDeriv [j] M y (P k (K y (coordinateDeriv [k] u y)))))) =
      -(∑ k : Fin m, ∑ j : Fin m,
        K y ((ContinuousLinearMap.adjoint (P j))
          (coordinateDeriv [j] M y (P k (K y (coordinateDeriv [k] u y)))))) :=
    congrArg Neg.neg Finset.sum_comm
  have hswap2 :
      -(∑ j : Fin m, ∑ k : Fin m,
        K y ((ContinuousLinearMap.adjoint (P j))
          (M y (P k (coordinateDeriv [j] K y (coordinateDeriv [k] u y)))))) =
      -(∑ k : Fin m, ∑ j : Fin m,
        K y ((ContinuousLinearMap.adjoint (P j))
          (M y (P k (coordinateDeriv [j] K y (coordinateDeriv [k] u y)))))) :=
    congrArg Neg.neg Finset.sum_comm
  rw [hswap1, hswap2]
  abel

theorem quantizeSchwartzValue_divFormSymbol (P : Fin m → V →L[ℂ] W)
    (M : CoordinateSpace m → W →L[ℂ] W) (hM : ContDiff ℝ ∞ M)
    (K : CoordinateSpace m → V →L[ℂ] V) (hK : ContDiff ℝ ∞ K)
    (u : 𝓢(CoordinateSpace m, V)) (y : CoordinateSpace m) :
    quantizeSchwartzValue (divFormSymbol P M hM K hK).toSymbol.coefficient u y =
      divFormOp P M K u y := by
  rw [divFormSymbol, quantizeSchwartzValue_secondOrderSymbol,
    divFormOp_expand P (hM.of_le (by simp)) (hK.of_le (by simp)) (u.smooth 2) y]

theorem coefficient_principal_divFormSymbol_of_ne_zero (P : Fin m → V →L[ℂ] W)
    (M : CoordinateSpace m → W →L[ℂ] W) (hM : ContDiff ℝ ∞ M)
    (K : CoordinateSpace m → V →L[ℂ] V) (hK : ContDiff ℝ ∞ K)
    (x : CoordinateSpace m) {ξ : CoordinateSpace m} (hξ : ξ ≠ 0) :
    (divFormSymbol P M hM K hK).principal.coefficient (x, ξ) =
      (K x).comp ((ContinuousLinearMap.adjoint (∑ j : Fin m, (ξ j : ℂ) • P j)).comp
        ((M x).comp ((∑ k : Fin m, (ξ k : ℂ) • P k).comp (K x)))) := by
  rw [divFormSymbol, coefficient_principal_secondOrderSymbol_of_ne_zero _ _ _ _ _ _ x hξ]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hL :
      (-∑ j : Fin m, ∑ k : Fin m,
        ((ξ j * ξ k : ℝ) : ℂ) •
          -((K x).comp ((ContinuousLinearMap.adjoint (P j)).comp
            ((M x).comp ((P k).comp (K x)))))) v =
      ∑ j : Fin m, ∑ k : Fin m,
        ((ξ j : ℂ) * (ξ k : ℂ)) •
          K x ((ContinuousLinearMap.adjoint (P j)) (M x (P k (K x v)))) := by
    simp only [sum_apply, smul_apply, smul_neg, Finset.sum_neg_distrib, neg_neg,
      ContinuousLinearMap.comp_apply, Complex.ofReal_mul]
  rw [hL]
  simp only [ContinuousLinearMap.comp_apply]
  rw [map_sum, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal, smul_apply,
    map_smul, sum_apply, map_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply, map_smul, map_smul, map_smul, smul_smul]

/-- Integration by parts for a single coordinate derivative against a compactly supported `C¹`
function on `CoordinateSpace m`. -/
theorem integral_inner_coordinateDeriv_eq_neg {A : Type*} [NormedAddCommGroup A]
    [InnerProductSpace ℂ A]
    {f g : CoordinateSpace m → A} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsupp : HasCompactSupport f ∨ HasCompactSupport g) (j : Fin m) :
    ∫ y, ⟪f y, coordinateDeriv [j] g y⟫_ℂ = - ∫ y, ⟪coordinateDeriv [j] f y, g y⟫_ℂ := by
  let B₁ : A → A →L[ℝ] ℂ := fun a ↦
    LinearMap.mkContinuous
      { toFun := fun b ↦ ⟪a, b⟫_ℂ
        map_add' := fun b₁ b₂ ↦ inner_add_right a b₁ b₂
        map_smul' := fun r b ↦ by
          simp only [RingHom.id_apply]
          rw [← Complex.coe_smul, inner_smul_right, Complex.real_smul] }
      ‖a‖ (fun b ↦ norm_inner_le_norm a b)
  let B : A →L[ℝ] A →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun := B₁
        map_add' := fun a₁ a₂ ↦ ContinuousLinearMap.ext fun b ↦ inner_add_left a₁ a₂ b
        map_smul' := fun r a ↦ ContinuousLinearMap.ext fun b ↦ by
          simp only [RingHom.id_apply, B₁, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
            AddHom.coe_mk, smul_apply]
          rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.real_smul] }
      1 (fun a ↦ by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b ↦ norm_inner_le_norm a b)
  have hcs_B : ∀ {p q : CoordinateSpace m → A},
      (HasCompactSupport p ∨ HasCompactSupport q) → HasCompactSupport (fun y ↦ B (p y) (q y)) := by
    intro p q hpq
    rcases hpq with hp | hq
    · exact hasCompactSupport_apply_right (F := fun y a ↦ B a (q y))
        (fun y ↦ by simp [B, B₁]) hp
    · exact hasCompactSupport_apply_right (F := fun y b ↦ B (p y) b)
        (fun y ↦ by simp [B, B₁]) hq
  have hc_df : Continuous (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc_dg : Continuous (fun y ↦ fderiv ℝ g y (EuclideanSpace.single j 1)) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h1 : Integrable (fun y ↦ B (fderiv ℝ f y (EuclideanSpace.single j 1)) (g y)) :=
    ((B.continuous.comp hc_df).clm_apply hg.continuous).integrable_of_hasCompactSupport
      (hcs_B (hsupp.imp_left (fun h ↦ h.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1))))
  have h2 : Integrable (fun y ↦ B (f y) (fderiv ℝ g y (EuclideanSpace.single j 1))) :=
    ((B.continuous.comp hf.continuous).clm_apply hc_dg).integrable_of_hasCompactSupport
      (hcs_B (hsupp.imp_right (fun h ↦ h.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1))))
  have h3 : Integrable (fun y ↦ B (f y) (g y)) :=
    ((B.continuous.comp hf.continuous).clm_apply hg.continuous).integrable_of_hasCompactSupport
      (hcs_B hsupp)
  simpa [B, B₁, coordinateDeriv_cons] using
    integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B := B) h1 h2 h3
      (fun y _ ↦ hf.differentiable one_ne_zero y) (fun y _ ↦ hg.differentiable one_ne_zero y)

private theorem continuous_divFormOp (P : Fin m → V →L[ℂ] W)
    {M : CoordinateSpace m → W →L[ℂ] W} (hM : ContDiff ℝ 2 M)
    {K : CoordinateSpace m → V →L[ℂ] V} (hK : ContDiff ℝ 2 K)
    {u : CoordinateSpace m → V} (hu : ContDiff ℝ 2 u) :
    Continuous (divFormOp P M K u) := by
  have hKu : ContDiff ℝ 2 (fun w ↦ K w (u w)) := contDiff_clm_apply_complex hK hu
  have hF : ContDiff ℝ 1 (fun z ↦ M z (∑ k, P k (coordinateDeriv [k] (fun w ↦ K w (u w)) z))) :=
    contDiff_clm_apply_complex (hM.of_le (by norm_num))
      (ContDiff.sum fun k _ ↦
        ((P k).restrictScalars ℝ).contDiff.comp (hKu.coordinateDeriv_of_le [k] (by norm_num)))
  exact ((contDiff_clm_apply_complex (hK.of_le (by norm_num))
    (ContDiff.sum fun j _ ↦ ((ContinuousLinearMap.adjoint (P j)).restrictScalars ℝ).contDiff.comp
      (hF.coordinateDeriv_of_le (m := 0) [j] (by norm_num)))).continuous).neg

private theorem hasCompactSupport_divFormOp (P : Fin m → V →L[ℂ] W)
    (M : CoordinateSpace m → W →L[ℂ] W) (K : CoordinateSpace m → V →L[ℂ] V)
    {g : CoordinateSpace m → V} (hgsupp : HasCompactSupport g) :
    HasCompactSupport (divFormOp P M K g) := by
  refine HasCompactSupport.of_support_subset_isCompact hgsupp.isCompact fun y hy ↦ ?_
  by_contra hnot
  have h0 : g =ᶠ[nhds y] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hKg0 : (fun w ↦ K w (g w)) =ᶠ[nhds y] 0 := h0.mono fun w hw ↦ by simp [hw]
  have hF0 :
      (fun z ↦ M z (∑ k, P k (coordinateDeriv [k] (fun w ↦ K w (g w)) z))) =ᶠ[nhds y] 0 := by
    have hall : ∀ k : Fin m, coordinateDeriv [k] (fun w ↦ K w (g w)) =ᶠ[nhds y] 0 :=
      fun k ↦ by simpa using hKg0.coordinateDeriv [k]
    exact (Filter.eventually_all.mpr hall).mono fun z hz ↦ by simp [hz]
  have hdF0 : ∀ j : Fin m,
      coordinateDeriv [j]
        (fun z ↦ M z (∑ k, P k (coordinateDeriv [k] (fun w ↦ K w (g w)) z))) y = 0 := fun j ↦ by
    simpa using (hF0.coordinateDeriv [j]).eq_of_nhds
  refine hy ?_
  rw [divFormOp]
  simp_rw [hdF0]
  simp

/-- Global formal self-adjointness of `divFormOp P M K` when one argument has compact support. -/
theorem integral_inner_divFormOp_eq_of_hasCompactSupport (P : Fin m → V →L[ℂ] W)
    {M : CoordinateSpace m → W →L[ℂ] W} (hM : ContDiff ℝ 2 M) (hMsa : ∀ y, IsSelfAdjoint (M y))
    {K : CoordinateSpace m → V →L[ℂ] V} (hK : ContDiff ℝ 2 K) (hKsa : ∀ y, IsSelfAdjoint (K y))
    {g u : CoordinateSpace m → V} (hg : ContDiff ℝ 2 g) (hu : ContDiff ℝ 2 u)
    (hgsupp : HasCompactSupport g) :
    ∫ y, ⟪g y, divFormOp P M K u y⟫_ℂ = ∫ y, ⟪divFormOp P M K g y, u y⟫_ℂ := by
  have hKg : ContDiff ℝ 2 (fun y ↦ K y (g y)) := contDiff_clm_apply_complex hK hg
  have hKu : ContDiff ℝ 2 (fun y ↦ K y (u y)) := contDiff_clm_apply_complex hK hu
  have hKg_supp : HasCompactSupport (fun y ↦ K y (g y)) :=
    hasCompactSupport_apply_right (fun y ↦ map_zero (K y)) hgsupp
  set Fg : CoordinateSpace m → W :=
    fun z ↦ M z (∑ j : Fin m, P j (coordinateDeriv [j] (fun w ↦ K w (g w)) z))
  set Fu : CoordinateSpace m → W :=
    fun z ↦ M z (∑ k : Fin m, P k (coordinateDeriv [k] (fun w ↦ K w (u w)) z))
  have hFg_cd : ContDiff ℝ 1 Fg :=
    contDiff_clm_apply_complex (hM.of_le (by norm_num))
      (ContDiff.sum fun j _ ↦
        ((P j).restrictScalars ℝ).contDiff.comp (hKg.coordinateDeriv_of_le [j] (by norm_num)))
  have hFu_cd : ContDiff ℝ 1 Fu :=
    contDiff_clm_apply_complex (hM.of_le (by norm_num))
      (ContDiff.sum fun k _ ↦
        ((P k).restrictScalars ℝ).contDiff.comp (hKu.coordinateDeriv_of_le [k] (by norm_num)))
  have hFg_supp : HasCompactSupport Fg := by
    have hsum_fn :
        (fun z ↦ ∑ j : Fin m, P j (coordinateDeriv [j] (fun w ↦ K w (g w)) z)) =
          ∑ j : Fin m, fun z ↦ P j (coordinateDeriv [j] (fun w ↦ K w (g w)) z) := by
      funext z; simp
    have hsum_supp : HasCompactSupport
        (fun z ↦ ∑ j : Fin m, P j (coordinateDeriv [j] (fun w ↦ K w (g w)) z)) := by
      rw [hsum_fn]
      exact HasCompactSupport.finset_sum fun j _ ↦
        hasCompactSupport_apply_right (F := fun _ v ↦ P j v) (fun _ ↦ map_zero (P j))
          (hasCompactSupport_coordinateDeriv_singleton hKg_supp j)
    exact hasCompactSupport_apply_right (fun y ↦ map_zero (M y)) hsum_supp
  have hLHS : ∫ y, ⟪g y, divFormOp P M K u y⟫_ℂ =
      ∫ y, ⟪∑ j : Fin m, P j (coordinateDeriv [j] (fun w ↦ K w (g w)) y), Fu y⟫_ℂ := by
    have hpt : ∀ y, ⟪g y, divFormOp P M K u y⟫_ℂ =
        ∑ j : Fin m, - ⟪P j (K y (g y)), coordinateDeriv [j] Fu y⟫_ℂ := fun y ↦ by
      have hKsa' : ContinuousLinearMap.adjoint (K y) = K y := hKsa y
      change ⟪g y, - K y (∑ j : Fin m, (ContinuousLinearMap.adjoint (P j))
        (coordinateDeriv [j] Fu y))⟫_ℂ = _
      simp only [inner_neg_right, ← ContinuousLinearMap.adjoint_inner_left (K y),
        hKsa', inner_sum, ContinuousLinearMap.adjoint_inner_right, Finset.sum_neg_distrib]
    have hint : ∀ j : Fin m,
        Integrable (fun y ↦ - ⟪P j (K y (g y)), coordinateDeriv [j] Fu y⟫_ℂ) := fun j ↦
      ((((P j).continuous.comp hKg.continuous).inner
        (continuous_coordinateDeriv_singleton hFu_cd j)).neg).integrable_of_hasCompactSupport
        (hasCompactSupport_apply_right
          (F := fun y v ↦ - ⟪P j v, coordinateDeriv [j] Fu y⟫_ℂ) (fun _ ↦ by simp) hKg_supp)
    simp_rw [hpt]
    rw [integral_finsetSum _ fun j _ ↦ hint j]
    have hstep : ∀ j : Fin m,
        ∫ y, - ⟪P j (K y (g y)), coordinateDeriv [j] Fu y⟫_ℂ =
          ∫ y, ⟪P j (coordinateDeriv [j] (fun w ↦ K w (g w)) y), Fu y⟫_ℂ := fun j ↦ by
      rw [integral_neg]
      have hibp := integral_inner_coordinateDeriv_eq_neg
        (((P j).restrictScalars ℝ).contDiff.comp (hKg.of_le (by norm_num))) hFu_cd
        (Or.inl (hasCompactSupport_apply_right (fun _ ↦ map_zero (P j)) hKg_supp)) j
      dsimp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars'] at hibp
      rw [hibp, neg_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      have hPj := ((P j).restrictScalars ℝ).coordinateDeriv_comp_left [j]
        (hKg.of_le (by norm_num)) y
      change ⟪coordinateDeriv [j] (((P j).restrictScalars ℝ) ∘ fun w ↦ K w (g w)) y, Fu y⟫_ℂ = _
      rw [hPj]
      rfl
    simp_rw [hstep]
    rw [← integral_finsetSum]
    · exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ (sum_inner _ _ _).symm)
    · intro j _
      exact ((((P j).continuous.comp
        (continuous_coordinateDeriv_singleton (hKg.of_le (by norm_num)) j)).inner
        hFu_cd.continuous)).integrable_of_hasCompactSupport
        (hasCompactSupport_apply_right (F := fun y v ↦ ⟪P j v, Fu y⟫_ℂ) (fun _ ↦ by simp)
          (hasCompactSupport_coordinateDeriv_singleton hKg_supp j))
  have hRHS : ∫ y, ⟪divFormOp P M K g y, u y⟫_ℂ =
      ∫ y, ⟪Fg y, ∑ k : Fin m, P k (coordinateDeriv [k] (fun w ↦ K w (u w)) y)⟫_ℂ := by
    have hpt : ∀ y, ⟪divFormOp P M K g y, u y⟫_ℂ =
        ∑ k : Fin m, - ⟪coordinateDeriv [k] Fg y, P k (K y (u y))⟫_ℂ := fun y ↦ by
      have hKsa' : ContinuousLinearMap.adjoint (K y) = K y := hKsa y
      change ⟪- K y (∑ k : Fin m, (ContinuousLinearMap.adjoint (P k))
        (coordinateDeriv [k] Fg y)), u y⟫_ℂ = _
      simp only [inner_neg_left, ← ContinuousLinearMap.adjoint_inner_right (K y),
        hKsa', sum_inner, ContinuousLinearMap.adjoint_inner_left, Finset.sum_neg_distrib]
    have hint : ∀ k : Fin m,
        Integrable (fun y ↦ - ⟪coordinateDeriv [k] Fg y, P k (K y (u y))⟫_ℂ) := fun k ↦
      (((continuous_coordinateDeriv_singleton hFg_cd k).inner
        ((P k).continuous.comp hKu.continuous)).neg).integrable_of_hasCompactSupport
        (hasCompactSupport_apply_right
          (F := fun y v ↦ - ⟪v, P k (K y (u y))⟫_ℂ) (fun _ ↦ by simp)
          (hasCompactSupport_coordinateDeriv_singleton hFg_supp k))
    simp_rw [hpt]
    rw [integral_finsetSum _ fun k _ ↦ hint k]
    have hstep : ∀ k : Fin m,
        ∫ y, - ⟪coordinateDeriv [k] Fg y, P k (K y (u y))⟫_ℂ =
          ∫ y, ⟪Fg y, P k (coordinateDeriv [k] (fun w ↦ K w (u w)) y)⟫_ℂ := fun k ↦ by
      rw [integral_neg]
      have hibp := integral_inner_coordinateDeriv_eq_neg hFg_cd
        (((P k).restrictScalars ℝ).contDiff.comp (hKu.of_le (by norm_num))) (Or.inl hFg_supp) k
      dsimp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars'] at hibp
      rw [← hibp]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      have hPk := ((P k).restrictScalars ℝ).coordinateDeriv_comp_left [k]
        (hKu.of_le (by norm_num)) y
      change ⟪Fg y, coordinateDeriv [k] (((P k).restrictScalars ℝ) ∘ fun w ↦ K w (u w)) y⟫_ℂ = _
      rw [hPk]
      rfl
    simp_rw [hstep]
    rw [← integral_finsetSum]
    · exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ (inner_sum _ _ _).symm)
    · intro k _
      exact (hFg_cd.continuous.inner ((P k).continuous.comp
        (continuous_coordinateDeriv_singleton (hKu.of_le (by norm_num)) k)))
        |>.integrable_of_hasCompactSupport
        (hasCompactSupport_apply_right
          (F := fun y v ↦ ⟪v, P k (coordinateDeriv [k] (fun w ↦ K w (u w)) y)⟫_ℂ)
          (fun _ ↦ by simp) hFg_supp)
  rw [hLHS, hRHS]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have hMsa' : ContinuousLinearMap.adjoint (M y) = M y := hMsa y
  simp only [Fg, Fu]
  rw [← ContinuousLinearMap.adjoint_inner_left (M y), hMsa']

end DivForm

/-! ### Metric-weighted Dolbeault model operators, ellipticity, and flat-ball reduction -/

section ModelLaplacian

variable {n : ℕ}

private theorem quantizeSchwartzValue_symbol_add {m : ℕ} {r : ℝ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (a b : Symbol m V W r) (u : 𝓢(CoordinateSpace m, V)) (x : CoordinateSpace m) :
    quantizeSchwartzValue (a + b).coefficient u x =
      quantizeSchwartzValue a.coefficient u x + quantizeSchwartzValue b.coefficient u x := by
  obtain ⟨Ca, -, hCa⟩ := a.exists_bound_coefficient_slice x
  obtain ⟨Cb, -, hCb⟩ := b.exists_bound_coefficient_slice x
  rw [Symbol.coefficient_add]
  exact quantizeSchwartzValue_add_left (a.continuous_coefficient_slice x).aestronglyMeasurable hCa
    (b.continuous_coefficient_slice x).aestronglyMeasurable hCb u

/-- Metric-weighted Dolbeault model Laplacian `L_0 = H_0 Δ_0` in degree `(0, 0)`. -/
def modelLaplacianOpZero
    (H₁ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n 1) →L[ℂ] ↥(zeroQSubmodule n 1))
    (u : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n 0)) (y : CoordinateSpace (2 * n)) :
    ↥(zeroQSubmodule n 0) :=
  divFormOp (fun j ↦ modelWedge n 0 (EuclideanSpace.single j 1)) H₁
    (fun _ ↦ ContinuousLinearMap.id ℂ _) u y

theorem modelLaplacianOpZero_def (H₁ u y) :
    modelLaplacianOpZero (n := n) H₁ u y =
      divFormOp (fun j ↦ modelWedge n 0 (EuclideanSpace.single j 1)) H₁
        (fun _ ↦ ContinuousLinearMap.id ℂ _) u y := by rfl

/-- Metric-weighted Dolbeault model Laplacian `L_{q+1} = H_{q+1} Δ_{q+1}` in degree `(0, q + 1)`. -/
def modelLaplacianOpSucc (q : ℕ)
    (H₀ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q) →L[ℂ] ↥(zeroQSubmodule n q))
    (H₁ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n (q + 1)) →L[ℂ] ↥(zeroQSubmodule n (q + 1)))
    (H₂ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n (q + 2)) →L[ℂ] ↥(zeroQSubmodule n (q + 2)))
    (u : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n (q + 1))) (y : CoordinateSpace (2 * n)) :
    ↥(zeroQSubmodule n (q + 1)) :=
  divFormOp (fun j ↦ modelWedge n (q + 1) (EuclideanSpace.single j 1)) H₂
    (fun _ ↦ ContinuousLinearMap.id ℂ _) u y +
  divFormOp (fun j ↦ modelInterior n q (EuclideanSpace.single j 1))
    (fun z ↦ (H₀ z).inverse) H₁ u y

theorem modelLaplacianOpSucc_def (q : ℕ) (H₀ H₁ H₂ u y) :
    modelLaplacianOpSucc (n := n) q H₀ H₁ H₂ u y =
      divFormOp (fun j ↦ modelWedge n (q + 1) (EuclideanSpace.single j 1)) H₂
        (fun _ ↦ ContinuousLinearMap.id ℂ _) u y +
      divFormOp (fun j ↦ modelInterior n q (EuclideanSpace.single j 1))
        (fun z ↦ (H₀ z).inverse) H₁ u y := by rfl

/-- Classical symbol of `c₀ • H₀ + c₁ • L_0` in degree `(0, 0)`. -/
def modelLaplacianSymbolZero (c₀ c₁ : ℂ)
    (H₀ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n 0) →L[ℂ] ↥(zeroQSubmodule n 0))
    (hH₀ : ContDiff ℝ ∞ H₀)
    (H₁ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n 1) →L[ℂ] ↥(zeroQSubmodule n 1))
    (hH₁ : ContDiff ℝ ∞ H₁) :
    ClassicalSymbol (2 * n) ↥(zeroQSubmodule n 0) ↥(zeroQSubmodule n 0) 2 :=
  ClassicalSymbol.inclusion (m' := 0) 2 (by norm_num) (c₀ • ClassicalSymbol.ofSpatial H₀ hH₀) +
    c₁ • divFormSymbol (fun j ↦ modelWedge n 0 (EuclideanSpace.single j 1))
      H₁ hH₁ (fun _ ↦ ContinuousLinearMap.id ℂ _) contDiff_const

/-- Classical symbol of `c₀ • H₁ + c₁ • L_{q+1}` in degree `(0, q + 1)`. -/
def modelLaplacianSymbolSucc (q : ℕ) (c₀ c₁ : ℂ)
    (H₀ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q) →L[ℂ] ↥(zeroQSubmodule n q))
    (hH₀ : ContDiff ℝ ∞ H₀) (hH₀_pos : ∀ y, IsPosDefHermitian (H₀ y))
    (H₁ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n (q + 1)) →L[ℂ] ↥(zeroQSubmodule n (q + 1)))
    (hH₁ : ContDiff ℝ ∞ H₁)
    (H₂ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n (q + 2)) →L[ℂ] ↥(zeroQSubmodule n (q + 2)))
    (hH₂ : ContDiff ℝ ∞ H₂) :
    ClassicalSymbol (2 * n) ↥(zeroQSubmodule n (q + 1)) ↥(zeroQSubmodule n (q + 1)) 2 :=
  have hH₀_inv : ContDiff ℝ ∞ (fun y ↦ (H₀ y).inverse) :=
    contDiff_iff_contDiffAt.mpr fun y ↦ (hH₀.contDiffAt).clm_inverse (hH₀_pos y).isInvertible
  ClassicalSymbol.inclusion (m' := 0) 2 (by norm_num) (c₀ • ClassicalSymbol.ofSpatial H₁ hH₁) +
    c₁ • (divFormSymbol (fun j ↦ modelWedge n (q + 1) (EuclideanSpace.single j 1))
        H₂ hH₂ (fun _ ↦ ContinuousLinearMap.id ℂ _) contDiff_const +
      divFormSymbol (fun j ↦ modelInterior n q (EuclideanSpace.single j 1))
        (fun y ↦ (H₀ y).inverse) hH₀_inv H₁ hH₁)

theorem isElliptic_modelLaplacianSymbolZero {c₀ c₁ : ℂ} (hc₁ : c₁ ≠ 0)
    (H₀ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n 0) →L[ℂ] ↥(zeroQSubmodule n 0))
    (hH₀ : ContDiff ℝ ∞ H₀)
    (H₁ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n 1) →L[ℂ] ↥(zeroQSubmodule n 1))
    (hH₁ : ContDiff ℝ ∞ H₁) (hH₁_pos : ∀ y, IsPosDefHermitian (H₁ y)) :
    (modelLaplacianSymbolZero c₀ c₁ H₀ hH₀ H₁ hH₁).IsElliptic := by
  rw [ClassicalSymbol.isElliptic_iff]
  intro x ξ hξ
  have hprin : (modelLaplacianSymbolZero c₀ c₁ H₀ hH₀ H₁ hH₁).principal.coefficient (x, ξ) =
      c₁ • ((modelInterior n 0 ξ).comp ((H₁ x).comp (modelWedge n 0 ξ))) := by
    simp only [modelLaplacianSymbolZero, ClassicalSymbol.principal_add,
      ClassicalSymbol.principal_inclusion_succ _ 1, zero_add, ClassicalSymbol.principal_smul,
      HomogeneousSymbol.coefficient_smul, Pi.smul_apply,
      coefficient_principal_divFormSymbol_of_ne_zero _ _ _ _ _ x hξ,
      ← modelWedge_eq_sum_single, adjoint_modelWedge, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_id]
  rw [hprin, ContinuousLinearMap.isInvertible_smul_iff hc₁]
  exact (isPosDefHermitian_principal_zero (hH₁_pos x) hξ).isInvertible

theorem isElliptic_modelLaplacianSymbolSucc (q : ℕ) {c₀ c₁ : ℂ} (hc₁ : c₁ ≠ 0)
    (H₀ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q) →L[ℂ] ↥(zeroQSubmodule n q))
    (hH₀ : ContDiff ℝ ∞ H₀) (hH₀_pos : ∀ y, IsPosDefHermitian (H₀ y))
    (H₁ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n (q + 1)) →L[ℂ] ↥(zeroQSubmodule n (q + 1)))
    (hH₁ : ContDiff ℝ ∞ H₁) (hH₁_pos : ∀ y, IsPosDefHermitian (H₁ y))
    (H₂ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n (q + 2)) →L[ℂ] ↥(zeroQSubmodule n (q + 2)))
    (hH₂ : ContDiff ℝ ∞ H₂) (hH₂_pos : ∀ y, IsPosDefHermitian (H₂ y)) :
    (modelLaplacianSymbolSucc q c₀ c₁ H₀ hH₀ hH₀_pos H₁ hH₁ H₂ hH₂).IsElliptic := by
  rw [ClassicalSymbol.isElliptic_iff]
  intro x ξ hξ
  have hprin : (modelLaplacianSymbolSucc q c₀ c₁ H₀ hH₀ hH₀_pos H₁ hH₁ H₂ hH₂).principal.coefficient
      (x, ξ) =
      c₁ • ((modelInterior n (q + 1) ξ).comp ((H₂ x).comp (modelWedge n (q + 1) ξ)) +
        (H₁ x).comp ((modelWedge n q ξ).comp
          ((H₀ x).inverse.comp ((modelInterior n q ξ).comp (H₁ x))))) := by
    simp only [modelLaplacianSymbolSucc, ClassicalSymbol.principal_add,
      ClassicalSymbol.principal_inclusion_succ _ 1, zero_add, ClassicalSymbol.principal_smul,
      HomogeneousSymbol.coefficient_smul, HomogeneousSymbol.coefficient_add,
      Pi.smul_apply, Pi.add_apply,
      coefficient_principal_divFormSymbol_of_ne_zero _ _ _ _ _ x hξ,
      ← modelWedge_eq_sum_single, ← modelInterior_eq_sum_single,
      adjoint_modelWedge, adjoint_modelInterior, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_id]
  rw [hprin, ContinuousLinearMap.isInvertible_smul_iff hc₁]
  exact (isPosDefHermitian_principal_succ (hH₀_pos x) (hH₁_pos x) (hH₂_pos x) hξ).isInvertible

theorem quantizeSchwartzValue_modelLaplacianSymbolZero (c₀ c₁ : ℂ)
    (H₀ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n 0) →L[ℂ] ↥(zeroQSubmodule n 0))
    (hH₀ : ContDiff ℝ ∞ H₀)
    (H₁ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n 1) →L[ℂ] ↥(zeroQSubmodule n 1))
    (hH₁ : ContDiff ℝ ∞ H₁)
    (u : 𝓢(CoordinateSpace (2 * n), ↥(zeroQSubmodule n 0))) (y : CoordinateSpace (2 * n)) :
    quantizeSchwartzValue (modelLaplacianSymbolZero c₀ c₁ H₀ hH₀ H₁ hH₁).toSymbol.coefficient u y =
      c₀ • H₀ y (u y) + c₁ • modelLaplacianOpZero H₁ u y := by
  rw [modelLaplacianSymbolZero, ClassicalSymbol.toSymbol_add, quantizeSchwartzValue_symbol_add,
    ClassicalSymbol.toSymbol_smul, Symbol.coefficient_smul, quantizeSchwartzValue_smul_left,
    quantizeSchwartzValue_divFormSymbol]
  congr 1
  have hcoeff :
      (ClassicalSymbol.inclusion (m := 2) (m' := 0) 2 (by norm_num)
        (c₀ • ClassicalSymbol.ofSpatial H₀ hH₀)).toSymbol.coefficient =
      fun p ↦ c₀ • H₀ p.1 := by
    funext p
    simp [ClassicalSymbol.toSymbol_inclusion, ClassicalSymbol.toSymbol_smul,
      ClassicalSymbol.toSymbol_ofSpatial]
  rw [hcoeff, quantizeSchwartzValue_comp_fst (fun z ↦ c₀ • H₀ z), smul_apply]

theorem quantizeSchwartzValue_modelLaplacianSymbolSucc (q : ℕ) (c₀ c₁ : ℂ)
    (H₀ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q) →L[ℂ] ↥(zeroQSubmodule n q))
    (hH₀ : ContDiff ℝ ∞ H₀) (hH₀_pos : ∀ y, IsPosDefHermitian (H₀ y))
    (H₁ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n (q + 1)) →L[ℂ] ↥(zeroQSubmodule n (q + 1)))
    (hH₁ : ContDiff ℝ ∞ H₁)
    (H₂ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n (q + 2)) →L[ℂ] ↥(zeroQSubmodule n (q + 2)))
    (hH₂ : ContDiff ℝ ∞ H₂)
    (u : 𝓢(CoordinateSpace (2 * n), ↥(zeroQSubmodule n (q + 1)))) (y : CoordinateSpace (2 * n)) :
    quantizeSchwartzValue
        (modelLaplacianSymbolSucc q c₀ c₁ H₀ hH₀ hH₀_pos H₁ hH₁ H₂ hH₂).toSymbol.coefficient u y =
      c₀ • H₁ y (u y) + c₁ • modelLaplacianOpSucc q H₀ H₁ H₂ u y := by
  rw [modelLaplacianSymbolSucc, ClassicalSymbol.toSymbol_add, quantizeSchwartzValue_symbol_add,
    ClassicalSymbol.toSymbol_smul, Symbol.coefficient_smul, quantizeSchwartzValue_smul_left,
    ClassicalSymbol.toSymbol_add, quantizeSchwartzValue_symbol_add,
    quantizeSchwartzValue_divFormSymbol, quantizeSchwartzValue_divFormSymbol]
  congr 1
  have hcoeff :
      (ClassicalSymbol.inclusion (m := 2) (m' := 0) 2 (by norm_num)
        (c₀ • ClassicalSymbol.ofSpatial H₁ hH₁)).toSymbol.coefficient =
      fun p ↦ c₀ • H₁ p.1 := by
    funext p
    simp [ClassicalSymbol.toSymbol_inclusion, ClassicalSymbol.toSymbol_smul,
      ClassicalSymbol.toSymbol_ofSpatial]
  rw [hcoeff, quantizeSchwartzValue_comp_fst (fun z ↦ c₀ • H₁ z), smul_apply]

/-- Formal self-adjointness of `modelLaplacianOpZero` against compactly supported `C²` forms. -/
theorem integral_inner_modelLaplacianOpZero_eq_of_hasCompactSupport
    {H₁ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n 1) →L[ℂ] ↥(zeroQSubmodule n 1)}
    (hH₁ : ContDiff ℝ 2 H₁) (hH₁sa : ∀ y, IsSelfAdjoint (H₁ y))
    {g u : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n 0)}
    (hg : ContDiff ℝ 2 g) (hu : ContDiff ℝ 2 u) (hgsupp : HasCompactSupport g) :
    ∫ y, ⟪g y, modelLaplacianOpZero H₁ u y⟫_ℂ = ∫ y, ⟪modelLaplacianOpZero H₁ g y, u y⟫_ℂ :=
  integral_inner_divFormOp_eq_of_hasCompactSupport _ hH₁ hH₁sa contDiff_const
    (fun _ ↦ ContinuousLinearMap.adjoint_id) hg hu hgsupp

/-- Formal self-adjointness of `modelLaplacianOpSucc` against compactly supported `C²` forms. -/
theorem integral_inner_modelLaplacianOpSucc_eq_of_hasCompactSupport (q : ℕ)
    {H₀ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q) →L[ℂ] ↥(zeroQSubmodule n q)}
    (hH₀ : ContDiff ℝ 2 H₀) (hH₀pos : ∀ y, IsPosDefHermitian (H₀ y))
    {H₁ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n (q + 1)) →L[ℂ] ↥(zeroQSubmodule n (q + 1))}
    (hH₁ : ContDiff ℝ 2 H₁) (hH₁sa : ∀ y, IsSelfAdjoint (H₁ y))
    {H₂ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n (q + 2)) →L[ℂ] ↥(zeroQSubmodule n (q + 2))}
    (hH₂ : ContDiff ℝ 2 H₂) (hH₂sa : ∀ y, IsSelfAdjoint (H₂ y))
    {g u : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n (q + 1))}
    (hg : ContDiff ℝ 2 g) (hu : ContDiff ℝ 2 u) (hgsupp : HasCompactSupport g) :
    ∫ y, ⟪g y, modelLaplacianOpSucc q H₀ H₁ H₂ u y⟫_ℂ =
      ∫ y, ⟪modelLaplacianOpSucc q H₀ H₁ H₂ g y, u y⟫_ℂ := by
  have hH₀_inv : ContDiff ℝ 2 (fun y ↦ (H₀ y).inverse) :=
    contDiff_iff_contDiffAt.mpr fun y ↦ (hH₀.contDiffAt).clm_inverse (hH₀pos y).isInvertible
  set P₁ := fun j : Fin (2 * n) ↦ modelWedge n (q + 1) (EuclideanSpace.single j 1)
  set P₂ := fun j : Fin (2 * n) ↦ modelInterior n q (EuclideanSpace.single j 1)
  have h1 := integral_inner_divFormOp_eq_of_hasCompactSupport P₁ hH₂ hH₂sa contDiff_const
    (fun _ ↦ ContinuousLinearMap.adjoint_id) hg hu hgsupp
  have h2 := integral_inner_divFormOp_eq_of_hasCompactSupport P₂ hH₀_inv
    (fun y ↦ (hH₀pos y).inverse.1) hH₁ hH₁sa hg hu hgsupp
  let idOp : CoordinateSpace (2 * n) →
      ↥(zeroQSubmodule n (q + 1)) →L[ℂ] ↥(zeroQSubmodule n (q + 1)) :=
    fun _ ↦ ContinuousLinearMap.id ℂ _
  have hint_L1 : Integrable (fun y ↦ ⟪g y, divFormOp P₁ H₂ idOp u y⟫_ℂ) :=
    (hg.continuous.inner (continuous_divFormOp P₁ hH₂ contDiff_const hu))
      |>.integrable_of_hasCompactSupport
      (hasCompactSupport_apply_right (F := fun y v ↦ ⟪v, _⟫_ℂ) (fun _ ↦ inner_zero_left _) hgsupp)
  have hint_L2 :
      Integrable (fun y ↦ ⟪g y, divFormOp P₂ (fun z ↦ (H₀ z).inverse) H₁ u y⟫_ℂ) :=
    (hg.continuous.inner (continuous_divFormOp P₂ hH₀_inv hH₁ hu))
      |>.integrable_of_hasCompactSupport
      (hasCompactSupport_apply_right (F := fun y v ↦ ⟪v, _⟫_ℂ) (fun _ ↦ inner_zero_left _) hgsupp)
  have hint_R1 : Integrable (fun y ↦ ⟪divFormOp P₁ H₂ idOp g y, u y⟫_ℂ) :=
    ((continuous_divFormOp P₁ hH₂ contDiff_const hg).inner hu.continuous)
      |>.integrable_of_hasCompactSupport
      (hasCompactSupport_apply_right (F := fun y v ↦ ⟪v, u y⟫_ℂ) (fun _ ↦ inner_zero_left _)
        (hasCompactSupport_divFormOp P₁ H₂ idOp hgsupp))
  have hint_R2 :
      Integrable (fun y ↦ ⟪divFormOp P₂ (fun z ↦ (H₀ z).inverse) H₁ g y, u y⟫_ℂ) :=
    ((continuous_divFormOp P₂ hH₀_inv hH₁ hg).inner hu.continuous)
      |>.integrable_of_hasCompactSupport
      (hasCompactSupport_apply_right (F := fun y v ↦ ⟪v, u y⟫_ℂ) (fun _ ↦ inner_zero_left _)
        (hasCompactSupport_divFormOp P₂ _ H₁ hgsupp))
  simp_rw [modelLaplacianOpSucc, inner_add_right, inner_add_left]
  rw [integral_add hint_L1 hint_L2, integral_add hint_R1 hint_R2, h1, h2]

private theorem divFormOp_eq_flat_of_eventuallyEq {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {m : ℕ} (P : Fin m → V →L[ℂ] W)
    {M : CoordinateSpace m → W →L[ℂ] W} {K : CoordinateSpace m → V →L[ℂ] V}
    {u : CoordinateSpace m → V} (hu : ContDiff ℝ 2 u) {y : CoordinateSpace m}
    (hM_eq : M =ᶠ[nhds y] fun _ ↦ ContinuousLinearMap.id ℂ W)
    (hK_eq : K =ᶠ[nhds y] fun _ ↦ ContinuousLinearMap.id ℂ V) :
    divFormOp P M K u y =
      - ∑ j : Fin m, ∑ k : Fin m,
        (ContinuousLinearMap.adjoint (P j)) (P k (coordinateDeriv [j, k] u y)) := by
  have hKu_ev : (fun w ↦ K w (u w)) =ᶠ[nhds y] u := hK_eq.mono fun w hw ↦ by simp [hw]
  have hF_ev :
      (fun z ↦ M z (∑ k : Fin m, P k (coordinateDeriv [k] (fun w ↦ K w (u w)) z))) =ᶠ[nhds y]
      fun z ↦ ∑ k : Fin m, P k (coordinateDeriv [k] u z) := by
    have hall : ∀ k : Fin m, coordinateDeriv [k] (fun w ↦ K w (u w)) =ᶠ[nhds y]
        coordinateDeriv [k] u := fun k ↦ hKu_ev.coordinateDeriv [k]
    filter_upwards [hM_eq, Filter.eventually_all.mpr hall] with z hMz hz
    simp [hMz, hz]
  rw [divFormOp, hK_eq.eq_of_nhds, ContinuousLinearMap.id_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(hF_ev.coordinateDeriv [j]).eq_of_nhds]
  have hfn : (fun z ↦ ∑ k : Fin m, P k (coordinateDeriv [k] u z)) =
      ∑ k : Fin m, ((P k).restrictScalars ℝ) ∘ coordinateDeriv [k] u := by funext z; simp
  rw [hfn, coordinateDeriv_sum [j] (fun k _ ↦
    ((P k).restrictScalars ℝ).contDiff.comp (hu.coordinateDeriv_of_le [k] (by norm_num))),
    Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; rw [((P k).restrictScalars ℝ).coordinateDeriv_comp_left [j]
    (hu.coordinateDeriv_of_le [k] (by norm_num)) y]
  change P k (coordinateDeriv [j] (coordinateDeriv [k] u) y) = _
  rw [← coordinateDeriv_append [j] [k]]; rfl

private theorem neg_sum_coordDeriv_eq_flat {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {m : ℕ} (T : Fin m → Fin m → V →L[ℂ] V)
    (hT : ∀ j k : Fin m, T j k + T k j =
      (⟪EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single k (1 : ℝ)⟫_ℝ : ℂ) •
        ContinuousLinearMap.id ℂ V)
    {u : CoordinateSpace m → V} (hu : ContDiff ℝ 2 u) (y : CoordinateSpace m) :
    - ∑ j : Fin m, ∑ k : Fin m, T j k (coordinateDeriv [j, k] u y) =
      -(2 : ℂ)⁻¹ • ∑ j : Fin m, coordinateDeriv [j, j] u y := by
  set S : V := ∑ j : Fin m, ∑ k : Fin m, T j k (coordinateDeriv [j, k] u y)
  have hcomm : S = ∑ j : Fin m, ∑ k : Fin m, T k j (coordinateDeriv [j, k] u y) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [coordinateDeriv_pair_comm hu k j y]
  have h2S : (2 : ℂ) • S = ∑ j : Fin m, coordinateDeriv [j, j] u y := by
    calc (2 : ℂ) • S = S + S := two_smul ℂ S
      _ = ∑ j : Fin m, ∑ k : Fin m, (T j k + T k j) (coordinateDeriv [j, k] u y) := by
          conv_lhs => arg 2; rw [hcomm]
          simp only [S, ← Finset.sum_add_distrib, add_apply]
      _ = ∑ j : Fin m, ∑ k : Fin m,
            (⟪EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single k (1 : ℝ)⟫_ℝ : ℂ) •
              coordinateDeriv [j, k] u y := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hT j k, smul_apply, ContinuousLinearMap.id_apply]
      _ = ∑ j : Fin m, coordinateDeriv [j, j] u y := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [Ne.symm hkj]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [← h2S, neg_smul, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

/-- **Flat-ball reduction in degree `(0, 0)`**: whenever `H₁ = Id` near `y`,
`modelLaplacianOpZero H₁ u y = -(2 : ℂ)⁻¹ • ∑ j, ∂_j ∂_j u y`. -/
theorem modelLaplacianOpZero_eq_flat
    {H₁ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n 1) →L[ℂ] ↥(zeroQSubmodule n 1)}
    {u : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n 0)} (hu : ContDiff ℝ 2 u)
    {y : CoordinateSpace (2 * n)}
    (hH₁_eq : H₁ =ᶠ[nhds y] fun _ ↦ ContinuousLinearMap.id ℂ _) :
    modelLaplacianOpZero H₁ u y =
      -(2 : ℂ)⁻¹ • ∑ j : Fin (2 * n), coordinateDeriv [j, j] u y := by
  rw [modelLaplacianOpZero, divFormOp_eq_flat_of_eventuallyEq _ hu hH₁_eq Filter.EventuallyEq.rfl]
  let T : Fin (2 * n) → Fin (2 * n) → ↥(zeroQSubmodule n 0) →L[ℂ] ↥(zeroQSubmodule n 0) :=
    fun j k ↦ (modelInterior n 0 (EuclideanSpace.single j 1)).comp
      (modelWedge n 0 (EuclideanSpace.single k 1))
  have hT_eq :
      (∑ j : Fin (2 * n), ∑ k : Fin (2 * n),
        (ContinuousLinearMap.adjoint (modelWedge n 0 (EuclideanSpace.single j 1)))
          (modelWedge n 0 (EuclideanSpace.single k 1) (coordinateDeriv [j, k] u y))) =
      ∑ j : Fin (2 * n), ∑ k : Fin (2 * n), T j k (coordinateDeriv [j, k] u y) :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [adjoint_modelWedge]; simp only [T, ContinuousLinearMap.comp_apply]
  rw [hT_eq]; refine neg_sum_coordDeriv_eq_flat T (fun j k ↦ ?_) hu y
  rw [add_comm]; exact modelInterior_modelWedge_zero_polarized n _ _

private theorem divFormOp_add_eq_flat {V W₁ W₂ : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W₁]
    [InnerProductSpace ℂ W₁] [FiniteDimensional ℂ W₁] [NormedAddCommGroup W₂]
    [InnerProductSpace ℂ W₂] [FiniteDimensional ℂ W₂] {m : ℕ}
    (P₁ : Fin m → V →L[ℂ] W₁) (P₂ : Fin m → V →L[ℂ] W₂)
    {M₁ : CoordinateSpace m → W₁ →L[ℂ] W₁} {M₂ : CoordinateSpace m → W₂ →L[ℂ] W₂}
    {K₂ : CoordinateSpace m → V →L[ℂ] V} {u : CoordinateSpace m → V} (hu : ContDiff ℝ 2 u)
    {y : CoordinateSpace m}
    (hM₁ : M₁ =ᶠ[nhds y] fun _ ↦ ContinuousLinearMap.id ℂ W₁)
    (hM₂ : M₂ =ᶠ[nhds y] fun _ ↦ ContinuousLinearMap.id ℂ W₂)
    (hK₂ : K₂ =ᶠ[nhds y] fun _ ↦ ContinuousLinearMap.id ℂ V)
    (hpol : ∀ j k : Fin m,
      ((ContinuousLinearMap.adjoint (P₁ j)).comp (P₁ k) +
          (ContinuousLinearMap.adjoint (P₂ j)).comp (P₂ k)) +
        ((ContinuousLinearMap.adjoint (P₁ k)).comp (P₁ j) +
          (ContinuousLinearMap.adjoint (P₂ k)).comp (P₂ j)) =
        (⟪EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single k (1 : ℝ)⟫_ℝ : ℂ) •
          ContinuousLinearMap.id ℂ V) :
    divFormOp P₁ M₁ (fun _ ↦ ContinuousLinearMap.id ℂ V) u y + divFormOp P₂ M₂ K₂ u y =
      -(2 : ℂ)⁻¹ • ∑ j : Fin m, coordinateDeriv [j, j] u y := by
  rw [divFormOp_eq_flat_of_eventuallyEq P₁ hu hM₁ Filter.EventuallyEq.rfl,
    divFormOp_eq_flat_of_eventuallyEq P₂ hu hM₂ hK₂, ← neg_add]
  have hsum :
      (∑ j, ∑ k, (ContinuousLinearMap.adjoint (P₁ j)) (P₁ k (coordinateDeriv [j, k] u y))) +
      (∑ j, ∑ k, (ContinuousLinearMap.adjoint (P₂ j)) (P₂ k (coordinateDeriv [j, k] u y))) =
      ∑ j, ∑ k, ((ContinuousLinearMap.adjoint (P₁ j)).comp (P₁ k) +
        (ContinuousLinearMap.adjoint (P₂ j)).comp (P₂ k)) (coordinateDeriv [j, k] u y) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ rfl
  rw [hsum]; exact neg_sum_coordDeriv_eq_flat _ hpol hu y

/-- **Flat-ball reduction in degree `(0, q + 1)`**: whenever `H₀, H₁, H₂ = Id` near `y`,
`modelLaplacianOpSucc q H₀ H₁ H₂ u y = -(2 : ℂ)⁻¹ • ∑ j, ∂_j ∂_j u y`. -/
theorem modelLaplacianOpSucc_eq_flat (q : ℕ)
    {H₀ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q) →L[ℂ] ↥(zeroQSubmodule n q)}
    {H₁ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n (q + 1)) →L[ℂ] ↥(zeroQSubmodule n (q + 1))}
    {H₂ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n (q + 2)) →L[ℂ] ↥(zeroQSubmodule n (q + 2))}
    {u : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n (q + 1))} (hu : ContDiff ℝ 2 u)
    {y : CoordinateSpace (2 * n)}
    (hH₀_eq : H₀ =ᶠ[nhds y] fun _ ↦ ContinuousLinearMap.id ℂ _)
    (hH₁_eq : H₁ =ᶠ[nhds y] fun _ ↦ ContinuousLinearMap.id ℂ _)
    (hH₂_eq : H₂ =ᶠ[nhds y] fun _ ↦ ContinuousLinearMap.id ℂ _) :
    modelLaplacianOpSucc q H₀ H₁ H₂ u y =
      -(2 : ℂ)⁻¹ • ∑ j : Fin (2 * n), coordinateDeriv [j, j] u y := by
  have hH₀_inv_eq : (fun z ↦ (H₀ z).inverse) =ᶠ[nhds y] fun _ ↦ ContinuousLinearMap.id ℂ _ :=
    hH₀_eq.mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz, ContinuousLinearMap.inverse_id]
  refine divFormOp_add_eq_flat
    (fun j ↦ modelWedge n (q + 1) (EuclideanSpace.single j 1))
    (fun j ↦ modelInterior n q (EuclideanSpace.single j 1))
    hu hH₂_eq hH₀_inv_eq hH₁_eq fun j k ↦ ?_
  rw [adjoint_modelWedge, adjoint_modelWedge, adjoint_modelInterior, adjoint_modelInterior]
  have hrearr (a b c d : ↥(zeroQSubmodule n (q + 1)) →L[ℂ] ↥(zeroQSubmodule n (q + 1))) :
      (a + b) + (c + d) = (b + c) + (d + a) := by abel
  rw [hrearr]; exact modelWedge_modelInterior_add_polarized n q _ _

end ModelLaplacian

end TauCeti
