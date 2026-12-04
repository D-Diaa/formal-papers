/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic

import Mathlib.Tactic.Linarith
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Symplectic Forms from Skew-Adjoint Operators and Lagrangian Kernels

Characterization of isotropic, coisotropic, and Lagrangian kernels `ker Θ` of bounded linear
boundary operators `Θ : E →L[ℝ] F` on a real Hilbert space `(E, ω)` whose symplectic form is
represented by an invertible skew-adjoint continuous linear operator `Ω : E ≃L[ℝ] E` via
`ω(u, v) = ⟪Ω u, v⟫_ℝ`.

## Main declarations

* `TauCeti.SymplecticForm.ofSkewAdjoint`, `TauCeti.SymplecticForm.ofSkewAdjoint_apply`:
  canonical `SymplecticForm E` induced by an invertible skew-adjoint operator `Ω† = -Ω`.
* `TauCeti.SymplecticForm.orthogonal_ker_ofSkewAdjoint`:
  the symplectic complement of `ker Θ` equals `range (Ω⁻¹ ∘ Θ†)`.
* `TauCeti.SymplecticForm.isCoisotropic_ker_ofSkewAdjoint_iff`:
  `ker Θ` is coisotropic if and only if `Θ ∘ Ω⁻¹ ∘ Θ† = 0`.
* `TauCeti.SymplecticForm.isLagrangian_iff_isCoisotropic_and_finrank`,
  `TauCeti.SymplecticForm.isLagrangian_iff_isIsotropic_and_finrank`:
  half-dimensional coisotropic or isotropic subspaces are Lagrangian.
* `TauCeti.SymplecticForm.isLagrangian_ker_ofSkewAdjoint_iff`:
  on a `2m`-dimensional Hilbert space with `dim F = m`, `ker Θ` is Lagrangian if and only if
  `Θ` is surjective and `Θ ∘ Ω⁻¹ ∘ Θ† = 0`.
* Concrete positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

noncomputable section

open Module
open scoped InnerProductSpace

namespace TauCeti.SymplecticForm

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma ofSkewAdjoint_bilin_symm_neg {Ω : E ≃L[ℝ] E}
    (hΩ : Ω.toContinuousLinearMap.adjoint = -Ω.toContinuousLinearMap) (u v : E) :
    ⟪Ω u, v⟫_ℝ = -⟪u, Ω v⟫_ℝ := by
  have h := ContinuousLinearMap.adjoint_inner_right Ω.toContinuousLinearMap u v
  rw [hΩ, neg_apply, inner_neg_right] at h
  simpa using h.symm

/-- The canonical symplectic form `ω(u, v) = ⟪Ω u, v⟫_ℝ` associated to an invertible skew-adjoint
continuous linear operator `Ω : E ≃L[ℝ] E` (`Ω† = -Ω`) on a real Hilbert space. -/
def ofSkewAdjoint {Ω : E ≃L[ℝ] E}
    (hΩ : Ω.toContinuousLinearMap.adjoint = -Ω.toContinuousLinearMap) : SymplecticForm E where
  toBilinForm := (innerₗ E).compl₁₂ Ω.toLinearMap LinearMap.id
  isAlt u := by
    change ⟪Ω u, u⟫_ℝ = 0
    have h := ofSkewAdjoint_bilin_symm_neg hΩ u u
    rw [real_inner_comm (Ω u) u] at h
    linarith
  nondegenerate := by
    have hrefl : ((innerₗ E).compl₁₂ Ω.toLinearMap LinearMap.id).IsRefl := by
      intro u v huv
      change ⟪Ω u, v⟫_ℝ = 0 at huv
      change ⟪Ω v, u⟫_ℝ = 0
      rw [ofSkewAdjoint_bilin_symm_neg hΩ, real_inner_comm, huv, neg_zero]
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hrefl).mpr ?_
    intro u hu
    have h0 : Ω u = 0 := ext_inner_right ℝ fun v ↦
      (hu v).trans (inner_zero_left _).symm
    exact Ω.injective (h0.trans Ω.map_zero.symm)

@[simp, grind =]
theorem ofSkewAdjoint_apply {Ω : E ≃L[ℝ] E}
    (hΩ : Ω.toContinuousLinearMap.adjoint = -Ω.toContinuousLinearMap) (u v : E) :
    ofSkewAdjoint hΩ u v = ⟪Ω u, v⟫_ℝ := rfl

section Kernel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The symplectic orthogonal complement of `ker Θ` equals `range (Ω⁻¹ ∘ Θ†)` whenever `Θ` takes
values in a finite-dimensional real inner product space (so `range Θ†` is closed). -/
theorem orthogonal_ker_ofSkewAdjoint {Ω : E ≃L[ℝ] E}
    (hΩ : Ω.toContinuousLinearMap.adjoint = -Ω.toContinuousLinearMap) (Θ : E →L[ℝ] F) :
    (ofSkewAdjoint hΩ).orthogonal (LinearMap.ker Θ.toLinearMap) =
      LinearMap.range (Ω.symm.toContinuousLinearMap ∘L Θ.adjoint).toLinearMap := by
  have _ : FiniteDimensional ℝ (LinearMap.range Θ.adjoint.toLinearMap) :=
    LinearMap.finiteDimensional_range Θ.adjoint.toLinearMap
  have hcl : IsClosed (LinearMap.range Θ.adjoint.toLinearMap : Set E) :=
    Submodule.isClosed_of_finiteDimensional _
  have hker_orth : (LinearMap.ker Θ.toLinearMap)ᗮ = LinearMap.range Θ.adjoint.toLinearMap := by
    change Θ.kerᗮ = Θ.adjoint.range
    rw [ContinuousLinearMap.orthogonal_ker, hcl.submodule_topologicalClosure_eq]
  ext x
  rw [mem_orthogonal_iff, LinearMap.mem_range]
  constructor
  · intro hx
    have hx_orth : -(Ω x) ∈ (LinearMap.ker Θ.toLinearMap)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hu' := hx u hu
      rw [ofSkewAdjoint_apply, ofSkewAdjoint_bilin_symm_neg hΩ, neg_eq_zero] at hu'
      rw [inner_neg_right, hu', neg_zero]
    rw [hker_orth, LinearMap.mem_range] at hx_orth
    obtain ⟨y, hy⟩ := hx_orth
    refine ⟨-y, ?_⟩
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    have h1 : Θ.adjoint (-y) = Ω x := by
      change (Θ.adjoint : F →ₗ[ℝ] E) (-y) = Ω x
      rw [map_neg, hy, neg_neg]
    rw [h1]
    exact Ω.symm_apply_apply x
  · rintro ⟨y, rfl⟩ u hu
    rw [ofSkewAdjoint_apply, ofSkewAdjoint_bilin_symm_neg hΩ]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearMap.adjoint_inner_right]
    have hu0 : Θ u = 0 := LinearMap.mem_ker.mp hu
    change -⟪Θ u, y⟫_ℝ = 0
    rw [hu0, inner_zero_left, neg_zero]

/-- **Coisotropy criterion for kernels**: `ker Θ` is coisotropic for `ω(u, v) = ⟪Ω u, v⟫_ℝ` if
and only if `Θ ∘ Ω⁻¹ ∘ Θ† = 0`. -/
theorem isCoisotropic_ker_ofSkewAdjoint_iff {Ω : E ≃L[ℝ] E}
    (hΩ : Ω.toContinuousLinearMap.adjoint = -Ω.toContinuousLinearMap) (Θ : E →L[ℝ] F) :
    (ofSkewAdjoint hΩ).IsCoisotropic (LinearMap.ker Θ.toLinearMap) ↔
      Θ ∘L Ω.symm.toContinuousLinearMap ∘L Θ.adjoint = 0 := by
  rw [isCoisotropic_iff_le, orthogonal_ker_ofSkewAdjoint hΩ Θ, LinearMap.range_le_ker_iff]
  constructor
  · intro h
    ext y
    exact LinearMap.congr_fun h y
  · intro h
    ext y
    exact congrArg (· y) h

end Kernel

end Hilbert

section FiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a `2m`-dimensional symplectic vector space, a subspace is Lagrangian if and only if it is
coisotropic and has dimension `m`. -/
theorem isLagrangian_iff_isCoisotropic_and_finrank (ω : SymplecticForm E) {L : Submodule ℝ E}
    {m : ℕ} (hdim : Module.finrank ℝ E = 2 * m) :
    ω.IsLagrangian L ↔ ω.IsCoisotropic L ∧ Module.finrank ℝ L = m :=
  ⟨fun h ↦ ⟨h.isCoisotropic, by have h2 := h.two_mul_finrank; omega⟩,
    fun ⟨hc, hL⟩ ↦ hc.isLagrangian_of_finrank (by omega)⟩

/-- On a `2m`-dimensional symplectic vector space, a subspace is Lagrangian if and only if it is
isotropic and has dimension `m`. -/
theorem isLagrangian_iff_isIsotropic_and_finrank (ω : SymplecticForm E) {L : Submodule ℝ E}
    {m : ℕ} (hdim : Module.finrank ℝ E = 2 * m) :
    ω.IsLagrangian L ↔ ω.IsIsotropic L ∧ Module.finrank ℝ L = m :=
  ⟨fun h ↦ ⟨h.isIsotropic, by have h2 := h.two_mul_finrank; omega⟩,
    fun ⟨hi, hL⟩ ↦ hi.isLagrangian_of_finrank (by omega)⟩

/-- **Lagrangian criterion for kernels**: on a `2m`-dimensional real Hilbert space `(E, ω)` with
`ω(u, v) = ⟪Ω u, v⟫_ℝ` and `dim F = m`, `ker Θ` is Lagrangian if and only if `Θ` is surjective
and `Θ ∘ Ω⁻¹ ∘ Θ† = 0`. -/
theorem isLagrangian_ker_ofSkewAdjoint_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {Ω : E ≃L[ℝ] E}
    (hΩ : Ω.toContinuousLinearMap.adjoint = -Ω.toContinuousLinearMap) (Θ : E →L[ℝ] F)
    {m : ℕ} (hdimE : Module.finrank ℝ E = 2 * m) (hdimF : Module.finrank ℝ F = m) :
    (ofSkewAdjoint hΩ).IsLagrangian (LinearMap.ker Θ.toLinearMap) ↔
      Function.Surjective Θ ∧ Θ ∘L Ω.symm.toContinuousLinearMap ∘L Θ.adjoint = 0 := by
  rw [isLagrangian_iff_isCoisotropic_and_finrank _ hdimE, isCoisotropic_ker_ofSkewAdjoint_iff hΩ Θ,
    and_comm]
  refine and_congr_left fun _ ↦ ?_
  have hrk := LinearMap.finrank_range_add_finrank_ker Θ.toLinearMap
  constructor
  · intro hker
    have hr : Module.finrank ℝ (LinearMap.range Θ.toLinearMap) = m := by omega
    change Function.Surjective Θ.toLinearMap
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq (hr.trans hdimF.symm)
  · intro hsurj
    have hr : LinearMap.range Θ.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [hr, finrank_top, hdimF] at hrk
    omega

end FiniteDim

section Witnesses

private def rotJ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ !₂[-x 1, x 0]
      invFun := fun x ↦ !₂[x 1, -x 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp }

private lemma rotJ_apply (x : EuclideanSpace ℝ (Fin 2)) :
    rotJ x = !₂[-x 1, x 0] := rfl

private lemma rotJ_adjoint :
    rotJ.toContinuousLinearMap.adjoint = -rotJ.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right, neg_apply, inner_neg_right]
  simp only [ContinuousLinearEquiv.coe_coe, rotJ_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Fin.isValue]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private def projCoord1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ !₂[x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i; simp
      map_smul' := fun c x ↦ by ext i; fin_cases i; simp }

private theorem exists_isLagrangian_ker_euclideanTwo :
    ∃ (Ω : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
      (hΩ : Ω.toContinuousLinearMap.adjoint = -Ω.toContinuousLinearMap)
      (Θ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1)),
      (ofSkewAdjoint hΩ).IsLagrangian (LinearMap.ker Θ.toLinearMap) := by
  refine ⟨rotJ, rotJ_adjoint, projCoord1, ?_⟩
  rw [isLagrangian_ker_ofSkewAdjoint_iff rotJ_adjoint projCoord1 (m := 1)
    (by simp) (by simp)]
  constructor
  · intro y
    refine ⟨!₂[0, y 0], ?_⟩
    ext i
    fin_cases i
    simp [projCoord1]
  · ext y i
    fin_cases i
    have hadj : projCoord1.adjoint y = !₂[0, y 0] := by
      apply ext_inner_right ℝ
      intro z
      rw [ContinuousLinearMap.adjoint_inner_left]
      simp only [projCoord1, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hadj, zero_apply]
    change projCoord1 (rotJ.symm !₂[0, y 0]) 0 = 0
    simp [rotJ, projCoord1]

private theorem exists_not_isLagrangian_ker_euclideanTwo :
    ∃ (Ω : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
      (hΩ : Ω.toContinuousLinearMap.adjoint = -Ω.toContinuousLinearMap)
      (Θ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1)),
      ¬ (ofSkewAdjoint hΩ).IsLagrangian (LinearMap.ker Θ.toLinearMap) := by
  refine ⟨rotJ, rotJ_adjoint, 0, ?_⟩
  rw [isLagrangian_ker_ofSkewAdjoint_iff rotJ_adjoint 0 (m := 1) (by simp) (by simp)]
  intro ⟨hsurj, _⟩
  obtain ⟨x, hx⟩ := hsurj !₂[1]
  have hx0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hx
  simp at hx0

end Witnesses

end TauCeti.SymplecticForm

end
