/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.Analysis.Normed.Operator.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity

/-!
# Method of Continuity and Codimension-1 Fredholm Range Annihilators

This module develops two standard Banach-space functional analysis tools under standard Lean
axioms:

1. **Method of continuity (Gilbarg–Trudinger, Theorem 5.2)** along a convex linear homotopy
   `s ↦ (1 - s) • T₀ + s • T₁` (`s ∈ [0, 1]`): if `T₀` is invertible (or bijective) and every
   convex combination satisfies the uniform a priori lower bound `‖x‖ ≤ C * ‖L_s x‖`, then every
   operator along the homotopy—and in particular `T₁`—is invertible, yielding an explicit
   `ContinuousLinearEquiv` whose inverse satisfies `‖e.symm y‖ ≤ C * ‖y‖`. Both `[RCLike 𝕜]`
   (covering `ℝ` and `ℂ`) and uncoerced `ℝ` forms are provided.
2. **Codimension-1 Fredholm range annihilator**: if `T : E →L[𝕜] F` is Fredholm of index `0` with
   one-dimensional kernel (`Module.finrank 𝕜 T.ker = 1`), then `T.range` is a closed hyperplane in
   `F`, cut out as the kernel of a nonzero continuous linear functional `Λ : F →L[𝕜] 𝕜`. More
   generally, this holds whenever `T.range` is closed and `Module.finrank 𝕜 (F ⧸ T.range) = 1`.
3. **Non-vacuity and sharpness witnesses**: concrete real-line homotopies demonstrating both the
   positive method-of-continuity conclusion and necessity of the uniform lower bound, together
   with a finite-rank Fredholm witness on `ℝ × ℝ` for the codimension-1 annihilator.

## Main declarations

- `ContinuousLinearMap.isInvertible_on_Icc_of_convex_homotopy_rclike`,
  `ContinuousLinearMap.isInvertible_of_convex_homotopy_rclike`,
  `ContinuousLinearMap.equivOfConvexHomotopyRCLike`
- `ContinuousLinearMap.isInvertible_on_Icc_of_convex_homotopy`,
  `ContinuousLinearMap.isInvertible_of_convex_homotopy`,
  `ContinuousLinearMap.equivOfConvexHomotopy`
- `ContinuousLinearMap.finrank_coker_eq_one_of_index_eq_zero`,
  `ContinuousLinearMap.exists_clm_ker_eq_range_of_finrank_coker_eq_one`,
  `ContinuousLinearMap.exists_clm_ker_eq_range_of_isFredholm`
- `ContinuousLinearMap.continuityMethod_witness`,
  `ContinuousLinearMap.continuityMethod_sharpness_witness`,
  `ContinuousLinearMap.fredholm_codimOne_annihilator_witness`
-/

@[expose] public section

namespace ContinuousLinearMap

section ContinuityMethod

section RCLike

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Method of continuity along a convex homotopy (`[RCLike 𝕜]` version, all `s ∈ [0, 1]`)**.
If `T₀ : E →L[𝕜] F` is invertible and the convex homotopy
`L s = ((1 - s : ℝ) : 𝕜) • T₀ + (s : 𝕜) • T₁` satisfies `‖x‖ ≤ C * ‖L s x‖` for all
`s ∈ [0, 1]` and `x : E`, then `L s` is invertible for every `s ∈ [0, 1]`. -/
theorem isInvertible_on_Icc_of_convex_homotopy_rclike
    (T₀ T₁ : E →L[𝕜] F) (h₀ : T₀.IsInvertible) {C : ℝ}
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : E,
      ‖x‖ ≤ C * ‖((((1 - s : ℝ) : 𝕜) • T₀) + (s : 𝕜) • T₁) x‖)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ((((1 - s : ℝ) : 𝕜) • T₀) + (s : 𝕜) • T₁).IsInvertible := by
  let L : ℝ → E →L[𝕜] F := fun t ↦ (((1 - t : ℝ) : 𝕜) • T₀) + (t : 𝕜) • T₁
  have hL : Continuous L := by
    have h1 : Continuous (fun t : ℝ ↦ ((1 - t : ℝ) : 𝕜)) :=
      RCLike.continuous_ofReal.comp (continuous_const.sub continuous_id)
    have h2 : Continuous (fun t : ℝ ↦ (t : 𝕜)) := RCLike.continuous_ofReal
    exact (h1.smul continuous_const).add (h2.smul continuous_const)
  exact isPreconnected_Icc.isInvertible_of_forall_norm_le (L := L) hL.continuousOn hbound
    (Set.left_mem_Icc.2 zero_le_one) hs (by simpa [L] using h₀.surjective)

/-- **Method of continuity along a convex homotopy (`[RCLike 𝕜]` version)**.
Under a uniform a priori estimate `‖x‖ ≤ C * ‖(((1 - s : ℝ) : 𝕜) • T₀ + (s : 𝕜) • T₁) x‖` on
`s ∈ [0, 1]`, invertibility of `T₀` implies invertibility of `T₁`. -/
theorem isInvertible_of_convex_homotopy_rclike
    (T₀ T₁ : E →L[𝕜] F) (h₀ : T₀.IsInvertible) {C : ℝ}
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : E,
      ‖x‖ ≤ C * ‖((((1 - s : ℝ) : 𝕜) • T₀) + (s : 𝕜) • T₁) x‖) :
    T₁.IsInvertible := by
  have h1 := isInvertible_on_Icc_of_convex_homotopy_rclike T₀ T₁ h₀ hbound
    (Set.right_mem_Icc.2 zero_le_one)
  simpa using h1

/-- Explicit `ContinuousLinearEquiv` for `T₁` produced by the method of continuity over
`[RCLike 𝕜]` when `T₀` is bijective and the convex homotopy satisfies a uniform lower bound. -/
noncomputable def equivOfConvexHomotopyRCLike
    (T₀ T₁ : E →L[𝕜] F) (h₀ : Function.Bijective T₀) {C : ℝ}
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : E,
      ‖x‖ ≤ C * ‖((((1 - s : ℝ) : 𝕜) • T₀) + (s : 𝕜) • T₁) x‖) :
    E ≃L[𝕜] F :=
  Classical.choose <| isInvertible_of_convex_homotopy_rclike T₀ T₁
    (isInvertible_of_surjective_of_forall_norm_le (C := C) h₀.surjective fun x ↦ by
      simpa using hbound 0 (Set.left_mem_Icc.2 zero_le_one) x)
    hbound

/-- Coercion of `equivOfConvexHomotopyRCLike` to a continuous linear map is `T₁`. -/
@[simp]
theorem coe_equivOfConvexHomotopyRCLike
    (T₀ T₁ : E →L[𝕜] F) (h₀ : Function.Bijective T₀) {C : ℝ}
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : E,
      ‖x‖ ≤ C * ‖((((1 - s : ℝ) : 𝕜) • T₀) + (s : 𝕜) • T₁) x‖) :
    (equivOfConvexHomotopyRCLike T₀ T₁ h₀ hbound : E →L[𝕜] F) = T₁ :=
  Classical.choose_spec <| isInvertible_of_convex_homotopy_rclike T₀ T₁
    (isInvertible_of_surjective_of_forall_norm_le (C := C) h₀.surjective fun x ↦ by
      simpa using hbound 0 (Set.left_mem_Icc.2 zero_le_one) x)
    hbound

/-- Evaluation of `equivOfConvexHomotopyRCLike` agrees with `T₁`. -/
@[simp]
theorem equivOfConvexHomotopyRCLike_apply
    (T₀ T₁ : E →L[𝕜] F) (h₀ : Function.Bijective T₀) {C : ℝ}
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : E,
      ‖x‖ ≤ C * ‖((((1 - s : ℝ) : 𝕜) • T₀) + (s : 𝕜) • T₁) x‖) (x : E) :
    equivOfConvexHomotopyRCLike T₀ T₁ h₀ hbound x = T₁ x :=
  DFunLike.congr_fun (coe_equivOfConvexHomotopyRCLike T₀ T₁ h₀ hbound) x

/-- Norm bound `‖e.symm y‖ ≤ C * ‖y‖` for the inverse of `equivOfConvexHomotopyRCLike`. -/
theorem norm_equivOfConvexHomotopyRCLike_symm_apply_le
    (T₀ T₁ : E →L[𝕜] F) (h₀ : Function.Bijective T₀) {C : ℝ}
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : E,
      ‖x‖ ≤ C * ‖((((1 - s : ℝ) : 𝕜) • T₀) + (s : 𝕜) • T₁) x‖) (y : F) :
    ‖(equivOfConvexHomotopyRCLike T₀ T₁ h₀ hbound).symm y‖ ≤ C * ‖y‖ := by
  let e := equivOfConvexHomotopyRCLike T₀ T₁ h₀ hbound
  have h1 := hbound 1 (Set.right_mem_Icc.2 zero_le_one) (e.symm y)
  have hT1 : T₁ (e.symm y) = y := by
    rw [← equivOfConvexHomotopyRCLike_apply T₀ T₁ h₀ hbound (e.symm y)]
    exact e.apply_symm_apply y
  simpa [e, hT1] using h1

end RCLike

section Real

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Method of continuity along a convex homotopy (real Banach space version, all
`s ∈ [0, 1]`)**. If `T₀ : E →L[ℝ] F` is invertible and `L s = (1 - s) • T₀ + s • T₁` satisfies
`‖x‖ ≤ C * ‖L s x‖` for all `s ∈ [0, 1]` and `x : E`, then `L s` is invertible for every
`s ∈ [0, 1]`. -/
theorem isInvertible_on_Icc_of_convex_homotopy
    (T₀ T₁ : E →L[ℝ] F) (h₀ : T₀.IsInvertible) {C : ℝ}
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : E, ‖x‖ ≤ C * ‖(((1 - s) • T₀) + s • T₁) x‖)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (((1 - s) • T₀) + s • T₁).IsInvertible :=
  isInvertible_on_Icc_of_convex_homotopy_rclike T₀ T₁ h₀ hbound hs

/-- **Method of continuity** (Gilbarg–Trudinger, Theorem 5.2) along the convex homotopy
`s ↦ (1 - s) • T₀ + s • T₁` on `s ∈ [0, 1]`: if `T₀` is invertible and every convex
combination satisfies `‖x‖ ≤ C * ‖((1 - s) • T₀ + s • T₁) x‖`, then `T₁` is invertible. -/
theorem isInvertible_of_convex_homotopy
    (T₀ T₁ : E →L[ℝ] F) (h₀ : T₀.IsInvertible) {C : ℝ}
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : E, ‖x‖ ≤ C * ‖(((1 - s) • T₀) + s • T₁) x‖) :
    T₁.IsInvertible :=
  isInvertible_of_convex_homotopy_rclike T₀ T₁ h₀ hbound

/-- Explicit `ContinuousLinearEquiv` for `T₁` produced by the method of continuity over `ℝ` when
`T₀` is bijective and the convex homotopy satisfies a uniform lower bound. -/
noncomputable def equivOfConvexHomotopy
    (T₀ T₁ : E →L[ℝ] F) (h₀ : Function.Bijective T₀) {C : ℝ}
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : E, ‖x‖ ≤ C * ‖(((1 - s) • T₀) + s • T₁) x‖) :
    E ≃L[ℝ] F :=
  equivOfConvexHomotopyRCLike T₀ T₁ h₀ hbound

/-- Coercion of `equivOfConvexHomotopy` to a continuous linear map is `T₁`. -/
@[simp]
theorem coe_equivOfConvexHomotopy
    (T₀ T₁ : E →L[ℝ] F) (h₀ : Function.Bijective T₀) {C : ℝ}
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : E, ‖x‖ ≤ C * ‖(((1 - s) • T₀) + s • T₁) x‖) :
    (equivOfConvexHomotopy T₀ T₁ h₀ hbound : E →L[ℝ] F) = T₁ :=
  coe_equivOfConvexHomotopyRCLike T₀ T₁ h₀ hbound

/-- Evaluation of `equivOfConvexHomotopy` agrees with `T₁`. -/
@[simp]
theorem equivOfConvexHomotopy_apply
    (T₀ T₁ : E →L[ℝ] F) (h₀ : Function.Bijective T₀) {C : ℝ}
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : E, ‖x‖ ≤ C * ‖(((1 - s) • T₀) + s • T₁) x‖)
    (x : E) :
    equivOfConvexHomotopy T₀ T₁ h₀ hbound x = T₁ x :=
  equivOfConvexHomotopyRCLike_apply T₀ T₁ h₀ hbound x

/-- Norm bound `‖e.symm y‖ ≤ C * ‖y‖` for the inverse of `equivOfConvexHomotopy`. -/
theorem norm_equivOfConvexHomotopy_symm_apply_le
    (T₀ T₁ : E →L[ℝ] F) (h₀ : Function.Bijective T₀) {C : ℝ}
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : E, ‖x‖ ≤ C * ‖(((1 - s) • T₀) + s • T₁) x‖)
    (y : F) :
    ‖(equivOfConvexHomotopy T₀ T₁ h₀ hbound).symm y‖ ≤ C * ‖y‖ :=
  norm_equivOfConvexHomotopyRCLike_symm_apply_le T₀ T₁ h₀ hbound y

end Real

end ContinuityMethod

section CodimOneAnnihilator

open Module

/-- If a continuous linear map `T : E →L[𝕜] F` has `T.index = 0` and one-dimensional kernel, then
its cokernel `F ⧸ LinearMap.range (T : E →ₗ[𝕜] F)` has dimension `1`. -/
theorem finrank_coker_eq_one_of_index_eq_zero
    {𝕜 E F : Type*} [Ring 𝕜]
    [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
    [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F]
    (T : E →L[𝕜] F) (hidx : T.index = 0)
    (hker : finrank 𝕜 (LinearMap.ker (T : E →ₗ[𝕜] F)) = 1) :
    finrank 𝕜 (F ⧸ LinearMap.range (T : E →ₗ[𝕜] F)) = 1 := by
  have hsub := T.index_eq_finrank_sub
  rw [hidx, hker] at hsub
  omega

/-- Any continuous linear map `T : E →L[𝕜] F` into a normed space over a complete nontrivially
normed field whose range is closed and of codimension `1` has range equal to the kernel of a
nonzero continuous linear functional `Λ : F →L[𝕜] 𝕜`. -/
theorem exists_clm_ker_eq_range_of_finrank_coker_eq_one
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F)
    (hclosed : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F))
    (hcoker : finrank 𝕜 (F ⧸ LinearMap.range (T : E →ₗ[𝕜] F)) = 1) :
    ∃ Λ : F →L[𝕜] 𝕜, Λ ≠ 0 ∧
      LinearMap.ker (Λ : F →ₗ[𝕜] 𝕜) = LinearMap.range (T : E →ₗ[𝕜] F) ∧
      ∀ y : F, y ∈ Set.range T ↔ Λ y = 0 := by
  let R : Submodule 𝕜 F := LinearMap.range (T : E →ₗ[𝕜] F)
  have _ : FiniteDimensional 𝕜 (F ⧸ R) := finite_of_finrank_pos (hcoker ▸ zero_lt_one)
  let _ : NormedAddCommGroup (F ⧸ R) := Submodule.Quotient.normedAddCommGroup R (hS := hclosed)
  let e : (F ⧸ R) ≃ₗ[𝕜] 𝕜 := LinearEquiv.ofFinrankEq (F ⧸ R) 𝕜 (by simpa [R] using hcoker)
  let q : (F ⧸ R) →L[𝕜] 𝕜 := (e : (F ⧸ R) →ₗ[𝕜] 𝕜).toContinuousLinearMap
  let Λ : F →L[𝕜] 𝕜 := q.comp R.mkQL
  have hΛ_apply : ∀ y : F, Λ y = e (R.mkQ y) := fun _ ↦ rfl
  have hΛ_ne : Λ ≠ 0 := by
    obtain ⟨y, hy⟩ := R.mkQ_surjective (e.symm 1)
    intro hzero
    have h1 : Λ y = 0 := by simp [hzero]
    rw [hΛ_apply, hy, e.apply_symm_apply] at h1
    exact one_ne_zero h1
  have hΛ_ker : LinearMap.ker (Λ : F →ₗ[𝕜] 𝕜) = R := by
    ext y
    rw [LinearMap.mem_ker, coe_coe, hΛ_apply, map_eq_zero_iff _ e.injective,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨Λ, hΛ_ne, hΛ_ker, fun y ↦ ?_⟩
  change y ∈ (R : Set F) ↔ Λ y = 0
  rw [← hΛ_ker, SetLike.mem_coe, LinearMap.mem_ker, coe_coe]

/-- **Codimension-1 Fredholm range annihilator**: if `T : E →L[𝕜] F` is Fredholm with
`T.index = 0` and `Module.finrank 𝕜 T.ker = 1`, then there exists a nonzero continuous linear
functional `Λ : F →L[𝕜] 𝕜` such that `ker Λ = range T` (and `y ∈ Set.range T ↔ Λ y = 0`). -/
theorem exists_clm_ker_eq_range_of_isFredholm
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (hF : T.IsFredholm) (hidx : T.index = 0)
    (hker : finrank 𝕜 (LinearMap.ker (T : E →ₗ[𝕜] F)) = 1) :
    ∃ Λ : F →L[𝕜] 𝕜, Λ ≠ 0 ∧
      LinearMap.ker (Λ : F →ₗ[𝕜] 𝕜) = LinearMap.range (T : E →ₗ[𝕜] F) ∧
      ∀ y : F, y ∈ Set.range T ↔ Λ y = 0 :=
  exists_clm_ker_eq_range_of_finrank_coker_eq_one T hF.isClosed_range
    (finrank_coker_eq_one_of_index_eq_zero T hidx hker)

end CodimOneAnnihilator

section Witnesses

/-- **Non-vacuity witness for the method of continuity**: on `ℝ`, `T₀ = id` and `T₁ = 2 • id`
satisfy the uniform bound `‖x‖ ≤ 1 * ‖((1 - s) • T₀ + s • T₁) x‖` for `s ∈ [0, 1]`, yielding
invertibility of `T₁` and the norm bound `‖e.symm y‖ ≤ ‖y‖`. -/
theorem continuityMethod_witness :
    ∃ (T₀ T₁ : ℝ →L[ℝ] ℝ) (h₀ : Function.Bijective T₀)
      (hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ,
        ‖x‖ ≤ (1 : ℝ) * ‖(((1 - s) • T₀) + s • T₁) x‖),
      T₁.IsInvertible ∧
        ∀ y : ℝ, ‖(equivOfConvexHomotopy T₀ T₁ h₀ hbound).symm y‖ ≤ ‖y‖ := by
  let T₀ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let T₁ : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have h₀ : Function.Bijective T₀ := Function.bijective_id
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ,
      ‖x‖ ≤ (1 : ℝ) * ‖(((1 - s) • T₀) + s • T₁) x‖ := by
    intro s hs x
    have heval : (((1 - s) • T₀) + s • T₁) x = (1 + s) * x := by
      simp only [T₀, T₁, add_apply, smul_apply, id_apply, smul_eq_mul]
      ring
    rw [heval, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have h1s : 1 ≤ |1 + s| := by
      have : 1 ≤ 1 + s := by linarith [hs.1]
      rwa [abs_of_nonneg (by linarith)]
    exact le_mul_of_one_le_left (abs_nonneg x) h1s
  refine ⟨T₀, T₁, h₀, hbound,
    isInvertible_of_convex_homotopy T₀ T₁ (ContinuousLinearMap.isInvertible_equiv
      (f := ContinuousLinearEquiv.refl ℝ ℝ)) hbound,
    fun y ↦ ?_⟩
  simpa using norm_equivOfConvexHomotopy_symm_apply_le T₀ T₁ h₀ hbound y

/-- **Sharpness witness for the method of continuity**: without the uniform lower bound on
`s ∈ [0, 1]`, invertibility of `T₀` does not imply invertibility of `T₁`, as shown by `T₀ = id`
and `T₁ = 0` on `ℝ`. -/
theorem continuityMethod_sharpness_witness :
    ∃ (T₀ T₁ : ℝ →L[ℝ] ℝ),
      T₀.IsInvertible ∧ ¬ T₁.IsInvertible ∧
      ¬ ∃ C : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ,
        ‖x‖ ≤ C * ‖(((1 - s) • T₀) + s • T₁) x‖ := by
  refine ⟨ContinuousLinearMap.id ℝ ℝ, 0,
    ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ ℝ), ?_, ?_⟩
  · rw [ContinuousLinearMap.isInvertible_zero_iff]
    intro h
    exact one_ne_zero (h.1.elim (1 : ℝ) 0)
  · rintro ⟨C, hC⟩
    have h1 := hC 1 (Set.right_mem_Icc.2 zero_le_one) (1 : ℝ)
    simp only [sub_self, zero_smul, one_smul, zero_add, zero_apply, norm_zero, mul_zero,
      norm_one] at h1
    linarith

/-- **Non-vacuity witness for the codimension-1 Fredholm range annihilator**: on `ℝ × ℝ`, the
projection `T (x, y) = (x, 0)` is Fredholm of index `0` with one-dimensional kernel, and
`Λ (x, y) = y` cuts out its range. -/
theorem fredholm_codimOne_annihilator_witness :
    ∃ T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      T.IsFredholm ∧ T.index = 0 ∧
      Module.finrank ℝ (LinearMap.ker (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) = 1 ∧
      ∃ Λ : (ℝ × ℝ) →L[ℝ] ℝ, Λ ≠ 0 ∧
        LinearMap.ker (Λ : (ℝ × ℝ) →ₗ[ℝ] ℝ) = LinearMap.range (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) ∧
        ∀ y : ℝ × ℝ, y ∈ Set.range T ↔ Λ y = 0 := by
  let T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hF : T.IsFredholm := ContinuousLinearMap.isFredholm_of_finiteDimensional T
  have hidx : T.index = 0 := by
    rw [T.index_eq_of_finiteDimensional]
    simp
  have hker_eq : LinearMap.ker (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
      LinearMap.range (ContinuousLinearMap.inr ℝ ℝ ℝ : ℝ →ₗ[ℝ] ℝ × ℝ) := by
    ext ⟨x, y⟩
    simp only [LinearMap.mem_ker, coe_coe, T, comp_apply, coe_fst', inl_apply,
      LinearMap.mem_range, inr_apply]
    constructor
    · intro hx
      exact ⟨y, by simpa using (Prod.mk.inj hx).1.symm⟩
    · rintro ⟨z, hz⟩
      have hx : x = 0 := (Prod.mk.inj hz).1.symm
      simp [hx]
  have hinj_inr : Function.Injective (ContinuousLinearMap.inr ℝ ℝ ℝ : ℝ →ₗ[ℝ] ℝ × ℝ) :=
    fun a b h ↦ (Prod.mk.inj h).2
  have hker : Module.finrank ℝ (LinearMap.ker (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) = 1 := by
    rw [hker_eq, LinearMap.finrank_range_of_inj hinj_inr]
    simp
  exact ⟨T, hF, hidx, hker, exists_clm_ker_eq_range_of_isFredholm T hF hidx hker⟩

end Witnesses

end ContinuousLinearMap

end
