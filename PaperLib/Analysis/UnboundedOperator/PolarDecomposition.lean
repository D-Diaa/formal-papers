/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.GraphResolvent

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import TauCeti.Analysis.InnerProductSpace.LinearPMap.PairShift
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint

/-!
# Modulus and Polar Decomposition of Unbounded Operators

This module constructs the nonnegative self-adjoint modulus `|T| = (T† T)^{1/2}` and the canonical
polar decomposition `T = V |T|` for closed, densely defined partial linear maps
`T : H₁ →ₗ.[𝕜] H₂` between Hilbert spaces over any `RCLike` scalar field `𝕜` (covering both `ℝ`
and `ℂ`), using the contractive graph resolvent `B = (I + T† T)⁻¹` and `S = (I + T† T)^{-1/2}`
from `PaperLib.Analysis.UnboundedOperator.GraphResolvent`.

## Main declarations

* `LinearPMap.modulus`: the nonnegative self-adjoint modulus `|T| = (T† T)^{1/2}` on `T.domain`,
  satisfying `PaperLib.LinearPMap.pcomp |T| |T| = T.adjointComp` (`modulus_pcomp_modulus_eq`),
  `‖|T| x‖ = ‖T x‖` (`norm_modulus_apply_eq`), `|T|.ker = T.ker` (`ker_modulus_eq`),
  `(PaperLib.LinearPMap.range |T|).topologicalClosure = T.kerᗮ`
  (`topologicalClosure_range_modulus_eq`), and uniqueness among nonnegative self-adjoint square
  roots of `T† T` (`eq_modulus_of_isSelfAdjoint_of_isNonnegative_of_pcomp_eq`).
* `LinearPMap.polarFactor`: the unique partial isometry `V : H₁ →L[𝕜] H₂` with initial space
  `T.kerᗮ`, final space `(PaperLib.LinearPMap.range T).topologicalClosure`, and
  `PaperLib.LinearPMap.pcomp (V.toPMap ⊤) T.modulus = T`, together with
  `T† = PaperLib.LinearPMap.pcomp T.modulus (V.adjoint.toPMap ⊤)` and
  `T†.modulus = PaperLib.LinearPMap.pcomp (V.toPMap ⊤) (PaperLib.LinearPMap.pcomp T.modulus
    (V.adjoint.toPMap ⊤))`.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill (1991), Chapter 13, Theorems 13.31–13.32.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012), Chapter 7.
* J. Weidmann, *Linear Operators in Hilbert Spaces*, Springer (1980), Chapter 7.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace LinearPMap

namespace LinearPMap

attribute [local instance] ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower

private theorem mul_apply_apply {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (f g : E →L[𝕜] E) (x : E) : (f * g) x = f (g x) := rfl

private theorem adjoint_adjoint_apply_of_isClosed {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed) (hd : Dense (T.domain : Set H₁)) (x : H₁)
    (hx1 : x ∈ T††.domain) (hx2 : x ∈ T.domain) : T†† ⟨x, hx1⟩ = T ⟨x, hx2⟩ := by
  have h : ∀ (S : H₁ →ₗ.[𝕜] H₂) (hS : S = T) (hxS : x ∈ S.domain), S ⟨x, hxS⟩ = T ⟨x, hx2⟩ := by
    rintro S rfl hxS; rfl
  exact h T†† (hT.adjoint_adjoint hd) hx1

private def toAdjCompDom {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed) (hd : Dense (T.domain : Set H₁)) (y : H₁) :
    T.adjointComp.domain :=
  ⟨T.invOneAddAdjointComp y, T.invOneAddAdjointComp_mem_adjointComp_domain hT hd y⟩

private theorem toAdjCompDom_add_adjointComp {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed) (hd : Dense (T.domain : Set H₁)) (y : H₁) :
    (toAdjCompDom hT hd y : H₁) + T.adjointComp (toAdjCompDom hT hd y) = y :=
  T.apply_add_adjointComp_invOneAddAdjointComp hT hd y

private def toDomOfSqrt {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed) (hd : Dense (T.domain : Set H₁)) (y : H₁) : T.domain :=
  ⟨T.sqrtInvOneAddAdjointComp y, T.sqrtInvOneAddAdjointComp_mem_domain hT hd y⟩

/-! ### Modulus `|T| = (T† T)^{1/2}` -/

section Modulus

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- The modulus `|T| = (T† T)^{1/2}` of a closed densely defined partial linear map
`T : H₁ →ₗ.[𝕜] H₂`, defined on `T.domain` by `|T|(S y) = CFC.sqrt (1 - B) y` where
`B = (I + T† T)⁻¹` and `S = B^{1/2}`, and defaulting to `⊥` outside the closed densely defined
case. -/
def modulus (T : H₁ →ₗ.[𝕜] H₂) : H₁ →ₗ.[𝕜] H₁ :=
  @dite _ (T.IsClosed ∧ Dense (T.domain : Set H₁)) (Classical.propDecidable _)
    (fun h ↦
      let e : H₁ ≃ₗ[𝕜] T.domain :=
        (LinearEquiv.ofBijective T.sqrtInvOneAddAdjointComp.rangeRestrict
          ⟨fun _ _ hy ↦ T.sqrtInvOneAddAdjointComp_injective h.1 h.2 (congrArg Subtype.val hy),
            LinearMap.surjective_rangeRestrict (T.sqrtInvOneAddAdjointComp : H₁ →ₗ[𝕜] H₁)⟩).trans
          (LinearEquiv.ofEq _ _ (T.range_sqrtInvOneAddAdjointComp_eq_domain h.1 h.2))
      { domain := T.domain
        toFun := (CFC.sqrt (1 - T.invOneAddAdjointComp)).toLinearMap.comp e.symm.toLinearMap })
    (fun _ ↦ ⊥)

/-- Outside the closed densely defined case, `T.modulus` defaults to `⊥`. -/
theorem modulus_eq_bot_of_not {T : H₁ →ₗ.[𝕜] H₂}
    (h : ¬(T.IsClosed ∧ Dense (T.domain : Set H₁))) : T.modulus = ⊥ := by
  unfold modulus; exact dite_eq_right h

/-- For closed densely defined `T`, `T.modulus.domain = T.domain`. -/
theorem modulus_domain_eq {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) : T.modulus.domain = T.domain := by
  unfold modulus; rw [dite_eq_left ⟨hT, hd⟩]

private abbrev domToMod {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (x : T.domain) : T.modulus.domain :=
  ⟨(x : H₁), (T.modulus_domain_eq hT hd).symm ▸ x.2⟩

private abbrev modToDom {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (x : T.modulus.domain) : T.domain :=
  ⟨(x : H₁), (T.modulus_domain_eq hT hd) ▸ x.2⟩

/-- Evaluation of `|T|` on `S y = T.sqrtInvOneAddAdjointComp y` equals `CFC.sqrt (1 - B) y`. -/
@[simp]
theorem modulus_apply_sqrtInvOneAddAdjointComp {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (y : H₁) :
    T.modulus ⟨T.sqrtInvOneAddAdjointComp y,
      (T.modulus_domain_eq hT hd).symm ▸ T.sqrtInvOneAddAdjointComp_mem_domain hT hd y⟩ =
      CFC.sqrt (1 - T.invOneAddAdjointComp) y := by
  let e : H₁ ≃ₗ[𝕜] T.domain :=
    (LinearEquiv.ofBijective T.sqrtInvOneAddAdjointComp.rangeRestrict
      ⟨fun _ _ hy ↦ T.sqrtInvOneAddAdjointComp_injective hT hd (congrArg Subtype.val hy),
        LinearMap.surjective_rangeRestrict (T.sqrtInvOneAddAdjointComp : H₁ →ₗ[𝕜] H₁)⟩).trans
      (LinearEquiv.ofEq _ _ (T.range_sqrtInvOneAddAdjointComp_eq_domain hT hd))
  let M : H₁ →ₗ.[𝕜] H₁ :=
    { domain := T.domain
      toFun := (CFC.sqrt (1 - T.invOneAddAdjointComp)).toLinearMap.comp e.symm.toLinearMap }
  have h1 : T.modulus = M := by unfold modulus; exact dite_eq_left ⟨hT, hd⟩
  have happly : ∀ (S : H₁ →ₗ.[𝕜] H₁) (hS : S = M) (hxS : T.sqrtInvOneAddAdjointComp y ∈ S.domain),
      S ⟨T.sqrtInvOneAddAdjointComp y, hxS⟩ =
        CFC.sqrt (1 - T.invOneAddAdjointComp) (e.symm (e y)) := by
    rintro S rfl hxS; rfl
  rw [happly T.modulus h1 _, e.symm_apply_apply]

private theorem exists_sqrt_preimage_domain {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (x : T.domain) :
    ∃ y : H₁, T.sqrtInvOneAddAdjointComp y = (x : H₁) := by
  have hx : (x : H₁) ∈ T.sqrtInvOneAddAdjointComp.range := by
    rw [T.range_sqrtInvOneAddAdjointComp_eq_domain hT hd]; exact x.2
  exact LinearMap.mem_range.mp hx

private theorem modulus_apply_of_sqrt_eq {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (x : T.modulus.domain) {y : H₁}
    (hy : T.sqrtInvOneAddAdjointComp y = (x : H₁)) :
    T.modulus x = CFC.sqrt (1 - T.invOneAddAdjointComp) y := by
  have hx_eq : (⟨T.sqrtInvOneAddAdjointComp y,
      (T.modulus_domain_eq hT hd).symm ▸ T.sqrtInvOneAddAdjointComp_mem_domain hT hd y⟩ :
      T.modulus.domain) = x := Subtype.ext hy
  rw [← hx_eq, T.modulus_apply_sqrtInvOneAddAdjointComp hT hd y]

/-- Norm equality `‖|T| x‖ = ‖T x‖` on `T.domain`. -/
theorem norm_modulus_apply_eq {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (x : T.domain) :
    ‖T.modulus ⟨(x : H₁), (T.modulus_domain_eq hT hd).symm ▸ x.2⟩‖ = ‖T x‖ := by
  obtain ⟨y, hy⟩ := exists_sqrt_preimage_domain hT hd x
  have hmod_eq := modulus_apply_of_sqrt_eq hT hd (domToMod hT hd x) hy
  let R := CFC.sqrt (1 - T.invOneAddAdjointComp)
  have hRsymm : (R : H₁ →ₗ[𝕜] H₁).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (CFC.sqrt_nonneg (1 - T.invOneAddAdjointComp)).isSelfAdjoint
  have hSsymm : (T.sqrtInvOneAddAdjointComp : H₁ →ₗ[𝕜] H₁).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp T.isSelfAdjoint_sqrtInvOneAddAdjointComp
  have hRsq : ‖R y‖ ^ 2 = ‖y‖ ^ 2 - ‖T.sqrtInvOneAddAdjointComp y‖ ^ 2 := by
    calc ‖R y‖ ^ 2 = RCLike.re ⟪R y, R y⟫_𝕜 := (inner_self_eq_norm_sq _).symm
      _ = RCLike.re ⟪(R * R) y, y⟫_𝕜 := by
            rw [mul_apply_apply]; exact congrArg RCLike.re (hRsymm (R y) y).symm
      _ = RCLike.re ⟪(1 - T.invOneAddAdjointComp) y, y⟫_𝕜 := by
            rw [sqrt_one_sub_invOneAddAdjointComp_sq hT hd]
      _ = ‖y‖ ^ 2 -
            RCLike.re ⟪(T.sqrtInvOneAddAdjointComp * T.sqrtInvOneAddAdjointComp) y, y⟫_𝕜 := by
            rw [_root_.sub_apply, one_apply_eq_self, inner_sub_left, _root_.map_sub,
              inner_self_eq_norm_sq, T.sqrtInvOneAddAdjointComp_sq hT hd]
      _ = ‖y‖ ^ 2 - ‖T.sqrtInvOneAddAdjointComp y‖ ^ 2 := by
            have hSadj : T.sqrtInvOneAddAdjointComp.adjoint = T.sqrtInvOneAddAdjointComp :=
              (ContinuousLinearMap.star_eq_adjoint _).symm.trans
                T.isSelfAdjoint_sqrtInvOneAddAdjointComp
            rw [mul_apply_apply, ← ContinuousLinearMap.adjoint_inner_right, hSadj,
              inner_self_eq_norm_sq]
  have hpyth := T.norm_sq_sqrtInvOneAddAdjointComp_add_apply hT hd y
  have hx_eq : toDomOfSqrt hT hd y = x := Subtype.ext hy
  change ‖T.sqrtInvOneAddAdjointComp y‖ ^ 2 + ‖T (toDomOfSqrt hT hd y)‖ ^ 2 = ‖y‖ ^ 2 at hpyth
  rw [hx_eq] at hpyth
  have hsq : ‖T.modulus (domToMod hT hd x)‖ ^ 2 = ‖T x‖ ^ 2 := by
    rw [hmod_eq]; change ‖R y‖ ^ 2 = ‖T x‖ ^ 2; linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The modulus `|T|` is nonnegative (`0 ≤ RCLike.re ⟪x, |T| x⟫`). -/
theorem isNonnegative_modulus {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) : T.modulus.IsNonnegative := by
  intro x
  obtain ⟨y, hy⟩ := exists_sqrt_preimage_domain hT hd (modToDom hT hd x)
  have hx_eq : (x : H₁) = T.sqrtInvOneAddAdjointComp y := hy.symm
  rw [zero_mul, hx_eq, modulus_apply_of_sqrt_eq hT hd x hy]
  let R := CFC.sqrt (1 - T.invOneAddAdjointComp)
  have hSR_nonneg : 0 ≤ T.sqrtInvOneAddAdjointComp * R := by
    dsimp only [R]
    rw [cfc_sqrt_invOneAddAdjointComp_eq hT hd, cfc_sqrt_one_sub_eq hT hd,
      ← cfc_mul Real.sqrt (fun t : ℝ ↦ Real.sqrt (1 - t)) T.invOneAddAdjointComp]
    exact cfc_nonneg fun t _ ↦ mul_nonneg (Real.sqrt_nonneg t) (Real.sqrt_nonneg (1 - t))
  have hSsymm : (T.sqrtInvOneAddAdjointComp : H₁ →ₗ[𝕜] H₁).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp T.isSelfAdjoint_sqrtInvOneAddAdjointComp
  rw [show RCLike.re ⟪T.sqrtInvOneAddAdjointComp y, R y⟫_𝕜 =
      RCLike.re ⟪(T.sqrtInvOneAddAdjointComp * R) y, y⟫_𝕜 by
    rw [mul_apply_apply, inner_re_symm (T.sqrtInvOneAddAdjointComp (R y)) y]
    exact congrArg RCLike.re (hSsymm y (R y))]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hSR_nonneg).re_inner_nonneg_left y

/-- **Self-adjointness of the modulus.** For closed densely defined `T`, `|T|` is self-adjoint. -/
theorem isSelfAdjoint_modulus {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) : IsSelfAdjoint T.modulus := by
  let S := T.sqrtInvOneAddAdjointComp
  let R := CFC.sqrt (1 - T.invOneAddAdjointComp)
  have hSadj : S.adjoint = S :=
    (ContinuousLinearMap.star_eq_adjoint _).symm.trans T.isSelfAdjoint_sqrtInvOneAddAdjointComp
  have hRadj : R.adjoint = R :=
    (ContinuousLinearMap.star_eq_adjoint _).symm.trans
      (CFC.sqrt_nonneg (1 - T.invOneAddAdjointComp)).isSelfAdjoint
  have hcomm := sqrtInvOneAddAdjointComp_comm_sqrt_one_sub hT hd
  have hfa : T.modulus.IsFormalAdjoint T.modulus := by
    intro x₁ x₂
    obtain ⟨y₁, hy₁⟩ := exists_sqrt_preimage_domain hT hd (modToDom hT hd x₁)
    obtain ⟨y₂, hy₂⟩ := exists_sqrt_preimage_domain hT hd (modToDom hT hd x₂)
    rw [modulus_apply_of_sqrt_eq hT hd x₁ hy₁, modulus_apply_of_sqrt_eq hT hd x₂ hy₂,
      ← hy₁, ← hy₂]
    change ⟪R y₁, S y₂⟫_𝕜 = ⟪S y₁, R y₂⟫_𝕜
    rw [← ContinuousLinearMap.adjoint_inner_right, hRadj, ← mul_apply_apply, ← hcomm,
      mul_apply_apply, ← ContinuousLinearMap.adjoint_inner_left, hSadj]
  refine hfa.isSelfAdjoint_of_surjective_pairShift one_ne_zero fun ⟨u, v⟩ ↦ ?_
  let y₁ : H₁ := S u + R v
  let y₂ : H₁ := -R u + S v
  let x₁ := domToMod hT hd (toDomOfSqrt hT hd y₁)
  let x₂ := domToMod hT hd (toDomOfSqrt hT hd y₂)
  have hsum : S * S + R * R = 1 := by
    rw [T.sqrtInvOneAddAdjointComp_sq hT hd, sqrt_one_sub_invOneAddAdjointComp_sq hT hd,
      add_sub_cancel]
  have hSR : ∀ w : H₁, S (R w) = R (S w) := fun w ↦ by
    rw [← mul_apply_apply, hcomm, mul_apply_apply]
  have hsum_apply : ∀ w : H₁, S (S w) + R (R w) = w := fun w ↦ by
    simpa [mul_apply_apply] using congrFun (congrArg DFunLike.coe hsum) w
  refine ⟨(x₁, x₂), Prod.ext ?_ ?_⟩
  · simp only [x₁, x₂, pairShift_apply]
    dsimp only [domToMod, toDomOfSqrt]
    rw [T.modulus_apply_sqrtInvOneAddAdjointComp hT hd y₂, RCLike.ofReal_one, one_smul]
    change S (S u + R v) - R (-R u + S v) = u
    rw [_root_.map_add S, _root_.map_add R, _root_.map_neg R, hSR v]
    calc S (S u) + R (S v) - (-R (R u) + R (S v)) = S (S u) + R (R u) := by abel
      _ = u := hsum_apply u
  · simp only [x₁, x₂, pairShift_apply]
    dsimp only [domToMod, toDomOfSqrt]
    rw [T.modulus_apply_sqrtInvOneAddAdjointComp hT hd y₁, RCLike.ofReal_one, one_smul]
    change R (S u + R v) + S (-R u + S v) = v
    rw [_root_.map_add R, _root_.map_add S, _root_.map_neg S, hSR u]
    calc R (S u) + R (R v) + (-R (S u) + S (S v)) = S (S v) + R (R v) := by abel
      _ = v := hsum_apply v

/-- **Square identity `|T|^2 = T† T`.** -/
theorem modulus_pcomp_modulus_eq {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) :
    PaperLib.LinearPMap.pcomp T.modulus T.modulus = T.adjointComp := by
  let B := T.invOneAddAdjointComp
  let S := T.sqrtInvOneAddAdjointComp
  let R := CFC.sqrt (1 - B)
  have hSR : ∀ w : H₁, S (R w) = R (S w) := fun w ↦ by
    rw [← mul_apply_apply, sqrtInvOneAddAdjointComp_comm_sqrt_one_sub hT hd, mul_apply_apply]
  have hS2 : ∀ w : H₁, S (S w) = B w := fun w ↦ by
    dsimp only [B, S]; rw [← mul_apply_apply, T.sqrtInvOneAddAdjointComp_sq hT hd]
  have hR2 : ∀ w : H₁, R (R w) = w - B w := fun w ↦ by
    dsimp only [B, R]
    rw [← mul_apply_apply, sqrt_one_sub_invOneAddAdjointComp_sq hT hd, _root_.sub_apply,
      one_apply_eq_self]
  refine LinearPMap.ext (Submodule.ext fun x ↦ ?_) fun x hx₁ hx₂ ↦ ?_
  · constructor
    · intro hx_dom
      obtain ⟨hx, hmx⟩ := PaperLib.LinearPMap.mem_pcomp_domain.mp hx_dom
      obtain ⟨y, hy⟩ := exists_sqrt_preimage_domain hT hd (modToDom hT hd ⟨x, hx⟩)
      have hmy := modulus_apply_of_sqrt_eq hT hd ⟨x, hx⟩ hy
      obtain ⟨z, hz⟩ := exists_sqrt_preimage_domain hT hd
        (modToDom hT hd ⟨R y, by rw [← hmy]; exact hmx⟩)
      have hBw : B (S y + R z) = x := by
        rw [← hS2, _root_.map_add S, hSR z, hz]
        change S (S (S y) + R (R y)) = x
        rw [hS2 y, hR2 y, add_sub_cancel, hy]
      rw [← hBw]; exact T.invOneAddAdjointComp_mem_adjointComp_domain hT hd _
    · intro hx
      obtain ⟨w, hw⟩ := LinearMap.mem_range.mp
        ((T.range_invOneAddAdjointComp_eq_adjointComp_domain hT hd).symm ▸ hx)
      have hx_dom : x ∈ T.modulus.domain :=
        (T.modulus_domain_eq hT hd).symm ▸ T.adjointComp_domain_le hx
      have hmx : T.modulus ⟨x, hx_dom⟩ = S (R w) := by
        have h1 : (⟨x, hx_dom⟩ : T.modulus.domain) = domToMod hT hd (toDomOfSqrt hT hd (S w)) :=
          Subtype.ext (hw.symm.trans (hS2 w).symm)
        rw [congrArg T.modulus h1]
        dsimp only [domToMod, toDomOfSqrt]
        rw [T.modulus_apply_sqrtInvOneAddAdjointComp hT hd (S w), hSR w]
      refine PaperLib.LinearPMap.mem_pcomp_domain.mpr ⟨hx_dom, ?_⟩
      rw [hmx]
      exact (T.modulus_domain_eq hT hd).symm ▸ T.sqrtInvOneAddAdjointComp_mem_domain hT hd _
  · obtain ⟨hx1_dom, hx1_im⟩ := PaperLib.LinearPMap.mem_pcomp_domain.mp hx₁
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp
      ((T.range_invOneAddAdjointComp_eq_adjointComp_domain hT hd).symm ▸ hx₂)
    have hmx : T.modulus ⟨x, hx1_dom⟩ = S (R w) := by
      have h1 : (⟨x, hx1_dom⟩ : T.modulus.domain) = domToMod hT hd (toDomOfSqrt hT hd (S w)) :=
        Subtype.ext (hw.symm.trans (hS2 w).symm)
      rw [congrArg T.modulus h1]
      dsimp only [domToMod, toDomOfSqrt]
      rw [T.modulus_apply_sqrtInvOneAddAdjointComp hT hd (S w), hSR w]
    have h2 : (⟨T.modulus ⟨x, hx1_dom⟩, hx1_im⟩ : T.modulus.domain) =
        domToMod hT hd (toDomOfSqrt hT hd (R w)) := Subtype.ext hmx
    rw [PaperLib.LinearPMap.pcomp_apply_mk hx1_dom hx1_im, congrArg T.modulus h2]
    dsimp only [domToMod, toDomOfSqrt]
    rw [T.modulus_apply_sqrtInvOneAddAdjointComp hT hd (R w), hR2 w]
    have hsub := eq_sub_of_add_eq' (toAdjCompDom_add_adjointComp hT hd w)
    dsimp only [toAdjCompDom] at hsub
    rw [← hsub]; congr 1; exact Subtype.ext hw

/-- `|T|.ker = T.ker` for closed densely defined `T`. -/
theorem ker_modulus_eq {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) : T.modulus.ker = T.ker := by
  ext x
  simp only [mem_ker_iff]
  refine ⟨fun ⟨u, hux, hu0⟩ ↦ ⟨modToDom hT hd u, hux, norm_eq_zero.mp ?_⟩,
    fun ⟨u, hux, hu0⟩ ↦ ⟨domToMod hT hd u, hux, norm_eq_zero.mp ?_⟩⟩
  · have h1 : domToMod hT hd (modToDom hT hd u) = u := Subtype.ext rfl
    rw [← T.norm_modulus_apply_eq hT hd (modToDom hT hd u), congrArg T.modulus h1, hu0, norm_zero]
  · rw [T.norm_modulus_apply_eq hT hd u, hu0, norm_zero]

/-- `(PaperLib.LinearPMap.range |T|).topologicalClosure = T.kerᗮ` for closed densely defined `T`.
-/
theorem topologicalClosure_range_modulus_eq {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) :
    (PaperLib.LinearPMap.range T.modulus).topologicalClosure = T.kerᗮ := by
  have hd_mod : Dense (T.modulus.domain : Set H₁) := by
    rw [T.modulus_domain_eq hT hd]; exact hd
  rw [T.modulus.topologicalClosure_range_eq_orthogonal_ker_adjoint hd_mod,
    isSelfAdjoint_def.mp (T.isSelfAdjoint_modulus hT hd), T.ker_modulus_eq hT hd]

omit [CompleteSpace H₁] in
private theorem eq_zero_of_isFormalAdjoint_of_isNonnegative_of_re_inner_eq_zero
    {A : H₁ →ₗ.[𝕜] H₁} (hd : Dense (A.domain : Set H₁))
    (hsym : A.IsFormalAdjoint A) (hnn : A.IsNonnegative)
    (x : A.domain) (h0 : RCLike.re ⟪(x : H₁), A x⟫_𝕜 = 0) : A x = 0 := by
  have hre : ∀ y : A.domain, RCLike.re ⟪(y : H₁), A x⟫_𝕜 = 0 := by
    intro y
    let α : ℝ := RCLike.re ⟪(y : H₁), A x⟫_𝕜
    let β : ℝ := RCLike.re ⟪(y : H₁), A y⟫_𝕜
    have hβ : 0 ≤ β := by simpa [β] using hnn y
    let t : ℝ := -α / (β + 1)
    have hquad := hnn (x + (t : 𝕜) • y)
    have hsym_re : RCLike.re ⟪(x : H₁), A y⟫_𝕜 = α := by rw [← hsym x y, inner_re_symm]
    have hexp : RCLike.re ⟪((x + (t : 𝕜) • y : A.domain) : H₁), A (x + (t : 𝕜) • y)⟫_𝕜 =
        2 * t * α + t ^ 2 * β := by
      simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, inner_add_left,
        inner_add_right, inner_smul_left, inner_smul_right, _root_.map_add, RCLike.conj_ofReal,
        RCLike.re_ofReal_mul, h0, hsym_re]
      dsimp only [α, β]; ring
    rw [zero_mul, hexp] at hquad
    have hden : 0 < β + 1 := by linarith
    have hmul : 0 ≤ (β + 1) ^ 2 * (2 * t * α + t ^ 2 * β) := by positivity
    have hsimp : (β + 1) ^ 2 * (2 * t * α + t ^ 2 * β) = -(α ^ 2 * (β + 2)) := by
      dsimp only [t]; field_simp; ring
    rw [hsimp] at hmul
    have hα2 : α ^ 2 ≤ 0 := by nlinarith
    exact sq_eq_zero_iff.mp (le_antisymm hα2 (sq_nonneg α))
  refine ext_inner_left 𝕜 fun z ↦ ?_
  refine hd.denseRange_val.induction_on z
    (isClosed_eq (continuous_inner.comp (continuous_id.prodMk continuous_const))
      (continuous_inner.comp (continuous_id.prodMk continuous_const))) fun w ↦ ?_
  rw [inner_zero_right]
  have h1 := hre w
  rcases RCLike.I_mul_I (K := 𝕜) with hI0 | hI1
  · refine RCLike.ext (h1.trans RCLike.zero_re.symm) ?_
    have hz := RCLike.re_add_im ⟪(w : H₁), A x⟫_𝕜
    rw [hI0, mul_zero, add_zero, h1, RCLike.ofReal_zero] at hz
    have := congrArg RCLike.im hz.symm
    simpa using this
  · have h2 := hre ((RCLike.I : 𝕜) • w)
    rw [Submodule.coe_smul, inner_smul_left, RCLike.conj_I, neg_mul, _root_.map_neg,
      RCLike.I_mul_re (K := 𝕜)] at h2
    exact RCLike.ext (h1.trans RCLike.zero_re.symm)
      ((neg_eq_zero.mp (neg_eq_zero.mp h2)).trans RCLike.zero_im.symm)

/-- If `A` is self-adjoint and nonnegative, then `|A| = A`. -/
theorem modulus_eq_self_of_isSelfAdjoint_of_isNonnegative {A : H₁ →ₗ.[𝕜] H₁}
    (hA : IsSelfAdjoint A) (hnn : A.IsNonnegative) : A.modulus = A := by
  have hcl : A.IsClosed := hA.isClosed
  have hd : Dense (A.domain : Set H₁) := hA.dense_domain
  have hAadj : A† = A := isSelfAdjoint_def.mp hA
  have hBG : ∀ p ∈ A.graph, (A.invOneAddAdjointComp p.1, A.invOneAddAdjointComp p.2) ∈ A.graph := by
    rintro ⟨x, y⟩ hp
    obtain ⟨ux, hux1, hux2⟩ := A.mem_graph_iff.mp hp
    dsimp only at hux1 hux2
    obtain ⟨hdom, hval⟩ := A.le_pcomp_invOneAddAdjointComp hcl hd
    rw [hAadj] at hdom hval
    have hdom_mem :
        (ux : H₁) ∈ (PaperLib.LinearPMap.pcomp
          (A.invOneAddAdjointComp.toLinearMap.toPMap ⊤) A).domain :=
      PaperLib.LinearPMap.mem_pcomp_domain.mpr ⟨ux.2, Submodule.mem_top⟩
    have h1 := hdom hdom_mem
    obtain ⟨_, hub_im⟩ := PaperLib.LinearPMap.mem_pcomp_domain.mp h1
    have hBu_dom : A.invOneAddAdjointComp ux ∈ A.domain := hub_im
    rw [A.mem_graph_iff]
    refine ⟨⟨A.invOneAddAdjointComp ux, hBu_dom⟩, by dsimp only; rw [hux1], ?_⟩
    have heq := hval (x := ⟨(ux : H₁), hdom_mem⟩) (y := ⟨(ux : H₁), h1⟩) rfl
    rw [PaperLib.LinearPMap.pcomp_apply_mk ux.2 Submodule.mem_top,
      PaperLib.LinearPMap.pcomp_apply_mk (Submodule.mem_top :
        (ux : H₁) ∈ (A.invOneAddAdjointComp.toLinearMap.toPMap ⊤).domain) hub_im] at heq
    dsimp only; rw [← hux2]; exact heq.symm
  have hSG : ∀ p ∈ A.graph,
      (A.sqrtInvOneAddAdjointComp p.1, A.sqrtInvOneAddAdjointComp p.2) ∈ A.graph :=
    cfc_sqrt_prod_maps_closed_submodule (A.invOneAddAdjointComp_nonneg hcl hd)
      (A.invOneAddAdjointComp_nonneg hcl hd) hcl hBG
  have hRG : ∀ p ∈ A.graph,
      (CFC.sqrt (1 - A.invOneAddAdjointComp) p.1, CFC.sqrt (1 - A.invOneAddAdjointComp) p.2) ∈
        A.graph :=
    cfc_sqrt_prod_maps_closed_submodule (sub_nonneg.mpr (A.invOneAddAdjointComp_le_one hcl hd))
      (sub_nonneg.mpr (A.invOneAddAdjointComp_le_one hcl hd)) hcl
      (fun p hp ↦ by simpa using A.graph.sub_mem hp (hBG p hp))
  have hS_comm : ∀ x : A.domain,
      A (toDomOfSqrt hcl hd x) = A.sqrtInvOneAddAdjointComp (A x) := fun x ↦ by
    obtain ⟨u, hu1, hu2⟩ := A.mem_graph_iff.mp (hSG _ (A.mem_graph x))
    dsimp only at hu1 hu2
    rw [show toDomOfSqrt hcl hd x = u from Subtype.ext hu1.symm, hu2]
  have hR_dom : ∀ x : A.domain, CFC.sqrt (1 - A.invOneAddAdjointComp) x ∈ A.domain :=
    fun x ↦ mem_domain_of_mem_graph (hRG _ (A.mem_graph x))
  have hR_comm : ∀ x : A.domain,
      A ⟨CFC.sqrt (1 - A.invOneAddAdjointComp) x, hR_dom x⟩ =
        CFC.sqrt (1 - A.invOneAddAdjointComp) (A x) := fun x ↦ by
    obtain ⟨u, hu1, hu2⟩ := A.mem_graph_iff.mp (hRG _ (A.mem_graph x))
    dsimp only at hu1 hu2
    rw [show (⟨CFC.sqrt (1 - A.invOneAddAdjointComp) x, hR_dom x⟩ : A.domain) = u from
      Subtype.ext hu1.symm, hu2]
  refine LinearPMap.ext (A.modulus_domain_eq hcl hd) fun x hx₁ hx₂ ↦ ?_
  let ax : A.domain := ⟨x, hx₂⟩
  have hSax : A (toDomOfSqrt hcl hd x) = A.sqrtInvOneAddAdjointComp (A ax) := hS_comm ax
  have hRax : A ⟨CFC.sqrt (1 - A.invOneAddAdjointComp) x, hR_dom ax⟩ =
      CFC.sqrt (1 - A.invOneAddAdjointComp) (A ax) := hR_comm ax
  obtain ⟨y, hy⟩ := exists_sqrt_preimage_domain hcl hd ax
  have hy_x : A.sqrtInvOneAddAdjointComp y = x := hy
  have hSR : ∀ w : H₁, A.sqrtInvOneAddAdjointComp (CFC.sqrt (1 - A.invOneAddAdjointComp) w) =
      CFC.sqrt (1 - A.invOneAddAdjointComp) (A.sqrtInvOneAddAdjointComp w) := fun w ↦ by
    rw [← mul_apply_apply, sqrtInvOneAddAdjointComp_comm_sqrt_one_sub hcl hd, mul_apply_apply]
  have hM_ax : A.modulus ⟨x, hx₁⟩ = CFC.sqrt (1 - A.invOneAddAdjointComp) y :=
    modulus_apply_of_sqrt_eq hcl hd ⟨x, hx₁⟩ hy_x
  have hRx_eq_SRy : CFC.sqrt (1 - A.invOneAddAdjointComp) x =
      A.sqrtInvOneAddAdjointComp (CFC.sqrt (1 - A.invOneAddAdjointComp) y) := by
    rw [← hy_x, hSR y]
  let z : H₁ := A ax - A.modulus ⟨x, hx₁⟩
  let sz := toDomOfSqrt hcl hd z
  let sx := toDomOfSqrt hcl hd x
  have hSz_eq : sz = toDomOfSqrt hcl hd (A ax) -
      ⟨CFC.sqrt (1 - A.invOneAddAdjointComp) x, hR_dom ax⟩ := by
    ext; change A.sqrtInvOneAddAdjointComp (A ax - A.modulus ⟨x, hx₁⟩) =
      A.sqrtInvOneAddAdjointComp (A ax) - CFC.sqrt (1 - A.invOneAddAdjointComp) x
    rw [_root_.map_sub A.sqrtInvOneAddAdjointComp, hM_ax, hRx_eq_SRy]
  have hA_S_Aax : A (toDomOfSqrt hcl hd (A ax)) =
      CFC.sqrt (1 - A.invOneAddAdjointComp) (A.modulus ⟨x, hx₁⟩) := by
    have hA_sx_mem : A (toDomOfSqrt hcl hd x) ∈ A.domain := by
      rw [hSax]; exact A.sqrtInvOneAddAdjointComp_mem_domain hcl hd (A ax)
    have h1 : A (toDomOfSqrt hcl hd (A ax)) = A ⟨A (toDomOfSqrt hcl hd x), hA_sx_mem⟩ := by
      congr 1; exact Subtype.ext hSax.symm
    have hM2_sx : A.modulus (domToMod hcl hd sx) = CFC.sqrt (1 - A.invOneAddAdjointComp) x :=
      A.modulus_apply_sqrtInvOneAddAdjointComp hcl hd x
    have hM_sx_mem : A.modulus (domToMod hcl hd sx) ∈ A.modulus.domain :=
      (A.modulus_domain_eq hcl hd).symm ▸ (hM2_sx.symm ▸ hR_dom ax)
    have h2 : A ⟨A (toDomOfSqrt hcl hd x), hA_sx_mem⟩ =
        A.modulus ⟨A.modulus (domToMod hcl hd sx), hM_sx_mem⟩ := by
      have hsx_mod_dom : (sx : H₁) ∈ A.modulus.domain :=
        (A.modulus_domain_eq hcl hd).symm ▸ sx.2
      have hdom_pp : (sx : H₁) ∈ (PaperLib.LinearPMap.pcomp A A).domain :=
        PaperLib.LinearPMap.mem_pcomp_domain.mpr ⟨sx.2, hA_sx_mem⟩
      have hdom_mm : (sx : H₁) ∈ (PaperLib.LinearPMap.pcomp A.modulus A.modulus).domain :=
        PaperLib.LinearPMap.mem_pcomp_domain.mpr ⟨hsx_mod_dom, hM_sx_mem⟩
      have hpp_eq :
          PaperLib.LinearPMap.pcomp A A = PaperLib.LinearPMap.pcomp A.modulus A.modulus := by
        rw [A.modulus_pcomp_modulus_eq hcl hd]
        refine LinearPMap.ext (Submodule.ext fun u ↦ ?_) fun u hu₁ hu₂ ↦ ?_
        · simp only [PaperLib.LinearPMap.mem_pcomp_domain, mem_adjointComp_domain, hAadj]
        · obtain ⟨hu1a, hu1b⟩ := PaperLib.LinearPMap.mem_pcomp_domain.mp hu₁
          rw [PaperLib.LinearPMap.pcomp_apply_mk hu1a hu1b, adjointComp_apply]
          have h3 : ∀ (S : H₁ →ₗ.[𝕜] H₁) (hS : S = A) (hwS : A ⟨u, hu1a⟩ ∈ S.domain),
              A ⟨A ⟨u, hu1a⟩, hu1b⟩ = S ⟨A ⟨u, hu1a⟩, hwS⟩ := by rintro S rfl hwS; rfl
          exact h3 A† hAadj _
      have hval_aux : ∀ (S : H₁ →ₗ.[𝕜] H₁)
          (hS : S = PaperLib.LinearPMap.pcomp A.modulus A.modulus)
          (hxS : (sx : H₁) ∈ S.domain),
          S ⟨(sx : H₁), hxS⟩ =
            (PaperLib.LinearPMap.pcomp A.modulus A.modulus) ⟨(sx : H₁), hdom_mm⟩ := by
        rintro S rfl hxS; rfl
      have hval := hval_aux (PaperLib.LinearPMap.pcomp A A) hpp_eq hdom_pp
      rw [PaperLib.LinearPMap.pcomp_apply_mk sx.2 hA_sx_mem] at hval
      have hval2 : (PaperLib.LinearPMap.pcomp A.modulus A.modulus) ⟨(sx : H₁), hdom_mm⟩ =
          A.modulus ⟨A.modulus (domToMod hcl hd sx), hM_sx_mem⟩ := by
        rw [PaperLib.LinearPMap.pcomp_apply_mk hsx_mod_dom hM_sx_mem]
      exact hval.trans hval2
    have hmod_R : A.modulus ⟨A.modulus (domToMod hcl hd sx), hM_sx_mem⟩ =
        CFC.sqrt (1 - A.invOneAddAdjointComp) (A.modulus ⟨x, hx₁⟩) := by
      have hsub2 : (⟨A.modulus (domToMod hcl hd sx), hM_sx_mem⟩ : A.modulus.domain) =
          domToMod hcl hd (toDomOfSqrt hcl hd (CFC.sqrt (1 - A.invOneAddAdjointComp) y)) :=
        Subtype.ext (hM2_sx.trans hRx_eq_SRy)
      rw [congrArg A.modulus hsub2]
      dsimp only [domToMod, toDomOfSqrt]
      rw [A.modulus_apply_sqrtInvOneAddAdjointComp hcl hd (CFC.sqrt (1 - A.invOneAddAdjointComp) y),
        hM_ax]
    exact h1.trans (h2.trans hmod_R)
  have hM_Rx : A.modulus (domToMod hcl hd ⟨CFC.sqrt (1 - A.invOneAddAdjointComp) x, hR_dom ax⟩) =
      CFC.sqrt (1 - A.invOneAddAdjointComp) (A.modulus ⟨x, hx₁⟩) := by
    have hsub2 : domToMod hcl hd ⟨CFC.sqrt (1 - A.invOneAddAdjointComp) x, hR_dom ax⟩ =
        domToMod hcl hd (toDomOfSqrt hcl hd (CFC.sqrt (1 - A.invOneAddAdjointComp) y)) :=
      Subtype.ext hRx_eq_SRy
    rw [congrArg A.modulus hsub2]
    dsimp only [domToMod, toDomOfSqrt]
    rw [A.modulus_apply_sqrtInvOneAddAdjointComp hcl hd (CFC.sqrt (1 - A.invOneAddAdjointComp) y),
      hM_ax]
  have hsum0 : A sz + A.modulus (domToMod hcl hd sz) = 0 := by
    have hsub : domToMod hcl hd sz =
        domToMod hcl hd (toDomOfSqrt hcl hd (A ax)) -
          domToMod hcl hd ⟨CFC.sqrt (1 - A.invOneAddAdjointComp) x, hR_dom ax⟩ :=
      Subtype.ext (congrArg (Subtype.val : A.domain → H₁) hSz_eq)
    rw [hsub, hSz_eq, map_sub, map_sub, hA_S_Aax, hRax]
    dsimp only [domToMod, toDomOfSqrt]
    rw [A.modulus_apply_sqrtInvOneAddAdjointComp hcl hd (A ax), hM_Rx]; abel
  have hre_A0 : RCLike.re ⟪(sz : H₁), A sz⟫_𝕜 = 0 := by
    have hre_sum : RCLike.re ⟪(sz : H₁), A sz⟫_𝕜 +
        RCLike.re ⟪(sz : H₁), A.modulus (domToMod hcl hd sz)⟫_𝕜 = 0 := by
      rw [← _root_.map_add, ← inner_add_right, hsum0, inner_zero_right, _root_.map_zero]
    have h1 := hnn sz
    have h2 := A.isNonnegative_modulus hcl hd (domToMod hcl hd sz)
    simp only [zero_mul] at h1 h2
    linarith
  have hSz_ker : (sz : H₁) ∈ A.ker := mem_ker_iff.mpr ⟨sz, rfl,
    eq_zero_of_isFormalAdjoint_of_isNonnegative_of_re_inner_eq_zero hd hA.isFormalAdjoint hnn
      sz hre_A0⟩
  have hSz_orth : (sz : H₁) ∈ A.kerᗮ := by
    have hAax_orth : (A ax : H₁) ∈ A.kerᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      obtain ⟨u_w, rfl, huw0⟩ := mem_ker_iff.mp hw
      rw [← hA.isFormalAdjoint u_w ax, huw0, inner_zero_left]
    have hMax_orth : (A.modulus ⟨x, hx₁⟩ : H₁) ∈ A.kerᗮ := by
      rw [← A.topologicalClosure_range_modulus_eq hcl hd]
      exact (PaperLib.LinearPMap.range A.modulus).le_topologicalClosure
        (PaperLib.LinearPMap.mem_range.mpr ⟨⟨x, hx₁⟩, rfl⟩)
    have hz_orth : z ∈ A.kerᗮ := Submodule.sub_mem _ hAax_orth hMax_orth
    rw [Submodule.mem_orthogonal]
    intro w hw
    obtain ⟨u_w, rfl, huw0⟩ := mem_ker_iff.mp hw
    have hw_adjComp : (u_w : H₁) ∈ A.adjointComp.domain :=
      mem_adjointComp_domain.mpr ⟨u_w.2, by rw [huw0]; exact A.adjoint.domain.zero_mem⟩
    have hadjComp0 : A.adjointComp ⟨(u_w : H₁), hw_adjComp⟩ = 0 := by
      rw [adjointComp_apply]
      have hsub : (⟨A ⟨(u_w : H₁), u_w.2⟩,
          by rw [huw0]; exact A.adjoint.domain.zero_mem⟩ : A.adjoint.domain) = 0 :=
        Subtype.ext huw0
      rw [hsub, map_zero]
    have hBw : A.invOneAddAdjointComp (u_w : H₁) = (u_w : H₁) := by
      have h1 := A.invOneAddAdjointComp_apply_add_adjointComp hcl hd ⟨(u_w : H₁), hw_adjComp⟩
      rwa [hadjComp0, add_zero] at h1
    have hSw : A.sqrtInvOneAddAdjointComp (u_w : H₁) = (u_w : H₁) := by
      let S := A.sqrtInvOneAddAdjointComp
      have h1 : (1 + S) ((u_w : H₁) - S (u_w : H₁)) = 0 := by
        rw [_root_.map_sub, _root_.add_apply, one_apply_eq_self, _root_.add_apply,
          one_apply_eq_self, ← mul_apply_apply, A.sqrtInvOneAddAdjointComp_sq hcl hd, hBw]; abel
      have h2_norm : ‖(u_w : H₁) - S (u_w : H₁)‖ ≤ ‖(1 + S) ((u_w : H₁) - S (u_w : H₁))‖ := by
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        have hre : 0 ≤ RCLike.re ⟪S ((u_w : H₁) - S (u_w : H₁)), (u_w : H₁) - S (u_w : H₁)⟫_𝕜 :=
          A.isPositive_sqrtInvOneAddAdjointComp.re_inner_nonneg_left _
        rw [← inner_self_eq_norm_sq (𝕜 := 𝕜) ((1 + S) ((u_w : H₁) - S (u_w : H₁))),
          _root_.add_apply, one_apply_eq_self, inner_add_left,
          inner_add_right, inner_add_right, _root_.map_add, _root_.map_add, _root_.map_add,
          inner_self_eq_norm_sq, inner_self_eq_norm_sq,
          ← inner_re_symm (S ((u_w : H₁) - S (u_w : H₁))) ((u_w : H₁) - S (u_w : H₁))]
        have hsq : 0 ≤ ‖S ((u_w : H₁) - S (u_w : H₁))‖ ^ 2 := sq_nonneg _
        linarith
      rw [h1, norm_zero] at h2_norm
      exact (sub_eq_zero.mp (norm_le_zero_iff.mp h2_norm)).symm
    have hSadj : A.sqrtInvOneAddAdjointComp.adjoint = A.sqrtInvOneAddAdjointComp :=
      (ContinuousLinearMap.star_eq_adjoint A.sqrtInvOneAddAdjointComp).symm.trans
        (CFC.sqrt_nonneg A.invOneAddAdjointComp).isSelfAdjoint
    change ⟪(u_w : H₁), A.sqrtInvOneAddAdjointComp z⟫_𝕜 = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, hSadj, hSw]
    exact (Submodule.mem_orthogonal _ _).mp hz_orth (u_w : H₁) (mem_ker_iff.mpr ⟨u_w, rfl, huw0⟩)
  have hSz0 : (sz : H₁) = 0 :=
    inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hSz_orth _ hSz_ker)
  exact (sub_eq_zero.mp (A.sqrtInvOneAddAdjointComp_injective hcl hd
    (hSz0.trans (_root_.map_zero A.sqrtInvOneAddAdjointComp).symm))).symm

/-- **Uniqueness of the modulus.** Any nonnegative self-adjoint `A` satisfying `A^2 = T† T`
equals `|T|`. -/
theorem eq_modulus_of_isSelfAdjoint_of_isNonnegative_of_pcomp_eq {T : H₁ →ₗ.[𝕜] H₂}
    (hT : T.IsClosed) (hd : Dense (T.domain : Set H₁))
    {A : H₁ →ₗ.[𝕜] H₁} (hA : IsSelfAdjoint A) (hnn : A.IsNonnegative)
    (hsq : PaperLib.LinearPMap.pcomp A A = T.adjointComp) : A = T.modulus := by
  have hcomp : A.adjointComp = T.adjointComp := by
    rw [← hsq]
    refine LinearPMap.ext (Submodule.ext fun x ↦ ?_) fun x hx₁ hx₂ ↦ ?_
    · simp only [mem_adjointComp_domain, PaperLib.LinearPMap.mem_pcomp_domain,
        isSelfAdjoint_def.mp hA]
    · have hdom_A : A ⟨x, A.adjointComp_domain_le hx₁⟩ ∈ A.domain := by
        have h1 : A ⟨x, A.adjointComp_domain_le hx₁⟩ ∈ A†.domain :=
          (mem_adjointComp_domain.mp hx₁).choose_spec
        have hmem_of_eq : ∀ {K₁ K₂ : Submodule 𝕜 H₁}, K₁ = K₂ → ∀ {z : H₁}, z ∈ K₁ → z ∈ K₂ := by
          rintro K₁ K₂ rfl z hz; exact hz
        exact hmem_of_eq (congrArg LinearPMap.domain (isSelfAdjoint_def.mp hA)) h1
      rw [adjointComp_apply,
        PaperLib.LinearPMap.pcomp_apply_mk (A.adjointComp_domain_le hx₁) hdom_A]
      have h3 : ∀ (S : H₁ →ₗ.[𝕜] H₁) (hS : S = A)
          (hwS : A ⟨x, A.adjointComp_domain_le hx₁⟩ ∈ S.domain),
          S ⟨A ⟨x, A.adjointComp_domain_le hx₁⟩, hwS⟩ =
            A ⟨A ⟨x, A.adjointComp_domain_le hx₁⟩, hdom_A⟩ := by
        rintro S rfl hwS; rfl
      exact h3 A† (isSelfAdjoint_def.mp hA) _
  have hB : A.invOneAddAdjointComp = T.invOneAddAdjointComp := by
    ext y
    have hmem : T.invOneAddAdjointComp y ∈ A.adjointComp.domain := by
      rw [hcomp]; exact T.invOneAddAdjointComp_mem_adjointComp_domain hT hd y
    have h1 := A.invOneAddAdjointComp_apply_add_adjointComp hA.isClosed hA.dense_domain ⟨_, hmem⟩
    have hdiff : ∀ (S : H₁ →ₗ.[𝕜] H₁) (hS : S = T.adjointComp)
        (hxS : T.invOneAddAdjointComp y ∈ S.domain),
        S ⟨T.invOneAddAdjointComp y, hxS⟩ = T.adjointComp (toAdjCompDom hT hd y) := by
      rintro S rfl hxS; rfl
    have hsum_y : ((⟨T.invOneAddAdjointComp y, hmem⟩ : A.adjointComp.domain) : H₁) +
        T.adjointComp (toAdjCompDom hT hd y) = y := toAdjCompDom_add_adjointComp hT hd y
    rw [hdiff _ hcomp hmem, hsum_y] at h1
    exact h1
  have hS : A.sqrtInvOneAddAdjointComp = T.sqrtInvOneAddAdjointComp := by
    rw [sqrtInvOneAddAdjointComp_def, sqrtInvOneAddAdjointComp_def, hB]
  rw [← A.modulus_eq_self_of_isSelfAdjoint_of_isNonnegative hA hnn]
  refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
  · rw [A.modulus_domain_eq hA.isClosed hA.dense_domain, T.modulus_domain_eq hT hd,
      ← A.range_sqrtInvOneAddAdjointComp_eq_domain hA.isClosed hA.dense_domain,
      ← T.range_sqrtInvOneAddAdjointComp_eq_domain hT hd, hS]
  · obtain ⟨y, hy⟩ := exists_sqrt_preimage_domain hT hd (modToDom hT hd ⟨x, hx₂⟩)
    have h1 : (⟨x, hx₁⟩ : A.modulus.domain) =
        domToMod hA.isClosed hA.dense_domain (toDomOfSqrt hA.isClosed hA.dense_domain y) :=
      Subtype.ext (by change x = A.sqrtInvOneAddAdjointComp y; rw [hS]; exact hy.symm)
    have h2 : (⟨x, hx₂⟩ : T.modulus.domain) = domToMod hT hd (toDomOfSqrt hT hd y) :=
      Subtype.ext hy.symm
    rw [congrArg A.modulus h1, congrArg T.modulus h2]
    dsimp only [domToMod, toDomOfSqrt]
    rw [A.modulus_apply_sqrtInvOneAddAdjointComp hA.isClosed hA.dense_domain y,
      T.modulus_apply_sqrtInvOneAddAdjointComp hT hd y, hB]

end Modulus

/-! ### Canonical Polar Decomposition `T = V |T|` -/

section PolarFactor

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

private noncomputable def polarFactorEmbed {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) :
    PaperLib.LinearPMap.range T.modulus →L[𝕜] (T.ker : Submodule 𝕜 H₁)ᗮ :=
  (PaperLib.LinearPMap.range T.modulus).subtypeL.codRestrict _ fun u ↦ by
    rw [← T.topologicalClosure_range_modulus_eq hT hd]
    exact (PaperLib.LinearPMap.range T.modulus).le_topologicalClosure u.2

private theorem polarFactorCore_dense_uniform {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) :
    DenseRange (polarFactorEmbed hT hd) ∧ IsUniformInducing (polarFactorEmbed hT hd) := by
  refine ⟨fun y ↦ ?_,
    (AddMonoidHomClass.isometry_of_norm (polarFactorEmbed hT hd) fun _ ↦ rfl).isUniformInducing⟩
  have hy_cl : (y : H₁) ∈ _root_.closure (PaperLib.LinearPMap.range T.modulus : Set H₁) := by
    change (y : H₁) ∈ (PaperLib.LinearPMap.range T.modulus).topologicalClosure
    rw [T.topologicalClosure_range_modulus_eq hT hd]; exact y.2
  rw [Metric.mem_closure_iff] at hy_cl ⊢
  intro ε hε
  obtain ⟨z, hz, hdist⟩ := hy_cl ε hε
  exact ⟨polarFactorEmbed hT hd ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩, hdist⟩

/-- The canonical polar factor `V ∈ B(H₁, H₂)` in `T = V |T|` for closed densely defined `T`
(defaulting to `0` otherwise). -/
noncomputable def polarFactor (T : H₁ →ₗ.[𝕜] H₂) : H₁ →L[𝕜] H₂ :=
  @dite _ (T.IsClosed ∧ Dense (T.domain : Set H₁)) (Classical.propDecidable _)
    (fun h ↦
      have hdom : ∀ z : T.modulus.domain, (z : H₁) ∈ T.domain := fun z ↦ by
        rw [← T.modulus_domain_eq h.1 h.2]; exact z.2
      let U : PaperLib.LinearPMap.range T.modulus →L[𝕜] H₂ := LinearMap.mkContinuous
        { toFun := fun u ↦
            let hu := PaperLib.LinearPMap.mem_range.mp u.2
            T ⟨(hu.choose : H₁), hdom hu.choose⟩
          map_add' := fun u v ↦ by
            let hu := PaperLib.LinearPMap.mem_range.mp u.2
            let hv := PaperLib.LinearPMap.mem_range.mp v.2
            let huv := PaperLib.LinearPMap.mem_range.mp (u + v).2
            have hdiff :
                ((huv.choose - (hu.choose + hv.choose) : T.modulus.domain) : H₁) ∈ T.ker := by
              rw [← T.ker_modulus_eq h.1 h.2, mem_ker_iff]
              refine ⟨huv.choose - (hu.choose + hv.choose), rfl, ?_⟩
              rw [map_sub, map_add, huv.choose_spec, hu.choose_spec, hv.choose_spec,
                Submodule.coe_add, sub_self]
            obtain ⟨w, hw1, hw2⟩ := mem_ker_iff.mp hdiff
            have hw_eq : ⟨(huv.choose : H₁), hdom huv.choose⟩ -
                (⟨(hu.choose : H₁), hdom hu.choose⟩ + ⟨(hv.choose : H₁), hdom hv.choose⟩) = w :=
              Subtype.ext hw1
            rw [← hw_eq, map_sub, map_add] at hw2
            exact sub_eq_zero.mp hw2
          map_smul' := fun c u ↦ by
            let hu := PaperLib.LinearPMap.mem_range.mp u.2
            let hcu := PaperLib.LinearPMap.mem_range.mp (c • u).2
            have hdiff : ((hcu.choose - c • hu.choose : T.modulus.domain) : H₁) ∈ T.ker := by
              rw [← T.ker_modulus_eq h.1 h.2, mem_ker_iff]
              refine ⟨hcu.choose - c • hu.choose, rfl, ?_⟩
              rw [map_sub, map_smul, hcu.choose_spec, hu.choose_spec, Submodule.coe_smul, sub_self]
            obtain ⟨w, hw1, hw2⟩ := mem_ker_iff.mp hdiff
            have hw_eq : ⟨(hcu.choose : H₁), hdom hcu.choose⟩ -
                c • ⟨(hu.choose : H₁), hdom hu.choose⟩ = w :=
              Subtype.ext hw1
            rw [← hw_eq, map_sub, map_smul] at hw2
            exact sub_eq_zero.mp hw2 }
        1 fun u ↦ by
          rw [one_mul]
          let hu := PaperLib.LinearPMap.mem_range.mp u.2
          have hnorm := T.norm_modulus_apply_eq h.1 h.2 ⟨(hu.choose : H₁), hdom hu.choose⟩
          have hx_sub : (⟨(hu.choose : H₁), hu.choose.2⟩ : T.modulus.domain) = hu.choose :=
            Subtype.ext rfl
          rw [hx_sub, hu.choose_spec] at hnorm
          exact le_of_eq hnorm.symm
      let e : PaperLib.LinearPMap.range T.modulus →L[𝕜] (T.ker : Submodule 𝕜 H₁)ᗮ :=
        (PaperLib.LinearPMap.range T.modulus).subtypeL.codRestrict _ fun u ↦ by
          rw [← T.topologicalClosure_range_modulus_eq h.1 h.2]
          exact (PaperLib.LinearPMap.range T.modulus).le_topologicalClosure u.2
      (U.extend e).comp (T.ker : Submodule 𝕜 H₁)ᗮ.orthogonalProjectionOnto)
    (fun _ ↦ 0)

/-- Outside the closed densely defined case, `T.polarFactor` defaults to `0`. -/
theorem polarFactor_eq_zero_of_not {T : H₁ →ₗ.[𝕜] H₂}
    (h : ¬(T.IsClosed ∧ Dense (T.domain : Set H₁))) : T.polarFactor = 0 := by
  unfold polarFactor; exact dite_eq_right h

private theorem polarFactor_comp_starProjection {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (u : H₁) :
    T.polarFactor ((T.ker : Submodule 𝕜 H₁)ᗮ.starProjection u) = T.polarFactor u := by
  let K := (T.ker : Submodule 𝕜 H₁)ᗮ
  unfold polarFactor
  rw [dite_eq_left ⟨hT, hd⟩, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  congr 1; apply Subtype.ext
  rw [K.coe_orthogonalProjectionOnto_apply, K.coe_orthogonalProjectionOnto_apply]
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem K u)

/-- `V(|T| x) = T x` on `T.domain`. -/
theorem polarFactor_apply_modulus {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (x : T.domain) :
    T.polarFactor (T.modulus ⟨(x : H₁), (T.modulus_domain_eq hT hd).symm ▸ x.2⟩) = T x := by
  let K := (T.ker : Submodule 𝕜 H₁)ᗮ
  unfold polarFactor
  rw [dite_eq_left ⟨hT, hd⟩, ContinuousLinearMap.comp_apply]
  have hmem : T.modulus (domToMod hT hd x) ∈ K := by
    dsimp only [K]
    rw [← T.topologicalClosure_range_modulus_eq hT hd]
    exact (PaperLib.LinearPMap.range T.modulus).le_topologicalClosure
      (PaperLib.LinearPMap.mem_range.mpr ⟨_, rfl⟩)
  have hproj : K.orthogonalProjectionOnto (T.modulus (domToMod hT hd x)) =
      ⟨T.modulus (domToMod hT hd x), hmem⟩ :=
    Subtype.ext (Submodule.starProjection_eq_self_iff.mpr hmem)
  obtain ⟨hdense, hunif⟩ := polarFactorCore_dense_uniform hT hd
  rw [hproj]
  exact (ContinuousLinearMap.extend_eq _ hdense hunif
    ⟨T.modulus (domToMod hT hd x), PaperLib.LinearPMap.mem_range.mpr ⟨_, rfl⟩⟩).trans (by
      let u : PaperLib.LinearPMap.range T.modulus :=
        ⟨T.modulus (domToMod hT hd x), PaperLib.LinearPMap.mem_range.mpr ⟨_, rfl⟩⟩
      let hu := PaperLib.LinearPMap.mem_range.mp u.2
      have hdiff : ((hu.choose - domToMod hT hd x : T.modulus.domain) : H₁) ∈ T.ker := by
        rw [← T.ker_modulus_eq hT hd, mem_ker_iff]
        refine ⟨hu.choose - domToMod hT hd x, rfl, ?_⟩
        rw [map_sub, hu.choose_spec]; exact sub_self _
      obtain ⟨w, hw1, hw2⟩ := mem_ker_iff.mp hdiff
      have hw_eq : modToDom hT hd hu.choose - x = w := Subtype.ext hw1
      rw [← hw_eq, map_sub] at hw2
      exact sub_eq_zero.mp hw2)

/-- **Polar decomposition `V |T| = T`.** -/
theorem polarFactor_pcomp_modulus_eq {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) :
    PaperLib.LinearPMap.pcomp (T.polarFactor.toLinearMap.toPMap ⊤) T.modulus = T := by
  refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
  · ext z
    simp [PaperLib.LinearPMap.mem_pcomp_domain, LinearMap.toPMap_domain, T.modulus_domain_eq hT hd]
  · obtain ⟨hx1_dom, hx1_im⟩ := PaperLib.LinearPMap.mem_pcomp_domain.mp hx₁
    rw [PaperLib.LinearPMap.pcomp_apply_mk hx1_dom hx1_im]
    exact T.polarFactor_apply_modulus hT hd ⟨x, hx₂⟩

private theorem polarFactor_isometry_on_orthogonal {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (y : (T.ker : Submodule 𝕜 H₁)ᗮ) :
    ‖T.polarFactor y‖ = ‖y‖ := by
  let K := (T.ker : Submodule 𝕜 H₁)ᗮ
  obtain ⟨hdense, _⟩ := polarFactorCore_dense_uniform hT hd
  refine hdense.induction_on
    (p := fun y : K ↦ ‖T.polarFactor (y : H₁)‖ = ‖(y : H₁)‖) y
    (isClosed_eq (continuous_norm.comp (T.polarFactor.continuous.comp K.subtypeL.continuous))
      (continuous_norm.comp K.subtypeL.continuous)) ?_
  intro u
  obtain ⟨x, hx⟩ := PaperLib.LinearPMap.mem_range.mp u.2
  change ‖T.polarFactor (u : H₁)‖ = ‖(u : H₁)‖
  have h1 : domToMod hT hd (modToDom hT hd x) = x := Subtype.ext rfl
  rw [← hx, ← h1, T.polarFactor_apply_modulus hT hd (modToDom hT hd x),
    T.norm_modulus_apply_eq hT hd (modToDom hT hd x)]

/-- `V† V = P_{\ker(T)^\perp}`. -/
theorem adjoint_polarFactor_comp_polarFactor {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) :
    T.polarFactor.adjoint.comp T.polarFactor = (T.ker : Submodule 𝕜 H₁)ᗮ.starProjection := by
  let K := (T.ker : Submodule 𝕜 H₁)ᗮ
  have hV_orth_inner : ∀ y₁ y₂ : K,
      ⟪T.polarFactor y₁, T.polarFactor y₂⟫_𝕜 = ⟪(y₁ : H₁), (y₂ : H₁)⟫_𝕜 := by
    obtain ⟨hdense, _⟩ := polarFactorCore_dense_uniform hT hd
    refine hdense.induction_on₂
      (isClosed_eq
        (continuous_inner.comp
          ((T.polarFactor.continuous.comp (K.subtypeL.continuous.comp continuous_fst)).prodMk
            (T.polarFactor.continuous.comp (K.subtypeL.continuous.comp continuous_snd))))
        (continuous_inner.comp ((K.subtypeL.continuous.comp continuous_fst).prodMk
          (K.subtypeL.continuous.comp continuous_snd)))) ?_
    intro u₁ u₂
    obtain ⟨x₁, hx₁⟩ := PaperLib.LinearPMap.mem_range.mp u₁.2
    obtain ⟨x₂, hx₂⟩ := PaperLib.LinearPMap.mem_range.mp u₂.2
    change ⟪T.polarFactor (u₁ : H₁), T.polarFactor (u₂ : H₁)⟫_𝕜 = ⟪(u₁ : H₁), (u₂ : H₁)⟫_𝕜
    let a := modToDom hT hd x₁
    let b := modToDom hT hd x₂
    have h1 : domToMod hT hd a = x₁ := Subtype.ext rfl
    have h2 : domToMod hT hd b = x₂ := Subtype.ext rfl
    rw [← hx₁, ← hx₂, ← h1, ← h2, T.polarFactor_apply_modulus hT hd a,
      T.polarFactor_apply_modulus hT hd b]
    have hnorm_lin : ∀ z : T.domain, ⟪T z, T z⟫_𝕜 =
        ⟪T.modulus (domToMod hT hd z), T.modulus (domToMod hT hd z)⟫_𝕜 := fun z ↦ by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), inner_self_eq_norm_sq_to_K (𝕜 := 𝕜),
        T.norm_modulus_apply_eq hT hd z]
    have hdom_add : domToMod hT hd (a + b) = domToMod hT hd a + domToMod hT hd b := Subtype.ext rfl
    have hdom_smul : domToMod hT hd (a + (RCLike.I : 𝕜) • b) =
        domToMod hT hd a + (RCLike.I : 𝕜) • domToMod hT hd b := Subtype.ext rfl
    have hab := hnorm_lin (a + b)
    have ha := hnorm_lin a
    have hb := hnorm_lin b
    have haIb := hnorm_lin (a + (RCLike.I : 𝕜) • b)
    rw [hdom_add] at hab
    rw [hdom_smul] at haIb
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right] at hab haIb
    have hre : RCLike.re ⟪T a, T b⟫_𝕜 =
        RCLike.re ⟪T.modulus (domToMod hT hd a), T.modulus (domToMod hT hd b)⟫_𝕜 := by
      have h1' := congrArg RCLike.re hab; have ha' := congrArg RCLike.re ha
      have hb' := congrArg RCLike.re hb
      simp only [_root_.map_add] at h1'
      rw [inner_re_symm (T b) (T a),
        inner_re_symm (T.modulus (domToMod hT hd b)) (T.modulus (domToMod hT hd a))] at h1'
      linarith
    rcases RCLike.I_mul_I (K := 𝕜) with hI0 | hI1
    · refine RCLike.ext hre ?_
      have hz := RCLike.re_add_im ⟪T a, T b⟫_𝕜
      have hw := RCLike.re_add_im ⟪T.modulus (domToMod hT hd a), T.modulus (domToMod hT hd b)⟫_𝕜
      rw [hI0, mul_zero, add_zero] at hz hw
      have him1 : RCLike.im ⟪T a, T b⟫_𝕜 = 0 := by
        have := congrArg RCLike.im hz.symm; simpa using this
      have him2 : RCLike.im ⟪T.modulus (domToMod hT hd a), T.modulus (domToMod hT hd b)⟫_𝕜 = 0 := by
        have := congrArg RCLike.im hw.symm; simpa using this
      exact him1.trans him2.symm
    · apply RCLike.ext hre
      have h2' := congrArg RCLike.re haIb; have ha' := congrArg RCLike.re ha
      have hb' := congrArg RCLike.re hb
      have hI_norm : (RCLike.I : 𝕜) * starRingEnd 𝕜 RCLike.I = 1 := by
        rw [RCLike.conj_I, mul_neg, hI1, neg_neg]
      simp only [mul_add] at h2'
      rw [← mul_assoc, hI_norm, one_mul, ← mul_assoc, hI_norm, one_mul] at h2'
      simp only [_root_.map_add, RCLike.conj_I, neg_mul, _root_.map_neg,
        RCLike.I_mul_re (K := 𝕜)] at h2'
      have him_symm1 : RCLike.im ⟪T b, T a⟫_𝕜 = -RCLike.im ⟪T a, T b⟫_𝕜 := by
        rw [← RCLike.conj_im, inner_conj_symm]
      have him_symm2 : RCLike.im ⟪T.modulus (domToMod hT hd b), T.modulus (domToMod hT hd a)⟫_𝕜 =
          -RCLike.im ⟪T.modulus (domToMod hT hd a), T.modulus (domToMod hT hd b)⟫_𝕜 := by
        rw [← RCLike.conj_im, inner_conj_symm]
      rw [him_symm1, him_symm2] at h2'
      linarith
  ext u
  refine ext_inner_right 𝕜 fun w ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ← T.polarFactor_comp_starProjection hT hd u, ← T.polarFactor_comp_starProjection hT hd w,
    ← K.coe_orthogonalProjectionOnto_apply u, ← K.coe_orthogonalProjectionOnto_apply w,
    hV_orth_inner (K.orthogonalProjectionOnto u) (K.orthogonalProjectionOnto w),
    K.coe_orthogonalProjectionOnto_apply u, K.coe_orthogonalProjectionOnto_apply w,
    Submodule.inner_starProjection_left_eq_right K u (K.starProjection w),
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem K w),
    ← Submodule.inner_starProjection_left_eq_right K u w]

/-- `\ker(V) = \ker(T)` for closed densely defined `T`. -/
theorem ker_polarFactor_eq {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) : T.polarFactor.ker = T.ker := by
  have : CompleteSpace T.ker := (T.isClosed_ker hT).completeSpace_coe
  let K := (T.ker : Submodule 𝕜 H₁)ᗮ
  ext u
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hVu
    have hPu : K.starProjection u = 0 := by
      have h1 : (T.polarFactor.adjoint.comp T.polarFactor) u = 0 := by
        rw [ContinuousLinearMap.comp_apply, hVu, _root_.map_zero]
      rwa [T.adjoint_polarFactor_comp_polarFactor hT hd] at h1
    have hu_orth : u ∈ Kᗮ := (Submodule.starProjection_apply_eq_zero_iff K).mp hPu
    rwa [T.ker.orthogonal_orthogonal] at hu_orth
  · intro hu
    have hu_orth : u ∈ Kᗮ := by rwa [T.ker.orthogonal_orthogonal]
    have hPu : K.starProjection u = 0 := (Submodule.starProjection_apply_eq_zero_iff K).mpr hu_orth
    rw [← T.polarFactor_comp_starProjection hT hd u, hPu, _root_.map_zero]

/-- `\mathrm{ran}(V) = \overline{\mathrm{ran}(T)}` for closed densely defined `T`. -/
theorem range_polarFactor_eq {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) :
    T.polarFactor.range = (PaperLib.LinearPMap.range T).topologicalClosure := by
  let K := (T.ker : Submodule 𝕜 H₁)ᗮ
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    change T.polarFactor u ∈ (PaperLib.LinearPMap.range T).topologicalClosure
    rw [← T.polarFactor_comp_starProjection hT hd u, ← K.coe_orthogonalProjectionOnto_apply u]
    obtain ⟨hdense, _⟩ := polarFactorCore_dense_uniform hT hd
    refine hdense.induction_on (K.orthogonalProjectionOnto u)
      ((PaperLib.LinearPMap.range T).isClosed_topologicalClosure.preimage
        (T.polarFactor.continuous.comp K.subtypeL.continuous)) ?_
    intro w
    obtain ⟨x, hx⟩ := PaperLib.LinearPMap.mem_range.mp w.2
    change T.polarFactor (w : H₁) ∈ (PaperLib.LinearPMap.range T).topologicalClosure
    have h1 : domToMod hT hd (modToDom hT hd x) = x := Subtype.ext rfl
    rw [← hx, ← h1, T.polarFactor_apply_modulus hT hd (modToDom hT hd x)]
    exact (PaperLib.LinearPMap.range T).le_topologicalClosure
      (PaperLib.LinearPMap.mem_range.mpr ⟨modToDom hT hd x, rfl⟩)
  · have hV_closed : _root_.IsClosed (T.polarFactor.range : Set H₂) := by
      have hset : (T.polarFactor.range : Set H₂) = Set.range (T.polarFactor.comp K.subtypeL) := by
        ext z
        simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
          Set.mem_range]
        refine ⟨fun ⟨u, hu⟩ ↦ ⟨K.orthogonalProjectionOnto u, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨(y : H₁), hy⟩⟩
        rw [K.coe_orthogonalProjectionOnto_apply u, T.polarFactor_comp_starProjection hT hd u, hu]
      rw [hset]
      exact (AddMonoidHomClass.isometry_of_norm (T.polarFactor.comp K.subtypeL)
        fun y ↦ T.polarFactor_isometry_on_orthogonal hT hd y).isClosedEmbedding.isClosed_range
    rw [← hV_closed.submodule_topologicalClosure_eq]
    refine Submodule.topologicalClosure_mono fun y hy ↦ ?_
    obtain ⟨x, rfl⟩ := PaperLib.LinearPMap.mem_range.mp hy
    rw [← T.polarFactor_apply_modulus hT hd x]
    exact ⟨_, rfl⟩

/-- `V V† = P_{\overline{\mathrm{ran}(T)}}` for closed densely defined `T`. -/
theorem polarFactor_comp_adjoint_polarFactor {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) :
    T.polarFactor.comp T.polarFactor.adjoint =
      (PaperLib.LinearPMap.range T).topologicalClosure.starProjection := by
  ext z
  obtain ⟨u, hu, w, hw, rfl⟩ :=
    (PaperLib.LinearPMap.range T).topologicalClosure.exists_add_mem_mem_orthogonal z
  obtain ⟨x, hx⟩ : u ∈ T.polarFactor.range := by rw [T.range_polarFactor_eq hT hd]; exact hu
  dsimp only [ContinuousLinearMap.coe_coe] at hx
  have hw_ker : T.polarFactor.adjoint w = 0 := inner_self_eq_zero.mp (by
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (Submodule.mem_orthogonal _ w).mp hw _
      (by rw [← T.range_polarFactor_eq hT hd]; exact ⟨_, rfl⟩))
  simp only [ContinuousLinearMap.comp_apply, _root_.map_add, hw_ker, _root_.map_zero, add_zero,
    (Submodule.starProjection_apply_eq_zero_iff _).mpr hw,
    Submodule.starProjection_eq_self_iff.mpr hu]
  rw [← hx]
  change T.polarFactor ((T.polarFactor.adjoint.comp T.polarFactor) x) = _
  rw [T.adjoint_polarFactor_comp_polarFactor hT hd, T.polarFactor_comp_starProjection hT hd x]

/-- Partial isometry triple identity `V V† V = V`. -/
theorem polarFactor_comp_adjoint_polarFactor_comp_polarFactor {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) :
    T.polarFactor.comp (T.polarFactor.adjoint.comp T.polarFactor) = T.polarFactor := by
  rw [T.adjoint_polarFactor_comp_polarFactor hT hd]
  ext u
  rw [ContinuousLinearMap.comp_apply, T.polarFactor_comp_starProjection hT hd u]

/-- **Uniqueness of the polar factor.** Any `W : H₁ →L[𝕜] H₂` with `W |T| = T` and
`T.ker ≤ W.ker` equals `T.polarFactor`. -/
theorem eq_polarFactor_of_eq_pcomp_modulus {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) {W : H₁ →L[𝕜] H₂}
    (hWT : PaperLib.LinearPMap.pcomp (W.toLinearMap.toPMap ⊤) T.modulus = T)
    (hker : T.ker ≤ W.ker) :
    W = T.polarFactor := by
  have : CompleteSpace T.ker := (T.isClosed_ker hT).completeSpace_coe
  let K := (T.ker : Submodule 𝕜 H₁)ᗮ
  ext u
  obtain ⟨y, hy, z, hz, rfl⟩ := T.ker.exists_add_mem_mem_orthogonal u
  have hWy : W y = 0 := LinearMap.mem_ker.mp (hker hy)
  have hVy : T.polarFactor y = 0 := LinearMap.mem_ker.mp ((T.ker_polarFactor_eq hT hd).symm ▸ hy)
  rw [_root_.map_add W, _root_.map_add T.polarFactor, hWy, hVy, zero_add, zero_add]
  obtain ⟨hdense, _⟩ := polarFactorCore_dense_uniform hT hd
  refine hdense.induction_on
    (p := fun q : K ↦ W (q : H₁) = T.polarFactor (q : H₁))
    ⟨z, hz⟩
    (isClosed_eq (W.continuous.comp K.subtypeL.continuous)
      (T.polarFactor.continuous.comp K.subtypeL.continuous)) ?_
  intro w
  obtain ⟨x, hx⟩ := PaperLib.LinearPMap.mem_range.mp w.2
  change W (w : H₁) = T.polarFactor (w : H₁)
  have h1 : domToMod hT hd (modToDom hT hd x) = x := Subtype.ext rfl
  rw [← hx, ← h1, T.polarFactor_apply_modulus hT hd (modToDom hT hd x)]
  have hmem :
      (x : H₁) ∈ (PaperLib.LinearPMap.pcomp (W.toLinearMap.toPMap ⊤) T.modulus).domain := by
    rw [hWT]; exact (modToDom hT hd x).2
  have h2 : ∀ (S : H₁ →ₗ.[𝕜] H₂) (hS : S = T) (hxS : (x : H₁) ∈ S.domain),
      S ⟨(x : H₁), hxS⟩ = T ⟨(x : H₁), (modToDom hT hd x).2⟩ := by
    rintro S rfl hxS; rfl
  have h3 := h2 _ hWT hmem
  rw [PaperLib.LinearPMap.pcomp_apply_mk x.2 Submodule.mem_top] at h3
  exact h3

/-- `V† (T x) = |T| x` on `T.domain`. -/
theorem adjoint_polarFactor_apply_eq_modulus {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (x : T.domain) :
    T.polarFactor.adjoint (T x) =
      T.modulus ⟨(x : H₁), (T.modulus_domain_eq hT hd).symm ▸ x.2⟩ := by
  rw [← T.polarFactor_apply_modulus hT hd x]
  change (T.polarFactor.adjoint.comp T.polarFactor) (T.modulus (domToMod hT hd x)) = _
  rw [T.adjoint_polarFactor_comp_polarFactor hT hd]
  have hmem : T.modulus (domToMod hT hd x) ∈ (T.ker : Submodule 𝕜 H₁)ᗮ := by
    rw [← T.topologicalClosure_range_modulus_eq hT hd]
    exact (PaperLib.LinearPMap.range T.modulus).le_topologicalClosure
      (PaperLib.LinearPMap.mem_range.mpr ⟨_, rfl⟩)
  exact Submodule.starProjection_eq_self_iff.mpr hmem

/-- **Adjoint polar factorization `T† = |T| V†`.** -/
theorem adjoint_eq_modulus_pcomp_adjoint_polarFactor {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) :
    T.adjoint =
      PaperLib.LinearPMap.pcomp T.modulus (T.polarFactor.adjoint.toLinearMap.toPMap ⊤) := by
  have hMsymm : T.modulus.IsFormalAdjoint T.modulus :=
    (T.isSelfAdjoint_modulus hT hd).isFormalAdjoint
  refine LinearPMap.ext (Submodule.ext fun y ↦ ?_) fun y hy₁ hy₂ ↦ ?_
  · constructor
    · intro hy
      refine PaperLib.LinearPMap.mem_pcomp_domain.mpr ⟨Submodule.mem_top, ?_⟩
      rw [← isSelfAdjoint_def.mp (T.isSelfAdjoint_modulus hT hd)]
      refine mem_adjoint_domain_of_exists (T.polarFactor.adjoint y) ⟨T.adjoint ⟨y, hy⟩, fun x ↦ ?_⟩
      rw [ContinuousLinearMap.adjoint_inner_left,
        T.polarFactor_apply_modulus hT hd (modToDom hT hd x),
        adjoint_isFormalAdjoint hd ⟨y, hy⟩ (modToDom hT hd x)]
    · intro hy_dom
      obtain ⟨_, hVy⟩ := PaperLib.LinearPMap.mem_pcomp_domain.mp hy_dom
      refine mem_adjoint_domain_of_exists y ⟨T.modulus ⟨T.polarFactor.adjoint y, hVy⟩, fun x ↦ ?_⟩
      rw [← T.polarFactor_apply_modulus hT hd x, ← ContinuousLinearMap.adjoint_inner_left]
      exact hMsymm ⟨T.polarFactor.adjoint y, hVy⟩ (domToMod hT hd x)
  · obtain ⟨hy2_top, hy2_im⟩ := PaperLib.LinearPMap.mem_pcomp_domain.mp hy₂
    refine ext_inner_right 𝕜 fun z ↦ ?_
    refine hd.denseRange_val.induction_on z
      (isClosed_eq (continuous_inner.comp (continuous_const.prodMk continuous_id))
        (continuous_inner.comp (continuous_const.prodMk continuous_id))) fun w ↦ ?_
    rw [adjoint_isFormalAdjoint hd ⟨y, hy₁⟩ w, PaperLib.LinearPMap.pcomp_apply_mk hy2_top hy2_im]
    change ⟪(y : H₂), T w⟫_𝕜 =
      ⟪T.modulus ⟨T.polarFactor.adjoint y, hy2_im⟩, (w : H₁)⟫_𝕜
    rw [hMsymm ⟨T.polarFactor.adjoint y, hy2_im⟩ (domToMod hT hd w),
      ContinuousLinearMap.adjoint_inner_left, T.polarFactor_apply_modulus hT hd w]

/-- **Modulus of the adjoint `|T†| = V |T| V†`.** -/
theorem modulus_adjoint_eq {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) :
    T.adjoint.modulus =
      PaperLib.LinearPMap.pcomp (T.polarFactor.toLinearMap.toPMap ⊤)
        (PaperLib.LinearPMap.pcomp T.modulus (T.polarFactor.adjoint.toLinearMap.toPMap ⊤)) := by
  let M₂ := PaperLib.LinearPMap.pcomp (T.polarFactor.toLinearMap.toPMap ⊤)
    (PaperLib.LinearPMap.pcomp T.modulus (T.polarFactor.adjoint.toLinearMap.toPMap ⊤))
  have hMsymm : T.modulus.IsFormalAdjoint T.modulus :=
    (T.isSelfAdjoint_modulus hT hd).isFormalAdjoint
  have hM₂_dom_iff : ∀ y : H₂, y ∈ M₂.domain ↔ T.polarFactor.adjoint y ∈ T.modulus.domain :=
    fun y ↦ by
      simp only [M₂, PaperLib.LinearPMap.mem_pcomp_domain, LinearMap.toPMap_domain,
        Submodule.mem_top, LinearMap.toPMap_apply, ContinuousLinearMap.coe_coe, exists_prop,
        true_and, and_true]
  have hM₂_apply : ∀ (y : H₂) (hy : T.polarFactor.adjoint y ∈ T.modulus.domain),
      M₂ ⟨y, (hM₂_dom_iff y).mpr hy⟩ =
        T.polarFactor (T.modulus ⟨T.polarFactor.adjoint y, hy⟩) := fun y hy ↦ by
    rw [PaperLib.LinearPMap.pcomp_apply_mk
        (PaperLib.LinearPMap.mem_pcomp_domain.mpr ⟨Submodule.mem_top, hy⟩) Submodule.mem_top,
      PaperLib.LinearPMap.pcomp_apply_mk Submodule.mem_top hy]; rfl
  have hM₂_fa : M₂.IsFormalAdjoint M₂ := fun y₁ y₂ ↦ by
    have hy₁ := (hM₂_dom_iff y₁).mp y₁.2
    have hy₂ := (hM₂_dom_iff y₂).mp y₂.2
    rw [hM₂_apply y₁ hy₁, hM₂_apply y₂ hy₂, ← ContinuousLinearMap.adjoint_inner_right,
      hMsymm ⟨T.polarFactor.adjoint y₁, hy₁⟩ ⟨T.polarFactor.adjoint y₂, hy₂⟩,
      ContinuousLinearMap.adjoint_inner_left]
  have hM₂_sa : IsSelfAdjoint M₂ := by
    refine hM₂_fa.isSelfAdjoint_of_surjective_pairShift one_ne_zero fun ⟨u, v⟩ ↦ ?_
    obtain ⟨⟨x₁, x₂⟩, hshift⟩ := (T.isSelfAdjoint_modulus hT hd).surjective_pairShift
      one_ne_zero (T.polarFactor.adjoint u, T.polarFactor.adjoint v)
    have hs1 : (x₁ : H₁) - T.modulus x₂ = T.polarFactor.adjoint u := by
      simpa [pairShift_apply] using congrArg Prod.fst hshift
    have hs2 : T.modulus x₁ + (x₂ : H₁) = T.polarFactor.adjoint v := by
      simpa [pairShift_apply] using congrArg Prod.snd hshift
    have hVadjV_mod : ∀ x : T.modulus.domain,
        T.polarFactor.adjoint (T.polarFactor (T.modulus x)) = T.modulus x := fun x ↦ by
      have h1 : domToMod hT hd (modToDom hT hd x) = x := Subtype.ext rfl
      rw [← h1, T.polarFactor_apply_modulus hT hd (modToDom hT hd x),
        T.adjoint_polarFactor_apply_eq_modulus hT hd (modToDom hT hd x)]
    let y₁ : H₂ := u + T.polarFactor (T.modulus x₂)
    let y₂ : H₂ := v - T.polarFactor (T.modulus x₁)
    have hy₁_adj : T.polarFactor.adjoint y₁ = (x₁ : H₁) := by
      rw [_root_.map_add T.polarFactor.adjoint, hVadjV_mod x₂, ← hs1, sub_add_cancel]
    have hy₂_adj : T.polarFactor.adjoint y₂ = (x₂ : H₁) := by
      rw [_root_.map_sub T.polarFactor.adjoint, hVadjV_mod x₁, ← hs2, add_sub_cancel_left]
    have hy₁_mem : T.polarFactor.adjoint y₁ ∈ T.modulus.domain := by rw [hy₁_adj]; exact x₁.2
    have hy₂_mem : T.polarFactor.adjoint y₂ ∈ T.modulus.domain := by rw [hy₂_adj]; exact x₂.2
    refine ⟨(⟨y₁, (hM₂_dom_iff y₁).mpr hy₁_mem⟩, ⟨y₂, (hM₂_dom_iff y₂).mpr hy₂_mem⟩),
      Prod.ext ?_ ?_⟩
    · simp only [pairShift_apply]
      rw [hM₂_apply y₂ hy₂_mem,
        show (⟨T.polarFactor.adjoint y₂, hy₂_mem⟩ : T.modulus.domain) = x₂ from Subtype.ext hy₂_adj]
      dsimp only [y₁]; module
    · simp only [pairShift_apply]
      rw [hM₂_apply y₁ hy₁_mem,
        show (⟨T.polarFactor.adjoint y₁, hy₁_mem⟩ : T.modulus.domain) = x₁ from Subtype.ext hy₁_adj]
      dsimp only [y₂]; module
  have hM₂_nn : M₂.IsNonnegative := fun y ↦ by
    have hy := (hM₂_dom_iff y).mp y.2
    rw [zero_mul, hM₂_apply y hy, ← ContinuousLinearMap.adjoint_inner_left]
    simpa using T.isNonnegative_modulus hT hd ⟨T.polarFactor.adjoint y, hy⟩
  have hM₂_sq : PaperLib.LinearPMap.pcomp M₂ M₂ = T.adjoint.adjointComp := by
    have hVadj_M₂ : ∀ (y : H₂) (hy : T.polarFactor.adjoint y ∈ T.modulus.domain),
        T.polarFactor.adjoint (M₂ ⟨y, (hM₂_dom_iff y).mpr hy⟩) =
          T.modulus ⟨T.polarFactor.adjoint y, hy⟩ := fun y hy ↦ by
      rw [hM₂_apply y hy]
      have h1 : domToMod hT hd (modToDom hT hd ⟨T.polarFactor.adjoint y, hy⟩) =
          ⟨T.polarFactor.adjoint y, hy⟩ := Subtype.ext rfl
      rw [← h1, T.polarFactor_apply_modulus hT hd, T.adjoint_polarFactor_apply_eq_modulus hT hd]
    have hTadj_iff : ∀ y : H₂, y ∈ T.adjoint.domain ↔ T.polarFactor.adjoint y ∈ T.modulus.domain :=
      fun y ↦ by
        rw [T.adjoint_eq_modulus_pcomp_adjoint_polarFactor hT hd]
        simp only [PaperLib.LinearPMap.mem_pcomp_domain, LinearMap.toPMap_domain, Submodule.mem_top,
          LinearMap.toPMap_apply, ContinuousLinearMap.coe_coe, exists_prop, true_and]
    have hTadj_val : ∀ (y : H₂) (hy : T.polarFactor.adjoint y ∈ T.modulus.domain),
        T.adjoint ⟨y, (hTadj_iff y).mpr hy⟩ =
          T.modulus ⟨T.polarFactor.adjoint y, hy⟩ := fun y hy ↦ by
      have h1 : ∀ (S : H₂ →ₗ.[𝕜] H₁) (hS : S = T.adjoint) (hyS : y ∈ S.domain),
          S ⟨y, hyS⟩ = T.adjoint ⟨y, (hTadj_iff y).mpr hy⟩ := by
        rintro S rfl hyS; rfl
      have h2 := (h1 _ (T.adjoint_eq_modulus_pcomp_adjoint_polarFactor hT hd).symm
        (PaperLib.LinearPMap.mem_pcomp_domain.mpr ⟨Submodule.mem_top, hy⟩)).symm
      rwa [PaperLib.LinearPMap.pcomp_apply_mk Submodule.mem_top hy] at h2
    refine LinearPMap.ext (Submodule.ext fun y ↦ ?_) fun y hy₁ hy₂ ↦ ?_
    · constructor
      · intro hy_dom
        obtain ⟨hy1, hy2⟩ := PaperLib.LinearPMap.mem_pcomp_domain.mp hy_dom
        have hy_mod := (hM₂_dom_iff y).mp hy1
        have hMy_mod := (hM₂_dom_iff (M₂ ⟨y, hy1⟩)).mp hy2
        have hy_adj := (hTadj_iff y).mpr hy_mod
        have hTy_dom : T.adjoint ⟨y, hy_adj⟩ ∈ T.domain := by
          rw [hTadj_val y hy_mod, ← hVadj_M₂ y hy_mod, ← T.modulus_domain_eq hT hd]; exact hMy_mod
        exact mem_adjointComp_domain.mpr ⟨hy_adj, by rw [hT.adjoint_adjoint hd]; exact hTy_dom⟩
      · intro hy_adjComp
        obtain ⟨hy_adj, hTy_dom⟩ := mem_adjointComp_domain.mp hy_adjComp
        have hy_mod := (hTadj_iff y).mp hy_adj
        have hTy_Tdom : T.adjoint ⟨y, hy_adj⟩ ∈ T.domain := by
          rwa [hT.adjoint_adjoint hd] at hTy_dom
        have hTy_eq : T.adjoint ⟨y, (hTadj_iff y).mpr hy_mod⟩ = T.adjoint ⟨y, hy_adj⟩ := rfl
        have hMy_mod : T.polarFactor.adjoint (M₂ ⟨y, (hM₂_dom_iff y).mpr hy_mod⟩) ∈
            T.modulus.domain := by
          rw [hVadj_M₂ y hy_mod, ← hTadj_val y hy_mod, hTy_eq, T.modulus_domain_eq hT hd]
          exact hTy_Tdom
        exact PaperLib.LinearPMap.mem_pcomp_domain.mpr
          ⟨(hM₂_dom_iff y).mpr hy_mod, (hM₂_dom_iff _).mpr hMy_mod⟩
    · obtain ⟨hy1_a, hy1_b⟩ := PaperLib.LinearPMap.mem_pcomp_domain.mp hy₁
      have hy_mod := (hM₂_dom_iff y).mp hy1_a
      have hMy_mod := (hM₂_dom_iff (M₂ ⟨y, hy1_a⟩)).mp hy1_b
      rw [PaperLib.LinearPMap.pcomp_apply_mk hy1_a hy1_b, hM₂_apply _ hMy_mod, adjointComp_apply]
      have hTTx : T† ⟨y, T†.adjointComp_domain_le hy₂⟩ ∈ T††.domain :=
        (mem_adjointComp_domain.mp hy₂).choose_spec
      have hdom_eq : T††.domain = T.domain := congrArg LinearPMap.domain (hT.adjoint_adjoint hd)
      have hTTx_T : T† ⟨y, T†.adjointComp_domain_le hy₂⟩ ∈ T.domain := hdom_eq ▸ hTTx
      have hsub : (⟨T.polarFactor.adjoint (M₂ ⟨y, hy1_a⟩), hMy_mod⟩ : T.modulus.domain) =
          domToMod hT hd ⟨T† ⟨y, T†.adjointComp_domain_le hy₂⟩, hTTx_T⟩ :=
        Subtype.ext ((hVadj_M₂ y hy_mod).trans (hTadj_val y hy_mod).symm)
      rw [congrArg T.modulus hsub, T.polarFactor_apply_modulus hT hd,
        adjoint_adjoint_apply_of_isClosed hT hd _ hTTx]
  exact (eq_modulus_of_isSelfAdjoint_of_isNonnegative_of_pcomp_eq
    (adjoint_isClosed hd) (LinearPMap.dense_adjoint_domain hT.isClosable)
    hM₂_sa hM₂_nn hM₂_sq).symm

end PolarFactor

end LinearPMap

end
