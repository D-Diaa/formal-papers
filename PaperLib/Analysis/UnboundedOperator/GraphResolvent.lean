/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.ClosedRange
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AdjointComp
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint

/-!
# Contractive Graph Resolvent `(I + T† T)⁻¹` and Square Root `(I + T† T)^{-1/2}`

This module constructs and develops the bounded positive contraction
`B = (I + T† T)⁻¹ : H₁ →L[𝕜] H₁` and its positive square root
`S = B^{1/2} = (I + T† T)^{-1/2} : H₁ →L[𝕜] H₁` for a closed, densely defined partial linear map
`T : H₁ →ₗ.[𝕜] H₂` between Hilbert spaces over any `RCLike` scalar field `𝕜` (covering both `ℝ`
and `ℂ`).

## Main declarations

* `LinearPMap.invOneAddAdjointComp`: the bounded positive contraction `B = (I + T† T)⁻¹` on `H₁`
  with range equal to `T.adjointComp.domain`, together with `invOneAddAdjointComp_def`,
  `invOneAddAdjointComp_eq_zero_of_not`, `invOneAddAdjointComp_mem_adjointComp_domain`,
  `apply_add_adjointComp_invOneAddAdjointComp`, `invOneAddAdjointComp_apply_add_adjointComp`,
  `invOneAddAdjointComp_injective`, `range_invOneAddAdjointComp_eq_adjointComp_domain`,
  `isSelfAdjoint_invOneAddAdjointComp`, `isPositive_invOneAddAdjointComp`,
  `invOneAddAdjointComp_nonneg`, `invOneAddAdjointComp_le_one`, `norm_invOneAddAdjointComp_le_one`,
  `invOneAddAdjointComp_adjoint_apply`, `le_pcomp_invOneAddAdjointComp`, and
  `comp_invOneAddAdjointComp_adjoint_eq`.
* `LinearPMap.sqrtInvOneAddAdjointComp`: the positive square root
  `S = CFC.sqrt B = (I + T† T)^{-1/2}` with `S.range = T.domain`
  (`range_sqrtInvOneAddAdjointComp_eq_domain`) and the graph-norm Pythagoras identity
  `‖S y‖ ^ 2 + ‖T ⟨S y, _⟩‖ ^ 2 = ‖y‖ ^ 2` (`norm_sq_sqrtInvOneAddAdjointComp_add_apply`),
  together with `sqrtInvOneAddAdjointComp_def`, `isSelfAdjoint_sqrtInvOneAddAdjointComp`,
  `isPositive_sqrtInvOneAddAdjointComp`, `sqrtInvOneAddAdjointComp_nonneg`,
  `sqrtInvOneAddAdjointComp_le_one`, `norm_sqrtInvOneAddAdjointComp_le_one`,
  `sqrtInvOneAddAdjointComp_sq`, `sqrtInvOneAddAdjointComp_injective`,
  `sqrtInvOneAddAdjointComp_mem_domain`, `sqrt_one_sub_invOneAddAdjointComp_sq`,
  `sqrtInvOneAddAdjointComp_comm_sqrt_one_sub`, and `cfc_sqrt_prod_maps_closed_submodule`.

## References

* J. von Neumann, *Über adjungierte Funktionaloperatoren*, Ann. of Math. 33 (1932), 294–310.
* W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill (1991), Chapter 13, Theorem 13.13.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012), Chapter 3.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace LinearPMap

namespace LinearPMap

attribute [local instance] ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower

private theorem mul_apply_apply {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (f g : E →L[𝕜] E) (x : E) : (f * g) x = f (g x) := rfl

/-! ### Bounded resolvent `(I + T† T)⁻¹` -/

section InverseOneAddAdjointComp

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

omit [CompleteSpace H₂] in
private theorem norm_le_norm_add_adjointComp {T : H₁ →ₗ.[𝕜] H₂} (hd : Dense (T.domain : Set H₁))
    (x : T.adjointComp.domain) : ‖(x : H₁)‖ ≤ ‖(x : H₁) + T.adjointComp x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hinner : RCLike.re ⟪(x : H₁), T.adjointComp x⟫_𝕜 =
      ‖T ⟨x, T.adjointComp_domain_le (x := (x : H₁)) x.2⟩‖ ^ 2 := by
    rw [inner_re_symm, inner_adjointComp hd x (T.adjointComp_domain_le (x := (x : H₁)) x.2),
      inner_self_eq_norm_sq]
  have hsq : ‖(x : H₁) + T.adjointComp x‖ ^ 2 =
      RCLike.re ⟪(x : H₁) + T.adjointComp x, (x : H₁) + T.adjointComp x⟫_𝕜 :=
    (inner_self_eq_norm_sq _).symm
  rw [hsq, inner_add_left, inner_add_right, inner_add_right, _root_.map_add, _root_.map_add,
    _root_.map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq,
    inner_re_symm (T.adjointComp x) (x : H₁), hinner]
  have h1 : 0 ≤ 2 * ‖T ⟨x, T.adjointComp_domain_le (x := (x : H₁)) x.2⟩‖ ^ 2 := by positivity
  have h2 : 0 ≤ ‖T.adjointComp x‖ ^ 2 := sq_nonneg _
  linarith

private theorem adjoint_adjoint_apply_of_isClosed {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (x : H₁) (hx1 : x ∈ T††.domain) (hx2 : x ∈ T.domain) :
    T†† ⟨x, hx1⟩ = T ⟨x, hx2⟩ := by
  have h : ∀ (S : H₁ →ₗ.[𝕜] H₂) (hS : S = T) (hxS : x ∈ S.domain), S ⟨x, hxS⟩ = T ⟨x, hx2⟩ := by
    rintro S rfl hxS; rfl
  exact h T†† (hT.adjoint_adjoint hd) hx1

/-- The bounded inverse `(I + T† T)⁻¹` on `H₁` for a closed densely defined partial linear map
`T : H₁ →ₗ.[𝕜] H₂`, defaulting to `0` outside the closed densely defined case. -/
def invOneAddAdjointComp (T : H₁ →ₗ.[𝕜] H₂) : H₁ →L[𝕜] H₁ :=
  @dite _ (T.IsClosed ∧ Dense (T.domain : Set H₁)) (Classical.propDecidable _)
    (fun h ↦
      let hinj : Function.Injective (T.adjointComp.domain.subtype + T.adjointComp.toFun) := by
        rw [_root_.injective_iff_map_eq_zero]
        intro x hx
        have hx' : (x : H₁) + T.adjointComp x = 0 := hx
        have hle : ‖(x : H₁)‖ ≤ ‖(x : H₁) + T.adjointComp x‖ := by
          refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          have hinner : RCLike.re ⟪(x : H₁), T.adjointComp x⟫_𝕜 =
              ‖T ⟨x, T.adjointComp_domain_le (x := (x : H₁)) x.2⟩‖ ^ 2 := by
            rw [inner_re_symm,
              inner_adjointComp h.2 x (T.adjointComp_domain_le (x := (x : H₁)) x.2),
              inner_self_eq_norm_sq]
          have hsq : ‖(x : H₁) + T.adjointComp x‖ ^ 2 =
              RCLike.re ⟪(x : H₁) + T.adjointComp x, (x : H₁) + T.adjointComp x⟫_𝕜 :=
            (inner_self_eq_norm_sq _).symm
          rw [hsq, inner_add_left, inner_add_right, inner_add_right, _root_.map_add,
            _root_.map_add, _root_.map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq,
            inner_re_symm (T.adjointComp x) (x : H₁), hinner]
          have h1 : 0 ≤ 2 * ‖T ⟨x, T.adjointComp_domain_le (x := (x : H₁)) x.2⟩‖ ^ 2 := by
            positivity
          have h2 : 0 ≤ ‖T.adjointComp x‖ ^ 2 := sq_nonneg _
          linarith
        rw [hx', norm_zero] at hle
        exact Subtype.ext (norm_le_zero_iff.mp hle)
      let e : T.adjointComp.domain ≃ₗ[𝕜] H₁ :=
        LinearEquiv.ofBijective (T.adjointComp.domain.subtype + T.adjointComp.toFun)
          ⟨hinj, T.surjective_add_adjointComp h.1 h.2⟩
      (T.adjointComp.domain.subtype.comp e.symm.toLinearMap).mkContinuous 1 fun y ↦ by
        rw [one_mul, LinearMap.comp_apply, Submodule.coe_subtype]
        have happ : ((e.symm y : T.adjointComp.domain) : H₁) + T.adjointComp (e.symm y) = y :=
          e.apply_symm_apply y
        have hle : ‖((e.symm y : T.adjointComp.domain) : H₁)‖ ≤
            ‖((e.symm y : T.adjointComp.domain) : H₁) + T.adjointComp (e.symm y)‖ := by
          refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          let z := e.symm y
          have hinner : RCLike.re ⟪(z : H₁), T.adjointComp z⟫_𝕜 =
              ‖T ⟨z, T.adjointComp_domain_le (x := (z : H₁)) z.2⟩‖ ^ 2 := by
            rw [inner_re_symm,
              inner_adjointComp h.2 z (T.adjointComp_domain_le (x := (z : H₁)) z.2),
              inner_self_eq_norm_sq]
          have hsq : ‖(z : H₁) + T.adjointComp z‖ ^ 2 =
              RCLike.re ⟪(z : H₁) + T.adjointComp z, (z : H₁) + T.adjointComp z⟫_𝕜 :=
            (inner_self_eq_norm_sq _).symm
          rw [hsq, inner_add_left, inner_add_right, inner_add_right, _root_.map_add,
            _root_.map_add, _root_.map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq,
            inner_re_symm (T.adjointComp z) (z : H₁), hinner]
          have h1 : 0 ≤ 2 * ‖T ⟨z, T.adjointComp_domain_le (x := (z : H₁)) z.2⟩‖ ^ 2 := by
            positivity
          have h2 : 0 ≤ ‖T.adjointComp z‖ ^ 2 := sq_nonneg _
          linarith
        exact hle.trans_eq (congrArg norm happ))
    (fun _ ↦ 0)

/-- Outside the closed densely defined case, `T.invOneAddAdjointComp` defaults to `0`. -/
theorem invOneAddAdjointComp_eq_zero_of_not {T : H₁ →ₗ.[𝕜] H₂}
    (h : ¬(T.IsClosed ∧ Dense (T.domain : Set H₁))) : T.invOneAddAdjointComp = 0 :=
  dite_eq_right h

private noncomputable def addAdjointCompEquiv {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) : T.adjointComp.domain ≃ₗ[𝕜] H₁ :=
  LinearEquiv.ofBijective (T.adjointComp.domain.subtype + T.adjointComp.toFun)
    ⟨by
      rw [_root_.injective_iff_map_eq_zero]
      intro x hx
      have hx' : (x : H₁) + T.adjointComp x = 0 := hx
      have hle := norm_le_norm_add_adjointComp hd x
      rw [hx', norm_zero] at hle
      exact Subtype.ext (norm_le_zero_iff.mp hle), T.surjective_add_adjointComp hT hd⟩

private theorem invOneAddAdjointComp_apply_eq {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (y : H₁) :
    T.invOneAddAdjointComp y = ((addAdjointCompEquiv hT hd).symm y : H₁) := by
  have hdef : T.invOneAddAdjointComp =
      (T.adjointComp.domain.subtype.comp
        (addAdjointCompEquiv hT hd).symm.toLinearMap).mkContinuous 1 _ :=
    dite_eq_left ⟨hT, hd⟩
  rw [hdef]; rfl

/-- For closed densely defined `T`, `T.invOneAddAdjointComp y` lies in `T.adjointComp.domain`. -/
theorem invOneAddAdjointComp_mem_adjointComp_domain {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (y : H₁) :
    T.invOneAddAdjointComp y ∈ T.adjointComp.domain := by
  rw [invOneAddAdjointComp_apply_eq hT hd]; exact Submodule.coe_mem _

private def toAdjCompDom {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (y : H₁) : T.adjointComp.domain :=
  ⟨T.invOneAddAdjointComp y, T.invOneAddAdjointComp_mem_adjointComp_domain hT hd y⟩

/-- Right inverse law `(I + T† T) (I + T† T)⁻¹ y = y` for closed densely defined `T`. -/
theorem apply_add_adjointComp_invOneAddAdjointComp {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (y : H₁) :
    T.invOneAddAdjointComp y +
      T.adjointComp ⟨T.invOneAddAdjointComp y,
        T.invOneAddAdjointComp_mem_adjointComp_domain hT hd y⟩ = y := by
  have heq : toAdjCompDom hT hd y = (addAdjointCompEquiv hT hd).symm y :=
    Subtype.ext (invOneAddAdjointComp_apply_eq hT hd y)
  change (toAdjCompDom hT hd y : H₁) + T.adjointComp (toAdjCompDom hT hd y) = y
  rw [heq]; exact (addAdjointCompEquiv hT hd).apply_symm_apply y

private theorem toAdjCompDom_add_adjointComp {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (y : H₁) :
    (toAdjCompDom hT hd y : H₁) + T.adjointComp (toAdjCompDom hT hd y) = y :=
  T.apply_add_adjointComp_invOneAddAdjointComp hT hd y

/-- Left inverse law `(I + T† T)⁻¹ (x + T† T x) = x` on `T.adjointComp.domain`. -/
theorem invOneAddAdjointComp_apply_add_adjointComp {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (x : T.adjointComp.domain) :
    T.invOneAddAdjointComp ((x : H₁) + T.adjointComp x) = (x : H₁) := by
  rw [invOneAddAdjointComp_apply_eq hT hd]
  exact congrArg Subtype.val ((addAdjointCompEquiv hT hd).symm_apply_apply x)

/-- Definitional characterization of `T.invOneAddAdjointComp`. -/
theorem invOneAddAdjointComp_def (T : H₁ →ₗ.[𝕜] H₂) :
    (∀ (hT : T.IsClosed) (hd : Dense (T.domain : Set H₁)) (y : H₁),
      T.invOneAddAdjointComp y +
        T.adjointComp ⟨T.invOneAddAdjointComp y,
          T.invOneAddAdjointComp_mem_adjointComp_domain hT hd y⟩ = y) ∧
    (¬(T.IsClosed ∧ Dense (T.domain : Set H₁)) → T.invOneAddAdjointComp = 0) :=
  ⟨fun hT hd y ↦ T.apply_add_adjointComp_invOneAddAdjointComp hT hd y,
    fun h ↦ T.invOneAddAdjointComp_eq_zero_of_not h⟩

/-- For closed densely defined `T`, `T.invOneAddAdjointComp` is injective. -/
theorem invOneAddAdjointComp_injective {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) : Function.Injective T.invOneAddAdjointComp := by
  intro y₁ y₂ hy
  have h1 := T.apply_add_adjointComp_invOneAddAdjointComp hT hd y₁
  have h2 := T.apply_add_adjointComp_invOneAddAdjointComp hT hd y₂
  have hsub : (⟨T.invOneAddAdjointComp y₁,
      T.invOneAddAdjointComp_mem_adjointComp_domain hT hd y₁⟩ : T.adjointComp.domain) =
      ⟨T.invOneAddAdjointComp y₂, T.invOneAddAdjointComp_mem_adjointComp_domain hT hd y₂⟩ :=
    Subtype.ext hy
  calc y₁ = T.invOneAddAdjointComp y₁ +
        T.adjointComp ⟨T.invOneAddAdjointComp y₁,
          T.invOneAddAdjointComp_mem_adjointComp_domain hT hd y₁⟩ := h1.symm
    _ = T.invOneAddAdjointComp y₂ +
        T.adjointComp ⟨T.invOneAddAdjointComp y₂,
          T.invOneAddAdjointComp_mem_adjointComp_domain hT hd y₂⟩ := by
      rw [hsub]; exact congrArg (· + _) hy
    _ = y₂ := h2

/-- The range of `T.invOneAddAdjointComp = (I + T† T)⁻¹` equals `T.adjointComp.domain`. -/
theorem range_invOneAddAdjointComp_eq_adjointComp_domain {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) : T.invOneAddAdjointComp.range = T.adjointComp.domain := by
  ext x
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ T.invOneAddAdjointComp_mem_adjointComp_domain hT hd y, fun hx ↦ ?_⟩
  exact ⟨x + T.adjointComp ⟨x, hx⟩, T.invOneAddAdjointComp_apply_add_adjointComp hT hd ⟨x, hx⟩⟩

/-- `T.invOneAddAdjointComp` is self-adjoint for closed densely defined `T`. -/
theorem isSelfAdjoint_invOneAddAdjointComp {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) : IsSelfAdjoint T.invOneAddAdjointComp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro y₁ y₂
  let x₁ := toAdjCompDom hT hd y₁
  let x₂ := toAdjCompDom hT hd y₂
  have h1 : (x₁ : H₁) + T.adjointComp x₁ = y₁ := toAdjCompDom_add_adjointComp hT hd y₁
  have h2 : (x₂ : H₁) + T.adjointComp x₂ = y₂ := toAdjCompDom_add_adjointComp hT hd y₂
  have hsymm : ⟪T.adjointComp x₁, (x₂ : H₁)⟫_𝕜 = ⟪(x₁ : H₁), T.adjointComp x₂⟫_𝕜 :=
    (T.isSelfAdjoint_adjointComp hT hd).isFormalAdjoint x₁ x₂
  change ⟪(x₁ : H₁), y₂⟫_𝕜 = ⟪y₁, (x₂ : H₁)⟫_𝕜
  rw [← h1, ← h2, inner_add_left, inner_add_right, hsymm, add_comm]

/-- `T.invOneAddAdjointComp` is a positive bounded operator for closed densely defined `T`. -/
theorem isPositive_invOneAddAdjointComp {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) : T.invOneAddAdjointComp.IsPositive := by
  refine ContinuousLinearMap.isPositive_def'.mpr ⟨T.isSelfAdjoint_invOneAddAdjointComp hT hd, ?_⟩
  intro y
  let x := toAdjCompDom hT hd y
  have h1 : (x : H₁) + T.adjointComp x = y := toAdjCompDom_add_adjointComp hT hd y
  change 0 ≤ RCLike.re ⟪(x : H₁), y⟫_𝕜
  rw [← h1, inner_add_right, _root_.map_add, inner_self_eq_norm_sq, inner_re_symm,
    inner_adjointComp hd x (T.adjointComp_domain_le (x := (x : H₁)) x.2), inner_self_eq_norm_sq]
  positivity

/-- `0 ≤ T.invOneAddAdjointComp` in the Loewner order. -/
theorem invOneAddAdjointComp_nonneg {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) : 0 ≤ T.invOneAddAdjointComp :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (T.isPositive_invOneAddAdjointComp hT hd)

/-- `T.invOneAddAdjointComp ≤ 1` in the Loewner order. -/
theorem invOneAddAdjointComp_le_one {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) : T.invOneAddAdjointComp ≤ 1 := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨(IsSelfAdjoint.one _).sub (T.isSelfAdjoint_invOneAddAdjointComp hT hd), fun y ↦ ?_⟩
  let x := toAdjCompDom hT hd y
  have h1 : (x : H₁) + T.adjointComp x = y := toAdjCompDom_add_adjointComp hT hd y
  have hdiff : (1 - T.invOneAddAdjointComp) y = T.adjointComp x := by
    rw [_root_.sub_apply, one_apply_eq_self, ← h1,
      T.invOneAddAdjointComp_apply_add_adjointComp hT hd x, add_sub_cancel_left]
  change 0 ≤ RCLike.re ⟪(1 - T.invOneAddAdjointComp) y, y⟫_𝕜
  rw [hdiff, ← h1, inner_add_right, _root_.map_add,
    inner_adjointComp hd x (T.adjointComp_domain_le (x := (x : H₁)) x.2), inner_self_eq_norm_sq,
    inner_self_eq_norm_sq]
  positivity

/-- The operator norm of `T.invOneAddAdjointComp` is at most `1`. -/
theorem norm_invOneAddAdjointComp_le_one {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) : ‖T.invOneAddAdjointComp‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  rw [one_mul]
  have happ := T.apply_add_adjointComp_invOneAddAdjointComp hT hd y
  have hle := norm_le_norm_add_adjointComp hd (toAdjCompDom hT hd y)
  exact hle.trans_eq (congrArg norm happ)

/-- Intertwining identity `(I + T T†)⁻¹ (T y) = T ((I + T† T)⁻¹ y)` for `y ∈ D(T)`. -/
theorem invOneAddAdjointComp_adjoint_apply {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (y : T.domain) :
    T†.invOneAddAdjointComp (T y) =
      T ⟨T.invOneAddAdjointComp (y : H₁),
        T.adjointComp_domain_le
          (T.invOneAddAdjointComp_mem_adjointComp_domain hT hd (y : H₁))⟩ := by
  let x := toAdjCompDom hT hd (y : H₁)
  have hTx_adj : T ⟨(x : H₁), T.adjointComp_domain_le (x := (x : H₁)) x.2⟩ ∈ T†.domain :=
    (mem_adjointComp_domain.mp x.2).choose_spec
  have hsub_eq : T† ⟨T ⟨(x : H₁), T.adjointComp_domain_le (x := (x : H₁)) x.2⟩, hTx_adj⟩ =
      (y : H₁) - (x : H₁) := by
    rw [← adjointComp_apply T x]
    exact eq_sub_of_add_eq' (toAdjCompDom_add_adjointComp hT hd (y : H₁))
  have hTTx_mem : T† ⟨T ⟨(x : H₁), T.adjointComp_domain_le (x := (x : H₁)) x.2⟩, hTx_adj⟩ ∈
      T††.domain := by
    rw [hT.adjoint_adjoint hd, hsub_eq]
    exact T.domain.sub_mem y.2 (T.adjointComp_domain_le (x := (x : H₁)) x.2)
  let w : T†.adjointComp.domain :=
    ⟨T ⟨(x : H₁), T.adjointComp_domain_le (x := (x : H₁)) x.2⟩,
      mem_adjointComp_domain.mpr ⟨hTx_adj, hTTx_mem⟩⟩
  have hw_eq : (w : H₂) + T†.adjointComp w = T y := by
    have hdom_sub : (y : H₁) - (x : H₁) ∈ T.domain :=
      T.domain.sub_mem y.2 (T.adjointComp_domain_le (x := (x : H₁)) x.2)
    have hTTx_mem' : T† ⟨(w : H₂), T†.adjointComp_domain_le (x := (w : H₂)) w.2⟩ ∈ T††.domain :=
      hTTx_mem
    have hTTx_T : T† ⟨(w : H₂), T†.adjointComp_domain_le (x := (w : H₂)) w.2⟩ ∈ T.domain := by
      rw [hsub_eq]; exact hdom_sub
    rw [adjointComp_apply, adjoint_adjoint_apply_of_isClosed hT hd _ hTTx_mem' hTTx_T]
    have h1 : T ⟨T† ⟨(w : H₂), T†.adjointComp_domain_le (x := (w : H₂)) w.2⟩, hTTx_T⟩ =
        T ⟨(y : H₁) - (x : H₁), hdom_sub⟩ := by
      congr 1; exact Subtype.ext hsub_eq
    rw [h1, ← map_add]; congr 1; ext; simp
  have hinv := T†.invOneAddAdjointComp_apply_add_adjointComp
    (adjoint_isClosed hd) (LinearPMap.dense_adjoint_domain hT.isClosable) w
  rwa [hw_eq] at hinv

/-- Operator inclusion `(I + T T†)⁻¹ T ≤ T (I + T† T)⁻¹` for closed densely defined `T`. -/
theorem le_pcomp_invOneAddAdjointComp {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) :
    PaperLib.LinearPMap.pcomp (T†.invOneAddAdjointComp.toLinearMap.toPMap ⊤) T ≤
      PaperLib.LinearPMap.pcomp T (T.invOneAddAdjointComp.toLinearMap.toPMap ⊤) := by
  refine ⟨fun x _ ↦ PaperLib.LinearPMap.mem_pcomp_domain.mpr ⟨Submodule.mem_top,
    T.adjointComp_domain_le (T.invOneAddAdjointComp_mem_adjointComp_domain hT hd x)⟩, ?_⟩
  intro x y hxy
  rcases PaperLib.LinearPMap.mem_pcomp_domain.mp x.2 with ⟨hxT, hx_im⟩
  have hy_top : (y : H₁) ∈ (T.invOneAddAdjointComp.toLinearMap.toPMap ⊤).domain := Submodule.mem_top
  have hy_im : ((T.invOneAddAdjointComp.toLinearMap.toPMap ⊤) ⟨(y : H₁), hy_top⟩ : H₁) ∈
      T.domain :=
    T.adjointComp_domain_le (T.invOneAddAdjointComp_mem_adjointComp_domain hT hd (y : H₁))
  rw [PaperLib.LinearPMap.pcomp_apply_mk hxT hx_im, PaperLib.LinearPMap.pcomp_apply_mk hy_top hy_im]
  change T†.invOneAddAdjointComp (T ⟨(x : H₁), hxT⟩) =
    T ⟨T.invOneAddAdjointComp (y : H₁), hy_im⟩
  rw [T.invOneAddAdjointComp_adjoint_apply hT hd ⟨(x : H₁), hxT⟩]
  congr 1; exact Subtype.ext (congrArg T.invOneAddAdjointComp hxy)

/-- Adjoint identity `(T (I + T† T)⁻¹)† = T† (I + T T†)⁻¹` for closed densely defined `T`. -/
theorem comp_invOneAddAdjointComp_adjoint_eq {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) :
    (PaperLib.LinearPMap.pcomp T (T.invOneAddAdjointComp.toLinearMap.toPMap ⊤))† =
      PaperLib.LinearPMap.pcomp T† (T†.invOneAddAdjointComp.toLinearMap.toPMap ⊤) := by
  have hTadj_cl : T†.IsClosed := adjoint_isClosed hd
  have hTadj_dense : Dense (T†.domain : Set H₂) := LinearPMap.dense_adjoint_domain hT.isClosable
  have hdom1 :
      (PaperLib.LinearPMap.pcomp T (T.invOneAddAdjointComp.toLinearMap.toPMap ⊤)).domain = ⊤ :=
    Submodule.eq_top_iff'.mpr fun x ↦ PaperLib.LinearPMap.mem_pcomp_domain.mpr ⟨Submodule.mem_top,
      T.adjointComp_domain_le (T.invOneAddAdjointComp_mem_adjointComp_domain hT hd x)⟩
  have hdom2 :
      (PaperLib.LinearPMap.pcomp T† (T†.invOneAddAdjointComp.toLinearMap.toPMap ⊤)).domain = ⊤ :=
    Submodule.eq_top_iff'.mpr fun z ↦ PaperLib.LinearPMap.mem_pcomp_domain.mpr ⟨Submodule.mem_top,
      T†.adjointComp_domain_le
        (T†.invOneAddAdjointComp_mem_adjointComp_domain hTadj_cl hTadj_dense z)⟩
  have hdense1 :
      Dense ((PaperLib.LinearPMap.pcomp T
        (T.invOneAddAdjointComp.toLinearMap.toPMap ⊤)).domain : Set H₁) := by
    rw [hdom1, Submodule.top_coe]; exact dense_univ
  have hpair : ∀ (z : H₂)
      (y : (PaperLib.LinearPMap.pcomp T (T.invOneAddAdjointComp.toLinearMap.toPMap ⊤)).domain),
      ⟪T† ⟨T†.invOneAddAdjointComp z,
          T†.adjointComp_domain_le
            (T†.invOneAddAdjointComp_mem_adjointComp_domain hTadj_cl hTadj_dense z)⟩,
        (y : H₁)⟫_𝕜 =
      ⟪z, (PaperLib.LinearPMap.pcomp T (T.invOneAddAdjointComp.toLinearMap.toPMap ⊤)) y⟫_𝕜 := by
    intro z y
    let x := toAdjCompDom hT hd (y : H₁)
    let w := toAdjCompDom hTadj_cl hTadj_dense z
    have hy_top : (y : H₁) ∈ (T.invOneAddAdjointComp.toLinearMap.toPMap ⊤).domain :=
      Submodule.mem_top
    have hvaly :
        ((PaperLib.LinearPMap.pcomp T (T.invOneAddAdjointComp.toLinearMap.toPMap ⊤)) y : H₂) =
        T ⟨(x : H₁), T.adjointComp_domain_le (x := (x : H₁)) x.2⟩ := by
      rw [PaperLib.LinearPMap.pcomp_apply_mk hy_top (T.adjointComp_domain_le (x := (x : H₁)) x.2)]
      rfl
    have hadj_w : T† ⟨(w : H₂), T†.adjointComp_domain_le (x := (w : H₂)) w.2⟩ ∈ T††.domain :=
      (mem_adjointComp_domain.mp w.2).choose_spec
    have hadj_w_T : T† ⟨(w : H₂), T†.adjointComp_domain_le (x := (w : H₂)) w.2⟩ ∈ T.domain := by
      rwa [hT.adjoint_adjoint hd] at hadj_w
    have h1 : ⟪T† ⟨(w : H₂), T†.adjointComp_domain_le (x := (w : H₂)) w.2⟩, (x : H₁)⟫_𝕜 =
        ⟪(w : H₂), T ⟨(x : H₁), T.adjointComp_domain_le (x := (x : H₁)) x.2⟩⟫_𝕜 :=
      adjoint_isFormalAdjoint hd ⟨(w : H₂), T†.adjointComp_domain_le (x := (w : H₂)) w.2⟩
        ⟨(x : H₁), T.adjointComp_domain_le (x := (x : H₁)) x.2⟩
    have h2 : ⟪T† ⟨(w : H₂), T†.adjointComp_domain_le (x := (w : H₂)) w.2⟩, T.adjointComp x⟫_𝕜 =
        ⟪T†.adjointComp w, T ⟨(x : H₁), T.adjointComp_domain_le (x := (x : H₁)) x.2⟩⟫_𝕜 := by
      rw [adjointComp_apply T x, adjointComp_apply T† w,
        adjoint_isFormalAdjoint hTadj_dense
          ⟨T† ⟨(w : H₂), T†.adjointComp_domain_le (x := (w : H₂)) w.2⟩, hadj_w⟩
          ⟨T ⟨(x : H₁), T.adjointComp_domain_le (x := (x : H₁)) x.2⟩,
            (mem_adjointComp_domain.mp x.2).choose_spec⟩]
    rw [hvaly]
    change ⟪T† ⟨(w : H₂), T†.adjointComp_domain_le (x := (w : H₂)) w.2⟩, (y : H₁)⟫_𝕜 =
      ⟪z, T ⟨(x : H₁), T.adjointComp_domain_le (x := (x : H₁)) x.2⟩⟫_𝕜
    conv_lhs =>
      rw [← toAdjCompDom_add_adjointComp hT hd (y : H₁), inner_add_right, h1, h2,
        ← inner_add_left, toAdjCompDom_add_adjointComp hTadj_cl hTadj_dense z]
  refine LinearPMap.ext ?_ fun z hz1 hz2 ↦ ?_
  · rw [hdom2, Submodule.eq_top_iff']
    exact fun z ↦ mem_adjoint_domain_of_exists z ⟨_, hpair z⟩
  · have hz_top : z ∈ (T†.invOneAddAdjointComp.toLinearMap.toPMap ⊤).domain := Submodule.mem_top
    have hvalz : ((PaperLib.LinearPMap.pcomp T†
        (T†.invOneAddAdjointComp.toLinearMap.toPMap ⊤)) ⟨z, hz2⟩ : H₁) =
        T† ⟨T†.invOneAddAdjointComp z,
          T†.adjointComp_domain_le
            (T†.invOneAddAdjointComp_mem_adjointComp_domain hTadj_cl hTadj_dense z)⟩ := by
      rw [PaperLib.LinearPMap.pcomp_apply_mk hz_top (T†.adjointComp_domain_le
        (T†.invOneAddAdjointComp_mem_adjointComp_domain hTadj_cl hTadj_dense z))]; rfl
    rw [hvalz]
    exact adjoint_apply_eq hdense1 ⟨z, hz1⟩ (hpair z)

end InverseOneAddAdjointComp

/-! ### Positive square root `(I + T† T)^{-1/2}` -/

section SqrtInverseOneAddAdjointComp

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

private theorem norm_le_one_of_nonneg_of_le_one {P : H₁ →L[𝕜] H₁} (hP0 : 0 ≤ P) (hP1 : P ≤ 1) :
    ‖P‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound P zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hPsymm : (P : H₁ →ₗ[𝕜] H₁).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hP0).isSelfAdjoint
  have hsq_le : P * P ≤ P := by
    have hconj := star_left_conjugate_nonneg (sub_nonneg.mpr hP1) (CFC.sqrt P)
    have hcomm : CFC.sqrt P * P = P * CFC.sqrt P := by
      have hP_id : P = cfc (fun t : ℝ ↦ t) P := (cfc_id' ℝ P hP0.isSelfAdjoint).symm
      rw [CFC.sqrt_eq_real_sqrt P hP0, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
      nth_rw 2 [hP_id]
      nth_rw 3 [hP_id]
      rw [← cfc_mul Real.sqrt (fun t : ℝ ↦ t) P, ← cfc_mul (fun t : ℝ ↦ t) Real.sqrt P]
      congr 1; ext t; exact mul_comm _ _
    have hid : star (CFC.sqrt P) * (1 - P) * CFC.sqrt P = P - P * P := by
      rw [(CFC.sqrt_nonneg P).isSelfAdjoint.star_eq, mul_sub, mul_one, sub_mul,
        CFC.sqrt_mul_sqrt_self P hP0, hcomm, mul_assoc, CFC.sqrt_mul_sqrt_self P hP0]
    rwa [hid, sub_nonneg] at hconj
  have hre : RCLike.re ⟪(P * P) x, x⟫_𝕜 ≤ ‖x‖ ^ 2 := by
    have h0 := (ContinuousLinearMap.le_def.mp (hsq_le.trans hP1)).re_inner_nonneg_left x
    rw [_root_.sub_apply, one_apply_eq_self, inner_sub_left, _root_.map_sub,
      inner_self_eq_norm_sq, sub_nonneg] at h0
    exact h0
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  calc ‖P x‖ ^ 2 = RCLike.re ⟪P x, P x⟫_𝕜 := (inner_self_eq_norm_sq _).symm
    _ = RCLike.re ⟪(P * P) x, x⟫_𝕜 := by
          rw [mul_apply_apply]; exact congrArg RCLike.re (hPsymm (P x) x).symm
    _ ≤ ‖x‖ ^ 2 := hre

/-- The bounded positive contraction `(I + T† T)^{-1/2} = CFC.sqrt (I + T† T)⁻¹` on `H₁`. -/
def sqrtInvOneAddAdjointComp (T : H₁ →ₗ.[𝕜] H₂) : H₁ →L[𝕜] H₁ :=
  CFC.sqrt T.invOneAddAdjointComp

/-- Definitional unfolding of `LinearPMap.sqrtInvOneAddAdjointComp`. -/
theorem sqrtInvOneAddAdjointComp_def (T : H₁ →ₗ.[𝕜] H₂) :
    T.sqrtInvOneAddAdjointComp = CFC.sqrt T.invOneAddAdjointComp :=
  rfl

/-- `T.sqrtInvOneAddAdjointComp` is self-adjoint. -/
theorem isSelfAdjoint_sqrtInvOneAddAdjointComp (T : H₁ →ₗ.[𝕜] H₂) :
    IsSelfAdjoint T.sqrtInvOneAddAdjointComp :=
  (CFC.sqrt_nonneg T.invOneAddAdjointComp).isSelfAdjoint

/-- `T.sqrtInvOneAddAdjointComp` is a positive bounded operator. -/
theorem isPositive_sqrtInvOneAddAdjointComp (T : H₁ →ₗ.[𝕜] H₂) :
    T.sqrtInvOneAddAdjointComp.IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T.invOneAddAdjointComp)

/-- `0 ≤ T.sqrtInvOneAddAdjointComp` in the Loewner order. -/
theorem sqrtInvOneAddAdjointComp_nonneg (T : H₁ →ₗ.[𝕜] H₂) : 0 ≤ T.sqrtInvOneAddAdjointComp :=
  CFC.sqrt_nonneg T.invOneAddAdjointComp

/-- The operator norm of `T.sqrtInvOneAddAdjointComp` is at most `1`. -/
theorem norm_sqrtInvOneAddAdjointComp_le_one (T : H₁ →ₗ.[𝕜] H₂) :
    ‖T.sqrtInvOneAddAdjointComp‖ ≤ 1 := by
  have hB1 : T.invOneAddAdjointComp ≤ 1 := by
    by_cases h : T.IsClosed ∧ Dense (T.domain : Set H₁)
    · exact T.invOneAddAdjointComp_le_one h.1 h.2
    · rw [T.invOneAddAdjointComp_eq_zero_of_not h]; exact zero_le_one
  have hB0 : 0 ≤ T.invOneAddAdjointComp := by
    by_cases h : T.IsClosed ∧ Dense (T.domain : Set H₁)
    · exact T.invOneAddAdjointComp_nonneg h.1 h.2
    · rw [T.invOneAddAdjointComp_eq_zero_of_not h]
  have hSsymm : (T.sqrtInvOneAddAdjointComp : H₁ →ₗ[𝕜] H₁).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp T.isSelfAdjoint_sqrtInvOneAddAdjointComp
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hre : RCLike.re ⟪T.invOneAddAdjointComp x, x⟫_𝕜 ≤ ‖x‖ ^ 2 := by
    have h0 := (ContinuousLinearMap.le_def.mp hB1).re_inner_nonneg_left x
    rw [_root_.sub_apply, one_apply_eq_self, inner_sub_left, _root_.map_sub,
      inner_self_eq_norm_sq, sub_nonneg] at h0
    exact h0
  calc ‖T.sqrtInvOneAddAdjointComp x‖ ^ 2
      = RCLike.re ⟪T.sqrtInvOneAddAdjointComp x, T.sqrtInvOneAddAdjointComp x⟫_𝕜 :=
          (inner_self_eq_norm_sq _).symm
    _ = RCLike.re ⟪(T.sqrtInvOneAddAdjointComp * T.sqrtInvOneAddAdjointComp) x, x⟫_𝕜 := by
          rw [mul_apply_apply]
          exact congrArg RCLike.re (hSsymm (T.sqrtInvOneAddAdjointComp x) x).symm
    _ = RCLike.re ⟪T.invOneAddAdjointComp x, x⟫_𝕜 := by
          rw [sqrtInvOneAddAdjointComp_def, CFC.sqrt_mul_sqrt_self T.invOneAddAdjointComp hB0]
    _ ≤ ‖x‖ ^ 2 := hre

/-- `T.sqrtInvOneAddAdjointComp ≤ 1` in the Loewner order. -/
theorem sqrtInvOneAddAdjointComp_le_one (T : H₁ →ₗ.[𝕜] H₂) : T.sqrtInvOneAddAdjointComp ≤ 1 := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨(IsSelfAdjoint.one _).sub T.isSelfAdjoint_sqrtInvOneAddAdjointComp, fun x ↦ ?_⟩
  change 0 ≤ RCLike.re ⟪(1 - T.sqrtInvOneAddAdjointComp) x, x⟫_𝕜
  rw [_root_.sub_apply, one_apply_eq_self, inner_sub_left, _root_.map_sub,
    inner_self_eq_norm_sq, sub_nonneg]
  calc RCLike.re ⟪T.sqrtInvOneAddAdjointComp x, x⟫_𝕜
      ≤ ‖T.sqrtInvOneAddAdjointComp x‖ * ‖x‖ := re_inner_le_norm _ _
    _ ≤ (‖T.sqrtInvOneAddAdjointComp‖ * ‖x‖) * ‖x‖ := by
          gcongr; exact T.sqrtInvOneAddAdjointComp.le_opNorm x
    _ ≤ (1 * ‖x‖) * ‖x‖ := by gcongr; exact T.norm_sqrtInvOneAddAdjointComp_le_one
    _ = ‖x‖ ^ 2 := by ring

/-- Square identity `S * S = (I + T† T)⁻¹` for closed densely defined `T`. -/
theorem sqrtInvOneAddAdjointComp_sq {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) :
    T.sqrtInvOneAddAdjointComp * T.sqrtInvOneAddAdjointComp = T.invOneAddAdjointComp :=
  CFC.sqrt_mul_sqrt_self T.invOneAddAdjointComp (T.invOneAddAdjointComp_nonneg hT hd)

/-- For closed densely defined `T`, `T.sqrtInvOneAddAdjointComp` is injective. -/
theorem sqrtInvOneAddAdjointComp_injective {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) : Function.Injective T.sqrtInvOneAddAdjointComp := by
  intro y₁ y₂ hy
  apply T.invOneAddAdjointComp_injective hT hd
  rw [← T.sqrtInvOneAddAdjointComp_sq hT hd, mul_apply_apply, mul_apply_apply, hy]

private theorem norm_sq_sqrtInvOneAddAdjointComp_eq_on_range {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (w : H₁) :
    ‖T.sqrtInvOneAddAdjointComp w‖ ^ 2 =
      ‖T.invOneAddAdjointComp w‖ ^ 2 +
        ‖T ⟨T.invOneAddAdjointComp w,
          T.adjointComp_domain_le
            (T.invOneAddAdjointComp_mem_adjointComp_domain hT hd w)⟩‖ ^ 2 := by
  have hSsymm : (T.sqrtInvOneAddAdjointComp : H₁ →ₗ[𝕜] H₁).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp T.isSelfAdjoint_sqrtInvOneAddAdjointComp
  let x := toAdjCompDom hT hd w
  have hB : ⟪T.invOneAddAdjointComp w, w⟫_𝕜 =
      ⟪(x : H₁), (x : H₁)⟫_𝕜 + ⟪T ⟨(x : H₁), T.adjointComp_domain_le (x := (x : H₁)) x.2⟩,
        T ⟨(x : H₁), T.adjointComp_domain_le (x := (x : H₁)) x.2⟩⟫_𝕜 := by
    calc ⟪T.invOneAddAdjointComp w, w⟫_𝕜
        = ⟪(x : H₁), (x : H₁) + T.adjointComp x⟫_𝕜 := by
            rw [toAdjCompDom_add_adjointComp hT hd w]; rfl
      _ = ⟪(x : H₁), (x : H₁)⟫_𝕜 + ⟪(x : H₁), T.adjointComp x⟫_𝕜 := inner_add_right _ _ _
      _ = ⟪(x : H₁), (x : H₁)⟫_𝕜 + ⟪T.adjointComp x, (x : H₁)⟫_𝕜 := by
            rw [(T.isSelfAdjoint_adjointComp hT hd).isFormalAdjoint x x]
      _ = ⟪(x : H₁), (x : H₁)⟫_𝕜 +
            ⟪T ⟨(x : H₁), T.adjointComp_domain_le (x := (x : H₁)) x.2⟩,
              T ⟨(x : H₁), T.adjointComp_domain_le (x := (x : H₁)) x.2⟩⟫_𝕜 := by
            rw [inner_adjointComp hd x (T.adjointComp_domain_le (x := (x : H₁)) x.2)]
  calc ‖T.sqrtInvOneAddAdjointComp w‖ ^ 2
      = RCLike.re ⟪T.sqrtInvOneAddAdjointComp w, T.sqrtInvOneAddAdjointComp w⟫_𝕜 :=
          (inner_self_eq_norm_sq _).symm
    _ = RCLike.re ⟪(T.sqrtInvOneAddAdjointComp * T.sqrtInvOneAddAdjointComp) w, w⟫_𝕜 := by
          rw [mul_apply_apply]
          exact congrArg RCLike.re (hSsymm (T.sqrtInvOneAddAdjointComp w) w).symm
    _ = RCLike.re ⟪T.invOneAddAdjointComp w, w⟫_𝕜 := by rw [T.sqrtInvOneAddAdjointComp_sq hT hd]
    _ = ‖T.invOneAddAdjointComp w‖ ^ 2 +
          ‖T ⟨T.invOneAddAdjointComp w,
            T.adjointComp_domain_le
              (T.invOneAddAdjointComp_mem_adjointComp_domain hT hd w)⟩‖ ^ 2 := by
          rw [hB, _root_.map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq]; rfl

private theorem exists_graph_limit_of_dense_inv {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (y : H₁) :
    ∃ v : H₂, (T.sqrtInvOneAddAdjointComp y, v) ∈ T.graph ∧
      ‖T.sqrtInvOneAddAdjointComp y‖ ^ 2 + ‖v‖ ^ 2 = ‖y‖ ^ 2 := by
  let B := T.invOneAddAdjointComp
  let S := T.sqrtInvOneAddAdjointComp
  have hdenseB : DenseRange B := by
    have hrange : Set.range B = (T.adjointComp.domain : Set H₁) := by
      ext z; dsimp only [B]
      simp [← T.range_invOneAddAdjointComp_eq_adjointComp_domain hT hd, LinearMap.mem_range]
    rw [DenseRange, hrange]; exact T.dense_adjointComp_domain hT hd
  obtain ⟨f, hf_mem, hf_lim⟩ :=
    mem_closure_iff_seq_limit.mp (hdenseB.closure_range ▸ Set.mem_univ y)
  choose w hw using hf_mem
  have hlimB : Filter.Tendsto (fun n ↦ B (w n)) Filter.atTop (nhds y) := by
    simpa only [hw] using hf_lim
  have hBS_comm : ∀ v : H₁, B (S v) = S (B v) := fun v ↦ by
    dsimp only [B, S]
    change (T.invOneAddAdjointComp * T.sqrtInvOneAddAdjointComp) v =
      (T.sqrtInvOneAddAdjointComp * T.invOneAddAdjointComp) v
    rw [← T.sqrtInvOneAddAdjointComp_sq hT hd, mul_assoc]
  let x : ℕ → T.domain := fun n ↦ ⟨B (S (w n)),
    T.adjointComp_domain_le (T.invOneAddAdjointComp_mem_adjointComp_domain hT hd (S (w n)))⟩
  have hx_lim : Filter.Tendsto (fun n ↦ (x n : H₁)) Filter.atTop (nhds (S y)) := by
    rw [show (fun n ↦ (x n : H₁)) = fun n ↦ S (B (w n)) from funext fun n ↦ hBS_comm (w n)]
    exact (S.continuous.tendsto y).comp hlimB
  have hTx_cauchy : CauchySeq (fun n ↦ T (x n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlimB.cauchySeq ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hsub : T (x m) - T (x n) =
        T ⟨B (S (w m - w n)),
          T.adjointComp_domain_le
            (T.invOneAddAdjointComp_mem_adjointComp_domain hT hd (S (w m - w n)))⟩ := by
      rw [← map_sub]; congr 1; ext; change B (S (w m)) - B (S (w n)) = B (S (w m - w n))
      rw [_root_.map_sub S, _root_.map_sub B]
    have hnorm_le : ‖T (x m) - T (x n)‖ ≤ ‖B (w m) - B (w n)‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [hsub]
      have hid := norm_sq_sqrtInvOneAddAdjointComp_eq_on_range hT hd (S (w m - w n))
      have hSS : S (S (w m - w n)) = B (w m) - B (w n) := by
        dsimp only [B, S]
        rw [← mul_apply_apply, T.sqrtInvOneAddAdjointComp_sq hT hd, _root_.map_sub]
      rw [hSS] at hid
      have hnonneg : 0 ≤ ‖B (S (w m - w n))‖ ^ 2 := sq_nonneg _
      linarith
    rw [dist_eq_norm]
    exact hnorm_le.trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hTx_cauchy
  have hgraph_mem : (S y, v) ∈ T.graph :=
    hT.mem_of_tendsto (hx_lim.prodMk_nhds hv)
      (Filter.Eventually.of_forall fun n ↦ T.mem_graph (x n))
  have hseq_eq : ∀ n : ℕ, ‖(x n : H₁)‖ ^ 2 + ‖T (x n)‖ ^ 2 = ‖B (w n)‖ ^ 2 := fun n ↦ by
    have hid := norm_sq_sqrtInvOneAddAdjointComp_eq_on_range hT hd (S (w n))
    have hSS : S (S (w n)) = B (w n) := by
      dsimp only [B, S]; rw [← mul_apply_apply, T.sqrtInvOneAddAdjointComp_sq hT hd]
    rw [hSS] at hid; exact hid.symm
  exact ⟨v, hgraph_mem, tendsto_nhds_unique
    (((hx_lim.norm.pow 2).add (hv.norm.pow 2)).congr hseq_eq) (hlimB.norm.pow 2)⟩

/-- For closed densely defined `T`, `T.sqrtInvOneAddAdjointComp` maps `H₁` into `T.domain`. -/
theorem sqrtInvOneAddAdjointComp_mem_domain {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (y : H₁) : T.sqrtInvOneAddAdjointComp y ∈ T.domain :=
  mem_domain_of_mem_graph (exists_graph_limit_of_dense_inv hT hd y).choose_spec.1

private def toDomOfSqrt {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (y : H₁) : T.domain :=
  ⟨T.sqrtInvOneAddAdjointComp y, T.sqrtInvOneAddAdjointComp_mem_domain hT hd y⟩

/-- Graph-norm Pythagoras identity `‖S y‖ ^ 2 + ‖T ⟨S y, _⟩‖ ^ 2 = ‖y‖ ^ 2` for closed densely
defined `T`. -/
theorem norm_sq_sqrtInvOneAddAdjointComp_add_apply {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (y : H₁) :
    ‖T.sqrtInvOneAddAdjointComp y‖ ^ 2 +
      ‖T ⟨T.sqrtInvOneAddAdjointComp y,
        T.sqrtInvOneAddAdjointComp_mem_domain hT hd y⟩‖ ^ 2 = ‖y‖ ^ 2 := by
  obtain ⟨v, hmem, hsq⟩ := exists_graph_limit_of_dense_inv hT hd y
  obtain ⟨u, hu1, hu2⟩ := T.mem_graph_iff.mp hmem
  dsimp only at hu1 hu2
  have hv_eq : v = T (toDomOfSqrt hT hd y) := by
    rw [← hu2]; congr 1; exact Subtype.ext hu1
  rwa [hv_eq] at hsq

/-- The range of `T.sqrtInvOneAddAdjointComp = (I + T† T)^{-1/2}` equals `T.domain`. -/
theorem range_sqrtInvOneAddAdjointComp_eq_domain {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) : T.sqrtInvOneAddAdjointComp.range = T.domain := by
  let B := T.invOneAddAdjointComp
  let S := T.sqrtInvOneAddAdjointComp
  refine le_antisymm (by rintro _ ⟨y, rfl⟩; exact T.sqrtInvOneAddAdjointComp_mem_domain hT hd y)
    fun x hx ↦ ?_
  let TS_lin : H₁ →ₗ[𝕜] H₂ :=
    { toFun := fun y ↦ T (toDomOfSqrt hT hd y)
      map_add' := fun y₁ y₂ ↦ by rw [← map_add]; congr 1; ext; exact _root_.map_add S y₁ y₂
      map_smul' := fun c y ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1; ext; exact _root_.map_smul S c y }
  let TS : H₁ →L[𝕜] H₂ := TS_lin.mkContinuous 1 fun y ↦ by
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hid := T.norm_sq_sqrtInvOneAddAdjointComp_add_apply hT hd y
    have hnonneg : 0 ≤ ‖S y‖ ^ 2 := sq_nonneg _
    change ‖S y‖ ^ 2 + ‖T (toDomOfSqrt hT hd y)‖ ^ 2 = ‖y‖ ^ 2 at hid
    change ‖T (toDomOfSqrt hT hd y)‖ ^ 2 ≤ ‖y‖ ^ 2
    linarith
  let J : H₁ →L[𝕜] WithLp 2 (H₁ × H₂) :=
    (WithLp.prodContinuousLinearEquiv 2 𝕜 H₁ H₂).symm.toContinuousLinearMap.comp (S.prod TS)
  have hJ_iso : Isometry J := AddMonoidHomClass.isometry_of_norm J fun y ↦ by
    have hp : ‖J y‖ ^ 2 = ‖S y‖ ^ 2 + ‖TS y‖ ^ 2 := by simp [J, WithLp.prod_norm_sq_eq_of_L2]
    have hsq := hp.trans (T.norm_sq_sqrtInvOneAddAdjointComp_add_apply hT hd y)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hJ_closed : _root_.IsClosed (J.range : Set (WithLp 2 (H₁ × H₂))) := by
    have hr : (J.range : Set (WithLp 2 (H₁ × H₂))) = Set.range J := by
      ext q; simp [LinearMap.mem_range]
    rw [hr]; exact hJ_iso.isClosedEmbedding.isClosed_range
  let G : Submodule 𝕜 (WithLp 2 (H₁ × H₂)) :=
    T.graph.comap (WithLp.prodContinuousLinearEquiv 2 𝕜 H₁ H₂).toLinearMap
  have hJG : J.range ≤ G := by
    rintro _ ⟨y, rfl⟩
    rw [Submodule.mem_comap]
    exact T.mem_graph (toDomOfSqrt hT hd y)
  have : CompleteSpace J.range := hJ_closed.completeSpace_coe
  let p : WithLp 2 (H₁ × H₂) := WithLp.toLp 2 (x, T ⟨x, hx⟩)
  obtain ⟨u, hu, z, hz, huz⟩ := J.range.exists_add_mem_mem_orthogonal p
  have hzG : z ∈ G := by
    rw [eq_sub_of_add_eq' huz.symm]; exact G.sub_mem (T.mem_graph ⟨x, hx⟩) (hJG hu)
  obtain ⟨x₀, hx₀1, hx₀2⟩ := T.mem_graph_iff.mp (Submodule.mem_comap.mp hzG)
  change (x₀ : H₁) = (WithLp.ofLp z).1 at hx₀1
  change T x₀ = (WithLp.ofLp z).2 at hx₀2
  have hz_perp : ∀ w : H₁, ⟪(WithLp.ofLp z).1, w⟫_𝕜 = 0 := by
    intro w
    have horth := (Submodule.mem_orthogonal _ z).mp hz (J (S w)) ⟨S w, rfl⟩
    have hSS : S (S w) = B w := by
      dsimp only [B, S]; rw [← mul_apply_apply, T.sqrtInvOneAddAdjointComp_sq hT hd]
    let bw := toAdjCompDom hT hd w
    have hTS_Sw : TS (S w) = T ⟨(bw : H₁), T.adjointComp_domain_le (x := (bw : H₁)) bw.2⟩ := by
      change T (toDomOfSqrt hT hd (S w)) = T ⟨(bw : H₁), _⟩; congr 1; exact Subtype.ext hSS
    have hinner : ⟪(bw : H₁), (WithLp.ofLp z).1⟫_𝕜 +
        ⟪T ⟨(bw : H₁), T.adjointComp_domain_le (x := (bw : H₁)) bw.2⟩,
          (WithLp.ofLp z).2⟫_𝕜 = 0 := by
      simpa [J, B, bw, toAdjCompDom, hSS, hTS_Sw, WithLp.prod_inner_apply] using horth
    rw [← hx₀2, ← inner_adjointComp hd bw x₀.2, ← hx₀1, ← inner_add_left,
      toAdjCompDom_add_adjointComp hT hd w] at hinner
    have hconj := congrArg (starRingEnd 𝕜) hinner
    simpa only [hx₀1, inner_conj_symm, _root_.map_zero] using hconj
  have hz1 : (WithLp.ofLp z).1 = 0 := inner_self_eq_zero.mp (hz_perp (WithLp.ofLp z).1)
  have hz2 : (WithLp.ofLp z).2 = 0 := by
    have hx₀0 : x₀ = 0 := Subtype.ext (hx₀1.trans hz1)
    rw [← hx₀2, hx₀0, map_zero]
  have hz0 : z = 0 := WithLp.ofLp_injective 2 (Prod.ext hz1 hz2)
  rw [hz0, add_zero] at huz
  obtain ⟨y, hy⟩ := hu
  refine ⟨y, ?_⟩
  have h1 := congrArg (fun q : WithLp 2 (H₁ × H₂) ↦ (WithLp.ofLp q).1) (hy.trans huz.symm)
  simpa [J, p] using h1

/-- Square identity `CFC.sqrt (1 - B) ^ 2 = 1 - B` for closed densely defined `T`. -/
theorem sqrt_one_sub_invOneAddAdjointComp_sq {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) :
    CFC.sqrt (1 - T.invOneAddAdjointComp) * CFC.sqrt (1 - T.invOneAddAdjointComp) =
      1 - T.invOneAddAdjointComp :=
  CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr (T.invOneAddAdjointComp_le_one hT hd))

/-- Functional-calculus representation `S = cfc Real.sqrt B`. -/
theorem cfc_sqrt_invOneAddAdjointComp_eq {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) :
    T.sqrtInvOneAddAdjointComp = cfc Real.sqrt T.invOneAddAdjointComp := by
  rw [sqrtInvOneAddAdjointComp_def,
    CFC.sqrt_eq_real_sqrt T.invOneAddAdjointComp (T.invOneAddAdjointComp_nonneg hT hd),
    cfcₙ_eq_cfc]

/-- Functional-calculus representation `CFC.sqrt (1 - B) = cfc (fun t ↦ √(1 - t)) B`. -/
theorem cfc_sqrt_one_sub_eq {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) :
    CFC.sqrt (1 - T.invOneAddAdjointComp) =
      cfc (fun t : ℝ ↦ Real.sqrt (1 - t)) T.invOneAddAdjointComp := by
  let B := T.invOneAddAdjointComp
  have hBsa : IsSelfAdjoint B := T.isSelfAdjoint_invOneAddAdjointComp hT hd
  have h1B_cfc : 1 - B = cfc (fun t : ℝ ↦ 1 - t) B := by
    rw [cfc_sub (fun _ ↦ (1 : ℝ)) (fun t : ℝ ↦ t) B, cfc_const (1 : ℝ) B hBsa, cfc_id' ℝ B hBsa,
      Algebra.algebraMap_eq_smul_one, one_smul]
  rw [CFC.sqrt_eq_real_sqrt (1 - B) (sub_nonneg.mpr (T.invOneAddAdjointComp_le_one hT hd)),
    cfcₙ_eq_cfc, h1B_cfc, ← cfc_comp Real.sqrt (fun t : ℝ ↦ 1 - t) B]
  rfl

/-- Commutativity `S * CFC.sqrt (1 - B) = CFC.sqrt (1 - B) * S`. -/
theorem sqrtInvOneAddAdjointComp_comm_sqrt_one_sub {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) :
    T.sqrtInvOneAddAdjointComp * CFC.sqrt (1 - T.invOneAddAdjointComp) =
      CFC.sqrt (1 - T.invOneAddAdjointComp) * T.sqrtInvOneAddAdjointComp := by
  rw [cfc_sqrt_invOneAddAdjointComp_eq hT hd, cfc_sqrt_one_sub_eq hT hd,
    ← cfc_mul Real.sqrt (fun t : ℝ ↦ Real.sqrt (1 - t)) T.invOneAddAdjointComp,
    ← cfc_mul (fun t : ℝ ↦ Real.sqrt (1 - t)) Real.sqrt T.invOneAddAdjointComp]
  congr 1; ext t; exact mul_comm _ _

/-- If `P₁ ⊕ P₂` leaves a closed submodule `G ⊆ E₁ × E₂` invariant, so does
`CFC.sqrt P₁ ⊕ CFC.sqrt P₂`. -/
theorem cfc_sqrt_prod_maps_closed_submodule
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    {P₁ : E₁ →L[𝕜] E₁} {P₂ : E₂ →L[𝕜] E₂} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    {G : Submodule 𝕜 (E₁ × E₂)} (hG : _root_.IsClosed (G : Set (E₁ × E₂)))
    (hPG : ∀ p ∈ G, (P₁ p.1, P₂ p.2) ∈ G) :
    ∀ p ∈ G, (CFC.sqrt P₁ p.1, CFC.sqrt P₂ p.2) ∈ G := by
  let H := WithLp 2 (E₁ × E₂)
  let e := WithLp.prodContinuousLinearEquiv 2 𝕜 E₁ E₂
  let diagOp : (E₁ →L[𝕜] E₁) → (E₂ →L[𝕜] E₂) → H →L[𝕜] H := fun A₁ A₂ ↦
    e.symm.toContinuousLinearMap.comp
      ((A₁.comp (ContinuousLinearMap.fst 𝕜 E₁ E₂)).prod
        (A₂.comp (ContinuousLinearMap.snd 𝕜 E₁ E₂)) |>.comp e.toContinuousLinearMap)
  have hdiag_apply : ∀ (A₁ : E₁ →L[𝕜] E₁) (A₂ : E₂ →L[𝕜] E₂) (q : H),
      WithLp.ofLp (diagOp A₁ A₂ q) = (A₁ (WithLp.ofLp q).1, A₂ (WithLp.ofLp q).2) :=
    fun _ _ _ ↦ rfl
  have hdiag_fst : ∀ (A₁ : E₁ →L[𝕜] E₁) (A₂ : E₂ →L[𝕜] E₂) (q : WithLp 2 (E₁ × E₂)),
      (diagOp A₁ A₂ q).fst = A₁ q.fst := fun _ _ _ ↦ rfl
  have hdiag_snd : ∀ (A₁ : E₁ →L[𝕜] E₁) (A₂ : E₂ →L[𝕜] E₂) (q : WithLp 2 (E₁ × E₂)),
      (diagOp A₁ A₂ q).snd = A₂ q.snd := fun _ _ _ ↦ rfl
  have hprod_inner : ∀ a b : WithLp 2 (E₁ × E₂),
      ⟪a, b⟫_𝕜 = ⟪a.fst, b.fst⟫_𝕜 + ⟪a.snd, b.snd⟫_𝕜 := fun _ _ ↦ rfl
  let G' : Submodule 𝕜 H := G.comap e.toLinearMap
  have hG'_closed : _root_.IsClosed (G' : Set H) := hG.preimage e.continuous
  have : StarModule ℝ (H →L[𝕜] H) :=
    ⟨fun r X ↦ by
      rw [← algebraMap_smul 𝕜 r X, star_smul, RCLike.star_def, RCLike.conj_ofReal, star_trivial r,
        algebraMap_smul]⟩
  let S : StarSubalgebra ℝ (H →L[𝕜] H) :=
    { carrier := {X : H →L[𝕜] H | (∀ q ∈ G', X q ∈ G') ∧ ∀ q ∈ G', (star X) q ∈ G'}
      mul_mem' := fun {X Y} hX hY ↦ ⟨fun q hq ↦ hX.1 _ (hY.1 q hq), fun q hq ↦ by
        simp only [star_mul, mul_apply_apply]; exact hY.2 _ (hX.2 q hq)⟩
      one_mem' := ⟨fun _ hq ↦ hq, fun _ hq ↦ by rw [star_one]; exact hq⟩
      add_mem' := fun {X Y} hX hY ↦ ⟨fun q hq ↦ G'.add_mem (hX.1 q hq) (hY.1 q hq),
        fun q hq ↦ by simp only [star_add]; exact G'.add_mem (hX.2 q hq) (hY.2 q hq)⟩
      zero_mem' := ⟨fun _ _ ↦ G'.zero_mem, fun _ _ ↦ by simp only [star_zero]; exact G'.zero_mem⟩
      algebraMap_mem' := fun r ↦
        ⟨fun q hq ↦ by
            rw [Algebra.algebraMap_eq_smul_one, ← algebraMap_smul 𝕜 r (1 : H →L[𝕜] H),
              _root_.smul_apply, one_apply_eq_self]
            exact G'.smul_mem (algebraMap ℝ 𝕜 r) hq,
          fun q hq ↦ by
            rw [Algebra.algebraMap_eq_smul_one, ← algebraMap_smul 𝕜 r (1 : H →L[𝕜] H),
              star_smul, RCLike.star_def, RCLike.conj_ofReal, star_one,
              _root_.smul_apply, one_apply_eq_self]
            exact G'.smul_mem (algebraMap ℝ 𝕜 r) hq⟩
      star_mem' := fun {X} hX ↦ ⟨hX.2, fun q hq ↦ by rw [star_star]; exact hX.1 q hq⟩ }
  have hS_closed : _root_.IsClosed (S : Set (H →L[𝕜] H)) := by
    have heq : (S : Set (H →L[𝕜] H)) =
        (⋂ q ∈ (G' : Set H), {X : H →L[𝕜] H | X q ∈ (G' : Set H)}) ∩
        (⋂ q ∈ (G' : Set H), {X : H →L[𝕜] H | (star X) q ∈ (G' : Set H)}) := by
      ext X; simp [S]
    rw [heq]
    exact IsClosed.inter
      (isClosed_biInter fun q _ ↦ hG'_closed.preimage (ContinuousLinearMap.apply 𝕜 H q).continuous)
      (isClosed_biInter fun q _ ↦ hG'_closed.preimage
        ((ContinuousLinearMap.apply 𝕜 H q).continuous.comp continuous_star))
  have hP_diag_mem : diagOp P₁ P₂ ∈ S := by
    have hinv : ∀ q ∈ G', diagOp P₁ P₂ q ∈ G' := fun q hq ↦ by
      rw [Submodule.mem_comap]; exact hPG _ (Submodule.mem_comap.mp hq)
    have hP_star : star (diagOp P₁ P₂) = diagOp P₁ P₂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.isSelfAdjoint_iff',
        ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro q₁ q₂
      have h1 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP₁.isSelfAdjoint
      have h2 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP₂.isSelfAdjoint
      dsimp only [H] at q₁ q₂
      simp only [hprod_inner, ContinuousLinearMap.coe_coe, hdiag_fst, hdiag_snd]
      exact congrArg₂ (· + ·) (h1 q₁.fst q₂.fst) (h2 q₁.snd q₂.snd)
    exact ⟨hinv, fun q hq ↦ by rw [hP_star]; exact hinv q hq⟩
  have hsqrt_diag : CFC.sqrt (diagOp P₁ P₂) = diagOp (CFC.sqrt P₁) (CFC.sqrt P₂) := by
    refine CFC.sqrt_unique ?_ ?_
    · ext q; apply WithLp.ofLp_injective 2
      rw [mul_apply_apply, hdiag_apply, hdiag_apply, ← mul_apply_apply, ← mul_apply_apply,
        CFC.sqrt_mul_sqrt_self P₁ hP₁, CFC.sqrt_mul_sqrt_self P₂ hP₂]
      exact (hdiag_apply P₁ P₂ q).symm
    · rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
      refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun q₁ q₂ ↦ ?_, fun q ↦ ?_⟩
      · have h1 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
          (CFC.sqrt_nonneg P₁).isSelfAdjoint
        have h2 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
          (CFC.sqrt_nonneg P₂).isSelfAdjoint
        dsimp only [H] at q₁ q₂
        simp only [hprod_inner, ContinuousLinearMap.coe_coe, hdiag_fst, hdiag_snd]
        exact congrArg₂ (· + ·) (h1 q₁.fst q₂.fst) (h2 q₁.snd q₂.snd)
      · change 0 ≤ RCLike.re ⟪diagOp (CFC.sqrt P₁) (CFC.sqrt P₂) q, q⟫_𝕜
        dsimp only [H] at q
        simp only [hprod_inner, hdiag_fst, hdiag_snd, _root_.map_add]
        have h1 := (ContinuousLinearMap.nonneg_iff_isPositive.mp
          (CFC.sqrt_nonneg P₁)).re_inner_nonneg_left q.fst
        have h2 := (ContinuousLinearMap.nonneg_iff_isPositive.mp
          (CFC.sqrt_nonneg P₂)).re_inner_nonneg_left q.snd
        linarith
  have hP_diag_nonneg : 0 ≤ diagOp P₁ P₂ := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun q₁ q₂ ↦ ?_, fun q ↦ ?_⟩
    · have h1 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP₁.isSelfAdjoint
      have h2 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP₂.isSelfAdjoint
      dsimp only [H] at q₁ q₂
      simp only [hprod_inner, ContinuousLinearMap.coe_coe, hdiag_fst, hdiag_snd]
      exact congrArg₂ (· + ·) (h1 q₁.fst q₂.fst) (h2 q₁.snd q₂.snd)
    · change 0 ≤ RCLike.re ⟪diagOp P₁ P₂ q, q⟫_𝕜
      dsimp only [H] at q
      simp only [hprod_inner, hdiag_fst, hdiag_snd, _root_.map_add]
      have h1 := (ContinuousLinearMap.nonneg_iff_isPositive.mp hP₁).re_inner_nonneg_left q.fst
      have h2 := (ContinuousLinearMap.nonneg_iff_isPositive.mp hP₂).re_inner_nonneg_left q.snd
      linarith
  have hcfc_mem : CFC.sqrt (diagOp P₁ P₂) ∈ S := by
    rw [CFC.sqrt_eq_real_sqrt (diagOp P₁ P₂) hP_diag_nonneg, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
    exact cfc_mem (𝕜' := ℝ) Real.sqrt hP_diag_mem
  rw [hsqrt_diag] at hcfc_mem
  intro p hp
  exact hcfc_mem.1 (WithLp.toLp 2 p) hp

end SqrtInverseOneAddAdjointComp

end LinearPMap

end
