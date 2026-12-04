/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.PolarDecomposition

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import TauCeti.Analysis.InnerProductSpace.LinearPMap.PairShift
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint

/-!
# Woronowicz Bounded Transform of Unbounded Operators

This module develops Woronowicz's bounded transform (or `z`-transform)
`Z_T = T (I + T† T)^{-1/2} = V (I - (I + T† T)⁻¹)^{1/2} : H₁ →L[𝕜] H₂` for closed, densely defined
partial linear maps `T : H₁ →ₗ.[𝕜] H₂` between Hilbert spaces over any `RCLike` scalar field `𝕜`
(covering both `ℝ` and `ℂ`).

## Main declarations

* `LinearPMap.boundedTransform`: the bounded contraction
  `Z_T = T.polarFactor.comp (CFC.sqrt (1 - T.invOneAddAdjointComp))`, together with
  `boundedTransform_def`, `boundedTransform_apply_sqrtInvOneAddAdjointComp`,
  `norm_boundedTransform_le_one`, `adjoint_boundedTransform`, `adjoint_comp_boundedTransform`,
  `boundedTransform_comp_adjoint`, `ker_boundedTransform_eq`, `range_boundedTransform_eq`,
  `domain_eq_top_iff_norm_boundedTransform_lt_one`, and
  `norm_boundedTransform_eq_one_of_domain_ne_top`.
* `LinearPMap.exists_polarDecomposition_nilpotent_euclideanSpace`: nontrivial witness on
  `EuclideanSpace 𝕜 (Fin 2)` for the rank-one nilpotent matrix `[[0, 1], [0, 0]]`.

## References

* S. L. Woronowicz, *Unbounded elements affiliated with C*-algebras and non-compact quantum groups*,
  Comm. Math. Phys. 136 (1991), 399–432.
* W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill (1991), Chapter 13.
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

private def domToMod {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed) (hd : Dense (T.domain : Set H₁)) (x : T.domain) :
    T.modulus.domain :=
  ⟨(x : H₁), (T.modulus_domain_eq hT hd).symm ▸ x.2⟩

private theorem exists_sqrt_preimage_domain {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed) (hd : Dense (T.domain : Set H₁)) (x : T.domain) :
    ∃ y : H₁, T.sqrtInvOneAddAdjointComp y = (x : H₁) := by
  have hx : (x : H₁) ∈ T.sqrtInvOneAddAdjointComp.range := by
    rw [T.range_sqrtInvOneAddAdjointComp_eq_domain hT hd]; exact x.2
  exact LinearMap.mem_range.mp hx

/-! ### Woronowicz Bounded Transform `Z_T = T (I + T† T)^{-1/2}` -/

section BoundedTransform

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- The Woronowicz bounded transform `Z_T = V (I - (I + T† T)⁻¹)^{1/2} ∈ B(H₁, H₂)`. -/
noncomputable def boundedTransform (T : H₁ →ₗ.[𝕜] H₂) : H₁ →L[𝕜] H₂ :=
  T.polarFactor.comp (CFC.sqrt ((1 : H₁ →L[𝕜] H₁) - T.invOneAddAdjointComp))

/-- Definitional unfolding `T.boundedTransform = T.polarFactor.comp (CFC.sqrt (1 - B))`. -/
theorem boundedTransform_def (T : H₁ →ₗ.[𝕜] H₂) :
    T.boundedTransform = T.polarFactor.comp (CFC.sqrt (1 - T.invOneAddAdjointComp)) := rfl

/-- `Z_T y = T ((I + T† T)^{-1/2} y)` for every `y : H₁`. -/
theorem boundedTransform_apply_sqrtInvOneAddAdjointComp {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (y : H₁) :
    T.boundedTransform y =
      T ⟨T.sqrtInvOneAddAdjointComp y, T.sqrtInvOneAddAdjointComp_mem_domain hT hd y⟩ := by
  rw [boundedTransform_def, ContinuousLinearMap.comp_apply,
    ← T.modulus_apply_sqrtInvOneAddAdjointComp hT hd y,
    T.polarFactor_apply_modulus hT hd
      ⟨T.sqrtInvOneAddAdjointComp y, T.sqrtInvOneAddAdjointComp_mem_domain hT hd y⟩]

/-- Contraction bound `‖Z_T‖ ≤ 1`. -/
theorem norm_boundedTransform_le_one {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) : ‖T.boundedTransform‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  rw [one_mul, T.boundedTransform_apply_sqrtInvOneAddAdjointComp hT hd y]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hid := T.norm_sq_sqrtInvOneAddAdjointComp_add_apply hT hd y
  have hnonneg : 0 ≤ ‖T.sqrtInvOneAddAdjointComp y‖ ^ 2 := sq_nonneg _
  linarith

/-- Defect identity `Z_T† Z_T = I - (I + T† T)⁻¹`. -/
theorem adjoint_comp_boundedTransform {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) :
    T.boundedTransform.adjoint.comp T.boundedTransform = 1 - T.invOneAddAdjointComp := by
  let R := CFC.sqrt (1 - T.invOneAddAdjointComp)
  have hRadj : R.adjoint = R :=
    (ContinuousLinearMap.star_eq_adjoint R).symm.trans
      (CFC.sqrt_nonneg (1 - T.invOneAddAdjointComp)).isSelfAdjoint
  have hPR : ∀ y : H₁, (T.ker : Submodule 𝕜 H₁)ᗮ.starProjection (R y) = R y := fun y ↦ by
    have hmem : R y ∈ (T.ker : Submodule 𝕜 H₁)ᗮ := by
      rw [← T.topologicalClosure_range_modulus_eq hT hd]
      exact (PaperLib.LinearPMap.range T.modulus).le_topologicalClosure
        (PaperLib.LinearPMap.mem_range.mpr
          ⟨domToMod hT hd (toDomOfSqrt hT hd y),
            T.modulus_apply_sqrtInvOneAddAdjointComp hT hd y⟩)
    exact Submodule.starProjection_eq_self_iff.mpr hmem
  ext y
  rw [boundedTransform_def, ContinuousLinearMap.adjoint_comp, hRadj]
  change (R * ((T.polarFactor.adjoint.comp T.polarFactor) * R)) y = _
  rw [T.adjoint_polarFactor_comp_polarFactor hT hd, mul_apply_apply, mul_apply_apply, hPR y,
    ← mul_apply_apply, sqrt_one_sub_invOneAddAdjointComp_sq hT hd]

private theorem sqrtInvOneAddAdjointComp_eq_self_of_invOneAddAdjointComp_eq_self
    {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed) (hd : Dense (T.domain : Set H₁))
    {w : H₁} (hBw : T.invOneAddAdjointComp w = w) : T.sqrtInvOneAddAdjointComp w = w := by
  let S := T.sqrtInvOneAddAdjointComp
  have h1 : (1 + S) (w - S w) = 0 := by
    rw [_root_.map_sub, _root_.add_apply, one_apply_eq_self, _root_.add_apply, one_apply_eq_self,
      ← mul_apply_apply, T.sqrtInvOneAddAdjointComp_sq hT hd, hBw]; abel
  have h2 : ‖w - S w‖ ≤ ‖(1 + S) (w - S w)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hre : 0 ≤ RCLike.re ⟪S (w - S w), w - S w⟫_𝕜 :=
      T.isPositive_sqrtInvOneAddAdjointComp.re_inner_nonneg_left _
    have hrhs : ‖(1 + S) (w - S w)‖ ^ 2 =
        ‖w - S w‖ ^ 2 + 2 * RCLike.re ⟪S (w - S w), w - S w⟫_𝕜 + ‖S (w - S w)‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), _root_.add_apply, one_apply_eq_self, inner_add_left,
        inner_add_right, inner_add_right, _root_.map_add, _root_.map_add, _root_.map_add,
        inner_self_eq_norm_sq, inner_self_eq_norm_sq, inner_re_symm (S (w - S w)) (w - S w)]
      ring
    have hsq : 0 ≤ ‖S (w - S w)‖ ^ 2 := sq_nonneg _
    linarith
  rw [h1, norm_zero] at h2
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp h2)).symm

/-- **Adjoint of the bounded transform `Z_T† = Z_{T†}`.** -/
theorem adjoint_boundedTransform {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) : T.boundedTransform.adjoint = T.adjoint.boundedTransform := by
  have hd_adj : Dense (T.adjoint.domain : Set H₂) := LinearPMap.dense_adjoint_domain hT.isClosable
  have hcl_adj : T.adjoint.IsClosed := adjoint_isClosed hd
  have hSB_comm : ∀ v : H₁, T.sqrtInvOneAddAdjointComp (T.invOneAddAdjointComp v) =
      T.invOneAddAdjointComp (T.sqrtInvOneAddAdjointComp v) := fun v ↦ by
    change (T.sqrtInvOneAddAdjointComp * T.invOneAddAdjointComp) v =
      (T.invOneAddAdjointComp * T.sqrtInvOneAddAdjointComp) v
    rw [← T.sqrtInvOneAddAdjointComp_sq hT hd, mul_assoc]
  have hB_comm : ∀ v : H₁, T.adjoint.invOneAddAdjointComp (T.boundedTransform v) =
      T.boundedTransform (T.invOneAddAdjointComp v) := fun v ↦ by
    let s1 := T.sqrtInvOneAddAdjointComp v
    let x1 := toAdjCompDom hT hd s1
    have hmem_Tadj : T ⟨(x1 : H₁), T.adjointComp_domain_le (x := (x1 : H₁)) x1.2⟩ ∈
        T.adjoint.domain := (mem_adjointComp_domain.mp x1.2).choose_spec
    have hTT : T.adjoint ⟨T ⟨(x1 : H₁), T.adjointComp_domain_le (x := (x1 : H₁)) x1.2⟩,
        hmem_Tadj⟩ = s1 - (x1 : H₁) := by
      rw [← adjointComp_apply T x1]
      exact eq_sub_of_add_eq' (toAdjCompDom_add_adjointComp hT hd s1)
    have hTT_mem : T† ⟨T ⟨(x1 : H₁), T.adjointComp_domain_le (x := (x1 : H₁)) x1.2⟩,
        hmem_Tadj⟩ ∈ T††.domain := by
      rw [hT.adjoint_adjoint hd, hTT]
      exact T.domain.sub_mem (T.sqrtInvOneAddAdjointComp_mem_domain hT hd v)
        (T.adjointComp_domain_le (x := (x1 : H₁)) x1.2)
    have hZB₁_dom :
        T.boundedTransform (T.invOneAddAdjointComp v) ∈ T.adjoint.adjointComp.domain := by
      rw [T.boundedTransform_apply_sqrtInvOneAddAdjointComp hT hd (T.invOneAddAdjointComp v)]
      convert mem_adjointComp_domain.mpr ⟨hmem_Tadj, hTT_mem⟩ using 2
      exact Subtype.ext (hSB_comm v)
    have hZ_B1_val : T.boundedTransform (T.invOneAddAdjointComp v) =
        T ⟨(x1 : H₁), T.adjointComp_domain_le (x := (x1 : H₁)) x1.2⟩ := by
      rw [T.boundedTransform_apply_sqrtInvOneAddAdjointComp hT hd (T.invOneAddAdjointComp v)]
      congr 1; exact Subtype.ext (hSB_comm v)
    have hZ_eq : T.boundedTransform v = T.boundedTransform (T.invOneAddAdjointComp v) +
        T.adjoint.adjointComp ⟨T.boundedTransform (T.invOneAddAdjointComp v), hZB₁_dom⟩ := by
      conv_lhs => rw [T.boundedTransform_apply_sqrtInvOneAddAdjointComp hT hd v]
      conv_rhs =>
        congr
        rw [hZ_B1_val]
      rw [adjointComp_apply]
      have hsub2 : (⟨T.sqrtInvOneAddAdjointComp v,
          T.sqrtInvOneAddAdjointComp_mem_domain hT hd v⟩ : T.domain) =
          ⟨(x1 : H₁), T.adjointComp_domain_le (x := (x1 : H₁)) x1.2⟩ +
            ⟨s1 - (x1 : H₁), T.domain.sub_mem (T.sqrtInvOneAddAdjointComp_mem_domain hT hd v)
              (T.adjointComp_domain_le (x := (x1 : H₁)) x1.2)⟩ := by
        ext; exact (add_sub_cancel _ _).symm
      rw [hsub2, map_add]; congr 1
      have harg_eq : (⟨T.boundedTransform (T.invOneAddAdjointComp v),
          T.adjoint.adjointComp_domain_le hZB₁_dom⟩ : T.adjoint.domain) =
          ⟨T ⟨(x1 : H₁), T.adjointComp_domain_le (x := (x1 : H₁)) x1.2⟩, hmem_Tadj⟩ :=
        Subtype.ext hZ_B1_val
      have hTadj_dom : T† ⟨T.boundedTransform (T.invOneAddAdjointComp v),
          T.adjoint.adjointComp_domain_le hZB₁_dom⟩ ∈ T.domain :=
        (congrArg LinearPMap.domain (hT.adjoint_adjoint hd)) ▸
          (mem_adjointComp_domain.mp hZB₁_dom).choose_spec
      rw [adjoint_adjoint_apply_of_isClosed hT hd _
        ((mem_adjointComp_domain.mp hZB₁_dom).choose_spec) hTadj_dom]
      congr 1; apply Subtype.ext
      change s1 - (x1 : H₁) = T.adjoint ⟨T.boundedTransform (T.invOneAddAdjointComp v),
        T.adjoint.adjointComp_domain_le hZB₁_dom⟩
      rw [harg_eq, hTT]
    exact (congrArg T.adjoint.invOneAddAdjointComp hZ_eq).trans
      (T.adjoint.invOneAddAdjointComp_apply_add_adjointComp hcl_adj hd_adj
        ⟨T.boundedTransform (T.invOneAddAdjointComp v), hZB₁_dom⟩)
  have hS_comm : ∀ v : H₁, T.adjoint.sqrtInvOneAddAdjointComp (T.boundedTransform v) =
      T.boundedTransform (T.sqrtInvOneAddAdjointComp v) := fun v ↦ by
    have hG_closed :
        _root_.IsClosed ((T.boundedTransform : H₁ →ₗ[𝕜] H₂).graph : Set (H₁ × H₂)) := by
      have hset : ((T.boundedTransform : H₁ →ₗ[𝕜] H₂).graph : Set (H₁ × H₂)) =
          {p | T.boundedTransform p.1 = p.2} := by ext p; simp [LinearMap.mem_graph_iff, eq_comm]
      rw [hset]
      exact isClosed_eq (T.boundedTransform.continuous.comp continuous_fst) continuous_snd
    have hSG := cfc_sqrt_prod_maps_closed_submodule (T.invOneAddAdjointComp_nonneg hT hd)
      (T.adjoint.invOneAddAdjointComp_nonneg hcl_adj hd_adj) hG_closed
      (fun ⟨v, w⟩ hp ↦ by
        simp only [LinearMap.mem_graph_iff] at hp ⊢
        rw [hp]
        exact hB_comm v)
    have hmem := hSG (v, T.boundedTransform v) (by simp [LinearMap.mem_graph_iff])
    simp only [LinearMap.mem_graph_iff] at hmem
    exact hmem
  have hagree_range : ∀ v : H₁,
      T.adjoint.boundedTransform (T.boundedTransform v) =
        T.boundedTransform.adjoint (T.boundedTransform v) := fun v ↦ by
    rw [T.adjoint.boundedTransform_apply_sqrtInvOneAddAdjointComp
      hcl_adj hd_adj (T.boundedTransform v)]
    change T† (toDomOfSqrt hcl_adj hd_adj (T.boundedTransform v)) = _
    rw [show toDomOfSqrt hcl_adj hd_adj (T.boundedTransform v) =
        ⟨T.boundedTransform (T.sqrtInvOneAddAdjointComp v), by
          rw [← hS_comm v]; exact T.adjoint.sqrtInvOneAddAdjointComp_mem_domain hcl_adj hd_adj _⟩
        from Subtype.ext (hS_comm v)]
    have hZSv : T.boundedTransform (T.sqrtInvOneAddAdjointComp v) =
        T ⟨(toAdjCompDom hT hd v : H₁),
          T.adjointComp_domain_le (x := (toAdjCompDom hT hd v : H₁)) (toAdjCompDom hT hd v).2⟩ := by
      rw [T.boundedTransform_apply_sqrtInvOneAddAdjointComp hT hd (T.sqrtInvOneAddAdjointComp v)]
      congr 1; refine Subtype.ext ?_
      change (T.sqrtInvOneAddAdjointComp * T.sqrtInvOneAddAdjointComp) v = T.invOneAddAdjointComp v
      rw [T.sqrtInvOneAddAdjointComp_sq hT hd]
    rw [show (⟨T.boundedTransform (T.sqrtInvOneAddAdjointComp v), _⟩ : T.adjoint.domain) =
        ⟨T ⟨(toAdjCompDom hT hd v : H₁),
            T.adjointComp_domain_le (x := (toAdjCompDom hT hd v : H₁)) (toAdjCompDom hT hd v).2⟩,
          (mem_adjointComp_domain.mp (toAdjCompDom hT hd v).2).choose_spec⟩
        from Subtype.ext hZSv,
      ← adjointComp_apply T (toAdjCompDom hT hd v),
      eq_sub_of_add_eq' (toAdjCompDom_add_adjointComp hT hd v)]
    change _ = (T.boundedTransform.adjoint.comp T.boundedTransform) v
    rw [T.adjoint_comp_boundedTransform hT hd, _root_.sub_apply, one_apply_eq_self]; rfl
  ext z
  obtain ⟨u, hu, w, hw, rfl⟩ :=
    T.boundedTransform.range.topologicalClosure.exists_add_mem_mem_orthogonal z
  have hw_Zadj : T.boundedTransform.adjoint w = 0 := inner_self_eq_zero.mp (by
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (Submodule.mem_orthogonal _ w).mp hw _
      (T.boundedTransform.range.le_topologicalClosure ⟨_, rfl⟩))
  have hw_Z' : T.adjoint.boundedTransform w = 0 := by
    have hrange_Z : T.boundedTransform.range = PaperLib.LinearPMap.range T := by
      ext y; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
      refine ⟨fun ⟨v, hv⟩ ↦ PaperLib.LinearPMap.mem_range.mpr
        ⟨toDomOfSqrt hT hd v,
          (T.boundedTransform_apply_sqrtInvOneAddAdjointComp hT hd v).symm.trans hv⟩,
        fun hy ↦ ?_⟩
      obtain ⟨x, rfl⟩ := PaperLib.LinearPMap.mem_range.mp hy
      obtain ⟨v, hv⟩ := exists_sqrt_preimage_domain hT hd x
      refine ⟨v, ?_⟩
      rw [T.boundedTransform_apply_sqrtInvOneAddAdjointComp hT hd v]; congr 1; exact Subtype.ext hv
    have hw_orth : w ∈ (PaperLib.LinearPMap.range T)ᗮ :=
      Submodule.orthogonal_le (hrange_Z ▸ T.boundedTransform.range.le_topologicalClosure) hw
    obtain ⟨u_w, huw1, huw2⟩ := mem_ker_iff.mp (by
      rw [T.ker_adjoint_eq_orthogonal_range hd]; exact hw_orth)
    have hw_dom : w ∈ T.adjoint.domain := huw1 ▸ u_w.2
    have hw_adjComp : w ∈ T.adjoint.adjointComp.domain :=
      mem_adjointComp_domain.mpr ⟨hw_dom, by
        have h1 : T.adjoint ⟨w, hw_dom⟩ = 0 := by
          rw [← huw2]; congr 1; exact Subtype.ext huw1
        rw [h1]; exact T.adjoint.adjoint.domain.zero_mem⟩
    have hadjComp0 : T.adjoint.adjointComp ⟨w, hw_adjComp⟩ = 0 := by
      rw [adjointComp_apply]
      have hsub : ∀ h_mem : T.adjoint ⟨w, hw_dom⟩ ∈ T.adjoint.adjoint.domain,
          (⟨T.adjoint ⟨w, hw_dom⟩, h_mem⟩ : T.adjoint.adjoint.domain) = 0 := fun h_mem ↦ by
        ext; change (T.adjoint ⟨w, hw_dom⟩ : H₁) = 0
        rw [← huw2]; congr 1; exact Subtype.ext huw1
      rw [hsub _, map_zero]
    have hB₂w : T.adjoint.invOneAddAdjointComp w = w := by
      have h1 := T.adjoint.invOneAddAdjointComp_apply_add_adjointComp hcl_adj hd_adj ⟨w, hw_adjComp⟩
      rwa [hadjComp0, add_zero] at h1
    have hS₂w :=
      sqrtInvOneAddAdjointComp_eq_self_of_invOneAddAdjointComp_eq_self hcl_adj hd_adj hB₂w
    rw [T.adjoint.boundedTransform_apply_sqrtInvOneAddAdjointComp hcl_adj hd_adj w]
    change T† (toDomOfSqrt hcl_adj hd_adj w) = 0
    rw [show toDomOfSqrt hcl_adj hd_adj w = u_w from Subtype.ext (hS₂w.trans huw1), huw2]
  rw [_root_.map_add T.boundedTransform.adjoint, _root_.map_add T.adjoint.boundedTransform,
    hw_Zadj, hw_Z', add_zero, add_zero]
  let eZ : T.boundedTransform.range →L[𝕜] T.boundedTransform.range.topologicalClosure :=
    T.boundedTransform.range.subtypeL.codRestrict _
      (fun y ↦ T.boundedTransform.range.le_topologicalClosure y.2)
  have hdense_eZ : DenseRange eZ := by
    intro y
    have hy_cl : (y : H₂) ∈ _root_.closure (T.boundedTransform.range : Set H₂) := y.2
    rw [Metric.mem_closure_iff] at hy_cl ⊢
    intro ε hε
    obtain ⟨v, hv, hdist⟩ := hy_cl ε hε
    exact ⟨eZ ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, hdist⟩
  refine hdense_eZ.induction_on
    (p := fun q : T.boundedTransform.range.topologicalClosure ↦
      T.boundedTransform.adjoint (q : H₂) = T.adjoint.boundedTransform (q : H₂))
    ⟨u, hu⟩
    (isClosed_eq (T.boundedTransform.adjoint.continuous.comp
        T.boundedTransform.range.topologicalClosure.subtypeL.continuous)
      (T.adjoint.boundedTransform.continuous.comp
        T.boundedTransform.range.topologicalClosure.subtypeL.continuous)) ?_
  rintro ⟨_, ⟨v, rfl⟩⟩
  exact (hagree_range v).symm

/-- Dual defect identity `Z_T Z_T† = I - (I + T T†)⁻¹`. -/
theorem boundedTransform_comp_adjoint {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) :
    T.boundedTransform.comp T.boundedTransform.adjoint = 1 - T.adjoint.invOneAddAdjointComp := by
  calc T.boundedTransform.comp T.boundedTransform.adjoint
      = T.boundedTransform.adjoint.adjoint.comp T.boundedTransform.adjoint := by
          rw [ContinuousLinearMap.adjoint_adjoint]
    _ = T.adjoint.boundedTransform.adjoint.comp T.adjoint.boundedTransform := by
          rw [T.adjoint_boundedTransform hT hd]
    _ = 1 - T.adjoint.invOneAddAdjointComp :=
          T.adjoint.adjoint_comp_boundedTransform (adjoint_isClosed hd)
            (LinearPMap.dense_adjoint_domain hT.isClosable)

/-- `\ker(Z_T) = \ker(T)` for closed densely defined `T`. -/
theorem ker_boundedTransform_eq {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) : T.boundedTransform.ker = T.ker := by
  ext y
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mem_ker_iff]
  constructor
  · intro hZy
    have h1 : (1 - T.invOneAddAdjointComp) y = 0 := by
      rw [← T.adjoint_comp_boundedTransform hT hd, ContinuousLinearMap.comp_apply,
        hZy, _root_.map_zero]
    have hBy : T.invOneAddAdjointComp y = y := (sub_eq_zero.mp h1).symm
    have hy_dom : y ∈ T.domain := by
      rw [← hBy]
      exact T.adjointComp_domain_le (T.invOneAddAdjointComp_mem_adjointComp_domain hT hd y)
    have hSy := sqrtInvOneAddAdjointComp_eq_self_of_invOneAddAdjointComp_eq_self hT hd hBy
    refine ⟨⟨y, hy_dom⟩, rfl, ?_⟩
    rw [T.boundedTransform_apply_sqrtInvOneAddAdjointComp hT hd y,
      show (⟨T.sqrtInvOneAddAdjointComp y,
        T.sqrtInvOneAddAdjointComp_mem_domain hT hd y⟩ : T.domain) = ⟨y, hy_dom⟩ from
        Subtype.ext hSy] at hZy
    exact hZy
  · rintro ⟨u, rfl, hu0⟩
    have hy_adjComp : (u : H₁) ∈ T.adjointComp.domain :=
      mem_adjointComp_domain.mpr ⟨u.2, by rw [hu0]; exact T.adjoint.domain.zero_mem⟩
    have hadjComp0 : T.adjointComp ⟨(u : H₁), hy_adjComp⟩ = 0 := by
      rw [adjointComp_apply]
      have hsub :
          (⟨T ⟨(u : H₁), u.2⟩, (mem_adjointComp_domain.mp hy_adjComp).choose_spec⟩ :
            T.adjoint.domain) = 0 := Subtype.ext hu0
      rw [hsub, map_zero]
    have hBy : T.invOneAddAdjointComp (u : H₁) = (u : H₁) := by
      have h1 := T.invOneAddAdjointComp_apply_add_adjointComp hT hd ⟨(u : H₁), hy_adjComp⟩
      rwa [hadjComp0, add_zero] at h1
    refine (inner_self_eq_zero (𝕜 := 𝕜)).mp ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
      T.adjoint_comp_boundedTransform hT hd, _root_.sub_apply, one_apply_eq_self, hBy, sub_self,
      inner_zero_left]

/-- `\mathrm{ran}(Z_T) = \mathrm{ran}(T)` for closed densely defined `T`. -/
theorem range_boundedTransform_eq {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) :
    T.boundedTransform.range = PaperLib.LinearPMap.range T := by
  ext y
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  refine ⟨fun ⟨v, hv⟩ ↦ PaperLib.LinearPMap.mem_range.mpr
    ⟨toDomOfSqrt hT hd v,
      (T.boundedTransform_apply_sqrtInvOneAddAdjointComp hT hd v).symm.trans hv⟩,
    fun hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := PaperLib.LinearPMap.mem_range.mp hy
  obtain ⟨v, hv⟩ := exists_sqrt_preimage_domain hT hd x
  refine ⟨v, ?_⟩
  rw [T.boundedTransform_apply_sqrtInvOneAddAdjointComp hT hd v]; congr 1; exact Subtype.ext hv

/-- **Boundedness criterion.** `T.domain = ⊤` if and only if `‖Z_T‖ < 1`. -/
theorem domain_eq_top_iff_norm_boundedTransform_lt_one {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) : T.domain = ⊤ ↔ ‖T.boundedTransform‖ < 1 := by
  constructor
  · intro htop
    let T_lin : H₁ →ₗ[𝕜] H₂ :=
      { toFun := fun x ↦ T ⟨x, htop.symm ▸ Submodule.mem_top⟩
        map_add' := fun x y ↦ by rw [← map_add]; rfl
        map_smul' := fun c x ↦ by rw [RingHom.id_apply, ← map_smul]; rfl }
    have hgraph : (T_lin.graph : Set (H₁ × H₂)) = T.graph := by
      ext ⟨x, y⟩
      rw [SetLike.mem_coe, LinearMap.mem_graph_iff, SetLike.mem_coe, LinearPMap.mem_graph_iff]
      dsimp only
      rw [eq_comm]
      refine ⟨fun hy ↦ ⟨⟨x, htop.symm ▸ Submodule.mem_top⟩, rfl, hy⟩, ?_⟩
      rintro ⟨u, hux, huy⟩
      have hu_eq : u = ⟨x, htop.symm ▸ Submodule.mem_top⟩ := Subtype.ext hux
      rw [← huy, hu_eq]; rfl
    let T_clm : H₁ →L[𝕜] H₂ := ⟨T_lin, T_lin.continuous_of_isClosed_graph (hgraph ▸ hT)⟩
    let M : ℝ := ‖T_clm‖
    have hM0 : 0 ≤ M := norm_nonneg T_clm
    have hdenom_pos : 0 < 1 + M ^ 2 := by positivity
    have hq_nonneg : 0 ≤ M / Real.sqrt (1 + M ^ 2) := div_nonneg hM0 (Real.sqrt_nonneg _)
    have hq_lt : M / Real.sqrt (1 + M ^ 2) < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr hdenom_pos)]
      refine (sq_lt_sq₀ hM0 (Real.sqrt_nonneg _)).mp ?_
      rw [Real.sq_sqrt hdenom_pos.le]; linarith
    refine lt_of_le_of_lt ?_ hq_lt
    refine ContinuousLinearMap.opNorm_le_bound _ hq_nonneg fun y ↦ ?_
    rw [T.boundedTransform_apply_sqrtInvOneAddAdjointComp hT hd y]
    have hleM : ‖T (toDomOfSqrt hT hd y)‖ ≤ M * ‖T.sqrtInvOneAddAdjointComp y‖ :=
      T_clm.le_opNorm (T.sqrtInvOneAddAdjointComp y)
    have hpyth : ‖T.sqrtInvOneAddAdjointComp y‖ ^ 2 + ‖T (toDomOfSqrt hT hd y)‖ ^ 2 = ‖y‖ ^ 2 :=
      T.norm_sq_sqrtInvOneAddAdjointComp_add_apply hT hd y
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hq_nonneg (norm_nonneg _))).mp ?_
    rw [mul_pow, div_pow, Real.sq_sqrt hdenom_pos.le, div_mul_eq_mul_div, le_div_iff₀ hdenom_pos]
    change ‖T (toDomOfSqrt hT hd y)‖ ^ 2 * (1 + M ^ 2) ≤ M ^ 2 * ‖y‖ ^ 2
    have hsq1 : ‖T (toDomOfSqrt hT hd y)‖ ^ 2 ≤ M ^ 2 * ‖T.sqrtInvOneAddAdjointComp y‖ ^ 2 := by
      rw [← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _))).mpr hleM
    have h1 : ‖T (toDomOfSqrt hT hd y)‖ ^ 2 * (1 + M ^ 2) =
        ‖T (toDomOfSqrt hT hd y)‖ ^ 2 + M ^ 2 * ‖T (toDomOfSqrt hT hd y)‖ ^ 2 := by ring
    have h2 : M ^ 2 * ‖y‖ ^ 2 =
        M ^ 2 * ‖T.sqrtInvOneAddAdjointComp y‖ ^ 2 + M ^ 2 * ‖T (toDomOfSqrt hT hd y)‖ ^ 2 := by
      rw [← hpyth]; ring
    linarith
  · intro hlt
    have hadj_norm : ‖T.boundedTransform.adjoint‖ ≤ ‖T.boundedTransform‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
      by_cases hy0 : T.boundedTransform.adjoint y = 0
      · rw [hy0, norm_zero]; positivity
      · have hpos : 0 < ‖T.boundedTransform.adjoint y‖ := norm_pos_iff.mpr hy0
        refine (mul_le_mul_iff_left₀ hpos).mp ?_
        calc ‖T.boundedTransform.adjoint y‖ * ‖T.boundedTransform.adjoint y‖
            = ‖T.boundedTransform.adjoint y‖ ^ 2 := (sq _).symm
          _ = RCLike.re ⟪T.boundedTransform.adjoint y, T.boundedTransform.adjoint y⟫_𝕜 :=
                (inner_self_eq_norm_sq _).symm
          _ = RCLike.re ⟪T.boundedTransform (T.boundedTransform.adjoint y), y⟫_𝕜 := by
                rw [ContinuousLinearMap.adjoint_inner_right]
          _ ≤ ‖⟪T.boundedTransform (T.boundedTransform.adjoint y), y⟫_𝕜‖ := RCLike.re_le_norm _
          _ ≤ ‖T.boundedTransform (T.boundedTransform.adjoint y)‖ * ‖y‖ := norm_inner_le_norm _ _
          _ ≤ (‖T.boundedTransform‖ * ‖T.boundedTransform.adjoint y‖) * ‖y‖ :=
                mul_le_mul_of_nonneg_right (T.boundedTransform.le_opNorm _) (norm_nonneg _)
          _ = ‖T.boundedTransform‖ * ‖y‖ * ‖T.boundedTransform.adjoint y‖ := by ring
    have hnorm_lt : ‖1 - T.invOneAddAdjointComp‖ < 1 := by
      rw [← T.adjoint_comp_boundedTransform hT hd]
      calc ‖T.boundedTransform.adjoint.comp T.boundedTransform‖
          ≤ ‖T.boundedTransform.adjoint‖ * ‖T.boundedTransform‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖T.boundedTransform‖ * ‖T.boundedTransform‖ :=
            mul_le_mul_of_nonneg_right hadj_norm (norm_nonneg _)
        _ < 1 * 1 := mul_self_lt_mul_self (norm_nonneg _) hlt
        _ = 1 := one_mul 1
    have hB_unit : IsUnit T.invOneAddAdjointComp := by
      have hu := Units.isUnit (Units.oneSub (1 - T.invOneAddAdjointComp) hnorm_lt)
      rwa [Units.val_oneSub, sub_sub_cancel] at hu
    rw [Submodule.eq_top_iff']
    intro x
    obtain ⟨uB, huB⟩ := hB_unit
    have h1 : T.invOneAddAdjointComp (uB.inv x) = x := by
      rw [← huB]; exact congrFun (congrArg DFunLike.coe uB.val_inv) x
    rw [← h1]
    exact T.adjointComp_domain_le (T.invOneAddAdjointComp_mem_adjointComp_domain hT hd _)

/-- If `T.domain ≠ ⊤`, then `‖Z_T‖ = 1`. -/
theorem norm_boundedTransform_eq_one_of_domain_ne_top {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (hne : T.domain ≠ ⊤) : ‖T.boundedTransform‖ = 1 :=
  le_antisymm (T.norm_boundedTransform_le_one hT hd)
    (not_lt.mp fun hlt ↦ hne ((T.domain_eq_top_iff_norm_boundedTransform_lt_one hT hd).mpr hlt))

end BoundedTransform

/-! ### Nontrivial Witness on `EuclideanSpace 𝕜 (Fin 2)` -/

section Witness

private noncomputable def clm2 (𝕜 : Type*) [RCLike 𝕜] (f : 𝕜 → 𝕜 → 𝕜 × 𝕜)
    (hf_add : ∀ a₁ b₁ a₂ b₂, f (a₁ + a₂) (b₁ + b₂) = f a₁ b₁ + f a₂ b₂)
    (hf_smul : ∀ (c : 𝕜) a b, f (c * a) (c * b) = (c * (f a b).1, c * (f a b).2)) :
    EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
  ({ toFun := fun x ↦
      WithLp.toLp 2 (fun i : Fin 2 ↦
        if i = 0 then (f (WithLp.ofLp x 0) (WithLp.ofLp x 1)).1
        else (f (WithLp.ofLp x 0) (WithLp.ofLp x 1)).2)
     map_add' := fun x y ↦ by
       ext i; dsimp only [WithLp.ofLp_add, Pi.add_apply]
       have h := hf_add (WithLp.ofLp x 0) (WithLp.ofLp x 1) (WithLp.ofLp y 0) (WithLp.ofLp y 1)
       fin_cases i <;> simp [h]
     map_smul' := fun c x ↦ by
       ext i; dsimp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply]
       have h := hf_smul c (WithLp.ofLp x 0) (WithLp.ofLp x 1)
       fin_cases i <;> simp [h] } :
    EuclideanSpace 𝕜 (Fin 2) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2)).toContinuousLinearMap

/-- **Nontrivial witness on `EuclideanSpace 𝕜 (Fin 2)`.** For the rank-one nilpotent operator
`A(x₀, x₁) = (x₁, 0)` on `EuclideanSpace 𝕜 (Fin 2)`:
* `|A|(x₀, x₁) = (0, x₁)`,
* `A.polarFactor = A`,
* `A.boundedTransform (x₀, x₁) = ((Real.sqrt 2)⁻¹ • x₁, 0)` with `‖A.boundedTransform‖ < 1`. -/
theorem exists_polarDecomposition_nilpotent_euclideanSpace (𝕜 : Type*) [RCLike 𝕜] :
    ∃ A : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2),
      let T : EuclideanSpace 𝕜 (Fin 2) →ₗ.[𝕜] EuclideanSpace 𝕜 (Fin 2) := (A : _ →ₗ[𝕜] _).toPMap ⊤
      T.IsClosed ∧ Dense (T.domain : Set (EuclideanSpace 𝕜 (Fin 2))) ∧
      (∀ (x : EuclideanSpace 𝕜 (Fin 2)) (hx : x ∈ T.modulus.domain),
        T.modulus ⟨x, hx⟩ =
          WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else WithLp.ofLp x 1)) ∧
      T.polarFactor = A ∧
      (∀ x : EuclideanSpace 𝕜 (Fin 2),
        T.boundedTransform x =
          WithLp.toLp 2 (fun i : Fin 2 ↦
            if i = 0 then (Real.sqrt 2 : 𝕜)⁻¹ * WithLp.ofLp x 1 else 0)) ∧
      ‖T.boundedTransform‖ < 1 := by
  let H := EuclideanSpace 𝕜 (Fin 2)
  let A : H →L[𝕜] H := clm2 𝕜 (fun _ b ↦ (b, 0)) (fun _ _ _ _ ↦ by ext <;> simp)
    (fun _ _ _ ↦ by ext <;> simp)
  let Aadj : H →L[𝕜] H := clm2 𝕜 (fun a _ ↦ (0, a)) (fun _ _ _ _ ↦ by ext <;> simp)
    (fun _ _ _ ↦ by ext <;> simp)
  let M : H →L[𝕜] H := Aadj.comp A
  let S : H →L[𝕜] H := clm2 𝕜 (fun a b ↦ (a, (Real.sqrt 2 : 𝕜)⁻¹ * b))
    (fun _ _ _ _ ↦ by ext <;> simp [mul_add])
    (fun _ _ _ ↦ by ext <;> simp [mul_left_comm])
  have hA_apply : ∀ (z : H) (i : Fin 2),
      WithLp.ofLp (A z) i = if i = 0 then WithLp.ofLp z 1 else 0 :=
    fun z i ↦ by fin_cases i <;> rfl
  have hM_apply : ∀ (z : H) (i : Fin 2),
      WithLp.ofLp (M z) i = if i = 0 then 0 else WithLp.ofLp z 1 :=
    fun z i ↦ by fin_cases i <;> rfl
  have hS_apply : ∀ (z : H) (i : Fin 2),
      WithLp.ofLp (S z) i =
        if i = 0 then WithLp.ofLp z 0 else (Real.sqrt 2 : 𝕜)⁻¹ * WithLp.ofLp z 1 :=
    fun z i ↦ by fin_cases i <;> rfl
  have hAadj_apply : ∀ (z : H) (i : Fin 2),
      WithLp.ofLp (Aadj z) i = if i = 0 then 0 else WithLp.ofLp z 0 :=
    fun z i ↦ by fin_cases i <;> rfl
  have hAadj_eq : A.adjoint = Aadj := by
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_left 𝕜 fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
    simp [Fin.sum_univ_two, hA_apply, hAadj_apply]
  let T : H →ₗ.[𝕜] H := (A : H →ₗ[𝕜] H).toPMap ⊤
  have hT_cl : T.IsClosed := by
    have hgraph : (T.graph : Set (H × H)) = {p | A p.1 = p.2} := by
      ext ⟨x, y⟩; simp [T, LinearPMap.mem_graph_iff, eq_comm]
    rw [LinearPMap.IsClosed, hgraph]
    exact isClosed_eq (A.continuous.comp continuous_fst) continuous_snd
  have hT_dense : Dense (T.domain : Set H) := by simp [T, dense_univ]
  have hT_adj : T.adjoint = (Aadj : H →ₗ[𝕜] H).toPMap ⊤ := by
    rw [show T = (A : H →ₗ[𝕜] H).toPMap ⊤ from rfl,
      ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense A
        (by simp [dense_univ]), hAadj_eq]
  have hT_adjComp : T.adjointComp = (M : H →ₗ[𝕜] H).toPMap ⊤ := by
    refine LinearPMap.ext (Submodule.ext fun x ↦ ?_) fun x hx₁ hx₂ ↦ ?_
    · simp [T, mem_adjointComp_domain, hT_adj]
    · rw [adjointComp_apply]
      have hxT : (x : H) ∈ T.domain := T.adjointComp_domain_le hx₁
      change (T† ⟨T ⟨(x : H), hxT⟩, _⟩ : H) = M x
      have h1 : ∀ (Q : H →ₗ.[𝕜] H) (hQ : Q = (Aadj : H →ₗ[𝕜] H).toPMap ⊤)
          (hyQ : T ⟨(x : H), hxT⟩ ∈ Q.domain),
          Q ⟨T ⟨(x : H), hxT⟩, hyQ⟩ = Aadj (A x) := by rintro Q rfl hyQ; rfl
      exact h1 T† hT_adj _
  have hM_pmap_sa : IsSelfAdjoint ((M : H →ₗ[𝕜] H).toPMap ⊤) := by
    have hMsymm :
        ((M : H →ₗ[𝕜] H).toPMap ⊤).IsFormalAdjoint ((M : H →ₗ[𝕜] H).toPMap ⊤) := by
      intro x y
      change ⟪M (x : H), (y : H)⟫_𝕜 = ⟪(x : H), M (y : H)⟫_𝕜
      rw [PiLp.inner_apply, PiLp.inner_apply]
      simp [Fin.sum_univ_two, hM_apply]
    exact IsFormalAdjoint.isSelfAdjoint_of_surjective_pairShift hMsymm one_ne_zero fun ⟨u, v⟩ ↦ by
      let u' : H := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then WithLp.ofLp u 0
        else (2 : 𝕜)⁻¹ * (WithLp.ofLp u 1 + WithLp.ofLp v 1))
      let v' : H := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then WithLp.ofLp v 0
        else (2 : 𝕜)⁻¹ * (WithLp.ofLp v 1 - WithLp.ofLp u 1))
      refine ⟨(⟨u', Submodule.mem_top⟩, ⟨v', Submodule.mem_top⟩), Prod.ext ?_ ?_⟩
      · ext i; rw [pairShift_apply]
        dsimp only; simp only [map_one, one_smul]
        change WithLp.ofLp u' i - WithLp.ofLp (M v') i = WithLp.ofLp u i
        fin_cases i
        · simp [u', v', hM_apply]
        · simp [u', v', hM_apply]; ring
      · ext i; rw [pairShift_apply]
        dsimp only; simp only [map_one, one_smul]
        change WithLp.ofLp (M u') i + WithLp.ofLp v' i = WithLp.ofLp v i
        fin_cases i
        · simp [u', v', hM_apply]
        · simp [u', v', hM_apply]; ring
  have hM_pmap_nonneg : ((M : H →ₗ[𝕜] H).toPMap ⊤).IsNonnegative := fun x ↦ by
    rw [zero_mul]
    change 0 ≤ RCLike.re ⟪(x : H), M (x : H)⟫_𝕜
    have hinner : ⟪(x : H), M (x : H)⟫_𝕜 =
        starRingEnd 𝕜 (WithLp.ofLp (x : H) 1) * WithLp.ofLp (x : H) 1 := by
      rw [PiLp.inner_apply]
      simp [Fin.sum_univ_two, hM_apply, mul_comm]
    rw [hinner, RCLike.conj_mul]
    norm_cast
    exact sq_nonneg _
  have hM_sq :
      PaperLib.LinearPMap.pcomp ((M : H →ₗ[𝕜] H).toPMap ⊤) ((M : H →ₗ[𝕜] H).toPMap ⊤) =
        T.adjointComp := by
    rw [hT_adjComp]
    refine LinearPMap.ext (Submodule.ext fun x ↦ by simp [PaperLib.LinearPMap.mem_pcomp_domain])
      fun x hx₁ hx₂ ↦ ?_
    obtain ⟨hx1_a, hx1_b⟩ := PaperLib.LinearPMap.mem_pcomp_domain.mp hx₁
    rw [PaperLib.LinearPMap.pcomp_apply_mk hx1_a hx1_b]
    change M (M x) = M x
    ext i; fin_cases i <;> simp [hM_apply]
  have hmod : T.modulus = (M : H →ₗ[𝕜] H).toPMap ⊤ :=
    (eq_modulus_of_isSelfAdjoint_of_isNonnegative_of_pcomp_eq
      hT_cl hT_dense hM_pmap_sa hM_pmap_nonneg hM_sq).symm
  have hV : T.polarFactor = A := by
    refine (eq_polarFactor_of_eq_pcomp_modulus hT_cl hT_dense ?_ ?_).symm
    · rw [hmod]
      refine LinearPMap.ext
        (Submodule.ext fun x ↦ by simp [PaperLib.LinearPMap.mem_pcomp_domain, T])
        fun x hx₁ hx₂ ↦ ?_
      obtain ⟨hx1_a, hx1_b⟩ := PaperLib.LinearPMap.mem_pcomp_domain.mp hx₁
      rw [PaperLib.LinearPMap.pcomp_apply_mk hx1_a hx1_b]
      change A (M x) = A x
      ext i; fin_cases i <;> simp [hA_apply, hM_apply]
    · intro x hx
      obtain ⟨u, rfl, hu0⟩ := mem_ker_iff.mp hx
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      have hu1 : WithLp.ofLp (u : H) 1 = 0 := by
        have h1 := congrArg (fun z : H ↦ WithLp.ofLp z 0) hu0
        change WithLp.ofLp (A (u : H)) 0 = 0 at h1
        simpa [hA_apply] using h1
      ext i; fin_cases i <;> simp [hA_apply, hu1]
  have hB_eq : T.invOneAddAdjointComp = S * S := by
    refine ContinuousLinearMap.ext fun y ↦ ?_
    have hmem : (S * S) y ∈ T.adjointComp.domain := by rw [hT_adjComp]; exact Submodule.mem_top
    have hval : (S * S) y + T.adjointComp ⟨(S * S) y, hmem⟩ = y := by
      have hsub : T.adjointComp ⟨(S * S) y, hmem⟩ = M ((S * S) y) := by
        have h1 : ∀ (Q : H →ₗ.[𝕜] H) (hQ : Q = (M : H →ₗ[𝕜] H).toPMap ⊤)
            (hyQ : (S * S) y ∈ Q.domain), Q ⟨(S * S) y, hyQ⟩ = M ((S * S) y) := by
          rintro Q rfl hyQ; rfl
        exact h1 T.adjointComp hT_adjComp hmem
      rw [hsub]
      have hsq2 : (Real.sqrt 2 : 𝕜) * (Real.sqrt 2 : 𝕜) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hinv2 : (Real.sqrt 2 : 𝕜)⁻¹ * (Real.sqrt 2 : 𝕜)⁻¹ = (2 : 𝕜)⁻¹ := by
        rw [← mul_inv, hsq2]
      ext i
      change WithLp.ofLp ((S * S) y) i + WithLp.ofLp (M ((S * S) y)) i = WithLp.ofLp y i
      fin_cases i
      · simp [hS_apply, hM_apply]
      · simp only [mul_apply_apply, hS_apply, hM_apply, one_ne_zero, ↓reduceIte]
        calc (Real.sqrt 2 : 𝕜)⁻¹ * ((Real.sqrt 2 : 𝕜)⁻¹ * WithLp.ofLp y 1) +
              (Real.sqrt 2 : 𝕜)⁻¹ * ((Real.sqrt 2 : 𝕜)⁻¹ * WithLp.ofLp y 1)
            = 2 * ((Real.sqrt 2 : 𝕜)⁻¹ * (Real.sqrt 2 : 𝕜)⁻¹) * WithLp.ofLp y 1 := by ring
          _ = 2 * (2 : 𝕜)⁻¹ * WithLp.ofLp y 1 := by rw [hinv2]
          _ = WithLp.ofLp y 1 := by simp
    exact (congrArg T.invOneAddAdjointComp hval.symm).trans
      (T.invOneAddAdjointComp_apply_add_adjointComp hT_cl hT_dense ⟨(S * S) y, hmem⟩)
  have hS_eq : T.sqrtInvOneAddAdjointComp = S := by
    let S' := T.sqrtInvOneAddAdjointComp
    have hS'2 : ∀ w : H, S' (S' w) = S (S w) := fun w ↦ by
      change (S' * S') w = (S * S) w
      rw [T.sqrtInvOneAddAdjointComp_sq hT_cl hT_dense, hB_eq]
    have hS'_comm_B : ∀ w : H, S' (S (S w)) = S (S (S' w)) := fun w ↦ by
      rw [← hS'2 w, ← hS'2 (S' w)]
    have hS'0_1 : ∀ w : H, WithLp.ofLp (S' w) 1 =
        WithLp.ofLp
          (S' (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else WithLp.ofLp w 1)) 1 := by
      intro w
      let w0 : H := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then WithLp.ofLp w 0 else 0
      let w1 : H := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else WithLp.ofLp w 1
      have hw : w = w0 + w1 := by
        ext i; fin_cases i
        · change WithLp.ofLp w 0 = WithLp.ofLp w 0 + 0; ring
        · change WithLp.ofLp w 1 = 0 + WithLp.ofLp w 1; ring
      have hSS_w0 : S (S w0) = w0 := by
        ext i; fin_cases i <;> simp [hS_apply, w0]
      have hcomm0 : S (S (S' w0)) = S' w0 := by
        rw [← hS'_comm_B w0, hSS_w0]
      have hS'w0_1 : WithLp.ofLp (S' w0) 1 = 0 := by
        have h1 := congrArg (fun z : H ↦ WithLp.ofLp z 1) hcomm0
        simp only [hS_apply, one_ne_zero, ↓reduceIte] at h1
        have hfac : ((Real.sqrt 2 : 𝕜)⁻¹ * (Real.sqrt 2 : 𝕜)⁻¹ - 1) *
            WithLp.ofLp (S' w0) 1 = 0 := by
          calc ((Real.sqrt 2 : 𝕜)⁻¹ * (Real.sqrt 2 : 𝕜)⁻¹ - 1) * WithLp.ofLp (S' w0) 1
              = (Real.sqrt 2 : 𝕜)⁻¹ * ((Real.sqrt 2 : 𝕜)⁻¹ * WithLp.ofLp (S' w0) 1) -
                  WithLp.ofLp (S' w0) 1 := by ring
            _ = 0 := sub_eq_zero.mpr h1
        exact (mul_eq_zero.mp hfac).resolve_left (by
          have hsq2 : (Real.sqrt 2 : 𝕜) * (Real.sqrt 2 : 𝕜) = 2 := by
            exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
          rw [← mul_inv, hsq2]
          norm_num)
      conv_lhs => rw [hw]
      rw [_root_.map_add, PiLp.add_apply, hS'w0_1, zero_add]
    have hS'1_0 : ∀ w : H, WithLp.ofLp (S' w) 0 =
        WithLp.ofLp
          (S' (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then WithLp.ofLp w 0 else 0)) 0 := by
      intro w
      let w0 : H := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then WithLp.ofLp w 0 else 0
      let w1 : H := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else WithLp.ofLp w 1
      have hw : w = w0 + w1 := by
        ext i; fin_cases i
        · change WithLp.ofLp w 0 = WithLp.ofLp w 0 + 0; ring
        · change WithLp.ofLp w 1 = 0 + WithLp.ofLp w 1; ring
      have hSS_w1 : S (S w1) = (2 : 𝕜)⁻¹ • w1 := by
        have hsq2 : (Real.sqrt 2 : 𝕜) * (Real.sqrt 2 : 𝕜) = 2 := by
          exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        have hinv2 : (Real.sqrt 2 : 𝕜)⁻¹ * (Real.sqrt 2 : 𝕜)⁻¹ = (2 : 𝕜)⁻¹ := by
          rw [← mul_inv, hsq2]
        ext i; fin_cases i
        · change (if (0 : Fin 2) = 0 then WithLp.ofLp (S w1) 0 else 0) =
            (2 : 𝕜)⁻¹ * (if (0 : Fin 2) = 0 then 0 else WithLp.ofLp w 1)
          simp [hS_apply, w1]
        · change (if (1 : Fin 2) = 0 then 0 else (Real.sqrt 2 : 𝕜)⁻¹ * WithLp.ofLp (S w1) 1) =
            (2 : 𝕜)⁻¹ * (if (1 : Fin 2) = 0 then 0 else WithLp.ofLp w 1)
          simp only [hS_apply, w1, one_ne_zero, ↓reduceIte]
          calc (Real.sqrt 2 : 𝕜)⁻¹ * ((Real.sqrt 2 : 𝕜)⁻¹ * WithLp.ofLp w 1)
              = ((Real.sqrt 2 : 𝕜)⁻¹ * (Real.sqrt 2 : 𝕜)⁻¹) * WithLp.ofLp w 1 := by ring
            _ = (2 : 𝕜)⁻¹ * WithLp.ofLp w 1 := by rw [hinv2]
      have hcomm1 : S (S (S' w1)) = (2 : 𝕜)⁻¹ • S' w1 := by
        rw [← hS'_comm_B w1, hSS_w1, _root_.map_smul]
      have hS'w1_0 : WithLp.ofLp (S' w1) 0 = 0 := by
        have h0 := congrArg (fun z : H ↦ WithLp.ofLp z 0) hcomm1
        change (if (0 : Fin 2) = 0 then WithLp.ofLp (S' w1) 0 else 0) =
          (2 : 𝕜)⁻¹ * WithLp.ofLp (S' w1) 0 at h0
        simp only [↓reduceIte] at h0
        have hsub : (1 - (2 : 𝕜)⁻¹) * WithLp.ofLp (S' w1) 0 = 0 := by
          calc (1 - (2 : 𝕜)⁻¹) * WithLp.ofLp (S' w1) 0
              = WithLp.ofLp (S' w1) 0 - (2 : 𝕜)⁻¹ * WithLp.ofLp (S' w1) 0 := by ring
            _ = 0 := sub_eq_zero.mpr h0
        exact (mul_eq_zero.mp hsub).resolve_left (by norm_num)
      conv_lhs => rw [hw]
      rw [_root_.map_add, PiLp.add_apply, hS'w1_0, add_zero]
    let e0 : H := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 1 else 0
    let e1 : H := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else 1
    have he0_1 : WithLp.ofLp (S' e0) 1 = 0 := by
      rw [hS'0_1 e0]
      have harg : (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else WithLp.ofLp e0 1) = 0 := by
        ext i; fin_cases i <;> simp [e0]
      rw [harg, _root_.map_zero]; rfl
    have he1_0 : WithLp.ofLp (S' e1) 0 = 0 := by
      rw [hS'1_0 e1]
      have harg : (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then WithLp.ofLp e1 0 else 0) = 0 := by
        ext i; fin_cases i <;> simp [e1]
      rw [harg, _root_.map_zero]; rfl
    set c0 : 𝕜 := WithLp.ofLp (S' e0) 0
    set c1 : 𝕜 := WithLp.ofLp (S' e1) 1
    have hS'e0 : S' e0 = c0 • e0 := by
      ext i; fin_cases i
      · change c0 = c0 * 1; ring
      · change WithLp.ofLp (S' e0) 1 = c0 * 0; rw [he0_1]; ring
    have hS'e1 : S' e1 = c1 • e1 := by
      ext i; fin_cases i
      · change WithLp.ofLp (S' e1) 0 = c1 * 0; rw [he1_0]; ring
      · change c1 = c1 * 1; ring
    have hc0_sq : c0 * c0 = 1 := by
      have h := congrArg (fun z : H ↦ WithLp.ofLp z 0) (hS'2 e0)
      rw [hS'e0, _root_.map_smul, hS'e0] at h
      change c0 * (c0 * 1) = 1 at h
      simpa [mul_one] using h
    have hc1_sq : c1 * c1 = (2 : 𝕜)⁻¹ := by
      have hsq2 : (Real.sqrt 2 : 𝕜) * (Real.sqrt 2 : 𝕜) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hinv2 : (Real.sqrt 2 : 𝕜)⁻¹ * (Real.sqrt 2 : 𝕜)⁻¹ = (2 : 𝕜)⁻¹ := by
        rw [← mul_inv, hsq2]
      have h := congrArg (fun z : H ↦ WithLp.ofLp z 1) (hS'2 e1)
      rw [hS'e1, _root_.map_smul, hS'e1] at h
      change c1 * (c1 * 1) = (Real.sqrt 2 : 𝕜)⁻¹ * ((Real.sqrt 2 : 𝕜)⁻¹ * 1) at h
      simp only [mul_one] at h
      calc c1 * c1 = (Real.sqrt 2 : 𝕜)⁻¹ * (Real.sqrt 2 : 𝕜)⁻¹ := h
        _ = (2 : 𝕜)⁻¹ := hinv2
    have hc0_re_nonneg : 0 ≤ RCLike.re c0 := by
      have hp := T.isPositive_sqrtInvOneAddAdjointComp.re_inner_nonneg_left e0
      change 0 ≤ RCLike.re
        ⟪(S' e0 : EuclideanSpace 𝕜 (Fin 2)), (e0 : EuclideanSpace 𝕜 (Fin 2))⟫_𝕜 at hp
      rw [hS'e0, inner_smul_left] at hp
      have hinner0 : ⟪(e0 : EuclideanSpace 𝕜 (Fin 2)), (e0 : EuclideanSpace 𝕜 (Fin 2))⟫_𝕜 = 1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, e0]
      rw [hinner0, mul_one, RCLike.conj_re] at hp
      exact hp
    have hc1_re_nonneg : 0 ≤ RCLike.re c1 := by
      have hp := T.isPositive_sqrtInvOneAddAdjointComp.re_inner_nonneg_left e1
      change 0 ≤ RCLike.re
        ⟪(S' e1 : EuclideanSpace 𝕜 (Fin 2)), (e1 : EuclideanSpace 𝕜 (Fin 2))⟫_𝕜 at hp
      rw [hS'e1, inner_smul_left] at hp
      have hinner1 : ⟪(e1 : EuclideanSpace 𝕜 (Fin 2)), (e1 : EuclideanSpace 𝕜 (Fin 2))⟫_𝕜 = 1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, e1]
      rw [hinner1, mul_one, RCLike.conj_re] at hp
      exact hp
    have hc0_eq : c0 = 1 := by
      have hfac0 : (c0 - 1) * (c0 + 1) = 0 := by
        calc (c0 - 1) * (c0 + 1) = c0 * c0 - 1 := by ring
          _ = 1 - 1 := by rw [hc0_sq]
          _ = 0 := sub_self 1
      rcases mul_eq_zero.mp hfac0 with h | h
      · exact sub_eq_zero.mp h
      · exfalso
        have hc0_neg : c0 = -1 := eq_neg_of_add_eq_zero_left h
        rw [hc0_neg] at hc0_re_nonneg
        norm_num at hc0_re_nonneg
    have hc1_eq : c1 = (Real.sqrt 2 : 𝕜)⁻¹ := by
      have hsq2 : (Real.sqrt 2 : 𝕜) * (Real.sqrt 2 : 𝕜) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hinv2 : (Real.sqrt 2 : 𝕜)⁻¹ * (Real.sqrt 2 : 𝕜)⁻¹ = (2 : 𝕜)⁻¹ := by
        rw [← mul_inv, hsq2]
      have hfac : (c1 - (Real.sqrt 2 : 𝕜)⁻¹) * (c1 + (Real.sqrt 2 : 𝕜)⁻¹) = 0 := by
        calc (c1 - (Real.sqrt 2 : 𝕜)⁻¹) * (c1 + (Real.sqrt 2 : 𝕜)⁻¹)
            = c1 * c1 - (Real.sqrt 2 : 𝕜)⁻¹ * (Real.sqrt 2 : 𝕜)⁻¹ := by ring
          _ = (2 : 𝕜)⁻¹ - (2 : 𝕜)⁻¹ := by rw [hc1_sq, hinv2]
          _ = 0 := sub_self _
      rcases mul_eq_zero.mp hfac with h | h
      · exact sub_eq_zero.mp h
      · exfalso
        have hc1_neg : c1 = -((Real.sqrt 2 : 𝕜)⁻¹) := eq_neg_of_add_eq_zero_left h
        have hc1_cast : c1 = ((-(Real.sqrt 2)⁻¹ : ℝ) : 𝕜) := by
          rw [hc1_neg]; simp
        rw [hc1_cast, RCLike.ofReal_re] at hc1_re_nonneg
        have hpos : 0 < (Real.sqrt 2)⁻¹ := by positivity
        linarith
    have hSe0 : S e0 = e0 := by ext i; fin_cases i <;> simp [hS_apply, e0]
    have hSe1 : S e1 = (Real.sqrt 2 : 𝕜)⁻¹ • e1 := by
      ext i; fin_cases i
      · change (0 : 𝕜) = (Real.sqrt 2 : 𝕜)⁻¹ * 0; ring
      · change (Real.sqrt 2 : 𝕜)⁻¹ * 1 = (Real.sqrt 2 : 𝕜)⁻¹ * 1; rfl
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have hw : w = WithLp.ofLp w 0 • e0 + WithLp.ofLp w 1 • e1 := by
      ext i; fin_cases i
      · change WithLp.ofLp w 0 = WithLp.ofLp w 0 * 1 + WithLp.ofLp w 1 * 0; ring
      · change WithLp.ofLp w 1 = WithLp.ofLp w 0 * 0 + WithLp.ofLp w 1 * 1; ring
    rw [hw, _root_.map_add, _root_.map_smul, _root_.map_smul,
      hS'e0, hS'e1, hc0_eq, hc1_eq, _root_.map_add, _root_.map_smul, _root_.map_smul,
      hSe0, hSe1, one_smul]
  refine ⟨A, hT_cl, hT_dense, ?_, hV, ?_,
    (T.domain_eq_top_iff_norm_boundedTransform_lt_one hT_cl hT_dense).mp rfl⟩
  · intro x hx
    have h1 : ∀ (Q : H →ₗ.[𝕜] H) (hQ : Q = (M : H →ₗ[𝕜] H).toPMap ⊤) (hxQ : x ∈ Q.domain),
        Q ⟨x, hxQ⟩ = ((M : H →ₗ[𝕜] H).toPMap ⊤) ⟨x, Submodule.mem_top⟩ := by
      rintro Q rfl hxQ; rfl
    rw [h1 T.modulus hmod hx]
    change M x = _
    ext i; fin_cases i <;> simp [hM_apply]
  · intro x
    rw [T.boundedTransform_apply_sqrtInvOneAddAdjointComp hT_cl hT_dense x]
    change T (toDomOfSqrt hT_cl hT_dense x) = _
    rw [show toDomOfSqrt hT_cl hT_dense x = ⟨S x, Submodule.mem_top⟩ from
      Subtype.ext (congrFun (congrArg DFunLike.coe hS_eq) x)]
    change A (S x) = _
    ext i; fin_cases i <;> simp [hA_apply, hS_apply]

end Witness

end LinearPMap
