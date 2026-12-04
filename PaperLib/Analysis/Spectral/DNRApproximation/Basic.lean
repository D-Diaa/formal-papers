/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Analysis.Normed.Operator.Coercive

/-!
# Coercive Energy Spaces and Discrete Kernel–Orthogonal Reduction

This module develops the functional-analytic foundation for the Descloux–Nassif–Rappaz (DNR)
spectral approximation framework when the discrete mass form `b_h` may be degenerate (`K_{b,h}`
nontrivial):

* **Coercive energy space (`CoerciveEnergySpace`)**: endows a real normed space `V` with the
  equivalent inner product `⟪u, v⟫_a = a u v` induced by a symmetric coercive continuous bilinear
  form `a`, constructs `CoerciveEnergySpace.energyEquiv`, and defines the `a`-orthogonal
  projections `coerciveOrthProj : V →L[ℝ] V` and `coerciveOrthProjSub : V →L[ℝ] W` onto any
  closed subspace `W ≤ V` together with Céa's best-approximation inequality
  (`norm_sub_coerciveOrthProj_le`).
* **Discrete kernel and orthogonal-complement reduction**: defines `discreteKernel bh` (`K_{b,h}`),
  its `a_h`-orthogonal complement `discreteOrthSubmodule ah bh` (`K_{b,h}^\perp`), proves the
  topological direct-sum decomposition `isCompl_discreteKernel_discreteOrthSubmodule`, proves
  strict positivity of symmetric PSD `b_h` on `K_{b,h}^\perp \ {0}`
  (`discrete_psd_pos_of_mem_discreteOrthSubmodule`), constructs `discreteFullOp` (`T̃_h`) and its
  restriction `discreteOrthOp` (`T_h`), proves invariance of `K_{b,h}^\perp` under `T̃_h`, and
  establishes exact equivalence of variational eigenvalues and eigenspaces with nonzero eigenvalues
  of `T_h` (`variationalEigenvalue_iff_hasEigenvalue_discreteOrthOp`,
  `variationalEigenspace_eq_eigenspace_discreteOrthOp`).

## Main declarations

* `ContinuousLinearMap.CoerciveEnergySpace`,
  `ContinuousLinearMap.CoerciveEnergySpace.exists_norm_bounds`,
  `ContinuousLinearMap.CoerciveEnergySpace.energyEquiv`, `ContinuousLinearMap.coerciveOrthProj`,
  `ContinuousLinearMap.coerciveOrthProjSub`, `ContinuousLinearMap.norm_sub_coerciveOrthProj_le`.
* `ContinuousLinearMap.discreteKernel`, `ContinuousLinearMap.discreteOrthSubmodule`,
  `ContinuousLinearMap.isCompl_discreteKernel_discreteOrthSubmodule`,
  `ContinuousLinearMap.discrete_psd_pos_of_mem_discreteOrthSubmodule`,
  `ContinuousLinearMap.discreteFullOp`,
  `ContinuousLinearMap.discreteFullOp_mem_discreteOrthSubmodule`,
  `ContinuousLinearMap.discreteOrthOp`, `ContinuousLinearMap.discreteOrthBilin`,
  `ContinuousLinearMap.variationalEigenspace`, `ContinuousLinearMap.discreteVariationalEigenspace`,
  `ContinuousLinearMap.variationalEigenvalue_iff_hasEigenvalue_discreteOrthOp`,
  `ContinuousLinearMap.variationalEigenspace_eq_eigenspace_discreteOrthOp`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Real

namespace ContinuousLinearMap

/-! ### 1. Coercive Energy Space and `a`-Orthogonal Projections -/

section CoerciveEnergySpace

/-- Type synonym of a real normed space `V` equipped with the equivalent inner product
`⟪u, v⟫ = a u v` induced by a symmetric coercive continuous bilinear form `a`. -/
@[ext]
structure CoerciveEnergySpace {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : IsCoercive a) (hsymm : ∀ u v : V, a u v = a v u) where
  /-- Constructor wrapping a vector of `V` in `CoerciveEnergySpace`. -/
  ofVal ::
  /-- Underlying vector in `V`. -/
  toVal : V

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {a : V →L[ℝ] V →L[ℝ] ℝ} {ha : IsCoercive a} {hsymm : ∀ u v : V, a u v = a v u}

instance instAddCommGroupCoerciveEnergySpace :
    AddCommGroup (CoerciveEnergySpace a ha hsymm) where
  add x y := ⟨x.toVal + y.toVal⟩
  add_assoc _ _ _ := congrArg CoerciveEnergySpace.ofVal (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := congrArg CoerciveEnergySpace.ofVal (zero_add _)
  add_zero _ := congrArg CoerciveEnergySpace.ofVal (add_zero _)
  nsmul n x := ⟨n • x.toVal⟩
  nsmul_zero _ := congrArg CoerciveEnergySpace.ofVal (zero_nsmul _)
  nsmul_succ _ _ := congrArg CoerciveEnergySpace.ofVal (succ_nsmul _ _)
  neg x := ⟨-x.toVal⟩
  sub x y := ⟨x.toVal - y.toVal⟩
  sub_eq_add_neg _ _ := congrArg CoerciveEnergySpace.ofVal (sub_eq_add_neg _ _)
  zsmul n x := ⟨n • x.toVal⟩
  zsmul_zero' _ := congrArg CoerciveEnergySpace.ofVal (zero_zsmul _)
  zsmul_succ' _ _ := congrArg CoerciveEnergySpace.ofVal (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg CoerciveEnergySpace.ofVal (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := congrArg CoerciveEnergySpace.ofVal (neg_add_cancel _)
  add_comm _ _ := congrArg CoerciveEnergySpace.ofVal (add_comm _ _)

instance instModuleCoerciveEnergySpace : Module ℝ (CoerciveEnergySpace a ha hsymm) where
  smul r x := ⟨r • x.toVal⟩
  one_smul _ := congrArg CoerciveEnergySpace.ofVal (one_smul _ _)
  mul_smul _ _ _ := congrArg CoerciveEnergySpace.ofVal (mul_smul _ _ _)
  smul_zero _ := congrArg CoerciveEnergySpace.ofVal (smul_zero _)
  smul_add _ _ _ := congrArg CoerciveEnergySpace.ofVal (smul_add _ _ _)
  add_smul _ _ _ := congrArg CoerciveEnergySpace.ofVal (add_smul _ _ _)
  zero_smul _ := congrArg CoerciveEnergySpace.ofVal (zero_smul _ _)

/-- Inner-product core on `CoerciveEnergySpace` induced by the symmetric coercive bilinear form
`a`. -/
@[instance_reducible]
def CoerciveEnergySpace.core : InnerProductSpace.Core ℝ (CoerciveEnergySpace a ha hsymm) where
  inner x y := a x.toVal y.toVal
  conj_inner_symm x y := by simp [hsymm x.toVal y.toVal]
  re_inner_nonneg x := by
    obtain ⟨_, hα, hle⟩ := ha
    exact le_trans (mul_nonneg (mul_nonneg hα.le (norm_nonneg _)) (norm_nonneg _)) (hle x.toVal)
  definite x hx := by
    obtain ⟨α, hα, hle⟩ := ha
    have h0 := hle x.toVal
    rw [hx] at h0
    have hnorm : ‖x.toVal‖ = 0 := by
      by_contra hne
      have hp : 0 < ‖x.toVal‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have : 0 < α * ‖x.toVal‖ * ‖x.toVal‖ := mul_pos (mul_pos hα hp) hp
      linarith
    ext
    exact norm_eq_zero.mp hnorm
  add_left x y z := by change a (x.toVal + y.toVal) z.toVal = _; simp
  smul_left x y r := by change a (r • x.toVal) y.toVal = _; simp

@[instance_reducible]
instance instNormedAddCommGroupCoerciveEnergySpace :
    NormedAddCommGroup (CoerciveEnergySpace a ha hsymm) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (CoerciveEnergySpace a ha hsymm) _ _ _
    CoerciveEnergySpace.core

@[instance_reducible]
instance instInnerProductSpaceCoerciveEnergySpace :
    InnerProductSpace ℝ (CoerciveEnergySpace a ha hsymm) :=
  InnerProductSpace.ofCore CoerciveEnergySpace.core.toCore

@[simp]
theorem CoerciveEnergySpace.toVal_zero : (0 : CoerciveEnergySpace a ha hsymm).toVal = 0 := rfl

@[simp]
theorem CoerciveEnergySpace.toVal_add (x y : CoerciveEnergySpace a ha hsymm) :
    (x + y).toVal = x.toVal + y.toVal := rfl

@[simp]
theorem CoerciveEnergySpace.toVal_sub (x y : CoerciveEnergySpace a ha hsymm) :
    (x - y).toVal = x.toVal - y.toVal := rfl

@[simp]
theorem CoerciveEnergySpace.toVal_neg (x : CoerciveEnergySpace a ha hsymm) :
    (-x).toVal = -x.toVal := rfl

@[simp]
theorem CoerciveEnergySpace.toVal_smul (r : ℝ) (x : CoerciveEnergySpace a ha hsymm) :
    (r • x).toVal = r • x.toVal := rfl

@[simp]
theorem CoerciveEnergySpace.inner_eq (x y : CoerciveEnergySpace a ha hsymm) :
    ⟪x, y⟫_ℝ = a x.toVal y.toVal := rfl

theorem CoerciveEnergySpace.norm_sq_eq (x : CoerciveEnergySpace a ha hsymm) :
    ‖x‖ ^ 2 = a x.toVal x.toVal := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]

/-- Coercive lower and continuity upper norm bounds on `CoerciveEnergySpace`. -/
theorem CoerciveEnergySpace.exists_norm_bounds (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : IsCoercive a)
    (hsymm : ∀ u v : V, a u v = a v u) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : CoerciveEnergySpace a ha hsymm,
      c₁ * ‖x.toVal‖ ≤ ‖x‖ ∧ ‖x‖ ≤ c₂ * ‖x.toVal‖ := by
  obtain ⟨α, hα, hcoer⟩ := id ha
  refine ⟨Real.sqrt α, Real.sqrt (‖a‖ + 1), Real.sqrt_pos.mpr hα,
    Real.sqrt_pos.mpr (by positivity), fun x ↦ ⟨?_, ?_⟩⟩
  · rw [← sq_le_sq₀ (by positivity) (norm_nonneg x), mul_pow, Real.sq_sqrt hα.le,
      CoerciveEnergySpace.norm_sq_eq]
    simpa [mul_assoc, sq] using hcoer x.toVal
  · rw [← sq_le_sq₀ (norm_nonneg x) (by positivity), mul_pow, Real.sq_sqrt (by positivity),
      CoerciveEnergySpace.norm_sq_eq]
    calc a x.toVal x.toVal
        ≤ ‖a x.toVal‖ * ‖x.toVal‖ := (Real.le_norm_self _).trans ((a x.toVal).le_opNorm x.toVal)
      _ ≤ (‖a‖ * ‖x.toVal‖) * ‖x.toVal‖ :=
          mul_le_mul_of_nonneg_right (a.le_opNorm x.toVal) (norm_nonneg _)
      _ ≤ (‖a‖ + 1) * ‖x.toVal‖ ^ 2 := by
          rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Canonical continuous linear equivalence `V ≃L[ℝ] CoerciveEnergySpace a ha hsymm`. -/
def CoerciveEnergySpace.energyEquiv (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : IsCoercive a)
    (hsymm : ∀ u v : V, a u v = a v u) :
    V ≃L[ℝ] CoerciveEnergySpace a ha hsymm :=
  let hbd := CoerciveEnergySpace.exists_norm_bounds a ha hsymm
  let eLin : V ≃ₗ[ℝ] CoerciveEnergySpace a ha hsymm :=
    { toFun := CoerciveEnergySpace.ofVal
      invFun := CoerciveEnergySpace.toVal
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  { eLin with
    continuous_toFun :=
      AddMonoidHomClass.continuous_of_bound eLin hbd.choose_spec.choose fun v ↦
        (hbd.choose_spec.choose_spec.2.2 ⟨v⟩).2
    continuous_invFun :=
      AddMonoidHomClass.continuous_of_bound eLin.symm (hbd.choose)⁻¹ fun x ↦ by
        have hc₁ := hbd.choose_spec.choose_spec.1
        rw [inv_mul_eq_div, le_div_iff₀ hc₁, mul_comm]
        exact (hbd.choose_spec.choose_spec.2.2 x).1 }

@[simp]
theorem CoerciveEnergySpace.energyEquiv_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : IsCoercive a)
    (hsymm : ∀ u v : V, a u v = a v u) (v : V) :
    CoerciveEnergySpace.energyEquiv a ha hsymm v = CoerciveEnergySpace.ofVal v := rfl

@[simp]
theorem CoerciveEnergySpace.energyEquiv_symm_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : IsCoercive a)
    (hsymm : ∀ u v : V, a u v = a v u) (x : CoerciveEnergySpace a ha hsymm) :
    (CoerciveEnergySpace.energyEquiv a ha hsymm).symm x = x.toVal := rfl

instance instCompleteSpaceCoerciveEnergySpace [CompleteSpace V] :
    CompleteSpace (CoerciveEnergySpace a ha hsymm) := by
  let e := CoerciveEnergySpace.energyEquiv a ha hsymm
  let u : V ≃ᵤ CoerciveEnergySpace a ha hsymm :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous }
  exact u.completeSpace_iff.mp ‹CompleteSpace V›

/-- Image of a closed submodule of `V` under `CoerciveEnergySpace.energyEquiv` is closed. -/
theorem isClosed_map_energyEquiv {W : Submodule ℝ V} (hW : IsClosed (W : Set V)) :
    IsClosed ((W.map (CoerciveEnergySpace.energyEquiv a ha hsymm).toLinearMap : Submodule ℝ _) :
      Set (CoerciveEnergySpace a ha hsymm)) := by
  let e := CoerciveEnergySpace.energyEquiv a ha hsymm
  have heq : (W.map e.toLinearMap : Set (CoerciveEnergySpace a ha hsymm)) = e '' (W : Set V) := by
    ext x; simp [SetLike.mem_coe]
  rw [heq]
  exact e.toHomeomorph.isClosed_image.mpr hW

variable [CompleteSpace V]

/-- The `a`-orthogonal projection onto a closed subspace `W ≤ V`, defined as a bounded operator
`V →L[ℝ] V` via `Submodule.starProjection` in `CoerciveEnergySpace`. -/
def coerciveOrthProj (ha : IsCoercive a) (hsymm : ∀ u v : V, a u v = a v u)
    {W : Submodule ℝ V} (hW : IsClosed (W : Set V)) : V →L[ℝ] V :=
  let e := CoerciveEnergySpace.energyEquiv a ha hsymm
  let W_E : Submodule ℝ (CoerciveEnergySpace a ha hsymm) := W.map e.toLinearMap
  have : CompleteSpace W_E := (isClosed_map_energyEquiv hW).completeSpace_coe
  e.symm.toContinuousLinearMap.comp (W_E.starProjection.comp e.toContinuousLinearMap)

/-- The `a`-orthogonal projection onto a closed subspace `W ≤ V` viewed as a bounded operator
`V →L[ℝ] W`. -/
def coerciveOrthProjSub (ha : IsCoercive a) (hsymm : ∀ u v : V, a u v = a v u)
    {W : Submodule ℝ V} (hW : IsClosed (W : Set V)) : V →L[ℝ] W :=
  (coerciveOrthProj ha hsymm hW).codRestrict W fun v ↦ by
    let e := CoerciveEnergySpace.energyEquiv a ha hsymm
    let W_E : Submodule ℝ (CoerciveEnergySpace a ha hsymm) := W.map e.toLinearMap
    have : CompleteSpace W_E := (isClosed_map_energyEquiv hW).completeSpace_coe
    obtain ⟨w, hw, hwe⟩ := Submodule.mem_map.mp (W_E.starProjection_apply_mem (e v))
    change (e.symm (W_E.starProjection (e v)) : V) ∈ W
    rw [← hwe]
    simpa [e] using hw

@[simp]
theorem coe_coerciveOrthProjSub_apply (ha : IsCoercive a) (hsymm : ∀ u v : V, a u v = a v u)
    {W : Submodule ℝ V} (hW : IsClosed (W : Set V)) (v : V) :
    (coerciveOrthProjSub ha hsymm hW v : V) = coerciveOrthProj ha hsymm hW v := rfl

theorem coerciveOrthProj_mem (ha : IsCoercive a) (hsymm : ∀ u v : V, a u v = a v u)
    {W : Submodule ℝ V} (hW : IsClosed (W : Set V)) (v : V) :
    coerciveOrthProj ha hsymm hW v ∈ W :=
  (coerciveOrthProjSub ha hsymm hW v).2

theorem coerciveOrthProj_eq_self (ha : IsCoercive a) (hsymm : ∀ u v : V, a u v = a v u)
    {W : Submodule ℝ V} (hW : IsClosed (W : Set V)) {w : V} (hw : w ∈ W) :
    coerciveOrthProj ha hsymm hW w = w := by
  let e := CoerciveEnergySpace.energyEquiv a ha hsymm
  let W_E : Submodule ℝ (CoerciveEnergySpace a ha hsymm) := W.map e.toLinearMap
  have : CompleteSpace W_E := (isClosed_map_energyEquiv hW).completeSpace_coe
  have hew : e w ∈ W_E := Submodule.mem_map_of_mem hw
  change (W_E.starProjection (e w) : CoerciveEnergySpace a ha hsymm).toVal = w
  rw [Submodule.starProjection_eq_self_iff.mpr hew]
  rfl

@[simp]
theorem coerciveOrthProjSub_subtypeL (ha : IsCoercive a) (hsymm : ∀ u v : V, a u v = a v u)
    {W : Submodule ℝ V} (hW : IsClosed (W : Set V)) (w : W) :
    coerciveOrthProjSub ha hsymm hW (w : V) = w :=
  Subtype.ext (coerciveOrthProj_eq_self ha hsymm hW w.2)

theorem coerciveOrthProjSub_comp_subtypeL (ha : IsCoercive a) (hsymm : ∀ u v : V, a u v = a v u)
    {W : Submodule ℝ V} (hW : IsClosed (W : Set V)) :
    (coerciveOrthProjSub ha hsymm hW).comp W.subtypeL = ContinuousLinearMap.id ℝ W := by
  ext w; simp

theorem subtypeL_comp_coerciveOrthProjSub (ha : IsCoercive a) (hsymm : ∀ u v : V, a u v = a v u)
    {W : Submodule ℝ V} (hW : IsClosed (W : Set V)) :
    W.subtypeL.comp (coerciveOrthProjSub ha hsymm hW) = coerciveOrthProj ha hsymm hW := by
  ext v; rfl

theorem apply_sub_coerciveOrthProj_eq_zero (ha : IsCoercive a) (hsymm : ∀ u v : V, a u v = a v u)
    {W : Submodule ℝ V} (hW : IsClosed (W : Set V)) (v : V) {w : V} (hw : w ∈ W) :
    a (v - coerciveOrthProj ha hsymm hW v) w = 0 := by
  let e := CoerciveEnergySpace.energyEquiv a ha hsymm
  let W_E : Submodule ℝ (CoerciveEnergySpace a ha hsymm) := W.map e.toLinearMap
  have : CompleteSpace W_E := (isClosed_map_energyEquiv hW).completeSpace_coe
  have h0 := W_E.starProjection_inner_eq_zero (e v) (e w) (Submodule.mem_map_of_mem hw)
  simpa [coerciveOrthProj, e, CoerciveEnergySpace.inner_eq] using h0

theorem coerciveOrthProj_apply_self_le (ha : IsCoercive a) (hsymm : ∀ u v : V, a u v = a v u)
    {W : Submodule ℝ V} (hW : IsClosed (W : Set V)) (v : V) :
    a (coerciveOrthProj ha hsymm hW v) (coerciveOrthProj ha hsymm hW v) ≤ a v v := by
  let p := coerciveOrthProj ha hsymm hW v
  have horth : a (v - p) p = 0 :=
    apply_sub_coerciveOrthProj_eq_zero ha hsymm hW v (coerciveOrthProj_mem ha hsymm hW v)
  have hsplit : a v v = a p p + a (v - p) (v - p) := by
    have h1 : a v p = a p p := by rw [map_sub, sub_apply] at horth; linarith
    have h2 : a p (v - p) = 0 := by rw [hsymm]; exact horth
    have hv : v = p + (v - p) := by abel
    conv_lhs => rw [hv]
    simp only [map_add, add_apply, horth, h2, add_zero, zero_add]
  obtain ⟨_, hα, hcoer⟩ := ha
  have hnn : 0 ≤ a (v - p) (v - p) :=
    le_trans (mul_nonneg (mul_nonneg hα.le (norm_nonneg _)) (norm_nonneg _)) (hcoer (v - p))
  linarith

theorem norm_coerciveOrthProj_le (ha : IsCoercive a) (hsymm : ∀ u v : V, a u v = a v u) :
    ∃ C > 0, ∀ {W : Submodule ℝ V} (hW : IsClosed (W : Set V)) (v : V),
      ‖coerciveOrthProj ha hsymm hW v‖ ≤ C * ‖v‖ := by
  have ⟨α, hα, hcoer⟩ := ha
  refine ⟨Real.sqrt (max ‖a‖ 1 / α), Real.sqrt_pos.mpr (by positivity), fun {W} hW v ↦ ?_⟩
  let p := coerciveOrthProj ha hsymm hW v
  have hlow : α * ‖p‖ ^ 2 ≤ a p p := by simpa [sq, mul_assoc] using hcoer p
  have hhi : a v v ≤ max ‖a‖ 1 * ‖v‖ ^ 2 := by
    calc a v v ≤ ‖a v‖ * ‖v‖ := (Real.le_norm_self _).trans ((a v).le_opNorm v)
      _ ≤ (‖a‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (a.le_opNorm v) (norm_nonneg _)
      _ ≤ max ‖a‖ 1 * ‖v‖ ^ 2 := by
          rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have hsq : ‖p‖ ^ 2 ≤ (max ‖a‖ 1 / α) * ‖v‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    linarith [hlow, hhi, coerciveOrthProj_apply_self_le ha hsymm hW v]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  exact hsq

/-- Best `V`-norm approximation (Céa's lemma) for `coerciveOrthProj`. -/
theorem norm_sub_coerciveOrthProj_le (ha : IsCoercive a) (hsymm : ∀ u v : V, a u v = a v u) :
    ∃ C > 0, ∀ {W : Submodule ℝ V} (hW : IsClosed (W : Set V)) (v : V), ∀ w ∈ W,
      ‖v - coerciveOrthProj ha hsymm hW v‖ ≤ C * ‖v - w‖ := by
  have ⟨α, hα, hcoer⟩ := ha
  refine ⟨max ‖a‖ 1 / α, by positivity, fun {W} hW v w hw ↦ ?_⟩
  let p := coerciveOrthProj ha hsymm hW v
  have horth : a (v - p) (p - w) = 0 :=
    apply_sub_coerciveOrthProj_eq_zero ha hsymm hW v
      (W.sub_mem (coerciveOrthProj_mem ha hsymm hW v) hw)
  have ha_le : a (v - p) (v - p) ≤ a (v - p) (v - w) := by
    have hpw : v - w = (v - p) + (p - w) := by abel
    rw [hpw, map_add, horth, add_zero]
  have hab : |a (v - p) (v - w)| ≤ max ‖a‖ 1 * ‖v - p‖ * ‖v - w‖ :=
    (Real.norm_eq_abs _).symm.trans_le <|
      ((a (v - p)).le_opNorm (v - w)).trans <|
        mul_le_mul_of_nonneg_right ((a.le_opNorm (v - p)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) (norm_nonneg _)
  have hlow : α * ‖v - p‖ * ‖v - p‖ ≤ max ‖a‖ 1 * ‖v - p‖ * ‖v - w‖ :=
    (hcoer (v - p)).trans (ha_le.trans ((le_abs_self _).trans hab))
  by_cases h0 : ‖v - p‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖v - p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hmul : α * ‖v - p‖ ≤ max ‖a‖ 1 * ‖v - w‖ := by
      have hcomb : α * ‖v - p‖ * ‖v - p‖ ≤ (max ‖a‖ 1 * ‖v - w‖) * ‖v - p‖ := by linarith
      exact le_of_mul_le_mul_right hcomb hpos
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    linarith

end CoerciveEnergySpace

/-! ### 2. Discrete Kernel `K_{b,h}` and Orthogonal-Complement Reduction -/

section DiscreteOrthogonal

variable {Vh : Type*} [NormedAddCommGroup Vh] [InnerProductSpace ℝ Vh]

/-- The kernel `K_{b,h} = {w ∈ V_h : ∀ v, b_h(w, v) = 0}` of a possibly degenerate bilinear
form `b_h`. -/
def discreteKernel (bh : Vh →L[ℝ] Vh →L[ℝ] ℝ) : Submodule ℝ Vh :=
  LinearMap.ker bh.toLinearMap

theorem discreteKernel_def (bh : Vh →L[ℝ] Vh →L[ℝ] ℝ) :
    discreteKernel bh = LinearMap.ker bh.toLinearMap := rfl

@[simp, grind =]
theorem mem_discreteKernel_iff {bh : Vh →L[ℝ] Vh →L[ℝ] ℝ} {w : Vh} :
    w ∈ discreteKernel bh ↔ ∀ v : Vh, bh w v = 0 := by
  rw [discreteKernel_def, LinearMap.mem_ker, coe_coe, ContinuousLinearMap.ext_iff]
  rfl

theorem isClosed_discreteKernel (bh : Vh →L[ℝ] Vh →L[ℝ] ℝ) :
    IsClosed (discreteKernel bh : Set Vh) :=
  bh.isClosed_ker

/-- The `a_h`-orthogonal complement `K_{b,h}^\perp = {w ∈ V_h : ∀ v ∈ K_{b,h}, a_h(w, v) = 0}`. -/
def discreteOrthSubmodule (ah bh : Vh →L[ℝ] Vh →L[ℝ] ℝ) : Submodule ℝ Vh where
  carrier := {w | ∀ v ∈ discreteKernel bh, ah w v = 0}
  zero_mem' := fun v _ ↦ by simp
  add_mem' := fun hx hy v hv ↦ by simp [hx v hv, hy v hv]
  smul_mem' := fun c _ hx v hv ↦ by simp [hx v hv]

@[simp, grind =]
theorem mem_discreteOrthSubmodule_iff {ah bh : Vh →L[ℝ] Vh →L[ℝ] ℝ} {w : Vh} :
    w ∈ discreteOrthSubmodule ah bh ↔ ∀ v ∈ discreteKernel bh, ah w v = 0 :=
  Iff.rfl

theorem isClosed_discreteOrthSubmodule (ah bh : Vh →L[ℝ] Vh →L[ℝ] ℝ) :
    IsClosed (discreteOrthSubmodule ah bh : Set Vh) := by
  have heq : (discreteOrthSubmodule ah bh : Set Vh) =
      ⋂ v ∈ (discreteKernel bh : Set Vh), {w : Vh | ah w v = 0} := by
    ext w; simp [mem_discreteOrthSubmodule_iff]
  rw [heq]
  refine isClosed_biInter fun v _ ↦ isClosed_eq ?_ continuous_const
  exact (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp ah.continuous

/-- Direct-sum decomposition `V_h = K_{b,h} ⊕ K_{b,h}^\perp` under coercivity and symmetry of
`a_h`. -/
theorem isCompl_discreteKernel_discreteOrthSubmodule [CompleteSpace Vh]
    {ah bh : Vh →L[ℝ] Vh →L[ℝ] ℝ} (hah : IsCoercive ah) (hsymm : ∀ u v : Vh, ah u v = ah v u) :
    IsCompl (discreteKernel bh) (discreteOrthSubmodule ah bh) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨?_, ?_⟩
  · refine eq_bot_iff.mpr fun w hw ↦ ?_
    rw [Submodule.mem_inf, mem_discreteOrthSubmodule_iff] at hw
    obtain ⟨α, hα, hcoer⟩ := hah
    have h0 : ah w w = 0 := hw.2 w hw.1
    have hnorm : ‖w‖ = 0 := by
      have hle := hcoer w
      rw [h0] at hle
      by_contra hne
      have hpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hne)
      have : 0 < α * ‖w‖ * ‖w‖ := mul_pos (mul_pos hα hpos) hpos
      linarith
    rw [Submodule.mem_bot]
    exact norm_eq_zero.mp hnorm
  · refine eq_top_iff.mpr fun u _ ↦ ?_
    let p := coerciveOrthProj hah hsymm (isClosed_discreteKernel bh) u
    have hp_mem : p ∈ discreteKernel bh :=
      coerciveOrthProj_mem hah hsymm (isClosed_discreteKernel bh) u
    have hup_mem : u - p ∈ discreteOrthSubmodule ah bh := by
      rw [mem_discreteOrthSubmodule_iff]
      intro v hv
      exact apply_sub_coerciveOrthProj_eq_zero hah hsymm (isClosed_discreteKernel bh) u hv
    rw [Submodule.mem_sup]
    exact ⟨p, hp_mem, u - p, hup_mem, add_sub_cancel p u⟩

/-- Strict positivity of symmetric PSD `b_h` on nonzero vectors of `K_{b,h}^\perp`. -/
theorem discrete_psd_pos_of_mem_discreteOrthSubmodule {ah bh : Vh →L[ℝ] Vh →L[ℝ] ℝ}
    (hah : IsCoercive ah) (hbh_symm : ∀ u v : Vh, bh u v = bh v u)
    (hbh_psd : ∀ u : Vh, 0 ≤ bh u u) {w : Vh} (hw : w ∈ discreteOrthSubmodule ah bh)
    (hne : w ≠ 0) :
    0 < bh w w := by
  refine lt_of_le_of_ne (hbh_psd w) fun h0 ↦ hne ?_
  have hker : w ∈ discreteKernel bh := by
    rw [mem_discreteKernel_iff]
    intro v
    by_contra hvw
    rcases eq_or_lt_of_le (hbh_psd v) with hv0 | hvpos
    · have hq1 := hbh_psd (w + (-(1 : ℝ) / (2 * bh w v)) • v)
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hbh_symm v w, ← h0, ← hv0,
        mul_zero, zero_add, add_zero] at hq1
      have hterm : (-(1 : ℝ) / (2 * bh w v)) * bh w v + (-(1 : ℝ) / (2 * bh w v)) * bh w v =
          -1 := by
        field_simp [hvw]; ring
      linarith
    · have hq2 := hbh_psd (w + (-(bh w v) / bh v v) • v)
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hbh_symm v w, ← h0,
        zero_add] at hq2
      have hident : -(bh w v) / bh v v * bh w v +
          -(bh w v) / bh v v * (bh w v + -(bh w v) / bh v v * bh v v) =
          -(bh w v) ^ 2 / bh v v := by
        field_simp [hvpos.ne']; ring
      rw [hident] at hq2
      have hneg : 0 ≤ -(bh w v) ^ 2 := by
        have hpos := mul_le_mul_of_nonneg_right hq2 hvpos.le
        rwa [div_mul_cancel₀ _ hvpos.ne', zero_mul] at hpos
      exact hvw (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  have hzero : ah w w = 0 := (mem_discreteOrthSubmodule_iff.mp hw) w hker
  obtain ⟨α, hα, hcoer⟩ := hah
  have hle := hcoer w
  rw [hzero] at hle
  by_contra hne0
  have hpos := norm_pos_iff.mpr hne0
  have : 0 < α * ‖w‖ * ‖w‖ := mul_pos (mul_pos hα hpos) hpos
  linarith

section DiscreteOp

variable [CompleteSpace Vh]

/-- Full discrete solution operator `T̃_h : V_h →L[ℝ] V_h` characterized by
`a_h(T̃_h f, v) = b_h(f, v)` for all `v ∈ V_h`. -/
def discreteFullOp {ah : Vh →L[ℝ] Vh →L[ℝ] ℝ} (hah : IsCoercive ah)
    (bh : Vh →L[ℝ] Vh →L[ℝ] ℝ) : Vh →L[ℝ] Vh :=
  hah.continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
    ((InnerProductSpace.toDual ℝ Vh).symm.toLinearIsometry.toContinuousLinearMap.comp bh)

@[simp, grind =]
theorem apply_discreteFullOp {ah : Vh →L[ℝ] Vh →L[ℝ] ℝ} (hah : IsCoercive ah)
    (bh : Vh →L[ℝ] Vh →L[ℝ] ℝ) (f v : Vh) :
    ah (discreteFullOp hah bh f) v = bh f v := by
  rw [discreteFullOp, comp_apply, comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    ← IsCoercive.continuousLinearEquivOfBilin_apply hah,
    ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply]

/-- The full discrete operator maps `V_h` into the `a_h`-orthogonal complement `K_{b,h}^\perp`. -/
theorem discreteFullOp_mem_discreteOrthSubmodule {ah : Vh →L[ℝ] Vh →L[ℝ] ℝ}
    (hah : IsCoercive ah) (bh : Vh →L[ℝ] Vh →L[ℝ] ℝ)
    (hbh_symm : ∀ u v : Vh, bh u v = bh v u) (f : Vh) :
    discreteFullOp hah bh f ∈ discreteOrthSubmodule ah bh := by
  rw [mem_discreteOrthSubmodule_iff]
  intro v hv
  rw [apply_discreteFullOp, hbh_symm]
  exact (mem_discreteKernel_iff.mp hv) f

/-- Restricted discrete solution operator `T_h : K_{b,h}^\perp →L[ℝ] K_{b,h}^\perp`. -/
def discreteOrthOp {ah : Vh →L[ℝ] Vh →L[ℝ] ℝ} (hah : IsCoercive ah)
    (bh : Vh →L[ℝ] Vh →L[ℝ] ℝ) (hbh_symm : ∀ u v : Vh, bh u v = bh v u) :
    discreteOrthSubmodule ah bh →L[ℝ] discreteOrthSubmodule ah bh :=
  ((discreteFullOp hah bh).comp (discreteOrthSubmodule ah bh).subtypeL).codRestrict
    (discreteOrthSubmodule ah bh) fun f ↦
      discreteFullOp_mem_discreteOrthSubmodule hah bh hbh_symm (f : Vh)

@[simp]
theorem coe_discreteOrthOp_apply {ah : Vh →L[ℝ] Vh →L[ℝ] ℝ} (hah : IsCoercive ah)
    (bh : Vh →L[ℝ] Vh →L[ℝ] ℝ) (hbh_symm : ∀ u v : Vh, bh u v = bh v u)
    (f : discreteOrthSubmodule ah bh) :
    (discreteOrthOp hah bh hbh_symm f : Vh) = discreteFullOp hah bh f := rfl

@[grind =]
theorem apply_discreteOrthOp {ah : Vh →L[ℝ] Vh →L[ℝ] ℝ} (hah : IsCoercive ah)
    (bh : Vh →L[ℝ] Vh →L[ℝ] ℝ) (hbh_symm : ∀ u v : Vh, bh u v = bh v u)
    (f : discreteOrthSubmodule ah bh) (v : Vh) :
    ah (discreteOrthOp hah bh hbh_symm f : Vh) v = bh f v :=
  apply_discreteFullOp hah bh f v

theorem symm_discreteOrthOp {ah : Vh →L[ℝ] Vh →L[ℝ] ℝ} (hah : IsCoercive ah)
    (hah_symm : ∀ u v : Vh, ah u v = ah v u) (bh : Vh →L[ℝ] Vh →L[ℝ] ℝ)
    (hbh_symm : ∀ u v : Vh, bh u v = bh v u) (u v : discreteOrthSubmodule ah bh) :
    ah (discreteOrthOp hah bh hbh_symm u : Vh) v =
      ah (u : Vh) (discreteOrthOp hah bh hbh_symm v : Vh) := by
  rw [apply_discreteOrthOp, hbh_symm, ← apply_discreteOrthOp hah bh hbh_symm v u, hah_symm]

end DiscreteOp

/-- Restricted coercive bilinear form `a_h` on `K_{b,h}^\perp`. -/
def discreteOrthBilin (ah bh : Vh →L[ℝ] Vh →L[ℝ] ℝ) :
    discreteOrthSubmodule ah bh →L[ℝ] discreteOrthSubmodule ah bh →L[ℝ] ℝ :=
  ah.bilinearComp (discreteOrthSubmodule ah bh).subtypeL (discreteOrthSubmodule ah bh).subtypeL

@[simp]
theorem discreteOrthBilin_apply (ah bh : Vh →L[ℝ] Vh →L[ℝ] ℝ)
    (u v : discreteOrthSubmodule ah bh) :
    discreteOrthBilin ah bh u v = ah (u : Vh) v := rfl

theorem isCoercive_discreteOrthBilin {ah bh : Vh →L[ℝ] Vh →L[ℝ] ℝ} (hah : IsCoercive ah) :
    IsCoercive (discreteOrthBilin ah bh) := by
  obtain ⟨α, hα, hcoer⟩ := hah
  exact ⟨α, hα, fun u ↦ hcoer (u : Vh)⟩

theorem isSymm_discreteOrthBilin {ah bh : Vh →L[ℝ] Vh →L[ℝ] ℝ}
    (hah_symm : ∀ u v : Vh, ah u v = ah v u)
    (u v : discreteOrthSubmodule ah bh) :
    discreteOrthBilin ah bh u v = discreteOrthBilin ah bh v u :=
  hah_symm u v

theorem symm_discreteOrthBilin_discreteOrthOp [CompleteSpace Vh]
    {ah : Vh →L[ℝ] Vh →L[ℝ] ℝ} (hah : IsCoercive ah)
    (hah_symm : ∀ u v : Vh, ah u v = ah v u) (bh : Vh →L[ℝ] Vh →L[ℝ] ℝ)
    (hbh_symm : ∀ u v : Vh, bh u v = bh v u) (u v : discreteOrthSubmodule ah bh) :
    discreteOrthBilin ah bh (discreteOrthOp hah bh hbh_symm u) v =
      discreteOrthBilin ah bh u (discreteOrthOp hah bh hbh_symm v) :=
  symm_discreteOrthOp hah hah_symm bh hbh_symm u v

/-- Variational eigenspace `{u ∈ K_{b,h}^\perp : ∀ v ∈ K_{b,h}^\perp, a_h(u, v) = λ b_h(u, v)}`
as a submodule of `K_{b,h}^\perp`. -/
def discreteVariationalEigenspace (ah bh : Vh →L[ℝ] Vh →L[ℝ] ℝ) (lam : ℝ) :
    Submodule ℝ (discreteOrthSubmodule ah bh) where
  carrier := {u | ∀ v : discreteOrthSubmodule ah bh, ah (u : Vh) v = lam * bh u v}
  zero_mem' := fun _ ↦ by simp
  add_mem' := fun hx hy v ↦ by
    simp only [Submodule.coe_add, map_add, add_apply, hx v, hy v]; ring
  smul_mem' := fun c _ hx v ↦ by
    simp only [SetLike.val_smul, map_smul, smul_apply, smul_eq_mul, hx v]; ring

@[simp]
theorem mem_discreteVariationalEigenspace_iff (ah bh : Vh →L[ℝ] Vh →L[ℝ] ℝ) (lam : ℝ)
    (u : discreteOrthSubmodule ah bh) :
    u ∈ discreteVariationalEigenspace ah bh lam ↔
      ∀ v : discreteOrthSubmodule ah bh, ah (u : Vh) v = lam * bh u v :=
  Iff.rfl

/-- Continuous variational eigenspace `{u ∈ V : ∀ v ∈ V, a(u, v) = λ b(ι u, ι v)}` as a
submodule of `V`. -/
def variationalEigenspace {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (b : H →L[ℝ] H →L[ℝ] ℝ) (ι_emb : V →L[ℝ] H) (lam : ℝ) :
    Submodule ℝ V where
  carrier := {u | ∀ v : V, a u v = lam * b (ι_emb u) (ι_emb v)}
  zero_mem' := fun _ ↦ by simp
  add_mem' := fun hx hy v ↦ by simp only [map_add, add_apply, hx v, hy v]; ring
  smul_mem' := fun c _ hx v ↦ by simp only [map_smul, smul_apply, smul_eq_mul, hx v]; ring

@[simp]
theorem mem_variationalEigenspace_iff {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (b : H →L[ℝ] H →L[ℝ] ℝ) (ι_emb : V →L[ℝ] H) (lam : ℝ) (u : V) :
    u ∈ variationalEigenspace a b ι_emb lam ↔
      ∀ v : V, a u v = lam * b (ι_emb u) (ι_emb v) :=
  Iff.rfl

section DiscreteEquiv

variable [CompleteSpace Vh]

private lemma eq_discreteOrthOp_smul_of_variational {ah bh : Vh →L[ℝ] Vh →L[ℝ] ℝ}
    (hah : IsCoercive ah) (hbh_symm : ∀ u v : Vh, bh u v = bh v u)
    {lam : ℝ} (hlam : 0 < lam) {u : discreteOrthSubmodule ah bh}
    (heq : ∀ v : discreteOrthSubmodule ah bh, ah (u : Vh) v = lam * bh u v) :
    discreteOrthOp hah bh hbh_symm u = lam⁻¹ • u := by
  apply Subtype.ext
  rw [coe_discreteOrthOp_apply, SetLike.val_smul]
  have ⟨α, hα, hcoer⟩ := hah
  have hmem : discreteFullOp hah bh u - lam⁻¹ • (u : Vh) ∈ discreteOrthSubmodule ah bh :=
    (discreteOrthSubmodule ah bh).sub_mem
      (discreteFullOp_mem_discreteOrthSubmodule hah bh hbh_symm u)
      ((discreteOrthSubmodule ah bh).smul_mem _ u.2)
  have h0 : ah (discreteFullOp hah bh u - lam⁻¹ • (u : Vh))
      (discreteFullOp hah bh u - lam⁻¹ • (u : Vh)) = 0 := by
    have hw : ∀ v : discreteOrthSubmodule ah bh,
        ah (discreteFullOp hah bh u - lam⁻¹ • (u : Vh)) v = 0 := fun v ↦ by
      rw [map_sub, sub_apply, apply_discreteFullOp, map_smul, smul_apply, smul_eq_mul, heq v,
        ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul, sub_self]
    exact hw ⟨_, hmem⟩
  have hle := hcoer (discreteFullOp hah bh u - lam⁻¹ • (u : Vh))
  rw [h0] at hle
  have hnorm : ‖discreteFullOp hah bh u - lam⁻¹ • (u : Vh)‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖discreteFullOp hah bh u - lam⁻¹ • (u : Vh)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have : 0 < α * ‖discreteFullOp hah bh u - lam⁻¹ • (u : Vh)‖ *
        ‖discreteFullOp hah bh u - lam⁻¹ • (u : Vh)‖ := mul_pos (mul_pos hα hpos) hpos
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Exact equivalence between Problem 5 variational eigenvalues on `K_{b,h}^\perp` and nonzero
eigenvalues of `discreteOrthOp`. -/
theorem variationalEigenvalue_iff_hasEigenvalue_discreteOrthOp {ah bh : Vh →L[ℝ] Vh →L[ℝ] ℝ}
    (hah : IsCoercive ah) (hbh_symm : ∀ u v : Vh, bh u v = bh v u)
    (hbh_psd : ∀ u : Vh, 0 ≤ bh u u) (lam : ℝ) :
    (∃ u : discreteOrthSubmodule ah bh, u ≠ 0 ∧
        ∀ v : discreteOrthSubmodule ah bh, ah (u : Vh) v = lam * bh u v) ↔
      0 < lam ∧ Module.End.HasEigenvalue (discreteOrthOp hah bh hbh_symm).toLinearMap lam⁻¹ := by
  constructor
  · rintro ⟨u, hu0, heq⟩
    have hu_ne : (u : Vh) ≠ 0 := Submodule.coe_eq_zero.not.mpr hu0
    have hbu : 0 < bh (u : Vh) u :=
      discrete_psd_pos_of_mem_discreteOrthSubmodule hah hbh_symm hbh_psd u.2 hu_ne
    have hau : 0 < ah (u : Vh) u := hah.apply_self_pos hu_ne
    have hlam : 0 < lam := by
      have hself := heq u
      rw [hself] at hau
      exact pos_of_mul_pos_left hau hbu.le
    refine ⟨hlam, Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hu0⟩⟩
    rw [Module.End.mem_eigenspace_iff, coe_coe]
    exact eq_discreteOrthOp_smul_of_variational hah hbh_symm hlam heq
  · rintro ⟨hlam, heig⟩
    obtain ⟨u, hu_mem, hu0⟩ := heig.exists_hasEigenvector
    have hTu : discreteOrthOp hah bh hbh_symm u = lam⁻¹ • u := by
      simpa [Module.End.mem_eigenspace_iff] using hu_mem
    refine ⟨u, hu0, fun v ↦ ?_⟩
    have h1 := apply_discreteOrthOp hah bh hbh_symm u v
    rw [hTu, SetLike.val_smul, map_smul, smul_apply, smul_eq_mul] at h1
    calc ah (u : Vh) v = lam * (lam⁻¹ * ah (u : Vh) v) := by field_simp [hlam.ne']
      _ = lam * bh u v := by rw [h1]

/-- Exact equality between Problem 5 eigenspaces and `discreteOrthOp` eigenspaces. -/
theorem variationalEigenspace_eq_eigenspace_discreteOrthOp {ah bh : Vh →L[ℝ] Vh →L[ℝ] ℝ}
    (hah : IsCoercive ah) (hbh_symm : ∀ u v : Vh, bh u v = bh v u)
    {lam : ℝ} (hlam : 0 < lam) :
    discreteVariationalEigenspace ah bh lam =
      Module.End.eigenspace (discreteOrthOp hah bh hbh_symm).toLinearMap lam⁻¹ := by
  ext u
  rw [mem_discreteVariationalEigenspace_iff]
  constructor
  · intro heq
    rw [Module.End.mem_eigenspace_iff, coe_coe]
    exact eq_discreteOrthOp_smul_of_variational hah hbh_symm hlam heq
  · intro hu_mem v
    have hTu : discreteOrthOp hah bh hbh_symm u = lam⁻¹ • u := by
      simpa [Module.End.mem_eigenspace_iff] using hu_mem
    have h1 := apply_discreteOrthOp hah bh hbh_symm u v
    rw [hTu, SetLike.val_smul, map_smul, smul_apply, smul_eq_mul] at h1
    calc ah (u : Vh) v = lam * (lam⁻¹ * ah (u : Vh) v) := by field_simp [hlam.ne']
      _ = lam * bh u v := by rw [h1]

end DiscreteEquiv

end DiscreteOrthogonal

end ContinuousLinearMap

end
