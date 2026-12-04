/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.Korovkin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Weakly Nonlinear Operators and Nonlinear Korovkin Approximation Theorems

Reusable theory for sublinear, monotone, translatable (weakly nonlinear), and comonotonically
additive operators, with nonlinear Korovkin theorems on compact metric spaces, Euclidean subsets,
and locally compact spaces.

## Main declarations and source correspondence

* `def:approx-weakly-nonlinear`: `Function.IsSubadditiveOp`, `Function.IsPosHomogeneousOp`,
  `Function.IsSublinearOp`, `Function.IsTranslatableOp`, `Function.IsWeaklyNonlinearOp`,
  `Function.IsUnitalOp`, `Function.IsComonotone`, `Function.IsComonotoneAdditiveOp`,
  `Function.IsComonotoneAdditiveCts`, `Function.IsComonotoneAdditiveBcf`,
  `Function.IsSubadditiveOpOn`, `Function.IsPosHomogeneousOpOn`, `Function.IsSublinearOpOn`,
  `Function.IsTranslatableOpOn`, `Function.IsWeaklyNonlinearOpOn`.
* `prop:approx-weakly-nonlinear-props`: `Function.isTranslatableOp_iff_forall_real`,
  `Function.isTranslatableOpOn_iff_forall_real`,
  `Function.isTranslatableOp_of_isComonotoneAdditive`,
  `Function.isTranslatableOp_of_isComonotoneAdditiveCts`,
  `Function.isTranslatableOp_of_isComonotoneAdditiveBcf`, `Function.abs_sub_le_apply_abs`,
  `Function.abs_sub_le_apply_absOn`, `Function.monotone_iff_map_nonneg_of_add`,
  `Function.map_zero_of_isPosHomogeneousOp`, `Function.convex_of_isSublinearOp`,
  `Function.isSublinearOp_iff_posHom_of_convex`, `Function.isSublinearOp_sup`,
  `Function.isWeaklyNonlinearOp_sup`, `Function.isSublinearOp_comp`,
  `Function.isWeaklyNonlinearOp_comp`, `ContinuousMap.isSublinearOp_sup`,
  `ContinuousMap.isWeaklyNonlinearOp_sup`, `BoundedContinuousFunction.isWeaklyNonlinearOp_sup`.
* `prop:approx-weakly-nonlinear-norm-holder`: `BoundedContinuousFunction.norm_apply_sub_apply_le`,
  `BoundedContinuousFunction.lipschitzWith_of_monotone_of_isSublinearOp`,
  `BoundedContinuousFunction.norm_apply_le_norm_one_mul`,
  `BoundedContinuousFunction.sSup_range_norm_eq_norm_one`,
  `BoundedContinuousFunction.sSup_range_norm_eq_one`, `BoundedContinuousFunction.absRpow`,
  `BoundedContinuousFunction.apply_abs_mul_le_rpow_mul_rpow`,
  `ContinuousMap.apply_abs_mul_le_rpow_mul_rpow`.
* `thm:approx-nonlinear-korovkin-compact`: `ContinuousMap.IsSeparatingFun`,
  `ContinuousMap.separatingSlice`, `ContinuousMap.distSlice`,
  `ContinuousMap.IsSeparatingFun.exists_abs_sub_le`, `ContinuousMap.IsSeparatingFun.exists_dist_le`,
  `ContinuousMap.IsSeparatingFun.of_finset_sum_sq`,
  `ContinuousMap.tendsto_of_isSeparatingFun_of_nonneg`, `ContinuousMap.tendsto_of_isSeparatingFun`,
  `ContinuousMap.tendsto_distSlice_of_tendsto_separatingSlice`,
  `ContinuousMap.tendsto_of_pointSeparating_of_nonneg`, `ContinuousMap.tendsto_of_pointSeparating`,
  `ContinuousMap.coordProj`, `ContinuousMap.tendsto_of_korovkin_euclidean_of_nonneg`,
  `ContinuousMap.tendsto_of_korovkin_euclidean`.
* `thm:approx-nonlinear-korovkin-lipschitz`:
  `ContinuousMap.abs_apply_sub_le_of_lipschitzWith_of_nonneg`,
  `ContinuousMap.abs_apply_sub_le_of_lipschitzWith`.
* `thm:approx-nonlinear-korovkin-altomare`: `Metric.exists_isCompact_superset_ball`,
  `Function.tendstoOn_compact_of_sublattice_of_nonneg`, `Function.tendstoOn_compact_of_sublattice`.
* `prop:approx-nonlinear-korovkin-witnesses`: `ContinuousMap.bernsteinPosPartOp`,
  `ContinuousMap.bernsteinSupIdOp`,
  `ContinuousMap.exists_nonunital_lipschitz_korovkin_counterexample`,
  `ContinuousMap.exists_nontranslatable_lipschitz_korovkin_counterexample`,
  `ContinuousMap.exists_nonlinear_lipschitz_korovkin_equality`.
-/

@[expose] public section

open Filter Set
open scoped Topology unitInterval NNReal BoundedContinuousFunction

namespace Function

/-! ### 1. Operator Predicates and Domain-Restricted Variants -/

section OperatorPredicates
variable {E F : Type*}

/-- Subadditivity of `T : E → F`: `T (f + g) ≤ T f + T g`. -/
def IsSubadditiveOp [Add E] [Add F] [LE F] (T : E → F) : Prop := ∀ f g : E, T (f + g) ≤ T f + T g
@[simp, grind =] theorem isSubadditiveOp_iff [Add E] [Add F] [LE F] {T : E → F} :
    IsSubadditiveOp T ↔ ∀ f g : E, T (f + g) ≤ T f + T g := Iff.rfl

/-- Positive homogeneity of `T : E → F`: `T (a • f) = a • T f` for `0 ≤ a`. -/
def IsPosHomogeneousOp [SMul ℝ E] [SMul ℝ F] (T : E → F) : Prop :=
  ∀ (a : ℝ) (f : E), 0 ≤ a → T (a • f) = a • T f
@[simp, grind =] theorem isPosHomogeneousOp_iff [SMul ℝ E] [SMul ℝ F] {T : E → F} :
    IsPosHomogeneousOp T ↔ ∀ (a : ℝ) (f : E), 0 ≤ a → T (a • f) = a • T f := Iff.rfl

/-- Sublinearity of `T : E → F`: subadditive and positively homogeneous. -/
def IsSublinearOp [Add E] [Add F] [LE F] [SMul ℝ E] [SMul ℝ F] (T : E → F) : Prop :=
  IsSubadditiveOp T ∧ IsPosHomogeneousOp T
@[simp, grind =] theorem isSublinearOp_iff [Add E] [Add F] [LE F] [SMul ℝ E] [SMul ℝ F]
    {T : E → F} : IsSublinearOp T ↔ IsSubadditiveOp T ∧ IsPosHomogeneousOp T := Iff.rfl
/-- Projection to subadditivity. -/
theorem IsSublinearOp.subadditive [Add E] [Add F] [LE F] [SMul ℝ E] [SMul ℝ F] {T : E → F}
    (hT : IsSublinearOp T) : IsSubadditiveOp T := hT.1
/-- Projection to positive homogeneity. -/
theorem IsSublinearOp.posHomogeneous [Add E] [Add F] [LE F] [SMul ℝ E] [SMul ℝ F] {T : E → F}
    (hT : IsSublinearOp T) : IsPosHomogeneousOp T := hT.2

/-- Translatability along `u : E`: `T (f + α • u) = T f + α • T u` for `0 ≤ α`. -/
def IsTranslatableOp [Add E] [Add F] [SMul ℝ E] [SMul ℝ F] (u : E) (T : E → F) : Prop :=
  ∀ (f : E) (α : ℝ), 0 ≤ α → T (f + α • u) = T f + α • T u
@[simp, grind =] theorem isTranslatableOp_iff [Add E] [Add F] [SMul ℝ E] [SMul ℝ F]
    {u : E} {T : E → F} :
    IsTranslatableOp u T ↔ ∀ (f : E) (α : ℝ), 0 ≤ α → T (f + α • u) = T f + α • T u := Iff.rfl

/-- Weak nonlinearity along `u : E`: sublinear, monotone, and translatable along `u`. -/
def IsWeaklyNonlinearOp [Add E] [Add F] [Preorder E] [Preorder F] [SMul ℝ E] [SMul ℝ F]
    (u : E) (T : E → F) : Prop := IsSublinearOp T ∧ Monotone T ∧ IsTranslatableOp u T
@[simp, grind =] theorem isWeaklyNonlinearOp_iff [Add E] [Add F] [Preorder E] [Preorder F]
    [SMul ℝ E] [SMul ℝ F] {u : E} {T : E → F} :
    IsWeaklyNonlinearOp u T ↔ IsSublinearOp T ∧ Monotone T ∧ IsTranslatableOp u T := Iff.rfl
/-- Projection to `IsSublinearOp`. -/
theorem IsWeaklyNonlinearOp.sublinear [Add E] [Add F] [Preorder E] [Preorder F] [SMul ℝ E]
    [SMul ℝ F] {u : E} {T : E → F} (hT : IsWeaklyNonlinearOp u T) : IsSublinearOp T := hT.1
/-- Projection to `Monotone`. -/
theorem IsWeaklyNonlinearOp.monotone [Add E] [Add F] [Preorder E] [Preorder F] [SMul ℝ E]
    [SMul ℝ F] {u : E} {T : E → F} (hT : IsWeaklyNonlinearOp u T) : Monotone T := hT.2.1
/-- Projection to `IsTranslatableOp`. -/
theorem IsWeaklyNonlinearOp.translatable [Add E] [Add F] [Preorder E] [Preorder F] [SMul ℝ E]
    [SMul ℝ F] {u : E} {T : E → F} (hT : IsWeaklyNonlinearOp u T) : IsTranslatableOp u T := hT.2.2

/-- Unitality of `T : E → F` relative to `uE : E` and `uF : F`. -/
def IsUnitalOp (uE : E) (uF : F) (T : E → F) : Prop := T uE = uF
@[simp, grind =] theorem isUnitalOp_iff {uE : E} {uF : F} {T : E → F} :
    IsUnitalOp uE uF T ↔ T uE = uF := Iff.rfl

/-- Comonotonicity of `f, g : X → ℝ`: `0 ≤ (f s - f t) * (g s - g t)` for all `s, t`. -/
def IsComonotone {X : Type*} (f g : X → ℝ) : Prop :=
  ∀ s t : X, 0 ≤ (f s - f t) * (g s - g t)
@[simp, grind =] theorem isComonotone_iff {X : Type*} {f g : X → ℝ} :
    IsComonotone f g ↔ ∀ s t : X, 0 ≤ (f s - f t) * (g s - g t) := Iff.rfl
/-- Reflexivity of comonotonicity. -/
theorem IsComonotone.refl {X : Type*} (f : X → ℝ) : IsComonotone f f :=
  fun s t ↦ mul_self_nonneg (f s - f t)
/-- Symmetry of comonotonicity. -/
theorem IsComonotone.symm {X : Type*} {f g : X → ℝ} (h : IsComonotone f g) : IsComonotone g f :=
  fun s t ↦ mul_comm (g s - g t) (f s - f t) ▸ h s t
/-- Every function is comonotone on the right with a constant function. -/
theorem isComonotone_const_right {X : Type*} (f : X → ℝ) (c : ℝ) :
    IsComonotone f (fun _ ↦ c) := fun _ _ ↦ by simp
/-- Every function is comonotone on the left with a constant function. -/
theorem isComonotone_const_left {X : Type*} (c : ℝ) (g : X → ℝ) :
    IsComonotone (fun _ ↦ c) g := fun _ _ ↦ by simp

/-- Comonotonic additivity for operators `(X → ℝ) → F`. -/
def IsComonotoneAdditiveOp {X : Type*} [Add F] (T : (X → ℝ) → F) : Prop :=
  ∀ f g : X → ℝ, IsComonotone f g → T (f + g) = T f + T g
@[simp, grind =] theorem isComonotoneAdditiveOp_iff {X : Type*} [Add F] {T : (X → ℝ) → F} :
    IsComonotoneAdditiveOp T ↔ ∀ f g : X → ℝ, IsComonotone f g → T (f + g) = T f + T g := Iff.rfl

/-- Comonotonic additivity for operators `C(X, ℝ) → F`. -/
def IsComonotoneAdditiveCts {X : Type*} [TopologicalSpace X] [Add F] (T : C(X, ℝ) → F) :
    Prop := ∀ f g : C(X, ℝ), IsComonotone f g → T (f + g) = T f + T g
@[simp, grind =] theorem isComonotoneAdditiveCts_iff {X : Type*} [TopologicalSpace X] [Add F]
    {T : C(X, ℝ) → F} :
    IsComonotoneAdditiveCts T ↔
      ∀ f g : C(X, ℝ), IsComonotone f g → T (f + g) = T f + T g := Iff.rfl

/-- Comonotonic additivity for operators `(X →ᵇ ℝ) → F`. -/
def IsComonotoneAdditiveBcf {X : Type*} [TopologicalSpace X] [Add F] (T : (X →ᵇ ℝ) → F) :
    Prop := ∀ f g : X →ᵇ ℝ, IsComonotone f g → T (f + g) = T f + T g
@[simp, grind =] theorem isComonotoneAdditiveBcf_iff {X : Type*} [TopologicalSpace X] [Add F]
    {T : (X →ᵇ ℝ) → F} :
    IsComonotoneAdditiveBcf T ↔
      ∀ f g : X →ᵇ ℝ, IsComonotone f g → T (f + g) = T f + T g := Iff.rfl

/-- Subadditivity of `T : E → F` restricted to `S : Set E`. -/
def IsSubadditiveOpOn [Add E] [Add F] [LE F] (T : E → F) (S : Set E) : Prop :=
  ∀ f ∈ S, ∀ g ∈ S, T (f + g) ≤ T f + T g
@[simp, grind =] theorem isSubadditiveOpOn_iff [Add E] [Add F] [LE F] {T : E → F} {S : Set E} :
    IsSubadditiveOpOn T S ↔ ∀ f ∈ S, ∀ g ∈ S, T (f + g) ≤ T f + T g := Iff.rfl

/-- Positive homogeneity of `T : E → F` restricted to `S : Set E`. -/
def IsPosHomogeneousOpOn [SMul ℝ E] [SMul ℝ F] (T : E → F) (S : Set E) : Prop :=
  ∀ (a : ℝ) (f : E), f ∈ S → 0 ≤ a → T (a • f) = a • T f
@[simp, grind =] theorem isPosHomogeneousOpOn_iff [SMul ℝ E] [SMul ℝ F] {T : E → F} {S : Set E} :
    IsPosHomogeneousOpOn T S ↔ ∀ (a : ℝ) (f : E), f ∈ S → 0 ≤ a → T (a • f) = a • T f := Iff.rfl

/-- Sublinearity of `T : E → F` restricted to `S : Set E`. -/
def IsSublinearOpOn [Add E] [Add F] [LE F] [SMul ℝ E] [SMul ℝ F] (T : E → F) (S : Set E) : Prop :=
  IsSubadditiveOpOn T S ∧ IsPosHomogeneousOpOn T S
@[simp, grind =] theorem isSublinearOpOn_iff [Add E] [Add F] [LE F] [SMul ℝ E] [SMul ℝ F]
    {T : E → F} {S : Set E} :
    IsSublinearOpOn T S ↔ IsSubadditiveOpOn T S ∧ IsPosHomogeneousOpOn T S := Iff.rfl

/-- Translatability along `u : E` of `T : E → F` restricted to `S : Set E`. -/
def IsTranslatableOpOn [Add E] [Add F] [SMul ℝ E] [SMul ℝ F] (u : E) (T : E → F) (S : Set E) :
    Prop := ∀ f ∈ S, ∀ (α : ℝ), 0 ≤ α → T (f + α • u) = T f + α • T u
@[simp, grind =] theorem isTranslatableOpOn_iff [Add E] [Add F] [SMul ℝ E] [SMul ℝ F]
    {u : E} {T : E → F} {S : Set E} :
    IsTranslatableOpOn u T S ↔ ∀ f ∈ S, ∀ (α : ℝ), 0 ≤ α → T (f + α • u) = T f + α • T u := Iff.rfl

/-- Weak nonlinearity along `u : E` of `T : E → F` restricted to `S : Set E`. -/
def IsWeaklyNonlinearOpOn [Add E] [Add F] [Preorder E] [Preorder F] [SMul ℝ E] [SMul ℝ F]
    (u : E) (T : E → F) (S : Set E) : Prop :=
  IsSublinearOpOn T S ∧ MonotoneOn T S ∧ IsTranslatableOpOn u T S
@[simp, grind =] theorem isWeaklyNonlinearOpOn_iff [Add E] [Add F] [Preorder E] [Preorder F]
    [SMul ℝ E] [SMul ℝ F] {u : E} {T : E → F} {S : Set E} :
    IsWeaklyNonlinearOpOn u T S ↔
      IsSublinearOpOn T S ∧ MonotoneOn T S ∧ IsTranslatableOpOn u T S := Iff.rfl

/-- Restricting a globally sublinear operator to `S`. -/
theorem IsSublinearOp.on [Add E] [Add F] [LE F] [SMul ℝ E] [SMul ℝ F] {T : E → F}
    (hT : IsSublinearOp T) (S : Set E) : IsSublinearOpOn T S :=
  ⟨fun f _ g _ ↦ hT.1 f g, fun a f _ ha ↦ hT.2 a f ha⟩
/-- Restricting a globally weakly nonlinear operator to `S`. -/
theorem IsWeaklyNonlinearOp.on [Add E] [Add F] [Preorder E] [Preorder F] [SMul ℝ E] [SMul ℝ F]
    {u : E} {T : E → F} (hT : IsWeaklyNonlinearOp u T) (S : Set E) : IsWeaklyNonlinearOpOn u T S :=
  ⟨hT.1.on S, hT.2.1.monotoneOn S, fun f _ α hα ↦ hT.2.2 f α hα⟩

/-- Domain restriction to `Set.univ` recovers global sublinearity. -/
theorem isSublinearOpOn_univ [Add E] [Add F] [LE F] [SMul ℝ E] [SMul ℝ F] {T : E → F} :
    IsSublinearOpOn T Set.univ ↔ IsSublinearOp T :=
  ⟨fun h ↦ ⟨fun f g ↦ h.1 f (mem_univ f) g (mem_univ g), fun a f ha ↦ h.2 a f (mem_univ f) ha⟩,
    fun h ↦ h.on Set.univ⟩
/-- Domain restriction to `Set.univ` recovers global weak nonlinearity. -/
theorem isWeaklyNonlinearOpOn_univ [Add E] [Add F] [Preorder E] [Preorder F]
    [SMul ℝ E] [SMul ℝ F] {u : E} {T : E → F} :
    IsWeaklyNonlinearOpOn u T Set.univ ↔ IsWeaklyNonlinearOp u T := by
  simp only [isWeaklyNonlinearOpOn_iff, isSublinearOpOn_univ, monotoneOn_univ,
    isTranslatableOpOn_iff, mem_univ, forall_true_left, isWeaklyNonlinearOp_iff,
    isTranslatableOp_iff]

/-- Every positive linear operator `C(X, ℝ) →ₚ[ℝ] C(Y, ℝ)` is weakly nonlinear along `u`. -/
theorem isWeaklyNonlinearOp_of_positiveLinearMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (L : C(X, ℝ) →ₚ[ℝ] C(Y, ℝ)) (u : C(X, ℝ)) : IsWeaklyNonlinearOp u L :=
  ⟨⟨fun f g ↦ by rw [map_add], fun a f _ ↦ by rw [map_smul]⟩, L.monotone,
    fun f α _ ↦ by rw [map_add, map_smul]⟩

end OperatorPredicates

/-! ### 2. Algebraic, Order, Convexity, and Closure Properties -/

section AlgebraicProperties

private lemma translatable_neg_step {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {u : E} {T : E → F} {f : E} {α : ℝ}
    (hstep : T ((f + α • u) + (-α) • u) = T (f + α • u) + (-α) • T u) :
    T (f + α • u) = T f + α • T u := by
  rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero] at hstep
  calc T (f + α • u) = T (f + α • u) + (-α) • T u + α • T u := by
        rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
    _ = T f + α • T u := by rw [← hstep]

/-- Nonnegative translatability along `u` is equivalent to translatability for all `α : ℝ`. -/
theorem isTranslatableOp_iff_forall_real {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {u : E} {T : E → F} :
    IsTranslatableOp u T ↔ ∀ (f : E) (α : ℝ), T (f + α • u) = T f + α • T u := by
  refine ⟨fun h f α ↦ ?_, fun h f α _ ↦ h f α⟩
  rcases le_or_gt 0 α with hα | hα
  · exact h f α hα
  · exact translatable_neg_step (h (f + α • u) (-α) (neg_nonneg.mpr hα.le))

/-- Subset version of `isTranslatableOp_iff_forall_real` on a `Submodule ℝ E` containing `u`. -/
theorem isTranslatableOpOn_iff_forall_real {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {u : E} {T : E → F} {S : Submodule ℝ E} (hu : u ∈ S) :
    IsTranslatableOpOn u T (S : Set E) ↔
      ∀ f ∈ S, ∀ (α : ℝ), T (f + α • u) = T f + α • T u := by
  refine ⟨fun h f hf α ↦ ?_, fun h f hf α _ ↦ h f hf α⟩
  rcases le_or_gt 0 α with hα | hα
  · exact h f hf α hα
  · exact translatable_neg_step
      (h (f + α • u) (S.add_mem hf (S.smul_mem α hu)) (-α) (neg_nonneg.mpr hα.le))

/-- Positively homogeneous comonotonically additive `(X → ℝ) → F` is translatable along `1`. -/
theorem isTranslatableOp_of_isComonotoneAdditive {X F : Type*} [Add F] [SMul ℝ F]
    {T : (X → ℝ) → F} (hTc : IsComonotoneAdditiveOp T) (hTh : IsPosHomogeneousOp T) :
    IsTranslatableOp (1 : X → ℝ) T := fun f α hα ↦ by
  have hco : IsComonotone f (α • (1 : X → ℝ)) := by simp [Pi.smul_apply, smul_eq_mul]
  rw [hTc f (α • 1) hco, hTh α 1 hα]

/-- Positively homogeneous comonotonically additive `C(X, ℝ) → F` is translatable along `1`. -/
theorem isTranslatableOp_of_isComonotoneAdditiveCts {X F : Type*} [TopologicalSpace X]
    [Add F] [SMul ℝ F] {T : C(X, ℝ) → F} (hTc : IsComonotoneAdditiveCts T)
    (hTh : IsPosHomogeneousOp T) : IsTranslatableOp (1 : C(X, ℝ)) T := fun f α hα ↦ by
  have hco : IsComonotone (f : X → ℝ) (α • (1 : C(X, ℝ))) := by simp
  rw [hTc f (α • 1) hco, hTh α 1 hα]

/-- Positively homogeneous comonotonically additive `(X →ᵇ ℝ) → F` is translatable along `1`. -/
theorem isTranslatableOp_of_isComonotoneAdditiveBcf {X F : Type*} [TopologicalSpace X]
    [Add F] [SMul ℝ F] {T : (X →ᵇ ℝ) → F} (hTc : IsComonotoneAdditiveBcf T)
    (hTh : IsPosHomogeneousOp T) : IsTranslatableOp (1 : X →ᵇ ℝ) T := fun f α hα ↦ by
  have hco : IsComonotone (f : X → ℝ) (α • (1 : X →ᵇ ℝ)) := by simp
  rw [hTc f (α • 1) hco, hTh α 1 hα]

/-- For monotone subadditive operators between lattice-ordered abelian groups,
`|T f - T g| ≤ T |f - g|`. -/
theorem abs_sub_le_apply_abs {E F : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] {T : E → F}
    (hT : IsSubadditiveOp T) (hTm : Monotone T) (f g : E) : |T f - T g| ≤ T |f - g| := by
  have hfg : f ≤ g + |f - g| := by
    have h := add_le_add_left (le_abs_self (f - g)) g; rw [sub_add_cancel, add_comm] at h; exact h
  have hgf : g ≤ f + |f - g| := by
    have h := add_le_add_left (show g - f ≤ |f - g| by
      rw [← abs_neg (f - g), neg_sub]; exact le_abs_self _) f
    rw [sub_add_cancel, add_comm] at h; exact h
  exact abs_le'.mpr ⟨sub_le_iff_le_add'.mpr ((hTm hfg).trans (hT g |f - g|)),
    by rw [neg_sub]; exact sub_le_iff_le_add'.mpr ((hTm hgf).trans (hT f |f - g|))⟩

/-- Subset version of `abs_sub_le_apply_abs` on a sublattice `Submodule ℝ E`. -/
theorem abs_sub_le_apply_absOn {E F : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
    {S : Submodule ℝ E} (hSlat : IsSublattice (S : Set E)) {T : E → F}
    (hT : IsSubadditiveOpOn T (S : Set E)) (hTm : MonotoneOn T (S : Set E))
    {f g : E} (hf : f ∈ S) (hg : g ∈ S) : |T f - T g| ≤ T |f - g| := by
  have habs : |f - g| ∈ S :=
    show (f - g) ⊔ -(f - g) ∈ S from hSlat.supClosed (S.sub_mem hf hg) (S.neg_mem (S.sub_mem hf hg))
  have hfg : f ≤ g + |f - g| := by
    have h := add_le_add_left (le_abs_self (f - g)) g; rw [sub_add_cancel, add_comm] at h; exact h
  have hgf : g ≤ f + |f - g| := by
    have h := add_le_add_left (show g - f ≤ |f - g| by
      rw [← abs_neg (f - g), neg_sub]; exact le_abs_self _) f
    rw [sub_add_cancel, add_comm] at h; exact h
  exact abs_le'.mpr
    ⟨sub_le_iff_le_add'.mpr ((hTm hf (S.add_mem hg habs) hfg).trans (hT g hg |f - g| habs)),
    by rw [neg_sub]
       exact sub_le_iff_le_add'.mpr ((hTm hg (S.add_mem hf habs) hgf).trans (hT f hf |f - g| habs))⟩

/-- An additive operator `T : E → F` is monotone iff `0 ≤ f → 0 ≤ T f`. -/
theorem monotone_iff_map_nonneg_of_add {E F : Type*} [AddCommGroup E] [Preorder E]
    [IsOrderedAddMonoid E] [AddCommGroup F] [Preorder F] [IsOrderedAddMonoid F]
    {T : E → F} (hadd : ∀ f g : E, T (f + g) = T f + T g) :
    Monotone T ↔ ∀ f : E, 0 ≤ f → 0 ≤ T f := by
  have h0 : T 0 = 0 := by have h00 := hadd 0 0; rw [add_zero] at h00; exact add_eq_left.mp h00.symm
  refine ⟨fun hm f hf ↦ h0 ▸ hm hf, fun hp f g hfg ↦ ?_⟩
  have hTg : T g = T f + T (g - f) := by rw [← hadd f (g - f), add_sub_cancel]
  rw [hTg]; exact le_add_of_nonneg_right (hp (g - f) (sub_nonneg.mpr hfg))

/-- Every positively homogeneous operator vanishes at `0`. -/
theorem map_zero_of_isPosHomogeneousOp {E F : Type*} [Zero E] [Zero F] [SMulWithZero ℝ E]
    [SMulWithZero ℝ F] {T : E → F} (hT : IsPosHomogeneousOp T) : T 0 = 0 := by
  simpa using hT 0 0 le_rfl

/-- Every operator positively homogeneous on `S` containing `0` vanishes at `0`. -/
theorem map_zero_of_isPosHomogeneousOpOn {E F : Type*} [Zero E] [Zero F] [SMulWithZero ℝ E]
    [SMulWithZero ℝ F] {T : E → F} {S : Set E} (hT : IsPosHomogeneousOpOn T S) (h0 : (0 : E) ∈ S) :
    T 0 = 0 := by simpa using hT 0 0 h0 le_rfl

/-- Every sublinear operator on real vector spaces is convex on `Set.univ`. -/
theorem convex_of_isSublinearOp {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [PartialOrder F] [Module ℝ F]
    {T : E → F} (hT : IsSublinearOp T) : ConvexOn ℝ Set.univ T :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦
    (hT.1 (a • x) (b • y)).trans_eq (by rw [hT.2 a x ha, hT.2 b y hb])⟩

/-- A convex operator `T : E → F` on `Set.univ` is sublinear iff it is positively homogeneous. -/
theorem isSublinearOp_iff_posHom_of_convex {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [PartialOrder F] [Module ℝ F] [PosSMulMono ℝ F]
    {T : E → F} (hconv : ConvexOn ℝ Set.univ T) : IsSublinearOp T ↔ IsPosHomogeneousOp T := by
  refine ⟨IsSublinearOp.posHomogeneous, fun hhom ↦ ⟨fun x y ↦ ?_, hhom⟩⟩
  have hmid := hconv.2 (mem_univ x) (mem_univ y) (by positivity : (0 : ℝ) ≤ 1 / 2)
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hscale : (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = x + y := by
    rw [smul_add, smul_smul, smul_smul]; norm_num
  calc T (x + y) = (2 : ℝ) • T ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
        rw [← hscale, hhom 2 _ zero_le_two]
    _ ≤ (2 : ℝ) • ((1 / 2 : ℝ) • T x + (1 / 2 : ℝ) • T y) :=
        smul_le_smul_of_nonneg_left hmid zero_le_two
    _ = T x + T y := by rw [smul_add, smul_smul, smul_smul]; norm_num

/-- Pointwise supremum `fun f ↦ S f ⊔ T f` preserves sublinearity. -/
theorem isSublinearOp_sup {E F : Type*} [Add E] [AddCommMonoid F] [Lattice F]
    [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F] [SMul ℝ E]
    {S T : E → F} (hS : IsSublinearOp S) (hT : IsSublinearOp T) :
    IsSublinearOp (fun f ↦ S f ⊔ T f) := by
  refine ⟨fun f g ↦ sup_le ((hS.1 f g).trans (add_le_add le_sup_left le_sup_left))
      ((hT.1 f g).trans (add_le_add le_sup_right le_sup_right)), fun a f ha ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [hS.2 0 f le_rfl, hT.2 0 f le_rfl]
  · dsimp only; rw [hS.2 a f ha, hT.2 a f ha]
    refine le_antisymm (sup_le (smul_le_smul_of_nonneg_left le_sup_left ha)
      (smul_le_smul_of_nonneg_left le_sup_right ha)) ?_
    have hsm : ∀ x y : F, x ≤ y → a⁻¹ • x ≤ a⁻¹ • y := fun _ _ h ↦
      smul_le_smul_of_nonneg_left h (inv_nonneg.mpr ha)
    have hle : S f ⊔ T f ≤ a⁻¹ • (a • S f ⊔ a • T f) := sup_le
      (by simpa [inv_smul_smul₀ ha_pos.ne'] using hsm _ _ (le_sup_left : a • S f ≤ _))
      (by simpa [inv_smul_smul₀ ha_pos.ne'] using hsm _ _ (le_sup_right : a • T f ≤ _))
    simpa [smul_inv_smul₀ ha_pos.ne'] using smul_le_smul_of_nonneg_left hle ha

/-- Pointwise supremum `fun f ↦ S f ⊔ T f` preserves monotonicity. -/
theorem monotone_sup {E F : Type*} [Preorder E] [SemilatticeSup F] {S T : E → F}
    (hS : Monotone S) (hT : Monotone T) : Monotone (fun f ↦ S f ⊔ T f) :=
  fun _ _ hfg ↦ sup_le_sup (hS hfg) (hT hfg)

/-- Pointwise supremum `fun f ↦ S f ⊔ T f` preserves translatability when `S u = T u`. -/
theorem isTranslatableOp_sup {E F : Type*} [Add E] [AddCommGroup F] [SemilatticeSup F]
    [IsOrderedAddMonoid F] [SMul ℝ E] [SMul ℝ F] {u : E} {S T : E → F}
    (hS : IsTranslatableOp u S) (hT : IsTranslatableOp u T) (hu : S u = T u) :
    IsTranslatableOp u (fun f ↦ S f ⊔ T f) := fun f α hα ↦ by
  dsimp only; rw [hS f α hα, hT f α hα, hu, sup_idem]
  refine le_antisymm (sup_le (add_le_add_left (le_sup_left : S f ≤ S f ⊔ T f) _)
    (add_le_add_left (le_sup_right : T f ≤ S f ⊔ T f) _)) ?_
  rw [← le_sub_iff_add_le]
  exact sup_le (le_sub_iff_add_le.mpr le_sup_left) (le_sub_iff_add_le.mpr le_sup_right)

/-- Pointwise supremum `fun f ↦ S f ⊔ T f` preserves weak nonlinearity when `S u = T u`. -/
theorem isWeaklyNonlinearOp_sup {E F : Type*} [Add E] [Preorder E] [AddCommGroup F] [Lattice F]
    [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F] [SMul ℝ E] {u : E} {S T : E → F}
    (hS : IsWeaklyNonlinearOp u S) (hT : IsWeaklyNonlinearOp u T) (hu : S u = T u) :
    IsWeaklyNonlinearOp u (fun f ↦ S f ⊔ T f) :=
  ⟨isSublinearOp_sup hS.sublinear hT.sublinear, monotone_sup hS.monotone hT.monotone,
    isTranslatableOp_sup hS.translatable hT.translatable hu⟩

/-- Composition `S ∘ T` preserves sublinearity when `S` is monotone. -/
theorem isSublinearOp_comp {E F G : Type*} [Add E] [Add F] [Preorder F] [Add G] [Preorder G]
    [SMul ℝ E] [SMul ℝ F] [SMul ℝ G] {S : F → G} {T : E → F}
    (hS : IsSublinearOp S) (hSm : Monotone S) (hT : IsSublinearOp T) : IsSublinearOp (S ∘ T) :=
  ⟨fun f g ↦ (hSm (hT.1 f g)).trans (hS.1 (T f) (T g)),
    fun a f ha ↦ by simp only [Function.comp_apply, hT.2 a f ha, hS.2 a (T f) ha]⟩

/-- Composition `S ∘ T` preserves weak nonlinearity when `T uE = uF`. -/
theorem isWeaklyNonlinearOp_comp {E F G : Type*} [Add E] [Preorder E] [Add F] [Preorder F]
    [Add G] [Preorder G] [SMul ℝ E] [SMul ℝ F] [SMul ℝ G] {uE : E} {uF : F}
    {S : F → G} {T : E → F} (hS : IsWeaklyNonlinearOp uF S) (hT : IsWeaklyNonlinearOp uE T)
    (hu : T uE = uF) : IsWeaklyNonlinearOp uE (S ∘ T) :=
  ⟨isSublinearOp_comp hS.sublinear hS.monotone hT.sublinear, hS.monotone.comp hT.monotone,
    fun f α hα ↦ by simp only [Function.comp_apply, hT.2.2 f α hα, hu, hS.2.2 (T f) α hα]⟩

end AlgebraicProperties

end Function

/-! ### 3. Operator Norms, Hölder's Inequality, and Lattice Closure on Function Spaces -/

section HolderHelper

private lemma holder_young_pointwise {X : Type*} {p q : ℝ} (hpq : p.HolderConjugate q)
    (f g : X → ℝ) {A B ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 < ε) :
    let K : ℝ := (A + ε) ^ (1 / p) * (B + ε) ^ (1 / q)
    let c₁ : ℝ := K / (p * (A + ε))
    let c₂ : ℝ := K / (q * (B + ε))
    0 ≤ c₁ ∧ 0 ≤ c₂ ∧ (∀ t : X, |f t * g t| ≤ c₁ * |f t| ^ p + c₂ * |g t| ^ q) ∧
      c₁ * A + c₂ * B ≤ (A + ε) ^ (1 / p) * (B + ε) ^ (1 / q) := by
  intro K c₁ c₂
  have hA' := add_pos_of_nonneg_of_pos hA hε; have hB' := add_pos_of_nonneg_of_pos hB hε
  have hAp := Real.rpow_pos_of_pos hA' (1 / p); have hBq := Real.rpow_pos_of_pos hB' (1 / q)
  have hK := mul_pos hAp hBq
  refine ⟨div_nonneg hK.le (mul_nonneg hpq.nonneg hA'.le),
    div_nonneg hK.le (mul_nonneg hpq.symm.nonneg hB'.le), fun t ↦ ?_, ?_⟩
  · have hy := Real.young_inequality_of_nonneg (div_nonneg (abs_nonneg (f t)) hAp.le)
      (div_nonneg (abs_nonneg (g t)) hBq.le) hpq
    rw [Real.div_rpow (abs_nonneg _) hAp.le, ← Real.rpow_mul hA'.le,
      one_div_mul_cancel hpq.ne_zero, Real.rpow_one, Real.div_rpow (abs_nonneg _) hBq.le,
      ← Real.rpow_mul hB'.le, one_div_mul_cancel hpq.symm.ne_zero, Real.rpow_one] at hy
    have hmul := mul_le_mul_of_nonneg_left hy hK.le
    have hlhs : K * ((|f t| / (A + ε) ^ (1 / p)) * (|g t| / (B + ε) ^ (1 / q))) = |f t * g t| := by
      rw [abs_mul]; dsimp [K]; field_simp [hAp.ne', hBq.ne']
    have hrhs : K * (|f t| ^ p / (A + ε) / p + |g t| ^ q / (B + ε) / q) =
        c₁ * |f t| ^ p + c₂ * |g t| ^ q := by dsimp [c₁, c₂]; field_simp
    linarith
  · have hsum : A / (p * (A + ε)) + B / (q * (B + ε)) ≤ 1 := by
      have h1 : A / (p * (A + ε)) ≤ 1 / p := by
        rw [div_le_div_iff₀ (mul_pos hpq.pos hA') hpq.pos]; nlinarith [hpq.pos]
      have h2 : B / (q * (B + ε)) ≤ 1 / q := by
        rw [div_le_div_iff₀ (mul_pos hpq.symm.pos hB') hpq.symm.pos]; nlinarith [hpq.symm.pos]
      linarith [hpq.one_div_add_one_div]
    calc c₁ * A + c₂ * B = K * (A / (p * (A + ε)) + B / (q * (B + ε))) := by dsimp [c₁, c₂]; ring
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left hsum hK.le
      _ = (A + ε) ^ (1 / p) * (B + ε) ^ (1 / q) := mul_one K

private lemma rpow_le_of_holder_eps {A B p q S : ℝ} (hpq : p.HolderConjugate q)
    (hbound : ∀ ε > 0, S ≤ (A + ε) ^ (1 / p) * (B + ε) ^ (1 / q)) :
    S ≤ A ^ (1 / p) * B ^ (1 / q) := by
  have hcont : Continuous fun ε : ℝ ↦ (A + ε) ^ (1 / p) * (B + ε) ^ (1 / q) :=
    ((continuous_const.add continuous_id).rpow_const (fun _ ↦ Or.inr hpq.one_div_nonneg)).mul
      ((continuous_const.add continuous_id).rpow_const (fun _ ↦ Or.inr hpq.symm.one_div_nonneg))
  have htend : Tendsto (fun ε : ℝ ↦ (A + ε) ^ (1 / p) * (B + ε) ^ (1 / q)) (𝓝[>] 0)
      (𝓝 (A ^ (1 / p) * B ^ (1 / q))) := by
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ hbound ε hε)

private lemma apply_nonneg_of_nonneg {E F : Type*} [Zero E] [Preorder E] [SMulWithZero ℝ E]
    [Zero F] [Preorder F] [SMulWithZero ℝ F] {T : E → F}
    (hTh : Function.IsPosHomogeneousOp T) (hTm : Monotone T) (f : E) (hf : 0 ≤ f) : 0 ≤ T f := by
  simpa [Function.map_zero_of_isPosHomogeneousOp hTh] using hTm hf

end HolderHelper

namespace BoundedContinuousFunction

section OperatorNorm

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every monotone sublinear operator `T : (X →ᵇ ℝ) → (Y →ᵇ ℝ)` is Lipschitz with constant
`‖T 1‖`. -/
theorem norm_apply_sub_apply_le {T : (X →ᵇ ℝ) → (Y →ᵇ ℝ)} (hT : Function.IsSublinearOp T)
    (hTm : Monotone T) (f g : X →ᵇ ℝ) : ‖T f - T g‖ ≤ ‖T 1‖ * ‖f - g‖ := by
  have habs : |f - g| ≤ ‖f - g‖ • (1 : X →ᵇ ℝ) := fun x ↦ by
    change |f x - g x| ≤ ‖f - g‖ * 1
    rw [mul_one, ← Real.norm_eq_abs]; exact (f - g).norm_coe_le_norm x
  have hle := (Function.abs_sub_le_apply_abs hT.1 hTm f g).trans
    ((hTm habs).trans_eq (hT.2 ‖f - g‖ 1 (norm_nonneg _)))
  rw [norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))]; intro y; rw [Real.norm_eq_abs]
  calc |T f y - T g y| ≤ ‖f - g‖ * T 1 y := by simpa [coe_abs, FunLike.coe_smul] using hle y
    _ ≤ ‖f - g‖ * |T 1 y| := mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)
    _ ≤ ‖f - g‖ * ‖T 1‖ := mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using (T 1).norm_coe_le_norm y) (norm_nonneg _)
    _ = ‖T 1‖ * ‖f - g‖ := mul_comm _ _

/-- Every monotone sublinear operator `T : (X →ᵇ ℝ) → (Y →ᵇ ℝ)` satisfies
`LipschitzWith ‖T 1‖₊ T`. -/
theorem lipschitzWith_of_monotone_of_isSublinearOp {T : (X →ᵇ ℝ) → (Y →ᵇ ℝ)}
    (hT : Function.IsSublinearOp T) (hTm : Monotone T) : LipschitzWith ‖T 1‖₊ T :=
  LipschitzWith.of_dist_le_mul fun f g ↦ by
    simpa only [dist_eq_norm, coe_nnNorm] using norm_apply_sub_apply_le hT hTm f g

/-- Boundedness of a monotone sublinear operator on `X →ᵇ ℝ`: `‖T f‖ ≤ ‖T 1‖ * ‖f‖`. -/
theorem norm_apply_le_norm_one_mul {T : (X →ᵇ ℝ) → (Y →ᵇ ℝ)} (hT : Function.IsSublinearOp T)
    (hTm : Monotone T) (f : X →ᵇ ℝ) : ‖T f‖ ≤ ‖T 1‖ * ‖f‖ := by
  simpa [Function.map_zero_of_isPosHomogeneousOp hT.2] using norm_apply_sub_apply_le hT hTm f 0

/-- Exact operator norm of a monotone sublinear operator `T : (X →ᵇ ℝ) → (Y →ᵇ ℝ)`. -/
theorem sSup_range_norm_eq_norm_one {T : (X →ᵇ ℝ) → (Y →ᵇ ℝ)} (hT : Function.IsSublinearOp T)
    (hTm : Monotone T) : sSup {r : ℝ | ∃ f : X →ᵇ ℝ, ‖f‖ ≤ 1 ∧ r = ‖T f‖} = ‖T 1‖ := by
  have h1 : ‖(1 : X →ᵇ ℝ)‖ ≤ 1 := (norm_le zero_le_one).mpr fun x ↦ by simp
  refine le_antisymm (Real.sSup_le ?_ (norm_nonneg _)) (le_csSup ⟨‖T 1‖, ?_⟩ ⟨1, h1, rfl⟩) <;>
    · rintro _ ⟨f, hf, rfl⟩
      exact (norm_apply_le_norm_one_mul hT hTm f).trans
        (by simpa using mul_le_mul_of_nonneg_left hf (norm_nonneg (T 1)))

/-- When `T : (X →ᵇ ℝ) → (Y →ᵇ ℝ)` is unital, monotone, sublinear, and `Y` is nonempty, its
operator norm is `1`. -/
theorem sSup_range_norm_eq_one [Nonempty Y] {T : (X →ᵇ ℝ) → (Y →ᵇ ℝ)}
    (hT : Function.IsSublinearOp T) (hTm : Monotone T) (h1 : T 1 = 1) :
    sSup {r : ℝ | ∃ f : X →ᵇ ℝ, ‖f‖ ≤ 1 ∧ r = ‖T f‖} = 1 := by
  rw [sSup_range_norm_eq_norm_one hT hTm, h1, norm_one]

/-- Pointwise `|f t| ^ p` as a bounded continuous function for `0 ≤ p`. -/
noncomputable def absRpow (f : X →ᵇ ℝ) {p : ℝ} (hp : 0 ≤ p) : X →ᵇ ℝ :=
  ofNormedAddCommGroup (fun t ↦ |f t| ^ p)
    ((continuous_abs.comp f.continuous).rpow_const fun _ ↦ Or.inr hp) (‖f‖ ^ p) fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
      exact Real.rpow_le_rpow (abs_nonneg _)
        (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm t) hp
@[simp, grind =] theorem absRpow_apply (f : X →ᵇ ℝ) {p : ℝ} (hp : 0 ≤ p) (t : X) :
    f.absRpow hp t = |f t| ^ p := rfl

/-- Hölder's inequality for monotone sublinear operators on bounded continuous functions. -/
theorem apply_abs_mul_le_rpow_mul_rpow {T : (X →ᵇ ℝ) → (Y →ᵇ ℝ)}
    (hT : Function.IsSublinearOp T) (hTm : Monotone T) {p q : ℝ} (hpq : p.HolderConjugate q)
    (f g : X →ᵇ ℝ) (y : Y) :
    T |f * g| y ≤ (T (f.absRpow hpq.nonneg) y) ^ (1 / p) *
      (T (g.absRpow hpq.symm.nonneg) y) ^ (1 / q) := by
  have hfp0 : 0 ≤ T (f.absRpow hpq.nonneg) y :=
    apply_nonneg_of_nonneg hT.2 hTm (f.absRpow hpq.nonneg)
      (fun t ↦ Real.rpow_nonneg (abs_nonneg (f t)) p) y
  have hgq0 : 0 ≤ T (g.absRpow hpq.symm.nonneg) y :=
    apply_nonneg_of_nonneg hT.2 hTm (g.absRpow hpq.symm.nonneg)
      (fun t ↦ Real.rpow_nonneg (abs_nonneg (g t)) q) y
  refine rpow_le_of_holder_eps hpq fun ε hε ↦ ?_
  obtain ⟨hc₁, hc₂, hpt, hsum⟩ := holder_young_pointwise hpq f g hfp0 hgq0 hε
  let K : ℝ := (T (f.absRpow hpq.nonneg) y + ε) ^ (1 / p) *
    (T (g.absRpow hpq.symm.nonneg) y + ε) ^ (1 / q)
  have hle : |f * g| ≤ (K / (p * (T (f.absRpow hpq.nonneg) y + ε))) • f.absRpow hpq.nonneg +
      (K / (q * (T (g.absRpow hpq.symm.nonneg) y + ε))) • g.absRpow hpq.symm.nonneg :=
    fun t ↦ by simpa [K, coe_abs] using hpt t
  have hTle := (hTm hle).trans (hT.1 _ _); rw [hT.2 _ _ hc₁, hT.2 _ _ hc₂] at hTle
  exact (hTle y).trans (by simpa [K] using hsum)

/-- Pointwise supremum preserves weak nonlinearity on `X →ᵇ ℝ` when `S 1 = T 1`. -/
theorem isWeaklyNonlinearOp_sup {E : Type*} [TopologicalSpace E]
    {S T : (X →ᵇ ℝ) → (E →ᵇ ℝ)} (hS : Function.IsWeaklyNonlinearOp 1 S)
    (hT : Function.IsWeaklyNonlinearOp 1 T) (h1 : S 1 = T 1) :
    Function.IsWeaklyNonlinearOp 1 (fun f ↦ S f ⊔ T f) :=
  ⟨⟨fun f g ↦ sup_le ((hS.1.1 f g).trans (add_le_add le_sup_left le_sup_left))
      ((hT.1.1 f g).trans (add_le_add le_sup_right le_sup_right)),
    fun a f ha ↦ by ext y; simp [hS.1.2 a f ha, hT.1.2 a f ha, smul_eq_mul,
      mul_max_of_nonneg _ _ ha]⟩,
    Function.monotone_sup hS.monotone hT.monotone,
    Function.isTranslatableOp_sup hS.translatable hT.translatable h1⟩

end OperatorNorm

end BoundedContinuousFunction

/-! ### 4. Hölder's Inequality, Separating Functions, and Compact Korovkin Theorems -/

namespace ContinuousMap

section HolderAndClosure

/-- Pointwise supremum `fun f ↦ S f ⊔ T f` preserves sublinearity on `C(X, ℝ)`. -/
theorem isSublinearOp_sup {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S T : C(X, ℝ) → C(Y, ℝ)} (hS : Function.IsSublinearOp S) (hT : Function.IsSublinearOp T) :
    Function.IsSublinearOp (fun f ↦ S f ⊔ T f) :=
  ⟨fun f g ↦ sup_le ((hS.1 f g).trans (add_le_add le_sup_left le_sup_left))
      ((hT.1 f g).trans (add_le_add le_sup_right le_sup_right)),
    fun a f ha ↦ by ext y; simp [hS.2 a f ha, hT.2 a f ha, smul_eq_mul, mul_max_of_nonneg _ _ ha]⟩

/-- Pointwise supremum `fun f ↦ S f ⊔ T f` preserves weak nonlinearity on `C(X, ℝ)` when
`S 1 = T 1`. -/
theorem isWeaklyNonlinearOp_sup {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S T : C(X, ℝ) → C(Y, ℝ)} (hS : Function.IsWeaklyNonlinearOp 1 S)
    (hT : Function.IsWeaklyNonlinearOp 1 T) (h1 : S 1 = T 1) :
    Function.IsWeaklyNonlinearOp 1 (fun f ↦ S f ⊔ T f) :=
  ⟨isSublinearOp_sup hS.sublinear hT.sublinear, Function.monotone_sup hS.monotone hT.monotone,
    Function.isTranslatableOp_sup hS.translatable hT.translatable h1⟩

/-- Hölder's inequality for monotone sublinear operators on `C(X, ℝ)`. -/
theorem apply_abs_mul_le_rpow_mul_rpow {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {T : C(X, ℝ) → C(Y, ℝ)} (hT : Function.IsSublinearOp T) (hTm : Monotone T)
    {p q : ℝ} (hpq : p.HolderConjugate q) (f g : C(X, ℝ)) :
    T |f * g| ≤
      ⟨fun y ↦
          (T ⟨fun t ↦ |f t| ^ p,
            (continuous_abs.comp f.continuous).rpow_const fun _ ↦ Or.inr hpq.nonneg⟩ y) ^ (1 / p) *
          (T ⟨fun t ↦ |g t| ^ q,
            (continuous_abs.comp g.continuous).rpow_const fun _ ↦ Or.inr hpq.symm.nonneg⟩ y) ^
            (1 / q),
        ((T _).continuous.rpow_const fun _ ↦ Or.inr hpq.one_div_nonneg).mul
          ((T _).continuous.rpow_const fun _ ↦ Or.inr hpq.symm.one_div_nonneg)⟩ := by
  intro y
  let fp : C(X, ℝ) := ⟨fun t ↦ |f t| ^ p,
    (continuous_abs.comp f.continuous).rpow_const fun _ ↦ Or.inr hpq.nonneg⟩
  let gq : C(X, ℝ) := ⟨fun t ↦ |g t| ^ q,
    (continuous_abs.comp g.continuous).rpow_const fun _ ↦ Or.inr hpq.symm.nonneg⟩
  have hfp0 : 0 ≤ T fp y :=
    apply_nonneg_of_nonneg hT.2 hTm fp (fun t ↦ Real.rpow_nonneg (abs_nonneg (f t)) p) y
  have hgq0 : 0 ≤ T gq y :=
    apply_nonneg_of_nonneg hT.2 hTm gq (fun t ↦ Real.rpow_nonneg (abs_nonneg (g t)) q) y
  refine rpow_le_of_holder_eps hpq fun ε hε ↦ ?_
  obtain ⟨hc₁, hc₂, hpt, hsum⟩ := holder_young_pointwise hpq f g hfp0 hgq0 hε
  let K : ℝ := (T fp y + ε) ^ (1 / p) * (T gq y + ε) ^ (1 / q)
  have hle : |f * g| ≤ (K / (p * (T fp y + ε))) • fp + (K / (q * (T gq y + ε))) • gq :=
    fun t ↦ by simpa [K, fp, gq] using hpt t
  have hTle := (hTm hle).trans (hT.1 _ _); rw [hT.2 _ fp hc₁, hT.2 _ gq hc₂] at hTle
  exact (hTle y).trans (by simpa [K] using hsum)

end HolderAndClosure

section SeparatingFunctions

/-- A continuous nonnegative function `γ : X × X → ℝ` is separating if `γ (x, y) = 0 → x = y`. -/
def IsSeparatingFun {X : Type*} [TopologicalSpace X] (γ : X × X → ℝ) : Prop :=
  Continuous γ ∧ (∀ p, 0 ≤ γ p) ∧ (∀ x y, γ (x, y) = 0 → x = y)
@[simp, grind =] theorem isSeparatingFun_iff {X : Type*} [TopologicalSpace X] {γ : X × X → ℝ} :
    IsSeparatingFun γ ↔ Continuous γ ∧ (∀ p, 0 ≤ γ p) ∧ (∀ x y, γ (x, y) = 0 → x = y) := Iff.rfl

/-- The continuous slice `y ↦ γ (x, y)` associated to a continuous `γ : X × X → ℝ`. -/
def separatingSlice {X : Type*} [TopologicalSpace X] (γ : X × X → ℝ) (hγ : Continuous γ)
    (x : X) : C(X, ℝ) := ⟨fun y ↦ γ (x, y), hγ.comp (continuous_const.prodMk continuous_id)⟩
@[simp, grind =] theorem separatingSlice_apply {X : Type*} [TopologicalSpace X] (γ : X × X → ℝ)
    (hγ : Continuous γ) (x y : X) : separatingSlice γ hγ x y = γ (x, y) := rfl

/-- The continuous distance slice `y ↦ dist x y` on a pseudometric space `X`. -/
def distSlice {X : Type*} [PseudoMetricSpace X] (x : X) : C(X, ℝ) :=
  ⟨fun y ↦ dist x y, continuous_const.dist continuous_id⟩
@[simp, grind =] theorem distSlice_apply {X : Type*} [PseudoMetricSpace X] (x y : X) :
    distSlice x y = dist x y := rfl

private lemma exists_le_add_mul_of_isSeparatingFun {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {γ φ : X × X → ℝ} (hγ : IsSeparatingFun γ) (hφ : Continuous φ)
    (hdiag : ∀ x : X, φ (x, x) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : X, φ (x, y) ≤ ε + δ * γ (x, y) := by
  let U : ℕ → Set (X × X) := fun n ↦ {p : X × X | φ p < ε + (n : ℝ) * γ p}
  have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦
    isOpen_lt hφ (continuous_const.add (continuous_const.mul hγ.1))
  have hU_mono : Monotone U := fun m n hmn p hp ↦
    lt_of_lt_of_le hp (add_le_add_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hmn) (hγ.2.1 p)) ε)
  have hU_cover : Set.univ ⊆ ⋃ n : ℕ, U n := fun p _ ↦ by
    rcases eq_or_lt_of_le (hγ.2.1 p) with h0 | hpos
    · have hxy : p.1 = p.2 := hγ.2.2 p.1 p.2 (by simpa using h0.symm)
      refine mem_iUnion.mpr ⟨0, ?_⟩
      change φ (p.1, p.2) < ε + (0 : ℕ) * γ p; rw [hxy, hdiag p.2]; simpa using hε
    · obtain ⟨n, hn⟩ := exists_nat_gt ((φ p - ε) / γ p)
      refine mem_iUnion.mpr ⟨n, ?_⟩
      change φ p < ε + (n : ℝ) * γ p; linarith [(div_lt_iff₀ hpos).mp hn]
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cover
  refine ⟨((t.sup id + 1 : ℕ) : ℝ), by positivity, fun x y ↦ ?_⟩
  obtain ⟨n, hnt, hn⟩ := mem_iUnion₂.mp (ht (mem_univ (x, y)))
  exact (hU_mono ((Finset.le_sup (f := id) hnt).trans (Nat.le_succ _)) hn).le

/-- On compact `X`, `|f x - f y| ≤ ε + δ * γ (x, y)` for some `δ > 0`. -/
theorem IsSeparatingFun.exists_abs_sub_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {γ : X × X → ℝ} (hγ : IsSeparatingFun γ) (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : X, |f x - f y| ≤ ε + δ * γ (x, y) :=
  exists_le_add_mul_of_isSeparatingFun hγ
    (continuous_abs.comp ((f.continuous.comp continuous_fst).sub
      (f.continuous.comp continuous_snd))) (fun x ↦ by simp) hε

/-- On compact pseudometric `X`, `dist x y ≤ ε + δ * γ (x, y)` for some `δ > 0`. -/
theorem IsSeparatingFun.exists_dist_le {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {γ : X × X → ℝ} (hγ : IsSeparatingFun γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : X, dist x y ≤ ε + δ * γ (x, y) :=
  exists_le_add_mul_of_isSeparatingFun hγ continuous_dist (fun x ↦ by simp) hε

/-- A finite point-separating family `g : ι → C(X, ℝ)` induces the separating function
`p ↦ ∑ i ∈ s, (g i p.1 - g i p.2) ^ 2`. -/
theorem IsSeparatingFun.of_finset_sum_sq {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (g : ι → C(X, ℝ)) (hg : ∀ x y : X, (∀ i ∈ s, g i x = g i y) → x = y) :
    IsSeparatingFun (fun p : X × X ↦ ∑ i ∈ s, (g i p.1 - g i p.2) ^ 2) := by
  refine ⟨by fun_prop, fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
    fun x y hxy ↦ hg x y fun i hi ↦ ?_⟩
  have hsq : (g i x - g i y) ^ 2 = 0 :=
    le_antisymm ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (g j x - g j y)) hi).trans_eq hxy)
      (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- On a metric space `X`, `fun p : X × X ↦ dist p.1 p.2 ^ 2` is a separating function. -/
theorem IsSeparatingFun.of_dist_sq {X : Type*} [MetricSpace X] :
    IsSeparatingFun (fun p : X × X ↦ dist p.1 p.2 ^ 2) :=
  ⟨continuous_dist.pow 2, fun _ ↦ sq_nonneg _, fun _ _ h ↦ dist_eq_zero.mp (sq_eq_zero_iff.mp h)⟩

/-- On a metric space `X`, `fun p : X × X ↦ dist p.1 p.2` is a separating function. -/
theorem IsSeparatingFun.of_dist {X : Type*} [MetricSpace X] :
    IsSeparatingFun (fun p : X × X ↦ dist p.1 p.2) :=
  ⟨continuous_dist, fun _ ↦ dist_nonneg, fun _ _ h ↦ dist_eq_zero.mp h⟩

end SeparatingFunctions

section NonlinearKorovkinCompact

private lemma apply_finset_sum_le {E F ι : Type*} [AddCommMonoid E] [AddCommMonoid F]
    [PartialOrder F] [IsOrderedAddMonoid F] {T : E → F} (hadd : Function.IsSubadditiveOp T)
    (h0 : T 0 = 0) (s : Finset ι) (f : ι → E) : T (∑ i ∈ s, f i) ≤ ∑ i ∈ s, T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (hadd _ _).trans (add_le_add le_rfl ih)

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℝ)
    (hu : ∀ i ∈ s, Tendsto (u i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, u i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hu a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

private lemma bddAbove_abs_separatingSlice {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {γ : X × X → ℝ} (hγ : IsSeparatingFun γ) (T : C(X, ℝ) → C(X, ℝ))
    (hT : Function.IsSublinearOp T) (hTm : Monotone T) :
    BddAbove (Set.range fun x : X ↦ |T (separatingSlice γ hγ.1 x) x|) := by
  obtain ⟨M, hM⟩ := (isCompact_range hγ.1).bddAbove
  refine ⟨max 0 M * ‖T 1‖, ?_⟩; rintro _ ⟨x, rfl⟩; dsimp only
  have hdom : separatingSlice γ hγ.1 x ≤ (max 0 M) • (1 : C(X, ℝ)) := fun y ↦ by
    change γ (x, y) ≤ max 0 M * 1; simpa using (hM ⟨(x, y), rfl⟩).trans (le_max_right 0 M)
  have h0 : 0 ≤ T (separatingSlice γ hγ.1 x) x :=
    apply_nonneg_of_nonneg hT.2 hTm (separatingSlice γ hγ.1 x) (fun y ↦ hγ.2.1 (x, y)) x
  have hle : T (separatingSlice γ hγ.1 x) x ≤ max 0 M * T 1 x := by
    have h1 := hTm hdom x; rwa [hT.2 (max 0 M) 1 (le_max_left 0 M)] at h1
  rw [abs_of_nonneg h0]
  exact hle.trans (mul_le_mul_of_nonneg_left ((T 1).apply_le_norm x) (le_max_left 0 M))

private lemma tendsto_of_nonneg_translatable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (T : ℕ → C(X, ℝ) → C(X, ℝ)) (hTt : ∀ n, Function.IsTranslatableOp 1 (T n))
    (h1 : Tendsto (fun n ↦ T n 1) atTop (𝓝 1)) (f : C(X, ℝ))
    (hpos : ∀ g : C(X, ℝ), 0 ≤ g → Tendsto (fun n ↦ T n g) atTop (𝓝 g)) :
    Tendsto (fun n ↦ T n f) atTop (𝓝 f) := by
  let g : C(X, ℝ) := f + ‖f‖ • (1 : C(X, ℝ))
  have hg : 0 ≤ g := fun x ↦ by change 0 ≤ f x + ‖f‖ * 1; linarith [f.neg_norm_le_apply x]
  have hsub := (hpos g hg).sub (h1.const_smul ‖f‖)
  have heq : (fun n ↦ T n g - ‖f‖ • T n 1) = fun n ↦ T n f := by
    ext1 n; dsimp [g]; rw [hTt n f ‖f‖ (norm_nonneg _), add_sub_cancel_right]
  have hlim : g - ‖f‖ • (1 : C(X, ℝ)) = f := by simp [g]
  rwa [heq, hlim] at hsub

private lemma separating_majorant_apply_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {γ : X × X → ℝ} (hγ : IsSeparatingFun γ) (T : C(X, ℝ) → C(X, ℝ))
    (hT : Function.IsSublinearOp T) (hTm : Monotone T) (f g : C(X, ℝ)) (x : X)
    {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (hmaj : |f - g| ≤ a • (1 : C(X, ℝ)) + δ • separatingSlice γ hγ.1 x) :
    T |f - g| x ≤ a * (1 + ‖T 1 - 1‖) +
      δ * sSup (Set.range fun y : X ↦ |T (separatingSlice γ hγ.1 y) y|) := by
  have hle := ((hTm hmaj).trans (hT.1 _ _)) x
  rw [hT.2 a 1 ha, hT.2 δ _ hδ.le] at hle
  have hT1 : T 1 x ≤ 1 + ‖T 1 - 1‖ := by
    linarith [(T 1 - 1).apply_le_norm x, show (T 1 - 1) x = T 1 x - 1 from rfl]
  have hsup := le_csSup (bddAbove_abs_separatingSlice hγ T hT hTm) ⟨x, rfl⟩
  calc T |f - g| x ≤ a * T 1 x + δ * T (separatingSlice γ hγ.1 x) x := by simpa using hle
    _ ≤ a * (1 + ‖T 1 - 1‖) + δ * |T (separatingSlice γ hγ.1 x) x| :=
        add_le_add (mul_le_mul_of_nonneg_left hT1 ha)
          (mul_le_mul_of_nonneg_left (le_abs_self _) hδ.le)
    _ ≤ a * (1 + ‖T 1 - 1‖) +
          δ * sSup (Set.range fun y : X ↦ |T (separatingSlice γ hγ.1 y) y|) := by
        linarith [mul_le_mul_of_nonneg_left hsup hδ.le]

/-- Compact separating-function Korovkin theorem (nonnegative case): for monotone sublinear
operators `T n : C(X, ℝ) → C(X, ℝ)` with `T n 1 → 1` and `sup_x |T n (γ_x)(x)| → 0`, `T n f → f`
uniformly for all `0 ≤ f`. -/
theorem tendsto_of_isSeparatingFun_of_nonneg {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {γ : X × X → ℝ} (hγ : IsSeparatingFun γ) (T : ℕ → C(X, ℝ) → C(X, ℝ))
    (hT : ∀ n, Function.IsSublinearOp (T n)) (hTm : ∀ n, Monotone (T n))
    (h1 : Tendsto (fun n ↦ ‖T n 1 - 1‖) atTop (𝓝 0))
    (hγlim : Tendsto (fun n ↦ sSup (Set.range fun x : X ↦ |T n (separatingSlice γ hγ.1 x) x|))
      atTop (𝓝 0))
    {f : C(X, ℝ)} (hf : 0 ≤ f) : Tendsto (fun n ↦ T n f) atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  by_cases hX : IsEmpty X
  · have hz : ∀ g : C(X, ℝ), ‖g‖ = 0 := fun g ↦
      le_antisymm ((ContinuousMap.norm_le g le_rfl).mpr fun x ↦ hX.elim x) (norm_nonneg g)
    simp [hz]
  · rw [not_isEmpty_iff] at hX; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hγ.exists_abs_sub_le f (by positivity : 0 < ε / 3)
    have hlim : Tendsto (fun n ↦ (‖f‖ + ε / 3) * ‖T n 1 - 1‖ +
        δ * sSup (Set.range fun x : X ↦ |T n (separatingSlice γ hγ.1 x) x|)) atTop (𝓝 0) := by
      simpa using (h1.const_mul (‖f‖ + ε / 3)).add (hγlim.const_mul δ)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 3) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hN_lt : (‖f‖ + ε / 3) * ‖T n 1 - 1‖ +
        δ * sSup (Set.range fun x : X ↦ |T n (separatingSlice γ hγ.1 x) x|) < ε / 3 := by
      have hn' := hN n hn; rw [Real.dist_eq, sub_zero] at hn'; exact (le_abs_self _).trans_lt hn'
    have hnorm : ‖T n f - f‖ ≤ ε / 3 + ((‖f‖ + ε / 3) * ‖T n 1 - 1‖ +
        δ * sSup (Set.range fun x : X ↦ |T n (separatingSlice γ hγ.1 x) x|)) := by
      refine (ContinuousMap.norm_le _ (by
        have hsup0 := Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact abs_nonneg _ :
          ∀ r ∈ Set.range fun x : X ↦ |T n (separatingSlice γ hγ.1 x) x|, 0 ≤ r)
        positivity)).mpr fun x ↦ ?_
      have hpt : |f - f x • (1 : C(X, ℝ))| ≤
          (ε / 3) • (1 : C(X, ℝ)) + δ • separatingSlice γ hγ.1 x := fun y ↦ by
        change |f y - f x * 1| ≤ (ε / 3) * 1 + δ * γ (x, y)
        rw [mul_one, mul_one, abs_sub_comm]; exact hδ x y
      have hsub := Function.abs_sub_le_apply_abs (hT n).1 (hTm n) f (f x • (1 : C(X, ℝ))) x
      rw [(hT n).2 (f x) 1 (hf x)] at hsub
      have hmaj := separating_majorant_apply_le hγ (T n) (hT n) (hTm n) f _ x
        (by positivity) hδ_pos hpt
      have htri : |T n f x - f x| ≤ |f x| * |T n 1 x - 1| + |T n f x - f x * T n 1 x| := by
        rw [show T n f x - f x = f x * (T n 1 x - 1) + (T n f x - f x * T n 1 x) by ring]
        exact (abs_add_le _ _).trans (by rw [abs_mul])
      rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
      have hmul : |f x| * |T n 1 x - 1| ≤ ‖f‖ * ‖T n 1 - 1‖ := mul_le_mul (f.norm_coe_le_norm x)
        ((T n 1 - 1).norm_coe_le_norm x) (abs_nonneg _) (norm_nonneg _)
      have hsub' : |T n f x - f x * T n 1 x| ≤ T n |f - f x • (1 : C(X, ℝ))| x := by
        simpa using hsub
      linarith
    linarith

/-- Compact separating-function Korovkin theorem (weakly nonlinear case): if `T n` are also
translatable along `1`, then `T n f → f` uniformly for every `f : C(X, ℝ)`. -/
theorem tendsto_of_isSeparatingFun {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {γ : X × X → ℝ} (hγ : IsSeparatingFun γ) (T : ℕ → C(X, ℝ) → C(X, ℝ))
    (hT : ∀ n, Function.IsSublinearOp (T n)) (hTm : ∀ n, Monotone (T n))
    (hTt : ∀ n, Function.IsTranslatableOp 1 (T n))
    (h1 : Tendsto (fun n ↦ ‖T n 1 - 1‖) atTop (𝓝 0))
    (hγlim : Tendsto (fun n ↦ sSup (Set.range fun x : X ↦ |T n (separatingSlice γ hγ.1 x) x|))
      atTop (𝓝 0))
    (f : C(X, ℝ)) : Tendsto (fun n ↦ T n f) atTop (𝓝 f) :=
  tendsto_of_nonneg_translatable T hTt (tendsto_iff_norm_sub_tendsto_zero.mpr h1) f
    fun _ hg ↦ tendsto_of_isSeparatingFun_of_nonneg hγ T hT hTm h1 hγlim hg

/-- Uniform convergence on `separatingSlice γ x` and `T n 1 → 1` imply uniform convergence
`sup_x |T n (distSlice x) x| → 0`. -/
theorem tendsto_distSlice_of_tendsto_separatingSlice {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {γ : X × X → ℝ} (hγ : IsSeparatingFun γ) (T : ℕ → C(X, ℝ) → C(X, ℝ))
    (hT : ∀ n, Function.IsSublinearOp (T n)) (hTm : ∀ n, Monotone (T n))
    (h1 : Tendsto (fun n ↦ ‖T n 1 - 1‖) atTop (𝓝 0))
    (hγlim : Tendsto (fun n ↦ sSup (Set.range fun x : X ↦ |T n (separatingSlice γ hγ.1 x) x|))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ sSup (Set.range fun x : X ↦ |T n (distSlice x) x|)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hγ.exists_dist_le (by positivity : 0 < ε / 3)
  have hlim : Tendsto (fun n ↦ (ε / 3) * ‖T n 1 - 1‖ +
      δ * sSup (Set.range fun x : X ↦ |T n (separatingSlice γ hγ.1 x) x|)) atTop (𝓝 0) := by
    simpa using (h1.const_mul (ε / 3)).add (hγlim.const_mul δ)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact abs_nonneg _))]
  have hN_lt : (ε / 3) * ‖T n 1 - 1‖ +
      δ * sSup (Set.range fun x : X ↦ |T n (separatingSlice γ hγ.1 x) x|) < ε / 3 := by
    have hn' := hN n hn; rw [Real.dist_eq, sub_zero] at hn'; exact (le_abs_self _).trans_lt hn'
  have hsup_le : sSup (Set.range fun x : X ↦ |T n (distSlice x) x|) ≤
      ε / 3 + ((ε / 3) * ‖T n 1 - 1‖ +
        δ * sSup (Set.range fun x : X ↦ |T n (separatingSlice γ hγ.1 x) x|)) := by
    refine Real.sSup_le ?_ (by
      have h0 := Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact abs_nonneg _ :
        ∀ r ∈ Set.range fun x : X ↦ |T n (separatingSlice γ hγ.1 x) x|, 0 ≤ r)
      positivity)
    rintro _ ⟨x, rfl⟩; dsimp only
    have h0 : 0 ≤ T n (distSlice x) x :=
      apply_nonneg_of_nonneg (hT n).2 (hTm n) (distSlice x) (fun _ ↦ dist_nonneg) x
    have hmaj : |distSlice x - 0| ≤
        (ε / 3) • (1 : C(X, ℝ)) + δ • separatingSlice γ hγ.1 x := fun y ↦ by
      simpa [abs_of_nonneg dist_nonneg] using hδ x y
    have hle := separating_majorant_apply_le hγ (T n) (hT n) (hTm n) (distSlice x) 0 x
      (by positivity) hδ_pos hmaj
    have heq : |distSlice x - 0| = distSlice x := by ext y; simp [abs_of_nonneg dist_nonneg]
    rw [heq] at hle; rw [abs_of_nonneg h0]; linarith
  linarith

/-- Quantitative Lipschitz Korovkin bound (nonnegative case): for unital monotone sublinear
`T : C(X, ℝ) → C(X, ℝ)` on compact metric `X` and nonnegative `K`-Lipschitz `f`,
`|T f x - f x| ≤ K * sSup (range fun y ↦ √|T (distSlice y ^ 2) y|)`. -/
theorem abs_apply_sub_le_of_lipschitzWith_of_nonneg {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : C(X, ℝ) → C(X, ℝ)} (hT : Function.IsSublinearOp T) (hTm : Monotone T)
    (h1 : T 1 = 1) {K : ℝ≥0} {f : C(X, ℝ)} (hf : LipschitzWith K f) (hf0 : 0 ≤ f) (x : X) :
    |T f x - f x| ≤ (K : ℝ) * sSup (Set.range fun y : X ↦ Real.sqrt |T (distSlice y ^ 2) y|) := by
  have hpt : |f - f x • (1 : C(X, ℝ))| ≤ (K : ℝ) • distSlice x := fun t ↦ by
    change |f t - f x * 1| ≤ (K : ℝ) * dist x t
    rw [mul_one, ← Real.dist_eq, dist_comm x t]; exact hf.dist_le_mul t x
  have hsub : |T f x - f x| ≤ T |f - f x • (1 : C(X, ℝ))| x := by
    have h0 := Function.abs_sub_le_apply_abs hT.1 hTm f (f x • (1 : C(X, ℝ))) x
    rw [hT.2 (f x) 1 (hf0 x), h1] at h0; simpa using h0
  have hK : T |f - f x • (1 : C(X, ℝ))| x ≤ (K : ℝ) * T (distSlice x) x := by
    have h1' : T |f - f x • (1 : C(X, ℝ))| x ≤ ((K : ℝ) • T (distSlice x)) x := by
      have h2 := hTm hpt x; rwa [hT.2 (K : ℝ) (distSlice x) K.2] at h2
    simpa [smul_apply, smul_eq_mul] using h1'
  have hhold := apply_abs_mul_le_rpow_mul_rpow hT hTm (⟨by norm_num, two_pos, two_pos⟩ :
    Real.HolderConjugate (2 : ℝ) 2) (distSlice x) (1 : C(X, ℝ)) x
  have hmul : |distSlice x * (1 : C(X, ℝ))| = distSlice x := by
    ext t; simp [abs_of_nonneg dist_nonneg]
  have hpow2 : (⟨fun t ↦ |distSlice x t| ^ (2 : ℝ),
      (continuous_abs.comp (distSlice x).continuous).rpow_const fun _ ↦ Or.inr (by norm_num)⟩ :
      C(X, ℝ)) = distSlice x ^ 2 := by ext t; simp [abs_of_nonneg dist_nonneg]
  have hone2 : (⟨fun t ↦ |(1 : C(X, ℝ)) t| ^ (2 : ℝ),
      (continuous_abs.comp (1 : C(X, ℝ)).continuous).rpow_const fun _ ↦ Or.inr (by norm_num)⟩ :
      C(X, ℝ)) = 1 := by ext t; simp
  rw [hmul] at hhold; change T (distSlice x) x ≤ _ at hhold; dsimp only at hhold
  rw [hpow2, hone2, h1, one_apply, Real.one_rpow, mul_one, ← Real.sqrt_eq_rpow] at hhold
  have h0sq : 0 ≤ T (distSlice x ^ 2) x :=
    apply_nonneg_of_nonneg hT.2 hTm (distSlice x ^ 2) (fun t ↦ by simp) x
  have hbdd : BddAbove (Set.range fun y : X ↦ Real.sqrt |T (distSlice y ^ 2) y|) := by
    obtain ⟨D, hD⟩ := (isCompact_range ((continuous_dist (α := X)).pow 2)).bddAbove
    refine ⟨Real.sqrt (max 0 D), ?_⟩; rintro _ ⟨y, rfl⟩; dsimp only
    have hdom : distSlice y ^ 2 ≤ (max 0 D) • (1 : C(X, ℝ)) := fun t ↦ by
      change dist y t ^ 2 ≤ max 0 D * 1; simpa using (hD ⟨(y, t), rfl⟩).trans (le_max_right 0 D)
    have h0y : 0 ≤ T (distSlice y ^ 2) y :=
      apply_nonneg_of_nonneg hT.2 hTm (distSlice y ^ 2) (fun t ↦ by simp) y
    have hle : T (distSlice y ^ 2) y ≤ max 0 D := by
      simpa [hT.2 (max 0 D) 1 (le_max_left 0 D), h1] using hTm hdom y
    rw [abs_of_nonneg h0y]; exact Real.sqrt_le_sqrt hle
  rw [← abs_of_nonneg h0sq] at hhold
  exact (hsub.trans hK).trans (mul_le_mul_of_nonneg_left (hhold.trans (le_csSup hbdd ⟨x, rfl⟩)) K.2)

/-- Quantitative Lipschitz Korovkin bound (translatable case): for unital weakly nonlinear
`T : C(X, ℝ) → C(X, ℝ)` on compact metric `X` and any `K`-Lipschitz `f`,
`|T f x - f x| ≤ K * sSup (range fun y ↦ √|T (distSlice y ^ 2) y|)`. -/
theorem abs_apply_sub_le_of_lipschitzWith {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : C(X, ℝ) → C(X, ℝ)} (hT : Function.IsSublinearOp T) (hTm : Monotone T)
    (hTt : Function.IsTranslatableOp 1 T) (h1 : T 1 = 1) {K : ℝ≥0} {f : C(X, ℝ)}
    (hf : LipschitzWith K f) (x : X) :
    |T f x - f x| ≤ (K : ℝ) * sSup (Set.range fun y : X ↦ Real.sqrt |T (distSlice y ^ 2) y|) := by
  let g : C(X, ℝ) := f + ‖f‖ • (1 : C(X, ℝ))
  have hg0 : 0 ≤ g := fun t ↦ by change 0 ≤ f t + ‖f‖ * 1; linarith [f.neg_norm_le_apply t]
  have hglip : LipschitzWith K g := LipschitzWith.of_dist_le_mul fun u v ↦ by
    change dist (f u + ‖f‖ * 1) (f v + ‖f‖ * 1) ≤ K * dist u v
    simpa [dist_add_right] using hf.dist_le_mul u v
  have hres := abs_apply_sub_le_of_lipschitzWith_of_nonneg hT hTm h1 hglip hg0 x
  have heq : T g x - g x = T f x - f x := by
    dsimp [g]; rw [hTt f ‖f‖ (norm_nonneg _), h1]; simp [smul_eq_mul]
  rwa [heq] at hres

/-- Finite point-separating Korovkin theorem (nonnegative case). -/
theorem tendsto_of_pointSeparating_of_nonneg {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    (s : Finset ι) (g : ι → C(X, ℝ)) (hg : ∀ x y : X, (∀ i ∈ s, g i x = g i y) → x = y)
    (T : ℕ → C(X, ℝ) → C(X, ℝ)) (hT : ∀ n, Function.IsSublinearOp (T n))
    (hTm : ∀ n, Monotone (T n)) (h1 : Tendsto (fun n ↦ T n 1) atTop (𝓝 1))
    (hpos : ∀ i ∈ s, Tendsto (fun n ↦ T n (g i)) atTop (𝓝 (g i)))
    (hneg : ∀ i ∈ s, Tendsto (fun n ↦ T n (-g i)) atTop (𝓝 (-g i)))
    (hsq : Tendsto (fun n ↦ T n (∑ i ∈ s, g i ^ 2)) atTop (𝓝 (∑ i ∈ s, g i ^ 2)))
    {f : C(X, ℝ)} (hf : 0 ≤ f) : Tendsto (fun n ↦ T n f) atTop (𝓝 f) := by
  let γ : X × X → ℝ := fun p ↦ ∑ i ∈ s, (g i p.1 - g i p.2) ^ 2
  have hγ : IsSeparatingFun γ := IsSeparatingFun.of_finset_sum_sq s g hg
  rw [tendsto_iff_norm_sub_tendsto_zero] at h1 hsq
  have hpos' : ∀ i ∈ s, Tendsto (fun n ↦ ‖T n (g i) - g i‖) atTop (𝓝 0) := fun i hi ↦
    tendsto_iff_norm_sub_tendsto_zero.mp (hpos i hi)
  have hneg' : ∀ i ∈ s, Tendsto (fun n ↦ ‖T n (-g i) - (-g i)‖) atTop (𝓝 0) := fun i hi ↦
    tendsto_iff_norm_sub_tendsto_zero.mp (hneg i hi)
  refine tendsto_of_isSeparatingFun_of_nonneg hγ T hT hTm h1 ?_ hf
  have hnonneg : ∀ n, 0 ≤ sSup (Set.range fun x : X ↦ |T n (separatingSlice γ hγ.1 x) x|) :=
    fun n ↦ Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact abs_nonneg _)
  have hbound : ∀ n, sSup (Set.range fun x : X ↦ |T n (separatingSlice γ hγ.1 x) x|) ≤
      ‖T n (∑ i ∈ s, g i ^ 2) - ∑ i ∈ s, g i ^ 2‖ +
        2 * ∑ i ∈ s, (2 * ‖g i‖ * ‖T n (g i) - g i‖ + ‖g i‖ * ‖T n (-g i) - (-g i)‖) +
        (∑ i ∈ s, ‖g i‖ ^ 2) * ‖T n 1 - 1‖ := fun n ↦ by
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨x, rfl⟩; dsimp only
    have h0 : 0 ≤ T n (separatingSlice γ hγ.1 x) x :=
      apply_nonneg_of_nonneg (hT n).2 (hTm n) (separatingSlice γ hγ.1 x) (fun y ↦ hγ.2.1 (x, y)) x
    have hdecomp : separatingSlice γ hγ.1 x = (∑ i ∈ s, g i ^ 2) +
        (2 : ℝ) • ∑ i ∈ s, ((‖g i‖ - g i x) • g i + ‖g i‖ • (-g i)) +
        (∑ i ∈ s, g i x ^ 2) • (1 : C(X, ℝ)) := by
      ext y; simp only [separatingSlice_apply, γ, add_apply, sum_apply, smul_apply, pow_apply,
        neg_apply, one_apply, smul_eq_mul, mul_one]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have hTsum : T n (∑ i ∈ s, ((‖g i‖ - g i x) • g i + ‖g i‖ • (-g i))) ≤
        ∑ i ∈ s, ((‖g i‖ - g i x) • T n (g i) + ‖g i‖ • T n (-g i)) := by
      refine (apply_finset_sum_le (hT n).1
        (Function.map_zero_of_isPosHomogeneousOp (hT n).2) s _).trans (Finset.sum_le_sum ?_)
      intro i _; exact ((hT n).1 _ _).trans (add_le_add
        (by rw [(hT n).2 _ _ (sub_nonneg.mpr ((g i).apply_le_norm x))])
        (by rw [(hT n).2 _ _ (norm_nonneg _)]))
    have hTdecomp : T n (separatingSlice γ hγ.1 x) x ≤ T n (∑ i ∈ s, g i ^ 2) x +
        2 * ∑ i ∈ s, ((‖g i‖ - g i x) * T n (g i) x + ‖g i‖ * T n (-g i) x) +
        (∑ i ∈ s, g i x ^ 2) * T n 1 x := by
      rw [hdecomp]
      have h2sum : T n ((2 : ℝ) • ∑ i ∈ s, ((‖g i‖ - g i x) • g i + ‖g i‖ • (-g i))) ≤
          (2 : ℝ) • ∑ i ∈ s, ((‖g i‖ - g i x) • T n (g i) + ‖g i‖ • T n (-g i)) := by
        rw [(hT n).2 2 _ zero_le_two]
        intro y
        simpa [smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left (hTsum y) zero_le_two
      have h3sum : T n ((∑ i ∈ s, g i x ^ 2) • (1 : C(X, ℝ))) ≤ (∑ i ∈ s, g i x ^ 2) • T n 1 :=
        ((hT n).2 _ 1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).le
      have h1' := ((hT n).1 _ _).trans (add_le_add
        (((hT n).1 (∑ i ∈ s, g i ^ 2) _).trans (add_le_add le_rfl h2sum)) h3sum)
      simpa [add_apply, sum_apply, smul_apply, smul_eq_mul] using h1' x
    have hzero_pt : (∑ i ∈ s, g i ^ 2) x +
        2 * ∑ i ∈ s, ((‖g i‖ - g i x) * g i x + ‖g i‖ * (-g i x)) +
        (∑ i ∈ s, g i x ^ 2) * 1 = 0 := by
      have hid := DFunLike.congr_fun hdecomp x
      simpa [separatingSlice_apply, γ, sub_self, zero_pow two_ne_zero] using hid.symm
    rw [abs_of_nonneg h0]
    have hdiff : T n (separatingSlice γ hγ.1 x) x ≤
        (T n (∑ i ∈ s, g i ^ 2) x - (∑ i ∈ s, g i ^ 2) x) +
        2 * ∑ i ∈ s, ((‖g i‖ - g i x) * (T n (g i) x - g i x) +
          ‖g i‖ * (T n (-g i) x - (-g i) x)) + (∑ i ∈ s, g i x ^ 2) * (T n 1 x - 1) := by
      have hsub := sub_le_sub_right hTdecomp 0; conv_rhs at hsub => rw [← hzero_pt]
      linarith [show (∑ i ∈ s, ((‖g i‖ - g i x) * T n (g i) x + ‖g i‖ * T n (-g i) x) -
          ∑ i ∈ s, ((‖g i‖ - g i x) * g i x + ‖g i‖ * (-g i x))) =
          ∑ i ∈ s, ((‖g i‖ - g i x) * (T n (g i) x - g i x) +
            ‖g i‖ * (T n (-g i) x - (-g i) x)) by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp; ring]
    have hlast : (∑ i ∈ s, g i x ^ 2) * (T n 1 x - 1) ≤ (∑ i ∈ s, ‖g i‖ ^ 2) * ‖T n 1 - 1‖ :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((T n 1 - 1).norm_coe_le_norm x))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((g i).norm_coe_le_norm x) 2)
          (norm_nonneg _))
    refine hdiff.trans (add_le_add (add_le_add
      ((le_abs_self _).trans ((T n (∑ i ∈ s, g i ^ 2) - ∑ i ∈ s, g i ^ 2).norm_coe_le_norm x))
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ add_le_add
        ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((T n (g i) - g i).norm_coe_le_norm x))
          (sub_nonneg.mpr ((g i).apply_le_norm x))).trans (mul_le_mul_of_nonneg_right
            (by linarith [(g i).neg_norm_le_apply x]) (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
          ((T n (-g i) - (-g i)).norm_coe_le_norm x)) (norm_nonneg _))) zero_le_two)) hlast)
  refine squeeze_zero hnonneg hbound ?_
  have hsum_lim : Tendsto (fun n ↦ ∑ i ∈ s, (2 * ‖g i‖ * ‖T n (g i) - g i‖ +
      ‖g i‖ * ‖T n (-g i) - (-g i)‖)) atTop (𝓝 0) :=
    tendsto_finset_sum_zero s _ fun i hi ↦ by
      simpa using ((hpos' i hi).const_mul (2 * ‖g i‖)).add ((hneg' i hi).const_mul ‖g i‖)
  simpa using (hsq.add (hsum_lim.const_mul 2)).add (h1.const_mul (∑ i ∈ s, ‖g i‖ ^ 2))

/-- Finite point-separating Korovkin theorem (translatable case). -/
theorem tendsto_of_pointSeparating {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    (s : Finset ι) (g : ι → C(X, ℝ)) (hg : ∀ x y : X, (∀ i ∈ s, g i x = g i y) → x = y)
    (T : ℕ → C(X, ℝ) → C(X, ℝ)) (hT : ∀ n, Function.IsSublinearOp (T n))
    (hTm : ∀ n, Monotone (T n)) (hTt : ∀ n, Function.IsTranslatableOp 1 (T n))
    (h1 : Tendsto (fun n ↦ T n 1) atTop (𝓝 1))
    (hpos : ∀ i ∈ s, Tendsto (fun n ↦ T n (g i)) atTop (𝓝 (g i)))
    (hneg : ∀ i ∈ s, Tendsto (fun n ↦ T n (-g i)) atTop (𝓝 (-g i)))
    (hsq : Tendsto (fun n ↦ T n (∑ i ∈ s, g i ^ 2)) atTop (𝓝 (∑ i ∈ s, g i ^ 2)))
    (f : C(X, ℝ)) : Tendsto (fun n ↦ T n f) atTop (𝓝 f) :=
  tendsto_of_nonneg_translatable T hTt h1 f fun _ hg' ↦
    tendsto_of_pointSeparating_of_nonneg s g hg T hT hTm h1 hpos hneg hsq hg'

/-- Canonical `k`-th coordinate projection on a subset `X ⊆ EuclideanSpace ℝ (Fin N)`. -/
def coordProj {N : ℕ} (X : Set (EuclideanSpace ℝ (Fin N))) (k : Fin N) : C(X, ℝ) :=
  ⟨fun x ↦ x.1 k, (PiLp.continuous_apply 2 _ k).comp continuous_subtype_val⟩
@[simp, grind =] theorem coordProj_apply {N : ℕ} (X : Set (EuclideanSpace ℝ (Fin N)))
    (k : Fin N) (x : X) : coordProj X k x = x.1 k := rfl

/-- Euclidean nonlinear Korovkin theorem (nonnegative case) on compact
`X : Set (EuclideanSpace ℝ (Fin N))`. -/
theorem tendsto_of_korovkin_euclidean_of_nonneg {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))}
    [CompactSpace X] (T : ℕ → C(X, ℝ) → C(X, ℝ))
    (hT : ∀ n, Function.IsSublinearOp (T n)) (hTm : ∀ n, Monotone (T n))
    (h1 : Tendsto (fun n ↦ T n 1) atTop (𝓝 1))
    (hpos : ∀ k : Fin N, Tendsto (fun n ↦ T n (coordProj X k)) atTop (𝓝 (coordProj X k)))
    (hneg : ∀ k : Fin N, Tendsto (fun n ↦ T n (-coordProj X k)) atTop (𝓝 (-coordProj X k)))
    (hsq : Tendsto (fun n ↦ T n (∑ k : Fin N, coordProj X k ^ 2)) atTop
      (𝓝 (∑ k : Fin N, coordProj X k ^ 2)))
    {f : C(X, ℝ)} (hf : 0 ≤ f) : Tendsto (fun n ↦ T n f) atTop (𝓝 f) :=
  tendsto_of_pointSeparating_of_nonneg Finset.univ (coordProj X)
    (fun _ _ hxy ↦ Subtype.ext (PiLp.ext fun k ↦ hxy k (Finset.mem_univ k)))
    T hT hTm h1 (fun k _ ↦ hpos k) (fun k _ ↦ hneg k) hsq hf

/-- Euclidean nonlinear Korovkin theorem (weakly nonlinear case) on compact
`X : Set (EuclideanSpace ℝ (Fin N))`. -/
theorem tendsto_of_korovkin_euclidean {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))}
    [CompactSpace X] (T : ℕ → C(X, ℝ) → C(X, ℝ))
    (hT : ∀ n, Function.IsSublinearOp (T n)) (hTm : ∀ n, Monotone (T n))
    (hTt : ∀ n, Function.IsTranslatableOp 1 (T n))
    (h1 : Tendsto (fun n ↦ T n 1) atTop (𝓝 1))
    (hpos : ∀ k : Fin N, Tendsto (fun n ↦ T n (coordProj X k)) atTop (𝓝 (coordProj X k)))
    (hneg : ∀ k : Fin N, Tendsto (fun n ↦ T n (-coordProj X k)) atTop (𝓝 (-coordProj X k)))
    (hsq : Tendsto (fun n ↦ T n (∑ k : Fin N, coordProj X k ^ 2)) atTop
      (𝓝 (∑ k : Fin N, coordProj X k ^ 2)))
    (f : C(X, ℝ)) : Tendsto (fun n ↦ T n f) atTop (𝓝 f) :=
  tendsto_of_pointSeparating Finset.univ (coordProj X)
    (fun _ _ hxy ↦ Subtype.ext (PiLp.ext fun k ↦ hxy k (Finset.mem_univ k)))
    T hT hTm hTt h1 (fun k _ ↦ hpos k) (fun k _ ↦ hneg k) hsq f

end NonlinearKorovkinCompact

end ContinuousMap

/-! ### 5. Altomare Locally Compact Metric Extension -/

namespace Metric

/-- **Altomare's compactness lemma**: on locally compact pseudometric `X`, compact `K`, and `ε > 0`,
there exist `ε' ∈ (0, ε)` and compact `Kε` containing `ball x ε'` for every `x ∈ K`. -/
theorem exists_isCompact_superset_ball {X : Type*} [PseudoMetricSpace X] [LocallyCompactSpace X]
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' ∈ Set.Ioo 0 ε, ∃ Kε : Set X, IsCompact Kε ∧ ∀ x ∈ K, Metric.ball x ε' ⊆ Kε := by
  have hnbhd : ∀ x : X, ∃ r > 0, ∃ C : Set X, IsCompact C ∧ Metric.ball x (2 * r) ⊆ C :=
    fun x ↦ by
      obtain ⟨C, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds x
      obtain ⟨s, hs_pos, hs⟩ := Metric.mem_nhds_iff.mp hC_nhds
      exact ⟨s / 2, half_pos hs_pos, C, hC_comp,
        by simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hs⟩
  choose r hr_pos C hC_comp hC_ball using hnbhd
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : X ↦ Metric.ball x (r x))
    (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr_pos x)⟩)
  by_cases hte : t.Nonempty
  · let ε' : ℝ := min (ε / 2) (t.inf' hte r)
    have hε'_pos : 0 < ε' := lt_min (half_pos hε) ((Finset.lt_inf'_iff hte).mpr fun x _ ↦ hr_pos x)
    refine ⟨ε', ⟨hε'_pos, (min_le_left _ _).trans_lt (half_lt_self hε)⟩, ⋃ x ∈ t, C x,
      t.isCompact_biUnion fun x _ ↦ hC_comp x, fun y hy z hz ↦ ?_⟩
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.mp (ht hy)
    have hε'_rx : ε' ≤ r x := (min_le_right _ _).trans (Finset.inf'_le r hxt)
    exact mem_biUnion hxt (hC_ball x ((dist_triangle z y x).trans_lt
      (by linarith [Metric.mem_ball.mp hz, Metric.mem_ball.mp hyx])))
  · rw [Finset.not_nonempty_iff_eq_empty] at hte; subst hte
    have hK_emp : K = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by simpa using ht hy
    refine ⟨ε / 2, ⟨half_pos hε, half_lt_self hε⟩, ∅, isCompact_empty, fun y hy ↦ ?_⟩
    rw [hK_emp] at hy; exact False.elim hy

end Metric

namespace Function

/-- Altomare locally compact nonlinear Korovkin theorem (nonnegative case): on a sublattice
`E : Submodule ℝ (X → ℝ)`. -/
theorem tendstoOn_compact_of_sublattice_of_nonneg {X : Type*} [PseudoMetricSpace X]
    [LocallyCompactSpace X] (E : Submodule ℝ (X → ℝ)) (hElat : IsSublattice (E : Set (X → ℝ)))
    (h1E : (1 : X → ℝ) ∈ E) {p : ℝ} (hp : 0 < p) (hdE : ∀ x : X, (fun y ↦ dist x y ^ p) ∈ E)
    (T : ℕ → (X → ℝ) → (X → ℝ)) (hT : ∀ n, IsSublinearOpOn (T n) (E : Set (X → ℝ)))
    (hTm : ∀ n, MonotoneOn (T n) (E : Set (X → ℝ))) {K : Set X} (hK : IsCompact K)
    (h1 : TendstoUniformlyOn (fun n ↦ T n 1) 1 atTop K)
    (hdist : TendstoUniformlyOn (fun n x ↦ T n (fun y ↦ dist x y ^ p) x) 0 atTop K)
    {f : X →ᵇ ℝ} (hfE : (f : X → ℝ) ∈ E) (hf0 : 0 ≤ f) :
    TendstoUniformlyOn (fun n ↦ T n (f : X → ℝ)) (f : X → ℝ) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at h1 hdist ⊢; intro ε hε
  obtain ⟨ε', ⟨hε'_pos, _⟩, Kε, hKε, hball⟩ :=
    Metric.exists_isCompact_superset_ball hK (by positivity : 0 < ε / 3)
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hKε.uniformContinuousOn_of_continuous f.continuous.continuousOn) (ε / 3) (by positivity)
  let δ : ℝ := min (ε' / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε'_pos) (half_pos hδ₀)
  have hδ_lt_ε' : δ < ε' := (min_le_left _ _).trans_lt (half_lt_self hε'_pos)
  have hδ_lt_δ₀ : δ < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀)
  have h_pt : ∀ x ∈ K, ∀ y : X,
      |f y - f x| ≤ (2 * ‖f‖ / δ ^ p) * dist x y ^ p + ε / 3 := fun x hx y ↦ by
    by_cases hxy : dist x y < δ
    · have hfx_fy := huc x (hball x hx (Metric.mem_ball_self hε'_pos)) y
        (hball x hx (Metric.mem_ball.mpr (by rw [dist_comm]; exact hxy.trans hδ_lt_ε')))
        (hxy.trans hδ_lt_δ₀)
      rw [Real.dist_eq, abs_sub_comm] at hfx_fy
      linarith [show 0 ≤ (2 * ‖f‖ / δ ^ p) * dist x y ^ p by positivity]
    · have hrpow : 1 ≤ dist x y ^ p / δ ^ p := by
        rw [← Real.div_rpow dist_nonneg hδ_pos.le]
        exact Real.one_le_rpow ((one_le_div hδ_pos).mpr (not_lt.mp hxy)) hp.le
      have h2f : |f y - f x| ≤ 2 * ‖f‖ := by
        have := (abs_sub (f y) (f x)).trans
          (add_le_add (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm y)
            (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x))
        linarith
      calc |f y - f x| ≤ (2 * ‖f‖) * (dist x y ^ p / δ ^ p) := by
            simpa using mul_le_mul h2f hrpow (by positivity) (by positivity)
        _ ≤ (2 * ‖f‖ / δ ^ p) * dist x y ^ p + ε / 3 := by
            rw [mul_div_assoc', div_mul_eq_mul_div]; linarith
  let C : ℝ := 2 * ‖f‖ / δ ^ p
  have hC0 : 0 ≤ C := by positivity
  let η : ℝ := min 1 ((ε / 3) / (‖f‖ + ε / 3 + C + 1))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos (by positivity) (by positivity))
  filter_upwards [h1 η hη_pos, hdist η hη_pos] with n hn1 hnd x hx
  have h1x : |T n 1 x - 1| < η := by simpa [Real.dist_eq, abs_sub_comm] using hn1 x hx
  have hdx : |T n (fun y ↦ dist x y ^ p) x| < η := by
    simpa [Real.dist_eq, abs_sub_comm] using hnd x hx
  have hmaj_mem : C • (fun y ↦ dist x y ^ p) + (ε / 3) • (1 : X → ℝ) ∈ E :=
    E.add_mem (E.smul_mem C (hdE x)) (E.smul_mem (ε / 3) h1E)
  have hfx_mem : f x • (1 : X → ℝ) ∈ E := E.smul_mem (f x) h1E
  have habs_mem : |(f : X → ℝ) - f x • (1 : X → ℝ)| ∈ E :=
    show ((f : X → ℝ) - f x • (1 : X → ℝ)) ⊔ -((f : X → ℝ) - f x • (1 : X → ℝ)) ∈ E from
      hElat.supClosed (E.sub_mem hfE hfx_mem) (E.neg_mem (E.sub_mem hfE hfx_mem))
  have hpt_le : |(f : X → ℝ) - f x • (1 : X → ℝ)| ≤
      C • (fun y ↦ dist x y ^ p) + (ε / 3) • (1 : X → ℝ) := fun y ↦ by
    simpa [C, mul_one] using h_pt x hx y
  have hsub := abs_sub_le_apply_absOn hElat (hT n).1 (hTm n) hfE hfx_mem x
  rw [(hT n).2 (f x) 1 h1E (hf0 x)] at hsub
  have hT_abs := ((hTm n habs_mem hmaj_mem hpt_le).trans
    ((hT n).1 _ (E.smul_mem C (hdE x)) _ (E.smul_mem (ε / 3) h1E))) x
  rw [(hT n).2 C _ (hdE x) hC0, (hT n).2 (ε / 3) 1 h1E (by positivity)] at hT_abs
  have htri : |f x - T n (f : X → ℝ) x| ≤
      |f x| * |T n 1 x - 1| + |T n (f : X → ℝ) x - f x * T n 1 x| := by
    rw [show f x - T n (f : X → ℝ) x = -(T n (f : X → ℝ) x - f x * T n 1 x) -
      f x * (T n 1 x - 1) by ring, abs_sub_comm]
    refine (abs_sub _ _).trans ?_; rw [abs_neg, abs_mul, add_comm]
  have hdx0 : 0 ≤ T n (fun y ↦ dist x y ^ p) x := by
    have hnn : (0 : X → ℝ) ≤ fun y ↦ dist x y ^ p := fun y ↦ Real.rpow_nonneg dist_nonneg p
    simpa [map_zero_of_isPosHomogeneousOpOn (hT n).2 E.zero_mem] using
      hTm n E.zero_mem (hdE x) hnn x
  have hbound : |f x| * |T n 1 x - 1| + C * T n (fun y ↦ dist x y ^ p) x + (ε / 3) * T n 1 x <
      ε := by
    have h1' : |f x| * |T n 1 x - 1| ≤ ‖f‖ * η := mul_le_mul
      (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x) h1x.le (abs_nonneg _) (norm_nonneg _)
    have h2' : C * T n (fun y ↦ dist x y ^ p) x ≤ C * η :=
      mul_le_mul_of_nonneg_left (by simpa [abs_of_nonneg hdx0] using hdx.le) hC0
    have h3' : (ε / 3) * T n 1 x ≤ (ε / 3) * (1 + η) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp h1x).2]) (by positivity)
    have hpos_d : 0 < ‖f‖ + ε / 3 + C + 1 := by positivity
    have hη_bound : (‖f‖ + ε / 3 + C) * η < ε / 3 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_lt
        ((mul_lt_mul_of_pos_right (by linarith) (div_pos (by positivity) hpos_d)).trans_eq
          (mul_div_cancel₀ _ hpos_d.ne'))
    linarith
  have hsub' : |T n (f : X → ℝ) x - f x * T n 1 x| ≤
      C * T n (fun y ↦ dist x y ^ p) x + (ε / 3) * T n 1 x :=
    LE.le.trans (by simpa [Pi.sub_apply, Pi.abs_apply, Pi.smul_apply, smul_eq_mul] using hsub)
      (by simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hT_abs)
  rw [Real.dist_eq]; linarith

/-- Altomare locally compact nonlinear Korovkin theorem (weakly nonlinear case): for operators
translatable along `1` on `E`. -/
theorem tendstoOn_compact_of_sublattice {X : Type*} [PseudoMetricSpace X]
    [LocallyCompactSpace X] (E : Submodule ℝ (X → ℝ)) (hElat : IsSublattice (E : Set (X → ℝ)))
    (h1E : (1 : X → ℝ) ∈ E) {p : ℝ} (hp : 0 < p) (hdE : ∀ x : X, (fun y ↦ dist x y ^ p) ∈ E)
    (T : ℕ → (X → ℝ) → (X → ℝ)) (hT : ∀ n, IsSublinearOpOn (T n) (E : Set (X → ℝ)))
    (hTm : ∀ n, MonotoneOn (T n) (E : Set (X → ℝ)))
    (hTt : ∀ n, IsTranslatableOpOn 1 (T n) (E : Set (X → ℝ)))
    {K : Set X} (hK : IsCompact K) (h1 : TendstoUniformlyOn (fun n ↦ T n 1) 1 atTop K)
    (hdist : TendstoUniformlyOn (fun n x ↦ T n (fun y ↦ dist x y ^ p) x) 0 atTop K)
    {f : X →ᵇ ℝ} (hfE : (f : X → ℝ) ∈ E) :
    TendstoUniformlyOn (fun n ↦ T n (f : X → ℝ)) (f : X → ℝ) atTop K := by
  let g : X →ᵇ ℝ := f + ‖f‖ • (1 : X →ᵇ ℝ)
  have hgE : (g : X → ℝ) ∈ E := E.add_mem hfE (E.smul_mem ‖f‖ h1E)
  have hg0 : 0 ≤ g := fun x ↦ by change 0 ≤ f x + ‖f‖ * 1; linarith [f.neg_norm_le_apply x]
  have hTg := tendstoOn_compact_of_sublattice_of_nonneg E hElat h1E hp hdE T hT hTm hK h1 hdist
    hgE hg0
  rw [Metric.tendstoUniformlyOn_iff] at h1 hTg ⊢; intro ε hε
  let η : ℝ := ε / (2 * (‖f‖ + 1))
  filter_upwards [hTg (ε / 2) (half_pos hε), h1 η (div_pos hε (by positivity))] with
    n hn_g hn_1 x hx
  have hT_eq : T n (g : X → ℝ) = T n (f : X → ℝ) + ‖f‖ • T n 1 := by
    have h := hTt n (f : X → ℝ) hfE ‖f‖ (norm_nonneg _); simpa [g] using h
  have hdiff : f x - T n (f : X → ℝ) x = (g x - T n (g : X → ℝ) x) - ‖f‖ * (1 - T n 1 x) := by
    rw [hT_eq]; simp [g]; ring
  have h1b : |‖f‖ * (1 - T n 1 x)| < ε / 2 := by
    have hlt := hn_1 x hx; rw [Real.dist_eq] at hlt
    rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
    calc ‖f‖ * |1 - T n 1 x| ≤ ‖f‖ * η := mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _)
      _ < (‖f‖ + 1) * (ε / (2 * (‖f‖ + 1))) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  have hgb : |(g : X → ℝ) x - T n (g : X → ℝ) x| < ε / 2 := by simpa [Real.dist_eq] using hn_g x hx
  rw [Real.dist_eq, hdiff]; exact (abs_sub _ _).trans_lt (by linarith)

end Function

/-! ### 6. Concrete Non-Trivial Witnesses and Quantitative Bound Sharpness -/

namespace ContinuousMap

section Witnesses

/-- Nonlinear Bernstein positive-part operator `f ↦ B_n (f ⊔ 0)` on `C([0, 1], ℝ)`. -/
noncomputable def bernsteinPosPartOp (n : ℕ) (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  bernsteinPosLinearMap n (f ⊔ 0)
@[simp, grind =] theorem bernsteinPosPartOp_apply (n : ℕ) (f : C(unitInterval, ℝ))
    (x : unitInterval) : bernsteinPosPartOp n f x = bernsteinPosLinearMap n (f ⊔ 0) x := rfl

/-- `bernsteinPosPartOp n` is sublinear on `C([0, 1], ℝ)`. -/
theorem isSublinearOp_bernsteinPosPartOp (n : ℕ) :
    Function.IsSublinearOp (bernsteinPosPartOp n) := by
  refine ⟨fun f g ↦ ?_, fun a f ha ↦ ?_⟩
  · have hle : (f + g) ⊔ 0 ≤ (f ⊔ 0) + (g ⊔ 0) := fun x ↦ by
      suffices max (f x + g x) 0 ≤ max (f x) 0 + max (g x) 0 by simpa
      exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
        (add_nonneg (le_max_right _ _) (le_max_right _ _))
    simpa [bernsteinPosPartOp, map_add] using (bernsteinPosLinearMap n).monotone hle
  · have heq : (a • f) ⊔ 0 = a • (f ⊔ 0) := by ext x; simp [smul_eq_mul, mul_max_of_nonneg _ _ ha]
    simp [bernsteinPosPartOp, heq, map_smul]

/-- `bernsteinPosPartOp n` is monotone on `C([0, 1], ℝ)`. -/
theorem monotone_bernsteinPosPartOp (n : ℕ) : Monotone (bernsteinPosPartOp n) :=
  fun _ _ hfg ↦ (bernsteinPosLinearMap n).monotone (sup_le_sup_right hfg 0)

/-- `bernsteinPosPartOp n` is unital (`T 1 = 1`). -/
@[simp, grind =] theorem bernsteinPosPartOp_one (n : ℕ) : bernsteinPosPartOp n 1 = 1 := by
  have h1 : (1 : C(unitInterval, ℝ)) ⊔ 0 = 1 := by ext x; simp
  simp [bernsteinPosPartOp, h1]

/-- `bernsteinPosPartOp n` is not translatable along `1` on `C([0, 1], ℝ)`. -/
theorem not_isTranslatableOp_bernsteinPosPartOp (n : ℕ) :
    ¬ Function.IsTranslatableOp 1 (bernsteinPosPartOp n) := by
  intro h
  have h1 := DFunLike.congr_fun (h (-1) 1 zero_le_one) ⟨0, by norm_num⟩
  have hz : (-1 : C(unitInterval, ℝ)) + (1 : ℝ) • 1 = 0 := by ext x; simp
  have hn : (-1 : C(unitInterval, ℝ)) ⊔ 0 = 0 := by ext x; simp
  rw [hz] at h1; simp [bernsteinPosPartOp, hn] at h1

/-- `bernsteinPosPartOp n f → f` uniformly for every nonnegative `f : C([0, 1], ℝ)`. -/
theorem tendsto_bernsteinPosPartOp_of_nonneg {f : C(unitInterval, ℝ)} (hf : 0 ≤ f) :
    Tendsto (fun n ↦ bernsteinPosPartOp n f) atTop (𝓝 f) := by
  have hsup : f ⊔ 0 = f := sup_of_le_left hf
  simpa [bernsteinPosPartOp, hsup] using tendsto_bernsteinPosLinearMap f

/-- `bernsteinPosPartOp n (-1)` fails to converge to `-1`. -/
theorem not_tendsto_bernsteinPosPartOp_neg_one :
    ¬ Tendsto (fun n ↦ bernsteinPosPartOp n (-1)) atTop (𝓝 (-1)) := by
  have hzero : ∀ n, bernsteinPosPartOp n (-1) = 0 := fun n ↦ by
    have hn : (-1 : C(unitInterval, ℝ)) ⊔ 0 = 0 := by ext x; simp
    simp [bernsteinPosPartOp, hn]
  intro hlim; simp only [hzero] at hlim
  have heq := DFunLike.congr_fun (tendsto_nhds_unique tendsto_const_nhds hlim) ⟨0, by norm_num⟩
  simp at heq

/-- Nonlinear, weakly nonlinear operator `f ↦ B_n f ⊔ f` on `C([0, 1], ℝ)`. -/
noncomputable def bernsteinSupIdOp (n : ℕ) (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  bernsteinPosLinearMap n f ⊔ f
@[simp, grind =] theorem bernsteinSupIdOp_apply (n : ℕ) (f : C(unitInterval, ℝ))
    (x : unitInterval) : bernsteinSupIdOp n f x = bernsteinPosLinearMap n f x ⊔ f x := rfl
/-- `bernsteinSupIdOp n` is unital (`T 1 = 1`). -/
@[simp, grind =] theorem bernsteinSupIdOp_one (n : ℕ) : bernsteinSupIdOp n 1 = 1 := by ext x; simp

/-- `bernsteinSupIdOp n` is weakly nonlinear along `1` on `C([0, 1], ℝ)`. -/
theorem isWeaklyNonlinearOp_bernsteinSupIdOp (n : ℕ) :
    Function.IsWeaklyNonlinearOp 1 (bernsteinSupIdOp n) :=
  ContinuousMap.isWeaklyNonlinearOp_sup
    (Function.isWeaklyNonlinearOp_of_positiveLinearMap (bernsteinPosLinearMap n) 1)
    ⟨⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl⟩, monotone_id, fun _ _ _ ↦ rfl⟩ (by simp)

/-- For `n ≥ 1`, `bernsteinSupIdOp n` is genuinely nonlinear (not additive) on `C([0, 1], ℝ)`. -/
theorem not_additive_bernsteinSupIdOp {n : ℕ} (hn : n ≠ 0) :
    ¬ ∀ f g : C(unitInterval, ℝ), bernsteinSupIdOp n (f + g) =
      bernsteinSupIdOp n f + bernsteinSupIdOp n g := by
  intro hadd
  let τ : C(unitInterval, ℝ) := ContinuousMap.restrict unitInterval (.id ℝ)
  let x : unitInterval := ⟨1 / 2, by norm_num⟩
  have hx : (x : ℝ) = 1 / 2 := rfl
  have hτ1 : bernsteinPosLinearMap n τ x = 1 / 2 := by
    have hm := bernsteinPosLinearMap_centralMoment_one hn x
    rw [PositiveLinearMap.centralMoment_one, bernsteinPosLinearMap_one, one_apply,
      mul_one, hx] at hm
    linarith
  have hτ2 : bernsteinPosLinearMap n (τ ^ 2) x = 1 / 4 + 1 / (4 * (n : ℝ)) := by
    have hm := bernsteinPosLinearMap_centralMoment_two hn x
    rw [PositiveLinearMap.centralMoment_two, bernsteinPosLinearMap_one, one_apply,
      mul_one, hx] at hm
    change bernsteinPosLinearMap n (τ ^ 2) x - 2 * (1 / 2) * bernsteinPosLinearMap n τ x +
      (1 / 2) ^ 2 = 1 / 2 * (1 - 1 / 2) / n at hm
    have hdiv : (1 / 2 : ℝ) * (1 - 1 / 2) / n = 1 / (4 * (n : ℝ)) := by ring
    rw [hτ1, hdiv] at hm; linarith
  have hneg : bernsteinPosLinearMap n (-(τ ^ 2)) x = -(1 / 4 + 1 / (4 * (n : ℝ))) := by
    rw [map_neg]; simp [hτ2]
  have hev := DFunLike.congr_fun (hadd (τ ^ 2) (-(τ ^ 2))) x
  have hpos_n : (0 : ℝ) < 1 / (4 * (n : ℝ)) := by positivity
  simp only [add_neg_cancel, bernsteinSupIdOp_apply, map_zero, zero_apply, sup_idem,
    add_apply, neg_apply, pow_apply] at hev
  have hτx : τ x ^ 2 = 1 / 4 := by change (x : ℝ) ^ 2 = 1 / 4; rw [hx]; norm_num
  rw [hτ2, hneg, hτx, max_eq_left (by linarith), max_eq_right (by linarith)] at hev; linarith

/-- `bernsteinSupIdOp n f → f` uniformly for every `f : C([0, 1], ℝ)`. -/
theorem tendsto_bernsteinSupIdOp (f : C(unitInterval, ℝ)) :
    Tendsto (fun n ↦ bernsteinSupIdOp n f) atTop (𝓝 f) := by
  have h_id := tendsto_bernsteinPosLinearMap f
  rw [tendsto_iff_norm_sub_tendsto_zero] at h_id ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h_id
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro x; rw [ContinuousMap.sub_apply, bernsteinSupIdOp_apply, Real.norm_eq_abs]
  have hle : |bernsteinPosLinearMap n f x ⊔ f x - f x| ≤ |bernsteinPosLinearMap n f x - f x| := by
    rcases le_total (bernsteinPosLinearMap n f x) (f x) with h | h
    · rw [sup_of_le_right h, sub_self, abs_zero]; exact abs_nonneg _
    · rw [sup_of_le_left h]
  exact hle.trans ((bernsteinPosLinearMap n f - f).norm_coe_le_norm x)

/-- Unitality sharpness for the quantitative Lipschitz bound: without `T 1 = 1`, even linear
positive operators with `T_n 1 → 1` and `T_n (d_x^2)(x) = 0` violate the Lipschitz error bound. -/
theorem exists_nonunital_lipschitz_korovkin_counterexample :
    ∃ T : ℕ → C(unitInterval, ℝ) → C(unitInterval, ℝ),
      (∀ n, Function.IsWeaklyNonlinearOp 1 (T n)) ∧
      Tendsto (fun n ↦ ‖T n 1 - 1‖) atTop (𝓝 0) ∧ (∀ n x, T n (distSlice x ^ 2) x = 0) ∧
      ∃ (K : ℝ≥0) (f : C(unitInterval, ℝ)) (x : unitInterval), 0 ≤ f ∧ LipschitzWith K f ∧
        ∀ n, (K : ℝ) * sSup (Set.range fun y : unitInterval ↦ Real.sqrt |T n (distSlice y ^ 2) y|) <
          |T n f x - f x| := by
  let T : ℕ → C(unitInterval, ℝ) → C(unitInterval, ℝ) := fun n f ↦ (1 + 1 / ((n : ℝ) + 1)) • f
  refine ⟨T, fun n ↦ ⟨⟨fun f g ↦ by dsimp [T]; rw [smul_add],
      fun a f _ ↦ by dsimp [T]; rw [smul_comm]⟩,
      fun f g h x ↦ mul_le_mul_of_nonneg_left (h x) (by positivity),
      fun f α _ ↦ by dsimp [T]; rw [smul_add, smul_comm]⟩, ?_, fun n x ↦ by simp [T],
    ⟨0, 1, ⟨0, by norm_num⟩, fun _ ↦ zero_le_one, LipschitzWith.const 1, fun n ↦ ?_⟩⟩
  · have hnorm : ∀ n, ‖T n 1 - 1‖ = 1 / ((n : ℝ) + 1) := fun n ↦ by
      rw [show T n 1 - 1 = (1 / ((n : ℝ) + 1)) • (1 : C(unitInterval, ℝ)) by
          ext y; simp [T], norm_smul, norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
    simp_rw [hnorm]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  · have hval : |T n 1 ⟨0, by norm_num⟩ - (1 : C(unitInterval, ℝ)) ⟨0, by norm_num⟩| =
        1 / ((n : ℝ) + 1) := by
      rw [show T n 1 ⟨0, by norm_num⟩ - (1 : C(unitInterval, ℝ)) ⟨0, by norm_num⟩ =
          1 / ((n : ℝ) + 1) by simp [T], abs_of_pos (by positivity)]
    rw [hval]; simp only [NNReal.coe_zero, zero_mul]; positivity

/-- Translatability/nonnegativity sharpness for the Lipschitz bound: without `0 ≤ f` or
translatability, unital monotone sublinear maps with `T (d_x^2)(x) = 0` violate the bound. -/
theorem exists_nontranslatable_lipschitz_korovkin_counterexample :
    ∃ T : C(unitInterval, ℝ) → C(unitInterval, ℝ),
      Function.IsSublinearOp T ∧ Monotone T ∧ T 1 = 1 ∧ (∀ x, T (distSlice x ^ 2) x = 0) ∧
      ¬ Function.IsTranslatableOp 1 T ∧
      ∃ (K : ℝ≥0) (f : C(unitInterval, ℝ)) (x : unitInterval), LipschitzWith K f ∧
        (K : ℝ) * sSup (Set.range fun y : unitInterval ↦ Real.sqrt |T (distSlice y ^ 2) y|) <
          |T f x - f x| := by
  let T : C(unitInterval, ℝ) → C(unitInterval, ℝ) := fun f ↦ f ⊔ 0
  refine ⟨T, ⟨fun f g x ↦ by
      suffices max (f x + g x) 0 ≤ max (f x) 0 + max (g x) 0 by simpa [T]
      exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
        (add_nonneg (le_max_right _ _) (le_max_right _ _)),
      fun a f ha ↦ by ext x; simp [T, mul_max_of_nonneg _ _ ha]⟩,
    fun _ _ h ↦ sup_le_sup_right h 0, by ext x; dsimp [T]; simp, fun x ↦ by simp [T],
    fun h ↦ ?_, ⟨0, -1, ⟨0, by norm_num⟩, LipschitzWith.const (-1 : ℝ), by simp [T]⟩⟩
  have h1 := DFunLike.congr_fun (h (-1) 1 zero_le_one) ⟨0, by norm_num⟩; simp [T] at h1

/-- Nonlinear equality witness for the quantitative Lipschitz bound: a non-additive, unital, weakly
nonlinear operator on `C([0, 1], ℝ)` attains exact equality in the Lipschitz error bound. -/
theorem exists_nonlinear_lipschitz_korovkin_equality :
    ∃ (T : C(unitInterval, ℝ) → C(unitInterval, ℝ)) (K : ℝ≥0) (f : C(unitInterval, ℝ))
      (x : unitInterval), Function.IsWeaklyNonlinearOp 1 T ∧ T 1 = 1 ∧
      (¬ ∀ g h, T (g + h) = T g + T h) ∧ 0 ≤ f ∧ LipschitzWith K f ∧ 0 < |T f x - f x| ∧
      |T f x - f x| =
        (K : ℝ) * sSup (Set.range fun y : unitInterval ↦ Real.sqrt |T (distSlice y ^ 2) y|) := by
  let rev : C(unitInterval, unitInterval) :=
    ⟨fun t ↦ ⟨1 - (t : ℝ), sub_nonneg.mpr t.2.2, sub_le_self _ t.2.1⟩,
      Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _⟩
  let S : C(unitInterval, ℝ) → C(unitInterval, ℝ) := fun f ↦ f.comp rev
  let T : C(unitInterval, ℝ) → C(unitInterval, ℝ) := fun f ↦ S f ⊔ f
  let f : C(unitInterval, ℝ) := ContinuousMap.restrict unitInterval (.id ℝ)
  have hS_wn : Function.IsWeaklyNonlinearOp 1 S :=
    ⟨⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl⟩, fun _ _ h t ↦ h (rev t), fun _ _ _ ↦ rfl⟩
  have hT_wn : Function.IsWeaklyNonlinearOp 1 T :=
    ContinuousMap.isWeaklyNonlinearOp_sup hS_wn
      ⟨⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl⟩, monotone_id, fun _ _ _ ↦ rfl⟩ (by ext t; simp [S])
  have hT_val : ∀ y : unitInterval, T (distSlice y ^ 2) y = (2 * (y : ℝ) - 1) ^ 2 := fun y ↦ by
    simp only [T, S, sup_apply, comp_apply, pow_apply, distSlice_apply, Subtype.dist_eq,
      Real.dist_eq, sub_self, abs_zero, zero_pow two_ne_zero]
    rw [max_eq_left (sq_nonneg _), sq_abs]
    have hsub : (y : ℝ) - (rev y : ℝ) = 2 * (y : ℝ) - 1 := by dsimp [rev]; ring
    rw [hsub]
  refine ⟨T, 1, f, ⟨0, by norm_num⟩, hT_wn, by ext t; simp [T, S], fun hadd ↦ ?_,
    fun t ↦ t.2.1, LipschitzWith.mk_one fun u v ↦ by simp [f, Subtype.dist_eq],
    by simp [T, S, f, rev], ?_⟩
  · have h0 := DFunLike.congr_fun (hadd f (-f)) ⟨0, by norm_num⟩; simp [T, S, f, rev] at h0
  · have hsup : sSup (Set.range fun y : unitInterval ↦ Real.sqrt |T (distSlice y ^ 2) y|) = 1 := by
      have hub : ∀ r ∈ Set.range (fun y : unitInterval ↦ Real.sqrt |T (distSlice y ^ 2) y|),
          r ≤ 1 := by
        rintro _ ⟨y, rfl⟩; dsimp only; rw [hT_val y, abs_of_nonneg (sq_nonneg _)]
        have h01 := y.2
        exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [h01.1, h01.2]⟩
      refine le_antisymm (Real.sSup_le hub zero_le_one) ?_
      have h0_eq : Real.sqrt |T (distSlice ⟨0, by norm_num⟩ ^ 2) ⟨0, by norm_num⟩| = 1 := by
        simp [hT_val]
      rw [← h0_eq]; exact le_csSup ⟨1, hub⟩ ⟨⟨0, by norm_num⟩, rfl⟩
    rw [hsup]; simp [T, S, f, rev]

end Witnesses

end ContinuousMap


