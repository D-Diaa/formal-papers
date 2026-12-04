/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.StepAffine.Cortege
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Corteges of Linear Functionals and Step-Linear Functions

This module develops the topology-free theory of corteges of linear functionals on an arbitrary
real vector space `E` under standard Lean axioms and bridges them to the canonical step-linear
predicate `PaperLib.StepAffine.IsStepLinear`:

1. **Corteges (`LinearMap.IsCortege`)**: a subset `F : Set (E →ₗ[ℝ] ℝ)` equipped with a relation
   `r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop` that linearly orders `F`, admits a least active
   functional `φ_y ∈ {φ ∈ F | φ y ≠ 0}` for every `y ∈ E` with `{φ ∈ F | φ y ≠ 0}` nonempty, and
   realizes every `φ ∈ F` as `φ_y` for some `y ∈ E`.
2. **Associated subspaces and linear independence**: `LinearMap.cortegeSubspace`,
   `LinearMap.cortegeSubspaceStrict`, `LinearMap.cortegeSubspace_eq_top_of_isLeast`, surjectivity
   onto `ℝ` along `cortegeSubspace` (`LinearMap.IsCortege.image_cortegeSubspace_eq_univ`),
   non-vanishing of every cortege functional (`LinearMap.IsCortege.ne_zero_of_mem`), and linear
   independence of every cortege in `E →ₗ[ℝ] ℝ` (`LinearMap.IsCortege.linearIndepOn`).
3. **Step-linear functions (`LinearMap.stepLinearFun`, `PaperLib.StepAffine.IsStepLinear`)**: exact
   equivalence `Convex.isStepLinear_iff_exists_isCortege` between
   `PaperLib.StepAffine.IsStepLinear` and evaluation at the least active functional of a
   `LinearMap.IsCortege`, together with real homogeneity `u (t • y) = t * u y`, zero-shift
   invariance `u z = 0 → u (y + z) = u y`, and positivity preservation
   `0 < u y → 0 < u z → 0 < u (y + z)`.
4. **Canonical examples**: one-element corteges and infinite-dimensional coordinate corteges on
   `ℕ →₀ ℝ`.

## Main declarations

* `LinearMap.IsLeastActive`, `LinearMap.IsCortege`, `LinearMap.isCortege_def`,
  `LinearMap.isCortege_iff`, `LinearMap.cortegeSubspace`, `LinearMap.cortegeSubspaceStrict`,
  `LinearMap.cortegeSubspace_eq_top_of_isLeast`,
  `LinearMap.IsCortege.ne_zero_of_mem`, `LinearMap.IsCortege.image_cortegeSubspace_eq_univ`,
  `LinearMap.IsCortege.linearIndepOn`.
* `LinearMap.stepLinearFun`, `Convex.isStepLinear_iff_exists_isCortege`,
  `LinearMap.stepLinearFun_eq_zero_of_forall_eq_zero`,
  `LinearMap.IsCortege.stepLinearFun_smul`, `LinearMap.IsCortege.stepLinearFun_add_of_eq_zero`,
  `LinearMap.IsCortege.stepLinearFun_add_pos`, `Convex.IsStepLinear.map_smul`,
  `Convex.IsStepLinear.map_neg`, `Convex.IsStepLinear.add_of_eq_zero`,
  `Convex.IsStepLinear.add_pos`, `Convex.isStepLinear_zero`, `Convex.isStepLinear_linearMap`.
* `LinearMap.isCortege_singleton`, `LinearMap.finsuppCoord`, `LinearMap.isCortege_finsuppCoord`,
  `LinearMap.stepLinearFun_finsuppCoord_single`.
-/

public section

open Set

section CortegeAndStepLinear

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace LinearMap

/-- Predicate asserting that `φ ∈ F` is the `r`-least element of `{ψ ∈ F | ψ y ≠ 0}`. -/
def IsLeastActive (F : Set (E →ₗ[ℝ] ℝ)) (r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop)
    (y : E) (φ : E →ₗ[ℝ] ℝ) : Prop :=
  φ ∈ F ∧ φ y ≠ 0 ∧ ∀ ψ ∈ F, ψ y ≠ 0 → r φ ψ

/-- Definitional equality for `LinearMap.IsLeastActive`. -/
theorem isLeastActive_def (F : Set (E →ₗ[ℝ] ℝ))
    (r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop) (y : E) (φ : E →ₗ[ℝ] ℝ) :
    IsLeastActive F r y φ = (φ ∈ F ∧ φ y ≠ 0 ∧ ∀ ψ ∈ F, ψ y ≠ 0 → r φ ψ) := by rfl

/-- Characterization of `LinearMap.IsLeastActive`. -/
theorem isLeastActive_iff {F : Set (E →ₗ[ℝ] ℝ)}
    {r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop} {y : E} {φ : E →ₗ[ℝ] ℝ} :
    IsLeastActive F r y φ ↔ φ ∈ F ∧ φ y ≠ 0 ∧ ∀ ψ ∈ F, ψ y ≠ 0 → r φ ψ := by rfl

/-- A family `F : Set (E →ₗ[ℝ] ℝ)` equipped with `r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop` forms
a *cortege of linear functionals* on `E` if `r` linearly orders `F`, every `y ∈ E` with at least
one active functional in `F` has an `r`-least active functional in `F`, and every `φ ∈ F` arises
as the least active functional for some `y ∈ E`. -/
def IsCortege (F : Set (E →ₗ[ℝ] ℝ)) (r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop) : Prop :=
  (∀ φ ∈ F, r φ φ) ∧
  (∀ φ ψ χ, φ ∈ F → ψ ∈ F → χ ∈ F → r φ ψ → r ψ χ → r φ χ) ∧
  (∀ φ ψ, φ ∈ F → ψ ∈ F → r φ ψ → r ψ φ → φ = ψ) ∧
  (∀ φ ψ, φ ∈ F → ψ ∈ F → r φ ψ ∨ r ψ φ) ∧
  (∀ y : E, (∃ φ ∈ F, φ y ≠ 0) → ∃ φ, IsLeastActive F r y φ) ∧
  (∀ φ ∈ F, ∃ y : E, IsLeastActive F r y φ)

/-- Definitional equality for `LinearMap.IsCortege`. -/
theorem isCortege_def (F : Set (E →ₗ[ℝ] ℝ)) (r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop) :
    IsCortege F r =
      ((∀ φ ∈ F, r φ φ) ∧
      (∀ φ ψ χ, φ ∈ F → ψ ∈ F → χ ∈ F → r φ ψ → r ψ χ → r φ χ) ∧
      (∀ φ ψ, φ ∈ F → ψ ∈ F → r φ ψ → r ψ φ → φ = ψ) ∧
      (∀ φ ψ, φ ∈ F → ψ ∈ F → r φ ψ ∨ r ψ φ) ∧
      (∀ y : E, (∃ φ ∈ F, φ y ≠ 0) → ∃ φ, IsLeastActive F r y φ) ∧
      (∀ φ ∈ F, ∃ y : E, IsLeastActive F r y φ)) := by rfl

/-- Characterization of `LinearMap.IsCortege`. -/
theorem isCortege_iff {F : Set (E →ₗ[ℝ] ℝ)}
    {r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop} :
    IsCortege F r ↔
      (∀ φ ∈ F, r φ φ) ∧
      (∀ φ ψ χ, φ ∈ F → ψ ∈ F → χ ∈ F → r φ ψ → r ψ χ → r φ χ) ∧
      (∀ φ ψ, φ ∈ F → ψ ∈ F → r φ ψ → r ψ φ → φ = ψ) ∧
      (∀ φ ψ, φ ∈ F → ψ ∈ F → r φ ψ ∨ r ψ φ) ∧
      (∀ y : E, (∃ φ ∈ F, φ y ≠ 0) → ∃ φ, IsLeastActive F r y φ) ∧
      (∀ φ ∈ F, ∃ y : E, IsLeastActive F r y φ) := by rfl

namespace IsCortege

variable {F : Set (E →ₗ[ℝ] ℝ)} {r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop}

/-- Reflexivity of the cortege order `r` on `F`. -/
theorem refl (h : IsCortege F r) {φ : E →ₗ[ℝ] ℝ} (hφ : φ ∈ F) : r φ φ :=
  (isCortege_iff.mp h).1 φ hφ

/-- Transitivity of the cortege order `r` on `F`. -/
theorem trans (h : IsCortege F r) {φ ψ χ : E →ₗ[ℝ] ℝ}
    (hφ : φ ∈ F) (hψ : ψ ∈ F) (hχ : χ ∈ F) : r φ ψ → r ψ χ → r φ χ :=
  (isCortege_iff.mp h).2.1 φ ψ χ hφ hψ hχ

/-- Antisymmetry of the cortege order `r` on `F`. -/
theorem antisymm (h : IsCortege F r) {φ ψ : E →ₗ[ℝ] ℝ}
    (hφ : φ ∈ F) (hψ : ψ ∈ F) : r φ ψ → r ψ φ → φ = ψ :=
  (isCortege_iff.mp h).2.2.1 φ ψ hφ hψ

/-- Totality of the cortege order `r` on `F`. -/
theorem total (h : IsCortege F r) {φ ψ : E →ₗ[ℝ] ℝ}
    (hφ : φ ∈ F) (hψ : ψ ∈ F) : r φ ψ ∨ r ψ φ :=
  (isCortege_iff.mp h).2.2.2.1 φ ψ hφ hψ

/-- Existence of a least active functional whenever some `φ ∈ F` is nonzero at `y`. -/
theorem exists_isLeastActive (h : IsCortege F r) {y : E} (hy : ∃ φ ∈ F, φ y ≠ 0) :
    ∃ φ, IsLeastActive F r y φ :=
  (isCortege_iff.mp h).2.2.2.2.1 y hy

/-- Surjectivity of least-active realization onto `F`. -/
theorem exists_vector_isLeastActive (h : IsCortege F r) {φ : E →ₗ[ℝ] ℝ} (hφ : φ ∈ F) :
    ∃ y : E, IsLeastActive F r y φ :=
  (isCortege_iff.mp h).2.2.2.2.2 φ hφ

/-- Uniqueness of the least active functional in a cortege. -/
theorem eq_of_isLeastActive (h : IsCortege F r) {y : E} {φ ψ : E →ₗ[ℝ] ℝ}
    (hφ : IsLeastActive F r y φ) (hψ : IsLeastActive F r y ψ) : φ = ψ := by
  rw [isLeastActive_iff] at hφ hψ
  exact h.antisymm hφ.1 hψ.1 (hφ.2.2 ψ hψ.1 hψ.2.1) (hψ.2.2 φ hφ.1 hφ.2.1)

/-- Every functional belonging to a cortege is nonzero. -/
theorem ne_zero_of_mem (h : IsCortege F r) {φ : E →ₗ[ℝ] ℝ} (hφ : φ ∈ F) : φ ≠ 0 := by
  obtain ⟨y, hy⟩ := h.exists_vector_isLeastActive hφ
  intro h0
  exact (isLeastActive_iff.mp hy).2.1 (by simp [h0])

end IsCortege

/-- Subspace $Y_\phi := \{y \in E \mid \forall \phi' \in F,\, \phi' \lhd_F \phi \implies
\phi'(y) = 0\}$ associated with a functional `φ` in a cortege `(F, r)`. -/
def cortegeSubspace (F : Set (E →ₗ[ℝ] ℝ)) (r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop)
    (φ : E →ₗ[ℝ] ℝ) : Submodule ℝ E where
  carrier := {y : E | ∀ φ' ∈ F, r φ' φ → φ' ≠ φ → φ' y = 0}
  zero_mem' _ _ _ _ := map_zero _
  add_mem' {x y} hx hy φ' hφ' hr hne := by
    rw [map_add, hx φ' hφ' hr hne, hy φ' hφ' hr hne, add_zero]
  smul_mem' c x hx φ' hφ' hr hne := by rw [map_smul, hx φ' hφ' hr hne, smul_zero]

/-- Definitional equality for `LinearMap.cortegeSubspace`. -/
theorem cortegeSubspace_def (F : Set (E →ₗ[ℝ] ℝ))
    (r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop) (φ : E →ₗ[ℝ] ℝ) :
    (cortegeSubspace F r φ : Set E) = {y : E | ∀ φ' ∈ F, r φ' φ → φ' ≠ φ → φ' y = 0} := by rfl

/-- Membership characterization for `LinearMap.cortegeSubspace`. -/
@[simp, grind =]
theorem mem_cortegeSubspace_iff {F : Set (E →ₗ[ℝ] ℝ)}
    {r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop} {φ : E →ₗ[ℝ] ℝ} {y : E} :
    y ∈ cortegeSubspace F r φ ↔ ∀ φ' ∈ F, r φ' φ → φ' ≠ φ → φ' y = 0 := by rfl

/-- For the `r`-least element `φ` of a cortege `(F, r)`, `cortegeSubspace F r φ = ⊤`. -/
theorem cortegeSubspace_eq_top_of_isLeast {F : Set (E →ₗ[ℝ] ℝ)}
    {r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop} (hc : IsCortege F r) {φ : E →ₗ[ℝ] ℝ}
    (hφ : φ ∈ F) (hleast : ∀ φ' ∈ F, r φ φ') :
    cortegeSubspace F r φ = ⊤ := by
  rw [eq_top_iff]
  intro y _ φ' hφ' hr hne
  exact False.elim (hne (hc.antisymm hφ' hφ hr (hleast φ' hφ')))

/-- Subspace $\widehat{Y}_\phi := \{y \in E \mid \forall \phi' \in F,\, \phi' \unlhd_F \phi \implies
\phi'(y) = 0\}$ associated with a functional `φ` in a cortege `(F, r)`. -/
def cortegeSubspaceStrict (F : Set (E →ₗ[ℝ] ℝ)) (r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop)
    (φ : E →ₗ[ℝ] ℝ) : Submodule ℝ E where
  carrier := {y : E | ∀ φ' ∈ F, r φ' φ → φ' y = 0}
  zero_mem' _ _ _ := map_zero _
  add_mem' {x y} hx hy φ' hφ' hr := by rw [map_add, hx φ' hφ' hr, hy φ' hφ' hr, add_zero]
  smul_mem' c x hx φ' hφ' hr := by rw [map_smul, hx φ' hφ' hr, smul_zero]

/-- Definitional equality for `LinearMap.cortegeSubspaceStrict`. -/
theorem cortegeSubspaceStrict_def (F : Set (E →ₗ[ℝ] ℝ))
    (r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop) (φ : E →ₗ[ℝ] ℝ) :
    (cortegeSubspaceStrict F r φ : Set E) = {y : E | ∀ φ' ∈ F, r φ' φ → φ' y = 0} := by rfl

/-- Membership characterization for `LinearMap.cortegeSubspaceStrict`. -/
@[simp, grind =]
theorem mem_cortegeSubspaceStrict_iff {F : Set (E →ₗ[ℝ] ℝ)}
    {r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop} {φ : E →ₗ[ℝ] ℝ} {y : E} :
    y ∈ cortegeSubspaceStrict F r φ ↔ ∀ φ' ∈ F, r φ' φ → φ' y = 0 := by rfl

/-- If `φ` is the least active functional at `y`, then `y ∈ cortegeSubspace F r φ`. -/
theorem IsLeastActive.mem_cortegeSubspace {F : Set (E →ₗ[ℝ] ℝ)}
    {r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop} {y : E} {φ : E →ₗ[ℝ] ℝ}
    (hc : IsCortege F r) (hleast : IsLeastActive F r y φ) :
    y ∈ cortegeSubspace F r φ := by
  rw [mem_cortegeSubspace_iff]
  rw [isLeastActive_iff] at hleast
  intro φ' hφ' hr hne
  by_contra hny
  exact hne (hc.antisymm hφ' hleast.1 hr (hleast.2.2 φ' hφ' hny))

/-- Every cortege functional `φ ∈ F` maps its subspace `cortegeSubspace F r φ` onto all of `ℝ`. -/
theorem IsCortege.image_cortegeSubspace_eq_univ {F : Set (E →ₗ[ℝ] ℝ)}
    {r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop} (hc : IsCortege F r) {φ : E →ₗ[ℝ] ℝ}
    (hφ : φ ∈ F) : φ '' (cortegeSubspace F r φ : Set E) = Set.univ := by
  obtain ⟨y, hy⟩ := hc.exists_vector_isLeastActive hφ
  have hy_mem : y ∈ cortegeSubspace F r φ := hy.mem_cortegeSubspace hc
  have hy_ne : φ y ≠ 0 := (isLeastActive_iff.mp hy).2.1
  ext c
  simp only [Set.mem_image, SetLike.mem_coe, Set.mem_univ, iff_true]
  refine ⟨(c / φ y) • y, (cortegeSubspace F r φ).smul_mem _ hy_mem, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ c hy_ne]

/-- Every nonzero linear functional forms a one-element cortege. -/
theorem isCortege_singleton {φ : E →ₗ[ℝ] ℝ} (hφ : φ ≠ 0) :
    IsCortege ({φ} : Set (E →ₗ[ℝ] ℝ)) (fun _ _ ↦ True) := by
  have hex : ∃ y : E, φ y ≠ 0 := by
    by_contra hall; push Not at hall; exact hφ (LinearMap.ext hall)
  rw [isCortege_iff]
  refine ⟨fun _ _ ↦ trivial, fun _ _ _ _ _ _ _ _ ↦ trivial,
    fun a b ha hb _ _ ↦ by rw [ha, hb], fun _ _ _ _ ↦ Or.inl trivial,
    fun y ⟨a, ha, hay⟩ ↦ ⟨a, isLeastActive_iff.mpr ⟨ha, hay, fun _ _ _ ↦ trivial⟩⟩,
    fun a ha ↦ ?_⟩
  obtain ⟨y, hy⟩ := hex
  rw [Set.mem_singleton_iff] at ha
  subst ha
  exact ⟨y, isLeastActive_iff.mpr ⟨rfl, hy, fun _ _ _ ↦ trivial⟩⟩

/-- The step-linear function $u_{\mathcal{F}} : E \to \mathbb{R}$ generated by `(F, r)`, mapping `y`
to `φ y` when `φ` is an `r`-least element of `{ψ ∈ F | ψ y ≠ 0}`, and `0` when no functional in
`F` is nonzero at `y`. -/
noncomputable def stepLinearFun (F : Set (E →ₗ[ℝ] ℝ))
    (r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop) (y : E) : ℝ :=
  @dite ℝ (∃ φ, IsLeastActive F r y φ) (Classical.propDecidable _)
    (fun h ↦ h.choose y) (fun _ ↦ 0)

/-- Evaluation of `stepLinearFun` when all functionals in `F` vanish at `y`. -/
theorem stepLinearFun_eq_zero_of_forall_eq_zero {F : Set (E →ₗ[ℝ] ℝ)}
    {r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop} {y : E} (hy : ∀ φ ∈ F, φ y = 0) :
    stepLinearFun F r y = 0 := by
  rw [stepLinearFun]
  have hno : ¬ ∃ φ, IsLeastActive F r y φ := by
    rintro ⟨φ, h⟩
    rcases isLeastActive_iff.mp h with ⟨hφF, hφy, _⟩
    exact hφy (hy φ hφF)
  exact dite_eq_right hno

/-- Evaluation of `stepLinearFun` at a vector admitting a least active functional. -/
theorem stepLinearFun_eq_of_isLeastActive {F : Set (E →ₗ[ℝ] ℝ)}
    {r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop} (hc : IsCortege F r) {y : E} {φ : E →ₗ[ℝ] ℝ}
    (hleast : IsLeastActive F r y φ) :
    stepLinearFun F r y = φ y := by
  rw [stepLinearFun]
  have hex : ∃ ψ, IsLeastActive F r y ψ := ⟨φ, hleast⟩
  rw [dite_eq_left hex]
  exact congrArg (fun (f : E →ₗ[ℝ] ℝ) ↦ f y) (hc.eq_of_isLeastActive hex.choose_spec hleast)

/-- In a cortege, `stepLinearFun F r y = 0` holds if and only if every `φ ∈ F` vanishes at `y`. -/
theorem IsCortege.stepLinearFun_eq_zero_iff {F : Set (E →ₗ[ℝ] ℝ)}
    {r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop} (hc : IsCortege F r) {y : E} :
    stepLinearFun F r y = 0 ↔ ∀ φ ∈ F, φ y = 0 := by
  refine ⟨fun h0 φ hφ ↦ ?_, stepLinearFun_eq_zero_of_forall_eq_zero⟩
  by_contra hne
  obtain ⟨ψ, hψ⟩ := hc.exists_isLeastActive ⟨φ, hφ, hne⟩
  rw [stepLinearFun_eq_of_isLeastActive hc hψ] at h0
  exact (isLeastActive_iff.mp hψ).2.1 h0

/-- Scaling property of `IsLeastActive` under nonzero scalar multiplication. -/
theorem IsLeastActive.smul {F : Set (E →ₗ[ℝ] ℝ)}
    {r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop} {y : E} {φ : E →ₗ[ℝ] ℝ} {t : ℝ} (ht : t ≠ 0)
    (h : IsLeastActive F r y φ) : IsLeastActive F r (t • y) φ := by
  rw [isLeastActive_iff] at h ⊢
  exact ⟨h.1, by simp [map_smul, smul_eq_mul, ht, h.2.1], fun ψ hψ hψt ↦
    h.2.2 ψ hψ (fun h0 ↦ hψt (by simp [map_smul, h0]))⟩

/-- Homogeneity of `stepLinearFun` for any cortege. -/
theorem IsCortege.stepLinearFun_smul {F : Set (E →ₗ[ℝ] ℝ)}
    {r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop} (hc : IsCortege F r) (t : ℝ) (y : E) :
    stepLinearFun F r (t • y) = t * stepLinearFun F r y := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [stepLinearFun_eq_zero_of_forall_eq_zero]
  · by_cases hall : ∀ φ ∈ F, φ y = 0
    · have hall' : ∀ φ ∈ F, φ (t • y) = 0 := fun φ hφ ↦ by simp [map_smul, hall φ hφ]
      rw [stepLinearFun_eq_zero_of_forall_eq_zero hall,
        stepLinearFun_eq_zero_of_forall_eq_zero hall', mul_zero]
    · push Not at hall
      obtain ⟨φ₀, hφ₀F, hφ₀y⟩ := hall
      obtain ⟨φ, hleast⟩ := hc.exists_isLeastActive ⟨φ₀, hφ₀F, hφ₀y⟩
      rw [stepLinearFun_eq_of_isLeastActive hc hleast,
        stepLinearFun_eq_of_isLeastActive hc (hleast.smul ht), map_smul, smul_eq_mul]

/-- Zero-shift invariance of `stepLinearFun`: if `u z = 0`, then `u (y + z) = u y`. -/
theorem IsCortege.stepLinearFun_add_of_eq_zero {F : Set (E →ₗ[ℝ] ℝ)}
    {r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop} (hc : IsCortege F r) {y z : E}
    (hz : stepLinearFun F r z = 0) :
    stepLinearFun F r (y + z) = stepLinearFun F r y := by
  have hzero := hc.stepLinearFun_eq_zero_iff.mp hz
  by_cases hall : ∀ φ ∈ F, φ y = 0
  · have hall' : ∀ φ ∈ F, φ (y + z) = 0 := fun φ hφ ↦ by
      rw [map_add, hall φ hφ, hzero φ hφ, add_zero]
    rw [stepLinearFun_eq_zero_of_forall_eq_zero hall,
      stepLinearFun_eq_zero_of_forall_eq_zero hall']
  · push Not at hall
    obtain ⟨φ₀, hφ₀F, hφ₀y⟩ := hall
    obtain ⟨φ, hleast⟩ := hc.exists_isLeastActive ⟨φ₀, hφ₀F, hφ₀y⟩
    have hleast_u := isLeastActive_iff.mp hleast
    have hleast' : IsLeastActive F r (y + z) φ := by
      rw [isLeastActive_iff]
      refine ⟨hleast_u.1, ?_, fun ψ hψ hψyz ↦ ?_⟩
      · rw [map_add, hzero φ hleast_u.1, add_zero]; exact hleast_u.2.1
      · refine hleast_u.2.2 ψ hψ ?_
        rwa [map_add, hzero ψ hψ, add_zero] at hψyz
    rw [stepLinearFun_eq_of_isLeastActive hc hleast,
      stepLinearFun_eq_of_isLeastActive hc hleast', map_add, hzero φ hleast_u.1, add_zero]

/-- Positivity preservation under addition for `stepLinearFun`. -/
theorem IsCortege.stepLinearFun_add_pos {F : Set (E →ₗ[ℝ] ℝ)}
    {r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop} (hc : IsCortege F r) {y z : E}
    (hy : 0 < stepLinearFun F r y) (hz : 0 < stepLinearFun F r z) :
    0 < stepLinearFun F r (y + z) := by
  have hy_ex : ∃ φ ∈ F, φ y ≠ 0 := by
    by_contra hall; push Not at hall
    rw [stepLinearFun_eq_zero_of_forall_eq_zero hall] at hy
    exact lt_irrefl 0 hy
  have hz_ex : ∃ ψ ∈ F, ψ z ≠ 0 := by
    by_contra hall; push Not at hall
    rw [stepLinearFun_eq_zero_of_forall_eq_zero hall] at hz
    exact lt_irrefl 0 hz
  obtain ⟨φy, hφy⟩ := hc.exists_isLeastActive hy_ex
  obtain ⟨φz, hφz⟩ := hc.exists_isLeastActive hz_ex
  have hval_y : 0 < φy y := by rwa [stepLinearFun_eq_of_isLeastActive hc hφy] at hy
  have hval_z : 0 < φz z := by rwa [stepLinearFun_eq_of_isLeastActive hc hφz] at hz
  have hφy_u := isLeastActive_iff.mp hφy
  have hφz_u := isLeastActive_iff.mp hφz
  rcases eq_or_ne φy φz with rfl | hne
  · have hleast : IsLeastActive F r (y + z) φy := by
      rw [isLeastActive_iff]
      refine ⟨hφy_u.1, ?_, fun ψ hψ hψyz ↦ ?_⟩
      · rw [map_add]; exact (add_pos hval_y hval_z).ne'
      · by_contra hnot
        have hψy0 : ψ y = 0 := by
          by_contra hψy; exact hnot (hφy_u.2.2 ψ hψ hψy)
        have hψz0 : ψ z = 0 := by
          by_contra hψz; exact hnot (hφz_u.2.2 ψ hψ hψz)
        exact hψyz (by rw [map_add, hψy0, hψz0, add_zero])
    rw [stepLinearFun_eq_of_isLeastActive hc hleast, map_add]
    exact add_pos hval_y hval_z
  · rcases hc.total hφy_u.1 hφz_u.1 with hyz | hzy
    · have hφy_z0 : φy z = 0 := by
        by_contra hnz
        exact hne (hc.antisymm hφy_u.1 hφz_u.1 hyz (hφz_u.2.2 φy hφy_u.1 hnz))
      have hleast : IsLeastActive F r (y + z) φy := by
        rw [isLeastActive_iff]
        refine ⟨hφy_u.1, ?_, fun ψ hψ hψyz ↦ ?_⟩
        · rw [map_add, hφy_z0, add_zero]; exact hval_y.ne'
        · by_contra hnot
          have hψy0 : ψ y = 0 := by
            by_contra hψy; exact hnot (hφy_u.2.2 ψ hψ hψy)
          have hψz0 : ψ z = 0 := by
            by_contra hψz
            have := hφz_u.2.2 ψ hψ hψz
            exact hnot (hc.trans hφy_u.1 hφz_u.1 hψ hyz this)
          exact hψyz (by rw [map_add, hψy0, hψz0, add_zero])
      rw [stepLinearFun_eq_of_isLeastActive hc hleast, map_add, hφy_z0, add_zero]
      exact hval_y
    · have hφz_y0 : φz y = 0 := by
        by_contra hnz
        exact hne (hc.antisymm hφy_u.1 hφz_u.1 (hφy_u.2.2 φz hφz_u.1 hnz) hzy)
      have hleast : IsLeastActive F r (y + z) φz := by
        rw [isLeastActive_iff]
        refine ⟨hφz_u.1, ?_, fun ψ hψ hψyz ↦ ?_⟩
        · rw [map_add, hφz_y0, zero_add]; exact hval_z.ne'
        · by_contra hnot
          have hψz0 : ψ z = 0 := by
            by_contra hψz; exact hnot (hφz_u.2.2 ψ hψ hψz)
          have hψy0 : ψ y = 0 := by
            by_contra hψy
            have := hφy_u.2.2 ψ hψ hψy
            exact hnot (hc.trans hφz_u.1 hφy_u.1 hψ hzy this)
          exact hψyz (by rw [map_add, hψy0, hψz0, add_zero])
      rw [stepLinearFun_eq_of_isLeastActive hc hleast, map_add, hφz_y0, zero_add]
      exact hval_z

end LinearMap

/-- Every cortege of linear functionals is linearly independent in `E →ₗ[ℝ] ℝ`. -/
theorem LinearMap.IsCortege.linearIndepOn {F : Set (E →ₗ[ℝ] ℝ)}
    {r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop} (h : LinearMap.IsCortege F r) :
    LinearIndepOn ℝ (fun f : E →ₗ[ℝ] ℝ ↦ f) F := by
  classical
  rw [linearIndepOn_iff]
  intro l hlF hsum
  by_contra hne
  have hsne : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  have hexMax : ∃ φ₀ ∈ l.support, ∀ ψ ∈ l.support, r ψ φ₀ := by
    suffices ∀ t : Finset (E →ₗ[ℝ] ℝ), t.Nonempty → (t : Set (E →ₗ[ℝ] ℝ)) ⊆ F →
        ∃ φ₀ ∈ t, ∀ ψ ∈ t, r ψ φ₀ from
      this l.support hsne (fun _ hx ↦ hlF hx)
    intro t htne htF
    clear hsum hne hsne hlF
    induction t using Finset.induction_on with
    | empty => simp at htne
    | @insert a s has ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs'
      · exact ⟨a, Finset.mem_insert_self a ∅, fun ψ hψ ↦ by
          rw [Finset.mem_singleton.mp hψ]
          exact h.refl (htF (Finset.mem_coe.mpr (Finset.mem_insert_self a ∅)))⟩
      · obtain ⟨b, hbs, hmax⟩ := ih hs' fun x hx ↦ htF (Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
        have haF : a ∈ F := htF (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        have hbF : b ∈ F := htF (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hbs))
        rcases h.total haF hbF with hab | hba
        · refine ⟨b, Finset.mem_insert_of_mem hbs, fun ψ hψ ↦ ?_⟩
          rcases Finset.mem_insert.mp hψ with rfl | hψs
          · exact hab
          · exact hmax ψ hψs
        · refine ⟨a, Finset.mem_insert_self a s, fun ψ hψ ↦ ?_⟩
          rcases Finset.mem_insert.mp hψ with rfl | hψs
          · exact h.refl haF
          · exact h.trans (htF (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hψs))) hbF haF
              (hmax ψ hψs) hba
  obtain ⟨φ₀, hφ₀sup, hφ₀max⟩ := hexMax
  have hφ₀F : φ₀ ∈ F := hlF (Finset.mem_coe.mpr hφ₀sup)
  obtain ⟨y, hy_least⟩ := h.exists_vector_isLeastActive hφ₀F
  rcases LinearMap.isLeastActive_iff.mp hy_least with ⟨_, hφ₀y, hleast⟩
  have hzero : ∀ ψ ∈ l.support, ψ ≠ φ₀ → ψ y = 0 := by
    intro ψ hψsup hne_ψ
    by_contra hψy
    have hψF : ψ ∈ F := hlF (Finset.mem_coe.mpr hψsup)
    exact hne_ψ (h.antisymm hψF hφ₀F (hφ₀max ψ hψsup) (hleast ψ hψF hψy))
  have heval : (Finsupp.linearCombination ℝ (fun f : E →ₗ[ℝ] ℝ ↦ f) l) y = 0 := by
    rw [hsum]; rfl
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at heval
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at heval
  have hsum_single : (∑ x ∈ l.support, l x * x y) = l φ₀ * φ₀ y := by
    rw [Finset.sum_eq_single φ₀]
    · intro ψ hψ hne_ψ
      rw [hzero ψ hψ hne_ψ, mul_zero]
    · intro habs
      exact absurd hφ₀sup habs
  rw [hsum_single] at heval
  rcases mul_eq_zero.mp heval with hc0 | hy0
  · exact Finsupp.mem_support_iff.mp hφ₀sup hc0
  · exact hφ₀y hy0

namespace Convex

private lemma toAffineMap_linear_eq (φ : E →ₗ[ℝ] ℝ) : φ.toAffineMap.linear = φ := by
  ext x
  simp

private lemma eq_linear_toAffineMap_of_apply_zero {f : E →ᵃ[ℝ] ℝ} (hf0 : f 0 = 0) :
    f = f.linear.toAffineMap := by
  ext x
  have hv := f.map_vadd 0 x
  simpa [vadd_eq_add, add_zero, hf0] using hv

/-- Equivalence between `PaperLib.StepAffine.IsStepLinear` and evaluation via a
`LinearMap.IsCortege`. -/
theorem isStepLinear_iff_exists_isCortege {u : E → ℝ} :
    PaperLib.StepAffine.IsStepLinear u ↔
      ∃ F r, LinearMap.IsCortege F r ∧ u = LinearMap.stepLinearFun F r := by
  classical
  rw [PaperLib.StepAffine.isStepLinear_iff]
  constructor
  · rintro ⟨ℱ, hlin, rfl⟩
    let F : Set (E →ₗ[ℝ] ℝ) := (fun f : E →ᵃ[ℝ] ℝ ↦ f.linear) '' ℱ.carrier
    let r : (E →ₗ[ℝ] ℝ) → (E →ₗ[ℝ] ℝ) → Prop := fun φ ψ ↦
      ∃ f g : ℱ.carrier, f.1.linear = φ ∧ g.1.linear = ψ ∧ ℱ.order.le f g
    have hinj : ∀ f g : ℱ.carrier, f.1.linear = g.1.linear → f = g := by
      intro f g hfg
      apply Subtype.ext
      rw [eq_linear_toAffineMap_of_apply_zero (hlin f.1 f.2),
        eq_linear_toAffineMap_of_apply_zero (hlin g.1 g.2), hfg]
    have hval : ∀ f : ℱ.carrier, ∀ y : E, f.1.linear y = (f : E →ᵃ[ℝ] ℝ) y := by
      intro f y
      have hv := f.1.map_vadd 0 y
      simpa only [vadd_eq_add, add_zero, hlin f.1 f.2] using hv.symm
    have hr_iff : ∀ f g : ℱ.carrier, r f.1.linear g.1.linear ↔ ℱ.order.le f g := by
      intro f g
      refine ⟨fun ⟨f', g', hf', hg', hle⟩ ↦ ?_, fun hle ↦ ⟨f, g, rfl, rfl, hle⟩⟩
      rwa [hinj f' f hf', hinj g' g hg'] at hle
    have hc : LinearMap.IsCortege F r := by
      rw [LinearMap.isCortege_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro _ ⟨f, hf, rfl⟩
        exact (hr_iff ⟨f, hf⟩ ⟨f, hf⟩).mpr (ℱ.order.le_refl ⟨f, hf⟩)
      · rintro _ _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩ hfg hgh
        rw [hr_iff ⟨f, hf⟩ ⟨g, hg⟩] at hfg
        rw [hr_iff ⟨g, hg⟩ ⟨h, hh⟩] at hgh
        exact (hr_iff ⟨f, hf⟩ ⟨h, hh⟩).mpr (ℱ.order.le_trans _ _ _ hfg hgh)
      · rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩ hfg hgf
        rw [hr_iff ⟨f, hf⟩ ⟨g, hg⟩] at hfg
        rw [hr_iff ⟨g, hg⟩ ⟨f, hf⟩] at hgf
        exact congrArg (fun k : ℱ.carrier ↦ k.1.linear) (ℱ.order.le_antisymm _ _ hfg hgf)
      · rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
        rw [hr_iff ⟨f, hf⟩ ⟨g, hg⟩, hr_iff ⟨g, hg⟩ ⟨f, hf⟩]
        exact ℱ.order.le_total ⟨f, hf⟩ ⟨g, hg⟩
      · rintro y ⟨_, ⟨f, hf, rfl⟩, hfy⟩
        rw [hval ⟨f, hf⟩ y] at hfy
        obtain ⟨f₀, hf₀_ne, hf₀_min⟩ := ℱ.exists_min_ne_zero y ⟨f, hf⟩ hfy
        refine ⟨f₀.1.linear, LinearMap.isLeastActive_iff.mpr ⟨⟨f₀.1, f₀.2, rfl⟩, ?_, ?_⟩⟩
        · rwa [hval f₀ y]
        · rintro _ ⟨g, hg, rfl⟩ hgy
          rw [hval ⟨g, hg⟩ y] at hgy
          exact (hr_iff f₀ ⟨g, hg⟩).mpr (hf₀_min ⟨g, hg⟩ hgy)
      · rintro _ ⟨f, hf, rfl⟩
        obtain ⟨y, hy_pre, hy_val⟩ := ℱ.surjOn_prefixZero ⟨f, hf⟩ (Set.mem_univ (1 : ℝ))
        refine ⟨y, LinearMap.isLeastActive_iff.mpr ⟨⟨f, hf, rfl⟩, ?_, ?_⟩⟩
        · rw [hval ⟨f, hf⟩ y, hy_val]
          exact one_ne_zero
        · rintro _ ⟨g, hg, rfl⟩ hgy
          rw [hr_iff ⟨f, hf⟩ ⟨g, hg⟩]
          by_contra hnot
          have hlt : ℱ.order.lt ⟨g, hg⟩ ⟨f, hf⟩ :=
            (ℱ.order.lt_iff_le_not_ge ⟨g, hg⟩ ⟨f, hf⟩).mpr
              ⟨(ℱ.order.le_total ⟨f, hf⟩ ⟨g, hg⟩).resolve_left hnot, hnot⟩
          have h0 : (g : E →ᵃ[ℝ] ℝ) y = 0 := hy_pre ⟨g, hg⟩ hlt
          rw [hval ⟨g, hg⟩ y] at hgy
          exact hgy h0
    refine ⟨F, r, hc, ?_⟩
    ext y
    by_cases hall : ∀ f : ℱ.carrier, (f : E →ᵃ[ℝ] ℝ) y = 0
    · rw [ℱ.stepEval_eq_zero_of_forall_eq_zero hall,
        LinearMap.stepLinearFun_eq_zero_of_forall_eq_zero]
      rintro _ ⟨f, hf, rfl⟩
      rw [hval ⟨f, hf⟩ y]
      exact hall ⟨f, hf⟩
    · push Not at hall
      obtain ⟨f₁, hf₁⟩ := hall
      obtain ⟨f₀, hf₀_ne, hf₀_min⟩ := ℱ.exists_min_ne_zero y f₁ hf₁
      have hleast : LinearMap.IsLeastActive F r y f₀.1.linear := by
        rw [LinearMap.isLeastActive_iff]
        refine ⟨⟨f₀.1, f₀.2, rfl⟩, by rwa [hval f₀ y], ?_⟩
        rintro _ ⟨g, hg, rfl⟩ hgy
        rw [hval ⟨g, hg⟩ y] at hgy
        exact (hr_iff f₀ ⟨g, hg⟩).mpr (hf₀_min ⟨g, hg⟩ hgy)
      rw [ℱ.stepEval_eq_of_isMin hf₀_ne hf₀_min,
        LinearMap.stepLinearFun_eq_of_isLeastActive hc hleast, hval f₀ y]
  · rintro ⟨F, r, hc, rfl⟩
    let C : Set (E →ᵃ[ℝ] ℝ) := (fun φ : E →ₗ[ℝ] ℝ ↦ φ.toAffineMap) '' F
    have hmem_lin : ∀ f : C, f.1.linear ∈ F ∧ f.1 = f.1.linear.toAffineMap := by
      rintro ⟨f, φ, hφ, rfl⟩
      exact ⟨by simpa using hφ, by simp⟩
    let ord : LinearOrder C :=
      { le := fun f g ↦ r f.1.linear g.1.linear
        le_refl := fun f ↦ hc.refl (hmem_lin f).1
        le_trans := fun f g h ↦ hc.trans (hmem_lin f).1 (hmem_lin g).1 (hmem_lin h).1
        le_antisymm := fun f g hfg hgf ↦ by
          apply Subtype.ext
          have heq := hc.antisymm (hmem_lin f).1 (hmem_lin g).1 hfg hgf
          rw [(hmem_lin f).2, (hmem_lin g).2, heq]
        le_total := fun f g ↦ hc.total (hmem_lin f).1 (hmem_lin g).1
        toDecidableLE := Classical.decRel _ }
    let ℱ : PaperLib.StepAffine.AffineCortege E :=
      { carrier := C
        order := ord
        surjOn_prefixZero := fun f c _ ↦ by
          have hφF : f.1.linear ∈ F := (hmem_lin f).1
          have himg := hc.image_cortegeSubspace_eq_univ hφF
          have hc_mem : c ∈ f.1.linear '' (LinearMap.cortegeSubspace F r f.1.linear : Set E) := by
            rw [himg]; exact Set.mem_univ c
          obtain ⟨y, hy_sub, hy_eq⟩ := hc_mem
          refine ⟨y, fun g hlt ↦ ?_, ?_⟩
          · have hlt' : r g.1.linear f.1.linear ∧ ¬ r f.1.linear g.1.linear :=
              (ord.lt_iff_le_not_ge g f).mp hlt
            have hne : g.1.linear ≠ f.1.linear := fun heq ↦
              hlt'.2 (by rw [heq]; exact hc.refl hφF)
            have h0 := (LinearMap.mem_cortegeSubspace_iff.mp hy_sub) g.1.linear
              (hmem_lin g).1 hlt'.1 hne
            have hg_eq := (hmem_lin g).2
            change (g : E →ᵃ[ℝ] ℝ) y = 0
            rw [hg_eq]
            simpa using h0
          · rw [(hmem_lin f).2]
            simpa using hy_eq
        exists_min_ne_zero := fun x f hfx ↦ by
          have hφx : f.1.linear x ≠ 0 := by
            intro h0
            apply hfx
            rw [(hmem_lin f).2]
            simpa using h0
          obtain ⟨φ₀, hleast⟩ := hc.exists_isLeastActive ⟨f.1.linear, (hmem_lin f).1, hφx⟩
          rcases LinearMap.isLeastActive_iff.mp hleast with ⟨hφ₀F, hφ₀x, hmin⟩
          let f₀ : C := ⟨φ₀.toAffineMap, φ₀, hφ₀F, rfl⟩
          refine ⟨f₀, by simpa [f₀] using hφ₀x, fun g hgx ↦ ?_⟩
          have hgx' : g.1.linear x ≠ 0 := by
            intro h0
            apply hgx
            rw [(hmem_lin g).2]
            simpa using h0
          change r f₀.1.linear g.1.linear
          simpa [f₀, toAffineMap_linear_eq] using hmin g.1.linear (hmem_lin g).1 hgx' }
    have hlin : ℱ.IsLinear := by
      rintro f ⟨φ, _, rfl⟩
      simp
    refine ⟨ℱ, hlin, ?_⟩
    ext y
    by_cases hall : ∀ φ ∈ F, φ y = 0
    · rw [LinearMap.stepLinearFun_eq_zero_of_forall_eq_zero hall]
      symm
      refine ℱ.stepEval_eq_zero_of_forall_eq_zero ?_
      rintro ⟨_, φ, hφ, rfl⟩
      simpa using hall φ hφ
    · push Not at hall
      obtain ⟨φ₁, hφ₁F, hφ₁y⟩ := hall
      obtain ⟨φ₀, hleast⟩ := hc.exists_isLeastActive ⟨φ₁, hφ₁F, hφ₁y⟩
      rcases LinearMap.isLeastActive_iff.mp hleast with ⟨hφ₀F, hφ₀y, hmin⟩
      let f₀ : ℱ.carrier := ⟨φ₀.toAffineMap, φ₀, hφ₀F, rfl⟩
      rw [LinearMap.stepLinearFun_eq_of_isLeastActive hc hleast]
      symm
      have hf₀_ne : (f₀ : E →ᵃ[ℝ] ℝ) y ≠ 0 := by simpa [f₀] using hφ₀y
      have hf₀_min : ∀ g : ℱ.carrier, (g : E →ᵃ[ℝ] ℝ) y ≠ 0 → ℱ.order.le f₀ g := by
        intro g hgy
        have hgy' : g.1.linear y ≠ 0 := by
          intro h0
          apply hgy
          rw [(hmem_lin g).2]
          simpa using h0
        change r f₀.1.linear g.1.linear
        simpa [f₀, toAffineMap_linear_eq] using hmin g.1.linear (hmem_lin g).1 hgy'
      rw [ℱ.stepEval_eq_of_isMin hf₀_ne hf₀_min]
      simp [f₀]

/-- Every step-linear function is homogeneous (`u (t • y) = t * u y` for all `t : ℝ`). -/
theorem IsStepLinear.map_smul {u : E → ℝ} (hu : PaperLib.StepAffine.IsStepLinear u) (t : ℝ)
    (y : E) : u (t • y) = t * u y := by
  obtain ⟨F, r, hc, rfl⟩ := isStepLinear_iff_exists_isCortege.mp hu
  exact hc.stepLinearFun_smul t y

/-- Every step-linear function satisfies `u (-y) = -(u y)`. -/
theorem IsStepLinear.map_neg {u : E → ℝ} (hu : PaperLib.StepAffine.IsStepLinear u) (y : E) :
    u (-y) = -u y := by
  simpa using IsStepLinear.map_smul hu (-1) y

/-- For any step-linear function `u`, `u z = 0 → u (y + z) = u y`. -/
theorem IsStepLinear.add_of_eq_zero {u : E → ℝ} (hu : PaperLib.StepAffine.IsStepLinear u)
    {y z : E} (hz : u z = 0) : u (y + z) = u y := by
  obtain ⟨F, r, hc, rfl⟩ := isStepLinear_iff_exists_isCortege.mp hu
  exact hc.stepLinearFun_add_of_eq_zero hz

/-- For any step-linear function `u`, `0 < u y → 0 < u z → 0 < u (y + z)`. -/
theorem IsStepLinear.add_pos {u : E → ℝ} (hu : PaperLib.StepAffine.IsStepLinear u) {y z : E}
    (hy : 0 < u y) (hz : 0 < u z) : 0 < u (y + z) := by
  obtain ⟨F, r, hc, rfl⟩ := isStepLinear_iff_exists_isCortege.mp hu
  exact hc.stepLinearFun_add_pos hy hz

/-- The zero function on `E` is step-linear (represented by the empty cortege). -/
theorem isStepLinear_zero : PaperLib.StepAffine.IsStepLinear (0 : E → ℝ) := by
  rw [isStepLinear_iff_exists_isCortege]
  refine ⟨∅, fun _ _ ↦ False, LinearMap.isCortege_iff.mpr ?_, ?_⟩
  · refine ⟨fun _ h ↦ False.elim h, fun _ _ _ h ↦ False.elim h, fun _ _ h ↦ False.elim h,
      fun _ _ h ↦ False.elim h, fun _ ⟨_, h, _⟩ ↦ False.elim h, fun _ h ↦ False.elim h⟩
  · ext y
    exact (LinearMap.stepLinearFun_eq_zero_of_forall_eq_zero (fun _ h ↦ False.elim h)).symm

/-- Every linear functional `φ : E →ₗ[ℝ] ℝ` is step-linear. -/
theorem isStepLinear_linearMap (φ : E →ₗ[ℝ] ℝ) :
    PaperLib.StepAffine.IsStepLinear (φ : E → ℝ) := by
  by_cases hφ : φ = 0
  · rw [hφ, show ((0 : E →ₗ[ℝ] ℝ) : E → ℝ) = 0 from rfl]
    exact isStepLinear_zero
  · have hc : LinearMap.IsCortege ({φ} : Set (E →ₗ[ℝ] ℝ)) (fun _ _ ↦ True) :=
      LinearMap.isCortege_singleton hφ
    rw [isStepLinear_iff_exists_isCortege]
    refine ⟨{φ}, fun _ _ ↦ True, hc, ?_⟩
    ext y
    by_cases hy : φ y = 0
    · rw [hy, LinearMap.stepLinearFun_eq_zero_of_forall_eq_zero]
      intro ψ hψ
      rw [hψ, hy]
    · symm
      exact LinearMap.stepLinearFun_eq_of_isLeastActive hc
        (LinearMap.isLeastActive_iff.mpr ⟨rfl, hy, fun _ _ _ ↦ trivial⟩)

end Convex

end CortegeAndStepLinear

/-! ### Concrete Infinite-Dimensional Examples -/

section Examples

/-- Coordinate evaluation linear functional `f ↦ f i` on `ℕ →₀ ℝ`. -/
def LinearMap.finsuppCoord (i : ℕ) : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ where
  toFun f := f i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation rule for `LinearMap.finsuppCoord`. -/
@[simp, grind =]
theorem LinearMap.finsuppCoord_apply (i : ℕ) (f : ℕ →₀ ℝ) :
    LinearMap.finsuppCoord i f = f i := by rfl

/-- Injective family of coordinate functionals on the infinite-dimensional space `ℕ →₀ ℝ` forms a
cortege ordered by index order `i ≤ j`. -/
theorem LinearMap.isCortege_finsuppCoord :
    LinearMap.IsCortege (Set.range LinearMap.finsuppCoord)
      (fun φ ψ ↦ ∃ i j : ℕ, LinearMap.finsuppCoord i = φ ∧ LinearMap.finsuppCoord j = ψ ∧
        i ≤ j) := by
  have hinj : Function.Injective LinearMap.finsuppCoord := by
    intro i j hij
    have h1 := congrArg (fun (L : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ) ↦ L (Finsupp.single i 1)) hij
    simp only [finsuppCoord_apply, Finsupp.single_eq_same] at h1
    by_contra hne
    have h0 : (Finsupp.single i (1 : ℝ)) j = 0 := Finsupp.single_eq_of_ne (Ne.symm hne)
    linarith
  rw [LinearMap.isCortege_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨i, i, rfl, rfl, le_rfl⟩
  · rintro _ _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨k, rfl⟩ ⟨i₁, j₁, hi₁, hj₁, hij⟩ ⟨j₂, k₂, hj₂, hk₂, hjk⟩
    obtain rfl := hinj hi₁
    obtain rfl := hinj hj₁
    obtain rfl := hinj hj₂
    obtain rfl := hinj hk₂
    exact ⟨i₁, k₂, rfl, rfl, hij.trans hjk⟩
  · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨i₁, j₁, hi₁, hj₁, hij⟩ ⟨j₂, i₂, hj₂, hi₂, hji⟩
    obtain rfl := hinj hi₁
    obtain rfl := hinj hj₁
    obtain rfl := hinj hj₂
    obtain rfl := hinj hi₂
    rw [le_antisymm hij hji]
  · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    rcases le_total i j with hij | hji
    · exact Or.inl ⟨i, j, rfl, rfl, hij⟩
    · exact Or.inr ⟨j, i, rfl, rfl, hji⟩
  · intro f ⟨_, ⟨i, rfl⟩, hfi⟩
    have hsne : f.support.Nonempty := ⟨i, Finsupp.mem_support_iff.mpr hfi⟩
    let i₀ : ℕ := f.support.min' hsne
    refine ⟨LinearMap.finsuppCoord i₀, LinearMap.isLeastActive_iff.mpr ⟨⟨i₀, rfl⟩, ?_, ?_⟩⟩
    · simp only [finsuppCoord_apply]
      exact Finsupp.mem_support_iff.mp (Finset.min'_mem f.support hsne)
    · rintro _ ⟨j, rfl⟩ hfj
      exact ⟨i₀, j, rfl, rfl, Finset.min'_le f.support j (Finsupp.mem_support_iff.mpr hfj)⟩
  · rintro _ ⟨i, rfl⟩
    refine ⟨Finsupp.single i 1, LinearMap.isLeastActive_iff.mpr ⟨⟨i, rfl⟩, by simp, ?_⟩⟩
    rintro _ ⟨j, rfl⟩ hfj
    have hij : i = j := by
      by_contra hne
      exact hfj (by simp [Finsupp.single_eq_of_ne (Ne.symm hne)])
    subst hij
    exact ⟨i, i, rfl, rfl, le_rfl⟩

/-- Evaluation of the coordinate-cortege step-linear function on `ℕ →₀ ℝ` at `Finsupp.single k c`
equals `c`. -/
theorem LinearMap.stepLinearFun_finsuppCoord_single (k : ℕ) (c : ℝ) :
    LinearMap.stepLinearFun (Set.range LinearMap.finsuppCoord)
      (fun φ ψ ↦ ∃ i j : ℕ, LinearMap.finsuppCoord i = φ ∧ LinearMap.finsuppCoord j = ψ ∧
        i ≤ j)
      (Finsupp.single k c) = c := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [Finsupp.single_zero]
    exact stepLinearFun_eq_zero_of_forall_eq_zero fun φ _ ↦ map_zero φ
  · have hleast : LinearMap.IsLeastActive (Set.range LinearMap.finsuppCoord)
        (fun φ ψ ↦ ∃ i j : ℕ, LinearMap.finsuppCoord i = φ ∧ LinearMap.finsuppCoord j = ψ ∧
          i ≤ j)
        (Finsupp.single k c) (LinearMap.finsuppCoord k) := by
      rw [LinearMap.isLeastActive_iff]
      refine ⟨⟨k, rfl⟩, by simp [hc], ?_⟩
      rintro _ ⟨j, rfl⟩ hfj
      have hkj : k = j := by
        by_contra hne
        exact hfj (by simp [Finsupp.single_eq_of_ne (Ne.symm hne)])
      subst hkj
      exact ⟨k, k, rfl, rfl, le_rfl⟩
    simpa using stepLinearFun_eq_of_isLeastActive isCortege_finsuppCoord hleast

end Examples
