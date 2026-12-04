/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.C0DirectSum.Defs
public import TauCeti.Analysis.Normed.Algebra.ApproximateDiagonal
public import TauCeti.Analysis.Normed.Lp.MapCLM
public import TauCeti.Analysis.Normed.Module.Dual.Bimodule
public import TauCeti.Analysis.Normed.Module.Dual.Functoriality
public import TauCeti.Analysis.Normed.Module.Essential
public import TauCeti.Analysis.Normed.Module.Quotient
public import TauCeti.Analysis.Normed.Module.Unitization.Basic
public import TauCeti.Analysis.Normed.Ring.TwoSidedIdeal

import TauCeti.Analysis.Normed.Module.Dual.Invariant

/-!
# Contractive Banach Modules, Conditional Unitization, and Essential–Faithful Duality

Foundations for contractive left and right Banach modules over (not necessarily unital) normed and
Banach algebras under standard Lean axioms:

1. **One-sided identities paired with opposite approximate identities**: a left identity paired with
   a proper right approximate identity is a two-sided identity of norm `lim ‖e‖`, and dually.
2. **Conditional unitization `CondUnitization 𝕜 A` (`A_×`)**: realized canonically as the quotient
   `WithLp 1 (Unitization 𝕜 A) ⧸ condUnitizationIdeal 𝕜 A` by a closed two-sided ideal (equal to
   `⊥` when `A` has no norm-one identity, and identifying `(1, 0)` with `(0, e)` when `e` is the
   unique norm-one two-sided identity of `A`), carrying an unconditional `NormOneClass` unital
   normed algebra structure and isometric multiplicative inclusion `inrL`.
3. **Contractive left and right Banach `A`-modules** (`BanachLeftModule`, `BanachRightModule`):
   bilinear actions of operator norm at most `1`, closed under submodules, quotients, operator
   spaces (`X →L[𝕜] E`, `E →L[𝕜] X`, `StrongDual 𝕜 X`), `lp` and `C0DirectSum` direct sums,
   `CompletedProjectiveTensor`, and unital extension to `WithLp 1 (Unitization 𝕜 A)`.
4. **Essential, faithful, and annihilator modules**: quotient `X ⧸ essentialLeftSubmodule` is an
   annihilator module, and over `ℝ` or `ℂ`, `X` is essential if and only if `StrongDual 𝕜 X` is
   faithful.

## Main declarations

* `BanachAlgebra.isRightId_of_isLeftId_of_tendsto_mul_right`,
  `BanachAlgebra.isLeftId_of_isRightId_of_tendsto_mul_left`,
  `BanachAlgebra.HasNormOneIdentity`, `BanachAlgebra.CondUnitization`.
* `BanachAlgebra.BanachLeftModule`, `BanachAlgebra.BanachRightModule`,
  `BanachAlgebra.IsUnitalLeftModule`, `BanachAlgebra.IsUnitalRightModule`.
* `BanachAlgebra.essentialLeftSubmodule`, `BanachAlgebra.annihilatorLeftSubmodule`,
  `BanachAlgebra.IsEssentialLeftModule`, `BanachAlgebra.IsFaithfulLeftModule`,
  `BanachAlgebra.IsAnnihilatorLeftModule`,
  `BanachAlgebra.isAnnihilatorLeftModule_quotient_essential`,
  `BanachAlgebra.isEssentialLeftModule_iff_isFaithfulRightModule_strongDual`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal lp TensorProduct

namespace BanachAlgebra

/-! ### 1. One-sided identities paired with opposite approximate identities -/

section OneSidedIdentity

/-- If `p` is a left identity (`p * a = a`) in a topological semigroup `A` and `l` is a right
approximate identity (`a * e → a` along `l`), then `l` converges directly to `p`. -/
theorem tendsto_of_isLeftId_of_tendsto_mul_right {A : Type*} [TopologicalSpace A] [Semigroup A]
    {p : A} (hp : ∀ a : A, p * a = a) {l : Filter A}
    (hr : ∀ a : A, Tendsto (fun e ↦ a * e) l (𝓝 a)) :
    Tendsto id l (𝓝 p) := by
  change Tendsto (fun e ↦ e) l (𝓝 p)
  simpa only [hp] using hr p

/-- If `p` is a left identity in a Hausdorff semigroup `A` admitting a proper right approximate
identity `l`, then `p` is also a right identity (`a * p = a`). -/
theorem isRightId_of_isLeftId_of_tendsto_mul_right {A : Type*} [TopologicalSpace A] [T2Space A]
    [Semigroup A] {p : A} (hp : ∀ a : A, p * a = a) {l : Filter A} [l.NeBot]
    (hr : ∀ a : A, Tendsto (fun e ↦ a * e) l (𝓝 a)) (a : A) :
    a * p = a := by
  have h1 : Tendsto (fun e ↦ a * e) l (𝓝 (a * p)) := by
    have heq : (fun e ↦ a * e) = fun e ↦ (a * p) * e := funext fun e ↦ by rw [mul_assoc, hp e]
    rw [heq]
    exact hr (a * p)
  exact tendsto_nhds_unique h1 (hr a)

/-- Under `tendsto_of_isLeftId_of_tendsto_mul_right` in a normed ring, `‖e‖ → ‖p‖` along `l`. -/
theorem tendsto_norm_of_isLeftId_of_tendsto_mul_right {A : Type*} [NonUnitalNormedRing A]
    {p : A} (hp : ∀ a : A, p * a = a) {l : Filter A}
    (hr : ∀ a : A, Tendsto (fun e ↦ a * e) l (𝓝 a)) :
    Tendsto (fun e ↦ ‖e‖) l (𝓝 ‖p‖) :=
  (tendsto_of_isLeftId_of_tendsto_mul_right hp hr).norm

/-- Dual version: a right identity `p` (`a * p = a`) paired with a left approximate identity `l`
(`e * a → a`) forces `l` to converge to `p`. -/
theorem tendsto_of_isRightId_of_tendsto_mul_left {A : Type*} [TopologicalSpace A] [Semigroup A]
    {p : A} (hp : ∀ a : A, a * p = a) {l : Filter A}
    (hl : ∀ a : A, Tendsto (fun e ↦ e * a) l (𝓝 a)) :
    Tendsto id l (𝓝 p) := by
  change Tendsto (fun e ↦ e) l (𝓝 p)
  simpa only [hp] using hl p

/-- Dual version: a right identity `p` in a Hausdorff semigroup admitting a proper left approximate
identity is a two-sided identity (`p * a = a`). -/
theorem isLeftId_of_isRightId_of_tendsto_mul_left {A : Type*} [TopologicalSpace A] [T2Space A]
    [Semigroup A] {p : A} (hp : ∀ a : A, a * p = a) {l : Filter A} [l.NeBot]
    (hl : ∀ a : A, Tendsto (fun e ↦ e * a) l (𝓝 a)) (a : A) :
    p * a = a := by
  have h1 : Tendsto (fun e ↦ e * a) l (𝓝 (p * a)) := by
    have heq : (fun e ↦ e * a) = fun e ↦ e * (p * a) := funext fun e ↦ by rw [← mul_assoc, hp e]
    rw [heq]
    exact hl (p * a)
  exact tendsto_nhds_unique h1 (hl a)

/-- Dual norm limit: under `isLeftId_of_isRightId_of_tendsto_mul_left`, `‖e‖ → ‖p‖` along `l`. -/
theorem tendsto_norm_of_isRightId_of_tendsto_mul_left {A : Type*} [NonUnitalNormedRing A]
    {p : A} (hp : ∀ a : A, a * p = a) {l : Filter A}
    (hl : ∀ a : A, Tendsto (fun e ↦ e * a) l (𝓝 a)) :
    Tendsto (fun e ↦ ‖e‖) l (𝓝 ‖p‖) :=
  (tendsto_of_isRightId_of_tendsto_mul_left hp hl).norm

end OneSidedIdentity

/-! ### 2. Conditional unitization `CondUnitization 𝕜 A` (`A_×`) -/

section CondUnitization

/-- A non-unital seminormed ring `A` has an **identity of norm one** if there exists an element
`e : A` with `‖e‖ = 1` satisfying `e * a = a` and `a * e = a` for all `a : A`. -/
def HasNormOneIdentity (A : Type*) [NonUnitalSeminormedRing A] : Prop :=
  ∃ e : A, (∀ a : A, e * a = a) ∧ (∀ a : A, a * e = a) ∧ ‖e‖ = 1

/-- Closed two-sided ideal of `WithLp 1 (Unitization 𝕜 A)` cutting out `CondUnitization 𝕜 A`:
equals `𝕜 ∙ (1, -e)` when `A` has a norm-one two-sided identity `e`, and `⊥` otherwise. -/
def condUnitizationIdeal (𝕜 A : Type*) [NormedField 𝕜] [NonUnitalNormedRing A]
    [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] :
    TwoSidedIdeal (WithLp 1 (Unitization 𝕜 A)) :=
  TwoSidedIdeal.mk'
    {u : WithLp 1 (Unitization 𝕜 A) | u = 0 ∨ ∃ e : A,
      (∀ a : A, e * a = a) ∧ (∀ a : A, a * e = a) ∧ ‖e‖ = 1 ∧
        (WithLp.ofLp u).fst • e + (WithLp.ofLp u).snd = 0}
    (Or.inl rfl)
    (fun {u v} hu hv ↦ by
      rcases hu with rfl | ⟨e₁, hl₁, hr₁, he₁, hu0⟩
      · simpa using hv
      rcases hv with rfl | ⟨e₂, hl₂, hr₂, _, hv0⟩
      · exact Or.inr ⟨e₁, hl₁, hr₁, he₁, by simpa using hu0⟩
      · have he : e₁ = e₂ := by rw [← hr₁ e₂, hl₂ e₁]
        subst he
        refine Or.inr ⟨e₁, hl₁, hr₁, he₁, ?_⟩
        change ((WithLp.ofLp u).fst + (WithLp.ofLp v).fst) • e₁ +
          ((WithLp.ofLp u).snd + (WithLp.ofLp v).snd) = 0
        rw [add_smul]
        calc (WithLp.ofLp u).fst • e₁ + (WithLp.ofLp v).fst • e₁ +
              ((WithLp.ofLp u).snd + (WithLp.ofLp v).snd)
            = ((WithLp.ofLp u).fst • e₁ + (WithLp.ofLp u).snd) +
                ((WithLp.ofLp v).fst • e₁ + (WithLp.ofLp v).snd) := by abel
          _ = 0 := by rw [hu0, hv0, add_zero])
    (fun {u} hu ↦ by
      rcases hu with rfl | ⟨e, hl, hr, he1, hu0⟩
      · exact Or.inl neg_zero
      · refine Or.inr ⟨e, hl, hr, he1, ?_⟩
        change (-(WithLp.ofLp u).fst) • e + (-(WithLp.ofLp u).snd) = 0
        rw [neg_smul, ← neg_add, hu0, neg_zero])
    (fun {w u} hu ↦ by
      rcases hu with rfl | ⟨e, hl, hr, he1, hu0⟩
      · exact Or.inl (mul_zero w)
      · refine Or.inr ⟨e, hl, hr, he1, ?_⟩
        have husnd : (WithLp.ofLp u).snd = -((WithLp.ofLp u).fst • e) :=
          eq_neg_of_add_eq_zero_right hu0
        change ((WithLp.ofLp w).fst * (WithLp.ofLp u).fst) • e +
          ((WithLp.ofLp w).fst • (WithLp.ofLp u).snd + (WithLp.ofLp u).fst • (WithLp.ofLp w).snd +
            (WithLp.ofLp w).snd * (WithLp.ofLp u).snd) = 0
        rw [husnd, mul_neg, mul_smul_comm, hr ((WithLp.ofLp w).snd), smul_neg, mul_smul]
        abel)
    (fun {u w} hu ↦ by
      rcases hu with rfl | ⟨e, hl, hr, he1, hu0⟩
      · exact Or.inl (zero_mul w)
      · refine Or.inr ⟨e, hl, hr, he1, ?_⟩
        have husnd : (WithLp.ofLp u).snd = -((WithLp.ofLp u).fst • e) :=
          eq_neg_of_add_eq_zero_right hu0
        change ((WithLp.ofLp u).fst * (WithLp.ofLp w).fst) • e +
          ((WithLp.ofLp u).fst • (WithLp.ofLp w).snd + (WithLp.ofLp w).fst • (WithLp.ofLp u).snd +
            (WithLp.ofLp u).snd * (WithLp.ofLp w).snd) = 0
        rw [husnd, neg_mul, smul_mul_assoc, hl ((WithLp.ofLp w).snd), smul_neg,
          mul_comm ((WithLp.ofLp u).fst), mul_smul]
        abel)

theorem mem_condUnitizationIdeal_iff {𝕜 A : Type*} [NormedField 𝕜] [NonUnitalNormedRing A]
    [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    {u : WithLp 1 (Unitization 𝕜 A)} :
    u ∈ condUnitizationIdeal 𝕜 A ↔ u = 0 ∨ ∃ e : A,
      (∀ a : A, e * a = a) ∧ (∀ a : A, a * e = a) ∧ ‖e‖ = 1 ∧
        (WithLp.ofLp u).fst • e + (WithLp.ofLp u).snd = 0 := by
  simp [condUnitizationIdeal]

/-- Closedness of `condUnitizationIdeal 𝕜 A` in `WithLp 1 (Unitization 𝕜 A)`. -/
instance instIsClosedCondUnitizationIdeal (𝕜 A : Type*) [NormedField 𝕜] [NonUnitalNormedRing A]
    [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] :
    IsClosed (condUnitizationIdeal 𝕜 A : Set (WithLp 1 (Unitization 𝕜 A))) := by
  classical
  by_cases h : HasNormOneIdentity A
  · obtain ⟨e, hl, hr, he1⟩ := h
    let fstL : WithLp 1 (Unitization 𝕜 A) →L[𝕜] 𝕜 :=
      ((Unitization.fstHom 𝕜 A).toLinearMap.comp
        (WithLp.linearEquiv 1 𝕜 (Unitization 𝕜 A)).toLinearMap).mkContinuous 1 fun u ↦ by
          rw [one_mul, WithLp.unitization_norm_def]
          exact le_add_of_nonneg_right (norm_nonneg _)
    let evalMap : WithLp 1 (Unitization 𝕜 A) →L[𝕜] A :=
      fstL.smulRight e + WithLp.unitizationSndL 𝕜 A
    have heq : (condUnitizationIdeal 𝕜 A : Set (WithLp 1 (Unitization 𝕜 A))) =
        {u | evalMap u = 0} := by
      ext u
      rw [SetLike.mem_coe, mem_condUnitizationIdeal_iff]
      constructor
      · rintro (rfl | ⟨e', hl', _, _, hu0⟩)
        · simp [evalMap]
        · have hee' : e = e' := by rw [← hr e', hl' e]
          simpa [evalMap, fstL, hee'] using hu0
      · intro hu0
        exact Or.inr ⟨e, hl, hr, he1, by simpa [evalMap, fstL] using hu0⟩
    rw [heq]
    exact isClosed_eq evalMap.continuous continuous_const
  · have heq : (condUnitizationIdeal 𝕜 A : Set (WithLp 1 (Unitization 𝕜 A))) = {0} := by
      ext u
      rw [SetLike.mem_coe, mem_condUnitizationIdeal_iff]
      constructor
      · rintro (rfl | ⟨e, hl, hr, he1, -⟩)
        · rfl
        · exact (h ⟨e, hl, hr, he1⟩).elim
      · rintro rfl; exact Or.inl rfl
    rw [heq]
    exact isClosed_singleton

/-- The **conditional unitization** `A_×` of a non-unital normed `𝕜`-algebra `A`: equals the normed
quotient algebra `WithLp 1 (Unitization 𝕜 A) ⧸ condUnitizationIdeal 𝕜 A`, canonically isometric and
multiplicatively isomorphic to `A` when `HasNormOneIdentity A` holds, and to
`WithLp 1 (Unitization 𝕜 A)` (`A_+`) otherwise. -/
abbrev CondUnitization (𝕜 A : Type*) [NormedField 𝕜] [NonUnitalNormedRing A]
    [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] : Type _ :=
  WithLp 1 (Unitization 𝕜 A) ⧸ condUnitizationIdeal 𝕜 A

namespace CondUnitization

section API

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

theorem mk_condUnitizationIdeal_smul (r : 𝕜) (u : WithLp 1 (Unitization 𝕜 A)) :
    TwoSidedIdeal.Quotient.mk (condUnitizationIdeal 𝕜 A) (r • u) =
      r • TwoSidedIdeal.Quotient.mk (condUnitizationIdeal 𝕜 A) u := by
  let mkAlg : WithLp 1 (Unitization 𝕜 A) →ₐ[𝕜] CondUnitization 𝕜 A :=
    Ideal.Quotient.mkₐ 𝕜 (condUnitizationIdeal 𝕜 A).asIdeal
  rw [← TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk,
    ← TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk]
  exact map_smul mkAlg r u

variable (𝕜 A) in
/-- Canonical isometric `𝕜`-linear embedding `A →ₗᵢ[𝕜] CondUnitization 𝕜 A`. -/
def inrLI : A →ₗᵢ[𝕜] CondUnitization 𝕜 A where
  toFun a := TwoSidedIdeal.Quotient.mk (condUnitizationIdeal 𝕜 A) (WithLp.unitizationInrL 𝕜 A a)
  map_add' a b := by rw [map_add, map_add]
  map_smul' r a := by rw [map_smul, mk_condUnitizationIdeal_smul]; rfl
  norm_map' a := by
    apply le_antisymm
    · exact (TwoSidedIdeal.Quotient.norm_mk_le _ _).trans (by simp)
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨u, hu_eq, hu_lt⟩ := TwoSidedIdeal.Quotient.exists_norm_mk_lt
        (TwoSidedIdeal.Quotient.mk (condUnitizationIdeal 𝕜 A) (WithLp.unitizationInrL 𝕜 A a)) hε
      have hdiff : u - WithLp.unitizationInrL 𝕜 A a ∈ condUnitizationIdeal 𝕜 A := by
        rw [← TwoSidedIdeal.Quotient.eq]; exact hu_eq
      rw [mem_condUnitizationIdeal_iff] at hdiff
      rcases hdiff with h0 | ⟨e, _, _, he1, hrel⟩
      · rw [sub_eq_zero.mp h0] at hu_lt
        simpa using hu_lt
      · have ha : a = (WithLp.ofLp u).fst • e + (WithLp.ofLp u).snd := by
          have : (WithLp.ofLp u).fst • e + ((WithLp.ofLp u).snd - a) = 0 := by
            simpa using hrel
          calc a = (WithLp.ofLp u).fst • e + (WithLp.ofLp u).snd -
                ((WithLp.ofLp u).fst • e + ((WithLp.ofLp u).snd - a)) := by abel
            _ = (WithLp.ofLp u).fst • e + (WithLp.ofLp u).snd := by rw [this, sub_zero]
        have hna : ‖a‖ ≤ ‖u‖ := by
          rw [ha, WithLp.unitization_norm_def]
          calc ‖(WithLp.ofLp u).fst • e + (WithLp.ofLp u).snd‖
              ≤ ‖(WithLp.ofLp u).fst • e‖ + ‖(WithLp.ofLp u).snd‖ := norm_add_le _ _
            _ = ‖(WithLp.ofLp u).fst‖ + ‖(WithLp.ofLp u).snd‖ := by rw [norm_smul, he1, mul_one]
        exact hna.trans_lt hu_lt

variable (𝕜 A) in
/-- Canonical isometric continuous `𝕜`-linear embedding `A →L[𝕜] CondUnitization 𝕜 A`. -/
def inrL : A →L[𝕜] CondUnitization 𝕜 A :=
  (inrLI 𝕜 A).toContinuousLinearMap

/-- The embedding `inrL : A →L[𝕜] CondUnitization 𝕜 A` is multiplicative. -/
theorem inrL_mul (a b : A) : inrL 𝕜 A (a * b) = inrL 𝕜 A a * inrL 𝕜 A b := by
  change TwoSidedIdeal.Quotient.mk (condUnitizationIdeal 𝕜 A)
      (WithLp.unitizationInrL 𝕜 A (a * b)) =
    TwoSidedIdeal.Quotient.mk (condUnitizationIdeal 𝕜 A) (WithLp.unitizationInrL 𝕜 A a) *
      TwoSidedIdeal.Quotient.mk (condUnitizationIdeal 𝕜 A) (WithLp.unitizationInrL 𝕜 A b)
  rw [WithLp.unitizationInrL_mul, map_mul]

/-- When `A` has an identity of norm `1`, `CondUnitization 𝕜 A` is linearly isometric to `A`. -/
def equivSelf (h : HasNormOneIdentity A) : CondUnitization 𝕜 A ≃ₗᵢ[𝕜] A := by
  let e : A := Classical.choose h
  obtain ⟨hl, hr, he1⟩ := Classical.choose_spec h
  let fstL : WithLp 1 (Unitization 𝕜 A) →L[𝕜] 𝕜 :=
    ((Unitization.fstHom 𝕜 A).toLinearMap.comp
      (WithLp.linearEquiv 1 𝕜 (Unitization 𝕜 A)).toLinearMap).mkContinuous 1 fun u ↦ by
        rw [one_mul, WithLp.unitization_norm_def]
        exact le_add_of_nonneg_right (norm_nonneg _)
  let μ : WithLp 1 (Unitization 𝕜 A) →L[𝕜] A :=
    fstL.smulRight e + WithLp.unitizationSndL 𝕜 A
  have hμ_apply (u : WithLp 1 (Unitization 𝕜 A)) :
      μ u = (WithLp.ofLp u).fst • e + (WithLp.ofLp u).snd := by
    simp [μ, fstL]
  let I := condUnitizationIdeal 𝕜 A
  have hker : ∀ u ∈ AddSubgroup.ofClass I, μ.toAddMonoidHom u = 0 := by
    intro u hu
    have hu' : u ∈ I := hu
    rw [mem_condUnitizationIdeal_iff] at hu'
    rcases hu' with rfl | ⟨e', hl', _, _, hu0⟩
    · simp
    · have hee' : e = e' := by rw [← hr e', hl' e]
      change μ u = 0
      rw [hμ_apply, hee']
      exact hu0
  let q : CondUnitization 𝕜 A →+ A :=
    QuotientAddGroup.lift (AddSubgroup.ofClass I) μ.toAddMonoidHom hker
  have hq_mk (u : WithLp 1 (Unitization 𝕜 A)) :
      q (TwoSidedIdeal.Quotient.mk I u) = μ u := by
    rw [← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk]
    rfl
  have hleft (x : CondUnitization 𝕜 A) : inrLI 𝕜 A (q x) = x := by
    obtain ⟨u, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I x
    change TwoSidedIdeal.Quotient.mk I (WithLp.unitizationInrL 𝕜 A (q _)) = _
    rw [hq_mk, TwoSidedIdeal.Quotient.eq, mem_condUnitizationIdeal_iff]
    refine Or.inr ⟨e, hl, hr, he1, ?_⟩
    have : (WithLp.ofLp (WithLp.unitizationInrL 𝕜 A (μ u) - u)).fst • e +
        (WithLp.ofLp (WithLp.unitizationInrL 𝕜 A (μ u) - u)).snd = 0 := by
      simp [hμ_apply]
    exact this
  refine
    { toFun := q
      invFun := inrLI 𝕜 A
      left_inv := hleft
      right_inv a := by
        change q (TwoSidedIdeal.Quotient.mk I (WithLp.unitizationInrL 𝕜 A a)) = a
        rw [hq_mk, hμ_apply]
        simp
      map_add' := map_add q
      map_smul' r x := by
        obtain ⟨u, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I x
        have hsmul := (mk_condUnitizationIdeal_smul (𝕜 := 𝕜) (A := A) r u).symm
        change q (r • TwoSidedIdeal.Quotient.mk (condUnitizationIdeal 𝕜 A) u) =
          r • q (TwoSidedIdeal.Quotient.mk I u)
        rw [hsmul]
        change q (TwoSidedIdeal.Quotient.mk I (r • u)) = r • q (TwoSidedIdeal.Quotient.mk I u)
        rw [hq_mk, hq_mk]
        exact map_smul μ r u
      norm_map' x := ((inrLI 𝕜 A).norm_map (q x)).symm.trans (congrArg norm (hleft x)) }

/-- When `A` has no identity of norm `1`, `CondUnitization 𝕜 A` is linearly isometric to
`WithLp 1 (Unitization 𝕜 A)`. -/
def equivUnitization (h : ¬ HasNormOneIdentity A) :
    CondUnitization 𝕜 A ≃ₗᵢ[𝕜] WithLp 1 (Unitization 𝕜 A) := by
  let I := condUnitizationIdeal 𝕜 A
  have hker : ∀ u ∈ AddSubgroup.ofClass I,
      (AddMonoidHom.id _ u : WithLp 1 (Unitization 𝕜 A)) = 0 := by
    intro u hu
    have hu' : u ∈ I := hu
    rw [mem_condUnitizationIdeal_iff] at hu'
    rcases hu' with rfl | ⟨e, hl, hr, he1, -⟩
    · rfl
    · exact (h ⟨e, hl, hr, he1⟩).elim
  let q : CondUnitization 𝕜 A →+ WithLp 1 (Unitization 𝕜 A) :=
    QuotientAddGroup.lift (AddSubgroup.ofClass I) (AddMonoidHom.id _) hker
  have hq_mk (u : WithLp 1 (Unitization 𝕜 A)) :
      q (TwoSidedIdeal.Quotient.mk I u) = u := by
    rw [← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk]
    rfl
  refine
    { toFun := q
      invFun := TwoSidedIdeal.Quotient.mk I
      left_inv x := by
        obtain ⟨u, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I x
        exact congrArg (TwoSidedIdeal.Quotient.mk I) (hq_mk u)
      right_inv u := hq_mk u
      map_add' := map_add q
      map_smul' r x := by
        obtain ⟨u, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I x
        have hsmul := (mk_condUnitizationIdeal_smul (𝕜 := 𝕜) (A := A) r u).symm
        change q (r • TwoSidedIdeal.Quotient.mk (condUnitizationIdeal 𝕜 A) u) =
          r • q (TwoSidedIdeal.Quotient.mk I u)
        rw [hsmul]
        change q (TwoSidedIdeal.Quotient.mk I (r • u)) = r • q (TwoSidedIdeal.Quotient.mk I u)
        rw [hq_mk, hq_mk]
      norm_map' x := by
        obtain ⟨u, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I x
        change ‖q (TwoSidedIdeal.Quotient.mk I u)‖ = ‖TwoSidedIdeal.Quotient.mk I u‖
        rw [hq_mk]
        apply le_antisymm
        · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
          obtain ⟨v, hv_eq, hv_lt⟩ := TwoSidedIdeal.Quotient.exists_norm_mk_lt
            (TwoSidedIdeal.Quotient.mk I u) hε
          have hvu : v - u = 0 := hker (v - u) ((TwoSidedIdeal.Quotient.eq).mp hv_eq)
          rwa [sub_eq_zero.mp hvu] at hv_lt
        · exact TwoSidedIdeal.Quotient.norm_mk_le I u }

/-- `CondUnitization 𝕜 A` unconditionally has an identity of norm `1`. -/
instance instCondUnitizationNormOneClass : NormOneClass (CondUnitization 𝕜 A) where
  norm_one := by
    classical
    by_cases h : HasNormOneIdentity A
    · obtain ⟨hl, hr, he1⟩ := Classical.choose_spec h
      have h1 : (1 : CondUnitization 𝕜 A) = inrLI 𝕜 A (Classical.choose h) := by
        rw [← TwoSidedIdeal.Quotient.mk_one (condUnitizationIdeal 𝕜 A)]
        change TwoSidedIdeal.Quotient.mk (condUnitizationIdeal 𝕜 A) 1 =
          TwoSidedIdeal.Quotient.mk (condUnitizationIdeal 𝕜 A)
            (WithLp.unitizationInrL 𝕜 A (Classical.choose h))
        rw [TwoSidedIdeal.Quotient.eq, mem_condUnitizationIdeal_iff]
        refine Or.inr ⟨Classical.choose h, hl, hr, he1, ?_⟩
        simp
      rw [h1, (inrLI 𝕜 A).norm_map, he1]
    · rw [← (equivUnitization (𝕜 := 𝕜) h).norm_map 1]
      have h1 : equivUnitization (𝕜 := 𝕜) h 1 = 1 := by
        rw [← TwoSidedIdeal.Quotient.mk_one (condUnitizationIdeal 𝕜 A)]
        simp [equivUnitization, ← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk]
        rfl
      rw [h1]
      exact norm_one

end API

end CondUnitization

end CondUnitization

/-! ### 3. Contractive left and right Banach `A`-modules -/

/-- A **contractive left Banach `A`-module** structure on a seminormed `𝕜`-space `X` over a
non-unital seminormed `𝕜`-algebra `A`: a bounded `𝕜`-bilinear left action `actLeft` of operator norm
at most `1` satisfying `(a * b) · x = a · (b · x)`. -/
class BanachLeftModule (𝕜 A X : Type*) [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] where
  /-- Continuous `𝕜`-bilinear left action of `A` on `X`. -/
  actLeft (𝕜) : A →L[𝕜] X →L[𝕜] X
  /-- Contractivity: `‖actLeft‖ ≤ 1`. -/
  norm_actLeft_le : ‖actLeft‖ ≤ 1
  /-- Associativity: `(a * b) · x = a · (b · x)`. -/
  actLeft_mul (a b : A) (x : X) : actLeft (a * b) x = actLeft a (actLeft b x)

/-- A **contractive right Banach `A`-module** structure on a seminormed `𝕜`-space `X` over a
non-unital seminormed `𝕜`-algebra `A`: a bounded `𝕜`-bilinear right action `actRight` of operator
norm at most `1` satisfying `x · (a * b) = (x · a) · b`. -/
class BanachRightModule (𝕜 A X : Type*) [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] where
  /-- Continuous `𝕜`-bilinear right action of `A` on `X`. -/
  actRight (𝕜) : X →L[𝕜] A →L[𝕜] X
  /-- Contractivity: `‖actRight‖ ≤ 1`. -/
  norm_actRight_le : ‖actRight‖ ≤ 1
  /-- Associativity: `x · (a * b) = (x · a) · b`. -/
  actRight_mul (x : X) (a b : A) : actRight x (a * b) = actRight (actRight x a) b

export BanachLeftModule (actLeft actLeft_mul)
export BanachRightModule (actRight actRight_mul)

section BasicNormBounds

variable {𝕜 A X : Type*} [NontriviallyNormedField 𝕜]
  [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Operator norm bound `‖actLeft 𝕜 a‖ ≤ ‖a‖` for a contractive left module. -/
theorem norm_actLeft_apply_le [BanachLeftModule 𝕜 A X] (a : A) :
    ‖actLeft 𝕜 (X := X) a‖ ≤ ‖a‖ := by
  simpa using (actLeft 𝕜 (A := A) (X := X)).le_of_opNorm_le BanachLeftModule.norm_actLeft_le a

/-- Bilinear norm bound `‖a · x‖ ≤ ‖a‖ * ‖x‖` for a contractive left module. -/
theorem norm_actLeft_apply_apply_le [BanachLeftModule 𝕜 A X] (a : A) (x : X) :
    ‖actLeft 𝕜 a x‖ ≤ ‖a‖ * ‖x‖ :=
  ((actLeft 𝕜 a).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (norm_actLeft_apply_le a) (norm_nonneg x))

/-- Operator norm bound `‖(actRight 𝕜).flip a‖ ≤ ‖a‖` for a contractive right module. -/
theorem norm_actRight_flip_apply_le [BanachRightModule 𝕜 A X] (a : A) :
    ‖(actRight 𝕜 (X := X)).flip a‖ ≤ ‖a‖ := by
  have hflip : ‖(actRight 𝕜 (A := A) (X := X)).flip‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_flip _).trans_le BanachRightModule.norm_actRight_le
  simpa using ((actRight 𝕜 (A := A) (X := X)).flip).le_of_opNorm_le hflip a

/-- Bilinear norm bound `‖x · a‖ ≤ ‖x‖ * ‖a‖` for a contractive right module. -/
theorem norm_actRight_apply_apply_le [BanachRightModule 𝕜 A X] (x : X) (a : A) :
    ‖actRight 𝕜 x a‖ ≤ ‖x‖ * ‖a‖ := by
  have h1 : ‖actRight 𝕜 (A := A) x‖ ≤ ‖x‖ := by
    simpa using (actRight 𝕜 (A := A) (X := X)).le_of_opNorm_le BanachRightModule.norm_actRight_le x
  exact ((actRight 𝕜 x).le_opNorm a).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg a))

end BasicNormBounds

/-- A left Banach `A`-module over a unital normed algebra `A` is **unital** if `1 · x = x` for all
`x : X`. -/
def IsUnitalLeftModule (𝕜 A X : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedRing A] [NormedSpace 𝕜 A] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [BanachLeftModule 𝕜 A X] : Prop :=
  ∀ x : X, actLeft 𝕜 (1 : A) x = x

/-- A right Banach `A`-module over a unital normed algebra `A` is **unital** if `x · 1 = x` for all
`x : X`. -/
def IsUnitalRightModule (𝕜 A X : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedRing A] [NormedSpace 𝕜 A] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [BanachRightModule 𝕜 A X] : Prop :=
  ∀ x : X, actRight 𝕜 x (1 : A) = x

/-! ### 4. Standard constructions of contractive Banach modules -/

namespace BanachLeftModule

section SelfAndZero

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
  [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

/-- Every non-unital normed `𝕜`-algebra `A` is a contractive left Banach `A`-module via left
multiplication. -/
instance instSelf : BanachLeftModule 𝕜 A A where
  actLeft := ContinuousLinearMap.mul 𝕜 A
  norm_actLeft_le := ContinuousLinearMap.opNorm_mul_le 𝕜 A
  actLeft_mul := mul_assoc

@[simp]
theorem actLeft_self_apply (a b : A) : actLeft 𝕜 a b = a * b := rfl

end SelfAndZero

/-- Any seminormed `𝕜`-space `X` equipped with the zero left action `a · x = 0` is a contractive
left Banach `A`-module. -/
@[instance_reducible]
def zero (𝕜 A X : Type*) [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] : BanachLeftModule 𝕜 A X where
  actLeft := 0
  norm_actLeft_le := by simp
  actLeft_mul _ _ _ := rfl

/-- Pullback of a contractive left Banach `B`-module along a contractive multiplicative linear map
`f : A →L[𝕜] B`. -/
@[instance_reducible]
def compHom {𝕜 A B X : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NonUnitalSeminormedRing B] [NormedSpace 𝕜 B]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [inst : BanachLeftModule 𝕜 B X]
    (f : A →L[𝕜] B) (hf_norm : ‖f‖ ≤ 1) (hf_mul : ∀ a b : A, f (a * b) = f a * f b) :
    BanachLeftModule 𝕜 A X where
  actLeft := inst.actLeft.comp f
  norm_actLeft_le := (inst.actLeft.opNorm_comp_le f).trans
    ((mul_le_of_le_one_left (norm_nonneg f) inst.norm_actLeft_le).trans hf_norm)
  actLeft_mul a b x := by
    change inst.actLeft (f (a * b)) x = inst.actLeft (f a) (inst.actLeft (f b) x)
    rw [hf_mul a b, inst.actLeft_mul]

/-- The `ℓ^1`-unitization `WithLp 1 (Unitization 𝕜 A)` as a contractive left Banach `A`-module via
left multiplication by `WithLp.unitizationInrL 𝕜 A`. -/
instance instUnitizationSelf {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] :
    BanachLeftModule 𝕜 A (WithLp 1 (Unitization 𝕜 A)) :=
  compHom (WithLp.unitizationInrL 𝕜 A)
    ((WithLp.unitizationInrL 𝕜 A).opNorm_le_bound zero_le_one fun a ↦ by simp)
    (WithLp.unitizationInrL_mul 𝕜 A)

@[simp]
theorem actLeft_unitizationSelf_apply {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    (a : A) (u : WithLp 1 (Unitization 𝕜 A)) :
    actLeft 𝕜 a u = WithLp.unitizationInrL 𝕜 A a * u :=
  rfl

/-- Canonical unital extension of a contractive left Banach `A`-module `X` to a contractive left
`WithLp 1 (Unitization 𝕜 A)`-module (`(r, a) · x = r • x + a · x`). -/
@[instance_reducible]
def unitization (𝕜 A X : Type*) [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [inst : BanachLeftModule 𝕜 A X] :
    BanachLeftModule 𝕜 (WithLp 1 (Unitization 𝕜 A)) X where
  actLeft := inst.actLeft.unitizationActionL
  norm_actLeft_le := by
    refine inst.actLeft.unitizationActionL.opNorm_le_bound zero_le_one fun u ↦ ?_
    refine (inst.actLeft.unitizationActionL u).opNorm_le_bound (by positivity) fun x ↦ ?_
    rw [one_mul, ContinuousLinearMap.unitizationActionL_apply, WithLp.unitization_norm_def, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (norm_smul_le _ _)
      (norm_actLeft_apply_apply_le (WithLp.ofLp u).snd x))
  actLeft_mul := (inst.actLeft.unitizationActionL_mul_iff).mpr inst.actLeft_mul

end BanachLeftModule

namespace BanachRightModule

section SelfAndZero

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
  [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

/-- Every non-unital normed `𝕜`-algebra `A` is a contractive right Banach `A`-module via right
multiplication. -/
instance instSelf : BanachRightModule 𝕜 A A where
  actRight := ContinuousLinearMap.mul 𝕜 A
  norm_actRight_le := ContinuousLinearMap.opNorm_mul_le 𝕜 A
  actRight_mul x a b := (mul_assoc x a b).symm

@[simp]
theorem actRight_self_apply (a b : A) : actRight 𝕜 a b = a * b := rfl

end SelfAndZero

/-- Any seminormed `𝕜`-space `X` equipped with the zero right action `x · a = 0` is a contractive
right Banach `A`-module. -/
@[instance_reducible]
def zero (𝕜 A X : Type*) [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] : BanachRightModule 𝕜 A X where
  actRight := 0
  norm_actRight_le := by simp
  actRight_mul _ _ _ := rfl

/-- Pullback of a contractive right Banach `B`-module along a contractive multiplicative linear map
`f : A →L[𝕜] B`. -/
@[instance_reducible]
def compHom {𝕜 A B X : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NonUnitalSeminormedRing B] [NormedSpace 𝕜 B]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [inst : BanachRightModule 𝕜 B X]
    (f : A →L[𝕜] B) (hf_norm : ‖f‖ ≤ 1) (hf_mul : ∀ a b : A, f (a * b) = f a * f b) :
    BanachRightModule 𝕜 A X where
  actRight := ((ContinuousLinearMap.compL 𝕜 A B X).flip f).comp inst.actRight
  norm_actRight_le := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ ?_
    calc ‖inst.actRight x (f a)‖ ≤ ‖x‖ * ‖f a‖ := norm_actRight_apply_apply_le x (f a)
      _ ≤ ‖x‖ * (1 * ‖a‖) := mul_le_mul_of_nonneg_left
          ((f.le_opNorm a).trans (mul_le_mul_of_nonneg_right hf_norm (norm_nonneg a)))
          (norm_nonneg x)
      _ = 1 * ‖x‖ * ‖a‖ := by ring
  actRight_mul x a b := by
    change inst.actRight x (f (a * b)) = inst.actRight (inst.actRight x (f a)) (f b)
    rw [hf_mul a b, inst.actRight_mul]

/-- The `ℓ^1`-unitization `WithLp 1 (Unitization 𝕜 A)` as a contractive right Banach `A`-module via
right multiplication by `WithLp.unitizationInrL 𝕜 A`. -/
instance instUnitizationSelf {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] :
    BanachRightModule 𝕜 A (WithLp 1 (Unitization 𝕜 A)) :=
  compHom (WithLp.unitizationInrL 𝕜 A)
    ((WithLp.unitizationInrL 𝕜 A).opNorm_le_bound zero_le_one fun a ↦ by simp)
    (WithLp.unitizationInrL_mul 𝕜 A)

@[simp]
theorem actRight_unitizationSelf_apply {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    (u : WithLp 1 (Unitization 𝕜 A)) (a : A) :
    actRight 𝕜 u a = u * WithLp.unitizationInrL 𝕜 A a :=
  rfl

/-- Canonical unital extension of a contractive right Banach `A`-module `X` to a contractive right
`WithLp 1 (Unitization 𝕜 A)`-module (`x · (r, a) = r • x + x · a`). -/
@[instance_reducible]
def unitization (𝕜 A X : Type*) [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [inst : BanachRightModule 𝕜 A X] :
    BanachRightModule 𝕜 (WithLp 1 (Unitization 𝕜 A)) X where
  actRight := (inst.actRight.flip.unitizationActionL).flip
  norm_actRight_le := by
    rw [ContinuousLinearMap.opNorm_flip]
    refine inst.actRight.flip.unitizationActionL.opNorm_le_bound zero_le_one fun u ↦ ?_
    refine (inst.actRight.flip.unitizationActionL u).opNorm_le_bound (by positivity) fun x ↦ ?_
    rw [one_mul, ContinuousLinearMap.unitizationActionL_apply, WithLp.unitization_norm_def, add_mul]
    refine (norm_add_le _ _).trans (add_le_add (norm_smul_le _ _) ?_)
    simpa [mul_comm] using norm_actRight_apply_apply_le x (WithLp.ofLp u).snd
  actRight_mul x u v := by
    change inst.actRight.flip.unitizationActionL (u * v) x =
      inst.actRight.flip.unitizationActionL v (inst.actRight.flip.unitizationActionL u x)
    simp only [ContinuousLinearMap.unitizationActionL_apply, WithLp.unitization_mul,
      Unitization.fst_mul, Unitization.snd_mul, ContinuousLinearMap.flip_apply, map_add, map_smul,
      add_apply, smul_apply, smul_add, smul_smul, inst.actRight_mul,
      mul_comm ((WithLp.ofLp u).fst)]
    abel

end BanachRightModule

/-! ### 5. Submodules, quotients, operator spaces, direct sums, and tensor products -/

/-- A `𝕜`-submodule `Y` of a left Banach `A`-module `X` is a **left `A`-submodule** if
`A · Y ⊆ Y`. -/
def IsLeftSubmodule (𝕜 A : Type*) {X : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [BanachLeftModule 𝕜 A X] (Y : Submodule 𝕜 X) : Prop :=
  ∀ (a : A) ⦃y : X⦄, y ∈ Y → actLeft 𝕜 a y ∈ Y

/-- A `𝕜`-submodule `Y` of a right Banach `A`-module `X` is a **right `A`-submodule** if
`Y · A ⊆ Y`. -/
def IsRightSubmodule (𝕜 A : Type*) {X : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [BanachRightModule 𝕜 A X] (Y : Submodule 𝕜 X) : Prop :=
  ∀ ⦃y : X⦄, y ∈ Y → ∀ a : A, actRight 𝕜 y a ∈ Y

namespace BanachLeftModule

/-- An invariant subspace `Y` of a contractive left Banach `A`-module `X` inherits a contractive
left Banach `A`-module structure. -/
@[instance_reducible]
def submodule {𝕜 A X : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [BanachLeftModule 𝕜 A X] (Y : Submodule 𝕜 X) (hY : IsLeftSubmodule 𝕜 A Y) :
    BanachLeftModule 𝕜 A Y where
  actLeft := LinearMap.mkContinuous
    { toFun a := LinearMap.mkContinuous
        { toFun y := ⟨actLeft 𝕜 a (y : X), hY a y.2⟩
          map_add' y₁ y₂ := by ext; exact map_add (actLeft 𝕜 a) (y₁ : X) (y₂ : X)
          map_smul' r y := by ext; exact map_smul (actLeft 𝕜 a) r (y : X) }
        ‖a‖ fun y ↦ norm_actLeft_apply_apply_le a (y : X)
      map_add' a b := by
        ext y
        change actLeft 𝕜 (a + b) (y : X) = actLeft 𝕜 a (y : X) + actLeft 𝕜 b (y : X)
        simp [map_add]
      map_smul' r a := by
        ext y
        change actLeft 𝕜 (r • a) (y : X) = r • actLeft 𝕜 a (y : X)
        simp [map_smul] }
    1 fun a ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ by
      rw [one_mul]
      exact norm_actLeft_apply_apply_le a (y : X)
  norm_actLeft_le := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ by
      rw [one_mul]
      exact norm_actLeft_apply_apply_le a (y : X)
  actLeft_mul a b y := Subtype.ext (actLeft_mul (𝕜 := 𝕜) a b (y : X))

/-- The quotient `X ⧸ Y` by a left `A`-submodule `Y` inherits a contractive left Banach `A`-module
structure via `a · (x + Y) = a · x + Y`. -/
@[instance_reducible]
def quotient {𝕜 A X : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [BanachLeftModule 𝕜 A X] (Y : Submodule 𝕜 X) (hY : IsLeftSubmodule 𝕜 A Y) :
    BanachLeftModule 𝕜 A (X ⧸ Y) where
  actLeft := LinearMap.mkContinuous
    { toFun a := Y.liftQL (Y.mkQL.comp (actLeft 𝕜 a)) fun y hy ↦ by
        simp [(Submodule.Quotient.mk_eq_zero Y).mpr (hY a hy)]
      map_add' a b := by
        ext q
        obtain ⟨x, rfl⟩ := Y.mkQ_surjective q
        change Y.mkQ (actLeft 𝕜 (a + b) x) = Y.mkQ (actLeft 𝕜 a x) + Y.mkQ (actLeft 𝕜 b x)
        simp [map_add]
      map_smul' r a := by
        ext q
        obtain ⟨x, rfl⟩ := Y.mkQ_surjective q
        change Y.mkQ (actLeft 𝕜 (r • a) x) = r • Y.mkQ (actLeft 𝕜 a x)
        simp [map_smul] }
    1 fun a ↦ by
      rw [one_mul]
      exact (Submodule.norm_liftQL_le Y _ _).trans
        ((Y.mkQL.opNorm_comp_le (actLeft 𝕜 a)).trans
          ((mul_le_of_le_one_left (norm_nonneg _) Y.norm_mkQL_le).trans (norm_actLeft_apply_le a)))
  norm_actLeft_le := LinearMap.mkContinuous_norm_le _ zero_le_one _
  actLeft_mul a b q := by
    obtain ⟨x, rfl⟩ := Y.mkQ_surjective q
    change Y.mkQ (actLeft 𝕜 (a * b) x) = Y.mkQ (actLeft 𝕜 a (actLeft 𝕜 b x))
    rw [actLeft_mul]

/-- If `X` is a contractive right Banach `A`-module and `E` is any seminormed `𝕜`-space, `X →L[𝕜] E`
is a contractive left Banach `A`-module via `(a · T) x = T (x · a)`. -/
instance instPrecompCLM {𝕜 A X E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachRightModule 𝕜 A X]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    BanachLeftModule 𝕜 A (X →L[𝕜] E) where
  actLeft := (ContinuousLinearMap.compL 𝕜 X X E).flip.comp (actRight 𝕜).flip
  norm_actLeft_le := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    calc ‖T (actRight 𝕜 x a)‖ ≤ ‖T‖ * ‖actRight 𝕜 x a‖ := T.le_opNorm _
      _ ≤ ‖T‖ * (‖x‖ * ‖a‖) := mul_le_mul_of_nonneg_left (norm_actRight_apply_apply_le x a)
          (norm_nonneg T)
      _ = 1 * ‖a‖ * ‖T‖ * ‖x‖ := by ring
  actLeft_mul a b T := by
    ext x
    change T (actRight 𝕜 x (a * b)) = T (actRight 𝕜 (actRight 𝕜 x a) b)
    rw [actRight_mul]

@[simp]
theorem actLeft_precompCLM_apply {𝕜 A X E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachRightModule 𝕜 A X]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (a : A) (T : X →L[𝕜] E) (x : X) :
    actLeft 𝕜 a T x = T (actRight 𝕜 x a) :=
  rfl

/-- Postcomposition left module structure `(a · T) x = a · (T x)` on `E →L[𝕜] X`. -/
@[instance_reducible]
def postcompCLM (𝕜 A E X : Type*) [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachLeftModule 𝕜 A X] :
    BanachLeftModule 𝕜 A (E →L[𝕜] X) where
  actLeft := (ContinuousLinearMap.compL 𝕜 E X X).comp (actLeft 𝕜)
  norm_actLeft_le := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e ↦ ?_
    calc ‖actLeft 𝕜 a (T e)‖ ≤ ‖a‖ * ‖T e‖ := norm_actLeft_apply_apply_le a (T e)
      _ ≤ ‖a‖ * (‖T‖ * ‖e‖) := mul_le_mul_of_nonneg_left (T.le_opNorm e) (norm_nonneg a)
      _ = 1 * ‖a‖ * ‖T‖ * ‖e‖ := by ring
  actLeft_mul a b T := by
    ext e
    exact actLeft_mul a b (T e)

/-- The `ℓ^p`-direct sum `lp X p` (`1 ≤ p ≤ ∞`) of contractive left Banach `A`-modules is a
contractive left Banach `A`-module via coordinatewise action. -/
instance instLp {𝕜 A ι : Type*} {X : ι → Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
    [∀ i, BanachLeftModule 𝕜 A (X i)] :
    BanachLeftModule 𝕜 A (lp X p) where
  actLeft := LinearMap.mkContinuous
    { toFun a := lp.mapCLM p (fun i ↦ actLeft 𝕜 (X := X i) a) (norm_nonneg a)
        fun i ↦ norm_actLeft_apply_le (X := X i) a
      map_add' a b := by ext x i; simp [map_add]
      map_smul' r a := by ext x i; simp [map_smul] }
    1 fun a ↦ by
      rw [one_mul]
      exact lp.norm_mapCLM_le p (fun i ↦ actLeft 𝕜 (X := X i) a) (norm_nonneg a)
        fun i ↦ norm_actLeft_apply_le (X := X i) a
  norm_actLeft_le := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
    rw [one_mul]
    exact lp.norm_mapCLM_le p (fun i ↦ actLeft 𝕜 (X := X i) a) (norm_nonneg a)
      fun i ↦ norm_actLeft_apply_le (X := X i) a
  actLeft_mul a b x := by
    ext i
    exact actLeft_mul a b (x i)

@[simp]
theorem actLeft_lp_apply {𝕜 A ι : Type*} {X : ι → Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
    [∀ i, BanachLeftModule 𝕜 A (X i)] (a : A) (x : lp X p) (i : ι) :
    (actLeft 𝕜 a x) i = actLeft 𝕜 a (x i) :=
  rfl

/-- The `c_0`-direct sum `C0DirectSum 𝕜 X` of contractive left Banach `A`-modules is a contractive
left Banach `A`-module via coordinatewise action. -/
instance instC0DirectSum {𝕜 A ι : Type*} {X : ι → Type*}
    [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
    [∀ i, BanachLeftModule 𝕜 A (X i)] :
    BanachLeftModule 𝕜 A (C0DirectSum 𝕜 X) where
  actLeft := LinearMap.mkContinuous
    { toFun a := LinearMap.mkContinuous
        { toFun x := ⟨fun i ↦ actLeft 𝕜 a (x i),
            squeeze_zero (fun _ ↦ norm_nonneg _)
              (fun i ↦ norm_actLeft_apply_apply_le a (x i))
              (by simpa using x.tendsto_norm_cofinite.const_mul ‖a‖)⟩
          map_add' x y := by ext i; simp
          map_smul' r x := by ext i; simp }
        ‖a‖ fun x ↦ (C0DirectSum.norm_le_iff (by positivity)).mpr fun i ↦
          (norm_actLeft_apply_apply_le a (x i)).trans
            (mul_le_mul_of_nonneg_left (C0DirectSum.norm_apply_le_norm x i) (norm_nonneg a))
      map_add' a b := by ext x i; simp [map_add]
      map_smul' r a := by ext x i; simp [map_smul] }
    1 fun a ↦ by simpa using LinearMap.mkContinuous_norm_le _ (norm_nonneg a) _
  norm_actLeft_le := LinearMap.mkContinuous_norm_le _ zero_le_one _
  actLeft_mul a b x := by
    ext i
    exact actLeft_mul a b (x i)

@[simp]
theorem actLeft_c0DirectSum_apply {𝕜 A ι : Type*} {X : ι → Type*}
    [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
    [∀ i, BanachLeftModule 𝕜 A (X i)] (a : A) (x : C0DirectSum 𝕜 X) (i : ι) :
    (actLeft 𝕜 a x) i = actLeft 𝕜 a (x i) :=
  rfl

/-- If `X` is a contractive left Banach `A`-module and `E` is any seminormed `𝕜`-space, the
completed projective tensor product `CompletedProjectiveTensor 𝕜 X E` is a contractive left Banach
`A`-module via `a · (x ⊗ e) = (a · x) ⊗ e`. -/
instance instCompletedProjectiveTensor {𝕜 A X E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachLeftModule 𝕜 A X]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    BanachLeftModule 𝕜 A (TauCeti.CompletedProjectiveTensor 𝕜 X E) where
  actLeft := LinearMap.mkContinuous
    { toFun a := TauCeti.CompletedProjectiveTensor.mapL (actLeft 𝕜 a) (.id 𝕜 E)
      map_add' a b := by rw [map_add, TauCeti.CompletedProjectiveTensor.mapL_add_left]
      map_smul' r a := by
        rw [map_smul, TauCeti.CompletedProjectiveTensor.mapL_smul_left, RingHom.id_apply] }
    1 fun a ↦ (TauCeti.CompletedProjectiveTensor.norm_mapL_le _ _).trans <| by
      simpa using mul_le_mul (norm_actLeft_apply_le a) ContinuousLinearMap.norm_id_le
        (norm_nonneg _) (norm_nonneg a)
  norm_actLeft_le := LinearMap.mkContinuous_norm_le _ zero_le_one _
  actLeft_mul a b u := by
    have h : TauCeti.CompletedProjectiveTensor.mapL (actLeft 𝕜 (X := X) (a * b)) (.id 𝕜 E) =
        TauCeti.CompletedProjectiveTensor.mapL (actLeft 𝕜 a) (.id 𝕜 E) ∘L
          TauCeti.CompletedProjectiveTensor.mapL (actLeft 𝕜 b) (.id 𝕜 E) := by
      ext x e; simp [actLeft_mul]
    exact congr($h u)

theorem actLeft_completedProjectiveTensor_tmul {𝕜 A X E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachLeftModule 𝕜 A X]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (a : A) (x : X) (e : E) :
    actLeft 𝕜 a (TauCeti.CompletedProjectiveTensor.tmulL (𝕜 := 𝕜) x e) =
      TauCeti.CompletedProjectiveTensor.tmulL (𝕜 := 𝕜) (actLeft 𝕜 a x) e := by
  change TauCeti.CompletedProjectiveTensor.mapL (actLeft 𝕜 a) (.id 𝕜 E)
    (TauCeti.CompletedProjectiveTensor.tmulL (𝕜 := 𝕜) x e) = _
  simp

end BanachLeftModule

namespace BanachRightModule

/-- An invariant subspace `Y` of a contractive right Banach `A`-module `X` inherits a contractive
right Banach `A`-module structure. -/
@[instance_reducible]
def submodule {𝕜 A X : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [BanachRightModule 𝕜 A X] (Y : Submodule 𝕜 X) (hY : IsRightSubmodule 𝕜 A Y) :
    BanachRightModule 𝕜 A Y where
  actRight := LinearMap.mkContinuous
    { toFun y := LinearMap.mkContinuous
        { toFun a := ⟨actRight 𝕜 (y : X) a, hY y.2 a⟩
          map_add' a b := by ext; exact map_add (actRight 𝕜 (y : X)) a b
          map_smul' r a := by ext; exact map_smul (actRight 𝕜 (y : X)) r a }
        ‖y‖ fun a ↦ norm_actRight_apply_apply_le (y : X) a
      map_add' y₁ y₂ := by
        ext a
        change actRight 𝕜 ((y₁ : X) + (y₂ : X)) a = actRight 𝕜 (y₁ : X) a + actRight 𝕜 (y₂ : X) a
        simp [map_add]
      map_smul' r y := by
        ext a
        change actRight 𝕜 (r • (y : X)) a = r • actRight 𝕜 (y : X) a
        simp [map_smul] }
    1 fun y ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ by
      rw [one_mul]
      exact norm_actRight_apply_apply_le (y : X) a
  norm_actRight_le := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ by
      rw [one_mul]
      exact norm_actRight_apply_apply_le (y : X) a
  actRight_mul y a b := Subtype.ext (actRight_mul (𝕜 := 𝕜) (y : X) a b)

/-- The quotient `X ⧸ Y` by a right `A`-submodule `Y` inherits a contractive right Banach `A`-module
structure via `(x + Y) · a = x · a + Y`. -/
@[instance_reducible]
def quotient {𝕜 A X : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [BanachRightModule 𝕜 A X] (Y : Submodule 𝕜 X) (hY : IsRightSubmodule 𝕜 A Y) :
    BanachRightModule 𝕜 A (X ⧸ Y) where
  actRight := (LinearMap.mkContinuous
    { toFun a := Y.liftQL (Y.mkQL.comp ((actRight 𝕜).flip a)) fun y hy ↦ by
        simp [(Submodule.Quotient.mk_eq_zero Y).mpr (hY hy a)]
      map_add' a b := by
        ext q
        obtain ⟨x, rfl⟩ := Y.mkQ_surjective q
        change Y.mkQ (actRight 𝕜 x (a + b)) = Y.mkQ (actRight 𝕜 x a) + Y.mkQ (actRight 𝕜 x b)
        simp [map_add]
      map_smul' r a := by
        ext q
        obtain ⟨x, rfl⟩ := Y.mkQ_surjective q
        change Y.mkQ (actRight 𝕜 x (r • a)) = r • Y.mkQ (actRight 𝕜 x a)
        simp [map_smul] }
    1 fun a ↦ by
      rw [one_mul]
      exact (Submodule.norm_liftQL_le Y _ _).trans
        ((Y.mkQL.opNorm_comp_le ((actRight 𝕜).flip a)).trans
          ((mul_le_of_le_one_left (norm_nonneg _) Y.norm_mkQL_le).trans
            (norm_actRight_flip_apply_le a)))).flip
  norm_actRight_le := (ContinuousLinearMap.opNorm_flip _).trans_le
    (LinearMap.mkContinuous_norm_le _ zero_le_one _)
  actRight_mul q a b := by
    obtain ⟨x, rfl⟩ := Y.mkQ_surjective q
    change Y.mkQ (actRight 𝕜 x (a * b)) = Y.mkQ (actRight 𝕜 (actRight 𝕜 x a) b)
    rw [actRight_mul]

/-- If `X` is a contractive left Banach `A`-module and `E` is any seminormed `𝕜`-space, `X →L[𝕜] E`
is a contractive right Banach `A`-module via `(T · a) x = T (a · x)`. -/
instance instPrecompCLM {𝕜 A X E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachLeftModule 𝕜 A X]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    BanachRightModule 𝕜 A (X →L[𝕜] E) where
  actRight := ((ContinuousLinearMap.compL 𝕜 X X E).flip.comp (actLeft 𝕜)).flip
  norm_actRight_le := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    calc ‖T (actLeft 𝕜 a x)‖ ≤ ‖T‖ * ‖actLeft 𝕜 a x‖ := T.le_opNorm _
      _ ≤ ‖T‖ * (‖a‖ * ‖x‖) := mul_le_mul_of_nonneg_left (norm_actLeft_apply_apply_le a x)
          (norm_nonneg T)
      _ = 1 * ‖T‖ * ‖a‖ * ‖x‖ := by ring
  actRight_mul T a b := by
    ext x
    change T (actLeft 𝕜 (a * b) x) = T (actLeft 𝕜 a (actLeft 𝕜 b x))
    rw [actLeft_mul]

@[simp]
theorem actRight_precompCLM_apply {𝕜 A X E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachLeftModule 𝕜 A X]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (T : X →L[𝕜] E) (a : A) (x : X) :
    actRight 𝕜 T a x = T (actLeft 𝕜 a x) :=
  rfl

/-- Postcomposition right module structure `(T · a) x = (T x) · a` on `E →L[𝕜] X`. -/
@[instance_reducible]
def postcompCLM (𝕜 A E X : Type*) [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachRightModule 𝕜 A X] :
    BanachRightModule 𝕜 A (E →L[𝕜] X) where
  actRight := ((ContinuousLinearMap.compL 𝕜 E X X).comp (actRight 𝕜).flip).flip
  norm_actRight_le := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e ↦ ?_
    calc ‖actRight 𝕜 (T e) a‖ ≤ ‖T e‖ * ‖a‖ := norm_actRight_apply_apply_le (T e) a
      _ ≤ (‖T‖ * ‖e‖) * ‖a‖ := mul_le_mul_of_nonneg_right (T.le_opNorm e) (norm_nonneg a)
      _ = 1 * ‖T‖ * ‖a‖ * ‖e‖ := by ring
  actRight_mul T a b := by
    ext e
    exact actRight_mul (T e) a b

/-- The `ℓ^p`-direct sum `lp X p` (`1 ≤ p ≤ ∞`) of contractive right Banach `A`-modules is a
contractive right Banach `A`-module via coordinatewise action. -/
instance instLp {𝕜 A ι : Type*} {X : ι → Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
    [∀ i, BanachRightModule 𝕜 A (X i)] :
    BanachRightModule 𝕜 A (lp X p) where
  actRight := (LinearMap.mkContinuous
    { toFun a := lp.mapCLM p (fun i ↦ (actRight 𝕜 (X := X i)).flip a) (norm_nonneg a)
        fun i ↦ norm_actRight_flip_apply_le (X := X i) a
      map_add' a b := by ext x i; simp [map_add]
      map_smul' r a := by ext x i; simp [map_smul] }
    1 fun a ↦ by
      rw [one_mul]
      exact lp.norm_mapCLM_le p (fun i ↦ (actRight 𝕜 (X := X i)).flip a) (norm_nonneg a)
        fun i ↦ norm_actRight_flip_apply_le (X := X i) a).flip
  norm_actRight_le := (ContinuousLinearMap.opNorm_flip _).trans_le <|
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
      rw [one_mul]
      exact lp.norm_mapCLM_le p (fun i ↦ (actRight 𝕜 (X := X i)).flip a) (norm_nonneg a)
        fun i ↦ norm_actRight_flip_apply_le (X := X i) a
  actRight_mul x a b := by
    ext i
    exact actRight_mul (x i) a b

@[simp]
theorem actRight_lp_apply {𝕜 A ι : Type*} {X : ι → Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
    [∀ i, BanachRightModule 𝕜 A (X i)] (x : lp X p) (a : A) (i : ι) :
    (actRight 𝕜 x a) i = actRight 𝕜 (x i) a :=
  rfl

/-- The `c_0`-direct sum `C0DirectSum 𝕜 X` of contractive right Banach `A`-modules is a contractive
right Banach `A`-module via coordinatewise action. -/
instance instC0DirectSum {𝕜 A ι : Type*} {X : ι → Type*}
    [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
    [∀ i, BanachRightModule 𝕜 A (X i)] :
    BanachRightModule 𝕜 A (C0DirectSum 𝕜 X) where
  actRight := LinearMap.mkContinuous
    { toFun x := LinearMap.mkContinuous
        { toFun a := ⟨fun i ↦ actRight 𝕜 (x i) a,
            squeeze_zero (fun _ ↦ norm_nonneg _)
              (fun i ↦ norm_actRight_apply_apply_le (x i) a)
              (by simpa [mul_comm] using x.tendsto_norm_cofinite.const_mul ‖a‖)⟩
          map_add' a b := by ext i; simp [map_add]
          map_smul' r a := by ext i; simp [map_smul] }
        ‖x‖ fun a ↦ (C0DirectSum.norm_le_iff (by positivity)).mpr fun i ↦
          (norm_actRight_apply_apply_le (x i) a).trans
            (mul_le_mul_of_nonneg_right (C0DirectSum.norm_apply_le_norm x i) (norm_nonneg a))
      map_add' x y := by ext a i; simp [map_add]
      map_smul' r x := by ext a i; simp [map_smul] }
    1 fun x ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦
      (C0DirectSum.norm_le_iff (by positivity)).mpr fun i ↦ by
        rw [one_mul]
        exact (norm_actRight_apply_apply_le (x i) a).trans
          (mul_le_mul_of_nonneg_right (C0DirectSum.norm_apply_le_norm x i) (norm_nonneg a))
  norm_actRight_le := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦
      (C0DirectSum.norm_le_iff (by positivity)).mpr fun i ↦ by
        rw [one_mul]
        exact (norm_actRight_apply_apply_le (x i) a).trans
          (mul_le_mul_of_nonneg_right (C0DirectSum.norm_apply_le_norm x i) (norm_nonneg a))
  actRight_mul x a b := by
    ext i
    exact actRight_mul (x i) a b

@[simp]
theorem actRight_c0DirectSum_apply {𝕜 A ι : Type*} {X : ι → Type*}
    [NontriviallyNormedField 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
    [∀ i, BanachRightModule 𝕜 A (X i)] (x : C0DirectSum 𝕜 X) (a : A) (i : ι) :
    (actRight 𝕜 x a) i = actRight 𝕜 (x i) a :=
  rfl

/-- If `E` is any seminormed `𝕜`-space and `Y` is a contractive right Banach `A`-module, the
completed projective tensor product `CompletedProjectiveTensor 𝕜 E Y` is a contractive right Banach
`A`-module via `(e ⊗ y) · a = e ⊗ (y · a)`. -/
instance instCompletedProjectiveTensor {𝕜 A E Y : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachRightModule 𝕜 A Y] :
    BanachRightModule 𝕜 A (TauCeti.CompletedProjectiveTensor 𝕜 E Y) where
  actRight := (LinearMap.mkContinuous
    { toFun a := TauCeti.CompletedProjectiveTensor.mapL (.id 𝕜 E) ((actRight 𝕜).flip a)
      map_add' a b := by rw [map_add, TauCeti.CompletedProjectiveTensor.mapL_add_right]
      map_smul' r a := by
        rw [map_smul, TauCeti.CompletedProjectiveTensor.mapL_smul_right, RingHom.id_apply] }
    1 fun a ↦ (TauCeti.CompletedProjectiveTensor.norm_mapL_le _ _).trans <| by
      simpa using mul_le_mul ContinuousLinearMap.norm_id_le (norm_actRight_flip_apply_le a)
        (norm_nonneg _) zero_le_one).flip
  norm_actRight_le := (ContinuousLinearMap.opNorm_flip _).trans_le
    (LinearMap.mkContinuous_norm_le _ zero_le_one _)
  actRight_mul u a b := by
    have h : TauCeti.CompletedProjectiveTensor.mapL (.id 𝕜 E) ((actRight 𝕜 (X := Y)).flip (a * b)) =
        TauCeti.CompletedProjectiveTensor.mapL (.id 𝕜 E) ((actRight 𝕜).flip b) ∘L
          TauCeti.CompletedProjectiveTensor.mapL (.id 𝕜 E) ((actRight 𝕜).flip a) := by
      ext e y; simp [actRight_mul]
    exact congr($h u)

theorem actRight_completedProjectiveTensor_tmul {𝕜 A E Y : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachRightModule 𝕜 A Y]
    (e : E) (y : Y) (a : A) :
    actRight 𝕜 (TauCeti.CompletedProjectiveTensor.tmulL (𝕜 := 𝕜) e y) a =
      TauCeti.CompletedProjectiveTensor.tmulL (𝕜 := 𝕜) e (actRight 𝕜 y a) := by
  change TauCeti.CompletedProjectiveTensor.mapL (.id 𝕜 E) ((actRight 𝕜).flip a)
    (TauCeti.CompletedProjectiveTensor.tmulL (𝕜 := 𝕜) e y) = _
  simp

end BanachRightModule

/-! ### 6. Essential, faithful, and annihilator modules and essential–faithful duality -/

section EssentialFaithful

variable (𝕜 A X : Type*) [NontriviallyNormedField 𝕜]
  [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The **essential left submodule** `X_ess = cl_X(span(A · X))` of a left Banach `A`-module `X`. -/
def essentialLeftSubmodule [BanachLeftModule 𝕜 A X] : Submodule 𝕜 X :=
  (Submodule.span 𝕜 (Set.range fun p : A × X ↦ actLeft 𝕜 p.1 p.2)).topologicalClosure

/-- The **annihilator left submodule** `X_ann = {x ∈ X : ∀ a : A, a · x = 0}` of a left Banach
`A`-module `X`. -/
def annihilatorLeftSubmodule [BanachLeftModule 𝕜 A X] : Submodule 𝕜 X where
  carrier := {x : X | ∀ a : A, actLeft 𝕜 a x = 0}
  add_mem' hx hy a := by simp [map_add, hx a, hy a]
  zero_mem' a := map_zero _
  smul_mem' r _ hx a := by simp [map_smul, hx a]

/-- The **essential right submodule** `X_ess = cl_X(span(X · A))` of a right Banach `A`-module
`X`. -/
def essentialRightSubmodule [BanachRightModule 𝕜 A X] : Submodule 𝕜 X :=
  (Submodule.span 𝕜 (Set.range fun p : X × A ↦ actRight 𝕜 p.1 p.2)).topologicalClosure

/-- The **annihilator right submodule** `X_ann = {x ∈ X : ∀ a : A, x · a = 0}` of a right Banach
`A`-module `X`. -/
def annihilatorRightSubmodule [BanachRightModule 𝕜 A X] : Submodule 𝕜 X where
  carrier := {x : X | ∀ a : A, actRight 𝕜 x a = 0}
  add_mem' hx hy a := by simp [hx a, hy a]
  zero_mem' a := by simp
  smul_mem' r _ hx a := by simp [hx a]

/-- A left Banach `A`-module `X` is **essential** if `essentialLeftSubmodule 𝕜 A X = ⊤`. -/
def IsEssentialLeftModule [BanachLeftModule 𝕜 A X] : Prop :=
  essentialLeftSubmodule 𝕜 A X = ⊤

/-- A left Banach `A`-module `X` is **faithful** if `annihilatorLeftSubmodule 𝕜 A X = ⊥`. -/
def IsFaithfulLeftModule [BanachLeftModule 𝕜 A X] : Prop :=
  annihilatorLeftSubmodule 𝕜 A X = ⊥

/-- A left Banach `A`-module `X` is an **annihilator module** if `a · x = 0` for all `a, x`. -/
def IsAnnihilatorLeftModule [BanachLeftModule 𝕜 A X] : Prop :=
  ∀ (a : A) (x : X), actLeft 𝕜 a x = 0

/-- A right Banach `A`-module `X` is **essential** if `essentialRightSubmodule 𝕜 A X = ⊤`. -/
def IsEssentialRightModule [BanachRightModule 𝕜 A X] : Prop :=
  essentialRightSubmodule 𝕜 A X = ⊤

/-- A right Banach `A`-module `X` is **faithful** if `annihilatorRightSubmodule 𝕜 A X = ⊥`. -/
def IsFaithfulRightModule [BanachRightModule 𝕜 A X] : Prop :=
  annihilatorRightSubmodule 𝕜 A X = ⊥

/-- A right Banach `A`-module `X` is an **annihilator module** if `x · a = 0` for all `x, a`. -/
def IsAnnihilatorRightModule [BanachRightModule 𝕜 A X] : Prop :=
  ∀ (x : X) (a : A), actRight 𝕜 x a = 0

variable {𝕜 A X}

/-- Invariance of `essentialLeftSubmodule 𝕜 A X` under the left action of `A`. -/
theorem isLeftSubmodule_essentialLeftSubmodule [BanachLeftModule 𝕜 A X] :
    IsLeftSubmodule 𝕜 A (essentialLeftSubmodule 𝕜 A X) := fun a y _ ↦
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(a, y), rfl⟩)

/-- Invariance of `essentialRightSubmodule 𝕜 A X` under the right action of `A`. -/
theorem isRightSubmodule_essentialRightSubmodule [BanachRightModule 𝕜 A X] :
    IsRightSubmodule 𝕜 A (essentialRightSubmodule 𝕜 A X) := fun y _ a ↦
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(y, a), rfl⟩)

/-- Canonical quotient left module instance on `X ⧸ essentialLeftSubmodule 𝕜 A X`. -/
instance instQuotientEssentialLeft [BanachLeftModule 𝕜 A X] :
    BanachLeftModule 𝕜 A (X ⧸ essentialLeftSubmodule 𝕜 A X) :=
  BanachLeftModule.quotient (essentialLeftSubmodule 𝕜 A X) isLeftSubmodule_essentialLeftSubmodule

/-- Canonical quotient right module instance on `X ⧸ essentialRightSubmodule 𝕜 A X`. -/
instance instQuotientEssentialRight [BanachRightModule 𝕜 A X] :
    BanachRightModule 𝕜 A (X ⧸ essentialRightSubmodule 𝕜 A X) :=
  BanachRightModule.quotient (essentialRightSubmodule 𝕜 A X)
    isRightSubmodule_essentialRightSubmodule

/-- For every left Banach `A`-module `X`, the quotient `X ⧸ essentialLeftSubmodule 𝕜 A X` is an
annihilator left `A`-module. -/
theorem isAnnihilatorLeftModule_quotient_essential [BanachLeftModule 𝕜 A X] :
    IsAnnihilatorLeftModule 𝕜 A (X ⧸ essentialLeftSubmodule 𝕜 A X) := by
  intro a q
  obtain ⟨x, rfl⟩ := (essentialLeftSubmodule 𝕜 A X).mkQ_surjective q
  change (essentialLeftSubmodule 𝕜 A X).mkQ (actLeft 𝕜 a x) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(a, x), rfl⟩)

/-- For every right Banach `A`-module `X`, the quotient `X ⧸ essentialRightSubmodule 𝕜 A X` is an
annihilator right `A`-module. -/
theorem isAnnihilatorRightModule_quotient_essential [BanachRightModule 𝕜 A X] :
    IsAnnihilatorRightModule 𝕜 A (X ⧸ essentialRightSubmodule 𝕜 A X) := by
  intro q a
  obtain ⟨x, rfl⟩ := (essentialRightSubmodule 𝕜 A X).mkQ_surjective q
  change (essentialRightSubmodule 𝕜 A X).mkQ (actRight 𝕜 x a) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(x, a), rfl⟩)

end EssentialFaithful

/-- **Essential–faithful duality (left/right)**: over `ℝ` or `ℂ`, a left Banach `A`-module `X` is
essential if and only if its continuous dual `StrongDual 𝕜 X` is a faithful right `A`-module. -/
theorem isEssentialLeftModule_iff_isFaithfulRightModule_strongDual
    {𝕜 A X : Type*} [RCLike 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachLeftModule 𝕜 A X] :
    IsEssentialLeftModule 𝕜 A X ↔ IsFaithfulRightModule 𝕜 A (StrongDual 𝕜 X) := by
  let S : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range fun p : A × X ↦ actLeft 𝕜 p.1 p.2)
  have hann : annihilatorRightSubmodule 𝕜 A (StrongDual 𝕜 X) =
      S.orthogonalBilin (topDualPairing 𝕜 X).flip := by
    ext f
    simp only [annihilatorRightSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Submodule.mem_orthogonalBilin,
      LinearMap.flip_apply, topDualPairing_apply]
    constructor
    · intro hf x hx
      refine Submodule.span_induction (fun y hy ↦ ?_) (map_zero f)
        (fun _ _ _ _ h1 h2 ↦ by simp [map_add, h1, h2])
        (fun r _ _ h1 ↦ by simp [map_smul, h1]) hx
      rcases hy with ⟨⟨a, z⟩, rfl⟩
      exact congr($(hf a) z)
    · intro hf a
      ext z
      exact hf (actLeft 𝕜 a z) (Submodule.subset_span ⟨(a, z), rfl⟩)
  rw [IsEssentialLeftModule, essentialLeftSubmodule, IsFaithfulRightModule, hann]
  constructor
  · intro htop
    ext f
    simp only [Submodule.mem_orthogonalBilin, LinearMap.flip_apply, topDualPairing_apply,
      Submodule.mem_bot]
    refine ⟨fun hf ↦ ?_, fun hf _ _ ↦ by simp [hf]⟩
    ext x
    have hx : x ∈ S.topologicalClosure := htop.symm ▸ Submodule.mem_top
    have hker : S.topologicalClosure ≤ LinearMap.ker f.toLinearMap :=
      Submodule.topologicalClosure_minimal S (fun y hy ↦ hf y hy)
        (isClosed_singleton.preimage f.continuous)
    exact hker hx
  · intro hbot
    rw [← Submodule.orthogonalBilin_orthogonalBilin_topDualPairing_eq_topologicalClosure, hbot]
    ext x
    simp

/-- **Essential–faithful duality (right/left)**: over `ℝ` or `ℂ`, a right Banach `A`-module `X` is
essential if and only if its continuous dual `StrongDual 𝕜 X` is a faithful left `A`-module. -/
theorem isEssentialRightModule_iff_isFaithfulLeftModule_strongDual
    {𝕜 A X : Type*} [RCLike 𝕜] [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachRightModule 𝕜 A X] :
    IsEssentialRightModule 𝕜 A X ↔ IsFaithfulLeftModule 𝕜 A (StrongDual 𝕜 X) := by
  let S : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range fun p : X × A ↦ actRight 𝕜 p.1 p.2)
  have hann : annihilatorLeftSubmodule 𝕜 A (StrongDual 𝕜 X) =
      S.orthogonalBilin (topDualPairing 𝕜 X).flip := by
    ext f
    simp only [annihilatorLeftSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Submodule.mem_orthogonalBilin,
      LinearMap.flip_apply, topDualPairing_apply]
    constructor
    · intro hf x hx
      refine Submodule.span_induction (fun y hy ↦ ?_) (map_zero f)
        (fun _ _ _ _ h1 h2 ↦ by simp [map_add, h1, h2])
        (fun r _ _ h1 ↦ by simp [map_smul, h1]) hx
      rcases hy with ⟨⟨z, a⟩, rfl⟩
      exact congr($(hf a) z)
    · intro hf a
      ext z
      exact hf (actRight 𝕜 z a) (Submodule.subset_span ⟨(z, a), rfl⟩)
  rw [IsEssentialRightModule, essentialRightSubmodule, IsFaithfulLeftModule, hann]
  constructor
  · intro htop
    ext f
    simp only [Submodule.mem_orthogonalBilin, LinearMap.flip_apply, topDualPairing_apply,
      Submodule.mem_bot]
    refine ⟨fun hf ↦ ?_, fun hf _ _ ↦ by simp [hf]⟩
    ext x
    have hx : x ∈ S.topologicalClosure := htop.symm ▸ Submodule.mem_top
    have hker : S.topologicalClosure ≤ LinearMap.ker f.toLinearMap :=
      Submodule.topologicalClosure_minimal S (fun y hy ↦ hf y hy)
        (isClosed_singleton.preimage f.continuous)
    exact hker hx
  · intro hbot
    rw [← Submodule.orthogonalBilin_orthogonalBilin_topDualPairing_eq_topologicalClosure, hbot]
    ext x
    simp

end BanachAlgebra
