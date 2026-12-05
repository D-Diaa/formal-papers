module

public import PaperLib.CategoryTheory.Groupoid.InductiveAction
public import PaperLib.CategoryTheory.Groupoid.PartialCategory
public import PaperLib.GroupTheory.InverseSemigroup.WagnerPreston.SymmetricInverseOrder
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Basic

import PaperLib.Algebra.Group.InverseSemigroup
import PaperLib.Algebra.Group.PseudogroupQuantale
import PaperLib.CategoryTheory.Groupoid.InductiveGroupoid
import PaperLib.CategoryTheory.Groupoid.PartialGroupoid
import PaperLib.GroupTheory.Semigroup.GreenRelations
import PaperLib.GroupTheory.Semigroup.InversePremorphism
import PaperLib.GroupTheory.Semigroup.InverseStructure
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Opposite
import Mathlib.Algebra.Group.Pointwise.Set.Scalar
import Mathlib.Basic.PEquiv
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Groupoid.Basic
import Mathlib.Combinatorics.Quiver.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Set.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Tactic.FinCases

/-!
# Interoperability of Action Categories, Inductive Groupoids, and Partial Categories

Bridges single-sorted partial categories (`CategoryTheory.PartialCategory`), ESN inductive
groupoids (`InductiveGroupoid`), Nystedt global groupoid actions
(`CategoryTheory.GlobalGroupoidAction`), and action categories
(`CategoryTheory.ActionCategory`).
-/

public section

namespace PaperLib.CategoryTheory.ActionNervePartialInterop

universe u v w

open _root_.CategoryTheory
open InverseSemigroup
open PaperLib.GroupTheory.InverseWreathCohom
  (InductiveGroupoid ESNCarrier toInductiveGroupoid esnRoundTripEquiv)
open scoped Pointwise

/-! ### 1. Action Categories and Action Groupoids as Single-Sorted Partial Categories -/

section ActionTotal
variable (M : Type u) (X : Type v) [Monoid M] [MulAction M X]

/-- Single-sorted `PartialCategory` on total arrows `M × X` of `M ↻ X`. -/
noncomputable def actionTotalPartialCategory : PartialCategory (M × X) where
  comp? p q := by classical exact if q.1 • q.2 = p.2 then some (p.1 * q.1, q.2) else none
  dom p := (1, p.2); ran p := (1, p.1 • p.2)
  comp?_ran_self p := by classical simp [one_mul]
  comp?_self_dom p := by classical simp [one_smul, mul_one]
  dom_ran _ := rfl; ran_dom p := by simp [one_smul]
  comp?_isSome_iff p q := by
    rcases p with ⟨_, y⟩; rcases q with ⟨m₂, x⟩; classical rw [Option.isSome_ite]
    exact ⟨fun h ↦ Prod.ext rfl h.symm, fun h ↦ (Prod.ext_iff.mp h).2.symm⟩
  ran_comp p q z h := by
    classical split_ifs at h with hpq
    · cases h; simp [mul_smul, hpq]
  dom_comp p q z h := by
    classical split_ifs at h with hpq; cases h; rfl
  comp?_assoc p q r := by
    classical by_cases hqr : r.1 • r.2 = q.2 <;> by_cases hpq : q.1 • q.2 = p.2 <;>
      simp [hpq, hqr, mul_smul, mul_assoc]

variable {M X}
/-- Value of `(actionTotalPartialCategory M X).comp? p q` when `q.1 • q.2 = p.2`. -/
@[simp, grind =] lemma actionTotalPartialCategory_comp?_of_eq {p q : M × X} (h : q.1 • q.2 = p.2) :
    (actionTotalPartialCategory M X).comp? p q = some (p.1 * q.1, q.2) := by
  classical simp [actionTotalPartialCategory, h]

/-- Value of `(actionTotalPartialCategory M X).comp? p q` when `q.1 • q.2 ≠ p.2`. -/
@[simp, grind =] lemma actionTotalPartialCategory_comp?_of_ne {p q : M × X} (h : q.1 • q.2 ≠ p.2) :
    (actionTotalPartialCategory M X).comp? p q = none := by
  classical simp [actionTotalPartialCategory, h]

/-- Composability in `actionTotalPartialCategory M X` holds iff `q.1 • q.2 = p.2`. -/
@[simp, grind =] theorem actionTotalPartialCategory_comp_iff {p q : M × X} :
    (actionTotalPartialCategory M X).Comp p q ↔ q.1 • q.2 = p.2 := by
  rw [PartialCategory.comp_def]; classical simp [actionTotalPartialCategory]

/-- Totalized composition in `actionTotalPartialCategory M X`. -/
@[simp, grind =] theorem actionTotalPartialCategory_comp {p q : M × X}
    (h : (actionTotalPartialCategory M X).Comp p q) :
    (actionTotalPartialCategory M X).comp p q h = (p.1 * q.1, q.2) :=
  (actionTotalPartialCategory M X).comp_eq_of_comp?_eq_some
    (actionTotalPartialCategory_comp?_of_eq (actionTotalPartialCategory_comp_iff.mp h)) h

/-- Domain identity in `actionTotalPartialCategory M X`. -/
@[simp, grind =] lemma actionTotalPartialCategory_dom (p : M × X) :
    (actionTotalPartialCategory M X).dom p = (1, p.2) := by rfl

/-- Range identity in `actionTotalPartialCategory M X`. -/
@[simp, grind =] lemma actionTotalPartialCategory_ran (p : M × X) :
    (actionTotalPartialCategory M X).ran p = (1, p.1 • p.2) := by rfl

/-- Identities in `actionTotalPartialCategory M X` are pairs `(1, x)`. -/
@[simp, grind =] theorem actionTotalPartialCategory_isIdentity_iff {p : M × X} :
    (actionTotalPartialCategory M X).IsIdentity p ↔ p.1 = 1 := by
  rcases p with ⟨m, x⟩; simp [PartialCategory.isIdentity_def, Prod.ext_iff, eq_comm]

variable (M X)
/-- Bijection between the identities of `actionTotalPartialCategory M X` and `X`. -/
def actionTotalIdentitiesEquiv : (actionTotalPartialCategory M X).Identities ≃ X where
  toFun e := e.1.2; invFun x := ⟨(1, x), actionTotalPartialCategory_isIdentity_iff.mpr rfl⟩
  left_inv e := by
    rcases e with ⟨⟨m, _⟩, hm⟩; cases actionTotalPartialCategory_isIdentity_iff.mp hm; rfl
  right_inv _ := rfl
variable {M X}
/-- Forward evaluation of `actionTotalIdentitiesEquiv`. -/
@[simp, grind =] lemma actionTotalIdentitiesEquiv_apply
    (e : (actionTotalPartialCategory M X).Identities) :
    actionTotalIdentitiesEquiv M X e = e.1.2 := by rfl

/-- Inverse evaluation of `actionTotalIdentitiesEquiv`. -/
@[simp, grind =] lemma actionTotalIdentitiesEquiv_symm_apply (x : X) :
    ((actionTotalIdentitiesEquiv M X).symm x).1 = (1, x) := by rfl
end ActionTotal

section ActionGroupoid
variable (G : Type u) (X : Type v) [Group G] [MulAction G X]

/-- Single-sorted `PartialGroupoid` on total arrows `G × X` of a group action `G ↻ X`. -/
noncomputable def actionGroupoidPartialGroupoid : PartialGroupoid (G × X) :=
  PartialGroupoid.ofRenaultGroupoid
    { mul? := fun p q ↦ by
        classical exact if q.1 • q.2 = p.2 then some (p.1 * q.1, q.2) else none
      inv := fun p ↦ (p.1⁻¹, p.1 • p.2)
      inv_inv := fun ⟨g, x⟩ ↦ Prod.ext (inv_inv g) (inv_smul_smul g x)
      mul?_assoc_of_comp := fun _ _ _ hpq hqr ↦ by
        classical simp only [Option.isSome_ite] at hpq hqr; simp [hpq, hqr, mul_smul, mul_assoc]
      comp_inv_self := fun _ ↦ by classical simp
      inv_mul_cancel_left := fun p q hpq ↦ by
        classical have h : q.1 • q.2 = p.2 := by simpa only [Option.isSome_ite] using hpq
        have h2 : (p.1 * q.1) • q.2 = p.1 • p.2 := by rw [mul_smul, h]
        simp only [h, h2, ↓reduceIte, Option.bind_some, inv_mul_cancel_left]
      comp_self_inv := fun _ ↦ by classical simp [inv_smul_smul]
      mul_inv_cancel_right := fun p q hpq ↦ by
        classical have h : q.1 • q.2 = p.2 := by simpa only [Option.isSome_ite] using hpq
        have h2 : q.1⁻¹ • p.2 = q.2 := by rw [← h, inv_smul_smul]
        simp only [h, h2, ↓reduceIte, Option.bind_some, mul_inv_cancel_right] }

variable {G X}
/-- Value of `(actionGroupoidPartialGroupoid G X).mul? p q` when `q.1 • q.2 = p.2`. -/
lemma actionGroupoidPartialGroupoid_mul?_of_eq {p q : G × X} (h : q.1 • q.2 = p.2) :
    (actionGroupoidPartialGroupoid G X).mul? p q = some (p.1 * q.1, q.2) := by
  rw [actionGroupoidPartialGroupoid, PartialGroupoid.ofRenaultGroupoid_mul?]; classical simp [h]

/-- Value of `(actionGroupoidPartialGroupoid G X).mul? p q` when `q.1 • q.2 ≠ p.2`. -/
lemma actionGroupoidPartialGroupoid_mul?_of_ne {p q : G × X} (h : q.1 • q.2 ≠ p.2) :
    (actionGroupoidPartialGroupoid G X).mul? p q = none := by
  rw [actionGroupoidPartialGroupoid, PartialGroupoid.ofRenaultGroupoid_mul?]; classical simp [h]

/-- Composability in `actionGroupoidPartialGroupoid G X` holds iff `q.1 • q.2 = p.2`. -/
@[simp, grind =] theorem actionGroupoidPartialGroupoid_comp_iff {p q : G × X} :
    (actionGroupoidPartialGroupoid G X).Comp p q ↔ q.1 • q.2 = p.2 := by
  rw [PartialGroupoid.comp_def, actionGroupoidPartialGroupoid,
    PartialGroupoid.ofRenaultGroupoid_mul?]; classical simp

/-- Totalized product in `actionGroupoidPartialGroupoid G X`. -/
@[simp, grind =] theorem actionGroupoidPartialGroupoid_mul {p q : G × X}
    (h : (actionGroupoidPartialGroupoid G X).Comp p q) :
    (actionGroupoidPartialGroupoid G X).mul p q h = (p.1 * q.1, q.2) :=
  (actionGroupoidPartialGroupoid G X).mul_eq_of_mul?_eq_some
    (actionGroupoidPartialGroupoid_mul?_of_eq (actionGroupoidPartialGroupoid_comp_iff.mp h)) h

/-- Inversion in `actionGroupoidPartialGroupoid G X`. -/
@[simp, grind =] lemma actionGroupoidPartialGroupoid_inv (p : G × X) :
    (actionGroupoidPartialGroupoid G X).inv p = (p.1⁻¹, p.1 • p.2) :=
  PartialGroupoid.ofRenaultGroupoid_inv _ p

/-- Domain identity in `actionGroupoidPartialGroupoid G X`. -/
@[simp, grind =] lemma actionGroupoidPartialGroupoid_dom (p : G × X) :
    (actionGroupoidPartialGroupoid G X).dom p = (1, p.2) := Option.some.inj <| by
  have h := (actionGroupoidPartialGroupoid G X).mul?_inv_self p
  rw [actionGroupoidPartialGroupoid_inv, actionGroupoidPartialGroupoid_mul?_of_eq rfl,
    inv_mul_cancel] at h; exact h.symm

/-- Range identity in `actionGroupoidPartialGroupoid G X`. -/
@[simp, grind =] lemma actionGroupoidPartialGroupoid_ran (p : G × X) :
    (actionGroupoidPartialGroupoid G X).ran p = (1, p.1 • p.2) := Option.some.inj <| by
  have h := (actionGroupoidPartialGroupoid G X).mul?_self_inv p
  rw [actionGroupoidPartialGroupoid_inv,
    actionGroupoidPartialGroupoid_mul?_of_eq (inv_smul_smul p.1 p.2), mul_inv_cancel] at h
  exact h.symm

/-- Identities in `actionGroupoidPartialGroupoid G X` are pairs `(1, x)`. -/
@[simp, grind =] theorem actionGroupoidPartialGroupoid_isIdentity_iff {p : G × X} :
    (actionGroupoidPartialGroupoid G X).IsIdentity p ↔ p.1 = 1 := by
  rw [(actionGroupoidPartialGroupoid G X).isIdentity_iff_eq_dom, actionGroupoidPartialGroupoid_dom]
  rcases p with ⟨g, x⟩; simp [Prod.ext_iff]

variable (G X)
/-- `(actionGroupoidPartialGroupoid G X).toPartialCategory` equals `actionTotalPartialCategory`. -/
@[simp, grind =] theorem actionGroupoidPartialGroupoid_toPartialCategory :
    (actionGroupoidPartialGroupoid G X).toPartialCategory = actionTotalPartialCategory G X := by
  refine PartialCategory.ext (funext fun p ↦ funext fun q ↦ ?_)
    (funext fun p ↦ by simp [PartialGroupoid.toPartialCategory_dom])
    (funext fun p ↦ by simp [PartialGroupoid.toPartialCategory_ran])
  by_cases h : q.1 • q.2 = p.2
  · rw [PartialGroupoid.toPartialCategory_comp?, actionGroupoidPartialGroupoid_mul?_of_eq h,
      actionTotalPartialCategory_comp?_of_eq h]
  · rw [PartialGroupoid.toPartialCategory_comp?, actionGroupoidPartialGroupoid_mul?_of_ne h,
      actionTotalPartialCategory_comp?_of_ne h]
end ActionGroupoid

section ActionCategoryComparison
private def actionTotalSigmaEquiv (M : Type u) (X : Type v) [Monoid M] [MulAction M X] :
    (Σ x y : ActionCategory M X, x ⟶ y) ≃ M × X :=
  Equiv.trans ⟨fun p ↦ ⟨p.1, p.2.1, p.2.2⟩, fun q ↦ ⟨q.left, q.right, q.hom⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩ (ActionCategory.totalEquiv M X)

private lemma actionTotalSigmaEquiv_apply {M : Type u} {X : Type v} [Monoid M] [MulAction M X]
    (p : Σ x y : ActionCategory M X, x ⟶ y) :
    actionTotalSigmaEquiv M X p = (p.2.2.hom, p.1.back) := by simp [actionTotalSigmaEquiv]

/-- `(PartialGroupoid.ofCatGroupoid C).toPartialCategory = PartialCategory.ofSmallCategory C`. -/
@[scoped simp] theorem ofCatGroupoid_toPartialCategory_eq_ofSmallCategory (C : Type u)
    [Groupoid.{u} C] :
    (PartialGroupoid.ofCatGroupoid C).toPartialCategory = PartialCategory.ofSmallCategory C := by
  refine PartialCategory.ext (funext fun ⟨x₁, _, _⟩ ↦ funext fun ⟨_, y₂, _⟩ ↦ ?_)
    (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
  by_cases h : y₂ = x₁
  · subst h; rw [PartialGroupoid.toPartialCategory_comp?, PartialGroupoid.ofCatGroupoid_mul?_eq,
      PartialCategory.ofSmallCategory_comp?_eq]
  · rw [PartialGroupoid.toPartialCategory_comp?,
      (PartialGroupoid.ofCatGroupoid C).mul?_eq_none_iff.mpr
        (fun hc ↦ h (PartialGroupoid.ofCatGroupoid_comp_iff.mp hc)),
      (PartialCategory.ofSmallCategory C).comp?_eq_none_iff.mpr
        (fun hc ↦ h (PartialCategory.ofSmallCategory_comp_iff.mp hc))]

/-- `PartialCategory.Iso` between `ofSmallCategory (ActionCategory M X)` and
`actionTotalPartialCategory M X`. -/
noncomputable def actionTotalIsoOfSmallCategory (M : Type u) (X : Type u)
    [Monoid M] [MulAction M X] :
    (PartialCategory.ofSmallCategory (ActionCategory M X)).Iso
      (actionTotalPartialCategory M X) := by
  let e := actionTotalSigmaEquiv M X
  have hf : (PartialCategory.ofSmallCategory (ActionCategory M X)).IsHom
      (actionTotalPartialCategory M X) e :=
    ⟨fun ⟨_, _, _⟩ ↦ by simp [e, PartialCategory.ofSmallCategory_dom, actionTotalSigmaEquiv_apply],
     fun ⟨_, _, f⟩ ↦ by
      simp only [e, PartialCategory.ofSmallCategory_ran, actionTotalSigmaEquiv_apply,
        ActionCategory.id_hom, actionTotalPartialCategory_ran]
      exact Prod.ext rfl f.map_val.symm,
     fun ⟨y, _, g⟩ ⟨_, y', f⟩ hpq ↦ by
      obtain rfl : y' = y := PartialCategory.ofSmallCategory_comp_iff.mp hpq
      rw [PartialCategory.ofSmallCategory_comp?_eq, Option.map_some, actionTotalSigmaEquiv_apply,
        actionTotalSigmaEquiv_apply, actionTotalSigmaEquiv_apply, ActionCategory.comp_hom,
        actionTotalPartialCategory_comp?_of_eq f.map_val]⟩
  exact ⟨e, hf, PartialCategory.isHom_equiv_symm e hf⟩

/-- Forward evaluation of `actionTotalIsoOfSmallCategory`. -/
@[simp, grind =] lemma actionTotalIsoOfSmallCategory_apply (M : Type u) (X : Type u)
    [Monoid M] [MulAction M X] (p : Σ x y : ActionCategory M X, x ⟶ y) :
    actionTotalIsoOfSmallCategory M X p =
      ActionCategory.totalEquiv M X ⟨p.1, p.2.1, p.2.2⟩ := by rfl

/-- Inverse evaluation of `actionTotalIsoOfSmallCategory`. -/
@[simp, grind =] lemma actionTotalIsoOfSmallCategory_symm_apply (M : Type u) (X : Type u)
    [Monoid M] [MulAction M X] (p : M × X) :
    (actionTotalIsoOfSmallCategory M X).symm p =
      let q := (ActionCategory.totalEquiv M X).symm p; ⟨q.left, q.right, q.hom⟩ := by rfl

/-- `PartialCategory.Iso` between `(PartialGroupoid.ofCatGroupoid (ActionCategory G X))`
and `actionTotalPartialCategory G X`. -/
noncomputable def actionGroupoidIsoOfCatGroupoid (G : Type u) (X : Type v)
    [Group G] [MulAction G X] :
    (PartialGroupoid.ofCatGroupoid (ActionCategory G X)).toPartialCategory.Iso
      (actionTotalPartialCategory G X) := by
  let e := actionTotalSigmaEquiv G X
  have hf : (PartialGroupoid.ofCatGroupoid (ActionCategory G X)).toPartialCategory.IsHom
      (actionTotalPartialCategory G X) e := by
    rw [← actionGroupoidPartialGroupoid_toPartialCategory G X,
      PartialGroupoid.toPartialCategory_isHom_iff]
    exact fun ⟨y, _, g⟩ ⟨_, y', f⟩ hpq ↦ by
      obtain rfl : y' = y := PartialGroupoid.ofCatGroupoid_comp_iff.mp hpq
      rw [PartialGroupoid.ofCatGroupoid_mul?_eq, Option.map_some, actionTotalSigmaEquiv_apply,
        actionTotalSigmaEquiv_apply, actionTotalSigmaEquiv_apply, ActionCategory.comp_hom,
        actionGroupoidPartialGroupoid_mul?_of_eq f.map_val]
  exact ⟨e, hf, PartialCategory.isHom_equiv_symm e hf⟩

/-- Forward evaluation of `actionGroupoidIsoOfCatGroupoid`. -/
@[simp, grind =] lemma actionGroupoidIsoOfCatGroupoid_apply (G : Type u) (X : Type v)
    [Group G] [MulAction G X] (p : Σ x y : ActionCategory G X, x ⟶ y) :
    actionGroupoidIsoOfCatGroupoid G X p =
      ActionCategory.totalEquiv G X ⟨p.1, p.2.1, p.2.2⟩ := by rfl

/-- **Total-arrow action groupoid correspondence** matching `ofCatGroupoid (ActionCategory G X)`,
`ofSmallCategory (ActionCategory G X)`, and `actionTotalPartialCategory G X`. -/
theorem actionGroupoid_toPartialCategory_total (G : Type u) (X : Type u)
    [Group G] [MulAction G X] :
    let 𝒞₁ := (PartialGroupoid.ofCatGroupoid (ActionCategory G X)).toPartialCategory
    let 𝒞₂ := PartialCategory.ofSmallCategory (ActionCategory G X)
    let 𝒞₃ := actionTotalPartialCategory G X
    let e : (Σ x y : ActionCategory G X, x ⟶ y) → G × X :=
      fun p ↦ ActionCategory.totalEquiv G X ⟨p.1, p.2.1, p.2.2⟩
    𝒞₁ = 𝒞₂ ∧ (∀ p q, 𝒞₁.Comp p q ↔ 𝒞₃.dom (e p) = 𝒞₃.ran (e q)) ∧
    (∀ p q (hpq : 𝒞₁.Comp p q), ∃ h' : 𝒞₃.Comp (e p) (e q),
      e (𝒞₁.comp p q hpq) = 𝒞₃.comp (e p) (e q) h') ∧
    (∀ p, e (𝒞₁.dom p) = 𝒞₃.dom (e p)) ∧ (∀ p, e (𝒞₁.ran p) = 𝒞₃.ran (e p)) ∧
    (∀ p, 𝒞₁.IsIdentity p ↔ 𝒞₃.IsIdentity (e p)) := by
  intro 𝒞₁ 𝒞₂ 𝒞₃ e; let iso := actionGroupoidIsoOfCatGroupoid G X
  have he_eq : e = iso := funext fun p ↦ (actionGroupoidIsoOfCatGroupoid_apply G X p).symm
  have hf : 𝒞₁.IsHom 𝒞₃ e := he_eq ▸ iso.isHom_toFun
  have hs : 𝒞₁.IsStrongHom 𝒞₃ e := he_eq ▸ hf.isStrongHom_of_injective iso.toEquiv.injective
  refine ⟨ofCatGroupoid_toPartialCategory_eq_ofSmallCategory (ActionCategory G X),
    fun p q ↦ ⟨fun h ↦ 𝒞₃.comp_iff_dom_eq_ran.mp (hf.comp_map h),
      fun h ↦ hs.2 (𝒞₃.comp_iff_dom_eq_ran.mpr h)⟩,
    fun p q hpq ↦ ⟨hf.comp_map hpq, (hf.map_comp hpq).symm⟩, hf.map_dom, hf.map_ran,
    fun p ↦ ⟨fun hp ↦ hf.map_isIdentity hp, fun hp ↦ ?_⟩⟩
  have hinv := iso.isHom_invFun.map_isIdentity (he_eq ▸ hp)
  rwa [show iso.toEquiv.symm (iso p) = p from iso.toEquiv.symm_apply_apply p] at hinv
end ActionCategoryComparison

section EquivariantFunctoriality
variable {M : Type u} {N : Type v} {X : Type w} {Y : Type*}
  [Monoid M] [Monoid N] [MulAction M X] [MulAction N Y]

/-- Equivariant pair `(φ : M →* N, f : X → Y)` as a bundled `PartialCategory.Hom`. -/
noncomputable def actionTotalMapHom (φ : M →* N) (f : X → Y)
    (hf : ∀ (m : M) (x : X), f (m • x) = φ m • f x) :
    (actionTotalPartialCategory M X).Hom (actionTotalPartialCategory N Y) where
  toFun := Prod.map φ f
  isHom' := ⟨fun _ ↦ Prod.ext (map_one φ) rfl, fun ⟨m, x⟩ ↦ Prod.ext (map_one φ) (hf m x),
    fun ⟨m', y⟩ ⟨m, x⟩ hc ↦ by
      have hm : m • x = y := actionTotalPartialCategory_comp_iff.mp hc
      have hm' : (Prod.map φ f (m, x)).1 • (Prod.map φ f (m, x)).2 =
          (Prod.map φ f (m', y)).2 := by dsimp only [Prod.map]; rw [← hf, hm]
      rw [actionTotalPartialCategory_comp?_of_eq hm', actionTotalPartialCategory_comp?_of_eq hm,
        Option.map_some]; dsimp only [Prod.map]; rw [map_mul]⟩

/-- Evaluation of `actionTotalMapHom`. -/
@[simp, grind =] lemma actionTotalMapHom_apply (φ : M →* N) (f : X → Y)
    (hf : ∀ (m : M) (x : X), f (m • x) = φ m • f x) (p : M × X) :
    actionTotalMapHom φ f hf p = (φ p.1, f p.2) := by rfl

/-- Identity equivariant pair induces `PartialCategory.Hom.id`. -/
theorem actionTotalMapHom_id :
    actionTotalMapHom (MonoidHom.id M) id (fun _ _ ↦ rfl) =
      PartialCategory.Hom.id (actionTotalPartialCategory M X) := by ext p <;> rfl

/-- Functoriality of `actionTotalMapHom` under composition of equivariant pairs. -/
theorem actionTotalMapHom_comp {P : Type*} {Z : Type*} [Monoid P] [MulAction P Z]
    (ψ : N →* P) (g : Y → Z) (hg : ∀ (n : N) (y : Y), g (n • y) = ψ n • g y)
    (φ : M →* N) (f : X → Y) (hf : ∀ (m : M) (x : X), f (m • x) = φ m • f x) :
    actionTotalMapHom (ψ.comp φ) (g ∘ f)
        (fun m x ↦ by simp only [Function.comp_apply, MonoidHom.comp_apply, hf, hg]) =
      (actionTotalMapHom ψ g hg).comp (actionTotalMapHom φ f hf) := by ext p <;> rfl

/-- `Prod.map φ f` is a *strong* partial category homomorphism iff `f : X → Y` is injective. -/
theorem isStrongHom_actionTotalMap_iff (φ : M →* N) (f : X → Y)
    (hf : ∀ (m : M) (x : X), f (m • x) = φ m • f x) :
    (actionTotalPartialCategory M X).IsStrongHom (actionTotalPartialCategory N Y)
        (Prod.map φ f) ↔ Function.Injective f := by
  have hhom : (actionTotalPartialCategory M X).IsHom (actionTotalPartialCategory N Y)
      (Prod.map φ f) := (actionTotalMapHom φ f hf).isHom
  rw [PartialCategory.isStrongHom_iff_injOn_identities hhom]
  refine ⟨fun hinj x₁ x₂ hfx ↦ congrArg _root_.Prod.snd (hinj
      (actionTotalPartialCategory_isIdentity_iff.mpr rfl)
      (actionTotalPartialCategory_isIdentity_iff.mpr rfl)
      (show Prod.map (⇑φ) f (1, x₁) = Prod.map (⇑φ) f (1, x₂) from Prod.ext rfl hfx)),
    fun hinj ⟨m₁, _⟩ he₁ ⟨m₂, _⟩ he₂ heq ↦ Prod.ext
      ((actionTotalPartialCategory_isIdentity_iff.mp he₁).trans
        (actionTotalPartialCategory_isIdentity_iff.mp he₂).symm)
      (hinj (congrArg _root_.Prod.snd heq))⟩

/-- Strong homomorphism induced by an equivariant pair `(φ, f)` with `f` injective. -/
noncomputable def actionTotalMapStrongHom (φ : M →* N) (f : X → Y)
    (hf : ∀ (m : M) (x : X), f (m • x) = φ m • f x) (hinj : Function.Injective f) :
    (actionTotalPartialCategory M X).StrongHom (actionTotalPartialCategory N Y) :=
  ⟨Prod.map φ f, (isStrongHom_actionTotalMap_iff φ f hf).mpr hinj⟩

/-- Evaluation of `actionTotalMapStrongHom`. -/
@[simp, grind =] lemma actionTotalMapStrongHom_apply (φ : M →* N) (f : X → Y)
    (hf : ∀ (m : M) (x : X), f (m • x) = φ m • f x) (hinj : Function.Injective f) (p : M × X) :
    actionTotalMapStrongHom φ f hf hinj p = (φ p.1, f p.2) := by rfl
end EquivariantFunctoriality

/-! ### 2. `InductiveGroupoid` as `PartialCategory` and ESN Restricted Composition -/

section InductiveGroupoidBridge
private lemma inductiveGroupoid_compMul_congr (I : InductiveGroupoid.{u}) {a₁ a₂ b₁ b₂ : I.carrier}
    (h₁ : I.dom a₁ = I.ran b₁) (h₂ : I.dom a₂ = I.ran b₂) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    I.compMul a₁ b₁ h₁ = I.compMul a₂ b₂ h₂ := by subst ha hb; rfl

/-- `PartialGroupoid` on `I.carrier` with restricted multiplication `I.compMul` and `I.inv`. -/
noncomputable def inductiveGroupoidToPartialGroupoid (I : InductiveGroupoid.{u}) :
    PartialGroupoid I.carrier :=
  PartialGroupoid.ofRenaultGroupoid
    { mul? := fun a b ↦ by
        classical exact if h : I.dom a = I.ran b then some (I.compMul a b h) else none
      inv := I.inv, inv_inv := I.inv_inv
      mul?_assoc_of_comp := fun a b c hab hbc ↦ by
        classical have h1 : I.dom a = I.ran b := by by_contra hne; simp [hne] at hab
        have h2 : I.dom b = I.ran c := by by_contra hne; simp [hne] at hbc
        simp [h1, h2, I.dom_compMul h1, I.ran_compMul h2, (I.compMul_assoc h1 h2).symm]
      comp_inv_self := fun _ ↦ by classical simp [I.dom_inv]
      inv_mul_cancel_left := fun a b hab ↦ by
        classical have h1 : I.dom a = I.ran b := by by_contra hne; simp [hne] at hab
        simp only [h1, ↓reduceDIte, Option.bind_some, I.dom_inv, I.ran_compMul h1,
          Option.some.injEq]; rw [← I.compMul_assoc (I.dom_inv a) h1]
        exact (inductiveGroupoid_compMul_congr I (by rw [I.dom_compMul, h1]) (I.dom_ran b)
          ((I.inv_compMul_self a).trans h1) rfl).trans (I.ran_compMul_self b)
      comp_self_inv := fun a ↦ by classical simp [(I.ran_inv a).symm]
      mul_inv_cancel_right := fun a b hab ↦ by
        classical have h1 : I.dom a = I.ran b := by by_contra hne; simp [hne] at hab
        simp only [h1, ↓reduceDIte, Option.bind_some, I.dom_compMul h1, I.ran_inv,
          Option.some.injEq]; rw [I.compMul_assoc h1 (I.ran_inv b).symm]
        exact (inductiveGroupoid_compMul_congr I (by rw [h1, I.ran_compMul]) (I.ran_dom a).symm
          rfl ((I.compMul_inv_self b).trans h1.symm)).trans (I.compMul_dom a) }

variable {I : InductiveGroupoid.{u}}
/-- Value of `(inductiveGroupoidToPartialGroupoid I).mul? a b` when `I.dom a = I.ran b`. -/
lemma inductiveGroupoidToPartialGroupoid_mul?_of_eq {a b : I.carrier} (h : I.dom a = I.ran b) :
    (inductiveGroupoidToPartialGroupoid I).mul? a b = some (I.compMul a b h) := by
  rw [inductiveGroupoidToPartialGroupoid, PartialGroupoid.ofRenaultGroupoid_mul?]
  classical simp [h]

/-- Value of `(inductiveGroupoidToPartialGroupoid I).mul? a b` when `I.dom a ≠ I.ran b`. -/
lemma inductiveGroupoidToPartialGroupoid_mul?_of_ne {a b : I.carrier} (h : I.dom a ≠ I.ran b) :
    (inductiveGroupoidToPartialGroupoid I).mul? a b = none := by
  rw [inductiveGroupoidToPartialGroupoid, PartialGroupoid.ofRenaultGroupoid_mul?]
  classical simp [h]

/-- Composability in `inductiveGroupoidToPartialGroupoid I` holds iff `I.dom a = I.ran b`. -/
@[simp, grind =] theorem inductiveGroupoidToPartialGroupoid_comp_iff {a b : I.carrier} :
    (inductiveGroupoidToPartialGroupoid I).Comp a b ↔ I.dom a = I.ran b := by
  rw [PartialGroupoid.comp_def, inductiveGroupoidToPartialGroupoid,
    PartialGroupoid.ofRenaultGroupoid_mul?]; classical simp

/-- Totalized multiplication in `inductiveGroupoidToPartialGroupoid I` agrees with `I.compMul`. -/
@[simp, grind =] theorem inductiveGroupoidToPartialGroupoid_mul {a b : I.carrier}
    (h : (inductiveGroupoidToPartialGroupoid I).Comp a b) :
    (inductiveGroupoidToPartialGroupoid I).mul a b h =
      I.compMul a b (inductiveGroupoidToPartialGroupoid_comp_iff.mp h) :=
  (inductiveGroupoidToPartialGroupoid I).mul_eq_of_mul?_eq_some
    (inductiveGroupoidToPartialGroupoid_mul?_of_eq
      (inductiveGroupoidToPartialGroupoid_comp_iff.mp h)) h

/-- Inversion in `inductiveGroupoidToPartialGroupoid I` is `I.inv`. -/
@[simp, grind =] lemma inductiveGroupoidToPartialGroupoid_inv (I : InductiveGroupoid.{u})
    (a : I.carrier) : (inductiveGroupoidToPartialGroupoid I).inv a = I.inv a :=
  PartialGroupoid.ofRenaultGroupoid_inv _ a

/-- Domain in `inductiveGroupoidToPartialGroupoid I` is `I.dom`. -/
@[simp, grind =] lemma inductiveGroupoidToPartialGroupoid_dom (I : InductiveGroupoid.{u})
    (a : I.carrier) : (inductiveGroupoidToPartialGroupoid I).dom a = I.dom a :=
  Option.some.inj <| by
    have h := (inductiveGroupoidToPartialGroupoid I).mul?_inv_self a
    rw [inductiveGroupoidToPartialGroupoid_inv,
      inductiveGroupoidToPartialGroupoid_mul?_of_eq (I.dom_inv a), I.inv_compMul_self] at h
    exact h.symm

/-- Range in `inductiveGroupoidToPartialGroupoid I` is `I.ran`. -/
@[simp, grind =] lemma inductiveGroupoidToPartialGroupoid_ran (I : InductiveGroupoid.{u})
    (a : I.carrier) : (inductiveGroupoidToPartialGroupoid I).ran a = I.ran a :=
  Option.some.inj <| by
    have h := (inductiveGroupoidToPartialGroupoid I).mul?_self_inv a
    rw [inductiveGroupoidToPartialGroupoid_inv,
      inductiveGroupoidToPartialGroupoid_mul?_of_eq (I.ran_inv a).symm, I.compMul_inv_self] at h
    exact h.symm

/-- Identities in `inductiveGroupoidToPartialGroupoid I` coincide with `I.IsIdentity`. -/
@[simp, grind =] theorem inductiveGroupoidToPartialGroupoid_isIdentity_iff {e : I.carrier} :
    (inductiveGroupoidToPartialGroupoid I).IsIdentity e ↔ I.IsIdentity e := by
  rw [(inductiveGroupoidToPartialGroupoid I).isIdentity_iff_eq_dom,
    inductiveGroupoidToPartialGroupoid_dom, eq_comm]

/-- Single-sorted `PartialCategory` on `I.carrier` induced by `I : InductiveGroupoid.{u}`. -/
noncomputable def inductiveGroupoidToPartialCategory (I : InductiveGroupoid.{u}) :
    PartialCategory I.carrier := (inductiveGroupoidToPartialGroupoid I).toPartialCategory

/-- Definitional unfolding of `inductiveGroupoidToPartialCategory`. -/
lemma inductiveGroupoidToPartialCategory_def (I : InductiveGroupoid.{u}) :
    inductiveGroupoidToPartialCategory I =
      (inductiveGroupoidToPartialGroupoid I).toPartialCategory := by rfl

/-- Value of `(inductiveGroupoidToPartialCategory I).comp? a b` when `I.dom a = I.ran b`. -/
@[simp, grind =] lemma inductiveGroupoidToPartialCategory_comp?_of_eq {a b : I.carrier}
    (h : I.dom a = I.ran b) :
    (inductiveGroupoidToPartialCategory I).comp? a b = some (I.compMul a b h) :=
  inductiveGroupoidToPartialGroupoid_mul?_of_eq h

/-- Value of `(inductiveGroupoidToPartialCategory I).comp? a b` when `I.dom a ≠ I.ran b`. -/
@[simp, grind =] lemma inductiveGroupoidToPartialCategory_comp?_of_ne {a b : I.carrier}
    (h : I.dom a ≠ I.ran b) : (inductiveGroupoidToPartialCategory I).comp? a b = none :=
  inductiveGroupoidToPartialGroupoid_mul?_of_ne h

/-- Composability in `inductiveGroupoidToPartialCategory I` holds iff `I.dom a = I.ran b`. -/
@[simp, grind =] theorem inductiveGroupoidToPartialCategory_comp_iff {a b : I.carrier} :
    (inductiveGroupoidToPartialCategory I).Comp a b ↔ I.dom a = I.ran b :=
  inductiveGroupoidToPartialGroupoid_comp_iff

/-- Totalized composition in `inductiveGroupoidToPartialCategory I` agrees with `I.compMul`. -/
@[simp, grind =] theorem inductiveGroupoidToPartialCategory_comp {a b : I.carrier}
    (h : (inductiveGroupoidToPartialCategory I).Comp a b) :
    (inductiveGroupoidToPartialCategory I).comp a b h =
      I.compMul a b (inductiveGroupoidToPartialCategory_comp_iff.mp h) :=
  inductiveGroupoidToPartialGroupoid_mul h

/-- Domain in `inductiveGroupoidToPartialCategory I` is `I.dom`. -/
@[simp, grind =] lemma inductiveGroupoidToPartialCategory_dom (I : InductiveGroupoid.{u})
    (a : I.carrier) : (inductiveGroupoidToPartialCategory I).dom a = I.dom a :=
  inductiveGroupoidToPartialGroupoid_dom I a

/-- Range in `inductiveGroupoidToPartialCategory I` is `I.ran`. -/
@[simp, grind =] lemma inductiveGroupoidToPartialCategory_ran (I : InductiveGroupoid.{u})
    (a : I.carrier) : (inductiveGroupoidToPartialCategory I).ran a = I.ran a :=
  inductiveGroupoidToPartialGroupoid_ran I a

/-- Identities in `inductiveGroupoidToPartialCategory I` coincide with `I.IsIdentity`. -/
@[simp, grind =] theorem inductiveGroupoidToPartialCategory_isIdentity_iff {e : I.carrier} :
    (inductiveGroupoidToPartialCategory I).IsIdentity e ↔ I.IsIdentity e := by
  rw [inductiveGroupoidToPartialCategory_def, PartialGroupoid.toPartialCategory_isIdentity_iff,
    inductiveGroupoidToPartialGroupoid_isIdentity_iff]

/-- Every `InductiveGroupoid` satisfies `PartialGroupoid.IsInductiveGroupoid`. -/
theorem inductiveGroupoidToPartialGroupoid_isInductiveGroupoid (I : InductiveGroupoid.{u}) :
    @PartialGroupoid.IsInductiveGroupoid I.carrier
      (inductiveGroupoidToPartialGroupoid I) I.partialOrder := by
  let _ : PartialOrder I.carrier := I.partialOrder
  refine ⟨⟨fun _ _ h ↦ ?_, fun x y u v hxy huv hxu hyv ↦ ?_, fun x e he hle ↦ ?_⟩,
    fun e f he hf ↦ ?_⟩
  · simpa only [inductiveGroupoidToPartialGroupoid_inv] using I.inv_mono h
  · rw [inductiveGroupoidToPartialGroupoid_mul hxy, inductiveGroupoidToPartialGroupoid_mul huv]
    exact I.compMul_mono _ _ hxu hyv
  · simpa only [inductiveGroupoidToPartialGroupoid_dom] using I.existsUnique_restrict x e
      (inductiveGroupoidToPartialGroupoid_isIdentity_iff.mp he)
      (by simpa only [inductiveGroupoidToPartialGroupoid_dom] using hle)
  · have he' := inductiveGroupoidToPartialGroupoid_isIdentity_iff.mp he
    have hf' := inductiveGroupoidToPartialGroupoid_isIdentity_iff.mp hf
    let m := I.idemInf ⟨e, he'⟩ ⟨f, hf'⟩
    exact ⟨m.1, inductiveGroupoidToPartialGroupoid_isIdentity_iff.mpr m.2,
      I.idemInf_le_left _ _, I.idemInf_le_right _ _, fun g hg hge hgf ↦ I.le_idemInf ⟨e, he'⟩
        ⟨f, hf'⟩ ⟨g, inductiveGroupoidToPartialGroupoid_isIdentity_iff.mp hg⟩ hge hgf⟩
end InductiveGroupoidBridge

section RestrictedCompositionAssoc
/-- Exact triple restricted-composability criterion in any `PartialCategory C` (right-assoc). -/
theorem partialCategory_restrictedComp_assoc_iff {C : Type u} (𝒞 : PartialCategory C) (x y z : C) :
    ((𝒞.comp? y z).bind (𝒞.comp? x ·)).isSome ↔ 𝒞.dom x = 𝒞.ran y ∧ 𝒞.dom y = 𝒞.ran z := by
  rw [𝒞.comp_assoc_iff, 𝒞.comp_iff_dom_eq_ran, 𝒞.comp_iff_dom_eq_ran]

/-- Exact triple restricted-composability criterion in any `PartialCategory C` (left-assoc). -/
theorem partialCategory_restrictedComp_assoc_left_iff {C : Type u} (𝒞 : PartialCategory C)
    (x y z : C) :
    ((𝒞.comp? x y).bind (𝒞.comp? · z)).isSome ↔ 𝒞.dom x = 𝒞.ran y ∧ 𝒞.dom y = 𝒞.ran z := by
  rw [← 𝒞.comp?_assoc x y z]; exact partialCategory_restrictedComp_assoc_iff 𝒞 x y z

/-- Equality of triple `PartialCategory.comp` and both `Option.bind` evaluations. -/
theorem partialCategory_restrictedComp_triple_eq {C : Type u} (𝒞 : PartialCategory C)
    {x y z : C} (hxy : 𝒞.dom x = 𝒞.ran y) (hyz : 𝒞.dom y = 𝒞.ran z) :
    let hx := 𝒞.comp_iff_dom_eq_ran.mpr hxy; let hy := 𝒞.comp_iff_dom_eq_ran.mpr hyz
    let hr := (partialCategory_restrictedComp_assoc_iff 𝒞 x y z).mpr ⟨hxy, hyz⟩
    let hl := (partialCategory_restrictedComp_assoc_left_iff 𝒞 x y z).mpr ⟨hxy, hyz⟩
    𝒞.comp x (𝒞.comp y z hy) (𝒞.comp_right_comp hx hy) =
        𝒞.comp (𝒞.comp x y hx) z (𝒞.comp_left_comp hx hy) ∧
      ((𝒞.comp? y z).bind (𝒞.comp? x ·)).get hr =
        𝒞.comp x (𝒞.comp y z hy) (𝒞.comp_right_comp hx hy) ∧
      ((𝒞.comp? x y).bind (𝒞.comp? · z)).get hl =
        𝒞.comp (𝒞.comp x y hx) z (𝒞.comp_left_comp hx hy) := by
  intro hx hy hr hl; refine ⟨𝒞.comp_assoc hx hy, Option.some.inj ?_, Option.some.inj ?_⟩
  · rw [Option.some_get, 𝒞.comp?_eq_some hy, Option.bind_some, 𝒞.comp?_eq_some]
  · rw [Option.some_get, 𝒞.comp?_eq_some hx, Option.bind_some, 𝒞.comp?_eq_some]

/-- ESN specialization of `partialCategory_restrictedComp_assoc_iff`. -/
theorem inductiveGroupoid_restrictedComp_assoc_iff (I : InductiveGroupoid.{u}) (x y z : I.carrier) :
    (((inductiveGroupoidToPartialCategory I).comp? y z).bind
        ((inductiveGroupoidToPartialCategory I).comp? x ·)).isSome ↔
      I.dom x = I.ran y ∧ I.dom y = I.ran z := by
  simpa only [inductiveGroupoidToPartialCategory_dom, inductiveGroupoidToPartialCategory_ran] using
    partialCategory_restrictedComp_assoc_iff (inductiveGroupoidToPartialCategory I) x y z

/-- Triple restricted composition in `inductiveGroupoidToPartialCategory I`, `I.compMul`, and
`I.pseudoproduct` coincide on composable triples. -/
theorem inductiveGroupoid_restrictedComp_triple_eq (I : InductiveGroupoid.{u})
    {x y z : I.carrier} (hxy : I.dom x = I.ran y) (hyz : I.dom y = I.ran z) :
    let 𝒞 := inductiveGroupoidToPartialCategory I
    let hx := inductiveGroupoidToPartialCategory_comp_iff.mpr hxy
    let hy := inductiveGroupoidToPartialCategory_comp_iff.mpr hyz
    I.pseudoproduct x (I.pseudoproduct y z) =
        𝒞.comp x (𝒞.comp y z hy) (𝒞.comp_right_comp hx hy) ∧
      𝒞.comp x (𝒞.comp y z hy) (𝒞.comp_right_comp hx hy) =
        I.compMul x (I.compMul y z hyz) (by rw [hxy, I.ran_compMul hyz]) ∧
      I.compMul x (I.compMul y z hyz) (by rw [hxy, I.ran_compMul hyz]) =
        I.compMul (I.compMul x y hxy) z (by rw [I.dom_compMul hxy, hyz]) ∧
      I.compMul (I.compMul x y hxy) z (by rw [I.dom_compMul hxy, hyz]) =
        𝒞.comp (𝒞.comp x y hx) z (𝒞.comp_left_comp hx hy) ∧
      𝒞.comp (𝒞.comp x y hx) z (𝒞.comp_left_comp hx hy) =
        I.pseudoproduct (I.pseudoproduct x y) z := by
  intro 𝒞 hx hy
  have hr : 𝒞.comp x (𝒞.comp y z hy) (𝒞.comp_right_comp hx hy) =
      I.compMul x (I.compMul y z hyz) (by rw [hxy, I.ran_compMul hyz]) := by
    rw [inductiveGroupoidToPartialCategory_comp]
    exact inductiveGroupoid_compMul_congr I _ _ rfl (inductiveGroupoidToPartialCategory_comp hy)
  have hl : I.compMul (I.compMul x y hxy) z (by rw [I.dom_compMul hxy, hyz]) =
      𝒞.comp (𝒞.comp x y hx) z (𝒞.comp_left_comp hx hy) := by
    rw [inductiveGroupoidToPartialCategory_comp]
    exact inductiveGroupoid_compMul_congr I _ _
      (inductiveGroupoidToPartialCategory_comp hx).symm rfl
  refine ⟨?_, hr, (I.compMul_assoc hxy hyz).symm, hl, ?_⟩
  · rw [I.pseudoproduct_eq_compMul hyz, I.pseudoproduct_eq_compMul (by rw [hxy, I.ran_compMul hyz]),
      ← hr]
  · rw [← hl, I.pseudoproduct_eq_compMul hxy,
      I.pseudoproduct_eq_compMul (by rw [I.dom_compMul hxy, hyz])]

/-- ESN `InductiveGroupoid` on `ESNCarrier S` built from `PartialGroupoid.ofInverseSemigroup S`. -/
@[expose] noncomputable def esnCarrierInductiveGroupoid (S : Type u) [InverseSemigroup S] :
    InductiveGroupoid.{u} where
  carrier := ESNCarrier S
  partialOrder :=
    { le := fun a b ↦ NaturalLE a.val b.val, le_refl := fun a ↦ NaturalLE.refl a.val
      le_trans := fun _ _ _ ↦ NaturalLE.trans
      le_antisymm := fun _ _ h1 h2 ↦ ESNCarrier.ext (h1.antisymm h2) }
  inv a := ⟨star a.val⟩; dom a := ⟨star a.val * a.val⟩; ran a := ⟨a.val * star a.val⟩
  compMul a b _ := ⟨a.val * b.val⟩
  dom_dom a := ESNCarrier.ext ((congrArg (· * (star a.val * a.val))
    (star_eq_self_of_mem_idempotents (star_mul_self_mem_idempotents a.val))).trans
    (mem_idempotents_iff.mp (star_mul_self_mem_idempotents a.val)))
  ran_dom a := ESNCarrier.ext ((congrArg ((star a.val * a.val) * ·)
    (star_eq_self_of_mem_idempotents (star_mul_self_mem_idempotents a.val))).trans
    (mem_idempotents_iff.mp (star_mul_self_mem_idempotents a.val)))
  dom_ran a := ESNCarrier.ext ((congrArg (· * (a.val * star a.val))
    (star_eq_self_of_mem_idempotents (mul_star_self_mem_idempotents a.val))).trans
    (mem_idempotents_iff.mp (mul_star_self_mem_idempotents a.val)))
  ran_ran a := ESNCarrier.ext ((congrArg ((a.val * star a.val) * ·)
    (star_eq_self_of_mem_idempotents (mul_star_self_mem_idempotents a.val))).trans
    (mem_idempotents_iff.mp (mul_star_self_mem_idempotents a.val)))
  dom_compMul {a b} hab := ESNCarrier.ext <| by
    have hab' : star a.val * a.val = b.val * star b.val := congrArg ESNCarrier.val hab
    rw [star_mul, mul_assoc, ← mul_assoc (star a.val), hab', ← mul_assoc, ← mul_assoc,
      star_mul_self_mul_star]
  ran_compMul {a b} hab := ESNCarrier.ext <| by
    have hab' : star a.val * a.val = b.val * star b.val := congrArg ESNCarrier.val hab
    rw [star_mul, mul_assoc, ← mul_assoc b.val, ← hab', ← mul_assoc, ← mul_assoc, mul_star_mul_self]
  compMul_assoc _ _ := ESNCarrier.ext (mul_assoc _ _ _)
  compMul_dom a := ESNCarrier.ext <| by rw [← mul_assoc, mul_star_mul_self]
  ran_compMul_self a := ESNCarrier.ext (mul_star_mul_self a.val)
  dom_inv a := ESNCarrier.ext (by simp); ran_inv a := ESNCarrier.ext (by simp)
  inv_inv a := ESNCarrier.ext (star_star a.val); compMul_inv_self _ := rfl
  inv_compMul_self _ := rfl; inv_compMul _ := ESNCarrier.ext (star_mul _ _)
  inv_mono h := NaturalLE.star_mono h; compMul_mono _ _ ha hb := NaturalLE.mul_mono ha hb
  idemInf e f := ⟨⟨e.1.val * f.1.val⟩, ESNCarrier.ext <| by
    have h1 : star e.1.val * e.1.val = e.1.val := congrArg ESNCarrier.val e.2
    have h2 : star f.1.val * f.1.val = f.1.val := congrArg ESNCarrier.val f.2
    have hef := mul_mem_idempotents
      (h1 ▸ star_mul_self_mem_idempotents e.1.val) (h2 ▸ star_mul_self_mem_idempotents f.1.val)
    rw [star_eq_self_of_mem_idempotents hef, mem_idempotents_iff.mp hef]⟩
  idemInf_le_left e f := (exists_mul_idempotent_iff _ e.1.val).mp ⟨f.1.val, by
    have hs : star f.1.val * f.1.val = f.1.val := congrArg ESNCarrier.val f.2
    exact hs ▸ star_mul_self_mem_idempotents f.1.val, rfl⟩
  idemInf_le_right e f := (exists_idempotent_mul_iff _ f.1.val).mp ⟨e.1.val, by
    have hs : star e.1.val * e.1.val = e.1.val := congrArg ESNCarrier.val e.2
    exact hs ▸ star_mul_self_mem_idempotents e.1.val, rfl⟩
  le_idemInf e f g hge hgf := by
    have hs : star g.1.val * g.1.val = g.1.val := congrArg ESNCarrier.val g.2
    have hg := mem_idempotents_iff.mp (hs ▸ star_mul_self_mem_idempotents g.1.val)
    change NaturalLE g.1.val (e.1.val * f.1.val); simpa only [hg] using hge.mul_mono hgf
  existsUnique_restrict a e he hle := by
    have hs : star e.val * e.val = e.val := congrArg ESNCarrier.val he
    have he_i := hs ▸ star_mul_self_mem_idempotents e.val
    have he_star := star_eq_self_of_mem_idempotents he_i
    have he_eq : e.val = star a.val * a.val * e.val := by
      have h1 := naturalLE_iff.mp hle; dsimp only at h1
      rwa [he_star, mul_assoc, mem_idempotents_iff.mp he_i] at h1
    refine ⟨⟨a.val * e.val⟩, ⟨(exists_mul_idempotent_iff _ _).mp ⟨e.val, he_i, rfl⟩,
      ESNCarrier.ext <| by dsimp only; rw [star_mul, he_star, mul_assoc,
        ← mul_assoc (star a.val), ← he_eq, mem_idempotents_iff.mp he_i]⟩,
      fun b ⟨hba, hbd⟩ ↦ ESNCarrier.ext <| by
        have hbd' : star b.val * b.val = e.val := congrArg ESNCarrier.val hbd
        calc b.val = a.val * (star b.val * b.val) := by
               rw [← mul_assoc]; exact naturalLE_iff.mp hba
          _ = a.val * e.val := by rw [hbd']⟩
  existsUnique_corestrict e a he hle := by
    have hs : star e.val * e.val = e.val := congrArg ESNCarrier.val he
    have he_i := hs ▸ star_mul_self_mem_idempotents e.val
    have he_star := star_eq_self_of_mem_idempotents he_i
    have he_eq : e.val = e.val * (a.val * star a.val) := by
      have h1 := naturalLE_iff.mp hle; dsimp only at h1
      rwa [he_star, mul_assoc, mem_idempotents_iff.mp he_i,
        comm_of_idempotent (mul_star_self_mem_idempotents a.val) he_i] at h1
    refine ⟨⟨e.val * a.val⟩, ⟨(exists_idempotent_mul_iff _ _).mp ⟨e.val, he_i, rfl⟩,
      ESNCarrier.ext <| by dsimp only; calc
        e.val * a.val * star (e.val * a.val) = e.val * (a.val * star a.val) * e.val := by
          simp only [star_mul, he_star, mul_assoc]
        _ = e.val := (congrArg (· * e.val) he_eq.symm).trans (mem_idempotents_iff.mp he_i)⟩,
      fun b ⟨hba, hbr⟩ ↦ ESNCarrier.ext <| by
        have hbr' : b.val * star b.val = e.val := congrArg ESNCarrier.val hbr
        have hsb := naturalLE_iff.mp (NaturalLE.star_mono hba); rw [star_star] at hsb
        have hb : b.val = b.val * star b.val * a.val := by
          simpa [star_mul, star_star, mul_assoc] using congrArg Star.star hsb
        rwa [hbr'] at hb⟩

/-- ESN comparison `PartialCategory.Iso` between `inductiveGroupoidToPartialCategory
(esnCarrierInductiveGroupoid S)` and `(PartialGroupoid.ofInverseSemigroup S).toPartialCategory`. -/
noncomputable def esnToPartialCategoryIso (S : Type u) [InverseSemigroup S] :
    (inductiveGroupoidToPartialCategory (esnCarrierInductiveGroupoid S)).Iso
      (PartialGroupoid.ofInverseSemigroup S).toPartialCategory := by
  let e : (esnCarrierInductiveGroupoid S).carrier ≃ S :=
    ⟨ESNCarrier.val, ESNCarrier.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hf : (inductiveGroupoidToPartialCategory (esnCarrierInductiveGroupoid S)).IsHom
      (PartialGroupoid.ofInverseSemigroup S).toPartialCategory e := by
    rw [inductiveGroupoidToPartialCategory_def, PartialGroupoid.toPartialCategory_isHom_iff]
    intro a b hab; have hd := inductiveGroupoidToPartialGroupoid_comp_iff.mp hab
    have hc : star (e a) * e a = e b * star (e b) := congrArg ESNCarrier.val hd
    rw [inductiveGroupoidToPartialGroupoid_mul?_of_eq hd, Option.map_some,
      PartialGroupoid.ofInverseSemigroup_mul?_of_eq hc]; rfl
  exact ⟨e, hf, PartialCategory.isHom_equiv_symm e hf⟩

/-- Forward evaluation of `esnToPartialCategoryIso`. -/
@[simp, grind =] lemma esnToPartialCategoryIso_apply (S : Type u) [InverseSemigroup S]
    (x : ESNCarrier S) : esnToPartialCategoryIso S x = x.val := by rfl

/-- Inverse evaluation of `esnToPartialCategoryIso`. -/
@[simp, grind =] lemma esnToPartialCategoryIso_symm_apply (S : Type u) [InverseSemigroup S]
    (s : S) : (esnToPartialCategoryIso S).symm s = ⟨s⟩ := by rfl

section
open scoped PaperLib.GroupTheory.InverseWreathCohom
/-- ESN round-trip isomorphism on `(toInductiveGroupoid S).carrier` via `esnRoundTripEquiv S`. -/
noncomputable def esnRoundTripPartialCategoryIso (S : Type u) [InverseSemigroup S] :
    (PartialGroupoid.ofInverseSemigroup (toInductiveGroupoid S).carrier).toPartialCategory.Iso
      (PartialGroupoid.ofInverseSemigroup S).toPartialCategory := by
  let φ : (toInductiveGroupoid S).carrier →ₙ* S :=
    ((esnRoundTripEquiv S).symm : (toInductiveGroupoid S).carrier ≃* S).toMulHom
  let e : (toInductiveGroupoid S).carrier ≃ S := (esnRoundTripEquiv S).symm.toEquiv
  have hf : (PartialGroupoid.ofInverseSemigroup (toInductiveGroupoid S).carrier).IsHom
      (PartialGroupoid.ofInverseSemigroup S) e := fun a b hab ↦ by
    have hcomp : star a * a = b * star b := PartialGroupoid.ofInverseSemigroup_comp_iff.mp hab
    have hmul : star (e a) * e a = e b * star (e b) := by
      simpa only [φ, e, MulEquiv.toEquiv_eq_coe, MulEquiv.toMulHom_eq_coe, MulHom.coe_coe,
        EquivLike.coe_coe, map_mul, InverseSemigroup.map_star] using congrArg φ hcomp
    rw [PartialGroupoid.ofInverseSemigroup_mul?_of_eq hcomp, Option.map_some,
      PartialGroupoid.ofInverseSemigroup_mul?_of_eq hmul]
    exact congrArg some (map_mul (esnRoundTripEquiv S).symm a b).symm
  have hf' := (PartialGroupoid.toPartialCategory_isHom_iff
    (PartialGroupoid.ofInverseSemigroup (toInductiveGroupoid S).carrier)
    (PartialGroupoid.ofInverseSemigroup S)).mpr hf
  exact ⟨e, hf', PartialCategory.isHom_equiv_symm e hf'⟩
end
end RestrictedCompositionAssoc

section InductiveOrderLaws
private lemma inductiveGroupoid_inv_of_isIdentity (I : InductiveGroupoid.{u}) {e : I.carrier}
    (he : I.IsIdentity e) : I.inv e = e := by
  have hr : I.ran e = e := by rw [← he, I.ran_dom]
  exact (I.compMul_dom (I.inv e)).symm.trans <| (inductiveGroupoid_compMul_congr I
    (I.ran_dom _).symm (by rw [I.dom_inv, hr]) rfl ((I.dom_inv e).trans hr)).trans
    ((I.inv_compMul_self e).trans he)

private lemma inductiveGroupoid_pseudoproduct_of_left_isIdentity (I : InductiveGroupoid.{u})
    {f : I.carrier} (hf : I.IsIdentity f) (b : I.carrier) :
    let m := I.idemInf ⟨f, hf⟩ ⟨I.ran b, I.dom_ran b⟩
    I.pseudoproduct f b = I.corestrict m.1 b m.2 (I.idemInf_le_right _ _) := by
  intro m; let _ : PartialOrder I.carrier := I.partialOrder
  let m' := I.idemInf ⟨I.dom (I.inv b), I.dom_dom _⟩ ⟨f, hf⟩
  have hm' : m'.1 = m.1 := le_antisymm
    (I.le_idemInf _ _ m' (I.idemInf_le_right _ _) ((I.idemInf_le_left _ _).trans_eq (I.dom_inv b)))
    (I.le_idemInf _ _ m ((I.idemInf_le_right _ _).trans_eq (I.dom_inv b).symm)
      (I.idemInf_le_left _ _))
  have h1 : I.inv (I.pseudoproduct f b) = I.restrict (I.inv b) m'.1 m'.2 (I.idemInf_le_left _ _) :=
    by rw [I.inv_pseudoproduct, inductiveGroupoid_inv_of_isIdentity I hf]
       exact I.pseudoproduct_of_right_isIdentity (I.inv b) hf
  have h2 := congrArg I.inv h1; rw [I.inv_inv] at h2
  exact h2.trans (I.corestrict_unique m.2 (I.idemInf_le_right _ _)
    (by simpa only [I.inv_inv] using I.inv_mono (I.restrict_le (I.inv b) m'.1 m'.2 _))
    (by rw [I.ran_inv, I.dom_restrict, hm']))

private lemma inductiveGroupoid_pseudoproduct_eq_compMul_restrict (I : InductiveGroupoid.{u})
    (a b : I.carrier) :
    let e := I.idemInf ⟨I.dom a, I.dom_dom a⟩ ⟨I.ran b, I.dom_ran b⟩
    let a' := I.restrict a e.1 e.2 (I.idemInf_le_left _ _)
    let b' := I.corestrict e.1 b e.2 (I.idemInf_le_right _ _)
    I.pseudoproduct a b =
      I.compMul a' b' ((I.dom_restrict a e.1 e.2 _).trans (I.ran_corestrict e.1 b e.2 _).symm) := by
  intro e a' b'; let _ : PartialOrder I.carrier := I.partialOrder
  have h1 : I.pseudoproduct a (I.dom a) = a := by
    rw [I.pseudoproduct_eq_compMul (I.ran_dom a).symm, I.compMul_dom a]
  have h2 := inductiveGroupoid_pseudoproduct_of_left_isIdentity I (I.dom_dom a) b
  have h3 : I.pseudoproduct e.1 b' = b' := by
    have hc : I.dom e.1 = I.ran b' := e.2.trans (I.ran_corestrict e.1 b e.2 _).symm
    rw [I.pseudoproduct_eq_compMul hc]
    exact (inductiveGroupoid_compMul_congr I hc (I.dom_ran b')
      (I.ran_corestrict e.1 b e.2 _).symm rfl).trans (I.ran_compMul_self b')
  have h4 : I.pseudoproduct a e.1 = a' := by
    rw [I.pseudoproduct_of_right_isIdentity a e.2]
    exact I.restrict_unique e.2 (I.idemInf_le_left _ _) (I.restrict_le a _ _ _)
      ((I.dom_restrict a _ _ _).trans (le_antisymm (I.idemInf_le_right _ _)
        (I.le_idemInf _ _ e (I.idemInf_le_left _ _) le_rfl)))
  calc I.pseudoproduct a b = I.pseudoproduct (I.pseudoproduct a (I.dom a)) b := by rw [h1]
    _ = I.pseudoproduct a (I.pseudoproduct (I.dom a) b) := I.pseudoproduct_assoc _ _ _
    _ = I.pseudoproduct a (I.pseudoproduct e.1 b') := by rw [h2, h3]
    _ = I.pseudoproduct (I.pseudoproduct a e.1) b' := (I.pseudoproduct_assoc _ _ _).symm
    _ = I.compMul a' b' _ := by rw [h4, I.pseudoproduct_eq_compMul]

/-- The `PartialGroupoid.IsInductiveGroupoid` pseudoproduct coincides with `I.pseudoproduct`. -/
theorem inductiveGroupoidToPartialGroupoid_pseudoproduct_eq (I : InductiveGroupoid.{u})
    (a b : I.carrier) :
    @PartialGroupoid.IsInductiveGroupoid.pseudoproduct I.carrier
        (inductiveGroupoidToPartialGroupoid I) I.partialOrder
        (inductiveGroupoidToPartialGroupoid_isInductiveGroupoid I) a b = I.pseudoproduct a b := by
  let _ : PartialOrder I.carrier := I.partialOrder; let g := inductiveGroupoidToPartialGroupoid I
  have h := inductiveGroupoidToPartialGroupoid_isInductiveGroupoid I
  let e₁ := h.idemInf (g.dom a) (g.ran b) (g.isIdentity_dom a) (g.isIdentity_ran b)
  let e₂ := I.idemInf ⟨I.dom a, I.dom_dom a⟩ ⟨I.ran b, I.dom_ran b⟩
  have he : e₁ = e₂.1 := le_antisymm
    (I.le_idemInf ⟨I.dom a, I.dom_dom a⟩ ⟨I.ran b, I.dom_ran b⟩
      ⟨e₁, inductiveGroupoidToPartialGroupoid_isIdentity_iff.mp (h.idemInf_isIdentity _ _ _ _)⟩
      ((h.idemInf_le_left (g.dom a) (g.ran b) (g.isIdentity_dom a) (g.isIdentity_ran b)).trans_eq
        (inductiveGroupoidToPartialGroupoid_dom I a))
      ((h.idemInf_le_right (g.dom a) (g.ran b) (g.isIdentity_dom a) (g.isIdentity_ran b)).trans_eq
        (inductiveGroupoidToPartialGroupoid_ran I b)))
    (h.le_idemInf (g.isIdentity_dom a) (g.isIdentity_ran b)
      ((I.idemInf_le_left _ _).trans_eq (inductiveGroupoidToPartialGroupoid_dom I a).symm)
      ((I.idemInf_le_right _ _).trans_eq (inductiveGroupoidToPartialGroupoid_ran I b).symm))
  rw [PartialGroupoid.IsInductiveGroupoid.pseudoproduct_def, inductiveGroupoidToPartialGroupoid_mul,
    inductiveGroupoid_pseudoproduct_eq_compMul_restrict I a b]
  exact inductiveGroupoid_compMul_congr I _ _
    (I.restrict_unique e₂.2 (I.idemInf_le_left _ _) (h.toIsOrderedGroupoid.restrict_le a e₁
        (h.idemInf_isIdentity _ _ _ _) (h.idemInf_le_left _ _ _ _))
      (by rw [← inductiveGroupoidToPartialGroupoid_dom I, h.toIsOrderedGroupoid.dom_restrict]
          exact he))
    (I.corestrict_unique e₂.2 (I.idemInf_le_right _ _) (h.toIsOrderedGroupoid.corestrict_le b e₁
        (h.idemInf_isIdentity _ _ _ _) (h.idemInf_le_right _ _ _ _))
      (by rw [← inductiveGroupoidToPartialGroupoid_ran I, h.toIsOrderedGroupoid.ran_corestrict]
          exact he))

/-- Uniqueness of `I.restrict` expressed via `inductiveGroupoidToPartialCategory I`. -/
theorem inductiveGroupoidToPartialCategory_restrict_unique_iff (I : InductiveGroupoid.{u})
    {a b e : I.carrier} (he : (inductiveGroupoidToPartialCategory I).IsIdentity e)
    (hle : I.partialOrder.le e ((inductiveGroupoidToPartialCategory I).dom a)) :
    (I.partialOrder.le b a ∧ (inductiveGroupoidToPartialCategory I).dom b = e) ↔
      b = I.restrict a e (inductiveGroupoidToPartialCategory_isIdentity_iff.mp he)
        (by simpa only [inductiveGroupoidToPartialCategory_dom] using hle) :=
  ⟨fun ⟨hba, hbd⟩ ↦ I.restrict_unique (inductiveGroupoidToPartialCategory_isIdentity_iff.mp he)
      (by simpa only [inductiveGroupoidToPartialCategory_dom] using hle) hba (by simpa using hbd),
   fun h ↦ ⟨h ▸ I.restrict_le a e _ _,
     h ▸ (inductiveGroupoidToPartialCategory_dom I _).trans (I.dom_restrict a e _ _)⟩⟩

/-- Uniqueness of `I.corestrict` expressed via `inductiveGroupoidToPartialCategory I`. -/
theorem inductiveGroupoidToPartialCategory_corestrict_unique_iff (I : InductiveGroupoid.{u})
    {a b e : I.carrier} (he : (inductiveGroupoidToPartialCategory I).IsIdentity e)
    (hle : I.partialOrder.le e ((inductiveGroupoidToPartialCategory I).ran a)) :
    (I.partialOrder.le b a ∧ (inductiveGroupoidToPartialCategory I).ran b = e) ↔
      b = I.corestrict e a (inductiveGroupoidToPartialCategory_isIdentity_iff.mp he)
        (by simpa only [inductiveGroupoidToPartialCategory_ran] using hle) :=
  ⟨fun ⟨hba, hbr⟩ ↦ I.corestrict_unique (inductiveGroupoidToPartialCategory_isIdentity_iff.mp he)
      (by simpa only [inductiveGroupoidToPartialCategory_ran] using hle) hba (by simpa using hbr),
   fun h ↦ ⟨h ▸ I.corestrict_le e a _ _,
     h ▸ (inductiveGroupoidToPartialCategory_ran I _).trans (I.ran_corestrict e a _ _)⟩⟩

/-- Pseudoproduct in `I` decomposes as `PartialCategory.comp` of restriction and corestriction. -/
theorem inductiveGroupoidToPartialCategory_pseudoproduct_eq_comp (I : InductiveGroupoid.{u})
    (a b : I.carrier) :
    let 𝒞 := inductiveGroupoidToPartialCategory I
    let e := I.idemInf ⟨I.dom a, I.dom_dom a⟩ ⟨I.ran b, I.dom_ran b⟩
    let a' := I.restrict a e.1 e.2 (I.idemInf_le_left _ _)
    let b' := I.corestrict e.1 b e.2 (I.idemInf_le_right _ _)
    𝒞.Comp a' b' ∧ I.pseudoproduct a b =
      𝒞.comp a' b' (inductiveGroupoidToPartialCategory_comp_iff.mpr
        ((I.dom_restrict a e.1 e.2 _).trans (I.ran_corestrict e.1 b e.2 _).symm)) :=
  ⟨inductiveGroupoidToPartialCategory_comp_iff.mpr
      ((I.dom_restrict a _ _ _).trans (I.ran_corestrict _ b _ _).symm),
   (inductiveGroupoid_pseudoproduct_eq_compMul_restrict I a b).trans
      (inductiveGroupoidToPartialCategory_comp _).symm⟩

/-- On composable pairs in `inductiveGroupoidToPartialCategory I`, `I.pseudoproduct` is `comp`. -/
theorem inductiveGroupoidToPartialCategory_pseudoproduct_eq_comp_of_comp
    (I : InductiveGroupoid.{u}) {a b : I.carrier}
    (hab : (inductiveGroupoidToPartialCategory I).Comp a b) :
    I.pseudoproduct a b = (inductiveGroupoidToPartialCategory I).comp a b hab :=
  (I.pseudoproduct_eq_compMul (inductiveGroupoidToPartialCategory_comp_iff.mp hab)).trans
    (inductiveGroupoidToPartialCategory_comp hab).symm

/-- An element of `I` is an identity iff it is idempotent for `I.pseudoproduct`. -/
theorem inductiveGroupoidToPartialCategory_isIdentity_iff_pseudoproduct
    (I : InductiveGroupoid.{u}) {e : I.carrier} :
    (inductiveGroupoidToPartialCategory I).IsIdentity e ↔ I.pseudoproduct e e = e := by
  rw [inductiveGroupoidToPartialCategory_isIdentity_iff, I.pseudoproduct_self_eq_iff]
end InductiveOrderLaws

/-! ### 3. Domain-Restricted Partial Bijections `(PartialPerm X)ᵐᵒᵖ` and Action Embeddings -/

section PartialPermOpCategory
variable (X : Type v)
/-- Single-sorted `PartialCategory` on `(PartialPerm X)ᵐᵒᵖ`. -/
noncomputable def partialPermOpPartialCategory : PartialCategory (PartialPerm X)ᵐᵒᵖ :=
  (PartialGroupoid.ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ).toPartialCategory
variable {X}
/-- Definitional unfolding of `partialPermOpPartialCategory`. -/
lemma partialPermOpPartialCategory_def : partialPermOpPartialCategory X =
    (PartialGroupoid.ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ).toPartialCategory := by rfl

/-- Value of `(partialPermOpPartialCategory X).comp? f g` when `f.unop.dom = g.unop.ran`. -/
@[simp, grind =] lemma partialPermOpPartialCategory_comp?_of_eq {f g : (PartialPerm X)ᵐᵒᵖ}
    (h : f.unop.dom = g.unop.ran) : (partialPermOpPartialCategory X).comp? f g = some (f * g) := by
  rw [partialPermOpPartialCategory_def, PartialGroupoid.toPartialCategory_comp?,
    PartialGroupoid.ofInverseSemigroup_mul?_of_eq
      (PartialGroupoid.ofInverseSemigroup_comp_iff.mp
        (PartialGroupoid.partialPermOp_comp_iff.mpr h))]

/-- Value of `(partialPermOpPartialCategory X).comp? f g` when `f.unop.dom ≠ g.unop.ran`. -/
@[simp, grind =] lemma partialPermOpPartialCategory_comp?_of_ne {f g : (PartialPerm X)ᵐᵒᵖ}
    (h : f.unop.dom ≠ g.unop.ran) : (partialPermOpPartialCategory X).comp? f g = none := by
  rw [partialPermOpPartialCategory_def, PartialGroupoid.toPartialCategory_comp?,
    (PartialGroupoid.ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ).mul?_eq_none_iff]
  exact fun hc ↦ h (PartialGroupoid.partialPermOp_comp_iff.mp hc)

/-- Composability in `partialPermOpPartialCategory X` holds iff `f.unop.dom = g.unop.ran`. -/
@[simp, grind =] theorem partialPermOpPartialCategory_comp_iff {f g : (PartialPerm X)ᵐᵒᵖ} :
    (partialPermOpPartialCategory X).Comp f g ↔ f.unop.dom = g.unop.ran := by
  rw [partialPermOpPartialCategory_def, PartialGroupoid.toPartialCategory_comp_iff,
    PartialGroupoid.partialPermOp_comp_iff]

/-- Totalized composition in `partialPermOpPartialCategory X` is `f * g`. -/
@[simp, grind =] theorem partialPermOpPartialCategory_comp {f g : (PartialPerm X)ᵐᵒᵖ}
    (h : (partialPermOpPartialCategory X).Comp f g) :
    (partialPermOpPartialCategory X).comp f g h = f * g :=
  (partialPermOpPartialCategory X).comp_eq_of_comp?_eq_some
    (partialPermOpPartialCategory_comp?_of_eq (partialPermOpPartialCategory_comp_iff.mp h)) h

/-- Underlying `PEquiv` of a composable product in `partialPermOpPartialCategory X`. -/
theorem partialPermOpPartialCategory_comp_toPEquiv {f g : (PartialPerm X)ᵐᵒᵖ}
    (h : (partialPermOpPartialCategory X).Comp f g) :
    ((partialPermOpPartialCategory X).comp f g h).unop.toPEquiv =
      g.unop.toPEquiv.trans f.unop.toPEquiv := by
  rw [partialPermOpPartialCategory_comp h]; exact PartialPerm.unop_mul_toPEquiv f g

/-- Domain identity in `partialPermOpPartialCategory X`. -/
@[simp, grind =] lemma partialPermOpPartialCategory_dom (f : (PartialPerm X)ᵐᵒᵖ) :
    (partialPermOpPartialCategory X).dom f = MulOpposite.op (PartialPerm.partialId f.unop.dom) :=
  PartialGroupoid.partialPermOp_dom f

/-- Range identity in `partialPermOpPartialCategory X`. -/
@[simp, grind =] lemma partialPermOpPartialCategory_ran (f : (PartialPerm X)ᵐᵒᵖ) :
    (partialPermOpPartialCategory X).ran f = MulOpposite.op (PartialPerm.partialId f.unop.ran) :=
  PartialGroupoid.partialPermOp_ran f

/-- Identities in `partialPermOpPartialCategory X` are the partial identities. -/
theorem partialPermOpPartialCategory_isIdentity_iff {f : (PartialPerm X)ᵐᵒᵖ} :
    (partialPermOpPartialCategory X).IsIdentity f ↔
      ∃ A : Set X, f = MulOpposite.op (PartialPerm.partialId A) := by
  rw [partialPermOpPartialCategory_def, PartialGroupoid.toPartialCategory_isIdentity_iff,
    PartialGroupoid.partialPermOp_isIdentity_iff]

/-- Pointwise characterization of identities in `partialPermOpPartialCategory X`. -/
theorem partialPermOpPartialCategory_isIdentity_iff_eq {f : (PartialPerm X)ᵐᵒᵖ} :
    (partialPermOpPartialCategory X).IsIdentity f ↔ ∀ x y : X, y ∈ f.unop.toPEquiv x → y = x := by
  rw [partialPermOpPartialCategory_def, PartialGroupoid.toPartialCategory_isIdentity_iff,
    PartialGroupoid.partialPermOp_isIdentity_iff_eq]
end PartialPermOpCategory

section SingletonActionEmbedding
private lemma partialPerm_single_dom {X : Type v} [DecidableEq X] (x y : X) :
    ({ toPEquiv := PEquiv.single x y } : PartialPerm X).dom = {x} := by
  ext a; rw [PartialPerm.mem_dom_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, h⟩ ↦ ((PEquiv.mem_single_iff _ x _ y).mp h).1,
    fun h ↦ ⟨y, (PEquiv.mem_single_iff a x y y).mpr ⟨h, rfl⟩⟩⟩

private lemma partialPerm_single_ran {X : Type v} [DecidableEq X] (x y : X) :
    ({ toPEquiv := PEquiv.single x y } : PartialPerm X).ran = {y} := by
  ext b; rw [PartialPerm.mem_ran_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, h⟩ ↦ ((PEquiv.mem_single_iff _ x _ y).mp h).2,
    fun h ↦ ⟨x, (PEquiv.mem_single_iff x x b y).mpr ⟨rfl, h⟩⟩⟩

private lemma partialPerm_single_self_eq_partialId {X : Type v} [DecidableEq X] (x : X) :
    ({ toPEquiv := PEquiv.single x x } : PartialPerm X) = PartialPerm.partialId {x} := by
  refine PartialPerm.ext_mem_iff fun a b ↦ ?_
  rw [PEquiv.mem_single_iff, PartialPerm.mem_toPEquiv_partialId_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨ha, hb⟩ ↦ ⟨ha, ha.trans hb.symm⟩, fun ⟨ha, hab⟩ ↦ ⟨ha, hab ▸ ha⟩⟩

/-- Canonical strong homomorphism `PartialCategory.pair X → partialPermOpPartialCategory X`. -/
noncomputable def pairToPartialPermOpStrongHom (X : Type v) :
    (PartialCategory.pair X).StrongHom (partialPermOpPartialCategory X) where
  toFun p := let _ := Classical.decEq X; MulOpposite.op ⟨PEquiv.single p.2 p.1⟩
  isStrongHom' := by
    let _ := Classical.decEq X
    refine ⟨⟨fun _ ↦ by simp [partialPerm_single_dom, partialPerm_single_self_eq_partialId],
      fun _ ↦ by simp [partialPerm_single_ran, partialPerm_single_self_eq_partialId],
      fun p q hpq ↦ ?_⟩, fun p q hc ↦ ?_⟩
    · have h : p.2 = q.1 := PartialCategory.pair_comp_iff.mp hpq
      rw [PartialCategory.pair_comp?_of_eq h, Option.map_some,
        partialPermOpPartialCategory_comp?_of_eq (by
          simp [partialPerm_single_dom, partialPerm_single_ran, h])]
      refine congrArg some (MulOpposite.unop_injective (PartialPerm.ext ?_))
      change (PEquiv.single q.2 q.1).trans (PEquiv.single p.2 p.1) = PEquiv.single q.2 p.1
      rw [← h]; exact PEquiv.single_trans_single q.2 p.2 p.1
    · rw [partialPermOpPartialCategory_comp_iff] at hc
      change ({ toPEquiv := PEquiv.single p.2 p.1 } : PartialPerm X).dom =
        ({ toPEquiv := PEquiv.single q.2 q.1 } : PartialPerm X).ran at hc
      rw [partialPerm_single_dom, partialPerm_single_ran, Set.singleton_eq_singleton_iff] at hc
      exact PartialCategory.pair_comp_iff.mpr hc

/-- Evaluation of `pairToPartialPermOpStrongHom`. -/
@[simp, grind =] lemma pairToPartialPermOpStrongHom_apply (X : Type v) (p : X × X) :
    pairToPartialPermOpStrongHom X p =
      let _ := Classical.decEq X; MulOpposite.op ⟨PEquiv.single p.2 p.1⟩ := by rfl

private noncomputable def pairEquivIso {A : Type u} {B : Type v} (e : A ≃ B) :
    (PartialCategory.pair A).Iso (PartialCategory.pair B) :=
  let hf : (PartialCategory.pair A).IsHom (PartialCategory.pair B) (Prod.map e e) :=
    ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun p q hpq ↦ by
      have h : p.2 = q.1 := PartialCategory.pair_comp_iff.mp hpq
      rw [PartialCategory.pair_comp?_of_eq h, Option.map_some]
      exact PartialCategory.pair_comp?_of_eq (congrArg e h)⟩
  ⟨Equiv.prodCongr e e, hf, PartialCategory.isHom_equiv_symm (Equiv.prodCongr e e) hf⟩

/-- Strong homomorphism `(actionTotalPartialCategory M X).StrongHom` into
`partialPermOpPartialCategory X` sending `(m, x) ↦ MulOpposite.op ⟨PEquiv.single x (m • x)⟩`. -/
noncomputable def actionTotalToPartialPermOpStrongHom (M : Type u) (X : Type v)
    [Monoid M] [MulAction M X] :
    (actionTotalPartialCategory M X).StrongHom (partialPermOpPartialCategory X) :=
  (pairToPartialPermOpStrongHom X).comp
    ((pairEquivIso (actionTotalIdentitiesEquiv M X)).toStrongHom.comp
      (actionTotalPartialCategory M X).anchor)

/-- Evaluation of `actionTotalToPartialPermOpStrongHom`. -/
@[simp, grind =] theorem actionTotalToPartialPermOpStrongHom_apply (M : Type u) (X : Type v)
    [Monoid M] [MulAction M X] (p : M × X) : actionTotalToPartialPermOpStrongHom M X p =
      let _ := Classical.decEq X; MulOpposite.op ⟨PEquiv.single p.2 (p.1 • p.2)⟩ := by rfl

/-- Factorization of `actionTotalToPartialPermOpStrongHom` through `PartialCategory.anchor`. -/
theorem actionTotalToPartialPermOpStrongHom_eq_comp_anchor (M : Type u) (X : Type v)
    [Monoid M] [MulAction M X] (p : M × X) : actionTotalToPartialPermOpStrongHom M X p =
      pairToPartialPermOpStrongHom X (Prod.map (actionTotalIdentitiesEquiv M X)
        (actionTotalIdentitiesEquiv M X) ((actionTotalPartialCategory M X).anchor p)) := by rfl
end SingletonActionEmbedding

section RestrictedActionPartialPerm
variable {G : Type u} {X : Type v} [Group G] [MulAction G X]
/-- Domain-restricted partial bijection in `(PartialPerm X)ᵐᵒᵖ` for `g : G` on `A : Set X`. -/
noncomputable def restrictedActionPartialPerm (g : G) (A : Set X) : (PartialPerm X)ᵐᵒᵖ :=
  MulOpposite.op (PartialPerm.partialId A * ⟨(MulAction.toPerm g).toPEquiv⟩)

/-- Definitional formula for `restrictedActionPartialPerm`. -/
lemma restrictedActionPartialPerm_def (g : G) (A : Set X) : restrictedActionPartialPerm g A =
    MulOpposite.op (PartialPerm.partialId A * ⟨(MulAction.toPerm g).toPEquiv⟩) := by rfl

/-- Graph membership characterization for `restrictedActionPartialPerm g A`. -/
@[grind =] theorem mem_restrictedActionPartialPerm_iff (g : G) (A : Set X) {x y : X} :
    y ∈ (restrictedActionPartialPerm g A).unop.toPEquiv x ↔ x ∈ A ∧ g • x = y := by
  rw [restrictedActionPartialPerm_def, MulOpposite.unop_op, PartialPerm.toPEquiv_mul,
    PEquiv.mem_trans]
  refine ⟨fun ⟨_, hz1, hz2⟩ ↦ ?_, fun ⟨hxA, hxy⟩ ↦ ⟨x,
    PartialPerm.mem_toPEquiv_partialId_iff.mpr ⟨hxA, rfl⟩, by simpa [Equiv.toPEquiv_apply]⟩⟩
  rw [PartialPerm.mem_toPEquiv_partialId_iff] at hz1
  rw [Option.mem_def, Equiv.toPEquiv_apply, Option.some.injEq, MulAction.toPerm_apply] at hz2
  exact ⟨hz1.1, hz1.2 ▸ hz2⟩

/-- Domain of `(restrictedActionPartialPerm g A).unop` equals `A`. -/
@[simp, grind =] theorem dom_unop_restrictedActionPartialPerm (g : G) (A : Set X) :
    (restrictedActionPartialPerm g A).unop.dom = A := by
  ext x; simp only [PartialPerm.mem_dom_iff, mem_restrictedActionPartialPerm_iff]
  exact ⟨fun ⟨_, hxA, _⟩ ↦ hxA, fun hxA ↦ ⟨g • x, hxA, rfl⟩⟩

/-- Range of `(restrictedActionPartialPerm g A).unop` equals `g • A`. -/
@[simp, grind =] theorem ran_unop_restrictedActionPartialPerm (g : G) (A : Set X) :
    (restrictedActionPartialPerm g A).unop.ran = g • A := by
  ext y; simp only [PartialPerm.mem_ran_iff, mem_restrictedActionPartialPerm_iff, Set.mem_smul_set]

/-- At `g = 1`, `restrictedActionPartialPerm 1 A` is `MulOpposite.op (PartialPerm.partialId A)`. -/
@[simp, grind =] theorem restrictedActionPartialPerm_one (A : Set X) :
    restrictedActionPartialPerm (1 : G) A = MulOpposite.op (PartialPerm.partialId A) := by
  refine MulOpposite.unop_injective (PartialPerm.ext_mem_iff fun _ _ ↦ ?_)
  rw [mem_restrictedActionPartialPerm_iff, MulOpposite.unop_op,
    PartialPerm.mem_toPEquiv_partialId_iff, one_smul]

/-- Domain identity in `partialPermOpPartialCategory X` of `restrictedActionPartialPerm g A`. -/
@[grind =] theorem restrictedActionPartialPerm_dom (g : G) (A : Set X) :
    (partialPermOpPartialCategory X).dom (restrictedActionPartialPerm g A) =
      MulOpposite.op (PartialPerm.partialId A) := by
  rw [partialPermOpPartialCategory_dom, dom_unop_restrictedActionPartialPerm]

/-- Range identity in `partialPermOpPartialCategory X` of `restrictedActionPartialPerm g A`. -/
@[grind =] theorem restrictedActionPartialPerm_ran (g : G) (A : Set X) :
    (partialPermOpPartialCategory X).ran (restrictedActionPartialPerm g A) =
      MulOpposite.op (PartialPerm.partialId (g • A)) := by
  rw [partialPermOpPartialCategory_ran, ran_unop_restrictedActionPartialPerm]

/-- Involution of `restrictedActionPartialPerm g A` in `(PartialPerm X)ᵐᵒᵖ`. -/
@[simp, grind =] theorem star_restrictedActionPartialPerm (g : G) (A : Set X) :
    star (restrictedActionPartialPerm g A) = restrictedActionPartialPerm g⁻¹ (g • A) := by
  refine MulOpposite.unop_injective (PartialPerm.ext_mem_iff fun _ _ ↦ ?_)
  rw [MulOpposite.unop_star, PartialPerm.toPEquiv_star, PEquiv.mem_iff_mem,
    mem_restrictedActionPartialPerm_iff, mem_restrictedActionPartialPerm_iff,
    Set.mem_smul_set_iff_inv_smul_mem]
  exact ⟨fun ⟨hA, h⟩ ↦ ⟨(inv_smul_eq_iff.mpr h.symm).symm ▸ hA, inv_smul_eq_iff.mpr h.symm⟩,
    fun ⟨hx, h⟩ ↦ ⟨h ▸ hx, (inv_smul_eq_iff.mp h).symm⟩⟩

/-- Groupoid inversion of `restrictedActionPartialPerm g A`. -/
@[grind =] theorem restrictedActionPartialPerm_inv (g : G) (A : Set X) :
    (PartialGroupoid.ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ).inv (restrictedActionPartialPerm g A) =
      restrictedActionPartialPerm g⁻¹ (g • A) := by
  rw [PartialGroupoid.ofInverseSemigroup_inv, star_restrictedActionPartialPerm]

/-- General product in `(PartialPerm X)ᵐᵒᵖ`: `(g', B) * (g, A) = (g' * g, A ∩ g⁻¹ • B)`. -/
@[simp, grind =] theorem restrictedActionPartialPerm_mul (g' g : G) (B A : Set X) :
    restrictedActionPartialPerm g' B * restrictedActionPartialPerm g A =
      restrictedActionPartialPerm (g' * g) (A ∩ g⁻¹ • B) := by
  refine MulOpposite.unop_injective (PartialPerm.ext_mem_iff fun _ _ ↦ ?_)
  rw [PartialPerm.mem_unop_mul_iff]; simp only [mem_restrictedActionPartialPerm_iff,
    Set.mem_inter_iff, Set.mem_smul_set_iff_inv_smul_mem, inv_inv, mul_smul]
  exact ⟨fun ⟨_, ⟨hxA, hgx⟩, hyB, hgy⟩ ↦ ⟨⟨hxA, hgx ▸ hyB⟩, hgx ▸ hgy⟩,
    fun ⟨⟨hxA, hgxB⟩, hggx⟩ ↦ ⟨g • _, ⟨hxA, rfl⟩, hgxB, hggx⟩⟩

/-- Composability of domain-restricted action partial bijections holds iff `B = g • A`. -/
@[grind =] theorem restrictedActionPartialPerm_comp_iff (g' g : G) (B A : Set X) :
    (partialPermOpPartialCategory X).Comp
        (restrictedActionPartialPerm g' B) (restrictedActionPartialPerm g A) ↔ B = g • A := by
  rw [partialPermOpPartialCategory_comp_iff, dom_unop_restrictedActionPartialPerm,
    ran_unop_restrictedActionPartialPerm]

/-- Totalized composition of composable domain-restricted action partial bijections. -/
@[grind =] theorem restrictedActionPartialPerm_comp {g' g : G} {B A : Set X}
    (h : (partialPermOpPartialCategory X).Comp
      (restrictedActionPartialPerm g' B) (restrictedActionPartialPerm g A)) :
    (partialPermOpPartialCategory X).comp
        (restrictedActionPartialPerm g' B) (restrictedActionPartialPerm g A) h =
      restrictedActionPartialPerm (g' * g) A := by
  have hB : B = g • A := (restrictedActionPartialPerm_comp_iff g' g B A).mp h
  rw [partialPermOpPartialCategory_comp h, restrictedActionPartialPerm_mul, hB, inv_smul_smul,
    Set.inter_self]

/-- Characterization of graph inclusion order for `restrictedActionPartialPerm`. -/
theorem restrictedActionPartialPerm_le_iff (g₁ g₂ : G) (A₁ A₂ : Set X) :
    restrictedActionPartialPerm g₁ A₁ ≤ restrictedActionPartialPerm g₂ A₂ ↔
      A₁ ⊆ A₂ ∧ ∀ x ∈ A₁, g₁ • x = g₂ • x := by
  rw [← MulOpposite.unop_le_unop, PartialPerm.le_iff_mem]
  simp only [mem_restrictedActionPartialPerm_iff]
  exact ⟨fun h ↦ ⟨fun x hx ↦ (h x (g₁ • x) ⟨hx, rfl⟩).1,
      fun x hx ↦ (h x (g₁ • x) ⟨hx, rfl⟩).2.symm⟩,
    fun ⟨hsub, heq⟩ x _ ⟨hx, hxy⟩ ↦ ⟨hsub hx, (heq x hx).symm.trans hxy⟩⟩

variable (G X)
/-- Strong homomorphism `(actionTotalPartialCategory G (Set X)).StrongHom
(partialPermOpPartialCategory X)` sending `(g, A) ↦ restrictedActionPartialPerm g A`. -/
noncomputable def restrictedActionToPartialPermOpStrongHom :
    (actionTotalPartialCategory G (Set X)).StrongHom (partialPermOpPartialCategory X) where
  toFun p := restrictedActionPartialPerm p.1 p.2
  isStrongHom' := by
    refine ⟨⟨fun _ ↦ by simp, fun _ ↦ by simp, fun p q hpq ↦ ?_⟩, fun p q hc ↦ ?_⟩
    · have h : q.1 • q.2 = p.2 := actionTotalPartialCategory_comp_iff.mp hpq
      have hcomp := (restrictedActionPartialPerm_comp_iff p.1 q.1 p.2 q.2).mpr h.symm
      rw [actionTotalPartialCategory_comp?_of_eq h, Option.map_some,
        (partialPermOpPartialCategory X).comp?_eq_some hcomp,
        restrictedActionPartialPerm_comp hcomp]
    · rw [actionTotalPartialCategory_comp_iff]
      exact ((restrictedActionPartialPerm_comp_iff p.1 q.1 p.2 q.2).mp hc).symm

/-- Evaluation of `restrictedActionToPartialPermOpStrongHom`. -/
@[simp, grind =] lemma restrictedActionToPartialPermOpStrongHom_apply (p : G × Set X) :
    restrictedActionToPartialPermOpStrongHom G X p = restrictedActionPartialPerm p.1 p.2 := by rfl
end RestrictedActionPartialPerm

section TransformationInductiveGroupoid
variable (G : Type u) (X : Type v) [Group G] [MulAction G X]
/-- Subset-inclusion partial order on `G × Set X`: `(g₁, A₁) ≤ (g₂, A₂) ↔ g₁ = g₂ ∧ A₁ ⊆ A₂`. -/
@[expose, instance_reducible]
def actionSubsetPartialOrder : PartialOrder (G × Set X) where
  le := fun p q ↦ p.1 = q.1 ∧ p.2 ⊆ q.2; le_refl := fun _ ↦ ⟨rfl, Set.Subset.rfl⟩
  le_trans := fun _ _ _ h1 h2 ↦ ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  le_antisymm := fun _ _ h1 h2 ↦ Prod.ext h1.1 (Set.Subset.antisymm h1.2 h2.2)

omit [Group G] [MulAction G X] in
/-- Characterization of `≤` in `actionSubsetPartialOrder G X`. -/
@[simp, grind =] lemma actionSubsetPartialOrder_le_iff (p q : G × Set X) :
    (actionSubsetPartialOrder G X).le p q ↔ p.1 = q.1 ∧ p.2 ⊆ q.2 := Iff.rfl

/-- ESN transformation `InductiveGroupoid` on `G × Set X` for `G ↻ X`. -/
@[expose] noncomputable def actionTransformationInductiveGroupoid :
    InductiveGroupoid.{max u v} where
  carrier := G × Set X; partialOrder := actionSubsetPartialOrder G X
  inv p := (p.1⁻¹, p.1 • p.2); dom p := (1, p.2); ran p := (1, p.1 • p.2)
  compMul p q _ := (p.1 * q.1, q.2); dom_dom _ := rfl; ran_dom p := by simp [one_smul]
  dom_ran _ := rfl; ran_ran p := by simp [one_smul]
  dom_compMul _ := rfl; compMul_assoc _ _ := Prod.ext (mul_assoc _ _ _) rfl
  ran_compMul {p q} h := by have hq : p.2 = q.1 • q.2 := (Prod.ext_iff.mp h).2; simp [mul_smul, hq]
  compMul_dom p := Prod.ext (mul_one p.1) rfl; ran_compMul_self p := Prod.ext (one_mul p.1) rfl
  dom_inv _ := rfl; ran_inv p := by simp [inv_smul_smul]
  inv_inv p := Prod.ext (inv_inv p.1) (inv_smul_smul p.1 p.2)
  compMul_inv_self p := Prod.ext (mul_inv_cancel p.1) rfl
  inv_compMul_self p := Prod.ext (inv_mul_cancel p.1) rfl
  inv_compMul {p q} h := by
    have hq : p.2 = q.1 • q.2 := (Prod.ext_iff.mp h).2
    exact Prod.ext (mul_inv_rev p.1 q.1) (by rw [mul_smul, ← hq])
  inv_mono {p q} h := ⟨congrArg Inv.inv h.1, fun y hy ↦ by
    rw [Set.mem_smul_set_iff_inv_smul_mem] at hy ⊢; rw [← h.1]; exact h.2 hy⟩
  compMul_mono _ _ hp hq := ⟨congrArg₂ HMul.hMul hp.1 hq.1, hq.2⟩
  idemInf e f := ⟨(1, e.1.2 ∩ f.1.2), rfl⟩
  idemInf_le_left e _ := ⟨(Prod.ext_iff.mp e.2).1, Set.inter_subset_left⟩
  idemInf_le_right _ f := ⟨(Prod.ext_iff.mp f.2).1, Set.inter_subset_right⟩
  le_idemInf e _ _ hge hgf :=
    ⟨hge.1.trans (Prod.ext_iff.mp e.2).1.symm, Set.subset_inter hge.2 hgf.2⟩
  existsUnique_restrict p e he hle :=
    ⟨(p.1, e.2), ⟨⟨rfl, hle.2⟩, he⟩, fun _ ⟨hb, hbd⟩ ↦ Prod.ext hb.1 (Prod.ext_iff.mp hbd).2⟩
  existsUnique_corestrict e p he hle := by
    have hsub : p.1⁻¹ • e.2 ⊆ p.2 := fun x hx ↦ by
      rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv] at hx
      have h' : p.1 • x ∈ p.1 • p.2 := hle.2 hx
      rwa [Set.mem_smul_set_iff_inv_smul_mem, inv_smul_smul] at h'
    refine ⟨(p.1, p.1⁻¹ • e.2), ⟨⟨rfl, hsub⟩, by simpa [smul_inv_smul] using he⟩,
      fun b ⟨hb, hbr⟩ ↦ ?_⟩
    have hbr2 : b.1 • b.2 = e.2 := (Prod.ext_iff.mp hbr).2
    rw [hb.1] at hbr2; exact Prod.ext hb.1 (by rw [← hbr2, inv_smul_smul])

/-- `inductiveGroupoidToPartialGroupoid (actionTransformationInductiveGroupoid G X)` equals
`actionGroupoidPartialGroupoid G (Set X)`. -/
@[simp] theorem inductiveGroupoidToPartialGroupoid_actionTransformation :
    inductiveGroupoidToPartialGroupoid (actionTransformationInductiveGroupoid G X) =
      actionGroupoidPartialGroupoid G (Set X) := by
  refine @PartialGroupoid.ext (G × Set X) _ _ (funext fun p ↦ funext fun q ↦ ?_)
  by_cases h : q.1 • q.2 = p.2
  · have hi : (actionTransformationInductiveGroupoid G X).dom p =
        (actionTransformationInductiveGroupoid G X).ran q := Prod.ext rfl h.symm
    rw [inductiveGroupoidToPartialGroupoid_mul?_of_eq hi,
      actionGroupoidPartialGroupoid_mul?_of_eq h]; rfl
  · have hi : (actionTransformationInductiveGroupoid G X).dom p ≠
        (actionTransformationInductiveGroupoid G X).ran q :=
      fun he ↦ h (Prod.ext_iff.mp he).2.symm
    rw [inductiveGroupoidToPartialGroupoid_mul?_of_ne hi,
      actionGroupoidPartialGroupoid_mul?_of_ne h]; rfl

/-- The partial category underlying `actionTransformationInductiveGroupoid G X` equals
`actionTotalPartialCategory G (Set X)`. -/
@[simp, grind =] theorem inductiveGroupoidToPartialCategory_actionTransformation :
    inductiveGroupoidToPartialCategory (actionTransformationInductiveGroupoid G X) =
      actionTotalPartialCategory G (Set X) :=
  (congrArg (@PartialGroupoid.toPartialCategory (G × Set X))
    (inductiveGroupoidToPartialGroupoid_actionTransformation G X)).trans
    (actionGroupoidPartialGroupoid_toPartialCategory G (Set X))

/-- Restriction in `actionTransformationInductiveGroupoid G X` restricts the subset to `B`. -/
@[simp, grind =] theorem actionTransformationInductiveGroupoid_restrict (g : G) (A B : Set X)
    (he : (actionTransformationInductiveGroupoid G X).IsIdentity ((1 : G), B))
    (hle : (actionSubsetPartialOrder G X).le ((1 : G), B)
      ((actionTransformationInductiveGroupoid G X).dom (g, A))) :
    (actionTransformationInductiveGroupoid G X).restrict (g, A) (1, B) he hle = (g, B) :=
  ((actionTransformationInductiveGroupoid G X).restrict_unique he hle
    (show (actionSubsetPartialOrder G X).le (g, B) (g, A) from ⟨rfl, hle.2⟩) rfl).symm

/-- Corestriction in `actionTransformationInductiveGroupoid G X` pulls back `B` along `g⁻¹`. -/
@[simp, grind =] theorem actionTransformationInductiveGroupoid_corestrict (g : G) (A B : Set X)
    (he : (actionTransformationInductiveGroupoid G X).IsIdentity ((1 : G), B))
    (hle : (actionSubsetPartialOrder G X).le ((1 : G), B)
      ((actionTransformationInductiveGroupoid G X).ran (g, A))) :
    (actionTransformationInductiveGroupoid G X).corestrict (1, B) (g, A) he hle = (g, g⁻¹ • B) :=
  ((actionTransformationInductiveGroupoid G X).corestrict_unique he hle
    (show (actionSubsetPartialOrder G X).le (g, g⁻¹ • B) (g, A) from ⟨rfl, fun x hx ↦ by
      rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv] at hx
      have h' : g • x ∈ g • A := hle.2 hx
      rwa [Set.mem_smul_set_iff_inv_smul_mem, inv_smul_smul] at h'⟩)
    (show ((1 : G), g • (g⁻¹ • B)) = ((1 : G), B) from Prod.ext rfl (smul_inv_smul g B))).symm

/-- Explicit pseudoproduct in `actionTransformationInductiveGroupoid G X`:
`(g', B) ⊗ (g, A) = (g' * g, A ∩ g⁻¹ • B)`. -/
@[simp, grind =] theorem actionTransformationInductiveGroupoid_pseudoproduct (g' g : G)
    (B A : Set X) :
    (actionTransformationInductiveGroupoid G X).pseudoproduct (g', B) (g, A) =
      (g' * g, A ∩ g⁻¹ • B) := by
  let I := actionTransformationInductiveGroupoid G X
  let _ : PartialOrder I.carrier := I.partialOrder
  let e := I.idemInf ⟨I.dom (g', B), I.dom_dom _⟩ ⟨I.ran (g, A), I.dom_ran _⟩
  have he : e.1 = ((1 : G), B ∩ g • A) := rfl
  have hres : I.restrict (g', B) e.1 e.2 (I.idemInf_le_left _ _) = (g', B ∩ g • A) :=
    (I.restrict_unique e.2 (I.idemInf_le_left _ _)
      (show (actionSubsetPartialOrder G X).le (g', B ∩ g • A) (g', B) from
        ⟨rfl, Set.inter_subset_left⟩) he.symm).symm
  have hcor : I.corestrict e.1 (g, A) e.2 (I.idemInf_le_right _ _) = (g, A ∩ g⁻¹ • B) :=
    (I.corestrict_unique e.2 (I.idemInf_le_right _ _)
      (show (actionSubsetPartialOrder G X).le (g, A ∩ g⁻¹ • B) (g, A) from ⟨rfl, fun _ h ↦ h.1⟩)
      (by change ((1 : G), g • (A ∩ g⁻¹ • B)) = e.1
          rw [he, Set.smul_set_inter, smul_inv_smul, Set.inter_comm])).symm
  exact (inductiveGroupoid_pseudoproduct_eq_compMul_restrict I (g', B) (g, A)).trans
    ((inductiveGroupoid_compMul_congr I _ (by
      change ((1 : G), B ∩ g • A) = (1, g • (A ∩ g⁻¹ • B))
      rw [Set.smul_set_inter, smul_inv_smul, Set.inter_comm]) hres hcor).trans rfl)

/-- Multiplication of `restrictedActionPartialPerm` agrees with the ESN pseudoproduct. -/
theorem restrictedActionPartialPerm_pseudoproduct (g' g : G) (B A : Set X) :
    restrictedActionPartialPerm g' B * restrictedActionPartialPerm g A =
      let p := (actionTransformationInductiveGroupoid G X).pseudoproduct (g', B) (g, A)
      restrictedActionPartialPerm p.1 p.2 := by
  rw [actionTransformationInductiveGroupoid_pseudoproduct, restrictedActionPartialPerm_mul]

/-- `p ↦ restrictedActionPartialPerm p.1 p.2` is an inductive groupoid homomorphism into
`PartialGroupoid.ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ`. -/
theorem restrictedActionPartialPerm_isInductiveHom :
    let I := actionTransformationInductiveGroupoid G X
    @PartialGroupoid.IsInductiveHom I.carrier (PartialPerm X)ᵐᵒᵖ
      (inductiveGroupoidToPartialGroupoid I) I.partialOrder
      (PartialGroupoid.ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ)
      (inferInstance : PartialOrder (PartialPerm X)ᵐᵒᵖ)
      (inductiveGroupoidToPartialGroupoid_isInductiveGroupoid I)
      (PartialGroupoid.ofInverseSemigroup_isInductiveGroupoid_of_le_iff
        fun a b ↦ (PartialPerm.naturalLE_mulOpposite_iff_le a b).symm)
      (fun p : G × Set X ↦ restrictedActionPartialPerm p.1 p.2) := by
  intro I; let _ : PartialOrder I.carrier := I.partialOrder
  refine (@PartialGroupoid.isInductiveHom_iff_map_pseudoproduct I.carrier (PartialPerm X)ᵐᵒᵖ
    (inductiveGroupoidToPartialGroupoid I) I.partialOrder
    (PartialGroupoid.ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ) _
    (inductiveGroupoidToPartialGroupoid_isInductiveGroupoid I)
    (PartialGroupoid.ofInverseSemigroup_isInductiveGroupoid_of_le_iff
      fun a b ↦ (PartialPerm.naturalLE_mulOpposite_iff_le a b).symm)
    (fun p : G × Set X ↦ restrictedActionPartialPerm p.1 p.2)).mpr fun ⟨g', B⟩ ⟨g, A⟩ ↦ ?_
  rw [inductiveGroupoidToPartialGroupoid_pseudoproduct_eq I (g', B) (g, A),
    PartialGroupoid.ofInverseSemigroup_pseudoproduct_eq
      (fun a b ↦ (PartialPerm.naturalLE_mulOpposite_iff_le a b).symm),
    restrictedActionPartialPerm_pseudoproduct]
end TransformationInductiveGroupoid

section GlobalGroupoidActionBridge
variable {G : Type u} {𝒢 : PartialGroupoid G} {X : Type v} (β : GlobalGroupoidAction 𝒢 X)
/-- Every Nystedt `GlobalGroupoidAction 𝒢 X` induces a bundled `PartialCategory.Hom`. -/
noncomputable def globalGroupoidActionToPartialCategoryHom :
    𝒢.toPartialCategory.Hom (partialPermOpPartialCategory X) where
  toFun := β.toPartialPermOp
  isHom' := by
    rw [partialPermOpPartialCategory_def, PartialGroupoid.toPartialCategory_isHom_iff]
    exact β.isCoveringHom_toPartialPermOp.1

/-- Evaluation of `globalGroupoidActionToPartialCategoryHom`. -/
@[simp, grind =] lemma globalGroupoidActionToPartialCategoryHom_apply (g : G) :
    globalGroupoidActionToPartialCategoryHom β g = MulOpposite.op ⟨β.act g⟩ := by rfl

/-- `globalGroupoidActionToPartialCategoryHom β` satisfies the covering condition on identities. -/
theorem globalGroupoidActionToPartialCategoryHom_covering (x : X) :
    ∃ e : G, 𝒢.toPartialCategory.IsIdentity e ∧
      x ∈ (globalGroupoidActionToPartialCategoryHom β e).unop.dom := by
  obtain ⟨e, he, hx⟩ := β.isCoveringHom_toPartialPermOp.2 x
  exact ⟨e, (PartialGroupoid.toPartialCategory_isIdentity_iff 𝒢).mpr he, hx⟩

/-- `globalGroupoidActionToPartialCategoryHom β` is a strong partial category homomorphism iff
`β.domSet` is injective on `𝒢.identities`. -/
theorem isStrongHom_globalGroupoidActionToPartialCategoryHom_iff :
    𝒢.toPartialCategory.IsStrongHom (partialPermOpPartialCategory X)
        (globalGroupoidActionToPartialCategoryHom β) ↔ Set.InjOn β.domSet 𝒢.identities := by
  rw [PartialCategory.isStrongHom_iff_injOn_identities
    (globalGroupoidActionToPartialCategoryHom β).isHom]
  have hid : ∀ {e : G} (he : 𝒢.IsIdentity e), globalGroupoidActionToPartialCategoryHom β e =
      MulOpposite.op (PartialPerm.partialId (β.domSet e)) := fun {e} he ↦ by
    obtain ⟨A, hA⟩ := PartialGroupoid.partialPermOp_isIdentity_iff.mp
      (β.isCoveringHom_toPartialPermOp.1.map_isIdentity he)
    have hdom : A = β.domSet e := by
      simpa [MulOpposite.unop_op, PartialPerm.dom_partialId] using
        (congrArg (fun p : (PartialPerm X)ᵐᵒᵖ ↦ p.unop.dom) hA).symm
    exact hA.trans (by rw [hdom])
  refine ⟨fun hinj e₁ he₁ e₂ he₂ heq ↦
    hinj ((PartialGroupoid.toPartialCategory_isIdentity_iff 𝒢).mpr he₁)
      ((PartialGroupoid.toPartialCategory_isIdentity_iff 𝒢).mpr he₂)
      (by rw [hid he₁, hid he₂, heq]), fun hinj e₁ he₁ e₂ he₂ heq ↦ ?_⟩
  have he₁' := (PartialGroupoid.toPartialCategory_isIdentity_iff 𝒢).mp he₁
  have he₂' := (PartialGroupoid.toPartialCategory_isIdentity_iff 𝒢).mp he₂
  rw [hid he₁', hid he₂', MulOpposite.op_inj, PartialPerm.partialId_inj] at heq
  exact hinj he₁' he₂' heq

/-- Canonical `GlobalGroupoidAction` on `actionGroupoidPartialGroupoid G X`. -/
noncomputable def actionGroupoidGlobalAction (G : Type u) (X : Type v) [Group G] [MulAction G X] :
    GlobalGroupoidAction (actionGroupoidPartialGroupoid G X) X :=
  let _ := Classical.decEq X
  GlobalGroupoidAction.ofActComp (fun p ↦ PEquiv.single p.2 (p.1 • p.2))
    (fun x ↦ ⟨(1, x), actionGroupoidPartialGroupoid_isIdentity_iff.mpr rfl, by simp⟩)
    (fun {p q} hpq ↦ by
      have h : q.1 • q.2 = p.2 := actionGroupoidPartialGroupoid_comp_iff.mp hpq
      rw [actionGroupoidPartialGroupoid_mul hpq, ← h]; simp [mul_smul, PEquiv.single_trans_single])

/-- `globalGroupoidActionToPartialCategoryHom (actionGroupoidGlobalAction G X)` recovers
`actionTotalToPartialPermOpStrongHom G X`. -/
@[grind =] theorem globalGroupoidActionToPartialCategoryHom_actionGroupoidGlobalAction
    (G : Type u) (X : Type v) [Group G] [MulAction G X] (p : G × X) :
    globalGroupoidActionToPartialCategoryHom (actionGroupoidGlobalAction G X) p =
      actionTotalToPartialPermOpStrongHom G X p :=
  MulOpposite.unop_injective (PartialPerm.ext_mem_iff fun _ _ ↦ Iff.rfl)

/-- Domain-restricted action global groupoid action of `actionGroupoidPartialGroupoid G (Set X)`. -/
noncomputable def restrictedActionGlobalAction (G : Type u) (X : Type v) [Group G] [MulAction G X] :
    GlobalGroupoidAction (actionGroupoidPartialGroupoid G (Set X)) X :=
  GlobalGroupoidAction.ofActComp (fun p ↦ (restrictedActionPartialPerm p.1 p.2).unop.toPEquiv)
    (fun x ↦ ⟨(1, Set.univ), actionGroupoidPartialGroupoid_isIdentity_iff.mpr rfl,
      Option.isSome_iff_exists.mpr
        ⟨x, (mem_restrictedActionPartialPerm_iff 1 Set.univ).mpr ⟨trivial, one_smul _ _⟩⟩⟩)
    (fun {p q} hpq ↦ by
      have h : q.1 • q.2 = p.2 := actionGroupoidPartialGroupoid_comp_iff.mp hpq
      rw [actionGroupoidPartialGroupoid_mul hpq, ← PartialPerm.unop_mul_toPEquiv]
      have hmul := restrictedActionPartialPerm_comp
        ((restrictedActionPartialPerm_comp_iff p.1 q.1 p.2 q.2).mpr h.symm)
      rw [partialPermOpPartialCategory_comp] at hmul
      exact congrArg (fun f : (PartialPerm X)ᵐᵒᵖ ↦ f.unop.toPEquiv) hmul)
end GlobalGroupoidActionBridge

/-! ### 4. Concrete `[Nontrivial]` Witnesses on `Equiv.Perm (Fin 3)` -/

section FinThreeWitnesses
/-- `Equiv.Perm (Fin 3)` is nontrivial. -/
theorem nontrivial_perm_fin3 : Nontrivial (Equiv.Perm (Fin 3)) :=
  ⟨⟨Equiv.swap 0 1, Equiv.swap 1 2, fun h ↦ by
    have h0 := congrArg (fun f : Equiv.Perm (Fin 3) ↦ f 0) h; simp [Equiv.swap_apply_def] at h0⟩⟩

/-- Positive composable witness on `Equiv.Perm (Fin 3)` acting on `Fin 3`. -/
private theorem fin3_restrictedAction_composable_witness :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2; let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let A : Set (Fin 3) := {0, 1}; let B : Set (Fin 3) := {1, 2}
    let f := restrictedActionPartialPerm τ B; let g := restrictedActionPartialPerm σ A
    ∃ hcomp : (partialPermOpPartialCategory (Fin 3)).Comp f g,
      (partialPermOpPartialCategory (Fin 3)).comp f g hcomp =
        restrictedActionPartialPerm (τ * σ) A ∧ ¬ (partialPermOpPartialCategory (Fin 3)).IsIdentity
        ((partialPermOpPartialCategory (Fin 3)).comp f g hcomp) := by
  intro σ τ A B f g
  have hsmul : σ • A = B := by
    ext x; rw [Set.mem_smul_set_iff_inv_smul_mem]
    fin_cases x <;> simp [σ, A, B, Equiv.swap_apply_def]
  have hcomp := (restrictedActionPartialPerm_comp_iff τ σ B A).mpr hsmul.symm
  refine ⟨hcomp, restrictedActionPartialPerm_comp hcomp, fun hid ↦ absurd
    (partialPermOpPartialCategory_isIdentity_iff_eq.mp hid 0 1 <| by
      rw [restrictedActionPartialPerm_comp hcomp, mem_restrictedActionPartialPerm_iff]
      exact ⟨Or.inl rfl, by simp [τ, σ, Equiv.Perm.mul_apply]⟩) (by decide)⟩

/-- Negative composability witness on `Equiv.Perm (Fin 3)` acting on `Fin 3`. -/
private theorem fin3_restrictedAction_not_composable_witness :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1; let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    ¬ (partialPermOpPartialCategory (Fin 3)).Comp
      (restrictedActionPartialPerm σ ({0, 1} : Set (Fin 3)))
      (restrictedActionPartialPerm τ ({1, 2} : Set (Fin 3))) := by
  intro σ τ hcomp
  have h0 : (0 : Fin 3) ∈ τ • ({1, 2} : Set (Fin 3)) :=
    ((restrictedActionPartialPerm_comp_iff σ τ ({0, 1} : Set (Fin 3))
      ({1, 2} : Set (Fin 3))).mp hcomp) ▸ Or.inl rfl
  rw [Set.mem_smul_set_iff_inv_smul_mem] at h0; simp [τ, Equiv.swap_apply_def] at h0

/-- Strict non-commutativity of composable domain-restricted partial bijections on `Fin 3`. -/
private theorem fin3_restrictedAction_noncomm_witness :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2; let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    restrictedActionPartialPerm τ ({1, 2} : Set (Fin 3)) *
        restrictedActionPartialPerm σ ({0, 1} : Set (Fin 3)) ≠
      restrictedActionPartialPerm σ ({0, 1} : Set (Fin 3)) *
        restrictedActionPartialPerm τ ({1, 2} : Set (Fin 3)) := by
  intro σ τ heq
  have hdom := congrArg (fun p : (PartialPerm (Fin 3))ᵐᵒᵖ ↦ p.unop.dom) heq
  rw [restrictedActionPartialPerm_mul, restrictedActionPartialPerm_mul,
    dom_unop_restrictedActionPartialPerm, dom_unop_restrictedActionPartialPerm] at hdom
  have h0 : (0 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) ∩ σ⁻¹ • ({1, 2} : Set (Fin 3)) :=
    ⟨Or.inl rfl, by rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv]; simp [σ]⟩
  rw [hdom] at h0; exact absurd h0.1 (by decide)

/-- ESN pseudoproduct intersection witness on `Equiv.Perm (Fin 3)` over `{0, 1}` vs `{1, 2}`. -/
private theorem fin3_esn_pseudoproduct_inter_witness :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1; let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let I := actionTransformationInductiveGroupoid (Equiv.Perm (Fin 3)) (Fin 3)
    I.pseudoproduct (τ, ({1, 2} : Set (Fin 3))) (σ, ({0, 1} : Set (Fin 3))) =
        (τ * σ, ({0} : Set (Fin 3))) ∧ I.pseudoproduct (σ, ({0, 1} : Set (Fin 3)))
        (τ, ({1, 2} : Set (Fin 3))) = (σ * τ, ({2} : Set (Fin 3))) ∧
      restrictedActionPartialPerm τ ({1, 2} : Set (Fin 3)) *
          restrictedActionPartialPerm σ ({0, 1} : Set (Fin 3)) =
        restrictedActionPartialPerm (τ * σ) ({0} : Set (Fin 3)) := by
  intro σ τ I
  have hinter1 : ({0, 1} : Set (Fin 3)) ∩ σ⁻¹ • ({1, 2} : Set (Fin 3)) = {0} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_smul_set_iff_inv_smul_mem, inv_inv]
    fin_cases x <;> simp [σ]
  have hinter2 : ({1, 2} : Set (Fin 3)) ∩ τ⁻¹ • ({0, 1} : Set (Fin 3)) = {2} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_smul_set_iff_inv_smul_mem, inv_inv]
    fin_cases x <;> simp [τ]
  exact ⟨by dsimp only [I]; rw [actionTransformationInductiveGroupoid_pseudoproduct, hinter1],
    by dsimp only [I]; rw [actionTransformationInductiveGroupoid_pseudoproduct, hinter2],
    by rw [restrictedActionPartialPerm_mul, hinter1]⟩
end FinThreeWitnesses

end PaperLib.CategoryTheory.ActionNervePartialInterop
