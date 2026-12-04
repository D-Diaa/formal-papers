module

public import PaperLib.CategoryTheory.Monoidal.MonoidalContextTheory.Classification
public import PaperLib.Data.Sum.ExtensiveCoproductPrism.SumPrismCancel
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Extensive
public import Mathlib.Data.Fintype.Sum

import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.VanKampen
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Option.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Lawful Prisms, Extensive Categories, Exponential Rig Coherence, and Huet Zippers

This module formalizes four structural facets of coproducts (`Sum` and categorical `⨿`) using
standard Lean axioms:
1. **Dual Lawful Prisms & Constant-Residual Splits**: `Prism S A`, `LawfulPrism p`, closure under
   identity/composition/coproduct injections, equivalence with `ConstantResidualSplit S A`,
   uniqueness of residual complements up to canonical equivalence, same-universe bridge
   `prismEquivConcretePrism` to `PaperLib.CategoryTheory.ConcretePrism (Type u) S S A A`, and
   heterogeneous-universe bridge `lawfulPrismEquivLawfulPrismOptic` to
   `Data.SumProdMultigrid.{PrismOptic,IsLawfulPrism,IsLawfulMatchingPrism}`.
2. **Carboni–Lack–Walters Extensive / Lextensive Pullback Equivalences**: type-level equivalence
   `(X ⊕ Y → A ⊕ B) ≃ CoproductPullbackSplit X Y A B` with `IsPullback` squares in `Type u`,
   and categorical equivalence `Over (A ⨿ B) ≌ Over A × Over B` for any `FinitaryExtensive`
   category.
3. **Fiore–Di Cosmo–Balat Exponential Rig Coherence & Huet Zippers**: all 19 bicartesian-closed
   rig equivalences and coherence squares directly on Mathlib `Equiv.*`, finite cardinality
   identities, sound syntactic theory `RigExpr`/`RigEquiv`, and Huet one-hole derivatives
   (`zipperEquivMarked`).
4. **Axiom Independence and Counterexamples**: concrete finite examples, independence of all
   three `LawfulPrism` axioms, and separating non-isomorphism counterexamples.

## Main declarations
`Prism`, `LawfulPrism`, `ConstantResidualSplit`, `lawfulPrismEquivConstantResidualSplit`,
`prismEquivConcretePrism`, `lawfulPrismEquivLawfulPrismOptic`, `CoproductPullbackSplit`,
`sumCarboniLackWaltersExtensivePullbackEquiv`, `extensiveOverProdEquiv`,
`fioreExponentialRig_typeEquiv_canonical`, `card_sumComm`, `card_prodSumDistrib`,
`card_expZeroExp`, `RigExpr`, `RigEquiv`, and `PolyExpr.zipperEquivMarked`.
-/

public section

namespace Data.ProdSumCountableBiject

universe u u₁ u₂ v v₁ v₂ w

/-! ## Section 1: Dual Lawful Prisms & Constant-Residual Splits -/

section Prisms

/-- A monomorphic optic focusing on a coproduct branch `A` inside `S`. -/
@[ext] structure Prism (S : Type u) (A : Type v) : Type (max u v) where
  /-- Decompose `S` into either a residual value in `S` or a focus value in `A`. -/
  matchSum : S → S ⊕ A
  /-- Reconstruct a value in `S` from a focus value in `A`. -/
  build : A → S

/-- Lawfulness axioms for a monomorphic `Prism S A`. -/
structure LawfulPrism {S : Type u} {A : Type v} (p : Prism S A) : Prop where
  /-- Matching after building recovers the focus value in `Sum.inr`. -/
  match_build : ∀ a : A, p.matchSum (p.build a) = Sum.inr a
  /-- Any element matching to `Sum.inr a` is reconstructed by `p.build a`. -/
  build_match : ∀ (s : S) (a : A), p.matchSum s = Sum.inr a → p.build a = s
  /-- Any element matching to `Sum.inl s'` leaves `s'` equal to `s`. -/
  match_inl : ∀ (s s' : S), p.matchSum s = Sum.inl s' → s' = s

/-- The identity prism on `S`. -/
def Prism.id (S : Type u) : Prism S S := ⟨Sum.inr, _root_.id⟩
theorem Prism.id_def (S : Type u) : Prism.id S = ⟨Sum.inr, _root_.id⟩ := by dsimp [Prism.id]
@[simp, grind =] theorem Prism.id_matchSum (S : Type u) (s : S) :
    (Prism.id S).matchSum s = Sum.inr s := by dsimp [Prism.id]
@[simp, grind =] theorem Prism.id_build (S : Type u) (s : S) :
    (Prism.id S).build s = s := by dsimp [Prism.id]
theorem LawfulPrism.id (S : Type u) : LawfulPrism (Prism.id S) where
  match_build _ := by simp
  build_match _ _ h := by simp only [Prism.id_matchSum, Sum.inr.injEq] at h; simp [h]
  match_inl _ _ h := by simp only [Prism.id_matchSum, reduceCtorEq] at h

section PrismAB
variable {A : Type u} {B : Type v}
/-- Left-summand prism focusing on `A` inside `A ⊕ B`. -/
def Prism.inl : Prism (A ⊕ B) A where
  matchSum | Sum.inl a => Sum.inr a | Sum.inr b => Sum.inl (Sum.inr b)
  build := Sum.inl
@[simp, grind =] theorem Prism.inl_matchSum_inl (a : A) :
    (Prism.inl : Prism (A ⊕ B) A).matchSum (Sum.inl a) = Sum.inr a := by dsimp [Prism.inl]
@[simp, grind =] theorem Prism.inl_matchSum_inr (b : B) :
    (Prism.inl : Prism (A ⊕ B) A).matchSum (Sum.inr b) = Sum.inl (Sum.inr b) := by dsimp [Prism.inl]
@[simp, grind =] theorem Prism.inl_build (a : A) :
    (Prism.inl : Prism (A ⊕ B) A).build a = Sum.inl a := by dsimp [Prism.inl]
/-- Right-summand prism focusing on `B` inside `A ⊕ B`. -/
def Prism.inr : Prism (A ⊕ B) B where
  matchSum | Sum.inl a => Sum.inl (Sum.inl a) | Sum.inr b => Sum.inr b
  build := Sum.inr
@[simp, grind =] theorem Prism.inr_matchSum_inl (a : A) :
    (Prism.inr : Prism (A ⊕ B) B).matchSum (Sum.inl a) = Sum.inl (Sum.inl a) := by dsimp [Prism.inr]
@[simp, grind =] theorem Prism.inr_matchSum_inr (b : B) :
    (Prism.inr : Prism (A ⊕ B) B).matchSum (Sum.inr b) = Sum.inr b := by dsimp [Prism.inr]
@[simp, grind =] theorem Prism.inr_build (b : B) :
    (Prism.inr : Prism (A ⊕ B) B).build b = Sum.inr b := by dsimp [Prism.inr]
theorem LawfulPrism.inl : LawfulPrism (Prism.inl : Prism (A ⊕ B) A) where
  match_build _ := by simp
  build_match s _ h := by cases s <;> simp at h; simp [h]
  match_inl s _ h := by cases s <;> simp at h; exact h.symm
theorem LawfulPrism.inr : LawfulPrism (Prism.inr : Prism (A ⊕ B) B) where
  match_build _ := by simp
  build_match s _ h := by cases s <;> simp at h; simp [h]
  match_inl s _ h := by cases s <;> simp at h; exact h.symm
end PrismAB

/-- The prism induced by a coproduct equivalence `S ≃ R ⊕ A`. -/
def Prism.ofEquiv {S : Type u} {R : Type w} {A : Type v} (e : S ≃ R ⊕ A) : Prism S A where
  matchSum s := match e s with | Sum.inl _ => Sum.inl s | Sum.inr a => Sum.inr a
  build a := e.symm (Sum.inr a)
@[simp, grind =] theorem Prism.ofEquiv_build {S : Type u} {R : Type w} {A : Type v}
    (e : S ≃ R ⊕ A) (a : A) : (Prism.ofEquiv e).build a = e.symm (Sum.inr a) := by
  dsimp [Prism.ofEquiv]
theorem Prism.ofEquiv_matchSum {S : Type u} {R : Type w} {A : Type v} (e : S ≃ R ⊕ A) (s : S) :
    (Prism.ofEquiv e).matchSum s = match e s with
      | .inl _ => .inl s | .inr a => .inr a := by dsimp [Prism.ofEquiv]; rfl
theorem LawfulPrism.ofEquiv {S : Type u} {R : Type w} {A : Type v} (e : S ≃ R ⊕ A) :
    LawfulPrism (Prism.ofEquiv e) where
  match_build _ := by simp [Prism.ofEquiv_matchSum]
  build_match s _ h := by
    rw [Prism.ofEquiv_matchSum] at h; cases he : e s <;> rw [he] at h
    · cases h
    · simp only [Sum.inr.injEq] at h; subst h; simp [← he]
  match_inl s _ h := by
    rw [Prism.ofEquiv_matchSum] at h; cases he : e s <;> rw [he] at h
    · exact (Sum.inl.inj h).symm
    · cases h

section PrismOps
variable {S : Type u} {A : Type v}
/-- Sequential composition of prisms. -/
def Prism.comp {B : Type w} (p : Prism S A) (q : Prism A B) : Prism S B where
  matchSum s := match p.matchSum s with
    | Sum.inl s' => Sum.inl s'
    | Sum.inr a => match q.matchSum a with | Sum.inl _ => Sum.inl s | Sum.inr b => Sum.inr b
  build b := p.build (q.build b)
@[simp, grind =] theorem Prism.comp_build {B : Type w} (p : Prism S A) (q : Prism A B) (b : B) :
    (p.comp q).build b = p.build (q.build b) := by dsimp [Prism.comp]
theorem Prism.comp_matchSum {B : Type w} (p : Prism S A) (q : Prism A B) (s : S) :
    (p.comp q).matchSum s = match p.matchSum s with
      | .inl s' => .inl s'
      | .inr a => match q.matchSum a with
        | .inl _ => .inl s | .inr b => .inr b := by dsimp [Prism.comp]; rfl
theorem LawfulPrism.comp {B : Type w} {p : Prism S A} {q : Prism A B}
    (hp : LawfulPrism p) (hq : LawfulPrism q) : LawfulPrism (p.comp q) where
  match_build b := by simp [Prism.comp_matchSum, hp.match_build, hq.match_build]
  build_match s b h := by
    rw [Prism.comp_matchSum] at h; cases hp_eq : p.matchSum s with
    | inl _ => rw [hp_eq] at h; cases h
    | inr a =>
      rw [hp_eq] at h; dsimp at h; cases hq_eq : q.matchSum a with
      | inl _ => rw [hq_eq] at h; cases h
      | inr b' =>
        rw [hq_eq] at h; simp only [Sum.inr.injEq] at h; subst b'
        simp [hq.build_match a b hq_eq, hp.build_match s a hp_eq]
  match_inl s _ h := by
    rw [Prism.comp_matchSum] at h; cases hp_eq : p.matchSum s with
    | inl _ =>
      rw [hp_eq] at h; simp only [Sum.inl.injEq] at h; subst h; exact hp.match_inl _ _ hp_eq
    | inr a =>
      rw [hp_eq] at h; dsimp at h; cases hq_eq : q.matchSum a with
      | inl _ => rw [hq_eq] at h; exact (Sum.inl.inj h).symm
      | inr _ => rw [hq_eq] at h; cases h
@[simp] theorem Prism.comp_id (p : Prism S A) : p.comp (Prism.id A) = p := by
  ext s <;> first
    | (rw [Prism.comp_matchSum]; cases p.matchSum s <;> simp)
    | rw [Prism.comp_build, Prism.id_build]
theorem Prism.id_comp (p : Prism S A) (hp : LawfulPrism p) : (Prism.id S).comp p = p := by
  ext s
  · rw [Prism.comp_matchSum, Prism.id_matchSum]; dsimp; cases h : p.matchSum s
    · exact congrArg Sum.inl (hp.match_inl s _ h).symm
    · rfl
  · rw [Prism.comp_build, Prism.id_build]
theorem Prism.comp_assoc {B : Type w} {C : Type u₁}
    (p : Prism S A) (q : Prism A B) (r : Prism B C) :
    (p.comp q).comp r = p.comp (q.comp r) := by
  ext s <;> simp only [Prism.comp_matchSum, Prism.comp_build]
  cases p.matchSum s with
  | inl _ => rfl | inr a => dsimp; cases q.matchSum a with
    | inl _ => rfl | inr b => dsimp; cases r.matchSum b <;> rfl
theorem LawfulPrism.build_injective {p : Prism S A} (hp : LawfulPrism p) :
    Function.Injective p.build := by
  intro a₁ a₂ h; have h' := congrArg p.matchSum h
  rw [hp.match_build a₁, hp.match_build a₂] at h'; exact Sum.inr.inj h'
theorem LawfulPrism.matchSum_eq_inr_iff {p : Prism S A} (hp : LawfulPrism p) (s : S) (a : A) :
    p.matchSum s = Sum.inr a ↔ p.build a = s :=
  ⟨fun h => hp.build_match s a h, fun h => by rw [← h, hp.match_build]⟩
theorem LawfulPrism.matchSum_eq_inl_iff {p : Prism S A} (hp : LawfulPrism p) (s s' : S) :
    p.matchSum s = Sum.inl s' ↔ s' = s ∧ ∀ a : A, p.build a ≠ s := by
  refine ⟨fun h => ⟨hp.match_inl s s' h, fun a ha => ?_⟩, fun ⟨hs, hne⟩ => ?_⟩
  · have h1 := hp.match_build a; rw [ha, h] at h1; cases h1
  · subst s'; cases h : p.matchSum s with
    | inl s₀ => exact congrArg Sum.inl (hp.match_inl s s₀ h)
    | inr a => exact False.elim (hne a (hp.build_match s a h))
end PrismOps

/-- A constant-residual coproduct decomposition of `S` relative to `A`. -/
structure ConstantResidualSplit (S : Type u) (A : Type v) : Type (max u v) where
  /-- Residual subset of `S` outside the `A`-branch. -/
  inResidual : Set S
  /-- Equivalence splitting `S` into the residual subtype and `A`. -/
  equiv : S ≃ { s : S // s ∈ inResidual } ⊕ A
  /-- Compatibility ensuring residual elements map to themselves in `Sum.inl`. -/
  equiv_inl : ∀ r : { s : S // s ∈ inResidual }, equiv r.1 = Sum.inl r
@[ext] theorem ConstantResidualSplit.ext {S : Type u} {A : Type v}
    {c₁ c₂ : ConstantResidualSplit S A} (hRes : c₁.inResidual = c₂.inResidual)
    (hEquiv : ∀ s : S,
      Sum.map Subtype.val _root_.id (c₁.equiv s) =
        Sum.map Subtype.val _root_.id (c₂.equiv s)) : c₁ = c₂ := by
  cases c₁ with | mk _ eq₁ _ => cases c₂ with | mk _ eq₂ _ =>
    dsimp at hRes hEquiv; subst hRes; congr 1; ext s; have hs := hEquiv s
    cases h₁ : eq₁ s <;> cases h₂ : eq₂ s <;> rw [h₁, h₂] at hs <;>
      simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq,
        Subtype.ext_iff, _root_.id_eq, reduceCtorEq] at hs ⊢ <;> exact hs

section PrismSplit
variable {S : Type u} {A : Type v}
private def lawfulPrismSplitToFun (p : Prism S A) (hp : LawfulPrism p) (s : S) :
    { x : S // x ∈ { y : S | p.matchSum y = Sum.inl y } } ⊕ A :=
  match h : p.matchSum s with
  | Sum.inl s' => Sum.inl ⟨s, h.trans (congrArg Sum.inl (hp.match_inl s s' h))⟩
  | Sum.inr a => Sum.inr a
private theorem lawfulPrismSplitToFun_eq_inl {p : Prism S A} (hp : LawfulPrism p)
    {s s' : S} (h : p.matchSum s = Sum.inl s') :
    ∃ hs : s ∈ { y : S | p.matchSum y = Sum.inl y },
      lawfulPrismSplitToFun p hp s = Sum.inl ⟨s, hs⟩ := by
  refine ⟨h.trans (congrArg Sum.inl (hp.match_inl s s' h)), ?_⟩
  dsimp [lawfulPrismSplitToFun]; split <;> [rfl; (rename_i _ ha; rw [h] at ha; cases ha)]
private theorem lawfulPrismSplitToFun_eq_of_inr {p : Prism S A} (hp : LawfulPrism p)
    {s : S} {a : A} (h : p.matchSum s = Sum.inr a) :
    lawfulPrismSplitToFun p hp s = Sum.inr a := by
  dsimp [lawfulPrismSplitToFun]; split
  · rename_i _ ha; rw [h] at ha; cases ha
  · rename_i _ ha; rw [h] at ha; exact congrArg Sum.inr (Sum.inr.inj ha.symm)
private def lawfulPrismToSplit (q : { p : Prism S A // LawfulPrism p }) :
    ConstantResidualSplit S A :=
  let p := q.1; let hp := q.2
  { inResidual := { s : S | p.matchSum s = Sum.inl s }
    equiv :=
      { toFun := lawfulPrismSplitToFun p hp
        invFun := fun | Sum.inl r => r.1 | Sum.inr a => p.build a
        left_inv := fun s => by cases h : p.matchSum s with
          | inl _ => obtain ⟨_, h2⟩ := lawfulPrismSplitToFun_eq_inl hp h; rw [h2]
          | inr a => rw [lawfulPrismSplitToFun_eq_of_inr hp h]; exact hp.build_match s a h
        right_inv := fun
          | Sum.inl r => (lawfulPrismSplitToFun_eq_inl hp r.2).choose_spec.trans
              (congrArg Sum.inl (Subtype.ext rfl))
          | Sum.inr a => lawfulPrismSplitToFun_eq_of_inr hp (hp.match_build a) }
    equiv_inl := fun r => (lawfulPrismSplitToFun_eq_inl hp r.2).choose_spec.trans
      (congrArg Sum.inl (Subtype.ext rfl)) }
private def splitToLawfulPrism (c : ConstantResidualSplit S A) :
    { p : Prism S A // LawfulPrism p } :=
  ⟨{ matchSum := fun s => match c.equiv s with | Sum.inl r => Sum.inl r.1 | Sum.inr a => Sum.inr a
     build := fun a => c.equiv.symm (Sum.inr a) },
   { match_build := fun _ => by dsimp; rw [c.equiv.apply_symm_apply]
     build_match := fun s _ h => by
       dsimp at h; cases hc : c.equiv s <;> rw [hc] at h
       · cases h
       · simp only [Sum.inr.injEq] at h; subst h; simp [← hc]
     match_inl := fun s _ h => by
       dsimp at h; cases hc : c.equiv s <;> rw [hc] at h
       · simp only [Sum.inl.injEq] at h; subst h
         exact (c.equiv.injective (hc.trans (c.equiv_inl _).symm)).symm
       · cases h }⟩
end PrismSplit

/-- Canonical bijection between lawful prisms `Prism S A` and constant-residual coproduct
decompositions `ConstantResidualSplit S A`. -/
def lawfulPrismEquivConstantResidualSplit (S : Type u) (A : Type v) :
    { p : Prism S A // LawfulPrism p } ≃ ConstantResidualSplit S A where
  toFun := lawfulPrismToSplit; invFun := splitToLawfulPrism
  left_inv q := by
    apply Subtype.ext; ext s
    · dsimp [splitToLawfulPrism, lawfulPrismToSplit]; cases h : q.1.matchSum s with
      | inl s' => obtain ⟨_, h2⟩ := lawfulPrismSplitToFun_eq_inl q.2 h; rw [h2]
                  exact congrArg Sum.inl (q.2.match_inl s s' h).symm
      | inr _ => rw [lawfulPrismSplitToFun_eq_of_inr q.2 h]
    · rfl
  right_inv c := by
    apply ConstantResidualSplit.ext
    · ext s; dsimp [lawfulPrismToSplit, splitToLawfulPrism]
      refine ⟨fun hs => ?_, fun hs => by rw [c.equiv_inl ⟨s, hs⟩]⟩
      cases hc : c.equiv s <;> rw [hc] at hs
      · simp only [Sum.inl.injEq] at hs; rw [← hs]; exact Subtype.prop _
      · cases hs
    · intro s; let q := splitToLawfulPrism c; cases hc : c.equiv s with
      | inl r =>
        have hEq := c.equiv.injective (hc.trans (c.equiv_inl r).symm)
        obtain ⟨_, h2⟩ :=
          lawfulPrismSplitToFun_eq_inl q.2 (by dsimp [q, splitToLawfulPrism]; rw [hc])
        exact (congrArg (Sum.map Subtype.val _root_.id) h2).trans (congrArg Sum.inl hEq)
      | inr a =>
        have hM : q.1.matchSum s = Sum.inr a := by dsimp [q, splitToLawfulPrism]; rw [hc]
        exact congrArg (Sum.map Subtype.val _root_.id) (lawfulPrismSplitToFun_eq_of_inr q.2 hM)
@[simp, grind =] theorem lawfulPrismEquivConstantResidualSplit_apply_mem
    {S : Type u} {A : Type v} (q : { p : Prism S A // LawfulPrism p }) (s : S) :
    s ∈ (lawfulPrismEquivConstantResidualSplit S A q).inResidual ↔
      q.1.matchSum s = Sum.inl s := by
  dsimp [lawfulPrismEquivConstantResidualSplit, lawfulPrismToSplit]; rfl
@[simp, grind =] theorem lawfulPrismEquivConstantResidualSplit_symm_apply_build
    {S : Type u} {A : Type v} (c : ConstantResidualSplit S A) (a : A) :
    ((lawfulPrismEquivConstantResidualSplit S A).symm c).1.build a =
      c.equiv.symm (Sum.inr a) := by
  dsimp [lawfulPrismEquivConstantResidualSplit, splitToLawfulPrism]

section ResidualUnique
variable {S : Type u} {A : Type v} {R₁ : Type w} {R₂ : Type u₁}
private def residualTransfer (e₁ : S ≃ R₁ ⊕ A) (e₂ : S ≃ R₂ ⊕ A)
    (hBuild : ∀ a : A, e₁.symm (Sum.inr a) = e₂.symm (Sum.inr a)) (r₁ : R₁) : R₂ :=
  match h : e₂ (e₁.symm (Sum.inl r₁)) with
  | Sum.inl r₂ => r₂
  | Sum.inr a => False.elim (by
      have h' := congrArg e₂.symm h; rw [e₂.symm_apply_apply, ← hBuild a] at h'
      have h'' := congrArg e₁ h'; rw [e₁.apply_symm_apply, e₁.apply_symm_apply] at h''
      cases h'')
private theorem residualTransfer_symm_inl (e₁ : S ≃ R₁ ⊕ A) (e₂ : S ≃ R₂ ⊕ A)
    (hBuild : ∀ a : A, e₁.symm (Sum.inr a) = e₂.symm (Sum.inr a)) (r₁ : R₁) :
    e₂.symm (Sum.inl (residualTransfer e₁ e₂ hBuild r₁)) = e₁.symm (Sum.inl r₁) := by
  dsimp [residualTransfer]; split
  · rename_i r₂ h₂; rw [← h₂, e₂.symm_apply_apply]
  · contradiction
/-- Two coproduct splits of `S` sharing the `A`-builder yield an equivalence `R₁ ≃ R₂`. -/
def constantResidualUniqueOfBuildEq (e₁ : S ≃ R₁ ⊕ A) (e₂ : S ≃ R₂ ⊕ A)
    (hBuild : ∀ a : A, e₁.symm (Sum.inr a) = e₂.symm (Sum.inr a)) : R₁ ≃ R₂ where
  toFun := residualTransfer e₁ e₂ hBuild
  invFun := residualTransfer e₂ e₁ fun a => (hBuild a).symm
  left_inv r₁ := Sum.inl.inj (e₁.symm.injective
    ((residualTransfer_symm_inl e₂ e₁ (fun a => (hBuild a).symm)
      (residualTransfer e₁ e₂ hBuild r₁)).trans (residualTransfer_symm_inl e₁ e₂ hBuild r₁)))
  right_inv r₂ := Sum.inl.inj (e₂.symm.injective
    ((residualTransfer_symm_inl e₁ e₂ hBuild
      (residualTransfer e₂ e₁ (fun a => (hBuild a).symm) r₂)).trans
      (residualTransfer_symm_inl e₂ e₁ (fun a => (hBuild a).symm) r₂)))
/-- Uniqueness of residual complements up to equivalence for splits realizing the same prism. -/
def constantResidualUniqueEquiv (e₁ : S ≃ R₁ ⊕ A) (e₂ : S ≃ R₂ ⊕ A)
    (hPrism : Prism.ofEquiv e₁ = Prism.ofEquiv e₂) : R₁ ≃ R₂ :=
  constantResidualUniqueOfBuildEq e₁ e₂ fun a => congrFun (congrArg Prism.build hPrism) a
theorem constantResidualUniqueEquiv_symm_inl (e₁ : S ≃ R₁ ⊕ A) (e₂ : S ≃ R₂ ⊕ A)
    (hPrism : Prism.ofEquiv e₁ = Prism.ofEquiv e₂) (r₁ : R₁) :
    e₂.symm (Sum.inl (constantResidualUniqueEquiv e₁ e₂ hPrism r₁)) = e₁.symm (Sum.inl r₁) :=
  residualTransfer_symm_inl e₁ e₂ (fun a => congrFun (congrArg Prism.build hPrism) a) r₁
end ResidualUnique

section ConcretePrismBridge
open CategoryTheory CategoryTheory.Limits

/-- Same-universe bijection bridging monomorphic prisms `Prism S A` to categorical concrete
prisms `PaperLib.CategoryTheory.ConcretePrism (Type u) S S A A`. -/
noncomputable def prismEquivConcretePrism (S A : Type u) :
    Prism S A ≃ PaperLib.CategoryTheory.ConcretePrism (Type u) S S A A where
  toFun p := ⟨TypeCat.ofHom p.build, TypeCat.ofHom p.matchSum ≫ (Types.binaryCoproductIso S A).inv⟩
  invFun c := ⟨fun s => (c.matchHom ≫ (Types.binaryCoproductIso S A).hom) s, fun a => c.build a⟩
  left_inv p := by
    ext s
    · change ((TypeCat.ofHom p.matchSum ≫ (Types.binaryCoproductIso S A).inv) ≫
        (Types.binaryCoproductIso S A).hom) s = p.matchSum s; simp
    · rfl
  right_inv c := by
    ext x
    · rfl
    · change (TypeCat.ofHom (fun s => (c.matchHom ≫ (Types.binaryCoproductIso S A).hom) s) ≫
        (Types.binaryCoproductIso S A).inv) x = c.matchHom x
      have h : TypeCat.ofHom (fun s => (c.matchHom ≫ (Types.binaryCoproductIso S A).hom) s) =
          c.matchHom ≫ (Types.binaryCoproductIso S A).hom := rfl
      rw [h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
@[simp, grind =] theorem prismEquivConcretePrism_apply_build (S A : Type u) (p : Prism S A)
    (a : A) : (prismEquivConcretePrism S A p).build a = p.build a := by
  dsimp [prismEquivConcretePrism]
@[simp, grind =] theorem prismEquivConcretePrism_symm_apply_build (S A : Type u)
    (c : PaperLib.CategoryTheory.ConcretePrism (Type u) S S A A) (a : A) :
    ((prismEquivConcretePrism S A).symm c).build a = c.build a := by
  dsimp [prismEquivConcretePrism]
theorem prismEquivConcretePrism_apply_matchHom_of_inl {S A : Type u} (p : Prism S A)
    {s s' : S} (h : p.matchSum s = Sum.inl s') :
    (prismEquivConcretePrism S A p).matchHom s = (coprod.inl : S ⟶ S ⨿ A) s' := by
  change (Types.binaryCoproductIso S A).inv (p.matchSum s) = (coprod.inl : S ⟶ S ⨿ A) s'; rw [h]
  exact CategoryTheory.ConcreteCategory.congr_hom (Types.binaryCoproductIso_inl_comp_inv S A) s'
theorem prismEquivConcretePrism_apply_matchHom_of_inr {S A : Type u} (p : Prism S A)
    {s : S} {a : A} (h : p.matchSum s = Sum.inr a) :
    (prismEquivConcretePrism S A p).matchHom s = (coprod.inr : A ⟶ S ⨿ A) a := by
  change (Types.binaryCoproductIso S A).inv (p.matchSum s) = (coprod.inr : A ⟶ S ⨿ A) a; rw [h]
  exact CategoryTheory.ConcreteCategory.congr_hom (Types.binaryCoproductIso_inr_comp_inv S A) a
theorem prismEquivConcretePrism_id (S : Type u) :
    prismEquivConcretePrism S S (Prism.id S) = PaperLib.CategoryTheory.ConcretePrism.id S S := by
  ext x
  · rw [PaperLib.CategoryTheory.ConcretePrism.id_build]; dsimp [prismEquivConcretePrism, Prism.id]
  · rw [PaperLib.CategoryTheory.ConcretePrism.id_matchHom]
    exact prismEquivConcretePrism_apply_matchHom_of_inr (Prism.id S) (Prism.id_matchSum S x)
theorem prismEquivConcretePrism_comp_of_lawful {S A B : Type u}
    {p : Prism S A} {q : Prism A B} (hp : LawfulPrism p) (hq : LawfulPrism q) :
    prismEquivConcretePrism S B (p.comp q) =
      PaperLib.CategoryTheory.ConcretePrism.comp (prismEquivConcretePrism S A p)
        (prismEquivConcretePrism A B q) := by
  ext x
  · rw [PaperLib.CategoryTheory.ConcretePrism.comp_build]
    dsimp [prismEquivConcretePrism, Prism.comp]
  · rw [PaperLib.CategoryTheory.ConcretePrism.comp_matchHom]
    let cp := prismEquivConcretePrism S A p; let cq := prismEquivConcretePrism A B q
    let g : A ⟶ S ⨿ B := cq.matchHom ≫ coprod.map cp.build (𝟙 B)
    change (prismEquivConcretePrism S B (p.comp q)).matchHom x =
      (coprod.desc (coprod.inl : S ⟶ S ⨿ B) g) (cp.matchHom x)
    cases hp_eq : p.matchSum x with
    | inl s' =>
      have hL : (p.comp q).matchSum x = Sum.inl s' := by rw [Prism.comp_matchSum, hp_eq]
      rw [prismEquivConcretePrism_apply_matchHom_of_inl (p.comp q) hL,
        prismEquivConcretePrism_apply_matchHom_of_inl p hp_eq]
      exact (ConcreteCategory.congr_hom (coprod.inl_desc (coprod.inl : S ⟶ S ⨿ B) g) s').symm
    | inr a =>
      rw [prismEquivConcretePrism_apply_matchHom_of_inr p hp_eq, show (coprod.desc
        (coprod.inl : S ⟶ S ⨿ B) g) ((coprod.inr : A ⟶ S ⨿ A) a) =
        (coprod.map cp.build (𝟙 B)) (cq.matchHom a) from
        ConcreteCategory.congr_hom (coprod.inr_desc (coprod.inl : S ⟶ S ⨿ B) g) a]
      cases hq_eq : q.matchSum a with
      | inl a' =>
        have hL : (p.comp q).matchSum x = Sum.inl x := by
          rw [Prism.comp_matchSum, hp_eq]; dsimp; rw [hq_eq]
        rw [prismEquivConcretePrism_apply_matchHom_of_inl (p.comp q) hL,
          prismEquivConcretePrism_apply_matchHom_of_inl q hq_eq, show (coprod.map cp.build (𝟙 B))
            ((coprod.inl : A ⟶ A ⨿ B) a') = (coprod.inl : S ⟶ S ⨿ B) (cp.build a') from
            ConcreteCategory.congr_hom (coprod.inl_map cp.build (𝟙 B)) a',
          prismEquivConcretePrism_apply_build, hq.match_inl a a' hq_eq, hp.build_match x a hp_eq]
      | inr b =>
        have hL : (p.comp q).matchSum x = Sum.inr b := by
          rw [Prism.comp_matchSum, hp_eq]; dsimp; rw [hq_eq]
        rw [prismEquivConcretePrism_apply_matchHom_of_inr (p.comp q) hL,
          prismEquivConcretePrism_apply_matchHom_of_inr q hq_eq]
        exact (ConcreteCategory.congr_hom (coprod.inr_map cp.build (𝟙 B)) b).symm
end ConcretePrismBridge

section PrismOpticBridge
open Data.SumProdMultigrid

/-- Equivalence between `LawfulPrism p` and `IsLawfulMatchingPrism p.build p.matchSum`. -/
theorem lawfulPrism_iff_isLawfulMatchingPrism {S : Type u} {A : Type v} (p : Prism S A) :
    LawfulPrism p ↔ IsLawfulMatchingPrism p.build p.matchSum := by
  rw [isLawfulMatchingPrism_def]
  exact ⟨fun hp => ⟨hp.match_build, hp.build_match, hp.match_inl⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- Heterogeneous-universe bijection between lawful `Prism S A` and lawful `PrismOptic S A`. -/
def lawfulPrismEquivLawfulPrismOptic (S : Type u) (A : Type v) :
    { p : Prism S A // LawfulPrism p } ≃ { q : PrismOptic S A // IsLawfulPrism q } where
  toFun p := ⟨PrismOptic.ofMatching p.1.build p.1.matchSum, (isLawfulPrism_iff _).mpr
    ⟨fun a => by simp [p.2.match_build], fun s a hs => by
      simp only [PrismOptic.ofMatching_preview, PrismOptic.ofMatching_review] at hs ⊢
      cases hm : p.1.matchSum s with
      | inl _ => rw [hm] at hs; simp at hs
      | inr a' =>
        rw [hm] at hs; simp only [Sum.elim_inr] at hs
        rw [← Option.some.inj hs]; exact p.2.build_match s a' hm⟩⟩
  invFun q := ⟨⟨q.1.matching, q.1.review⟩,
    (lawfulPrism_iff_isLawfulMatchingPrism _).mpr ((isLawfulPrism_iff_matching q.1).mp q.2)⟩
  left_inv p := by
    apply Subtype.ext; ext s
    · change (PrismOptic.ofMatching p.1.build p.1.matchSum).matching s = p.1.matchSum s
      simp only [PrismOptic.matching_def, PrismOptic.ofMatching_preview]
      cases hm : p.1.matchSum s with
      | inl s' => exact congrArg Sum.inl (p.2.match_inl s s' hm).symm
      | inr _ => rfl
    · exact PrismOptic.ofMatching_review p.1.build p.1.matchSum s
  right_inv q := by
    apply Subtype.ext; apply PrismOptic.ext
    · funext s
      change (PrismOptic.ofMatching q.1.review q.1.matching).preview s = q.1.preview s
      simp only [PrismOptic.ofMatching_preview, PrismOptic.matching_def]
      cases q.1.preview s <;> rfl
    · funext a; exact PrismOptic.ofMatching_review q.1.review q.1.matching a

@[simp, grind =] theorem lawfulPrismEquivLawfulPrismOptic_apply_review {S : Type u} {A : Type v}
    (p : { p : Prism S A // LawfulPrism p }) (a : A) :
    (lawfulPrismEquivLawfulPrismOptic S A p).1.review a = p.1.build a := by
  dsimp [lawfulPrismEquivLawfulPrismOptic]; simp

@[simp, grind =] theorem lawfulPrismEquivLawfulPrismOptic_apply_preview {S : Type u} {A : Type v}
    (p : { p : Prism S A // LawfulPrism p }) (s : S) :
    (lawfulPrismEquivLawfulPrismOptic S A p).1.preview s =
      (p.1.matchSum s).elim (fun _ => none) some := by
  dsimp [lawfulPrismEquivLawfulPrismOptic]; simp

@[simp, grind =] theorem lawfulPrismEquivLawfulPrismOptic_symm_apply_build {S : Type u} {A : Type v}
    (q : { q : PrismOptic S A // IsLawfulPrism q }) (a : A) :
    ((lawfulPrismEquivLawfulPrismOptic S A).symm q).1.build a = q.1.review a := by
  dsimp [lawfulPrismEquivLawfulPrismOptic]

@[simp, grind =] theorem lawfulPrismEquivLawfulPrismOptic_symm_apply_matchSum
    {S : Type u} {A : Type v} (q : { q : PrismOptic S A // IsLawfulPrism q }) (s : S) :
    ((lawfulPrismEquivLawfulPrismOptic S A).symm q).1.matchSum s = q.1.matching s := by
  dsimp [lawfulPrismEquivLawfulPrismOptic]

theorem lawfulPrismEquivLawfulPrismOptic_id (S : Type u) :
    (lawfulPrismEquivLawfulPrismOptic S S ⟨Prism.id S, LawfulPrism.id S⟩).1 =
      PrismOptic.id S := by
  apply PrismOptic.ext <;> funext s <;> simp

theorem lawfulPrismEquivLawfulPrismOptic_comp {S : Type u} {A : Type v} {B : Type w}
    (p : { p : Prism S A // LawfulPrism p }) (q : { q : Prism A B // LawfulPrism q }) :
    (lawfulPrismEquivLawfulPrismOptic S B ⟨p.1.comp q.1, LawfulPrism.comp p.2 q.2⟩).1 =
      (lawfulPrismEquivLawfulPrismOptic S A p).1.comp
        (lawfulPrismEquivLawfulPrismOptic A B q).1 := by
  apply PrismOptic.ext
  · funext s; simp only [lawfulPrismEquivLawfulPrismOptic_apply_preview,
      PrismOptic.comp_preview, Prism.comp_matchSum]
    cases p.1.matchSum s with
    | inl _ => rfl | inr a => dsimp; cases q.1.matchSum a <;> rfl
  · funext b; simp
end PrismOpticBridge
end Prisms

/-! ## Section 2: Carboni–Lack–Walters Extensive / Lextensive Pullback Equivalences -/

section ExtensivePullbacks

/-- Decomposition of a map `X ⊕ Y → A ⊕ B` into Boolean fiber partitions and restricted maps. -/
structure CoproductPullbackSplit (X : Type u₁) (Y : Type u₂) (A : Type v₁) (B : Type v₂) :
    Type (max u₁ u₂ v₁ v₂) where
  /-- Boolean tag assigning each `x : X` to the `A`-branch (`false`) or `B`-branch (`true`). -/
  tagX : X → Bool
  /-- Boolean tag assigning each `y : Y` to the `A`-branch (`false`) or `B`-branch (`true`). -/
  tagY : Y → Bool
  /-- Restricted map into `A` on the `false`-tagged fiber of `X`. -/
  mapXA : { x : X // tagX x = false } → A
  /-- Restricted map into `B` on the `true`-tagged fiber of `X`. -/
  mapXB : { x : X // tagX x = true } → B
  /-- Restricted map into `A` on the `false`-tagged fiber of `Y`. -/
  mapYA : { y : Y // tagY y = false } → A
  /-- Restricted map into `B` on the `true`-tagged fiber of `Y`. -/
  mapYB : { y : Y // tagY y = true } → B

section PullbackSplitHelpers
variable {X : Type u₁} {Y : Type u₂} {A : Type v₁} {B : Type v₂}
@[ext] theorem CoproductPullbackSplit.ext {d₁ d₂ : CoproductPullbackSplit X Y A B}
    (htX : d₁.tagX = d₂.tagX) (htY : d₁.tagY = d₂.tagY)
    (hXA : ∀ x hx₁ hx₂, d₁.mapXA ⟨x, hx₁⟩ = d₂.mapXA ⟨x, hx₂⟩)
    (hXB : ∀ x hx₁ hx₂, d₁.mapXB ⟨x, hx₁⟩ = d₂.mapXB ⟨x, hx₂⟩)
    (hYA : ∀ y hy₁ hy₂, d₁.mapYA ⟨y, hy₁⟩ = d₂.mapYA ⟨y, hy₂⟩)
    (hYB : ∀ y hy₁ hy₂, d₁.mapYB ⟨y, hy₁⟩ = d₂.mapYB ⟨y, hy₂⟩) : d₁ = d₂ := by
  cases d₁; cases d₂; dsimp at htX htY hXA hXB hYA hYB; subst htX htY; congr 1
  · funext ⟨x, hx⟩; exact hXA x hx hx
  · funext ⟨x, hx⟩; exact hXB x hx hx
  · funext ⟨y, hy⟩; exact hYA y hy hy
  · funext ⟨y, hy⟩; exact hYB y hy hy
private def extractInl : (s : A ⊕ B) → s.isRight = false → A
  | Sum.inl a, _ => a | Sum.inr _, h => False.elim (by simp at h)
private def extractInr : (s : A ⊕ B) → s.isRight = true → B
  | Sum.inr b, _ => b | Sum.inl _, h => False.elim (by simp at h)
private theorem extractInl_eq {s : A ⊕ B} {a : A}
    (hs : s = Sum.inl a) (h : s.isRight = false) : extractInl s h = a := by subst hs; rfl
private theorem extractInr_eq {s : A ⊕ B} {b : B}
    (hs : s = Sum.inr b) (h : s.isRight = true) : extractInr s h = b := by subst hs; rfl
private def sumToPullbackSplit (f : X ⊕ Y → A ⊕ B) : CoproductPullbackSplit X Y A B where
  tagX x := (f (Sum.inl x)).isRight; tagY y := (f (Sum.inr y)).isRight
  mapXA p := extractInl (f (Sum.inl p.1)) p.2; mapXB p := extractInr (f (Sum.inl p.1)) p.2
  mapYA p := extractInl (f (Sum.inr p.1)) p.2; mapYB p := extractInr (f (Sum.inr p.1)) p.2
private def pullbackSplitToSum (d : CoproductPullbackSplit X Y A B) : X ⊕ Y → A ⊕ B
  | Sum.inl x => if hx : d.tagX x = false then Sum.inl (d.mapXA ⟨x, hx⟩)
    else Sum.inr (d.mapXB ⟨x, Bool.eq_true_of_not_eq_false hx⟩)
  | Sum.inr y => if hy : d.tagY y = false then Sum.inl (d.mapYA ⟨y, hy⟩)
    else Sum.inr (d.mapYB ⟨y, Bool.eq_true_of_not_eq_false hy⟩)
private theorem pbSum_inl_f (d : CoproductPullbackSplit X Y A B) {x : X} (hx : d.tagX x = false) :
    pullbackSplitToSum d (Sum.inl x) = Sum.inl (d.mapXA ⟨x, hx⟩) := by simp [pullbackSplitToSum, hx]
private theorem pbSum_inl_t (d : CoproductPullbackSplit X Y A B) {x : X} (hx : d.tagX x = true) :
    pullbackSplitToSum d (Sum.inl x) = Sum.inr (d.mapXB ⟨x, hx⟩) := by simp [pullbackSplitToSum, hx]
private theorem pbSum_inr_f (d : CoproductPullbackSplit X Y A B) {y : Y} (hy : d.tagY y = false) :
    pullbackSplitToSum d (Sum.inr y) = Sum.inl (d.mapYA ⟨y, hy⟩) := by simp [pullbackSplitToSum, hy]
private theorem pbSum_inr_t (d : CoproductPullbackSplit X Y A B) {y : Y} (hy : d.tagY y = true) :
    pullbackSplitToSum d (Sum.inr y) = Sum.inr (d.mapYB ⟨y, hy⟩) := by simp [pullbackSplitToSum, hy]
end PullbackSplitHelpers

/-- Type-level Carboni–Lack–Walters extensive equivalence splitting `X ⊕ Y → A ⊕ B` into
disjoint fiber components over `A` and `B`. -/
def sumCarboniLackWaltersExtensivePullbackEquiv
    (X : Type u₁) (Y : Type u₂) (A : Type v₁) (B : Type v₂) :
    (X ⊕ Y → A ⊕ B) ≃ CoproductPullbackSplit X Y A B where
  toFun := sumToPullbackSplit; invFun := pullbackSplitToSum
  left_inv f := by
    funext z; rcases z with x | y
    · cases hf : f (Sum.inl x) with
      | inl _ =>
        rw [pbSum_inl_f _ (by simp [sumToPullbackSplit, hf])]
        exact congrArg _ (extractInl_eq hf _)
      | inr _ =>
        rw [pbSum_inl_t _ (by simp [sumToPullbackSplit, hf])]
        exact congrArg _ (extractInr_eq hf _)
    · cases hf : f (Sum.inr y) with
      | inl _ =>
        rw [pbSum_inr_f _ (by simp [sumToPullbackSplit, hf])]
        exact congrArg _ (extractInl_eq hf _)
      | inr _ =>
        rw [pbSum_inr_t _ (by simp [sumToPullbackSplit, hf])]
        exact congrArg _ (extractInr_eq hf _)
  right_inv d := by
    apply CoproductPullbackSplit.ext
    · funext x; dsimp [sumToPullbackSplit]; by_cases hx : d.tagX x = false
      · rw [pbSum_inl_f d hx]; exact hx.symm
      · have hx' := Bool.eq_true_of_not_eq_false hx; rw [pbSum_inl_t d hx']; exact hx'.symm
    · funext y; dsimp [sumToPullbackSplit]; by_cases hy : d.tagY y = false
      · rw [pbSum_inr_f d hy]; exact hy.symm
      · have hy' := Bool.eq_true_of_not_eq_false hy; rw [pbSum_inr_t d hy']; exact hy'.symm
    · intro x _ hx₂; exact extractInl_eq (pbSum_inl_f d hx₂) _
    · intro x _ hx₂; exact extractInr_eq (pbSum_inl_t d hx₂) _
    · intro y _ hy₂; exact extractInl_eq (pbSum_inr_f d hy₂) _
    · intro y _ hy₂; exact extractInr_eq (pbSum_inr_t d hy₂) _

section PullbackEquivSimp
variable {X : Type u₁} {Y : Type u₂} {A : Type v₁} {B : Type v₂}
@[simp, grind =] theorem sumCarboniLackWaltersExtensivePullbackEquiv_apply_tagX
    (f : X ⊕ Y → A ⊕ B) (x : X) :
    (sumCarboniLackWaltersExtensivePullbackEquiv X Y A B f).tagX x = (f (Sum.inl x)).isRight := by
  dsimp [sumCarboniLackWaltersExtensivePullbackEquiv, sumToPullbackSplit]
@[simp, grind =] theorem sumCarboniLackWaltersExtensivePullbackEquiv_apply_tagY
    (f : X ⊕ Y → A ⊕ B) (y : Y) :
    (sumCarboniLackWaltersExtensivePullbackEquiv X Y A B f).tagY y = (f (Sum.inr y)).isRight := by
  dsimp [sumCarboniLackWaltersExtensivePullbackEquiv, sumToPullbackSplit]
theorem sumCarboniLackWaltersExtensivePullbackEquiv_apply_mapXA (f : X ⊕ Y → A ⊕ B) (x : X)
    (hx : (sumCarboniLackWaltersExtensivePullbackEquiv X Y A B f).tagX x = false)
    {a : A} (h : f (Sum.inl x) = Sum.inl a) :
    (sumCarboniLackWaltersExtensivePullbackEquiv X Y A B f).mapXA ⟨x, hx⟩ = a :=
  extractInl_eq h _
theorem sumCarboniLackWaltersExtensivePullbackEquiv_apply_mapXB (f : X ⊕ Y → A ⊕ B) (x : X)
    (hx : (sumCarboniLackWaltersExtensivePullbackEquiv X Y A B f).tagX x = true)
    {b : B} (h : f (Sum.inl x) = Sum.inr b) :
    (sumCarboniLackWaltersExtensivePullbackEquiv X Y A B f).mapXB ⟨x, hx⟩ = b :=
  extractInr_eq h _
theorem sumCarboniLackWaltersExtensivePullbackEquiv_apply_mapYA (f : X ⊕ Y → A ⊕ B) (y : Y)
    (hy : (sumCarboniLackWaltersExtensivePullbackEquiv X Y A B f).tagY y = false)
    {a : A} (h : f (Sum.inr y) = Sum.inl a) :
    (sumCarboniLackWaltersExtensivePullbackEquiv X Y A B f).mapYA ⟨y, hy⟩ = a :=
  extractInl_eq h _
theorem sumCarboniLackWaltersExtensivePullbackEquiv_apply_mapYB (f : X ⊕ Y → A ⊕ B) (y : Y)
    (hy : (sumCarboniLackWaltersExtensivePullbackEquiv X Y A B f).tagY y = true)
    {b : B} (h : f (Sum.inr y) = Sum.inr b) :
    (sumCarboniLackWaltersExtensivePullbackEquiv X Y A B f).mapYB ⟨y, hy⟩ = b :=
  extractInr_eq h _
@[simp] theorem sumCarboniLackWaltersExtensivePullbackEquiv_symm_apply_inl_false
    (d : CoproductPullbackSplit X Y A B) {x : X} (hx : d.tagX x = false) :
    (sumCarboniLackWaltersExtensivePullbackEquiv X Y A B).symm d (Sum.inl x) =
      Sum.inl (d.mapXA ⟨x, hx⟩) := pbSum_inl_f d hx
@[simp] theorem sumCarboniLackWaltersExtensivePullbackEquiv_symm_apply_inl_true
    (d : CoproductPullbackSplit X Y A B) {x : X} (hx : d.tagX x = true) :
    (sumCarboniLackWaltersExtensivePullbackEquiv X Y A B).symm d (Sum.inl x) =
      Sum.inr (d.mapXB ⟨x, hx⟩) := pbSum_inl_t d hx
@[simp] theorem sumCarboniLackWaltersExtensivePullbackEquiv_symm_apply_inr_false
    (d : CoproductPullbackSplit X Y A B) {y : Y} (hy : d.tagY y = false) :
    (sumCarboniLackWaltersExtensivePullbackEquiv X Y A B).symm d (Sum.inr y) =
      Sum.inl (d.mapYA ⟨y, hy⟩) := pbSum_inr_f d hy
@[simp] theorem sumCarboniLackWaltersExtensivePullbackEquiv_symm_apply_inr_true
    (d : CoproductPullbackSplit X Y A B) {y : Y} (hy : d.tagY y = true) :
    (sumCarboniLackWaltersExtensivePullbackEquiv X Y A B).symm d (Sum.inr y) =
      Sum.inr (d.mapYB ⟨y, hy⟩) := pbSum_inr_t d hy
end PullbackEquivSimp

private theorem sum_map_subtype_inj {X Y : Type u} {P : X → Prop} {Q : Y → Prop}
    {p₁ p₂ : { x : X // P x } ⊕ { y : Y // Q y }}
    (h : Sum.map Subtype.val Subtype.val p₁ = Sum.map Subtype.val Subtype.val p₂) : p₁ = p₂ := by
  rcases p₁ with px | py <;> rcases p₂ with qx | qy <;>
    simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h <;>
    exact congrArg _ (Subtype.ext h)
theorem sumCarboniLackWalters_isPullback_inl {X Y A B : Type u} (f : X ⊕ Y → A ⊕ B) :
    let d := sumCarboniLackWaltersExtensivePullbackEquiv X Y A B f
    CategoryTheory.IsPullback
      (TypeCat.ofHom (Sum.map (Subtype.val : { x : X // d.tagX x = false } → X)
        (Subtype.val : { y : Y // d.tagY y = false } → Y)))
      (TypeCat.ofHom (Sum.elim d.mapXA d.mapYA))
      (TypeCat.ofHom f) (TypeCat.ofHom (Sum.inl : A → A ⊕ B)) := by
  intro d; rw [CategoryTheory.Limits.Types.isPullback_iff]; refine ⟨?_, fun _ _ ⟨h₁, _⟩ =>
    sum_map_subtype_inj h₁, fun z _ hza => ?_⟩
  · ext p; rcases p with px | py
    · change f (Sum.inl px.1) = Sum.inl (d.mapXA px); cases h : f (Sum.inl px.1) with
      | inl _ =>
        exact congrArg Sum.inl
          (sumCarboniLackWaltersExtensivePullbackEquiv_apply_mapXA f px.1 px.2 h).symm
      | inr _ => have hp := px.2; simp [d, h] at hp
    · change f (Sum.inr py.1) = Sum.inl (d.mapYA py); cases h : f (Sum.inr py.1) with
      | inl _ =>
        exact congrArg Sum.inl
          (sumCarboniLackWaltersExtensivePullbackEquiv_apply_mapYA f py.1 py.2 h).symm
      | inr _ => have hp := py.2; simp [d, h] at hp
  · change f z = Sum.inl _ at hza; rcases z with x | y
    · exact ⟨Sum.inl ⟨x, by simp [d, hza]⟩, rfl,
        sumCarboniLackWaltersExtensivePullbackEquiv_apply_mapXA f x _ hza⟩
    · exact ⟨Sum.inr ⟨y, by simp [d, hza]⟩, rfl,
        sumCarboniLackWaltersExtensivePullbackEquiv_apply_mapYA f y _ hza⟩
theorem sumCarboniLackWalters_isPullback_inr {X Y A B : Type u} (f : X ⊕ Y → A ⊕ B) :
    let d := sumCarboniLackWaltersExtensivePullbackEquiv X Y A B f
    CategoryTheory.IsPullback
      (TypeCat.ofHom (Sum.map (Subtype.val : { x : X // d.tagX x = true } → X)
        (Subtype.val : { y : Y // d.tagY y = true } → Y)))
      (TypeCat.ofHom (Sum.elim d.mapXB d.mapYB))
      (TypeCat.ofHom f) (TypeCat.ofHom (Sum.inr : B → A ⊕ B)) := by
  intro d; rw [CategoryTheory.Limits.Types.isPullback_iff]; refine ⟨?_, fun _ _ ⟨h₁, _⟩ =>
    sum_map_subtype_inj h₁, fun z _ hzb => ?_⟩
  · ext p; rcases p with px | py
    · change f (Sum.inl px.1) = Sum.inr (d.mapXB px); cases h : f (Sum.inl px.1) with
      | inr _ =>
        exact congrArg Sum.inr
          (sumCarboniLackWaltersExtensivePullbackEquiv_apply_mapXB f px.1 px.2 h).symm
      | inl _ => have hp := px.2; simp [d, h] at hp
    · change f (Sum.inr py.1) = Sum.inr (d.mapYB py); cases h : f (Sum.inr py.1) with
      | inr _ =>
        exact congrArg Sum.inr
          (sumCarboniLackWaltersExtensivePullbackEquiv_apply_mapYB f py.1 py.2 h).symm
      | inl _ => have hp := py.2; simp [d, h] at hp
  · change f z = Sum.inr _ at hzb; rcases z with x | y
    · exact ⟨Sum.inl ⟨x, by simp [d, hzb]⟩, rfl,
        sumCarboniLackWaltersExtensivePullbackEquiv_apply_mapXB f x _ hzb⟩
    · exact ⟨Sum.inr ⟨y, by simp [d, hzb]⟩, rfl,
        sumCarboniLackWaltersExtensivePullbackEquiv_apply_mapYB f y _ hzb⟩

/-- Partition of a type `X` into its two fibers over `Bool`. -/
def boolFiberSplitEquiv {X : Type u} (tag : X → Bool) :
    X ≃ { x : X // tag x = false } ⊕ { x : X // tag x = true } where
  toFun x := if h : tag x = false then Sum.inl ⟨x, h⟩
    else Sum.inr ⟨x, Bool.eq_true_of_not_eq_false h⟩
  invFun | Sum.inl p => p.1 | Sum.inr p => p.1
  left_inv x := by dsimp; by_cases h : tag x = false <;> simp [h]
  right_inv p := by rcases p with px | px <;> simp [px.2]

section CategoricalExtensive
open CategoryTheory CategoryTheory.Limits
variable {C : Type u} [Category.{v} C] [FinitaryExtensive C]

/-- In a finitary extensive category, a morphism into `A ⨿ B` decomposes its domain as the
coproduct of its pullbacks along `coprod.inl` and `coprod.inr`. -/
noncomputable def extensivePullbackIsColimit {A B Z : C} (f : Z ⟶ A ⨿ B) :
    IsColimit (BinaryCofan.mk (pullback.fst f (coprod.inl : A ⟶ A ⨿ B))
      (pullback.fst f (coprod.inr : B ⟶ A ⨿ B))) :=
  ((BinaryCofan.isVanKampen_iff _).mp (FinitaryExtensive.vanKampen _ (coprodIsCoprod A B))
    (BinaryCofan.mk (pullback.fst f (coprod.inl : A ⟶ A ⨿ B))
      (pullback.fst f (coprod.inr : B ⟶ A ⨿ B)))
    (pullback.snd f (coprod.inl : A ⟶ A ⨿ B)) (pullback.snd f (coprod.inr : B ⟶ A ⨿ B)) f
    (by simp [pullback.condition]) (by simp [pullback.condition])).mpr
    ⟨IsPullback.of_hasPullback f _, IsPullback.of_hasPullback f _⟩ |>.some
theorem extensivePullback_disjoint {A B Z : C} (f : Z ⟶ A ⨿ B) :
    IsPullback (initial.to _) (initial.to _)
      (pullback.fst f (coprod.inl : A ⟶ A ⨿ B)) (pullback.fst f (coprod.inr : B ⟶ A ⨿ B)) :=
  FinitaryExtensive.isPullback_initial_to_binaryCofan (extensivePullbackIsColimit f)
private theorem extensivePullback_isPullback_both {A B : C} (U : Over A) (V : Over B) :
    IsPullback (coprod.inl : U.left ⟶ U.left ⨿ V.left) U.hom
        (coprod.map U.hom V.hom) (coprod.inl : A ⟶ A ⨿ B) ∧
      IsPullback (coprod.inr : V.left ⟶ U.left ⨿ V.left) V.hom
        (coprod.map U.hom V.hom) (coprod.inr : B ⟶ A ⨿ B) :=
  ((BinaryCofan.isVanKampen_iff _).mp (FinitaryExtensive.vanKampen _ (coprodIsCoprod A B))
    (BinaryCofan.mk (coprod.inl : U.left ⟶ U.left ⨿ V.left) coprod.inr)
    U.hom V.hom (coprod.map U.hom V.hom) (by simp) (by simp)).mp ⟨coprodIsCoprod U.left V.left⟩
theorem extensivePullback_isPullback_inl {A B : C} (U : Over A) (V : Over B) :
    IsPullback (coprod.inl : U.left ⟶ U.left ⨿ V.left) U.hom
      (coprod.map U.hom V.hom) (coprod.inl : A ⟶ A ⨿ B) :=
  (extensivePullback_isPullback_both U V).1
theorem extensivePullback_isPullback_inr {A B : C} (U : Over A) (V : Over B) :
    IsPullback (coprod.inr : V.left ⟶ U.left ⨿ V.left) V.hom
      (coprod.map U.hom V.hom) (coprod.inr : B ⟶ A ⨿ B) :=
  (extensivePullback_isPullback_both U V).2

/-- Pullback of `f : X ⨿ Y ⟶ A ⨿ B` along `coprod.inl` is isomorphic to the coproduct of the
pullbacks of `coprod.inl ≫ f` and `coprod.inr ≫ f`. -/
noncomputable def extensivePullbackOfCoprodInlIso {X Y A B : C} (f : X ⨿ Y ⟶ A ⨿ B) :
    pullback (coprod.inl ≫ f) (coprod.inl : A ⟶ A ⨿ B) ⨿
      pullback (coprod.inr ≫ f) (coprod.inl : A ⟶ A ⨿ B) ≅
        pullback f (coprod.inl : A ⟶ A ⨿ B) := by
  let fX := (coprod.inl : X ⟶ X ⨿ Y) ≫ f; let fY := (coprod.inr : Y ⟶ X ⨿ Y) ≫ f
  let PX_A := pullback fX (coprod.inl : A ⟶ A ⨿ B); let PX_B := pullback fX (coprod.inr : B ⟶ A ⨿ B)
  let PY_A := pullback fY (coprod.inl : A ⟶ A ⨿ B); let PY_B := pullback fY (coprod.inr : B ⟶ A ⨿ B)
  let eX := (coprodIsCoprod PX_A PX_B).coconePointUniqueUpToIso (extensivePullbackIsColimit fX)
  let eY := (coprodIsCoprod PY_A PY_B).coconePointUniqueUpToIso (extensivePullbackIsColimit fY)
  have hX_inl_hom : (coprod.inl : PX_A ⟶ PX_A ⨿ PX_B) ≫ eX.hom = pullback.fst fX coprod.inl :=
    (coprodIsCoprod _ _).comp_coconePointUniqueUpToIso_hom _ ⟨WalkingPair.left⟩
  have hX_inr_hom : (coprod.inr : PX_B ⟶ PX_A ⨿ PX_B) ≫ eX.hom = pullback.fst fX coprod.inr :=
    (coprodIsCoprod _ _).comp_coconePointUniqueUpToIso_hom _ ⟨WalkingPair.right⟩
  have hY_inl_hom : (coprod.inl : PY_A ⟶ PY_A ⨿ PY_B) ≫ eY.hom = pullback.fst fY coprod.inl :=
    (coprodIsCoprod _ _).comp_coconePointUniqueUpToIso_hom _ ⟨WalkingPair.left⟩
  have hY_inr_hom : (coprod.inr : PY_B ⟶ PY_A ⨿ PY_B) ≫ eY.hom = pullback.fst fY coprod.inr :=
    (coprodIsCoprod _ _).comp_coconePointUniqueUpToIso_hom _ ⟨WalkingPair.right⟩
  let eXY : (PX_A ⨿ PY_A) ⨿ (PX_B ⨿ PY_B) ≅ X ⨿ Y :=
    { hom := coprod.desc
        (coprod.desc (pullback.fst fX coprod.inl ≫ coprod.inl)
          (pullback.fst fY coprod.inl ≫ coprod.inr))
        (coprod.desc (pullback.fst fX coprod.inr ≫ coprod.inl)
          (pullback.fst fY coprod.inr ≫ coprod.inr))
      inv := coprod.desc
        (eX.inv ≫ coprod.map (coprod.inl : PX_A ⟶ PX_A ⨿ PY_A) (coprod.inl : PX_B ⟶ PX_B ⨿ PY_B))
        (eY.inv ≫ coprod.map (coprod.inr : PY_A ⟶ PX_A ⨿ PY_A) (coprod.inr : PY_B ⟶ PX_B ⨿ PY_B))
      hom_inv_id := by
        apply coprod.hom_ext <;> apply coprod.hom_ext
        · simp [reassoc_of% (Iso.comp_inv_eq eX).mpr hX_inl_hom.symm]
        · simp [reassoc_of% (Iso.comp_inv_eq eY).mpr hY_inl_hom.symm]
        · simp [reassoc_of% (Iso.comp_inv_eq eX).mpr hX_inr_hom.symm]
        · simp [reassoc_of% (Iso.comp_inv_eq eY).mpr hY_inr_hom.symm]
      inv_hom_id := by
        apply coprod.hom_ext <;> simp only [Category.assoc, coprod.inl_desc_assoc,
          coprod.inr_desc_assoc, Category.comp_id] <;> rw [Iso.inv_comp_eq] <;>
          apply coprod.hom_ext <;>
          simp [reassoc_of% hX_inl_hom, reassoc_of% hX_inr_hom,
            reassoc_of% hY_inl_hom, reassoc_of% hY_inr_hom] }
  let inl' : PX_A ⨿ PY_A ⟶ X ⨿ Y := coprod.inl ≫ eXY.hom
  let c' : BinaryCofan (PX_A ⨿ PY_A) (PX_B ⨿ PY_B) := BinaryCofan.mk inl' (coprod.inr ≫ eXY.hom)
  have hc' : IsColimit c' := IsColimit.ofIsoColimit (coprodIsCoprod _ _)
    (BinaryCofan.ext eXY (by simp [inl', c']) (by simp [c']))
  have hpb := ((BinaryCofan.isVanKampen_iff _).mp
    (FinitaryExtensive.vanKampen _ (coprodIsCoprod A B)) c'
    (coprod.desc (pullback.snd fX coprod.inl) (pullback.snd fY coprod.inl))
    (coprod.desc (pullback.snd fX coprod.inr) (pullback.snd fY coprod.inr)) f
    (by apply coprod.hom_ext <;> simp [c', inl', eXY, fX, fY, pullback.condition])
    (by apply coprod.hom_ext <;> simp [c', eXY, fX, fY, pullback.condition])).mp ⟨hc'⟩
  have hpb1 : IsPullback inl' (coprod.desc (pullback.snd fX coprod.inl)
      (pullback.snd fY coprod.inl)) f (coprod.inl : A ⟶ A ⨿ B) := hpb.1
  exact hpb1.isoPullback

@[implicit_reducible]
private noncomputable def extensivePullbackFunctor (A B : C) : Over (A ⨿ B) ⥤ Over A × Over B where
  obj Z := (Over.mk (pullback.snd Z.hom (coprod.inl : A ⟶ A ⨿ B)),
    Over.mk (pullback.snd Z.hom (coprod.inr : B ⟶ A ⨿ B)))
  map {Z₁ _} h :=
    (Over.homMk (pullback.lift (pullback.fst Z₁.hom _ ≫ h.left) (pullback.snd Z₁.hom _)
        (by simp [pullback.condition])) (by simp),
     Over.homMk (pullback.lift (pullback.fst Z₁.hom _ ≫ h.left) (pullback.snd Z₁.hom _)
        (by simp [pullback.condition])) (by simp))
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> apply pullback.hom_ext <;> simp
@[implicit_reducible]
private noncomputable def extensiveCoprodFunctor (A B : C) : Over A × Over B ⥤ Over (A ⨿ B) where
  obj P := Over.mk (coprod.map P.1.hom P.2.hom)
  map {P Q} f := Over.homMk (coprod.map f.1.left f.2.left)
    (by dsimp; rw [coprod.map_map, Over.w f.1, Over.w f.2])
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp
private noncomputable def extensiveUnitIso (A B : C) (Z : Over (A ⨿ B)) :
    Z.left ≅ pullback Z.hom (coprod.inl : A ⟶ A ⨿ B) ⨿
      pullback Z.hom (coprod.inr : B ⟶ A ⨿ B) :=
  (extensivePullbackIsColimit Z.hom).coconePointUniqueUpToIso (colimit.isColimit (pair _ _))
private theorem extensiveUnitIso_inl {A B : C} (Z : Over (A ⨿ B)) :
    pullback.fst Z.hom (coprod.inl : A ⟶ A ⨿ B) ≫ (extensiveUnitIso A B Z).hom = coprod.inl := by
  simpa [extensiveUnitIso] using
    (extensivePullbackIsColimit Z.hom).comp_coconePointUniqueUpToIso_hom
      (colimit.isColimit (pair _ _)) ⟨WalkingPair.left⟩
private theorem extensiveUnitIso_inr {A B : C} (Z : Over (A ⨿ B)) :
    pullback.fst Z.hom (coprod.inr : B ⟶ A ⨿ B) ≫ (extensiveUnitIso A B Z).hom = coprod.inr := by
  simpa [extensiveUnitIso] using
    (extensivePullbackIsColimit Z.hom).comp_coconePointUniqueUpToIso_hom
      (colimit.isColimit (pair _ _)) ⟨WalkingPair.right⟩
private noncomputable def extensiveCounitInv (A B : C) :
    𝟭 (Over A × Over B) ≅ extensiveCoprodFunctor A B ⋙ extensivePullbackFunctor A B :=
  NatIso.ofComponents
    (fun P => CategoryTheory.Iso.prod
      (Over.isoMk (extensivePullback_isPullback_inl P.1 P.2).isoPullback
        (IsPullback.isoPullback_hom_snd _))
      (Over.isoMk (extensivePullback_isPullback_inr P.1 P.2).isoPullback
        (IsPullback.isoPullback_hom_snd _)))
    (fun {P Q} f => by
      dsimp [extensiveCoprodFunctor, extensivePullbackFunctor]; ext <;> apply pullback.hom_ext <;>
        simp [Over.isoMk_hom_left, IsPullback.isoPullback_hom_fst,
          IsPullback.isoPullback_hom_snd, Over.w f.1, Over.w f.2])

/-- General Carboni–Lack–Walters equivalence of slice categories for a binary coproduct in any
finitary extensive category: `Over (A ⨿ B) ≌ Over A × Over B`. -/
noncomputable def extensiveOverProdEquiv (A B : C) : Over (A ⨿ B) ≌ Over A × Over B :=
  CategoryTheory.Equivalence.mk (extensivePullbackFunctor A B) (extensiveCoprodFunctor A B)
    (NatIso.ofComponents
      (fun Z => let e := extensiveUnitIso A B Z; Over.isoMk e (by
        have hZ : e.inv ≫ Z.hom = coprod.map (pullback.snd Z.hom (coprod.inl : A ⟶ A ⨿ B))
            (pullback.snd Z.hom (coprod.inr : B ⟶ A ⨿ B)) := by
          apply coprod.hom_ext
          · rw [coprod.inl_map, reassoc_of% (Iso.comp_inv_eq e).mpr (extensiveUnitIso_inl Z).symm,
              pullback.condition]
          · rw [coprod.inr_map, reassoc_of% (Iso.comp_inv_eq e).mpr (extensiveUnitIso_inr Z).symm,
              pullback.condition]
        exact ((Iso.inv_comp_eq e).mp hZ).symm))
      (fun {Z₁ Z₂} f => by
        have h1 : ((extensiveCoprodFunctor A B).map
            ((extensivePullbackFunctor A B).map f)).left =
            coprod.map ((extensivePullbackFunctor A B).map f).1.left
              ((extensivePullbackFunctor A B).map f).2.left := by simp [extensiveCoprodFunctor]
        ext; apply (extensivePullbackIsColimit Z₁.hom).hom_ext; rintro ⟨⟨⟩⟩ <;>
          dsimp <;> simp only [Over.isoMk_hom_left]
        · rw [h1, reassoc_of% (extensiveUnitIso_inl Z₁), coprod.inl_map,
            reassoc_of% (by simp [extensivePullbackFunctor] :
              pullback.fst Z₁.hom (coprod.inl : A ⟶ A ⨿ B) ≫ f.left =
                ((extensivePullbackFunctor A B).map f).1.left ≫
                  pullback.fst Z₂.hom (coprod.inl : A ⟶ A ⨿ B)),
            extensiveUnitIso_inl Z₂]; rfl
        · rw [h1, reassoc_of% (extensiveUnitIso_inr Z₁), coprod.inr_map,
            reassoc_of% (by simp [extensivePullbackFunctor] :
              pullback.fst Z₁.hom (coprod.inr : B ⟶ A ⨿ B) ≫ f.left =
                ((extensivePullbackFunctor A B).map f).2.left ≫
                  pullback.fst Z₂.hom (coprod.inr : B ⟶ A ⨿ B)),
            extensiveUnitIso_inr Z₂]; rfl))
    (extensiveCounitInv A B).symm
end CategoricalExtensive
end ExtensivePullbacks

/-! ## Section 3: Fiore–Di Cosmo–Balat Exponential Rig Coherence & Huet Zippers -/

section FioreExponentialRig

/-! ### Coherence Identities & Finite Cardinality Laws -/

section FioreCoherence
variable (A : Type u) (B : Type v) (C : Type w) (D : Type u₁)
theorem sumAddAssoc_pentagon :
    ((Equiv.sumAssoc A B C).sumCongr (Equiv.refl D)).trans
      ((Equiv.sumAssoc A (B ⊕ C) D).trans ((Equiv.refl A).sumCongr (Equiv.sumAssoc B C D))) =
      (Equiv.sumAssoc (A ⊕ B) C D).trans (Equiv.sumAssoc A B (C ⊕ D)) := by
  ext x; rcases x with ((a | b) | c) | d <;> rfl
theorem sumAddZero_triangle :
    (Equiv.sumAssoc A PEmpty.{w + 1} B).trans
      ((Equiv.refl A).sumCongr (Equiv.emptySum PEmpty.{w + 1} B)) =
      (Equiv.sumEmpty A PEmpty.{w + 1}).sumCongr (Equiv.refl B) := by
  ext x; rcases x with (a | e) | b <;> first | rfl | exact PEmpty.elim e
theorem sumAddComm_hexagon :
    (Equiv.sumAssoc A B C).trans ((Equiv.sumComm A (B ⊕ C)).trans (Equiv.sumAssoc B C A)) =
      ((Equiv.sumComm A B).sumCongr (Equiv.refl C)).trans
        ((Equiv.sumAssoc B A C).trans ((Equiv.refl B).sumCongr (Equiv.sumComm A C))) := by
  ext x; rcases x with (a | b) | c <;> rfl
theorem prodMulAssoc_pentagon :
    ((Equiv.prodAssoc A B C).prodCongr (Equiv.refl D)).trans
      ((Equiv.prodAssoc A (B × C) D).trans ((Equiv.refl A).prodCongr (Equiv.prodAssoc B C D))) =
      (Equiv.prodAssoc (A × B) C D).trans (Equiv.prodAssoc A B (C × D)) := by ext x <;> rfl
theorem prodMulOne_triangle :
    (Equiv.prodAssoc A PUnit.{w + 1} B).trans ((Equiv.refl A).prodCongr (Equiv.punitProd B)) =
      (Equiv.prodPUnit A).prodCongr (Equiv.refl B) := by ext x <;> rfl
theorem prodMulComm_hexagon :
    (Equiv.prodAssoc A B C).trans ((Equiv.prodComm A (B × C)).trans (Equiv.prodAssoc B C A)) =
      ((Equiv.prodComm A B).prodCongr (Equiv.refl C)).trans
        ((Equiv.prodAssoc B A C).trans ((Equiv.refl B).prodCongr (Equiv.prodComm A C))) := by
  ext x <;> rfl
theorem expAddExp_curry_coherence :
    (Equiv.curry (A ⊕ B) C D).trans (Equiv.sumArrowEquivProdArrow A B (C → D)) =
      ((Equiv.arrowCongr (Equiv.sumProdDistrib A B C) (Equiv.refl D)).trans
        (Equiv.sumArrowEquivProdArrow (A × C) (B × C) D)).trans
        ((Equiv.curry A C D).prodCongr (Equiv.curry B C D)) := by ext f <;> rfl
theorem exp_prodLeftDistribSum_coherence :
    ((Equiv.curry A (B ⊕ C) D).trans
      ((Equiv.arrowCongr (Equiv.refl A) (Equiv.sumArrowEquivProdArrow B C D)).trans
        (Equiv.arrowProdEquivProdArrow A (fun _ => B → D) (fun _ => C → D)))).trans
      ((Equiv.curry A B D).symm.prodCongr (Equiv.curry A C D).symm) =
      (Equiv.arrowCongr (Equiv.prodSumDistrib A B C) (Equiv.refl D)).trans
        (Equiv.sumArrowEquivProdArrow (A × B) (A × C) D) := by ext f <;> rfl
theorem expMulExpCurry_prodMulAssoc :
    (Equiv.curry (A × B) C D).trans (Equiv.curry A B (C → D)) =
      (Equiv.arrowCongr (Equiv.prodAssoc A B C) (Equiv.refl D)).trans
        ((Equiv.curry A (B × C) D).trans
          (Equiv.arrowCongr (Equiv.refl A) (Equiv.curry B C D))) := by ext f; rfl
theorem prodLeftDistribSum_addComm :
    ((Equiv.refl A).prodCongr (Equiv.sumComm B C)).trans (Equiv.prodSumDistrib A C B) =
      (Equiv.prodSumDistrib A B C).trans (Equiv.sumComm (A × B) (A × C)) := by
  ext ⟨a, bc⟩; cases bc <;> rfl
theorem prodLeftDistribSum_comm_rightDistrib :
    Equiv.prodSumDistrib A B C = (Equiv.prodComm A (B ⊕ C)).trans
      ((Equiv.sumProdDistrib B C A).trans
        ((Equiv.prodComm B A).sumCongr (Equiv.prodComm C A))) := by
  ext ⟨a, bc⟩; cases bc <;> rfl
end FioreCoherence

section FiniteCards
variable (A : Type u) (B : Type v) (C : Type w)
theorem card_sumComm [Fintype A] [Fintype B] :
    Fintype.card (A ⊕ B) = Fintype.card B + Fintype.card A := by
  rw [Fintype.card_congr (Equiv.sumComm A B), Fintype.card_sum]
theorem card_prodSumDistrib [Fintype A] [Fintype B] [Fintype C] :
    Fintype.card (A × (B ⊕ C)) =
      Fintype.card A * Fintype.card B + Fintype.card A * Fintype.card C := by
  rw [Fintype.card_congr (Equiv.prodSumDistrib A B C), Fintype.card_sum,
    Fintype.card_prod, Fintype.card_prod]
theorem card_expAddExp [Fintype A] [Fintype B] [Fintype C] [Fintype (A ⊕ B → C)] :
    Fintype.card (A ⊕ B → C) =
      Fintype.card C ^ Fintype.card A * Fintype.card C ^ Fintype.card B := by classical
  rw [Fintype.card_congr (Equiv.sumArrowEquivProdArrow A B C), Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun]
theorem card_expMulBase [Fintype A] [Fintype B] [Fintype C] [Fintype (C → A × B)] :
    Fintype.card (C → A × B) =
      Fintype.card A ^ Fintype.card C * Fintype.card B ^ Fintype.card C := by classical
  rw [Fintype.card_congr (Equiv.arrowProdEquivProdArrow C (fun _ => A) (fun _ => B)),
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fun]
theorem card_expMulExpCurry [Fintype A] [Fintype B] [Fintype C] [Fintype (A × B → C)] :
    Fintype.card (A × B → C) = (Fintype.card C ^ Fintype.card B) ^ Fintype.card A := by classical
  rw [Fintype.card_congr (Equiv.curry A B C), Fintype.card_fun, Fintype.card_fun]
theorem card_expZeroExp [Fintype (PEmpty.{v + 1} → A)] :
    Fintype.card (PEmpty.{v + 1} → A) = 1 := by
  rw [Fintype.card_congr (Equiv.arrowPUnitOfIsEmpty PEmpty.{v + 1} A : _ ≃ PUnit.{1}),
    Fintype.card_unit]
theorem card_expZeroBaseOfNonempty [Nonempty A] [Fintype (A → PEmpty.{v + 1})] :
    Fintype.card (A → PEmpty.{v + 1}) = 0 :=
  @Fintype.card_eq_zero _ _ ⟨fun f => PEmpty.elim (f (Classical.arbitrary A))⟩
end FiniteCards

/-- Canonical Fiore–Di Cosmo–Balat bicartesian-closed exponential rig equivalences and coherence
identities on `Type u`, stated directly over Mathlib's `Equiv.*` family. -/
theorem fioreExponentialRig_typeEquiv_canonical :
    (∀ A B : Type u, Nonempty (A ⊕ B ≃ B ⊕ A)) ∧
    (∀ A B C : Type u, Nonempty ((A ⊕ B) ⊕ C ≃ A ⊕ (B ⊕ C))) ∧
    (∀ A : Type u, Nonempty (A ⊕ PEmpty.{u + 1} ≃ A)) ∧
    (∀ A : Type u, Nonempty (PEmpty.{u + 1} ⊕ A ≃ A)) ∧
    (∀ A B : Type u, Nonempty (A × B ≃ B × A)) ∧
    (∀ A B C : Type u, Nonempty ((A × B) × C ≃ A × (B × C))) ∧
    (∀ A : Type u, Nonempty (A × PUnit.{u + 1} ≃ A)) ∧
    (∀ A : Type u, Nonempty (PUnit.{u + 1} × A ≃ A)) ∧
    (∀ A B C : Type u, Nonempty (A × (B ⊕ C) ≃ (A × B) ⊕ (A × C))) ∧
    (∀ A B C : Type u, Nonempty ((A ⊕ B) × C ≃ (A × C) ⊕ (B × C))) ∧
    (∀ A : Type u, Nonempty (A × PEmpty.{u + 1} ≃ PEmpty.{u + 1})) ∧
    (∀ A : Type u, Nonempty (PEmpty.{u + 1} × A ≃ PEmpty.{u + 1})) ∧
    (∀ A : Type u, Nonempty ((PEmpty.{u + 1} → A) ≃ PUnit.{u + 1})) ∧
    (∀ A : Type u, Nonempty ((PUnit.{u + 1} → A) ≃ A)) ∧
    (∀ A : Type u, Nonempty ((A → PUnit.{u + 1}) ≃ PUnit.{u + 1})) ∧
    (∀ A B C : Type u, Nonempty ((A ⊕ B → C) ≃ (A → C) × (B → C))) ∧
    (∀ A B C : Type u, Nonempty ((C → A × B) ≃ (C → A) × (C → B))) ∧
    (∀ A B C : Type u, Nonempty ((A × B → C) ≃ (A → B → C))) ∧
    (∀ (A : Type u) [Nonempty A], Nonempty ((A → PEmpty.{u + 1}) ≃ PEmpty.{u + 1})) ∧
    (∀ A B C D : Type u,
      ((Equiv.sumAssoc A B C).sumCongr (Equiv.refl D)).trans
        ((Equiv.sumAssoc A (B ⊕ C) D).trans ((Equiv.refl A).sumCongr (Equiv.sumAssoc B C D))) =
        (Equiv.sumAssoc (A ⊕ B) C D).trans (Equiv.sumAssoc A B (C ⊕ D))) ∧
    (∀ A B : Type u,
      (Equiv.sumAssoc A PEmpty.{u + 1} B).trans
        ((Equiv.refl A).sumCongr (Equiv.emptySum PEmpty.{u + 1} B)) =
        (Equiv.sumEmpty A PEmpty.{u + 1}).sumCongr (Equiv.refl B)) ∧
    (∀ A B C : Type u,
      (Equiv.sumAssoc A B C).trans
        ((Equiv.sumComm A (B ⊕ C)).trans (Equiv.sumAssoc B C A)) =
        ((Equiv.sumComm A B).sumCongr (Equiv.refl C)).trans
          ((Equiv.sumAssoc B A C).trans ((Equiv.refl B).sumCongr (Equiv.sumComm A C)))) ∧
    (∀ A B C D : Type u,
      ((Equiv.prodAssoc A B C).prodCongr (Equiv.refl D)).trans
        ((Equiv.prodAssoc A (B × C) D).trans ((Equiv.refl A).prodCongr (Equiv.prodAssoc B C D))) =
        (Equiv.prodAssoc (A × B) C D).trans (Equiv.prodAssoc A B (C × D))) ∧
    (∀ A B : Type u,
      (Equiv.prodAssoc A PUnit.{u + 1} B).trans
        ((Equiv.refl A).prodCongr (Equiv.punitProd B)) =
        (Equiv.prodPUnit A).prodCongr (Equiv.refl B)) ∧
    (∀ A B C : Type u,
      (Equiv.prodAssoc A B C).trans
        ((Equiv.prodComm A (B × C)).trans (Equiv.prodAssoc B C A)) =
        ((Equiv.prodComm A B).prodCongr (Equiv.refl C)).trans
          ((Equiv.prodAssoc B A C).trans ((Equiv.refl B).prodCongr (Equiv.prodComm A C)))) ∧
    (∀ A B C D : Type u,
      (Equiv.curry (A ⊕ B) C D).trans (Equiv.sumArrowEquivProdArrow A B (C → D)) =
        ((Equiv.arrowCongr (Equiv.sumProdDistrib A B C) (Equiv.refl D)).trans
          (Equiv.sumArrowEquivProdArrow (A × C) (B × C) D)).trans
          ((Equiv.curry A C D).prodCongr (Equiv.curry B C D))) ∧
    (∀ A B C D : Type u,
      ((Equiv.curry A (B ⊕ C) D).trans
        ((Equiv.arrowCongr (Equiv.refl A) (Equiv.sumArrowEquivProdArrow B C D)).trans
          (Equiv.arrowProdEquivProdArrow A (fun _ => B → D) (fun _ => C → D)))).trans
        ((Equiv.curry A B D).symm.prodCongr (Equiv.curry A C D).symm) =
        (Equiv.arrowCongr (Equiv.prodSumDistrib A B C) (Equiv.refl D)).trans
          (Equiv.sumArrowEquivProdArrow (A × B) (A × C) D)) ∧
    (∀ A B C : Type u,
      ((Equiv.refl A).prodCongr (Equiv.sumComm B C)).trans (Equiv.prodSumDistrib A C B) =
        (Equiv.prodSumDistrib A B C).trans (Equiv.sumComm (A × B) (A × C))) ∧
    (∀ A B C : Type u,
      Equiv.prodSumDistrib A B C = (Equiv.prodComm A (B ⊕ C)).trans
        ((Equiv.sumProdDistrib B C A).trans
          ((Equiv.prodComm B A).sumCongr (Equiv.prodComm C A)))) :=
  ⟨fun _ _ => ⟨Equiv.sumComm _ _⟩, fun _ _ _ => ⟨Equiv.sumAssoc _ _ _⟩,
   fun _ => ⟨Equiv.sumEmpty _ PEmpty.{u + 1}⟩, fun _ => ⟨Equiv.emptySum PEmpty.{u + 1} _⟩,
   fun _ _ => ⟨Equiv.prodComm _ _⟩, fun _ _ _ => ⟨Equiv.prodAssoc _ _ _⟩,
   fun _ => ⟨Equiv.prodPUnit _⟩, fun _ => ⟨Equiv.punitProd _⟩,
   fun _ _ _ => ⟨Equiv.prodSumDistrib _ _ _⟩, fun _ _ _ => ⟨Equiv.sumProdDistrib _ _ _⟩,
   fun _ => ⟨Equiv.equivOfIsEmpty (_ × PEmpty.{u + 1}) PEmpty.{u + 1}⟩,
   fun _ => ⟨Equiv.equivOfIsEmpty (PEmpty.{u + 1} × _) PEmpty.{u + 1}⟩,
   fun _ => ⟨Equiv.arrowPUnitOfIsEmpty PEmpty.{u + 1} _⟩, fun _ => ⟨Equiv.punitArrowEquiv _⟩,
   fun _ => ⟨Equiv.arrowPUnitEquivPUnit _⟩, fun _ _ _ => ⟨Equiv.sumArrowEquivProdArrow _ _ _⟩,
   fun _ _ _ => ⟨Equiv.arrowProdEquivProdArrow _ (fun _ => _) (fun _ => _)⟩,
   fun _ _ _ => ⟨Equiv.curry _ _ _⟩,
   fun _ _ => ⟨Equiv.equivOfIsEmpty (_ → PEmpty.{u + 1}) PEmpty.{u + 1}⟩,
   sumAddAssoc_pentagon, sumAddZero_triangle, sumAddComm_hexagon, prodMulAssoc_pentagon,
   prodMulOne_triangle, prodMulComm_hexagon, expAddExp_curry_coherence,
   exp_prodLeftDistribSum_coherence, prodLeftDistribSum_addComm,
   prodLeftDistribSum_comm_rightDistrib⟩

/-! ### Syntactic Exponential Rig Expressions & Soundness -/

/-- Free exponential-rig terms over variables `V`. -/
inductive RigExpr (V : Type u) : Type u
  | zero | one | var (v : V)
  | add (e₁ e₂ : RigExpr V) | mul (e₁ e₂ : RigExpr V) | exp (base exponent : RigExpr V)

/-- Semantic evaluation of `RigExpr V` into `Type v` under assignment `env`. -/
@[expose] def RigExpr.eval {V : Type u} (env : V → Type v) : RigExpr V → Type v
  | .zero => PEmpty.{v + 1} | .one => PUnit.{v + 1} | .var v => env v
  | .add e₁ e₂ => e₁.eval env ⊕ e₂.eval env
  | .mul e₁ e₂ => e₁.eval env × e₂.eval env | .exp b e => e.eval env → b.eval env

section RigEvalSimp
variable {V : Type u} (env : V → Type v)
@[simp] theorem RigExpr.eval_zero : (RigExpr.zero : RigExpr V).eval env = PEmpty.{v + 1} := rfl
@[simp] theorem RigExpr.eval_one : (RigExpr.one : RigExpr V).eval env = PUnit.{v + 1} := rfl
@[simp] theorem RigExpr.eval_var (v : V) : (RigExpr.var v).eval env = env v := rfl
@[simp] theorem RigExpr.eval_add (e₁ e₂ : RigExpr V) :
    (e₁.add e₂).eval env = (e₁.eval env ⊕ e₂.eval env) := rfl
@[simp] theorem RigExpr.eval_mul (e₁ e₂ : RigExpr V) :
    (e₁.mul e₂).eval env = (e₁.eval env × e₂.eval env) := rfl
@[simp] theorem RigExpr.eval_exp (b e : RigExpr V) :
    (b.exp e).eval env = (e.eval env → b.eval env) := rfl
end RigEvalSimp

/-- Equational congruence for exponential-rig terms (excluding `0 ^ X = 0` for arbitrary `X`). -/
inductive RigEquiv {V : Type u} : RigExpr V → RigExpr V → Prop
  | refl (e : RigExpr V) : RigEquiv e e
  | symm {e₁ e₂ : RigExpr V} : RigEquiv e₁ e₂ → RigEquiv e₂ e₁
  | trans {e₁ e₂ e₃ : RigExpr V} : RigEquiv e₁ e₂ → RigEquiv e₂ e₃ → RigEquiv e₁ e₃
  | addCongr {e₁ e₁' e₂ e₂' : RigExpr V} :
      RigEquiv e₁ e₁' → RigEquiv e₂ e₂' → RigEquiv (e₁.add e₂) (e₁'.add e₂')
  | mulCongr {e₁ e₁' e₂ e₂' : RigExpr V} :
      RigEquiv e₁ e₁' → RigEquiv e₂ e₂' → RigEquiv (e₁.mul e₂) (e₁'.mul e₂')
  | expCongr {b₁ b₂ e₁ e₂ : RigExpr V} :
      RigEquiv b₁ b₂ → RigEquiv e₁ e₂ → RigEquiv (b₁.exp e₁) (b₂.exp e₂)
  | addComm (e₁ e₂ : RigExpr V) : RigEquiv (e₁.add e₂) (e₂.add e₁)
  | addAssoc (e₁ e₂ e₃ : RigExpr V) : RigEquiv ((e₁.add e₂).add e₃) (e₁.add (e₂.add e₃))
  | addZero (e : RigExpr V) : RigEquiv (e.add .zero) e
  | zeroAdd (e : RigExpr V) : RigEquiv (RigExpr.zero.add e) e
  | mulComm (e₁ e₂ : RigExpr V) : RigEquiv (e₁.mul e₂) (e₂.mul e₁)
  | mulAssoc (e₁ e₂ e₃ : RigExpr V) : RigEquiv ((e₁.mul e₂).mul e₃) (e₁.mul (e₂.mul e₃))
  | mulOne (e : RigExpr V) : RigEquiv (e.mul .one) e
  | oneMul (e : RigExpr V) : RigEquiv (RigExpr.one.mul e) e
  | leftDistrib (e₁ e₂ e₃ : RigExpr V) :
      RigEquiv (e₁.mul (e₂.add e₃)) ((e₁.mul e₂).add (e₁.mul e₃))
  | rightDistrib (e₁ e₂ e₃ : RigExpr V) :
      RigEquiv ((e₁.add e₂).mul e₃) ((e₁.mul e₃).add (e₂.mul e₃))
  | mulZero (e : RigExpr V) : RigEquiv (e.mul .zero) .zero
  | zeroMul (e : RigExpr V) : RigEquiv (RigExpr.zero.mul e) .zero
  | expZero (b : RigExpr V) : RigEquiv (b.exp .zero) .one
  | expOne (b : RigExpr V) : RigEquiv (b.exp .one) b
  | oneExp (e : RigExpr V) : RigEquiv (RigExpr.one.exp e) .one
  | expAdd (b e₁ e₂ : RigExpr V) : RigEquiv (b.exp (e₁.add e₂)) ((b.exp e₁).mul (b.exp e₂))
  | mulExp (b₁ b₂ e : RigExpr V) : RigEquiv ((b₁.mul b₂).exp e) ((b₁.exp e).mul (b₂.exp e))
  | expMul (b e₁ e₂ : RigExpr V) : RigEquiv (b.exp (e₁.mul e₂)) ((b.exp e₂).exp e₁)
theorem RigEquiv.sound {V : Type u} {e₁ e₂ : RigExpr V} (h : RigEquiv e₁ e₂)
    (env : V → Type v) : Nonempty (e₁.eval env ≃ e₂.eval env) := by
  induction h with
  | refl _ => exact ⟨Equiv.refl _⟩
  | symm _ ih => exact ⟨ih.some.symm⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.some.trans ih₂.some⟩
  | addCongr _ _ ih₁ ih₂ => exact ⟨ih₁.some.sumCongr ih₂.some⟩
  | mulCongr _ _ ih₁ ih₂ => exact ⟨ih₁.some.prodCongr ih₂.some⟩
  | expCongr _ _ ihb ihe => exact ⟨Equiv.arrowCongr ihe.some ihb.some⟩
  | addComm _ _ => exact ⟨Equiv.sumComm _ _⟩
  | addAssoc _ _ _ => exact ⟨Equiv.sumAssoc _ _ _⟩
  | addZero _ => exact ⟨Equiv.sumEmpty _ PEmpty.{v + 1}⟩
  | zeroAdd _ => exact ⟨Equiv.emptySum PEmpty.{v + 1} _⟩
  | mulComm _ _ => exact ⟨Equiv.prodComm _ _⟩
  | mulAssoc _ _ _ => exact ⟨Equiv.prodAssoc _ _ _⟩
  | mulOne _ => exact ⟨Equiv.prodPUnit _⟩
  | oneMul _ => exact ⟨Equiv.punitProd _⟩
  | leftDistrib _ _ _ => exact ⟨Equiv.prodSumDistrib _ _ _⟩
  | rightDistrib _ _ _ => exact ⟨Equiv.sumProdDistrib _ _ _⟩
  | mulZero _ => exact ⟨Equiv.equivOfIsEmpty (_ × PEmpty.{v + 1}) PEmpty.{v + 1}⟩
  | zeroMul _ => exact ⟨Equiv.equivOfIsEmpty (PEmpty.{v + 1} × _) PEmpty.{v + 1}⟩
  | expZero _ => exact ⟨Equiv.arrowPUnitOfIsEmpty PEmpty.{v + 1} _⟩
  | expOne _ => exact ⟨Equiv.punitArrowEquiv _⟩
  | oneExp _ => exact ⟨Equiv.arrowPUnitEquivPUnit _⟩
  | expAdd _ _ _ => exact ⟨Equiv.sumArrowEquivProdArrow _ _ _⟩
  | mulExp _ _ _ => exact ⟨Equiv.arrowProdEquivProdArrow _ (fun _ => _) (fun _ => _)⟩
  | expMul _ _ _ => exact ⟨Equiv.curry _ _ _⟩
theorem RigEquiv.card_eq {V : Type u} {e₁ e₂ : RigExpr V} (h : RigEquiv e₁ e₂)
    (env : V → Type v) [Fintype (e₁.eval env)] [Fintype (e₂.eval env)] :
    Fintype.card (e₁.eval env) = Fintype.card (e₂.eval env) :=
  Fintype.card_congr (h.sound env).some

/-! ### Huet One-Hole Derivatives & Zipper Equivalence -/

/-- Univariate polynomial functor syntax with constant parameters indexed by `C`. -/
inductive PolyExpr (C : Type u) : Type u
  | zero | one | var | const (c : C) | sum (F G : PolyExpr C) | prod (F G : PolyExpr C)
/-- Interpretation of a `PolyExpr C` at variable type `X` and constant family `env`. -/
@[expose] def PolyExpr.eval {C : Type u} (env : C → Type v) (X : Type v) : PolyExpr C → Type v
  | .zero => PEmpty.{v + 1} | .one => PUnit.{v + 1} | .var => X | .const c => env c
  | .sum F G => F.eval env X ⊕ G.eval env X | .prod F G => F.eval env X × G.eval env X
section PolyEvalSimp
variable {C : Type u} (env : C → Type v) (X : Type v)
@[simp] theorem PolyExpr.eval_zero : (PolyExpr.zero : PolyExpr C).eval env X = PEmpty.{v + 1} := rfl
@[simp] theorem PolyExpr.eval_one : (PolyExpr.one : PolyExpr C).eval env X = PUnit.{v + 1} := rfl
@[simp] theorem PolyExpr.eval_var : (PolyExpr.var : PolyExpr C).eval env X = X := rfl
@[simp] theorem PolyExpr.eval_const (c : C) : (PolyExpr.const c).eval env X = env c := rfl
@[simp] theorem PolyExpr.eval_sum (F G : PolyExpr C) :
    (F.sum G).eval env X = (F.eval env X ⊕ G.eval env X) := rfl
@[simp] theorem PolyExpr.eval_prod (F G : PolyExpr C) :
    (F.prod G).eval env X = (F.eval env X × G.eval env X) := rfl
end PolyEvalSimp
/-- Formal Huet one-hole derivative of a polynomial functor `PolyExpr C`. -/
@[expose] def PolyExpr.deriv {C : Type u} : PolyExpr C → PolyExpr C
  | .zero => .zero | .one => .zero | .var => .one | .const _ => .zero
  | .sum F G => .sum F.deriv G.deriv | .prod F G => .sum (.prod F.deriv G) (.prod F G.deriv)
@[simp] theorem PolyExpr.deriv_zero {C : Type u} : (PolyExpr.zero : PolyExpr C).deriv = .zero := rfl
@[simp] theorem PolyExpr.deriv_one {C : Type u} : (PolyExpr.one : PolyExpr C).deriv = .zero := rfl
@[simp] theorem PolyExpr.deriv_var {C : Type u} : (PolyExpr.var : PolyExpr C).deriv = .one := rfl
@[simp] theorem PolyExpr.deriv_const {C : Type u} (c : C) : (PolyExpr.const c).deriv = .zero := rfl
@[simp] theorem PolyExpr.deriv_sum {C : Type u} (F G : PolyExpr C) :
    (F.sum G).deriv = F.deriv.sum G.deriv := rfl
@[simp] theorem PolyExpr.deriv_prod {C : Type u} (F G : PolyExpr C) :
    (F.prod G).deriv = (F.deriv.prod G).sum (F.prod G.deriv) := rfl
/-- Evaluation of `PolyExpr C` with a single distinguished variable occurrence highlighted. -/
@[expose] def PolyExpr.Marked {C : Type u} (env : C → Type v) (X : Type v) : PolyExpr C → Type v
  | .zero => PEmpty.{v + 1} | .one => PEmpty.{v + 1} | .var => X | .const _ => PEmpty.{v + 1}
  | .sum F G => F.Marked env X ⊕ G.Marked env X
  | .prod F G => (F.Marked env X × G.eval env X) ⊕ (F.eval env X × G.Marked env X)
section PolyMarkedSimp
variable {C : Type u} (env : C → Type v) (X : Type v)
@[simp] theorem PolyExpr.Marked_zero :
    (PolyExpr.zero : PolyExpr C).Marked env X = PEmpty.{v + 1} := rfl
@[simp] theorem PolyExpr.Marked_one : (PolyExpr.one : PolyExpr C).Marked env X = PEmpty.{v + 1} :=
  rfl
@[simp] theorem PolyExpr.Marked_var : (PolyExpr.var : PolyExpr C).Marked env X = X := rfl
@[simp] theorem PolyExpr.Marked_const (c : C) :
    (PolyExpr.const c).Marked env X = PEmpty.{v + 1} := rfl
@[simp] theorem PolyExpr.Marked_sum (F G : PolyExpr C) :
    (F.sum G).Marked env X = (F.Marked env X ⊕ G.Marked env X) := rfl
@[simp] theorem PolyExpr.Marked_prod (F G : PolyExpr C) : (F.prod G).Marked env X =
    ((F.Marked env X × G.eval env X) ⊕ (F.eval env X × G.Marked env X)) := rfl
end PolyMarkedSimp
/-- Erase the distinguished hole marker to recover a value of `F.eval env X`. -/
def PolyExpr.plugMarked {C : Type u} (env : C → Type v) (X : Type v) :
    (F : PolyExpr C) → F.Marked env X → F.eval env X
  | .zero, e => PEmpty.elim e | .one, e => PEmpty.elim e | .var, x => x
  | .const _, e => PEmpty.elim e
  | .sum F _, Sum.inl m => Sum.inl (F.plugMarked env X m)
  | .sum _ G, Sum.inr m => Sum.inr (G.plugMarked env X m)
  | .prod F _, Sum.inl (mf, g) => (F.plugMarked env X mf, g)
  | .prod _ G, Sum.inr (f, mg) => (f, G.plugMarked env X mg)
/-- Plug a value of `X` into the one-hole context `F.deriv.eval env X`. -/
def PolyExpr.plug {C : Type u} (env : C → Type v) (X : Type v) :
    (F : PolyExpr C) → (F.deriv).eval env X × X → F.eval env X
  | .zero, (e, _) => PEmpty.elim e | .one, (e, _) => PEmpty.elim e | .var, (_, x) => x
  | .const _, (e, _) => PEmpty.elim e
  | .sum F _, (Sum.inl df, x) => Sum.inl (F.plug env X (df, x))
  | .sum _ G, (Sum.inr dg, x) => Sum.inr (G.plug env X (dg, x))
  | .prod F _, (Sum.inl (df, g), x) => (F.plug env X (df, x), g)
  | .prod _ G, (Sum.inr (f, dg), x) => (f, G.plug env X (dg, x))
private def prodSwapRight (A : Type u) (B : Type v) (C : Type w) : (A × B) × C ≃ (A × C) × B :=
  ⟨fun p => ((p.1.1, p.2), p.1.2), fun p => ((p.1.1, p.2), p.1.2), fun _ => rfl, fun _ => rfl⟩
@[simp] private theorem prodSwapRight_apply (A : Type u) (B : Type v) (C : Type w)
    (p : (A × B) × C) : prodSwapRight A B C p = ((p.1.1, p.2), p.1.2) := rfl
/-- Huet's canonical equivalence `(F.deriv).eval env X × X ≃ F.Marked env X`. -/
def PolyExpr.zipperEquivMarked {C : Type u} (env : C → Type v) (X : Type v) :
    (F : PolyExpr C) → (F.deriv).eval env X × X ≃ F.Marked env X
  | .zero | .one | .const _ => Equiv.equivOfIsEmpty (PEmpty.{v + 1} × X) PEmpty.{v + 1}
  | .var => Equiv.punitProd X
  | .sum F G => (Equiv.sumProdDistrib (F.deriv.eval env X) (G.deriv.eval env X) X).trans
      ((F.zipperEquivMarked env X).sumCongr (G.zipperEquivMarked env X))
  | .prod F G => (Equiv.sumProdDistrib (F.deriv.eval env X × G.eval env X)
      (F.eval env X × G.deriv.eval env X) X).trans
      (Equiv.sumCongr
        ((prodSwapRight (F.deriv.eval env X) (G.eval env X) X).trans
          ((F.zipperEquivMarked env X).prodCongr (Equiv.refl (G.eval env X))))
        ((Equiv.prodAssoc (F.eval env X) (G.deriv.eval env X) X).trans
          ((Equiv.refl (F.eval env X)).prodCongr (G.zipperEquivMarked env X))))
theorem PolyExpr.plug_eq_plugMarked {C : Type u} (env : C → Type v) (X : Type v)
    (F : PolyExpr C) (p : (F.deriv).eval env X × X) :
    F.plug env X p = F.plugMarked env X (F.zipperEquivMarked env X p) := by
  induction F with
  | zero => exact PEmpty.elim p.1 | one => exact PEmpty.elim p.1 | var => rfl
  | const _ => exact PEmpty.elim p.1
  | sum _ _ ihF ihG => rcases p with ⟨df | dg, x⟩ <;>
      first | exact congrArg Sum.inl (ihF (df, x)) | exact congrArg Sum.inr (ihG (dg, x))
  | prod _ _ ihF ihG => rcases p with ⟨⟨df, g⟩ | ⟨f, dg⟩, x⟩ <;>
      first | exact Prod.ext (ihF (df, x)) rfl | exact Prod.ext rfl (ihG (dg, x))
/-- Sum rule equivalence for polynomial functor derivatives. -/
def PolyExpr.derivSumEquiv {C : Type u} (F G : PolyExpr C) (env : C → Type v) (X : Type v) :
    (F.sum G).deriv.eval env X ≃ F.deriv.eval env X ⊕ G.deriv.eval env X := Equiv.refl _
/-- Leibniz product rule equivalence for polynomial functor derivatives. -/
def PolyExpr.derivProdEquiv {C : Type u} (F G : PolyExpr C) (env : C → Type v) (X : Type v) :
    (F.prod G).deriv.eval env X ≃
      (F.deriv.eval env X × G.eval env X) ⊕ (F.eval env X × G.deriv.eval env X) := Equiv.refl _
end FioreExponentialRig

/-! ## Section 4: Positive & Negative Non-Vacuity Witnesses -/

section Witnesses
theorem witness_prismInr_lawful : LawfulPrism (Prism.inr : Prism (ℕ ⊕ Bool) Bool) := LawfulPrism.inr
theorem witness_prismComp_lawful :
    LawfulPrism ((Prism.inr : Prism (ℕ ⊕ (String ⊕ Bool)) (String ⊕ Bool)).comp
      (Prism.inr : Prism (String ⊕ Bool) Bool)) := LawfulPrism.comp LawfulPrism.inr LawfulPrism.inr
theorem witness_constantResidual_natBool :
    Sum.inl 42 ∈ (lawfulPrismEquivConstantResidualSplit (ℕ ⊕ Bool) Bool
      ⟨Prism.inr, LawfulPrism.inr⟩).inResidual := by simp
theorem witness_prismEquivConcretePrism_inr :
    (prismEquivConcretePrism (ℕ ⊕ Bool) Bool Prism.inr).build true = (Sum.inr true : ℕ ⊕ Bool) ∧
      (prismEquivConcretePrism (ℕ ⊕ Bool) Bool Prism.inr).matchHom (Sum.inl 42) =
        (CategoryTheory.Limits.coprod.inl : (ℕ ⊕ Bool) ⟶ (ℕ ⊕ Bool) ⨿ Bool) (Sum.inl 42) :=
  ⟨rfl, prismEquivConcretePrism_apply_matchHom_of_inl Prism.inr (Prism.inr_matchSum_inl 42)⟩
theorem witness_lawfulPrismEquivLawfulPrismOptic_inr :
    let q := lawfulPrismEquivLawfulPrismOptic (ℕ ⊕ Bool) Bool ⟨Prism.inr, LawfulPrism.inr⟩
    q.1.review true = (Sum.inr true : ℕ ⊕ Bool) ∧ q.1.preview (Sum.inl 42) = none ∧
      q.1.preview (Sum.inr false) = some false ∧
      ((lawfulPrismEquivLawfulPrismOptic (ℕ ⊕ Bool) Bool).symm q).1.matchSum (Sum.inl 42) =
        Sum.inl (Sum.inl 42) := by intro q; simp [q]
/-- Sample morphism `Bool ⊕ Fin 2 → ℕ ⊕ String` witnessing extensive pullback splitting. -/
def witnessMapBoolFin2 : Bool ⊕ Fin 2 → ℕ ⊕ String
  | Sum.inl false => Sum.inl 0 | Sum.inl true => Sum.inr "t"
  | Sum.inr 0 => Sum.inr "z" | Sum.inr 1 => Sum.inl 7
theorem witness_extensivePullback_boolFin2 :
    let d := sumCarboniLackWaltersExtensivePullbackEquiv Bool (Fin 2) ℕ String witnessMapBoolFin2
    ∃ (hxf : d.tagX false = false) (hxt : d.tagX true = true)
      (hyt : d.tagY 0 = true) (hyf : d.tagY 1 = false),
      d.mapXA ⟨false, hxf⟩ = 0 ∧ d.mapXB ⟨true, hxt⟩ = "t" ∧
        d.mapYA ⟨1, hyf⟩ = 7 ∧ d.mapYB ⟨0, hyt⟩ = "z" ∧
        (sumCarboniLackWaltersExtensivePullbackEquiv Bool (Fin 2) ℕ String).symm d =
          witnessMapBoolFin2 := by
  intro d; exact ⟨rfl, rfl, rfl, rfl,
    sumCarboniLackWaltersExtensivePullbackEquiv_apply_mapXA _ false _ rfl,
    sumCarboniLackWaltersExtensivePullbackEquiv_apply_mapXB _ true _ rfl,
    sumCarboniLackWaltersExtensivePullbackEquiv_apply_mapYA _ 1 _ rfl,
    sumCarboniLackWaltersExtensivePullbackEquiv_apply_mapYB witnessMapBoolFin2 0 _ rfl,
    (sumCarboniLackWaltersExtensivePullbackEquiv Bool (Fin 2) ℕ String).left_inv _⟩
theorem witness_extensiveOverProdEquiv_type :
    Nonempty (CategoryTheory.Over
      (CategoryTheory.Limits.coprod (ULift.{u} Bool) (ULift.{u} (Fin 2))) ≌
        CategoryTheory.Over (ULift.{u} Bool) × CategoryTheory.Over (ULift.{u} (Fin 2))) :=
  ⟨extensiveOverProdEquiv _ _⟩
theorem witness_fioreRig_finiteCards :
    Nonempty ((Bool ⊕ PUnit.{1} → Fin 3) ≃ Fin (3 ^ 2 * 3 ^ 1)) ∧
      Nonempty ((Fin 2 → Bool × Fin 3) ≃ Fin (2 ^ 2 * 3 ^ 2)) ∧
      Nonempty (Bool × (PUnit.{1} ⊕ Fin 2) ≃ (Bool × PUnit.{1}) ⊕ (Bool × Fin 2)) :=
  ⟨⟨Fintype.equivFinOfCardEq (by rw [card_expAddExp Bool PUnit.{1} (Fin 3)]; simp)⟩,
   ⟨Fintype.equivFinOfCardEq (by rw [card_expMulBase Bool (Fin 3) (Fin 2)]; simp)⟩,
   ⟨Equiv.prodSumDistrib Bool PUnit.{1} (Fin 2)⟩⟩
theorem witness_rigEquiv_dist :
    RigEquiv ((RigExpr.var (0 : Fin 2)).exp ((RigExpr.var 1).add .one))
      (((RigExpr.var (0 : Fin 2)).exp (RigExpr.var 1)).mul (RigExpr.var 0)) :=
  RigEquiv.trans (RigEquiv.expAdd (RigExpr.var 0) (RigExpr.var 1) .one)
    (RigEquiv.mulCongr (RigEquiv.refl _) (RigEquiv.expOne (RigExpr.var 0)))
/-- One-hole derivative of binary-tree functor `1 + X × X` simplifies to `X ⊕ X`. -/
def witnessBinaryTreeDerivEquiv (X : Type v) :
    ((PolyExpr.sum .one (.prod .var .var)).deriv).eval PEmpty.elim X ≃ X ⊕ X :=
  (Equiv.emptySum PEmpty.{v + 1} ((PUnit.{v + 1} × X) ⊕ (X × PUnit.{v + 1}))).trans
    ((Equiv.punitProd X).sumCongr (Equiv.prodPUnit X))
theorem witness_binaryTree_plug_both (X : Type v) (x y : X) :
    (PolyExpr.sum .one (.prod .var .var)).plug PEmpty.elim X
        (Sum.inr (Sum.inl (PUnit.unit, y)), x) = Sum.inr (x, y) ∧
      (PolyExpr.sum .one (.prod .var .var)).plug PEmpty.elim X
        (Sum.inr (Sum.inr (x, PUnit.unit)), y) = Sum.inr (x, y) := ⟨rfl, rfl⟩
/-- Prism violating `match_build` while satisfying `build_match` and `match_inl`. -/
def prismFailMatchBuild : Prism Bool Bool :=
  ⟨fun b => if b then Sum.inr true else Sum.inl false, _root_.id⟩
theorem witness_prism_not_match_build : ¬ LawfulPrism prismFailMatchBuild ∧
    (∀ s a, prismFailMatchBuild.matchSum s = Sum.inr a → prismFailMatchBuild.build a = s) ∧
    (∀ s s', prismFailMatchBuild.matchSum s = Sum.inl s' → s' = s) :=
  ⟨fun h => by have hm := h.match_build false; simp [prismFailMatchBuild] at hm,
   fun s a h => by cases s <;> simp [prismFailMatchBuild] at h; subst a; rfl,
   fun s s' h => by cases s <;> simp only [prismFailMatchBuild, Bool.false_eq_true, ↓reduceIte,
     Sum.inl.injEq, reduceCtorEq] at h; exact h.symm⟩
/-- Prism violating `build_match` while satisfying `match_build` and `match_inl`. -/
def prismFailBuildMatch : Prism (Fin 3) PUnit :=
  ⟨fun | 0 => Sum.inl 0 | 1 => Sum.inr PUnit.unit | 2 => Sum.inr PUnit.unit, fun _ => 1⟩
theorem witness_prism_not_build_match : ¬ LawfulPrism prismFailBuildMatch ∧
    (∀ a, prismFailBuildMatch.matchSum (prismFailBuildMatch.build a) = Sum.inr a) ∧
    (∀ s s', prismFailBuildMatch.matchSum s = Sum.inl s' → s' = s) :=
  ⟨fun h => by have hb := h.build_match 2 .unit rfl; simp [prismFailBuildMatch] at hb,
   fun a => by cases a; dsimp [prismFailBuildMatch],
   fun s s' hs => by fin_cases s <;> simp [prismFailBuildMatch] at hs; exact hs.symm⟩
/-- Prism violating `match_inl` while satisfying `match_build` and `build_match`. -/
def prismFailMatchInl : Prism (Fin 3) PUnit :=
  ⟨fun | 0 => Sum.inl 1 | 1 => Sum.inl 1 | 2 => Sum.inr PUnit.unit, fun _ => 2⟩
theorem witness_prism_not_match_inl : ¬ LawfulPrism prismFailMatchInl ∧
    (∀ a, prismFailMatchInl.matchSum (prismFailMatchInl.build a) = Sum.inr a) ∧
    (∀ s a, prismFailMatchInl.matchSum s = Sum.inr a → prismFailMatchInl.build a = s) :=
  ⟨fun h => by have hi := h.match_inl 0 1 (by dsimp [prismFailMatchInl]); norm_num at hi,
   fun a => by cases a; dsimp [prismFailMatchInl],
   fun s a hs => by fin_cases s <;> simp [prismFailMatchInl] at hs; rfl⟩
theorem witness_sum_not_equiv_prod : ¬ Nonempty (Bool ⊕ PUnit ≃ Bool × PUnit) := fun ⟨e⟩ => by
  have hcard := Fintype.card_congr e; norm_num at hcard
theorem witness_zeroExpOne_not_equiv_zeroExpZero :
    ¬ Nonempty ((PUnit → PEmpty) ≃ (PEmpty → PEmpty)) := fun ⟨e⟩ =>
  PEmpty.elim (e.symm PEmpty.elim PUnit.unit)
theorem witness_polyOne_marked_empty (X : Type v) :
    ¬ Nonempty (PolyExpr.one.Marked (PEmpty.elim : PEmpty → Type v) X) := fun ⟨m⟩ => PEmpty.elim m
end Witnesses
end Data.ProdSumCountableBiject
end
