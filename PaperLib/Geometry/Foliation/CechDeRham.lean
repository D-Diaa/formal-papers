/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.DifferentialGraded.Commutative
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.CategoryTheory.Category.Preorder
public import TauCeti.LinearAlgebra.ExteriorAlgebra.IntegerGrading

import PaperLib.Algebra.TransposedPoisson.Graded
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv

/-!
# Crainic–Moerdijk Čech–de Rham Bicomplex and Algebraic Godbillon–Vey Classes

Formalizes the Crainic–Moerdijk Čech–de Rham bigraded DGA over arbitrary categories, the degree-`3`
CDGA Godbillon–Vey class with gauge/scaling invariance, and explicit `𝔰𝔩₂(ℚ)` and `Fin 2` witnesses.

## Main declarations
- `TauCeti.Manifold.NerveChain`, `TauCeti.Manifold.CechCochain`, `TauCeti.Manifold.IsBideg`,
  `TauCeti.Manifold.cechFace`, `TauCeti.Manifold.cechHorizDiff`, `TauCeti.Manifold.cechVertDiff`,
  `TauCeti.Manifold.cechCup`, `TauCeti.Manifold.cechHorizDiff_comp_eq_zero`,
  `TauCeti.Manifold.cechVertDiff_comp_eq_zero`, `TauCeti.Manifold.cechCup_assoc`,
  `TauCeti.Manifold.cechHorizDiff_cechVertDiff_anticomm`,
  `TauCeti.Manifold.cechVertDiff_cechCup`, `TauCeti.Manifold.cechHorizDiff_cechCup`.
- `TauCeti.Manifold.cdgaGodbillonVeyClass`, `TauCeti.Manifold.cdga_godbillonVey_gauge_coboundary`,
  `TauCeti.Manifold.cdgaGodbillonVeyClass_gauge_invariant`,
  `TauCeti.Manifold.cdga_godbillonVey_scale_coboundary`,
  `TauCeti.Manifold.cdgaGodbillonVeyClass_scale_invariant`.
- `TauCeti.Manifold.sl2CEGrading`, `TauCeti.Manifold.sl2CEDiff`,
  `TauCeti.Manifold.isCommDGAlgebra_sl2CE`, `TauCeti.Manifold.sl2CEDiff_eq_zero_on_deg2`,
  `TauCeti.Manifold.sl2CE_godbillonVeyClass_ne_zero`,
  `TauCeti.Manifold.sl2CE_zero_godbillonVeyClass_eq_zero`,
  `TauCeti.Manifold.finTwo_sl2CE_bicomplex_witness`.
-/

@[expose] public section
open CategoryTheory
open scoped DirectSum
namespace TauCeti.Manifold
/-! ### 1. Crainic–Moerdijk nerve chains and Čech–de Rham bigraded differential algebra -/
section NerveChain
universe u v
/-- A composable chain `x₀ ⟶ x₁ ⟶ ⋯ ⟶ xₖ` of `k` morphisms in a category `T` from `x` to `z`. -/
inductive NerveChain (T : Type u) [Category.{v} T] : ℕ → T → T → Type (max u v)
  | nil (x : T) : NerveChain T 0 x x
  | cons {k : ℕ} {x y z : T} (h : x ⟶ y) (tail : NerveChain T k y z) : NerveChain T (k + 1) x z
namespace NerveChain
variable {T : Type u} [Category.{v} T]
/-- Reindex the length of a `NerveChain` along an equality of natural numbers. -/
def cast {k₁ k₂ : ℕ} (h : k₁ = k₂) {x z : T} (σ : NerveChain T k₁ x z) : NerveChain T k₂ x z :=
  h ▸ σ

theorem cast_def {k₁ k₂ : ℕ} (h : k₁ = k₂) {x z : T} (σ : NerveChain T k₁ x z) :
    σ.cast h = (h ▸ σ) := rfl

@[simp, grind =] theorem cast_rfl {k : ℕ} {x z : T} (σ : NerveChain T k x z) : σ.cast rfl = σ := rfl

@[simp, grind =] theorem cast_cast {k₁ k₂ k₃ : ℕ} (h₁ : k₁ = k₂) (h₂ : k₂ = k₃) {x z : T}
    (σ : NerveChain T k₁ x z) : (σ.cast h₁).cast h₂ = σ.cast (h₁.trans h₂) := by subst h₁ h₂; rfl

/-- The composite morphism `x ⟶ z` obtained by composing all arrows in a `NerveChain`. -/
def totalMorph : ∀ {k : ℕ} {x z : T}, NerveChain T k x z → (x ⟶ z)
  | 0, x, _, .nil _ => 𝟙 x | _ + 1, _, _, .cons h tail => h ≫ tail.totalMorph

@[simp, grind =] theorem totalMorph_nil (x : T) : (nil (T := T) x).totalMorph = 𝟙 x := rfl

@[simp, grind =] theorem totalMorph_cons {k : ℕ} {x y z : T} (h : x ⟶ y)
    (tail : NerveChain T k y z) : (cons h tail).totalMorph = h ≫ tail.totalMorph := rfl

@[simp, grind =] theorem totalMorph_cast {k₁ k₂ : ℕ} (h : k₁ = k₂) {x z : T}
    (σ : NerveChain T k₁ x z) : (σ.cast h).totalMorph = σ.totalMorph := by subst h; rfl

/-- Append a single morphism `f : y ⟶ w` at the terminal end of a `k`-chain from `x` to `y`. -/
def snoc : ∀ {k : ℕ} {x y w : T}, NerveChain T k x y → (y ⟶ w) → NerveChain T (k + 1) x w
  | 0, _, _, w, .nil _, f => .cons f (.nil w)
  | _ + 1, _, _, _, .cons h tail, f => .cons h (snoc tail f)

@[simp, grind =] theorem snoc_nil {x w : T} (f : x ⟶ w) : (nil x).snoc f = .cons f (.nil w) := rfl

@[simp, grind =] theorem snoc_cons {k : ℕ} {x y v w : T} (h : x ⟶ y) (tail : NerveChain T k y v)
    (f : v ⟶ w) : (cons h tail).snoc f = .cons h (tail.snoc f) := rfl

/-- Split a `(k + 1)`-chain into its initial `k`-chain and its final morphism. -/
def unsnoc : ∀ {k : ℕ} {x z : T}, NerveChain T (k + 1) x z → Σ y : T, NerveChain T k x y × (y ⟶ z)
  | 0, x, _, .cons h (.nil _) => ⟨x, .nil x, h⟩
  | _ + 1, _, _, .cons h tail => ⟨(unsnoc tail).1, .cons h (unsnoc tail).2.1, (unsnoc tail).2.2⟩

private theorem unsnoc_cons_succ {m : ℕ} {x y z : T} (h : x ⟶ y) (tail : NerveChain T (m + 1) y z) :
    unsnoc (.cons h tail) = ⟨(unsnoc tail).1, .cons h (unsnoc tail).2.1, (unsnoc tail).2.2⟩ := rfl

@[simp, grind =] theorem unsnoc_snoc {k : ℕ} {x y z : T} (σ : NerveChain T k x y) (f : y ⟶ z) :
    unsnoc (σ.snoc f) = ⟨y, σ, f⟩ := by
  induction σ with | nil => rfl | cons _ t ih =>
    cases t <;> [rfl; rw [snoc_cons, unsnoc_cons_succ, ih]]

@[simp, grind =] theorem snoc_unsnoc {k : ℕ} {x z : T} (σ : NerveChain T (k + 1) x z) :
    (unsnoc σ).2.1.snoc (unsnoc σ).2.2 = σ := by
  induction k generalizing x with
  | zero => rcases σ with _ | ⟨_, _ | _⟩; rfl
  | succ _ ih => rcases σ with _ | ⟨h, tail⟩; exact congrArg (cons h) (ih tail)

@[simp, grind =] theorem totalMorph_snoc {k : ℕ} {x y z : T} (σ : NerveChain T k x y) (f : y ⟶ z) :
    (σ.snoc f).totalMorph = σ.totalMorph ≫ f := by
  induction σ with | nil => simp | cons _ _ ih => simp [ih, Category.assoc]

/-- Truncate the final arrow of a `(k + 1)`-chain, returning its initial `k`-chain. -/
def initChain {k : ℕ} {x z : T} (σ : NerveChain T (k + 1) x z) : Σ y : T, NerveChain T k x y :=
  ⟨(unsnoc σ).1, (unsnoc σ).2.1⟩

theorem initChain_def {k : ℕ} {x z : T} (σ : NerveChain T (k + 1) x z) :
    σ.initChain = ⟨(unsnoc σ).1, (unsnoc σ).2.1⟩ := rfl

@[simp, grind =] theorem initChain_cons_nil {x z : T} (h : x ⟶ z) :
    (cons h (.nil z)).initChain = ⟨x, .nil x⟩ := rfl

@[simp, grind =] theorem initChain_snoc {k : ℕ} {x y z : T} (σ : NerveChain T k x y) (f : y ⟶ z) :
    (σ.snoc f).initChain = ⟨y, σ⟩ := by rw [initChain_def, unsnoc_snoc]

@[simp, grind =] theorem initChain_cons_succ {k : ℕ} {x y z : T} (h : x ⟶ y)
    (t : NerveChain T (k + 1) y z) :
    (cons h t).initChain = ⟨t.initChain.1, .cons h t.initChain.2⟩ := rfl

/-- Concatenate a `k`-chain from `x` to `y` with a `k'`-chain from `y` to `z`. -/
def append : ∀ {k k' : ℕ} {x y z : T},
    NerveChain T k x y → NerveChain T k' y z → NerveChain T (k + k') x z
  | _, 0, _, _, _, σ₁, .nil _ => σ₁
  | _, _ + 1, _, _, _, σ₁, σ₂ => (append σ₁ (unsnoc σ₂).2.1).snoc (unsnoc σ₂).2.2

private theorem append_succ {k m : ℕ} {x y z : T} (σ₁ : NerveChain T k x y)
    (σ₂ : NerveChain T (m + 1) y z) :
    σ₁.append σ₂ = (σ₁.append (unsnoc σ₂).2.1).snoc (unsnoc σ₂).2.2 := rfl

@[simp, grind =] theorem append_nil {k : ℕ} {x y : T} (σ : NerveChain T k x y) :
    σ.append (.nil y) = σ := rfl

@[simp, grind =] theorem append_snoc {k k' : ℕ} {x y w z : T} (σ₁ : NerveChain T k x y)
    (σ₂ : NerveChain T k' y w) (f : w ⟶ z) : σ₁.append (σ₂.snoc f) = (σ₁.append σ₂).snoc f := by
  cases σ₂ <;> [rfl; rw [append_succ, unsnoc_snoc]]

/-- Split a `(k + k')`-chain from `x` to `z` into its initial `k`-chain and terminal `k'`-chain. -/
def split : ∀ {k k' : ℕ} {x z : T},
    NerveChain T (k + k') x z → Σ y : T, NerveChain T k x y × NerveChain T k' y z
  | _, 0, _, z, σ => ⟨z, σ, .nil z⟩
  | _, _ + 1, _, _, σ => let s := split (unsnoc σ).2.1; ⟨s.1, s.2.1, s.2.2.snoc (unsnoc σ).2.2⟩

private theorem split_succ {k m : ℕ} {x z : T} (σ : NerveChain T (k + (m + 1)) x z) :
    split (k := k) (k' := m + 1) σ =
      let s := split (k := k) (k' := m) (unsnoc σ).2.1
      ⟨s.1, s.2.1, s.2.2.snoc (unsnoc σ).2.2⟩ := rfl

@[simp, grind =] theorem split_zero_right {k : ℕ} {x z : T} (σ : NerveChain T k x z) :
    split (k := k) (k' := 0) σ = ⟨z, σ, .nil z⟩ := rfl

@[simp, grind =] theorem totalMorph_append {k k' : ℕ} {x y z : T} (σ₁ : NerveChain T k x y)
    (σ₂ : NerveChain T k' y z) : (σ₁.append σ₂).totalMorph = σ₁.totalMorph ≫ σ₂.totalMorph := by
  induction k' generalizing z with | zero => cases σ₂; simp | succ _ ih =>
    rw [← snoc_unsnoc σ₂, append_snoc, totalMorph_snoc, totalMorph_snoc, ih, Category.assoc]

@[simp, grind =] theorem split_append {k k' : ℕ} {x y z : T} (σ₁ : NerveChain T k x y)
    (σ₂ : NerveChain T k' y z) : split (σ₁.append σ₂) = ⟨y, σ₁, σ₂⟩ := by
  induction k' generalizing z with | zero => cases σ₂; rfl | succ _ ih =>
    rw [← snoc_unsnoc σ₂, append_snoc, split_succ]; dsimp only; rw [unsnoc_snoc, ih, snoc_unsnoc]

@[simp, grind =] theorem append_split {k k' : ℕ} {x z : T} (σ : NerveChain T (k + k') x z) :
    (split (k := k) (k' := k') σ).2.1.append (split (k := k) (k' := k') σ).2.2 = σ := by
  induction k' generalizing z with | zero => rfl | succ _ ih =>
    rw [split_succ]; dsimp only; rw [append_snoc, ih, snoc_unsnoc]

private theorem snoc_cast {k₁ k₂ : ℕ} (h : k₁ = k₂) {x y z : T} (σ : NerveChain T k₁ x y)
    (f : y ⟶ z) : (σ.snoc f).cast (congrArg (· + 1) h) = (σ.cast h).snoc f := by subst h; rfl

private theorem cons_cast_succ {k₁ k₂ : ℕ} (h : k₁ = k₂) {x y z : T} (g : x ⟶ y)
    (ρ : NerveChain T k₁ y z) : (cons g ρ).cast (congrArg (· + 1) h) = .cons g (ρ.cast h) := by
  subst h; rfl

theorem append_assoc {k₁ k₂ k₃ : ℕ} {x y z w : T} (σ₁ : NerveChain T k₁ x y)
    (σ₂ : NerveChain T k₂ y z) (σ₃ : NerveChain T k₃ z w) :
    ((σ₁.append σ₂).append σ₃).cast (Nat.add_assoc k₁ k₂ k₃) = σ₁.append (σ₂.append σ₃) := by
  induction k₃ generalizing w with | zero => cases σ₃; rfl | succ m ih =>
    rw [← snoc_unsnoc σ₃, append_snoc, append_snoc, append_snoc,
      snoc_cast (Nat.add_assoc k₁ k₂ m), ih]

private theorem snoc_append_cast {k k' : ℕ} {x y y' z : T} (τ₁ : NerveChain T k x y) (g : y ⟶ y')
    (ρ : NerveChain T k' y' z) :
    ((τ₁.snoc g).append ρ).cast (Nat.add_right_comm k 1 k') = τ₁.append (.cons g ρ) := by
  induction k' generalizing z with | zero => cases ρ; rfl | succ m ih =>
    rw [← snoc_unsnoc ρ, append_snoc, snoc_cast (Nat.add_right_comm k 1 m), ih, ← snoc_cons,
      append_snoc]

/-- Compose the `r`-th and `(r + 1)`-st morphisms (`r : Fin k`) of a `(k + 1)`-chain. -/
def composeAt : ∀ {k : ℕ} (_ : Fin k) {x z : T}, NerveChain T (k + 1) x z → NerveChain T k x z
  | 0, r, _, _, _ => r.elim0
  | _ + 1, ⟨0, _⟩, _, _, .cons h₁ (.cons h₂ tail) => .cons (h₁ ≫ h₂) tail
  | _ + 1, ⟨n + 1, hn⟩, _, _, .cons h₁ t => .cons h₁ (composeAt ⟨n, Nat.lt_of_succ_lt_succ hn⟩ t)

@[simp, grind =] theorem composeAt_zero {k : ℕ} {x y w z : T} (h₁ : x ⟶ y) (h₂ : y ⟶ w)
    (t : NerveChain T k w z) :
    composeAt (0 : Fin (k + 1)) (.cons h₁ (.cons h₂ t)) = .cons (h₁ ≫ h₂) t := rfl

@[simp, grind =] theorem composeAt_succ {k : ℕ} (r : Fin k) {x y z : T} (h₁ : x ⟶ y)
    (t : NerveChain T (k + 1) y z) : composeAt r.succ (.cons h₁ t) = .cons h₁ (composeAt r t) := rfl

@[simp, grind =] theorem totalMorph_composeAt {k : ℕ} (r : Fin k) {x z : T}
    (σ : NerveChain T (k + 1) x z) : (σ.composeAt r).totalMorph = σ.totalMorph := by
  induction k generalizing x with | zero => exact r.elim0 | succ _ ih =>
    refine Fin.cases (by rcases σ with _ | ⟨_, _ | ⟨_, _⟩⟩; simp [Category.assoc]) (fun r' ↦ ?_) r
    rcases σ with _ | ⟨_, tail⟩; simp [ih r' tail]

private theorem composeAt_castSucc_snoc {k : ℕ} (r : Fin k) {x y z : T}
    (σ : NerveChain T (k + 1) x y) (f : y ⟶ z) :
    (σ.snoc f).composeAt r.castSucc = (σ.composeAt r).snoc f := by
  induction k generalizing x with | zero => exact r.elim0 | succ _ ih =>
    refine Fin.cases (by rcases σ with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl) (fun r' ↦ ?_) r
    rcases σ with _ | ⟨_, tail⟩; simp [ih r' tail]

private theorem composeAt_last_snoc_snoc {k : ℕ} {x v y z : T} (σ : NerveChain T k x v)
    (g : v ⟶ y) (f : y ⟶ z) : ((σ.snoc g).snoc f).composeAt (Fin.last k) = σ.snoc (g ≫ f) := by
  induction k generalizing x with | zero => cases σ; rfl | succ m ih =>
    rcases σ with _ | ⟨_, t⟩
    rw [snoc_cons, snoc_cons, show Fin.last (m + 1) = (Fin.last m).succ from rfl, composeAt_succ,
      snoc_cons, ih t]

private theorem initChain_composeAt_castSucc {k : ℕ} (r : Fin k) {x z : T}
    (σ : NerveChain T (k + 2) x z) :
    (σ.composeAt r.castSucc).initChain = ⟨σ.initChain.1, σ.initChain.2.composeAt r⟩ := by
  rw [← snoc_unsnoc σ, composeAt_castSucc_snoc, initChain_snoc, initChain_snoc]

private theorem initChain_composeAt_last {k : ℕ} {x z : T} (σ : NerveChain T (k + 2) x z) :
    (σ.composeAt (Fin.last k)).initChain = σ.initChain.2.initChain := by
  rw [← snoc_unsnoc σ, ← snoc_unsnoc (unsnoc σ).2.1, composeAt_last_snoc_snoc, initChain_snoc,
    initChain_snoc, initChain_snoc]

private theorem composeAt_composeAt {k : ℕ} {a b : Fin k} (hab : a ≤ b) {x z : T}
    (σ : NerveChain T (k + 2) x z) :
    (σ.composeAt a.castSucc).composeAt b = (σ.composeAt b.succ).composeAt a := by
  induction k generalizing x with | zero => exact a.elim0 | succ _ ih =>
    refine Fin.cases ?_ (fun a' hab' ↦ ?_) a hab
    · intro _; refine Fin.cases ?_ (fun _ ↦ by rcases σ with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl) b
      rcases σ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
      rw [Fin.castSucc_zero, composeAt_zero, composeAt_succ, composeAt_zero, composeAt_zero,
        composeAt_zero, Category.assoc]
    · refine Fin.cases (fun h ↦ absurd h (by simp)) (fun b' hab'' ↦ ?_) b hab'
      rcases σ with _ | ⟨_, tail⟩; simp [ih (Fin.succ_le_succ_iff.mp hab'') tail]

private theorem cons_append_cons {k k' : ℕ} {x y₀ y y' z : T} (h₁ : x ⟶ y₀)
    (tail₁ : NerveChain T k y₀ y) (g : y ⟶ y') (ρ : NerveChain T k' y' z) :
    (cons h₁ tail₁).append (.cons g ρ) = .cons h₁ ((tail₁.snoc g).append ρ) := by
  induction k' generalizing z with | zero => cases ρ; rfl | succ _ ih =>
    rw [← snoc_unsnoc ρ, ← snoc_cons, append_snoc, ih, snoc_cons, append_snoc]

private theorem nil_append {k' : ℕ} {x z : T} (ρ : NerveChain T k' x z) :
    (nil x).append ρ = ρ.cast (Nat.zero_add k').symm := by
  induction k' generalizing z with | zero => cases ρ; rfl | succ n ih =>
    rw [← snoc_unsnoc ρ, append_snoc, ih, ← snoc_cast (Nat.zero_add n).symm]

private theorem initChain_append_succ {k k' : ℕ} {x y z : T} (τ₁ : NerveChain T k x y)
    (τ₂ : NerveChain T (k' + 1) y z) :
    (τ₁.append τ₂).initChain = ⟨τ₂.initChain.1, τ₁.append τ₂.initChain.2⟩ := by
  (conv_lhs => rw [← snoc_unsnoc τ₂, append_snoc, initChain_snoc]); rfl

private theorem composeAt_castAdd_append_cons {k k' : ℕ} (r : Fin k) {x y y' z : T}
    (τ₁ : NerveChain T k x y) (g : y ⟶ y') (ρ : NerveChain T k' y' z) :
    (τ₁.append (.cons g ρ)).composeAt (Fin.castAdd k' r) = ((τ₁.snoc g).composeAt r).append ρ := by
  induction k' generalizing z with
  | zero => cases ρ; rw [show Fin.castAdd 0 r = r from Fin.ext rfl, append_nil]; rfl
  | succ n ih => rw [← snoc_unsnoc ρ, ← snoc_cons, append_snoc,
      show Fin.castAdd (n + 1) r = (Fin.castAdd n r).castSucc from Fin.ext rfl,
      composeAt_castSucc_snoc, ih, append_snoc]

private theorem composeAt_append_right {k k' : ℕ} (r : Fin k') {x y z : T}
    (σ₁ : NerveChain T k x y) (σ₂ : NerveChain T (k' + 1) y z) :
    (σ₁.append σ₂).composeAt (Fin.natAdd k r) = σ₁.append (σ₂.composeAt r) := by
  induction k' generalizing z with | zero => exact r.elim0 | succ m ih =>
    rw [← snoc_unsnoc σ₂, append_snoc]; refine Fin.lastCases ?_ (fun r' ↦ ?_) r
    · rw [← snoc_unsnoc (unsnoc σ₂).2.1, append_snoc,
        show Fin.natAdd k (Fin.last m) = Fin.last (k + m) from Fin.ext (by simp),
        composeAt_last_snoc_snoc, composeAt_last_snoc_snoc, append_snoc]
    · rw [show Fin.natAdd k r'.castSucc = (Fin.natAdd k r').castSucc from Fin.ext rfl,
        composeAt_castSucc_snoc, composeAt_castSucc_snoc, ih, append_snoc]
end NerveChain
end NerveChain

section CechBicomplex
/-- A degree-`k` **Čech cochain** on the nerve of `T` with coefficients in `A : T → Type*`. -/
@[reducible] def CechCochain (T : Type*) [Category T] (A : T → Type*) (k : ℕ) :=
  ∀ ⦃x z : T⦄, NerveChain T k x z → A x

namespace CechCochain
theorem ext {T : Type*} [Category T] {A : T → Type*} {k : ℕ} {ω η : CechCochain T A k}
    (h : ∀ ⦃x z : T⦄ (σ : NerveChain T k x z), ω σ = η σ) : ω = η :=
  funext fun _ ↦ funext fun _ ↦ funext fun σ ↦ h σ
variable {R T : Type*} [Semiring R] [Category T] {A : T → Type*} [∀ t, AddCommGroup (A t)]
  [∀ t, Module R (A t)] {k : ℕ}
/-- Pointwise additive group structure on Čech `k`-cochains. -/
instance instAddCommGroup : AddCommGroup (CechCochain T A k) :=
  inferInstanceAs (AddCommGroup (∀ ⦃x z : T⦄, NerveChain T k x z → A x))

/-- Pointwise `R`-module structure on Čech `k`-cochains. -/
instance instModule : Module R (CechCochain T A k) :=
  inferInstanceAs (Module R (∀ ⦃x z : T⦄, NerveChain T k x z → A x))

theorem zero_apply {x z : T} (σ : NerveChain T k x z) : (0 : CechCochain T A k) σ = 0 := rfl

@[simp, grind =] theorem add_apply (ω η : CechCochain T A k) {x z : T} (σ : NerveChain T k x z) :
    (ω + η) σ = ω σ + η σ := rfl

@[simp, grind =] theorem zsmul_apply (n : ℤ) (ω : CechCochain T A k) {x z : T}
    (σ : NerveChain T k x z) : (n • ω) σ = n • ω σ := rfl

@[simp, grind =] theorem units_smul_apply (u : ℤˣ) (ω : CechCochain T A k) {x z : T}
    (σ : NerveChain T k x z) : (u • ω) σ = u • ω σ := by
  rw [Units.smul_def, zsmul_apply, Units.smul_def]

@[simp, grind =] theorem smul_apply (r : R) (ω : CechCochain T A k) {x z : T}
    (σ : NerveChain T k x z) : (r • ω) σ = r • ω σ := rfl

@[simp, grind =] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → CechCochain T A k) {x z : T}
    (σ : NerveChain T k x z) : (∑ i ∈ s, f i) σ = ∑ i ∈ s, f i σ := by
  induction s using Finset.cons_induction <;> simp [*]
end CechCochain

section PresheafCDGA
variable {R T : Type*} [CommRing R] [Category T] {A : T → Type*} [∀ t, Ring (A t)]
  [∀ t, Algebra R (A t)] (pull : ∀ {x y : T}, (x ⟶ y) → A y →ₐ[R] A x)
/-- A Čech `k`-cochain `ω` has **bidegree `(k, l)`** if `ω σ ∈ 𝒜 x l` on every `k`-chain `σ`. -/
def IsBideg (𝒜 : ∀ t, ℤ → Submodule R (A t)) (k : ℕ) (l : ℤ) (ω : CechCochain T A k) : Prop :=
  ∀ ⦃x z : T⦄ (σ : NerveChain T k x z), ω σ ∈ 𝒜 x l

theorem isBideg_def (𝒜 : ∀ t, ℤ → Submodule R (A t)) (k : ℕ) (l : ℤ) (ω : CechCochain T A k) :
    IsBideg 𝒜 k l ω = ∀ ⦃x z : T⦄ (σ : NerveChain T k x z), ω σ ∈ 𝒜 x l := rfl

@[simp, grind =] theorem isBideg_iff {𝒜 : ∀ t, ℤ → Submodule R (A t)} {k : ℕ} {l : ℤ}
    {ω : CechCochain T A k} : IsBideg 𝒜 k l ω ↔ ∀ ⦃x z : T⦄ (σ : NerveChain T k x z), ω σ ∈ 𝒜 x l :=
  Iff.rfl

/-- `R`-linear reindexing of Čech cochains along an equality `k₁ = k₂` of Čech degrees. -/
def cechCochainCast {k₁ k₂ : ℕ} (h : k₁ = k₂) : CechCochain T A k₁ →ₗ[R] CechCochain T A k₂ where
  toFun ω := (fun _ _ σ ↦ ω (σ.cast h.symm) : CechCochain T A k₂)
  map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem cechCochainCast_apply {k₁ k₂ : ℕ} (h : k₁ = k₂) (ω : CechCochain T A k₁)
    {x z : T} (σ : NerveChain T k₂ x z) : cechCochainCast (R := R) h ω σ = ω (σ.cast h.symm) := rfl

@[simp, grind =] theorem cechCochainCast_rfl {k : ℕ} (ω : CechCochain T A k) :
    cechCochainCast (R := R) rfl ω = ω := rfl

/-- The `i`-th Crainic–Moerdijk **Čech coface operator** (`i : Fin (k + 2)`) on `k`-cochains. -/
def cechFace (k : ℕ) (i : Fin (k + 2)) : CechCochain T A k →ₗ[R] CechCochain T A (k + 1) where
  toFun ω ⦃_ _⦄ σ := Fin.cases (match σ with | .cons h₁ tail => pull h₁ (ω tail))
    (fun j ↦ Fin.lastCases (ω σ.initChain.2) (fun r ↦ ω (σ.composeAt r)) j) i
  map_add' _ _ := CechCochain.ext fun _ _ σ ↦ by
    refine Fin.cases (by rcases σ with _ | ⟨_, _⟩; simp) (fun j ↦ ?_) i
    simp only [Fin.cases_succ]; exact Fin.lastCases (by simp) (fun _ ↦ by simp) j
  map_smul' _ _ := CechCochain.ext fun _ _ σ ↦ by
    refine Fin.cases (by rcases σ with _ | ⟨_, _⟩; simp) (fun j ↦ ?_) i
    simp only [Fin.cases_succ]; exact Fin.lastCases (by simp) (fun _ ↦ by simp) j

theorem cechFace_def (k : ℕ) (i : Fin (k + 2)) (ω : CechCochain T A k) {x z : T}
    (σ : NerveChain T (k + 1) x z) : cechFace pull k i ω σ =
      Fin.cases (match σ with | .cons h₁ tail => pull h₁ (ω tail))
        (fun j ↦ Fin.lastCases (ω σ.initChain.2) (fun r ↦ ω (σ.composeAt r)) j) i := rfl

@[simp, grind =] theorem cechFace_zero (k : ℕ) (ω : CechCochain T A k) {x y z : T} (h₁ : x ⟶ y)
    (tail : NerveChain T k y z) : cechFace pull k 0 ω (.cons h₁ tail) = pull h₁ (ω tail) := rfl

@[simp, grind =] theorem cechFace_succ_castSucc (k : ℕ) (r : Fin k) (ω : CechCochain T A k)
    {x z : T} (σ : NerveChain T (k + 1) x z) :
    cechFace pull k r.castSucc.succ ω σ = ω (σ.composeAt r) := by simp [cechFace_def]

@[simp, grind =] theorem cechFace_last (k : ℕ) (ω : CechCochain T A k) {x z : T}
    (σ : NerveChain T (k + 1) x z) : cechFace pull k (Fin.last (k + 1)) ω σ = ω σ.initChain.2 := by
  rw [cechFace_def, show Fin.last (k + 1) = (Fin.last k).succ from rfl, Fin.cases_succ,
    Fin.lastCases_last]

/-- The **horizontal Čech differential** `δ : C^k →ₗ[R] C^(k + 1)`. -/
def cechHorizDiff (k : ℕ) : CechCochain T A k →ₗ[R] CechCochain T A (k + 1) :=
  ∑ i : Fin (k + 2), (-1 : ℤ) ^ i.val • cechFace pull k i

theorem cechHorizDiff_def (k : ℕ) :
    cechHorizDiff pull k = ∑ i : Fin (k + 2), (-1 : ℤ) ^ i.val • cechFace pull k i := rfl

@[simp, grind =] theorem cechHorizDiff_apply (k : ℕ) (ω : CechCochain T A k) {x z : T}
    (σ : NerveChain T (k + 1) x z) :
    cechHorizDiff pull k ω σ = ∑ i : Fin (k + 2), (-1 : ℤ) ^ i.val • cechFace pull k i ω σ := by
  rw [cechHorizDiff_def, LinearMap.sum_apply, CechCochain.sum_apply]; rfl

/-- The **signed vertical differential** `d_v : C^k →ₗ[R] C^k` (`(-1)^k • d_x` fiberwise). -/
def cechVertDiff (d : ∀ t, A t →ₗ[R] A t) (k : ℕ) : CechCochain T A k →ₗ[R] CechCochain T A k where
  toFun ω ⦃x _⦄ σ := ((-1 : ℤ) ^ k) • d x (ω σ)
  map_add' ω η := CechCochain.ext fun x _ σ ↦ by
    change ((-1 : ℤ) ^ k) • d x (ω σ + η σ) = _ + _; rw [map_add, smul_add]
  map_smul' r ω := CechCochain.ext fun x _ σ ↦ by
    change ((-1 : ℤ) ^ k) • d x (r • ω σ) = r • _; rw [map_smul, smul_comm]

@[simp, grind =] theorem cechVertDiff_apply (d : ∀ t, A t →ₗ[R] A t) (k : ℕ)
    (ω : CechCochain T A k) {x z : T} (σ : NerveChain T k x z) :
    cechVertDiff d k ω σ = ((-1 : ℤ) ^ k) • d x (ω σ) := rfl

/-- The Crainic–Moerdijk **signed cup product** on Čech cochains at vertical degree `l`. -/
def cechCup (k k' : ℕ) (l : ℤ) (ω : CechCochain T A k) (η : CechCochain T A k') :
    CechCochain T A (k + k') := fun _ _ σ ↦
  (l * (k' : ℤ)).negOnePow • (ω σ.split.2.1 * pull σ.split.2.1.totalMorph (η σ.split.2.2))

theorem cechCup_def (k k' : ℕ) (l : ℤ) (ω : CechCochain T A k) (η : CechCochain T A k') :
    cechCup pull k k' l ω η = fun _ _ σ ↦ (l * (k' : ℤ)).negOnePow •
      (ω σ.split.2.1 * pull σ.split.2.1.totalMorph (η σ.split.2.2)) := rfl

@[grind =] theorem cechCup_apply (k k' : ℕ) (l : ℤ) (ω : CechCochain T A k)
    (η : CechCochain T A k') {x z : T} (σ : NerveChain T (k + k') x z) :
    cechCup pull k k' l ω η σ = (l * (k' : ℤ)).negOnePow •
      (ω σ.split.2.1 * pull σ.split.2.1.totalMorph (η σ.split.2.2)) := rfl

@[simp, grind =] theorem cechCup_append (k k' : ℕ) (l : ℤ) (ω : CechCochain T A k)
    (η : CechCochain T A k') {x y z : T} (σ₁ : NerveChain T k x y) (σ₂ : NerveChain T k' y z) :
    cechCup pull k k' l ω η (σ₁.append σ₂) =
      (l * (k' : ℤ)).negOnePow • (ω σ₁ * pull σ₁.totalMorph (η σ₂)) := by
  rw [cechCup_apply, NerveChain.split_append]
section BicomplexIdentities
variable {pull} {𝒜 : ∀ t, ℤ → Submodule R (A t)} {d : ∀ t, A t →ₗ[R] A t}
private theorem cechFace_cechFace (hpull_comp : ∀ {x y z : T} (f : x ⟶ y) (g : y ⟶ z) (a : A z),
    pull (f ≫ g) a = pull f (pull g a)) (k : ℕ) {a b : Fin (k + 2)} (hab : a ≤ b)
    (ω : CechCochain T A k) : cechFace pull (k + 1) a.castSucc (cechFace pull k b ω) =
      cechFace pull (k + 1) b.succ (cechFace pull k a ω) := by
  refine CechCochain.ext fun _ _ σ ↦ Fin.cases (fun _ ↦ ?_) (fun a' hab' ↦ ?_) a hab
  · rcases σ with _ | ⟨_, tail⟩; refine Fin.cases ?_ (fun b' ↦ Fin.lastCases ?_ (fun r ↦ ?_) b') b
    · rcases tail with _ | ⟨_, _⟩; rw [Fin.castSucc_zero, cechFace_zero, cechFace_zero,
        show Fin.succ (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc.succ from rfl,
        cechFace_succ_castSucc, NerveChain.composeAt_zero, cechFace_zero, hpull_comp]
    · rw [Fin.castSucc_zero, cechFace_zero, show (Fin.last k).succ = Fin.last (k + 1) from rfl,
        cechFace_last, show (Fin.last (k + 1)).succ = Fin.last (k + 2) from rfl, cechFace_last,
        NerveChain.initChain_cons_succ, cechFace_zero]
    · rw [Fin.castSucc_zero, cechFace_zero, cechFace_succ_castSucc,
        show r.castSucc.succ.succ = r.succ.castSucc.succ from rfl, cechFace_succ_castSucc,
        NerveChain.composeAt_succ, cechFace_zero]
  · refine Fin.cases (fun h ↦ absurd h (by simp)) (fun b' hab'' ↦ ?_) b hab'
    refine Fin.lastCases (fun hle' ↦ ?_) (fun ra hle' ↦ ?_) a' (Fin.succ_le_succ_iff.mp hab'')
    · obtain rfl : b' = Fin.last k := le_antisymm (Fin.le_last b') hle'
      rw [show (Fin.last k).succ.castSucc = (Fin.last k).castSucc.succ from rfl,
        cechFace_succ_castSucc, show (Fin.last k).succ.succ = Fin.last (k + 2) from rfl,
        cechFace_last, show (Fin.last k).succ = Fin.last (k + 1) from rfl, cechFace_last,
        cechFace_last, NerveChain.initChain_composeAt_last]
    · refine Fin.lastCases (fun _ ↦ ?_) (fun rb hle'' ↦ ?_) b' hle'
      · rw [show ra.castSucc.succ.castSucc = ra.castSucc.castSucc.succ from rfl,
          cechFace_succ_castSucc, show (Fin.last k).succ.succ = Fin.last (k + 2) from rfl,
          cechFace_last, show (Fin.last k).succ = Fin.last (k + 1) from rfl, cechFace_last,
          cechFace_succ_castSucc, NerveChain.initChain_composeAt_castSucc]
      · rw [show ra.castSucc.succ.castSucc = ra.castSucc.castSucc.succ from rfl,
          show rb.castSucc.succ.succ = rb.succ.castSucc.succ from rfl, cechFace_succ_castSucc,
          cechFace_succ_castSucc, cechFace_succ_castSucc, cechFace_succ_castSucc,
          NerveChain.composeAt_composeAt (Fin.castSucc_le_castSucc_iff.mp hle'')]

private theorem alt_double_sum_cancel {M : Type*} [AddCommGroup M] :
    ∀ (m : ℕ) (F : Fin (m + 1) → Fin m → M),
      (∀ (a b : Fin m), a ≤ b → F a.castSucc b = F b.succ a) →
      ∑ p : Fin (m + 1), ∑ q : Fin m, (-1 : ℤ) ^ (p.val + q.val) • F p q = 0
  | 0, _, _ => by simp | n + 1, F, hF => by
    let G (p : Fin (n + 2)) (q : Fin (n + 1)) := (-1 : ℤ) ^ (p.val + q.val) • F p q
    change ∑ p : Fin (n + 2), ∑ q : Fin (n + 1), G p q = 0
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := G 0)]
    have hsplit : ∑ x : Fin (n + 1), ∑ q : Fin (n + 1), G x.succ q =
        (G (Fin.succ 0) 0 + ∑ r : Fin n, G r.succ.succ 0) +
          ∑ x : Fin (n + 1), ∑ r : Fin n, G x.succ r.succ := by
      rw [← Fin.sum_univ_succ fun x : Fin (n + 1) ↦ G x.succ 0, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Fin.sum_univ_succ _
    have h00 : G 0 0 + G (Fin.succ 0) 0 = 0 := by
      dsimp only [G]; have h0 : F 0 0 = F (Fin.succ 0) 0 := hF 0 0 le_rfl; simp [h0]
    have h0r : (∑ r : Fin n, G 0 r.succ) + ∑ r : Fin n, G r.succ.succ 0 = 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun r _ ↦ ?_; dsimp only [G]
      have heq : F 0 r.succ = F r.succ.succ 0 := hF 0 r.succ (Fin.zero_le _)
      rw [heq, Fin.val_zero, Fin.val_zero, zero_add, add_zero,
        show r.succ.succ.val = r.succ.val + 1 from rfl, pow_succ, mul_neg_one, neg_zsmul,
        add_neg_cancel]
    have hind : ∑ x : Fin (n + 1), ∑ r : Fin n, G x.succ r.succ = 0 := by
      have hs (x : Fin (n + 1)) (r : Fin n) :
          G x.succ r.succ = (-1 : ℤ) ^ (x.val + r.val) • F x.succ r.succ := by
        dsimp only [G]; rw [Fin.val_succ, Fin.val_succ,
          show x.val + 1 + (r.val + 1) = x.val + r.val + 2 by omega, pow_add]; simp
      simp_rw [hs]; exact alt_double_sum_cancel n (fun x r ↦ F x.succ r.succ)
        fun a b hab ↦ hF a.succ b.succ (Fin.succ_le_succ_iff.mpr hab)
    have hrearr (a b c d e : M) : (a + b) + ((c + d) + e) = (a + c) + (b + d) + e := by abel
    rw [hsplit, hrearr, h00, h0r, hind, add_zero, add_zero]

/-- **Horizontal square-zero identity (`δ² = 0`)**. -/
theorem cechHorizDiff_comp_eq_zero (hpull_comp : ∀ {x y z : T} (f : x ⟶ y) (g : y ⟶ z) (a : A z),
    pull (f ≫ g) a = pull f (pull g a)) (k : ℕ) (ω : CechCochain T A k) :
    cechHorizDiff pull (k + 1) (cechHorizDiff pull k ω) = 0 := CechCochain.ext fun _ _ σ ↦ by
  rw [cechHorizDiff_apply, CechCochain.zero_apply]
  have hexp (p : Fin (k + 3)) : (-1 : ℤ) ^ p.val • cechFace pull (k + 1) p
      (cechHorizDiff pull k ω) σ = ∑ q : Fin (k + 2), (-1 : ℤ) ^ (p.val + q.val) •
        cechFace pull (k + 1) p (cechFace pull k q ω) σ := by
    rw [cechHorizDiff_def, LinearMap.sum_apply, map_sum, CechCochain.sum_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [LinearMap.smul_apply, map_zsmul, CechCochain.zsmul_apply, smul_smul, ← pow_add]
  simp_rw [hexp]; exact alt_double_sum_cancel (k + 2)
    (fun p q ↦ cechFace pull (k + 1) p (cechFace pull k q ω) σ)
    fun a b hab ↦ by rw [cechFace_cechFace hpull_comp k hab ω]

/-- **Vertical square-zero identity (`d_v² = 0`)**. -/
theorem cechVertDiff_comp_eq_zero [∀ t, GradedAlgebra (𝒜 t)]
    (hd : ∀ t, IsCommDGAlgebra (𝒜 t) (d t)) (k : ℕ) (ω : CechCochain T A k) :
    cechVertDiff d k (cechVertDiff d k ω) = 0 := CechCochain.ext fun x _ σ ↦ by
  rw [cechVertDiff_apply, cechVertDiff_apply, CechCochain.zero_apply, map_zsmul,
    (hd x).isDGAlgebra.sq_zero, smul_zero, smul_zero]

private theorem cechFace_cechVertDiff
    (hpull_d : ∀ {x y : T} (h : x ⟶ y) (a : A y), pull h (d y a) = d x (pull h a))
    (k : ℕ) (i : Fin (k + 2)) (ω : CechCochain T A k) {x z : T} (σ : NerveChain T (k + 1) x z) :
    cechFace pull k i (cechVertDiff d k ω) σ = (-1 : ℤ) ^ k • d x (cechFace pull k i ω σ) := by
  refine Fin.cases (by rcases σ with _ | ⟨_, _⟩; rw [cechFace_zero, cechFace_zero,
    cechVertDiff_apply, map_zsmul, hpull_d]) (fun j ↦ Fin.lastCases ?_ (fun _ ↦ ?_) j) i
  · rw [show (Fin.last k).succ = Fin.last (k + 1) from rfl, cechFace_last, cechFace_last,
      cechVertDiff_apply]
  · rw [cechFace_succ_castSucc, cechFace_succ_castSucc, cechVertDiff_apply]

/-- **Horizontal–vertical anticommutation (`δ ∘ d_v + d_v ∘ δ = 0`)**. -/
theorem cechHorizDiff_cechVertDiff_anticomm
    (hpull_d : ∀ {x y : T} (h : x ⟶ y) (a : A y), pull h (d y a) = d x (pull h a))
    (k : ℕ) (ω : CechCochain T A k) : cechHorizDiff pull k (cechVertDiff d k ω) +
      cechVertDiff d (k + 1) (cechHorizDiff pull k ω) = 0 := CechCochain.ext fun _ _ σ ↦ by
  rw [CechCochain.add_apply, CechCochain.zero_apply, cechVertDiff_apply, cechHorizDiff_apply,
    cechHorizDiff_apply, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun _ _ ↦ by
    rw [cechFace_cechVertDiff hpull_d, map_zsmul, smul_smul, smul_smul, pow_succ, mul_neg_one,
      neg_mul, mul_comm ((-1 : ℤ) ^ k), neg_zsmul, add_neg_cancel]

private theorem units_smul_mul_left_cech {B : Type*} [Ring B] (u : ℤˣ) (a b : B) :
    (u • a) * b = u • (a * b) := by rcases Int.units_eq_one_or u with h | h <;> simp [h]

private theorem mul_units_smul_right_cech {B : Type*} [Ring B] (u : ℤˣ) (a b : B) :
    a * (u • b) = u • (a * b) := by rcases Int.units_eq_one_or u with h | h <;> simp [h]

private theorem zpow_neg_one_smul_eq_negOnePow (m : ℕ) {B : Type*} [AddCommGroup B] (b : B) :
    (-1 : ℤ) ^ m • b = (m : ℤ).negOnePow • b := by
  rw [Int.negOnePow_def, zpow_natCast, Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one]

/-- **Associativity of the Crainic–Moerdijk cup product** (up to `Nat.add_assoc`). -/
theorem cechCup_assoc (hpull_comp : ∀ {x y z : T} (f : x ⟶ y) (g : y ⟶ z) (a : A z),
    pull (f ≫ g) a = pull f (pull g a)) (k₁ k₂ k₃ : ℕ) (l₁ l₂ : ℤ)
    (ω : CechCochain T A k₁) (η : CechCochain T A k₂) (ζ : CechCochain T A k₃) :
    cechCochainCast (R := R) (Nat.add_assoc k₁ k₂ k₃)
        (cechCup pull (k₁ + k₂) k₃ (l₁ + l₂) (cechCup pull k₁ k₂ l₁ ω η) ζ) =
      cechCup pull k₁ (k₂ + k₃) l₁ ω (cechCup pull k₂ k₃ l₂ η ζ) := CechCochain.ext fun _ _ σ ↦ by
  rw [cechCochainCast_apply, ← NerveChain.append_split (k := k₁) (k' := k₂ + k₃) σ]
  set s₁ := NerveChain.split (k := k₁) (k' := k₂ + k₃) σ; set σ₁ := s₁.2.1; set τ := s₁.2.2
  rw [← NerveChain.append_split (k := k₂) (k' := k₃) τ]
  set s₂ := NerveChain.split (k := k₂) (k' := k₃) τ; set σ₂ := s₂.2.1; set σ₃ := s₂.2.2
  rw [show (σ₁.append (σ₂.append σ₃)).cast (Nat.add_assoc k₁ k₂ k₃).symm =
      (σ₁.append σ₂).append σ₃ from by
    rw [← NerveChain.append_assoc σ₁ σ₂ σ₃, NerveChain.cast_cast, NerveChain.cast_rfl],
    cechCup_append, cechCup_append, cechCup_append, cechCup_append, NerveChain.totalMorph_append,
    hpull_comp, Units.smul_def (l₂ * (k₃ : ℤ)).negOnePow, map_zsmul, ← Units.smul_def,
    units_smul_mul_left_cech, mul_units_smul_right_cech, smul_smul, smul_smul, map_mul, mul_assoc,
    show ((l₁ + l₂) * (k₃ : ℤ)).negOnePow * (l₁ * (k₂ : ℤ)).negOnePow =
      (l₁ * ↑(k₂ + k₃)).negOnePow * (l₂ * (k₃ : ℤ)).negOnePow from by
      rw [← Int.negOnePow_add, ← Int.negOnePow_add, Nat.cast_add]
      exact congrArg Int.negOnePow (by ring)]

/-- **Vertical graded Leibniz rule**: `d_v(ω · η) = (d_v ω) · η + (-1)^(k + l) • (ω · d_v η)`. -/
theorem cechVertDiff_cechCup [∀ t, GradedAlgebra (𝒜 t)] (hd : ∀ t, IsCommDGAlgebra (𝒜 t) (d t))
    (hpull_d : ∀ {x y : T} (h : x ⟶ y) (a : A y), pull h (d y a) = d x (pull h a))
    {k k' : ℕ} {l : ℤ} {ω : CechCochain T A k} (hω : IsBideg 𝒜 k l ω) (η : CechCochain T A k') :
    cechVertDiff d (k + k') (cechCup pull k k' l ω η) =
      cechCup pull k k' (l + 1) (cechVertDiff d k ω) η +
        ((k : ℤ) + l).negOnePow • cechCup pull k k' l ω (cechVertDiff d k' η) :=
  CechCochain.ext fun x _ σ ↦ by
    rw [← NerveChain.append_split (k := k) (k' := k') σ]
    set s := NerveChain.split (k := k) (k' := k') σ; set σ₁ := s.2.1; set σ₂ := s.2.2
    rw [CechCochain.add_apply, CechCochain.units_smul_apply, cechVertDiff_apply, cechCup_append,
      cechCup_append, cechCup_append, cechVertDiff_apply, cechVertDiff_apply,
      zpow_neg_one_smul_eq_negOnePow (k + k'), zpow_neg_one_smul_eq_negOnePow k,
      zpow_neg_one_smul_eq_negOnePow k', Units.smul_def (l * (k' : ℤ)).negOnePow, map_zsmul,
      ← Units.smul_def, (hd x).isDGAlgebra.leibniz (hω σ₁), ← hpull_d,
      Units.smul_def (k' : ℤ).negOnePow, map_zsmul, ← Units.smul_def, units_smul_mul_left_cech,
      mul_units_smul_right_cech, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      smul_smul, smul_smul, show (↑(k + k') : ℤ).negOnePow * (l * (k' : ℤ)).negOnePow *
        l.negOnePow = ((k : ℤ) + l).negOnePow * (l * (k' : ℤ)).negOnePow * (k' : ℤ).negOnePow
        from by simp only [← Int.negOnePow_add, Nat.cast_add]; exact
          (Int.negOnePow_eq_iff _ _).mpr ⟨0, by ring⟩,
      show (↑(k + k') : ℤ).negOnePow * (l * (k' : ℤ)).negOnePow =
        ((l + 1) * (k' : ℤ)).negOnePow * (k : ℤ).negOnePow from by
        rw [← Int.negOnePow_add, ← Int.negOnePow_add, Nat.cast_add]
        exact congrArg Int.negOnePow (by ring)]

/-- **Horizontal graded Leibniz rule**: `δ(ω · η) = (δ ω) · η + (-1)^(k + l) • (ω · δ η)`. -/
theorem cechHorizDiff_cechCup (hpull_id : ∀ (t : T) (a : A t), pull (𝟙 t) a = a)
    (hpull_comp : ∀ {x y z : T} (f : x ⟶ y) (g : y ⟶ z) (a : A z),
      pull (f ≫ g) a = pull f (pull g a))
    (k k' : ℕ) (l : ℤ) (ω : CechCochain T A k) (η : CechCochain T A k') :
    cechHorizDiff pull (k + k') (cechCup pull k k' l ω η) =
      cechCochainCast (R := R) (Nat.add_right_comm k 1 k')
        (cechCup pull (k + 1) k' l (cechHorizDiff pull k ω) η) +
        ((k : ℤ) + l).negOnePow • cechCup pull k (k' + 1) l ω (cechHorizDiff pull k' η) :=
  CechCochain.ext fun x _ σ ↦ by
    rw [← NerveChain.append_split (k := k) (k' := k' + 1) σ]
    generalize NerveChain.split (k := k) (k' := k' + 1) σ = sp
    rcases sp with ⟨_, τ₁, _ | ⟨g, ρ⟩⟩; dsimp only; set σ₁' := τ₁.snoc g
    rw [CechCochain.add_apply, CechCochain.units_smul_apply, cechCochainCast_apply,
      show (τ₁.append (.cons g ρ)).cast (Nat.add_right_comm k 1 k').symm = σ₁'.append ρ from by
        rw [← NerveChain.snoc_append_cast τ₁ g ρ, NerveChain.cast_cast, NerveChain.cast_rfl],
      cechCup_append, cechCup_append]
    set u₀ := (l * (k' : ℤ)).negOnePow; set u₁ := ((k : ℤ) + l).negOnePow
    set u₂ := (l * ↑(k' + 1)).negOnePow; set ub := ((k : ℤ) + 1 + l * (k' : ℤ)).negOnePow
    have hn : (k + 1) + (k' + 1) = k + k' + 2 := by omega
    let c := cechCup pull k k' l ω η; let σ₀ := τ₁.append (.cons g ρ)
    have hlhs : cechHorizDiff pull (k + k') c σ₀ = (∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val •
          cechFace pull (k + k') (Fin.cast hn (Fin.castAdd (k' + 1) i)) c σ₀) +
        ∑ j : Fin (k' + 1), (-1 : ℤ) ^ (k + 1 + j.val) •
          cechFace pull (k + k') (Fin.cast hn (Fin.natAdd (k + 1) j)) c σ₀ := by
      rw [cechHorizDiff_apply, ← Fin.sum_congr' _ hn]
      simpa only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_cast] using
        Fin.sum_univ_add (a := k + 1) (b := k' + 1) fun i ↦
          (-1 : ℤ) ^ i.val • cechFace pull (k + k') (Fin.cast hn i) c σ₀
    have hleft (i : Fin (k + 1)) : cechFace pull (k + k')
        (Fin.cast hn (Fin.castAdd (k' + 1) i)) c σ₀ =
          u₀ • (cechFace pull k i.castSucc ω σ₁' * pull σ₁'.totalMorph (η ρ)) := by
      dsimp only [c, σ₀]; refine Fin.cases ?_ (fun r ↦ ?_) i
      · rw [show Fin.cast hn (Fin.castAdd (k' + 1) (0 : Fin (k + 1))) = 0 from Fin.ext rfl,
          Fin.castSucc_zero]; rcases τ₁ with _ | ⟨h₁, tail₁⟩ <;> dsimp only [σ₁']
        · rw [NerveChain.nil_append, NerveChain.cons_cast_succ (Nat.zero_add k').symm,
            NerveChain.snoc_nil, cechFace_zero, cechFace_zero, ← NerveChain.nil_append ρ,
            cechCup_append, NerveChain.totalMorph_nil, hpull_id, Units.smul_def, map_zsmul,
            ← Units.smul_def, map_mul, NerveChain.totalMorph_cons, NerveChain.totalMorph_nil,
            Category.comp_id]
        · rw [NerveChain.cons_append_cons h₁ tail₁ g ρ, NerveChain.snoc_cons, cechFace_zero,
            cechFace_zero, cechCup_append, Units.smul_def, map_zsmul, ← Units.smul_def, map_mul,
            ← hpull_comp, NerveChain.totalMorph_cons]
      · rw [show Fin.cast hn (Fin.castAdd (k' + 1) r.succ) = (Fin.castAdd k' r).castSucc.succ from
          Fin.ext rfl, cechFace_succ_castSucc, NerveChain.composeAt_castAdd_append_cons,
          cechCup_append, Fin.castSucc_succ, cechFace_succ_castSucc,
          NerveChain.totalMorph_composeAt]
    have hright (j : Fin (k' + 1)) : cechFace pull (k + k')
        (Fin.cast hn (Fin.natAdd (k + 1) j)) c σ₀ =
          u₀ • (ω τ₁ * pull τ₁.totalMorph (cechFace pull k' j.succ η (.cons g ρ))) := by
      dsimp only [c, σ₀]; refine Fin.lastCases ?_ (fun r ↦ ?_) j
      · rw [show Fin.cast hn (Fin.natAdd (k + 1) (Fin.last k')) = Fin.last (k + k' + 1) from
          Fin.ext (by simp; omega), show (Fin.last k').succ = Fin.last (k' + 1) from rfl,
          cechFace_last, cechFace_last, NerveChain.initChain_append_succ]
        dsimp only; rw [cechCup_append]
      · rw [show Fin.cast hn (Fin.natAdd (k + 1) r.castSucc) = (Fin.natAdd k r).castSucc.succ from
          Fin.ext (by simp; omega), cechFace_succ_castSucc, NerveChain.composeAt_append_right,
          cechCup_append, cechFace_succ_castSucc]
    change cechHorizDiff pull (k + k') c σ₀ = _; rw [hlhs]; simp_rw [hleft, hright]
    conv_rhs => lhs; rw [cechHorizDiff_apply, Fin.sum_univ_castSucc, add_mul, Finset.sum_mul,
      smul_add, Finset.smul_sum]
    conv_rhs => rhs; rw [cechHorizDiff_apply, Fin.sum_univ_succ, map_add, mul_add, smul_add,
      smul_add, map_sum, Finset.mul_sum, Finset.smul_sum, Finset.smul_sum]
    have hadd {a₁ a₂ b₁ b₂ c₁ c₂ : A x} (h1 : a₁ = a₂) (h2 : b₁ = b₂) (h3 : c₁ + c₂ = 0) :
        a₁ + b₁ = (a₂ + c₁) + (c₂ + b₂) := by
      subst h1 h2; rw [← add_assoc, add_assoc a₁, h3, add_zero]
    refine hadd (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun j _ ↦ ?_) ?_
    · rw [Fin.val_castSucc, zpow_neg_one_smul_eq_negOnePow i.val,
        zpow_neg_one_smul_eq_negOnePow i.val, units_smul_mul_left_cech, smul_comm]
    · rw [zpow_neg_one_smul_eq_negOnePow (k + 1 + j.val), zpow_neg_one_smul_eq_negOnePow j.succ.val,
        Units.smul_def (j.succ.val : ℤ).negOnePow, map_zsmul, ← Units.smul_def,
        mul_units_smul_right_cech, smul_smul, smul_smul, smul_smul,
        show (↑(k + 1 + j.val) : ℤ).negOnePow * u₀ = u₁ * (u₂ * (↑j.succ.val : ℤ).negOnePow) from by
          simp only [u₀, u₁, u₂, ← Int.negOnePow_add, Fin.val_succ, Nat.cast_add, Nat.cast_one]
          exact (Int.negOnePow_eq_iff _ _).mpr ⟨-l, by ring⟩, mul_assoc]
    · dsimp only [σ₁', u₀]
      rw [Fin.val_last, cechFace_last, NerveChain.initChain_snoc, NerveChain.totalMorph_snoc]
      dsimp only; rw [zpow_neg_one_smul_eq_negOnePow (k + 1), Nat.cast_add, Nat.cast_one,
        units_smul_mul_left_cech, smul_smul, ← Int.negOnePow_add, add_comm (l * (k' : ℤ)),
        Fin.val_zero, pow_zero, one_smul, cechFace_zero, ← hpull_comp, smul_smul,
        show u₁ * u₂ = -ub from by
          simp only [u₁, u₂, ub, ← Int.negOnePow_add, ← Int.negOnePow_succ, Nat.cast_add,
            Nat.cast_one]; exact (Int.negOnePow_eq_iff _ _).mpr ⟨l - 1, by ring⟩, Units.neg_smul]
      dsimp only [ub]; exact add_neg_cancel _

/-- `cechHorizDiff` preserves vertical degree `l`, mapping bidegree `(k, l)` to `(k + 1, l)`. -/
theorem isBideg_cechHorizDiff
    (hpull_mem : ∀ {x y : T} (h : x ⟶ y) {p : ℤ} {a : A y}, a ∈ 𝒜 y p → pull h a ∈ 𝒜 x p)
    {k : ℕ} {l : ℤ} {ω : CechCochain T A k} (hω : IsBideg 𝒜 k l ω) :
    IsBideg 𝒜 (k + 1) l (cechHorizDiff pull k ω) := fun _ _ σ ↦ by
  rw [cechHorizDiff_apply]; refine Submodule.sum_mem _ fun i _ ↦ zsmul_mem ?_ _
  refine Fin.cases (by rcases σ with _ | ⟨h₁, tail⟩; exact hpull_mem h₁ (hω tail))
    (fun j ↦ Fin.lastCases ?_ (fun _ ↦ by rw [cechFace_succ_castSucc]; exact hω _) j) i
  rw [show (Fin.last k).succ = Fin.last (k + 1) from rfl, cechFace_last]; exact hω _

/-- `cechVertDiff` raises vertical degree by `1`, mapping bidegree `(k, l)` to `(k, l + 1)`. -/
theorem isBideg_cechVertDiff [∀ t, GradedAlgebra (𝒜 t)] (hd : ∀ t, IsCommDGAlgebra (𝒜 t) (d t))
    {k : ℕ} {l : ℤ} {ω : CechCochain T A k} (hω : IsBideg 𝒜 k l ω) :
    IsBideg 𝒜 k (l + 1) (cechVertDiff d k ω) := fun x _ σ ↦
  zsmul_mem ((hd x).isDGAlgebra.map_mem (hω σ)) _

/-- `cechCup` adds both bidegrees, mapping `(k, l)` and `(k', l')` to `(k + k', l + l')`. -/
theorem isBideg_cechCup [∀ t, GradedAlgebra (𝒜 t)]
    (hpull_mem : ∀ {x y : T} (h : x ⟶ y) {p : ℤ} {a : A y}, a ∈ 𝒜 y p → pull h a ∈ 𝒜 x p)
    {k k' : ℕ} {l l' : ℤ} {ω : CechCochain T A k} {η : CechCochain T A k'}
    (hω : IsBideg 𝒜 k l ω) (hη : IsBideg 𝒜 k' l' η) :
    IsBideg 𝒜 (k + k') (l + l') (cechCup pull k k' l ω η) := fun _ _ σ ↦ by
  rw [cechCup_apply, Units.smul_def]
  exact zsmul_mem (SetLike.mul_mem_graded (hω _) (hpull_mem _ (hη _))) _
end BicomplexIdentities
end PresheafCDGA
end CechBicomplex
/-! ### 2. Abstract CDGA Godbillon–Vey class and gauge/scaling invariance -/
section CDGAGodbillonVey
variable {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
private theorem mul_self_eq_zero_of_mem_one (hcdga : IsCommDGAlgebra 𝒜 d) {x : A} (hx : x ∈ 𝒜 1) :
    x * x = 0 := by
  let _ : IsGradedCommutative 𝒜 := hcdga.isGradedCommutative
  simpa only [sq] using sq_eq_zero_of_odd_of_invertible_two (R := R) odd_one hx

/-- In a CDGA with `2` invertible in `R`, `d ω = α * ω` (`ω, α ∈ 𝒜 1`) forces `ω * d ω = 0`. -/
theorem cdga_mul_diff_eq_zero (hcdga : IsCommDGAlgebra 𝒜 d) {ω α : A} (hω : ω ∈ 𝒜 1)
    (hα : α ∈ 𝒜 1) (hFrob : d ω = α * ω) : ω * d ω = 0 := by
  let _ : IsGradedCommutative 𝒜 := hcdga.isGradedCommutative
  rw [hFrob, ← mul_assoc, mul_comm_neg_of_odd odd_one odd_one hω hα, neg_mul, mul_assoc,
    mul_self_eq_zero_of_mem_one hcdga hω, mul_zero, neg_zero]

/-- In a CDGA with `2` invertible in `R`, `d ω = α * ω` forces `d α * ω = 0` and `ω * d α = 0`. -/
theorem cdga_diff_alpha_mul_omega_eq_zero (hcdga : IsCommDGAlgebra 𝒜 d) {ω α : A} (hω : ω ∈ 𝒜 1)
    (hα : α ∈ 𝒜 1) (hFrob : d ω = α * ω) : d α * ω = 0 ∧ ω * d α = 0 := by
  let _ : IsGradedCommutative 𝒜 := hcdga.isGradedCommutative
  have hd2 : d (d ω) = 0 := hcdga.isDGAlgebra.sq_zero ω
  rw [hFrob, hcdga.isDGAlgebra.leibniz hα ω, Int.negOnePow_one, Units.neg_smul, one_smul, hFrob,
    ← mul_assoc, mul_self_eq_zero_of_mem_one hcdga hα, zero_mul, neg_zero, add_zero] at hd2
  exact ⟨hd2, (IsGradedCommutative.mul_comm_of_even_right even_two hω
    (hcdga.isDGAlgebra.map_mem hα)).trans hd2⟩

/-- **Closedness of the algebraic Godbillon–Vey cocycle** `d (α * d α) = 0`. -/
theorem cdga_godbillonVey_closed (hcdga : IsCommDGAlgebra 𝒜 d) {ω α β : A} (hω : ω ∈ 𝒜 1)
    (hα : α ∈ 𝒜 1) (hFrob : d ω = α * ω) (hCartan : d α = β * ω) : d (α * d α) = 0 := by
  rw [hcdga.isDGAlgebra.leibniz hα (d α), hcdga.isDGAlgebra.sq_zero α, mul_zero, smul_zero,
    add_zero]; (conv_lhs => lhs; rw [hCartan]); rw [mul_assoc,
    (cdga_diff_alpha_mul_omega_eq_zero hcdga hω hα hFrob).2, mul_zero]

/-- The algebraic Godbillon–Vey cocycle `α * d α` belongs to `hcdga.isDGAlgebra.cyclesDeg 3`. -/
theorem cdga_godbillonVey_mem_cyclesDeg (hcdga : IsCommDGAlgebra 𝒜 d) {ω α β : A} (hω : ω ∈ 𝒜 1)
    (hα : α ∈ 𝒜 1) (hFrob : d ω = α * ω) (hCartan : d α = β * ω) :
    (⟨α * d α, hcdga.isDGAlgebra.mem_cycles.mpr
      (cdga_godbillonVey_closed hcdga hω hα hFrob hCartan)⟩ : hcdga.isDGAlgebra.cycles) ∈
      hcdga.isDGAlgebra.cyclesDeg 3 :=
  (IsDGAlgebra.mem_cyclesDeg _).mpr (SetLike.mul_mem_graded hα (hcdga.isDGAlgebra.map_mem hα))

/-- **The algebraic Godbillon–Vey cohomology class** `[α * d α] ∈ H(A)` in a CDGA. -/
noncomputable def cdgaGodbillonVeyClass (hcdga : IsCommDGAlgebra 𝒜 d) {ω α β : A} (hω : ω ∈ 𝒜 1)
    (hα : α ∈ 𝒜 1) (hFrob : d ω = α * ω) (hCartan : d α = β * ω) : hcdga.isDGAlgebra.Cohomology :=
  Ideal.Quotient.mk hcdga.isDGAlgebra.boundaries.asIdeal
    ⟨α * d α, hcdga.isDGAlgebra.mem_cycles.mpr (cdga_godbillonVey_closed hcdga hω hα hFrob hCartan)⟩

theorem cdgaGodbillonVeyClass_def (hcdga : IsCommDGAlgebra 𝒜 d) {ω α β : A} (hω : ω ∈ 𝒜 1)
    (hα : α ∈ 𝒜 1) (hFrob : d ω = α * ω) (hCartan : d α = β * ω) :
    cdgaGodbillonVeyClass hcdga hω hα hFrob hCartan =
      Ideal.Quotient.mk hcdga.isDGAlgebra.boundaries.asIdeal ⟨α * d α,
      hcdga.isDGAlgebra.mem_cycles.mpr (cdga_godbillonVey_closed hcdga hω hα hFrob hCartan)⟩ := rfl

/-- `cdgaGodbillonVeyClass` lies in homogeneous cohomology degree `3`. -/
theorem cdgaGodbillonVeyClass_mem_cohomologyGrading (hcdga : IsCommDGAlgebra 𝒜 d) {ω α β : A}
    (hω : ω ∈ 𝒜 1) (hα : α ∈ 𝒜 1) (hFrob : d ω = α * ω) (hCartan : d α = β * ω) :
    cdgaGodbillonVeyClass hcdga hω hα hFrob hCartan ∈ hcdga.isDGAlgebra.cohomologyGrading 3 :=
  (IsDGAlgebra.mem_cohomologyGrading _).mpr ⟨⟨α * d α, _⟩,
    SetLike.mul_mem_graded hα (hcdga.isDGAlgebra.map_mem hα), rfl⟩

/-- **Gauge-shift coboundary identity** under `α' = α + f * ω` (`f ∈ 𝒜 0`). -/
theorem cdga_godbillonVey_gauge_coboundary (hcdga : IsCommDGAlgebra 𝒜 d) {ω α β f : A}
    (hω : ω ∈ 𝒜 1) (hα : α ∈ 𝒜 1) (hf : f ∈ 𝒜 0) (hFrob : d ω = α * ω) (hCartan : d α = β * ω) :
    let α' := α + f * ω; α' ∈ 𝒜 1 ∧ d ω = α' * ω ∧ d α' = (β + d f + f * α) * ω ∧
      α' * d α' - α * d α = d (-(f * (α * ω))) := by
  let _ : IsGradedCommutative 𝒜 := hcdga.isGradedCommutative; intro α'
  have hα' : α' ∈ 𝒜 1 := add_mem hα (by simpa only [zero_add] using SetLike.mul_mem_graded hf hω)
  have hdf_ω : d (f * ω) = d f * ω + f * (α * ω) := by
    rw [hcdga.isDGAlgebra.toIsNonUnitalDGAlgebra.leibniz_of_mem_zero hf ω, hFrob]
  have hFrob' : d ω = α' * ω := by
    rw [show α' * ω = α * ω + f * (ω * ω) from by simp [α', add_mul, mul_assoc],
      mul_self_eq_zero_of_mem_one hcdga hω, mul_zero, add_zero, hFrob]
  refine ⟨hα', hFrob', by change d (α + f * ω) = _; rw [map_add, hCartan, hdf_ω, add_mul, add_mul,
    mul_assoc, add_assoc], ?_⟩
  have hdf_mem : d f ∈ 𝒜 1 := by simpa only [zero_add] using hcdga.isDGAlgebra.map_mem hf
  rw [show d (-(f * (α * ω))) = α * (d f * ω) from by
      rw [map_neg, hcdga.isDGAlgebra.toIsNonUnitalDGAlgebra.leibniz_of_mem_zero hf (α * ω),
        show d (α * ω) = 0 from hFrob ▸ hcdga.isDGAlgebra.sq_zero ω, mul_zero, add_zero,
        ← mul_assoc, mul_comm_neg_of_odd odd_one odd_one hdf_mem hα, neg_mul, neg_neg, mul_assoc],
    show α' * d α' = α * d α' + f * (ω * d α') from by simp [α', add_mul, mul_assoc],
    (cdga_diff_alpha_mul_omega_eq_zero hcdga hω hα' hFrob').2, mul_zero, add_zero,
    show d α' = d α + (d f * ω + f * (α * ω)) from by change d (α + f * ω) = _; rw [map_add, hdf_ω],
    mul_add α, mul_add α, show α * (f * (α * ω)) = 0 from by
      rw [← mul_assoc, (IsGradedCommutative.commute_of_mem_zero hf α).symm.eq, mul_assoc,
        ← mul_assoc α α ω, mul_self_eq_zero_of_mem_one hcdga hα, zero_mul, mul_zero],
    add_zero, add_sub_cancel_left]

/-- **Gauge invariance of `cdgaGodbillonVeyClass`** under `α ↦ α + f * ω` (`f ∈ 𝒜 0`). -/
theorem cdgaGodbillonVeyClass_gauge_invariant (hcdga : IsCommDGAlgebra 𝒜 d) {ω α β β' f : A}
    (hω : ω ∈ 𝒜 1) (hα : α ∈ 𝒜 1) (hf : f ∈ 𝒜 0) (hFrob : d ω = α * ω) (hCartan : d α = β * ω)
    (hα' : α + f * ω ∈ 𝒜 1) (hFrob' : d ω = (α + f * ω) * ω) (hCartan' : d (α + f * ω) = β' * ω) :
    cdgaGodbillonVeyClass hcdga hω hα' hFrob' hCartan' =
      cdgaGodbillonVeyClass hcdga hω hα hFrob hCartan := by
  rw [cdgaGodbillonVeyClass_def, cdgaGodbillonVeyClass_def, ← sub_eq_zero, ← map_sub,
    hcdga.isDGAlgebra.quotientMk_eq_zero_iff, IsDGAlgebra.mem_boundaries]
  exact ⟨-(f * (α * ω)),
    (cdga_godbillonVey_gauge_coboundary hcdga hω hα hf hFrob hCartan).2.2.2.symm⟩

/-- **Unit-scaling coboundary identity** under `ω ↦ u * ω` (`u * uInv = 1`, `uInv * u = 1`). -/
theorem cdga_godbillonVey_scale_coboundary (hcdga : IsCommDGAlgebra 𝒜 d) {ω α β u uInv : A}
    (hω : ω ∈ 𝒜 1) (hFrob : d ω = α * ω) (hCartan : d α = β * ω) (hu : u ∈ 𝒜 0) (huInv : uInv ∈ 𝒜 0)
    (hu_mul : u * uInv = 1) (huInv_mul : uInv * u = 1) :
    let ω' := u * ω; let η := uInv * d u; let α' := α + η
    ω' ∈ 𝒜 1 ∧ η ∈ 𝒜 1 ∧ d η = 0 ∧ d ω' = α' * ω' ∧ d α' = (uInv * β) * ω' ∧
      α' * d α' - α * d α = d (-(η * α)) := by
  let _ : IsGradedCommutative 𝒜 := hcdga.isGradedCommutative; intro ω' η α'
  have hω'_mem : ω' ∈ 𝒜 1 := by simpa only [zero_add] using SetLike.mul_mem_graded hu hω
  have hdu_mem : d u ∈ 𝒜 1 := by simpa only [zero_add] using hcdga.isDGAlgebra.map_mem hu
  have hη_mem : η ∈ 𝒜 1 := by simpa only [zero_add] using SetLike.mul_mem_graded huInv hdu_mem
  have hu_η : u * η = d u := by simp [η, ← mul_assoc, hu_mul]
  have hdη : d η = 0 := by
    have h0 : d (d u) = 0 := hcdga.isDGAlgebra.sq_zero u
    rw [← hu_η, hcdga.isDGAlgebra.toIsNonUnitalDGAlgebra.leibniz_of_mem_zero hu η, ← hu_η,
      mul_assoc, mul_self_eq_zero_of_mem_one hcdga hη_mem, mul_zero, zero_add] at h0
    rw [← one_mul (d η), ← huInv_mul, mul_assoc, h0, mul_zero]
  refine ⟨hω'_mem, hη_mem, hdη, ?_, ?_, ?_⟩
  · change d (u * ω) = (α + η) * (u * ω)
    rw [hcdga.isDGAlgebra.toIsNonUnitalDGAlgebra.leibniz_of_mem_zero hu ω, ← hu_η, hFrob, add_mul,
      ← mul_assoc α u ω, ← mul_assoc η u ω, (IsGradedCommutative.commute_of_mem_zero hu α).symm.eq,
      (IsGradedCommutative.commute_of_mem_zero hu η).symm.eq]; simp only [mul_assoc, add_comm]
  · change d (α + η) = (uInv * β) * (u * ω)
    rw [map_add, hdη, add_zero, hCartan, mul_assoc uInv β (u * ω), ← mul_assoc β u ω,
      (IsGradedCommutative.commute_of_mem_zero hu β).symm.eq, mul_assoc u β ω, ← mul_assoc uInv,
      huInv_mul, one_mul]
  · rw [show d α' = d α from by change d (α + η) = d α; rw [map_add, hdη, add_zero],
      show α' * d α - α * d α = η * d α from by simp [α', add_mul], map_neg,
      hcdga.isDGAlgebra.leibniz hη_mem α, hdη, zero_mul, zero_add, Int.negOnePow_one,
      Units.neg_smul, one_smul, neg_neg]

/-- **Scaling invariance of `cdgaGodbillonVeyClass`** under `ω ↦ u * ω` (`u * uInv = 1`). -/
theorem cdgaGodbillonVeyClass_scale_invariant (hcdga : IsCommDGAlgebra 𝒜 d) {ω α β u uInv : A}
    (hω : ω ∈ 𝒜 1) (hα : α ∈ 𝒜 1) (hFrob : d ω = α * ω) (hCartan : d α = β * ω) (hu : u ∈ 𝒜 0)
    (huInv : uInv ∈ 𝒜 0) (hu_mul : u * uInv = 1) (huInv_mul : uInv * u = 1) :
    let sc := cdga_godbillonVey_scale_coboundary hcdga hω hFrob hCartan hu huInv hu_mul huInv_mul
    cdgaGodbillonVeyClass hcdga sc.1 (add_mem hα sc.2.1) sc.2.2.2.1 sc.2.2.2.2.1 =
      cdgaGodbillonVeyClass hcdga hω hα hFrob hCartan := by
  intro sc; rw [cdgaGodbillonVeyClass_def, cdgaGodbillonVeyClass_def, ← sub_eq_zero, ← map_sub,
    hcdga.isDGAlgebra.quotientMk_eq_zero_iff, IsDGAlgebra.mem_boundaries]
  exact ⟨-((uInv * d u) * α), sc.2.2.2.2.2.symm⟩
end CDGAGodbillonVey
/-! ### 3. Explicit `𝔰𝔩₂(ℚ)` Chevalley–Eilenberg witness and Čech–de Rham bicomplex witness -/
section Sl2Witness
open TauCeti.ExteriorAlgebra
private abbrev Sl2Ext := ExteriorAlgebra ℚ (Fin 3 → ℚ)

/-- The cohomological `ℤ`-grading on `ExteriorAlgebra ℚ (Fin 3 → ℚ)` for `𝔰𝔩₂(ℚ)`. -/
abbrev sl2CEGrading : ℤ → Submodule ℚ (ExteriorAlgebra ℚ (Fin 3 → ℚ)) := integerGrading ℚ _

/-- Standard coframe generators `sl2Theta 0 = θ_H`, `sl2Theta 1 = θ_E`, `sl2Theta 2 = θ_F`. -/
def sl2Theta (i : Fin 3) : ExteriorAlgebra ℚ (Fin 3 → ℚ) := ExteriorAlgebra.ι ℚ (Pi.single i 1)

theorem sl2Theta_def (i : Fin 3) : sl2Theta i = ExteriorAlgebra.ι ℚ (Pi.single i 1) := rfl

@[simp] theorem sl2Theta_mem_one (i : Fin 3) : sl2Theta i ∈ sl2CEGrading 1 :=
  ι_mem_integerGrading_one _

@[simp] private theorem sl2Theta_mul_self (i : Fin 3) : sl2Theta i * sl2Theta i = 0 :=
  ExteriorAlgebra.ι_sq_zero _

private theorem theta_anticomm (i j : Fin 3) :
    sl2Theta i * sl2Theta j = -(sl2Theta j * sl2Theta i) :=
  mul_comm_neg_of_odd odd_one odd_one (sl2Theta_mem_one i) (sl2Theta_mem_one j)

/-- The **Chevalley–Eilenberg differential** of `𝔰𝔩₂(ℚ)` on `ExteriorAlgebra ℚ (Fin 3 → ℚ)`. -/
def sl2CEDiff : ExteriorAlgebra ℚ (Fin 3 → ℚ) →ₗ[ℚ] ExteriorAlgebra ℚ (Fin 3 → ℚ) :=
  LinearMap.mulLeft ℚ (-(sl2Theta 1 * sl2Theta 2)) ∘ₗ
      CliffordAlgebra.contractLeft (Q := 0) (LinearMap.proj 0) +
    LinearMap.mulLeft ℚ ((-2 : ℚ) • (sl2Theta 0 * sl2Theta 1)) ∘ₗ
      CliffordAlgebra.contractLeft (Q := 0) (LinearMap.proj 1) +
    LinearMap.mulLeft ℚ ((2 : ℚ) • (sl2Theta 0 * sl2Theta 2)) ∘ₗ
      CliffordAlgebra.contractLeft (Q := 0) (LinearMap.proj 2)

theorem sl2CEDiff_def : sl2CEDiff = LinearMap.mulLeft ℚ (-(sl2Theta 1 * sl2Theta 2)) ∘ₗ
      CliffordAlgebra.contractLeft (Q := 0) (LinearMap.proj 0) +
    LinearMap.mulLeft ℚ ((-2 : ℚ) • (sl2Theta 0 * sl2Theta 1)) ∘ₗ
      CliffordAlgebra.contractLeft (Q := 0) (LinearMap.proj 1) +
    LinearMap.mulLeft ℚ ((2 : ℚ) • (sl2Theta 0 * sl2Theta 2)) ∘ₗ
      CliffordAlgebra.contractLeft (Q := 0) (LinearMap.proj 2) := rfl

@[simp, grind =] theorem sl2CEDiff_theta_zero :
    sl2CEDiff (sl2Theta 0) = -(sl2Theta 1 * sl2Theta 2) := by
  simp [sl2CEDiff_def, sl2Theta_def, CliffordAlgebra.contractLeft_ι]

@[simp, grind =] theorem sl2CEDiff_theta_one :
    sl2CEDiff (sl2Theta 1) = (-2 : ℚ) • (sl2Theta 0 * sl2Theta 1) := by
  simp [sl2CEDiff_def, sl2Theta_def, CliffordAlgebra.contractLeft_ι]

@[simp, grind =] theorem sl2CEDiff_theta_two :
    sl2CEDiff (sl2Theta 2) = (2 : ℚ) • (sl2Theta 0 * sl2Theta 2) := by
  simp [sl2CEDiff_def, sl2Theta_def, CliffordAlgebra.contractLeft_ι]

private theorem isGradedDerivation_term (c : ℚ) (i j k : Fin 3) : IsGradedDerivation sl2CEGrading 1
    (LinearMap.mulLeft ℚ (c • (sl2Theta i * sl2Theta j)) ∘ₗ
      CliffordAlgebra.contractLeft (Q := 0) (LinearMap.proj k)) where
  map_mem {p _} hx := by
    simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply,
      show (1 + 1 : ℤ) + (p - 1) = p + 1 by ring] using SetLike.mul_mem_graded
      (Submodule.smul_mem _ c (SetLike.mul_mem_graded (sl2Theta_mem_one i) (sl2Theta_mem_one j)))
      (contractLeft_mem_integerGrading _ hx)
  leibniz {_ a} ha _ := by
    have hc : sl2Theta i * sl2Theta j * a = a * sl2Theta i * sl2Theta j := by
      rw [mul_assoc, sl2Theta_def, sl2Theta_def,
        ExteriorAlgebra.ι_mul_eq_involute_mul (Pi.single j 1), ← mul_assoc,
        ExteriorAlgebra.ι_mul_eq_involute_mul (Pi.single i 1), CliffordAlgebra.involute_involute]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, CliffordAlgebra.contractLeft_mul,
      involute_of_mem_integerGrading ha, mul_add, one_mul, smul_mul_assoc, mul_smul_comm,
      ← mul_assoc, hc]

private theorem isGradedDerivation_sl2CEDiff : IsGradedDerivation sl2CEGrading 1 sl2CEDiff :=
  (((neg_one_smul ℚ (sl2Theta 1 * sl2Theta 2)) ▸ isGradedDerivation_term (-1) 1 2 0).add
    (isGradedDerivation_term (-2) 0 1 1)).add (isGradedDerivation_term 2 0 2 2)

/-- Every degree-`2` element of the `𝔰𝔩₂(ℚ)` CE algebra is closed (`d (Λ²) = 0`). -/
theorem sl2CEDiff_eq_zero_on_deg2 {x : ExteriorAlgebra ℚ (Fin 3 → ℚ)} (hx : x ∈ sl2CEGrading 2) :
    sl2CEDiff x = 0 := by
  have hd1 {a b : Sl2Ext} (ha : a ∈ sl2CEGrading 1) :
      sl2CEDiff (a * b) = sl2CEDiff a * b - a * sl2CEDiff b := by
    rw [isGradedDerivation_sl2CEDiff.leibniz ha, one_mul, Int.negOnePow_one, Units.neg_smul,
      one_smul, sub_eq_add_neg]
  have hd01 : sl2CEDiff (sl2Theta 0 * sl2Theta 1) = 0 := by
    rw [hd1 (sl2Theta_mem_one 0), sl2CEDiff_theta_zero, sl2CEDiff_theta_one, neg_mul, mul_assoc,
      theta_anticomm 2 1, mul_neg, ← mul_assoc (sl2Theta 1), sl2Theta_mul_self, zero_mul, neg_zero,
      neg_zero, mul_smul_comm, ← mul_assoc (sl2Theta 0), sl2Theta_mul_self, zero_mul, smul_zero,
      sub_zero]
  have hd02 : sl2CEDiff (sl2Theta 0 * sl2Theta 2) = 0 := by
    rw [hd1 (sl2Theta_mem_one 0), sl2CEDiff_theta_zero, sl2CEDiff_theta_two, neg_mul, mul_assoc,
      sl2Theta_mul_self, mul_zero, neg_zero, mul_smul_comm, ← mul_assoc (sl2Theta 0),
      sl2Theta_mul_self, zero_mul, smul_zero, sub_zero]
  have hd12 : sl2CEDiff (sl2Theta 1 * sl2Theta 2) = 0 := by
    rw [hd1 (sl2Theta_mem_one 1), sl2CEDiff_theta_one, sl2CEDiff_theta_two, smul_mul_assoc,
      mul_smul_comm, ← mul_assoc (sl2Theta 1), theta_anticomm 1 0, neg_mul, smul_neg,
      sub_neg_eq_add, mul_assoc]; norm_num
  have hι (u : Fin 3 → ℚ) :
      ExteriorAlgebra.ι ℚ u = u 0 • sl2Theta 0 + u 1 • sl2Theta 1 + u 2 • sl2Theta 2 := by
    conv_lhs => rw [show u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 + u 2 • Pi.single 2 1 from by
      ext i; fin_cases i <;> simp]
    simp [map_add, map_smul, sl2Theta_def]
  have hx2 : x ∈ ⋀[ℚ]^2 (Fin 3 → ℚ) := by
    have hx' : x ∈ integerGrading ℚ (Fin 3 → ℚ) (2 : ℕ) := hx; rwa [integerGrading_natCast] at hx'
  clear hx; rw [← ExteriorAlgebra.ιMulti_span_fixedDegree] at hx2
  induction hx2 using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨v, rfl⟩ := hy; rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply]
    simp only [ExteriorAlgebra.ιMulti_zero_apply, mul_one, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one]; rw [hι (v 0), hι (v 1)]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
      sl2Theta_mul_self, theta_anticomm 1 0, theta_anticomm 2 0, theta_anticomm 2 1, map_zero,
      map_neg, hd01, hd02, hd12, neg_zero, smul_zero, add_zero]
  | zero => exact map_zero _ | add _ _ _ _ ih1 ih2 => rw [map_add, ih1, ih2, add_zero]
  | smul _ _ _ ih => rw [map_smul, ih, smul_zero]

/-- `(ExteriorAlgebra ℚ (Fin 3 → ℚ), sl2CEGrading, sl2CEDiff)` is a CDGA over `ℚ`. -/
theorem isCommDGAlgebra_sl2CE : IsCommDGAlgebra sl2CEGrading sl2CEDiff := by
  refine ⟨isDGAlgebra_iff_isGradedDerivation_and_sq_zero.mpr ⟨isGradedDerivation_sl2CEDiff, ?_⟩,
    inferInstance⟩
  have hsq : IsGradedDerivation sl2CEGrading (1 + 1) (sl2CEDiff ∘ₗ sl2CEDiff) := by
    have h2 := (isGradedDerivation_sl2CEDiff.gradedEndBracket isGradedDerivation_sl2CEDiff).smul
      (2⁻¹ : ℚ); rwa [gradedEndBracket_self_of_odd odd_one, two_nsmul, smul_add, ← add_smul,
      show (2⁻¹ + 2⁻¹ : ℚ) = 1 by norm_num, one_smul] at h2
  intro x; induction x using ExteriorAlgebra.induction with
  | algebraMap _ => rw [isGradedDerivation_sl2CEDiff.map_algebraMap, map_zero]
  | ι m =>
    exact sl2CEDiff_eq_zero_on_deg2
      (isGradedDerivation_sl2CEDiff.map_mem (ι_mem_integerGrading_one m))
  | mul a b iha ihb =>
    simpa only [LinearMap.comp_apply, iha, ihb, zero_mul, mul_zero, add_zero] using
      hsq.mul_of_even ⟨1, rfl⟩ a b
  | add _ _ iha ihb => rw [map_add, map_add, iha, ihb, add_zero]

private theorem sl2Volume_ne_zero : sl2Theta 0 * sl2Theta 1 * sl2Theta 2 ≠ 0 := fun h0 ↦ by
  let c (i : Fin 3) := CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℚ (Fin 3 → ℚ)))
    (LinearMap.proj i)
  have hval : ExteriorAlgebra.algebraMapInv
      (c 2 (c 1 (c 0 (sl2Theta 0 * (sl2Theta 1 * sl2Theta 2))))) = 1 := by
    simp [c, sl2Theta_def, CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι]
  rw [← mul_assoc, h0, map_zero, map_zero, map_zero, map_zero] at hval; exact zero_ne_one hval

/-- **Non-vanishing Godbillon–Vey witness on `𝔰𝔩₂(ℚ)`**: for `ω = θ_E`, `α = -2 θ_H`, and
`β = -2 θ_F`, `α * d α = (-4) • (θ_H * θ_E * θ_F)` and `cdgaGodbillonVeyClass ≠ 0`. -/
theorem sl2CE_godbillonVeyClass_ne_zero :
    let ω := sl2Theta 1; let α := (-2 : ℚ) • sl2Theta 0; let β := (-2 : ℚ) • sl2Theta 2
    ∃ (hFrob : sl2CEDiff ω = α * ω) (hCartan : sl2CEDiff α = β * ω),
      α * sl2CEDiff α = (-4 : ℚ) • (sl2Theta 0 * sl2Theta 1 * sl2Theta 2) ∧
      cdgaGodbillonVeyClass isCommDGAlgebra_sl2CE (sl2Theta_mem_one 1)
        (Submodule.smul_mem _ (-2 : ℚ) (sl2Theta_mem_one 0)) hFrob hCartan ≠ 0 := by
  intro ω α β; have hFrob : sl2CEDiff ω = α * ω := by simp [ω, α]
  have hCartan : sl2CEDiff α = β * ω := by
    simp only [α, β, ω, map_smul, sl2CEDiff_theta_zero, smul_neg, smul_mul_assoc,
      theta_anticomm 2 1]
  have hgv_form : α * sl2CEDiff α = (-4 : ℚ) • (sl2Theta 0 * sl2Theta 1 * sl2Theta 2) := by
    simp only [α, map_smul, sl2CEDiff_theta_zero, smul_neg, mul_neg, smul_mul_smul_comm, mul_assoc]
    norm_num
  refine ⟨hFrob, hCartan, hgv_form, fun hzero ↦ ?_⟩
  rw [cdgaGodbillonVeyClass_def, isCommDGAlgebra_sl2CE.isDGAlgebra.quotientMk_eq_zero_iff,
    IsDGAlgebra.mem_boundaries, LinearMap.mem_range] at hzero
  obtain ⟨y, hy⟩ := hzero; have hy_val : sl2CEDiff y = α * sl2CEDiff α := hy
  have hα1 : α ∈ sl2CEGrading 1 := Submodule.smul_mem _ (-2 : ℚ) (sl2Theta_mem_one 0)
  have hy_deg3 : sl2CEDiff y ∈ sl2CEGrading 3 :=
    hy_val ▸ SetLike.mul_mem_graded hα1 (isCommDGAlgebra_sl2CE.isDGAlgebra.map_mem hα1)
  have hcomm := isCommDGAlgebra_sl2CE.isDGAlgebra.toIsNonUnitalDGAlgebra.map_decompose 2 y
  rw [show (2 : ℤ) + 1 = 3 by norm_num, DirectSum.decompose_of_mem_same sl2CEGrading hy_deg3,
    sl2CEDiff_eq_zero_on_deg2 (DirectSum.decompose sl2CEGrading y 2).2] at hcomm
  rw [← hcomm, hgv_form] at hy_val
  exact sl2Volume_ne_zero ((smul_eq_zero.mp hy_val.symm).resolve_left (by norm_num))

/-- `(ExteriorAlgebra ℚ (Fin 3 → ℚ), sl2CEGrading, 0)` is a CDGA with zero differential. -/
theorem isCommDGAlgebra_sl2CE_zero : IsCommDGAlgebra sl2CEGrading 0 :=
  ⟨isDGAlgebra_zero sl2CEGrading, inferInstance⟩

/-- **Vanishing Godbillon–Vey witness** on `(ExteriorAlgebra ℚ (Fin 3 → ℚ), d = 0)` with `α = 0`. -/
theorem sl2CE_zero_godbillonVeyClass_eq_zero :
    cdgaGodbillonVeyClass isCommDGAlgebra_sl2CE_zero (sl2Theta_mem_one 1) (zero_mem _)
      (by simp) (zero_mul (sl2Theta 1)).symm = 0 := by
  rw [cdgaGodbillonVeyClass_def, isCommDGAlgebra_sl2CE_zero.isDGAlgebra.quotientMk_eq_zero_iff,
    IsDGAlgebra.mem_boundaries]; exact ⟨0, by simp⟩

/-- **Nontrivial Čech–de Rham bicomplex witness** over `Fin 2` with constant presheaf `sl2CE`. -/
theorem finTwo_sl2CE_bicomplex_witness :
    let A : Fin 2 → Type := fun _ ↦ ExteriorAlgebra ℚ (Fin 3 → ℚ)
    let pull : ∀ {x y : Fin 2}, (x ⟶ y) → A y →ₐ[ℚ] A x := fun _ ↦ AlgHom.id ℚ _
    let d : ∀ t : Fin 2, A t →ₗ[ℚ] A t := fun _ ↦ sl2CEDiff
    ∃ c : CechCochain (Fin 2) A 0, IsBideg (fun _ ↦ sl2CEGrading) 0 1 c ∧
      cechHorizDiff pull 0 c ≠ 0 ∧ cechVertDiff d 0 c ≠ 0 ∧
      cechHorizDiff pull 0 (cechVertDiff d 0 c) ≠ 0 ∧
      cechHorizDiff pull 1 (cechHorizDiff pull 0 c) = 0 ∧
      cechVertDiff d 0 (cechVertDiff d 0 c) = 0 ∧
      cechHorizDiff pull 0 (cechVertDiff d 0 c) +
        cechVertDiff d 1 (cechHorizDiff pull 0 c) = 0 := by
  intro A pull d; let c : CechCochain (Fin 2) A 0 := fun x _ _ ↦ if x = 0 then 0 else sl2Theta 0
  have hc_deg : IsBideg (fun _ ↦ sl2CEGrading) 0 1 c := fun x _ _ ↦ by
    rcases eq_or_ne x 0 with rfl | hx <;> simp [c, zero_mem, *]
  let σ₀₁ : NerveChain (Fin 2) 1 0 1 := .cons (homOfLE (by decide)) (.nil 1)
  have hδ0 (f : CechCochain (Fin 2) A 0) :
      cechHorizDiff pull 0 f σ₀₁ = f (.nil 1) - f (.nil 0) := by
    rw [cechHorizDiff_apply, Fin.sum_univ_two]; change (-1 : ℤ) ^ 0 • cechFace pull 0 0 f σ₀₁ +
      (-1 : ℤ) ^ 1 • cechFace pull 0 (Fin.last 1) f σ₀₁ = _
    rw [cechFace_zero, cechFace_last]; simp [σ₀₁, pull, sub_eq_add_neg]
  have hθH_ne : sl2Theta 0 ≠ 0 := fun h ↦ sl2Volume_ne_zero (by rw [h, zero_mul, zero_mul])
  have hEF_ne : sl2Theta 1 * sl2Theta 2 ≠ 0 := fun h ↦
    sl2Volume_ne_zero (by rw [mul_assoc, h, mul_zero])
  refine ⟨c, hc_deg,
    fun h ↦ hθH_ne (by simpa [hδ0, c] using congrArg (fun f : CechCochain _ _ 1 ↦ f σ₀₁) h),
    fun h ↦ by have h' := congrArg (fun f : CechCochain _ _ 0 ↦ f (.nil 1)) h
               rw [cechVertDiff_apply, CechCochain.zero_apply] at h'; dsimp only [A, d, c] at h'
               exact hEF_ne (by simpa using h'),
    fun h ↦ by have h' := congrArg (fun f : CechCochain _ _ 1 ↦ f σ₀₁) h
               rw [hδ0, CechCochain.zero_apply, cechVertDiff_apply, cechVertDiff_apply] at h'
               dsimp only [A, d, c] at h'; exact hEF_ne (by simpa using h'),
    cechHorizDiff_comp_eq_zero (fun _ _ _ ↦ rfl) 0 c,
    cechVertDiff_comp_eq_zero (fun _ ↦ isCommDGAlgebra_sl2CE) 0 c,
    cechHorizDiff_cechVertDiff_anticomm (fun _ _ ↦ rfl) 0 c⟩
end Sl2Witness
end TauCeti.Manifold
