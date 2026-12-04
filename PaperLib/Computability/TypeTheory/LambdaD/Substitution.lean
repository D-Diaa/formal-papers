/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TypeTheory.LambdaD.AlphaEq

import Mathlib.Data.Nat.Notation

/-!
# Capture-Avoiding Substitution in $\lambda D$

This module defines simultaneous capture-avoiding substitution `substEnv` and single-variable
substitution `subst` on named $\lambda D$ expressions, and proves their core metatheoretic
properties modulo $\alpha$-equivalence (`PaperLib.LambdaD.AlphaEq`): free-variable
characterization, permutation equivariance, congruence, identity/vacuous-substitution laws,
composition, Barendregt's substitution lemma, and parameter-renaming invariance. All declarations
live in `namespace PaperLib.LambdaD` and are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.LambdaD.substLookup`, `PaperLib.LambdaD.avoidMax`, `PaperLib.LambdaD.binderTarget`,
  `PaperLib.LambdaD.substEnv`, `PaperLib.LambdaD.subst`, `PaperLib.LambdaD.permMap`,
  `PaperLib.LambdaD.compEnv`: simultaneous and single-variable capture-avoiding substitution.
- `PaperLib.LambdaD.freeVar_substEnv_iff`: exact characterization of free variables under
  `substEnv`.
- `PaperLib.LambdaD.alphaEq_perm_substEnv`, `PaperLib.LambdaD.alphaEq_perm_subst`: equivariance
  of substitution under variable permutations up to $\alpha$-equivalence.
- `PaperLib.LambdaD.alphaEq_substEnv_congr`, `PaperLib.LambdaD.alphaEq_subst_congr`: congruence
  modulo $\alpha$-equivalence.
- `PaperLib.LambdaD.substEnv_comp`, `PaperLib.LambdaD.subst_comm`: composition law and
  Barendregt's substitution commutation lemma.
- `PaperLib.LambdaD.alphaEq_substEnv_perm_of_subset`: invariance of parameter instantiation under
  variable permutation of closed-parameter expressions.

## References

* Rob Nederpelt and Herman Geuvers, *Type Theory and Formal Proof: An Introduction*,
  Cambridge University Press, 2014, doi:10.1017/cbo9781139567725, ISBN 978-1-107-03650-5,
  Zbl 1317.03001.
* Henk P. Barendregt, *The Lambda Calculus: Its Syntax and Semantics*, Revised ed., Studies in
  Logic and the Foundations of Mathematics, Vol. 103, North-Holland Publishing Co., 1984,
  ISBN 0-444-87508-5, Zbl 0551.03007.
-/

public section

namespace PaperLib.LambdaD

section Substitution

private lemma mem_of_lookup_eq_some {σ : List (ℕ × Expr)} {x : ℕ} {v : Expr}
    (h : σ.lookup x = some v) : (x, v) ∈ σ := by
  induction σ with
  | nil => cases h
  | cons p ps ih =>
    rcases p with ⟨k, w⟩
    simp only [List.lookup_cons] at h
    split at h
    · rename_i heq
      simp only [beq_iff_eq] at heq
      cases h
      subst heq
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- Simultaneous substitution lookup returning the mapped expression or `.var x` when absent. -/
@[expose]
def substLookup (σ : List (ℕ × Expr)) (x : ℕ) : Expr :=
  (σ.lookup x).getD (.var x)

/-- Definitional unfolding of `PaperLib.LambdaD.substLookup`. -/
lemma substLookup_def (σ : List (ℕ × Expr)) (x : ℕ) :
    substLookup σ x = (σ.lookup x).getD (.var x) := rfl

/-- Empty substitution environment maps every variable `x` to `.var x`. -/
@[simp, grind =]
lemma substLookup_nil (x : ℕ) : substLookup [] x = .var x := rfl

/-- Head match lookup in a substitution list. -/
@[simp]
lemma substLookup_cons_eq (x : ℕ) (U : Expr) (σ : List (ℕ × Expr)) :
    substLookup ((x, U) :: σ) x = U := by
  simp [substLookup_def]

/-- Head mismatch lookup in a substitution list. -/
lemma substLookup_cons_ne {x y : ℕ} (hxy : x ≠ y) (U : Expr) (σ : List (ℕ × Expr)) :
    substLookup ((y, U) :: σ) x = substLookup σ x := by
  simp [substLookup_def, List.lookup, beq_false_of_ne hxy]

/-- Filtering `y` out of a substitution list leaves lookups at `x ≠ y` unchanged and resets `y`
to `.var y`. -/
lemma substLookup_filter_ne (σ : List (ℕ × Expr)) (x y : ℕ) :
    substLookup (σ.filter (fun p ↦ p.1 != y)) x =
      if x = y then .var y else substLookup σ x := by
  induction σ with
  | nil =>
    simp only [List.filter_nil, substLookup_nil]
    split_ifs with hxy
    · subst hxy; rfl
    · rfl
  | cons p ps ih =>
    rcases p with ⟨k, v⟩
    by_cases hky : k = y
    · subst hky
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ih]
      split_ifs with hxy
      · subst hxy; rfl
      · exact (substLookup_cons_ne hxy v ps).symm
    · have hne : (k != y) = true := bne_iff_ne.mpr hky
      simp only [List.filter_cons, hne, ↓reduceIte]
      by_cases hxk : x = k
      · subst hxk; simp [hky]
      · rw [substLookup_cons_ne hxk, substLookup_cons_ne hxk, ih]

/-- Upper bound strictly below the fresh binder index chosen by `substEnv` to avoid capture. -/
@[expose]
def avoidMax (σ : List (ℕ × Expr)) (B : Expr) : ℕ :=
  max B.maxFreeVar (σ.foldr (fun p acc ↦ max (max p.1 p.2.maxFreeVar) acc) 0)

private lemma le_avoidMax_left (σ : List (ℕ × Expr)) (B : Expr) :
    B.maxFreeVar ≤ avoidMax σ B :=
  Nat.le_max_left _ _

private lemma le_avoidMax_mem {σ : List (ℕ × Expr)} {B : Expr} {k : ℕ} {v : Expr}
    (hp : (k, v) ∈ σ) : max k v.maxFreeVar ≤ avoidMax σ B := by
  refine Nat.le_trans ?_ (Nat.le_max_right B.maxFreeVar _)
  induction σ with
  | nil => cases hp
  | cons q qs ih =>
    simp only [List.mem_cons] at hp
    simp only [List.foldr_cons]
    rcases hp with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

/-- Canonical binder index chosen during capture-avoiding substitution under filtered environment
`σ'`. -/
@[expose]
def binderTarget (σ' : List (ℕ × Expr)) (y : ℕ) (B : Expr) : ℕ :=
  if σ'.any (fun p ↦ p.2.freeVars.contains y) then avoidMax σ' B + 1 else y

/-- Definitional unfolding of `PaperLib.LambdaD.binderTarget`. -/
lemma binderTarget_def (σ' : List (ℕ × Expr)) (y : ℕ) (B : Expr) :
    binderTarget σ' y B =
      if σ'.any (fun p ↦ p.2.freeVars.contains y) then avoidMax σ' B + 1 else y := rfl

/-- When `y` does not occur free in any substitution entry in `σ'`, `binderTarget` keeps `y`. -/
@[simp]
lemma binderTarget_of_all_not_mem {σ' : List (ℕ × Expr)} {y : ℕ} {B : Expr}
    (h : ∀ p ∈ σ', y ∉ p.2.freeVars) :
    binderTarget σ' y B = y := by
  simp only [binderTarget_def, List.any_eq_true, List.elem_eq_mem, decide_eq_true_eq]
  split_ifs with h'
  · rcases h' with ⟨p, hp, hm⟩
    exact False.elim (h p hp hm)
  · rfl

private lemma binderTarget_not_mem_keys (σ : List (ℕ × Expr)) (y : ℕ) (B : Expr) :
    ∀ p ∈ σ.filter (fun q ↦ q.1 != y),
      p.1 ≠ binderTarget (σ.filter (fun q ↦ q.1 != y)) y B := by
  intro p hp
  simp only [List.mem_filter, bne_iff_ne] at hp
  simp only [binderTarget]
  split_ifs
  · have hle := le_avoidMax_mem (σ := σ.filter (fun q ↦ q.1 != y)) (B := B)
      (List.mem_filter.mpr ⟨hp.1, bne_iff_ne.mpr hp.2⟩)
    omega
  · exact hp.2

private lemma binderTarget_not_freeVar_val (σ : List (ℕ × Expr)) (y : ℕ) (B : Expr) :
    ∀ p ∈ σ.filter (fun q ↦ q.1 != y),
      ¬ p.2.FreeVar (binderTarget (σ.filter (fun q ↦ q.1 != y)) y B) := by
  intro p hp hfv
  simp only [binderTarget] at hfv
  split_ifs at hfv with hcond
  · have hle := Expr.le_maxFreeVar_of_freeVar hfv
    have hm := le_avoidMax_mem (σ := σ.filter (fun q ↦ q.1 != y)) (B := B) hp
    omega
  · simp only [List.any_eq_true, List.elem_eq_mem, decide_eq_true_eq, not_exists, not_and] at hcond
    exact hcond p hp hfv

private lemma binderTarget_eq_or_not_free (σ' : List (ℕ × Expr)) (y : ℕ) (B : Expr) :
    binderTarget σ' y B = y ∨ ¬ B.FreeVar (binderTarget σ' y B) := by
  simp only [binderTarget]
  split_ifs
  · right
    intro hfv
    have hle := Expr.le_maxFreeVar_of_freeVar hfv
    have hm := le_avoidMax_left σ' B
    omega
  · exact Or.inl rfl

/-- Total capture-avoiding simultaneous substitution on $\lambda D$ expressions. -/
@[expose]
def substEnv (σ : List (ℕ × Expr)) (e : Expr) : Expr :=
  match e with
  | .var x => substLookup σ x
  | .const c => .const c
  | .star => .star
  | .box => .box
  | .app A B => .app (substEnv σ A) (substEnv σ B)
  | .lam y A B =>
    let σ' := σ.filter (fun p ↦ p.1 != y)
    let y' := binderTarget σ' y B
    let B' := if y' = y then B else swapVar y y' B
    .lam y' (substEnv σ A) (substEnv σ' B')
  | .pi y A B =>
    let σ' := σ.filter (fun p ↦ p.1 != y)
    let y' := binderTarget σ' y B
    let B' := if y' = y then B else swapVar y y' B
    .pi y' (substEnv σ A) (substEnv σ' B')
  | .constApp c args =>
    .constApp c (args.attach.map fun ⟨a, _⟩ ↦ substEnv σ a)
termination_by e.size
decreasing_by
  · simp; omega
  · simp; omega
  · simp; omega
  · split_ifs <;> simp [size_swapVar] <;> omega
  · simp; omega
  · split_ifs <;> simp [size_swapVar] <;> omega
  · exact Expr.size_lt_constApp_of_mem ‹_›

/-- Single-variable capture-avoiding substitution $e[x := U]$ on $\lambda D$ expressions. -/
@[expose]
def subst (x : ℕ) (U e : Expr) : Expr :=
  substEnv [(x, U)] e

/-- Definitional unfolding of `PaperLib.LambdaD.subst`. -/
lemma subst_def (x : ℕ) (U e : Expr) : subst x U e = substEnv [(x, U)] e := rfl

/-- Simultaneous substitution on a variable `.var x`. -/
@[simp, grind =]
lemma substEnv_var (σ : List (ℕ × Expr)) (x : ℕ) :
    substEnv σ (.var x) = substLookup σ x := by
  rw [substEnv]

/-- Simultaneous substitution leaves `.const c` unchanged. -/
@[simp, grind =]
lemma substEnv_const (σ : List (ℕ × Expr)) (c : ℕ) :
    substEnv σ (.const c) = .const c := by
  rw [substEnv]

/-- Simultaneous substitution leaves `*` unchanged. -/
@[simp, grind =]
lemma substEnv_star (σ : List (ℕ × Expr)) : substEnv σ .star = .star := by
  rw [substEnv]

/-- Simultaneous substitution leaves `□` unchanged. -/
@[simp, grind =]
lemma substEnv_box (σ : List (ℕ × Expr)) : substEnv σ .box = .box := by
  rw [substEnv]

/-- Simultaneous substitution distributes over application. -/
@[simp, grind =]
lemma substEnv_app (σ : List (ℕ × Expr)) (A B : Expr) :
    substEnv σ (.app A B) = .app (substEnv σ A) (substEnv σ B) := by
  rw [substEnv]

/-- Simultaneous substitution distributes over parameterized constant application. -/
@[simp, grind =]
lemma substEnv_constApp (σ : List (ℕ × Expr)) (c : ℕ) (args : List Expr) :
    substEnv σ (.constApp c args) = .constApp c (args.map (substEnv σ)) := by
  rw [substEnv]
  congr 1
  induction args with
  | nil => rfl
  | cons a as _ => simp [List.attach]

/-- Simultaneous substitution unfolding on a $\lambda$-abstraction. -/
lemma substEnv_lam (σ : List (ℕ × Expr)) (y : ℕ) (A B : Expr) :
    substEnv σ (.lam y A B) =
      let σ' := σ.filter (fun p ↦ p.1 != y)
      let y' := binderTarget σ' y B
      let B' := if y' = y then B else swapVar y y' B
      .lam y' (substEnv σ A) (substEnv σ' B') := by
  rw [substEnv]

/-- Simultaneous substitution unfolding on a $\Pi$-type. -/
lemma substEnv_pi (σ : List (ℕ × Expr)) (y : ℕ) (A B : Expr) :
    substEnv σ (.pi y A B) =
      let σ' := σ.filter (fun p ↦ p.1 != y)
      let y' := binderTarget σ' y B
      let B' := if y' = y then B else swapVar y y' B
      .pi y' (substEnv σ A) (substEnv σ' B') := by
  rw [substEnv]

/-- Non-capturing simultaneous substitution on a $\lambda$-abstraction. -/
@[simp]
lemma substEnv_lam_of_not_free {σ : List (ℕ × Expr)} {y : ℕ} {A B : Expr}
    (h : ∀ p ∈ σ.filter (fun q ↦ q.1 != y), y ∉ p.2.freeVars) :
    substEnv σ (.lam y A B) =
      .lam y (substEnv σ A) (substEnv (σ.filter (fun p ↦ p.1 != y)) B) := by
  rw [substEnv_lam]
  dsimp only
  rw [binderTarget_of_all_not_mem h]
  simp

/-- Non-capturing simultaneous substitution on a $\Pi$-type. -/
@[simp]
lemma substEnv_pi_of_not_free {σ : List (ℕ × Expr)} {y : ℕ} {A B : Expr}
    (h : ∀ p ∈ σ.filter (fun q ↦ q.1 != y), y ∉ p.2.freeVars) :
    substEnv σ (.pi y A B) =
      .pi y (substEnv σ A) (substEnv (σ.filter (fun p ↦ p.1 != y)) B) := by
  rw [substEnv_pi]
  dsimp only
  rw [binderTarget_of_all_not_mem h]
  simp

/-- Single substitution at the matching variable returns `U`. -/
@[simp, grind =]
lemma subst_var_self (x : ℕ) (U : Expr) : subst x U (.var x) = U := by
  simp [subst_def]

/-- Single substitution at a distinct variable `y ≠ x` leaves `.var y` unchanged. -/
lemma subst_var_ne {x y : ℕ} (hyx : y ≠ x) (U : Expr) : subst x U (.var y) = .var y := by
  simp [subst_def, substLookup_cons_ne hyx]

/-- Single substitution leaves `.const c` unchanged. -/
@[simp, grind =]
lemma subst_const (x : ℕ) (U : Expr) (c : ℕ) : subst x U (.const c) = .const c := by
  simp [subst_def]

/-- Single substitution leaves `*` unchanged. -/
@[simp, grind =]
lemma subst_star (x : ℕ) (U : Expr) : subst x U .star = .star := by
  simp [subst_def]

/-- Single substitution leaves `□` unchanged. -/
@[simp, grind =]
lemma subst_box (x : ℕ) (U : Expr) : subst x U .box = .box := by
  simp [subst_def]

/-- Single substitution distributes over application. -/
@[simp, grind =]
lemma subst_app (x : ℕ) (U A B : Expr) :
    subst x U (.app A B) = .app (subst x U A) (subst x U B) := by
  simp [subst_def]

/-- Single substitution distributes over parameterized constant application. -/
@[simp, grind =]
lemma subst_constApp (x : ℕ) (U : Expr) (c : ℕ) (args : List Expr) :
    subst x U (.constApp c args) = .constApp c (args.map (subst x U)) := by
  simp [subst_def]

private lemma binderTarget_singleton_of_not_free {x w : ℕ} {U B : Expr}
    (hwU : ¬ U.FreeVar w) : binderTarget [(x, U)] w B = w := by
  simp only [binderTarget, List.any_cons, List.any_nil, Bool.or_false]
  split_ifs with h
  · exfalso
    have hmem : w ∈ U.freeVars := by simpa [List.elem_eq_mem] using h
    exact hwU hmem
  · rfl

/-- Single substitution distributes structurally over a $\lambda$-binder whose bound variable is
distinct from `x` and not free in `U`. -/
theorem subst_lam_of_fresh {x w : ℕ} {U A B : Expr} (hwx : w ≠ x) (hwU : ¬ U.FreeVar w) :
    subst x U (.lam w A B) = .lam w (subst x U A) (subst x U B) := by
  rw [subst_def, substEnv]
  have hfilt : List.filter (fun p ↦ p.1 != w) [(x, U)] = [(x, U)] := by
    simp [bne_iff_ne, hwx.symm]
  rw [hfilt, binderTarget_singleton_of_not_free hwU]
  simp [subst_def]

/-- Single substitution distributes structurally over a $\Pi$-binder whose bound variable is
distinct from `x` and not free in `U`. -/
theorem subst_pi_of_fresh {x w : ℕ} {U A B : Expr} (hwx : w ≠ x) (hwU : ¬ U.FreeVar w) :
    subst x U (.pi w A B) = .pi w (subst x U A) (subst x U B) := by
  rw [subst_def, substEnv]
  have hfilt : List.filter (fun p ↦ p.1 != w) [(x, U)] = [(x, U)] := by
    simp [bne_iff_ne, hwx.symm]
  rw [hfilt, binderTarget_singleton_of_not_free hwU]
  simp [subst_def]

private lemma substEnv_lam_unfold (σ : List (ℕ × Expr)) (y : ℕ) (A B : Expr) :
    substEnv σ (.lam y A B) =
      .lam (binderTarget (σ.filter (fun p ↦ p.1 != y)) y B) (substEnv σ A)
        (substEnv (σ.filter (fun p ↦ p.1 != y))
          (if binderTarget (σ.filter (fun p ↦ p.1 != y)) y B = y
            then B else swapVar y (binderTarget (σ.filter (fun p ↦ p.1 != y)) y B) B)) := by
  rw [substEnv]

private lemma substEnv_pi_unfold (σ : List (ℕ × Expr)) (y : ℕ) (A B : Expr) :
    substEnv σ (.pi y A B) =
      .pi (binderTarget (σ.filter (fun p ↦ p.1 != y)) y B) (substEnv σ A)
        (substEnv (σ.filter (fun p ↦ p.1 != y))
          (if binderTarget (σ.filter (fun p ↦ p.1 != y)) y B = y
            then B else swapVar y (binderTarget (σ.filter (fun p ↦ p.1 != y)) y B) B)) := by
  rw [substEnv]

/-- Permuting the substitution environment simultaneously with a variable permutation. -/
@[expose]
def permMap (π : Equiv.Perm ℕ) (σ : List (ℕ × Expr)) : List (ℕ × Expr) :=
  σ.map fun p ↦ (π p.1, p.2.perm π)

@[simp]
lemma permMap_nil (π : Equiv.Perm ℕ) : permMap π [] = [] := rfl

@[simp]
lemma permMap_cons (π : Equiv.Perm ℕ) (k : ℕ) (v : Expr) (σ : List (ℕ × Expr)) :
    permMap π ((k, v) :: σ) = (π k, v.perm π) :: permMap π σ := rfl

/-- Permuting variables commutes with filtering a bound variable `y` from an environment. -/
lemma permMap_filter_ne (π : Equiv.Perm ℕ) (σ : List (ℕ × Expr)) (y : ℕ) :
    permMap π (σ.filter (fun p ↦ p.1 != y)) =
      (permMap π σ).filter (fun p ↦ p.1 != π y) := by
  induction σ with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k, v⟩
    simp only [List.filter_cons, permMap_cons, bne_iff_ne]
    by_cases hky : k = y
    · simp [hky, ih]
    · simp [hky, π.injective.ne hky, ih]

/-- Looking up `π x` in `permMap π σ` equals permuting the lookup of `x` in `σ` by `π`. -/
lemma substLookup_permMap (π : Equiv.Perm ℕ) (σ : List (ℕ × Expr)) (x : ℕ) :
    substLookup (permMap π σ) (π x) = (substLookup σ x).perm π := by
  induction σ with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨k, v⟩
    by_cases hxk : x = k
    · subst hxk; simp [substLookup_cons_eq]
    · rw [substLookup_cons_ne hxk, permMap_cons, substLookup_cons_ne (π.injective.ne hxk), ih]

/-- Permuting a zipped variable-expression substitution list maps `π` across keys and
`Expr.perm π` across values. -/
lemma permMap_zip (π : Equiv.Perm ℕ) (xs : List ℕ) (args : List Expr) :
    permMap π (xs.zip args) = (xs.map π).zip (args.map (Expr.perm π)) := by
  induction xs generalizing args with
  | nil => simp
  | cons a as ih =>
    cases args with
    | nil => simp
    | cons b bs => simp [permMap_cons, ih]

private lemma substLookup_not_mem_keys {σ : List (ℕ × Expr)} {z : ℕ}
    (hz : ∀ p ∈ σ, p.1 ≠ z) : substLookup σ z = .var z := by
  induction σ with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k, v⟩
    have hzk : z ≠ k := (hz (k, v) (by simp)).symm
    rw [substLookup_cons_ne hzk]
    exact ih fun q hq ↦ hz q (by simp [hq])

private lemma freeVar_binder_substEnv (σ : List (ℕ × Expr)) (y : ℕ) (B : Expr) (z : ℕ)
    (ihB : ∀ u, (substEnv (σ.filter (fun p ↦ p.1 != y))
      (if binderTarget (σ.filter (fun p ↦ p.1 != y)) y B = y
        then B else swapVar y (binderTarget (σ.filter (fun p ↦ p.1 != y)) y B) B)).FreeVar u ↔
      ∃ x, (if binderTarget (σ.filter (fun p ↦ p.1 != y)) y B = y
        then B else swapVar y (binderTarget (σ.filter (fun p ↦ p.1 != y)) y B) B).FreeVar x ∧
        (substLookup (σ.filter (fun p ↦ p.1 != y)) x).FreeVar u) :
    (substEnv (σ.filter (fun p ↦ p.1 != y))
      (if binderTarget (σ.filter (fun p ↦ p.1 != y)) y B = y
        then B else swapVar y (binderTarget (σ.filter (fun p ↦ p.1 != y)) y B) B)).FreeVar z ∧
      z ≠ binderTarget (σ.filter (fun p ↦ p.1 != y)) y B ↔
    ∃ x, (B.FreeVar x ∧ x ≠ y) ∧ (substLookup σ x).FreeVar z := by
  set σ' := σ.filter (fun p ↦ p.1 != y)
  set y' := binderTarget σ' y B
  set B' := if y' = y then B else swapVar y y' B
  rw [ihB z]
  have hy'_nkeys : ∀ p ∈ σ', p.1 ≠ y' := binderTarget_not_mem_keys σ y B
  have hy'_nvals : ∀ p ∈ σ', ¬ p.2.FreeVar y' := binderTarget_not_freeVar_val σ y B
  have hy'_B : y' = y ∨ ¬ B.FreeVar y' := binderTarget_eq_or_not_free σ' y B
  constructor
  · rintro ⟨⟨x, hxB', hxz⟩, hzy'⟩
    have hxy' : x ≠ y' := by
      rintro rfl
      rw [substLookup_not_mem_keys hy'_nkeys, Expr.freeVar_var_iff] at hxz
      exact hzy' hxz
    have hxB : B.FreeVar (Equiv.swap y y' x) := by
      dsimp [B'] at hxB'
      split_ifs at hxB' with heq
      · simpa [heq] using hxB'
      · rwa [freeVar_swapVar_iff] at hxB'
    have hne_y : x ≠ y := by
      intro hxy_eq
      by_cases hyy' : y' = y
      · exact hxy' (hxy_eq.trans hyy'.symm)
      · have hnfv : ¬ B.FreeVar y' := hy'_B.resolve_left hyy'
        dsimp [B'] at hxB'
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyy'] at hxB'
        rw [hxy_eq, freeVar_swapVar_iff, Equiv.swap_apply_left] at hxB'
        exact hnfv hxB'
    have hx_eq : Equiv.swap y y' x = x := Equiv.swap_apply_of_ne_of_ne hne_y hxy'
    rw [hx_eq] at hxB
    have hlu : substLookup σ' x = substLookup σ x := by
      rw [substLookup_filter_ne, ite_eq_right_iff.mpr fun h ↦ absurd h hne_y]
    exact ⟨x, ⟨hxB, hne_y⟩, hlu ▸ hxz⟩
  · rintro ⟨x, ⟨hxB, hxy⟩, hxz⟩
    have hxy' : x ≠ y' := by
      rintro rfl
      rcases hy'_B with heq | hnfv
      · exact hxy heq
      · exact hnfv hxB
    have hlu : substLookup σ' x = substLookup σ x := by
      rw [substLookup_filter_ne, ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
    have hzy' : z ≠ y' := by
      rintro rfl
      rw [← hlu] at hxz
      cases hlook : σ'.lookup x with
      | none =>
        simp only [substLookup_def, hlook, Option.getD_none, Expr.freeVar_var_iff] at hxz
        exact hxy' hxz.symm
      | some v =>
        have hmem := mem_of_lookup_eq_some hlook
        simp only [substLookup_def, hlook, Option.getD_some] at hxz
        exact hy'_nvals (x, v) hmem hxz
    have hxB' : B'.FreeVar x := by
      dsimp [B']
      split_ifs
      · exact hxB
      · rw [freeVar_swapVar_iff, Equiv.swap_apply_of_ne_of_ne hxy hxy']
        exact hxB
    exact ⟨⟨x, hxB', hlu ▸ hxz⟩, hzy'⟩

/-- Free variables of `substEnv σ e` are precisely the free variables of `substLookup σ x` for
free variables `x` of `e`. -/
theorem freeVar_substEnv_iff (σ : List (ℕ × Expr)) (e : Expr) (z : ℕ) :
    (substEnv σ e).FreeVar z ↔ ∃ x, e.FreeVar x ∧ (substLookup σ x).FreeVar z := by
  induction hn : e.size using Nat.strongRecOn generalizing σ e z with
  | ind n ih =>
    subst hn
    cases e with
    | var x =>
      simp only [substEnv_var, Expr.freeVar_var_iff]
      exact ⟨fun h ↦ ⟨x, rfl, h⟩, fun ⟨_, rfl, h⟩ ↦ h⟩
    | const c => simp
    | star => simp
    | box => simp
    | app A B =>
      simp only [substEnv_app, Expr.freeVar_app_iff,
        ih A.size (by simp; omega) σ A z rfl,
        ih B.size (by simp; omega) σ B z rfl]
      constructor
      · rintro (⟨x, hx, hx'⟩ | ⟨x, hx, hx'⟩)
        · exact ⟨x, Or.inl hx, hx'⟩
        · exact ⟨x, Or.inr hx, hx'⟩
      · rintro ⟨x, hx | hx, hx'⟩
        · exact Or.inl ⟨x, hx, hx'⟩
        · exact Or.inr ⟨x, hx, hx'⟩
    | lam y A B =>
      rw [substEnv_lam_unfold, Expr.freeVar_lam_iff]
      conv_rhs => simp only [Expr.freeVar_lam_iff]
      have hB'_size :
          (if binderTarget (σ.filter (fun p ↦ p.1 != y)) y B = y
            then B else swapVar y (binderTarget (σ.filter (fun p ↦ p.1 != y)) y B) B).size <
          (Expr.lam y A B).size := by
        split_ifs <;> simp <;> omega
      rw [ih A.size (by simp; omega) σ A z rfl,
        freeVar_binder_substEnv σ y B z fun u ↦ ih _ hB'_size _ _ u rfl]
      constructor
      · rintro (⟨x, hx, hxz⟩ | ⟨x, hx, hxz⟩)
        · exact ⟨x, Or.inl hx, hxz⟩
        · exact ⟨x, Or.inr hx, hxz⟩
      · rintro ⟨x, hx | hx, hxz⟩
        · exact Or.inl ⟨x, hx, hxz⟩
        · exact Or.inr ⟨x, hx, hxz⟩
    | pi y A B =>
      rw [substEnv_pi_unfold, Expr.freeVar_pi_iff]
      conv_rhs => simp only [Expr.freeVar_pi_iff]
      have hB'_size :
          (if binderTarget (σ.filter (fun p ↦ p.1 != y)) y B = y
            then B else swapVar y (binderTarget (σ.filter (fun p ↦ p.1 != y)) y B) B).size <
          (Expr.pi y A B).size := by
        split_ifs <;> simp <;> omega
      rw [ih A.size (by simp; omega) σ A z rfl,
        freeVar_binder_substEnv σ y B z fun u ↦ ih _ hB'_size _ _ u rfl]
      constructor
      · rintro (⟨x, hx, hxz⟩ | ⟨x, hx, hxz⟩)
        · exact ⟨x, Or.inl hx, hxz⟩
        · exact ⟨x, Or.inr hx, hxz⟩
      · rintro ⟨x, hx | hx, hxz⟩
        · exact Or.inl ⟨x, hx, hxz⟩
        · exact Or.inr ⟨x, hx, hxz⟩
    | constApp c args =>
      simp only [substEnv_constApp, Expr.freeVar_constApp_iff]
      constructor
      · rintro ⟨b, hb, hbz⟩
        rw [List.mem_map] at hb
        rcases hb with ⟨a, ha, rfl⟩
        have hlt := Expr.size_lt_constApp_of_mem (c := c) ha
        obtain ⟨x, hx, hxz⟩ := (ih a.size hlt σ a z rfl).mp hbz
        exact ⟨x, ⟨a, ha, hx⟩, hxz⟩
      · rintro ⟨x, ⟨a, ha, hx⟩, hxz⟩
        have hlt := Expr.size_lt_constApp_of_mem (c := c) ha
        exact ⟨substEnv σ a, List.mem_map.mpr ⟨a, ha, rfl⟩,
          (ih a.size hlt σ a z rfl).mpr ⟨x, hx, hxz⟩⟩

private def binderAvoidList (σ : List (ℕ × Expr)) : List ℕ :=
  σ.map Prod.fst ++ (σ.map (fun p ↦ p.2.freeVars)).flatten

private lemma mem_binderAvoidList_of_key {σ : List (ℕ × Expr)} {p : ℕ × Expr} (hp : p ∈ σ) :
    p.1 ∈ binderAvoidList σ := by
  simp only [binderAvoidList, List.mem_append, List.mem_map]
  exact Or.inl ⟨p, hp, rfl⟩

private lemma mem_binderAvoidList_of_freeVar {σ : List (ℕ × Expr)} {p : ℕ × Expr} (hp : p ∈ σ)
    {z : ℕ} (hz : p.2.FreeVar z) : z ∈ binderAvoidList σ := by
  simp only [binderAvoidList, List.mem_append, List.mem_flatten, List.mem_map]
  exact Or.inr ⟨p.2.freeVars, ⟨p, hp, rfl⟩, hz⟩

private lemma substLookup_perm_binder_eq {σ : List (ℕ × Expr)} {y₁ z : ℕ} {x : ℕ}
    (h1 : ∀ p ∈ σ, p.1 ≠ y₁) (h2 : ∀ p ∈ σ, p.1 ≠ z)
    (hv1 : ∀ p ∈ σ, ¬ p.2.FreeVar y₁) (hv2 : ∀ p ∈ σ, ¬ p.2.FreeVar z) :
    AlphaEq (substLookup (permMap (Equiv.swap y₁ z) σ) x) (substLookup σ x) := by
  induction σ with
  | nil => simp [AlphaEq.refl]
  | cons p ps ih =>
    rcases p with ⟨k, v⟩
    have hky₁ : k ≠ y₁ := h1 (k, v) (by simp)
    have hkz : k ≠ z := h2 (k, v) (by simp)
    have hvk₁ : ¬ v.FreeVar y₁ := hv1 (k, v) (by simp)
    have hvkz : ¬ v.FreeVar z := hv2 (k, v) (by simp)
    have hswk : Equiv.swap y₁ z k = k := Equiv.swap_apply_of_ne_of_ne hky₁ hkz
    simp only [permMap_cons, hswk]
    by_cases hxk : x = k
    · subst hxk
      simp only [substLookup_cons_eq]
      refine alphaEq_perm_of_idOn_freeVars fun u hu ↦ ?_
      have huy₁ : u ≠ y₁ := fun heq ↦ hvk₁ (heq ▸ hu)
      have huz : u ≠ z := fun heq ↦ hvkz (heq ▸ hu)
      exact Equiv.swap_apply_of_ne_of_ne huy₁ huz
    · rw [substLookup_cons_ne hxk, substLookup_cons_ne hxk]
      exact ih (fun q hq ↦ h1 q (by simp [hq])) (fun q hq ↦ h2 q (by simp [hq]))
        (fun q hq ↦ hv1 q (by simp [hq])) (fun q hq ↦ hv2 q (by simp [hq]))

private lemma permMap_mul (π₁ π₂ : Equiv.Perm ℕ) (σ : List (ℕ × Expr)) :
    permMap (π₁ * π₂) σ = permMap π₁ (permMap π₂ σ) := by
  simp only [permMap, List.map_map]
  congr 1
  funext ⟨k, v⟩
  simp [Expr.perm_mul]

private lemma substEnv_binder_perm1 (y : ℕ) (B : Expr) (π : Equiv.Perm ℕ) (σ : List (ℕ × Expr))
    (ih1 : ∀ (e : Expr), e.size = B.size →
      ∀ (ρ : Equiv.Perm ℕ) (τ : List (ℕ × Expr)),
        AlphaEq ((substEnv τ e).perm ρ) (substEnv (permMap ρ τ) (e.perm ρ)))
    (ih2 : ∀ (ρ₁ ρ₂ : Equiv.Perm ℕ) (τ₁ τ₂ : List (ℕ × Expr)),
      (∀ x ∈ B.freeVars, AlphaEq (substLookup τ₁ (ρ₁ x)) (substLookup τ₂ (ρ₂ x))) →
      AlphaEq (substEnv τ₁ (B.perm ρ₁)) (substEnv τ₂ (B.perm ρ₂))) :
    let σ₁ := σ.filter (fun p ↦ p.1 != y)
    let y₁ := binderTarget σ₁ y B
    let B₁ := if y₁ = y then B else swapVar y y₁ B
    let τ := permMap π σ
    let τ₁ := τ.filter (fun p ↦ p.1 != π y)
    let y₂ := binderTarget τ₁ (π y) (B.perm π)
    let B₂ := if y₂ = π y then B.perm π else swapVar (π y) y₂ (B.perm π)
    ∀ z ∉ (π y :: π y₁ :: y₂ :: (B.freeVars.map π ++ binderAvoidList τ₁)),
      AlphaEq (swapVar (π y₁) z ((substEnv σ₁ B₁).perm π))
        (swapVar y₂ z (substEnv τ₁ B₂)) := by
  intro σ₁ y₁ B₁ τ τ₁ y₂ B₂ z hz
  have hτ₁ : τ₁ = permMap π σ₁ := (permMap_filter_ne π σ y).symm
  have hy₁_nkeys : ∀ p ∈ σ₁, p.1 ≠ y₁ := binderTarget_not_mem_keys σ y B
  have hy₁_nvals : ∀ p ∈ σ₁, ¬ p.2.FreeVar y₁ := binderTarget_not_freeVar_val σ y B
  have hy₁_B : y₁ = y ∨ ¬ B.FreeVar y₁ := binderTarget_eq_or_not_free σ₁ y B
  have hy₂_nkeys : ∀ p ∈ τ₁, p.1 ≠ y₂ := binderTarget_not_mem_keys τ (π y) (B.perm π)
  have hy₂_nvals : ∀ p ∈ τ₁, ¬ p.2.FreeVar y₂ :=
    binderTarget_not_freeVar_val τ (π y) (B.perm π)
  have hy₂_B : y₂ = π y ∨ ¬ (B.perm π).FreeVar y₂ :=
    binderTarget_eq_or_not_free τ₁ (π y) (B.perm π)
  have hz_nBπ : z ∉ B.freeVars.map π := fun hm ↦ hz (by simp [hm])
  have hz_nτ₁ : z ∉ binderAvoidList τ₁ := fun hm ↦ hz (by simp [hm])
  have hL_pull :
      swapVar (π y₁) z ((substEnv σ₁ B₁).perm π) =
        (substEnv σ₁ B₁).perm (Equiv.swap (π y₁) z * π) := by
    simp [swapVar_def, Expr.perm_mul]
  have hB₁_size : B₁.size = B.size := by dsimp [B₁]; split_ifs <;> simp
  have hL_ih1 := ih1 B₁ hB₁_size (Equiv.swap (π y₁) z * π) σ₁
  have hR_pull :
      swapVar y₂ z (substEnv τ₁ B₂) = (substEnv τ₁ B₂).perm (Equiv.swap y₂ z) := rfl
  have hB₂_size : B₂.size = B.size := by dsimp [B₂]; split_ifs <;> simp
  have hR_ih1 := ih1 B₂ hB₂_size (Equiv.swap y₂ z) τ₁
  rw [hL_pull, hR_pull]
  refine AlphaEq.trans hL_ih1 (AlphaEq.trans ?_ hR_ih1.symm)
  set ρ₁ : Equiv.Perm ℕ := Equiv.swap (π y₁) z * π * (if y₁ = y then 1 else Equiv.swap y y₁)
  set ρ₂ : Equiv.Perm ℕ := Equiv.swap y₂ z * (if y₂ = π y then 1 else Equiv.swap (π y) y₂) * π
  have hB₁_perm : B₁.perm (Equiv.swap (π y₁) z * π) = B.perm ρ₁ := by
    dsimp [B₁, ρ₁]
    split_ifs <;> simp [swapVar_def, Expr.perm_mul, mul_assoc]
  have hB₂_perm : B₂.perm (Equiv.swap y₂ z) = B.perm ρ₂ := by
    dsimp [B₂, ρ₂]
    split_ifs <;> simp [swapVar_def, Expr.perm_mul, mul_assoc]
  rw [hB₁_perm, hB₂_perm]
  refine ih2 ρ₁ ρ₂ _ _ fun u huB ↦ ?_
  by_cases huy : u = y
  · subst huy
    have hρ₁u : ρ₁ u = z := by dsimp [ρ₁]; split_ifs with heq <;> simp [heq]
    have hρ₂u : ρ₂ u = z := by dsimp [ρ₂]; split_ifs with heq <;> simp [heq]
    rw [hρ₁u, hρ₂u]
    have hτL_nkeys : ∀ p ∈ permMap (Equiv.swap (π y₁) z * π) σ₁, p.1 ≠ z := by
      rintro p hp; rw [permMap, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      have hπq_not : π q.1 ≠ π y₁ := π.injective.ne (hy₁_nkeys q hq)
      have hπq_mem : (π q.1, q.2.perm π) ∈ τ₁ := by
        rw [hτ₁, permMap, List.mem_map]; exact ⟨q, hq, rfl⟩
      have hπq_nez : π q.1 ≠ z := fun heq ↦ hz_nτ₁ (heq ▸ mem_binderAvoidList_of_key hπq_mem)
      simp [Equiv.swap_apply_of_ne_of_ne hπq_not hπq_nez, hπq_nez]
    have hτR_nkeys : ∀ p ∈ permMap (Equiv.swap y₂ z) τ₁, p.1 ≠ z := by
      rintro p hp; rw [permMap, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      have hq_ney₂ : q.1 ≠ y₂ := hy₂_nkeys q hq
      have hq_nez : q.1 ≠ z := fun heq ↦ hz_nτ₁ (heq ▸ mem_binderAvoidList_of_key hq)
      simp [Equiv.swap_apply_of_ne_of_ne hq_ney₂ hq_nez, hq_nez]
    rw [substLookup_not_mem_keys hτL_nkeys, substLookup_not_mem_keys hτR_nkeys]
  · have huy₁ : u ≠ y₁ := by
      intro hu_eq
      rcases hy₁_B with heq | hnfv
      · exact huy (hu_eq.trans heq)
      · exact hnfv (hu_eq ▸ huB)
    have hπuy₂ : π u ≠ y₂ := by
      intro hπu_eq
      rcases hy₂_B with heq | hnfv
      · exact huy (π.injective (hπu_eq.trans heq))
      · exact hnfv (hπu_eq ▸ (Expr.freeVar_perm_iff.mpr (by simpa using huB)))
    have hπuz : π u ≠ z := fun heq ↦ hz_nBπ (List.mem_map.mpr ⟨u, huB, heq⟩)
    have hρ₁u : ρ₁ u = π u := by
      dsimp [ρ₁]; split_ifs with heq
      · simp [Equiv.swap_apply_of_ne_of_ne (π.injective.ne (heq ▸ huy)) hπuz]
      · simp [Equiv.swap_apply_of_ne_of_ne huy huy₁,
          Equiv.swap_apply_of_ne_of_ne (π.injective.ne huy₁) hπuz]
    have hρ₂u : ρ₂ u = π u := by
      dsimp [ρ₂]; split_ifs with heq
      · simp [Equiv.swap_apply_of_ne_of_ne hπuy₂ hπuz]
      · simp [Equiv.swap_apply_of_ne_of_ne (π.injective.ne huy) hπuy₂,
          Equiv.swap_apply_of_ne_of_ne hπuy₂ hπuz]
    rw [hρ₁u, hρ₂u, permMap_mul, ← hτ₁]
    have h_nπy₁ : ∀ q ∈ τ₁, q.1 ≠ π y₁ := by
      intro q hq; rw [hτ₁, permMap, List.mem_map] at hq
      rcases hq with ⟨r, hr, rfl⟩
      exact π.injective.ne (hy₁_nkeys r hr)
    have h_nz : ∀ q ∈ τ₁, q.1 ≠ z := fun q hq heq ↦ hz_nτ₁ (heq ▸ mem_binderAvoidList_of_key hq)
    have hv_nπy₁ : ∀ q ∈ τ₁, ¬ q.2.FreeVar (π y₁) := by
      intro q hq hfv; rw [hτ₁, permMap, List.mem_map] at hq
      rcases hq with ⟨r, hr, rfl⟩
      rw [Expr.freeVar_perm_iff] at hfv
      have hfv' : r.2.FreeVar y₁ := by simpa using hfv
      exact hy₁_nvals r hr hfv'
    have hv_nz : ∀ q ∈ τ₁, ¬ q.2.FreeVar z := fun q hq hfv ↦
      hz_nτ₁ (mem_binderAvoidList_of_freeVar hq hfv)
    exact AlphaEq.trans (substLookup_perm_binder_eq h_nπy₁ h_nz hv_nπy₁ hv_nz)
      (substLookup_perm_binder_eq hy₂_nkeys h_nz hy₂_nvals hv_nz).symm

private lemma substEnv_binder_perm2 (y : ℕ) (B : Expr) (π₁ π₂ : Equiv.Perm ℕ)
    (σ₁ σ₂ : List (ℕ × Expr))
    (hagree : ∀ x ∈ B.freeVars, x ≠ y → AlphaEq (substLookup σ₁ (π₁ x)) (substLookup σ₂ (π₂ x)))
    (ih1 : ∀ (e : Expr), e.size = B.size →
      ∀ (ρ : Equiv.Perm ℕ) (τ : List (ℕ × Expr)),
        AlphaEq ((substEnv τ e).perm ρ) (substEnv (permMap ρ τ) (e.perm ρ)))
    (ih2 : ∀ (ρ₁ ρ₂ : Equiv.Perm ℕ) (τ₁ τ₂ : List (ℕ × Expr)),
      (∀ x ∈ B.freeVars, AlphaEq (substLookup τ₁ (ρ₁ x)) (substLookup τ₂ (ρ₂ x))) →
      AlphaEq (substEnv τ₁ (B.perm ρ₁)) (substEnv τ₂ (B.perm ρ₂))) :
    let σ₁' := σ₁.filter (fun p ↦ p.1 != π₁ y)
    let σ₂' := σ₂.filter (fun p ↦ p.1 != π₂ y)
    let y₁ := binderTarget σ₁' (π₁ y) (B.perm π₁)
    let y₂ := binderTarget σ₂' (π₂ y) (B.perm π₂)
    let B₁ := if y₁ = π₁ y then B.perm π₁ else swapVar (π₁ y) y₁ (B.perm π₁)
    let B₂ := if y₂ = π₂ y then B.perm π₂ else swapVar (π₂ y) y₂ (B.perm π₂)
    ∀ z ∉ (y₁ :: y₂ :: π₁ y :: π₂ y ::
        (B.freeVars.map π₁ ++ B.freeVars.map π₂ ++ binderAvoidList σ₁' ++ binderAvoidList σ₂')),
      AlphaEq (swapVar y₁ z (substEnv σ₁' B₁)) (swapVar y₂ z (substEnv σ₂' B₂)) := by
  intro σ₁' σ₂' y₁ y₂ B₁ B₂ z hz
  have hy₁_nkeys : ∀ p ∈ σ₁', p.1 ≠ y₁ := binderTarget_not_mem_keys σ₁ (π₁ y) (B.perm π₁)
  have hy₁_nvals : ∀ p ∈ σ₁', ¬ p.2.FreeVar y₁ :=
    binderTarget_not_freeVar_val σ₁ (π₁ y) (B.perm π₁)
  have hy₁_B : y₁ = π₁ y ∨ ¬ (B.perm π₁).FreeVar y₁ :=
    binderTarget_eq_or_not_free σ₁' (π₁ y) (B.perm π₁)
  have hy₂_nkeys : ∀ p ∈ σ₂', p.1 ≠ y₂ := binderTarget_not_mem_keys σ₂ (π₂ y) (B.perm π₂)
  have hy₂_nvals : ∀ p ∈ σ₂', ¬ p.2.FreeVar y₂ :=
    binderTarget_not_freeVar_val σ₂ (π₂ y) (B.perm π₂)
  have hy₂_B : y₂ = π₂ y ∨ ¬ (B.perm π₂).FreeVar y₂ :=
    binderTarget_eq_or_not_free σ₂' (π₂ y) (B.perm π₂)
  have hz_nB₁ : z ∉ B.freeVars.map π₁ := fun hm ↦ hz (by simp [hm])
  have hz_nB₂ : z ∉ B.freeVars.map π₂ := fun hm ↦ hz (by simp [hm])
  have hz_nσ₁ : z ∉ binderAvoidList σ₁' := fun hm ↦ hz (by simp [hm])
  have hz_nσ₂ : z ∉ binderAvoidList σ₂' := fun hm ↦ hz (by simp [hm])
  have hL_pull : swapVar y₁ z (substEnv σ₁' B₁) = (substEnv σ₁' B₁).perm (Equiv.swap y₁ z) := rfl
  have hR_pull : swapVar y₂ z (substEnv σ₂' B₂) = (substEnv σ₂' B₂).perm (Equiv.swap y₂ z) := rfl
  have hB₁_size : B₁.size = B.size := by dsimp [B₁]; split_ifs <;> simp
  have hB₂_size : B₂.size = B.size := by dsimp [B₂]; split_ifs <;> simp
  have hL_ih1 := ih1 B₁ hB₁_size (Equiv.swap y₁ z) σ₁'
  have hR_ih1 := ih1 B₂ hB₂_size (Equiv.swap y₂ z) σ₂'
  rw [hL_pull, hR_pull]
  refine AlphaEq.trans hL_ih1 (AlphaEq.trans ?_ hR_ih1.symm)
  set ρ₁ : Equiv.Perm ℕ :=
    Equiv.swap y₁ z * (if y₁ = π₁ y then 1 else Equiv.swap (π₁ y) y₁) * π₁
  set ρ₂ : Equiv.Perm ℕ :=
    Equiv.swap y₂ z * (if y₂ = π₂ y then 1 else Equiv.swap (π₂ y) y₂) * π₂
  have hB₁_perm : B₁.perm (Equiv.swap y₁ z) = B.perm ρ₁ := by
    dsimp [B₁, ρ₁]
    split_ifs <;> simp [swapVar_def, Expr.perm_mul, mul_assoc]
  have hB₂_perm : B₂.perm (Equiv.swap y₂ z) = B.perm ρ₂ := by
    dsimp [B₂, ρ₂]
    split_ifs <;> simp [swapVar_def, Expr.perm_mul, mul_assoc]
  rw [hB₁_perm, hB₂_perm]
  refine ih2 ρ₁ ρ₂ _ _ fun u huB ↦ ?_
  by_cases huy : u = y
  · subst huy
    have hρ₁u : ρ₁ u = z := by dsimp [ρ₁]; split_ifs with heq <;> simp [heq]
    have hρ₂u : ρ₂ u = z := by dsimp [ρ₂]; split_ifs with heq <;> simp [heq]
    rw [hρ₁u, hρ₂u]
    have h₁ : ∀ p ∈ permMap (Equiv.swap y₁ z) σ₁', p.1 ≠ z := by
      rintro p hp; rw [permMap, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      have hq_ney₁ : q.1 ≠ y₁ := hy₁_nkeys q hq
      have hq_nez : q.1 ≠ z := fun heq ↦ hz_nσ₁ (heq ▸ mem_binderAvoidList_of_key hq)
      simp [Equiv.swap_apply_of_ne_of_ne hq_ney₁ hq_nez, hq_nez]
    have h₂ : ∀ p ∈ permMap (Equiv.swap y₂ z) σ₂', p.1 ≠ z := by
      rintro p hp; rw [permMap, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      have hq_ney₂ : q.1 ≠ y₂ := hy₂_nkeys q hq
      have hq_nez : q.1 ≠ z := fun heq ↦ hz_nσ₂ (heq ▸ mem_binderAvoidList_of_key hq)
      simp [Equiv.swap_apply_of_ne_of_ne hq_ney₂ hq_nez, hq_nez]
    rw [substLookup_not_mem_keys h₁, substLookup_not_mem_keys h₂]
  · have hπ₁u_ney₁ : π₁ u ≠ y₁ := by
      intro hπ₁u_eq
      rcases hy₁_B with heq | hnfv
      · exact huy (π₁.injective (hπ₁u_eq.trans heq))
      · exact hnfv (hπ₁u_eq ▸ (Expr.freeVar_perm_iff.mpr (by simpa using huB)))
    have hπ₂u_ney₂ : π₂ u ≠ y₂ := by
      intro hπ₂u_eq
      rcases hy₂_B with heq | hnfv
      · exact huy (π₂.injective (hπ₂u_eq.trans heq))
      · exact hnfv (hπ₂u_eq ▸ (Expr.freeVar_perm_iff.mpr (by simpa using huB)))
    have hπ₁u_nez : π₁ u ≠ z := fun heq ↦ hz_nB₁ (List.mem_map.mpr ⟨u, huB, heq⟩)
    have hπ₂u_nez : π₂ u ≠ z := fun heq ↦ hz_nB₂ (List.mem_map.mpr ⟨u, huB, heq⟩)
    have hρ₁u : ρ₁ u = π₁ u := by
      dsimp [ρ₁]; split_ifs with heq
      · simp [Equiv.swap_apply_of_ne_of_ne hπ₁u_ney₁ hπ₁u_nez]
      · simp [Equiv.swap_apply_of_ne_of_ne (π₁.injective.ne huy) hπ₁u_ney₁,
          Equiv.swap_apply_of_ne_of_ne hπ₁u_ney₁ hπ₁u_nez]
    have hρ₂u : ρ₂ u = π₂ u := by
      dsimp [ρ₂]; split_ifs with heq
      · simp [Equiv.swap_apply_of_ne_of_ne hπ₂u_ney₂ hπ₂u_nez]
      · simp [Equiv.swap_apply_of_ne_of_ne (π₂.injective.ne huy) hπ₂u_ney₂,
          Equiv.swap_apply_of_ne_of_ne hπ₂u_ney₂ hπ₂u_nez]
    rw [hρ₁u, hρ₂u]
    have hnz₁ : ∀ q ∈ σ₁', q.1 ≠ z := fun q hq heq ↦ hz_nσ₁ (heq ▸ mem_binderAvoidList_of_key hq)
    have hnz₂ : ∀ q ∈ σ₂', q.1 ≠ z := fun q hq heq ↦ hz_nσ₂ (heq ▸ mem_binderAvoidList_of_key hq)
    have hvnz₁ : ∀ q ∈ σ₁', ¬ q.2.FreeVar z := fun q hq hfv ↦
      hz_nσ₁ (mem_binderAvoidList_of_freeVar hq hfv)
    have hvnz₂ : ∀ q ∈ σ₂', ¬ q.2.FreeVar z := fun q hq hfv ↦
      hz_nσ₂ (mem_binderAvoidList_of_freeVar hq hfv)
    have hL_sim := substLookup_perm_binder_eq (x := π₁ u) hy₁_nkeys hnz₁ hy₁_nvals hvnz₁
    have hR_sim := substLookup_perm_binder_eq (x := π₂ u) hy₂_nkeys hnz₂ hy₂_nvals hvnz₂
    have hbase : AlphaEq (substLookup σ₁' (π₁ u)) (substLookup σ₂' (π₂ u)) := by
      rw [substLookup_filter_ne, substLookup_filter_ne,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (π₁.injective.ne huy)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (π₂.injective.ne huy))]
      exact hagree u huB huy
    exact AlphaEq.trans hL_sim (AlphaEq.trans hbase hR_sim.symm)

private lemma substEnv_perm_master (n : ℕ) :
    ∀ e : Expr, e.size ≤ n →
      (∀ (π : Equiv.Perm ℕ) (σ : List (ℕ × Expr)),
        AlphaEq ((substEnv σ e).perm π) (substEnv (permMap π σ) (e.perm π))) ∧
      (∀ (π₁ π₂ : Equiv.Perm ℕ) (σ₁ σ₂ : List (ℕ × Expr)),
        (∀ x ∈ e.freeVars, AlphaEq (substLookup σ₁ (π₁ x)) (substLookup σ₂ (π₂ x))) →
        AlphaEq (substEnv σ₁ (e.perm π₁)) (substEnv σ₂ (e.perm π₂))) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro e he
    cases e with
    | var x =>
      refine ⟨fun π σ ↦ ?_, fun π₁ π₂ σ₁ σ₂ hagree ↦ ?_⟩
      · simp [substLookup_permMap, AlphaEq.refl]
      · simpa using hagree x (by simp)
    | const c => exact ⟨fun _ _ ↦ by simp [AlphaEq.refl], fun _ _ _ _ _ ↦ by simp [AlphaEq.refl]⟩
    | star => exact ⟨fun _ _ ↦ by simp [AlphaEq.refl], fun _ _ _ _ _ ↦ by simp [AlphaEq.refl]⟩
    | box => exact ⟨fun _ _ ↦ by simp [AlphaEq.refl], fun _ _ _ _ _ ↦ by simp [AlphaEq.refl]⟩
    | app A B =>
      have hA := ih A.size (by simp at he; omega) A (Nat.le_refl _)
      have hB := ih B.size (by simp at he; omega) B (Nat.le_refl _)
      refine ⟨fun π σ ↦ ?_, fun π₁ π₂ σ₁ σ₂ hagree ↦ ?_⟩
      · simp only [substEnv_app, Expr.perm_app]; exact .app (hA.1 π σ) (hB.1 π σ)
      · simp only [Expr.perm_app, substEnv_app]
        exact .app
          (hA.2 π₁ π₂ σ₁ σ₂ fun x hx ↦ hagree x (by simp [hx]))
          (hB.2 π₁ π₂ σ₁ σ₂ fun x hx ↦ hagree x (by simp [hx]))
    | constApp c args =>
      refine ⟨fun π σ ↦ ?_, fun π₁ π₂ σ₁ σ₂ hagree ↦ ?_⟩
      · simp only [substEnv_constApp, Expr.perm_constApp]
        refine .constApp (by simp) fun i hi₁ _ ↦ ?_
        simp only [List.getElem_map]
        have ha_mem : args[i]'(by simpa using hi₁) ∈ args := List.getElem_mem _
        have hlt : (args[i]'(by simpa using hi₁)).size < n :=
          lt_of_lt_of_le (Expr.size_lt_constApp_of_mem ha_mem) he
        exact (ih _ hlt _ (Nat.le_refl _)).1 π σ
      · simp only [Expr.perm_constApp, substEnv_constApp]
        refine .constApp (by simp) fun i hi₁ _ ↦ ?_
        simp only [List.getElem_map]
        have ha_mem : args[i]'(by simpa using hi₁) ∈ args := List.getElem_mem _
        have hlt : (args[i]'(by simpa using hi₁)).size < n :=
          lt_of_lt_of_le (Expr.size_lt_constApp_of_mem ha_mem) he
        refine (ih _ hlt _ (Nat.le_refl _)).2 π₁ π₂ σ₁ σ₂ fun x hx ↦ ?_
        exact hagree x (by
          simp only [Expr.freeVars_constApp, List.mem_flatten, List.mem_map,
            exists_exists_and_eq_and]
          exact ⟨_, ha_mem, hx⟩)
    | lam y A B =>
      have hA := ih A.size (by simp at he; omega) A (Nat.le_refl _)
      have hB_sz : B.size < n := by simp at he; omega
      have hB := ih B.size hB_sz B (Nat.le_refl _)
      have ih1 : ∀ (e : Expr), e.size = B.size →
          ∀ (ρ : Equiv.Perm ℕ) (τ : List (ℕ × Expr)),
            AlphaEq ((substEnv τ e).perm ρ) (substEnv (permMap ρ τ) (e.perm ρ)) :=
        fun e heq ↦ (ih e.size (heq ▸ hB_sz) e (Nat.le_refl _)).1
      refine ⟨fun π σ ↦ ?_, fun π₁ π₂ σ₁ σ₂ hagree ↦ ?_⟩
      · simp only [Expr.perm_lam]
        rw [substEnv_lam_unfold, Expr.perm_lam, substEnv_lam_unfold]
        exact .lam _ (hA.1 π σ) (substEnv_binder_perm1 y B π σ ih1 hB.2)
      · simp only [Expr.perm_lam]
        rw [substEnv_lam_unfold, substEnv_lam_unfold]
        exact .lam _ (hA.2 π₁ π₂ σ₁ σ₂ fun x hx ↦ hagree x (by simp [hx]))
          (substEnv_binder_perm2 y B π₁ π₂ σ₁ σ₂ (fun x hx hxy ↦ hagree x (by simp [hx, hxy]))
            ih1 hB.2)
    | pi y A B =>
      have hA := ih A.size (by simp at he; omega) A (Nat.le_refl _)
      have hB_sz : B.size < n := by simp at he; omega
      have hB := ih B.size hB_sz B (Nat.le_refl _)
      have ih1 : ∀ (e : Expr), e.size = B.size →
          ∀ (ρ : Equiv.Perm ℕ) (τ : List (ℕ × Expr)),
            AlphaEq ((substEnv τ e).perm ρ) (substEnv (permMap ρ τ) (e.perm ρ)) :=
        fun e heq ↦ (ih e.size (heq ▸ hB_sz) e (Nat.le_refl _)).1
      refine ⟨fun π σ ↦ ?_, fun π₁ π₂ σ₁ σ₂ hagree ↦ ?_⟩
      · simp only [Expr.perm_pi]
        rw [substEnv_pi_unfold, Expr.perm_pi, substEnv_pi_unfold]
        exact .pi _ (hA.1 π σ) (substEnv_binder_perm1 y B π σ ih1 hB.2)
      · simp only [Expr.perm_pi]
        rw [substEnv_pi_unfold, substEnv_pi_unfold]
        exact .pi _ (hA.2 π₁ π₂ σ₁ σ₂ fun x hx ↦ hagree x (by simp [hx]))
          (substEnv_binder_perm2 y B π₁ π₂ σ₁ σ₂ (fun x hx hxy ↦ hagree x (by simp [hx, hxy]))
            ih1 hB.2)

/-- Variable permutation commutes with simultaneous substitution up to $\alpha$-equivalence. -/
theorem alphaEq_perm_substEnv (π : Equiv.Perm ℕ) (σ : List (ℕ × Expr)) (e : Expr) :
    AlphaEq ((substEnv σ e).perm π) (substEnv (permMap π σ) (e.perm π)) :=
  (substEnv_perm_master e.size e (Nat.le_refl _)).1 π σ

/-- Variable permutation commutes with single-variable substitution up to $\alpha$-equivalence. -/
theorem alphaEq_perm_subst (π : Equiv.Perm ℕ) (x : ℕ) (U e : Expr) :
    AlphaEq ((subst x U e).perm π) (subst (π x) (U.perm π) (e.perm π)) :=
  alphaEq_perm_substEnv π [(x, U)] e

/-- Simultaneous substitution preserves $\alpha$-equivalence when lookups agree up to
$\alpha$-equivalence on free variables. -/
theorem alphaEq_substEnv_of_agree {σ₁ σ₂ : List (ℕ × Expr)} {e : Expr}
    (h : ∀ x ∈ e.freeVars, AlphaEq (substLookup σ₁ x) (substLookup σ₂ x)) :
    AlphaEq (substEnv σ₁ e) (substEnv σ₂ e) := by
  simpa using (substEnv_perm_master e.size e (Nat.le_refl _)).2 1 1 σ₁ σ₂ h

private lemma substEnv_binder_congr_step
    {x₁ x₂ : ℕ} {B₁ B₂ : Expr} {L : List ℕ}
    (hB : ∀ z ∉ L, AlphaEq (swapVar x₁ z B₁) (swapVar x₂ z B₂))
    (σ₁ σ₂ : List (ℕ × Expr))
    (hσ : ∀ x ∈ B₁.freeVars, x ≠ x₁ → AlphaEq (substLookup σ₁ x) (substLookup σ₂ x))
    (ih : ∀ e₁ e₂ : Expr, e₁.size = B₁.size → AlphaEq e₁ e₂ →
      ∀ τ₁ τ₂ : List (ℕ × Expr),
        (∀ x ∈ e₁.freeVars, AlphaEq (substLookup τ₁ x) (substLookup τ₂ x)) →
        AlphaEq (substEnv τ₁ e₁) (substEnv τ₂ e₂)) :
    let σ₁' := σ₁.filter (fun p ↦ p.1 != x₁)
    let σ₂' := σ₂.filter (fun p ↦ p.1 != x₂)
    let y₁ := binderTarget σ₁' x₁ B₁
    let y₂ := binderTarget σ₂' x₂ B₂
    let B₁' := if y₁ = x₁ then B₁ else swapVar x₁ y₁ B₁
    let B₂' := if y₂ = x₂ then B₂ else swapVar x₂ y₂ B₂
    ∀ z ∉ (L ++ y₁ :: y₂ :: x₁ :: x₂ ::
        (B₁.freeVars ++ B₂.freeVars ++ binderAvoidList σ₁' ++ binderAvoidList σ₂')),
      AlphaEq (swapVar y₁ z (substEnv σ₁' B₁')) (swapVar y₂ z (substEnv σ₂' B₂')) := by
  intro σ₁' σ₂' y₁ y₂ B₁' B₂' z hz
  have hzL : z ∉ L := fun hm ↦ hz (by simp [hm])
  have hz_nσ₁ : z ∉ binderAvoidList σ₁' := fun hm ↦ hz (by simp [hm])
  have hz_nσ₂ : z ∉ binderAvoidList σ₂' := fun hm ↦ hz (by simp [hm])
  have hy₁_nkeys : ∀ p ∈ σ₁', p.1 ≠ y₁ := binderTarget_not_mem_keys σ₁ x₁ B₁
  have hy₁_nvals : ∀ p ∈ σ₁', ¬ p.2.FreeVar y₁ := binderTarget_not_freeVar_val σ₁ x₁ B₁
  have hy₁_B : y₁ = x₁ ∨ ¬ B₁.FreeVar y₁ := binderTarget_eq_or_not_free σ₁' x₁ B₁
  have hy₂_nkeys : ∀ p ∈ σ₂', p.1 ≠ y₂ := binderTarget_not_mem_keys σ₂ x₂ B₂
  have hy₂_nvals : ∀ p ∈ σ₂', ¬ p.2.FreeVar y₂ := binderTarget_not_freeVar_val σ₂ x₂ B₂
  have hy₂_B : y₂ = x₂ ∨ ¬ B₂.FreeVar y₂ := binderTarget_eq_or_not_free σ₂' x₂ B₂
  have hL_pull := alphaEq_perm_substEnv (Equiv.swap y₁ z) σ₁' B₁'
  have hR_pull := alphaEq_perm_substEnv (Equiv.swap y₂ z) σ₂' B₂'
  rw [swapVar_def, swapVar_def]
  refine AlphaEq.trans hL_pull (AlphaEq.trans ?_ hR_pull.symm)
  have hB₁_sim : AlphaEq (B₁'.perm (Equiv.swap y₁ z)) (swapVar x₁ z B₁) := by
    dsimp [B₁']; split_ifs with heq
    · rw [heq]; rfl
    · simp only [swapVar_def, ← Expr.perm_mul]
      refine alphaEq_perm_of_eqOn_freeVars fun u hu ↦ ?_
      have huy₁ : u ≠ y₁ := by
        intro hu_eq
        rcases hy₁_B with h | hnfv
        · exact heq h
        · exact hnfv (hu_eq ▸ hu)
      have huz : u ≠ z := fun eq ↦ hz (by simp [← eq, hu])
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      by_cases hux : u = x₁
      · subst hux; simp
      · simp [hux, huy₁, huz]
  have hB₂_sim : AlphaEq (B₂'.perm (Equiv.swap y₂ z)) (swapVar x₂ z B₂) := by
    dsimp [B₂']; split_ifs with heq
    · rw [heq]; rfl
    · simp only [swapVar_def, ← Expr.perm_mul]
      refine alphaEq_perm_of_eqOn_freeVars fun u hu ↦ ?_
      have huy₂ : u ≠ y₂ := by
        intro hu_eq
        rcases hy₂_B with h | hnfv
        · exact heq h
        · exact hnfv (hu_eq ▸ hu)
      have huz : u ≠ z := fun eq ↦ hz (by simp [← eq, hu])
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      by_cases hux : u = x₂
      · subst hux; simp
      · simp [hux, huy₂, huz]
  have hswap_eq : AlphaEq (B₁'.perm (Equiv.swap y₁ z)) (B₂'.perm (Equiv.swap y₂ z)) :=
    AlphaEq.trans hB₁_sim (AlphaEq.trans (hB z hzL) hB₂_sim.symm)
  have hsz_eq : (B₁'.perm (Equiv.swap y₁ z)).size = B₁.size := by
    dsimp [B₁']; split_ifs <;> simp
  refine ih _ _ hsz_eq hswap_eq _ _ fun u hu ↦ ?_
  have hu_swap : (swapVar x₁ z B₁).FreeVar u := (hB₁_sim.freeVar_iff u).mp hu
  have hnz₁ : ∀ q ∈ σ₁', q.1 ≠ z := fun q hq heq ↦ hz_nσ₁ (heq ▸ mem_binderAvoidList_of_key hq)
  have hnz₂ : ∀ q ∈ σ₂', q.1 ≠ z := fun q hq heq ↦ hz_nσ₂ (heq ▸ mem_binderAvoidList_of_key hq)
  have hvnz₁ : ∀ q ∈ σ₁', ¬ q.2.FreeVar z := fun q hq hfv ↦
    hz_nσ₁ (mem_binderAvoidList_of_freeVar hq hfv)
  have hvnz₂ : ∀ q ∈ σ₂', ¬ q.2.FreeVar z := fun q hq hfv ↦
    hz_nσ₂ (mem_binderAvoidList_of_freeVar hq hfv)
  refine AlphaEq.trans (substLookup_perm_binder_eq hy₁_nkeys hnz₁ hy₁_nvals hvnz₁)
    (AlphaEq.trans ?_ (substLookup_perm_binder_eq hy₂_nkeys hnz₂ hy₂_nvals hvnz₂).symm)
  by_cases huz : u = z
  · subst huz
    rw [substLookup_not_mem_keys hnz₁, substLookup_not_mem_keys hnz₂]
  · rw [freeVar_swapVar_iff] at hu_swap
    have hux₁ : u ≠ x₁ := by
      intro hux_eq
      have hfx₁ : B₁.FreeVar (Equiv.swap x₁ z x₁) := hux_eq ▸ hu_swap
      rw [Equiv.swap_apply_left] at hfx₁
      exact hz (by rw [Expr.freeVar_iff] at hfx₁; simp [hfx₁])
    have hux₂ : u ≠ x₂ := by
      intro hux_eq
      have hu_swap2 : (swapVar x₂ z B₂).FreeVar x₂ :=
        ((hB z hzL).freeVar_iff x₂).mp ((hB₁_sim.freeVar_iff x₂).mp (hux_eq ▸ hu))
      rw [freeVar_swapVar_iff, Equiv.swap_apply_left] at hu_swap2
      exact hz (by rw [Expr.freeVar_iff] at hu_swap2; simp [hu_swap2])
    rw [Equiv.swap_apply_of_ne_of_ne hux₁ huz] at hu_swap
    rw [substLookup_filter_ne, substLookup_filter_ne,
      ite_eq_right_iff.mpr fun h ↦ absurd h hux₁,
      ite_eq_right_iff.mpr fun h ↦ absurd h hux₂]
    exact hσ u hu_swap hux₁

private theorem substEnv_congr_aux (n : ℕ) :
    ∀ e₁ e₂ : Expr, e₁.size ≤ n → AlphaEq e₁ e₂ →
      ∀ σ₁ σ₂ : List (ℕ × Expr),
        (∀ x ∈ e₁.freeVars, AlphaEq (substLookup σ₁ x) (substLookup σ₂ x)) →
        AlphaEq (substEnv σ₁ e₁) (substEnv σ₂ e₂) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro e₁ e₂ hsz he σ₁ σ₂ hσ
    cases he with
    | var x => simp only [substEnv_var]; exact hσ x (by simp)
    | const c => simp [AlphaEq.refl]
    | star => simp [AlphaEq.refl]
    | box => simp [AlphaEq.refl]
    | app hM hN =>
      simp only [Expr.size_app] at hsz
      simp only [substEnv_app]
      exact .app
        (ih _ (by omega) _ _ (Nat.le_refl _) hM σ₁ σ₂ fun x hx ↦ hσ x (by simp [hx]))
        (ih _ (by omega) _ _ (Nat.le_refl _) hN σ₁ σ₂ fun x hx ↦ hσ x (by simp [hx]))
    | @constApp c args₁ args₂ hlen hargs =>
      simp only [substEnv_constApp]
      refine .constApp (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_map]
      have ha_mem := List.getElem_mem (by simpa using hi₁)
      have hlt : (args₁[i]'(by simpa using hi₁)).size < n :=
        lt_of_lt_of_le (Expr.size_lt_constApp_of_mem ha_mem) hsz
      refine ih _ hlt _ _ (Nat.le_refl _) (hargs i (by simpa using hi₁) (by simpa using hi₂))
        σ₁ σ₂ fun x hx ↦ hσ x ?_
      simp only [Expr.freeVars_constApp, List.mem_flatten, List.mem_map]
      exact ⟨_, ⟨_, ha_mem, rfl⟩, hx⟩
    | @lam x₁ x₂ A₁ A₂ B₁ B₂ L hA hB =>
      simp only [Expr.size_lam] at hsz
      rw [substEnv_lam_unfold, substEnv_lam_unfold]
      refine .lam _ (ih _ (by omega) _ _ (Nat.le_refl _) hA σ₁ σ₂ fun x hx ↦ hσ x (by simp [hx]))
        (substEnv_binder_congr_step hB σ₁ σ₂ (fun x hx hne ↦ hσ x (by simp [hx, hne]))
          fun e₁ e₂ heq ↦ ih _ (by omega) e₁ e₂ (Nat.le_refl _))
    | @pi x₁ x₂ A₁ A₂ B₁ B₂ L hA hB =>
      simp only [Expr.size_pi] at hsz
      rw [substEnv_pi_unfold, substEnv_pi_unfold]
      refine .pi _ (ih _ (by omega) _ _ (Nat.le_refl _) hA σ₁ σ₂ fun x hx ↦ hσ x (by simp [hx]))
        (substEnv_binder_congr_step hB σ₁ σ₂ (fun x hx hne ↦ hσ x (by simp [hx, hne]))
          fun e₁ e₂ heq ↦ ih _ (by omega) e₁ e₂ (Nat.le_refl _))

/-- Simultaneous substitution respects $\alpha$-equivalence of both the expression and the
substitution environment. -/
theorem alphaEq_substEnv_congr {σ₁ σ₂ : List (ℕ × Expr)} {e₁ e₂ : Expr}
    (he : AlphaEq e₁ e₂)
    (hσ : ∀ x ∈ e₁.freeVars, AlphaEq (substLookup σ₁ x) (substLookup σ₂ x)) :
    AlphaEq (substEnv σ₁ e₁) (substEnv σ₂ e₂) :=
  substEnv_congr_aux e₁.size e₁ e₂ (Nat.le_refl _) he σ₁ σ₂ hσ

/-- Single substitution respects $\alpha$-equivalence of both argument and target. -/
theorem alphaEq_subst_congr {x : ℕ} {U₁ U₂ M₁ M₂ : Expr}
    (hU : AlphaEq U₁ U₂) (hM : AlphaEq M₁ M₂) :
    AlphaEq (subst x U₁ M₁) (subst x U₂ M₂) := by
  refine alphaEq_substEnv_congr hM fun z _ ↦ ?_
  by_cases hzx : z = x
  · subst hzx; simpa [substLookup_cons_eq] using hU
  · rw [substLookup_cons_ne hzx, substLookup_cons_ne hzx]

/-- Empty substitution environment leaves every expression unchanged. -/
@[simp]
lemma substEnv_nil (e : Expr) : substEnv [] e = e := by
  induction e using Expr.recOn_strong with
  | hvar _ | hconst _ | hstar | hbox => simp
  | happ _ _ ihA ihB => simp [ihA, ihB]
  | hlam y A B ihA ihB =>
    rw [substEnv_lam_unfold]
    simp [binderTarget, ihA, ihB]
  | hpi y A B ihA ihB =>
    rw [substEnv_pi_unfold]
    simp [binderTarget, ihA, ihB]
  | hconstApp c args ih =>
    simp only [substEnv_constApp]
    congr 1
    induction args with
    | nil => rfl
    | cons a as ihas =>
      simp only [List.map_cons]
      rw [ih a (by simp), ihas (fun b hb ↦ ih b (by simp [hb]))]

/-- Simultaneous substitution acts as the identity up to $\alpha$-equivalence when no key occurs
free in `e`. -/
theorem substEnv_id_of_not_free {σ : List (ℕ × Expr)} {e : Expr}
    (h : ∀ x ∈ e.freeVars, σ.lookup x = none) :
    AlphaEq (substEnv σ e) e := by
  have hnil := substEnv_nil e
  conv_rhs => rw [← hnil]
  refine alphaEq_substEnv_of_agree fun x hx ↦ ?_
  simp only [substLookup_def, h x hx, List.lookup_nil, Option.getD_none]
  exact .var x

/-- Substituting a variable for itself produces an $\alpha$-equivalent expression. -/
theorem subst_self (x : ℕ) (e : Expr) : AlphaEq (subst x (.var x) e) e := by
  rw [subst_def]
  have hnil := substEnv_nil e
  conv_rhs => rw [← hnil]
  refine alphaEq_substEnv_of_agree fun z _ ↦ ?_
  by_cases hzx : z = x
  · subst hzx; simp only [substLookup_cons_eq, substLookup_nil]; exact .var z
  · rw [substLookup_cons_ne hzx]

/-- Substituting for a non-free variable yields an $\alpha$-equivalent expression. -/
theorem subst_of_not_freeVar {x : ℕ} {U e : Expr} (hx : ¬ e.FreeVar x) :
    AlphaEq (subst x U e) e := by
  refine substEnv_id_of_not_free fun z hz ↦ ?_
  have hzx : z ≠ x := fun eq ↦ hx (eq ▸ hz)
  simp [List.lookup, beq_false_of_ne hzx]

/-- Composing two simultaneous substitutions `τ ∘ σ`. -/
@[expose]
def compEnv (τ σ : List (ℕ × Expr)) : List (ℕ × Expr) :=
  σ.map (fun p ↦ (p.1, substEnv τ p.2)) ++ τ

/-- Looking up `x` in `compEnv τ σ` applies `substEnv τ` to the lookup of `x` in `σ`. -/
lemma substLookup_compEnv (τ σ : List (ℕ × Expr)) (x : ℕ) :
    substLookup (compEnv τ σ) x = substEnv τ (substLookup σ x) := by
  induction σ with
  | nil => simp [compEnv]
  | cons p ps ih =>
    rcases p with ⟨k, v⟩
    by_cases hxk : x = k
    · subst hxk; simp [compEnv, substLookup_cons_eq]
    · simp only [compEnv, List.map_cons, List.cons_append]
      rw [substLookup_cons_ne hxk, substLookup_cons_ne hxk]
      exact ih

private lemma swap_subst_binder_pull (σ : List (ℕ × Expr)) (y z : ℕ) (B : Expr)
    (hz_nB : z ∉ B.freeVars) (hz_nσ : z ∉ binderAvoidList (σ.filter (fun p ↦ p.1 != y))) :
    AlphaEq (swapVar (binderTarget (σ.filter (fun p ↦ p.1 != y)) y B) z
        (substEnv (σ.filter (fun p ↦ p.1 != y))
          (if binderTarget (σ.filter (fun p ↦ p.1 != y)) y B = y
            then B else swapVar y (binderTarget (σ.filter (fun p ↦ p.1 != y)) y B) B)))
      (substEnv (σ.filter (fun p ↦ p.1 != y)) (swapVar y z B)) := by
  set σ' := σ.filter (fun p ↦ p.1 != y)
  set y' := binderTarget σ' y B
  set B' := if y' = y then B else swapVar y y' B
  have hy'_nkeys : ∀ p ∈ σ', p.1 ≠ y' := binderTarget_not_mem_keys σ y B
  have hy'_nvals : ∀ p ∈ σ', ¬ p.2.FreeVar y' := binderTarget_not_freeVar_val σ y B
  have hy'_B : y' = y ∨ ¬ B.FreeVar y' := binderTarget_eq_or_not_free σ' y B
  have hpull : AlphaEq ((substEnv σ' B').perm (Equiv.swap y' z))
      (substEnv (permMap (Equiv.swap y' z) σ') (B'.perm (Equiv.swap y' z))) :=
    alphaEq_perm_substEnv (Equiv.swap y' z) σ' B'
  have hB'_sim : AlphaEq (B'.perm (Equiv.swap y' z)) (swapVar y z B) := by
    dsimp [B']; split_ifs with heq
    · rw [heq]; rfl
    · simp only [swapVar_def, ← Expr.perm_mul]
      refine alphaEq_perm_of_eqOn_freeVars fun u hu ↦ ?_
      have huy' : u ≠ y' := by
        intro hu_eq
        rcases hy'_B with h | hnfv
        · exact heq h
        · exact hnfv (hu_eq ▸ hu)
      have huz : u ≠ z := fun eq ↦ hz_nB (eq ▸ hu)
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      by_cases huy : u = y
      · subst huy; simp
      · simp [huy, huy', huz]
  have hnz : ∀ p ∈ σ', p.1 ≠ z := fun q hq heq ↦ hz_nσ (heq ▸ mem_binderAvoidList_of_key hq)
  have hvnz : ∀ p ∈ σ', ¬ p.2.FreeVar z := fun q hq hfv ↦
    hz_nσ (mem_binderAvoidList_of_freeVar hq hfv)
  refine AlphaEq.trans hpull (alphaEq_substEnv_congr hB'_sim fun u _ ↦ ?_)
  exact substLookup_perm_binder_eq hy'_nkeys hnz hy'_nvals hvnz

private lemma substEnv_binder_comp_step (y : ℕ) (B : Expr) (τ σ : List (ℕ × Expr))
    (ih : ∀ e : Expr, e.size = B.size → ∀ τ₁ σ₁ : List (ℕ × Expr),
      AlphaEq (substEnv τ₁ (substEnv σ₁ e)) (substEnv (compEnv τ₁ σ₁) e)) :
    let σ' := σ.filter (fun p ↦ p.1 != y)
    let y₁ := binderTarget σ' y B
    let B₁ := if y₁ = y then B else swapVar y y₁ B
    let τ' := τ.filter (fun p ↦ p.1 != y₁)
    let y₂ := binderTarget τ' y₁ (substEnv σ' B₁)
    let B₂ := if y₂ = y₁ then substEnv σ' B₁ else swapVar y₁ y₂ (substEnv σ' B₁)
    let cσ' := (compEnv τ σ).filter (fun p ↦ p.1 != y)
    let y₃ := binderTarget cσ' y B
    let B₃ := if y₃ = y then B else swapVar y y₃ B
    ∀ z ∉ (y :: y₁ :: y₂ :: y₃ ::
        (B.freeVars ++ binderAvoidList σ' ++ binderAvoidList τ' ++ binderAvoidList cσ')),
      AlphaEq (swapVar y₂ z (substEnv τ' B₂)) (swapVar y₃ z (substEnv cσ' B₃)) := by
  intro σ' y₁ B₁ τ' y₂ B₂ cσ' y₃ B₃ z hz
  have hzy : z ≠ y := by intro eq; apply hz; simp [eq]
  have hzy₁ : z ≠ y₁ := by intro eq; apply hz; simp [eq]
  have hz_nB : z ∉ B.freeVars := fun hm ↦ hz (by simp [hm])
  have hz_nσ' : z ∉ binderAvoidList σ' := fun hm ↦ hz (by simp [hm])
  have hz_nτ' : z ∉ binderAvoidList τ' := fun hm ↦ hz (by simp [hm])
  have hz_ncσ' : z ∉ binderAvoidList cσ' := fun hm ↦ hz (by simp [hm])
  have hfz : z ∉ (substEnv σ' B₁).freeVars := by
    intro hmem
    change (substEnv σ' B₁).FreeVar z at hmem
    rw [freeVar_substEnv_iff] at hmem
    rcases hmem with ⟨x, hxB₁, hxz⟩
    have hxy₁ : x ≠ y₁ := by
      rintro rfl
      rw [substLookup_not_mem_keys (binderTarget_not_mem_keys σ y B),
        Expr.freeVar_var_iff] at hxz
      exact hzy₁ hxz
    cases hlook : σ'.lookup x with
    | none =>
      simp only [substLookup_def, hlook, Option.getD_none, Expr.freeVar_var_iff] at hxz
      subst hxz
      have hxB : B.FreeVar z := by
        dsimp [B₁] at hxB₁
        split_ifs at hxB₁ with heq
        · exact hxB₁
        · rw [freeVar_swapVar_iff] at hxB₁
          rwa [Equiv.swap_apply_of_ne_of_ne hzy hxy₁] at hxB₁
      exact hz_nB hxB
    | some v =>
      have hmem' := mem_of_lookup_eq_some hlook
      simp only [substLookup_def, hlook, Option.getD_some] at hxz
      exact hz_nσ' (mem_binderAvoidList_of_freeVar hmem' hxz)
  have hL1 := swap_subst_binder_pull τ y₁ z (substEnv σ' B₁) hfz hz_nτ'
  have hL2 := swap_subst_binder_pull σ y z B hz_nB hz_nσ'
  have hR1 := swap_subst_binder_pull (compEnv τ σ) y z B hz_nB hz_ncσ'
  have hL_inner : AlphaEq (substEnv τ' (swapVar y₁ z (substEnv σ' B₁)))
      (substEnv τ' (substEnv σ' (swapVar y z B))) :=
    alphaEq_substEnv_congr hL2 fun _ _ ↦ AlphaEq.refl _
  have h_ihB := ih (swapVar y z B) (by simp) τ' σ'
  have h_agree : AlphaEq (substEnv (compEnv τ' σ') (swapVar y z B))
      (substEnv cσ' (swapVar y z B)) := by
    refine alphaEq_substEnv_of_agree fun u hu ↦ ?_
    have huy : u ≠ y := by
      intro huy_eq
      change (swapVar y z B).FreeVar u at hu
      rw [huy_eq, freeVar_swapVar_iff, Equiv.swap_apply_left] at hu
      exact hz_nB hu
    rw [substLookup_compEnv]
    by_cases huz : u = z
    · subst huz
      have hz_nkeys_σ' : ∀ p ∈ σ', p.1 ≠ u := fun q hq heq ↦
        hz_nσ' (heq ▸ mem_binderAvoidList_of_key hq)
      have hz_nkeys_τ' : ∀ p ∈ τ', p.1 ≠ u := fun q hq heq ↦
        hz_nτ' (heq ▸ mem_binderAvoidList_of_key hq)
      have hz_nkeys_cσ' : ∀ p ∈ cσ', p.1 ≠ u := fun q hq heq ↦
        hz_ncσ' (heq ▸ mem_binderAvoidList_of_key hq)
      rw [substLookup_not_mem_keys hz_nkeys_σ', substEnv_var,
        substLookup_not_mem_keys hz_nkeys_τ', substLookup_not_mem_keys hz_nkeys_cσ']
    · have hu_B : B.FreeVar u := by
        change (swapVar y z B).FreeVar u at hu
        rwa [freeVar_swapVar_iff, Equiv.swap_apply_of_ne_of_ne huy huz] at hu
      rw [substLookup_filter_ne, ite_eq_right_iff.mpr fun h ↦ absurd h huy,
        substLookup_filter_ne, ite_eq_right_iff.mpr fun h ↦ absurd h huy,
        substLookup_compEnv]
      refine alphaEq_substEnv_of_agree fun w hw ↦ ?_
      rw [substLookup_filter_ne]
      split_ifs with hwy₁
      · exfalso
        cases hlook : σ.lookup u with
        | none =>
          simp only [substLookup_def, hlook, Option.getD_none, Expr.freeVars_var,
            List.mem_singleton] at hw
          have huy₁ : u = y₁ := hw.symm.trans hwy₁
          subst huy₁
          rcases binderTarget_eq_or_not_free σ' y B with heq | hnfv
          · exact huy heq
          · exact hnfv hu_B
        | some v =>
          have hmem : (u, v) ∈ σ' := List.mem_filter.mpr
            ⟨mem_of_lookup_eq_some hlook, bne_iff_ne.mpr huy⟩
          simp only [substLookup_def, hlook, Option.getD_some] at hw
          have hvfv : v.FreeVar w := hw
          rw [hwy₁] at hvfv
          exact binderTarget_not_freeVar_val σ y B (u, v) hmem hvfv
      · exact AlphaEq.refl _
  exact AlphaEq.trans hL1 (AlphaEq.trans hL_inner (AlphaEq.trans h_ihB
    (AlphaEq.trans h_agree hR1.symm)))

private theorem substEnv_comp_aux (n : ℕ) :
    ∀ e : Expr, e.size ≤ n → ∀ τ σ : List (ℕ × Expr),
      AlphaEq (substEnv τ (substEnv σ e)) (substEnv (compEnv τ σ) e) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro e he τ σ
    cases e with
    | var x => simp [substLookup_compEnv, AlphaEq.refl]
    | const c => simp [AlphaEq.refl]
    | star => simp [AlphaEq.refl]
    | box => simp [AlphaEq.refl]
    | app A B =>
      simp only [Expr.size_app] at he
      simp only [substEnv_app]
      exact .app (ih _ (by omega) _ (Nat.le_refl _) τ σ)
        (ih _ (by omega) _ (Nat.le_refl _) τ σ)
    | constApp c args =>
      simp only [substEnv_constApp]
      refine .constApp (by simp) fun i hi₁ _ ↦ ?_
      simp only [List.getElem_map]
      have ha_mem := List.getElem_mem (by simpa using hi₁)
      have hlt : (args[i]'(by simpa using hi₁)).size < n :=
        lt_of_lt_of_le (Expr.size_lt_constApp_of_mem ha_mem) he
      exact ih _ hlt _ (Nat.le_refl _) τ σ
    | lam y A B =>
      simp only [Expr.size_lam] at he
      rw [substEnv_lam_unfold, substEnv_lam_unfold, substEnv_lam_unfold]
      exact .lam _ (ih _ (by omega) _ (Nat.le_refl _) τ σ)
        (substEnv_binder_comp_step y B τ σ fun e heq ↦ ih _ (by omega) e (Nat.le_refl _))
    | pi y A B =>
      simp only [Expr.size_pi] at he
      rw [substEnv_pi_unfold, substEnv_pi_unfold, substEnv_pi_unfold]
      exact .pi _ (ih _ (by omega) _ (Nat.le_refl _) τ σ)
        (substEnv_binder_comp_step y B τ σ fun e heq ↦ ih _ (by omega) e (Nat.le_refl _))

/-- Composition law for simultaneous capture-avoiding substitution up to $\alpha$-equivalence. -/
theorem substEnv_comp (τ σ : List (ℕ × Expr)) (e : Expr) :
    AlphaEq (substEnv τ (substEnv σ e)) (substEnv (compEnv τ σ) e) :=
  substEnv_comp_aux e.size e (Nat.le_refl _) τ σ

/-- Barendregt's substitution commutation lemma: if `x ≠ y` and `x` is not free in `V`, then
`(M[x := U])[y := V]` is $\alpha$-equivalent to `(M[y := V])[x := U[y := V]]`. -/
theorem subst_comm {x y : ℕ} {U V M : Expr} (hxy : x ≠ y) (hxV : ¬ V.FreeVar x) :
    AlphaEq (subst y V (subst x U M)) (subst x (subst y V U) (subst y V M)) := by
  simp only [subst_def]
  refine AlphaEq.trans (substEnv_comp [(y, V)] [(x, U)] M)
    (AlphaEq.trans ?_ (substEnv_comp [(x, substEnv [(y, V)] U)] [(y, V)] M).symm)
  refine alphaEq_substEnv_of_agree fun z _ ↦ ?_
  by_cases hzx : z = x
  · subst hzx
    simp only [compEnv, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      substLookup_cons_eq]
    rw [substLookup_cons_ne hxy, substLookup_cons_eq]
  · by_cases hzy : z = y
    · subst hzy
      simp only [compEnv, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      rw [substLookup_cons_ne hxy.symm, substLookup_cons_eq, substLookup_cons_eq]
      exact (subst_of_not_freeVar hxV).symm
    · simp only [compEnv, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      rw [substLookup_cons_ne hzx, substLookup_cons_ne hzy,
        substLookup_cons_ne hzy, substLookup_cons_ne hzx]

/-- Renaming a substituted variable via `swapVar` yields an $\alpha$-equivalent substitution when
the new variable does not occur free in the body. -/
theorem alphaEq_subst_swapVar {x z : ℕ} {U M : Expr} (hz : z = x ∨ ¬ M.FreeVar z) :
    AlphaEq (subst z U (swapVar x z M)) (subst x U M) := by
  by_cases hzx : z = x
  · subst hzx; simp [AlphaEq.refl]
  · have hnfv : ¬ M.FreeVar z := hz.resolve_left hzx
    have h := (substEnv_perm_master M.size M (Nat.le_refl _)).2 (Equiv.swap x z) 1
      [(z, U)] [(x, U)] fun u hu ↦ ?_
    · simpa [subst_def, swapVar_def] using h
    · simp only [Equiv.Perm.one_apply]
      by_cases hux : u = x
      · subst hux; simp [AlphaEq.refl]
      · have huz : u ≠ z := fun heq ↦ hnfv (heq ▸ hu)
        rw [Equiv.swap_apply_of_ne_of_ne hux huz, substLookup_cons_ne huz,
          substLookup_cons_ne hux]

private lemma nodup_map_inj {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons]
    rw [List.nodup_cons] at hl ⊢
    exact ⟨fun hm ↦ by obtain ⟨b, hb, hab⟩ := List.mem_map.mp hm; exact hl.1 (hf hab ▸ hb),
      ih hl.2⟩

private lemma zip_lookup_eq_of_nodup {xs : List ℕ} {args : List Expr} {i : ℕ}
    (hnodup : xs.Nodup) (hi : i < xs.length) (hlen : xs.length = args.length) :
    (xs.zip args).lookup (xs[i]'hi) = some (args[i]'(hlen ▸ hi)) := by
  induction xs generalizing args i with
  | nil => simp at hi
  | cons a as ih =>
    cases args with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.nodup_cons] at hnodup
      cases i with
      | zero => simp [List.zip_cons_cons]
      | succ j =>
        simp only [List.getElem_cons_succ, List.zip_cons_cons, List.lookup_cons]
        have hne : (as[j]'(by simp at hi; omega) == a) = false :=
          beq_false_of_ne fun heq ↦ hnodup.1 (heq ▸ List.getElem_mem _)
        rw [hne]
        exact ih hnodup.2 (by simp at hi; omega) hlen

/-- Parameter-variable permutation invariance: if all free variables of `e` lie in the
duplicate-free list `xs`, then permuting `xs` and `e` by `π` yields an $\alpha$-equivalent
simultaneous instantiation. -/
theorem alphaEq_substEnv_perm_of_subset {xs : List ℕ} {args : List Expr} {e : Expr}
    (π : Equiv.Perm ℕ) (hnodup : xs.Nodup) (hlen : xs.length = args.length)
    (hsub : ∀ z ∈ e.freeVars, z ∈ xs) :
    AlphaEq (substEnv ((xs.map π).zip args) (e.perm π)) (substEnv (xs.zip args) e) := by
  have h := (substEnv_perm_master e.size e (Nat.le_refl _)).2 π 1 ((xs.map π).zip args)
    (xs.zip args) fun z hz ↦ ?_
  · simpa using h
  · obtain ⟨i, hi, hzi⟩ := List.getElem_of_mem (hsub z hz)
    subst hzi
    have hnodup_π : (xs.map π).Nodup := nodup_map_inj π.injective hnodup
    have h1 := zip_lookup_eq_of_nodup hnodup_π (i := i) (by simpa using hi) (by simpa using hlen)
    have h2 := zip_lookup_eq_of_nodup hnodup (i := i) hi hlen
    simp only [List.getElem_map] at h1
    simp only [Equiv.Perm.one_apply, substLookup_def, h1, h2, Option.getD_some]
    exact AlphaEq.refl _

-- Capture-avoidance witness: substituting `var 1` for `0` inside `λ 1 : *. 0` renames the
-- bound variable `1` rather than capturing `var 1`.
example :
    AlphaEq (subst 0 (.var 1) (.lam 1 .star (.var 0))) (.lam 2 .star (.var 1)) := by
  rw [subst_def, substEnv_lam_unfold]
  have hsw : Equiv.swap 1 2 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have heq :
      Expr.lam (binderTarget (List.filter (fun p ↦ p.1 != 1) [(0, .var 1)]) 1 (.var 0))
          (substEnv [(0, .var 1)] .star)
          (substEnv (List.filter (fun p ↦ p.1 != 1) [(0, .var 1)])
            (if binderTarget (List.filter (fun p ↦ p.1 != 1) [(0, .var 1)]) 1 (.var 0) = 1
              then .var 0
              else swapVar 1
                (binderTarget (List.filter (fun p ↦ p.1 != 1) [(0, .var 1)]) 1 (.var 0))
                (.var 0))) =
        .lam 2 .star (.var 1) := by
    simp [binderTarget, avoidMax, swapVar_def, hsw]
  rw [heq]

end Substitution

end PaperLib.LambdaD
