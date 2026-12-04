/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TypeTheory.LambdaD.Syntax
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Data.Nat.Notation

/-!
# Structural Size, Variable Permutations, and $\alpha$-Equivalence in $\lambda D$

This module extends `PaperLib.Computability.TypeTheory.LambdaD.Syntax` with structural expression
size, bijective variable permutations `Expr.perm`, involutive variable swapping `swapVar`,
parameter/definition permutations, and cofinite $\alpha$-equivalence `AlphaEq` on named
$\lambda D$ expressions. All declarations live in `namespace PaperLib.LambdaD` and are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.LambdaD.Expr.size`, `PaperLib.LambdaD.Expr.sizeList`: structural expression size and
  list size.
- `PaperLib.LambdaD.Expr.perm`, `PaperLib.LambdaD.swapVar`, `PaperLib.LambdaD.Decl.perm`,
  `PaperLib.LambdaD.DescriptiveDef.perm`, `PaperLib.LambdaD.PrimitiveDef.perm`,
  `PaperLib.LambdaD.Def.const`, `PaperLib.LambdaD.Def.perm`: bijective variable permutations and
  swaps on expressions, declarations, and definitions.
- `PaperLib.LambdaD.AlphaEq`, `PaperLib.LambdaD.AlphaEq.equivalence`,
  `PaperLib.LambdaD.alphaEq_perm_of_eqOn_freeVars`, `PaperLib.LambdaD.AlphaEq.lam_swap`,
  `PaperLib.LambdaD.AlphaEq.pi_swap`: cofinite $\alpha$-equivalence, equivalence relation,
  permutation equivariance, free-variable agreement, and binder-swapping lemmas.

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

section SizeAndPermutation

namespace Expr

mutual
  /-- Structural size of a $\lambda D$ expression, strictly positive on every expression. -/
  @[expose]
  def size : Expr → ℕ
    | .var _ => 1
    | .const _ => 1
    | .star => 1
    | .box => 1
    | .app A B => 1 + A.size + B.size
    | .lam _ A B => 1 + A.size + B.size
    | .pi _ A B => 1 + A.size + B.size
    | .constApp _ args => 1 + sizeList args

  /-- Total structural size of a list of $\lambda D$ expressions. -/
  @[expose]
  def sizeList : List Expr → ℕ
    | [] => 0
    | a :: as => a.size + sizeList as
end

/-- Structural size of $\mathrm{var}(x)$ is $1$. -/
@[simp, grind =]
lemma size_var (x : ℕ) : (Expr.var x).size = 1 := by rw [size]

/-- Structural size of $\mathrm{const}(c)$ is $1$. -/
@[simp, grind =]
lemma size_const (c : ℕ) : (Expr.const c).size = 1 := by rw [size]

/-- Structural size of $*$ is $1$. -/
@[simp, grind =]
lemma size_star : Expr.star.size = 1 := by rw [size]

/-- Structural size of $\square$ is $1$. -/
@[simp, grind =]
lemma size_box : Expr.box.size = 1 := by rw [size]

/-- Structural size of $A\,B$ is $1 + \mathrm{size}(A) + \mathrm{size}(B)$. -/
@[simp, grind =]
lemma size_app (A B : Expr) : (Expr.app A B).size = 1 + A.size + B.size := by rw [size]

/-- Structural size of $\lambda x : A.\, B$ is $1 + \mathrm{size}(A) + \mathrm{size}(B)$. -/
@[simp, grind =]
lemma size_lam (x : ℕ) (A B : Expr) :
    (Expr.lam x A B).size = 1 + A.size + B.size := by rw [size]

/-- Structural size of $\Pi x : A.\, B$ is $1 + \mathrm{size}(A) + \mathrm{size}(B)$. -/
@[simp, grind =]
lemma size_pi (x : ℕ) (A B : Expr) :
    (Expr.pi x A B).size = 1 + A.size + B.size := by rw [size]

/-- Structural size of $c(A_1, \dots, A_n)$ is $1 + \mathrm{sizeList}([A_1, \dots, A_n])$. -/
@[simp, grind =]
lemma size_constApp (c : ℕ) (args : List Expr) :
    (Expr.constApp c args).size = 1 + sizeList args := by rw [size]

/-- `sizeList []` is $0$. -/
@[simp, grind =]
lemma sizeList_nil : sizeList [] = 0 := by rw [sizeList]

/-- `sizeList (a :: as)` is `a.size + sizeList as`. -/
@[simp, grind =]
lemma sizeList_cons (a : Expr) (as : List Expr) :
    sizeList (a :: as) = a.size + sizeList as := by rw [sizeList]

/-- Every expression has strictly positive structural size. -/
lemma size_pos (e : Expr) : 0 < e.size := by
  cases e <;>
    (simp only [size_var, size_const, size_star, size_box, size_app, size_lam, size_pi,
      size_constApp]; omega)

/-- Every argument `a ∈ args` satisfies `a.size ≤ sizeList args`. -/
lemma size_le_sizeList_of_mem {a : Expr} {args : List Expr} (ha : a ∈ args) :
    a.size ≤ sizeList args := by
  induction args with
  | nil => cases ha
  | cons b bs ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | hmem
    · simp
    · have hle := ih hmem
      simp; omega

/-- Every argument `a ∈ args` is strictly smaller than `constApp c args`. -/
lemma size_lt_constApp_of_mem {a : Expr} {c : ℕ} {args : List Expr} (ha : a ∈ args) :
    a.size < (Expr.constApp c args).size := by
  have hle := size_le_sizeList_of_mem ha
  simp; omega

/-- Bijective variable permutation $\pi$ applied uniformly to free and bound variable indices of a
$\lambda D$ expression. -/
@[expose]
def perm (π : Equiv.Perm ℕ) : Expr → Expr
  | .var x => .var (π x)
  | .const c => .const c
  | .star => .star
  | .box => .box
  | .app A B => .app (A.perm π) (B.perm π)
  | .lam x A B => .lam (π x) (A.perm π) (B.perm π)
  | .pi x A B => .pi (π x) (A.perm π) (B.perm π)
  | .constApp c args => .constApp c (args.map (perm π))

/-- Permuting $\mathrm{var}(x)$ yields $\mathrm{var}(\pi(x))$. -/
@[simp, grind =]
lemma perm_var (π : Equiv.Perm ℕ) (x : ℕ) : (Expr.var x).perm π = .var (π x) := by rw [perm]

/-- Permuting $\mathrm{const}(c)$ leaves it unchanged. -/
@[simp, grind =]
lemma perm_const (π : Equiv.Perm ℕ) (c : ℕ) : (Expr.const c).perm π = .const c := by rw [perm]

/-- Permuting $*$ leaves it unchanged. -/
@[simp, grind =]
lemma perm_star (π : Equiv.Perm ℕ) : Expr.star.perm π = .star := by rw [perm]

/-- Permuting $\square$ leaves it unchanged. -/
@[simp, grind =]
lemma perm_box (π : Equiv.Perm ℕ) : Expr.box.perm π = .box := by rw [perm]

/-- Permuting $A\,B$ yields $(\pi \cdot A)\,(\pi \cdot B)$. -/
@[simp, grind =]
lemma perm_app (π : Equiv.Perm ℕ) (A B : Expr) :
    (Expr.app A B).perm π = .app (A.perm π) (B.perm π) := by rw [perm]

/-- Permuting $\lambda x : A.\, B$ yields $\lambda \pi(x) : (\pi \cdot A).\, (\pi \cdot B)$. -/
@[simp, grind =]
lemma perm_lam (π : Equiv.Perm ℕ) (x : ℕ) (A B : Expr) :
    (Expr.lam x A B).perm π = .lam (π x) (A.perm π) (B.perm π) := by rw [perm]

/-- Permuting $\Pi x : A.\, B$ yields $\Pi \pi(x) : (\pi \cdot A).\, (\pi \cdot B)$. -/
@[simp, grind =]
lemma perm_pi (π : Equiv.Perm ℕ) (x : ℕ) (A B : Expr) :
    (Expr.pi x A B).perm π = .pi (π x) (A.perm π) (B.perm π) := by rw [perm]

/-- Permuting $c(A_1, \dots, A_n)$ maps $\pi$ over the argument list. -/
@[simp, grind =]
lemma perm_constApp (π : Equiv.Perm ℕ) (c : ℕ) (args : List Expr) :
    (Expr.constApp c args).perm π = .constApp c (args.map (perm π)) := by rw [perm]

private lemma recOn_strong_aux (n : ℕ) :
    ∀ e : Expr, e.size ≤ n → ∀ (P : Expr → Prop),
      (∀ x, P (.var x)) →
      (∀ c, P (.const c)) →
      P .star →
      P .box →
      (∀ A B, P A → P B → P (.app A B)) →
      (∀ x A B, P A → P B → P (.lam x A B)) →
      (∀ x A B, P A → P B → P (.pi x A B)) →
      (∀ c args, (∀ a ∈ args, P a) → P (.constApp c args)) → P e := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro e he P hvar hconst hstar hbox happ hlam hpi hconstApp
    cases e with
    | var x => exact hvar x
    | const c => exact hconst c
    | star => exact hstar
    | box => exact hbox
    | app A B =>
      simp only [size_app] at he
      exact happ A B
        (ih A.size (by omega) A (Nat.le_refl _) P hvar hconst hstar hbox happ hlam hpi hconstApp)
        (ih B.size (by omega) B (Nat.le_refl _) P hvar hconst hstar hbox happ hlam hpi hconstApp)
    | lam x A B =>
      simp only [size_lam] at he
      exact hlam x A B
        (ih A.size (by omega) A (Nat.le_refl _) P hvar hconst hstar hbox happ hlam hpi hconstApp)
        (ih B.size (by omega) B (Nat.le_refl _) P hvar hconst hstar hbox happ hlam hpi hconstApp)
    | pi x A B =>
      simp only [size_pi] at he
      exact hpi x A B
        (ih A.size (by omega) A (Nat.le_refl _) P hvar hconst hstar hbox happ hlam hpi hconstApp)
        (ih B.size (by omega) B (Nat.le_refl _) P hvar hconst hstar hbox happ hlam hpi hconstApp)
    | constApp c args =>
      refine hconstApp c args fun a ha ↦ ?_
      have hlt : a.size < n := lt_of_lt_of_le (size_lt_constApp_of_mem ha) he
      exact ih a.size hlt a (Nat.le_refl _) P hvar hconst hstar hbox happ hlam hpi hconstApp

/-- Strong structural induction principle for `PaperLib.LambdaD.Expr`, handling `constApp`
lists. -/
lemma recOn_strong {P : Expr → Prop}
    (hvar : ∀ x, P (.var x))
    (hconst : ∀ c, P (.const c))
    (hstar : P .star)
    (hbox : P .box)
    (happ : ∀ A B, P A → P B → P (.app A B))
    (hlam : ∀ x A B, P A → P B → P (.lam x A B))
    (hpi : ∀ x A B, P A → P B → P (.pi x A B))
    (hconstApp : ∀ c args, (∀ a ∈ args, P a) → P (.constApp c args))
    (e : Expr) : P e :=
  recOn_strong_aux e.size e (Nat.le_refl _) P hvar hconst hstar hbox happ hlam hpi hconstApp

/-- Identity permutation leaves every expression unchanged. -/
@[simp]
lemma perm_one (e : Expr) : e.perm 1 = e := by
  induction e using recOn_strong with
  | hvar _ | hconst _ | hstar | hbox => simp
  | happ _ _ ihA ihB => simp [ihA, ihB]
  | hlam _ _ _ ihA ihB => simp [ihA, ihB]
  | hpi _ _ _ ihA ihB => simp [ihA, ihB]
  | hconstApp c args ih =>
    simp only [perm_constApp]
    congr 1
    induction args with
    | nil => rfl
    | cons a as ihas =>
      simp only [List.map_cons]
      rw [ih a (by simp), ihas (fun b hb ↦ ih b (by simp [hb]))]

/-- `Equiv.refl ℕ` leaves every expression unchanged. -/
@[simp]
lemma perm_refl (e : Expr) : e.perm (Equiv.refl ℕ) = e :=
  perm_one e

/-- Composition of permutations acts by successive expression permutations. -/
lemma perm_mul (π₁ π₂ : Equiv.Perm ℕ) (e : Expr) :
    e.perm (π₁ * π₂) = (e.perm π₂).perm π₁ := by
  induction e using recOn_strong with
  | hvar _ | hconst _ | hstar | hbox => simp
  | happ _ _ ihA ihB => simp [ihA, ihB]
  | hlam _ _ _ ihA ihB => simp [ihA, ihB]
  | hpi _ _ _ ihA ihB => simp [ihA, ihB]
  | hconstApp c args ih =>
    simp only [perm_constApp]
    congr 1
    induction args with
    | nil => rfl
    | cons a as ihas =>
      simp only [List.map_cons]
      rw [ih a (by simp), ihas (fun b hb ↦ ih b (by simp [hb]))]

/-- Applying `π⁻¹` cancels `π` on expressions. -/
@[simp]
lemma perm_inv_perm (π : Equiv.Perm ℕ) (e : Expr) : (e.perm π).perm π⁻¹ = e := by
  rw [← perm_mul, inv_mul_cancel, perm_one]

/-- Applying `π` cancels `π⁻¹` on expressions. -/
@[simp]
lemma perm_perm_inv (π : Equiv.Perm ℕ) (e : Expr) : (e.perm π⁻¹).perm π = e := by
  rw [← perm_mul, mul_inv_cancel, perm_one]

/-- Permuting variables preserves expression structural size. -/
@[simp, grind =]
lemma size_perm (π : Equiv.Perm ℕ) (e : Expr) : (e.perm π).size = e.size := by
  induction e using recOn_strong with
  | hvar _ | hconst _ | hstar | hbox => simp
  | happ _ _ ihA ihB => simp [ihA, ihB]
  | hlam _ _ _ ihA ihB => simp [ihA, ihB]
  | hpi _ _ _ ihA ihB => simp [ihA, ihB]
  | hconstApp c args ih =>
    simp only [perm_constApp, size_constApp]
    congr 1
    induction args with
    | nil => rfl
    | cons a as ihas =>
      simp only [List.map_cons, sizeList_cons]
      rw [ih a (by simp), ihas (fun b hb ↦ ih b (by simp [hb]))]

/-- Permuting variables maps `π` across `freeVars`. -/
lemma freeVars_perm (π : Equiv.Perm ℕ) (e : Expr) :
    (e.perm π).freeVars = e.freeVars.map π := by
  induction e using recOn_strong with
  | hvar _ | hconst _ | hstar | hbox => simp
  | happ _ _ ihA ihB => simp [ihA, ihB]
  | hlam x A B ihA ihB =>
    simp only [perm_lam, freeVars_lam, ihA, ihB, List.map_append]
    congr 1
    induction B.freeVars with
    | nil => rfl
    | cons y ys ihys =>
      simp only [List.map_cons, List.filter_cons, bne_iff_ne]
      by_cases hy : y = x
      · simp [hy, ihys]
      · simp [hy, π.injective.ne hy, ihys]
  | hpi x A B ihA ihB =>
    simp only [perm_pi, freeVars_pi, ihA, ihB, List.map_append]
    congr 1
    induction B.freeVars with
    | nil => rfl
    | cons y ys ihys =>
      simp only [List.map_cons, List.filter_cons, bne_iff_ne]
      by_cases hy : y = x
      · simp [hy, ihys]
      · simp [hy, π.injective.ne hy, ihys]
  | hconstApp c args ih =>
    simp only [perm_constApp, freeVars_constApp]
    induction args with
    | nil => simp
    | cons a as ihas =>
      simp only [List.map_cons, List.flatten_cons, List.map_append]
      rw [ih a (by simp), ihas (fun b hb ↦ ih b (by simp [hb]))]

/-- Free-variable membership under variable permutation. -/
@[grind =]
lemma freeVar_perm_iff {π : Equiv.Perm ℕ} {e : Expr} {z : ℕ} :
    (e.perm π).FreeVar z ↔ e.FreeVar (π⁻¹ z) := by
  simp only [freeVar_iff, freeVars_perm, List.mem_map]
  exact ⟨fun ⟨y, hy, hyz⟩ ↦ by subst hyz; simpa using hy,
    fun h ↦ ⟨π⁻¹ z, h, by simp⟩⟩

end Expr

/-- Involutive swapping of variable indices `x` and `y` across a $\lambda D$ expression. -/
@[expose]
def swapVar (x y : ℕ) (e : Expr) : Expr :=
  e.perm (Equiv.swap x y)

/-- Definitional unfolding of `PaperLib.LambdaD.swapVar`. -/
lemma swapVar_def (x y : ℕ) (e : Expr) : swapVar x y e = e.perm (Equiv.swap x y) := rfl

/-- Swapping a variable index with itself leaves every expression unchanged. -/
@[simp]
lemma swapVar_self (x : ℕ) (e : Expr) : swapVar x x e = e := by
  simp [swapVar_def]

/-- Variable swapping is symmetric in its two indices. -/
lemma swapVar_comm (x y : ℕ) (e : Expr) : swapVar x y e = swapVar y x e := by
  simp [swapVar_def, Equiv.swap_comm]

/-- Applying `swapVar x y` twice returns the original expression. -/
@[simp]
lemma swapVar_swapVar (x y : ℕ) (e : Expr) : swapVar x y (swapVar x y e) = e := by
  simp [swapVar_def, ← Expr.perm_mul]

/-- Swapping variable indices preserves expression structural size. -/
@[simp, grind =]
lemma size_swapVar (x y : ℕ) (e : Expr) : (swapVar x y e).size = e.size := by
  simp [swapVar_def]

/-- Free-variable membership under `swapVar x y`. -/
@[grind =]
lemma freeVar_swapVar_iff {x y z : ℕ} {e : Expr} :
    (swapVar x y e).FreeVar z ↔ e.FreeVar (Equiv.swap x y z) := by
  rw [swapVar_def, Expr.freeVar_perm_iff]
  rfl

/-- Permutation conjugates `swapVar` equivariantly. -/
lemma swapVar_perm (π : Equiv.Perm ℕ) (x y : ℕ) (e : Expr) :
    swapVar (π x) (π y) (e.perm π) = (swapVar x y e).perm π := by
  simp only [swapVar_def, ← Expr.perm_mul]
  congr 1
  ext u
  simp only [Equiv.Perm.mul_apply]
  by_cases hux : u = x
  · subst hux; simp
  · by_cases huy : u = y
    · subst huy; simp
    · simp [Equiv.swap_apply_of_ne_of_ne hux huy,
        Equiv.swap_apply_of_ne_of_ne (π.injective.ne hux) (π.injective.ne huy)]

/-- Variable permutation applied to a declaration $x : A$. -/
@[expose]
def Decl.perm (π : Equiv.Perm ℕ) (d : Decl) : Decl :=
  ⟨π d.var, d.ty.perm π⟩

/-- Definitional unfolding of `PaperLib.LambdaD.Decl.perm`. -/
lemma Decl.perm_def (π : Equiv.Perm ℕ) (d : Decl) :
    d.perm π = ⟨π d.var, d.ty.perm π⟩ := rfl

/-- Variable field of a permuted declaration. -/
@[simp, grind =]
lemma Decl.perm_var (π : Equiv.Perm ℕ) (d : Decl) : (d.perm π).var = π d.var := rfl

/-- Type field of a permuted declaration. -/
@[simp, grind =]
lemma Decl.perm_ty (π : Equiv.Perm ℕ) (d : Decl) : (d.perm π).ty = d.ty.perm π := rfl

/-- Constant identifier introduced by a $\lambda D$ environment definition entry. -/
@[expose]
def Def.const : Def → ℕ
  | .descriptive d => d.const
  | .primitive p => p.const

/-- Constant of a descriptive definition entry. -/
@[simp, grind =]
lemma Def.const_descriptive (d : DescriptiveDef) : (Def.descriptive d).const = d.const := rfl

/-- Constant of a primitive definition entry. -/
@[simp, grind =]
lemma Def.const_primitive (p : PrimitiveDef) : (Def.primitive p).const = p.const := rfl

/-- Variable permutation applied to a parameterized descriptive definition. -/
@[expose]
def DescriptiveDef.perm (π : Equiv.Perm ℕ) (d : DescriptiveDef) : DescriptiveDef :=
  ⟨d.params.map (Decl.perm π), d.const, d.definiens.perm π, d.ty.perm π⟩

/-- Parameter list of a permuted descriptive definition. -/
@[simp, grind =]
lemma DescriptiveDef.perm_params (π : Equiv.Perm ℕ) (d : DescriptiveDef) :
    (d.perm π).params = d.params.map (Decl.perm π) := rfl

/-- Constant identifier of a permuted descriptive definition. -/
@[simp, grind =]
lemma DescriptiveDef.perm_const (π : Equiv.Perm ℕ) (d : DescriptiveDef) :
    (d.perm π).const = d.const := rfl

/-- Definiens of a permuted descriptive definition. -/
@[simp, grind =]
lemma DescriptiveDef.perm_definiens (π : Equiv.Perm ℕ) (d : DescriptiveDef) :
    (d.perm π).definiens = d.definiens.perm π := rfl

/-- Type of a permuted descriptive definition. -/
@[simp, grind =]
lemma DescriptiveDef.perm_ty (π : Equiv.Perm ℕ) (d : DescriptiveDef) :
    (d.perm π).ty = d.ty.perm π := rfl

/-- Variable permutation applied to a parameterized primitive definition. -/
@[expose]
def PrimitiveDef.perm (π : Equiv.Perm ℕ) (p : PrimitiveDef) : PrimitiveDef :=
  ⟨p.params.map (Decl.perm π), p.const, p.ty.perm π⟩

/-- Parameter list of a permuted primitive definition. -/
@[simp, grind =]
lemma PrimitiveDef.perm_params (π : Equiv.Perm ℕ) (p : PrimitiveDef) :
    (p.perm π).params = p.params.map (Decl.perm π) := rfl

/-- Constant identifier of a permuted primitive definition. -/
@[simp, grind =]
lemma PrimitiveDef.perm_const (π : Equiv.Perm ℕ) (p : PrimitiveDef) :
    (p.perm π).const = p.const := rfl

/-- Type of a permuted primitive definition. -/
@[simp, grind =]
lemma PrimitiveDef.perm_ty (π : Equiv.Perm ℕ) (p : PrimitiveDef) :
    (p.perm π).ty = p.ty.perm π := rfl

/-- Variable permutation applied to a $\lambda D$ environment definition entry. -/
@[expose]
def Def.perm (π : Equiv.Perm ℕ) : Def → Def
  | .descriptive d => .descriptive (d.perm π)
  | .primitive p => .primitive (p.perm π)

/-- Constant identifier is preserved by variable permutation. -/
@[simp, grind =]
lemma Def.perm_const (π : Equiv.Perm ℕ) (d : Def) : (d.perm π).const = d.const := by
  cases d with
  | descriptive d => rfl
  | primitive p => rfl

end SizeAndPermutation

section AlphaEquivalence

private lemma foldr_max_le (L : List ℕ) : ∀ x ∈ L, x ≤ L.foldr max 0 := by
  induction L with
  | nil => intro _ hx; cases hx
  | cons y ys ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons]
    rcases hx with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih x hmem) (Nat.le_max_right _ _)

private lemma exists_fresh_nat (L : List ℕ) : ∃ z : ℕ, z ∉ L :=
  ⟨L.foldr max 0 + 1, fun hmem ↦ by have := foldr_max_le L _ hmem; omega⟩

/-- Cofinite $\alpha$-equivalence on $\lambda D$ expressions. -/
inductive AlphaEq : Expr → Expr → Prop
  | var (x : ℕ) : AlphaEq (.var x) (.var x)
  | const (c : ℕ) : AlphaEq (.const c) (.const c)
  | star : AlphaEq .star .star
  | box : AlphaEq .box .box
  | app {M₁ M₂ N₁ N₂ : Expr} :
      AlphaEq M₁ M₂ → AlphaEq N₁ N₂ → AlphaEq (.app M₁ N₁) (.app M₂ N₂)
  | lam {x₁ x₂ : ℕ} {A₁ A₂ B₁ B₂ : Expr} (L : List ℕ) :
      AlphaEq A₁ A₂ →
      (∀ z, z ∉ L → AlphaEq (swapVar x₁ z B₁) (swapVar x₂ z B₂)) →
      AlphaEq (.lam x₁ A₁ B₁) (.lam x₂ A₂ B₂)
  | pi {x₁ x₂ : ℕ} {A₁ A₂ B₁ B₂ : Expr} (L : List ℕ) :
      AlphaEq A₁ A₂ →
      (∀ z, z ∉ L → AlphaEq (swapVar x₁ z B₁) (swapVar x₂ z B₂)) →
      AlphaEq (.pi x₁ A₁ B₁) (.pi x₂ A₂ B₂)
  | constApp {c : ℕ} {args₁ args₂ : List Expr} :
      args₁.length = args₂.length →
      (∀ (i : ℕ) (h₁ : i < args₁.length) (h₂ : i < args₂.length),
        AlphaEq (args₁[i]'h₁) (args₂[i]'h₂)) →
      AlphaEq (.constApp c args₁) (.constApp c args₂)

namespace AlphaEq

private theorem perm_aux (n : ℕ) :
    ∀ M N : Expr, M.size ≤ n → AlphaEq M N → ∀ π : Equiv.Perm ℕ,
      AlphaEq (M.perm π) (N.perm π) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M N hsz h π
    cases h with
    | var x => simp only [Expr.perm_var]; exact .var (π x)
    | const c => simp only [Expr.perm_const]; exact .const c
    | star => simp only [Expr.perm_star]; exact .star
    | box => simp only [Expr.perm_box]; exact .box
    | app hM hN =>
      simp only [Expr.size_app] at hsz
      simp only [Expr.perm_app]
      exact .app (ih _ (by omega) _ _ (Nat.le_refl _) hM π)
        (ih _ (by omega) _ _ (Nat.le_refl _) hN π)
    | @lam x₁ x₂ A₁ A₂ B₁ B₂ L hA hB =>
      simp only [Expr.size_lam] at hsz
      simp only [Expr.perm_lam]
      refine .lam (L.map π) (ih _ (by omega) _ _ (Nat.le_refl _) hA π) fun z hz ↦ ?_
      have hz' : π⁻¹ z ∉ L := fun hmem ↦ hz (List.mem_map.mpr ⟨π⁻¹ z, hmem, by simp⟩)
      have hstep := ih _ (by simp [size_swapVar]; omega) _ _ (Nat.le_refl _) (hB (π⁻¹ z) hz') π
      have hL : swapVar (π x₁) z (B₁.perm π) = (swapVar x₁ (π⁻¹ z) B₁).perm π := by
        simpa using swapVar_perm π x₁ (π⁻¹ z) B₁
      have hR : swapVar (π x₂) z (B₂.perm π) = (swapVar x₂ (π⁻¹ z) B₂).perm π := by
        simpa using swapVar_perm π x₂ (π⁻¹ z) B₂
      rw [hL, hR]
      exact hstep
    | @pi x₁ x₂ A₁ A₂ B₁ B₂ L hA hB =>
      simp only [Expr.size_pi] at hsz
      simp only [Expr.perm_pi]
      refine .pi (L.map π) (ih _ (by omega) _ _ (Nat.le_refl _) hA π) fun z hz ↦ ?_
      have hz' : π⁻¹ z ∉ L := fun hmem ↦ hz (List.mem_map.mpr ⟨π⁻¹ z, hmem, by simp⟩)
      have hstep := ih _ (by simp [size_swapVar]; omega) _ _ (Nat.le_refl _) (hB (π⁻¹ z) hz') π
      have hL : swapVar (π x₁) z (B₁.perm π) = (swapVar x₁ (π⁻¹ z) B₁).perm π := by
        simpa using swapVar_perm π x₁ (π⁻¹ z) B₁
      have hR : swapVar (π x₂) z (B₂.perm π) = (swapVar x₂ (π⁻¹ z) B₂).perm π := by
        simpa using swapVar_perm π x₂ (π⁻¹ z) B₂
      rw [hL, hR]
      exact hstep
    | @constApp c args₁ args₂ hlen hargs =>
      simp only [Expr.perm_constApp]
      refine .constApp (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_map]
      have ha_mem : args₁[i]'(by simpa using hi₁) ∈ args₁ := List.getElem_mem _
      have hlt : (args₁[i]'(by simpa using hi₁)).size < n :=
        lt_of_lt_of_le (Expr.size_lt_constApp_of_mem ha_mem) hsz
      exact ih _ hlt _ _ (Nat.le_refl _) (hargs i (by simpa using hi₁) (by simpa using hi₂)) π

/-- $\alpha$-equivalence is preserved by any bijective variable permutation $\pi$. -/
theorem perm {M N : Expr} (π : Equiv.Perm ℕ) (h : AlphaEq M N) :
    AlphaEq (M.perm π) (N.perm π) :=
  perm_aux M.size M N (Nat.le_refl _) h π

/-- $\alpha$-equivalence is preserved by `swapVar x y`. -/
theorem swapVar_congr {M N : Expr} (x y : ℕ) (h : AlphaEq M N) :
    AlphaEq (swapVar x y M) (swapVar x y N) :=
  perm (Equiv.swap x y) h

/-- $\alpha$-equivalence is reflexive on all expressions. -/
@[refl]
theorem refl (e : Expr) : AlphaEq e e := by
  induction e using Expr.recOn_strong with
  | hvar x => exact .var x
  | hconst c => exact .const c
  | hstar => exact .star
  | hbox => exact .box
  | happ _ _ ihA ihB => exact .app ihA ihB
  | hlam x A B ihA ihB => exact .lam [] ihA fun z _ ↦ swapVar_congr x z ihB
  | hpi x A B ihA ihB => exact .pi [] ihA fun z _ ↦ swapVar_congr x z ihB
  | hconstApp c args ih =>
    exact .constApp rfl fun i hi₁ _ ↦ ih _ (List.getElem_mem hi₁)

private theorem symm_aux (n : ℕ) :
    ∀ M N : Expr, M.size ≤ n → AlphaEq M N → AlphaEq N M := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M N hsz h
    cases h with
    | var x => exact .var x
    | const c => exact .const c
    | star => exact .star
    | box => exact .box
    | app hM hN =>
      simp only [Expr.size_app] at hsz
      exact .app (ih _ (by omega) _ _ (Nat.le_refl _) hM)
        (ih _ (by omega) _ _ (Nat.le_refl _) hN)
    | lam L hA hB =>
      simp only [Expr.size_lam] at hsz
      exact .lam L (ih _ (by omega) _ _ (Nat.le_refl _) hA) fun z hz ↦
        ih _ (by simp [size_swapVar]; omega) _ _ (Nat.le_refl _) (hB z hz)
    | pi L hA hB =>
      simp only [Expr.size_pi] at hsz
      exact .pi L (ih _ (by omega) _ _ (Nat.le_refl _) hA) fun z hz ↦
        ih _ (by simp [size_swapVar]; omega) _ _ (Nat.le_refl _) (hB z hz)
    | @constApp c args₁ args₂ hlen hargs =>
      refine .constApp hlen.symm fun i hi₂ hi₁ ↦ ?_
      have hlt : (args₁[i]'hi₁).size < n :=
        lt_of_lt_of_le (Expr.size_lt_constApp_of_mem (List.getElem_mem hi₁)) hsz
      exact ih _ hlt _ _ (Nat.le_refl _) (hargs i hi₁ hi₂)

/-- $\alpha$-equivalence is symmetric. -/
@[symm]
theorem symm {M N : Expr} (h : AlphaEq M N) : AlphaEq N M :=
  symm_aux M.size M N (Nat.le_refl _) h

private theorem sizeList_eq_of_alphaEq {args₁ args₂ : List Expr}
    (hlen : args₁.length = args₂.length)
    (h : ∀ (i : ℕ) (h₁ : i < args₁.length) (h₂ : i < args₂.length),
      (args₁[i]'h₁).size = (args₂[i]'h₂).size) :
    Expr.sizeList args₁ = Expr.sizeList args₂ := by
  induction args₁ generalizing args₂ with
  | nil =>
    cases args₂ with
    | nil => rfl
    | cons => simp at hlen
  | cons a₁ as₁ ih =>
    cases args₂ with
    | nil => simp at hlen
    | cons a₂ as₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [Expr.sizeList_cons]
      have hhead := h 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at hhead
      rw [hhead, ih hlen fun i h₁ h₂ ↦ h (i + 1) (by simp; omega) (by simp; omega)]

private theorem size_eq_aux (n : ℕ) :
    ∀ M N : Expr, M.size ≤ n → AlphaEq M N → M.size = N.size := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M N hsz h
    cases h with
    | var _ | const _ | star | box => rfl
    | app hM hN =>
      simp only [Expr.size_app] at hsz ⊢
      rw [ih _ (by omega) _ _ (Nat.le_refl _) hM, ih _ (by omega) _ _ (Nat.le_refl _) hN]
    | lam L hA hB =>
      simp only [Expr.size_lam] at hsz ⊢
      obtain ⟨z, hz⟩ := exists_fresh_nat L
      have hs := ih _ (by simp [size_swapVar]; omega) _ _ (Nat.le_refl _) (hB z hz)
      simp only [size_swapVar] at hs
      rw [ih _ (by omega) _ _ (Nat.le_refl _) hA, hs]
    | pi L hA hB =>
      simp only [Expr.size_pi] at hsz ⊢
      obtain ⟨z, hz⟩ := exists_fresh_nat L
      have hs := ih _ (by simp [size_swapVar]; omega) _ _ (Nat.le_refl _) (hB z hz)
      simp only [size_swapVar] at hs
      rw [ih _ (by omega) _ _ (Nat.le_refl _) hA, hs]
    | @constApp c args₁ args₂ hlen hargs =>
      simp only [Expr.size_constApp]
      congr 1
      refine sizeList_eq_of_alphaEq hlen fun i hi₁ hi₂ ↦ ?_
      have hlt : (args₁[i]'hi₁).size < n :=
        lt_of_lt_of_le (Expr.size_lt_constApp_of_mem (List.getElem_mem hi₁)) hsz
      exact ih _ hlt _ _ (Nat.le_refl _) (hargs i hi₁ hi₂)

/-- $\alpha$-equivalence preserves structural expression size. -/
theorem size_eq {M N : Expr} (h : AlphaEq M N) : M.size = N.size :=
  size_eq_aux M.size M N (Nat.le_refl _) h

private theorem trans_aux (n : ℕ) :
    ∀ M₁ M₂ M₃ : Expr, M₁.size ≤ n → AlphaEq M₁ M₂ → AlphaEq M₂ M₃ → AlphaEq M₁ M₃ := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M₁ M₂ M₃ hsz h₁ h₂
    cases h₁ with
    | var x => cases h₂; exact .var x
    | const c => cases h₂; exact .const c
    | star => cases h₂; exact .star
    | box => cases h₂; exact .box
    | app hM₁ hN₁ =>
      cases h₂ with
      | app hM₂ hN₂ =>
        simp only [Expr.size_app] at hsz
        exact .app (ih _ (by omega) _ _ _ (Nat.le_refl _) hM₁ hM₂)
          (ih _ (by omega) _ _ _ (Nat.le_refl _) hN₁ hN₂)
    | lam L₁ hA₁ hB₁ =>
      cases h₂ with
      | lam L₂ hA₂ hB₂ =>
        simp only [Expr.size_lam] at hsz
        refine .lam (L₁ ++ L₂) (ih _ (by omega) _ _ _ (Nat.le_refl _) hA₁ hA₂) fun z hz ↦ ?_
        have hz₁ : z ∉ L₁ := fun hmem ↦ hz (List.mem_append_left L₂ hmem)
        have hz₂ : z ∉ L₂ := fun hmem ↦ hz (List.mem_append_right L₁ hmem)
        exact ih _ (by simp [size_swapVar]; omega) _ _ _ (Nat.le_refl _) (hB₁ z hz₁) (hB₂ z hz₂)
    | pi L₁ hA₁ hB₁ =>
      cases h₂ with
      | pi L₂ hA₂ hB₂ =>
        simp only [Expr.size_pi] at hsz
        refine .pi (L₁ ++ L₂) (ih _ (by omega) _ _ _ (Nat.le_refl _) hA₁ hA₂) fun z hz ↦ ?_
        have hz₁ : z ∉ L₁ := fun hmem ↦ hz (List.mem_append_left L₂ hmem)
        have hz₂ : z ∉ L₂ := fun hmem ↦ hz (List.mem_append_right L₁ hmem)
        exact ih _ (by simp [size_swapVar]; omega) _ _ _ (Nat.le_refl _) (hB₁ z hz₁) (hB₂ z hz₂)
    | @constApp c args₁ args₂ hlen₁ hargs₁ =>
      cases h₂ with
      | @constApp _ _ args₃ hlen₂ hargs₂ =>
        refine .constApp (hlen₁.trans hlen₂) fun i hi₁ hi₃ ↦ ?_
        have hi₂ : i < args₂.length := hlen₁ ▸ hi₁
        have ha_mem : args₁[i]'hi₁ ∈ args₁ := List.getElem_mem hi₁
        have hlt : (args₁[i]'hi₁).size < n :=
          lt_of_lt_of_le (Expr.size_lt_constApp_of_mem ha_mem) hsz
        exact ih _ hlt _ _ _ (Nat.le_refl _) (hargs₁ i hi₁ hi₂) (hargs₂ i hi₂ hi₃)

/-- $\alpha$-equivalence is transitive. -/
@[trans]
theorem trans {M₁ M₂ M₃ : Expr} (h₁ : AlphaEq M₁ M₂) (h₂ : AlphaEq M₂ M₃) :
    AlphaEq M₁ M₃ :=
  trans_aux M₁.size M₁ M₂ M₃ (Nat.le_refl _) h₁ h₂

/-- $\alpha$-equivalence forms an equivalence relation on `PaperLib.LambdaD.Expr`. -/
theorem equivalence : Equivalence AlphaEq :=
  ⟨refl, symm, trans⟩

private theorem freeVar_iff_binder {x₁ x₂ : ℕ} {A₁ A₂ B₁ B₂ : Expr} {L : List ℕ} {z : ℕ}
    (ihA : A₁.FreeVar z ↔ A₂.FreeVar z)
    (ihB : ∀ w ∉ L, ∀ u, (swapVar x₁ w B₁).FreeVar u ↔ (swapVar x₂ w B₂).FreeVar u) :
    (A₁.FreeVar z ∨ B₁.FreeVar z ∧ z ≠ x₁) ↔ (A₂.FreeVar z ∨ B₂.FreeVar z ∧ z ≠ x₂) := by
  obtain ⟨w, hw⟩ := exists_fresh_nat (z :: x₁ :: x₂ :: (B₁.freeVars ++ B₂.freeVars ++ L))
  have hw_ne_z : w ≠ z := by intro h; apply hw; simp [h]
  have hw_ne_x₁ : w ≠ x₁ := by intro h; apply hw; simp [h]
  have hw_ne_x₂ : w ≠ x₂ := by intro h; apply hw; simp [h]
  have hw_nB₁ : ¬ B₁.FreeVar w := fun hmem ↦ hw (by rw [Expr.freeVar_iff] at hmem; simp [hmem])
  have hw_nB₂ : ¬ B₂.FreeVar w := fun hmem ↦ hw (by rw [Expr.freeVar_iff] at hmem; simp [hmem])
  have hwL : w ∉ L := fun hmem ↦ hw (by simp [hmem])
  by_cases hzx₁ : z = x₁ <;> by_cases hzx₂ : z = x₂
  · subst hzx₁; subst hzx₂; simpa using ihA
  · subst hzx₁
    simp only [ne_eq, not_true_eq_false, and_false, or_false, hzx₂, not_false_eq_true, and_true,
      ihA]
    constructor
    · intro hAz; exact Or.inl hAz
    · rintro (hAz | hB₂z)
      · exact hAz
      · exfalso
        have hswap := (ihB w hwL z).mpr
        rw [freeVar_swapVar_iff, freeVar_swapVar_iff,
          Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hzx₂ hw_ne_x₁.symm] at hswap
        exact hw_nB₁ (hswap hB₂z)
  · subst hzx₂
    simp only [ne_eq, hzx₁, not_false_eq_true, and_true, not_true_eq_false, and_false, or_false,
      ihA]
    constructor
    · rintro (hAz | hB₁z)
      · exact hAz
      · exfalso
        have hswap := (ihB w hwL z).mp
        rw [freeVar_swapVar_iff, freeVar_swapVar_iff,
          Equiv.swap_apply_of_ne_of_ne hzx₁ hw_ne_x₂.symm, Equiv.swap_apply_left] at hswap
        exact hw_nB₂ (hswap hB₁z)
    · intro hAz; exact Or.inl hAz
  · have hswap := ihB w hwL z
    rw [freeVar_swapVar_iff, freeVar_swapVar_iff,
      Equiv.swap_apply_of_ne_of_ne hzx₁ hw_ne_z.symm,
      Equiv.swap_apply_of_ne_of_ne hzx₂ hw_ne_z.symm] at hswap
    simp only [ne_eq, hzx₁, hzx₂, not_false_eq_true, and_true, ihA, hswap]

private theorem freeVar_iff_aux (n : ℕ) :
    ∀ M N : Expr, M.size ≤ n → AlphaEq M N → ∀ z : ℕ, M.FreeVar z ↔ N.FreeVar z := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M N hsz h z
    cases h with
    | var _ | const _ | star | box => exact Iff.rfl
    | app hM hN =>
      simp only [Expr.size_app] at hsz
      rw [Expr.freeVar_app_iff, Expr.freeVar_app_iff,
        ih _ (by omega) _ _ (Nat.le_refl _) hM z,
        ih _ (by omega) _ _ (Nat.le_refl _) hN z]
    | lam L hA hB =>
      simp only [Expr.size_lam] at hsz
      rw [Expr.freeVar_lam_iff, Expr.freeVar_lam_iff]
      refine freeVar_iff_binder (L := L) (ih _ (by omega) _ _ (Nat.le_refl _) hA z) fun w hw u ↦ ?_
      exact ih _ (by simp [size_swapVar]; omega) _ _ (Nat.le_refl _) (hB w hw) u
    | pi L hA hB =>
      simp only [Expr.size_pi] at hsz
      rw [Expr.freeVar_pi_iff, Expr.freeVar_pi_iff]
      refine freeVar_iff_binder (L := L) (ih _ (by omega) _ _ (Nat.le_refl _) hA z) fun w hw u ↦ ?_
      exact ih _ (by simp [size_swapVar]; omega) _ _ (Nat.le_refl _) (hB w hw) u
    | @constApp c args₁ args₂ hlen hargs =>
      rw [Expr.freeVar_constApp_iff, Expr.freeVar_constApp_iff]
      constructor
      · rintro ⟨a₁, ha₁, ha₁z⟩
        obtain ⟨i, hi₁, rfl⟩ := List.getElem_of_mem ha₁
        have hi₂ : i < args₂.length := hlen ▸ hi₁
        have hlt : (args₁[i]'hi₁).size < n :=
          lt_of_lt_of_le (Expr.size_lt_constApp_of_mem ha₁) hsz
        exact ⟨args₂[i]'hi₂, List.getElem_mem hi₂,
          (ih _ hlt _ _ (Nat.le_refl _) (hargs i hi₁ hi₂) z).mp ha₁z⟩
      · rintro ⟨a₂, ha₂, ha₂z⟩
        obtain ⟨i, hi₂, rfl⟩ := List.getElem_of_mem ha₂
        have hi₁ : i < args₁.length := hlen.symm ▸ hi₂
        have ha₁ : args₁[i]'hi₁ ∈ args₁ := List.getElem_mem hi₁
        have hlt : (args₁[i]'hi₁).size < n := lt_of_lt_of_le (Expr.size_lt_constApp_of_mem ha₁) hsz
        exact ⟨args₁[i]'hi₁, ha₁,
          (ih _ hlt _ _ (Nat.le_refl _) (hargs i hi₁ hi₂) z).mpr ha₂z⟩

/-- $\alpha$-equivalent expressions have identical free variables. -/
theorem freeVar_iff {M N : Expr} (h : AlphaEq M N) (z : ℕ) : M.FreeVar z ↔ N.FreeVar z :=
  freeVar_iff_aux M.size M N (Nat.le_refl _) h z

end AlphaEq

/-- Permutations agreeing on all free variables of `e` produce $\alpha$-equivalent results. -/
theorem alphaEq_perm_of_eqOn_freeVars {e : Expr} {π₁ π₂ : Equiv.Perm ℕ}
    (h : ∀ x ∈ e.freeVars, π₁ x = π₂ x) :
    AlphaEq (e.perm π₁) (e.perm π₂) := by
  induction e using Expr.recOn_strong generalizing π₁ π₂ with
  | hvar x =>
    simp only [Expr.perm_var]
    rw [h x (by simp)]
  | hconst c => simp only [Expr.perm_const]; exact .const c
  | hstar => simp only [Expr.perm_star]; exact .star
  | hbox => simp only [Expr.perm_box]; exact .box
  | happ A B ihA ihB =>
    simp only [Expr.perm_app]
    exact .app (ihA fun x hx ↦ h x (by simp [hx])) (ihB fun x hx ↦ h x (by simp [hx]))
  | hlam y A B ihA ihB =>
    simp only [Expr.perm_lam]
    refine .lam (B.freeVars.map π₁ ++ B.freeVars.map π₂ ++ [π₁ y, π₂ y])
      (ihA fun x hx ↦ h x (by simp [hx])) fun z hz ↦ ?_
    simp only [swapVar_def, ← Expr.perm_mul]
    refine ihB fun u hu ↦ ?_
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    by_cases huy : u = y
    · subst huy; simp
    · have hu_fv : u ∈ (Expr.lam y A B).freeVars := by simp [Expr.freeVars_lam, hu, huy]
      have hpeq := h u hu_fv
      have h1 : π₁ u ≠ π₁ y := π₁.injective.ne huy
      have h2 : π₂ u ≠ π₂ y := π₂.injective.ne huy
      have h21 : π₂ u ≠ π₁ y := hpeq ▸ h1
      have hz2 : π₂ u ≠ z := fun heq ↦ hz (by simp [← heq, hu])
      simp [h2, h21, hz2, hpeq]
  | hpi y A B ihA ihB =>
    simp only [Expr.perm_pi]
    refine .pi (B.freeVars.map π₁ ++ B.freeVars.map π₂ ++ [π₁ y, π₂ y])
      (ihA fun x hx ↦ h x (by simp [hx])) fun z hz ↦ ?_
    simp only [swapVar_def, ← Expr.perm_mul]
    refine ihB fun u hu ↦ ?_
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    by_cases huy : u = y
    · subst huy; simp
    · have hu_fv : u ∈ (Expr.pi y A B).freeVars := by simp [Expr.freeVars_pi, hu, huy]
      have hpeq := h u hu_fv
      have h1 : π₁ u ≠ π₁ y := π₁.injective.ne huy
      have h2 : π₂ u ≠ π₂ y := π₂.injective.ne huy
      have h21 : π₂ u ≠ π₁ y := hpeq ▸ h1
      have hz1 : π₁ u ≠ z := fun heq ↦ hz (by simp [← heq, hu])
      have hz2 : π₂ u ≠ z := fun heq ↦ hz (by simp [← heq, hu])
      simp [h2, h21, hz2, hpeq]
  | hconstApp c args ih =>
    simp only [Expr.perm_constApp]
    refine .constApp (by simp) fun i hi₁ _ ↦ ?_
    simp only [List.getElem_map]
    have ha_mem := List.getElem_mem (by simpa using hi₁)
    refine ih _ ha_mem fun x hx ↦ h x ?_
    simp only [Expr.freeVars_constApp, List.mem_flatten, List.mem_map]
    exact ⟨_, ⟨_, ha_mem, rfl⟩, hx⟩

/-- A permutation fixing every free variable of `e` yields an expression $\alpha$-equivalent to
`e`. -/
theorem alphaEq_perm_of_idOn_freeVars {e : Expr} {π : Equiv.Perm ℕ}
    (h : ∀ x ∈ e.freeVars, π x = x) : AlphaEq (e.perm π) e := by
  simpa using alphaEq_perm_of_eqOn_freeVars (π₁ := π) (π₂ := 1) h

/-- Swapping binder `x` to a fresh (or equal) index `z` preserves $\alpha$-equivalence for
$\lambda$. -/
theorem AlphaEq.lam_swap (x z : ℕ) (A B : Expr) (hz : z = x ∨ ¬ B.FreeVar z) :
    AlphaEq (.lam x A B) (.lam z A (swapVar x z B)) := by
  by_cases hzx : z = x
  · subst hzx; simp [AlphaEq.refl]
  · have hnfv : ¬ B.FreeVar z := hz.resolve_left hzx
    refine .lam (x :: z :: B.freeVars) (.refl A) fun w hw ↦ ?_
    have hwx : w ≠ x := fun h ↦ hw (by simp [h])
    have hwnB : w ∉ B.freeVars := fun h ↦ hw (by simp [h])
    simp only [swapVar_def, ← Expr.perm_mul]
    refine alphaEq_perm_of_eqOn_freeVars fun u hu ↦ ?_
    have huz : u ≠ z := fun h ↦ hnfv (by simpa [Expr.freeVar_iff, ← h] using hu)
    have huw : u ≠ w := fun h ↦ hwnB (h ▸ hu)
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    by_cases hux : u = x
    · subst hux; simp
    · simp [hux, huz, huw]

/-- Swapping binder `x` to a fresh (or equal) index `z` preserves $\alpha$-equivalence for
$\Pi$. -/
theorem AlphaEq.pi_swap (x z : ℕ) (A B : Expr) (hz : z = x ∨ ¬ B.FreeVar z) :
    AlphaEq (.pi x A B) (.pi z A (swapVar x z B)) := by
  by_cases hzx : z = x
  · subst hzx; simp [AlphaEq.refl]
  · have hnfv : ¬ B.FreeVar z := hz.resolve_left hzx
    refine .pi (x :: z :: B.freeVars) (.refl A) fun w hw ↦ ?_
    have hwx : w ≠ x := fun h ↦ hw (by simp [h])
    have hwnB : w ∉ B.freeVars := fun h ↦ hw (by simp [h])
    simp only [swapVar_def, ← Expr.perm_mul]
    refine alphaEq_perm_of_eqOn_freeVars fun u hu ↦ ?_
    have huz : u ≠ z := fun h ↦ hnfv (by simpa [Expr.freeVar_iff, ← h] using hu)
    have huw : u ≠ w := fun h ↦ hwnB (h ▸ hu)
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    by_cases hux : u = x
    · subst hux; simp
    · simp [hux, huz, huw]

private lemma swapVar_comp_eqOn_freeVars (x z w : ℕ) (B : Expr)
    (hzx : z ≠ x) (hzB : z ∉ B.freeVars) (hwB : w ∉ B.freeVars) :
    AlphaEq (swapVar x w B) (swapVar z w (swapVar x z B)) := by
  simp only [swapVar_def, ← Expr.perm_mul]
  refine alphaEq_perm_of_eqOn_freeVars fun u hu ↦ ?_
  have huz : u ≠ z := fun h ↦ hzB (h ▸ hu)
  have huw : u ≠ w := fun h ↦ hwB (h ▸ hu)
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  by_cases hux : u = x
  · subst hux; simp
  · simp [hux, huz, huw]

/-- Single-witness introduction of $\alpha$-equivalence for $\lambda$-abstractions. -/
theorem alphaEq_lam_of_fresh {x₁ x₂ z : ℕ} {A₁ A₂ B₁ B₂ : Expr}
    (hA : AlphaEq A₁ A₂)
    (hz : z ∉ x₁ :: x₂ :: (B₁.freeVars ++ B₂.freeVars))
    (hB : AlphaEq (swapVar x₁ z B₁) (swapVar x₂ z B₂)) :
    AlphaEq (.lam x₁ A₁ B₁) (.lam x₂ A₂ B₂) := by
  refine .lam (z :: x₁ :: x₂ :: (B₁.freeVars ++ B₂.freeVars)) hA fun w hw ↦ ?_
  have hzx₁ : z ≠ x₁ := by intro h; apply hz; simp [h]
  have hzx₂ : z ≠ x₂ := by intro h; apply hz; simp [h]
  have hzB₁ : z ∉ B₁.freeVars := fun h ↦ hz (by simp [h])
  have hzB₂ : z ∉ B₂.freeVars := fun h ↦ hz (by simp [h])
  have hwB₁ : w ∉ B₁.freeVars := fun h ↦ hw (by simp [h])
  have hwB₂ : w ∉ B₂.freeVars := fun h ↦ hw (by simp [h])
  have hL := swapVar_comp_eqOn_freeVars x₁ z w B₁ hzx₁ hzB₁ hwB₁
  have hM := AlphaEq.swapVar_congr z w hB
  have hR := (swapVar_comp_eqOn_freeVars x₂ z w B₂ hzx₂ hzB₂ hwB₂).symm
  exact AlphaEq.trans hL (AlphaEq.trans hM hR)

/-- Single-witness introduction of $\alpha$-equivalence for $\Pi$-types. -/
theorem alphaEq_pi_of_fresh {x₁ x₂ z : ℕ} {A₁ A₂ B₁ B₂ : Expr}
    (hA : AlphaEq A₁ A₂)
    (hz : z ∉ x₁ :: x₂ :: (B₁.freeVars ++ B₂.freeVars))
    (hB : AlphaEq (swapVar x₁ z B₁) (swapVar x₂ z B₂)) :
    AlphaEq (.pi x₁ A₁ B₁) (.pi x₂ A₂ B₂) := by
  refine .pi (z :: x₁ :: x₂ :: (B₁.freeVars ++ B₂.freeVars)) hA fun w hw ↦ ?_
  have hzx₁ : z ≠ x₁ := by intro h; apply hz; simp [h]
  have hzx₂ : z ≠ x₂ := by intro h; apply hz; simp [h]
  have hzB₁ : z ∉ B₁.freeVars := fun h ↦ hz (by simp [h])
  have hzB₂ : z ∉ B₂.freeVars := fun h ↦ hz (by simp [h])
  have hwB₁ : w ∉ B₁.freeVars := fun h ↦ hw (by simp [h])
  have hwB₂ : w ∉ B₂.freeVars := fun h ↦ hw (by simp [h])
  have hL := swapVar_comp_eqOn_freeVars x₁ z w B₁ hzx₁ hzB₁ hwB₁
  have hM := AlphaEq.swapVar_congr z w hB
  have hR := (swapVar_comp_eqOn_freeVars x₂ z w B₂ hzx₂ hzB₂ hwB₂).symm
  exact AlphaEq.trans hL (AlphaEq.trans hM hR)

/-- Fresh-variable inversion for $\alpha$-equivalent $\lambda$-abstractions. -/
theorem AlphaEq.lam_inv {x₁ x₂ : ℕ} {A₁ A₂ B₁ B₂ : Expr}
    (h : AlphaEq (.lam x₁ A₁ B₁) (.lam x₂ A₂ B₂)) :
    AlphaEq A₁ A₂ ∧ ∀ z, z ∉ x₁ :: x₂ :: (B₁.freeVars ++ B₂.freeVars) →
      AlphaEq (swapVar x₁ z B₁) (swapVar x₂ z B₂) := by
  cases h with
  | lam L hA hB =>
    refine ⟨hA, fun z hz ↦ ?_⟩
    obtain ⟨w, hw⟩ := exists_fresh_nat (z :: L ++ x₁ :: x₂ :: (B₁.freeVars ++ B₂.freeVars))
    have hwL : w ∉ L := fun hm ↦ hw (by simp [hm])
    have hzB₁ : z ∉ B₁.freeVars := fun hm ↦ hz (by simp [hm])
    have hzB₂ : z ∉ B₂.freeVars := fun hm ↦ hz (by simp [hm])
    have hwx₁ : w ≠ x₁ := by intro heq; apply hw; simp [heq]
    have hwx₂ : w ≠ x₂ := by intro heq; apply hw; simp [heq]
    have hwB₁ : w ∉ B₁.freeVars := fun hm ↦ hw (by simp [hm])
    have hwB₂ : w ∉ B₂.freeVars := fun hm ↦ hw (by simp [hm])
    have hL := swapVar_comp_eqOn_freeVars x₁ w z B₁ hwx₁ hwB₁ hzB₁
    have hM := AlphaEq.swapVar_congr w z (hB w hwL)
    have hR := (swapVar_comp_eqOn_freeVars x₂ w z B₂ hwx₂ hwB₂ hzB₂).symm
    exact AlphaEq.trans hL (AlphaEq.trans hM hR)

/-- Fresh-variable inversion for $\alpha$-equivalent $\Pi$-types. -/
theorem AlphaEq.pi_inv {x₁ x₂ : ℕ} {A₁ A₂ B₁ B₂ : Expr}
    (h : AlphaEq (.pi x₁ A₁ B₁) (.pi x₂ A₂ B₂)) :
    AlphaEq A₁ A₂ ∧ ∀ z, z ∉ x₁ :: x₂ :: (B₁.freeVars ++ B₂.freeVars) →
      AlphaEq (swapVar x₁ z B₁) (swapVar x₂ z B₂) := by
  cases h with
  | pi L hA hB =>
    refine ⟨hA, fun z hz ↦ ?_⟩
    obtain ⟨w, hw⟩ := exists_fresh_nat (z :: L ++ x₁ :: x₂ :: (B₁.freeVars ++ B₂.freeVars))
    have hwL : w ∉ L := fun hm ↦ hw (by simp [hm])
    have hzB₁ : z ∉ B₁.freeVars := fun hm ↦ hz (by simp [hm])
    have hzB₂ : z ∉ B₂.freeVars := fun hm ↦ hz (by simp [hm])
    have hwx₁ : w ≠ x₁ := by intro heq; apply hw; simp [heq]
    have hwx₂ : w ≠ x₂ := by intro heq; apply hw; simp [heq]
    have hwB₁ : w ∉ B₁.freeVars := fun hm ↦ hw (by simp [hm])
    have hwB₂ : w ∉ B₂.freeVars := fun hm ↦ hw (by simp [hm])
    have hL := swapVar_comp_eqOn_freeVars x₁ w z B₁ hwx₁ hwB₁ hzB₁
    have hM := AlphaEq.swapVar_congr w z (hB w hwL)
    have hR := (swapVar_comp_eqOn_freeVars x₂ w z B₂ hwx₂ hwB₂ hzB₂).symm
    exact AlphaEq.trans hL (AlphaEq.trans hM hR)

end AlphaEquivalence

section BoundaryChecks

-- Positive witness of distinct expressions that are $\alpha$-equivalent.
example :
    Expr.lam 0 .star (.var 0) ≠ .lam 1 .star (.var 1) ∧
      AlphaEq (.lam 0 .star (.var 0)) (.lam 1 .star (.var 1)) := by
  constructor
  · intro h; cases h
  · refine @alphaEq_lam_of_fresh 0 1 2 .star .star (.var 0) (.var 1) .star (by simp) ?_
    simp only [swapVar_def, Expr.perm_var, Equiv.swap_apply_left]
    exact .var 2

-- Negative witness of expressions that are not $\alpha$-equivalent.
example : ¬ AlphaEq .star .box :=
  fun h ↦ by cases h

end BoundaryChecks

end PaperLib.LambdaD
