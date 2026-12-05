module

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Nat.Notation
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Nominal Syntax and α-Equivalence for the Linear Substitution Calculus

This module develops the universe-polymorphic nominal pre-term syntax of the Linear Substitution
Calculus (LSC), together with variable operations, syntactic predicates, permutation and swapping
equivariance, and cofinite nominal α-equivalence.

## Main Definitions

* `LinearSubstitutionCalculus.PreTerm`: raw terms with variables, λ-abstractions, applications,
  and explicit substitutions `t[x ← u]`.
* `LinearSubstitutionCalculus.PreTerm.size`, `PreTerm.perm`, `PreTerm.swapVar`: structural size,
  permutation action, and variable transposition on pre-terms.
* `LinearSubstitutionCalculus.PreTerm.fv`, `PreTerm.ofv`, `PreTerm.boundVarList`, `PreTerm.bv`,
  and `PreTerm.allVars`: free variables, shallow free variables, bound variable lists, bound
  variable sets, and all occurring variables.
* `LinearSubstitutionCalculus.PreTerm.isLambdaTerm`, `PreTerm.IsValue`, `PreTerm.IsClosed`, and
  `PreTerm.WellBound`: standard syntactic predicates.
* `LinearSubstitutionCalculus.AlphaEq` and `AlphaEq.setoid`: cofinite nominal α-equivalence and
  its induced setoid on pre-terms.

## Main Results

* Group-action laws and equivariance of size, variable sets, syntactic predicates, and `AlphaEq`.
* `AlphaEq.equivalence`, `AlphaEq.size_eq`, `AlphaEq.fv_eq`, `AlphaEq.ofv_eq`,
  `AlphaEq.isLambdaTerm_iff`, `AlphaEq.isValue_iff`, `AlphaEq.isClosed_iff`.
* `alphaEq_perm_of_eqOn_fv`, `alphaEq_perm_of_idOn_fv`, `AlphaEq.lam_swap`,
  `AlphaEq.esub_swap`, `AlphaEq.lam_inv`, `AlphaEq.esub_inv`, `AlphaEq.lam_same_iff`,
  `AlphaEq.esub_same_iff`, and `exists_wellBound_alphaEq`.

## Axioms

All results in this module rely solely on standard Lean axioms.
-/

public section

namespace LinearSubstitutionCalculus

universe u

/-- Raw nominal pre-terms of the Linear Substitution Calculus over a variable type `V`.
The constructor `esub t x u` represents the explicit substitution `t[x ← u]`. -/
inductive PreTerm (V : Type u) : Type u
  /-- Variable occurrence `x`. -/
  | var (x : V) : PreTerm V
  /-- Lambda abstraction `λx. t`. -/
  | lam (x : V) (t : PreTerm V) : PreTerm V
  /-- Function application `t u`. -/
  | app (t u : PreTerm V) : PreTerm V
  /-- Explicit substitution `t[x ← u]`. -/
  | esub (t : PreTerm V) (x : V) (u : PreTerm V) : PreTerm V
  deriving DecidableEq

namespace PreTerm

variable {V : Type u}

/-! ### Structural Size -/

/-- Structural size of a pre-term, counting each constructor node as `1`. -/
def size : PreTerm V → ℕ
  | .var _ => 1
  | .lam _ t => 1 + t.size
  | .app t u => 1 + t.size + u.size
  | .esub t _ u => 1 + t.size + u.size

@[simp] theorem size_var (x : V) : (PreTerm.var x).size = 1 := by rfl

@[simp] theorem size_lam (x : V) (t : PreTerm V) : (PreTerm.lam x t).size = 1 + t.size := by rfl

@[simp] theorem size_app (t u : PreTerm V) :
    (PreTerm.app t u).size = 1 + t.size + u.size := by rfl

@[simp] theorem size_esub (t : PreTerm V) (x : V) (u : PreTerm V) :
    (PreTerm.esub t x u).size = 1 + t.size + u.size := by rfl

/-- Every pre-term has strictly positive structural size. -/
theorem size_pos (e : PreTerm V) : 0 < e.size := by
  cases e <;> simp <;> omega

/-! ### Permutations and Variable Swapping -/

/-- Action of a variable permutation `π` on a pre-term, renaming both free and bound variables. -/
def perm (π : Equiv.Perm V) : PreTerm V → PreTerm V
  | .var x => .var (π x)
  | .lam x t => .lam (π x) (t.perm π)
  | .app t u => .app (t.perm π) (u.perm π)
  | .esub t x u => .esub (t.perm π) (π x) (u.perm π)

@[simp] theorem perm_var (π : Equiv.Perm V) (x : V) :
    (PreTerm.var x).perm π = .var (π x) := by rfl

@[simp] theorem perm_lam (π : Equiv.Perm V) (x : V) (t : PreTerm V) :
    (PreTerm.lam x t).perm π = .lam (π x) (t.perm π) := by rfl

@[simp] theorem perm_app (π : Equiv.Perm V) (t u : PreTerm V) :
    (PreTerm.app t u).perm π = .app (t.perm π) (u.perm π) := by rfl

@[simp] theorem perm_esub (π : Equiv.Perm V) (t : PreTerm V) (x : V) (u : PreTerm V) :
    (PreTerm.esub t x u).perm π = .esub (t.perm π) (π x) (u.perm π) := by rfl

/-- The identity permutation acts trivially on pre-terms. -/
@[simp] theorem perm_one (e : PreTerm V) : e.perm 1 = e := by
  induction e <;> simp [*]

/-- Permutation action is compatible with composition in `Equiv.Perm V`. -/
theorem perm_mul (π₁ π₂ : Equiv.Perm V) (e : PreTerm V) :
    e.perm (π₁ * π₂) = (e.perm π₂).perm π₁ := by
  induction e <;> simp [*]

/-- Applying `π⁻¹` cancels `π` on a pre-term. -/
@[simp] theorem perm_inv_perm (π : Equiv.Perm V) (e : PreTerm V) : (e.perm π).perm π⁻¹ = e := by
  rw [← perm_mul, inv_mul_cancel, perm_one]

/-- Applying `π` cancels `π⁻¹` on a pre-term. -/
@[simp] theorem perm_perm_inv (π : Equiv.Perm V) (e : PreTerm V) : (e.perm π⁻¹).perm π = e := by
  rw [← perm_mul, mul_inv_cancel, perm_one]

/-- Permuting variables preserves structural size. -/
@[simp] theorem size_perm (π : Equiv.Perm V) (e : PreTerm V) : (e.perm π).size = e.size := by
  induction e <;> simp [*]

/-- List of all binder occurrences in a pre-term, preserving multiplicity. -/
def boundVarList : PreTerm V → List V
  | .var _ => []
  | .lam x t => x :: t.boundVarList
  | .app t u => t.boundVarList ++ u.boundVarList
  | .esub t x u => x :: (t.boundVarList ++ u.boundVarList)

@[simp] theorem boundVarList_var (x : V) : (PreTerm.var x).boundVarList = [] := by rfl

@[simp] theorem boundVarList_lam (x : V) (t : PreTerm V) :
    (PreTerm.lam x t).boundVarList = x :: t.boundVarList := by rfl

@[simp] theorem boundVarList_app (t u : PreTerm V) :
    (PreTerm.app t u).boundVarList = t.boundVarList ++ u.boundVarList := by rfl

@[simp] theorem boundVarList_esub (t : PreTerm V) (x : V) (u : PreTerm V) :
    (PreTerm.esub t x u).boundVarList = x :: (t.boundVarList ++ u.boundVarList) := by rfl

/-- Bound variable lists transform equivariantly under permutations. -/
theorem boundVarList_perm (π : Equiv.Perm V) (e : PreTerm V) :
    (e.perm π).boundVarList = e.boundVarList.map π := by
  induction e <;> simp [*]

/-! ### Decidability-Free Syntactic Predicates -/

/-- A pre-term is a pure λ-term if it contains no explicit substitutions. -/
def isLambdaTerm : PreTerm V → Prop
  | .var _ => True
  | .lam _ t => t.isLambdaTerm
  | .app t u => t.isLambdaTerm ∧ u.isLambdaTerm
  | .esub _ _ _ => False

@[simp] theorem isLambdaTerm_var (x : V) : (PreTerm.var x).isLambdaTerm ↔ True := by rfl

@[simp] theorem isLambdaTerm_lam (x : V) (t : PreTerm V) :
    (PreTerm.lam x t).isLambdaTerm ↔ t.isLambdaTerm := by rfl

@[simp] theorem isLambdaTerm_app (t u : PreTerm V) :
    (PreTerm.app t u).isLambdaTerm ↔ t.isLambdaTerm ∧ u.isLambdaTerm := by rfl

@[simp] theorem isLambdaTerm_esub (t : PreTerm V) (x : V) (u : PreTerm V) :
    (PreTerm.esub t x u).isLambdaTerm ↔ False := by rfl

/-- Being a pure λ-term is invariant under variable permutations. -/
@[simp] theorem isLambdaTerm_perm (π : Equiv.Perm V) (e : PreTerm V) :
    (e.perm π).isLambdaTerm ↔ e.isLambdaTerm := by
  induction e <;> simp [*]

/-- A pre-term is a value if it is a λ-abstraction. -/
def IsValue (e : PreTerm V) : Prop :=
  ∃ x t, e = .lam x t

theorem isValue_def : (PreTerm.IsValue (V := V)) = fun e => ∃ x t, e = .lam x t := by rfl

@[simp] theorem isValue_iff (e : PreTerm V) : e.IsValue ↔ ∃ x t, e = .lam x t := by rfl

/-- Being a value is invariant under variable permutations. -/
theorem isValue_perm (π : Equiv.Perm V) (e : PreTerm V) : (e.perm π).IsValue ↔ e.IsValue := by
  cases e <;> simp

/-- A pre-term is well-bound if all of its binder occurrences are pairwise distinct. -/
def WellBound (e : PreTerm V) : Prop :=
  e.boundVarList.Nodup

theorem wellBound_def : (PreTerm.WellBound (V := V)) = fun e => e.boundVarList.Nodup := by rfl

@[simp] theorem wellBound_iff (e : PreTerm V) : e.WellBound ↔ e.boundVarList.Nodup := by rfl

/-- Well-boundedness is invariant under variable permutations. -/
theorem wellBound_perm (π : Equiv.Perm V) (e : PreTerm V) :
    (e.perm π).WellBound ↔ e.WellBound := by
  simp [boundVarList_perm, List.nodup_map_iff π.injective]

/-! ### Variable Swapping and Variable Sets -/

section Decidable

variable [DecidableEq V]

/-- Swap two variables `x` and `y` throughout a pre-term. -/
def swapVar (x y : V) (e : PreTerm V) : PreTerm V :=
  e.perm (Equiv.swap x y)

theorem swapVar_def : (PreTerm.swapVar (V := V)) = fun x y e => e.perm (Equiv.swap x y) := by rfl

theorem swapVar_apply (x y : V) (e : PreTerm V) : e.swapVar x y = e.perm (Equiv.swap x y) := by rfl

@[simp] theorem swapVar_var (x y z : V) :
    (PreTerm.var z).swapVar x y = .var (Equiv.swap x y z) := by rfl

@[simp] theorem swapVar_lam (x y z : V) (t : PreTerm V) :
    (PreTerm.lam z t).swapVar x y = .lam (Equiv.swap x y z) (t.swapVar x y) := by rfl

@[simp] theorem swapVar_app (x y : V) (t u : PreTerm V) :
    (PreTerm.app t u).swapVar x y = .app (t.swapVar x y) (u.swapVar x y) := by rfl

@[simp] theorem swapVar_esub (x y : V) (t : PreTerm V) (z : V) (u : PreTerm V) :
    (PreTerm.esub t z u).swapVar x y =
      .esub (t.swapVar x y) (Equiv.swap x y z) (u.swapVar x y) := by rfl

/-- Swapping a variable with itself leaves a pre-term unchanged. -/
@[simp] theorem swapVar_self (x : V) (e : PreTerm V) : e.swapVar x x = e := by
  rw [swapVar_apply, Equiv.swap_self]
  exact perm_one e

/-- Variable swapping is symmetric in its two variable arguments. -/
theorem swapVar_comm (x y : V) (e : PreTerm V) : e.swapVar x y = e.swapVar y x := by
  rw [swapVar_apply, swapVar_apply, Equiv.swap_comm]

/-- Swapping the same pair of variables twice is the identity. -/
@[simp] theorem swapVar_swapVar (x y : V) (e : PreTerm V) : (e.swapVar x y).swapVar x y = e := by
  rw [swapVar_apply, swapVar_apply, ← perm_mul, Equiv.swap_mul_self, perm_one]

/-- Swapping variables preserves structural size. -/
@[simp] theorem size_swapVar (x y : V) (e : PreTerm V) : (e.swapVar x y).size = e.size := by
  rw [swapVar_apply, size_perm]

/-- Permutations conjugate variable swappings. -/
theorem swapVar_perm (π : Equiv.Perm V) (x y : V) (e : PreTerm V) :
    (e.swapVar x y).perm π = (e.perm π).swapVar (π x) (π y) := by
  rw [swapVar_apply, swapVar_apply, ← perm_mul, ← perm_mul]
  congr 1
  ext z
  simp [Equiv.swap_apply_def]
  split_ifs <;> simp_all

/-- Free variables of a pre-term. -/
def fv : PreTerm V → Finset V
  | .var x => {x}
  | .lam x t => t.fv.erase x
  | .app t u => t.fv ∪ u.fv
  | .esub t x u => t.fv.erase x ∪ u.fv

@[simp] theorem fv_var (x : V) : (PreTerm.var x).fv = {x} := by rfl

@[simp] theorem fv_lam (x : V) (t : PreTerm V) : (PreTerm.lam x t).fv = t.fv.erase x := by rfl

@[simp] theorem fv_app (t u : PreTerm V) : (PreTerm.app t u).fv = t.fv ∪ u.fv := by rfl

@[simp] theorem fv_esub (t : PreTerm V) (x : V) (u : PreTerm V) :
    (PreTerm.esub t x u).fv = t.fv.erase x ∪ u.fv := by rfl

/-- Shallow (open) free variables of a pre-term, i.e. free occurrences outside abstractions. -/
def ofv : PreTerm V → Finset V
  | .var x => {x}
  | .lam _ _ => ∅
  | .app t u => t.ofv ∪ u.ofv
  | .esub t x u => t.ofv.erase x ∪ u.ofv

@[simp] theorem ofv_var (x : V) : (PreTerm.var x).ofv = {x} := by rfl

@[simp] theorem ofv_lam (x : V) (t : PreTerm V) : (PreTerm.lam x t).ofv = ∅ := by rfl

@[simp] theorem ofv_app (t u : PreTerm V) : (PreTerm.app t u).ofv = t.ofv ∪ u.ofv := by rfl

@[simp] theorem ofv_esub (t : PreTerm V) (x : V) (u : PreTerm V) :
    (PreTerm.esub t x u).ofv = t.ofv.erase x ∪ u.ofv := by rfl

/-- Finite set of bound variables occurring in a pre-term. -/
def bv : PreTerm V → Finset V
  | .var _ => ∅
  | .lam x t => insert x t.bv
  | .app t u => t.bv ∪ u.bv
  | .esub t x u => insert x (t.bv ∪ u.bv)

@[simp] theorem bv_var (x : V) : (PreTerm.var x).bv = ∅ := by rfl

@[simp] theorem bv_lam (x : V) (t : PreTerm V) : (PreTerm.lam x t).bv = insert x t.bv := by rfl

@[simp] theorem bv_app (t u : PreTerm V) : (PreTerm.app t u).bv = t.bv ∪ u.bv := by rfl

@[simp] theorem bv_esub (t : PreTerm V) (x : V) (u : PreTerm V) :
    (PreTerm.esub t x u).bv = insert x (t.bv ∪ u.bv) := by rfl

/-- Membership in `bv` coincides with membership in `boundVarList`. -/
theorem mem_bv_iff_mem_boundVarList (e : PreTerm V) (x : V) :
    x ∈ e.bv ↔ x ∈ e.boundVarList := by
  induction e <;> simp [*]

/-- Set of all variables (free or bound) occurring in a pre-term. -/
def allVars (e : PreTerm V) : Finset V :=
  e.fv ∪ e.bv

theorem allVars_def : (PreTerm.allVars (V := V)) = fun e => e.fv ∪ e.bv := by rfl

theorem allVars_apply (e : PreTerm V) : e.allVars = e.fv ∪ e.bv := by rfl

@[simp] theorem mem_allVars_iff (e : PreTerm V) (x : V) :
    x ∈ e.allVars ↔ x ∈ e.fv ∨ x ∈ e.bv := by
  rw [allVars_apply, Finset.mem_union]

/-- Every shallow free variable of a pre-term is a free variable. -/
theorem ofv_subset_fv (e : PreTerm V) : e.ofv ⊆ e.fv := by
  induction e with
  | var _ => exact Finset.Subset.rfl
  | lam _ _ _ => exact Finset.empty_subset _
  | app _ _ iht ihu => exact Finset.union_subset_union iht ihu
  | esub _ x _ iht ihu =>
    exact Finset.union_subset_union (Finset.erase_subset_erase x iht) ihu

/-- Free variables transform equivariantly under variable permutations. -/
theorem fv_perm (π : Equiv.Perm V) (e : PreTerm V) : (e.perm π).fv = e.fv.image π := by
  induction e <;> simp [*, Finset.image_union, Finset.image_erase π.injective]

/-- Shallow free variables transform equivariantly under variable permutations. -/
theorem ofv_perm (π : Equiv.Perm V) (e : PreTerm V) : (e.perm π).ofv = e.ofv.image π := by
  induction e <;> simp [*, Finset.image_union, Finset.image_erase π.injective]

/-- Bound variables transform equivariantly under variable permutations. -/
theorem bv_perm (π : Equiv.Perm V) (e : PreTerm V) : (e.perm π).bv = e.bv.image π := by
  induction e <;> simp [*, Finset.image_union]

private theorem mem_image_perm_iff (π : Equiv.Perm V) (S : Finset V) (x : V) :
    x ∈ S.image π ↔ π.symm x ∈ S := by
  rw [Finset.mem_image]
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun h => ⟨π.symm x, h, π.apply_symm_apply x⟩⟩

/-- Membership of a variable in `(e.perm π).fv`. -/
@[simp] theorem mem_fv_perm_iff (π : Equiv.Perm V) (e : PreTerm V) (x : V) :
    x ∈ (e.perm π).fv ↔ π.symm x ∈ e.fv := by
  rw [fv_perm, mem_image_perm_iff]

/-- Membership of a variable in `(e.perm π).ofv`. -/
@[simp] theorem mem_ofv_perm_iff (π : Equiv.Perm V) (e : PreTerm V) (x : V) :
    x ∈ (e.perm π).ofv ↔ π.symm x ∈ e.ofv := by
  rw [ofv_perm, mem_image_perm_iff]

/-- Membership of a variable in `(e.perm π).bv`. -/
@[simp] theorem mem_bv_perm_iff (π : Equiv.Perm V) (e : PreTerm V) (x : V) :
    x ∈ (e.perm π).bv ↔ π.symm x ∈ e.bv := by
  rw [bv_perm, mem_image_perm_iff]

/-- Membership of a variable in `(e.swapVar x y).fv`. -/
@[simp] theorem mem_fv_swapVar_iff (x y z : V) (e : PreTerm V) :
    z ∈ (e.swapVar x y).fv ↔ Equiv.swap x y z ∈ e.fv := by
  rw [swapVar_apply, mem_fv_perm_iff, Equiv.symm_swap]

/-- Membership of a variable in `(e.swapVar x y).ofv`. -/
@[simp] theorem mem_ofv_swapVar_iff (x y z : V) (e : PreTerm V) :
    z ∈ (e.swapVar x y).ofv ↔ Equiv.swap x y z ∈ e.ofv := by
  rw [swapVar_apply, mem_ofv_perm_iff, Equiv.symm_swap]

/-- Membership of a variable in `(e.swapVar x y).bv`. -/
@[simp] theorem mem_bv_swapVar_iff (x y z : V) (e : PreTerm V) :
    z ∈ (e.swapVar x y).bv ↔ Equiv.swap x y z ∈ e.bv := by
  rw [swapVar_apply, mem_bv_perm_iff, Equiv.symm_swap]

/-- A pre-term is closed if it has no free variables. -/
def IsClosed (e : PreTerm V) : Prop :=
  e.fv = ∅

theorem isClosed_def : (PreTerm.IsClosed (V := V)) = fun e => e.fv = ∅ := by rfl

@[simp] theorem isClosed_iff (e : PreTerm V) : e.IsClosed ↔ e.fv = ∅ := by rfl

/-- Closedness is invariant under variable permutations. -/
theorem isClosed_perm (π : Equiv.Perm V) (e : PreTerm V) : (e.perm π).IsClosed ↔ e.IsClosed := by
  simp [fv_perm]

end Decidable

end PreTerm

/-! ### Cofinite Nominal α-Equivalence -/

section AlphaEq

variable {V : Type u} [DecidableEq V]

/-- Cofinite nominal α-equivalence on LSC pre-terms. Two abstractions or explicit substitutions
are α-equivalent when their bodies become α-equivalent after swapping the binders with any fresh
variable outside some finite exclusion set `L`. -/
inductive AlphaEq : PreTerm V → PreTerm V → Prop
  | var (x : V) : AlphaEq (.var x) (.var x)
  | app {t₁ t₂ u₁ u₂ : PreTerm V} :
      AlphaEq t₁ t₂ → AlphaEq u₁ u₂ → AlphaEq (.app t₁ u₁) (.app t₂ u₂)
  | lam {x₁ x₂ : V} {t₁ t₂ : PreTerm V} (L : Finset V) :
      (∀ z, z ∉ L → AlphaEq (t₁.swapVar x₁ z) (t₂.swapVar x₂ z)) →
      AlphaEq (.lam x₁ t₁) (.lam x₂ t₂)
  | esub {x₁ x₂ : V} {t₁ t₂ u₁ u₂ : PreTerm V} (L : Finset V) :
      (∀ z, z ∉ L → AlphaEq (t₁.swapVar x₁ z) (t₂.swapVar x₂ z)) →
      AlphaEq u₁ u₂ →
      AlphaEq (.esub t₁ x₁ u₁) (.esub t₂ x₂ u₂)

private theorem alphaEq_binder_perm (π : Equiv.Perm V) {x₁ x₂ : V} {t₁ t₂ : PreTerm V}
    {L : Finset V}
    (ih : ∀ z, z ∉ L → AlphaEq ((t₁.swapVar x₁ z).perm π) ((t₂.swapVar x₂ z).perm π)) :
    ∀ z, z ∉ L.image π →
      AlphaEq ((t₁.perm π).swapVar (π x₁) z) ((t₂.perm π).swapVar (π x₂) z) := by
  intro z hz
  have hmem : π.symm z ∉ L := fun hL =>
    hz (Finset.mem_image.mpr ⟨π.symm z, hL, π.apply_symm_apply z⟩)
  have hstep := ih (π.symm z) hmem
  rwa [PreTerm.swapVar_perm, PreTerm.swapVar_perm, π.apply_symm_apply] at hstep

/-- α-equivalence is equivariant under arbitrary variable permutations. -/
theorem AlphaEq.perm (π : Equiv.Perm V) {e₁ e₂ : PreTerm V}
    (h : AlphaEq e₁ e₂) : AlphaEq (e₁.perm π) (e₂.perm π) := by
  induction h with
  | var x => exact .var (π x)
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | lam L _ ih => exact .lam (L.image π) (alphaEq_binder_perm π ih)
  | esub L _ _ ih₁ ih₂ => exact .esub (L.image π) (alphaEq_binder_perm π ih₁) ih₂

/-- α-equivalence is congruent under variable swapping. -/
theorem AlphaEq.swapVar_congr (x y : V) {e₁ e₂ : PreTerm V}
    (h : AlphaEq e₁ e₂) : AlphaEq (e₁.swapVar x y) (e₂.swapVar x y) := by
  rw [PreTerm.swapVar_apply, PreTerm.swapVar_apply]
  exact h.perm (Equiv.swap x y)

/-- α-equivalence is reflexive. -/
theorem AlphaEq.refl (e : PreTerm V) : AlphaEq e e := by
  induction e with
  | var x => exact .var x
  | lam x _ ih => exact .lam ∅ fun z _ => ih.swapVar_congr x z
  | app _ _ iht ihu => exact .app iht ihu
  | esub _ x _ iht ihu => exact .esub ∅ (fun z _ => iht.swapVar_congr x z) ihu

/-- α-equivalence is symmetric. -/
theorem AlphaEq.symm {e₁ e₂ : PreTerm V} (h : AlphaEq e₁ e₂) : AlphaEq e₂ e₁ := by
  induction h with
  | var x => exact .var x
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | lam L _ ih => exact .lam L fun z hz => ih z hz
  | esub L _ _ ih₁ ih₂ => exact .esub L (fun z hz => ih₁ z hz) ih₂

/-- α-equivalent pre-terms have equal structural size. -/
theorem AlphaEq.size_eq [Infinite V] {e₁ e₂ : PreTerm V}
    (h : AlphaEq e₁ e₂) : e₁.size = e₂.size := by
  induction h with
  | var _ => rfl
  | app _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lam L _ ih =>
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset L
    have hsz := ih z hz
    simp only [PreTerm.size_swapVar] at hsz
    simp [hsz]
  | esub L _ _ ih₁ ih₂ =>
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset L
    have hsz := ih₁ z hz
    simp only [PreTerm.size_swapVar] at hsz
    simp [hsz, ih₂]

/-- α-equivalence is transitive. -/
theorem AlphaEq.trans {e₁ e₂ e₃ : PreTerm V}
    (h₁₂ : AlphaEq e₁ e₂) (h₂₃ : AlphaEq e₂ e₃) : AlphaEq e₁ e₃ := by
  induction h₁₂ generalizing e₃ with
  | var x =>
    cases h₂₃
    exact .var x
  | app _ _ ih₁ ih₂ =>
    cases h₂₃ with
    | app h₁' h₂' => exact .app (ih₁ h₁') (ih₂ h₂')
  | lam L₁ _ ih =>
    cases h₂₃ with
    | lam L₂ h₂ =>
      refine .lam (L₁ ∪ L₂) fun z hz => ih z ?_ (h₂ z ?_)
      · exact fun h => hz (Finset.mem_union_left _ h)
      · exact fun h => hz (Finset.mem_union_right _ h)
  | esub L₁ _ _ ih₁ ih₂ =>
    cases h₂₃ with
    | esub L₂ h₂ hu₂ =>
      refine .esub (L₁ ∪ L₂) (fun z hz => ih₁ z ?_ (h₂ z ?_)) (ih₂ hu₂)
      · exact fun h => hz (Finset.mem_union_left _ h)
      · exact fun h => hz (Finset.mem_union_right _ h)

/-- α-equivalence forms an equivalence relation on pre-terms. -/
theorem AlphaEq.equivalence : Equivalence (AlphaEq (V := V)) :=
  ⟨AlphaEq.refl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

private theorem mem_erase_iff_mem_swap {S : Finset V} {x y z : V}
    (hzy : z ≠ y) (hzS : z ∉ S) : y ∈ S.erase x ↔ Equiv.swap x z y ∈ S := by
  by_cases hyx : y = x
  · subst hyx
    simp [hzS]
  · simp [hyx, Equiv.swap_apply_of_ne_of_ne hyx (Ne.symm hzy)]

private theorem erase_eq_of_cofinite_swap [Infinite V] {S₁ S₂ L : Finset V} {x₁ x₂ : V}
    (h : ∀ z, z ∉ L → ∀ y, Equiv.swap x₁ z y ∈ S₁ ↔ Equiv.swap x₂ z y ∈ S₂) :
    S₁.erase x₁ = S₂.erase x₂ := by
  ext y
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (L ∪ S₁ ∪ S₂ ∪ {y})
  have hzL : z ∉ L := fun h' => hz (by simp [h'])
  have hz₁ : z ∉ S₁ := fun h' => hz (by simp [h'])
  have hz₂ : z ∉ S₂ := fun h' => hz (by simp [h'])
  have hzy : z ≠ y := fun h' => hz (by simp [h'])
  rw [mem_erase_iff_mem_swap hzy hz₁, mem_erase_iff_mem_swap hzy hz₂]
  exact h z hzL y

/-- α-equivalent pre-terms have identical free variable sets. -/
theorem AlphaEq.fv_eq [Infinite V] {e₁ e₂ : PreTerm V} (h : AlphaEq e₁ e₂) : e₁.fv = e₂.fv := by
  induction h with
  | var _ => rfl
  | app _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lam L _ ih =>
    simp only [PreTerm.fv_lam]
    refine erase_eq_of_cofinite_swap (L := L) fun z hz y => ?_
    rw [← PreTerm.mem_fv_swapVar_iff, ← PreTerm.mem_fv_swapVar_iff, ih z hz]
  | esub L _ _ ih₁ ih₂ =>
    simp only [PreTerm.fv_esub, ih₂]
    congr 1
    refine erase_eq_of_cofinite_swap (L := L) fun z hz y => ?_
    rw [← PreTerm.mem_fv_swapVar_iff, ← PreTerm.mem_fv_swapVar_iff, ih₁ z hz]

/-- α-equivalent pre-terms have identical shallow free variable sets. -/
theorem AlphaEq.ofv_eq [Infinite V] {e₁ e₂ : PreTerm V} (h : AlphaEq e₁ e₂) : e₁.ofv = e₂.ofv := by
  induction h with
  | var _ => rfl
  | app _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lam _ _ _ => simp
  | esub L _ _ ih₁ ih₂ =>
    simp only [PreTerm.ofv_esub, ih₂]
    congr 1
    refine erase_eq_of_cofinite_swap (L := L) fun z hz y => ?_
    rw [← PreTerm.mem_ofv_swapVar_iff, ← PreTerm.mem_ofv_swapVar_iff, ih₁ z hz]

/-- α-equivalence preserves the pure λ-term predicate. -/
theorem AlphaEq.isLambdaTerm_iff [Infinite V] {e₁ e₂ : PreTerm V}
    (h : AlphaEq e₁ e₂) : e₁.isLambdaTerm ↔ e₂.isLambdaTerm := by
  induction h with
  | var _ => rfl
  | app _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lam L _ ih =>
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset L
    have hstep := ih z hz
    simp only [PreTerm.swapVar_apply, PreTerm.isLambdaTerm_perm] at hstep
    simpa using hstep
  | esub _ _ _ _ _ => simp

/-- α-equivalence preserves the value predicate. -/
theorem AlphaEq.isValue_iff {e₁ e₂ : PreTerm V} (h : AlphaEq e₁ e₂) : e₁.IsValue ↔ e₂.IsValue := by
  cases h <;> simp

/-- α-equivalence preserves closedness. -/
theorem AlphaEq.isClosed_iff [Infinite V] {e₁ e₂ : PreTerm V}
    (h : AlphaEq e₁ e₂) : e₁.IsClosed ↔ e₂.IsClosed := by
  simp [h.fv_eq]

private theorem swap_mul_eqOn_fv {x z : V} {t : PreTerm V} {π₁ π₂ : Equiv.Perm V}
    (h : ∀ y ∈ t.fv.erase x, π₁ y = π₂ y)
    (hz : z ∉ (t.fv.erase x).image π₁ ∪ {π₁ x, π₂ x}) :
    ∀ y ∈ t.fv, (Equiv.swap (π₁ x) z * π₁) y = (Equiv.swap (π₂ x) z * π₂) y := by
  intro y hy
  simp only [Equiv.Perm.mul_apply]
  by_cases hyx : y = x
  · subst hyx
    simp
  · have hy_er : y ∈ t.fv.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
    have hpeq : π₁ y = π₂ y := h y hy_er
    have hne1 : π₁ y ≠ π₁ x := fun heq => hyx (π₁.injective heq)
    have hne2 : π₂ y ≠ π₂ x := fun heq => hyx (π₂.injective heq)
    have hnez : π₁ y ≠ z := fun heq =>
      hz (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, hy_er, heq⟩))
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hnez, ← hpeq,
      Equiv.swap_apply_of_ne_of_ne (hpeq ▸ hne2) hnez]

/-- Two permutations that agree on `e.fv` produce α-equivalent pre-terms. -/
theorem alphaEq_perm_of_eqOn_fv {e : PreTerm V} {π₁ π₂ : Equiv.Perm V}
    (h : ∀ x ∈ e.fv, π₁ x = π₂ x) : AlphaEq (e.perm π₁) (e.perm π₂) := by
  induction e generalizing π₁ π₂ with
  | var x =>
    have hx : π₁ x = π₂ x := h x (by simp)
    simp [hx, AlphaEq.var]
  | app _ _ iht ihu =>
    exact .app (iht fun x hx => h x (by simp [hx])) (ihu fun x hx => h x (by simp [hx]))
  | lam x t ih =>
    refine .lam ((t.fv.erase x).image π₁ ∪ {π₁ x, π₂ x}) fun z hz => ?_
    rw [PreTerm.swapVar_apply, PreTerm.swapVar_apply, ← PreTerm.perm_mul, ← PreTerm.perm_mul]
    exact ih (swap_mul_eqOn_fv (fun y hy => h y (by simpa using hy)) hz)
  | esub t x _ iht ihu =>
    refine .esub ((t.fv.erase x).image π₁ ∪ {π₁ x, π₂ x}) (fun z hz => ?_)
      (ihu fun y hy => h y (by simp [hy]))
    rw [PreTerm.swapVar_apply, PreTerm.swapVar_apply, ← PreTerm.perm_mul, ← PreTerm.perm_mul]
    exact iht (swap_mul_eqOn_fv (fun y hy => h y (by simp [hy])) hz)

/-- A permutation that fixes every free variable of `e` yields a pre-term α-equivalent to `e`. -/
theorem alphaEq_perm_of_idOn_fv {e : PreTerm V} {π : Equiv.Perm V}
    (h : ∀ x ∈ e.fv, π x = x) : AlphaEq (e.perm π) e := by
  have h' : AlphaEq (e.perm π) (e.perm 1) :=
    alphaEq_perm_of_eqOn_fv (fun x hx => by simpa using h x hx)
  simpa using h'

private theorem alphaEq_swap_chain {x z w : V} {t : PreTerm V}
    (hz : z = x ∨ z ∉ t.fv) (hw : w ∉ t.fv) :
    AlphaEq (t.swapVar x w) ((t.swapVar x z).swapVar z w) := by
  rw [PreTerm.swapVar_apply, PreTerm.swapVar_apply, PreTerm.swapVar_apply, ← PreTerm.perm_mul]
  refine alphaEq_perm_of_eqOn_fv fun y hy => ?_
  simp only [Equiv.Perm.mul_apply]
  by_cases hyx : y = x
  · subst hyx
    simp
  · have hyz : y ≠ z := hz.elim (fun h => h ▸ hyx) (fun h h' => h (h' ▸ hy))
    have hyw : y ≠ w := fun h => hw (h ▸ hy)
    rw [Equiv.swap_apply_of_ne_of_ne hyx hyw, Equiv.swap_apply_of_ne_of_ne hyx hyz,
      Equiv.swap_apply_of_ne_of_ne hyz hyw]

/-- Renaming a λ-binder to a fresh variable (or itself) preserves α-equivalence. -/
theorem AlphaEq.lam_swap (x z : V) (t : PreTerm V) (hz : z = x ∨ z ∉ t.fv) :
    AlphaEq (.lam x t) (.lam z (t.swapVar x z)) :=
  .lam t.fv fun _ hw => alphaEq_swap_chain hz hw

/-- Renaming an explicit substitution binder to a fresh variable (or itself) preserves
α-equivalence. -/
theorem AlphaEq.esub_swap (x z : V) (t u : PreTerm V) (hz : z = x ∨ z ∉ t.fv) :
    AlphaEq (.esub t x u) (.esub (t.swapVar x z) z u) :=
  .esub t.fv (fun _ hw => alphaEq_swap_chain hz hw) (AlphaEq.refl u)

private theorem alphaEq_binder_inv [Infinite V] {x₁ x₂ : V} {t₁ t₂ : PreTerm V} {L : Finset V}
    (hL : ∀ w, w ∉ L → AlphaEq (t₁.swapVar x₁ w) (t₂.swapVar x₂ w)) :
    ∀ z, z ≠ x₁ → z ≠ x₂ → z ∉ t₁.fv → z ∉ t₂.fv →
      AlphaEq (t₁.swapVar x₁ z) (t₂.swapVar x₂ z) := by
  intro z _ _ hzt₁ hzt₂
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset (L ∪ t₁.fv ∪ t₂.fv)
  have hwL : w ∉ L := fun h => hw (by simp [h])
  have hwt₁ : w ∉ t₁.fv := fun h => hw (by simp [h])
  have hwt₂ : w ∉ t₂.fv := fun h => hw (by simp [h])
  exact (alphaEq_swap_chain (Or.inr hwt₁) hzt₁).trans
    (((hL w hwL).swapVar_congr w z).trans (alphaEq_swap_chain (Or.inr hwt₂) hzt₂).symm)

/-- Inversion principle for α-equivalence of λ-abstractions at any fresh variable. -/
theorem AlphaEq.lam_inv [Infinite V] {x₁ x₂ : V} {t₁ t₂ : PreTerm V}
    (h : AlphaEq (.lam x₁ t₁) (.lam x₂ t₂)) :
    ∀ z, z ≠ x₁ → z ≠ x₂ → z ∉ t₁.fv → z ∉ t₂.fv →
      AlphaEq (t₁.swapVar x₁ z) (t₂.swapVar x₂ z) := by
  cases h with
  | lam _ hL => exact alphaEq_binder_inv hL

/-- Inversion principle for α-equivalence of explicit substitutions at any fresh variable. -/
theorem AlphaEq.esub_inv [Infinite V] {x₁ x₂ : V} {t₁ t₂ u₁ u₂ : PreTerm V}
    (h : AlphaEq (.esub t₁ x₁ u₁) (.esub t₂ x₂ u₂)) :
    AlphaEq u₁ u₂ ∧ ∀ z, z ≠ x₁ → z ≠ x₂ → z ∉ t₁.fv → z ∉ t₂.fv →
      AlphaEq (t₁.swapVar x₁ z) (t₂.swapVar x₂ z) := by
  cases h with
  | esub _ hL hu => exact ⟨hu, alphaEq_binder_inv hL⟩

/-- Two λ-abstractions with the same binder are α-equivalent iff their bodies are. -/
theorem AlphaEq.lam_same_iff [Infinite V] {x : V} {t₁ t₂ : PreTerm V} :
    AlphaEq (.lam x t₁) (.lam x t₂) ↔ AlphaEq t₁ t₂ := by
  constructor
  · intro h
    cases h with
    | lam L hL =>
      obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset L
      simpa using (hL z hz).swapVar_congr x z
  · intro h
    exact .lam ∅ fun z _ => h.swapVar_congr x z

/-- Two explicit substitutions with the same binder are α-equivalent iff their bodies and
substituted arguments are. -/
theorem AlphaEq.esub_same_iff [Infinite V] {x : V} {t₁ t₂ u₁ u₂ : PreTerm V} :
    AlphaEq (.esub t₁ x u₁) (.esub t₂ x u₂) ↔ AlphaEq t₁ t₂ ∧ AlphaEq u₁ u₂ := by
  constructor
  · intro h
    cases h with
    | esub L hL hu =>
      obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset L
      exact ⟨by simpa using (hL z hz).swapVar_congr x z, hu⟩
  · rintro ⟨ht, hu⟩
    exact .esub ∅ (fun z _ => ht.swapVar_congr x z) hu

private theorem bv_swapVar_of_notMem {x z : V} {t : PreTerm V}
    (hx : x ∉ t.bv) (hz : z ∉ t.bv) : (t.swapVar x z).bv = t.bv := by
  ext w
  rw [PreTerm.mem_bv_swapVar_iff]
  by_cases hwx : w = x
  · subst hwx; simp [hx, hz]
  · by_cases hwz : w = z
    · subst hwz; simp [hx, hz]
    · simp [Equiv.swap_apply_of_ne_of_ne hwx hwz]

private theorem exists_fresh_wellBound_body [Infinite V] {t' : PreTerm V} {x : V} {S : Finset V}
    (hwb : t'.WellBound) (hdisj : Disjoint t'.bv (insert x S)) :
    ∃ z, z ∉ S ∧ z ∉ t'.fv ∧ z ∉ (t'.swapVar x z).bv ∧ (t'.swapVar x z).bv = t'.bv ∧
      (t'.swapVar x z).WellBound ∧ Disjoint t'.bv S := by
  have hx_bv : x ∉ t'.bv := fun hx =>
    Finset.disjoint_left.mp hdisj hx (Finset.mem_insert_self x S)
  have hdisj_S : Disjoint t'.bv S :=
    Finset.disjoint_of_subset_right (Finset.subset_insert x S) hdisj
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (S ∪ t'.bv ∪ t'.fv)
  have hz_S : z ∉ S := fun h => hz (by simp [h])
  have hz_bv : z ∉ t'.bv := fun h => hz (by simp [h])
  have hz_fv : z ∉ t'.fv := fun h => hz (by simp [h])
  have hbv : (t'.swapVar x z).bv = t'.bv := bv_swapVar_of_notMem hx_bv hz_bv
  exact ⟨z, hz_S, hz_fv, hbv ▸ hz_bv, hbv, (PreTerm.wellBound_perm (Equiv.swap x z) t').mpr hwb,
    hdisj_S⟩

/-- Every pre-term over an infinite variable type is α-equivalent to a well-bound pre-term whose
bound variables are disjoint from any specified finite set `S`. -/
theorem exists_wellBound_alphaEq [Infinite V] (e : PreTerm V) (S : Finset V) :
    ∃ e', AlphaEq e e' ∧ e'.WellBound ∧ Disjoint e'.bv S := by
  induction e generalizing S with
  | var x => exact ⟨.var x, AlphaEq.refl _, by simp, by simp⟩
  | lam x t ih =>
    obtain ⟨t', ht, hwb, hdisj⟩ := ih (insert x S)
    obtain ⟨z, hz_S, hz_fv, hz_bv, hbv, hwb', hdisj_S⟩ := exists_fresh_wellBound_body hwb hdisj
    refine ⟨.lam z (t'.swapVar x z),
      (AlphaEq.lam_same_iff.mpr ht).trans (AlphaEq.lam_swap x z t' (Or.inr hz_fv)), ?_, ?_⟩
    · rw [PreTerm.wellBound_iff, PreTerm.boundVarList_lam, List.nodup_cons]
      exact ⟨fun h => hz_bv ((PreTerm.mem_bv_iff_mem_boundVarList _ _).mpr h), hwb'⟩
    · rw [PreTerm.bv_lam, hbv]
      exact Finset.disjoint_insert_left.mpr ⟨hz_S, hdisj_S⟩
  | app t u iht ihu =>
    obtain ⟨t', ht, hwb_t, hdisj_t⟩ := iht S
    obtain ⟨u', hu, hwb_u, hdisj_u⟩ := ihu (S ∪ t'.bv)
    have hdisj_uS : Disjoint u'.bv S :=
      Finset.disjoint_of_subset_right Finset.subset_union_left hdisj_u
    have hdisj_ut : Disjoint u'.bv t'.bv :=
      Finset.disjoint_of_subset_right Finset.subset_union_right hdisj_u
    refine ⟨.app t' u', .app ht hu, ?_, ?_⟩
    · rw [PreTerm.wellBound_iff, PreTerm.boundVarList_app, List.nodup_append]
      refine ⟨hwb_t, hwb_u, fun a ha b hb hab => ?_⟩
      subst hab
      rw [← PreTerm.mem_bv_iff_mem_boundVarList] at ha hb
      exact Finset.disjoint_left.mp hdisj_ut hb ha
    · rw [PreTerm.bv_app]
      exact Finset.disjoint_union_left.mpr ⟨hdisj_t, hdisj_uS⟩
  | esub t x u iht ihu =>
    obtain ⟨t', ht, hwb_t, hdisj_t⟩ := iht (insert x S)
    obtain ⟨z, hz_S, hz_fv, hz_bv, hbv, hwb_t', hdisj_tS⟩ :=
      exists_fresh_wellBound_body hwb_t hdisj_t
    obtain ⟨u', hu, hwb_u, hdisj_u⟩ := ihu (insert z (S ∪ t'.bv))
    have hz_ubv : z ∉ u'.bv := fun h =>
      Finset.disjoint_left.mp hdisj_u h (Finset.mem_insert_self z _)
    have hdisj_uSt : Disjoint u'.bv (S ∪ t'.bv) :=
      Finset.disjoint_of_subset_right (Finset.subset_insert z _) hdisj_u
    have hdisj_uS : Disjoint u'.bv S :=
      Finset.disjoint_of_subset_right Finset.subset_union_left hdisj_uSt
    have hdisj_ut : Disjoint u'.bv t'.bv :=
      Finset.disjoint_of_subset_right Finset.subset_union_right hdisj_uSt
    refine ⟨.esub (t'.swapVar x z) z u',
      (AlphaEq.esub_same_iff.mpr ⟨ht, hu⟩).trans (AlphaEq.esub_swap x z t' u' (Or.inr hz_fv)),
      ?_, ?_⟩
    · rw [PreTerm.wellBound_iff, PreTerm.boundVarList_esub, List.nodup_cons, List.nodup_append]
      refine ⟨?_, hwb_t', hwb_u, fun a ha b hb hab => ?_⟩
      · intro hmem
        rcases List.mem_append.mp hmem with hmem | hmem
        · exact hz_bv ((PreTerm.mem_bv_iff_mem_boundVarList _ _).mpr hmem)
        · exact hz_ubv ((PreTerm.mem_bv_iff_mem_boundVarList _ _).mpr hmem)
      · subst hab
        rw [← PreTerm.mem_bv_iff_mem_boundVarList, hbv] at ha
        rw [← PreTerm.mem_bv_iff_mem_boundVarList] at hb
        exact Finset.disjoint_left.mp hdisj_ut hb ha
    · rw [PreTerm.bv_esub, hbv]
      exact Finset.disjoint_insert_left.mpr
        ⟨hz_S, Finset.disjoint_union_left.mpr ⟨hdisj_tS, hdisj_uS⟩⟩

end AlphaEq

/-- Explicit setoid on pre-terms induced by cofinite nominal α-equivalence. -/
def AlphaEq.setoid (V : Type u) [DecidableEq V] : Setoid (PreTerm V) where
  r := AlphaEq
  iseqv := AlphaEq.equivalence

theorem AlphaEq.setoid_def (V : Type u) [DecidableEq V] :
    AlphaEq.setoid V = ⟨AlphaEq, AlphaEq.equivalence⟩ := by rfl

@[simp] theorem AlphaEq.setoid_r {V : Type u} [DecidableEq V] (e₁ e₂ : PreTerm V) :
    (AlphaEq.setoid V).r e₁ e₂ ↔ AlphaEq e₁ e₂ := by rfl

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Two λ-abstractions with distinct binders can be α-equivalent. -/
theorem exists_alphaEq_distinct_binders :
    ∃ x y : ℕ, x ≠ y ∧ AlphaEq (PreTerm.lam x (.var x)) (PreTerm.lam y (.var y)) := by
  refine ⟨0, 1, by decide, AlphaEq.lam ∅ fun z _ => ?_⟩
  simp only [PreTerm.swapVar_var, Equiv.swap_apply_left]
  exact AlphaEq.var z

/-- Distinct pre-terms with different free variables are not α-equivalent. -/
theorem exists_not_alphaEq : ∃ e₁ e₂ : PreTerm ℕ, ¬ AlphaEq e₁ e₂ := by
  refine ⟨.lam 0 (.var 0), .lam 0 (.var 1), fun h => ?_⟩
  have hfv := h.fv_eq
  have h1 : (1 : ℕ) ∈ (PreTerm.lam 0 (.var 1)).fv := by simp
  rw [← hfv] at h1
  simp at h1

/-- There exists a closed, well-bound pre-term that is not a pure λ-term. -/
theorem exists_wellBound_witness :
    ∃ e : PreTerm ℕ, e.WellBound ∧ e.IsClosed ∧ ¬ e.isLambdaTerm := by
  refine ⟨.esub (.lam 0 (.var 0)) 1 (.lam 2 (.var 2)), ?_, ?_, ?_⟩
  · simp [PreTerm.WellBound]
  · simp [PreTerm.IsClosed]
  · simp

/-- There exists a pre-term that fails to be well-bound due to repeated binders. -/
theorem exists_not_wellBound : ∃ e : PreTerm ℕ, ¬ e.WellBound := by
  refine ⟨.lam 0 (.lam 0 (.var 0)), ?_⟩
  simp [PreTerm.WellBound]

end Witnesses

end LinearSubstitutionCalculus
