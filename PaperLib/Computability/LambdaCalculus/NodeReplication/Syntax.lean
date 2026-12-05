module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Syntax, Substitution, Contexts, and Levels for the Node Replication Calculus

This module defines the syntactic foundations of the node replication $\lambda$-calculus
($\lambda_R$), an explicit-substitution calculus separating sharing (`esub`) from abstraction
duplication (`dist`).

## Main declarations

- **Terms and cut kinds**: `NodeReplication.CutKind`, `NodeReplication.CutKind.isES`,
  `NodeReplication.Term`, `NodeReplication.Term.esub`, `NodeReplication.Term.dist`,
  `NodeReplication.Term.idTerm`, `NodeReplication.Term.isLam`, `NodeReplication.Term.isPure`,
  `NodeReplication.Term.IsPure`, `NodeReplication.Term.isRTerm`, `NodeReplication.Term.IsRTerm`.
- **Variables, size, and levels**: `NodeReplication.Term.fv`, `NodeReplication.Term.bv`,
  `NodeReplication.Term.occCount`, `NodeReplication.Term.size`, `NodeReplication.Term.level`.
- **Renaming, $\alpha$-equivalence, substitution, and unfolding**: `NodeReplication.freshVar`,
  `NodeReplication.Term.perm`, `NodeReplication.Term.swapVar`, `NodeReplication.AlphaEq`,
  `NodeReplication.Term.subst`, `NodeReplication.Term.unfold`.
- **Contexts**: `NodeReplication.PreCtx`, `NodeReplication.Ctx`, `NodeReplication.ListCtx`,
  `NodeReplication.NeedCtx`, together with hole-filling, capture avoidance, composition, domains,
  levels, and list-context unfolding.
- **Non-vacuity**: `NodeReplication.exists_isRTerm_not_isPure`,
  `NodeReplication.exists_not_isRTerm`, `NodeReplication.exists_alphaEq_ne`.

All results are proved under standard Lean axioms.
-/

namespace NodeReplication

public section

/-! ### Cut kinds and terms -/

/-- The two kinds of explicit cuts in the node replication calculus: explicit substitutions
(`esub`, written `[x / u]`) and explicit distributors (`dist`, written `[x // λy.u]`). -/
inductive CutKind : Type
  | esub
  | dist
  deriving DecidableEq, Repr

namespace CutKind

/-- Indicator function returning `1` for an explicit substitution and `0` for a distributor. -/
def isES : CutKind → ℕ
  | .esub => 1
  | .dist => 0

@[simp] theorem isES_esub : CutKind.esub.isES = 1 := by rfl

@[simp] theorem isES_dist : CutKind.dist.isES = 0 := by rfl

end CutKind

/-- Raw terms of the node replication calculus over natural-number variable names. -/
inductive Term : Type
  | var (x : ℕ)
  | lam (x : ℕ) (t : Term)
  | app (t u : Term)
  | cut (k : CutKind) (t : Term) (x : ℕ) (u : Term)
  deriving DecidableEq, Repr

namespace Term

/-- Explicit substitution `t [x / u]`. -/
public abbrev esub (t : Term) (x : ℕ) (u : Term) : Term :=
  .cut .esub t x u

/-- Explicit distributor `t [x // u]`. -/
public abbrev dist (t : Term) (x : ℕ) (u : Term) : Term :=
  .cut .dist t x u

/-- The canonical identity abstraction `λ0. 0`. -/
def idTerm : Term :=
  .lam 0 (.var 0)

theorem idTerm_def : idTerm = .lam 0 (.var 0) := by rfl

/-- Boolean test checking whether the outermost constructor is a lambda abstraction. -/
def isLam : Term → Bool
  | .lam _ _ => true
  | _ => false

@[simp] theorem isLam_var (x : ℕ) : (Term.var x).isLam = false := by rfl

@[simp] theorem isLam_lam (x : ℕ) (t : Term) : (Term.lam x t).isLam = true := by rfl

@[simp] theorem isLam_app (t u : Term) : (Term.app t u).isLam = false := by rfl

@[simp] theorem isLam_cut (k : CutKind) (t : Term) (x : ℕ) (u : Term) :
    (Term.cut k t x u).isLam = false := by rfl

theorem isLam_eq_true_iff (t : Term) : t.isLam = true ↔ ∃ x u, t = .lam x u := by
  cases t with
  | var x => simp
  | lam x u => exact ⟨fun _ => ⟨x, u, rfl⟩, fun _ => rfl⟩
  | app t u => simp
  | cut k t x u => simp

/-- Boolean predicate recognizing pure $\lambda$-terms (terms without explicit cuts). -/
def isPure : Term → Bool
  | .var _ => true
  | .lam _ t => t.isPure
  | .app t u => t.isPure && u.isPure
  | .cut _ _ _ _ => false

/-- Prop-level predicate asserting that a term is a pure $\lambda$-term. -/
def IsPure (t : Term) : Prop :=
  t.isPure = true

theorem isPure_def (t : Term) : t.IsPure ↔ t.isPure = true := Iff.rfl

@[simp] theorem isPure_var (x : ℕ) : (Term.var x).isPure = true := by rfl

@[simp] theorem isPure_lam (x : ℕ) (t : Term) : (Term.lam x t).isPure = t.isPure := by rfl

@[simp] theorem isPure_app (t u : Term) :
    (Term.app t u).isPure = (t.isPure && u.isPure) := by rfl

@[simp] theorem isPure_cut (k : CutKind) (t : Term) (x : ℕ) (u : Term) :
    (Term.cut k t x u).isPure = false := by rfl

@[simp] theorem isPure_var_iff (x : ℕ) : (Term.var x).IsPure ↔ True := by simp [isPure_def]

@[simp] theorem isPure_lam_iff (x : ℕ) (t : Term) :
    (Term.lam x t).IsPure ↔ t.IsPure := by simp [isPure_def]

@[simp] theorem isPure_app_iff (t u : Term) :
    (Term.app t u).IsPure ↔ t.IsPure ∧ u.IsPure := by simp [isPure_def]

@[simp] theorem isPure_cut_iff (k : CutKind) (t : Term) (x : ℕ) (u : Term) :
    (Term.cut k t x u).IsPure ↔ False := by simp [isPure_def]

/-- Boolean predicate recognizing well-formed $\lambda_R$-terms, in which every explicit
distributor carries a lambda abstraction as its right-hand side. -/
def isRTerm : Term → Bool
  | .var _ => true
  | .lam _ t => t.isRTerm
  | .app t u => t.isRTerm && u.isRTerm
  | .cut .esub t _ u => t.isRTerm && u.isRTerm
  | .cut .dist t _ u => t.isRTerm && u.isRTerm && u.isLam

/-- Prop-level predicate asserting that a term is a well-formed $\lambda_R$-term. -/
def IsRTerm (t : Term) : Prop :=
  t.isRTerm = true

theorem isRTerm_def (t : Term) : t.IsRTerm ↔ t.isRTerm = true := Iff.rfl

@[simp] theorem isRTerm_var (x : ℕ) : (Term.var x).isRTerm = true := by rfl

@[simp] theorem isRTerm_lam (x : ℕ) (t : Term) : (Term.lam x t).isRTerm = t.isRTerm := by rfl

@[simp] theorem isRTerm_app (t u : Term) :
    (Term.app t u).isRTerm = (t.isRTerm && u.isRTerm) := by rfl

@[simp] theorem isRTerm_cut_esub (t : Term) (x : ℕ) (u : Term) :
    (Term.cut .esub t x u).isRTerm = (t.isRTerm && u.isRTerm) := by rfl

@[simp] theorem isRTerm_cut_dist (t : Term) (x : ℕ) (u : Term) :
    (Term.cut .dist t x u).isRTerm = (t.isRTerm && u.isRTerm && u.isLam) := by rfl

@[simp] theorem isRTerm_var_iff (x : ℕ) : (Term.var x).IsRTerm ↔ True := by simp [isRTerm_def]

@[simp] theorem isRTerm_lam_iff (x : ℕ) (t : Term) :
    (Term.lam x t).IsRTerm ↔ t.IsRTerm := by simp [isRTerm_def]

@[simp] theorem isRTerm_app_iff (t u : Term) :
    (Term.app t u).IsRTerm ↔ t.IsRTerm ∧ u.IsRTerm := by simp [isRTerm_def]

@[simp] theorem isRTerm_esub_iff (t : Term) (x : ℕ) (u : Term) :
    (Term.cut .esub t x u).IsRTerm ↔ t.IsRTerm ∧ u.IsRTerm := by simp [isRTerm_def]

@[simp] theorem isRTerm_dist_iff (t : Term) (x : ℕ) (u : Term) :
    (Term.cut .dist t x u).IsRTerm ↔ t.IsRTerm ∧ u.IsRTerm ∧ u.isLam = true := by
  simp [isRTerm_def, and_assoc]

/-- Every pure $\lambda$-term is a well-formed $\lambda_R$-term. -/
theorem IsPure.isRTerm {t : Term} (h : t.IsPure) : t.IsRTerm := by
  induction t with
  | var x => simp
  | lam x t ih => exact (isRTerm_lam_iff x t).mpr (ih ((isPure_lam_iff x t).mp h))
  | app t u iht ihu =>
    rcases (isPure_app_iff t u).mp h with ⟨ht, hu⟩
    exact (isRTerm_app_iff t u).mpr ⟨iht ht, ihu hu⟩
  | cut k t x u => exact ((isPure_cut_iff k t x u).mp h).elim

instance instNontrivial : Nontrivial Term :=
  ⟨⟨.var 0, .var 1, by decide⟩⟩

/-! ### Free variables, bound variables, occurrence count, size, and levels -/

/-- The finite set of free variables of a term. -/
def fv : Term → Finset ℕ
  | .var x => {x}
  | .lam x t => t.fv.erase x
  | .app t u => t.fv ∪ u.fv
  | .cut _ t x u => t.fv.erase x ∪ u.fv

@[simp] theorem fv_var (x : ℕ) : (Term.var x).fv = {x} := by rfl

@[simp] theorem fv_lam (x : ℕ) (t : Term) : (Term.lam x t).fv = t.fv.erase x := by rfl

@[simp] theorem fv_app (t u : Term) : (Term.app t u).fv = t.fv ∪ u.fv := by rfl

@[simp] theorem fv_cut (k : CutKind) (t : Term) (x : ℕ) (u : Term) :
    (Term.cut k t x u).fv = t.fv.erase x ∪ u.fv := by rfl

/-- The finite set of variables bound by abstractions or explicit cuts in a term. -/
def bv : Term → Finset ℕ
  | .var _ => ∅
  | .lam x t => insert x t.bv
  | .app t u => t.bv ∪ u.bv
  | .cut _ t x u => insert x (t.bv ∪ u.bv)

@[simp] theorem bv_var (x : ℕ) : (Term.var x).bv = ∅ := by rfl

@[simp] theorem bv_lam (x : ℕ) (t : Term) : (Term.lam x t).bv = insert x t.bv := by rfl

@[simp] theorem bv_app (t u : Term) : (Term.app t u).bv = t.bv ∪ u.bv := by rfl

@[simp] theorem bv_cut (k : CutKind) (t : Term) (x : ℕ) (u : Term) :
    (Term.cut k t x u).bv = insert x (t.bv ∪ u.bv) := by rfl

/-- The number of free occurrences of variable `x` in a term. -/
def occCount (x : ℕ) : Term → ℕ
  | .var y => if y = x then 1 else 0
  | .lam y t => if y = x then 0 else t.occCount x
  | .app t u => t.occCount x + u.occCount x
  | .cut _ t y u => (if y = x then 0 else t.occCount x) + u.occCount x

@[simp] theorem occCount_var (x y : ℕ) :
    (Term.var y).occCount x = if y = x then 1 else 0 := by rfl

@[simp] theorem occCount_lam (x y : ℕ) (t : Term) :
    (Term.lam y t).occCount x = if y = x then 0 else t.occCount x := by rfl

@[simp] theorem occCount_app (x : ℕ) (t u : Term) :
    (Term.app t u).occCount x = t.occCount x + u.occCount x := by rfl

@[simp] theorem occCount_cut (x : ℕ) (k : CutKind) (t : Term) (y : ℕ) (u : Term) :
    (Term.cut k t y u).occCount x = (if y = x then 0 else t.occCount x) + u.occCount x := by rfl

/-- A variable has zero free occurrences in a term if and only if it is not free in that term. -/
theorem occCount_eq_zero_iff (x : ℕ) (t : Term) : t.occCount x = 0 ↔ x ∉ t.fv := by
  induction t with
  | var y => simp [eq_comm]
  | lam y t ih =>
    by_cases h : y = x
    · subst h; simp
    · simp [h, Ne.symm h, ih]
  | app t u iht ihu => simp [iht, ihu]
  | cut k t y u iht ihu =>
    by_cases h : y = x
    · subst h; simp [ihu]
    · simp [h, Ne.symm h, iht, ihu]

/-- Structural size (number of AST nodes) of a term. -/
def size : Term → ℕ
  | .var _ => 1
  | .lam _ t => t.size + 1
  | .app t u => t.size + u.size + 1
  | .cut _ t _ u => t.size + u.size + 1

@[simp] theorem size_var (x : ℕ) : (Term.var x).size = 1 := by rfl

@[simp] theorem size_lam (x : ℕ) (t : Term) : (Term.lam x t).size = t.size + 1 := by rfl

@[simp] theorem size_app (t u : Term) : (Term.app t u).size = t.size + u.size + 1 := by rfl

@[simp] theorem size_cut (k : CutKind) (t : Term) (x : ℕ) (u : Term) :
    (Term.cut k t x u).size = t.size + u.size + 1 := by rfl

/-- Every term has strictly positive structural size. -/
theorem size_pos (t : Term) : 0 < t.size := by
  cases t <;> simp

/-- The explicit-substitution level of variable `z` in a term. -/
def level (z : ℕ) : Term → ℕ
  | .var _ => 0
  | .app t₁ t₂ => max (t₁.level z) (t₂.level z)
  | .lam x t => if z = x then 0 else t.level z
  | .cut k t x u =>
    if z ∉ u.fv then (if z = x then 0 else t.level z)
    else max (if z = x then 0 else t.level z) (t.level x + u.level z + k.isES)

@[simp] theorem level_var (z x : ℕ) : (Term.var x).level z = 0 := by rfl

@[simp] theorem level_app (z : ℕ) (t₁ t₂ : Term) :
    (Term.app t₁ t₂).level z = max (t₁.level z) (t₂.level z) := by rfl

@[simp] theorem level_lam (z x : ℕ) (t : Term) :
    (Term.lam x t).level z = if z = x then 0 else t.level z := by rfl

@[simp] theorem level_cut (z : ℕ) (k : CutKind) (t : Term) (x : ℕ) (u : Term) :
    (Term.cut k t x u).level z =
      if z ∉ u.fv then (if z = x then 0 else t.level z)
      else max (if z = x then 0 else t.level z) (t.level x + u.level z + k.isES) := by rfl

theorem level_lam_of_ne {z x : ℕ} (h : z ≠ x) (t : Term) :
    (Term.lam x t).level z = t.level z := by simp [h]

theorem level_cut_of_notMem {z : ℕ} {k : CutKind} {t : Term} {x : ℕ} {u : Term}
    (h : z ∉ u.fv) :
    (Term.cut k t x u).level z = if z = x then 0 else t.level z := by simp [h]

theorem level_cut_of_mem_of_ne {z : ℕ} {k : CutKind} {t : Term} {x : ℕ} {u : Term}
    (hz : z ∈ u.fv) (hne : z ≠ x) :
    (Term.cut k t x u).level z = max (t.level z) (t.level x + u.level z + k.isES) := by
  simp [hz, hne]

/-- If `z` does not occur free in `t`, then its level in `t` is `0`. -/
theorem level_eq_zero_of_notMem {z : ℕ} {t : Term} (h : z ∉ t.fv) : t.level z = 0 := by
  induction t with
  | var x => simp
  | lam x t ih =>
    simp only [fv_lam, Finset.mem_erase, not_and] at h
    by_cases hzx : z = x
    · simp [hzx]
    · simp [hzx, ih (h hzx)]
  | app t u iht ihu =>
    simp only [fv_app, Finset.mem_union, not_or] at h
    simp [iht h.1, ihu h.2]
  | cut k t x u iht _ =>
    simp only [fv_cut, Finset.mem_union, Finset.mem_erase, not_or, not_and] at h
    rw [level_cut_of_notMem h.2]
    by_cases hzx : z = x
    · simp [hzx]
    · simp [hzx, iht (h.1 hzx)]

/-- Every variable has level `0` in any pure $\lambda$-term. -/
theorem level_of_isPure {z : ℕ} {t : Term} (h : t.IsPure) : t.level z = 0 := by
  induction t with
  | var x => simp
  | lam x t ih => simp [ih ((isPure_lam_iff x t).mp h)]
  | app t u iht ihu =>
    rcases (isPure_app_iff t u).mp h with ⟨ht, hu⟩
    simp [iht ht, ihu hu]
  | cut k t x u => exact ((isPure_cut_iff k t x u).mp h).elim

end Term

/-! ### Fresh variables, permutations, $\alpha$-equivalence, substitution, and unfolding -/

/-- A deterministic variable fresh with respect to a finite set of variables `s`. -/
def freshVar (s : Finset ℕ) : ℕ :=
  s.sup id + 1

theorem freshVar_def (s : Finset ℕ) : freshVar s = s.sup id + 1 := by rfl

/-- `freshVar s` does not belong to `s`. -/
theorem freshVar_notMem (s : Finset ℕ) : freshVar s ∉ s := by
  intro h
  have hle : freshVar s ≤ s.sup id := Finset.le_sup (f := id) h
  rw [freshVar_def] at hle
  omega

namespace Term

/-- Action of a variable permutation on a term. -/
def perm (π : Equiv.Perm ℕ) : Term → Term
  | .var x => .var (π x)
  | .lam x t => .lam (π x) (t.perm π)
  | .app t u => .app (t.perm π) (u.perm π)
  | .cut k t x u => .cut k (t.perm π) (π x) (u.perm π)

@[simp] theorem perm_var (π : Equiv.Perm ℕ) (x : ℕ) :
    (Term.var x).perm π = .var (π x) := by rfl

@[simp] theorem perm_lam (π : Equiv.Perm ℕ) (x : ℕ) (t : Term) :
    (Term.lam x t).perm π = .lam (π x) (t.perm π) := by rfl

@[simp] theorem perm_app (π : Equiv.Perm ℕ) (t u : Term) :
    (Term.app t u).perm π = .app (t.perm π) (u.perm π) := by rfl

@[simp] theorem perm_cut (π : Equiv.Perm ℕ) (k : CutKind) (t : Term) (x : ℕ) (u : Term) :
    (Term.cut k t x u).perm π = .cut k (t.perm π) (π x) (u.perm π) := by rfl

@[simp] theorem perm_id (t : Term) : t.perm (1 : Equiv.Perm ℕ) = t := by
  induction t <;> simp [*]

@[simp] theorem perm_refl (t : Term) : t.perm (Equiv.refl ℕ) = t :=
  perm_id t

theorem perm_comp (π₁ π₂ : Equiv.Perm ℕ) (t : Term) :
    (t.perm π₂).perm π₁ = t.perm (π₁ * π₂) := by
  induction t <;> simp [*]

@[simp] theorem perm_size (π : Equiv.Perm ℕ) (t : Term) : (t.perm π).size = t.size := by
  induction t <;> simp [*]

@[simp] theorem perm_isLam (π : Equiv.Perm ℕ) (t : Term) : (t.perm π).isLam = t.isLam := by
  cases t <;> simp

@[simp] theorem perm_isPure (π : Equiv.Perm ℕ) (t : Term) : (t.perm π).isPure = t.isPure := by
  induction t <;> simp [*]

@[simp] theorem perm_isPure_iff (π : Equiv.Perm ℕ) (t : Term) :
    (t.perm π).IsPure ↔ t.IsPure := by simp [isPure_def]

@[simp] theorem perm_isRTerm (π : Equiv.Perm ℕ) (t : Term) :
    (t.perm π).isRTerm = t.isRTerm := by
  induction t with
  | cut k _ _ _ iht ihu => cases k <;> simp [iht, ihu]
  | _ => simp [*]

@[simp] theorem perm_isRTerm_iff (π : Equiv.Perm ℕ) (t : Term) :
    (t.perm π).IsRTerm ↔ t.IsRTerm := by simp [isRTerm_def]

/-- A variable `x` is free in `t.perm π` if and only if `π.symm x` is free in `t`. -/
@[simp] theorem mem_fv_perm (π : Equiv.Perm ℕ) (x : ℕ) (t : Term) :
    x ∈ (t.perm π).fv ↔ π.symm x ∈ t.fv := by
  induction t with
  | var y => simp [(Equiv.symm_apply_eq π).symm]
  | lam y t ih => simp [ih, Equiv.symm_apply_eq]
  | app t u iht ihu => simp [iht, ihu]
  | cut k t y u iht ihu => simp [iht, ihu, Equiv.symm_apply_eq]

/-- Swapping two variable names throughout a term. -/
def swapVar (x y : ℕ) (t : Term) : Term :=
  t.perm (Equiv.swap x y)

theorem swapVar_def (x y : ℕ) (t : Term) : t.swapVar x y = t.perm (Equiv.swap x y) := by rfl

@[simp] theorem swapVar_self (x : ℕ) (t : Term) : t.swapVar x x = t := by
  simp [swapVar_def]

theorem swapVar_comm (x y : ℕ) (t : Term) : t.swapVar x y = t.swapVar y x := by
  rw [swapVar_def, swapVar_def, Equiv.swap_comm]

@[simp]
theorem swapVar_involutive (x y : ℕ) (t : Term) : (t.swapVar x y).swapVar x y = t := by
  rw [swapVar_def, swapVar_def, perm_comp]
  have h : Equiv.swap x y * Equiv.swap x y = (1 : Equiv.Perm ℕ) := by
    ext z
    simp
  rw [h, perm_id]

@[simp]
theorem swapVar_size (x y : ℕ) (t : Term) : (t.swapVar x y).size = t.size := by
  rw [swapVar_def, perm_size]

end Term

/-- Cofinite $\alpha$-equivalence on raw $\lambda_R$-terms. -/
inductive AlphaEq : Term → Term → Prop
  | var (x : ℕ) : AlphaEq (.var x) (.var x)
  | app {t₁ t₂ u₁ u₂ : Term} :
      AlphaEq t₁ t₂ → AlphaEq u₁ u₂ → AlphaEq (.app t₁ u₁) (.app t₂ u₂)
  | lam {x₁ x₂ : ℕ} {t₁ t₂ : Term} (L : Finset ℕ) :
      (∀ z, z ∉ L → AlphaEq (t₁.swapVar x₁ z) (t₂.swapVar x₂ z)) →
      AlphaEq (.lam x₁ t₁) (.lam x₂ t₂)
  | cut {k : CutKind} {x₁ x₂ : ℕ} {t₁ t₂ u₁ u₂ : Term} (L : Finset ℕ) :
      (∀ z, z ∉ L → AlphaEq (t₁.swapVar x₁ z) (t₂.swapVar x₂ z)) →
      AlphaEq u₁ u₂ → AlphaEq (.cut k t₁ x₁ u₁) (.cut k t₂ x₂ u₂)

/-- $\alpha$-equivalence is reflexive. -/
theorem AlphaEq.refl (t : Term) : AlphaEq t t := by
  induction hn : t.size using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    cases t with
    | var x => exact .var x
    | app t₁ t₂ =>
      simp only [Term.size_app] at hn
      exact .app (ih t₁.size (by omega) t₁ rfl) (ih t₂.size (by omega) t₂ rfl)
    | lam x t₁ =>
      simp only [Term.size_lam] at hn
      refine .lam ∅ fun z _ => ih (t₁.swapVar x z).size ?_ (t₁.swapVar x z) rfl
      rw [Term.swapVar_size]; omega
    | cut k t₁ x u₁ =>
      simp only [Term.size_cut] at hn
      refine .cut ∅ (fun z _ => ih (t₁.swapVar x z).size ?_ (t₁.swapVar x z) rfl)
        (ih u₁.size (by omega) u₁ rfl)
      rw [Term.swapVar_size]; omega

/-- $\alpha$-equivalence is symmetric. -/
theorem AlphaEq.symm {t₁ t₂ : Term} (h : AlphaEq t₁ t₂) : AlphaEq t₂ t₁ := by
  induction h with
  | var x => exact .var x
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | lam L _ ih => exact .lam L fun z hz => ih z hz
  | cut L _ _ ih₁ ih₂ => exact .cut L (fun z hz => ih₁ z hz) ih₂

namespace Term

/-- Capture-avoiding meta-level substitution `t {x / u}`, defined by well-founded recursion on
`t.size` and renaming binders to a deterministic fresh variable when needed. -/
def subst (x : ℕ) (u : Term) (t : Term) : Term :=
  match t with
  | .var y => if y = x then u else .var y
  | .app t₁ t₂ => .app (subst x u t₁) (subst x u t₂)
  | .lam y t' =>
    if y = x then .lam y t'
    else if y ∈ u.fv then
      let z := freshVar ({x, y} ∪ t'.fv ∪ u.fv)
      .lam z (subst x u (t'.swapVar y z))
    else .lam y (subst x u t')
  | .cut k t' y s =>
    let s' := subst x u s
    if y = x then .cut k t' y s'
    else if y ∈ u.fv then
      let z := freshVar ({x, y} ∪ t'.fv ∪ u.fv)
      .cut k (subst x u (t'.swapVar y z)) z s'
    else .cut k (subst x u t') y s'
termination_by t.size
decreasing_by
  all_goals (simp only [size_app, size_lam, size_cut, swapVar_size]; omega)

@[simp] theorem subst_var (x y : ℕ) (u : Term) :
    subst x u (.var y) = if y = x then u else .var y := by rw [subst]

theorem subst_var_self (x : ℕ) (u : Term) : subst x u (.var x) = u := by simp

theorem subst_var_ne {x y : ℕ} (h : y ≠ x) (u : Term) :
    subst x u (.var y) = .var y := by simp [h]

@[simp] theorem subst_app (x : ℕ) (u t₁ t₂ : Term) :
    subst x u (.app t₁ t₂) = .app (subst x u t₁) (subst x u t₂) := by rw [subst]

@[simp] theorem subst_lam_eq (x : ℕ) (u t : Term) :
    subst x u (.lam x t) = .lam x t := by rw [subst]; simp

theorem subst_lam_of_notMem {x y : ℕ} {u t : Term} (hne : y ≠ x) (hnot : y ∉ u.fv) :
    subst x u (.lam y t) = .lam y (subst x u t) := by
  rw [subst]; simp [hne, hnot]

theorem subst_lam_eq_fresh (x y : ℕ) (u t : Term) :
    subst x u (.lam y t) =
      if y = x then .lam y t
      else if y ∈ u.fv then
        let z := freshVar ({x, y} ∪ t.fv ∪ u.fv)
        .lam z (subst x u (t.swapVar y z))
      else .lam y (subst x u t) := by rw [subst]

@[simp] theorem subst_cut_eq (k : CutKind) (x : ℕ) (u t s : Term) :
    subst x u (.cut k t x s) = .cut k t x (subst x u s) := by rw [subst]; simp

theorem subst_cut_of_notMem {k : CutKind} {x y : ℕ} {u t s : Term}
    (hne : y ≠ x) (hnot : y ∉ u.fv) :
    subst x u (.cut k t y s) = .cut k (subst x u t) y (subst x u s) := by
  rw [subst]; simp [hne, hnot]

theorem subst_cut_eq_fresh (k : CutKind) (x y : ℕ) (u t s : Term) :
    subst x u (.cut k t y s) =
      if y = x then .cut k t y (subst x u s)
      else if y ∈ u.fv then
        let z := freshVar ({x, y} ∪ t.fv ∪ u.fv)
        .cut k (subst x u (t.swapVar y z)) z (subst x u s)
      else .cut k (subst x u t) y (subst x u s) := by rw [subst]

/-- Substituting a pure term into a pure term yields a pure term. -/
theorem isPure_subst {x : ℕ} {u t : Term} (hu : u.IsPure) (ht : t.IsPure) :
    (subst x u t).IsPure := by
  induction hn : t.size using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    cases t with
    | var y =>
      rw [subst_var]
      split_ifs
      · exact hu
      · simp
    | app t₁ t₂ =>
      simp only [size_app] at hn
      rcases (isPure_app_iff t₁ t₂).mp ht with ⟨ht₁, ht₂⟩
      rw [subst_app, isPure_app_iff]
      exact ⟨ih t₁.size (by omega) ht₁ rfl, ih t₂.size (by omega) ht₂ rfl⟩
    | lam y t' =>
      simp only [size_lam] at hn
      have ht' : t'.IsPure := (isPure_lam_iff y t').mp ht
      rw [subst_lam_eq_fresh]
      split_ifs with h₁ h₂
      · exact ht
      · dsimp only
        rw [isPure_lam_iff]
        refine ih (t'.swapVar y _).size ?_ ?_ rfl
        · rw [swapVar_size]; omega
        · rw [swapVar_def, perm_isPure_iff]; exact ht'
      · rw [isPure_lam_iff]
        exact ih t'.size (by omega) ht' rfl
    | cut k t' y s => exact ((isPure_cut_iff k t' y s).mp ht).elim

/-- The unfolding projection `t↓`, eliminating all explicit cuts via meta-level substitution. -/
def unfold : Term → Term
  | .var x => .var x
  | .lam x t => .lam x t.unfold
  | .app t u => .app t.unfold u.unfold
  | .cut _ t x u => subst x u.unfold t.unfold

@[simp] theorem unfold_var (x : ℕ) : (Term.var x).unfold = .var x := by rfl

@[simp] theorem unfold_lam (x : ℕ) (t : Term) :
    (Term.lam x t).unfold = .lam x t.unfold := by rfl

@[simp] theorem unfold_app (t u : Term) :
    (Term.app t u).unfold = .app t.unfold u.unfold := by rfl

@[simp] theorem unfold_cut (k : CutKind) (t : Term) (x : ℕ) (u : Term) :
    (Term.cut k t x u).unfold = subst x u.unfold t.unfold := by rfl

/-- The unfolding of any term is a pure $\lambda$-term. -/
theorem isPure_unfold (t : Term) : t.unfold.IsPure := by
  induction t with
  | var x => simp
  | lam x t ih => simp [ih]
  | app t u iht ihu => simp [iht, ihu]
  | cut k t x u iht ihu =>
    rw [unfold_cut]
    exact isPure_subst ihu iht

/-- Unfolding acts as the identity on pure $\lambda$-terms. -/
theorem unfold_of_isPure {t : Term} (h : t.IsPure) : t.unfold = t := by
  induction t with
  | var x => simp
  | lam x t ih => rw [unfold_lam, ih ((isPure_lam_iff x t).mp h)]
  | app t u iht ihu =>
    rcases (isPure_app_iff t u).mp h with ⟨ht, hu⟩
    rw [unfold_app, iht ht, ihu hu]
  | cut k t x u => exact ((isPure_cut_iff k t x u).mp h).elim

end Term

/-! ### Raw contexts (`PreCtx`) -/

/-- General one-hole pre-contexts over raw terms. -/
inductive PreCtx : Type
  | hole
  | lam (x : ℕ) (C : PreCtx)
  | appL (C : PreCtx) (u : Term)
  | appR (t : Term) (C : PreCtx)
  | cutL (k : CutKind) (C : PreCtx) (x : ℕ) (u : Term)
  | cutR (k : CutKind) (t : Term) (x : ℕ) (C : PreCtx)
  deriving DecidableEq, Repr

namespace PreCtx

/-- Plugging a term into the hole of a pre-context (possibly capturing free variables). -/
def apply : PreCtx → Term → Term
  | .hole, s => s
  | .lam x C, s => .lam x (C.apply s)
  | .appL C u, s => .app (C.apply s) u
  | .appR t C, s => .app t (C.apply s)
  | .cutL k C x u, s => .cut k (C.apply s) x u
  | .cutR k t x C, s => .cut k t x (C.apply s)

@[simp] theorem apply_hole (s : Term) : PreCtx.hole.apply s = s := by rfl

@[simp] theorem apply_lam (x : ℕ) (C : PreCtx) (s : Term) :
    (PreCtx.lam x C).apply s = .lam x (C.apply s) := by rfl

@[simp] theorem apply_appL (C : PreCtx) (u s : Term) :
    (PreCtx.appL C u).apply s = .app (C.apply s) u := by rfl

@[simp] theorem apply_appR (t : Term) (C : PreCtx) (s : Term) :
    (PreCtx.appR t C).apply s = .app t (C.apply s) := by rfl

@[simp] theorem apply_cutL (k : CutKind) (C : PreCtx) (x : ℕ) (u s : Term) :
    (PreCtx.cutL k C x u).apply s = .cut k (C.apply s) x u := by rfl

@[simp] theorem apply_cutR (k : CutKind) (t : Term) (x : ℕ) (C : PreCtx) (s : Term) :
    (PreCtx.cutR k t x C).apply s = .cut k t x (C.apply s) := by rfl

/-- Variables bound along the path from the root to the hole of a pre-context. -/
def capturedVars : PreCtx → Finset ℕ
  | .hole => ∅
  | .lam x C => insert x C.capturedVars
  | .appL C _ => C.capturedVars
  | .appR _ C => C.capturedVars
  | .cutL _ C x _ => insert x C.capturedVars
  | .cutR _ _ _ C => C.capturedVars

@[simp] theorem capturedVars_hole : PreCtx.hole.capturedVars = ∅ := by rfl

@[simp] theorem capturedVars_lam (x : ℕ) (C : PreCtx) :
    (PreCtx.lam x C).capturedVars = insert x C.capturedVars := by rfl

@[simp] theorem capturedVars_appL (C : PreCtx) (u : Term) :
    (PreCtx.appL C u).capturedVars = C.capturedVars := by rfl

@[simp] theorem capturedVars_appR (t : Term) (C : PreCtx) :
    (PreCtx.appR t C).capturedVars = C.capturedVars := by rfl

@[simp] theorem capturedVars_cutL (k : CutKind) (C : PreCtx) (x : ℕ) (u : Term) :
    (PreCtx.cutL k C x u).capturedVars = insert x C.capturedVars := by rfl

@[simp] theorem capturedVars_cutR (k : CutKind) (t : Term) (x : ℕ) (C : PreCtx) :
    (PreCtx.cutR k t x C).capturedVars = C.capturedVars := by rfl

/-- Capture-avoidance predicate asserting that `C` binds no free variable of `t`. -/
def NoCapture (C : PreCtx) (t : Term) : Prop :=
  Disjoint C.capturedVars t.fv

theorem noCapture_def (C : PreCtx) (t : Term) :
    C.NoCapture t ↔ Disjoint C.capturedVars t.fv := Iff.rfl

/-- Composition of pre-contexts, plugging `C₂` into the hole of `C₁`. -/
def comp : PreCtx → PreCtx → PreCtx
  | .hole, C₂ => C₂
  | .lam x C₁, C₂ => .lam x (C₁.comp C₂)
  | .appL C₁ u, C₂ => .appL (C₁.comp C₂) u
  | .appR t C₁, C₂ => .appR t (C₁.comp C₂)
  | .cutL k C₁ x u, C₂ => .cutL k (C₁.comp C₂) x u
  | .cutR k t x C₁, C₂ => .cutR k t x (C₁.comp C₂)

@[simp] theorem comp_hole_left (C₂ : PreCtx) : PreCtx.hole.comp C₂ = C₂ := by rfl

@[simp] theorem comp_lam (x : ℕ) (C₁ C₂ : PreCtx) :
    (PreCtx.lam x C₁).comp C₂ = .lam x (C₁.comp C₂) := by rfl

@[simp] theorem comp_appL (C₁ : PreCtx) (u : Term) (C₂ : PreCtx) :
    (PreCtx.appL C₁ u).comp C₂ = .appL (C₁.comp C₂) u := by rfl

@[simp] theorem comp_appR (t : Term) (C₁ C₂ : PreCtx) :
    (PreCtx.appR t C₁).comp C₂ = .appR t (C₁.comp C₂) := by rfl

@[simp] theorem comp_cutL (k : CutKind) (C₁ : PreCtx) (x : ℕ) (u : Term) (C₂ : PreCtx) :
    (PreCtx.cutL k C₁ x u).comp C₂ = .cutL k (C₁.comp C₂) x u := by rfl

@[simp] theorem comp_cutR (k : CutKind) (t : Term) (x : ℕ) (C₁ C₂ : PreCtx) :
    (PreCtx.cutR k t x C₁).comp C₂ = .cutR k t x (C₁.comp C₂) := by rfl

@[simp] theorem comp_hole_right (C : PreCtx) : C.comp .hole = C := by
  induction C <;> simp [*]

@[simp] theorem apply_comp (C₁ C₂ : PreCtx) (t : Term) :
    (C₁.comp C₂).apply t = C₁.apply (C₂.apply t) := by
  induction C₁ <;> simp [*]

@[simp] theorem capturedVars_comp (C₁ C₂ : PreCtx) :
    (C₁.comp C₂).capturedVars = C₁.capturedVars ∪ C₂.capturedVars := by
  induction C₁ <;> simp [*, Finset.insert_union]

end PreCtx

/-! ### Term contexts (`Ctx`) -/

/-- Well-scoped term contexts of $\lambda_R$, ensuring distributor right-hand sides are always
lambda abstractions. -/
inductive Ctx : Type
  | hole
  | lam (x : ℕ) (C : Ctx)
  | appL (C : Ctx) (t : Term)
  | appR (t : Term) (C : Ctx)
  | esubL (C : Ctx) (x : ℕ) (t : Term)
  | distL (C : Ctx) (x y : ℕ) (u : Term)
  | esubR (t : Term) (x : ℕ) (C : Ctx)
  | distR (t : Term) (x y : ℕ) (C : Ctx)
  deriving DecidableEq, Repr

namespace Ctx

/-- Plugging a term into the hole of a $\lambda_R$-term context. -/
def apply : Ctx → Term → Term
  | .hole, s => s
  | .lam x C, s => .lam x (C.apply s)
  | .appL C t, s => .app (C.apply s) t
  | .appR t C, s => .app t (C.apply s)
  | .esubL C x t, s => .esub (C.apply s) x t
  | .distL C x y u, s => .dist (C.apply s) x (.lam y u)
  | .esubR t x C, s => .esub t x (C.apply s)
  | .distR t x y C, s => .dist t x (.lam y (C.apply s))

@[simp] theorem apply_hole (s : Term) : Ctx.hole.apply s = s := by rfl

@[simp] theorem apply_lam (x : ℕ) (C : Ctx) (s : Term) :
    (Ctx.lam x C).apply s = .lam x (C.apply s) := by rfl

@[simp] theorem apply_appL (C : Ctx) (t s : Term) :
    (Ctx.appL C t).apply s = .app (C.apply s) t := by rfl

@[simp] theorem apply_appR (t : Term) (C : Ctx) (s : Term) :
    (Ctx.appR t C).apply s = .app t (C.apply s) := by rfl

@[simp] theorem apply_esubL (C : Ctx) (x : ℕ) (t s : Term) :
    (Ctx.esubL C x t).apply s = .esub (C.apply s) x t := by rfl

@[simp] theorem apply_distL (C : Ctx) (x y : ℕ) (u s : Term) :
    (Ctx.distL C x y u).apply s = .dist (C.apply s) x (.lam y u) := by rfl

@[simp] theorem apply_esubR (t : Term) (x : ℕ) (C : Ctx) (s : Term) :
    (Ctx.esubR t x C).apply s = .esub t x (C.apply s) := by rfl

@[simp] theorem apply_distR (t : Term) (x y : ℕ) (C : Ctx) (s : Term) :
    (Ctx.distR t x y C).apply s = .dist t x (.lam y (C.apply s)) := by rfl

/-- Embedding of a $\lambda_R$-term context into `PreCtx`. -/
def toPreCtx : Ctx → PreCtx
  | .hole => .hole
  | .lam x C => .lam x C.toPreCtx
  | .appL C t => .appL C.toPreCtx t
  | .appR t C => .appR t C.toPreCtx
  | .esubL C x t => .cutL .esub C.toPreCtx x t
  | .distL C x y u => .cutL .dist C.toPreCtx x (.lam y u)
  | .esubR t x C => .cutR .esub t x C.toPreCtx
  | .distR t x y C => .cutR .dist t x (.lam y C.toPreCtx)

@[simp] theorem toPreCtx_hole : Ctx.hole.toPreCtx = .hole := by rfl

@[simp] theorem toPreCtx_lam (x : ℕ) (C : Ctx) :
    (Ctx.lam x C).toPreCtx = .lam x C.toPreCtx := by rfl

@[simp] theorem toPreCtx_appL (C : Ctx) (t : Term) :
    (Ctx.appL C t).toPreCtx = .appL C.toPreCtx t := by rfl

@[simp] theorem toPreCtx_appR (t : Term) (C : Ctx) :
    (Ctx.appR t C).toPreCtx = .appR t C.toPreCtx := by rfl

@[simp] theorem toPreCtx_esubL (C : Ctx) (x : ℕ) (t : Term) :
    (Ctx.esubL C x t).toPreCtx = .cutL .esub C.toPreCtx x t := by rfl

@[simp] theorem toPreCtx_distL (C : Ctx) (x y : ℕ) (u : Term) :
    (Ctx.distL C x y u).toPreCtx = .cutL .dist C.toPreCtx x (.lam y u) := by rfl

@[simp] theorem toPreCtx_esubR (t : Term) (x : ℕ) (C : Ctx) :
    (Ctx.esubR t x C).toPreCtx = .cutR .esub t x C.toPreCtx := by rfl

@[simp] theorem toPreCtx_distR (t : Term) (x y : ℕ) (C : Ctx) :
    (Ctx.distR t x y C).toPreCtx = .cutR .dist t x (.lam y C.toPreCtx) := by rfl

@[simp] theorem apply_toPreCtx (C : Ctx) (t : Term) : C.toPreCtx.apply t = C.apply t := by
  induction C <;> simp [*]

/-- Variables bound along the path from the root to the hole of a term context. -/
def capturedVars : Ctx → Finset ℕ
  | .hole => ∅
  | .lam x C => insert x C.capturedVars
  | .appL C _ => C.capturedVars
  | .appR _ C => C.capturedVars
  | .esubL C x _ => insert x C.capturedVars
  | .distL C x _ _ => insert x C.capturedVars
  | .esubR _ _ C => C.capturedVars
  | .distR _ _ y C => insert y C.capturedVars

@[simp] theorem capturedVars_hole : Ctx.hole.capturedVars = ∅ := by rfl

@[simp] theorem capturedVars_lam (x : ℕ) (C : Ctx) :
    (Ctx.lam x C).capturedVars = insert x C.capturedVars := by rfl

@[simp] theorem capturedVars_appL (C : Ctx) (t : Term) :
    (Ctx.appL C t).capturedVars = C.capturedVars := by rfl

@[simp] theorem capturedVars_appR (t : Term) (C : Ctx) :
    (Ctx.appR t C).capturedVars = C.capturedVars := by rfl

@[simp] theorem capturedVars_esubL (C : Ctx) (x : ℕ) (t : Term) :
    (Ctx.esubL C x t).capturedVars = insert x C.capturedVars := by rfl

@[simp] theorem capturedVars_distL (C : Ctx) (x y : ℕ) (u : Term) :
    (Ctx.distL C x y u).capturedVars = insert x C.capturedVars := by rfl

@[simp] theorem capturedVars_esubR (t : Term) (x : ℕ) (C : Ctx) :
    (Ctx.esubR t x C).capturedVars = C.capturedVars := by rfl

@[simp] theorem capturedVars_distR (t : Term) (x y : ℕ) (C : Ctx) :
    (Ctx.distR t x y C).capturedVars = insert y C.capturedVars := by rfl

@[simp] theorem capturedVars_toPreCtx (C : Ctx) : C.toPreCtx.capturedVars = C.capturedVars := by
  induction C <;> simp [*]

/-- Capture-avoidance predicate for term contexts. -/
def NoCapture (C : Ctx) (t : Term) : Prop :=
  Disjoint C.capturedVars t.fv

theorem noCapture_def (C : Ctx) (t : Term) :
    C.NoCapture t ↔ Disjoint C.capturedVars t.fv := Iff.rfl

/-- Free variables occurring outside the hole of a term context. -/
def fv : Ctx → Finset ℕ
  | .hole => ∅
  | .lam x C => C.fv.erase x
  | .appL C t => C.fv ∪ t.fv
  | .appR t C => t.fv ∪ C.fv
  | .esubL C x t => C.fv.erase x ∪ t.fv
  | .distL C x y u => C.fv.erase x ∪ u.fv.erase y
  | .esubR t x C => t.fv.erase x ∪ C.fv
  | .distR t x y C => t.fv.erase x ∪ C.fv.erase y

@[simp] theorem fv_hole : Ctx.hole.fv = ∅ := by rfl

@[simp] theorem fv_lam (x : ℕ) (C : Ctx) : (Ctx.lam x C).fv = C.fv.erase x := by rfl

@[simp] theorem fv_appL (C : Ctx) (t : Term) : (Ctx.appL C t).fv = C.fv ∪ t.fv := by rfl

@[simp] theorem fv_appR (t : Term) (C : Ctx) : (Ctx.appR t C).fv = t.fv ∪ C.fv := by rfl

@[simp] theorem fv_esubL (C : Ctx) (x : ℕ) (t : Term) :
    (Ctx.esubL C x t).fv = C.fv.erase x ∪ t.fv := by rfl

@[simp] theorem fv_distL (C : Ctx) (x y : ℕ) (u : Term) :
    (Ctx.distL C x y u).fv = C.fv.erase x ∪ u.fv.erase y := by rfl

@[simp] theorem fv_esubR (t : Term) (x : ℕ) (C : Ctx) :
    (Ctx.esubR t x C).fv = t.fv.erase x ∪ C.fv := by rfl

@[simp] theorem fv_distR (t : Term) (x y : ℕ) (C : Ctx) :
    (Ctx.distR t x y C).fv = t.fv.erase x ∪ C.fv.erase y := by rfl

/-- The explicit-substitution level `lv_◇(C)` of the hole in a term context `C`. -/
def level : Ctx → ℕ
  | .hole => 0
  | .lam _ C => C.level
  | .appL C _ => C.level
  | .appR _ C => C.level
  | .esubL C _ _ => C.level
  | .distL C _ _ _ => C.level
  | .esubR t x C => t.level x + C.level + 1
  | .distR t x _ C => t.level x + C.level

@[simp] theorem level_hole : Ctx.hole.level = 0 := by rfl

@[simp] theorem level_lam (x : ℕ) (C : Ctx) : (Ctx.lam x C).level = C.level := by rfl

@[simp] theorem level_appL (C : Ctx) (t : Term) : (Ctx.appL C t).level = C.level := by rfl

@[simp] theorem level_appR (t : Term) (C : Ctx) : (Ctx.appR t C).level = C.level := by rfl

@[simp] theorem level_esubL (C : Ctx) (x : ℕ) (t : Term) :
    (Ctx.esubL C x t).level = C.level := by rfl

@[simp] theorem level_distL (C : Ctx) (x y : ℕ) (u : Term) :
    (Ctx.distL C x y u).level = C.level := by rfl

@[simp] theorem level_esubR (t : Term) (x : ℕ) (C : Ctx) :
    (Ctx.esubR t x C).level = t.level x + C.level + 1 := by rfl

@[simp] theorem level_distR (t : Term) (x y : ℕ) (C : Ctx) :
    (Ctx.distR t x y C).level = t.level x + C.level := by rfl

private theorem mem_fv_apply_var_of_notMem_capturedVars {C : Ctx} {z : ℕ}
    (hz : z ∉ C.capturedVars) : z ∈ (C.apply (.var z)).fv := by
  induction C with
  | hole => simp
  | lam x C ih =>
    simp only [capturedVars_lam, Finset.mem_insert, not_or] at hz
    simp [hz.1, ih hz.2]
  | appL C t ih => simp [ih hz]
  | appR t C ih => simp [ih hz]
  | esubL C x t ih =>
    simp only [capturedVars_esubL, Finset.mem_insert, not_or] at hz
    simp [hz.1, ih hz.2]
  | distL C x y u ih =>
    simp only [capturedVars_distL, Finset.mem_insert, not_or] at hz
    simp [hz.1, ih hz.2]
  | esubR t x C ih => simp [ih hz]
  | distR t x y C ih =>
    simp only [capturedVars_distR, Finset.mem_insert, not_or] at hz
    simp [hz.1, ih hz.2]

/-- The context level `C.level` equals `(C.apply (.var z)).level z` for any variable `z` fresh
with respect to both the free and captured variables of `C`. -/
theorem level_apply_var_of_fresh {C : Ctx} {z : ℕ}
    (hfv : z ∉ C.fv) (hcap : z ∉ C.capturedVars) :
    (C.apply (.var z)).level z = C.level := by
  induction C with
  | hole => simp
  | lam x C ih =>
    simp only [capturedVars_lam, Finset.mem_insert, not_or] at hcap
    simp only [fv_lam, Finset.mem_erase, not_and] at hfv
    simp [hcap.1, ih (hfv hcap.1) hcap.2]
  | appL C t ih =>
    simp only [fv_appL, Finset.mem_union, not_or] at hfv
    simp [ih hfv.1 hcap, Term.level_eq_zero_of_notMem hfv.2]
  | appR t C ih =>
    simp only [fv_appR, Finset.mem_union, not_or] at hfv
    simp [ih hfv.2 hcap, Term.level_eq_zero_of_notMem hfv.1]
  | esubL C x t ih =>
    simp only [capturedVars_esubL, Finset.mem_insert, not_or] at hcap
    simp only [fv_esubL, Finset.mem_union, Finset.mem_erase, not_or, not_and] at hfv
    simp [hfv.2, hcap.1, ih (hfv.1 hcap.1) hcap.2]
  | distL C x y u ih =>
    simp only [capturedVars_distL, Finset.mem_insert, not_or] at hcap
    simp only [fv_distL, Finset.mem_union, Finset.mem_erase, not_or, not_and] at hfv
    have hnot : z ∉ (Term.lam y u).fv := by
      simp only [Term.fv_lam, Finset.mem_erase, not_and]
      exact hfv.2
    rw [apply_distL, Term.level_cut_of_notMem hnot,
      ite_eq_right_iff.mpr (fun h => (hcap.1 h).elim), level_distL]
    exact ih (hfv.1 hcap.1) hcap.2
  | esubR t x C ih =>
    simp only [fv_esubR, Finset.mem_union, Finset.mem_erase, not_or, not_and] at hfv
    have hmem : z ∈ (C.apply (.var z)).fv := mem_fv_apply_var_of_notMem_capturedVars hcap
    have hzero : (if z = x then 0 else t.level z) = 0 := by
      split_ifs with hzx
      · rfl
      · exact Term.level_eq_zero_of_notMem (hfv.1 hzx)
    rw [apply_esubR, Term.level_cut,
      ite_eq_right_iff.mpr (fun h => (h hmem).elim), hzero]
    simp [ih hfv.2 hcap]
  | distR t x y C ih =>
    simp only [capturedVars_distR, Finset.mem_insert, not_or] at hcap
    simp only [fv_distR, Finset.mem_union, Finset.mem_erase, not_or, not_and] at hfv
    have hmem : z ∈ (Term.lam y (C.apply (.var z))).fv := by
      simp [hcap.1, mem_fv_apply_var_of_notMem_capturedVars hcap.2]
    have hzero : (if z = x then 0 else t.level z) = 0 := by
      split_ifs with hzx
      · rfl
      · exact Term.level_eq_zero_of_notMem (hfv.1 hzx)
    rw [apply_distR, Term.level_cut,
      ite_eq_right_iff.mpr (fun h => (h hmem).elim), hzero]
    simp [hcap.1, ih (hfv.2 hcap.1) hcap.2]

/-- Predicate asserting that every side-term in a context is a well-formed $\lambda_R$-term. -/
def IsRTerm : Ctx → Prop
  | .hole => True
  | .lam _ C => C.IsRTerm
  | .appL C t => C.IsRTerm ∧ t.IsRTerm
  | .appR t C => t.IsRTerm ∧ C.IsRTerm
  | .esubL C _ t => C.IsRTerm ∧ t.IsRTerm
  | .distL C _ _ u => C.IsRTerm ∧ u.IsRTerm
  | .esubR t _ C => t.IsRTerm ∧ C.IsRTerm
  | .distR t _ _ C => t.IsRTerm ∧ C.IsRTerm

@[simp] theorem isRTerm_hole : Ctx.hole.IsRTerm ↔ True := Iff.rfl

@[simp] theorem isRTerm_lam (x : ℕ) (C : Ctx) : (Ctx.lam x C).IsRTerm ↔ C.IsRTerm := Iff.rfl

@[simp] theorem isRTerm_appL (C : Ctx) (t : Term) :
    (Ctx.appL C t).IsRTerm ↔ C.IsRTerm ∧ t.IsRTerm := Iff.rfl

@[simp] theorem isRTerm_appR (t : Term) (C : Ctx) :
    (Ctx.appR t C).IsRTerm ↔ t.IsRTerm ∧ C.IsRTerm := Iff.rfl

@[simp] theorem isRTerm_esubL (C : Ctx) (x : ℕ) (t : Term) :
    (Ctx.esubL C x t).IsRTerm ↔ C.IsRTerm ∧ t.IsRTerm := Iff.rfl

@[simp] theorem isRTerm_distL (C : Ctx) (x y : ℕ) (u : Term) :
    (Ctx.distL C x y u).IsRTerm ↔ C.IsRTerm ∧ u.IsRTerm := Iff.rfl

@[simp] theorem isRTerm_esubR (t : Term) (x : ℕ) (C : Ctx) :
    (Ctx.esubR t x C).IsRTerm ↔ t.IsRTerm ∧ C.IsRTerm := Iff.rfl

@[simp] theorem isRTerm_distR (t : Term) (x y : ℕ) (C : Ctx) :
    (Ctx.distR t x y C).IsRTerm ↔ t.IsRTerm ∧ C.IsRTerm := Iff.rfl

/-- Plugging a well-formed $\lambda_R$-term into a well-formed term context yields a well-formed
$\lambda_R$-term. -/
theorem IsRTerm.apply {C : Ctx} {s : Term} (hC : C.IsRTerm) (hs : s.IsRTerm) :
    (C.apply s).IsRTerm := by
  induction C with
  | hole => exact hs
  | lam x C ih => simp [ih hC]
  | appL C t ih => exact (Term.isRTerm_app_iff _ _).mpr ⟨ih hC.1, hC.2⟩
  | appR t C ih => exact (Term.isRTerm_app_iff _ _).mpr ⟨hC.1, ih hC.2⟩
  | esubL C x t ih => exact (Term.isRTerm_esub_iff _ _ _).mpr ⟨ih hC.1, hC.2⟩
  | distL C x y u ih => exact (Term.isRTerm_dist_iff _ _ _).mpr ⟨ih hC.1, by simp [hC.2], rfl⟩
  | esubR t x C ih => exact (Term.isRTerm_esub_iff _ _ _).mpr ⟨hC.1, ih hC.2⟩
  | distR t x y C ih =>
    exact (Term.isRTerm_dist_iff _ _ _).mpr ⟨hC.1, by simp [ih hC.2], rfl⟩

/-- Composition of term contexts, plugging `C₂` into the hole of `C₁`. -/
def comp : Ctx → Ctx → Ctx
  | .hole, C₂ => C₂
  | .lam x C₁, C₂ => .lam x (C₁.comp C₂)
  | .appL C₁ t, C₂ => .appL (C₁.comp C₂) t
  | .appR t C₁, C₂ => .appR t (C₁.comp C₂)
  | .esubL C₁ x t, C₂ => .esubL (C₁.comp C₂) x t
  | .distL C₁ x y u, C₂ => .distL (C₁.comp C₂) x y u
  | .esubR t x C₁, C₂ => .esubR t x (C₁.comp C₂)
  | .distR t x y C₁, C₂ => .distR t x y (C₁.comp C₂)

@[simp] theorem comp_hole_left (C₂ : Ctx) : Ctx.hole.comp C₂ = C₂ := by rfl

@[simp] theorem comp_lam (x : ℕ) (C₁ C₂ : Ctx) :
    (Ctx.lam x C₁).comp C₂ = .lam x (C₁.comp C₂) := by rfl

@[simp] theorem comp_appL (C₁ : Ctx) (t : Term) (C₂ : Ctx) :
    (Ctx.appL C₁ t).comp C₂ = .appL (C₁.comp C₂) t := by rfl

@[simp] theorem comp_appR (t : Term) (C₁ C₂ : Ctx) :
    (Ctx.appR t C₁).comp C₂ = .appR t (C₁.comp C₂) := by rfl

@[simp] theorem comp_esubL (C₁ : Ctx) (x : ℕ) (t : Term) (C₂ : Ctx) :
    (Ctx.esubL C₁ x t).comp C₂ = .esubL (C₁.comp C₂) x t := by rfl

@[simp] theorem comp_distL (C₁ : Ctx) (x y : ℕ) (u : Term) (C₂ : Ctx) :
    (Ctx.distL C₁ x y u).comp C₂ = .distL (C₁.comp C₂) x y u := by rfl

@[simp] theorem comp_esubR (t : Term) (x : ℕ) (C₁ C₂ : Ctx) :
    (Ctx.esubR t x C₁).comp C₂ = .esubR t x (C₁.comp C₂) := by rfl

@[simp] theorem comp_distR (t : Term) (x y : ℕ) (C₁ C₂ : Ctx) :
    (Ctx.distR t x y C₁).comp C₂ = .distR t x y (C₁.comp C₂) := by rfl

@[simp] theorem comp_hole_right (C : Ctx) : C.comp .hole = C := by
  induction C <;> simp [*]

@[simp] theorem apply_comp (C₁ C₂ : Ctx) (t : Term) :
    (C₁.comp C₂).apply t = C₁.apply (C₂.apply t) := by
  induction C₁ <;> simp [*]

end Ctx

/-! ### List contexts (`ListCtx`) -/

/-- List contexts of explicit cuts (`L ::= ◇ | L [x / u] | L [x // λy.u]`), used to formalize
reduction at a distance. -/
inductive ListCtx : Type
  | hole
  | esub (L : ListCtx) (x : ℕ) (u : Term)
  | dist (L : ListCtx) (x y : ℕ) (u : Term)
  deriving DecidableEq, Repr

namespace ListCtx

/-- Plugging a term into the hole of a list context. -/
def apply : ListCtx → Term → Term
  | .hole, t => t
  | .esub L x u, t => .esub (L.apply t) x u
  | .dist L x y u, t => .dist (L.apply t) x (.lam y u)

@[simp] theorem apply_hole (t : Term) : ListCtx.hole.apply t = t := by rfl

@[simp] theorem apply_esub (L : ListCtx) (x : ℕ) (u t : Term) :
    (ListCtx.esub L x u).apply t = .esub (L.apply t) x u := by rfl

@[simp] theorem apply_dist (L : ListCtx) (x y : ℕ) (u t : Term) :
    (ListCtx.dist L x y u).apply t = .dist (L.apply t) x (.lam y u) := by rfl

/-- Domain of bound variables of a list context. -/
def dom : ListCtx → Finset ℕ
  | .hole => ∅
  | .esub L x _ => insert x L.dom
  | .dist L x _ _ => insert x L.dom

@[simp] theorem dom_hole : ListCtx.hole.dom = ∅ := by rfl

@[simp] theorem dom_esub (L : ListCtx) (x : ℕ) (u : Term) :
    (ListCtx.esub L x u).dom = insert x L.dom := by rfl

@[simp] theorem dom_dist (L : ListCtx) (x y : ℕ) (u : Term) :
    (ListCtx.dist L x y u).dom = insert x L.dom := by rfl

/-- Free variables of a list context. -/
def fv : ListCtx → Finset ℕ
  | .hole => ∅
  | .esub L x u => L.fv.erase x ∪ u.fv
  | .dist L x y u => L.fv.erase x ∪ u.fv.erase y

@[simp] theorem fv_hole : ListCtx.hole.fv = ∅ := by rfl

@[simp] theorem fv_esub (L : ListCtx) (x : ℕ) (u : Term) :
    (ListCtx.esub L x u).fv = L.fv.erase x ∪ u.fv := by rfl

@[simp] theorem fv_dist (L : ListCtx) (x y : ℕ) (u : Term) :
    (ListCtx.dist L x y u).fv = L.fv.erase x ∪ u.fv.erase y := by rfl

/-- Embedding of a list context into `Ctx`. -/
def toCtx : ListCtx → Ctx
  | .hole => .hole
  | .esub L x u => .esubL L.toCtx x u
  | .dist L x y u => .distL L.toCtx x y u

@[simp] theorem toCtx_hole : ListCtx.hole.toCtx = .hole := by rfl

@[simp] theorem toCtx_esub (L : ListCtx) (x : ℕ) (u : Term) :
    (ListCtx.esub L x u).toCtx = .esubL L.toCtx x u := by rfl

@[simp] theorem toCtx_dist (L : ListCtx) (x y : ℕ) (u : Term) :
    (ListCtx.dist L x y u).toCtx = .distL L.toCtx x y u := by rfl

@[simp] theorem apply_toCtx (L : ListCtx) (t : Term) : L.toCtx.apply t = L.apply t := by
  induction L <;> simp [*]

/-- Embedding of a list context into `PreCtx`. -/
def toPreCtx : ListCtx → PreCtx
  | .hole => .hole
  | .esub L x u => .cutL .esub L.toPreCtx x u
  | .dist L x y u => .cutL .dist L.toPreCtx x (.lam y u)

@[simp] theorem toPreCtx_hole : ListCtx.hole.toPreCtx = .hole := by rfl

@[simp] theorem toPreCtx_esub (L : ListCtx) (x : ℕ) (u : Term) :
    (ListCtx.esub L x u).toPreCtx = .cutL .esub L.toPreCtx x u := by rfl

@[simp] theorem toPreCtx_dist (L : ListCtx) (x y : ℕ) (u : Term) :
    (ListCtx.dist L x y u).toPreCtx = .cutL .dist L.toPreCtx x (.lam y u) := by rfl

@[simp] theorem apply_toPreCtx (L : ListCtx) (t : Term) : L.toPreCtx.apply t = L.apply t := by
  induction L <;> simp [*]

/-- Composition (appending) of list contexts, plugging `L₂` into the hole of `L₁`. -/
def append : ListCtx → ListCtx → ListCtx
  | .hole, L₂ => L₂
  | .esub L₁ x u, L₂ => .esub (L₁.append L₂) x u
  | .dist L₁ x y u, L₂ => .dist (L₁.append L₂) x y u

@[simp] theorem append_hole_left (L₂ : ListCtx) : ListCtx.hole.append L₂ = L₂ := by rfl

@[simp] theorem append_esub (L₁ : ListCtx) (x : ℕ) (u : Term) (L₂ : ListCtx) :
    (ListCtx.esub L₁ x u).append L₂ = .esub (L₁.append L₂) x u := by rfl

@[simp] theorem append_dist (L₁ : ListCtx) (x y : ℕ) (u : Term) (L₂ : ListCtx) :
    (ListCtx.dist L₁ x y u).append L₂ = .dist (L₁.append L₂) x y u := by rfl

@[simp] theorem append_hole_right (L : ListCtx) : L.append .hole = L := by
  induction L <;> simp [*]

@[simp] theorem apply_append (L₁ L₂ : ListCtx) (t : Term) :
    (L₁.append L₂).apply t = L₁.apply (L₂.apply t) := by
  induction L₁ <;> simp [*]

@[simp] theorem dom_append (L₁ L₂ : ListCtx) : (L₁.append L₂).dom = L₁.dom ∪ L₂.dom := by
  induction L₁ <;> simp [*, Finset.insert_union]

/-- Predicate asserting that every cut body in a list context is a well-formed
$\lambda_R$-term. -/
def IsRTerm : ListCtx → Prop
  | .hole => True
  | .esub L _ u => L.IsRTerm ∧ u.IsRTerm
  | .dist L _ _ u => L.IsRTerm ∧ u.IsRTerm

@[simp] theorem isRTerm_hole : ListCtx.hole.IsRTerm ↔ True := Iff.rfl

@[simp] theorem isRTerm_esub (L : ListCtx) (x : ℕ) (u : Term) :
    (ListCtx.esub L x u).IsRTerm ↔ L.IsRTerm ∧ u.IsRTerm := Iff.rfl

@[simp] theorem isRTerm_dist (L : ListCtx) (x y : ℕ) (u : Term) :
    (ListCtx.dist L x y u).IsRTerm ↔ L.IsRTerm ∧ u.IsRTerm := Iff.rfl

theorem IsRTerm.toCtx {L : ListCtx} (hL : L.IsRTerm) : L.toCtx.IsRTerm := by
  induction L with
  | hole => trivial
  | esub L x u ih => exact ⟨ih hL.1, hL.2⟩
  | dist L x y u ih => exact ⟨ih hL.1, hL.2⟩

theorem IsRTerm.apply {L : ListCtx} {t : Term} (hL : L.IsRTerm) (ht : t.IsRTerm) :
    (L.apply t).IsRTerm := by
  rw [← apply_toCtx]
  exact hL.toCtx.apply ht

/-- Action of the unfolded substitution `L↓` of a list context on a term. -/
def unfoldApply : ListCtx → Term → Term
  | .hole, t => t
  | .esub L x u, t => Term.subst x u.unfold (L.unfoldApply t)
  | .dist L x y u, t => Term.subst x (.lam y u.unfold) (L.unfoldApply t)

@[simp] theorem unfoldApply_hole (t : Term) : ListCtx.hole.unfoldApply t = t := by rfl

@[simp] theorem unfoldApply_esub (L : ListCtx) (x : ℕ) (u t : Term) :
    (ListCtx.esub L x u).unfoldApply t = Term.subst x u.unfold (L.unfoldApply t) := by rfl

@[simp] theorem unfoldApply_dist (L : ListCtx) (x y : ℕ) (u t : Term) :
    (ListCtx.dist L x y u).unfoldApply t =
      Term.subst x (.lam y u.unfold) (L.unfoldApply t) := by rfl

/-- Unfolding a list context applied to `t` equals applying the unfolded list substitution to
`t.unfold`. -/
@[simp] theorem unfold_apply (L : ListCtx) (t : Term) :
    (L.apply t).unfold = L.unfoldApply t.unfold := by
  induction L <;> simp [*]

end ListCtx

/-! ### Need contexts (`NeedCtx`) -/

/-- Call-by-need evaluation contexts (`N ::= ◇ | N t | N [x ◁ t] | N₁⟨⟨x⟩⟩ [x / N₂]`). -/
inductive NeedCtx : Type
  | hole
  | appL (N : NeedCtx) (t : Term)
  | cutL (k : CutKind) (N : NeedCtx) (x : ℕ) (t : Term)
  | esubR (N₁ : NeedCtx) (x : ℕ) (N₂ : NeedCtx)
  deriving DecidableEq, Repr

namespace NeedCtx

/-- Plugging a term into the hole of a need context. -/
def apply : NeedCtx → Term → Term
  | .hole, s => s
  | .appL N t, s => .app (N.apply s) t
  | .cutL k N x t, s => .cut k (N.apply s) x t
  | .esubR N₁ x N₂, s => .esub (N₁.apply (.var x)) x (N₂.apply s)

@[simp] theorem apply_hole (s : Term) : NeedCtx.hole.apply s = s := by rfl

@[simp] theorem apply_appL (N : NeedCtx) (t s : Term) :
    (NeedCtx.appL N t).apply s = .app (N.apply s) t := by rfl

@[simp] theorem apply_cutL (k : CutKind) (N : NeedCtx) (x : ℕ) (t s : Term) :
    (NeedCtx.cutL k N x t).apply s = .cut k (N.apply s) x t := by rfl

@[simp] theorem apply_esubR (N₁ : NeedCtx) (x : ℕ) (N₂ : NeedCtx) (s : Term) :
    (NeedCtx.esubR N₁ x N₂).apply s = .esub (N₁.apply (.var x)) x (N₂.apply s) := by rfl

/-- Variables bound along the path from the root to the hole of a need context. -/
def capturedVars : NeedCtx → Finset ℕ
  | .hole => ∅
  | .appL N _ => N.capturedVars
  | .cutL _ N x _ => insert x N.capturedVars
  | .esubR _ _ N₂ => N₂.capturedVars

@[simp] theorem capturedVars_hole : NeedCtx.hole.capturedVars = ∅ := by rfl

@[simp] theorem capturedVars_appL (N : NeedCtx) (t : Term) :
    (NeedCtx.appL N t).capturedVars = N.capturedVars := by rfl

@[simp] theorem capturedVars_cutL (k : CutKind) (N : NeedCtx) (x : ℕ) (t : Term) :
    (NeedCtx.cutL k N x t).capturedVars = insert x N.capturedVars := by rfl

@[simp] theorem capturedVars_esubR (N₁ : NeedCtx) (x : ℕ) (N₂ : NeedCtx) :
    (NeedCtx.esubR N₁ x N₂).capturedVars = N₂.capturedVars := by rfl

/-- Capture-avoidance predicate for need contexts. -/
def NoCapture (N : NeedCtx) (t : Term) : Prop :=
  Disjoint N.capturedVars t.fv

theorem noCapture_def (N : NeedCtx) (t : Term) :
    N.NoCapture t ↔ Disjoint N.capturedVars t.fv := Iff.rfl

theorem noCapture_var_iff (N : NeedCtx) (x : ℕ) :
    N.NoCapture (.var x) ↔ x ∉ N.capturedVars := by
  simp [noCapture_def]

/-- Well-formedness predicate for need contexts, requiring that every `esubR N₁ x N₂` applies
`N₁` to `x` without capturing `x`. -/
def WellFormed : NeedCtx → Prop
  | .hole => True
  | .appL N _ => N.WellFormed
  | .cutL _ N _ _ => N.WellFormed
  | .esubR N₁ x N₂ => N₁.WellFormed ∧ N₂.WellFormed ∧ x ∉ N₁.capturedVars

@[simp] theorem wellFormed_hole : NeedCtx.hole.WellFormed ↔ True := Iff.rfl

@[simp] theorem wellFormed_appL (N : NeedCtx) (t : Term) :
    (NeedCtx.appL N t).WellFormed ↔ N.WellFormed := Iff.rfl

@[simp] theorem wellFormed_cutL (k : CutKind) (N : NeedCtx) (x : ℕ) (t : Term) :
    (NeedCtx.cutL k N x t).WellFormed ↔ N.WellFormed := Iff.rfl

@[simp] theorem wellFormed_esubR (N₁ : NeedCtx) (x : ℕ) (N₂ : NeedCtx) :
    (NeedCtx.esubR N₁ x N₂).WellFormed ↔
      N₁.WellFormed ∧ N₂.WellFormed ∧ x ∉ N₁.capturedVars := Iff.rfl

/-- Embedding of a need context into `PreCtx`. -/
def toPreCtx : NeedCtx → PreCtx
  | .hole => .hole
  | .appL N t => .appL N.toPreCtx t
  | .cutL k N x t => .cutL k N.toPreCtx x t
  | .esubR N₁ x N₂ => .cutR .esub (N₁.apply (.var x)) x N₂.toPreCtx

@[simp] theorem toPreCtx_hole : NeedCtx.hole.toPreCtx = .hole := by rfl

@[simp] theorem toPreCtx_appL (N : NeedCtx) (t : Term) :
    (NeedCtx.appL N t).toPreCtx = .appL N.toPreCtx t := by rfl

@[simp] theorem toPreCtx_cutL (k : CutKind) (N : NeedCtx) (x : ℕ) (t : Term) :
    (NeedCtx.cutL k N x t).toPreCtx = .cutL k N.toPreCtx x t := by rfl

@[simp] theorem toPreCtx_esubR (N₁ : NeedCtx) (x : ℕ) (N₂ : NeedCtx) :
    (NeedCtx.esubR N₁ x N₂).toPreCtx = .cutR .esub (N₁.apply (.var x)) x N₂.toPreCtx := by rfl

@[simp] theorem apply_toPreCtx (N : NeedCtx) (t : Term) : N.toPreCtx.apply t = N.apply t := by
  induction N <;> simp [*]

@[simp] theorem capturedVars_toPreCtx (N : NeedCtx) :
    N.toPreCtx.capturedVars = N.capturedVars := by
  induction N <;> simp [*]

/-- Composition of need contexts, plugging `N₂` into the hole of `N₁`. -/
def comp : NeedCtx → NeedCtx → NeedCtx
  | .hole, N₂ => N₂
  | .appL N₁ t, N₂ => .appL (N₁.comp N₂) t
  | .cutL k N₁ x t, N₂ => .cutL k (N₁.comp N₂) x t
  | .esubR N₁ x N₂, N₃ => .esubR N₁ x (N₂.comp N₃)

@[simp] theorem comp_hole_left (N₂ : NeedCtx) : NeedCtx.hole.comp N₂ = N₂ := by rfl

@[simp] theorem comp_appL (N₁ : NeedCtx) (t : Term) (N₂ : NeedCtx) :
    (NeedCtx.appL N₁ t).comp N₂ = .appL (N₁.comp N₂) t := by rfl

@[simp] theorem comp_cutL (k : CutKind) (N₁ : NeedCtx) (x : ℕ) (t : Term) (N₂ : NeedCtx) :
    (NeedCtx.cutL k N₁ x t).comp N₂ = .cutL k (N₁.comp N₂) x t := by rfl

@[simp] theorem comp_esubR (N₁ : NeedCtx) (x : ℕ) (N₂ N₃ : NeedCtx) :
    (NeedCtx.esubR N₁ x N₂).comp N₃ = .esubR N₁ x (N₂.comp N₃) := by rfl

@[simp] theorem comp_hole_right (N : NeedCtx) : N.comp .hole = N := by
  induction N <;> simp [*]

@[simp] theorem apply_comp (N₁ N₂ : NeedCtx) (t : Term) :
    (N₁.comp N₂).apply t = N₁.apply (N₂.apply t) := by
  induction N₁ <;> simp [*]

@[simp] theorem capturedVars_comp (N₁ N₂ : NeedCtx) :
    (N₁.comp N₂).capturedVars = N₁.capturedVars ∪ N₂.capturedVars := by
  induction N₁ <;> simp [*, Finset.insert_union]

/-- Composition of well-formed need contexts is well-formed. -/
theorem WellFormed.comp {N₁ N₂ : NeedCtx} (h₁ : N₁.WellFormed) (h₂ : N₂.WellFormed) :
    (N₁.comp N₂).WellFormed := by
  induction N₁ with
  | hole => exact h₂
  | appL N₁ t ih => exact ih h₁
  | cutL k N₁ x t ih => exact ih h₁
  | esubR N₁ x N₂ _ ih₂ => exact ⟨h₁.1, ih₂ h₁.2.1, h₁.2.2⟩

end NeedCtx

/-! ### Non-vacuity witnesses -/

/-- There exists a well-formed $\lambda_R$-term that is not pure. -/
theorem exists_isRTerm_not_isPure : ∃ t : Term, t.IsRTerm ∧ ¬ t.IsPure :=
  ⟨.esub (.var 0) 0 (.var 1), by simp, by simp⟩

/-- There exists a raw term that is not a well-formed $\lambda_R$-term (namely a distributor whose
body is not an abstraction). -/
theorem exists_not_isRTerm : ∃ t : Term, ¬ t.IsRTerm :=
  ⟨.dist (.var 0) 0 (.var 1), by simp⟩

/-- There exist two syntactically distinct $\alpha$-equivalent terms. -/
theorem exists_alphaEq_ne : ∃ t₁ t₂ : Term, AlphaEq t₁ t₂ ∧ t₁ ≠ t₂ := by
  refine ⟨.lam 0 (.var 0), .lam 1 (.var 1), ?_, by decide⟩
  refine .lam ∅ fun z _ => ?_
  simp only [Term.swapVar_def, Term.perm_var, Equiv.swap_apply_left]
  exact .var z

end

end NodeReplication
