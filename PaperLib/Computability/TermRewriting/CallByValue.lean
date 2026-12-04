/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TermRewriting.Basic
public import Cslib.Foundations.Relation.RelatesInSteps
public import Cslib.Foundations.Relation.Termination
public import Cslib.Foundations.Relation.Confluence
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Basic

/-!
# Call-by-Value Term Rewriting, Non-Ambiguity, and Normalization Theorems

This module develops the theory of first-order term rewrite systems (TRSs) under call-by-value
(CBV) and value-erasing guarded evaluation, proved unconditionally under standard Lean axioms:

1. **Strong one-step sub-diamond calculus**: abstract binary relations satisfying `SubDiamond`
   (`r a b → r a c → b = c ∨ ∃ d, r b d ∧ r c d`) enjoy unique normal forms, identical lengths
   across all normalizing derivations (`SubDiamond.normalizing_eq_and_length_eq`), prefix bounds on
   arbitrary derivations from normalizable states (`SubDiamond.le_and_suffix_of_normalizing`), and
   strong normalization on every weakly normalizable state (`SubDiamond.sn_of_normalizing`).
2. **First-order rewrite rules, values, CBV rewriting, and guarded rewriting**: bundled arity-tagged
   symbols `Sym L`, rewrite rules `Rule L V`, defined-symbol sets `definedSyms`, ground constructor
   values `IsValue`, call-by-value one-step rewriting `CBVStepWith` / `CBVStep`, and guarded
   rewriting `GuardedStepWith` / `GuardedStep` requiring constructor values only for erased
   variables.
3. **Non-ambiguity, parallel-moves length invariance, and context/substitution decomposition**:
   pairwise non-overlapping rules `IsNonAmbiguous`, proof that every non-ambiguous CBV TRS satisfies
   `SubDiamond` (`cbvStepWith_subDiamond`), uniform normalizing derivation lengths
   (`cbv_normalizing_eq_and_length_eq`), and exact normalizing step decompositions across contexts
   (`cbv_context_decomp`) and substitutions (`cbv_subst_decomp`).
4. **Weak-to-strong normalization for guarded rewriting**: Tait-style computability proof
   (`sn_guardedStepWith_of_cbvNormalizable`) showing that in any non-ambiguous TRS whose closed
   normal forms are constructor values, every closed CBV-normalizable term is strongly
   normalizing under the broader relation `GuardedStepWith`.

## Main definitions

* `PaperLib.TermRewriting.SubDiamond`: strong one-step sub-diamond property on binary relations.
* `PaperLib.TermRewriting.Sym`, `PaperLib.TermRewriting.rootSym`,
  `PaperLib.TermRewriting.TermVars`, `PaperLib.TermRewriting.Rule`,
  `PaperLib.TermRewriting.definedSyms`, `PaperLib.TermRewriting.IsValue`,
  `PaperLib.TermRewriting.IsConstructorPattern`: TRS syntax, defined symbols, ground constructor
  values, and open constructor patterns.
* `PaperLib.TermRewriting.CBVStepWith`, `PaperLib.TermRewriting.CBVStep`,
  `PaperLib.TermRewriting.GuardedStepWith`, `PaperLib.TermRewriting.GuardedStep`,
  `PaperLib.TermRewriting.IsNonAmbiguous`, `PaperLib.TermRewriting.IsLeftLinear`: call-by-value and
  erasing-guarded rewrite relations and structural orthogonality predicates.

## Main results

* `PaperLib.TermRewriting.SubDiamond.normalizing_eq_and_length_eq`,
  `PaperLib.TermRewriting.SubDiamond.le_and_suffix_of_normalizing`,
  `PaperLib.TermRewriting.SubDiamond.sn_of_normalizing`: abstract uniform normalizing length and
  strong normalization from `SubDiamond`.
* `PaperLib.TermRewriting.cbvStepWith_subDiamond`,
  `PaperLib.TermRewriting.cbv_normalizing_eq_and_length_eq`: non-ambiguous CBV TRSs satisfy
  `SubDiamond` and all normalizing derivations of a term have equal normal form and equal length.
* `PaperLib.TermRewriting.cbv_context_decomp`,
  `PaperLib.TermRewriting.cbv_subst_decomp`: exact step-count factorizations of normalizing CBV
  derivations across contexts and substitutions.
* `PaperLib.TermRewriting.sn_guardedStepWith_of_cbvNormalizable`: Gramlich-style weak-CBV to
  strong-guarded normalization theorem for non-ambiguous closed-value-normalizing TRSs.

## References

* [F. Baader and T. Nipkow, *Term Rewriting and All That*][baadernipkow1998] (1998), Cambridge
  University Press, Ch. 4 & Ch. 9, ISBN 978-0-521-45520-6, doi:10.1017/CBO9781139172752.
* [B. Gramlich, *Abstract relations between restricted termination and confluence properties of
  rewrite systems*][gramlich1995] (1995), Fundamenta Informaticae 24(1–2):3–23,
  doi:10.3233/FI-1995-24121.

## Tags

term rewriting, call-by-value, non-overlapping, diamond property, uniform normalization,
strong normalization
-/

public section

namespace PaperLib

namespace TermRewriting

open FirstOrder FirstOrder.Language Relation

/-! ### Strong one-step sub-diamond calculus -/

section SubDiamond

variable {α : Type*} {r : α → α → Prop}

/-- Strong one-step sub-diamond property: any two one-step successors of `a` are either equal or
joinable in a single `r`-step on each side. -/
@[expose]
def SubDiamond (r : α → α → Prop) : Prop :=
  ∀ ⦃a b c : α⦄, r a b → r a c → b = c ∨ ∃ d : α, r b d ∧ r c d

/-- Under `SubDiamond r`, if `a` reaches a normal form `u` in `m` steps and `r a b`, then `1 ≤ m`
and `b` reaches `u` in `m - 1` steps. -/
theorem SubDiamond.step_normalizing (hd : SubDiamond r) {a b u : α} {m : ℕ}
    (hnorm : RelatesInSteps r a u m) (hu : Normal r u) (hab : r a b) :
    1 ≤ m ∧ RelatesInSteps r b u (m - 1) := by
  induction m generalizing a b with
  | zero =>
    have hau : a = u := hnorm.zero
    subst hau
    exact (hu ⟨b, hab⟩).elim
  | succ k ihk =>
    rcases hnorm.succ' with ⟨c, hac, hcu⟩
    rcases hd hab hac with rfl | ⟨d, hbd, hcd⟩
    · exact ⟨by omega, hcu⟩
    · rcases ihk hcu hcd with ⟨hk1, hdu⟩
      have hbu : RelatesInSteps r b u ((k - 1) + 1) :=
        RelatesInSteps.head b d u (k - 1) hbd hdu
      have heq : (k - 1) + 1 = k := by omega
      exact ⟨by omega, heq ▸ hbu⟩

/-- **Uniform Normalizing Length Theorem**: under `SubDiamond r`, any two normalizing derivations
from `a` reach the exact same normal form in the exact same number of steps. -/
theorem SubDiamond.normalizing_eq_and_length_eq (hd : SubDiamond r) {a u₁ u₂ : α} {m n : ℕ}
    (hm : RelatesInSteps r a u₁ m) (hn : RelatesInSteps r a u₂ n)
    (hu₁ : Normal r u₁) (hu₂ : Normal r u₂) :
    u₁ = u₂ ∧ m = n := by
  induction m generalizing a n with
  | zero =>
    have ha₁ : a = u₁ := hm.zero
    subst ha₁
    cases n with
    | zero => exact ⟨hn.zero, rfl⟩
    | succ k =>
      rcases hn.succ' with ⟨b, hab, _⟩
      exact (hu₁ ⟨b, hab⟩).elim
  | succ m ihm =>
    rcases hm.succ' with ⟨b, hab, hbu₁⟩
    rcases hd.step_normalizing hn hu₂ hab with ⟨hn1, hbu₂⟩
    rcases ihm hbu₁ hbu₂ with ⟨hu, hlen⟩
    exact ⟨hu, by omega⟩

/-- Under `SubDiamond r`, every `k`-step derivation `a →^k b` from a state `a` that normalizes to
`u` in `m` steps satisfies `k ≤ m` and extends to `b →^{m - k} u`. -/
theorem SubDiamond.le_and_suffix_of_normalizing (hd : SubDiamond r) {a b u : α} {k m : ℕ}
    (hk : RelatesInSteps r a b k) (hm : RelatesInSteps r a u m) (hu : Normal r u) :
    k ≤ m ∧ RelatesInSteps r b u (m - k) := by
  induction k generalizing a m with
  | zero =>
    have hab : a = b := hk.zero
    subst hab
    exact ⟨Nat.zero_le m, hm⟩
  | succ k ihk =>
    rcases hk.succ' with ⟨c, hac, hcb⟩
    rcases hd.step_normalizing hm hu hac with ⟨hm1, hcu⟩
    rcases ihk hcb hcu with ⟨hkm, hbu⟩
    have hsub : m - 1 - k = m - (k + 1) := by omega
    exact ⟨by omega, hsub ▸ hbu⟩

/-- Under `SubDiamond r`, every state admitting a normalizing derivation is strongly normalizing. -/
theorem SubDiamond.sn_of_normalizing (hd : SubDiamond r) {a u : α} {m : ℕ}
    (hm : RelatesInSteps r a u m) (hu : Normal r u) : SN r a := by
  induction m using Nat.strong_induction_on generalizing a with
  | ind m ihm =>
    refine SN.intro fun b hab ↦ ?_
    rcases hd.step_normalizing hm hu hab with ⟨hm1, hbu⟩
    exact ihm (m - 1) (by omega) hbu

/-- Every `SubDiamond` relation is confluent. -/
theorem SubDiamond.confluent (hd : SubDiamond r) : Confluent r := by
  have hstrip : ∀ {a b c : α}, r a b → ReflTransGen r a c →
      ∃ d : α, ReflTransGen r b d ∧ ReflGen r c d := by
    intro a b c hab hac
    induction hac using ReflTransGen.head_induction_on generalizing b with
    | refl => exact ⟨b, .refl, .single hab⟩
    | @head a' c' ha' hrest ih =>
      rcases hd hab ha' with rfl | ⟨d₀, hbd₀, hcd₀⟩
      · exact ⟨c, hrest, .refl⟩
      · rcases ih hcd₀ with ⟨d, hdd, hcd⟩
        exact ⟨d, .head hbd₀ hdd, hcd⟩
  intro a b c hab hac
  induction hab using ReflTransGen.head_induction_on generalizing c with
  | refl => exact ⟨c, hac, .refl⟩
  | head ha' _ ih =>
    rcases hstrip ha' hac with ⟨d₀, hbd₀, hcd₀⟩
    rcases ih hbd₀ with ⟨d, hbd, hdd⟩
    cases hcd₀ with
    | refl => exact ⟨d, hbd, hdd⟩
    | single hcd₀' => exact ⟨d, hbd, .head hcd₀' hdd⟩

end SubDiamond

/-! ### First-order term rewrite rules, constructor values, and CBV / guarded rewriting -/

section RewriteSystems

variable {L : Language} {V W : Type*}

/-- Arity-tagged function symbol of a first-order language `L`. -/
abbrev Sym (L : Language) : Type _ :=
  Σ n : ℕ, L.Functions n

/-- Root function symbol of a term (`none` on variables). -/
@[expose]
def rootSym : L.Term V → Option (Sym L)
  | .var _ => none
  | .func (l := n) f _ => some ⟨n, f⟩

@[simp]
theorem rootSym_var (x : V) : rootSym (Term.var x : L.Term V) = none := by
  rfl

@[simp]
theorem rootSym_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) :
    rootSym (Term.func f ts) = some ⟨n, f⟩ := by
  rfl

theorem rootSym_subst_of_not_isVar {t : L.Term V} (hnv : ¬ IsVar t) (σ : V → L.Term W) :
    rootSym (t.subst σ) = rootSym t := by
  rcases (not_isVar_iff_exists_func t).mp hnv with ⟨n, f, ts, rfl⟩
  simp

/-- Set of variables occurring in a first-order term `t : L.Term V` (free of `[DecidableEq V]`). -/
@[expose]
def TermVars : L.Term V → Set V
  | .var x => {x}
  | .func _ ts => ⋃ i, TermVars (ts i)

theorem termVars_var (x : V) : TermVars (Term.var x : L.Term V) = {x} :=
  rfl

theorem termVars_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) :
    TermVars (Term.func f ts) = ⋃ i, TermVars (ts i) :=
  rfl

@[simp]
theorem mem_termVars_var {x y : V} : x ∈ TermVars (Term.var y : L.Term V) ↔ x = y := by
  simp [TermVars]

@[simp]
theorem mem_termVars_func {x : V} {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) :
    x ∈ TermVars (Term.func f ts) ↔ ∃ i : Fin n, x ∈ TermVars (ts i) := by
  simp [TermVars]

theorem mem_termVars_iff_mem_varFinset [DecidableEq V] {x : V} {t : L.Term V} :
    x ∈ TermVars t ↔ x ∈ t.varFinset := by
  induction t with
  | var y => simp
  | func f ts ih => simp [ih]

theorem subst_congr_termVars {t : L.Term V} {σ τ : V → L.Term W}
    (h : ∀ x ∈ TermVars t, σ x = τ x) : t.subst σ = t.subst τ := by
  induction t with
  | var x => exact h x (by simp)
  | func f ts ih =>
    simp only [Term.subst, Term.func.injEq, heq_eq_eq, true_and]
    ext i
    exact ih i fun x hx ↦ h x (mem_termVars_func f ts |>.mpr ⟨i, hx⟩)

theorem eq_on_termVars_of_subst_eq {t : L.Term V} {σ τ : V → L.Term W}
    (h : t.subst σ = t.subst τ) : ∀ x ∈ TermVars t, σ x = τ x := by
  induction t with
  | var x =>
    intro y hy
    rw [mem_termVars_var] at hy
    subst hy
    exact h
  | func f ts ih =>
    simp only [Term.subst, Term.func.injEq, heq_eq_eq, true_and] at h
    intro x hx
    rcases (mem_termVars_func f ts).mp hx with ⟨i, hi⟩
    exact ih i (congrFun h i) x hi

@[simp]
theorem termVars_subst {t : L.Term V} {σ : V → L.Term W} :
    TermVars (t.subst σ) = ⋃ x ∈ TermVars t, TermVars (σ x) := by
  induction t with
  | var x => simp [Term.subst]
  | func f ts ih =>
    ext y
    simp only [Term.subst, mem_termVars_func, Set.mem_iUnion, exists_prop, ih]
    exact ⟨fun ⟨i, x, hx, hy⟩ ↦ ⟨x, ⟨i, hx⟩, hy⟩, fun ⟨x, ⟨i, hx⟩, hy⟩ ↦ ⟨i, x, hx, hy⟩⟩

theorem termVars_subst_eq_empty_iff {t : L.Term V} {σ : V → L.Term W} :
    TermVars (t.subst σ) = ∅ ↔ ∀ x ∈ TermVars t, TermVars (σ x) = ∅ := by
  simp [termVars_subst]

theorem termVars_subset_fill (C : Context L W) (t : L.Term W) :
    TermVars t ⊆ TermVars (C.fill t) := by
  induction C with
  | hole => simp
  | step f i args inner ih =>
    exact fun _ hx ↦ (mem_termVars_func f _).mpr ⟨i, by simpa using ih hx⟩

theorem termVars_eq_empty_of_fill {C : Context L W} {t : L.Term W}
    (h : TermVars (C.fill t) = ∅) : TermVars t = ∅ :=
  Set.eq_empty_of_subset (termVars_subset_fill C t) h

/-- First-order rewrite rule `l → r` over `L` and variable type `V`, requiring `l` to be a
non-variable term and `TermVars r ⊆ TermVars l`. -/
@[ext]
structure Rule (L : Language) (V : Type*) where
  /-- Left-hand side pattern `f(l₁, …, lₖ)`. -/
  lhs : L.Term V
  /-- Right-hand side term `r`. -/
  rhs : L.Term V
  /-- Left-hand side is rooted at a function symbol rather than a bare variable. -/
  lhs_not_isVar : ¬ IsVar lhs
  /-- Every variable occurring in `rhs` already occurs in `lhs`. -/
  vars_subset : TermVars rhs ⊆ TermVars lhs

/-- Defined symbols of a rule set `R`: all root symbols of left-hand sides in `R`. -/
@[expose]
def definedSyms (R : Set (Rule L V)) : Set (Sym L) :=
  { s | ∃ r ∈ R, rootSym r.lhs = some s }

/-- Every rule in `R` has its left-hand side rooted in `definedSyms R`. -/
theorem rootSym_lhs_mem_definedSyms {R : Set (Rule L V)} {r : Rule L V} (hr : r ∈ R) :
    ∃ s ∈ definedSyms R, rootSym r.lhs = some s := by
  rcases (not_isVar_iff_exists_func r.lhs).mp r.lhs_not_isVar with ⟨n, f, ts, hEq⟩
  exact ⟨⟨n, f⟩, ⟨r, hr, by simp [hEq]⟩, by simp [hEq]⟩

/-- Ground constructor value with respect to a defined-symbol set `D : Set (Sym L)`: contains zero
variables and zero symbols from `D`. -/
@[expose]
def IsValue (D : Set (Sym L)) : L.Term W → Prop
  | .var _ => False
  | .func (l := n) f ts => ⟨n, f⟩ ∉ D ∧ ∀ i : Fin n, IsValue D (ts i)

@[simp]
theorem not_isValue_var (D : Set (Sym L)) (x : W) :
    ¬ IsValue D (Term.var x : L.Term W) := by
  simp [IsValue]

theorem isValue_func_iff {D : Set (Sym L)} {n : ℕ} {f : L.Functions n} {ts : Fin n → L.Term W} :
    IsValue D (Term.func f ts) ↔ ⟨n, f⟩ ∉ D ∧ ∀ i : Fin n, IsValue D (ts i) := by
  rfl

/-- Antitonicity of `IsValue` in the defined-symbol set `D`: shrinking `D` enlarges values. -/
theorem IsValue.mono_compl {D₁ D₂ : Set (Sym L)} (h : D₁ ⊆ D₂) {t : L.Term W}
    (ht : IsValue D₂ t) : IsValue D₁ t := by
  induction t with
  | var _ => exact (not_isValue_var D₂ _ ht).elim
  | func f ts ih =>
    rw [isValue_func_iff] at ht ⊢
    exact ⟨fun hm ↦ ht.1 (h hm), fun i ↦ ih i (ht.2 i)⟩

/-- Every subterm of a ground constructor value is itself a ground constructor value. -/
theorem IsValue.of_subtermAt {D : Set (Sym L)} {t s : L.Term W} {p : List ℕ}
    (ht : IsValue D t) (hp : subtermAt t p = some s) : IsValue D s := by
  induction p generalizing t with
  | nil =>
    simp only [subtermAt_nil, Option.some.injEq] at hp
    exact hp ▸ ht
  | cons i p ih =>
    cases t with
    | var _ => exact (not_isValue_var D _ ht).elim
    | func f ts =>
      rw [isValue_func_iff] at ht
      simp only [subtermAt_func_cons] at hp
      split at hp
      · next h => exact ih (ht.2 ⟨i, h⟩) hp
      · simp at hp

/-- A ground constructor value contains no variables. -/
theorem IsValue.termVars_eq_empty {D : Set (Sym L)} {t : L.Term W} (ht : IsValue D t) :
    TermVars t = ∅ := by
  induction t with
  | var _ => exact (not_isValue_var D _ ht).elim
  | func f ts ih =>
    rw [isValue_func_iff] at ht
    ext x
    simp [ih, ht.2]

/-- Substituting into a ground constructor value leaves it unchanged. -/
theorem IsValue.subst_eq_self {D : Set (Sym L)} {t : L.Term W} (ht : IsValue D t)
    (σ : W → L.Term W) : t.subst σ = t := by
  calc
    t.subst σ = t.subst Term.var := by
      refine subst_congr_termVars fun x hx ↦ ?_
      rw [ht.termVars_eq_empty] at hx
      exact hx.elim
    _ = t := subst_var t

/-- Relabeling variables in a ground constructor value produces an `IsValue` term. -/
theorem IsValue.relabel {D : Set (Sym L)} {U : Type*} {t : L.Term W} (ht : IsValue D t)
    (g : W → U) : IsValue D (t.relabel g) := by
  induction t with
  | var _ => exact (not_isValue_var D _ ht).elim
  | func f ts ih =>
    rw [isValue_func_iff] at ht
    simp only [Term.relabel, isValue_func_iff]
    exact ⟨ht.1, fun i ↦ ih i (ht.2 i)⟩

/-- Open constructor pattern: contains no symbols from `D`, though variables are permitted. -/
@[expose]
def IsConstructorPattern (D : Set (Sym L)) : L.Term V → Prop
  | .var _ => True
  | .func (l := n) f ts => ⟨n, f⟩ ∉ D ∧ ∀ i : Fin n, IsConstructorPattern D (ts i)

@[simp]
theorem isConstructorPattern_var (D : Set (Sym L)) (x : V) :
    IsConstructorPattern D (Term.var x : L.Term V) := by
  simp [IsConstructorPattern]

theorem isConstructorPattern_func_iff {D : Set (Sym L)} {n : ℕ} {f : L.Functions n}
    {ts : Fin n → L.Term V} :
    IsConstructorPattern D (Term.func f ts) ↔
      ⟨n, f⟩ ∉ D ∧ ∀ i : Fin n, IsConstructorPattern D (ts i) := by
  rfl

/-- Substituting ground constructor values into an open constructor pattern yields a ground
constructor value. -/
theorem IsConstructorPattern.isValue_subst {D : Set (Sym L)} {t : L.Term V}
    (ht : IsConstructorPattern D t) {σ : V → L.Term W}
    (hσ : ∀ x ∈ TermVars t, IsValue D (σ x)) : IsValue D (t.subst σ) := by
  induction t with
  | var x => exact hσ x (by simp)
  | func f ts ih =>
    rw [isConstructorPattern_func_iff] at ht
    simp only [Term.subst, isValue_func_iff]
    exact ⟨ht.1, fun i ↦ ih i (ht.2 i) fun x hx ↦ hσ x ((mem_termVars_func f ts).mpr ⟨i, hx⟩)⟩

/-- Call-by-value one-step rewrite relation with explicit defined-symbol set `D` and rule set
`R`. -/
inductive CBVStepWith (D : Set (Sym L)) (R : Set (Rule L V)) : L.Term W → L.Term W → Prop where
  /-- Root contraction when every variable in `r.lhs` is instantiated by a ground constructor value
  in `IsValue D`. -/
  | root {r : Rule L V} (hr : r ∈ R) {σ : V → L.Term W}
      (hval : ∀ x ∈ TermVars r.lhs, IsValue D (σ x)) :
      CBVStepWith D R (r.lhs.subst σ) (r.rhs.subst σ)
  /-- Congruence step reducing the `i`-th argument of any function symbol `f`. -/
  | cong {n : ℕ} (f : L.Functions n) (i : Fin n) (ts : Fin n → L.Term W) {t' : L.Term W}
      (hstep : CBVStepWith D R (ts i) t') :
      CBVStepWith D R (.func f ts) (.func f (Function.update ts i t'))

/-- Standard call-by-value one-step rewrite relation of a TRS `R`, using `definedSyms R` as the
defined symbols and all remaining symbols of `L` as constructors. -/
abbrev CBVStep (R : Set (Rule L V)) : L.Term W → L.Term W → Prop :=
  CBVStepWith (definedSyms R) R

/-- Guarded (non-deleting-redex) one-step rewrite relation `s leadsto t`: requires `IsValue D (σ x)`
only for variables `x` erased by the rule (`x ∈ TermVars r.lhs \ TermVars r.rhs`). -/
inductive GuardedStepWith (D : Set (Sym L)) (R : Set (Rule L V)) :
    L.Term W → L.Term W → Prop where
  /-- Root contraction when every erased variable in `r.lhs` is instantiated by an `IsValue D`. -/
  | root {r : Rule L V} (hr : r ∈ R) {σ : V → L.Term W}
      (hval : ∀ x ∈ TermVars r.lhs, x ∉ TermVars r.rhs → IsValue D (σ x)) :
      GuardedStepWith D R (r.lhs.subst σ) (r.rhs.subst σ)
  /-- Congruence step reducing the `i`-th argument of `f`. -/
  | cong {n : ℕ} (f : L.Functions n) (i : Fin n) (ts : Fin n → L.Term W) {t' : L.Term W}
      (hstep : GuardedStepWith D R (ts i) t') :
      GuardedStepWith D R (.func f ts) (.func f (Function.update ts i t'))

/-- Standard guarded rewrite relation `leadsto_R` using `definedSyms R`. -/
abbrev GuardedStep (R : Set (Rule L V)) : L.Term W → L.Term W → Prop :=
  GuardedStepWith (definedSyms R) R

/-- Every CBV step is a guarded step (`CBVStepWith D R ≤ GuardedStepWith D R`). -/
theorem CBVStepWith.toGuardedStepWith {D : Set (Sym L)} {R : Set (Rule L V)}
    {s t : L.Term W} (h : CBVStepWith D R s t) : GuardedStepWith D R s t := by
  induction h with
  | root hr hval => exact .root hr fun x hx _ ↦ hval x hx
  | cong f i ts _ ih => exact .cong f i ts ih

/-- Guarded rewrite steps do not introduce new variables. -/
theorem GuardedStepWith.termVars_subset {D : Set (Sym L)} {R : Set (Rule L V)}
    {s t : L.Term W} (h : GuardedStepWith D R s t) : TermVars t ⊆ TermVars s := by
  induction h with
  | @root r _ σ _ =>
    intro y hy
    rw [termVars_subst] at hy ⊢
    rcases Set.mem_iUnion₂.mp hy with ⟨x, hx, hyx⟩
    exact Set.mem_iUnion₂.mpr ⟨x, r.vars_subset hx, hyx⟩
  | @cong n f i ts t' _ ih =>
    intro y hy
    rw [mem_termVars_func] at hy ⊢
    rcases hy with ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self] at hj
      exact ⟨j, ih hj⟩
    · rw [Function.update_of_ne hji] at hj
      exact ⟨j, hj⟩

/-- Call-by-value rewrite steps do not introduce new variables. -/
theorem CBVStepWith.termVars_subset {D : Set (Sym L)} {R : Set (Rule L V)}
    {s t : L.Term W} (h : CBVStepWith D R s t) : TermVars t ⊆ TermVars s :=
  h.toGuardedStepWith.termVars_subset

/-- Multi-step call-by-value reductions preserve closedness (`TermVars = ∅`). -/
theorem CBVStepWith.termVars_eq_empty_of_relatesInSteps {D : Set (Sym L)} {R : Set (Rule L V)}
    {s t : L.Term W} {m : ℕ} (h : RelatesInSteps (CBVStepWith D R) s t m)
    (hs : TermVars s = ∅) : TermVars t = ∅ := by
  induction m generalizing s with
  | zero => exact h.zero ▸ hs
  | succ k ih =>
    rcases h.succ' with ⟨u, hsu, hut⟩
    exact ih hut (Set.eq_empty_of_subset hsu.termVars_subset hs)

/-- Context closure of `CBVStepWith`. -/
theorem CBVStepWith.fill {D : Set (Sym L)} {R : Set (Rule L V)} (C : Context L W)
    {s t : L.Term W} (h : CBVStepWith D R s t) : CBVStepWith D R (C.fill s) (C.fill t) := by
  induction C with
  | hole => simpa using h
  | step f i args inner ih =>
    have hEq : Function.update args i (inner.fill t) =
        Function.update (Function.update args i (inner.fill s)) i (inner.fill t) := by
      rw [Function.update_idem]
    rw [Context.fill_step, Context.fill_step, hEq]
    exact .cong f i (Function.update args i (inner.fill s)) (by simp [ih])

/-- Multi-step context closure of `CBVStepWith`. -/
theorem CBVStepWith.relatesInSteps_fill {D : Set (Sym L)} {R : Set (Rule L V)}
    (C : Context L W) {s t : L.Term W} {m : ℕ}
    (h : RelatesInSteps (CBVStepWith D R) s t m) :
    RelatesInSteps (CBVStepWith D R) (C.fill s) (C.fill t) m :=
  h.map C.fill fun _ _ hs ↦ hs.fill C

/-- Context closure of `GuardedStepWith`. -/
theorem GuardedStepWith.fill {D : Set (Sym L)} {R : Set (Rule L V)} (C : Context L W)
    {s t : L.Term W} (h : GuardedStepWith D R s t) :
    GuardedStepWith D R (C.fill s) (C.fill t) := by
  induction C with
  | hole => simpa using h
  | step f i args inner ih =>
    have hEq : Function.update args i (inner.fill t) =
        Function.update (Function.update args i (inner.fill s)) i (inner.fill t) := by
      rw [Function.update_idem]
    rw [Context.fill_step, Context.fill_step, hEq]
    exact .cong f i (Function.update args i (inner.fill s)) (by simp [ih])

/-- Context decomposition characterization of `CBVStepWith`. -/
theorem cbvStepWith_iff_exists_context {D : Set (Sym L)} {R : Set (Rule L V)}
    {s t : L.Term W} :
    CBVStepWith D R s t ↔
      ∃ (C : Context L W) (r : Rule L V) (σ : V → L.Term W),
        r ∈ R ∧ (∀ x ∈ TermVars r.lhs, IsValue D (σ x)) ∧
          s = C.fill (r.lhs.subst σ) ∧ t = C.fill (r.rhs.subst σ) := by
  constructor
  · intro h
    induction h with
    | @root r hr σ hval =>
      exact ⟨.hole, r, σ, hr, hval, by simp, by simp⟩
    | @cong n f i ts t' _ ih =>
      rcases ih with ⟨C, r, σ, hr, hval, hs, ht⟩
      refine ⟨.step f i ts C, r, σ, hr, hval, ?_, ?_⟩
      · simp [Context.fill_step, ← hs]
      · simp [Context.fill_step, ht]
  · rintro ⟨C, r, σ, hr, hval, rfl, rfl⟩
    exact (CBVStepWith.root hr hval).fill C

/-- Context decomposition characterization of `GuardedStepWith`. -/
theorem guardedStepWith_iff_exists_context {D : Set (Sym L)} {R : Set (Rule L V)}
    {s t : L.Term W} :
    GuardedStepWith D R s t ↔
      ∃ (C : Context L W) (r : Rule L V) (σ : V → L.Term W),
        r ∈ R ∧ (∀ x ∈ TermVars r.lhs, x ∉ TermVars r.rhs → IsValue D (σ x)) ∧
          s = C.fill (r.lhs.subst σ) ∧ t = C.fill (r.rhs.subst σ) := by
  constructor
  · intro h
    induction h with
    | @root r hr σ hval =>
      exact ⟨.hole, r, σ, hr, hval, by simp, by simp⟩
    | @cong n f i ts t' _ ih =>
      rcases ih with ⟨C, r, σ, hr, hval, hs, ht⟩
      refine ⟨.step f i ts C, r, σ, hr, hval, ?_, ?_⟩
      · simp [Context.fill_step, ← hs]
      · simp [Context.fill_step, ht]
  · rintro ⟨C, r, σ, hr, hval, rfl, rfl⟩
    exact (GuardedStepWith.root hr hval).fill C

/-- Every ground constructor value is irreducible under `GuardedStepWith D R` (and hence under
`CBVStepWith D R`) whenever all rule left-hand sides have roots in `D`. -/
theorem IsValue.normal_guardedStepWith {D : Set (Sym L)} {R : Set (Rule L V)}
    (hroots : ∀ r ∈ R, ∃ s ∈ D, rootSym r.lhs = some s) {v : L.Term W} (hv : IsValue D v) :
    Normal (GuardedStepWith D R) v := by
  rintro ⟨t, hstep⟩
  induction hstep with
  | @root r hr σ _ =>
    rcases hroots r hr with ⟨⟨m, g⟩, hgD, hroot⟩
    rcases (not_isVar_iff_exists_func r.lhs).mp r.lhs_not_isVar with ⟨n, f, ls, hEq⟩
    rw [hEq] at hv hroot
    simp only [Term.subst, isValue_func_iff] at hv
    simp only [rootSym_func, Option.some.injEq] at hroot
    cases hroot
    exact hv.1 hgD
  | cong f i ts _ ih =>
    rw [isValue_func_iff] at hv
    exact ih (hv.2 i)

/-- Every ground constructor value is irreducible under `CBVStepWith D R`. -/
theorem IsValue.normal_cbvStepWith {D : Set (Sym L)} {R : Set (Rule L V)}
    (hroots : ∀ r ∈ R, ∃ s ∈ D, rootSym r.lhs = some s) {v : L.Term W} (hv : IsValue D v) :
    Normal (CBVStepWith D R) v := by
  rintro ⟨t, hstep⟩
  exact hv.normal_guardedStepWith hroots ⟨t, hstep.toGuardedStepWith⟩

end RewriteSystems

/-! ### Non-ambiguity, CBV diamond property, and normalizing decompositions -/

section NonAmbiguous

variable {L : Language} {V W : Type*}

/-- A rule set `R` is *left-linear* when every rule's left-hand side is linear. -/
@[expose]
def IsLeftLinear [DecidableEq V] (R : Set (Rule L V)) : Prop :=
  ∀ r ∈ R, IsLinear r.lhs

/-- A rule set `R` is *non-ambiguous* (pairwise non-overlapping) when no non-variable subterm `u`
at position `p` of any `r₁.lhs` (`r₁ ∈ R`) unifies with variable-disjoint `r₂.lhs` (`r₂ ∈ R`),
except in the trivial root self-case `r₁ = r₂ ∧ p = []`. -/
@[expose]
def IsNonAmbiguous (R : Set (Rule L V)) : Prop :=
  ∀ ⦃r₁ r₂ : Rule L V⦄, r₁ ∈ R → r₂ ∈ R →
    ∀ ⦃p : List ℕ⦄ ⦃u : L.Term V⦄, subtermAt r₁.lhs p = some u → ¬ IsVar u →
    ∀ (σ₁ σ₂ : V → L.Term (V ⊕ V)), u.subst σ₁ = r₂.lhs.subst σ₂ →
    r₁ = r₂ ∧ p = []

/-- Universe-polymorphic overlap elimination via Robinson's Unification Theorem. -/
theorem IsNonAmbiguous.eq_and_nil_of_subst_eq
    {R : Set (Rule L V)} (hna : IsNonAmbiguous R) {r₁ r₂ : Rule L V} (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R)
    {p : List ℕ} {u : L.Term V} (hp : subtermAt r₁.lhs p = some u) (hnv : ¬ IsVar u)
    (τ₁ τ₂ : V → L.Term W) (heq : u.subst τ₁ = r₂.lhs.subst τ₂) :
    r₁ = r₂ ∧ p = [] := by
  classical
  have hrel : ∀ (t : L.Term V) (g : V → V ⊕ V) (ρ : V ⊕ V → L.Term W),
      (t.relabel g).subst ρ = t.subst (ρ ∘ g) := by
    intro t g ρ
    induction t with
    | var _ => rfl
    | func _ _ ih => simp [ih]
  have hunif : IsUnifier (u.relabel Sum.inl) (r₂.lhs.relabel Sum.inr) (Sum.elim τ₁ τ₂) := by
    rw [isUnifier_iff, hrel, hrel]
    exact heq
  rcases exists_mgu_of_isUnifier hunif with ⟨μ, _, hμ⟩
  have hμeq : u.subst (μ ∘ Sum.inl) = r₂.lhs.subst (μ ∘ Sum.inr) := by
    have hrel' : ∀ (t : L.Term V) (g : V → V ⊕ V) (ρ : V ⊕ V → L.Term (V ⊕ V)),
        (t.relabel g).subst ρ = t.subst (ρ ∘ g) := by
      intro t g ρ
      induction t with
      | var _ => rfl
      | func _ _ ih => simp [ih]
    rw [← hrel', ← hrel']
    exact isUnifier_iff.mp hμ.unifies
  exact hna hr₁ hr₂ hp hnv (μ ∘ Sum.inl) (μ ∘ Sum.inr) hμeq

/-- In an instance `l.subst σ` where all variables of `l` map to ground values in `IsValue D`, any
subterm at position `p` rooted at a defined symbol in `D` comes from a non-variable position of
`l`. -/
private theorem subtermAt_lhs_of_value_subst {D : Set (Sym L)} {l : L.Term V}
    {σ : V → L.Term W} (hval : ∀ x ∈ TermVars l, IsValue D (σ x))
    {p : List ℕ} {w : L.Term W} (hp : subtermAt (l.subst σ) p = some w)
    {s : Sym L} (hsD : s ∈ D) (hw : rootSym w = some s) :
    ∃ u : L.Term V, subtermAt l p = some u ∧ ¬ IsVar u ∧ w = u.subst σ := by
  induction p generalizing l with
  | nil =>
    simp only [subtermAt_nil, Option.some.injEq] at hp
    subst hp
    cases l with
    | var x =>
      have hv := hval x (by simp)
      cases hσ : σ x with
      | var _ => rw [hσ] at hv; exact (not_isValue_var D _ hv).elim
      | func f ts =>
        rw [Term.subst, hσ] at hw
        rw [hσ, isValue_func_iff] at hv
        simp only [rootSym_func, Option.some.injEq] at hw
        exact (hv.1 (hw ▸ hsD)).elim
    | func f ts =>
      exact ⟨.func f ts, by simp, not_isVar_func f ts, rfl⟩
  | cons i p ih =>
    cases l with
    | var x =>
      have hv : IsValue D w := (hval x (by simp)).of_subtermAt hp
      cases w with
      | var _ => exact (not_isValue_var D _ hv).elim
      | func f ts =>
        rw [isValue_func_iff] at hv
        simp only [rootSym_func, Option.some.injEq] at hw
        exact (hv.1 (hw ▸ hsD)).elim
    | func f ts =>
      simp only [Term.subst, subtermAt_func_cons] at hp
      split at hp
      · next h =>
        rcases ih (fun x hx ↦ hval x ((mem_termVars_func f ts).mpr ⟨⟨i, h⟩, hx⟩)) hp with
          ⟨u, hu, hnv, hwu⟩
        exact ⟨u, by simp [subtermAt_func_cons, h, hu], hnv, hwu⟩
      · simp at hp

/-- **CBV Diamond Theorem**: for any non-ambiguous TRS `R` whose rule roots lie in `D`, the
call-by-value relation `CBVStepWith D R` satisfies the strong one-step `SubDiamond` property. -/
theorem cbvStepWith_subDiamond
    {D : Set (Sym L)} {R : Set (Rule L V)}
    (hroots : ∀ r ∈ R, ∃ s ∈ D, rootSym r.lhs = some s)
    (hna : IsNonAmbiguous R) :
    SubDiamond (CBVStepWith D R (W := W)) := by
  intro t s₁ s₂ h₁ h₂
  induction h₁ generalizing s₂ with
  | @root r₁ hr₁ σ₁ hval₁ =>
    generalize hEq_t : r₁.lhs.subst σ₁ = t₀ at h₂
    cases h₂ with
    | @root r₂ hr₂ σ₂ _ =>
      have hsame := hna.eq_and_nil_of_subst_eq hr₁ hr₂ (subtermAt_nil r₁.lhs)
        r₁.lhs_not_isVar σ₁ σ₂ hEq_t
      rcases hsame with ⟨rfl, _⟩
      left
      refine subst_congr_termVars fun x hx ↦ ?_
      exact eq_on_termVars_of_subst_eq hEq_t x (r₁.vars_subset hx)
    | @cong n f i ts t' hstep₂ =>
      rcases cbvStepWith_iff_exists_context.mp hstep₂ with ⟨C, r₂, σ₂, hr₂, _, htsi, _⟩
      have hp : subtermAt (r₁.lhs.subst σ₁) ((i : ℕ) :: C.holePos) = some (r₂.lhs.subst σ₂) := by
        rw [hEq_t]
        simp [subtermAt_func_cons, i.isLt, htsi]
      rcases hroots r₂ hr₂ with ⟨sym, hsymD, hsym⟩
      have hrootw : rootSym (r₂.lhs.subst σ₂) = some sym := by
        rw [rootSym_subst_of_not_isVar r₂.lhs_not_isVar, hsym]
      rcases subtermAt_lhs_of_value_subst hval₁ hp hsymD hrootw with ⟨u, hu, hnv, hwu⟩
      have hcontra := hna.eq_and_nil_of_subst_eq hr₁ hr₂ hu hnv σ₁ σ₂ hwu.symm
      exact (List.cons_ne_nil _ _ hcontra.2).elim
  | @cong n f i₁ ts t₁' hstep₁ ih =>
    generalize hEq_t : Term.func f ts = t₀ at h₂
    cases h₂ with
    | @root r₂ hr₂ σ₂ hval₂ =>
      rcases cbvStepWith_iff_exists_context.mp hstep₁ with ⟨C, r₁, σ₁, hr₁, _, htsi, _⟩
      have hp : subtermAt (r₂.lhs.subst σ₂) ((i₁ : ℕ) :: C.holePos) = some (r₁.lhs.subst σ₁) := by
        rw [← hEq_t]
        simp [subtermAt_func_cons, i₁.isLt, htsi]
      rcases hroots r₁ hr₁ with ⟨sym, hsymD, hsym⟩
      have hrootw : rootSym (r₁.lhs.subst σ₁) = some sym := by
        rw [rootSym_subst_of_not_isVar r₁.lhs_not_isVar, hsym]
      rcases subtermAt_lhs_of_value_subst hval₂ hp hsymD hrootw with ⟨u, hu, hnv, hwu⟩
      have hcontra := hna.eq_and_nil_of_subst_eq hr₂ hr₁ hu hnv σ₂ σ₁ hwu.symm
      exact (List.cons_ne_nil _ _ hcontra.2).elim
    | @cong n' f' i₂ ts' t₂' hstep₂ =>
      simp only [Term.func.injEq] at hEq_t
      rcases hEq_t with ⟨rfl, hfeq, htseq⟩
      cases hfeq
      cases htseq
      by_cases hi : i₁ = i₂
      · subst hi
        rcases ih hstep₂ with rfl | ⟨d, hd₁, hd₂⟩
        · exact Or.inl rfl
        · right
          refine ⟨.func f (Function.update ts i₁ d), ?_, ?_⟩
          · have hupd : Function.update ts i₁ d =
                Function.update (Function.update ts i₁ t₁') i₁ d := by
              rw [Function.update_idem]
            rw [hupd]
            exact .cong f i₁ _ (by simpa using hd₁)
          · have hupd : Function.update ts i₁ d =
                Function.update (Function.update ts i₁ t₂') i₁ d := by
              rw [Function.update_idem]
            rw [hupd]
            exact .cong f i₁ _ (by simpa using hd₂)
      · right
        refine ⟨.func f (Function.update (Function.update ts i₁ t₁') i₂ t₂'), ?_, ?_⟩
        · exact .cong f i₂ (Function.update ts i₁ t₁')
            (by simpa [Function.update_of_ne (Ne.symm hi)] using hstep₂)
        · rw [Function.update_comm hi]
          exact .cong f i₁ (Function.update ts i₂ t₂')
            (by simpa [Function.update_of_ne hi] using hstep₁)

/-- **Uniform Normalizing Length for Non-Ambiguous CBV TRSs**: in a non-ambiguous TRS `R`, all
normalizing call-by-value reductions of `t` have the same normal form and the same length. -/
theorem cbv_normalizing_eq_and_length_eq
    {R : Set (Rule L V)} (hna : IsNonAmbiguous R) {t u₁ u₂ : L.Term W} {m n : ℕ}
    (hm : RelatesInSteps (CBVStep R) t u₁ m) (hn : RelatesInSteps (CBVStep R) t u₂ n)
    (hu₁ : Normal (CBVStep R) u₁) (hu₂ : Normal (CBVStep R) u₂) :
    u₁ = u₂ ∧ m = n :=
  (cbvStepWith_subDiamond (fun _ hr ↦ rootSym_lhs_mem_definedSyms hr)
    hna).normalizing_eq_and_length_eq hm hn hu₁ hu₂

/-- Strong normalization of `C.fill t` implies strong normalization of `t`. -/
theorem sn_of_sn_fill {D : Set (Sym L)} {R : Set (Rule L V)} (C : Context L W) {t : L.Term W}
    (h : SN (CBVStepWith D R) (C.fill t)) : SN (CBVStepWith D R) t :=
  SN.onFun_of_image (f := C.fill) h |>.of_le fun _ _ hs ↦ hs.fill C

/-- **Context Normalizing Decomposition**: if `C.fill t` normalizes to `u` in `m` CBV steps under a
non-ambiguous TRS, then `t` normalizes to some normal form `s` in `m₁` steps and `C.fill s`
normalizes to `u` in `m₂` steps with `m₁ + m₂ = m`. -/
theorem cbv_context_decomp
    {D : Set (Sym L)} {R : Set (Rule L V)}
    (hroots : ∀ r ∈ R, ∃ s ∈ D, rootSym r.lhs = some s) (hna : IsNonAmbiguous R)
    (C : Context L W) {t u : L.Term W} {m : ℕ}
    (hm : RelatesInSteps (CBVStepWith D R) (C.fill t) u m)
    (hu : Normal (CBVStepWith D R) u) :
    ∃ (s : L.Term W) (m₁ m₂ : ℕ),
      Normal (CBVStepWith D R) s ∧
      RelatesInSteps (CBVStepWith D R) t s m₁ ∧
      RelatesInSteps (CBVStepWith D R) (C.fill s) u m₂ ∧
      m₁ + m₂ = m := by
  have hd := cbvStepWith_subDiamond (W := W) hroots hna
  have hsnt : SN (CBVStepWith D R) t := sn_of_sn_fill C (hd.sn_of_normalizing hm hu)
  rcases hsnt.normalizable with ⟨s, hts_rt, hsnorm⟩
  rcases hts_rt.relatesInSteps with ⟨m₁, hm₁⟩
  have hfill : RelatesInSteps (CBVStepWith D R) (C.fill t) (C.fill s) m₁ :=
    CBVStepWith.relatesInSteps_fill C hm₁
  rcases hd.le_and_suffix_of_normalizing hfill hm hu with ⟨hle, hm₂⟩
  exact ⟨s, m₁, m - m₁, hsnorm, hm₁, hm₂, by omega⟩

/-- Parallel step-counted reduction across all arguments of `.func f ts`. -/
theorem relatesInSteps_func_congr {D : Set (Sym L)} {R : Set (Rule L V)}
    {n : ℕ} (f : L.Functions n) {ts us : Fin n → L.Term W} {ms : Fin n → ℕ}
    (h : ∀ i : Fin n, RelatesInSteps (CBVStepWith D R) (ts i) (us i) (ms i)) :
    RelatesInSteps (CBVStepWith D R) (.func f ts) (.func f us) (∑ i, ms i) := by
  suffices ∀ k : ℕ, k ≤ n →
      RelatesInSteps (CBVStepWith D R) (.func f ts)
        (.func f (fun i : Fin n ↦ if (i : ℕ) < k then us i else ts i))
        (∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), ms i) by
    have hfull := this n (Nat.le_refl n)
    have hfun : (fun i : Fin n ↦ if (i : ℕ) < n then us i else ts i) = us := by
      ext i; simp [i.isLt]
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n) = Finset.univ := by
      ext i; simp
    rw [hfun, hfilt] at hfull
    exact hfull
  intro k hk
  induction k with
  | zero =>
    simp only [Nat.not_lt_zero, ↓reduceIte, Finset.filter_false, Finset.sum_empty]
    exact .refl _
  | succ k ih =>
    have hk' : k < n := hk
    let cur : Fin n → L.Term W := fun i ↦ if (i : ℕ) < k then us i else ts i
    have hprev := ih (Nat.le_of_lt hk')
    let Ck : Context L W := .step f ⟨k, hk'⟩ cur .hole
    have hcur_k : cur ⟨k, hk'⟩ = ts ⟨k, hk'⟩ := by simp [cur]
    have hstep_k : RelatesInSteps (CBVStepWith D R) (Ck.fill (ts ⟨k, hk'⟩))
        (Ck.fill (us ⟨k, hk'⟩)) (ms ⟨k, hk'⟩) :=
      CBVStepWith.relatesInSteps_fill Ck (h ⟨k, hk'⟩)
    have hfill_l : Ck.fill (ts ⟨k, hk'⟩) = .func f cur := by
      simp [Ck, ← hcur_k]
    have hfill_r : Ck.fill (us ⟨k, hk'⟩) =
        .func f (fun i : Fin n ↦ if (i : ℕ) < k + 1 then us i else ts i) := by
      simp only [Ck, Context.fill_step, Context.fill_hole, Term.func.injEq, heq_eq_eq, true_and]
      ext i
      by_cases hik : i = ⟨k, hk'⟩
      · subst hik; simp
      · have hne_val : (i : ℕ) ≠ k := fun hv ↦ hik (Fin.ext hv)
        have hiff : ((i : ℕ) < k + 1) ↔ ((i : ℕ) < k) := by omega
        simp [Function.update_of_ne hik, cur, hiff]
    rw [hfill_l, hfill_r] at hstep_k
    have hsum_eq :
        (∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), ms i) + ms ⟨k, hk'⟩ =
        ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k + 1), ms i := by
      have hset : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k + 1) =
          insert ⟨k, hk'⟩ (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hset, Finset.sum_insert (by simp), Nat.add_comm]
    rw [← hsum_eq]
    exact hprev.trans hstep_k

/-- Rewriting every occurrence of each variable `x` in `t` from `σ x` to `τ x` takes
`∑ x ∈ t.varFinset, varCount x t * m x` steps. -/
theorem relatesInSteps_subst_congr [DecidableEq V] {D : Set (Sym L)} {R : Set (Rule L V)}
    (t : L.Term V) {σ τ : V → L.Term W} {ms : V → ℕ}
    (h : ∀ x ∈ t.varFinset, RelatesInSteps (CBVStepWith D R) (σ x) (τ x) (ms x)) :
    RelatesInSteps (CBVStepWith D R) (t.subst σ) (t.subst τ)
      (∑ x ∈ t.varFinset, varCount x t * ms x) := by
  induction t with
  | var x =>
    simpa [Term.varFinset] using h x (by simp)
  | func f ts ih =>
    have hargs : ∀ i, RelatesInSteps (CBVStepWith D R) ((ts i).subst σ) ((ts i).subst τ)
        (∑ x ∈ (ts i).varFinset, varCount x (ts i) * ms x) :=
      fun i ↦ ih i fun x hx ↦ h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    have hcomb := relatesInSteps_func_congr f hargs
    have hsum : (∑ i, ∑ x ∈ (ts i).varFinset, varCount x (ts i) * ms x) =
        ∑ x ∈ (Term.func f ts).varFinset, varCount x (Term.func f ts) * ms x := by
      have hext : ∀ i, (∑ x ∈ (ts i).varFinset, varCount x (ts i) * ms x) =
          ∑ x ∈ (Term.func f ts).varFinset, varCount x (ts i) * ms x := by
        intro i
        refine Finset.sum_subset
          (fun x hx ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩) ?_
        intro x _ hnot
        rw [varCount_eq_zero_of_notMem_varFinset hnot, Nat.zero_mul]
      simp_rw [hext]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [varCount_func, Finset.sum_mul]
    rwa [hsum] at hcomb

/-- Context witness placing `σ x` inside `t.subst σ` whenever `x ∈ t.varFinset`. -/
theorem exists_context_subst_of_mem_varFinset [DecidableEq V] {t : L.Term V} {x : V}
    (hx : x ∈ t.varFinset) (σ : V → L.Term W) :
    ∃ C : Context L W, C.fill (σ x) = t.subst σ := by
  induction t with
  | var y =>
    simp only [Term.varFinset, Finset.mem_singleton] at hx
    subst hx
    exact ⟨.hole, by simp⟩
  | func f ts ih =>
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨i, hi⟩
    rcases ih i hi with ⟨C, hC⟩
    refine ⟨.step f i (fun j ↦ (ts j).subst σ) C, ?_⟩
    simp [Context.fill_step, hC]

/-- **Substitution Normalizing Decomposition**: if `t.subst σ` normalizes to `u` in `m` CBV steps
under a non-ambiguous TRS, then there exists a substitution `τ` normal on `t.varFinset` (and equal
to `σ` off `t.varFinset`) together with `m₁, m₂` (`m₁ + m₂ = m`) such that
`t.subst σ →^{m₁} t.subst τ →^{m₂} u`. -/
theorem cbv_subst_decomp [DecidableEq V]
    {D : Set (Sym L)} {R : Set (Rule L V)}
    (hroots : ∀ r ∈ R, ∃ s ∈ D, rootSym r.lhs = some s) (hna : IsNonAmbiguous R)
    (t : L.Term V) {σ : V → L.Term W} {u : L.Term W} {m : ℕ}
    (hm : RelatesInSteps (CBVStepWith D R) (t.subst σ) u m)
    (hu : Normal (CBVStepWith D R) u) :
    ∃ (τ : V → L.Term W) (ms : V → ℕ) (m₁ m₂ : ℕ),
      (∀ x ∈ t.varFinset, Normal (CBVStepWith D R) (τ x) ∧
        RelatesInSteps (CBVStepWith D R) (σ x) (τ x) (ms x)) ∧
      (∀ x ∉ t.varFinset, τ x = σ x) ∧
      m₁ = (∑ x ∈ t.varFinset, varCount x t * ms x) ∧
      RelatesInSteps (CBVStepWith D R) (t.subst σ) (t.subst τ) m₁ ∧
      RelatesInSteps (CBVStepWith D R) (t.subst τ) u m₂ ∧
      m₁ + m₂ = m := by
  have hd := cbvStepWith_subDiamond (W := W) hroots hna
  have hex : ∀ x : V, ∃ (y : L.Term W) (k : ℕ),
      (x ∈ t.varFinset → Normal (CBVStepWith D R) y ∧
        RelatesInSteps (CBVStepWith D R) (σ x) y k) ∧
      (x ∉ t.varFinset → y = σ x ∧ k = 0) := by
    intro x
    by_cases hx : x ∈ t.varFinset
    · rcases exists_context_subst_of_mem_varFinset hx σ with ⟨C, hC⟩
      have hsn_x : SN (CBVStepWith D R) (σ x) :=
        sn_of_sn_fill C (hd.sn_of_normalizing (hC.symm ▸ hm) hu)
      rcases hsn_x.normalizable with ⟨y, hy_rt, hynorm⟩
      rcases hy_rt.relatesInSteps with ⟨k, hk⟩
      exact ⟨y, k, fun _ ↦ ⟨hynorm, hk⟩, fun hnot ↦ (hnot hx).elim⟩
    · exact ⟨σ x, 0, fun hmem ↦ (hx hmem).elim, fun _ ↦ ⟨rfl, rfl⟩⟩
  choose τ ms hspec using hex
  let m₁ := ∑ x ∈ t.varFinset, varCount x t * ms x
  have hm₁ : RelatesInSteps (CBVStepWith D R) (t.subst σ) (t.subst τ) m₁ :=
    relatesInSteps_subst_congr t fun x hx ↦ ((hspec x).1 hx).2
  rcases hd.le_and_suffix_of_normalizing hm₁ hm hu with ⟨hle, hm₂⟩
  exact ⟨τ, ms, m₁, m - m₁, fun x hx ↦ (hspec x).1 hx, fun x hx ↦ ((hspec x).2 hx).1,
    rfl, hm₁, hm₂, by omega⟩

end NonAmbiguous

/-! ### Weak-CBV to strong-guarded normalization (Gramlich's theorem) -/

section Gramlich

variable {L : Language} {V W : Type*}

/-- Coordinate projection from tuple accessibility under single-coordinate steps. -/
private theorem acc_coord_of_acc_fin_pi {α : Type*} {rel : α → α → Prop} {n : ℕ}
    {ts : Fin n → α}
    (h : Acc (fun ys xs : Fin n → α ↦ ∃ i : Fin n, rel (ys i) (xs i) ∧ ∀ j ≠ i, ys j = xs j) ts)
    (i : Fin n) : Acc rel (ts i) := by
  generalize hti : ts i = a
  induction h generalizing a with
  | intro xs _ ih =>
    subst hti
    exact Acc.intro (xs i) fun y hy ↦
      ih (Function.update xs i y)
        ⟨i, by simpa using hy, fun j hj ↦ Function.update_of_ne hj y xs⟩
        y (Function.update_self i y xs)

/-- Product accessibility across `Fin n`-tuples under single-coordinate reductions. -/
private theorem acc_fin_pi {α : Type*} {rel : α → α → Prop} {n : ℕ}
    {ts : Fin n → α} (h : ∀ i : Fin n, Acc rel (ts i)) :
    Acc (fun ys xs : Fin n → α ↦ ∃ i : Fin n, rel (ys i) (xs i) ∧ ∀ j ≠ i, ys j = xs j) ts := by
  induction n with
  | zero =>
    refine Acc.intro ts fun ys hys ↦ ?_
    rcases hys with ⟨i, _⟩
    exact Fin.elim0 i
  | succ k ih =>
    suffices ∀ (a0 : α), Acc rel a0 → ∀ (tl : Fin k → α),
        Acc (fun ys xs : Fin k → α ↦
          ∃ i : Fin k, rel (ys i) (xs i) ∧ ∀ j ≠ i, ys j = xs j) tl →
        ∀ (xs : Fin (k + 1) → α), xs 0 = a0 → Fin.tail xs = tl →
          Acc (fun ys zs : Fin (k + 1) → α ↦
            ∃ i : Fin (k + 1), rel (ys i) (zs i) ∧ ∀ j ≠ i, ys j = zs j) xs from
      this (ts 0) (h 0) (Fin.tail ts) (ih fun i ↦ h i.succ) ts rfl rfl
    intro a0 h0
    induction h0 with
    | intro a0 _ iha0 =>
      intro tl htail
      induction htail with
      | intro tl htl ihtl =>
        intro xs hxs0 hxst
        refine Acc.intro xs fun ys ⟨i, hrel, hother⟩ ↦ ?_
        refine Fin.cases (motive := fun i ↦
            rel (ys i) (xs i) → (∀ j ≠ i, ys j = xs j) → _) ?_ ?_ i hrel hother
        · intro hrel0 hother0
          rw [hxs0] at hrel0
          have htl_eq : Fin.tail ys = tl := by
            rw [← hxst]
            ext j
            exact hother0 j.succ (Fin.succ_ne_zero j)
          exact iha0 (ys 0) hrel0 tl (Acc.intro tl htl) ys rfl htl_eq
        · intro j hrelj hotherj
          have h0_eq : ys 0 = a0 := by
            rw [← hxs0]
            exact hotherj 0 (Fin.succ_ne_zero j).symm
          have hstep_tl : ∃ idx : Fin k, rel (Fin.tail ys idx) (tl idx) ∧
              ∀ j' ≠ idx, Fin.tail ys j' = tl j' := by
            rw [← hxst]
            exact ⟨j, hrelj, fun j' hj' ↦ hotherj j'.succ (Fin.succ_inj.ne.mpr hj')⟩
          exact ihtl (Fin.tail ys) hstep_tl ys h0_eq rfl

/-- If `.func f ts` is strongly normalizing under `GuardedStepWith D R`, so is each argument
`ts i`. -/
theorem sn_arg_of_sn_func_guardedStepWith {D : Set (Sym L)} {R : Set (Rule L V)}
    {n : ℕ} {f : L.Functions n} {ts : Fin n → L.Term W}
    (h : SN (GuardedStepWith D R) (.func f ts)) (i : Fin n) :
    SN (GuardedStepWith D R) (ts i) := by
  let C : Context L W := .step f i ts .hole
  have hfill : C.fill (ts i) = .func f ts := by simp [C]
  exact SN.onFun_of_image (f := C.fill) (hfill.symm ▸ h) |>.of_le fun _ _ hs ↦ hs.fill C

/-- Constructor preservation of strong normalization under `GuardedStepWith D R`. -/
theorem sn_func_of_notMem_defined_guardedStepWith {D : Set (Sym L)} {R : Set (Rule L V)}
    (hroots : ∀ r ∈ R, ∃ s ∈ D, rootSym r.lhs = some s)
    {n : ℕ} {c : L.Functions n} (hc : ⟨n, c⟩ ∉ D) {ts : Fin n → L.Term W}
    (hts : ∀ i : Fin n, SN (GuardedStepWith D R) (ts i)) :
    SN (GuardedStepWith D R) (.func c ts) := by
  have hpi := acc_fin_pi (rel := fun b a ↦ GuardedStepWith D R a b) hts
  clear hts
  induction hpi with
  | intro ts _ ih =>
    refine SN.intro fun u hu ↦ ?_
    generalize hEq : Term.func c ts = t0 at hu
    cases hu with
    | @root r hr σ _ =>
      rcases hroots r hr with ⟨⟨m, g⟩, hgD, hroot⟩
      rcases (not_isVar_iff_exists_func r.lhs).mp r.lhs_not_isVar with ⟨k, f, ls, hlhs⟩
      rw [hlhs] at hEq hroot
      simp only [Term.subst, Term.func.injEq] at hEq
      rcases hEq with ⟨rfl, hcf, _⟩
      cases hcf
      simp only [rootSym_func, Option.some.injEq] at hroot
      cases hroot
      exact (hc hgD).elim
    | @cong _ f' i ts' t' hstep =>
      simp only [Term.func.injEq] at hEq
      rcases hEq with ⟨rfl, hcf, htseq⟩
      cases hcf
      cases htseq
      exact ih (Function.update ts i t')
        ⟨i, by simpa using hstep, fun j hj ↦ Function.update_of_ne hj t' ts⟩

private theorem subtermAt_append_singleton {t : L.Term V} {q : List ℕ}
    {k : ℕ} {g : L.Functions k} {us : Fin k → L.Term V}
    (hq : subtermAt t q = some (.func g us)) (j : Fin k) :
    subtermAt t (q ++ [(j : ℕ)]) = some (us j) := by
  induction q generalizing t with
  | nil =>
    simp only [subtermAt_nil, Option.some.injEq] at hq
    rw [hq, List.nil_append, subtermAt_func_cons]
    simp [j.isLt]
  | cons a q ih =>
    cases t with
    | var _ => simp at hq
    | func f ts =>
      simp only [subtermAt_func_cons, List.cons_append] at hq ⊢
      split at hq
      · next ha => simp [ha, ih hq]
      · simp at hq

/-- In a non-ambiguous TRS whose closed CBV normal forms are ground values in `IsValue D`, if a
closed instance `r.lhs.subst σ` (`r ∈ R`) is CBV-normalizable, then every proper argument of
`r.lhs` is an open constructor pattern (`IsConstructorPattern D`). -/
theorem lhs_args_isConstructorPattern_of_normalizable
    {D : Set (Sym L)} {R : Set (Rule L V)}
    (hroots : ∀ r ∈ R, ∃ s ∈ D, rootSym r.lhs = some s) (hna : IsNonAmbiguous R)
    (hcd : ∀ u : L.Term W, TermVars u = ∅ → Normal (CBVStepWith D R) u → IsValue D u)
    {r : Rule L V} (hr : r ∈ R) {n : ℕ} {f : L.Functions n} {ls : Fin n → L.Term V}
    (hlhs : r.lhs = .func f ls) {σ : V → L.Term W}
    (hclosed : TermVars (r.lhs.subst σ) = ∅) {w : L.Term W} {m : ℕ}
    (hm : RelatesInSteps (CBVStepWith D R) (r.lhs.subst σ) w m)
    (hw : Normal (CBVStepWith D R) w) (i : Fin n) :
    IsConstructorPattern D (ls i) := by
  classical
  suffices ∀ (u : L.Term V) (q : List ℕ),
      subtermAt (ls i) q = some u → IsConstructorPattern D u from
    this (ls i) [] (by simp)
  intro u q hq
  induction u generalizing q with
  | var _ => simp
  | @func k g us ihu =>
    have hchildren : ∀ j : Fin k, IsConstructorPattern D (us j) := fun j ↦
      ihu j (q ++ [(j : ℕ)]) (subtermAt_append_singleton hq j)
    rw [isConstructorPattern_func_iff]
    refine ⟨fun hgD ↦ ?_, hchildren⟩
    have hp_lhs : subtermAt r.lhs ((i : ℕ) :: q) = some (.func g us) := by
      rw [hlhs, subtermAt_func_cons]
      simp [i.isLt, hq]
    have hp_subst : subtermAt (r.lhs.subst σ) ((i : ℕ) :: q) = some ((Term.func g us).subst σ) :=
      subtermAt_subst_of_not_isVar hp_lhs (not_isVar_func g us) σ
    let C := contextAt (r.lhs.subst σ) ((i : ℕ) :: q)
    have hC : C.fill ((Term.func g us).subst σ) = r.lhs.subst σ :=
      contextAt_fill_subterm hp_subst
    have hg_closed : TermVars ((Term.func g us).subst σ) = ∅ :=
      termVars_eq_empty_of_fill (hC.symm ▸ hclosed)
    rcases cbv_context_decomp hroots hna C (hC ▸ hm) hw with ⟨su, _, _, hsu_norm, hsu_steps, _, _⟩
    rcases cbv_subst_decomp hroots hna (.func g us) hsu_steps hsu_norm with
      ⟨τ, _, _, _, hτ_norm, _, _, _, _, _⟩
    have hτ_closed : ∀ x ∈ TermVars (Term.func g us), TermVars (τ x) = ∅ := fun x hx ↦
      CBVStepWith.termVars_eq_empty_of_relatesInSteps
        (hτ_norm x (mem_termVars_iff_mem_varFinset.mp hx)).2
        (termVars_subst_eq_empty_iff.mp hg_closed x hx)
    have hval_args : ∀ j : Fin k, IsValue D ((us j).subst τ) := fun j ↦
      (hchildren j).isValue_subst fun x hx ↦
        hcd (τ x) (hτ_closed x ((mem_termVars_func g us).mpr ⟨j, hx⟩))
          (hτ_norm x (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
            mem_termVars_iff_mem_varFinset.mp hx⟩)).1
    have hnot_norm : ¬ Normal (CBVStepWith D R) ((Term.func g us).subst τ) := by
      intro hnorm_g
      have hgτ_closed : TermVars ((Term.func g us).subst τ) = ∅ :=
        termVars_subst_eq_empty_iff.mpr hτ_closed
      have hv_g := hcd _ hgτ_closed hnorm_g
      simp only [Term.subst, isValue_func_iff] at hv_g
      exact hv_g.1 hgD
    rw [Normal, Reducible, Classical.not_not] at hnot_norm
    rcases hnot_norm with ⟨v', hv'_step⟩
    generalize hEq_g : (Term.func g us).subst τ = tg at hv'_step
    cases hv'_step with
    | @root r₂ hr₂ σ₂ _ =>
      have hcontra := hna.eq_and_nil_of_subst_eq hr hr₂ hp_lhs (not_isVar_func g us) τ σ₂ hEq_g
      exact List.cons_ne_nil _ _ hcontra.2
    | @cong _ _ j ts' _ harg_step =>
      simp only [Term.subst, Term.func.injEq] at hEq_g
      rcases hEq_g with ⟨rfl, _, htseq⟩
      cases htseq
      exact (hval_args j).normal_cbvStepWith hroots ⟨_, harg_step⟩

/-- Every `GuardedStepWith D R` step from a closed CBV-normalizable term preserves CBV
normalizability and its unique CBV normal form. -/
theorem guardedStepWith_preserves_normalizing
    {D : Set (Sym L)} {R : Set (Rule L V)}
    (hroots : ∀ r ∈ R, ∃ s ∈ D, rootSym r.lhs = some s) (hna : IsNonAmbiguous R)
    (hcd : ∀ u : L.Term W, TermVars u = ∅ → Normal (CBVStepWith D R) u → IsValue D u)
    {s t w : L.Term W} {m : ℕ}
    (hs : TermVars s = ∅)
    (hm : RelatesInSteps (CBVStepWith D R) s w m) (hw : Normal (CBVStepWith D R) w)
    (hstep : GuardedStepWith D R s t) :
    ∃ m' : ℕ, RelatesInSteps (CBVStepWith D R) t w m' := by
  classical
  have hd := cbvStepWith_subDiamond (W := W) hroots hna
  rcases guardedStepWith_iff_exists_context.mp hstep with ⟨C, r, τ, hr, _, rfl, rfl⟩
  have hlhs_closed : TermVars (r.lhs.subst τ) = ∅ := termVars_eq_empty_of_fill hs
  rcases cbv_context_decomp hroots hna C hm hw with ⟨w₀, _, m₂, hw₀, hlhs_w₀, hCw₀, _⟩
  rcases cbv_subst_decomp hroots hna r.lhs hlhs_w₀ hw₀ with
    ⟨τ_n, ms, _, _, hτn_spec, _, _, _, hlhs_τn_w₀, _⟩
  have hval_τn : ∀ x ∈ TermVars r.lhs, IsValue D (τ_n x) := fun x hx ↦
    hcd (τ_n x)
      (CBVStepWith.termVars_eq_empty_of_relatesInSteps
        (hτn_spec x (mem_termVars_iff_mem_varFinset.mp hx)).2
        (termVars_subst_eq_empty_iff.mp hlhs_closed x hx))
      (hτn_spec x (mem_termVars_iff_mem_varFinset.mp hx)).1
  have hroot_cbv : CBVStepWith D R (r.lhs.subst τ_n) (r.rhs.subst τ_n) :=
    .root hr hval_τn
  rcases hd.step_normalizing hlhs_τn_w₀ hw₀ hroot_cbv with ⟨_, hrhs_τn_w₀⟩
  have hrhs_red : RelatesInSteps (CBVStepWith D R) (r.rhs.subst τ) (r.rhs.subst τ_n)
      (∑ x ∈ r.rhs.varFinset, varCount x r.rhs * ms x) :=
    relatesInSteps_subst_congr r.rhs fun x hx ↦
      (hτn_spec x (mem_termVars_iff_mem_varFinset.mp
        (r.vars_subset (mem_termVars_iff_mem_varFinset.mpr hx)))).2
  have hrhs_w₀ := hrhs_red.trans hrhs_τn_w₀
  exact ⟨_, (CBVStepWith.relatesInSteps_fill C hrhs_w₀).trans hCw₀⟩

/-- Extracting `SN (GuardedStepWith D R) (τ x)` from an open constructor pattern `p` whose
instantiation `p.subst τ` is `SN`. -/
private theorem sn_subst_of_isConstructorPattern {D : Set (Sym L)} {R : Set (Rule L V)}
    {p : L.Term V} (hp : IsConstructorPattern D p) {τ : V → L.Term W}
    (hsn : SN (GuardedStepWith D R) (p.subst τ)) {x : V} (hx : x ∈ TermVars p) :
    SN (GuardedStepWith D R) (τ x) := by
  induction p with
  | var y =>
    rw [mem_termVars_var] at hx
    subst hx
    exact hsn
  | func c ps ih =>
    rw [isConstructorPattern_func_iff] at hp
    rcases (mem_termVars_func c ps).mp hx with ⟨i, hi⟩
    exact ih i (hp.2 i) (sn_arg_of_sn_func_guardedStepWith hsn i) hi

/-- **Gramlich's Weak-to-Strong Normalization Theorem**: in a non-ambiguous TRS `R` whose closed
CBV normal forms are ground constructor values (`IsValue D`), every closed CBV-normalizable term
`t` is strongly normalizing with respect to `GuardedStepWith D R`. -/
theorem sn_guardedStepWith_of_cbvNormalizable
    {D : Set (Sym L)} {R : Set (Rule L V)}
    (hroots : ∀ r ∈ R, ∃ s ∈ D, rootSym r.lhs = some s) (hna : IsNonAmbiguous R)
    (hcd : ∀ u : L.Term W, TermVars u = ∅ → Normal (CBVStepWith D R) u → IsValue D u)
    {t w : L.Term W} {m : ℕ}
    (ht : TermVars t = ∅)
    (hm : RelatesInSteps (CBVStepWith D R) t w m) (hw : Normal (CBVStepWith D R) w) :
    SN (GuardedStepWith D R) t := by
  classical
  have hd := cbvStepWith_subDiamond (W := W) hroots hna
  -- Computability lemma for defined-symbol applications by strong induction on root CBV cost
  have hdef : ∀ (Wcost : ℕ) {n : ℕ} (g : L.Functions n) (ts : Fin n → L.Term W)
      (vs : Fin n → L.Term W) (u₀ : L.Term W),
      (∀ i : Fin n, TermVars (ts i) = ∅) →
      (∀ i : Fin n, Normal (CBVStepWith D R) (vs i) ∧
        ∃ mi, RelatesInSteps (CBVStepWith D R) (ts i) (vs i) mi) →
      (∀ i : Fin n, SN (GuardedStepWith D R) (ts i)) →
      RelatesInSteps (CBVStepWith D R) (.func g vs) u₀ Wcost →
      Normal (CBVStepWith D R) u₀ →
      SN (GuardedStepWith D R) (.func g ts) := by
    intro Wcost
    induction Wcost using Nat.strong_induction_on with
    | ind Wcost ihW =>
      intro n g ts vs u₀ hts_closed hvs hsn_ts hWcost hu₀
      have hpi := acc_fin_pi (rel := fun b a ↦ GuardedStepWith D R a b) hsn_ts
      clear hsn_ts
      induction hpi with
      | intro ts hacc_ts ihts =>
        refine SN.intro fun u' hu' ↦ ?_
        choose m_ts hm_ts using fun i ↦ (hvs i).2
        have htot_g : RelatesInSteps (CBVStepWith D R) (.func g ts) u₀
            ((∑ i, m_ts i) + Wcost) :=
          (relatesInSteps_func_congr g hm_ts).trans hWcost
        have hsn_cur : ∀ i : Fin n, SN (GuardedStepWith D R) (ts i) :=
          acc_coord_of_acc_fin_pi (Acc.intro ts hacc_ts)
        generalize hEq_g : Term.func g ts = tg at hu'
        cases hu' with
        | @cong _ g' i ts' t' hstep_i =>
          simp only [Term.func.injEq] at hEq_g
          rcases hEq_g with ⟨rfl, hgg, htseq⟩
          cases hgg
          cases htseq
          rcases (hvs i).2 with ⟨mi, hmi⟩
          rcases guardedStepWith_preserves_normalizing hroots hna hcd (hts_closed i)
              hmi (hvs i).1 hstep_i with
            ⟨mi', hmi'⟩
          refine ihts (Function.update ts i t')
            ⟨i, by simpa using hstep_i, fun j hj ↦ Function.update_of_ne hj t' ts⟩ ?_ ?_
          · intro j
            by_cases hj : j = i
            · subst hj
              rw [Function.update_self]
              exact Set.eq_empty_of_subset hstep_i.termVars_subset (hts_closed j)
            · rw [Function.update_of_ne hj]
              exact hts_closed j
          · intro j
            by_cases hj : j = i
            · subst hj
              rw [Function.update_self]
              exact ⟨(hvs j).1, mi', hmi'⟩
            · rw [Function.update_of_ne hj]
              exact hvs j
        | @root r hr τ _ =>
          rcases (not_isVar_iff_exists_func r.lhs).mp r.lhs_not_isVar with ⟨k, f, ls, hlhs⟩
          have hfunc : Term.func g ts = (Term.func f ls).subst τ := by
            rw [← hlhs, hEq_g]
          simp only [Term.subst, Term.func.injEq] at hfunc
          rcases hfunc with ⟨rfl, hgf, hts_heq⟩
          cases hgf
          have hts_eq : ts = fun i ↦ (ls i).subst τ := eq_of_heq hts_heq
          have htot_lhs : RelatesInSteps (CBVStepWith D R) (r.lhs.subst τ) u₀
              ((∑ i, m_ts i) + Wcost) := by
            rwa [← hEq_g]
          have hlhs_closed : TermVars (r.lhs.subst τ) = ∅ := by
            rw [← hEq_g, termVars_func, Set.iUnion_eq_empty]
            exact hts_closed
          have hpats : ∀ i : Fin n, IsConstructorPattern D (ls i) :=
            lhs_args_isConstructorPattern_of_normalizable hroots hna hcd hr hlhs hlhs_closed
              htot_lhs hu₀
          have hsn_τ : ∀ x ∈ TermVars r.lhs, SN (GuardedStepWith D R) (τ x) := by
            intro x hx
            rw [hlhs, mem_termVars_func] at hx
            rcases hx with ⟨i, hxi⟩
            have hsn_i : SN (GuardedStepWith D R) ((ls i).subst τ) := by
              rw [← congrFun hts_eq i]
              exact hsn_cur i
            exact sn_subst_of_isConstructorPattern (hpats i) hsn_i hxi
          rcases cbv_subst_decomp hroots hna r.lhs htot_lhs hu₀ with
            ⟨τ_n, ms_τ, _, _, hτn_spec, _, _, _, _, _⟩
          have hval_τn : ∀ x ∈ TermVars r.lhs, IsValue D (τ_n x) := fun x hx ↦
            hcd (τ_n x)
              (CBVStepWith.termVars_eq_empty_of_relatesInSteps
                (hτn_spec x (mem_termVars_iff_mem_varFinset.mp hx)).2
                (termVars_subst_eq_empty_iff.mp hlhs_closed x hx))
              (hτn_spec x (mem_termVars_iff_mem_varFinset.mp hx)).1
          have hvs_eq : (fun i : Fin n ↦ (ls i).subst τ_n) = vs := by
            ext i
            have hred_i : RelatesInSteps (CBVStepWith D R) ((ls i).subst τ) ((ls i).subst τ_n)
                (∑ x ∈ (ls i).varFinset, varCount x (ls i) * ms_τ x) :=
              relatesInSteps_subst_congr (ls i) fun x hx ↦
                (hτn_spec x (mem_termVars_iff_mem_varFinset.mp
                  (by rw [hlhs, mem_termVars_func]; exact ⟨i,
                    mem_termVars_iff_mem_varFinset.mpr hx⟩))).2
            have hnorm_i : Normal (CBVStepWith D R) ((ls i).subst τ_n) :=
              ((hpats i).isValue_subst fun x hx ↦
                hval_τn x (by rw [hlhs, mem_termVars_func]; exact ⟨i,
                  hx⟩)).normal_cbvStepWith hroots
            have hts_red_i : RelatesInSteps (CBVStepWith D R) ((ls i).subst τ) (vs i) (m_ts i) := by
              rw [← congrFun hts_eq i]
              exact hm_ts i
            exact (hd.normalizing_eq_and_length_eq hred_i hts_red_i hnorm_i (hvs i).1).1
          have hlhs_τn_eq : r.lhs.subst τ_n = .func g vs := by
            rw [hlhs, Term.subst, hvs_eq]
          have hroot_step : CBVStepWith D R (.func g vs) (r.rhs.subst τ_n) := by
            rw [← hlhs_τn_eq]
            exact .root hr hval_τn
          rcases hd.step_normalizing hWcost hu₀ hroot_step with ⟨hWpos, hrhs_τn_u₀⟩
          -- Prove `SN (GuardedStepWith D R) (sub.subst τ)` for every subterm `sub` of `r.rhs`
          have hsub_sn : ∀ (sub : L.Term V) (Csub : Context L V),
              Csub.fill sub = r.rhs → SN (GuardedStepWith D R) (sub.subst τ) := by
            intro sub
            induction sub with
            | var x =>
              intro Csub hCsub
              exact hsn_τ x (r.vars_subset (hCsub ▸ termVars_subset_fill Csub (.var x) (by simp)))
            | @func m' hsym us ihsub =>
              intro Csub hCsub
              have hargs_sn : ∀ j : Fin m', SN (GuardedStepWith D R) ((us j).subst τ) := fun j ↦
                ihsub j (Csub.comp (.step hsym j us .hole))
                  (by rw [Context.fill_comp]; simpa [Context.fill_step] using hCsub)
              by_cases hmemD : (⟨m', hsym⟩ : Sym L) ∈ D
              · have hctx_τn : ((Csub.subst τ_n).fill ((Term.func hsym us).subst τ_n)) =
                    r.rhs.subst τ_n := by
                  rw [← Context.subst_fill, hCsub]
                rcases cbv_context_decomp hroots hna (Csub.subst τ_n)
                    (hctx_τn ▸ hrhs_τn_u₀) hu₀ with
                  ⟨uh, mh, _, huh_norm, hsub_uh, _, hmh_le⟩
                have hvars_func : TermVars (Term.func hsym us) ⊆ TermVars r.lhs := fun z hz ↦
                  r.vars_subset (hCsub ▸ termVars_subset_fill Csub (.func hsym us) hz)
                -- Decompose each argument `(us j).subst τ_n` to its normal form `wj`
                have harg_nf : ∀ j : Fin m', ∃ (wj : L.Term W) (kj : ℕ) (lj : ℕ),
                    Normal (CBVStepWith D R) wj ∧
                    RelatesInSteps (CBVStepWith D R) ((us j).subst τ_n) wj kj ∧
                    RelatesInSteps (CBVStepWith D R) ((us j).subst τ) wj lj := by
                  intro j
                  let Cj : Context L W := .step hsym j (fun j' ↦ (us j').subst τ_n) .hole
                  have hCj : Cj.fill ((us j).subst τ_n) = (Term.func hsym us).subst τ_n := by
                    simp [Cj]
                  rcases cbv_context_decomp hroots hna Cj (hCj ▸ hsub_uh) huh_norm with
                    ⟨wj, kj, _, hwj_norm, hus_wj, _, _⟩
                  have hus_red : RelatesInSteps (CBVStepWith D R)
                      ((us j).subst τ) ((us j).subst τ_n)
                      (∑ x ∈ (us j).varFinset, varCount x (us j) * ms_τ x) :=
                    relatesInSteps_subst_congr (us j) fun x hx ↦
                      (hτn_spec x (mem_termVars_iff_mem_varFinset.mp
                        (hvars_func ((mem_termVars_func hsym us).mpr
                          ⟨j, mem_termVars_iff_mem_varFinset.mpr hx⟩)))).2
                  exact ⟨wj, kj, _, hwj_norm, hus_wj, hus_red.trans hus_wj⟩
                choose ws ks ls_tot hws_spec using harg_nf
                have hfunc_ws : RelatesInSteps (CBVStepWith D R)
                    ((Term.func hsym us).subst τ_n) (.func hsym ws) (∑ j, ks j) :=
                  relatesInSteps_func_congr hsym fun j ↦ (hws_spec j).2.1
                rcases hd.le_and_suffix_of_normalizing hfunc_ws hsub_uh huh_norm with
                  ⟨hks_le, hws_uh⟩
                have hargs_closed : ∀ j : Fin m', TermVars ((us j).subst τ) = ∅ := fun j ↦
                  termVars_subst_eq_empty_iff.mpr fun x hx ↦
                    termVars_subst_eq_empty_iff.mp hlhs_closed x
                      (hvars_func ((mem_termVars_func hsym us).mpr ⟨j, hx⟩))
                exact ihW (mh - ∑ j, ks j) (by omega) hsym (fun j ↦ (us j).subst τ) ws uh
                  hargs_closed (fun j ↦ ⟨(hws_spec j).1, ls_tot j, (hws_spec j).2.2⟩)
                  hargs_sn hws_uh huh_norm
              · exact sn_func_of_notMem_defined_guardedStepWith hroots hmemD hargs_sn
          exact hsub_sn r.rhs .hole (by simp)
  -- Top-level structural induction on `t`
  have hmain : ∀ (s : L.Term W),
      TermVars s = ∅ →
      (∃ (u : L.Term W) (k : ℕ), RelatesInSteps (CBVStepWith D R) s u k ∧
        Normal (CBVStepWith D R) u) →
      SN (GuardedStepWith D R) s := by
    intro s
    induction s with
    | var x =>
      intro hs_closed _
      simp [TermVars] at hs_closed
    | @func n f ts iht =>
      rintro hs_closed ⟨u, k, hk, hu⟩
      have hts_closed : ∀ i : Fin n, TermVars (ts i) = ∅ := by
        simpa [termVars_func, Set.iUnion_eq_empty] using hs_closed
      have harg_norm : ∀ i : Fin n, ∃ (vi : L.Term W) (mi : ℕ),
          Normal (CBVStepWith D R) vi ∧
          RelatesInSteps (CBVStepWith D R) (ts i) vi mi := by
        intro i
        let Ci : Context L W := .step f i ts .hole
        have hCi : Ci.fill (ts i) = .func f ts := by simp [Ci]
        rcases cbv_context_decomp hroots hna Ci (hCi ▸ hk) hu with
          ⟨vi, mi, _, hvi_norm, htsi_vi, _, _⟩
        exact ⟨vi, mi, hvi_norm, htsi_vi⟩
      choose vs ms hvs_spec using harg_norm
      have hsn_args : ∀ i : Fin n, SN (GuardedStepWith D R) (ts i) := fun i ↦
        iht i (hts_closed i) ⟨vs i, ms i, (hvs_spec i).2, (hvs_spec i).1⟩
      by_cases hfD : (⟨n, f⟩ : Sym L) ∈ D
      · have hto_vs : RelatesInSteps (CBVStepWith D R) (.func f ts) (.func f vs) (∑ i, ms i) :=
          relatesInSteps_func_congr f fun i ↦ (hvs_spec i).2
        rcases hd.le_and_suffix_of_normalizing hto_vs hk hu with ⟨_, hvs_u⟩
        exact hdef _ f ts vs u hts_closed
          (fun i ↦ ⟨(hvs_spec i).1, ms i, (hvs_spec i).2⟩) hsn_args hvs_u hu
      · exact sn_func_of_notMem_defined_guardedStepWith hroots hfD hsn_args
  exact hmain t ht ⟨w, m, hm, hw⟩

end Gramlich

-- Non-vacuity witness: concrete non-ambiguous TRS `id(x) → x` over constructors `c0`, `s`
-- on an inhabited variable type `Unit`, reducing closed `id(s(c0)) → s(c0)` in 1 CBV step
-- and strongly normalizing under `GuardedStep`
example :
    let L : Language :=
      { Functions := fun n ↦ match n with | 0 => Unit | 1 => Bool | _ => Empty
        Relations := fun _ ↦ Empty }
    ∃ (R : Set (Rule L (Fin 2))) (t u : L.Term Unit),
      R.Nonempty ∧ IsNonAmbiguous R ∧
      TermVars t = ∅ ∧
      (∀ w : L.Term Unit, TermVars w = ∅ → Normal (CBVStep R) w → IsValue (definedSyms R) w) ∧
      RelatesInSteps (CBVStep R) t u 1 ∧ Normal (CBVStep R) u ∧
      SN (GuardedStep R) t := by
  intro L
  let c0 : L.Term Unit := .func (l := 0) () Fin.elim0
  let sSym : L.Functions 1 := false
  let idSym : L.Functions 1 := true
  let rId : Rule L (Fin 2) :=
    { lhs := .func idSym (fun _ ↦ .var 0)
      rhs := .var 0
      lhs_not_isVar := not_isVar_func _ _
      vars_subset := by intro x hx; rw [mem_termVars_var] at hx; subst hx; simp }
  let R : Set (Rule L (Fin 2)) := {rId}
  have hna : IsNonAmbiguous R := by
    intro r₁ r₂ hr₁ hr₂ p u hp hnv _ _ _
    rw [Set.mem_singleton_iff] at hr₁ hr₂; subst hr₁; subst hr₂
    refine ⟨rfl, ?_⟩
    cases p with
    | nil => rfl
    | cons i q =>
      simp only [rId, subtermAt_func_cons] at hp
      split at hp
      · cases q with
        | nil =>
          simp only [subtermAt_nil, Option.some.injEq] at hp
          exact (hnv (hp ▸ isVar_var 0)).elim
        | cons _ _ => simp at hp
      · simp at hp
  have hdef : definedSyms R = {⟨1, idSym⟩} := by ext sym; simp [definedSyms, R, rId, eq_comm]
  have hcd : ∀ w : L.Term Unit, TermVars w = ∅ → Normal (CBVStep R) w →
      IsValue (definedSyms R) w := by
    intro w hclosed hw
    induction w with
    | var x => simp [TermVars] at hclosed
    | @func n f ts ih =>
      have hts_closed : ∀ i : Fin n, TermVars (ts i) = ∅ := by
        simpa [termVars_func, Set.iUnion_eq_empty] using hclosed
      rcases n with _ | _ | n
      · exact (isValue_func_iff).mpr ⟨by rw [hdef]; simp, fun i ↦ Fin.elim0 i⟩
      · cases f with
        | false =>
          refine (isValue_func_iff).mpr ⟨by rw [hdef]; simp [idSym], fun i ↦ ih i (hts_closed i) ?_⟩
          rintro ⟨t', ht'⟩
          exact hw ⟨_, .cong false i ts ht'⟩
        | true =>
          have hv0 : IsValue (definedSyms R) (ts 0) :=
            ih 0 (hts_closed 0) fun ⟨t', ht'⟩ ↦ hw ⟨_, .cong true 0 ts ht'⟩
          have hstep : CBVStep R (.func true ts) (ts 0) := by
            have hlhs : rId.lhs.subst (fun _ : Fin 2 ↦ ts 0) = .func true ts := by
              simp only [rId, idSym, Term.subst, Term.func.injEq, heq_eq_eq, true_and]
              ext i
              rcases i with ⟨_ | n, hi⟩
              · rfl
              · omega
            rw [← hlhs]
            exact .root (by simp [R]) fun _ _ ↦ hv0
          exact (hw ⟨_, hstep⟩).elim
      · exact Empty.elim f
  let u : L.Term Unit := .func sSym (fun _ ↦ c0)
  let t : L.Term Unit := .func idSym (fun _ ↦ u)
  have hu_val : IsValue (definedSyms R) u := (isValue_func_iff).mpr
    ⟨by rw [hdef]; simp [sSym, idSym], fun _ ↦ (isValue_func_iff).mpr
      ⟨by rw [hdef]; simp, fun j ↦ Fin.elim0 j⟩⟩
  have ht_closed : TermVars t = ∅ := by
    simp [t, termVars_func, hu_val.termVars_eq_empty]
  have hu_norm : Normal (CBVStep R) u :=
    hu_val.normal_cbvStepWith fun _ hr ↦ rootSym_lhs_mem_definedSyms hr
  have hsteps_tu : RelatesInSteps (CBVStep R) t u 1 :=
    .single (.root (r := rId) (σ := fun _ : Fin 2 ↦ u) (by simp [R]) fun _ _ ↦ hu_val)
  have hsn : SN (GuardedStep R) t :=
    sn_guardedStepWith_of_cbvNormalizable (fun _ hr ↦ rootSym_lhs_mem_definedSyms hr)
      hna hcd ht_closed hsteps_tu hu_norm
  exact ⟨R, t, u, ⟨rId, by simp [R]⟩, hna, ht_closed, hcd, hsteps_tu, hu_norm, hsn⟩

end TermRewriting

end PaperLib
