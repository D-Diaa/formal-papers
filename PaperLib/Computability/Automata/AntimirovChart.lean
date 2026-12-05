module

public import PaperLib.Logic.Bisimulation.OneChart
public import Mathlib.Computability.RegularExpressions

/-!
# Antimirov Partial-Derivative Charts and Process Semantics

This module defines the operational process semantics of `RegularExpression A` via partial
derivatives (Antimirov's finite-state bound) and rooted $1$-free charts
(`PaperLib.Bisimulation.OneChart`), along with star height, finite sum expressions, syntactic
normedness (`PaperLib.RegularExpression.ExprNormed`,
`PaperLib.RegularExpression.StronglyNormedPlus`), and process-semantics bisimilarity
(`PaperLib.RegularExpression.ProcSemEq`).

## Main definitions

- `PaperLib.RegularExpression.starHeight`, `PaperLib.RegularExpression.sumExpr`,
  `PaperLib.RegularExpression.sumList`:
  star height and left-associated finite sums of regular expressions.
- `PaperLib.RegularExpression.ExprTerminates`, `PaperLib.RegularExpression.ExprStep`:
  transition system specification for immediate termination and labeled partial-derivative steps.
- `PaperLib.RegularExpression.actDerivsList`, `PaperLib.RegularExpression.pderivBound`:
  computable action-derivative lists and Antimirov's finite partial-derivative superset.
- `PaperLib.RegularExpression.ExprNormed`, `PaperLib.RegularExpression.StronglyNormedPlus`:
  decidable structural characterizations of zero-or-more-step and positive-step termination paths.
- `PaperLib.RegularExpression.ChartVert`, `PaperLib.RegularExpression.chartOf`,
  `PaperLib.RegularExpression.ProcSemEq`:
  the $1$-free chart interpretation of a regular expression and process-semantics bisimilarity.

## Main results

- `PaperLib.RegularExpression.sumExpr_eq_sumList`,
  `PaperLib.RegularExpression.exprTerminates_iff_matchEpsilon`,
  `PaperLib.RegularExpression.mem_actDerivsList_iff`:
  syntactic coincidence of tuple/list sums and correctness of computable termination and
  partial-derivative lists.
- `PaperLib.RegularExpression.mem_pderivBound_of_step`,
  `PaperLib.RegularExpression.pderivBound_subset_of_mem`,
  `PaperLib.RegularExpression.mem_pderivBound_of_reflTransGen`:
  Antimirov's finite-state bound showing all reachable derivatives stay inside `e :: pderivBound e`.
- `PaperLib.RegularExpression.exprNormed_iff_exists_path`,
  `PaperLib.RegularExpression.stronglyNormedPlus_iff_exists_pos_path`:
  equivalence between structural normedness predicates and termination reachability paths.
- `PaperLib.RegularExpression.chartOf_isOneFree`,
  `PaperLib.RegularExpression.equivalence_procSemEq`,
  `PaperLib.RegularExpression.exists_nontrivial_procSemEq_ne`,
  `PaperLib.RegularExpression.exists_nontrivial_not_procSemEq`:
  $1$-freeness of `chartOf e`, equivalence relation structure of `ProcSemEq`, and nontrivial
  bisimilarity/non-bisimilarity witnesses.

## References

* Valentin Antimirov, *Partial derivatives of regular expressions and finite automaton
  constructions*, Theoretical Computer Science 155(2), 291--319, 1996,
  DOI `10.1016/0304-3975(95)00182-4`.
* Clemens Grabmayer and Wan Fokkink, *A Complete Proof System for 1-Free Regular Expressions Modulo
  Bisimilarity*, Proceedings of the 35th Annual ACM/IEEE Symposium on Logic in Computer Science
  (LICS 2020), ACM, 2020, DOI `10.1145/3373718.3394744`.
* Robin Milner, *A complete inference system for a class of regular behaviours*, Journal of
  Computer and System Sciences 28(3), 439--466, 1984, DOI `10.1016/0022-0000(84)90023-0`.
-/

public section

namespace PaperLib

universe u

namespace RegularExpression

section SyntaxMeasures

variable {A : Type u}

/-- Syntactic star height (maximum nesting depth of Kleene stars) of a regular expression. -/
@[expose]
def starHeight : _root_.RegularExpression A → ℕ
  | 0 => 0
  | 1 => 0
  | .char _ => 0
  | e₁ + e₂ => max (starHeight e₁) (starHeight e₂)
  | e₁ * e₂ => max (starHeight e₁) (starHeight e₂)
  | .star e => 1 + starHeight e

@[simp] lemma starHeight_zero : starHeight (0 : _root_.RegularExpression A) = 0 := rfl

@[simp] lemma starHeight_one : starHeight (1 : _root_.RegularExpression A) = 0 := rfl

@[simp] lemma starHeight_char (a : A) : starHeight (.char a) = 0 := rfl

@[simp] lemma starHeight_add (e₁ e₂ : _root_.RegularExpression A) :
    starHeight (e₁ + e₂) = max (starHeight e₁) (starHeight e₂) := rfl

@[simp] lemma starHeight_mul (e₁ e₂ : _root_.RegularExpression A) :
    starHeight (e₁ * e₂) = max (starHeight e₁) (starHeight e₂) := rfl

@[simp] lemma starHeight_star (e : _root_.RegularExpression A) :
    starHeight (.star e) = 1 + starHeight e := rfl

/-- Left-associated sum of an `n`-tuple of regular expressions, yielding `0` for `n = 0`, `f 0` for
`n = 1`, and `(sumExpr (n + 1) (f ∘ Fin.castSucc)) + f (Fin.last (n + 1))` for `n + 2`. -/
@[expose]
def sumExpr : (n : ℕ) → (Fin n → _root_.RegularExpression A) → _root_.RegularExpression A
  | 0, _ => 0
  | 1, f => f 0
  | n + 2, f => sumExpr (n + 1) (f ∘ Fin.castSucc) + f (Fin.last (n + 1))

@[simp] lemma sumExpr_zero (f : Fin 0 → _root_.RegularExpression A) : sumExpr 0 f = 0 := rfl

@[simp] lemma sumExpr_one (f : Fin 1 → _root_.RegularExpression A) : sumExpr 1 f = f 0 := rfl

@[simp] lemma sumExpr_succ_succ (n : ℕ) (f : Fin (n + 2) → _root_.RegularExpression A) :
    sumExpr (n + 2) f = sumExpr (n + 1) (f ∘ Fin.castSucc) + f (Fin.last (n + 1)) := rfl

/-- Left-associated sum of a list of regular expressions (`[] ↦ 0`, `[x] ↦ x`,
`[x, y, z] ↦ (x + y) + z`). -/
@[expose]
def sumList : List (_root_.RegularExpression A) → _root_.RegularExpression A
  | [] => 0
  | x :: xs => xs.foldl (· + ·) x

@[simp] lemma sumList_nil : sumList ([] : List (_root_.RegularExpression A)) = 0 := rfl

@[simp] lemma sumList_singleton (x : _root_.RegularExpression A) : sumList [x] = x := rfl

lemma sumList_cons_cons (x y : _root_.RegularExpression A)
    (xs : List (_root_.RegularExpression A)) :
    sumList (x :: y :: xs) = sumList ((x + y) :: xs) := rfl

lemma sumList_append_singleton {xs : List (_root_.RegularExpression A)} (hxs : xs ≠ [])
    (x : _root_.RegularExpression A) :
    sumList (xs ++ [x]) = sumList xs + x := by
  cases xs with
  | nil => exact absurd rfl hxs
  | cons y ys => simp [sumList]

/-- `sumExpr n f` coincides syntactically with `sumList (List.ofFn f)`. -/
theorem sumExpr_eq_sumList :
    ∀ (n : ℕ) (f : Fin n → _root_.RegularExpression A), sumExpr n f = sumList (List.ofFn f)
  | 0, _ => rfl
  | 1, f => by simp [List.ofFn_succ]
  | n + 2, f => by
    have hne : List.ofFn (f ∘ Fin.castSucc) ≠ [] := by simp
    rw [sumExpr_succ_succ, sumExpr_eq_sumList (n + 1) (f ∘ Fin.castSucc),
      List.ofFn_succ' (f := f), List.concat_eq_append]
    exact (sumList_append_singleton hne (f (Fin.last (n + 1)))).symm

end SyntaxMeasures

section Semantics

variable {A : Type u}

/-- Immediate termination predicate `↓e` of the process-semantics TSS on `RegularExpression A`. -/
inductive ExprTerminates : _root_.RegularExpression A → Prop where
  | epsilon : ExprTerminates 1
  | plus_left {e₁ e₂ : _root_.RegularExpression A} :
      ExprTerminates e₁ → ExprTerminates (e₁ + e₂)
  | plus_right {e₁ e₂ : _root_.RegularExpression A} :
      ExprTerminates e₂ → ExprTerminates (e₁ + e₂)
  | comp {e₁ e₂ : _root_.RegularExpression A} :
      ExprTerminates e₁ → ExprTerminates e₂ → ExprTerminates (e₁ * e₂)
  | star (e : _root_.RegularExpression A) : ExprTerminates (.star e)

@[simp] lemma not_exprTerminates_zero : ¬ ExprTerminates (0 : _root_.RegularExpression A) := by
  intro h; cases h

@[simp] lemma exprTerminates_one : ExprTerminates (1 : _root_.RegularExpression A) :=
  ExprTerminates.epsilon

@[simp] lemma not_exprTerminates_char (a : A) : ¬ ExprTerminates (.char a) := by
  intro h; cases h

@[simp] lemma exprTerminates_add_iff (e₁ e₂ : _root_.RegularExpression A) :
    ExprTerminates (e₁ + e₂) ↔ ExprTerminates e₁ ∨ ExprTerminates e₂ :=
  ⟨fun h ↦ by cases h with | plus_left h => exact Or.inl h | plus_right h => exact Or.inr h,
   fun h ↦ h.elim ExprTerminates.plus_left ExprTerminates.plus_right⟩

@[simp] lemma exprTerminates_mul_iff (e₁ e₂ : _root_.RegularExpression A) :
    ExprTerminates (e₁ * e₂) ↔ ExprTerminates e₁ ∧ ExprTerminates e₂ :=
  ⟨fun h ↦ by cases h with | comp h₁ h₂ => exact ⟨h₁, h₂⟩,
   fun ⟨h₁, h₂⟩ ↦ ExprTerminates.comp h₁ h₂⟩

@[simp] lemma exprTerminates_star (e : _root_.RegularExpression A) : ExprTerminates (.star e) :=
  ExprTerminates.star e

/-- `ExprTerminates e` holds if and only if `e.matchEpsilon = true`. -/
theorem exprTerminates_iff_matchEpsilon (e : _root_.RegularExpression A) :
    ExprTerminates e ↔ e.matchEpsilon = true := by
  induction e with
  | zero => simp [_root_.RegularExpression.matchEpsilon]
  | epsilon => simp [_root_.RegularExpression.matchEpsilon]
  | char a => simp [_root_.RegularExpression.matchEpsilon]
  | plus e₁ e₂ ih₁ ih₂ => simp [_root_.RegularExpression.matchEpsilon, ih₁, ih₂]
  | comp e₁ e₂ ih₁ ih₂ => simp [_root_.RegularExpression.matchEpsilon, ih₁, ih₂]
  | star e => simp [_root_.RegularExpression.matchEpsilon]

/-- Labeled partial-derivative transition relation `e →_a e'` on regular expressions. -/
inductive ExprStep : _root_.RegularExpression A → A → _root_.RegularExpression A → Prop where
  | char (a : A) : ExprStep (.char a) a 1
  | plus_left {e₁ e₂ : _root_.RegularExpression A} {a : A} {e₁' : _root_.RegularExpression A} :
      ExprStep e₁ a e₁' → ExprStep (e₁ + e₂) a e₁'
  | plus_right {e₁ e₂ : _root_.RegularExpression A} {a : A} {e₂' : _root_.RegularExpression A} :
      ExprStep e₂ a e₂' → ExprStep (e₁ + e₂) a e₂'
  | comp_left {e₁ e₂ : _root_.RegularExpression A} {a : A} {e₁' : _root_.RegularExpression A} :
      ExprStep e₁ a e₁' → ExprStep (e₁ * e₂) a (e₁' * e₂)
  | comp_right {e₁ e₂ : _root_.RegularExpression A} {a : A} {e₂' : _root_.RegularExpression A} :
      ExprTerminates e₁ → ExprStep e₂ a e₂' → ExprStep (e₁ * e₂) a e₂'
  | star {e : _root_.RegularExpression A} {a : A} {e' : _root_.RegularExpression A} :
      ExprStep e a e' → ExprStep (.star e) a (e' * .star e)

@[simp] lemma not_exprStep_zero (a : A) (e' : _root_.RegularExpression A) : ¬ ExprStep 0 a e' := by
  intro h; cases h

@[simp] lemma not_exprStep_one (a : A) (e' : _root_.RegularExpression A) : ¬ ExprStep 1 a e' := by
  intro h; cases h

@[simp] lemma exprStep_char_iff (a b : A) (e' : _root_.RegularExpression A) :
    ExprStep (.char a) b e' ↔ b = a ∧ e' = 1 :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦ by subst h₁ h₂; exact ExprStep.char b⟩

@[simp] lemma exprStep_add_iff (e₁ e₂ : _root_.RegularExpression A) (a : A)
    (e' : _root_.RegularExpression A) :
    ExprStep (e₁ + e₂) a e' ↔ ExprStep e₁ a e' ∨ ExprStep e₂ a e' :=
  ⟨fun h ↦ by cases h with | plus_left h => exact Or.inl h | plus_right h => exact Or.inr h,
   fun h ↦ h.elim ExprStep.plus_left ExprStep.plus_right⟩

lemma exprStep_mul_iff (e₁ e₂ : _root_.RegularExpression A) (a : A)
    (e' : _root_.RegularExpression A) :
    ExprStep (e₁ * e₂) a e' ↔
      (∃ e₁', e' = e₁' * e₂ ∧ ExprStep e₁ a e₁') ∨ (ExprTerminates e₁ ∧ ExprStep e₂ a e') := by
  constructor
  · intro h
    cases h with
    | comp_left h₁ => exact Or.inl ⟨_, rfl, h₁⟩
    | comp_right ht h₂ => exact Or.inr ⟨ht, h₂⟩
  · rintro (⟨e₁', rfl, h₁⟩ | ⟨ht, h₂⟩)
    · exact ExprStep.comp_left h₁
    · exact ExprStep.comp_right ht h₂

lemma exprStep_star_iff (e : _root_.RegularExpression A) (a : A)
    (e' : _root_.RegularExpression A) :
    ExprStep (.star e) a e' ↔ ∃ f, e' = f * .star e ∧ ExprStep e a f := by
  constructor
  · intro h; cases h with | star hf => exact ⟨_, rfl, hf⟩
  · rintro ⟨f, rfl, hf⟩; exact ExprStep.star hf

/-- Computable list of pairs `(a, e')` such that `ExprStep e a e'`. -/
@[expose]
def actDerivsList : _root_.RegularExpression A → List (A × _root_.RegularExpression A)
  | 0 => []
  | 1 => []
  | .char a => [(a, 1)]
  | e₁ + e₂ => actDerivsList e₁ ++ actDerivsList e₂
  | e₁ * e₂ =>
      (actDerivsList e₁).map (fun p ↦ (p.1, p.2 * e₂)) ++
        if e₁.matchEpsilon then actDerivsList e₂ else []
  | .star e => (actDerivsList e).map (fun p ↦ (p.1, p.2 * .star e))

/-- `(a, e')` appears in `actDerivsList e` if and only if `ExprStep e a e'`. -/
theorem mem_actDerivsList_iff (e : _root_.RegularExpression A) (a : A)
    (e' : _root_.RegularExpression A) :
    (a, e') ∈ actDerivsList e ↔ ExprStep e a e' := by
  induction e generalizing e' with
  | zero => simp [actDerivsList]
  | epsilon => simp [actDerivsList]
  | char b => simp [actDerivsList, Prod.ext_iff]
  | plus e₁ e₂ ih₁ ih₂ => simp [actDerivsList, ih₁, ih₂]
  | comp e₁ e₂ ih₁ ih₂ =>
    rw [actDerivsList, _root_.RegularExpression.comp_def, List.mem_append, List.mem_map,
      exprStep_mul_iff, exprTerminates_iff_matchEpsilon]
    by_cases hme : e₁.matchEpsilon = true
    · simp only [hme, ↓reduceIte, Prod.exists, Prod.mk.injEq, true_and]
      constructor
      · rintro (⟨b, f, hmem, rfl, rfl⟩ | hmem₂)
        · exact Or.inl ⟨f, rfl, (ih₁ f).mp hmem⟩
        · exact Or.inr ((ih₂ e').mp hmem₂)
      · rintro (⟨f, rfl, hstep⟩ | hstep₂)
        · exact Or.inl ⟨a, f, (ih₁ f).mpr hstep, rfl, rfl⟩
        · exact Or.inr ((ih₂ e').mpr hstep₂)
    · simp only [hme, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, or_false, false_and,
        Prod.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨b, f, hmem, rfl, rfl⟩; exact ⟨f, rfl, (ih₁ f).mp hmem⟩
      · rintro ⟨f, rfl, hstep⟩; exact ⟨a, f, (ih₁ f).mpr hstep, rfl, rfl⟩
  | star e ih =>
    simp only [actDerivsList, List.mem_map, Prod.exists, Prod.mk.injEq, exprStep_star_iff]
    constructor
    · rintro ⟨b, f, hmem, rfl, rfl⟩
      exact ⟨f, rfl, (ih f).mp hmem⟩
    · rintro ⟨f, rfl, hstep⟩
      exact ⟨a, f, (ih f).mpr hstep, rfl, rfl⟩

/-- Antimirov's finite syntactic superset of proper partial derivatives of a regular expression. -/
@[expose]
def pderivBound : _root_.RegularExpression A → List (_root_.RegularExpression A)
  | 0 => []
  | 1 => []
  | .char _ => [1]
  | e₁ + e₂ => pderivBound e₁ ++ pderivBound e₂
  | e₁ * e₂ => (pderivBound e₁).map (· * e₂) ++ pderivBound e₂
  | .star e => (pderivBound e).map (· * .star e)

/-- Every one-step partial derivative of `e` belongs to `pderivBound e`. -/
theorem mem_pderivBound_of_step {e : _root_.RegularExpression A} {a : A}
    {e' : _root_.RegularExpression A} (h : ExprStep e a e') : e' ∈ pderivBound e := by
  induction h with
  | char _ => simp [pderivBound]
  | plus_left _ ih => exact List.mem_append_left _ ih
  | plus_right _ ih => exact List.mem_append_right _ ih
  | comp_left _ ih => exact List.mem_append_left _ (List.mem_map_of_mem ih)
  | comp_right _ _ ih => exact List.mem_append_right _ ih
  | star _ ih => exact List.mem_map_of_mem ih

/-- Iterated partial derivatives remain inside `pderivBound e` (`pderivBound e' ⊆ pderivBound e`
whenever `e' ∈ pderivBound e`). -/
theorem pderivBound_subset_of_mem :
    ∀ {e e' : _root_.RegularExpression A}, e' ∈ pderivBound e → pderivBound e' ⊆ pderivBound e
  | 0, _, h => by simp [pderivBound] at h
  | 1, _, h => by simp [pderivBound] at h
  | .char _, e', h => by
    simp only [pderivBound, List.mem_singleton] at h
    subst h
    simp [pderivBound]
  | e₁ + e₂, e', h => by
    simp only [pderivBound, List.mem_append] at h
    rcases h with h | h
    · exact List.Subset.trans (pderivBound_subset_of_mem h) (List.subset_append_left _ _)
    · exact List.Subset.trans (pderivBound_subset_of_mem h) (List.subset_append_right _ _)
  | e₁ * e₂, e', h => by
    simp only [pderivBound, List.mem_append, List.mem_map] at h
    rcases h with ⟨x, hx, rfl⟩ | h
    · intro z hz
      simp only [pderivBound, List.mem_append, List.mem_map] at hz ⊢
      rcases hz with ⟨y, hy, rfl⟩ | hy
      · exact Or.inl ⟨y, pderivBound_subset_of_mem hx hy, rfl⟩
      · exact Or.inr hy
    · exact List.Subset.trans (pderivBound_subset_of_mem h) (List.subset_append_right _ _)
  | .star e, e', h => by
    simp only [pderivBound, List.mem_map] at h
    rcases h with ⟨x, hx, rfl⟩
    intro z hz
    simp only [pderivBound, List.mem_append, List.mem_map] at hz ⊢
    rcases hz with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact ⟨y, pderivBound_subset_of_mem hx hy, rfl⟩
    · exact ⟨y, hy, rfl⟩

/-- Every reachable derivative from `e` belongs to `e :: pderivBound e`. -/
theorem mem_pderivBound_of_reflTransGen {e v : _root_.RegularExpression A}
    (h : Relation.ReflTransGen (fun x y ↦ ∃ a, ExprStep x a y) e v) :
    v ∈ e :: pderivBound e := by
  induction h with
  | refl => exact List.mem_cons_self
  | @tail u v _ huv ih =>
    obtain ⟨a, ha⟩ := huv
    refine List.mem_cons_of_mem e ?_
    rcases List.mem_cons.mp ih with rfl | hu
    · exact mem_pderivBound_of_step ha
    · exact pderivBound_subset_of_mem hu (mem_pderivBound_of_step ha)

private def charsList : _root_.RegularExpression A → List A
  | 0 => []
  | 1 => []
  | .char a => [a]
  | e₁ + e₂ => charsList e₁ ++ charsList e₂
  | e₁ * e₂ => charsList e₁ ++ charsList e₂
  | .star e => charsList e

private lemma mem_charsList_of_step {e : _root_.RegularExpression A} {a : A}
    {e' : _root_.RegularExpression A} (h : ExprStep e a e') :
    a ∈ charsList e ∧ charsList e' ⊆ charsList e := by
  induction h with
  | char b => exact ⟨by simp [charsList], by simp [charsList]⟩
  | plus_left _ ih =>
    exact ⟨List.mem_append_left _ ih.1,
      List.Subset.trans ih.2 (List.subset_append_left _ _)⟩
  | plus_right _ ih =>
    exact ⟨List.mem_append_right _ ih.1,
      List.Subset.trans ih.2 (List.subset_append_right _ _)⟩
  | comp_left _ ih =>
    exact ⟨List.mem_append_left _ ih.1,
      List.append_subset.mpr ⟨List.Subset.trans ih.2 (List.subset_append_left _ _),
        List.subset_append_right _ _⟩⟩
  | comp_right _ _ ih =>
    exact ⟨List.mem_append_right _ ih.1,
      List.Subset.trans ih.2 (List.subset_append_right _ _)⟩
  | star _ ih =>
    exact ⟨ih.1, List.append_subset.mpr ⟨ih.2, List.Subset.refl _⟩⟩

private lemma charsList_subset_of_reflTransGen {e v : _root_.RegularExpression A}
    (h : Relation.ReflTransGen (fun x y ↦ ∃ a, ExprStep x a y) e v) :
    charsList v ⊆ charsList e := by
  induction h with
  | refl => exact List.Subset.refl _
  | @tail u v _ huv ih =>
    obtain ⟨_, ha⟩ := huv
    exact List.Subset.trans (mem_charsList_of_step ha).2 ih

/-- Normedness (`ExprNormed e`): `e` can reach an immediately terminating expression in zero or
more partial-derivative steps. -/
@[expose]
def ExprNormed : _root_.RegularExpression A → Prop
  | 0 => False
  | 1 => True
  | .char _ => True
  | e₁ + e₂ => ExprNormed e₁ ∨ ExprNormed e₂
  | e₁ * e₂ => ExprNormed e₁ ∧ ExprNormed e₂
  | .star _ => True

@[simp] lemma not_exprNormed_zero : ¬ ExprNormed (0 : _root_.RegularExpression A) := id

@[simp] lemma exprNormed_one : ExprNormed (1 : _root_.RegularExpression A) := trivial

@[simp] lemma exprNormed_char (a : A) : ExprNormed (.char a) := trivial

@[simp] lemma exprNormed_add_iff (e₁ e₂ : _root_.RegularExpression A) :
    ExprNormed (e₁ + e₂) ↔ ExprNormed e₁ ∨ ExprNormed e₂ := Iff.rfl

@[simp] lemma exprNormed_mul_iff (e₁ e₂ : _root_.RegularExpression A) :
    ExprNormed (e₁ * e₂) ↔ ExprNormed e₁ ∧ ExprNormed e₂ := Iff.rfl

@[simp] lemma exprNormed_star (e : _root_.RegularExpression A) : ExprNormed (.star e) := trivial

lemma ExprTerminates.exprNormed {e : _root_.RegularExpression A} (h : ExprTerminates e) :
    ExprNormed e := by
  induction h with
  | epsilon => trivial
  | plus_left _ ih => exact Or.inl ih
  | plus_right _ ih => exact Or.inr ih
  | comp _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | star _ => trivial

/-- Strong normedness (`StronglyNormedPlus e`): `e` admits a positive-length path of
partial-derivative steps to an immediately terminating expression. -/
@[expose]
def StronglyNormedPlus : _root_.RegularExpression A → Prop
  | 0 => False
  | 1 => False
  | .char _ => True
  | e₁ + e₂ => StronglyNormedPlus e₁ ∨ StronglyNormedPlus e₂
  | e₁ * e₂ =>
      (StronglyNormedPlus e₁ ∧ ExprNormed e₂) ∨ (ExprTerminates e₁ ∧ StronglyNormedPlus e₂)
  | .star e => StronglyNormedPlus e

@[simp] lemma not_stronglyNormedPlus_zero :
    ¬ StronglyNormedPlus (0 : _root_.RegularExpression A) := id

@[simp] lemma not_stronglyNormedPlus_one :
    ¬ StronglyNormedPlus (1 : _root_.RegularExpression A) := id

@[simp] lemma stronglyNormedPlus_char (a : A) : StronglyNormedPlus (.char a) := trivial

@[simp] lemma stronglyNormedPlus_add_iff (e₁ e₂ : _root_.RegularExpression A) :
    StronglyNormedPlus (e₁ + e₂) ↔ StronglyNormedPlus e₁ ∨ StronglyNormedPlus e₂ := Iff.rfl

@[simp] lemma stronglyNormedPlus_mul_iff (e₁ e₂ : _root_.RegularExpression A) :
    StronglyNormedPlus (e₁ * e₂) ↔
      (StronglyNormedPlus e₁ ∧ ExprNormed e₂) ∨ (ExprTerminates e₁ ∧ StronglyNormedPlus e₂) :=
  Iff.rfl

@[simp] lemma stronglyNormedPlus_star_iff (e : _root_.RegularExpression A) :
    StronglyNormedPlus (.star e) ↔ StronglyNormedPlus e := Iff.rfl

lemma StronglyNormedPlus.exprNormed {e : _root_.RegularExpression A} (h : StronglyNormedPlus e) :
    ExprNormed e := by
  induction e with
  | zero => cases h
  | epsilon => cases h
  | char => trivial
  | plus _ _ ih₁ ih₂ => exact h.elim (fun h₁ ↦ Or.inl (ih₁ h₁)) (fun h₂ ↦ Or.inr (ih₂ h₂))
  | comp _ _ ih₁ ih₂ =>
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨ih₁ h₁, h₂⟩
    · exact ⟨h₁.exprNormed, ih₂ h₂⟩
  | star _ => trivial

private lemma exprNormed_of_step {e e' : _root_.RegularExpression A} {a : A}
    (hstep : ExprStep e a e') (hn : ExprNormed e') : ExprNormed e := by
  induction hstep with
  | char _ => trivial
  | plus_left _ ih => exact Or.inl (ih hn)
  | plus_right _ ih => exact Or.inr (ih hn)
  | comp_left _ ih => exact ⟨ih hn.1, hn.2⟩
  | comp_right ht _ ih => exact ⟨ht.exprNormed, ih hn⟩
  | star _ => trivial

private lemma stronglyNormedPlus_of_step_normed {e e' : _root_.RegularExpression A} {a : A}
    (hstep : ExprStep e a e') (hn : ExprNormed e') : StronglyNormedPlus e := by
  induction hstep with
  | char _ => trivial
  | plus_left _ ih => exact Or.inl (ih hn)
  | plus_right _ ih => exact Or.inr (ih hn)
  | comp_left _ ih => exact Or.inl ⟨ih hn.1, hn.2⟩
  | comp_right ht _ ih => exact Or.inr ⟨ht, ih hn⟩
  | star _ ih => exact ih hn.1

private lemma reflTransGen_comp_left {e₁ e₁' e₂ : _root_.RegularExpression A}
    (h : Relation.ReflTransGen
      (fun x y : _root_.RegularExpression A ↦ ∃ a, ExprStep x a y) e₁ e₁') :
    Relation.ReflTransGen (fun x y : _root_.RegularExpression A ↦ ∃ a, ExprStep x a y)
      (e₁ * e₂) (e₁' * e₂) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ huv ih =>
    obtain ⟨a, ha⟩ := huv
    exact ih.tail ⟨a, ExprStep.comp_left ha⟩

/-- `ExprNormed e` holds if and only if some immediately terminating regular expression is reachable
from `e` in zero or more steps. -/
theorem exprNormed_iff_exists_path (e : _root_.RegularExpression A) :
    ExprNormed e ↔
      ∃ f : _root_.RegularExpression A,
        Relation.ReflTransGen (fun x y ↦ ∃ a, ExprStep x a y) e f ∧ ExprTerminates f := by
  constructor
  · intro hn
    induction e with
    | zero => cases hn
    | epsilon => exact ⟨1, Relation.ReflTransGen.refl, ExprTerminates.epsilon⟩
    | char a =>
      exact ⟨1, Relation.ReflTransGen.single ⟨a, ExprStep.char a⟩, ExprTerminates.epsilon⟩
    | plus e₁ e₂ ih₁ ih₂ =>
      rcases hn with h₁ | h₂
      · obtain ⟨f, hf, htf⟩ := ih₁ h₁
        cases Relation.ReflTransGen.cases_head hf with
        | inl hEq =>
          subst hEq
          exact ⟨e₁ + e₂, Relation.ReflTransGen.refl, ExprTerminates.plus_left htf⟩
        | inr hstep =>
          obtain ⟨y, ⟨a, ha⟩, hy⟩ := hstep
          exact ⟨f, Relation.ReflTransGen.head ⟨a, ExprStep.plus_left ha⟩ hy, htf⟩
      · obtain ⟨f, hf, htf⟩ := ih₂ h₂
        cases Relation.ReflTransGen.cases_head hf with
        | inl hEq =>
          subst hEq
          exact ⟨e₁ + e₂, Relation.ReflTransGen.refl, ExprTerminates.plus_right htf⟩
        | inr hstep =>
          obtain ⟨y, ⟨a, ha⟩, hy⟩ := hstep
          exact ⟨f, Relation.ReflTransGen.head ⟨a, ExprStep.plus_right ha⟩ hy, htf⟩
    | comp e₁ e₂ ih₁ ih₂ =>
      obtain ⟨f₁, hf₁, htf₁⟩ := ih₁ hn.1
      obtain ⟨f₂, hf₂, htf₂⟩ := ih₂ hn.2
      cases Relation.ReflTransGen.cases_head hf₂ with
      | inl hEq =>
        subst hEq
        exact ⟨f₁ * e₂, reflTransGen_comp_left hf₁, ExprTerminates.comp htf₁ htf₂⟩
      | inr hstep =>
        obtain ⟨y, ⟨a, ha⟩, hy⟩ := hstep
        refine ⟨f₂, (reflTransGen_comp_left hf₁).trans ?_, htf₂⟩
        exact Relation.ReflTransGen.head ⟨a, ExprStep.comp_right htf₁ ha⟩ hy
    | star e => exact ⟨.star e, Relation.ReflTransGen.refl, ExprTerminates.star e⟩
  · rintro ⟨f, hf, htf⟩
    induction hf using Relation.ReflTransGen.head_induction_on with
    | refl => exact htf.exprNormed
    | head huv _ ih =>
      obtain ⟨_, ha⟩ := huv
      exact exprNormed_of_step ha ih

/-- `StronglyNormedPlus e` holds if and only if some immediately terminating regular expression is
reachable from `e` in one or more steps. -/
theorem stronglyNormedPlus_iff_exists_pos_path (e : _root_.RegularExpression A) :
    StronglyNormedPlus e ↔
      ∃ f : _root_.RegularExpression A,
        Relation.TransGen (fun x y ↦ ∃ a, ExprStep x a y) e f ∧ ExprTerminates f := by
  constructor
  · intro hs
    induction e with
    | zero => cases hs
    | epsilon => cases hs
    | char a =>
      exact ⟨1, Relation.TransGen.single ⟨a, ExprStep.char a⟩, ExprTerminates.epsilon⟩
    | plus e₁ e₂ ih₁ ih₂ =>
      rcases hs with h₁ | h₂
      · obtain ⟨f, hf, htf⟩ := ih₁ h₁
        obtain ⟨y, ⟨a, ha⟩, hy⟩ := Relation.TransGen.head'_iff.mp hf
        exact ⟨f, Relation.TransGen.head'_iff.mpr ⟨y, ⟨a, ExprStep.plus_left ha⟩, hy⟩, htf⟩
      · obtain ⟨f, hf, htf⟩ := ih₂ h₂
        obtain ⟨y, ⟨a, ha⟩, hy⟩ := Relation.TransGen.head'_iff.mp hf
        exact ⟨f, Relation.TransGen.head'_iff.mpr ⟨y, ⟨a, ExprStep.plus_right ha⟩, hy⟩, htf⟩
    | comp e₁ e₂ ih₁ ih₂ =>
      rw [_root_.RegularExpression.comp_def]
      rcases hs with ⟨hs₁, hn₂⟩ | ⟨ht₁, hs₂⟩
      · obtain ⟨f₁, hf₁, htf₁⟩ := ih₁ hs₁
        obtain ⟨f₂, hf₂, htf₂⟩ := (exprNormed_iff_exists_path e₂).mp hn₂
        obtain ⟨y₁, ⟨a₁, ha₁⟩, hy₁⟩ := Relation.TransGen.head'_iff.mp hf₁
        have hcomp :
            Relation.TransGen (fun x y : _root_.RegularExpression A ↦ ∃ a, ExprStep x a y)
              (e₁ * e₂) (f₁ * e₂) :=
          Relation.TransGen.head'_iff.mpr
            ⟨y₁ * e₂, ⟨a₁, ExprStep.comp_left ha₁⟩, reflTransGen_comp_left hy₁⟩
        cases Relation.ReflTransGen.cases_head hf₂ with
        | inl hEq =>
          subst hEq
          exact ⟨f₁ * e₂, hcomp, ExprTerminates.comp htf₁ htf₂⟩
        | inr hstep =>
          obtain ⟨y₂, ⟨a₂, ha₂⟩, hy₂⟩ := hstep
          have htail :
              Relation.ReflTransGen
                (fun x y : _root_.RegularExpression A ↦ ∃ a, ExprStep x a y)
                (f₁ * e₂) f₂ :=
            Relation.ReflTransGen.head ⟨a₂, ExprStep.comp_right htf₁ ha₂⟩ hy₂
          exact ⟨f₂, hcomp.trans_left htail, htf₂⟩
      · obtain ⟨f₂, hf₂, htf₂⟩ := ih₂ hs₂
        obtain ⟨y₂, ⟨a₂, ha₂⟩, hy₂⟩ := Relation.TransGen.head'_iff.mp hf₂
        exact ⟨f₂, Relation.TransGen.head'_iff.mpr
          ⟨y₂, ⟨a₂, ExprStep.comp_right ht₁ ha₂⟩, hy₂⟩, htf₂⟩
    | star e ih =>
      obtain ⟨f, hf, htf⟩ := ih hs
      obtain ⟨y, ⟨a, ha⟩, hy⟩ := Relation.TransGen.head'_iff.mp hf
      exact ⟨f * .star e, Relation.TransGen.head'_iff.mpr
        ⟨y * .star e, ⟨a, ExprStep.star ha⟩, reflTransGen_comp_left hy⟩,
        ExprTerminates.comp htf (ExprTerminates.star e)⟩
  · rintro ⟨f, hf, htf⟩
    obtain ⟨y, ⟨a, ha⟩, hy⟩ := Relation.TransGen.head'_iff.mp hf
    exact stronglyNormedPlus_of_step_normed ha ((exprNormed_iff_exists_path y).mpr ⟨f, hy, htf⟩)

end Semantics

section ChartInterpretation

variable {A : Type u}

/-- Vertices of the Antimirov chart interpretation of `e`: regular expressions reachable from
`e` by zero or more partial-derivative steps. -/
abbrev ChartVert (e : _root_.RegularExpression A) : Type u :=
  { v : _root_.RegularExpression A //
    Relation.ReflTransGen (fun x y ↦ ∃ a, ExprStep x a y) e v }

private lemma finite_set_mem_list {α : Type u} (L : List α) :
    ({ x : α | x ∈ L } : Set α).Finite := by
  induction L with
  | nil =>
    rw [show ({ x : α | x ∈ ([] : List α) } : Set α) = ∅ by ext; simp]
    exact Set.finite_empty
  | cons a L ih =>
    rw [show ({ x : α | x ∈ a :: L } : Set α) = insert a { x : α | x ∈ L } by ext; simp]
    exact ih.insert a

/-- Rooted $1$-free Antimirov chart interpretation `chartOf e` of a regular expression `e`. -/
@[expose]
def chartOf (e : _root_.RegularExpression A) : Bisimulation.OneChart (ChartVert e) A where
  start := ⟨e, Relation.ReflTransGen.refl⟩
  transSet :=
    { t : ChartVert e × Option A × ChartVert e |
      ∃ a : A, t.2.1 = some a ∧ ExprStep t.1.1 a t.2.2.1 }
  terminatesSet := { u : ChartVert e | ExprTerminates u.1 }
  finiteVerts := by
    have hfin : ({ v : _root_.RegularExpression A |
        Relation.ReflTransGen (fun x y ↦ ∃ a, ExprStep x a y) e v } :
        Set (_root_.RegularExpression A)).Finite :=
      (finite_set_mem_list (e :: pderivBound e)).subset
        (fun _ hv ↦ mem_pderivBound_of_reflTransGen hv)
    exact hfin.to_subtype
  finiteTrans := by
    have hfinVerts : Finite (ChartVert e) := by
      have hfin : ({ v : _root_.RegularExpression A |
          Relation.ReflTransGen (fun x y ↦ ∃ a, ExprStep x a y) e v } :
          Set (_root_.RegularExpression A)).Finite :=
        (finite_set_mem_list (e :: pderivBound e)).subset
          (fun _ hv ↦ mem_pderivBound_of_reflTransGen hv)
      exact hfin.to_subtype
    have hfinChars : Finite { a : A // a ∈ charsList e } :=
      (finite_set_mem_list (charsList e)).to_subtype
    let embed : { t : ChartVert e × Option A × ChartVert e //
        ∃ a : A, t.2.1 = some a ∧ ExprStep t.1.1 a t.2.2.1 } →
        ChartVert e × { a : A // a ∈ charsList e } × ChartVert e
      | ⟨⟨u, none, _⟩, htr⟩ => False.elim (by obtain ⟨_, ha, _⟩ := htr; cases ha)
      | ⟨⟨u, some a, v⟩, htr⟩ =>
        ⟨u,
          ⟨a, by
            obtain ⟨b, hb, hstep⟩ := htr
            have hEq : b = a := Option.some.inj hb.symm
            subst hEq
            exact charsList_subset_of_reflTransGen u.2 (mem_charsList_of_step hstep).1⟩,
          v⟩
    refine Finite.of_injective embed ?_
    rintro ⟨⟨u₁, α₁, v₁⟩, hx₁⟩ ⟨⟨u₂, α₂, v₂⟩, hx₂⟩ hEq
    cases α₁ with
    | none => exact False.elim (by obtain ⟨_, ha, _⟩ := hx₁; cases ha)
    | some b₁ =>
      cases α₂ with
      | none => exact False.elim (by obtain ⟨_, ha, _⟩ := hx₂; cases ha)
      | some b₂ =>
        simp only [embed, Prod.mk.injEq, Subtype.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl, rfl⟩
        rfl

@[simp] lemma chartOf_start (e : _root_.RegularExpression A) :
    (chartOf e).start = ⟨e, Relation.ReflTransGen.refl⟩ := rfl

lemma chartOf_trans_iff (e : _root_.RegularExpression A) (u : ChartVert e) (α : Option A)
    (v : ChartVert e) :
    (chartOf e).trans u α v ↔ ∃ a : A, α = some a ∧ ExprStep u.1 a v.1 := Iff.rfl

@[simp] lemma chartOf_terminates_iff (e : _root_.RegularExpression A) (u : ChartVert e) :
    (chartOf e).terminates u ↔ ExprTerminates u.1 := Iff.rfl

/-- `chartOf e` is always $1$-free. -/
theorem chartOf_isOneFree (e : _root_.RegularExpression A) : (chartOf e).IsOneFree := by
  rintro u v ⟨a, ha, _⟩
  cases ha

/-- Process-semantics equality: two regular expressions are process-semantically equal if their
Antimirov chart interpretations are ($1$-)bisimilar. -/
@[expose]
def ProcSemEq (e₁ e₂ : _root_.RegularExpression A) : Prop :=
  Bisimulation.OneChart.OneBisimilar (chartOf e₁) (chartOf e₂)

lemma procSemEq_def (e₁ e₂ : _root_.RegularExpression A) :
    ProcSemEq e₁ e₂ = Bisimulation.OneChart.OneBisimilar (chartOf e₁) (chartOf e₂) := rfl

/-- Process-semantics equality `ProcSemEq e₁ e₂` holds if and only if `chartOf e₁` and
`chartOf e₂` are ($1$-)bisimilar. -/
lemma procSemEq_iff (e₁ e₂ : _root_.RegularExpression A) :
    ProcSemEq e₁ e₂ ↔ Bisimulation.OneChart.OneBisimilar (chartOf e₁) (chartOf e₂) := Iff.rfl

/-- Process-semantics bisimilarity `ProcSemEq` is reflexive. -/
theorem ProcSemEq.refl (e : _root_.RegularExpression A) : ProcSemEq e e :=
  Bisimulation.OneChart.OneBisimilar.refl (chartOf e)

/-- Process-semantics bisimilarity `ProcSemEq` is symmetric. -/
theorem ProcSemEq.symm {e₁ e₂ : _root_.RegularExpression A} (h : ProcSemEq e₁ e₂) :
    ProcSemEq e₂ e₁ :=
  Bisimulation.OneChart.OneBisimilar.symm h

/-- Process-semantics bisimilarity `ProcSemEq` is transitive. -/
theorem ProcSemEq.trans {e₁ e₂ e₃ : _root_.RegularExpression A}
    (h₁ : ProcSemEq e₁ e₂) (h₂ : ProcSemEq e₂ e₃) : ProcSemEq e₁ e₃ :=
  Bisimulation.OneChart.OneBisimilar.trans h₁ h₂

/-- `ProcSemEq` is an equivalence relation on `RegularExpression A`. -/
theorem equivalence_procSemEq (A : Type u) : Equivalence (ProcSemEq (A := A)) :=
  ⟨ProcSemEq.refl, @ProcSemEq.symm A, @ProcSemEq.trans A⟩

end ChartInterpretation

section Witnesses

/-- Two syntactically distinct regular expressions over `Unit` that are process-semantically
equal (`char () + char ()` and `char ()`). -/
theorem exists_nontrivial_procSemEq_ne :
    ∃ e₁ e₂ : _root_.RegularExpression Unit, e₁ ≠ e₂ ∧ ProcSemEq e₁ e₂ := by
  let a : _root_.RegularExpression Unit := .char ()
  refine ⟨a + a, a, fun h ↦ by simp [← _root_.RegularExpression.plus_def] at h, ?_⟩
  refine ⟨fun u v ↦ (u.1 = a + a ∧ v.1 = a) ∨ u.1 = v.1, Or.inl ⟨rfl, rfl⟩, ?_⟩
  intro u v huv
  have hfree₁ := chartOf_isOneFree (a + a)
  have hfree₂ := chartOf_isOneFree a
  simp only [hfree₁.inducedTrans_iff, hfree₂.inducedTrans_iff,
    hfree₁.inducedTerminates_iff, hfree₂.inducedTerminates_iff,
    Bisimulation.OneChart.properStep_iff, chartOf_trans_iff, chartOf_terminates_iff]
  rcases huv with ⟨hu, hv⟩ | huv
  · refine ⟨?_, ?_, ?_⟩
    · rintro v₁ b ⟨x, hx, hstep⟩
      have hx' : b = () := by cases hx; rfl
      subst hx'
      rw [hu] at hstep
      have hv₁ : v₁.1 = 1 := by
        rcases (exprStep_add_iff a a () v₁.1).mp hstep with h1 | h1 <;>
          exact ((exprStep_char_iff () () v₁.1).mp h1).2
      refine ⟨⟨1, Relation.ReflTransGen.single ⟨(), ExprStep.char ()⟩⟩,
        ⟨(), by simp, by rw [hv]; exact ExprStep.char ()⟩, Or.inr hv₁⟩
    · rintro v₂ b ⟨x, hx, hstep⟩
      have hx' : b = () := by cases hx; rfl
      subst hx'
      rw [hv] at hstep
      have hv₂ : v₂.1 = 1 := ((exprStep_char_iff () () v₂.1).mp hstep).2
      refine ⟨⟨1, Relation.ReflTransGen.single ⟨(), ExprStep.plus_left (ExprStep.char ())⟩⟩,
        ⟨(), by simp, by rw [hu]; exact ExprStep.plus_left (ExprStep.char ())⟩, Or.inr hv₂.symm⟩
    · constructor
      · intro ht; rw [hu] at ht; simp [a] at ht
      · intro ht; rw [hv] at ht; simp [a] at ht
  · refine ⟨?_, ?_, by rw [huv]⟩
    · rintro v₁ b ⟨x, hx, hstep⟩
      have hx' : b = () := by cases hx; rfl
      subst hx'
      rw [huv] at hstep
      refine ⟨⟨v₁.1, Relation.ReflTransGen.tail v.2 ⟨(), hstep⟩⟩,
        ⟨(), by simp, hstep⟩, Or.inr rfl⟩
    · rintro v₂ b ⟨x, hx, hstep⟩
      have hx' : b = () := by cases hx; rfl
      subst hx'
      rw [← huv] at hstep
      refine ⟨⟨v₂.1, Relation.ReflTransGen.tail u.2 ⟨(), hstep⟩⟩,
        ⟨(), by simp, hstep⟩, Or.inr rfl⟩

/-- Two regular expressions over `Unit` (`char ()` and `1`) that are not process-semantically
equal. -/
theorem exists_nontrivial_not_procSemEq :
    ∃ e₁ e₂ : _root_.RegularExpression Unit, ¬ ProcSemEq e₁ e₂ := by
  refine ⟨.char (), 1, ?_⟩
  rintro ⟨R, hstart, hcond⟩
  have hterm := (hcond _ _ hstart).2.2
  have hfree := chartOf_isOneFree (.char ())
  rw [hfree.inducedTerminates_iff, chartOf_terminates_iff] at hterm
  have h1 : (chartOf (1 : _root_.RegularExpression Unit)).InducedTerminates (chartOf 1).start :=
    Bisimulation.OneChart.InducedTerminates.of_terminates
      (u := (chartOf (1 : _root_.RegularExpression Unit)).start) ExprTerminates.epsilon
  have hchar : ExprTerminates (_root_.RegularExpression.char ()) := hterm.mpr h1
  cases hchar

end Witnesses

end RegularExpression

end PaperLib
