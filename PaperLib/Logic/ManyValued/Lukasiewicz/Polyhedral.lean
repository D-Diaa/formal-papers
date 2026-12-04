module

public import PaperLib.Logic.ManyValued.Lukasiewicz.Syntax
public import PaperLib.Algebra.MVAlgebra.PolyhedralBound

import Mathlib.Tactic.Linarith

/-!
# Affine Realization and Polyhedral `{= 1}`-Locus Representation

This module bridges Łukasiewicz propositional formulas and rational convex polyhedral geometry on
the $n$-dimensional unit cube `[0, 1]^n`:

1. **Linear Constraints and Linear DNFs**: We define `LinearConstraint n` (weak `h(x) ≥ r` and
   strict `h(x) > r` integer affine linear inequalities) and finite disjunctive normal forms
   `LinearDNF n` equipped with exact Boolean operations (`topDNF`, `botDNF`, `orDNF`, `andDNF`,
   `negDNF`) and unit-cube constraints (`cubeDNF`).
2. **Forward Realization**: Using `McNaughton.IntAffineForm.exists_freeMV_evalCube_eq_sharp`, for
   any `0 < n` and any integer affine form `h : McNaughton.IntAffineForm n`, we construct
   `lukFormulaOfIntAffineForm hn h : LukFormula (Fin n)` (together with lifts to
   `LukDeltaFormula` and `Luk2Formula`) whose `[0, 1]`-evaluation satisfies
   `((evalLuk v β : unitInterval) : ℝ) = h.sharp (fun i ↦ (v i : ℝ))` and hence
   `evalLuk v β = 1 ↔ 1 ≤ h.evalReal (fun i ↦ (v i : ℝ))`.
3. **Backward `{= 1}`-Locus Representation**: For every `φ : LukDeltaFormula (Fin n)`, by finite
   `△`-subformula splitting,
   `McNaughton.IsMcNaughtonWithConstituents.exists_polyhedral_cover_of_cubeZeroLocus`,
   and Boolean complementation of finite unions of polyhedra, we construct
   `lukDeltaOneLocusDNF φ : LinearDNF n` characterizing the exact `{= 1}`-locus of `φ` on
   `[0, 1]^n` (`evalLukDelta_eq_one_iff_lukDeltaOneLocusDNF`).

## Main declarations

- `LinearConstraint`, `LinearConstraint.eval`, `LinearConstraint.not`, `LinearConstraint.eval_not`.
- `LinearDNF`, `LinearDNF.eval`, `LinearDNF.topDNF`, `LinearDNF.botDNF`, `LinearDNF.orDNF`,
  `LinearDNF.andDNF`, `LinearDNF.negDNF`, `LinearDNF.cubeDNF`.
- `mvTermToLuk`, `lukFormulaOfIntAffineForm`, `coe_evalLuk_lukFormulaOfIntAffineForm`,
  `evalLuk_lukFormulaOfIntAffineForm_eq_one_iff`, `exists_lukFormula_evalLuk_eq_sharp`,
  `lukDeltaFormulaOfIntAffineForm`, `evalLukDelta_delta_ofIntAffineForm_eq_one_iff`,
  `luk2FormulaOfIntAffineForm`, `evalLuk2_triangletop_ofIntAffineForm_eq_top_iff`.
- `lukOneLocusDNF`, `evalLuk_eq_one_iff_lukOneLocusDNF`, `lukDeltaOneLocusDNF`,
  `eval_lukDeltaOneLocusDNF`, `evalLukDelta_eq_one_iff_lukDeltaOneLocusDNF`,
  `exists_linearDNF_evalLukDelta_eq_one_iff`.
-/

@[expose] public section

namespace Lukasiewicz

open PaperLib (ProductBilattice)

/-! ### Section 1: Linear Constraints and Disjunctive Normal Forms -/

section LinearConstraints

/-- An integer-coefficient linear inequality constraint on `Fin n → ℝ`: either weak `rhs ≤ h(x)`
(`ge`) or strict `rhs < h(x)` (`gt`). -/
inductive LinearConstraint (n : ℕ) : Type where
  /-- Weak linear inequality `(rhs : ℝ) ≤ h.evalReal x`. -/
  | ge (h : McNaughton.IntAffineForm n) (rhs : ℤ) : LinearConstraint n
  /-- Strict linear inequality `(rhs : ℝ) < h.evalReal x`. -/
  | gt (h : McNaughton.IntAffineForm n) (rhs : ℤ) : LinearConstraint n
  deriving DecidableEq

namespace LinearConstraint

/-- Evaluation of a linear constraint at `x : Fin n → ℝ`. -/
def eval {n : ℕ} (c : LinearConstraint n) (x : Fin n → ℝ) : Prop :=
  match c with
  | .ge h rhs => (rhs : ℝ) ≤ h.evalReal x
  | .gt h rhs => (rhs : ℝ) < h.evalReal x

lemma eval_def {n : ℕ} (c : LinearConstraint n) (x : Fin n → ℝ) :
    c.eval x = match c with
      | .ge h rhs => (rhs : ℝ) ≤ h.evalReal x
      | .gt h rhs => (rhs : ℝ) < h.evalReal x := rfl

@[simp, grind =] lemma eval_ge {n : ℕ} (h : McNaughton.IntAffineForm n) (rhs : ℤ)
    (x : Fin n → ℝ) : (ge h rhs).eval x ↔ (rhs : ℝ) ≤ h.evalReal x := Iff.rfl

@[simp, grind =] lemma eval_gt {n : ℕ} (h : McNaughton.IntAffineForm n) (rhs : ℤ)
    (x : Fin n → ℝ) : (gt h rhs).eval x ↔ (rhs : ℝ) < h.evalReal x := Iff.rfl

/-- Logical complement of a linear constraint on `Fin n → ℝ`. -/
def not {n : ℕ} : LinearConstraint n → LinearConstraint n
  | .ge h rhs => .gt h.neg (-rhs)
  | .gt h rhs => .ge h.neg (-rhs)

lemma not_def {n : ℕ} (c : LinearConstraint n) :
    c.not = match c with | .ge h rhs => .gt h.neg (-rhs) | .gt h rhs => .ge h.neg (-rhs) := by
  cases c <;> rfl

@[simp, grind =] lemma eval_not {n : ℕ} (c : LinearConstraint n) (x : Fin n → ℝ) :
    c.not.eval x ↔ ¬ c.eval x := by
  cases c with
  | ge h rhs =>
    simp only [not, eval_gt, McNaughton.IntAffineForm.evalReal_neg, Int.cast_neg, eval_ge]
    exact ⟨fun hlt hle ↦ by linarith, fun hnot ↦ by linarith⟩
  | gt h rhs =>
    simp only [not, eval_ge, McNaughton.IntAffineForm.evalReal_neg, Int.cast_neg, eval_gt]
    exact ⟨fun hle hlt ↦ by linarith, fun hnot ↦ by linarith⟩

end LinearConstraint

/-- Finite disjunctive normal form of linear constraints on `Fin n → ℝ`. -/
def LinearDNF (n : ℕ) : Type := List (List (LinearConstraint n))

namespace LinearDNF

/-- Wrap a list of conjunctive clauses as a `LinearDNF n`. -/
def ofList {n : ℕ} (L : List (List (LinearConstraint n))) : LinearDNF n := L

/-- Extract the underlying list of conjunctive clauses of a `LinearDNF n`. -/
def toList {n : ℕ} (D : LinearDNF n) : List (List (LinearConstraint n)) := D

@[simp, grind =] lemma toList_ofList {n : ℕ} (L : List (List (LinearConstraint n))) :
    (ofList L).toList = L := rfl

/-- Evaluation of a single conjunctive clause of linear constraints at `x : Fin n → ℝ`. -/
def evalClause {n : ℕ} (cl : List (LinearConstraint n)) (x : Fin n → ℝ) : Prop :=
  ∀ c ∈ cl, c.eval x

lemma evalClause_def {n : ℕ} (cl : List (LinearConstraint n)) (x : Fin n → ℝ) :
    evalClause cl x = ∀ c ∈ cl, c.eval x := rfl

@[grind =] lemma evalClause_iff {n : ℕ} (cl : List (LinearConstraint n)) (x : Fin n → ℝ) :
    evalClause cl x ↔ ∀ c ∈ cl, c.eval x := Iff.rfl

@[simp, grind =] lemma evalClause_nil {n : ℕ} (x : Fin n → ℝ) :
    evalClause ([] : List (LinearConstraint n)) x ↔ True := by simp [evalClause_iff]

@[simp, grind =] lemma evalClause_append {n : ℕ} (c₁ c₂ : List (LinearConstraint n))
    (x : Fin n → ℝ) : evalClause (c₁ ++ c₂) x ↔ evalClause c₁ x ∧ evalClause c₂ x := by
  simp only [evalClause_iff, List.mem_append]
  exact ⟨fun h ↦ ⟨fun c hc ↦ h c (Or.inl hc), fun c hc ↦ h c (Or.inr hc)⟩,
    fun ⟨h₁, h₂⟩ c hc ↦ hc.elim (h₁ c) (h₂ c)⟩

/-- Evaluation of a `LinearDNF n` at `x : Fin n → ℝ`. -/
def eval {n : ℕ} (D : LinearDNF n) (x : Fin n → ℝ) : Prop :=
  ∃ cl ∈ D.toList, evalClause cl x

lemma eval_def {n : ℕ} (D : LinearDNF n) (x : Fin n → ℝ) :
    D.eval x = ∃ cl ∈ D.toList, evalClause cl x := rfl

@[grind =] lemma eval_iff {n : ℕ} (D : LinearDNF n) (x : Fin n → ℝ) :
    D.eval x ↔ ∃ cl ∈ D.toList, evalClause cl x := Iff.rfl

/-- Constant-true `LinearDNF n` (single empty clause). -/
def topDNF (n : ℕ) : LinearDNF n := ofList [[]]

/-- Constant-false `LinearDNF n` (empty disjunction). -/
def botDNF (n : ℕ) : LinearDNF n := ofList []

/-- Disjunction of two `LinearDNF n`s. -/
def orDNF {n : ℕ} (D₁ D₂ : LinearDNF n) : LinearDNF n := ofList (D₁.toList ++ D₂.toList)

/-- Conjunction of two `LinearDNF n`s via distributive expansion of clauses. -/
def andDNF {n : ℕ} (D₁ D₂ : LinearDNF n) : LinearDNF n :=
  ofList (D₁.toList.flatMap fun c₁ ↦ D₂.toList.map fun c₂ ↦ c₁ ++ c₂)

/-- Negation of a single conjunctive clause as a `LinearDNF n`. -/
def negClause {n : ℕ} (cl : List (LinearConstraint n)) : LinearDNF n :=
  ofList (cl.map fun c ↦ [c.not])

/-- Auxiliary Boolean complement of a list of linear clauses. -/
def negClauseList {n : ℕ} : List (List (LinearConstraint n)) → LinearDNF n
  | [] => topDNF n
  | cl :: rest => andDNF (negClause cl) (negClauseList rest)

/-- Boolean complement of a `LinearDNF n`. -/
def negDNF {n : ℕ} (D : LinearDNF n) : LinearDNF n := negClauseList D.toList

@[simp, grind =] lemma eval_topDNF {n : ℕ} (x : Fin n → ℝ) : (topDNF n).eval x ↔ True := by
  simp only [eval_iff, topDNF, toList_ofList, List.mem_singleton, evalClause_iff, iff_true]
  exact ⟨[], rfl, fun _ h ↦ by cases h⟩

@[simp, grind =] lemma eval_botDNF {n : ℕ} (x : Fin n → ℝ) : (botDNF n).eval x ↔ False := by
  simp only [eval_iff, botDNF, toList_ofList, iff_false]
  rintro ⟨_, hm, _⟩; cases hm

@[simp, grind =] lemma eval_orDNF {n : ℕ} (D₁ D₂ : LinearDNF n) (x : Fin n → ℝ) :
    (orDNF D₁ D₂).eval x ↔ D₁.eval x ∨ D₂.eval x := by
  simp only [eval_iff, orDNF, toList_ofList, List.mem_append]
  exact ⟨fun ⟨cl, hcl, hx⟩ ↦ hcl.elim (fun h ↦ Or.inl ⟨cl, h, hx⟩) (fun h ↦ Or.inr ⟨cl, h, hx⟩),
    fun h ↦ h.elim (fun ⟨cl, h, hx⟩ ↦ ⟨cl, Or.inl h, hx⟩) (fun ⟨cl, h, hx⟩ ↦ ⟨cl, Or.inr h, hx⟩)⟩

@[simp, grind =] lemma eval_andDNF {n : ℕ} (D₁ D₂ : LinearDNF n) (x : Fin n → ℝ) :
    (andDNF D₁ D₂).eval x ↔ D₁.eval x ∧ D₂.eval x := by
  simp only [eval_iff, andDNF, toList_ofList, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hx⟩
    rw [evalClause_append] at hx
    exact ⟨⟨c₁, hc₁, hx.1⟩, ⟨c₂, hc₂, hx.2⟩⟩
  · rintro ⟨⟨c₁, hc₁, hx₁⟩, ⟨c₂, hc₂, hx₂⟩⟩
    exact ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, (evalClause_append c₁ c₂ x).mpr ⟨hx₁, hx₂⟩⟩

@[simp, grind =] lemma eval_negClause {n : ℕ} (cl : List (LinearConstraint n)) (x : Fin n → ℝ) :
    (negClause cl).eval x ↔ ¬ evalClause cl x := by
  simp only [eval_iff, negClause, toList_ofList, List.mem_map, evalClause_iff]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hx⟩ hcl
    exact (LinearConstraint.eval_not c x).mp (hx c.not (List.mem_singleton.mpr rfl)) (hcl c hc)
  · intro hnot
    push Not at hnot
    rcases hnot with ⟨c, hc, hnx⟩
    exact ⟨[c.not], ⟨c, hc, rfl⟩, fun d hd ↦
      (List.mem_singleton.mp hd) ▸ (LinearConstraint.eval_not c x).mpr hnx⟩

private lemma eval_negClauseList {n : ℕ} (L : List (List (LinearConstraint n))) (x : Fin n → ℝ) :
    (negClauseList L).eval x ↔ ¬ (ofList L).eval x := by
  induction L with
  | nil =>
    rw [negClauseList, eval_topDNF]
    simp only [eval_iff, toList_ofList, true_iff]
    rintro ⟨_, hm, _⟩; cases hm
  | cons cl rest ih =>
    rw [negClauseList, eval_andDNF, eval_negClause, ih]
    simp only [eval_iff, toList_ofList, List.mem_cons]
    constructor
    · rintro ⟨hncl, hnrest⟩ ⟨cl', rfl | hrest, hcl'⟩
      · exact hncl hcl'
      · exact hnrest ⟨cl', hrest, hcl'⟩
    · intro hnot
      exact ⟨fun hcl ↦ hnot ⟨cl, Or.inl rfl, hcl⟩, fun ⟨cl', hrest, hcl'⟩ ↦
        hnot ⟨cl', Or.inr hrest, hcl'⟩⟩

@[simp, grind =] lemma eval_negDNF {n : ℕ} (D : LinearDNF n) (x : Fin n → ℝ) :
    (negDNF D).eval x ↔ ¬ D.eval x :=
  eval_negClauseList D.toList x

/-- Conjunctive clause cutting out the `n`-dimensional unit cube `[0, 1]^n`. -/
def cubeClause (n : ℕ) : List (LinearConstraint n) :=
  (List.finRange n).flatMap fun i ↦
    [.ge (McNaughton.IntAffineForm.varForm i) 0,
      .ge (McNaughton.IntAffineForm.varForm i).neg (-1)]

/-- `LinearDNF n` cutting out `McNaughton.unitCube n`. -/
def cubeDNF (n : ℕ) : LinearDNF n := ofList [cubeClause n]

@[simp, grind =] lemma evalClause_cubeClause_iff {n : ℕ} (x : Fin n → ℝ) :
    evalClause (cubeClause n) x ↔ x ∈ McNaughton.unitCube n := by
  simp only [evalClause_iff, cubeClause, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, McNaughton.mem_unitCube_iff]
  constructor
  · intro h i
    have h0 := h (.ge (McNaughton.IntAffineForm.varForm i) 0) ⟨i, Or.inl rfl⟩
    have h1 := h (.ge (McNaughton.IntAffineForm.varForm i).neg (-1)) ⟨i, Or.inr (Or.inl rfl)⟩
    simp only [LinearConstraint.eval_ge, McNaughton.IntAffineForm.evalReal_varForm,
      McNaughton.IntAffineForm.evalReal_neg, Int.cast_zero, Int.cast_neg, Int.cast_one] at h0 h1
    exact ⟨h0, by linarith⟩
  · rintro h c ⟨i, rfl | rfl | hc⟩
    · simp only [LinearConstraint.eval_ge, McNaughton.IntAffineForm.evalReal_varForm,
        Int.cast_zero]
      exact (h i).1
    · simp only [LinearConstraint.eval_ge, McNaughton.IntAffineForm.evalReal_neg,
        McNaughton.IntAffineForm.evalReal_varForm, Int.cast_neg, Int.cast_one]
      linarith [(h i).2]
    · cases hc

@[simp, grind =] lemma eval_cubeDNF_iff {n : ℕ} (x : Fin n → ℝ) :
    (cubeDNF n).eval x ↔ x ∈ McNaughton.unitCube n := by
  simp only [eval_iff, cubeDNF, toList_ofList, List.mem_singleton]
  exact ⟨fun ⟨_, rfl, hx⟩ ↦ (evalClause_cubeClause_iff x).mp hx,
    fun hx ↦ ⟨cubeClause n, rfl, (evalClause_cubeClause_iff x).mpr hx⟩⟩

end LinearDNF

end LinearConstraints

/-! ### Section 2: Forward Realization of Integer Affine Linear Forms -/

section ForwardRealization

/-- Translate an `MVTerm (Fin n)` into a `LukFormula (Fin n)` anchored at `i₀ : Fin n`. -/
def mvTermToLuk {n : ℕ} (i₀ : Fin n) : MVTerm (Fin n) → LukFormula (Fin n)
  | .var i => .var i
  | .zero => .botOf i₀
  | .neg t => (mvTermToLuk i₀ t).neg
  | .add t₁ t₂ => (mvTermToLuk i₀ t₁).oplus (mvTermToLuk i₀ t₂)

lemma mvTermToLuk_def {n : ℕ} (i₀ : Fin n) (t : MVTerm (Fin n)) :
    mvTermToLuk i₀ t = MVTerm.rec LukFormula.var (.botOf i₀)
      (fun _ a ↦ a.neg) (fun _ _ a b ↦ a.oplus b) t := by
  induction t with
  | var _ | zero => rfl
  | neg _ ih => exact congrArg LukFormula.neg ih
  | add _ _ ih₁ ih₂ => exact congrArg₂ LukFormula.oplus ih₁ ih₂

@[simp, grind =] theorem evalLuk_mvTermToLuk {n : ℕ} (i₀ : Fin n) (x : Fin n → unitInterval)
    (t : MVTerm (Fin n)) : evalLuk x (mvTermToLuk i₀ t) = t.eval x := by
  induction t with
  | var _ => rfl
  | zero => rw [mvTermToLuk, evalLuk_botOf, MVTerm.eval_zero, mvZero_eq_zero_unitInterval]
  | neg _ ih => rw [mvTermToLuk, evalLuk_neg, ih, MVTerm.eval_neg]
  | add _ _ ih₁ ih₂ => rw [mvTermToLuk, evalLuk_oplus, ih₁, ih₂, MVTerm.eval_add]

/-- Explicit `LukFormula (Fin n)` realizing `h.sharp` on `[0, 1]^n` for `0 < n`. -/
noncomputable def lukFormulaOfIntAffineForm {n : ℕ} (hn : 0 < n)
    (h : McNaughton.IntAffineForm n) : LukFormula (Fin n) :=
  let f := h.exists_freeMV_evalCube_eq_sharp.choose
  let t := (MVAlgebra.FreeMVAlgebra.mk_surjective (Fin n) f).choose
  mvTermToLuk ⟨0, hn⟩ t

/-- The `[0, 1]` evaluation of `lukFormulaOfIntAffineForm hn h` equals `h.sharp`. -/
theorem coe_evalLuk_lukFormulaOfIntAffineForm {n : ℕ} (hn : 0 < n)
    (h : McNaughton.IntAffineForm n) (v : Fin n → unitInterval) :
    ((evalLuk v (lukFormulaOfIntAffineForm hn h) : unitInterval) : ℝ) =
      h.sharp (fun i ↦ (v i : ℝ)) := by
  let f := h.exists_freeMV_evalCube_eq_sharp.choose
  have hf := h.exists_freeMV_evalCube_eq_sharp.choose_spec
  let ht := (MVAlgebra.FreeMVAlgebra.mk_surjective (Fin n) f).choose_spec
  change ((evalLuk v (mvTermToLuk ⟨0, hn⟩ _) : unitInterval) : ℝ) = _
  rw [evalLuk_mvTermToLuk, ← MVAlgebra.FreeMVAlgebra.evalCube_mk, ht, hf v]

/-- `evalLuk v (lukFormulaOfIntAffineForm hn h) = 1 ↔ 1 ≤ h.evalReal (fun i ↦ (v i : ℝ))`. -/
theorem evalLuk_lukFormulaOfIntAffineForm_eq_one_iff {n : ℕ} (hn : 0 < n)
    (h : McNaughton.IntAffineForm n) (v : Fin n → unitInterval) :
    evalLuk v (lukFormulaOfIntAffineForm hn h) = 1 ↔
      (1 : ℝ) ≤ h.evalReal (fun i ↦ (v i : ℝ)) := by
  have hcoe := coe_evalLuk_lukFormulaOfIntAffineForm hn h v
  rw [McNaughton.IntAffineForm.sharp_apply] at hcoe
  constructor
  · intro hv1
    rw [hv1, Set.Icc.coe_one] at hcoe
    by_contra hlt
    push Not at hlt
    rw [min_eq_right hlt.le] at hcoe
    rcases le_total 0 (h.evalReal fun i ↦ (v i : ℝ)) with h0 | h0
    · rw [max_eq_right h0] at hcoe; linarith
    · rw [max_eq_left h0] at hcoe; linarith
  · intro hge
    apply Subtype.ext
    rw [Set.Icc.coe_one, hcoe, min_eq_left hge, max_eq_right zero_le_one]

/-- Existential forward realization of any truncated integer affine linear form `h.sharp` by a
`LukFormula (Fin n)`. -/
theorem exists_lukFormula_evalLuk_eq_sharp {n : ℕ} (hn : 0 < n)
    (h : McNaughton.IntAffineForm n) :
    ∃ β : LukFormula (Fin n), ∀ v : Fin n → unitInterval,
      ((evalLuk v β : unitInterval) : ℝ) = h.sharp (fun i ↦ (v i : ℝ)) ∧
      (evalLuk v β = 1 ↔ (1 : ℝ) ≤ h.evalReal (fun i ↦ (v i : ℝ))) :=
  ⟨lukFormulaOfIntAffineForm hn h, fun v ↦
    ⟨coe_evalLuk_lukFormulaOfIntAffineForm hn h v,
      evalLuk_lukFormulaOfIntAffineForm_eq_one_iff hn h v⟩⟩

/-- Lift `lukFormulaOfIntAffineForm` into `LukDeltaFormula (Fin n)`. -/
noncomputable def lukDeltaFormulaOfIntAffineForm {n : ℕ} (hn : 0 < n)
    (h : McNaughton.IntAffineForm n) : LukDeltaFormula (Fin n) :=
  LukDeltaFormula.ofLuk (lukFormulaOfIntAffineForm hn h)

lemma lukDeltaFormulaOfIntAffineForm_def {n : ℕ} (hn : 0 < n)
    (h : McNaughton.IntAffineForm n) :
    lukDeltaFormulaOfIntAffineForm hn h =
      LukDeltaFormula.ofLuk (lukFormulaOfIntAffineForm hn h) := rfl

theorem coe_evalLukDelta_ofIntAffineForm {n : ℕ} (hn : 0 < n)
    (h : McNaughton.IntAffineForm n) (v : Fin n → unitInterval) :
    ((evalLukDelta v (lukDeltaFormulaOfIntAffineForm hn h) : unitInterval) : ℝ) =
      h.sharp (fun i ↦ (v i : ℝ)) := by
  rw [lukDeltaFormulaOfIntAffineForm_def, evalLukDelta_ofLuk]
  exact coe_evalLuk_lukFormulaOfIntAffineForm hn h v

theorem evalLukDelta_ofIntAffineForm_eq_one_iff {n : ℕ} (hn : 0 < n)
    (h : McNaughton.IntAffineForm n) (v : Fin n → unitInterval) :
    evalLukDelta v (lukDeltaFormulaOfIntAffineForm hn h) = 1 ↔
      (1 : ℝ) ≤ h.evalReal (fun i ↦ (v i : ℝ)) := by
  rw [lukDeltaFormulaOfIntAffineForm_def, evalLukDelta_ofLuk]
  exact evalLuk_lukFormulaOfIntAffineForm_eq_one_iff hn h v

/-- Lift `lukFormulaOfIntAffineForm` into `Luk2Formula (Fin n)`. -/
noncomputable def luk2FormulaOfIntAffineForm {n : ℕ} (hn : 0 < n)
    (h : McNaughton.IntAffineForm n) : Luk2Formula (Fin n) :=
  Luk2Formula.ofLukDelta (lukDeltaFormulaOfIntAffineForm hn h)

lemma luk2FormulaOfIntAffineForm_def {n : ℕ} (hn : 0 < n)
    (h : McNaughton.IntAffineForm n) :
    luk2FormulaOfIntAffineForm hn h =
      Luk2Formula.ofLukDelta (lukDeltaFormulaOfIntAffineForm hn h) := rfl

private lemma fst_evalLuk2_ofLukDelta {V : Type*}
    (v : V → ProductBilattice unitInterval unitInterval) (φ : LukDeltaFormula V) :
    (evalLuk2 v (Luk2Formula.ofLukDelta φ)).fst = evalLukDelta (fun i ↦ (v i).fst) φ := by
  induction φ with
  | var _ => rfl
  | imp _ _ ih₁ ih₂ =>
    rw [Luk2Formula.ofLukDelta_imp, evalLuk2_imp, ih₁, ih₂, evalLukDelta_imp]
  | neg _ ih => rw [Luk2Formula.ofLukDelta_neg, evalLuk2_sim, ih, evalLukDelta_neg]
  | delta _ ih => rw [Luk2Formula.ofLukDelta_delta, evalLuk2_delta, ih, evalLukDelta_delta]

theorem coe_fst_evalLuk2_ofIntAffineForm {n : ℕ} (hn : 0 < n)
    (h : McNaughton.IntAffineForm n) (v : Fin n → ProductBilattice unitInterval unitInterval) :
    (((evalLuk2 v (luk2FormulaOfIntAffineForm hn h)).fst : unitInterval) : ℝ) =
      h.sharp (fun i ↦ ((v i).fst : ℝ)) := by
  rw [luk2FormulaOfIntAffineForm_def, fst_evalLuk2_ofLukDelta]
  exact coe_evalLukDelta_ofIntAffineForm hn h (fun i ↦ (v i).fst)

theorem evalLuk2_fst_ofIntAffineForm_eq_one_iff {n : ℕ} (hn : 0 < n)
    (h : McNaughton.IntAffineForm n) (v : Fin n → ProductBilattice unitInterval unitInterval) :
    (evalLuk2 v (luk2FormulaOfIntAffineForm hn h)).fst = 1 ↔
      (1 : ℝ) ≤ h.evalReal (fun i ↦ ((v i).fst : ℝ)) := by
  rw [luk2FormulaOfIntAffineForm_def, fst_evalLuk2_ofLukDelta]
  exact evalLukDelta_ofIntAffineForm_eq_one_iff hn h (fun i ↦ (v i).fst)

theorem evalLukDelta_delta_ofIntAffineForm_eq_one_iff {n : ℕ} (hn : 0 < n)
    (h : McNaughton.IntAffineForm n) (v : Fin n → unitInterval) :
    evalLukDelta v (lukDeltaFormulaOfIntAffineForm hn h).delta = 1 ↔
      (1 : ℝ) ≤ h.evalReal (fun i ↦ (v i : ℝ)) := by
  rw [evalLukDelta_delta, lukDelta_eq_one_iff]
  exact evalLukDelta_ofIntAffineForm_eq_one_iff hn h v

private lemma snd_evalLuk2_ofLukDelta_ofLuk {V : Type*}
    (v : V → ProductBilattice unitInterval unitInterval) (φ : LukFormula V) :
    (evalLuk2 v (Luk2Formula.ofLukDelta (LukDeltaFormula.ofLuk φ))).snd =
      MVAlgebra.mvNeg (evalLuk (fun i ↦ MVAlgebra.mvNeg (v i).snd) φ) := by
  induction φ with
  | var i => simp [MVAlgebra.mvNeg_neg]
  | imp a b iha ihb =>
    simp only [LukDeltaFormula.ofLuk_imp, Luk2Formula.ofLukDelta_imp, evalLuk2_imp,
      evalLuk_imp, iha, ihb]
    rw [MVAlgebra.mvSub_mvNeg, ← MVAlgebra.mvNeg_mvImp]
  | neg a ih =>
    simp only [LukDeltaFormula.ofLuk_neg, Luk2Formula.ofLukDelta_neg, evalLuk2_sim,
      evalLuk_neg, ih, MVAlgebra.mvNeg_neg]

theorem evalLuk2_triangletop_ofIntAffineForm_eq_top_iff {n : ℕ} (hn : 0 < n)
    (h : McNaughton.IntAffineForm n) (v : Fin n → ProductBilattice unitInterval unitInterval) :
    evalLuk2 v (luk2FormulaOfIntAffineForm hn h).triangletop = ⊤ ↔
      (1 : ℝ) ≤ h.evalReal (fun i ↦ ((v i).fst : ℝ)) ∧
        (1 : ℝ) ≤ h.evalReal (fun i ↦ ((MVAlgebra.mvNeg (v i).snd : unitInterval) : ℝ)) := by
  rw [evalLuk2_triangletop_eq_top_iff, ProductBilattice.ext_iff, ProductBilattice.fst_top,
    ProductBilattice.snd_top, top_eq_one_unitInterval, bot_eq_zero_unitInterval,
    evalLuk2_fst_ofIntAffineForm_eq_one_iff hn h v, luk2FormulaOfIntAffineForm_def,
    lukDeltaFormulaOfIntAffineForm_def, snd_evalLuk2_ofLukDelta_ofLuk]
  refine and_congr_right fun _ ↦ ?_
  have h0 : ∀ a : unitInterval, MVAlgebra.mvNeg a = 0 ↔ a = 1 := fun a ↦ by
    refine ⟨fun ha ↦ ?_, fun ha ↦ by simp [ha, mvNeg_one_unitInterval]⟩
    have ha' := congrArg MVAlgebra.mvNeg ha
    simpa only [MVAlgebra.mvNeg_neg, mvNeg_zero_unitInterval] using ha'
  rw [h0, evalLuk_lukFormulaOfIntAffineForm_eq_one_iff hn h]

end ForwardRealization

/-! ### Section 3: Polyhedral `{= 1}`-Locus Representation -/

section BackwardPolyhedralRepresentation

/-- Translate a `LukFormula (Fin n)` into an `MVTerm (Fin n)`. -/
def lukToMVTermPoly {n : ℕ} : LukFormula (Fin n) → MVTerm (Fin n)
  | .var i => .var i
  | .imp α β => .add (.neg (lukToMVTermPoly α)) (lukToMVTermPoly β)
  | .neg α => .neg (lukToMVTermPoly α)

private lemma eval_lukToMVTermPoly {n : ℕ} (x : Fin n → unitInterval) (φ : LukFormula (Fin n)) :
    (lukToMVTermPoly φ).eval x = evalLuk x φ := by
  induction φ with
  | var _ => rfl
  | imp _ _ ih₁ ih₂ =>
    rw [lukToMVTermPoly, MVTerm.eval_add, MVTerm.eval_neg, ih₁, ih₂, evalLuk_imp,
      MVAlgebra.mvImp_def]
  | neg _ ih => rw [lukToMVTermPoly, MVTerm.eval_neg, ih, evalLuk_neg]

/-- Conjunctive clause cutting out `McNaughton.PolyhedronOfForms S`. -/
noncomputable def polyhedronClause {n : ℕ} (S : Finset (McNaughton.IntAffineForm n)) :
    List (LinearConstraint n) :=
  LinearDNF.cubeClause n ++ S.toList.map fun g ↦ LinearConstraint.ge g.neg 0

private lemma evalClause_polyhedronClause_iff {n : ℕ}
    (S : Finset (McNaughton.IntAffineForm n)) (y : Fin n → ℝ) :
    LinearDNF.evalClause (polyhedronClause S) y ↔ y ∈ McNaughton.PolyhedronOfForms S := by
  rw [polyhedronClause, LinearDNF.evalClause_append, LinearDNF.evalClause_cubeClause_iff,
    McNaughton.mem_polyhedronOfForms_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [LinearDNF.evalClause_iff, List.mem_map, Finset.mem_toList]
  constructor
  · intro h g hg
    have hc := h (.ge g.neg 0) ⟨g, hg, rfl⟩
    simp only [LinearConstraint.eval_ge, McNaughton.IntAffineForm.evalReal_neg,
      Int.cast_zero] at hc
    linarith
  · rintro h _ ⟨g, hg, rfl⟩
    simp only [LinearConstraint.eval_ge, McNaughton.IntAffineForm.evalReal_neg, Int.cast_zero]
    linarith [h g hg]

/-- Polyhedral `LinearDNF n` characterizing `{y ∈ unitCube n | evalLuk y ψ = 1}` for any
`ψ : LukFormula (Fin n)`. -/
noncomputable def lukOneLocusDNF {n : ℕ} (ψ : LukFormula (Fin n)) : LinearDNF n :=
  let f : MVAlgebra.FreeMVAlgebra (Fin n) := MVAlgebra.FreeMVAlgebra.mk (lukToMVTermPoly ψ.neg)
  let mf := MVAlgebra.FreeMVAlgebra.toMcNaughtonFun n f
  let hτ_fn := mf.isMcNaughton'.choose_spec.1
  let hτ := (McNaughton.isMcNaughtonFunction_iff.mp hτ_fn).choose_spec
  let cells := hτ.exists_polyhedral_cover_of_cubeZeroLocus.choose
  LinearDNF.ofList (cells.toList.map polyhedronClause)

/-- Exact characterization of `lukOneLocusDNF ψ` on all of `Fin n → ℝ`. -/
theorem eval_lukOneLocusDNF {n : ℕ} (ψ : LukFormula (Fin n)) (y : Fin n → ℝ) :
    (lukOneLocusDNF ψ).eval y ↔
      ∃ hy : y ∈ McNaughton.unitCube n, evalLuk (fun i ↦ ⟨y i, hy i⟩) ψ = 1 := by
  classical
  let f : MVAlgebra.FreeMVAlgebra (Fin n) := MVAlgebra.FreeMVAlgebra.mk (lukToMVTermPoly ψ.neg)
  let mf := MVAlgebra.FreeMVAlgebra.toMcNaughtonFun n f
  let τ := mf.isMcNaughton'.choose
  have hτ_spec := mf.isMcNaughton'.choose_spec
  have hτ_fn : McNaughton.IsMcNaughtonFunction n τ := hτ_spec.1
  have hτ_eq : ∀ x : Fin n → unitInterval, (mf x : ℝ) = τ (fun i ↦ (x i : ℝ)) := hτ_spec.2
  let hτ := (McNaughton.isMcNaughtonFunction_iff.mp hτ_fn).choose_spec
  let cells := hτ.exists_polyhedral_cover_of_cubeZeroLocus.choose
  have hcov : (⋃ S ∈ cells, McNaughton.PolyhedronOfForms S) = McNaughton.cubeZeroLocus n τ :=
    hτ.exists_polyhedral_cover_of_cubeZeroLocus.choose_spec
  change (LinearDNF.ofList (cells.toList.map polyhedronClause)).eval y ↔ _
  simp only [LinearDNF.eval_iff, LinearDNF.toList_ofList, List.mem_map, Finset.mem_toList]
  have hpoly : (∃ cl, (∃ S ∈ cells, polyhedronClause S = cl) ∧ LinearDNF.evalClause cl y) ↔
      y ∈ McNaughton.cubeZeroLocus n τ := by
    rw [← hcov, Set.mem_iUnion₂]
    constructor
    · rintro ⟨_, ⟨S, hS, rfl⟩, hcl⟩
      exact ⟨S, hS, (evalClause_polyhedronClause_iff S y).mp hcl⟩
    · rintro ⟨S, hS, hyS⟩
      exact ⟨polyhedronClause S, ⟨S, hS, rfl⟩, (evalClause_polyhedronClause_iff S y).mpr hyS⟩
  rw [hpoly, McNaughton.mem_cubeZeroLocus_iff]
  constructor
  · rintro ⟨hy, hτ0⟩
    refine ⟨hy, ?_⟩
    let x : Fin n → unitInterval := fun i ↦ ⟨y i, hy i⟩
    have hx_eq : ((evalLuk x ψ.neg : unitInterval) : ℝ) = 0 := by
      have hmf : (mf x : ℝ) = ((evalLuk x ψ.neg : unitInterval) : ℝ) := by
        dsimp only [mf, f]
        rw [MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_apply, MVAlgebra.FreeMVAlgebra.evalCube_mk,
          eval_lukToMVTermPoly]
      rw [← hmf, hτ_eq x]; exact hτ0
    have hneg0 : evalLuk x ψ.neg = 0 := Subtype.ext hx_eq
    rw [evalLuk_neg] at hneg0
    have h1 := congrArg MVAlgebra.mvNeg hneg0
    rwa [MVAlgebra.mvNeg_neg, mvNeg_zero_unitInterval] at h1
  · rintro ⟨hy, hx1⟩
    refine ⟨hy, ?_⟩
    let x : Fin n → unitInterval := fun i ↦ ⟨y i, hy i⟩
    have hneg0 : evalLuk x ψ.neg = 0 := by
      rw [evalLuk_neg, hx1, mvNeg_one_unitInterval]
    have hmf : (mf x : ℝ) = 0 := by
      dsimp only [mf, f]
      rw [MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_apply, MVAlgebra.FreeMVAlgebra.evalCube_mk,
        eval_lukToMVTermPoly, hneg0, Set.Icc.coe_zero]
    rw [← hτ_eq x]; exact hmf

/-- Unit-interval characterization of `lukOneLocusDNF ψ`. -/
theorem evalLuk_eq_one_iff_lukOneLocusDNF {n : ℕ} (ψ : LukFormula (Fin n))
    (x : Fin n → unitInterval) :
    evalLuk x ψ = 1 ↔ (lukOneLocusDNF ψ).eval (fun i ↦ (x i : ℝ)) := by
  rw [eval_lukOneLocusDNF]
  exact ⟨fun hx ↦ ⟨fun i ↦ (x i).2, by simpa using hx⟩, fun ⟨_, hx⟩ ↦ by simpa using hx⟩

/-- First atomic variable occurring in a `LukDeltaFormula V`. -/
def deltaFirstVar {V : Type*} : LukDeltaFormula V → V
  | .var v => v | .imp α _ => deltaFirstVar α | .neg α => deltaFirstVar α
  | .delta α => deltaFirstVar α

/-- List of inner subformulas `β` such that `△β` occurs in a `LukDeltaFormula V`. -/
def deltaSubInners {V : Type*} : LukDeltaFormula V → List (LukDeltaFormula V)
  | .var _ => [] | .imp α β => deltaSubInners α ++ deltaSubInners β
  | .neg α => deltaSubInners α | .delta α => α :: deltaSubInners α

private lemma deltaSubInners_sub_of_mem {V : Type*} :
    ∀ φ β : LukDeltaFormula V, β ∈ deltaSubInners φ →
      ∀ γ ∈ deltaSubInners β, γ ∈ deltaSubInners φ
  | .var _, _, hmem, _, _ => by cases hmem
  | .imp a b, β, hmem, γ, hγ => by
    rcases List.mem_append.mp hmem with ha | hb
    · exact List.mem_append_left _ (deltaSubInners_sub_of_mem a β ha γ hγ)
    · exact List.mem_append_right _ (deltaSubInners_sub_of_mem b β hb γ hγ)
  | .neg a, β, hmem, γ, hγ => deltaSubInners_sub_of_mem a β hmem γ hγ
  | .delta a, β, hmem, γ, hγ => by
    rcases List.mem_cons.mp hmem with rfl | ha
    · exact List.mem_cons_of_mem _ hγ
    · exact List.mem_cons_of_mem _ (deltaSubInners_sub_of_mem a β ha γ hγ)

/-- Substitute Boolean truth constants `topOf v₀` / `botOf v₀` for `△`-subformulas according to
membership in `T`. -/
def substDeltaBool {V : Type*} [DecidableEq V] (T : Finset (LukDeltaFormula V)) (v₀ : V) :
    LukDeltaFormula V → LukFormula V
  | .var v => .var v
  | .imp α β => .imp (substDeltaBool T v₀ α) (substDeltaBool T v₀ β)
  | .neg α => .neg (substDeltaBool T v₀ α)
  | .delta β => if β ∈ T then .topOf v₀ else .botOf v₀

private lemma evalLukDelta_eq_evalLuk_substDeltaBool {V : Type*} [DecidableEq V]
    {D : List (LukDeltaFormula V)} {T : Finset (LukDeltaFormula V)} (v₀ : V)
    (x : V → unitInterval)
    (hT : ∀ β ∈ T, evalLuk x (substDeltaBool T v₀ β) = 1)
    (hF : ∀ β ∈ D, β ∉ T → evalLuk x (substDeltaBool T v₀ β) ≠ 1) :
    ∀ ψ : LukDeltaFormula V, (∀ β ∈ deltaSubInners ψ, β ∈ D) →
      evalLukDelta x ψ = evalLuk x (substDeltaBool T v₀ ψ) := by
  intro ψ hψ
  induction ψ with
  | var _ => rfl
  | imp a b iha ihb =>
    simp only [deltaSubInners, List.mem_append] at hψ
    rw [evalLukDelta_imp, substDeltaBool, evalLuk_imp,
      iha fun y hy ↦ hψ y (Or.inl hy), ihb fun y hy ↦ hψ y (Or.inr hy)]
  | neg a ih => rw [evalLukDelta_neg, substDeltaBool, evalLuk_neg, ih hψ]
  | delta β ih =>
    simp only [deltaSubInners, List.mem_cons] at hψ
    have hβ_in : β ∈ D := hψ β (Or.inl rfl)
    have hβ_eq := ih fun y hy ↦ hψ y (Or.inr hy)
    rw [evalLukDelta_delta, substDeltaBool, hβ_eq]
    by_cases hmem : β ∈ T
    · simp [hmem, hT β hmem]
    · simp [hmem, lukDelta_of_ne_one (hF β hβ_in hmem)]

private lemma evalLuk_substDeltaBool_filter {V : Type*} [DecidableEq V]
    (D : Finset (LukDeltaFormula V)) (v₀ : V) (x : V → unitInterval) :
    let Tx := D.filter fun β ↦ evalLukDelta x β = 1
    ∀ ψ : LukDeltaFormula V, (∀ β ∈ deltaSubInners ψ, β ∈ D) →
      evalLuk x (substDeltaBool Tx v₀ ψ) = evalLukDelta x ψ := by
  intro Tx ψ hψ
  induction ψ with
  | var _ => rfl
  | imp a b iha ihb =>
    simp only [deltaSubInners, List.mem_append] at hψ
    rw [substDeltaBool, evalLuk_imp, evalLukDelta_imp,
      iha fun y hy ↦ hψ y (Or.inl hy), ihb fun y hy ↦ hψ y (Or.inr hy)]
  | neg a ih => rw [substDeltaBool, evalLuk_neg, evalLukDelta_neg, ih hψ]
  | delta β _ =>
    simp only [deltaSubInners, List.mem_cons] at hψ
    have hβD : β ∈ D := hψ β (Or.inl rfl)
    rw [substDeltaBool, evalLukDelta_delta]
    by_cases hx : evalLukDelta x β = 1
    · have hmem : β ∈ Tx := Finset.mem_filter.mpr ⟨hβD, hx⟩
      simp [hmem, hx]
    · have hmem : β ∉ Tx := fun hm ↦ hx (Finset.mem_filter.mp hm).2
      simp [hmem, lukDelta_of_ne_one hx]

/-- Finite conjunction of a list of `LinearDNF n`s. -/
def foldAndDNF {n : ℕ} : List (LinearDNF n) → LinearDNF n
  | [] => LinearDNF.topDNF n
  | d :: ds => LinearDNF.andDNF d (foldAndDNF ds)

/-- Finite disjunction of a list of `LinearDNF n`s. -/
def foldOrDNF {n : ℕ} : List (LinearDNF n) → LinearDNF n
  | [] => LinearDNF.botDNF n
  | d :: ds => LinearDNF.orDNF d (foldOrDNF ds)

private lemma eval_foldAndDNF {n : ℕ} (ds : List (LinearDNF n)) (x : Fin n → ℝ) :
    (foldAndDNF ds).eval x ↔ ∀ d ∈ ds, d.eval x := by
  induction ds with
  | nil =>
    simp only [foldAndDNF, LinearDNF.eval_topDNF, true_iff]
    intro _ hm; cases hm
  | cons d ds ih =>
    simp only [foldAndDNF, LinearDNF.eval_andDNF, ih, List.mem_cons, forall_eq_or_imp]

private lemma eval_foldOrDNF {n : ℕ} (ds : List (LinearDNF n)) (x : Fin n → ℝ) :
    (foldOrDNF ds).eval x ↔ ∃ d ∈ ds, d.eval x := by
  induction ds with
  | nil =>
    simp only [foldOrDNF, LinearDNF.eval_botDNF, false_iff]
    rintro ⟨_, hm, _⟩; cases hm
  | cons d ds ih =>
    simp only [foldOrDNF, LinearDNF.eval_orDNF, ih, List.mem_cons]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨d, Or.inl rfl, h1⟩) (fun ⟨e, he, hx⟩ ↦ ⟨e, Or.inr he, hx⟩),
      fun ⟨e, he, hx⟩ ↦ he.elim (fun h ↦ Or.inl (h ▸ hx)) (fun h ↦ Or.inr ⟨e, h, hx⟩)⟩

/-- Constructive polyhedral `LinearDNF n` characterizing `{y ∈ unitCube n | evalLukDelta y φ = 1}`
for every `φ : LukDeltaFormula (Fin n)`. -/
noncomputable def lukDeltaOneLocusDNF {n : ℕ} (φ : LukDeltaFormula (Fin n)) : LinearDNF n :=
  let i₀ : Fin n := deltaFirstVar φ
  let D : Finset (LukDeltaFormula (Fin n)) := (deltaSubInners φ).toFinset
  let branch (T : Finset (LukDeltaFormula (Fin n))) : LinearDNF n :=
    LinearDNF.andDNF (LinearDNF.cubeDNF n)
      (LinearDNF.andDNF (lukOneLocusDNF (substDeltaBool T i₀ φ))
        (LinearDNF.andDNF
          (foldAndDNF (T.toList.map fun β ↦ lukOneLocusDNF (substDeltaBool T i₀ β)))
          (foldAndDNF ((D \ T).toList.map fun β ↦
            LinearDNF.negDNF (lukOneLocusDNF (substDeltaBool T i₀ β))))))
  foldOrDNF (D.powerset.toList.map branch)

/-- Exact characterization of `lukDeltaOneLocusDNF φ` on all of `Fin n → ℝ`. -/
theorem eval_lukDeltaOneLocusDNF {n : ℕ} (φ : LukDeltaFormula (Fin n)) (y : Fin n → ℝ) :
    (lukDeltaOneLocusDNF φ).eval y ↔
      ∃ hy : y ∈ McNaughton.unitCube n, evalLukDelta (fun i ↦ ⟨y i, hy i⟩) φ = 1 := by
  classical
  let i₀ : Fin n := deltaFirstVar φ
  let D : Finset (LukDeltaFormula (Fin n)) := (deltaSubInners φ).toFinset
  change (foldOrDNF (D.powerset.toList.map _)).eval y ↔ _
  rw [eval_foldOrDNF]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_powerset]
  constructor
  · rintro ⟨_, ⟨T, _, rfl⟩, hy⟩
    simp only [LinearDNF.eval_andDNF, LinearDNF.eval_cubeDNF_iff, eval_foldAndDNF,
      List.mem_map, Finset.mem_toList] at hy
    rcases hy with ⟨hy_cube, hφ_dnf, hT_dnf, hF_dnf⟩
    refine ⟨hy_cube, ?_⟩
    let x : Fin n → unitInterval := fun i ↦ ⟨y i, hy_cube i⟩
    have hφ1 : evalLuk x (substDeltaBool T i₀ φ) = 1 :=
      (evalLuk_eq_one_iff_lukOneLocusDNF _ x).mpr hφ_dnf
    have hT1 : ∀ β ∈ T, evalLuk x (substDeltaBool T i₀ β) = 1 := fun β hβ ↦
      (evalLuk_eq_one_iff_lukOneLocusDNF _ x).mpr (hT_dnf _ ⟨β, hβ, rfl⟩)
    have hF1 : ∀ β ∈ deltaSubInners φ, β ∉ T → evalLuk x (substDeltaBool T i₀ β) ≠ 1 :=
      fun β hβD hnT ↦ by
        have hmem : β ∈ D \ T := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hβD, hnT⟩
        have hneg := hF_dnf _ ⟨β, hmem, rfl⟩
        rw [LinearDNF.eval_negDNF] at hneg
        exact mt (evalLuk_eq_one_iff_lukOneLocusDNF _ x).mp hneg
    rw [evalLukDelta_eq_evalLuk_substDeltaBool i₀ x hT1 hF1 φ fun _ h ↦ h]
    exact hφ1
  · rintro ⟨hy_cube, hx1⟩
    let x : Fin n → unitInterval := fun i ↦ ⟨y i, hy_cube i⟩
    let Tx : Finset (LukDeltaFormula (Fin n)) := D.filter fun β ↦ evalLukDelta x β = 1
    refine ⟨_, ⟨Tx, Finset.filter_subset _ _, rfl⟩, ?_⟩
    simp only [LinearDNF.eval_andDNF, LinearDNF.eval_cubeDNF_iff, eval_foldAndDNF,
      List.mem_map, Finset.mem_toList]
    have hsub_D : ∀ β ∈ D, ∀ γ ∈ deltaSubInners β, γ ∈ D := fun β hβ γ hγ ↦
      List.mem_toFinset.mpr (deltaSubInners_sub_of_mem φ β (List.mem_toFinset.mp hβ) γ hγ)
    have hφ_eq : evalLuk x (substDeltaBool Tx i₀ φ) = evalLukDelta x φ :=
      evalLuk_substDeltaBool_filter D i₀ x φ fun γ hγ ↦ List.mem_toFinset.mpr hγ
    refine ⟨hy_cube, (evalLuk_eq_one_iff_lukOneLocusDNF _ x).mp (hφ_eq.trans hx1), ?_, ?_⟩
    · rintro _ ⟨β, hβ, rfl⟩
      have hm := Finset.mem_filter.mp hβ
      have hβ_eq := evalLuk_substDeltaBool_filter D i₀ x β (hsub_D β hm.1)
      exact (evalLuk_eq_one_iff_lukOneLocusDNF _ x).mp (hβ_eq.trans hm.2)
    · rintro _ ⟨β, hβ, rfl⟩
      have hm := Finset.mem_sdiff.mp hβ
      have hne : evalLukDelta x β ≠ 1 := fun h1 ↦
        hm.2 (Finset.mem_filter.mpr ⟨hm.1, h1⟩)
      have hβ_eq := evalLuk_substDeltaBool_filter D i₀ x β (hsub_D β hm.1)
      rw [LinearDNF.eval_negDNF]
      exact mt (evalLuk_eq_one_iff_lukOneLocusDNF _ x).mpr (by rw [hβ_eq]; exact hne)

/-- Backward `{= 1}`-locus representation theorem for `LukDeltaFormula (Fin n)` on `[0, 1]^n`. -/
theorem evalLukDelta_eq_one_iff_lukDeltaOneLocusDNF {n : ℕ} (φ : LukDeltaFormula (Fin n))
    (x : Fin n → unitInterval) :
    evalLukDelta x φ = 1 ↔ (lukDeltaOneLocusDNF φ).eval (fun i ↦ (x i : ℝ)) := by
  rw [eval_lukDeltaOneLocusDNF]
  exact ⟨fun hx ↦ ⟨fun i ↦ (x i).2, by simpa using hx⟩, fun ⟨_, hx⟩ ↦ by simpa using hx⟩

/-- Existential polyhedral `{= 1}`-locus representation for any `φ : LukDeltaFormula (Fin n)`. -/
theorem exists_linearDNF_evalLukDelta_eq_one_iff (n : ℕ) (φ : LukDeltaFormula (Fin n)) :
    ∃ D : LinearDNF n, ∀ x : Fin n → unitInterval,
      evalLukDelta x φ = 1 ↔ D.eval (fun i ↦ (x i : ℝ)) :=
  ⟨lukDeltaOneLocusDNF φ, evalLukDelta_eq_one_iff_lukDeltaOneLocusDNF φ⟩

end BackwardPolyhedralRepresentation

end Lukasiewicz
