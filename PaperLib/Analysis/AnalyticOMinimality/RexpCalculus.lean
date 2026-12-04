module

public import PaperLib.Analysis.AnalyticOMinimality.RexpChoice
public import PaperLib.Analysis.AnalyticOMinimality.ExpArchVal
public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.PowerValuation
public import PaperLib.Analysis.AnalyticOMinimality.RexpFamily

import PaperLib.Analysis.AnalyticOMinimality.Monotonicity
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# First-Order Definable Calculus and Valuation Interval Scaling in `Th(ℝ_rexp)`

This module builds the first-order definable calculus and interval-scaling infrastructure needed for
the Valuation Property (`ExpValuation`) and Steinitz Exchange (`ExpNoGhost`) in arbitrary models
`M ⊨ Th(ℝ_rexp)`:

1. **Arithmetic Terms, Totalized Functions, and Iterated Choice**:
   * `Real.reNegTerm`, `Real.reDiffTerm`, `Real.reAbsLeForm`, `Real.reAbsLtForm`,
     `Real.substLast2Formula`.
   * `Real.totGraphForm`, `Real.evalTot`: totalizes any `L_rexp`-formula `ψ(a, x, y)` into a total
     function commuting with every `L_rexp`-embedding.
   * `Real.chooseTupleFormula`: iterated canonical definable choice for tuples of witnesses,
     yielding `Real.isEventuallyDefinableFun_of_rexpFormula`.
2. **Interval Helpers & Valuation Scaling**:
   * `Real.IsMOpenInterval.exists_mem_range`, `Real.IsMOpenInterval.exists_Ioo_subset_two`,
     `Real.IsMOpenInterval.exists_openBound_params`.
   * `Real.IsMOpenInterval.ordConnected`,
     `Real.IsMOpenInterval.mul_real_mem_of_not_mem_valMap_range`: any positive `u ∈ I` with
     `valAbs u ∉ (valMap e).range` remains in `I` under multiplication by every positive real `r`.
3. **First-Order Derivatives, Function Combinators & Density**:
   * `Real.hasDerivAtForm`, `Real.isDiffAtForm`, `Real.isDiff2AtForm`, `Real.derivTot`,
     `Real.deriv2Tot`.
   * `Real.negFuncForm`, `Real.scaleFuncForm`, `Real.shiftScaleForm`, `Real.invOnOpenForm`,
     `Real.powDivForm`.
   * `Real.realize_isDiffAtForm_dense_real`, `Real.realize_isDiff2AtForm_dense_real`: every
     `L_rexp`-definable function on `ℝ` is twice differentiable on a dense set.
-/

open scoped Topology
open FirstOrder FirstOrder.Language

namespace Real

private noncomputable abbrev Lr : Language := realExpansion rexpFunctionFamily

private lemma snoc1_0 {α : Type*} (xs : Fin 0 → α) (x0 : α) :
    (Fin.snoc xs x0 : Fin 1 → α) 0 = x0 := rfl

private lemma snoc2_0 {α : Type*} (xs : Fin 0 → α) (x0 x1 : α) :
    (Fin.snoc (Fin.snoc xs x0) x1 : Fin 2 → α) 0 = x0 := rfl

private lemma snoc2_1 {α : Type*} (xs : Fin 0 → α) (x0 x1 : α) :
    (Fin.snoc (Fin.snoc xs x0) x1 : Fin 2 → α) 1 = x1 := rfl

private lemma snoc3_2 {α : Type*} (xs : Fin 0 → α) (x0 x1 x2 : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc xs x0) x1) x2 : Fin 3 → α) 2 = x2 := rfl

private lemma snoc4_2 {α : Type*} (xs : Fin 0 → α) (x0 x1 x2 x3 : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs x0) x1) x2) x3 : Fin 4 → α) 2 = x2 := rfl

private lemma snoc4_3 {α : Type*} (xs : Fin 0 → α) (x0 x1 x2 x3 : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs x0) x1) x2) x3 : Fin 4 → α) 3 = x3 := rfl

private lemma snoc5_0 {α : Type*} (xs : Fin 0 → α) (x0 x1 x2 x3 x4 : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs x0) x1) x2) x3) x4 : Fin 5 → α) 0 =
      x0 := rfl

private lemma snoc5_1 {α : Type*} (xs : Fin 0 → α) (x0 x1 x2 x3 x4 : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs x0) x1) x2) x3) x4 : Fin 5 → α) 1 =
      x1 := rfl

private lemma snoc5_3 {α : Type*} (xs : Fin 0 → α) (x0 x1 x2 x3 x4 : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs x0) x1) x2) x3) x4 : Fin 5 → α) 3 =
      x3 := rfl

private lemma snoc5_4 {α : Type*} (xs : Fin 0 → α) (x0 x1 x2 x3 x4 : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs x0) x1) x2) x3) x4 : Fin 5 → α) 4 =
      x4 := rfl

/-! ### Section 1: Arithmetic Formulas, Totalized Functions, and Iterated Choice -/

section TotalFunctions

public section

/-- Negation term `-t` in `L_rexp` (implemented as `(-1) * t`). -/
noncomputable def reNegTerm {α : Type*} (t : (realExpansion rexpFunctionFamily).Term α) :
    (realExpansion rexpFunctionFamily).Term α :=
  reMulTerm rexpFunctionFamily (reConstTerm rexpFunctionFamily (-1)) t

/-- Subtraction term `t₁ - t₂` in `L_rexp`. -/
noncomputable def reDiffTerm {α : Type*}
    (t₁ t₂ : (realExpansion rexpFunctionFamily).Term α) :
    (realExpansion rexpFunctionFamily).Term α :=
  reAddTerm rexpFunctionFamily t₁ (reNegTerm t₂)

/-- Bounded formula asserting `|t₁| ≤ t₂` in `L_rexp` (`-t₂ ≤ t₁ ∧ t₁ ≤ t₂`). -/
noncomputable def reAbsLeForm {α : Type*} {n : ℕ}
    (t₁ t₂ : (realExpansion rexpFunctionFamily).Term (α ⊕ Fin n)) :
    (realExpansion rexpFunctionFamily).BoundedFormula α n :=
  reLeForm rexpFunctionFamily (reNegTerm t₂) t₁ ⊓ reLeForm rexpFunctionFamily t₁ t₂

/-- Bounded formula asserting `|t₁| < t₂` in `L_rexp` (`-t₂ < t₁ ∧ t₁ < t₂`). -/
noncomputable def reAbsLtForm {α : Type*} {n : ℕ}
    (t₁ t₂ : (realExpansion rexpFunctionFamily).Term (α ⊕ Fin n)) :
    (realExpansion rexpFunctionFamily).BoundedFormula α n :=
  reLtForm rexpFunctionFamily (reNegTerm t₂) t₁ ⊓ reLtForm rexpFunctionFamily t₁ t₂

/-- Realization of `reNegTerm` on `ℝ`. -/
@[simp] lemma realize_reNegTerm_real {α : Type*} (v : α → ℝ)
    (t : (realExpansion rexpFunctionFamily).Term α) :
    (reNegTerm t).realize v = -(t.realize v) := by
  simp only [reNegTerm, realize_reMulTerm, realize_reConstTerm, real_funMap_mul,
    real_funMap_const, neg_one_mul]

/-- Realization of `reNegTerm` on `RexpCarrier K`. -/
@[simp] lemma realize_reNegTerm_rc {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {α : Type*} (v : α → RexpCarrier K)
    (t : (realExpansion rexpFunctionFamily).Term α) :
    (reNegTerm t).realize v = -(t.realize v) := by
  simp only [reNegTerm, realize_reMulTerm, realize_reConstTerm, rc_funMap_mul, rc_funMap_const,
    map_neg, map_one, neg_one_mul]

/-- Realization of `reDiffTerm` on `ℝ`. -/
@[simp] lemma realize_reDiffTerm_real {α : Type*} (v : α → ℝ)
    (t₁ t₂ : (realExpansion rexpFunctionFamily).Term α) :
    (reDiffTerm t₁ t₂).realize v = t₁.realize v - t₂.realize v := by
  simp only [reDiffTerm, realize_reAddTerm, real_funMap_add, realize_reNegTerm_real, sub_eq_add_neg]

/-- Realization of `reDiffTerm` on `RexpCarrier K`. -/
@[simp] lemma realize_reDiffTerm_rc {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {α : Type*} (v : α → RexpCarrier K)
    (t₁ t₂ : (realExpansion rexpFunctionFamily).Term α) :
    (reDiffTerm t₁ t₂).realize v = t₁.realize v - t₂.realize v := by
  simp only [reDiffTerm, realize_reAddTerm, rc_funMap_add, realize_reNegTerm_rc, sub_eq_add_neg]

/-- Realization of `reAbsLeForm` on `ℝ`. -/
@[simp] lemma realize_reAbsLeForm_real {α : Type*} {n : ℕ}
    (t₁ t₂ : (realExpansion rexpFunctionFamily).Term (α ⊕ Fin n))
    (v : α → ℝ) (xs : Fin n → ℝ) :
    (reAbsLeForm t₁ t₂).Realize v xs ↔
      |t₁.realize (Sum.elim v xs)| ≤ t₂.realize (Sum.elim v xs) := by
  simp only [reAbsLeForm, BoundedFormula.realize_inf, realize_reLeForm, real_relMap_le,
    realize_reNegTerm_real, abs_le]

/-- Realization of `reAbsLeForm` on `RexpCarrier K`. -/
@[simp] lemma realize_reAbsLeForm_rc {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {α : Type*} {n : ℕ}
    (t₁ t₂ : (realExpansion rexpFunctionFamily).Term (α ⊕ Fin n))
    (v : α → RexpCarrier K) (xs : Fin n → RexpCarrier K) :
    (reAbsLeForm t₁ t₂).Realize v xs ↔
      |t₁.realize (Sum.elim v xs)| ≤ t₂.realize (Sum.elim v xs) := by
  simp only [reAbsLeForm, BoundedFormula.realize_inf, realize_reLeForm, rc_relMap_le,
    realize_reNegTerm_rc, abs_le]

/-- Realization of `reAbsLtForm` on `ℝ`. -/
@[simp] lemma realize_reAbsLtForm_real {α : Type*} {n : ℕ}
    (t₁ t₂ : (realExpansion rexpFunctionFamily).Term (α ⊕ Fin n))
    (v : α → ℝ) (xs : Fin n → ℝ) :
    (reAbsLtForm t₁ t₂).Realize v xs ↔
      |t₁.realize (Sum.elim v xs)| < t₂.realize (Sum.elim v xs) := by
  simp only [reAbsLtForm, BoundedFormula.realize_inf, realize_reLtForm, real_relMap_le,
    not_le, realize_reNegTerm_real, abs_lt]

/-- Realization of `reAbsLtForm` on `RexpCarrier K`. -/
@[simp] lemma realize_reAbsLtForm_rc {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {α : Type*} {n : ℕ}
    (t₁ t₂ : (realExpansion rexpFunctionFamily).Term (α ⊕ Fin n))
    (v : α → RexpCarrier K) (xs : Fin n → RexpCarrier K) :
    (reAbsLtForm t₁ t₂).Realize v xs ↔
      |t₁.realize (Sum.elim v xs)| < t₂.realize (Sum.elim v xs) := by
  simp only [reAbsLtForm, BoundedFormula.realize_inf, realize_reLtForm, rc_relMap_le,
    not_le, realize_reNegTerm_rc, abs_lt]

/-- Substitutes two terms `t₁, t₂` for the last two variables of
`φ : L.Formula (Fin (k + 2))`. -/
def substLast2Formula {L : Language} {α : Type*} {k n : ℕ}
    (φ : L.Formula (Fin (k + 2))) (g : Fin k → L.Term (α ⊕ Fin n))
    (t₁ t₂ : L.Term (α ⊕ Fin n)) : L.BoundedFormula α n :=
  BoundedFormula.unshiftFormula
    (φ.subst (Fin.lastCases (motive := fun _ ↦ L.Term (α ⊕ Fin n)) t₂
      (Fin.lastCases (motive := fun _ ↦ L.Term (α ⊕ Fin n)) t₁ g)))

/-- Realization of `substLast2Formula`. -/
@[simp] lemma realize_substLast2Formula {L : Language} {M : Type*} [L.Structure M]
    {α : Type*} {k n : ℕ} (φ : L.Formula (Fin (k + 2)))
    (g : Fin k → L.Term (α ⊕ Fin n)) (t₁ t₂ : L.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) :
    (substLast2Formula φ g t₁ t₂).Realize v xs ↔
      φ.Realize (Fin.snoc (Fin.snoc (fun i ↦ (g i).realize (Sum.elim v xs))
        (t₁.realize (Sum.elim v xs))) (t₂.realize (Sum.elim v xs))) := by
  rw [substLast2Formula, BoundedFormula.realize_unshiftFormula]
  change (φ.subst _).Realize (Sum.elim v xs) Fin.elim0 ↔ _
  rw [BoundedFormula.realize_subst]
  have hfn : (fun j : Fin (k + 2) ↦
        (Fin.lastCases (motive := fun _ ↦ L.Term (α ⊕ Fin n)) t₂
          (Fin.lastCases (motive := fun _ ↦ L.Term (α ⊕ Fin n)) t₁ g) j).realize
            (Sum.elim v xs)) =
      Fin.snoc (Fin.snoc (fun i ↦ (g i).realize (Sum.elim v xs))
        (t₁.realize (Sum.elim v xs))) (t₂.realize (Sum.elim v xs)) := by
    ext j
    cases j using Fin.lastCases with
    | last => simp
    | cast j' =>
      cases j' using Fin.lastCases with
      | last => simp
      | cast i => simp
  rw [hfn]
  rfl

/-- **Totalized Graph Formula**: wraps any formula `ψ(a, x, y)` so that for every `(a, x)` it
selects the unique `y` satisfying `ψ(a, x, y)` if one exists, and `0` otherwise. -/
noncomputable def totGraphForm {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2))) :
    (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)) :=
  let g {n : ℕ} : Fin k → Lr.Term (Fin (k + 2) ⊕ Fin n) :=
    fun i ↦ Term.var (Sum.inl i.castSucc.castSucc)
  let vx {n : ℕ} : Lr.Term (Fin (k + 2) ⊕ Fin n) :=
    Term.var (Sum.inl (Fin.last k).castSucc)
  let vy {n : ℕ} : Lr.Term (Fin (k + 2) ⊕ Fin n) :=
    Term.var (Sum.inl (Fin.last (k + 1)))
  let c0 : Lr.Term (Fin (k + 2) ⊕ Fin 0) := reConstTerm rexpFunctionFamily 0
  let uniqAtY : Lr.Formula (Fin (k + 2)) :=
    substLast2Formula ψ g vx vy ⊓
      ((substLast2Formula ψ g vx (Term.var (Sum.inr 0)) ⟹
        (Term.var (Sum.inr 0) : Lr.Term (Fin (k + 2) ⊕ Fin 1)).bdEqual vy).all)
  let hasUniq : Lr.Formula (Fin (k + 2)) :=
    (substLast2Formula ψ g vx (Term.var (Sum.inr 0)) ⊓
      ((substLast2Formula ψ g vx (Term.var (Sum.inr 1)) ⟹
        (Term.var (Sum.inr 1) : Lr.Term (Fin (k + 2) ⊕ Fin 2)).bdEqual
          (Term.var (Sum.inr 0))).all)).ex
  uniqAtY ⊔ (∼hasUniq ⊓ vy.bdEqual c0)

/-- Realization of `totGraphForm` in any `L_rexp`-structure `P`. -/
lemma realize_totGraphForm_iff {P : Type*} [(realExpansion rexpFunctionFamily).Structure P]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → P) (x y : P) :
    (totGraphForm ψ).Realize (Fin.snoc (Fin.snoc a x) y) ↔
      ((ψ.Realize (Fin.snoc (Fin.snoc a x) y) ∧
          ∀ z : P, ψ.Realize (Fin.snoc (Fin.snoc a x) z) → z = y) ∨
        ((¬ ∃ y₀ : P, ψ.Realize (Fin.snoc (Fin.snoc a x) y₀) ∧
            ∀ z : P, ψ.Realize (Fin.snoc (Fin.snoc a x) z) → z = y₀) ∧
          y = Structure.funMap (L := realExpansion rexpFunctionFamily)
            (RealExpansionFunc.constSym 0 :
              (realExpansion rexpFunctionFamily).Functions 0) Fin.elim0)) := by
  rw [Formula.Realize]
  simp only [totGraphForm, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_ex, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_substLast2Formula,
    realize_reConstTerm, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc, snoc1_0, snoc2_0, snoc2_1]

/-- For every `(a, x)` in any `L_rexp`-structure `P`, `totGraphForm ψ` defines a unique output. -/
lemma existsUnique_totGraphForm {P : Type*} [(realExpansion rexpFunctionFamily).Structure P]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → P) (x : P) :
    ∃! y : P, (totGraphForm ψ).Realize (Fin.snoc (Fin.snoc a x) y) := by
  by_cases h : ∃ y₀ : P, ψ.Realize (Fin.snoc (Fin.snoc a x) y₀) ∧
      ∀ z : P, ψ.Realize (Fin.snoc (Fin.snoc a x) z) → z = y₀
  · rcases h with ⟨y₀, hy₀, huniq⟩
    refine ⟨y₀, (realize_totGraphForm_iff ψ a x y₀).mpr (Or.inl ⟨hy₀, huniq⟩), ?_⟩
    intro y hy
    rw [realize_totGraphForm_iff] at hy
    rcases hy with ⟨hyψ, _⟩ | ⟨hn, _⟩
    · exact huniq y hyψ
    · exact (hn ⟨y₀, hy₀, huniq⟩).elim
  · let z0 : P := Structure.funMap (L := realExpansion rexpFunctionFamily)
      (RealExpansionFunc.constSym 0 : (realExpansion rexpFunctionFamily).Functions 0) Fin.elim0
    refine ⟨z0, (realize_totGraphForm_iff ψ a x z0).mpr (Or.inr ⟨h, rfl⟩), fun y hy ↦ ?_⟩
    dsimp only at hy
    rw [realize_totGraphForm_iff] at hy
    rcases hy with ⟨hyψ, huniq⟩ | ⟨_, hy0⟩
    · exact (h ⟨y, hyψ, huniq⟩).elim
    · exact hy0

/-- Totalized function `P → P` evaluated from `ψ(a, x, y)` in any `L_rexp`-structure `P`. -/
noncomputable def evalTot {P : Type*} [(realExpansion rexpFunctionFamily).Structure P]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → P) (x : P) : P :=
  Classical.choose (existsUnique_totGraphForm ψ a x).exists

/-- Specification of `evalTot`. -/
lemma evalTot_spec {P : Type*} [(realExpansion rexpFunctionFamily).Structure P]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → P) (x : P) :
    (totGraphForm ψ).Realize (Fin.snoc (Fin.snoc a x) (evalTot ψ a x)) :=
  Classical.choose_spec (existsUnique_totGraphForm ψ a x).exists

/-- Characterization of `evalTot ψ a x = y`. -/
lemma evalTot_eq_iff {P : Type*} [(realExpansion rexpFunctionFamily).Structure P]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → P) (x y : P) :
    evalTot ψ a x = y ↔ (totGraphForm ψ).Realize (Fin.snoc (Fin.snoc a x) y) := by
  constructor
  · rintro rfl; exact evalTot_spec ψ a x
  · intro hy
    exact (existsUnique_totGraphForm ψ a x).unique (evalTot_spec ψ a x) hy

/-- If `y` is the unique witness of `ψ(a, x, ·)`, then `evalTot ψ a x = y`. -/
lemma evalTot_eq_of_unique {P : Type*} [(realExpansion rexpFunctionFamily).Structure P]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → P) (x y : P) (hy : ψ.Realize (Fin.snoc (Fin.snoc a x) y))
    (huniq : ∀ z : P, ψ.Realize (Fin.snoc (Fin.snoc a x) z) → z = y) :
    evalTot ψ a x = y :=
  (evalTot_eq_iff ψ a x y).mpr ((realize_totGraphForm_iff ψ a x y).mpr (Or.inl ⟨hy, huniq⟩))

/-- `evalTot` commutes with `rexpCarrierHom e` for every `L_rexp`-embedding
`e : M ↪[L_rexp] K`. -/
lemma evalTot_comm_hom {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier M) (x : RexpCarrier M) :
    evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) (rexpCarrierHom e x) =
      rexpCarrierHom e (evalTot ψ a x) := by
  rw [evalTot_eq_iff]
  let tup : Fin (k + 2) → RexpCarrier M := Fin.snoc (Fin.snoc a x) (evalTot ψ a x)
  have hfn : Fin.snoc (Fin.snoc (fun i ↦ rexpCarrierHom e (a i)) (rexpCarrierHom e x))
      (rexpCarrierHom e (evalTot ψ a x)) = fun j ↦ rexpCarrierHom e (tup j) := by
    ext j
    cases j using Fin.lastCases with
    | last => simp [tup]
    | cast j' =>
      cases j' using Fin.lastCases with
      | last => simp [tup]
      | cast i => simp [tup]
  rw [hfn, rexpCarrierHom_realize_iff]
  exact evalTot_spec ψ a x

/-- Every formula-defined function on `(A, +∞)` in `ℝ` is eventually definable in
`rexpOMinimalStructure`. -/
lemma isEventuallyDefinableFun_of_rexpFormula {f : ℝ → ℝ} (A : ℝ)
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin 2))
    (hψ : ∀ x y : ℝ, A < x → (ψ.Realize ![x, y] ↔ y = f x)) :
    rexpOMinimalStructure.IsEventuallyDefinableFun f := by
  refine ⟨A, ?_⟩
  rw [OMinimalStructure.isDefinableFun_iff, rexpOMinimalStructure_isDefinable_iff]
  let χ : Lr.Formula (Fin 2) :=
    reLtForm rexpFunctionFamily (reConstTerm rexpFunctionFamily A)
      (Term.var (Sum.inl (0 : Fin 2))) ⊓ ψ
  refine ⟨((realExpansion rexpFunctionFamily).lhomWithConstants
    (Set.univ : Set ℝ)).onBoundedFormula χ, ?_⟩
  ext z
  have hz : z = ![z 0, z 1] := by
    ext i; fin_cases i <;> rfl
  simp only [Set.mem_ofPred_eq, Formula.Realize, LHom.realize_onBoundedFormula, χ,
    BoundedFormula.realize_inf, realize_reLtForm, realize_reConstTerm, Term.realize_var,
    Sum.elim_inl, real_funMap_const, real_relMap_le, not_le]
  change (A < z 0 ∧ z 1 = f (z 0)) ↔ A < z 0 ∧ ψ.Realize z
  constructor
  · rintro ⟨hA, heq⟩
    refine ⟨hA, ?_⟩
    rw [hz]
    exact (hψ (z 0) (z 1) hA).mpr heq
  · rintro ⟨hA, h⟩
    rw [hz] at h
    exact ⟨hA, (hψ (z 0) (z 1) hA).mp h⟩

/-- Graph of `evalTot ψ a` on `(u, v)` is definable in `rexpOMinimalStructure`. -/
lemma evalTot_isDefinableFun_Ioo_real {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → ℝ) (u v : ℝ) :
    rexpOMinimalStructure.IsDefinableFun {x : Fin 1 → ℝ | x 0 ∈ Set.Ioo u v}
      (fun x ↦ evalTot ψ a (x 0)) := by
  rw [OMinimalStructure.isDefinableFun_iff, rexpOMinimalStructure_isDefinable_iff]
  let g : Fin k → Lr.Term (Fin 2 ⊕ Fin 0) := fun i ↦ reConstTerm rexpFunctionFamily (a i)
  let x0 : Lr.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let y0 : Lr.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
  let χ : Lr.Formula (Fin 2) :=
    reLtForm rexpFunctionFamily (reConstTerm rexpFunctionFamily u) x0 ⊓
      reLtForm rexpFunctionFamily x0 (reConstTerm rexpFunctionFamily v) ⊓
      substLast2Formula (totGraphForm ψ) g x0 y0
  refine ⟨((realExpansion rexpFunctionFamily).lhomWithConstants
    (Set.univ : Set ℝ)).onBoundedFormula χ, ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Formula.Realize, LHom.realize_onBoundedFormula, χ,
    BoundedFormula.realize_inf, realize_reLtForm, realize_reConstTerm, realize_substLast2Formula,
    Term.realize_var, Sum.elim_inl, real_funMap_const, real_relMap_le, not_le, g, x0, y0]
  change ((u < z 0 ∧ z 0 < v) ∧ z 1 = evalTot ψ a (z 0)) ↔
    (u < z 0 ∧ z 0 < v) ∧ (totGraphForm ψ).Realize (Fin.snoc (Fin.snoc a (z 0)) (z 1))
  rw [← evalTot_eq_iff]
  exact ⟨fun ⟨h, he⟩ ↦ ⟨h, he.symm⟩, fun ⟨h, he⟩ ↦ ⟨h, he.symm⟩⟩

end

/-- Helper projecting out the last variable via existential quantification. -/
private noncomputable def exLastFormula {k : ℕ} (φ : Lr.Formula (Fin (k + 1))) :
    Lr.Formula (Fin k) :=
  (substLastFormula φ (fun i ↦ Term.var (Sum.inl i)) (Term.var (Sum.inr 0))).ex

private lemma realize_exLastFormula {P : Type*} [Lr.Structure P] {k : ℕ}
    (φ : Lr.Formula (Fin (k + 1))) (a : Fin k → P) :
    (exLastFormula φ).Realize a ↔ ∃ y : P, φ.Realize (Fin.snoc a y) := by
  rw [Formula.Realize]
  simp only [exLastFormula, BoundedFormula.realize_ex, realize_substLastFormula,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, snoc1_0]

/-- Helper lifting a `Fin k`-formula to `Fin (k + 1)` by ignoring the last variable. -/
private noncomputable def liftInitFormula {k : ℕ} (φ : Lr.Formula (Fin k)) :
    Lr.Formula (Fin (k + 1)) :=
  φ.subst (fun i : Fin k ↦ Term.var i.castSucc)

private lemma realize_liftInitFormula {P : Type*} [Lr.Structure P] {k : ℕ}
    (φ : Lr.Formula (Fin k)) (a : Fin k → P) (y : P) :
    (liftInitFormula φ).Realize (Fin.snoc a y) ↔ φ.Realize a := by
  rw [Formula.Realize, liftInitFormula, BoundedFormula.realize_subst]
  have hfn : (fun i : Fin k ↦ (Term.var i.castSucc : Lr.Term (Fin (k + 1))).realize
      (Fin.snoc a y)) = a := by
    ext i; simp
  rw [hfn]
  rfl

private lemma fin_append_eq_snoc {α : Type*} {k m : ℕ}
    (a : Fin k → α) (w : Fin (m + 1) → α) :
    Fin.append a w = Fin.snoc (Fin.append a (Fin.init w)) (w (Fin.last m)) := by
  ext j
  cases j using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    change Fin.append a w (Fin.last (k + m)) = w (Fin.last m)
    rw [← Fin.natAdd_last, Fin.append_right]
  | cast j' =>
    rw [Fin.snoc_castSucc]
    cases j' using Fin.addCases with
    | left i => rw [Fin.castSucc_castAdd, Fin.append_left, Fin.append_left]
    | right i => rw [Fin.castSucc_natAdd, Fin.append_right, Fin.append_right]; rfl

public section

/-- **Iterated Canonical Definable Choice Formula**: given `φ(a, w)` with `a : Fin k` and
`w : Fin m`, selects a unique canonical tuple `w : Fin m` satisfying `φ(a, w)` whenever one
exists. -/
noncomputable def chooseTupleFormula :
    ∀ {k m : ℕ}, (realExpansion rexpFunctionFamily).Formula (Fin (k + m)) →
      (realExpansion rexpFunctionFamily).Formula (Fin (k + m))
  | _, 0, φ => φ
  | _, _ + 1, φ =>
      liftInitFormula (chooseTupleFormula (exLastFormula φ)) ⊓ rexpChoiceFormula φ

/-- Soundness of `chooseTupleFormula` in any model `P ⊨ Th(ℝ_rexp)`. -/
lemma chooseTupleFormula_sound {P : Type*} [(realExpansion rexpFunctionFamily).Structure P]
    [P ⊨ realExpansionTheory rexpFunctionFamily] :
    ∀ {k m : ℕ} (φ : (realExpansion rexpFunctionFamily).Formula (Fin (k + m)))
      (a : Fin k → P) (w : Fin m → P),
      (chooseTupleFormula φ).Realize (Fin.append a w) → φ.Realize (Fin.append a w)
  | _, 0, _, _, _, h => h
  | _, _ + 1, φ, a, w, h => by
    rw [fin_append_eq_snoc] at h ⊢
    rw [chooseTupleFormula, Formula.realize_inf] at h
    exact rexpChoiceFormula_sound φ _ _ h.2

/-- Existence and uniqueness for `chooseTupleFormula` in any model `P ⊨ Th(ℝ_rexp)`. -/
lemma chooseTupleFormula_exists_unique {P : Type*} [(realExpansion rexpFunctionFamily).Structure P]
    [P ⊨ realExpansionTheory rexpFunctionFamily] :
    ∀ {k m : ℕ} (φ : (realExpansion rexpFunctionFamily).Formula (Fin (k + m)))
      (a : Fin k → P),
      (∃ w : Fin m → P, φ.Realize (Fin.append a w)) →
      ∃! w : Fin m → P, (chooseTupleFormula φ).Realize (Fin.append a w)
  | _, 0, φ, a, ⟨w₀, hw₀⟩ => by
    have heq0 : ∀ w : Fin 0 → P, w = w₀ := fun w ↦ funext fun i ↦ i.elim0
    exact ⟨w₀, hw₀, fun w _ ↦ heq0 w⟩
  | _, m + 1, φ, a, ⟨w₀, hw₀⟩ => by
    have hex_prev : ∃ w : Fin m → P, (exLastFormula φ).Realize (Fin.append a w) := by
      refine ⟨Fin.init w₀, (realize_exLastFormula φ _).mpr ⟨w₀ (Fin.last m), ?_⟩⟩
      rwa [← fin_append_eq_snoc]
    obtain ⟨w₁, hw₁, hw₁_uniq⟩ :=
      chooseTupleFormula_exists_unique (exLastFormula φ) a hex_prev
    have hφ_w₁ : ∃ y : P, φ.Realize (Fin.snoc (Fin.append a w₁) y) :=
      (realize_exLastFormula φ _).mp (chooseTupleFormula_sound (exLastFormula φ) a w₁ hw₁)
    obtain ⟨y₁, hy₁, hy₁_uniq⟩ :=
      rexpChoiceFormula_exists_unique φ (Fin.append a w₁) hφ_w₁
    refine ⟨Fin.snoc w₁ y₁, ?_, fun w hw ↦ ?_⟩
    · dsimp only
      rw [fin_append_eq_snoc, Fin.init_snoc, Fin.snoc_last, chooseTupleFormula,
        Formula.realize_inf, realize_liftInitFormula]
      exact ⟨hw₁, hy₁⟩
    · dsimp only at hw
      rw [fin_append_eq_snoc, chooseTupleFormula, Formula.realize_inf,
        realize_liftInitFormula] at hw
      have hinit : Fin.init w = w₁ := hw₁_uniq (Fin.init w) hw.1
      have hlast : w (Fin.last m) = y₁ := hy₁_uniq (w (Fin.last m)) (hinit ▸ hw.2)
      rw [← Fin.snoc_init_self w, hinit, hlast]

end

end TotalFunctions

/-! ### Section 2: `IsMOpenInterval` Helpers and Valuation Scaling -/

section IntervalScaling

public section

/-- Every `IsMOpenInterval e I` is order-connected. -/
lemma IsMOpenInterval.ordConnected {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    {e : M ↪[realExpansion rexpFunctionFamily] K} {I : Set (RexpCarrier K)}
    (hI : IsMOpenInterval e I) : I.OrdConnected := by
  cases hI with
  | univ => exact Set.ordConnected_univ
  | Iio b => exact Set.ordConnected_Iio
  | Ioi a => exact Set.ordConnected_Ioi
  | Ioo a b _ => exact Set.ordConnected_Ioo

/-- Every `IsMOpenInterval e I` contains at least one point from `rexpCarrierHom e`. -/
lemma IsMOpenInterval.exists_mem_range {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    {e : M ↪[realExpansion rexpFunctionFamily] K} {I : Set (RexpCarrier K)}
    (hI : IsMOpenInterval e I) :
    ∃ m : RexpCarrier M, rexpCarrierHom e m ∈ I := by
  cases hI with
  | univ => exact ⟨0, trivial⟩
  | Iio b =>
    refine ⟨b - 1, ?_⟩
    exact (rexpCarrierHom_strictMono e) (sub_lt_self b zero_lt_one)
  | Ioi a =>
    refine ⟨a + 1, ?_⟩
    exact (rexpCarrierHom_strictMono e) (lt_add_one a)
  | Ioo a b hab =>
    refine ⟨(a + b) / 2, ?_, ?_⟩
    · exact (rexpCarrierHom_strictMono e) (by linarith)
    · exact (rexpCarrierHom_strictMono e) (by linarith)

/-- Given two points `x, y ∈ I` in an `M`-open interval, there is an open interval `(u, v) ⊆ I`
containing both `x` and `y`. -/
lemma IsMOpenInterval.exists_Ioo_subset_two {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    {e : M ↪[realExpansion rexpFunctionFamily] K} {I : Set (RexpCarrier K)}
    (hI : IsMOpenInterval e I) {x y : RexpCarrier K} (hx : x ∈ I) (hy : y ∈ I) :
    ∃ u v : RexpCarrier K, x ∈ Set.Ioo u v ∧ y ∈ Set.Ioo u v ∧ Set.Ioo u v ⊆ I := by
  cases hI with
  | univ =>
    refine ⟨min x y - 1, max x y + 1,
      ⟨by linarith [min_le_left x y], by linarith [le_max_left x y]⟩,
      ⟨by linarith [min_le_right x y], by linarith [le_max_right x y]⟩,
      Set.subset_univ _⟩
  | Iio b =>
    refine ⟨min x y - 1, rexpCarrierHom e b,
      ⟨by linarith [min_le_left x y], hx⟩,
      ⟨by linarith [min_le_right x y], hy⟩, fun _ hs ↦ hs.2⟩
  | Ioi a =>
    refine ⟨rexpCarrierHom e a, max x y + 1,
      ⟨hx, by linarith [le_max_left x y]⟩,
      ⟨hy, by linarith [le_max_right x y]⟩, fun _ hs ↦ hs.1⟩
  | Ioo a b _ =>
    exact ⟨rexpCarrierHom e a, rexpCarrierHom e b, hx, hy, Set.Subset.rfl⟩

/-- Every `IsMOpenInterval e I` is parameterized by four elements `(cLo, u, cHi, v)` of
`RexpCarrier M` via `(ι cLo ≤ 0 ∨ ι u < x) ∧ (ι cHi ≤ 0 ∨ x < ι v)`. -/
lemma IsMOpenInterval.exists_openBound_params {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    {e : M ↪[realExpansion rexpFunctionFamily] K} {I : Set (RexpCarrier K)}
    (hI : IsMOpenInterval e I) :
    ∃ cLo u cHi v : RexpCarrier M, ∀ x : RexpCarrier K,
      x ∈ I ↔ (rexpCarrierHom e cLo ≤ 0 ∨ rexpCarrierHom e u < x) ∧
        (rexpCarrierHom e cHi ≤ 0 ∨ x < rexpCarrierHom e v) := by
  have h1 : ¬ ((1 : RexpCarrier K) ≤ 0) := not_le.mpr zero_lt_one
  cases hI with
  | univ => exact ⟨0, 0, 0, 0, fun _ ↦ by simp⟩
  | Iio b => exact ⟨0, 0, 1, b, fun x ↦ by simp [h1]⟩
  | Ioi a => exact ⟨1, a, 0, 0, fun x ↦ by simp [h1]⟩
  | Ioo a b _ => exact ⟨1, a, 1, b, fun x ↦ by simp [h1]⟩

/-- **Valuation Scaling Stability**: if `u > 0` lies in an `M`-open interval `I` and
`valAbs u ∉ (valMap e).range`, then `rexpRealHom K r * u ∈ I` for every positive real `r`. -/
lemma IsMOpenInterval.mul_real_mem_of_not_mem_valMap_range {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    {e : M ↪[realExpansion rexpFunctionFamily] K} {I : Set (RexpCarrier K)}
    (hI : IsMOpenInterval e I) {u : RexpCarrier K} (hu : 0 < u) (huI : u ∈ I)
    (hval : valAbs u ∉ (valMap e).range) {r : ℝ} (hr : 0 < r) :
    rexpRealHom K r * u ∈ I := by
  have hrK : (0 : RexpCarrier K) < rexpRealHom K r := by
    rw [← map_zero (rexpRealHom K)]
    exact rexpRealHom_strictMono K hr
  let w : RexpCarrier K := rexpRealHom K r * u
  have hw : 0 < w := mul_pos hrK hu
  have hval_w : valAbs w = valAbs u := by
    rw [valAbs_mul hrK.ne' hu.ne', valAbs_rexpRealHom hr.ne', zero_add]
  have hlt_a : ∀ a : RexpCarrier M, rexpCarrierHom e a < u → rexpCarrierHom e a < w := by
    intro a ha
    by_cases ha0 : a ≤ 0
    · have haK : rexpCarrierHom e a ≤ 0 := by
        rw [← map_zero (rexpCarrierHom e)]; exact (rexpCarrierHom_le_iff e _ _).mpr ha0
      exact haK.trans_lt hw
    · have ha_pos : 0 < a := lt_of_not_ge ha0
      have haK_pos : 0 < rexpCarrierHom e a := by
        rw [← map_zero (rexpCarrierHom e)]; exact (rexpCarrierHom_strictMono e) ha_pos
      have hle : valAbs (rexpCarrierHom e a) ≤ valAbs u :=
        valAbs_le_of_abs_le haK_pos.ne' hu.ne'
          (by rw [abs_of_pos haK_pos, abs_of_pos hu]; exact ha.le)
      have hne : valAbs (rexpCarrierHom e a) ≠ valAbs u := fun heq ↦ by
        apply hval
        refine ⟨valAbs a, ?_⟩
        rw [valMap_valAbs e a, heq]
      have hlt : valAbs (rexpCarrierHom e a) < valAbs w := hval_w ▸ lt_of_le_of_ne hle hne
      by_contra hge
      have hle2 : valAbs w ≤ valAbs (rexpCarrierHom e a) :=
        valAbs_le_of_abs_le hw.ne' haK_pos.ne'
          (by rw [abs_of_pos hw, abs_of_pos haK_pos]; exact not_lt.mp hge)
      exact not_lt_of_ge hle2 hlt
  have hgt_b : ∀ b : RexpCarrier M, u < rexpCarrierHom e b → w < rexpCarrierHom e b := by
    intro b hb
    have hbK_pos : 0 < rexpCarrierHom e b := hu.trans hb
    have hb_pos : 0 < b := by
      rw [← (rexpCarrierHom_strictMono e).lt_iff_lt, map_zero]; exact hbK_pos
    have hle : valAbs u ≤ valAbs (rexpCarrierHom e b) :=
      valAbs_le_of_abs_le hu.ne' hbK_pos.ne'
        (by rw [abs_of_pos hu, abs_of_pos hbK_pos]; exact hb.le)
    have hne : valAbs u ≠ valAbs (rexpCarrierHom e b) := fun heq ↦ by
      apply hval
      refine ⟨valAbs b, ?_⟩
      rw [valMap_valAbs e b, ← heq]
    have hlt : valAbs w < valAbs (rexpCarrierHom e b) := hval_w ▸ lt_of_le_of_ne hle hne
    by_contra hge
    have hle2 : valAbs (rexpCarrierHom e b) ≤ valAbs w :=
      valAbs_le_of_abs_le hbK_pos.ne' hw.ne'
        (by rw [abs_of_pos hbK_pos, abs_of_pos hw]; exact not_lt.mp hge)
    exact not_lt_of_ge hle2 hlt
  cases hI with
  | univ => trivial
  | Iio b => exact hgt_b b huI
  | Ioi a => exact hlt_a a huI
  | Ioo a b _ => exact ⟨hlt_a a huI.1, hgt_b b huI.2⟩

end

end IntervalScaling

/-! ### Section 3: First-Order Derivatives, Function Combinators, and Density on `ℝ` -/

section FirstOrderDeriv

public section

/-- First-order ε-δ formula asserting that `evalTot ψ a` has derivative `d` at `x`. -/
noncomputable def hasDerivAtForm {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2))) :
    (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)) :=
  let G := totGraphForm ψ
  let g {n : ℕ} : Fin k → Lr.Term (Fin (k + 2) ⊕ Fin n) :=
    fun i ↦ Term.var (Sum.inl i.castSucc.castSucc)
  let vx {n : ℕ} : Lr.Term (Fin (k + 2) ⊕ Fin n) := Term.var (Sum.inl (Fin.last k).castSucc)
  let vd {n : ℕ} : Lr.Term (Fin (k + 2) ⊕ Fin n) := Term.var (Sum.inl (Fin.last (k + 1)))
  let c0 {n : ℕ} : Lr.Term (Fin (k + 2) ⊕ Fin n) := reConstTerm rexpFunctionFamily 0
  let vy0 {n : ℕ} (h : 0 < n) : Lr.Term (Fin (k + 2) ⊕ Fin n) := Term.var (Sum.inr ⟨0, h⟩)
  let veps {n : ℕ} (h : 1 < n) : Lr.Term (Fin (k + 2) ⊕ Fin n) := Term.var (Sum.inr ⟨1, h⟩)
  let vdel {n : ℕ} (h : 2 < n) : Lr.Term (Fin (k + 2) ⊕ Fin n) := Term.var (Sum.inr ⟨2, h⟩)
  let vs {n : ℕ} (h : 3 < n) : Lr.Term (Fin (k + 2) ⊕ Fin n) := Term.var (Sum.inr ⟨3, h⟩)
  let vys : Lr.Term (Fin (k + 2) ⊕ Fin 5) := Term.var (Sum.inr 4)
  let err5 : Lr.Term (Fin (k + 2) ⊕ Fin 5) :=
    reDiffTerm (reDiffTerm vys (vy0 (by omega)))
      (reMulTerm rexpFunctionFamily vd (reDiffTerm (vs (by omega)) vx))
  let body5 : Lr.BoundedFormula (Fin (k + 2)) 5 :=
    substLast2Formula G g (vs (by omega)) vys ⟹
      ((reLtForm rexpFunctionFamily vx (vs (by omega)) ⟹
          reAbsLeForm err5 (reMulTerm rexpFunctionFamily (veps (by omega))
            (reDiffTerm (vs (by omega)) vx))) ⊓
       (reLtForm rexpFunctionFamily (vs (by omega)) vx ⟹
          reAbsLeForm err5 (reMulTerm rexpFunctionFamily (veps (by omega))
            (reDiffTerm vx (vs (by omega))))))
  let body4 : Lr.BoundedFormula (Fin (k + 2)) 4 :=
    reAbsLtForm (reDiffTerm (vs (by omega)) vx) (vdel (by omega)) ⟹ body5.all
  let body3 : Lr.BoundedFormula (Fin (k + 2)) 3 :=
    reLtForm rexpFunctionFamily c0 (vdel (by omega)) ⊓ body4.all
  let body2 : Lr.BoundedFormula (Fin (k + 2)) 2 :=
    reLtForm rexpFunctionFamily c0 (veps (by omega)) ⟹ body3.ex
  let body1 : Lr.BoundedFormula (Fin (k + 2)) 1 :=
    substLast2Formula G g vx (vy0 (by omega)) ⊓ body2.all
  body1.ex

/-- First-order formula asserting that `evalTot ψ a` is differentiable at `x`. -/
noncomputable def isDiffAtForm {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2))) :
    (realExpansion rexpFunctionFamily).Formula (Fin (k + 1)) :=
  (substLast2Formula (hasDerivAtForm ψ)
    (fun i ↦ Term.var (Sum.inl i.castSucc))
    (Term.var (Sum.inl (Fin.last k))) (Term.var (Sum.inr 0))).ex

/-- First-order formula asserting that both `evalTot ψ a` and its derivative are differentiable at
`x`. -/
noncomputable def isDiff2AtForm {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2))) :
    (realExpansion rexpFunctionFamily).Formula (Fin (k + 1)) :=
  isDiffAtForm ψ ⊓ isDiffAtForm (hasDerivAtForm ψ)

/-- First derivative of `evalTot ψ a` (totalized via `hasDerivAtForm`). -/
noncomputable def derivTot {P : Type*} [(realExpansion rexpFunctionFamily).Structure P]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → P) (x : P) : P :=
  evalTot (hasDerivAtForm ψ) a x

/-- Second derivative of `evalTot ψ a` (totalized via `hasDerivAtForm (hasDerivAtForm ψ)`). -/
noncomputable def deriv2Tot {P : Type*} [(realExpansion rexpFunctionFamily).Structure P]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → P) (x : P) : P :=
  evalTot (hasDerivAtForm (hasDerivAtForm ψ)) a x

/-- Function-level identity `evalTot (hasDerivAtForm ψ) a = derivTot ψ a`. -/
lemma evalTot_hasDerivAtForm_fun {P : Type*} [(realExpansion rexpFunctionFamily).Structure P]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → P) :
    evalTot (hasDerivAtForm ψ) a = derivTot ψ a := by rfl

/-- Function-level identity `derivTot (hasDerivAtForm ψ) a = deriv2Tot ψ a`. -/
lemma derivTot_hasDerivAtForm_fun {P : Type*} [(realExpansion rexpFunctionFamily).Structure P]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → P) :
    derivTot (hasDerivAtForm ψ) a = deriv2Tot ψ a := by rfl

/-- Characterization of `isDiffAtForm` in any `L_rexp`-structure `P`. -/
lemma realize_isDiffAtForm_iff {P : Type*} [(realExpansion rexpFunctionFamily).Structure P]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → P) (x : P) :
    (isDiffAtForm ψ).Realize (Fin.snoc a x) ↔
      ∃ d : P, (hasDerivAtForm ψ).Realize (Fin.snoc (Fin.snoc a x) d) := by
  rw [Formula.Realize]
  simp only [isDiffAtForm, BoundedFormula.realize_ex, realize_substLast2Formula,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, snoc1_0]

/-- Characterization of `isDiff2AtForm` in any `L_rexp`-structure `P`. -/
@[simp] lemma realize_isDiff2AtForm_iff {P : Type*}
    [(realExpansion rexpFunctionFamily).Structure P] {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2))) (v : Fin (k + 1) → P) :
    (isDiff2AtForm ψ).Realize v ↔
      (isDiffAtForm ψ).Realize v ∧ (isDiffAtForm (hasDerivAtForm ψ)).Realize v :=
  Formula.realize_inf

/-- Graph characterization of `derivTot`. -/
lemma derivTot_eq_iff {P : Type*} [(realExpansion rexpFunctionFamily).Structure P]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → P) (x y : P) :
    derivTot ψ a x = y ↔
      (totGraphForm (hasDerivAtForm ψ)).Realize (Fin.snoc (Fin.snoc a x) y) :=
  evalTot_eq_iff (hasDerivAtForm ψ) a x y

/-- Graph characterization of `deriv2Tot`. -/
lemma deriv2Tot_eq_iff {P : Type*} [(realExpansion rexpFunctionFamily).Structure P]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → P) (x y : P) :
    deriv2Tot ψ a x = y ↔
      (totGraphForm (hasDerivAtForm (hasDerivAtForm ψ))).Realize (Fin.snoc (Fin.snoc a x) y) :=
  evalTot_eq_iff (hasDerivAtForm (hasDerivAtForm ψ)) a x y

/-- `derivTot` commutes with `rexpCarrierHom e`. -/
lemma derivTot_comm_hom {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier M) (x : RexpCarrier M) :
    derivTot ψ (fun i ↦ rexpCarrierHom e (a i)) (rexpCarrierHom e x) =
      rexpCarrierHom e (derivTot ψ a x) :=
  evalTot_comm_hom e (hasDerivAtForm ψ) a x

/-- `deriv2Tot` commutes with `rexpCarrierHom e`. -/
lemma deriv2Tot_comm_hom {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier M) (x : RexpCarrier M) :
    deriv2Tot ψ (fun i ↦ rexpCarrierHom e (a i)) (rexpCarrierHom e x) =
      rexpCarrierHom e (deriv2Tot ψ a x) :=
  evalTot_comm_hom e (hasDerivAtForm (hasDerivAtForm ψ)) a x

/-- Realization of `hasDerivAtForm` on `ℝ` coincides with `HasDerivAt`. -/
lemma realize_hasDerivAtForm_real {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → ℝ) (x d : ℝ) :
    (hasDerivAtForm ψ).Realize (Fin.snoc (Fin.snoc a x) d) ↔
      HasDerivAt (evalTot ψ a) d x := by
  have hraw : (hasDerivAtForm ψ).Realize (Fin.snoc (Fin.snoc a x) d) ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ s : ℝ, |s - x| < δ →
        (x < s → |evalTot ψ a s - evalTot ψ a x - d * (s - x)| ≤ ε * (s - x)) ∧
        (s < x → |evalTot ψ a s - evalTot ψ a x - d * (s - x)| ≤ ε * (x - s)) := by
    rw [Formula.Realize]
    simp only [hasDerivAtForm, BoundedFormula.realize_ex, BoundedFormula.realize_all,
      BoundedFormula.realize_inf, BoundedFormula.realize_imp, realize_substLast2Formula,
      realize_reLtForm, realize_reAbsLtForm_real, realize_reAbsLeForm_real,
      realize_reDiffTerm_real, realize_reMulTerm, realize_reConstTerm,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
      real_funMap_const, real_funMap_mul, real_relMap_le, not_le, snoc5_4, ← evalTot_eq_iff]
    constructor
    · rintro ⟨y0, hy0, hall⟩ ε hε
      obtain ⟨δ, hδ, hs⟩ := hall ε hε
      exact ⟨δ, hδ, fun s hsd ↦ hy0 ▸ hs s hsd (evalTot ψ a s) rfl⟩
    · intro h
      refine ⟨evalTot ψ a x, rfl, fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ, hs⟩ := h ε hε
      refine ⟨δ, hδ, fun s hsd ys hys ↦ ?_⟩
      rw [← hys]; exact hs s hsd
  rw [hraw, hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hs⟩ := h (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun s hsne hsd ↦ ?_⟩
    rw [Real.dist_eq] at hsd ⊢
    rw [slope_def_field]
    have hne : s - x ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hsne)
    have hdiv : (evalTot ψ a s - evalTot ψ a x) / (s - x) - d =
        (evalTot ψ a s - evalTot ψ a x - d * (s - x)) / (s - x) := by field_simp [hne]
    rw [hdiv, abs_div, div_lt_iff₀ (abs_pos.mpr hne)]
    rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hsne) with hlt | hgt
    · have h1 := (hs s hsd).2 hlt
      have habs : |s - x| = x - s := by rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
      rw [habs]; nlinarith
    · have h1 := (hs s hsd).1 hgt
      have habs : |s - x| = s - x := abs_of_pos (sub_pos.mpr hgt)
      rw [habs]; nlinarith
  · intro h ε hε
    obtain ⟨δ, hδ, hs⟩ := h ε hε
    refine ⟨δ, hδ, fun s hsd ↦ ⟨fun hgt ↦ ?_, fun hlt ↦ ?_⟩⟩
    · have hsne : s ∈ ({x}ᶜ : Set ℝ) := Set.mem_compl_singleton_iff.mpr hgt.ne'
      have h1 := hs hsne (by rwa [Real.dist_eq])
      rw [Real.dist_eq, slope_def_field] at h1
      have hne : s - x ≠ 0 := (sub_pos.mpr hgt).ne'
      have hdiv : (evalTot ψ a s - evalTot ψ a x) / (s - x) - d =
          (evalTot ψ a s - evalTot ψ a x - d * (s - x)) / (s - x) := by field_simp [hne]
      rw [hdiv, abs_div, div_lt_iff₀ (abs_pos.mpr hne), abs_of_pos (sub_pos.mpr hgt)] at h1
      exact h1.le
    · have hsne : s ∈ ({x}ᶜ : Set ℝ) := Set.mem_compl_singleton_iff.mpr hlt.ne
      have h1 := hs hsne (by rwa [Real.dist_eq])
      rw [Real.dist_eq, slope_def_field] at h1
      have hne : s - x ≠ 0 := (sub_neg.mpr hlt).ne
      have hdiv : (evalTot ψ a s - evalTot ψ a x) / (s - x) - d =
          (evalTot ψ a s - evalTot ψ a x - d * (s - x)) / (s - x) := by field_simp [hne]
      have habs : |s - x| = x - s := by rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
      rw [hdiv, abs_div, div_lt_iff₀ (abs_pos.mpr hne), habs] at h1
      exact h1.le

/-- Realization of `isDiffAtForm` on `ℝ` coincides with `DifferentiableAt ℝ`. -/
lemma realize_isDiffAtForm_real {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → ℝ) (x : ℝ) :
    (isDiffAtForm ψ).Realize (Fin.snoc a x) ↔ DifferentiableAt ℝ (evalTot ψ a) x := by
  rw [realize_isDiffAtForm_iff]
  simp only [realize_hasDerivAtForm_real]
  exact ⟨fun ⟨_, hd⟩ ↦ hd.differentiableAt,
    fun h ↦ ⟨deriv (evalTot ψ a) x, h.hasDerivAt⟩⟩

/-- On `ℝ`, `derivTot ψ a x = deriv (evalTot ψ a) x` whenever differentiable at `x`. -/
lemma derivTot_eq_deriv_real {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → ℝ) {x : ℝ} (hd : DifferentiableAt ℝ (evalTot ψ a) x) :
    derivTot ψ a x = deriv (evalTot ψ a) x :=
  evalTot_eq_of_unique (hasDerivAtForm ψ) a x (deriv (evalTot ψ a) x)
    ((realize_hasDerivAtForm_real ψ a x _).mpr hd.hasDerivAt)
    (fun z hz ↦ ((realize_hasDerivAtForm_real ψ a x z).mp hz).unique hd.hasDerivAt)

/-- On `ℝ`, `deriv2Tot ψ a x = deriv (derivTot ψ a) x` whenever `derivTot ψ a` is
differentiable at `x`. -/
lemma deriv2Tot_eq_deriv_real {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → ℝ) {x : ℝ} (hd : DifferentiableAt ℝ (derivTot ψ a) x) :
    deriv2Tot ψ a x = deriv (derivTot ψ a) x :=
  derivTot_eq_deriv_real (hasDerivAtForm ψ) a hd

/-- Uniqueness of `hasDerivAtForm` in every model `P ⊨ Th(ℝ_rexp)`. -/
lemma hasDerivAtForm_unique_rc {P : Type*} [(realExpansion rexpFunctionFamily).Structure P]
    [P ⊨ realExpansionTheory rexpFunctionFamily] {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier P) (x d₁ d₂ : RexpCarrier P)
    (h1 : (hasDerivAtForm ψ).Realize (Fin.snoc (Fin.snoc a x) d₁))
    (h2 : (hasDerivAtForm ψ).Realize (Fin.snoc (Fin.snoc a x) d₂)) : d₁ = d₂ := by
  let g : Fin k → Lr.Term (Fin (k + 3) ⊕ Fin 0) :=
    fun i ↦ Term.var (Sum.inl i.castSucc.castSucc.castSucc)
  let vx : Lr.Term (Fin (k + 3) ⊕ Fin 0) := Term.var (Sum.inl (Fin.last k).castSucc.castSucc)
  let vd1 : Lr.Term (Fin (k + 3) ⊕ Fin 0) := Term.var (Sum.inl (Fin.last (k + 1)).castSucc)
  let vd2 : Lr.Term (Fin (k + 3) ⊕ Fin 0) := Term.var (Sum.inl (Fin.last (k + 2)))
  let χ : Lr.Formula (Fin (k + 3)) :=
    (substLast2Formula (hasDerivAtForm ψ) g vx vd1 ⊓
      substLast2Formula (hasDerivAtForm ψ) g vx vd2) ⟹ vd1.bdEqual vd2
  have hreal : ∀ z : Fin (k + 3) → ℝ, χ.Realize z := fun z ↦ by
    rw [Formula.Realize]
    simp only [χ, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual, realize_substLast2Formula, Term.realize_var,
      Sum.elim_inl, g, vx, vd1, vd2, realize_hasDerivAtForm_real]
    rintro ⟨hd1, hd2⟩
    exact hd1.unique hd2
  have hP := realize_realExpansionFormula_of_real (F := rexpFunctionFamily)
    (M := RexpCarrier P) χ hreal (Fin.snoc (Fin.snoc (Fin.snoc a x) d₁) d₂)
  rw [Formula.Realize] at hP
  simp only [χ, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, realize_substLast2Formula, Term.realize_var,
    Sum.elim_inl, Fin.snoc_last, Fin.snoc_castSucc, g, vx, vd1, vd2] at hP
  exact hP ⟨h1, h2⟩

/-- In any model `P ⊨ Th(ℝ_rexp)`, if `(hasDerivAtForm ψ).Realize (a, x, d)`, then
`derivTot ψ a x = d`. -/
lemma derivTot_eq_of_hasDerivAtForm {P : Type*}
    [(realExpansion rexpFunctionFamily).Structure P]
    [P ⊨ realExpansionTheory rexpFunctionFamily] {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier P) (x d : RexpCarrier P)
    (hd : (hasDerivAtForm ψ).Realize (Fin.snoc (Fin.snoc a x) d)) :
    derivTot ψ a x = d :=
  evalTot_eq_of_unique (hasDerivAtForm ψ) a x d hd
    (fun z hz ↦ hasDerivAtForm_unique_rc ψ a x z d hz hd)

/-- In any model `P ⊨ Th(ℝ_rexp)`, differentiability at `x` means `hasDerivAtForm` holds at
`derivTot ψ a x`. -/
lemma hasDerivAtForm_derivTot_of_isDiffAt {P : Type*}
    [(realExpansion rexpFunctionFamily).Structure P]
    [P ⊨ realExpansionTheory rexpFunctionFamily] {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier P) {x : RexpCarrier P}
    (hd : (isDiffAtForm ψ).Realize (Fin.snoc a x)) :
    (hasDerivAtForm ψ).Realize (Fin.snoc (Fin.snoc a x) (derivTot ψ a x)) := by
  obtain ⟨d, hd'⟩ := (realize_isDiffAtForm_iff ψ a x).mp hd
  rwa [derivTot_eq_of_hasDerivAtForm ψ a x d hd']

/-- **First-order differentiability density on `ℝ`**: every `L_rexp`-definable function on `ℝ`
is differentiable at some point of every nonempty open interval `(u, v)`. -/
theorem realize_isDiffAtForm_dense_real {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → ℝ) (u v : ℝ) (huv : u < v) :
    ∃ s : ℝ, u < s ∧ s < v ∧ (isDiffAtForm ψ).Realize (Fin.snoc a s) := by
  let f : ℝ → ℝ := evalTot ψ a
  have hdef : rexpOMinimalStructure.IsDefinableFun {x : Fin 1 → ℝ | x 0 ∈ Set.Ioo u v}
      (fun x ↦ f (x 0)) := evalTot_isDefinableFun_Ioo_real ψ a u v
  have hdef1 : rexpOMinimalStructure.lang.IsDefinable₁On Set.univ f (Set.Ioo u v) :=
    ⟨OMinimalStructure.definable_lang_iff.mpr hdef.definable_domain,
      OMinimalStructure.definable_lang_iff.mpr (hdef.of_eq <| Set.ext fun _ ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_graphOn, Fin.init, Fin.castSucc_zero, Fin.last]
        tauto)⟩
  obtain ⟨m, c, hc_mono, hc0, hclast, _, hcells⟩ :=
    FirstOrder.Language.exists_strictMono_partition_Ioo_of_isDefinable₁On huv hdef1
  let u₁ : ℝ := c 0
  let v₁ : ℝ := c (Fin.succ 0)
  have hu₁ : u₁ = u := hc0
  have hv₁_lt : u₁ < v₁ := hc_mono (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
  have hv₁_le : v₁ ≤ v := hclast ▸ hc_mono.monotone (Fin.le_last _)
  have hreg : Set.HasStrictMonotonicityRegimeOn f (Set.Ioo u₁ v₁) := (hcells 0).2
  have hae : ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Set.Ioo u₁ v₁ → DifferentiableAt ℝ f x := by
    have hfrom : ∀ g : ℝ → ℝ, MonotoneOn g (Set.Ioo u₁ v₁) →
        ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.Ioo u₁ v₁ → DifferentiableAt ℝ g x :=
      fun _ hm ↦ hm.ae_differentiableWithinAt_of_mem.mono fun _ hx h ↦
        (hx h).differentiableAt (isOpen_Ioo.mem_nhds h)
    rcases hreg with ⟨C, hC⟩ | hmono | hanti
    · exact hfrom f fun _ hx _ hy _ ↦ by rw [hC _ hx, hC _ hy]
    · exact hfrom f hmono.monotoneOn
    · exact (hfrom (fun x ↦ -f x) fun _ hx _ hy hxy ↦
        neg_le_neg (hanti.antitoneOn hx hy hxy)).mono fun _ hx h ↦ by simpa using (hx h).neg
  by_contra hno
  push Not at hno
  rw [MeasureTheory.ae_iff] at hae
  have hsub : Set.Ioo u₁ v₁ ⊆
      {x : ℝ | ¬ (x ∈ Set.Ioo u₁ v₁ → DifferentiableAt ℝ f x)} := by
    intro s hs
    simp only [Set.mem_ofPred_eq, not_imp]
    refine ⟨hs, ?_⟩
    rw [← realize_isDiffAtForm_real]
    exact hno s (hu₁ ▸ hs.1) (hs.2.trans_le hv₁_le)
  have hzero := MeasureTheory.measure_mono_null hsub hae
  rw [Real.volume_Ioo] at hzero
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hv₁_lt)).ne' hzero

/-- **Second-order differentiability density on `ℝ`**: every `L_rexp`-definable function on `ℝ`
is twice differentiable at some point of every nonempty open interval `(u, v)`. -/
theorem realize_isDiff2AtForm_dense_real {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → ℝ) (u v : ℝ) (huv : u < v) :
    ∃ s : ℝ, u < s ∧ s < v ∧ (isDiff2AtForm ψ).Realize (Fin.snoc a s) := by
  let S : Set ℝ := {t : ℝ | (isDiffAtForm ψ).Realize (Fin.snoc a t)}
  have hS_fupi : S.IsFiniteUnionOfPointsAndIntervals := by
    let ψ₁ : Lr.Formula (Fin 1) :=
      (isDiffAtForm ψ).subst (Fin.lastCases (motive := fun _ ↦ Lr.Term (Fin 1))
        (Term.var (0 : Fin 1)) (fun i : Fin k ↦ reConstTerm rexpFunctionFamily (a i)))
    have hdef : (Set.univ : Set ℝ).Definable₁ (realExpansion rexpFunctionFamily) S := by
      refine ⟨((realExpansion rexpFunctionFamily).lhomWithConstants
        (Set.univ : Set ℝ)).onBoundedFormula ψ₁, ?_⟩
      ext t
      simp only [Set.mem_ofPred_eq, Formula.Realize, LHom.realize_onBoundedFormula, S, ψ₁]
      rw [BoundedFormula.realize_subst]
      have hfn : (fun j : Fin (k + 1) ↦
          (Fin.lastCases (motive := fun _ ↦ Lr.Term (Fin 1)) (Term.var (0 : Fin 1))
            (fun i : Fin k ↦ reConstTerm rexpFunctionFamily (a i)) j).realize t) =
          Fin.snoc a (t 0) := by
        ext j
        cases j using Fin.lastCases with
        | last => simp
        | cast i => simp
      rw [hfn]
    exact isOMinimal_realExpansion_rexp.isFiniteUnionOfPointsAndIntervals_of_definable₁ hdef
  obtain ⟨v', hv'_mem, hv'_cases⟩ := hS_fupi.exists_Ioc_subset_or_disjoint_Ioo huv
  have hv'_sub : Set.Ioo u v' ⊆ S := by
    rcases hv'_cases with hsub | hdisj
    · exact hsub
    · exfalso
      obtain ⟨s, hs1, hs2, hs3⟩ := realize_isDiffAtForm_dense_real ψ a u v' hv'_mem.1
      exact Set.disjoint_left.mp hdisj ⟨hs1, hs2⟩ hs3
  obtain ⟨s, hs1, hs2, hs3⟩ :=
    realize_isDiffAtForm_dense_real (hasDerivAtForm ψ) a u v' hv'_mem.1
  refine ⟨s, hs1, hs2.trans_le hv'_mem.2, ?_⟩
  rw [realize_isDiff2AtForm_iff]
  exact ⟨hv'_sub ⟨hs1, hs2⟩, hs3⟩

/-- Negation combinator: graph of `x ↦ -evalTot ψ a x`. -/
noncomputable def negFuncForm {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2))) :
    (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)) :=
  let g : Fin k → Lr.Term (Fin (k + 2) ⊕ Fin 0) :=
    fun i ↦ Term.var (Sum.inl i.castSucc.castSucc)
  let vx : Lr.Term (Fin (k + 2) ⊕ Fin 0) := Term.var (Sum.inl (Fin.last k).castSucc)
  let vy : Lr.Term (Fin (k + 2) ⊕ Fin 0) := Term.var (Sum.inl (Fin.last (k + 1)))
  substLast2Formula (totGraphForm ψ) g vx (reNegTerm vy)

/-- Evaluation of `negFuncForm` on `ℝ`. -/
@[simp] lemma evalTot_negFuncForm_real {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → ℝ) (x : ℝ) :
    evalTot (negFuncForm ψ) a x = -(evalTot ψ a x) := by
  refine evalTot_eq_of_unique (negFuncForm ψ) a x (-(evalTot ψ a x)) ?_ fun z hz ↦ ?_
  · rw [Formula.Realize, negFuncForm, realize_substLast2Formula]
    simp only [Term.realize_var, Sum.elim_inl, Fin.snoc_last, Fin.snoc_castSucc,
      realize_reNegTerm_real, neg_neg]
    exact evalTot_spec ψ a x
  · rw [Formula.Realize, negFuncForm, realize_substLast2Formula] at hz
    simp only [Term.realize_var, Sum.elim_inl, Fin.snoc_last, Fin.snoc_castSucc,
      realize_reNegTerm_real] at hz
    have h := (evalTot_eq_iff ψ a x (-z)).mpr hz
    linarith

/-- Evaluation of `negFuncForm` in `RexpCarrier K`. -/
@[simp] lemma evalTot_negFuncForm_rc {K : Type*}
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier K) (x : RexpCarrier K) :
    evalTot (negFuncForm ψ) a x = -(evalTot ψ a x) := by
  refine evalTot_eq_of_unique (negFuncForm ψ) a x (-(evalTot ψ a x)) ?_ fun z hz ↦ ?_
  · rw [Formula.Realize, negFuncForm, realize_substLast2Formula]
    simp only [Term.realize_var, Sum.elim_inl, Fin.snoc_last, Fin.snoc_castSucc,
      realize_reNegTerm_rc, neg_neg]
    exact evalTot_spec ψ a x
  · rw [Formula.Realize, negFuncForm, realize_substLast2Formula] at hz
    simp only [Term.realize_var, Sum.elim_inl, Fin.snoc_last, Fin.snoc_castSucc,
      realize_reNegTerm_rc] at hz
    have h := (evalTot_eq_iff ψ a x (-z)).mpr hz
    linarith

/-- Affine input transformation combinator: parameters `(a, c, ε)`, graph of
`x ↦ evalTot ψ a (c + ε * x)`. -/
noncomputable def shiftScaleForm {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2))) :
    (realExpansion rexpFunctionFamily).Formula (Fin (k + 4)) :=
  let g : Fin k → Lr.Term (Fin (k + 4) ⊕ Fin 0) :=
    fun i ↦ Term.var (Sum.inl i.castSucc.castSucc.castSucc.castSucc)
  let vc : Lr.Term (Fin (k + 4) ⊕ Fin 0) :=
    Term.var (Sum.inl (Fin.last k).castSucc.castSucc.castSucc)
  let ve : Lr.Term (Fin (k + 4) ⊕ Fin 0) :=
    Term.var (Sum.inl (Fin.last (k + 1)).castSucc.castSucc)
  let vx : Lr.Term (Fin (k + 4) ⊕ Fin 0) :=
    Term.var (Sum.inl (Fin.last (k + 2)).castSucc)
  let vy : Lr.Term (Fin (k + 4) ⊕ Fin 0) :=
    Term.var (Sum.inl (Fin.last (k + 3)))
  substLast2Formula (totGraphForm ψ) g
    (reAddTerm rexpFunctionFamily vc (reMulTerm rexpFunctionFamily ve vx)) vy

/-- Evaluation of `shiftScaleForm` in `RexpCarrier K`. -/
@[simp] lemma evalTot_shiftScaleForm_rc {K : Type*}
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier K) (c ε x : RexpCarrier K) :
    evalTot (shiftScaleForm ψ) (Fin.snoc (Fin.snoc a c) ε) x = evalTot ψ a (c + ε * x) := by
  refine evalTot_eq_of_unique (shiftScaleForm ψ) (Fin.snoc (Fin.snoc a c) ε) x
    (evalTot ψ a (c + ε * x)) ?_ fun z hz ↦ ?_
  · rw [Formula.Realize, shiftScaleForm, realize_substLast2Formula]
    simp only [realize_reAddTerm, realize_reMulTerm, Term.realize_var, Sum.elim_inl,
      Fin.snoc_last, Fin.snoc_castSucc, rc_funMap_add, rc_funMap_mul]
    exact evalTot_spec ψ a (c + ε * x)
  · rw [Formula.Realize, shiftScaleForm, realize_substLast2Formula] at hz
    simp only [realize_reAddTerm, realize_reMulTerm, Term.realize_var, Sum.elim_inl,
      Fin.snoc_last, Fin.snoc_castSucc, rc_funMap_add, rc_funMap_mul] at hz
    exact ((evalTot_eq_iff ψ a (c + ε * x) z).mpr hz).symm

/-- Output scaling combinator: parameters `(a, c)`, graph of `x ↦ c * evalTot ψ a x`. -/
noncomputable def scaleFuncForm {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2))) :
    (realExpansion rexpFunctionFamily).Formula (Fin (k + 3)) :=
  let g : Fin k → Lr.Term (Fin (k + 3) ⊕ Fin 1) :=
    fun i ↦ Term.var (Sum.inl i.castSucc.castSucc.castSucc)
  let vc : Lr.Term (Fin (k + 3) ⊕ Fin 1) := Term.var (Sum.inl (Fin.last k).castSucc.castSucc)
  let vx : Lr.Term (Fin (k + 3) ⊕ Fin 1) := Term.var (Sum.inl (Fin.last (k + 1)).castSucc)
  let vy : Lr.Term (Fin (k + 3) ⊕ Fin 1) := Term.var (Sum.inl (Fin.last (k + 2)))
  let vz : Lr.Term (Fin (k + 3) ⊕ Fin 1) := Term.var (Sum.inr 0)
  (substLast2Formula (totGraphForm ψ) g vx vz ⊓
    vy.bdEqual (reMulTerm rexpFunctionFamily vc vz)).ex

/-- Evaluation of `scaleFuncForm` on `ℝ`. -/
@[simp] lemma evalTot_scaleFuncForm_real {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → ℝ) (c x : ℝ) :
    evalTot (scaleFuncForm ψ) (Fin.snoc a c) x = c * evalTot ψ a x := by
  refine evalTot_eq_of_unique (scaleFuncForm ψ) (Fin.snoc a c) x (c * evalTot ψ a x) ?_
    fun y hy ↦ ?_
  · rw [Formula.Realize, scaleFuncForm, BoundedFormula.realize_ex]
    refine ⟨evalTot ψ a x, ?_⟩
    simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
      realize_substLast2Formula, realize_reMulTerm, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, real_funMap_mul, snoc1_0]
    exact ⟨evalTot_spec ψ a x, trivial⟩
  · rw [Formula.Realize, scaleFuncForm, BoundedFormula.realize_ex] at hy
    obtain ⟨z, hz⟩ := hy
    simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
      realize_substLast2Formula, realize_reMulTerm, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, real_funMap_mul, snoc1_0] at hz
    have hzeq := (evalTot_eq_iff ψ a x z).mpr hz.1
    rw [hz.2, ← hzeq]

/-- Evaluation of `scaleFuncForm` in `RexpCarrier K`. -/
@[simp] lemma evalTot_scaleFuncForm_rc {K : Type*}
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier K) (c x : RexpCarrier K) :
    evalTot (scaleFuncForm ψ) (Fin.snoc a c) x = c * evalTot ψ a x := by
  refine evalTot_eq_of_unique (scaleFuncForm ψ) (Fin.snoc a c) x (c * evalTot ψ a x) ?_
    fun y hy ↦ ?_
  · rw [Formula.Realize, scaleFuncForm, BoundedFormula.realize_ex]
    refine ⟨evalTot ψ a x, ?_⟩
    simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
      realize_substLast2Formula, realize_reMulTerm, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, rc_funMap_mul, snoc1_0]
    exact ⟨evalTot_spec ψ a x, trivial⟩
  · rw [Formula.Realize, scaleFuncForm, BoundedFormula.realize_ex] at hy
    obtain ⟨z, hz⟩ := hy
    simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
      realize_substLast2Formula, realize_reMulTerm, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, rc_funMap_mul, snoc1_0] at hz
    have hzeq := (evalTot_eq_iff ψ a x z).mpr hz.1
    rw [hz.2, ← hzeq]

/-- Inverse-on-open-interval combinator: parameters `(a, cLo, u, cHi, v)`, graph of the inverse
of `evalTot ψ a` restricted to `{x | (cLo ≤ 0 ∨ u < x) ∧ (cHi ≤ 0 ∨ x < v)}`. -/
noncomputable def invOnOpenForm {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2))) :
    (realExpansion rexpFunctionFamily).Formula (Fin (k + 6)) :=
  let g : Fin k → Lr.Term (Fin (k + 6) ⊕ Fin 0) :=
    fun i ↦ Term.var (Sum.inl i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
  let vcLo : Lr.Term (Fin (k + 6) ⊕ Fin 0) :=
    Term.var (Sum.inl (Fin.last k).castSucc.castSucc.castSucc.castSucc.castSucc)
  let vu : Lr.Term (Fin (k + 6) ⊕ Fin 0) :=
    Term.var (Sum.inl (Fin.last (k + 1)).castSucc.castSucc.castSucc.castSucc)
  let vcHi : Lr.Term (Fin (k + 6) ⊕ Fin 0) :=
    Term.var (Sum.inl (Fin.last (k + 2)).castSucc.castSucc.castSucc)
  let vv : Lr.Term (Fin (k + 6) ⊕ Fin 0) :=
    Term.var (Sum.inl (Fin.last (k + 3)).castSucc.castSucc)
  let vy : Lr.Term (Fin (k + 6) ⊕ Fin 0) :=
    Term.var (Sum.inl (Fin.last (k + 4)).castSucc)
  let vx : Lr.Term (Fin (k + 6) ⊕ Fin 0) :=
    Term.var (Sum.inl (Fin.last (k + 5)))
  let c0 : Lr.Term (Fin (k + 6) ⊕ Fin 0) := reConstTerm rexpFunctionFamily 0
  (reLeForm rexpFunctionFamily vcLo c0 ⊔ reLtForm rexpFunctionFamily vu vx) ⊓
    (reLeForm rexpFunctionFamily vcHi c0 ⊔ reLtForm rexpFunctionFamily vx vv) ⊓
    substLast2Formula (totGraphForm ψ) g vx vy

/-- Realization of `invOnOpenForm` on `ℝ`. -/
lemma realize_invOnOpenForm_real {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → ℝ) (cLo u cHi v y x : ℝ) :
    (invOnOpenForm ψ).Realize
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc a cLo) u) cHi) v) y) x) ↔
      ((cLo ≤ 0 ∨ u < x) ∧ (cHi ≤ 0 ∨ x < v)) ∧ evalTot ψ a x = y := by
  rw [Formula.Realize, invOnOpenForm]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_sup, realize_reLeForm,
    realize_reLtForm, realize_reConstTerm, realize_substLast2Formula, Term.realize_var,
    Sum.elim_inl, Fin.snoc_last, Fin.snoc_castSucc, real_funMap_const, real_relMap_le, not_le,
    ← evalTot_eq_iff]

/-- Power-quotient combinator for `d : ℕ` and `n : ℤ`: graph of
`x ↦ (evalTot ψ a x) ^ d / x ^ n` for `x > 0`. -/
noncomputable def powDivForm {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2))) (d : ℕ) (n : ℤ) :
    (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)) :=
  let g : Fin k → Lr.Term (Fin (k + 2) ⊕ Fin 1) :=
    fun i ↦ Term.var (Sum.inl i.castSucc.castSucc)
  let vx : Lr.Term (Fin (k + 2) ⊕ Fin 1) := Term.var (Sum.inl (Fin.last k).castSucc)
  let vy : Lr.Term (Fin (k + 2) ⊕ Fin 1) := Term.var (Sum.inl (Fin.last (k + 1)))
  let vz : Lr.Term (Fin (k + 2) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let c0 : Lr.Term (Fin (k + 2) ⊕ Fin 1) := reConstTerm rexpFunctionFamily 0
  let eqForm : Lr.BoundedFormula (Fin (k + 2)) 1 :=
    if 0 ≤ n then
      (reMulTerm rexpFunctionFamily vy (rePowTerm rexpFunctionFamily vx n.toNat)).bdEqual
        (rePowTerm rexpFunctionFamily vz d)
    else
      vy.bdEqual (reMulTerm rexpFunctionFamily (rePowTerm rexpFunctionFamily vz d)
        (rePowTerm rexpFunctionFamily vx (-n).toNat))
  (reLtForm rexpFunctionFamily c0 vx ⊓ substLast2Formula (totGraphForm ψ) g vx vz ⊓ eqForm).ex

/-- Evaluation of `powDivForm` on `ℝ` for `x > 0`. -/
lemma evalTot_powDivForm_real {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2))) (d : ℕ) (n : ℤ)
    (a : Fin k → ℝ) {x : ℝ} (hx : 0 < x) :
    evalTot (powDivForm ψ d n) a x = (evalTot ψ a x) ^ d / x ^ n := by
  have hmem : ∀ y : ℝ, (powDivForm ψ d n).Realize (Fin.snoc (Fin.snoc a x) y) ↔
      y = (evalTot ψ a x) ^ d / x ^ n := by
    intro y
    rw [Formula.Realize, powDivForm, BoundedFormula.realize_ex]
    split_ifs with hn
    · simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
        realize_reLtForm, realize_reConstTerm, realize_substLast2Formula, realize_reMulTerm,
        realize_rePowTerm_real, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        Fin.snoc_last, Fin.snoc_castSucc, real_funMap_const, real_funMap_mul,
        real_relMap_le, not_le, snoc1_0, ← evalTot_eq_iff]
      have hpow : x ^ n = x ^ n.toNat := by
        conv_lhs => rw [← Int.toNat_of_nonneg hn]
        exact zpow_natCast x n.toNat
      rw [hpow]
      constructor
      · rintro ⟨z, ⟨_, rfl⟩, heq⟩
        exact (eq_div_iff (pow_pos hx _).ne').mpr heq
      · rintro rfl
        exact ⟨evalTot ψ a x, ⟨hx, rfl⟩, div_mul_cancel₀ _ (pow_pos hx _).ne'⟩
    · simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
        realize_reLtForm, realize_reConstTerm, realize_substLast2Formula, realize_reMulTerm,
        realize_rePowTerm_real, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        Fin.snoc_last, Fin.snoc_castSucc, real_funMap_const, real_funMap_mul,
        real_relMap_le, not_le, snoc1_0, ← evalTot_eq_iff]
      have hneg : 0 ≤ -n := by omega
      have hpow : x ^ n = (x ^ (-n).toNat)⁻¹ := by
        conv_lhs => rw [← neg_neg n, ← Int.toNat_of_nonneg hneg]
        rw [zpow_neg, zpow_natCast]
      rw [hpow, div_inv_eq_mul]
      constructor
      · rintro ⟨z, ⟨_, rfl⟩, heq⟩; exact heq
      · rintro rfl; exact ⟨evalTot ψ a x, ⟨hx, rfl⟩, rfl⟩
  exact evalTot_eq_of_unique (powDivForm ψ d n) a x _ ((hmem _).mpr rfl)
    (fun z hz ↦ (hmem z).mp hz)

/-- Evaluation of `powDivForm` in `RexpCarrier K` for `x > 0`. -/
lemma evalTot_powDivForm_rc {K : Type*}
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2))) (d : ℕ) (n : ℤ)
    (a : Fin k → RexpCarrier K) {x : RexpCarrier K} (hx : 0 < x) :
    evalTot (powDivForm ψ d n) a x = (evalTot ψ a x) ^ d / x ^ n := by
  have hmem : ∀ y : RexpCarrier K, (powDivForm ψ d n).Realize (Fin.snoc (Fin.snoc a x) y) ↔
      y = (evalTot ψ a x) ^ d / x ^ n := by
    intro y
    rw [Formula.Realize, powDivForm, BoundedFormula.realize_ex]
    split_ifs with hn
    · simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
        realize_reLtForm, realize_reConstTerm, realize_substLast2Formula, realize_reMulTerm,
        realize_rePowTerm_rc, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        Fin.snoc_last, Fin.snoc_castSucc, rc_funMap_const, rc_funMap_mul, map_zero,
        rc_relMap_le, not_le, snoc1_0, ← evalTot_eq_iff]
      have hpow : x ^ n = x ^ n.toNat := by
        conv_lhs => rw [← Int.toNat_of_nonneg hn]
        exact zpow_natCast x n.toNat
      rw [hpow]
      constructor
      · rintro ⟨z, ⟨_, rfl⟩, heq⟩
        exact (eq_div_iff (pow_pos hx _).ne').mpr heq
      · rintro rfl
        exact ⟨evalTot ψ a x, ⟨hx, rfl⟩, div_mul_cancel₀ _ (pow_pos hx _).ne'⟩
    · simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
        realize_reLtForm, realize_reConstTerm, realize_substLast2Formula, realize_reMulTerm,
        realize_rePowTerm_rc, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        Fin.snoc_last, Fin.snoc_castSucc, rc_funMap_const, rc_funMap_mul, map_zero,
        rc_relMap_le, not_le, snoc1_0, ← evalTot_eq_iff]
      have hneg : 0 ≤ -n := by omega
      have hpow : x ^ n = (x ^ (-n).toNat)⁻¹ := by
        conv_lhs => rw [← neg_neg n, ← Int.toNat_of_nonneg hneg]
        rw [zpow_neg, zpow_natCast]
      rw [hpow, div_inv_eq_mul]
      constructor
      · rintro ⟨z, ⟨_, rfl⟩, heq⟩; exact heq
      · rintro rfl; exact ⟨evalTot ψ a x, ⟨hx, rfl⟩, rfl⟩
  exact evalTot_eq_of_unique (powDivForm ψ d n) a x _ ((hmem _).mpr rfl)
    (fun z hz ↦ (hmem z).mp hz)

end

end FirstOrderDeriv

end Real
