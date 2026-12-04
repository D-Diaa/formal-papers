module

public import PaperLib.ModelTheory.LinearOrder.AtomicDNF
public import PaperLib.ModelTheory.LinearOrder.EffectiveQE
public import Mathlib.Basic.Real.Basic

import PaperLib.ModelTheory.LinearOrder.IntervalWitness

/-!
# Effective Quantifier Elimination, Completeness, and Decidability of Dense Linear Orders

This module develops syntactic interval formulas, atomic clause partitioning, and sound effective
quantifier elimination procedures for dense linear orders without endpoints in both the strict-order
language `FirstOrder.Language.strictOrder` (`{<}`) and the weak-order language
`FirstOrder.Language.order` (`{≤}`), and deduces model completeness, completeness, complete
axiomatization of nonempty models, computable sentence decision procedures, structure-level
quantifier elimination, and elementary inclusions for `ℚ` and `ℝ`.

## Main declarations

- `FirstOrder.Language.strictDLO.intervalFormula`,
  `FirstOrder.Language.strictDLO.elimIntervalFormula`,
  `FirstOrder.Language.strictDLO.ClausePartition`,
  `FirstOrder.Language.strictDLO.partitionClause`,
  `FirstOrder.Language.strictDLO.elimAtomicClause`,
  `FirstOrder.Language.strictDLO.elimEx`,
  `FirstOrder.Language.strictDLO.effectiveQE`,
  `FirstOrder.Language.dlo.elimEx`,
  `FirstOrder.Language.dlo.effectiveQE`: syntactic interval formulas, atomic clause partitioning,
  and effective quantifier elimination procedures for `strictDLO` (`{<}`) and `dlo` (`{≤}`).
- `FirstOrder.Language.strictDLO.isSound_effectiveQE`,
  `FirstOrder.Language.strictDLO.hasQuantifierElimination`,
  `FirstOrder.Language.strictDLO.isModelComplete`,
  `FirstOrder.Language.strictDLO.isComplete`,
  `FirstOrder.Language.strictDLO.eq_completeTheory`,
  `FirstOrder.Language.strictDLO.decidableModels`,
  `FirstOrder.Language.strictDLO.decidableRealize`: soundness, quantifier elimination, model
  completeness, completeness, complete axiomatization, and sentence decidability in `{<}`.
- `FirstOrder.Language.dlo.isSound_effectiveQE`,
  `FirstOrder.Language.dlo.hasQuantifierElimination`,
  `FirstOrder.Language.dlo.isModelComplete`,
  `FirstOrder.Language.dlo.eq_completeTheory`,
  `FirstOrder.Language.dlo.decidableModels`,
  `FirstOrder.Language.dlo.decidableRealize`: soundness, quantifier elimination, model
  completeness, complete axiomatization, and sentence decidability in `{≤}`.
- `FirstOrder.Language.Structure.hasQuantifierElimination_of_strictDLO`,
  `FirstOrder.Language.Structure.hasQuantifierElimination_of_dlo`,
  `Rat.hasQuantifierElimination_strictOrder`, `Real.hasQuantifierElimination_strictOrder`,
  `Rat.hasQuantifierElimination_order`, `Real.hasQuantifierElimination_order`,
  `Rat.elementaryEmbeddingRealStrictOrder`, `Rat.elementaryEmbeddingRealOrder`,
  `Rat.completeTheory_strictOrder_eq_real`, `Rat.completeTheory_order_eq_real`: structure-level
  quantifier elimination, elementary inclusions `(ℚ, <) ↪ₑ (ℝ, <)` and `(ℚ, ≤) ↪ₑ (ℝ, ≤)`, and
  complete-theory agreement between `ℚ` and `ℝ`.
-/

@[expose] public section

universe u v w w'

namespace FirstOrder.Language

open FirstOrder Structure BoundedFormula

private lemma Term.false_of_constants_isEmpty {L : Language.{u, v}} [IsEmpty L.Constants]
    {α : Type w} [IsEmpty α] : L.Term α → False
  | .var x => isEmptyElim x
  | .func (l := 0) c _ => isEmptyElim c
  | .func (l := _ + 1) _ ts => Term.false_of_constants_isEmpty (ts 0)

namespace Term

/-- In a language with no constant symbols, `L.Term α` is empty whenever `α` is empty. -/
instance instIsEmptyOfConstantsIsEmpty {L : Language.{u, v}} [IsEmpty L.Constants]
    {α : Type w} [IsEmpty α] : IsEmpty (L.Term α) :=
  ⟨false_of_constants_isEmpty⟩

end Term

section ClausePartitionAndIntervalElimination

variable {L : Language.{u, v}} {α : Type w} {M : Type w'} {n : ℕ}

namespace strictDLO

section IntervalFormula

variable [IsStrictOrdered L]

/-- The existential interval formula over `L`:
$\exists x_n\, (\bigwedge_{y \in \mathrm{lower}} y^{\uparrow} < x_n \wedge
  \bigwedge_{z \in \mathrm{upper}} x_n < z^{\uparrow} \wedge
  \bigwedge_{u \in \mathrm{eqs}} x_n = u^{\uparrow})$. -/
def intervalFormula (lower upper eqs : List (L.Term (α ⊕ Fin n))) : L.BoundedFormula α n :=
  (listInf (lower.map (fun y ↦ y.liftSucc.bdLt Term.lastVar)) ⊓
    listInf (upper.map (fun z ↦ (Term.lastVar : L.Term (α ⊕ Fin (n + 1))).bdLt z.liftSucc)) ⊓
    listInf (eqs.map (fun u ↦ (Term.lastVar : L.Term (α ⊕ Fin (n + 1))).bdEqual u.liftSucc))).ex

/-- Definitional expansion of `intervalFormula`. -/
lemma intervalFormula_def (lower upper eqs : List (L.Term (α ⊕ Fin n))) :
    intervalFormula lower upper eqs =
      (listInf (lower.map (fun y ↦ y.liftSucc.bdLt Term.lastVar)) ⊓
        listInf (upper.map (fun z ↦ (Term.lastVar : L.Term (α ⊕ Fin (n + 1))).bdLt z.liftSucc)) ⊓
        listInf (eqs.map
          (fun u ↦ (Term.lastVar : L.Term (α ⊕ Fin (n + 1))).bdEqual u.liftSucc))).ex :=
  rfl

/-- The quantifier-free interval reduction of `intervalFormula`: substitutes `u₀` when
`eqs = u₀ :: _` and forms all pairwise strict inequalities `y < z` when `eqs = []`. -/
def elimIntervalFormula (lower upper eqs : List (L.Term (α ⊕ Fin n))) : L.BoundedFormula α n :=
  match eqs with
  | u₀ :: _ =>
    listInf (lower.map (fun y ↦ y.bdLt u₀)) ⊓
      listInf (upper.map (fun z ↦ u₀.bdLt z)) ⊓
      listInf (eqs.map (fun u ↦ u₀.bdEqual u))
  | [] => listInf (lower.flatMap (fun y ↦ upper.map (fun z ↦ y.bdLt z)))

/-- Definitional expansion of `elimIntervalFormula`. -/
lemma elimIntervalFormula_def (lower upper eqs : List (L.Term (α ⊕ Fin n))) :
    elimIntervalFormula lower upper eqs =
      match eqs with
      | u₀ :: _ =>
        listInf (lower.map (fun y ↦ y.bdLt u₀)) ⊓
          listInf (upper.map (fun z ↦ u₀.bdLt z)) ⊓
          listInf (eqs.map (fun u ↦ u₀.bdEqual u))
      | [] => listInf (lower.flatMap (fun y ↦ upper.map (fun z ↦ y.bdLt z))) :=
  rfl

/-- Without equality constraints, `elimIntervalFormula` forms all pairwise inequalities
`y < z` across `lower` and `upper`. -/
@[simp, grind =]
lemma elimIntervalFormula_nil (lower upper : List (L.Term (α ⊕ Fin n))) :
    elimIntervalFormula lower upper [] =
      listInf (lower.flatMap (fun y ↦ upper.map (fun z ↦ y.bdLt z))) :=
  rfl

/-- With leading equality term `u₀`, `elimIntervalFormula` substitutes `u₀` into all lower, upper,
and equality constraints. -/
@[simp, grind =]
lemma elimIntervalFormula_cons (lower upper : List (L.Term (α ⊕ Fin n)))
    (u₀ : L.Term (α ⊕ Fin n)) (rest : List (L.Term (α ⊕ Fin n))) :
    elimIntervalFormula lower upper (u₀ :: rest) =
      listInf (lower.map (fun y ↦ y.bdLt u₀)) ⊓
        listInf (upper.map (fun z ↦ u₀.bdLt z)) ⊓
        listInf ((u₀ :: rest).map (fun u ↦ u₀.bdEqual u)) :=
  rfl

/-- `elimIntervalFormula lower upper eqs` is quantifier-free. -/
theorem isQF_elimIntervalFormula (lower upper eqs : List (L.Term (α ⊕ Fin n))) :
    (elimIntervalFormula lower upper eqs).IsQF := by
  rcases eqs with _ | ⟨u₀, rest⟩
  · refine IsQF.listInf fun φ hφ ↦ ?_
    simp only [List.mem_flatMap, List.mem_map] at hφ
    rcases hφ with ⟨y, _, z, _, rfl⟩
    exact Term.isQF_bdLt y z
  · refine ((IsQF.listInf ?_).inf (IsQF.listInf ?_)).inf (IsQF.listInf ?_)
    · intro φ hφ; rcases List.mem_map.mp hφ with ⟨y, _, rfl⟩; exact Term.isQF_bdLt y u₀
    · intro φ hφ; rcases List.mem_map.mp hφ with ⟨z, _, rfl⟩; exact Term.isQF_bdLt u₀ z
    · intro φ hφ; rcases List.mem_map.mp hφ with ⟨u, _, rfl⟩; exact (IsAtomic.equal u₀ u).isQF

/-- Realizing `intervalFormula lower upper eqs` holds iff some element `x : M` satisfies all strict
lower bounds, strict upper bounds, and equality constraints. -/
@[grind =]
theorem realize_intervalFormula [LT M] [L.Structure M] [L.StrictOrderedStructure M]
    (lower upper eqs : List (L.Term (α ⊕ Fin n))) (v : α → M) (xs : Fin n → M) :
    (intervalFormula lower upper eqs).Realize v xs ↔
      ∃ x : M,
        (∀ y ∈ lower, y.realize (Sum.elim v xs) < x) ∧
          (∀ z ∈ upper, x < z.realize (Sum.elim v xs)) ∧
          (∀ u ∈ eqs, x = u.realize (Sum.elim v xs)) := by
  simp [intervalFormula, and_assoc]

/-- Realizing `elimIntervalFormula lower upper []` reduces to pairwise strict inequalities
between `lower` and `upper`. -/
lemma realize_elimIntervalFormula_nil [LT M] [L.Structure M] [L.StrictOrderedStructure M]
    (lower upper : List (L.Term (α ⊕ Fin n))) (v : α → M) (xs : Fin n → M) :
    (elimIntervalFormula lower upper []).Realize v xs ↔
      ∀ y ∈ lower, ∀ z ∈ upper, y.realize (Sum.elim v xs) < z.realize (Sum.elim v xs) := by
  simp only [elimIntervalFormula_nil, realize_listInf, List.mem_flatMap, List.mem_map,
    forall_exists_index, and_imp]
  exact ⟨fun h y hy z hz ↦ Term.realize_bdLt.mp (h (y.bdLt z) y hy z hz rfl),
    fun h _ y hy z hz hEq ↦ hEq ▸ Term.realize_bdLt.mpr (h y hy z hz)⟩

/-- In any nonempty dense linear order without endpoints `M` that is a strictly ordered
`L`-structure, `elimIntervalFormula lower upper eqs` realizes the existential interval condition. -/
theorem realize_elimIntervalFormula [LinearOrder M] [DenselyOrdered M] [NoMaxOrder M]
    [NoMinOrder M] [Nonempty M] [L.Structure M] [L.StrictOrderedStructure M]
    (lower upper eqs : List (L.Term (α ⊕ Fin n))) (v : α → M) (xs : Fin n → M) :
    (elimIntervalFormula lower upper eqs).Realize v xs ↔
      ∃ x : M,
        (∀ y ∈ lower, y.realize (Sum.elim v xs) < x) ∧
          (∀ z ∈ upper, x < z.realize (Sum.elim v xs)) ∧
          (∀ u ∈ eqs, x = u.realize (Sum.elim v xs)) := by
  have h := Order.exists_gt_and_lt_and_eq_list
    (lower.map (Term.realize (Sum.elim v xs))) (upper.map (Term.realize (Sum.elim v xs)))
    (eqs.map (Term.realize (Sum.elim v xs)))
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h
  rw [h]
  rcases eqs with _ | ⟨u₀, rest⟩
  · rw [List.map_nil, realize_elimIntervalFormula_nil]
  · simp only [elimIntervalFormula_cons, List.map_cons, realize_inf, realize_listInf, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Term.realize_bdLt, realize_bdEqual,
      List.mem_cons, forall_eq_or_imp, true_and, and_assoc]

/-- Over `strictDLO L`, `intervalFormula lower upper eqs` is semantically equivalent to the
quantifier-free formula `elimIntervalFormula lower upper eqs`. -/
theorem intervalFormula_iff_elimIntervalFormula
    (lower upper eqs : List (L.Term (α ⊕ Fin n))) :
    intervalFormula lower upper eqs ⇔[strictDLO L] elimIntervalFormula lower upper eqs := by
  intro N v xs
  let _ : LinearOrder N := linearOrderOfModelStrictLinearOrder L N
  have _ : L.StrictOrderedStructure N := strictOrderedStructure_ltOfStructure L N
  obtain ⟨_, hDense, hNoMax, hNoMin⟩ := (model_strictDLO_iff (L := L) (M := N)).mp N.is_model
  rw [realize_iff, realize_intervalFormula, realize_elimIntervalFormula]

end IntervalFormula

/-- Accumulator quadruple partitioning an atomic clause in `Language.strictOrder` into lower-bound
terms, upper-bound terms, equality terms, and outer formulas not mentioning `Term.lastVar`. -/
@[ext]
structure ClausePartition (α : Type w) (n : ℕ) where
  /-- Lower-bound terms $y$ from $y < x_n$. -/
  lower : List (Language.strictOrder.Term (α ⊕ Fin n))
  /-- Upper-bound terms $z$ from $x_n < z$. -/
  upper : List (Language.strictOrder.Term (α ⊕ Fin n))
  /-- Equality terms $u$ from $x_n = u$ or $u = x_n$. -/
  eqs : List (Language.strictOrder.Term (α ⊕ Fin n))
  /-- Outer formulas in the clause not mentioning $x_n$ (including `⊥` when $x_n < x_n$ occurs). -/
  xFree : List (Language.strictOrder.BoundedFormula α n)

/-- Classifies a single atomic `Language.strictOrder` formula `δ` over `(α, n + 1)` against the
innermost bound variable `Term.lastVar` and updates `p : ClausePartition α n`. -/
def classifyAtom (δ : Language.strictOrder.BoundedFormula α (n + 1))
    (p : ClausePartition α n) : ClausePartition α n :=
  match δ with
  | .equal t₁ t₂ =>
    match splitLastVar (strictOrder.Term.toVar t₁), splitLastVar (strictOrder.Term.toVar t₂) with
    | none, none => p
    | none, some w₂ => { p with eqs := Term.var w₂ :: p.eqs }
    | some w₁, none => { p with eqs := Term.var w₁ :: p.eqs }
    | some w₁, some w₂ => { p with xFree := (Term.var w₁).bdEqual (Term.var w₂) :: p.xFree }
  | .rel R ts =>
    match R with
    | .lt =>
      match splitLastVar (strictOrder.Term.toVar (ts 0)),
          splitLastVar (strictOrder.Term.toVar (ts 1)) with
      | none, none => { p with xFree := ⊥ :: p.xFree }
      | some w₁, none => { p with lower := Term.var w₁ :: p.lower }
      | none, some w₂ => { p with upper := Term.var w₂ :: p.upper }
      | some w₁, some w₂ => { p with xFree := (Term.var w₁).bdLt (Term.var w₂) :: p.xFree }
  | _ => p

/-- Partitions an atomic clause `c` in `Language.strictOrder` into lower bounds, upper bounds,
equalities, and `x_n`-free formulas. -/
def partitionClause (c : List (Language.strictOrder.BoundedFormula α (n + 1))) :
    ClausePartition α n :=
  c.foldr classifyAtom ⟨[], [], [], []⟩

/-- Definitional expansion of `partitionClause`. -/
lemma partitionClause_def (c : List (Language.strictOrder.BoundedFormula α (n + 1))) :
    partitionClause c = c.foldr classifyAtom ⟨[], [], [], []⟩ := rfl

/-- Partitioning the empty clause yields the empty `ClausePartition`. -/
@[simp, grind =]
lemma partitionClause_nil :
    partitionClause ([] : List (Language.strictOrder.BoundedFormula α (n + 1))) =
      ⟨[], [], [], []⟩ :=
  rfl

/-- Partitioning `δ :: c` classifies `δ` into `partitionClause c`. -/
@[simp, grind =]
lemma partitionClause_cons (δ : Language.strictOrder.BoundedFormula α (n + 1))
    (c : List (Language.strictOrder.BoundedFormula α (n + 1))) :
    partitionClause (δ :: c) = classifyAtom δ (partitionClause c) := rfl

/-- Semantics of a `ClausePartition` at a candidate element `x : M` and valuation `(v, xs)`. -/
def ClausePartition.RealizeAt {M : Type w'} [LT M] [Language.strictOrder.Structure M]
    (p : ClausePartition α n) (v : α → M) (xs : Fin n → M) (x : M) : Prop :=
  (∀ y ∈ p.lower, y.realize (Sum.elim v xs) < x) ∧
    (∀ z ∈ p.upper, x < z.realize (Sum.elim v xs)) ∧
    (∀ u ∈ p.eqs, x = u.realize (Sum.elim v xs)) ∧
    (∀ φ ∈ p.xFree, φ.Realize v xs)

/-- Definitional expansion of `ClausePartition.RealizeAt`. -/
lemma ClausePartition.realizeAt_def {M : Type w'} [LT M] [Language.strictOrder.Structure M]
    (p : ClausePartition α n) (v : α → M) (xs : Fin n → M) (x : M) :
    p.RealizeAt v xs x =
      ((∀ y ∈ p.lower, y.realize (Sum.elim v xs) < x) ∧
        (∀ z ∈ p.upper, x < z.realize (Sum.elim v xs)) ∧
        (∀ u ∈ p.eqs, x = u.realize (Sum.elim v xs)) ∧
        (∀ φ ∈ p.xFree, φ.Realize v xs)) :=
  rfl

/-- Characterization of `ClausePartition.RealizeAt` as conjunction of lower-bound, upper-bound,
equality, and `x`-free constraints. -/
@[grind =]
theorem ClausePartition.realizeAt_iff {M : Type w'} [LT M] [Language.strictOrder.Structure M]
    (p : ClausePartition α n) (v : α → M) (xs : Fin n → M) (x : M) :
    p.RealizeAt v xs x ↔
      (∀ y ∈ p.lower, y.realize (Sum.elim v xs) < x) ∧
        (∀ z ∈ p.upper, x < z.realize (Sum.elim v xs)) ∧
        (∀ u ∈ p.eqs, x = u.realize (Sum.elim v xs)) ∧
        (∀ φ ∈ p.xFree, φ.Realize v xs) :=
  Iff.rfl

section PartitionWitnesses

attribute [local instance] strictOrderStructure

/-- Positive non-vacuity witness for `ClausePartition.RealizeAt` on `ℚ`: the partition with lower
bound `0` and upper bound `2` is realized at `1 : ℚ`. -/
theorem ClausePartition.realizeAt_rat_zero_two :
    (ClausePartition.mk [Term.var (Sum.inr 0)] [Term.var (Sum.inr 1)] [] [] :
      ClausePartition Empty 2).RealizeAt Empty.elim (![0, 2] : Fin 2 → ℚ) (1 : ℚ) := by
  simp only [ClausePartition.realizeAt_iff, List.mem_singleton, forall_eq, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Negative non-tautology witness for `ClausePartition.RealizeAt` on `ℚ`: no rational `x : ℚ`
realizes the partition with lower bound `1` and upper bound `0`. -/
theorem ClausePartition.not_realizeAt_rat_one_zero (x : ℚ) :
    ¬ (ClausePartition.mk [Term.var (Sum.inr 1)] [Term.var (Sum.inr 0)] [] [] :
        ClausePartition Empty 2).RealizeAt Empty.elim (![0, 1] : Fin 2 → ℚ) x := by
  simp only [ClausePartition.realizeAt_iff, List.mem_singleton, forall_eq, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rintro ⟨h1, h0⟩
  have hlt : (1 : ℚ) < 0 := h1.trans h0
  norm_num at hlt

end PartitionWitnesses

/-- Every formula in `(partitionClause c).xFree` is quantifier-free. -/
theorem isQF_xFree_partitionClause (c : List (Language.strictOrder.BoundedFormula α (n + 1))) :
    ∀ φ ∈ (partitionClause c).xFree, φ.IsQF := by
  induction c with
  | nil => simp
  | cons δ c ih =>
    simp only [partitionClause_cons]
    rcases δ with _ | ⟨t₁, t₂⟩ | ⟨R, ts⟩ | _ | _
    · exact ih
    · dsimp only [classifyAtom]
      rcases splitLastVar (strictOrder.Term.toVar t₁) with _ | w₁ <;>
        rcases splitLastVar (strictOrder.Term.toVar t₂) with _ | w₂ <;>
        [exact ih; exact ih; exact ih;
          exact fun φ hφ ↦
            (List.mem_cons.mp hφ).elim (fun h ↦ h ▸ (IsAtomic.equal _ _).isQF) (ih φ)]
    · rcases R with _ | _
      dsimp only [classifyAtom]
      rcases splitLastVar (strictOrder.Term.toVar (ts 0)) with _ | w₁ <;>
        rcases splitLastVar (strictOrder.Term.toVar (ts 1)) with _ | w₂ <;>
        [exact fun φ hφ ↦ (List.mem_cons.mp hφ).elim (fun h ↦ h ▸ isQF_bot) (ih φ);
          exact ih; exact ih;
          exact fun φ hφ ↦ (List.mem_cons.mp hφ).elim (fun h ↦ h ▸ Term.isQF_bdLt _ _) (ih φ)]
    · exact ih
    · exact ih

private lemma realizeAt_classifyAtom_equal {M : Type w'} [LT M] [Language.strictOrder.Structure M]
    (t₁ t₂ : Language.strictOrder.Term (α ⊕ Fin (n + 1))) (p : ClausePartition α n)
    (v : α → M) (xs : Fin n → M) (x : M) :
    (classifyAtom (.equal t₁ t₂) p).RealizeAt v xs x ↔
      (BoundedFormula.equal t₁ t₂).Realize v (Fin.snoc xs x) ∧ p.RealizeAt v xs x := by
  have ht₁ := strictOrder.Term.var_toVar t₁
  have ht₂ := strictOrder.Term.var_toVar t₂
  dsimp only [classifyAtom]
  rcases h₁ : splitLastVar (strictOrder.Term.toVar t₁) with _ | w₁ <;>
    rcases h₂ : splitLastVar (strictOrder.Term.toVar t₂) with _ | w₂
  · rw [splitLastVar_eq_none_iff] at h₁ h₂
    rw [← ht₁, ← ht₂, h₁, h₂]
    simp [Realize]
  · rw [splitLastVar_eq_none_iff] at h₁
    rw [splitLastVar_eq_some_iff] at h₂
    rw [← ht₁, ← ht₂, h₁, ← h₂]
    simp only [ClausePartition.realizeAt_iff, List.mem_cons, forall_eq_or_imp, Term.realize_var,
      Sum.elim_inr, Fin.snoc_last, Realize, sum_elim_snoc_map_castSucc]
    tauto
  · rw [splitLastVar_eq_some_iff] at h₁
    rw [splitLastVar_eq_none_iff] at h₂
    rw [← ht₁, ← ht₂, ← h₁, h₂]
    simp only [ClausePartition.realizeAt_iff, List.mem_cons, forall_eq_or_imp, Term.realize_var,
      Sum.elim_inr, Fin.snoc_last, Realize, sum_elim_snoc_map_castSucc,
      eq_comm (a := Sum.elim v xs w₁)]
    tauto
  · rw [splitLastVar_eq_some_iff] at h₁ h₂
    rw [← ht₁, ← ht₂, ← h₁, ← h₂]
    simp only [ClausePartition.realizeAt_iff, List.mem_cons, forall_eq_or_imp, realize_bdEqual,
      Realize, Term.realize_var, sum_elim_snoc_map_castSucc]
    tauto

private lemma realizeAt_classifyAtom_lt {M : Type w'} [Language.strictOrder.Structure M]
    [hM_mod : M ⊨ strictLinearOrderTheory Language.strictOrder]
    (ts : Fin 2 → Language.strictOrder.Term (α ⊕ Fin (n + 1))) (p : ClausePartition α n)
    (v : α → M) (xs : Fin n → M) (x : M) :
    @ClausePartition.RealizeAt α n M (ltOfStructure Language.strictOrder M) _
        (classifyAtom (BoundedFormula.rel StrictOrderRel.lt ts) p) v xs x ↔
      (BoundedFormula.rel StrictOrderRel.lt ts).Realize v (Fin.snoc xs x) ∧
        @ClausePartition.RealizeAt α n M (ltOfStructure Language.strictOrder M) _ p v xs x := by
  let _ : LT M := ltOfStructure Language.strictOrder M
  have _ := strictOrderedStructure_ltOfStructure Language.strictOrder M
  have hM : IsStrictTotalOrder M (· < ·) := model_strictLinearOrderTheory_iff.mp hM_mod
  have hts : (BoundedFormula.rel StrictOrderRel.lt ts).Realize v (Fin.snoc xs x) ↔
      (ts 0).realize (Sum.elim v (Fin.snoc xs x)) <
        (ts 1).realize (Sum.elim v (Fin.snoc xs x)) := by
    have h2 : ts = ![ts 0, ts 1] := by ext ⟨_ | _ | _, hi⟩ <;> [rfl; rfl; omega]
    conv_lhs => rw [h2]
    exact Term.realize_bdLt
  rw [hts]
  have ht₀ := strictOrder.Term.var_toVar (ts 0)
  have ht₁ := strictOrder.Term.var_toVar (ts 1)
  dsimp only [classifyAtom]
  rcases h₀ : splitLastVar (strictOrder.Term.toVar (ts 0)) with _ | w₀ <;>
    rcases h₁ : splitLastVar (strictOrder.Term.toVar (ts 1)) with _ | w₁
  · rw [splitLastVar_eq_none_iff] at h₀ h₁
    rw [← ht₀, ← ht₁, h₀, h₁]
    simp [ClausePartition.realizeAt_iff, hM.irrefl]
  · rw [splitLastVar_eq_none_iff] at h₀
    rw [splitLastVar_eq_some_iff] at h₁
    rw [← ht₀, ← ht₁, h₀, ← h₁]
    simp only [ClausePartition.realizeAt_iff, List.mem_cons, forall_eq_or_imp, Term.realize_var,
      Sum.elim_inr, Fin.snoc_last, sum_elim_snoc_map_castSucc]
    tauto
  · rw [splitLastVar_eq_some_iff] at h₀
    rw [splitLastVar_eq_none_iff] at h₁
    rw [← ht₀, ← ht₁, ← h₀, h₁]
    simp only [ClausePartition.realizeAt_iff, List.mem_cons, forall_eq_or_imp, Term.realize_var,
      Sum.elim_inr, Fin.snoc_last, sum_elim_snoc_map_castSucc]
    tauto
  · rw [splitLastVar_eq_some_iff] at h₀ h₁
    rw [← ht₀, ← ht₁, ← h₀, ← h₁]
    simp only [ClausePartition.realizeAt_iff, List.mem_cons, forall_eq_or_imp, Term.realize_bdLt,
      Term.realize_var, sum_elim_snoc_map_castSucc]
    tauto

/-- For any atomic clause `c` in `Language.strictOrder`, realizing `partitionClause c` at `x : M` in
any model `M ⊨ strictLinearOrderTheory Language.strictOrder` is equivalent to realizing `listInf c`
at `Fin.snoc xs x`. -/
theorem realizeAt_partitionClause {M : Type w'} [Language.strictOrder.Structure M]
    [M ⊨ strictLinearOrderTheory Language.strictOrder]
    {c : List (Language.strictOrder.BoundedFormula α (n + 1))} (hc : ∀ δ ∈ c, δ.IsAtomic)
    (v : α → M) (xs : Fin n → M) (x : M) :
    @ClausePartition.RealizeAt α n M (ltOfStructure Language.strictOrder M) _
        (partitionClause c) v xs x ↔
      (listInf c).Realize v (Fin.snoc xs x) := by
  induction c with
  | nil => simp [ClausePartition.realizeAt_iff, partitionClause]
  | cons δ c ih =>
    have hδ := hc δ List.mem_cons_self
    have hc' : ∀ χ ∈ c, χ.IsAtomic := fun χ hχ ↦ hc χ (List.mem_cons_of_mem δ hχ)
    simp only [partitionClause_cons, listInf_cons, realize_inf]
    rw [← ih hc']
    cases hδ with
    | equal t₁ t₂ =>
      exact @realizeAt_classifyAtom_equal α n M (ltOfStructure Language.strictOrder M) _
        t₁ t₂ (partitionClause c) v xs x
    | @rel k R ts =>
      rcases R with _ | _
      exact realizeAt_classifyAtom_lt ts (partitionClause c) v xs x

/-- Eliminates the existential quantifier from an atomic clause `c` in `Language.strictOrder` via
`partitionClause` and `elimIntervalFormula`. -/
def elimAtomicClause (c : List (Language.strictOrder.BoundedFormula α (n + 1))) :
    Language.strictOrder.BoundedFormula α n :=
  let p := partitionClause c
  elimIntervalFormula p.lower p.upper p.eqs ⊓ listInf p.xFree

/-- Definitional expansion of `elimAtomicClause`. -/
lemma elimAtomicClause_def (c : List (Language.strictOrder.BoundedFormula α (n + 1))) :
    elimAtomicClause c =
      elimIntervalFormula (partitionClause c).lower (partitionClause c).upper
        (partitionClause c).eqs ⊓ listInf (partitionClause c).xFree :=
  rfl

/-- `elimAtomicClause c` is quantifier-free for every clause `c`. -/
theorem isQF_elimAtomicClause (c : List (Language.strictOrder.BoundedFormula α (n + 1))) :
    (elimAtomicClause c).IsQF :=
  (isQF_elimIntervalFormula _ _ _).inf (IsQF.listInf (isQF_xFree_partitionClause c))

/-- For any atomic clause `c` in `Language.strictOrder`, `(listInf c).ex` is equivalent over
`strictDLO Language.strictOrder` to `elimAtomicClause c`. -/
theorem ex_listInf_iff_elimAtomicClause
    {c : List (Language.strictOrder.BoundedFormula α (n + 1))} (hc : ∀ δ ∈ c, δ.IsAtomic) :
    (listInf c).ex ⇔[strictDLO Language.strictOrder] elimAtomicClause c := by
  intro N v xs
  let _ : LT N := ltOfStructure Language.strictOrder N
  have _ := strictOrderedStructure_ltOfStructure Language.strictOrder N
  let p := partitionClause c
  have hint := (intervalFormula_iff_elimIntervalFormula p.lower p.upper p.eqs).realize_bd_iff
    (M := N) (v := v) (xs := xs)
  rw [realize_iff, realize_ex, elimAtomicClause, realize_inf, ← hint, realize_intervalFormula,
    realize_listInf]
  simp_rw [← realizeAt_partitionClause hc v xs, ClausePartition.realizeAt_iff]
  exact ⟨fun ⟨x, h1, h2, h3, h4⟩ ↦ ⟨⟨x, h1, h2, h3⟩, h4⟩,
    fun ⟨⟨x, h1, h2, h3⟩, h4⟩ ↦ ⟨x, h1, h2, h3, h4⟩⟩

/-- Computable single-existential quantifier elimination operator for
`strictDLO Language.strictOrder`. -/
def elimEx (ψ : Language.strictOrder.BoundedFormula α (n + 1)) :
    Language.strictOrder.BoundedFormula α n :=
  elimExFromClause elimAtomicClause ψ

/-- Definitional expansion of `strictDLO.elimEx`. -/
lemma elimEx_def (ψ : Language.strictOrder.BoundedFormula α (n + 1)) :
    elimEx ψ = elimExFromClause elimAtomicClause ψ := rfl

/-- `strictDLO.elimEx ψ` is quantifier-free for every bounded formula `ψ`. -/
theorem isQF_elimEx (ψ : Language.strictOrder.BoundedFormula α (n + 1)) : (elimEx ψ).IsQF :=
  isQF_elimExFromClause elimAtomicClause isQF_elimAtomicClause ψ

/-- For every quantifier-free formula `ψ`, `ψ.ex` is semantically equivalent over
`strictDLO Language.strictOrder` to `strictDLO.elimEx ψ`. -/
theorem iff_elimEx {ψ : Language.strictOrder.BoundedFormula α (n + 1)} (hψ : ψ.IsQF) :
    ψ.ex ⇔[strictDLO Language.strictOrder] elimEx ψ :=
  iff_elimExFromClause strictOrder.rel_eq_ltSymb Set.subset_union_left elimAtomicClause
    (fun _ hc ↦ ex_listInf_iff_elimAtomicClause hc) hψ

/-- Bundled computable `EffectiveQE` procedure for `strictDLO Language.strictOrder`. -/
def effectiveQE : (strictDLO Language.strictOrder).EffectiveQE :=
  Theory.EffectiveQE.ofElimEx elimEx
    (fun t₁ _ ↦ isEmptyElim t₁) (fun {l} _ ts ↦ match l with | 2 => isEmptyElim (ts 0))

/-- Definitional expansion of `strictDLO.effectiveQE`. -/
lemma effectiveQE_def :
    effectiveQE =
      Theory.EffectiveQE.ofElimEx (T := strictDLO Language.strictOrder) elimEx
        (fun t₁ _ ↦ isEmptyElim t₁) (fun {l} _ ts ↦ match l with | 2 => isEmptyElim (ts 0)) :=
  rfl

/-- `strictDLO.effectiveQE` is sound over `strictDLO Language.strictOrder`. -/
theorem isSound_effectiveQE : effectiveQE.IsSound :=
  Theory.EffectiveQE.IsSound.ofElimEx elimEx
    (fun ψ _ ↦ isQF_elimEx ψ) (fun _ hψ ↦ iff_elimEx hψ)
    (fun t₁ _ ↦ isEmptyElim t₁) (fun {l} _ ts ↦ match l with | 2 => isEmptyElim (ts 0))
    (fun t₁ _ _ ↦ isEmptyElim t₁)
    (fun {l} R ts _ ↦ match l, R with | 2, .lt => isEmptyElim (ts 0))

/-- The theory `strictDLO Language.strictOrder` admits quantifier elimination. -/
theorem hasQuantifierElimination :
    (strictDLO Language.strictOrder).HasQuantifierElimination :=
  effectiveQE.hasQuantifierElimination isSound_effectiveQE

/-- The theory `strictDLO Language.strictOrder` is model-complete. -/
theorem isModelComplete : (strictDLO Language.strictOrder).IsModelComplete :=
  hasQuantifierElimination.isModelComplete

end strictDLO

namespace dlo

/-- Computable single-existential quantifier elimination operator for `Language.order.dlo`, defined
by conjugating `strictDLO.elimEx` across the `{≤} ↔ {<}` bi-translation. -/
def elimEx (ψ : Language.order.BoundedFormula α (n + 1)) :
    Language.order.BoundedFormula α n :=
  (strictDLO.elimEx ψ.orderToStrictOrder).strictOrderToOrder

/-- Definitional expansion of `dlo.elimEx`. -/
lemma elimEx_def (ψ : Language.order.BoundedFormula α (n + 1)) :
    elimEx ψ = (strictDLO.elimEx ψ.orderToStrictOrder).strictOrderToOrder := rfl

/-- `dlo.elimEx ψ` is quantifier-free for every bounded formula `ψ`. -/
theorem isQF_elimEx (ψ : Language.order.BoundedFormula α (n + 1)) : (elimEx ψ).IsQF :=
  (strictDLO.isQF_elimEx ψ.orderToStrictOrder).strictOrderToOrder

/-- For every quantifier-free formula `ψ` in `Language.order`, `ψ.ex` is semantically equivalent
over `Language.order.dlo` to `dlo.elimEx ψ`. -/
theorem iff_elimEx {ψ : Language.order.BoundedFormula α (n + 1)} (hψ : ψ.IsQF) :
    ψ.ex ⇔[Language.order.dlo] elimEx ψ := by
  classical
  intro N v xs
  let _ : LinearOrder N := Language.order.linearOrderOfModels N
  let _ : Language.strictOrder.Structure N := strictOrderStructure N
  have _ := strictOrderedStructure_strictOrderStructure N
  have _ : DenselyOrdered N := Language.order.denselyOrdered_of_dlo N
  have _ : NoTopOrder N := Language.order.noTopOrder_of_dlo N
  have _ : NoBotOrder N := Language.order.noBotOrder_of_dlo N
  have _ : NoMaxOrder N := NoTopOrder.to_noMaxOrder N
  have _ : NoMinOrder N := NoBotOrder.to_noMinOrder N
  have _ : (N : Type _) ⊨ strictDLO Language.strictOrder := inferInstance
  have hstrict :=
    Theory.ModelsBoundedFormula.realize_boundedFormula (strictDLO.iff_elimEx hψ.orderToStrictOrder)
      (N : Type _) (v := v) (xs := xs)
  rw [BoundedFormula.realize_iff] at hstrict ⊢
  rw [dlo.elimEx, BoundedFormula.realize_strictOrderToOrder, ← hstrict, BoundedFormula.realize_ex,
    BoundedFormula.realize_ex]
  exact exists_congr fun a ↦ (BoundedFormula.realize_orderToStrictOrder ψ v (Fin.snoc xs a)).symm

/-- Bundled computable `EffectiveQE` procedure for `Language.order.dlo`. -/
def effectiveQE : Language.order.dlo.EffectiveQE :=
  Theory.EffectiveQE.ofElimEx elimEx
    (fun t₁ _ ↦ isEmptyElim t₁) (fun {l} _ ts ↦ match l with | 2 => isEmptyElim (ts 0))

/-- Definitional expansion of `dlo.effectiveQE`. -/
lemma effectiveQE_def :
    effectiveQE =
      Theory.EffectiveQE.ofElimEx (T := Language.order.dlo) elimEx
        (fun t₁ _ ↦ isEmptyElim t₁) (fun {l} _ ts ↦ match l with | 2 => isEmptyElim (ts 0)) :=
  rfl

/-- `dlo.effectiveQE` is sound over `Language.order.dlo`. -/
theorem isSound_effectiveQE : effectiveQE.IsSound :=
  Theory.EffectiveQE.IsSound.ofElimEx elimEx
    (fun ψ _ ↦ isQF_elimEx ψ) (fun _ hψ ↦ iff_elimEx hψ)
    (fun t₁ _ ↦ isEmptyElim t₁) (fun {l} _ ts ↦ match l with | 2 => isEmptyElim (ts 0))
    (fun t₁ _ _ ↦ isEmptyElim t₁)
    (fun {l} R ts _ ↦ match l, R with | 2, .le => isEmptyElim (ts 0))

/-- The theory `Language.order.dlo` of dense linear orders without endpoints in `{≤}` admits
quantifier elimination. -/
theorem hasQuantifierElimination : Language.order.dlo.HasQuantifierElimination :=
  effectiveQE.hasQuantifierElimination isSound_effectiveQE

/-- The theory `Language.order.dlo` is model-complete. -/
theorem isModelComplete : Language.order.dlo.IsModelComplete :=
  hasQuantifierElimination.isModelComplete

end dlo

end ClausePartitionAndIntervalElimination

section EmbeddingsAndStandardModels

/-- Canonical `Language.order`-embedding induced by an order embedding `e : M ↪o N` between ordered
structures. -/
def order.embeddingOfOrderEmbedding {M N : Type*} [LE M] [LE N]
    [Language.Structure Language.order M] [OrderedStructure Language.order M]
    [Language.Structure Language.order N] [OrderedStructure Language.order N]
    (e : M ↪o N) : M ↪[Language.order] N :=
  StrongHomClass.toEmbedding e

/-- Coercing `order.embeddingOfOrderEmbedding e` to a function recovers `e`. -/
@[simp, grind =]
theorem order.coe_embeddingOfOrderEmbedding {M N : Type*} [LE M] [LE N]
    [Language.Structure Language.order M] [OrderedStructure Language.order M]
    [Language.Structure Language.order N] [OrderedStructure Language.order N]
    (e : M ↪o N) :
    ((order.embeddingOfOrderEmbedding e : M ↪[Language.order] N) : M → N) = e :=
  rfl

/-- Every order embedding `e : M ↪o N` between nonempty dense linear orders without endpoints is an
elementary `Language.strictOrder`-embedding. -/
def strictDLO.elementaryEmbeddingOfOrderEmbedding {M : Type w} {N : Type w'}
    [LinearOrder M] [DenselyOrdered M] [NoMaxOrder M] [NoMinOrder M] [Nonempty M]
    [Language.Structure Language.strictOrder M] [StrictOrderedStructure Language.strictOrder M]
    [LinearOrder N] [DenselyOrdered N] [NoMaxOrder N] [NoMinOrder N] [Nonempty N]
    [Language.Structure Language.strictOrder N] [StrictOrderedStructure Language.strictOrder N]
    (e : M ↪o N) : M ↪ₑ[Language.strictOrder] N :=
  strictDLO.hasQuantifierElimination.elementaryEmbeddingOfEmbedding
    (strictOrder.embeddingOfOrderEmbedding e)

/-- Coercing `strictDLO.elementaryEmbeddingOfOrderEmbedding e` to a function recovers `e`. -/
@[simp, grind =]
theorem strictDLO.coe_elementaryEmbeddingOfOrderEmbedding {M : Type w} {N : Type w'}
    [LinearOrder M] [DenselyOrdered M] [NoMaxOrder M] [NoMinOrder M] [Nonempty M]
    [Language.Structure Language.strictOrder M] [StrictOrderedStructure Language.strictOrder M]
    [LinearOrder N] [DenselyOrdered N] [NoMaxOrder N] [NoMinOrder N] [Nonempty N]
    [Language.Structure Language.strictOrder N] [StrictOrderedStructure Language.strictOrder N]
    (e : M ↪o N) :
    ((strictDLO.elementaryEmbeddingOfOrderEmbedding e : M ↪ₑ[Language.strictOrder] N) : M → N) =
      e :=
  rfl

/-- Every order embedding `e : M ↪o N` between nonempty dense linear orders without endpoints is an
elementary `Language.order`-embedding. -/
def dlo.elementaryEmbeddingOfOrderEmbedding {M : Type w} {N : Type w'}
    [LinearOrder M] [DenselyOrdered M] [NoMaxOrder M] [NoMinOrder M] [Nonempty M]
    [Language.Structure Language.order M] [OrderedStructure Language.order M]
    [LinearOrder N] [DenselyOrdered N] [NoMaxOrder N] [NoMinOrder N] [Nonempty N]
    [Language.Structure Language.order N] [OrderedStructure Language.order N]
    (e : M ↪o N) : M ↪ₑ[Language.order] N :=
  dlo.hasQuantifierElimination.elementaryEmbeddingOfEmbedding (order.embeddingOfOrderEmbedding e)

/-- Coercing `dlo.elementaryEmbeddingOfOrderEmbedding e` to a function recovers `e`. -/
@[simp, grind =]
theorem dlo.coe_elementaryEmbeddingOfOrderEmbedding {M : Type w} {N : Type w'}
    [LinearOrder M] [DenselyOrdered M] [NoMaxOrder M] [NoMinOrder M] [Nonempty M]
    [Language.Structure Language.order M] [OrderedStructure Language.order M]
    [LinearOrder N] [DenselyOrdered N] [NoMaxOrder N] [NoMinOrder N] [Nonempty N]
    [Language.Structure Language.order N] [OrderedStructure Language.order N]
    (e : M ↪o N) :
    ((dlo.elementaryEmbeddingOfOrderEmbedding e : M ↪ₑ[Language.order] N) : M → N) = e :=
  rfl

/-- Every dense linear order without endpoints `M` admits structure-level quantifier elimination in
`Language.strictOrder`. -/
theorem Structure.hasQuantifierElimination_of_strictDLO (M : Type w) [LinearOrder M]
    [DenselyOrdered M] [NoMaxOrder M] [NoMinOrder M] [Language.Structure Language.strictOrder M]
    [StrictOrderedStructure Language.strictOrder M] :
    Structure.HasQuantifierElimination Language.strictOrder M :=
  strictDLO.hasQuantifierElimination.structure_of_model M

/-- Every dense linear order without endpoints `M` admits structure-level quantifier elimination in
`Language.order`. -/
theorem Structure.hasQuantifierElimination_of_dlo (M : Type w) [LinearOrder M]
    [DenselyOrdered M] [NoMaxOrder M] [NoMinOrder M] [Language.Structure Language.order M]
    [OrderedStructure Language.order M] :
    Structure.HasQuantifierElimination Language.order M :=
  dlo.hasQuantifierElimination.structure_of_model M

end EmbeddingsAndStandardModels

end FirstOrder.Language

section RationalAndRealModels

open FirstOrder FirstOrder.Language

/-- `(ℚ, <)` models `strictDLO Language.strictOrder`. -/
theorem Rat.model_strictDLO_strictOrder :
    @Theory.Model Language.strictOrder ℚ (strictOrderStructure ℚ)
      (strictDLO Language.strictOrder) := by
  let _ : Language.strictOrder.Structure ℚ := strictOrderStructure ℚ
  infer_instance

/-- `(ℝ, <)` models `strictDLO Language.strictOrder`. -/
theorem Real.model_strictDLO_strictOrder :
    @Theory.Model Language.strictOrder ℝ (strictOrderStructure ℝ)
      (strictDLO Language.strictOrder) := by
  let _ : Language.strictOrder.Structure ℝ := strictOrderStructure ℝ
  infer_instance

/-- `(ℚ, ≤)` models `Language.order.dlo`. -/
theorem Rat.model_dlo_order :
    @Theory.Model Language.order ℚ (orderStructure ℚ) Language.order.dlo := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  infer_instance

/-- `(ℝ, ≤)` models `Language.order.dlo`. -/
theorem Real.model_dlo_order :
    @Theory.Model Language.order ℝ (orderStructure ℝ) Language.order.dlo := by
  let _ : Language.order.Structure ℝ := orderStructure ℝ
  infer_instance

/-- `(ℚ, <)` admits structure-level quantifier elimination in `Language.strictOrder`. -/
theorem Rat.hasQuantifierElimination_strictOrder :
    @Structure.HasQuantifierElimination Language.strictOrder ℚ (strictOrderStructure ℚ) := by
  let _ : Language.strictOrder.Structure ℚ := strictOrderStructure ℚ
  exact Structure.hasQuantifierElimination_of_strictDLO ℚ

/-- `(ℝ, <)` admits structure-level quantifier elimination in `Language.strictOrder`. -/
theorem Real.hasQuantifierElimination_strictOrder :
    @Structure.HasQuantifierElimination Language.strictOrder ℝ (strictOrderStructure ℝ) := by
  let _ : Language.strictOrder.Structure ℝ := strictOrderStructure ℝ
  exact Structure.hasQuantifierElimination_of_strictDLO ℝ

/-- `(ℚ, ≤)` admits structure-level quantifier elimination in `Language.order`. -/
theorem Rat.hasQuantifierElimination_order :
    @Structure.HasQuantifierElimination Language.order ℚ (orderStructure ℚ) := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  exact Structure.hasQuantifierElimination_of_dlo ℚ

/-- `(ℝ, ≤)` admits structure-level quantifier elimination in `Language.order`. -/
theorem Real.hasQuantifierElimination_order :
    @Structure.HasQuantifierElimination Language.order ℝ (orderStructure ℝ) := by
  let _ : Language.order.Structure ℝ := orderStructure ℝ
  exact Structure.hasQuantifierElimination_of_dlo ℝ

/-- The complete `Language.strictOrder`-theory of `(ℚ, <)` admits quantifier elimination. -/
theorem Rat.hasQuantifierElimination_completeTheory_strictOrder :
    (@Language.completeTheory Language.strictOrder ℚ
      (strictOrderStructure ℚ)).HasQuantifierElimination := by
  let _ : Language.strictOrder.Structure ℚ := strictOrderStructure ℚ
  exact (Structure.hasQuantifierElimination_iff_completeTheory Language.strictOrder ℚ).mp
    Rat.hasQuantifierElimination_strictOrder

/-- The complete `Language.strictOrder`-theory of `(ℝ, <)` admits quantifier elimination. -/
theorem Real.hasQuantifierElimination_completeTheory_strictOrder :
    (@Language.completeTheory Language.strictOrder ℝ
      (strictOrderStructure ℝ)).HasQuantifierElimination := by
  let _ : Language.strictOrder.Structure ℝ := strictOrderStructure ℝ
  exact (Structure.hasQuantifierElimination_iff_completeTheory Language.strictOrder ℝ).mp
    Real.hasQuantifierElimination_strictOrder

/-- The complete `Language.order`-theory of `(ℚ, ≤)` admits quantifier elimination. -/
theorem Rat.hasQuantifierElimination_completeTheory_order :
    (@Language.completeTheory Language.order ℚ (orderStructure ℚ)).HasQuantifierElimination := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  exact (Structure.hasQuantifierElimination_iff_completeTheory Language.order ℚ).mp
    Rat.hasQuantifierElimination_order

/-- The complete `Language.order`-theory of `(ℝ, ≤)` admits quantifier elimination. -/
theorem Real.hasQuantifierElimination_completeTheory_order :
    (@Language.completeTheory Language.order ℝ (orderStructure ℝ)).HasQuantifierElimination := by
  let _ : Language.order.Structure ℝ := orderStructure ℝ
  exact (Structure.hasQuantifierElimination_iff_completeTheory Language.order ℝ).mp
    Real.hasQuantifierElimination_order

/-- The canonical cast `ℚ → ℝ` as an order embedding `ℚ ↪o ℝ`. -/
noncomputable def Rat.castOrderEmbeddingReal : ℚ ↪o ℝ :=
  OrderEmbedding.ofStrictMono (fun q : ℚ ↦ (q : ℝ)) fun _ _ h ↦ Rat.cast_lt.mpr h

/-- Definitional expansion of `Rat.castOrderEmbeddingReal`. -/
lemma Rat.castOrderEmbeddingReal_def :
    Rat.castOrderEmbeddingReal =
      OrderEmbedding.ofStrictMono (fun q : ℚ ↦ (q : ℝ)) (fun _ _ h ↦ Rat.cast_lt.mpr h) := rfl

/-- Evaluating `Rat.castOrderEmbeddingReal` at `q : ℚ` returns `(q : ℝ)`. -/
@[simp, grind =]
theorem Rat.castOrderEmbeddingReal_apply (q : ℚ) : Rat.castOrderEmbeddingReal q = (q : ℝ) := rfl

section CastElementaryStrictOrder

attribute [local instance] strictOrderStructure

/-- The canonical inclusion `(ℚ, <) ↪ₑ (ℝ, <)` is an elementary `Language.strictOrder`-embedding. -/
noncomputable def Rat.elementaryEmbeddingRealStrictOrder : ℚ ↪ₑ[Language.strictOrder] ℝ :=
  strictDLO.elementaryEmbeddingOfOrderEmbedding Rat.castOrderEmbeddingReal

/-- Definitional expansion of `Rat.elementaryEmbeddingRealStrictOrder`. -/
lemma Rat.elementaryEmbeddingRealStrictOrder_def :
    Rat.elementaryEmbeddingRealStrictOrder =
      strictDLO.elementaryEmbeddingOfOrderEmbedding Rat.castOrderEmbeddingReal := rfl

/-- Evaluating `Rat.elementaryEmbeddingRealStrictOrder` at `q : ℚ` returns `(q : ℝ)`. -/
@[simp, grind =]
theorem Rat.elementaryEmbeddingRealStrictOrder_apply (q : ℚ) :
    Rat.elementaryEmbeddingRealStrictOrder q = (q : ℝ) := rfl

end CastElementaryStrictOrder

section CastElementaryOrder

attribute [local instance] orderStructure

/-- The canonical inclusion `(ℚ, ≤) ↪ₑ (ℝ, ≤)` is an elementary `Language.order`-embedding. -/
noncomputable def Rat.elementaryEmbeddingRealOrder : ℚ ↪ₑ[Language.order] ℝ :=
  dlo.elementaryEmbeddingOfOrderEmbedding Rat.castOrderEmbeddingReal

/-- Definitional expansion of `Rat.elementaryEmbeddingRealOrder`. -/
lemma Rat.elementaryEmbeddingRealOrder_def :
    Rat.elementaryEmbeddingRealOrder =
      dlo.elementaryEmbeddingOfOrderEmbedding Rat.castOrderEmbeddingReal := rfl

/-- Evaluating `Rat.elementaryEmbeddingRealOrder` at `q : ℚ` returns `(q : ℝ)`. -/
@[simp, grind =]
theorem Rat.elementaryEmbeddingRealOrder_apply (q : ℚ) :
    Rat.elementaryEmbeddingRealOrder q = (q : ℝ) := rfl

end CastElementaryOrder

/-- The theory `strictDLO Language.strictOrder` is satisfiable. -/
theorem FirstOrder.Language.strictDLO.isSatisfiable :
    (strictDLO Language.strictOrder).IsSatisfiable := by
  let _ : Language.strictOrder.Structure ℚ := strictOrderStructure ℚ
  exact Theory.Model.isSatisfiable ℚ

/-- The theory `strictDLO Language.strictOrder` is complete. -/
theorem FirstOrder.Language.strictDLO.isComplete :
    (strictDLO Language.strictOrder).IsComplete :=
  strictDLO.effectiveQE.isComplete strictDLO.isSound_effectiveQE strictDLO.isSatisfiable

/-- `strictDLO Language.strictOrder` completely axiomatizes every nonempty model `M`. -/
theorem FirstOrder.Language.strictDLO.eq_completeTheory (M : Type w)
    [Language.strictOrder.Structure M] [M ⊨ strictDLO Language.strictOrder] [Nonempty M] :
    {φ : Language.strictOrder.Sentence | strictDLO Language.strictOrder ⊨ᵇ φ} =
      Language.strictOrder.completeTheory M :=
  strictDLO.effectiveQE.eq_completeTheory strictDLO.isSound_effectiveQE M

/-- Computable decision procedure for `strictDLO Language.strictOrder ⊨ᵇ φ`. -/
@[instance_reducible]
def FirstOrder.Language.strictDLO.decidableModels :
    DecidablePred (fun φ : Language.strictOrder.Sentence ↦ strictDLO Language.strictOrder ⊨ᵇ φ) :=
  strictDLO.effectiveQE.decidableModels strictDLO.isSound_effectiveQE strictDLO.isSatisfiable

/-- Computable decision procedure for `M ⊨ φ` in any nonempty model `M` of
`strictDLO Language.strictOrder`. -/
@[instance_reducible]
def FirstOrder.Language.strictDLO.decidableRealize (M : Type w)
    [Language.strictOrder.Structure M] [M ⊨ strictDLO Language.strictOrder] [Nonempty M] :
    DecidablePred (fun φ : Language.strictOrder.Sentence ↦ M ⊨ φ) :=
  strictDLO.effectiveQE.decidableRealize strictDLO.isSound_effectiveQE M

/-- The theory `Language.order.dlo` is satisfiable. -/
theorem FirstOrder.Language.dlo.isSatisfiable : Language.order.dlo.IsSatisfiable := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  exact Theory.Model.isSatisfiable ℚ

/-- `Language.order.dlo` completely axiomatizes every nonempty model `M`. -/
theorem FirstOrder.Language.dlo.eq_completeTheory (M : Type w)
    [Language.order.Structure M] [M ⊨ Language.order.dlo] [Nonempty M] :
    {φ : Language.order.Sentence | Language.order.dlo ⊨ᵇ φ} =
      Language.order.completeTheory M :=
  dlo.effectiveQE.eq_completeTheory dlo.isSound_effectiveQE M

/-- Computable decision procedure for `Language.order.dlo ⊨ᵇ φ`. -/
@[instance_reducible]
def FirstOrder.Language.dlo.decidableModels :
    DecidablePred (fun φ : Language.order.Sentence ↦ Language.order.dlo ⊨ᵇ φ) :=
  dlo.effectiveQE.decidableModels dlo.isSound_effectiveQE dlo.isSatisfiable

/-- Computable decision procedure for `M ⊨ φ` in any nonempty model `M` of `Language.order.dlo`. -/
@[instance_reducible]
def FirstOrder.Language.dlo.decidableRealize (M : Type w)
    [Language.order.Structure M] [M ⊨ Language.order.dlo] [Nonempty M] :
    DecidablePred (fun φ : Language.order.Sentence ↦ M ⊨ φ) :=
  dlo.effectiveQE.decidableRealize dlo.isSound_effectiveQE M

/-- `(ℚ, <)` and `(ℝ, <)` have the exact same complete theory in `Language.strictOrder`. -/
theorem Rat.completeTheory_strictOrder_eq_real :
    @Language.completeTheory Language.strictOrder ℚ (strictOrderStructure ℚ) =
      @Language.completeTheory Language.strictOrder ℝ (strictOrderStructure ℝ) := by
  let _ : Language.strictOrder.Structure ℚ := strictOrderStructure ℚ
  let _ : Language.strictOrder.Structure ℝ := strictOrderStructure ℝ
  exact (strictDLO.eq_completeTheory ℚ).symm.trans (strictDLO.eq_completeTheory ℝ)

/-- `(ℚ, ≤)` and `(ℝ, ≤)` have the exact same complete theory in `Language.order`. -/
theorem Rat.completeTheory_order_eq_real :
    @Language.completeTheory Language.order ℚ (orderStructure ℚ) =
      @Language.completeTheory Language.order ℝ (orderStructure ℝ) := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  let _ : Language.order.Structure ℝ := orderStructure ℝ
  exact (dlo.eq_completeTheory ℚ).symm.trans (dlo.eq_completeTheory ℝ)

end RationalAndRealModels
