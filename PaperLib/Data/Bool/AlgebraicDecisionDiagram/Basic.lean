module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card

/-!
# Algebraic Decision Diagrams: Canonical Reduction, Essential Variables, and Size Bounds

Formalizes Algebraic Decision Diagrams (ADDs, Bahar et al. 1993) over `{V : Type u} {α : Type v}`
under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicDecisionDiagram`: inductive ADD carrier (`leaf`, `branch`).
- `PaperLib.AlgebraicDecisionDiagram.eval`, `PaperLib.AlgebraicDecisionDiagram.vars`,
  `PaperLib.AlgebraicDecisionDiagram.treeSize`, `PaperLib.AlgebraicDecisionDiagram.subdiagrams`,
  `PaperLib.AlgebraicDecisionDiagram.dagSize`: semantics, variable support, and size measures.
- `PaperLib.AlgebraicDecisionDiagram.AllVarsGt`, `PaperLib.AlgebraicDecisionDiagram.IsOrdered`,
  `PaperLib.AlgebraicDecisionDiagram.IsReduced`: variable ordering and reducedness invariants.
- `PaperLib.AlgebraicDecisionDiagram.mkNode`, `PaperLib.AlgebraicDecisionDiagram.restrict`,
  `PaperLib.AlgebraicDecisionDiagram.ite`, `PaperLib.AlgebraicDecisionDiagram.reduce`:
  smart node constructor, cofactor restriction, if-then-else synthesis, and canonical reduction.

## Main results

- `PaperLib.AlgebraicDecisionDiagram.eq_of_isReduced_of_eval_eq`,
  `PaperLib.AlgebraicDecisionDiagram.reduce_eq_self_of_isReduced`,
  `PaperLib.AlgebraicDecisionDiagram.reduce_eq_reduce_iff`: Bryant–Bahar canonicity.
- `PaperLib.AlgebraicDecisionDiagram.mem_vars_iff_essential`: essential-variable
  characterization.
- `PaperLib.AlgebraicDecisionDiagram.treeSize_le_two_pow_sub_one`,
  `PaperLib.AlgebraicDecisionDiagram.dagSize_le_two_pow_sub_one`,
  `PaperLib.AlgebraicDecisionDiagram.dagSize_le_two_pow`: exponential size bounds.

## References

- R. I. Bahar, E. A. Frohm, C. M. Gaona, G. D. Hachtel, E. Macii, A. Pardo, and F. Somenzi,
  *Algebraic Decision Diagrams and Their Applications*, Formal Methods in System Design 10 (1997),
  171–206, `doi:10.1023/A:1008699807402`.
- R. E. Bryant, *Graph-Based Algorithms for Boolean Function Manipulation*, IEEE Trans. Comput.
  C-35(8) (1986), 677–691, `doi:10.1109/TC.1986.1676819`.
- M. Fujita, P. C. McGeer, and J. C.-Y. Yang, *Multi-Terminal Binary Decision Diagrams: An
  Efficient Data Structure for Matrix Representation*, Formal Methods in System Design 10 (1997),
  149–169, `doi:10.1023/A:1008647823331`.
- D. E. Knuth, *The Art of Computer Programming, Volume 4A: Combinatorial Algorithms, Part 1*,
  Addison-Wesley (2011), `ISBN 978-0-201-03804-0`, §7.1.4.
-/

public section

universe u v

namespace PaperLib

/-- An algebraic decision diagram (ADD) over variable type `V` and terminal value type `α`,
with terminal nodes `leaf val` and internal decision nodes `branch var lo hi`. -/
inductive AlgebraicDecisionDiagram (V : Type u) (α : Type v) : Type (max u v)
  | leaf (val : α)
  | branch (var : V) (lo hi : AlgebraicDecisionDiagram V α)
  deriving DecidableEq, Repr

namespace AlgebraicDecisionDiagram

section CarrierAndSize

variable {V : Type u} {α : Type v}

/-- Evaluate an ADD `D` under a Boolean variable assignment `b : V → Bool`. -/
@[expose] def eval : AlgebraicDecisionDiagram V α → (V → Bool) → α
  | leaf c, _ => c
  | branch v lo hi, b => if b v then hi.eval b else lo.eval b

/-- Definitional characterization of `AlgebraicDecisionDiagram.eval`. -/
lemma eval_def (D : AlgebraicDecisionDiagram V α) (b : V → Bool) :
    D.eval b = match D with
      | leaf c => c
      | branch v lo hi => if b v then hi.eval b else lo.eval b := by cases D <;> rfl

/-- Evaluating a terminal leaf node returns its constant value. -/
@[simp, grind =] lemma eval_leaf (c : α) (b : V → Bool) :
    (leaf c : AlgebraicDecisionDiagram V α).eval b = c := rfl

/-- Evaluating a branch node selects `hi` when `b v = true` and `lo` when `b v = false`. -/
@[simp, grind =] lemma eval_branch (v : V) (lo hi : AlgebraicDecisionDiagram V α) (b : V → Bool) :
    (branch v lo hi).eval b = if b v then hi.eval b else lo.eval b := rfl

/-- The finite set of decision variables occurring in an algebraic decision diagram `D`. -/
@[expose] def vars [DecidableEq V] : AlgebraicDecisionDiagram V α → Finset V
  | leaf _ => ∅
  | branch v lo hi => insert v (lo.vars ∪ hi.vars)

/-- Definitional characterization of `AlgebraicDecisionDiagram.vars`. -/
lemma vars_def [DecidableEq V] (D : AlgebraicDecisionDiagram V α) :
    D.vars = match D with
      | leaf _ => ∅
      | branch v lo hi => insert v (lo.vars ∪ hi.vars) := by cases D <;> rfl

/-- A terminal leaf node contains no decision variables. -/
@[simp, grind =] lemma vars_leaf [DecidableEq V] (c : α) :
    (leaf c : AlgebraicDecisionDiagram V α).vars = ∅ := rfl

/-- The variables of a branch node are its root variable together with its children's variables. -/
@[simp, grind =] lemma vars_branch [DecidableEq V] (v : V) (lo hi : AlgebraicDecisionDiagram V α) :
    (branch v lo hi).vars = insert v (lo.vars ∪ hi.vars) := rfl

/-- The syntactic tree node count of an algebraic decision diagram `D`. -/
@[expose] def treeSize : AlgebraicDecisionDiagram V α → ℕ
  | leaf _ => 1
  | branch _ lo hi => 1 + lo.treeSize + hi.treeSize

/-- Definitional characterization of `AlgebraicDecisionDiagram.treeSize`. -/
lemma treeSize_def (D : AlgebraicDecisionDiagram V α) :
    D.treeSize = match D with
      | leaf _ => 1
      | branch _ lo hi => 1 + lo.treeSize + hi.treeSize := by cases D <;> rfl

/-- A terminal leaf node has tree size `1`. -/
@[simp, grind =] lemma treeSize_leaf (c : α) :
    (leaf c : AlgebraicDecisionDiagram V α).treeSize = 1 := rfl

/-- The tree size of a branch node is `1 + lo.treeSize + hi.treeSize`. -/
@[simp, grind =] lemma treeSize_branch (v : V) (lo hi : AlgebraicDecisionDiagram V α) :
    (branch v lo hi).treeSize = 1 + lo.treeSize + hi.treeSize := rfl

/-- Every algebraic decision diagram has strictly positive tree size. -/
@[simp] lemma treeSize_pos (D : AlgebraicDecisionDiagram V α) : 0 < D.treeSize := by
  cases D with | leaf _ => simp | branch _ lo hi => simp; omega

/-- The finite set of all distinct subdiagrams reachable from `D` (including `D` itself). -/
@[expose] def subdiagrams [DecidableEq V] [DecidableEq α] :
    AlgebraicDecisionDiagram V α → Finset (AlgebraicDecisionDiagram V α)
  | leaf c => {leaf c}
  | branch v lo hi => insert (branch v lo hi) (lo.subdiagrams ∪ hi.subdiagrams)

/-- Definitional characterization of `AlgebraicDecisionDiagram.subdiagrams`. -/
lemma subdiagrams_def [DecidableEq V] [DecidableEq α] (D : AlgebraicDecisionDiagram V α) :
    D.subdiagrams = match D with
      | leaf c => {leaf c}
      | branch v lo hi => insert (branch v lo hi) (lo.subdiagrams ∪ hi.subdiagrams) := by
  cases D <;> rfl

/-- The subdiagram set of a leaf is the singleton `{leaf c}`. -/
@[simp, grind =] lemma subdiagrams_leaf [DecidableEq V] [DecidableEq α] (c : α) :
    (leaf c : AlgebraicDecisionDiagram V α).subdiagrams = {leaf c} := rfl

/-- The subdiagram set of a branch node inserts the node into its children's subdiagrams. -/
@[simp, grind =] lemma subdiagrams_branch [DecidableEq V] [DecidableEq α]
    (v : V) (lo hi : AlgebraicDecisionDiagram V α) :
    (branch v lo hi).subdiagrams = insert (branch v lo hi) (lo.subdiagrams ∪ hi.subdiagrams) := rfl

/-- Every algebraic decision diagram belongs to its own set of subdiagrams. -/
@[simp] lemma self_mem_subdiagrams [DecidableEq V] [DecidableEq α]
    (D : AlgebraicDecisionDiagram V α) : D ∈ D.subdiagrams := by cases D <;> simp

/-- The reduced DAG size of `D`, measured as the number of distinct subdiagrams in `D`. -/
@[expose] def dagSize [DecidableEq V] [DecidableEq α] (D : AlgebraicDecisionDiagram V α) : ℕ :=
  D.subdiagrams.card

/-- Definitional characterization of `AlgebraicDecisionDiagram.dagSize`. -/
lemma dagSize_def [DecidableEq V] [DecidableEq α] (D : AlgebraicDecisionDiagram V α) :
    D.dagSize = D.subdiagrams.card := rfl

/-- Every algebraic decision diagram has strictly positive DAG size. -/
lemma dagSize_pos [DecidableEq V] [DecidableEq α] (D : AlgebraicDecisionDiagram V α) :
    0 < D.dagSize := Finset.card_pos.mpr ⟨D, D.self_mem_subdiagrams⟩

/-- The DAG size of an algebraic decision diagram never exceeds its syntactic tree size. -/
theorem dagSize_le_treeSize [DecidableEq V] [DecidableEq α]
    (D : AlgebraicDecisionDiagram V α) : D.dagSize ≤ D.treeSize := by
  induction D with | leaf _ => simp [dagSize] | branch v lo hi ih_lo ih_hi =>
    rw [dagSize_def, subdiagrams_branch, treeSize_branch]
    have := Finset.card_insert_le (branch v lo hi) (lo.subdiagrams ∪ hi.subdiagrams)
    have := Finset.card_union_le lo.subdiagrams hi.subdiagrams
    rw [dagSize_def] at ih_lo ih_hi; omega

end CarrierAndSize

section OrderingAndInvariance

variable {V : Type u} {α : Type v}

/-- Predicate stating that every decision variable appearing in `D` is strictly greater than `v`. -/
@[expose] def AllVarsGt [LT V] (v : V) : AlgebraicDecisionDiagram V α → Prop
  | leaf _ => True
  | branch w lo hi => v < w ∧ AllVarsGt v lo ∧ AllVarsGt v hi

/-- Definitional characterization of `AlgebraicDecisionDiagram.AllVarsGt`. -/
lemma allVarsGt_def [LT V] (v : V) (D : AlgebraicDecisionDiagram V α) :
    D.AllVarsGt v ↔ match D with
      | leaf _ => True
      | branch w lo hi => v < w ∧ lo.AllVarsGt v ∧ hi.AllVarsGt v := by cases D <;> rfl

/-- Every variable in a leaf is vacuously greater than `v`. -/
@[simp] lemma allVarsGt_leaf [LT V] (v : V) (c : α) :
    (leaf c : AlgebraicDecisionDiagram V α).AllVarsGt v := trivial

/-- All variables in `branch w lo hi` exceed `v` iff `v < w` and the same holds for children. -/
@[simp, grind =] lemma allVarsGt_branch [LT V] (v w : V) (lo hi : AlgebraicDecisionDiagram V α) :
    (branch w lo hi).AllVarsGt v ↔ v < w ∧ lo.AllVarsGt v ∧ hi.AllVarsGt v := Iff.rfl

/-- Lowering the threshold variable preserves `AllVarsGt` under a preorder. -/
lemma AllVarsGt.mono [Preorder V] {u v : V} {D : AlgebraicDecisionDiagram V α}
    (huv : u < v) (h : D.AllVarsGt v) : D.AllVarsGt u := by
  induction D with
  | leaf _ => trivial
  | branch _ _ _ ih_lo ih_hi => exact ⟨lt_trans huv h.1, ih_lo h.2.1, ih_hi h.2.2⟩

/-- Under a linear order, `D.AllVarsGt v` holds iff every variable in `D.vars` exceeds `v`. -/
lemma allVarsGt_iff_forall_mem_vars [LinearOrder V] (v : V) (D : AlgebraicDecisionDiagram V α) :
    D.AllVarsGt v ↔ ∀ w ∈ D.vars, v < w := by
  induction D with | leaf _ => simp | branch u lo hi ih_lo ih_hi =>
    simp only [allVarsGt_branch, vars_branch, Finset.mem_insert, Finset.mem_union, ih_lo, ih_hi]
    refine ⟨?_, fun h => ⟨h u (Or.inl rfl), fun w hw => h w (Or.inr (Or.inl hw)),
      fun w hw => h w (Or.inr (Or.inr hw))⟩⟩
    rintro ⟨hvu, hlo, hhi⟩ w (rfl | hw | hw) <;> [exact hvu; exact hlo w hw; exact hhi w hw]

/-- Predicate stating that decision variables strictly increase along every root-to-leaf path. -/
@[expose] def IsOrdered [LT V] : AlgebraicDecisionDiagram V α → Prop
  | leaf _ => True
  | branch v lo hi => lo.AllVarsGt v ∧ hi.AllVarsGt v ∧ lo.IsOrdered ∧ hi.IsOrdered

/-- Definitional characterization of `AlgebraicDecisionDiagram.IsOrdered`. -/
lemma isOrdered_def [LT V] (D : AlgebraicDecisionDiagram V α) :
    D.IsOrdered ↔ match D with
      | leaf _ => True
      | branch v lo hi => lo.AllVarsGt v ∧ hi.AllVarsGt v ∧ lo.IsOrdered ∧ hi.IsOrdered := by
  cases D <;> rfl

/-- Every terminal leaf node is ordered. -/
@[simp] lemma isOrdered_leaf [LT V] (c : α) :
    (leaf c : AlgebraicDecisionDiagram V α).IsOrdered := trivial

/-- A branch node is ordered iff both children have strictly larger variables and are ordered. -/
@[simp, grind =] lemma isOrdered_branch [LT V] (v : V) (lo hi : AlgebraicDecisionDiagram V α) :
    (branch v lo hi).IsOrdered ↔
      lo.AllVarsGt v ∧ hi.AllVarsGt v ∧ lo.IsOrdered ∧ hi.IsOrdered := Iff.rfl

/-- Predicate stating that `D` is an ordered ADD with no redundant branch nodes (`lo ≠ hi`). -/
@[expose] def IsReduced [LT V] : AlgebraicDecisionDiagram V α → Prop
  | leaf _ => True
  | branch v lo hi =>
    lo ≠ hi ∧ lo.AllVarsGt v ∧ hi.AllVarsGt v ∧ lo.IsReduced ∧ hi.IsReduced

/-- Definitional characterization of `AlgebraicDecisionDiagram.IsReduced`. -/
lemma isReduced_def [LT V] (D : AlgebraicDecisionDiagram V α) :
    D.IsReduced ↔ match D with
      | leaf _ => True
      | branch v lo hi =>
        lo ≠ hi ∧ lo.AllVarsGt v ∧ hi.AllVarsGt v ∧ lo.IsReduced ∧ hi.IsReduced := by
  cases D <;> rfl

/-- Every terminal leaf node is reduced. -/
@[simp] lemma isReduced_leaf [LT V] (c : α) :
    (leaf c : AlgebraicDecisionDiagram V α).IsReduced := trivial

/-- A branch node is reduced iff its children are distinct, exceed `v`, and are reduced. -/
@[simp, grind =] lemma isReduced_branch [LT V] (v : V) (lo hi : AlgebraicDecisionDiagram V α) :
    (branch v lo hi).IsReduced ↔
      lo ≠ hi ∧ lo.AllVarsGt v ∧ hi.AllVarsGt v ∧ lo.IsReduced ∧ hi.IsReduced := Iff.rfl

/-- Every reduced algebraic decision diagram is ordered. -/
lemma IsReduced.isOrdered [LT V] {D : AlgebraicDecisionDiagram V α} (h : D.IsReduced) :
    D.IsOrdered := by
  induction D with
  | leaf _ => trivial
  | branch _ _ _ ih_lo ih_hi => exact ⟨h.2.1, h.2.2.1, ih_lo h.2.2.2.1, ih_hi h.2.2.2.2⟩

/-- Evaluation depends only on the values of the Boolean assignment on `D.vars`. -/
theorem eval_eq_of_eqOn_vars [DecidableEq V] {D : AlgebraicDecisionDiagram V α}
    {b₁ b₂ : V → Bool} (h : ∀ v ∈ D.vars, b₁ v = b₂ v) : D.eval b₁ = D.eval b₂ := by
  induction D with | leaf _ => rfl | branch v lo hi ih_lo ih_hi =>
    simp only [eval_branch, h v (by simp), ih_lo (fun w hw => h w (by simp [hw])),
      ih_hi (fun w hw => h w (by simp [hw]))]

/-- Updating an assignment at a variable `v ∉ D.vars` leaves `D.eval` unchanged. -/
theorem eval_update_of_notMem_vars [DecidableEq V] {D : AlgebraicDecisionDiagram V α}
    {v : V} (hv : v ∉ D.vars) (b : V → Bool) (bit : Bool) :
    D.eval (Function.update b v bit) = D.eval b :=
  eval_eq_of_eqOn_vars fun w hw => Function.update_of_ne (by rintro rfl; exact hv hw) bit b

/-- Updating an assignment at a variable `v` strictly below all variables of `D` leaves `D.eval`
unchanged. -/
theorem eval_update_of_allVarsGt [Preorder V] [DecidableEq V] {D : AlgebraicDecisionDiagram V α}
    {v : V} (hv : D.AllVarsGt v) (b : V → Bool) (bit : Bool) :
    D.eval (Function.update b v bit) = D.eval b := by
  induction D with | leaf _ => rfl | branch _ _ _ ih_lo ih_hi =>
    simp only [eval_branch, Function.update_of_ne (ne_of_gt hv.1) bit b, ih_lo hv.2.1, ih_hi hv.2.2]

end OrderingAndInvariance

section SmartConstructorAndRestrict

variable {V : Type u} {α : Type v}

/-- Smart branch constructor eliminating redundant tests where `lo = hi`. -/
@[expose] def mkNode [DecidableEq V] [DecidableEq α]
    (v : V) (lo hi : AlgebraicDecisionDiagram V α) : AlgebraicDecisionDiagram V α :=
  if lo = hi then lo else branch v lo hi

/-- Definitional characterization of `AlgebraicDecisionDiagram.mkNode`. -/
lemma mkNode_def [DecidableEq V] [DecidableEq α]
    (v : V) (lo hi : AlgebraicDecisionDiagram V α) :
    mkNode v lo hi = if lo = hi then lo else branch v lo hi := rfl

/-- Smart node construction preserves branch evaluation semantics. -/
@[simp, grind =] lemma eval_mkNode [DecidableEq V] [DecidableEq α]
    (v : V) (lo hi : AlgebraicDecisionDiagram V α) (b : V → Bool) :
    (mkNode v lo hi).eval b = if b v then hi.eval b else lo.eval b := by
  by_cases h : lo = hi <;> simp [mkNode_def, h]

/-- Smart node construction preserves ordering when both children are ordered above `v`. -/
lemma isOrdered_mkNode [LT V] [DecidableEq V] [DecidableEq α]
    {v : V} {lo hi : AlgebraicDecisionDiagram V α} (hlo : lo.IsOrdered) (hhi : hi.IsOrdered)
    (hvlo : lo.AllVarsGt v) (hvhi : hi.AllVarsGt v) : (mkNode v lo hi).IsOrdered := by
  by_cases h : lo = hi <;> simp [mkNode_def, h, hlo, hhi, hvlo, hvhi]

/-- Smart node construction produces a reduced diagram when children are reduced above `v`. -/
lemma isReduced_mkNode [LT V] [DecidableEq V] [DecidableEq α]
    {v : V} {lo hi : AlgebraicDecisionDiagram V α} (hlo : lo.IsReduced) (hhi : hi.IsReduced)
    (hvlo : lo.AllVarsGt v) (hvhi : hi.AllVarsGt v) : (mkNode v lo hi).IsReduced := by
  by_cases h : lo = hi <;> simp [mkNode_def, h, hlo, hhi, hvlo, hvhi]

/-- Smart node construction preserves lower variable bounds `u < v`. -/
lemma allVarsGt_mkNode [LT V] [DecidableEq V] [DecidableEq α]
    {u v : V} {lo hi : AlgebraicDecisionDiagram V α}
    (huv : u < v) (hlo : lo.AllVarsGt u) (hhi : hi.AllVarsGt u) :
    (mkNode v lo hi).AllVarsGt u := by
  by_cases h : lo = hi <;> simp [mkNode_def, h, huv, hlo, hhi]

/-- Variables of `mkNode v lo hi` are contained in `insert v (lo.vars ∪ hi.vars)`. -/
lemma vars_mkNode_subset [DecidableEq V] [DecidableEq α]
    (v : V) (lo hi : AlgebraicDecisionDiagram V α) :
    (mkNode v lo hi).vars ⊆ insert v (lo.vars ∪ hi.vars) := by
  by_cases h : lo = hi <;> simp [mkNode_def, h]

/-- Shannon cofactor restriction of `D` obtained by fixing `v` to `bit : Bool`. -/
@[expose] def restrict [DecidableEq V] [DecidableEq α] :
    AlgebraicDecisionDiagram V α → V → Bool → AlgebraicDecisionDiagram V α
  | leaf c, _, _ => leaf c
  | branch w lo hi, v, bit =>
    if w = v then (if bit then hi.restrict v bit else lo.restrict v bit)
    else mkNode w (lo.restrict v bit) (hi.restrict v bit)

/-- Definitional characterization of `AlgebraicDecisionDiagram.restrict`. -/
lemma restrict_def [DecidableEq V] [DecidableEq α]
    (D : AlgebraicDecisionDiagram V α) (v : V) (bit : Bool) :
    D.restrict v bit = match D with
      | leaf c => leaf c
      | branch w lo hi => if w = v then (if bit then hi.restrict v bit else lo.restrict v bit)
        else mkNode w (lo.restrict v bit) (hi.restrict v bit) := by cases D <;> rfl

@[simp] private lemma restrict_leaf [DecidableEq V] [DecidableEq α] (c : α) (v : V) (bit : Bool) :
    (leaf c : AlgebraicDecisionDiagram V α).restrict v bit = leaf c := rfl

@[simp] private lemma restrict_branch [DecidableEq V] [DecidableEq α]
    (w : V) (lo hi : AlgebraicDecisionDiagram V α) (v : V) (bit : Bool) :
    (branch w lo hi).restrict v bit = if w = v then (if bit then hi.restrict v bit
      else lo.restrict v bit) else mkNode w (lo.restrict v bit) (hi.restrict v bit) := rfl

/-- Evaluating a restricted diagram agrees with evaluating on the updated Boolean assignment. -/
@[simp, grind =] theorem eval_restrict [DecidableEq V] [DecidableEq α]
    (D : AlgebraicDecisionDiagram V α) (v : V) (bit : Bool) (b : V → Bool) :
    (D.restrict v bit).eval b = D.eval (Function.update b v bit) := by
  induction D with | leaf _ => rfl | branch w lo hi ih_lo ih_hi =>
    simp only [restrict_branch]; split_ifs with hw hbit
    · subst hw hbit; simp [ih_hi]
    · subst hw; have hbf := Bool.eq_false_iff.mpr hbit; subst hbf; simp [ih_lo]
    · simp [eval_mkNode, eval_branch, Function.update_of_ne hw, ih_lo, ih_hi]

/-- Restriction does not enlarge the variable set of `D`. -/
lemma vars_restrict_subset [DecidableEq V] [DecidableEq α]
    (D : AlgebraicDecisionDiagram V α) (v : V) (bit : Bool) :
    (D.restrict v bit).vars ⊆ D.vars := by
  induction D with | leaf _ => simp | branch w lo hi ih_lo ih_hi =>
    intro u hu; simp only [restrict_branch] at hu; split_ifs at hu with hw hbit
    · subst hw hbit; simp [ih_hi hu]
    · subst hw; have hbf := Bool.eq_false_iff.mpr hbit; subst hbf; simp [ih_lo hu]
    · rcases Finset.mem_insert.mp (vars_mkNode_subset w _ _ hu) with rfl | hu1
      · simp
      · rcases Finset.mem_union.mp hu1 with hu1 | hu1 <;> [simp [ih_lo hu1]; simp [ih_hi hu1]]

/-- Restriction preserves lower variable bounds `AllVarsGt u`. -/
lemma allVarsGt_restrict [LT V] [DecidableEq V] [DecidableEq α]
    {D : AlgebraicDecisionDiagram V α} {u : V} (hu : D.AllVarsGt u) (v : V) (bit : Bool) :
    (D.restrict v bit).AllVarsGt u := by
  induction D with | leaf _ => simp | branch _ _ _ ih_lo ih_hi =>
    simp only [restrict_branch]; split_ifs
    · exact ih_hi hu.2.2
    · exact ih_lo hu.2.1
    · exact allVarsGt_mkNode hu.1 (ih_lo hu.2.1) (ih_hi hu.2.2)

/-- Restriction preserves the ordered invariant `IsOrdered`. -/
lemma IsOrdered.restrict [LT V] [DecidableEq V] [DecidableEq α]
    {D : AlgebraicDecisionDiagram V α} (h : D.IsOrdered) (v : V) (bit : Bool) :
    (D.restrict v bit).IsOrdered := by
  induction D with | leaf _ => simp | branch _ _ _ ih_lo ih_hi =>
    simp only [restrict_branch]; split_ifs
    · exact ih_hi h.2.2.2
    · exact ih_lo h.2.2.1
    · exact isOrdered_mkNode (ih_lo h.2.2.1) (ih_hi h.2.2.2)
        (allVarsGt_restrict h.1 v bit) (allVarsGt_restrict h.2.1 v bit)

/-- Restriction unconditionally preserves the reduced invariant `IsReduced`. -/
theorem IsReduced.restrict [LT V] [DecidableEq V] [DecidableEq α]
    {D : AlgebraicDecisionDiagram V α} (h : D.IsReduced) (v : V) (bit : Bool) :
    (D.restrict v bit).IsReduced := by
  induction D with | leaf _ => simp | branch _ _ _ ih_lo ih_hi =>
    simp only [restrict_branch]; split_ifs
    · exact ih_hi h.2.2.2.2
    · exact ih_lo h.2.2.2.1
    · exact isReduced_mkNode (ih_lo h.2.2.2.1) (ih_hi h.2.2.2.2)
        (allVarsGt_restrict h.2.1 v bit) (allVarsGt_restrict h.2.2.1 v bit)

end SmartConstructorAndRestrict

section IteAndReduce

variable {V : Type u} {α : Type v}

/-- Optional root variable of an algebraic decision diagram (`none` on a terminal leaf). -/
@[expose] def rootVar? : AlgebraicDecisionDiagram V α → Option V
  | leaf _ => none
  | branch v _ _ => some v

/-- Minimum of two optional variables, treating `none` as `+∞`. -/
@[expose] def minOpt [LinearOrder V] : Option V → Option V → Option V
  | none, y => y
  | x, none => x
  | some x, some y => some (min x y)

/-- One-level cofactor step at variable `v` (`hi` when `bit = true`, `lo` when `bit = false`). -/
@[expose] def step [DecidableEq V] (bit : Bool) (v : V) :
    AlgebraicDecisionDiagram V α → AlgebraicDecisionDiagram V α
  | leaf c => leaf c
  | branch w lo hi => if w = v then (if bit then hi else lo) else branch w lo hi

/-- Base-case selector for if-then-else synthesis when all three diagrams are terminal leaves. -/
@[expose] def leafTriple (cond : AlgebraicDecisionDiagram V Bool)
    (t e : AlgebraicDecisionDiagram V α) : AlgebraicDecisionDiagram V α :=
  match cond, t, e with
  | leaf b, leaf x, leaf y => if b then leaf x else leaf y
  | _, _, _ => t

private lemma minOpt_eq_none_iff [LinearOrder V] {a b : Option V} :
    minOpt a b = none ↔ a = none ∧ b = none := by cases a <;> cases b <;> simp [minOpt]

private lemma minOpt_none_leaves [LinearOrder V] {cond : AlgebraicDecisionDiagram V Bool}
    {t e : AlgebraicDecisionDiagram V α}
    (h : minOpt cond.rootVar? (minOpt t.rootVar? e.rootVar?) = none) :
    ∃ b x y, cond = leaf b ∧ t = leaf x ∧ e = leaf y := by
  rcases minOpt_eq_none_iff.mp h with ⟨hc, hte⟩; rcases minOpt_eq_none_iff.mp hte with ⟨ht, he⟩
  cases cond <;> cases t <;> cases e <;> simp_all [rootVar?]

private lemma minOpt_eq_some_cases [LinearOrder V] {a b : Option V} {v : V}
    (h : minOpt a b = some v) :
    (a = some v ∨ b = some v) ∧ (∀ w, a = some w → v ≤ w) ∧ (∀ w, b = some w → v ≤ w) := by
  rcases a with _ | x <;> rcases b with _ | y <;> simp only [minOpt, Option.some.injEq] at h
  · cases h
  · subst h; refine ⟨Or.inr rfl, ?_, ?_⟩ <;> intro w hw <;> cases hw; exact le_rfl
  · subst h; refine ⟨Or.inl rfl, ?_, ?_⟩ <;> intro w hw <;> cases hw; exact le_rfl
  · subst h; refine ⟨?_, fun _ hw => by cases hw; exact min_le_left x y,
      fun _ hw => by cases hw; exact min_le_right x y⟩
    rcases le_total x y with hle | hle <;>
      [exact Or.inl (by simp [min_eq_left hle]); exact Or.inr (by simp [min_eq_right hle])]

private lemma minOpt_right_le [LinearOrder V] {v : V} {a b : Option V}
    (h : ∀ w, minOpt a b = some w → v ≤ w) :
    (∀ w, a = some w → v ≤ w) ∧ (∀ w, b = some w → v ≤ w) := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩ <;> subst hw
  · cases b with | none => exact h _ rfl | some y => exact le_trans (h _ rfl) (min_le_left _ y)
  · cases a with | none => exact h _ rfl | some x => exact le_trans (h _ rfl) (min_le_right x _)

private lemma step_treeSize_le [DecidableEq V] (bit : Bool) (v : V) :
    ∀ D : AlgebraicDecisionDiagram V α, (D.step bit v).treeSize ≤ D.treeSize
  | leaf _ => le_rfl
  | branch w _ _ => by
    by_cases hw : w = v <;> [subst hw; simp [step, hw]]
    cases bit <;> [ (simp [step]; omega); simp [step] ]

private lemma step_treeSize_lt [DecidableEq V] (bit : Bool) {v : V}
    {D : AlgebraicDecisionDiagram V α} (h : D.rootVar? = some v) :
    (D.step bit v).treeSize < D.treeSize := by
  cases D with | leaf _ => cases h | branch w _ _ => cases h; cases bit <;> (simp [step]; omega)

private lemma step_treeSize_sum_lt [LinearOrder V] (bit : Bool) {v : V}
    {cond : AlgebraicDecisionDiagram V Bool} {t e : AlgebraicDecisionDiagram V α}
    (h : minOpt cond.rootVar? (minOpt t.rootVar? e.rootVar?) = some v) :
    (cond.step bit v).treeSize + (t.step bit v).treeSize + (e.step bit v).treeSize <
      cond.treeSize + t.treeSize + e.treeSize := by
  have := step_treeSize_le bit v cond; have := step_treeSize_le bit v t
  have := step_treeSize_le bit v e
  rcases minOpt_eq_some_cases h with ⟨h1 | h2, _, _⟩
  · have := step_treeSize_lt bit h1; omega
  · rcases minOpt_eq_some_cases h2 with ⟨ht | he, _, _⟩ <;>
      [have := step_treeSize_lt bit ht; have := step_treeSize_lt bit he] <;> omega

private lemma eval_step [DecidableEq V] {v : V} :
    ∀ (D : AlgebraicDecisionDiagram V α) {b : V → Bool} {bit : Bool},
      b v = bit → (D.step bit v).eval b = D.eval b
  | leaf _, _, _, _ => rfl
  | branch w _ _, b, bit, hb => by
    by_cases hw : w = v <;> [subst hw; simp [step, hw]]; cases bit <;> simp [step, hb]

private lemma allVarsGt_step [LT V] [DecidableEq V] (bit : Bool) {u v : V} :
    ∀ {D : AlgebraicDecisionDiagram V α}, D.AllVarsGt u → (D.step bit v).AllVarsGt u
  | leaf _, _ => trivial
  | branch _ _ _, h => by
    simp only [step]; split_ifs <;> first | exact h.2.2 | exact h.2.1 | exact h

private lemma isOrdered_step [LT V] [DecidableEq V] (bit : Bool) (v : V) :
    ∀ {D : AlgebraicDecisionDiagram V α}, D.IsOrdered → (D.step bit v).IsOrdered
  | leaf _, _ => trivial
  | branch _ _ _, h => by
    simp only [step]; split_ifs <;> first | exact h.2.2.2 | exact h.2.2.1 | exact h

private lemma allVarsGt_step_min [LinearOrder V] (bit : Bool) {v : V} :
    ∀ {D : AlgebraicDecisionDiagram V α},
      D.IsOrdered → (∀ w, D.rootVar? = some w → v ≤ w) → (D.step bit v).AllVarsGt v
  | leaf _, _, _ => trivial
  | branch w _ _, hord, hle => by
    have hvw : v ≤ w := hle w rfl; simp only [step]; split_ifs with hw
    · subst hw; exact hord.2.1
    · subst hw; exact hord.1
    · have hlt : v < w := lt_of_le_of_ne hvw (Ne.symm hw)
      exact ⟨hlt, hord.1.mono hlt, hord.2.1.mono hlt⟩

private lemma vars_step_subset [DecidableEq V] (bit : Bool) (v : V) :
    ∀ D : AlgebraicDecisionDiagram V α, (D.step bit v).vars ⊆ D.vars
  | leaf _ => by simp [step]
  | branch w _ _ => fun u hu => by
    by_cases hw : w = v <;> [subst hw; (simp [step, hw] at hu; simp [hu])]
    cases bit <;> simp [step] at hu <;> simp [hu]

private lemma mem_vars_of_rootVar? [DecidableEq V] {v : V} {D : AlgebraicDecisionDiagram V α}
    (h : D.rootVar? = some v) : v ∈ D.vars := by
  cases D with | leaf _ => cases h | branch w _ _ => cases h; simp

/-- Top-down if-then-else synthesis `ite cond t e` branching on the minimum root variable of
`cond`, `t`, and `e` and constructing nodes with `mkNode`. -/
@[expose] def ite [LinearOrder V] [DecidableEq α] (cond : AlgebraicDecisionDiagram V Bool)
    (t e : AlgebraicDecisionDiagram V α) : AlgebraicDecisionDiagram V α :=
  match _h : minOpt cond.rootVar? (minOpt t.rootVar? e.rootVar?) with
  | none => leafTriple cond t e
  | some v => mkNode v (ite (cond.step false v) (t.step false v) (e.step false v))
      (ite (cond.step true v) (t.step true v) (e.step true v))
termination_by cond.treeSize + t.treeSize + e.treeSize
decreasing_by all_goals exact step_treeSize_sum_lt _ ‹_›

/-- Definitional unfolding equation for `AlgebraicDecisionDiagram.ite`. -/
lemma ite_def [LinearOrder V] [DecidableEq α] (cond : AlgebraicDecisionDiagram V Bool)
    (t e : AlgebraicDecisionDiagram V α) : ite cond t e =
      match _h : minOpt cond.rootVar? (minOpt t.rootVar? e.rootVar?) with
      | none => leafTriple cond t e
      | some v => mkNode v (ite (cond.step false v) (t.step false v) (e.step false v))
          (ite (cond.step true v) (t.step true v) (e.step true v)) := by rw [ite]

/-- Base evaluation of `ite` on three terminal leaves. -/
@[simp, grind =] lemma ite_leaf_leaf_leaf [LinearOrder V] [DecidableEq α] (b : Bool) (x y : α) :
    ite (leaf b : AlgebraicDecisionDiagram V Bool) (leaf x : AlgebraicDecisionDiagram V α)
      (leaf y) = if b then leaf x else leaf y := by rw [ite_def]; rfl

/-- Evaluating `ite cond t e` under `b` agrees with `if cond.eval b then t.eval b else e.eval b`. -/
@[simp, grind =] theorem eval_ite [LinearOrder V] [DecidableEq α]
    (cond : AlgebraicDecisionDiagram V Bool)
    (t e : AlgebraicDecisionDiagram V α) (b : V → Bool) :
    (ite cond t e).eval b = if cond.eval b then t.eval b else e.eval b := by
  induction cond, t, e using ite.induct with
  | case1 cond t e h =>
    obtain ⟨b', x, y, rfl, rfl, rfl⟩ := minOpt_none_leaves h
    rw [ite_leaf_leaf_leaf]; cases b' <;> rfl
  | case2 cond t e v h ih_lo ih_hi =>
    rw [ite_def, h]; simp only [eval_mkNode, ih_lo, ih_hi]
    cases hbv : b v <;> simp [eval_step cond hbv, eval_step t hbv, eval_step e hbv]

private lemma lt_of_allVarsGt_of_rootVar? [LT V] {u v : V}
    {D : AlgebraicDecisionDiagram V α} (hu : D.AllVarsGt u) (hv : D.rootVar? = some v) :
    u < v := by
  cases D with | leaf _ => cases hv | branch _ _ _ => cases hv; exact hu.1

/-- `ite` preserves strict lower variable bounds `AllVarsGt u`. -/
lemma allVarsGt_ite [LinearOrder V] [DecidableEq α]
    {u : V} {cond : AlgebraicDecisionDiagram V Bool} {t e : AlgebraicDecisionDiagram V α}
    (hcond : cond.AllVarsGt u) (ht : t.AllVarsGt u) (he : e.AllVarsGt u) :
    (ite cond t e).AllVarsGt u := by
  induction cond, t, e using ite.induct with
  | case1 cond t e h =>
    obtain ⟨b, x, y, rfl, rfl, rfl⟩ := minOpt_none_leaves h
    rw [ite_leaf_leaf_leaf]; split_ifs <;> trivial
  | case2 cond t e v h ih_lo ih_hi =>
    rw [ite_def, h]
    have huv : u < v := by
      rcases minOpt_eq_some_cases h with ⟨h1 | h2, _, _⟩
      · exact lt_of_allVarsGt_of_rootVar? hcond h1
      · rcases minOpt_eq_some_cases h2 with ⟨ht' | he', _, _⟩ <;>
          [exact lt_of_allVarsGt_of_rootVar? ht ht'; exact lt_of_allVarsGt_of_rootVar? he he']
    exact allVarsGt_mkNode huv
      (ih_lo (allVarsGt_step false hcond) (allVarsGt_step false ht) (allVarsGt_step false he))
      (ih_hi (allVarsGt_step true hcond) (allVarsGt_step true ht) (allVarsGt_step true he))

/-- `ite` produces a reduced algebraic decision diagram whenever its three inputs are ordered. -/
theorem isReduced_ite [LinearOrder V] [DecidableEq α]
    {cond : AlgebraicDecisionDiagram V Bool} {t e : AlgebraicDecisionDiagram V α}
    (hcond : cond.IsOrdered) (ht : t.IsOrdered) (he : e.IsOrdered) :
    (ite cond t e).IsReduced := by
  induction cond, t, e using ite.induct with
  | case1 cond t e h =>
    obtain ⟨b, x, y, rfl, rfl, rfl⟩ := minOpt_none_leaves h
    rw [ite_leaf_leaf_leaf]; split_ifs <;> trivial
  | case2 cond t e v h ih_lo ih_hi =>
    rw [ite_def, h]; rcases minOpt_eq_some_cases h with ⟨_, hc_le, h2⟩
    obtain ⟨ht_le, he_le⟩ := minOpt_right_le h2
    exact isReduced_mkNode
      (ih_lo (isOrdered_step false v hcond) (isOrdered_step false v ht) (isOrdered_step false v he))
      (ih_hi (isOrdered_step true v hcond) (isOrdered_step true v ht) (isOrdered_step true v he))
      (allVarsGt_ite (allVarsGt_step_min false hcond hc_le)
        (allVarsGt_step_min false ht ht_le) (allVarsGt_step_min false he he_le))
      (allVarsGt_ite (allVarsGt_step_min true hcond hc_le)
        (allVarsGt_step_min true ht ht_le) (allVarsGt_step_min true he he_le))

/-- Variables occurring in `ite cond t e` are contained in `cond.vars ∪ t.vars ∪ e.vars`. -/
lemma vars_ite_subset [LinearOrder V] [DecidableEq α]
    (cond : AlgebraicDecisionDiagram V Bool) (t e : AlgebraicDecisionDiagram V α) :
    (ite cond t e).vars ⊆ cond.vars ∪ t.vars ∪ e.vars := by
  induction cond, t, e using ite.induct with
  | case1 cond t e h =>
    obtain ⟨b, x, y, rfl, rfl, rfl⟩ := minOpt_none_leaves h
    rw [ite_leaf_leaf_leaf]; split_ifs <;> simp
  | case2 cond t e v h ih_lo ih_hi =>
    rw [ite_def, h]
    have hv : v ∈ cond.vars ∪ t.vars ∪ e.vars := by
      rcases minOpt_eq_some_cases h with ⟨h1 | h2, _, _⟩
      · simp [mem_vars_of_rootVar? h1]
      · rcases minOpt_eq_some_cases h2 with ⟨ht | he, _, _⟩ <;> simp [mem_vars_of_rootVar? ‹_›]
    have hsub : ∀ bit, (cond.step bit v).vars ∪ (t.step bit v).vars ∪ (e.step bit v).vars ⊆
        cond.vars ∪ t.vars ∪ e.vars := fun bit => Finset.union_subset (Finset.union_subset
      ((vars_step_subset bit v cond).trans (Finset.subset_union_left.trans
        Finset.subset_union_left)) ((vars_step_subset bit v t).trans
        (Finset.subset_union_right.trans Finset.subset_union_left)))
      ((vars_step_subset bit v e).trans Finset.subset_union_right)
    exact (vars_mkNode_subset v _ _).trans (Finset.insert_subset hv
      (Finset.union_subset (ih_lo.trans (hsub false)) (ih_hi.trans (hsub true))))

/-- Canonical bottom-up reduction transforming any ADD into an equivalent reduced ordered ADD. -/
@[expose] def reduce [LinearOrder V] [DecidableEq α] :
    AlgebraicDecisionDiagram V α → AlgebraicDecisionDiagram V α
  | leaf c => leaf c
  | branch v lo hi => ite (branch v (leaf false) (leaf true)) hi.reduce lo.reduce

/-- Definitional characterization of `AlgebraicDecisionDiagram.reduce`. -/
lemma reduce_def [LinearOrder V] [DecidableEq α] (D : AlgebraicDecisionDiagram V α) :
    D.reduce = match D with
      | leaf c => leaf c
      | branch v lo hi => ite (branch v (leaf false) (leaf true)) hi.reduce lo.reduce := by
  cases D <;> rfl

/-- Reduction preserves evaluation on every Boolean variable assignment. -/
@[simp, grind =] theorem eval_reduce [LinearOrder V] [DecidableEq α]
    (D : AlgebraicDecisionDiagram V α) (b : V → Bool) : D.reduce.eval b = D.eval b := by
  induction D with | leaf _ => rfl | branch v lo hi ih_lo ih_hi =>
    rw [reduce_def]; simp only [eval_ite, eval_branch, eval_leaf, ih_hi, ih_lo]; cases b v <;> rfl

/-- Every diagram produced by `reduce` is reduced and ordered. -/
theorem isReduced_reduce [LinearOrder V] [DecidableEq α]
    (D : AlgebraicDecisionDiagram V α) : D.reduce.IsReduced := by
  induction D with | leaf _ => simp [reduce_def] | branch v lo hi ih_lo ih_hi =>
    rw [reduce_def]; exact isReduced_ite (by simp) ih_hi.isOrdered ih_lo.isOrdered

/-- Reduction introduces no new variables. -/
lemma vars_reduce_subset [LinearOrder V] [DecidableEq α]
    (D : AlgebraicDecisionDiagram V α) : D.reduce.vars ⊆ D.vars := by
  induction D with | leaf _ => simp [reduce_def] | branch v lo hi ih_lo ih_hi =>
    rw [reduce_def]
    refine (vars_ite_subset (branch v (leaf false) (leaf true)) hi.reduce lo.reduce).trans ?_
    simp only [vars_branch, vars_leaf, Finset.union_empty, Finset.union_subset_iff,
      Finset.insert_subset_iff, Finset.empty_subset, and_true]
    exact ⟨⟨Finset.mem_insert_self v _, ih_hi.trans (Finset.subset_union_right.trans
      (Finset.subset_insert v _))⟩, ih_lo.trans (Finset.subset_union_left.trans
      (Finset.subset_insert v _))⟩

end IteAndReduce

section CanonicityEssentialAndBounds

variable {V : Type u} {α : Type v}

private lemma eval_lo_eq_hi_of_allVarsGt [Preorder V]
    (D : AlgebraicDecisionDiagram V α) {v : V} {lo hi : AlgebraicDecisionDiagram V α}
    (hvlo : lo.AllVarsGt v) (hvhi : hi.AllVarsGt v) (hD : D.AllVarsGt v)
    (heval : ∀ b, (branch v lo hi).eval b = D.eval b) : ∀ b, lo.eval b = hi.eval b := by
  classical
  intro b
  have hT := heval (Function.update b v true); have hF := heval (Function.update b v false)
  simp only [eval_branch, Function.update_self, ite_true, Bool.false_eq_true, ite_false] at hT hF
  rw [eval_update_of_allVarsGt hvhi b true, eval_update_of_allVarsGt hD b true] at hT
  rw [eval_update_of_allVarsGt hvlo b false, eval_update_of_allVarsGt hD b false] at hF
  exact hF.trans hT.symm

private theorem eq_of_isReduced_of_eval_eq_aux [LinearOrder V] :
    ∀ (n : ℕ) {D₁ D₂ : AlgebraicDecisionDiagram V α},
      D₁.treeSize + D₂.treeSize ≤ n →
      D₁.IsReduced → D₂.IsReduced → (∀ b, D₁.eval b = D₂.eval b) → D₁ = D₂
  | 0, D₁, _, hn, _, _, _ => by have := D₁.treeSize_pos; omega
  | _ + 1, leaf c₁, leaf c₂, _, _, _, heval => by
    have h := heval (fun _ => false); simp only [eval_leaf] at h; rw [h]
  | m + 1, leaf c₁, branch v₂ lo₂ hi₂, hn, _, ⟨hne, hvlo, hvhi, hlo, hhi⟩, heval =>
    False.elim (hne (eq_of_isReduced_of_eval_eq_aux m
      (by simp only [treeSize_leaf, treeSize_branch] at hn; omega) hlo hhi
      (eval_lo_eq_hi_of_allVarsGt (leaf c₁) hvlo hvhi (allVarsGt_leaf v₂ c₁)
        (fun b => (heval b).symm))))
  | m + 1, branch v₁ lo₁ hi₁, leaf c₂, hn, ⟨hne, hvlo, hvhi, hlo, hhi⟩, _, heval =>
    False.elim (hne (eq_of_isReduced_of_eval_eq_aux m
      (by simp only [treeSize_leaf, treeSize_branch] at hn; omega) hlo hhi
      (eval_lo_eq_hi_of_allVarsGt (leaf c₂) hvlo hvhi (allVarsGt_leaf v₁ c₂) heval)))
  | m + 1, branch v₁ lo₁ hi₁, branch v₂ lo₂ hi₂, hn,
      ⟨hne₁, hvlo₁, hvhi₁, hlo₁, hhi₁⟩, ⟨hne₂, hvlo₂, hvhi₂, hlo₂, hhi₂⟩, heval => by
    simp only [treeSize_branch] at hn
    rcases lt_trichotomy v₁ v₂ with hlt | rfl | hgt
    · exact False.elim (hne₁ (eq_of_isReduced_of_eval_eq_aux m (by omega) hlo₁ hhi₁
        (eval_lo_eq_hi_of_allVarsGt (branch v₂ lo₂ hi₂) hvlo₁ hvhi₁
          ⟨hlt, hvlo₂.mono hlt, hvhi₂.mono hlt⟩ heval)))
    · have hlo_eq : ∀ b, lo₁.eval b = lo₂.eval b := fun b => by
        have hF := heval (Function.update b v₁ false)
        simp only [eval_branch, Function.update_self, Bool.false_eq_true, ite_false] at hF
        rwa [eval_update_of_allVarsGt hvlo₁ b false, eval_update_of_allVarsGt hvlo₂ b false] at hF
      have hhi_eq : ∀ b, hi₁.eval b = hi₂.eval b := fun b => by
        have hT := heval (Function.update b v₁ true)
        simp only [eval_branch, Function.update_self, ite_true] at hT
        rwa [eval_update_of_allVarsGt hvhi₁ b true, eval_update_of_allVarsGt hvhi₂ b true] at hT
      rw [eq_of_isReduced_of_eval_eq_aux m (by omega) hlo₁ hlo₂ hlo_eq,
        eq_of_isReduced_of_eval_eq_aux m (by omega) hhi₁ hhi₂ hhi_eq]
    · exact False.elim (hne₂ (eq_of_isReduced_of_eval_eq_aux m (by omega) hlo₂ hhi₂
        (eval_lo_eq_hi_of_allVarsGt (branch v₁ lo₁ hi₁) hvlo₂ hvhi₂
          ⟨hgt, hvlo₁.mono hgt, hvhi₁.mono hgt⟩ (fun b => (heval b).symm))))

/-- **Bryant–Bahar Canonicity Theorem**: Two reduced ordered algebraic decision diagrams with the
same evaluation function on all Boolean assignments are structurally equal. -/
theorem eq_of_isReduced_of_eval_eq [LinearOrder V]
    {D₁ D₂ : AlgebraicDecisionDiagram V α}
    (h₁ : D₁.IsReduced) (h₂ : D₂.IsReduced)
    (heval : ∀ b, D₁.eval b = D₂.eval b) : D₁ = D₂ :=
  eq_of_isReduced_of_eval_eq_aux (D₁.treeSize + D₂.treeSize) le_rfl h₁ h₂ heval

/-- Canonical reduction is the identity on already-reduced diagrams. -/
theorem reduce_eq_self_of_isReduced [LinearOrder V] [DecidableEq α]
    {D : AlgebraicDecisionDiagram V α} (h : D.IsReduced) : D.reduce = D :=
  eq_of_isReduced_of_eval_eq (isReduced_reduce D) h (eval_reduce D)

/-- Two diagrams reduce to the same canonical diagram iff they have identical evaluation
semantics. -/
theorem reduce_eq_reduce_iff [LinearOrder V] [DecidableEq α]
    (D₁ D₂ : AlgebraicDecisionDiagram V α) :
    D₁.reduce = D₂.reduce ↔ ∀ b, D₁.eval b = D₂.eval b := by
  refine ⟨fun h b => by rw [← eval_reduce D₁ b, ← eval_reduce D₂ b, h], fun h => ?_⟩
  refine eq_of_isReduced_of_eval_eq (isReduced_reduce D₁) (isReduced_reduce D₂) fun b => ?_
  rw [eval_reduce, eval_reduce, h b]

/-- Canonical reduction is idempotent. -/
@[simp] theorem reduce_idem [LinearOrder V] [DecidableEq α] (D : AlgebraicDecisionDiagram V α) :
    D.reduce.reduce = D.reduce :=
  reduce_eq_self_of_isReduced (isReduced_reduce D)

private lemma essential_lift_child [Preorder V] [DecidableEq V]
    {w v : V} {child : AlgebraicDecisionDiagram V α}
    (hwv : w ≠ v) (hgt : child.AllVarsGt w) (bit : Bool) (b : V → Bool) :
    child.eval (Function.update (Function.update b w bit) v true) =
      child.eval (Function.update b v true) ∧
    child.eval (Function.update (Function.update b w bit) v false) =
      child.eval (Function.update b v false) := by
  rw [Function.update_comm hwv bit true b, Function.update_comm hwv bit false b]
  exact ⟨eval_update_of_allVarsGt hgt _ bit, eval_update_of_allVarsGt hgt _ bit⟩

/-- **Essential-Variable Characterization**: In a reduced ordered algebraic decision diagram `D`,
a variable `v` occurs in `D.vars` iff `v` is essential for `D.eval`. -/
theorem mem_vars_iff_essential [LinearOrder V]
    {D : AlgebraicDecisionDiagram V α} (hred : D.IsReduced) (v : V) :
    v ∈ D.vars ↔
      ∃ b : V → Bool,
        D.eval (Function.update b v true) ≠ D.eval (Function.update b v false) := by
  constructor
  · intro hv; induction D with | leaf _ => simp at hv | branch w lo hi ih_lo ih_hi =>
      rcases hred with ⟨hne, hvlo, hvhi, hlo, hhi⟩
      simp only [vars_branch, Finset.mem_insert, Finset.mem_union] at hv
      rcases hv with rfl | hv | hv
      · have hne_eval : ¬ ∀ b : V → Bool, lo.eval b = hi.eval b :=
          fun heq => hne (eq_of_isReduced_of_eval_eq hlo hhi heq)
        push Not at hne_eval; obtain ⟨b, hb⟩ := hne_eval
        exact ⟨b, by
          simp only [eval_branch, Function.update_self, ite_true, Bool.false_eq_true, ite_false]
          rw [eval_update_of_allVarsGt hvhi b true, eval_update_of_allVarsGt hvlo b false]
          exact Ne.symm hb⟩
      · obtain ⟨b, hb⟩ := ih_lo hlo hv
        have hwv : w ≠ v := ne_of_lt ((allVarsGt_iff_forall_mem_vars w lo).mp hvlo v hv)
        obtain ⟨hT, hF⟩ := essential_lift_child hwv hvlo false b
        exact ⟨Function.update b w false, by
          simp only [eval_branch, Function.update_of_ne hwv _ (Function.update b w false),
            Function.update_self, Bool.false_eq_true, ite_false]; rw [hT, hF]; exact hb⟩
      · obtain ⟨b, hb⟩ := ih_hi hhi hv
        have hwv : w ≠ v := ne_of_lt ((allVarsGt_iff_forall_mem_vars w hi).mp hvhi v hv)
        obtain ⟨hT, hF⟩ := essential_lift_child hwv hvhi true b
        exact ⟨Function.update b w true, by
          simp only [eval_branch, Function.update_of_ne hwv _ (Function.update b w true),
            Function.update_self, ite_true]; rw [hT, hF]; exact hb⟩
  · rintro ⟨b, hb⟩; by_contra hv
    rw [eval_update_of_notMem_vars hv b true, eval_update_of_notMem_vars hv b false] at hb
    exact hb rfl

/-- Any variable outside `S` that is irrelevant to `D.eval` is absent from `D.vars` when `D` is
reduced and ordered. -/
theorem vars_subset_of_isReduced_of_irrelevant [LinearOrder V]
    {D : AlgebraicDecisionDiagram V α} {S : Finset V} (hred : D.IsReduced)
    (hirr : ∀ v ∉ S, ∀ b : V → Bool,
      D.eval (Function.update b v true) = D.eval (Function.update b v false)) :
    D.vars ⊆ S := by
  intro v hv; by_contra hvS
  obtain ⟨b, hb⟩ := (mem_vars_iff_essential hred v).mp hv; exact hb (hirr v hvS b)

/-- If `D` is reduced and ordered and its evaluation depends only on `S`, then `D.vars ⊆ S`. -/
theorem vars_subset_of_isReduced_of_eqOn_eval [LinearOrder V]
    {D : AlgebraicDecisionDiagram V α} {S : Finset V} (hred : D.IsReduced)
    (hdep : ∀ b₁ b₂ : V → Bool, (∀ v ∈ S, b₁ v = b₂ v) → D.eval b₁ = D.eval b₂) :
    D.vars ⊆ S := by
  refine vars_subset_of_isReduced_of_irrelevant hred fun v hvS b => hdep _ _ fun w hwS => ?_
  have hwv : w ≠ v := fun h => hvS (h ▸ hwS)
  rw [Function.update_of_ne hwv true b, Function.update_of_ne hwv false b]

/-- Every ordered ADD on at most `k` variables has tree size at most `2 ^ (k + 1) - 1`. -/
theorem IsOrdered.treeSize_le_two_pow_sub_one [LinearOrder V]
    {D : AlgebraicDecisionDiagram V α} {k : ℕ}
    (hord : D.IsOrdered) (hk : D.vars.card ≤ k) : D.treeSize ≤ 2 ^ (k + 1) - 1 := by
  induction D generalizing k with
  | leaf _ => rw [treeSize_leaf, Nat.pow_succ]; have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
  | branch v lo hi ih_lo ih_hi =>
    rcases hord with ⟨hvlo, hvhi, hlo, hhi⟩
    have hcard : (branch v lo hi).vars.card = (lo.vars ∪ hi.vars).card + 1 := by
      rw [vars_branch, Finset.card_insert_of_notMem (Finset.notMem_union.mpr
        ⟨fun h => lt_irrefl v ((allVarsGt_iff_forall_mem_vars v lo).mp hvlo v h),
         fun h => lt_irrefl v ((allVarsGt_iff_forall_mem_vars v hi).mp hvhi v h)⟩)]
    rcases k with _ | k'
    · omega
    · have hunion : (lo.vars ∪ hi.vars).card ≤ k' := by omega
      have := ih_lo hlo (le_trans (Finset.card_le_card Finset.subset_union_left) hunion)
      have := ih_hi hhi (le_trans (Finset.card_le_card Finset.subset_union_right) hunion)
      have : 1 ≤ 2 ^ (k' + 1) := Nat.one_le_two_pow; rw [treeSize_branch, Nat.pow_succ]; omega

/-- Every reduced ordered ADD on at most `k` variables has tree size at most `2 ^ (k + 1) - 1`. -/
theorem treeSize_le_two_pow_sub_one [LinearOrder V]
    {D : AlgebraicDecisionDiagram V α} {k : ℕ}
    (hred : D.IsReduced) (hk : D.vars.card ≤ k) : D.treeSize ≤ 2 ^ (k + 1) - 1 :=
  hred.isOrdered.treeSize_le_two_pow_sub_one hk

/-- Every reduced ordered ADD on at most `k` variables has DAG size at most `2 ^ (k + 1) - 1`. -/
theorem dagSize_le_two_pow_sub_one [LinearOrder V] [DecidableEq α]
    {D : AlgebraicDecisionDiagram V α} {k : ℕ}
    (hred : D.IsReduced) (hk : D.vars.card ≤ k) : D.dagSize ≤ 2 ^ (k + 1) - 1 :=
  le_trans D.dagSize_le_treeSize (treeSize_le_two_pow_sub_one hred hk)

/-- Every reduced ordered ADD on at most `k` variables has DAG size at most `2 ^ (k + 1)`. -/
theorem dagSize_le_two_pow [LinearOrder V] [DecidableEq α]
    {D : AlgebraicDecisionDiagram V α} {k : ℕ}
    (hred : D.IsReduced) (hk : D.vars.card ≤ k) : D.dagSize ≤ 2 ^ (k + 1) :=
  le_trans (dagSize_le_two_pow_sub_one hred hk) (Nat.sub_le _ _)

end CanonicityEssentialAndBounds

section BenchmarkWitnesses

/-- Concrete reduced ADD witness demonstrating subdiagram sharing (`dagSize = 4 < 5 = treeSize`). -/
private theorem exists_reduced_dagSize_lt_treeSize :
    ∃ D : AlgebraicDecisionDiagram ℕ ℕ, D.IsReduced ∧ D.dagSize < D.treeSize :=
  ⟨branch 0 (branch 1 (leaf 0) (leaf 1)) (leaf 1), by simp [IsReduced, AllVarsGt], by decide⟩

/-- Concrete sharpness witness attaining `dagSize = 2 ^ (1 + 1) - 1` and
`treeSize = 2 ^ (1 + 1) - 1` on a single-variable reduced ADD. -/
private theorem exists_reduced_size_bound_sharp :
    ∃ D : AlgebraicDecisionDiagram ℕ ℕ,
      D.IsReduced ∧ D.vars.card = 1 ∧
        D.treeSize = 2 ^ (1 + 1) - 1 ∧ D.dagSize = 2 ^ (1 + 1) - 1 :=
  ⟨branch 0 (leaf 0) (leaf 1), by simp [IsReduced, AllVarsGt],
    by decide, by decide, by decide⟩

end BenchmarkWitnesses

end AlgebraicDecisionDiagram

end PaperLib
