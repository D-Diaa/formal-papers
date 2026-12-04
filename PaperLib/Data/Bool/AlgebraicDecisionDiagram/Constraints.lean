module

public import PaperLib.Data.Bool.AlgebraicDecisionDiagram.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-!
# Algebraic Decision Diagram Encodings for Boolean and Pseudo-Boolean Constraints

Constructs canonical reduced ordered algebraic decision diagrams (ADDs) for standard Boolean and
pseudo-Boolean constraint families over `ℕ` and embeds them into arbitrary linearly ordered
variable types via strictly monotone variable maps, all under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicDecisionDiagram.embedVars`,
  `PaperLib.AlgebraicDecisionDiagram.finOrderEmb`,
  `PaperLib.AlgebraicDecisionDiagram.embedFinVars`: functorial variable renaming and embedding.
- `PaperLib.AlgebraicDecisionDiagram.clauseNatADD`,
  `PaperLib.AlgebraicDecisionDiagram.clauseADD`: disjunctive clause ADD encoding
  $\bigvee_{i < l} (x_i = p_i)$.
- `PaperLib.AlgebraicDecisionDiagram.xorNatADD`,
  `PaperLib.AlgebraicDecisionDiagram.xorADD`: XOR parity ADD encoding
  $\bigoplus_{i < l} x_i = \mathrm{rhs}$.
- `PaperLib.AlgebraicDecisionDiagram.cardNatADD`,
  `PaperLib.AlgebraicDecisionDiagram.cardADD`: cardinality constraint ADD encoding
  $\sum_{i < l} x_i \ge k$.
- `PaperLib.AlgebraicDecisionDiagram.pbNatADD`,
  `PaperLib.AlgebraicDecisionDiagram.pbADD`: linear pseudo-Boolean inequality ADD encoding
  $\sum_{i < l} w_i x_i \ge \mathrm{rhs}$.

## Main results

- `PaperLib.AlgebraicDecisionDiagram.eval_embedVars`,
  `PaperLib.AlgebraicDecisionDiagram.IsOrdered.embedVars`,
  `PaperLib.AlgebraicDecisionDiagram.IsReduced.embedVars`,
  `PaperLib.AlgebraicDecisionDiagram.dagSize_embedVars_le`,
  `PaperLib.AlgebraicDecisionDiagram.dagSize_embedFinVars_eq`: variable-embedding invariants.
- `PaperLib.AlgebraicDecisionDiagram.isReduced_clauseADD`,
  `PaperLib.AlgebraicDecisionDiagram.dagSize_clauseADD_le`,
  `PaperLib.AlgebraicDecisionDiagram.isReduced_xorADD`,
  `PaperLib.AlgebraicDecisionDiagram.dagSize_xorADD_le`: $O(l)$ clause and XOR encodings.
- `PaperLib.AlgebraicDecisionDiagram.isReduced_cardADD`,
  `PaperLib.AlgebraicDecisionDiagram.dagSize_cardADD_le`,
  `PaperLib.AlgebraicDecisionDiagram.dagSize_cardNatADD_majority_ge`,
  `PaperLib.AlgebraicDecisionDiagram.exists_pb_dagSize_gt_linear_bound`: $\Theta(l^2)$
  cardinality bounds and majority separation.
- `PaperLib.AlgebraicDecisionDiagram.isReduced_pbADD`,
  `PaperLib.AlgebraicDecisionDiagram.dagSize_pbADD_le`,
  `PaperLib.AlgebraicDecisionDiagram.dagSize_pbADD_le_sq`: $O(M \cdot l^2)$ pseudo-Boolean
  bounds.

## References

- R. I. Bahar, E. A. Frohm, C. M. Gaona, G. D. Hachtel, E. Macii, A. Pardo, and F. Somenzi,
  *Algebraic Decision Diagrams and Their Applications*, Formal Methods in System Design 10 (1997),
  171–206, `doi:10.1023/A:1008699807402`.
- M. Fujita, P. C. McGeer, and J. C.-Y. Yang, *Multi-Terminal Binary Decision Diagrams: An
  Efficient Data Structure for Matrix Representation*, Formal Methods in System Design 10 (1997),
  149–169, `doi:10.1023/A:1008647823331`.
- D. E. Knuth, *The Art of Computer Programming, Volume 4A: Combinatorial Algorithms, Part 1*,
  Addison-Wesley (2011), `ISBN 978-0-201-03804-0`, §7.1.4.
-/

public section

universe u v w

namespace PaperLib

namespace AlgebraicDecisionDiagram

section VariableEmbedding

/-- Rename every decision variable in an algebraic decision diagram `D` along `f : V → W`. -/
@[expose] def embedVars {V : Type u} {W : Type w} {α : Type v} (f : V → W) :
    AlgebraicDecisionDiagram V α → AlgebraicDecisionDiagram W α
  | leaf c => leaf c
  | branch v lo hi => branch (f v) (lo.embedVars f) (hi.embedVars f)

/-- Definitional characterization of `AlgebraicDecisionDiagram.embedVars`. -/
lemma embedVars_def {V : Type u} {W : Type w} {α : Type v} (f : V → W)
    (D : AlgebraicDecisionDiagram V α) :
    D.embedVars f = match D with
      | leaf c => leaf c
      | branch v lo hi => branch (f v) (lo.embedVars f) (hi.embedVars f) := by
  cases D <;> rfl

/-- Embedding variables in a terminal leaf leaves the leaf unchanged. -/
@[simp, grind =] lemma embedVars_leaf {V : Type u} {W : Type w} {α : Type v}
    (f : V → W) (c : α) :
    (leaf c : AlgebraicDecisionDiagram V α).embedVars f = leaf c := rfl

/-- Embedding variables in a branch node renames its root variable and recurses on children. -/
@[simp, grind =] lemma embedVars_branch {V : Type u} {W : Type w} {α : Type v}
    (f : V → W) (v : V) (lo hi : AlgebraicDecisionDiagram V α) :
    (branch v lo hi).embedVars f = branch (f v) (lo.embedVars f) (hi.embedVars f) := rfl

/-- Evaluating an embedded diagram `D.embedVars f` under `b` agrees with evaluating `D`
under `b ∘ f`. -/
@[simp, grind =] theorem eval_embedVars {V : Type u} {W : Type w} {α : Type v}
    (f : V → W) (D : AlgebraicDecisionDiagram V α) (b : W → Bool) :
    (D.embedVars f).eval b = D.eval (b ∘ f) := by
  induction D with | leaf _ => rfl | branch _ _ _ ih_lo ih_hi =>
    simp only [embedVars_branch, eval_branch, Function.comp_apply, ih_lo, ih_hi]

/-- Strictly monotone variable embedding preserves lower variable bounds `AllVarsGt`. -/
lemma allVarsGt_embedVars {V : Type u} {W : Type w} {α : Type v}
    [Preorder V] [Preorder W] {f : V → W} (hf : StrictMono f)
    {D : AlgebraicDecisionDiagram V α} {v : V} (hv : D.AllVarsGt v) :
    (D.embedVars f).AllVarsGt (f v) := by
  induction D with | leaf _ => trivial | branch _ _ _ ih_lo ih_hi =>
    exact ⟨hf hv.1, ih_lo hv.2.1, ih_hi hv.2.2⟩

/-- Strictly monotone variable embedding preserves the ordered invariant `IsOrdered`. -/
theorem IsOrdered.embedVars {V : Type u} {W : Type w} {α : Type v}
    [Preorder V] [Preorder W] {f : V → W} (hf : StrictMono f)
    {D : AlgebraicDecisionDiagram V α} (h : D.IsOrdered) :
    (D.embedVars f).IsOrdered := by
  induction D with | leaf _ => trivial | branch _ _ _ ih_lo ih_hi =>
    exact ⟨allVarsGt_embedVars hf h.1, allVarsGt_embedVars hf h.2.1, ih_lo h.2.2.1, ih_hi h.2.2.2⟩

/-- Injective variable embedding is injective on algebraic decision diagrams. -/
lemma embedVars_injective {V : Type u} {W : Type w} {α : Type v}
    {f : V → W} (hf : Function.Injective f) :
    Function.Injective (embedVars (α := α) f) := by
  intro D₁ D₂ h; induction D₁ generalizing D₂ with
  | leaf _ => cases D₂ with
    | leaf _ => simp only [embedVars_leaf, leaf.injEq] at h; rw [h]
    | branch _ _ _ => simp at h
  | branch _ _ _ ih_lo ih_hi => cases D₂ with
    | leaf _ => simp at h
    | branch _ _ _ =>
      simp only [embedVars_branch, branch.injEq] at h; rw [hf h.1, ih_lo h.2.1, ih_hi h.2.2]

/-- Strictly monotone variable embedding preserves the reduced invariant `IsReduced`. -/
theorem IsReduced.embedVars {V : Type u} {W : Type w} {α : Type v}
    [LinearOrder V] [Preorder W] {f : V → W} (hf : StrictMono f)
    {D : AlgebraicDecisionDiagram V α} (h : D.IsReduced) :
    (D.embedVars f).IsReduced := by
  induction D with
  | leaf _ => trivial
  | branch _ _ _ ih_lo ih_hi =>
    refine ⟨fun heq => h.1 (embedVars_injective hf.injective heq), allVarsGt_embedVars hf h.2.1,
      allVarsGt_embedVars hf h.2.2.1, ih_lo h.2.2.2.1, ih_hi h.2.2.2.2⟩

/-- Variables of `D.embedVars f` are contained in `D.vars.image f`. -/
lemma vars_embedVars_subset {V : Type u} {W : Type w} {α : Type v}
    [DecidableEq V] [DecidableEq W] (f : V → W) (D : AlgebraicDecisionDiagram V α) :
    (D.embedVars f).vars ⊆ D.vars.image f := by
  induction D with
  | leaf _ => simp
  | branch v _ _ ih_lo ih_hi =>
    simp only [embedVars_branch, vars_branch, Finset.image_insert, Finset.image_union]
    exact Finset.insert_subset_insert (f v) (Finset.union_subset_union ih_lo ih_hi)

/-- Subdiagrams of `D.embedVars f` are contained in `D.subdiagrams.image (embedVars f)`. -/
lemma subdiagrams_embedVars_subset {V : Type u} {W : Type w} {α : Type v}
    [DecidableEq V] [DecidableEq W] [DecidableEq α]
    (f : V → W) (D : AlgebraicDecisionDiagram V α) :
    (D.embedVars f).subdiagrams ⊆ D.subdiagrams.image (embedVars f) := by
  induction D with
  | leaf _ => simp
  | branch _ _ _ ih_lo ih_hi =>
    simp only [embedVars_branch, subdiagrams_branch, Finset.image_insert, Finset.image_union]
    exact Finset.insert_subset_insert _ (Finset.union_subset_union ih_lo ih_hi)

/-- Embedding variables never increases the DAG size of an algebraic decision diagram. -/
theorem dagSize_embedVars_le {V : Type u} {W : Type w} {α : Type v}
    [DecidableEq V] [DecidableEq W] [DecidableEq α]
    (f : V → W) (D : AlgebraicDecisionDiagram V α) :
    (D.embedVars f).dagSize ≤ D.dagSize := by
  rw [dagSize_def, dagSize_def]
  exact (Finset.card_le_card (subdiagrams_embedVars_subset f D)).trans Finset.card_image_le

/-- Strictly monotone enumeration of the elements of a finite set `S` in a linear order. -/
@[expose] def finOrderEmb {V : Type u} [LinearOrder V] (S : Finset V) : Fin S.card → V :=
  fun i ↦ (S.orderIsoOfFin rfl i).1

/-- Definitional characterization of `AlgebraicDecisionDiagram.finOrderEmb`. -/
lemma finOrderEmb_def {V : Type u} [LinearOrder V] (S : Finset V) (i : Fin S.card) :
    finOrderEmb S i = (S.orderIsoOfFin rfl i).1 := rfl

/-- `finOrderEmb S` is strictly monotone on `Fin S.card`. -/
lemma strictMono_finOrderEmb {V : Type u} [LinearOrder V] (S : Finset V) :
    StrictMono (finOrderEmb S) := (S.orderEmbOfFin rfl).strictMono

/-- The range of `finOrderEmb S` is the underlying set of `S`. -/
@[simp] lemma range_finOrderEmb {V : Type u} [LinearOrder V] (S : Finset V) :
    Set.range (finOrderEmb S) = (S : Set V) := S.range_orderEmbOfFin rfl

/-- Embed an ADD whose variables lie in `{0, ..., l - 1}` into `AlgebraicDecisionDiagram V α`
along `vars : Fin l → V` via `embedVars`. -/
@[expose] def embedFinVars {V : Type u} {α : Type v} {l : ℕ} (vars : Fin l → V)
    (D : AlgebraicDecisionDiagram ℕ α) : AlgebraicDecisionDiagram V α :=
  match l with
  | 0 => leaf (D.eval (fun _ => false))
  | k + 1 =>
    D.embedVars (fun i => if h : i < k + 1 then vars ⟨i, h⟩ else vars ⟨0, Nat.zero_lt_succ k⟩)

/-- Definitional characterization of `AlgebraicDecisionDiagram.embedFinVars`. -/
lemma embedFinVars_def {V : Type u} {α : Type v} {l : ℕ} (vars : Fin l → V)
    (D : AlgebraicDecisionDiagram ℕ α) :
    embedFinVars vars D = match l with
      | 0 => leaf (D.eval (fun _ => false))
      | k + 1 =>
        D.embedVars
          (fun i => if h : i < k + 1 then vars ⟨i, h⟩ else vars ⟨0, Nat.zero_lt_succ k⟩) := by
  cases l <;> rfl

private lemma vars_branch_subsets {V : Type u} {α : Type v} [DecidableEq V]
    {v : V} {lo hi : AlgebraicDecisionDiagram V α} {S : Finset V}
    (h : (branch v lo hi).vars ⊆ S) : v ∈ S ∧ lo.vars ⊆ S ∧ hi.vars ⊆ S := by
  rw [vars_branch, Finset.insert_subset_iff, Finset.union_subset_iff] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

private lemma allVarsGt_embedVars_of_lt {V : Type u} {α : Type v} [Preorder V]
    {l : ℕ} {f : ℕ → V} (hf : ∀ {i j : ℕ}, i < j → j < l → f i < f j)
    {D : AlgebraicDecisionDiagram ℕ α} (hbound : D.vars ⊆ Finset.Ico 0 l)
    {u : ℕ} (hu : D.AllVarsGt u) : (D.embedVars f).AllVarsGt (f u) := by
  induction D with
  | leaf _ => trivial
  | branch _ _ _ ih_lo ih_hi =>
    obtain ⟨hw, hlo, hhi⟩ := vars_branch_subsets hbound
    exact ⟨hf hu.1 (Finset.mem_Ico.mp hw).2, ih_lo hlo hu.2.1, ih_hi hhi hu.2.2⟩

private lemma embedVars_injOn_of_lt {V : Type u} {α : Type v} [LinearOrder V]
    {l : ℕ} {f : ℕ → V} (hf : ∀ {i j : ℕ}, i < j → j < l → f i < f j)
    {D₁ D₂ : AlgebraicDecisionDiagram ℕ α}
    (h₁ : D₁.vars ⊆ Finset.Ico 0 l) (h₂ : D₂.vars ⊆ Finset.Ico 0 l)
    (heq : D₁.embedVars f = D₂.embedVars f) : D₁ = D₂ := by
  induction D₁ generalizing D₂ with
  | leaf c₁ => cases D₂ with
    | leaf c₂ => simp only [embedVars_leaf, leaf.injEq] at heq; rw [heq]
    | branch _ _ _ => simp at heq
  | branch v₁ lo₁ hi₁ ih_lo ih_hi => cases D₂ with
    | leaf _ => simp at heq
    | branch v₂ lo₂ hi₂ =>
      simp only [embedVars_branch, branch.injEq] at heq
      obtain ⟨hv₁, hlo₁, hhi₁⟩ := vars_branch_subsets h₁
      obtain ⟨hv₂, hlo₂, hhi₂⟩ := vars_branch_subsets h₂
      have hv : v₁ = v₂ := by
        rcases Nat.lt_trichotomy v₁ v₂ with hlt | rfl | hgt
        · exact False.elim (ne_of_lt (hf hlt (Finset.mem_Ico.mp hv₂).2) heq.1)
        · rfl
        · exact False.elim (ne_of_gt (hf hgt (Finset.mem_Ico.mp hv₁).2) heq.1)
      rw [hv, ih_lo hlo₁ hlo₂ heq.2.1, ih_hi hhi₁ hhi₂ heq.2.2]

private lemma isReduced_embedFinVars {V : Type u} {α : Type v} [LinearOrder V]
    {l : ℕ} {vars : Fin l → V} (hmono : StrictMono vars)
    {D : AlgebraicDecisionDiagram ℕ α} (hbound : D.vars ⊆ Finset.Ico 0 l)
    (hred : D.IsReduced) : (embedFinVars vars D).IsReduced := by
  cases l with
  | zero => simp [embedFinVars_def]
  | succ k =>
    rw [embedFinVars_def]
    let f : ℕ → V := fun i => if h : i < k + 1 then vars ⟨i, h⟩ else vars ⟨0, Nat.zero_lt_succ k⟩
    have hf : ∀ {i j : ℕ}, i < j → j < k + 1 → f i < f j := fun {i j} hij hj => by
      have hi : i < k + 1 := lt_trans hij hj
      simp only [f, hi, hj, ↓reduceDIte]; exact hmono (Fin.mk_lt_mk.mpr hij)
    induction D with
    | leaf _ => trivial
    | branch _ _ _ ih_lo ih_hi =>
      obtain ⟨_, hlo, hhi⟩ := vars_branch_subsets hbound
      exact ⟨fun heq => hred.1 (embedVars_injOn_of_lt hf hlo hhi heq),
        allVarsGt_embedVars_of_lt hf hlo hred.2.1, allVarsGt_embedVars_of_lt hf hhi hred.2.2.1,
        ih_lo hred.2.2.2.1 hlo, ih_hi hred.2.2.2.2 hhi⟩

private lemma eval_embedFinVars_nat {V : Type u} {α : Type v} {l : ℕ}
    (vars : Fin l → V) {D : AlgebraicDecisionDiagram ℕ α}
    (hbound : D.vars ⊆ Finset.Ico 0 l) (b : V → Bool) :
    (embedFinVars vars D).eval b =
      D.eval (fun i => if h : i < l then b (vars ⟨i, h⟩) else false) := by
  cases l with
  | zero =>
    rw [embedFinVars_def, eval_leaf]
    exact eval_eq_of_eqOn_vars fun v hv => by have := Finset.mem_Ico.mp (hbound hv); omega
  | succ k =>
    rw [embedFinVars_def, eval_embedVars]
    refine eval_eq_of_eqOn_vars fun v hv => ?_
    have hvl : v < k + 1 := (Finset.mem_Ico.mp (hbound hv)).2
    simp only [Function.comp_apply, hvl, ↓reduceDIte]

private lemma vars_embedFinVars_subset {V : Type u} {α : Type v} [DecidableEq V]
    {l : ℕ} (vars : Fin l → V) {D : AlgebraicDecisionDiagram ℕ α}
    (hbound : D.vars ⊆ Finset.Ico 0 l) : (embedFinVars vars D).vars ⊆ Finset.univ.image vars := by
  cases l with
  | zero => simp [embedFinVars_def]
  | succ k =>
    rw [embedFinVars_def]
    refine (vars_embedVars_subset _ D).trans fun w hw => ?_
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    have hvl : v < k + 1 := (Finset.mem_Ico.mp (hbound hv)).2
    simp only [hvl, ↓reduceDIte]
    exact Finset.mem_image_of_mem vars (Finset.mem_univ _)

private lemma dagSize_embedFinVars_le {V : Type u} {α : Type v} [DecidableEq V] [DecidableEq α]
    {l : ℕ} (vars : Fin l → V) (D : AlgebraicDecisionDiagram ℕ α) :
    (embedFinVars vars D).dagSize ≤ D.dagSize := by
  cases l with
  | zero =>
    rw [embedFinVars_def, dagSize_def, subdiagrams_leaf, Finset.card_singleton]; exact D.dagSize_pos
  | succ k => rw [embedFinVars_def]; exact dagSize_embedVars_le _ D

private lemma subdiagrams_embedVars {V : Type u} {W : Type w} {α : Type v}
    [DecidableEq V] [DecidableEq W] [DecidableEq α]
    (f : V → W) (D : AlgebraicDecisionDiagram V α) :
    (D.embedVars f).subdiagrams = D.subdiagrams.image (embedVars f) := by
  induction D with
  | leaf _ => simp
  | branch _ _ _ ih_lo ih_hi =>
    simp [subdiagrams_branch, Finset.image_insert, Finset.image_union, ih_lo, ih_hi]

private lemma vars_subset_of_mem_subdiagrams {V : Type u} {α : Type v}
    [DecidableEq V] [DecidableEq α] {D₁ D₂ : AlgebraicDecisionDiagram V α}
    (h : D₁ ∈ D₂.subdiagrams) : D₁.vars ⊆ D₂.vars := by
  induction D₂ with
  | leaf _ => rw [subdiagrams_leaf, Finset.mem_singleton] at h; subst h; exact Finset.Subset.rfl
  | branch _ _ _ ih_lo ih_hi =>
    rw [subdiagrams_branch] at h
    rcases Finset.mem_insert.mp h with rfl | h'
    · exact Finset.Subset.rfl
    · rcases Finset.mem_union.mp h' with hlo | hhi
      · exact (ih_lo hlo).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
      · exact (ih_hi hhi).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

/-- Strictly monotone `embedFinVars` preserves the exact DAG size of any diagram whose variables
lie in `Finset.Ico 0 l`. -/
theorem dagSize_embedFinVars_eq {V : Type u} {α : Type v} [LinearOrder V] [DecidableEq α]
    {l : ℕ} {vars : Fin l → V} (hmono : StrictMono vars)
    {D : AlgebraicDecisionDiagram ℕ α} (hbound : D.vars ⊆ Finset.Ico 0 l) :
    (embedFinVars vars D).dagSize = D.dagSize := by
  cases l with
  | zero =>
    have hleaf : ∃ c, D = leaf c := by
      cases D with
      | leaf c => exact ⟨c, rfl⟩
      | branch v lo hi =>
        exact False.elim (by have := hbound (by simp : v ∈ (branch v lo hi).vars); simp at this)
    rcases hleaf with ⟨c, rfl⟩; simp [embedFinVars_def, dagSize_def]
  | succ k =>
    rw [embedFinVars_def, dagSize_def, dagSize_def, subdiagrams_embedVars]
    exact Finset.card_image_of_injOn fun D₁ h₁ D₂ h₂ heq =>
      embedVars_injOn_of_lt (fun {i j} hij hj => by
        have hi : i < k + 1 := lt_trans hij hj
        simp only [hi, hj, ↓reduceDIte]; exact hmono (Fin.mk_lt_mk.mpr hij))
        ((vars_subset_of_mem_subdiagrams h₁).trans hbound)
        ((vars_subset_of_mem_subdiagrams h₂).trans hbound) heq

end VariableEmbedding

section Helpers

private lemma vars_mkNode_ico_subset {α : Type v} [DecidableEq α]
    (start k : ℕ) {lo hi : AlgebraicDecisionDiagram ℕ α}
    (hlo : lo.vars ⊆ Finset.Ico (start + 1) (start + 1 + k))
    (hhi : hi.vars ⊆ Finset.Ico (start + 1) (start + 1 + k)) :
    (mkNode start lo hi).vars ⊆ Finset.Ico start (start + (k + 1)) :=
  (vars_mkNode_subset start lo hi).trans
    (Finset.insert_subset (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) (Finset.union_subset
      (hlo.trans (Finset.Ico_subset_Ico (Nat.le_succ start) (Nat.le_of_eq (by omega))))
      (hhi.trans (Finset.Ico_subset_Ico (Nat.le_succ start) (Nat.le_of_eq (by omega))))))

private lemma allVarsGt_of_vars_ico {α : Type v} {D : AlgebraicDecisionDiagram ℕ α} {start k : ℕ}
    (h : D.vars ⊆ Finset.Ico (start + 1) (start + 1 + k)) : D.AllVarsGt start := by
  rw [@allVarsGt_iff_forall_mem_vars ℕ]; intro w hw; have := Finset.mem_Ico.mp (h hw); omega

private lemma subdiagrams_mkNode_subset {V : Type u} {α : Type v} [DecidableEq V] [DecidableEq α]
    (v : V) (lo hi : AlgebraicDecisionDiagram V α) :
    (mkNode v lo hi).subdiagrams ⊆ insert (branch v lo hi) (lo.subdiagrams ∪ hi.subdiagrams) := by
  by_cases h : lo = hi
  · subst h; simp [mkNode_def]
  · simp [mkNode_def, h]

private lemma subdiagrams_lo_subset_mkNode {V : Type u} {α : Type v} [DecidableEq V] [DecidableEq α]
    (v : V) (lo hi : AlgebraicDecisionDiagram V α) :
    lo.subdiagrams ⊆ (mkNode v lo hi).subdiagrams := by
  by_cases h : lo = hi
  · subst h; simp [mkNode_def]
  · rw [mkNode_def]; simp [h, Finset.subset_union_left.trans (Finset.subset_insert _ _)]

private lemma subdiagrams_hi_subset_mkNode {V : Type u} {α : Type v} [DecidableEq V] [DecidableEq α]
    (v : V) (lo hi : AlgebraicDecisionDiagram V α) :
    hi.subdiagrams ⊆ (mkNode v lo hi).subdiagrams := by
  by_cases h : lo = hi
  · subst h; simp [mkNode_def]
  · rw [mkNode_def]; simp [h, Finset.subset_union_right.trans (Finset.subset_insert _ _)]

private lemma subdiagrams_subset_of_mem {V : Type u} {α : Type v} [DecidableEq V] [DecidableEq α]
    {D₁ D₂ : AlgebraicDecisionDiagram V α} (h : D₁ ∈ D₂.subdiagrams) :
    D₁.subdiagrams ⊆ D₂.subdiagrams := by
  induction D₂ with
  | leaf _ => rw [subdiagrams_leaf, Finset.mem_singleton.mp h, subdiagrams_leaf]
  | branch _ _ _ ih_lo ih_hi =>
    rw [subdiagrams_branch] at h
    rcases Finset.mem_insert.mp h with rfl | h1
    · exact Finset.Subset.refl _
    · rcases Finset.mem_union.mp h1 with hlo | hhi
      · exact (ih_lo hlo).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
      · exact (ih_hi hhi).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

end Helpers

section DisjunctiveClause

/-- Reduced ordered ADD over `ℕ` encoding the disjunctive clause
$\bigvee_{j < k} (x_{\mathrm{start} + j} = \mathrm{pol}(\mathrm{start} + j))$,
returning `satVal` when satisfied and `unsatVal` otherwise. -/
@[expose] def clauseNatADD {α : Type v} [DecidableEq α] (pol : ℕ → Bool) (satVal unsatVal : α) :
    ℕ → ℕ → AlgebraicDecisionDiagram ℕ α
  | _, 0 => leaf unsatVal
  | start, k + 1 =>
    if pol start then mkNode start (clauseNatADD pol satVal unsatVal (start + 1) k) (leaf satVal)
    else mkNode start (leaf satVal) (clauseNatADD pol satVal unsatVal (start + 1) k)

/-- Definitional characterization of `AlgebraicDecisionDiagram.clauseNatADD`. -/
lemma clauseNatADD_def {α : Type v} [DecidableEq α] (pol : ℕ → Bool) (satVal unsatVal : α)
    (start k : ℕ) :
    clauseNatADD pol satVal unsatVal start k = match k with
      | 0 => leaf unsatVal
      | k' + 1 =>
        if pol start then
          mkNode start (clauseNatADD pol satVal unsatVal (start + 1) k') (leaf satVal)
        else
          mkNode start (leaf satVal) (clauseNatADD pol satVal unsatVal (start + 1) k') := by
  cases k <;> rfl

/-- Variables appearing in `clauseNatADD pol satVal unsatVal start k` lie in
`Finset.Ico start (start + k)`. -/
lemma vars_clauseNatADD_subset {α : Type v} [DecidableEq α]
    (pol : ℕ → Bool) (satVal unsatVal : α) (start k : ℕ) :
    (clauseNatADD pol satVal unsatVal start k).vars ⊆ Finset.Ico start (start + k) := by
  induction k generalizing start with
  | zero => simp [clauseNatADD_def]
  | succ k ih =>
    rw [clauseNatADD_def]; split_ifs
    · exact vars_mkNode_ico_subset start k (ih (start + 1)) (by simp)
    · exact vars_mkNode_ico_subset start k (by simp) (ih (start + 1))

/-- `clauseNatADD pol satVal unsatVal start k` is reduced and ordered. -/
theorem isReduced_clauseNatADD {α : Type v} [DecidableEq α]
    (pol : ℕ → Bool) (satVal unsatVal : α) (start k : ℕ) :
    (clauseNatADD pol satVal unsatVal start k).IsReduced := by
  induction k generalizing start with
  | zero => simp [clauseNatADD_def]
  | succ k ih =>
    rw [clauseNatADD_def]
    have hgt := allVarsGt_of_vars_ico (vars_clauseNatADD_subset pol satVal unsatVal (start + 1) k)
    split_ifs
    · exact isReduced_mkNode (ih (start + 1)) (isReduced_leaf satVal) hgt (allVarsGt_leaf _ _)
    · exact isReduced_mkNode (isReduced_leaf satVal) (ih (start + 1)) (allVarsGt_leaf _ _) hgt

/-- Evaluation semantics of `clauseNatADD`: returns `satVal` iff some literal
`start + j` (`j < k`) matches `pol (start + j)`. -/
@[simp, grind =] theorem eval_clauseNatADD {α : Type v} [DecidableEq α]
    (pol : ℕ → Bool) (satVal unsatVal : α) (start k : ℕ) (b : ℕ → Bool) :
    (clauseNatADD pol satVal unsatVal start k).eval b =
      if ∃ j < k, b (start + j) = pol (start + j) then satVal else unsatVal := by
  induction k generalizing start with
  | zero => simp [clauseNatADD_def]
  | succ k ih =>
    rw [clauseNatADD_def]
    have hex : (∃ j < k + 1, b (start + j) = pol (start + j)) ↔
        (b start = pol start ∨ ∃ j < k, b (start + 1 + j) = pol (start + 1 + j)) := by
      constructor
      · rintro ⟨j, hj, hbj⟩; rcases j with _ | j'
        · exact Or.inl (by simpa using hbj)
        · exact Or.inr ⟨j', Nat.lt_of_succ_lt_succ hj, by
            simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hbj⟩
      · rintro (h0 | ⟨j', hj', hbj⟩)
        · exact ⟨0, Nat.zero_lt_succ k, by simpa using h0⟩
        · exact ⟨j' + 1, Nat.succ_lt_succ hj', by
            simpa [Nat.add_assoc, Nat.add_comm j' 1] using hbj⟩
    cases hp : pol start <;> simp only [hp, ↓reduceIte, Bool.false_eq_true, eval_mkNode,
      ih (start + 1), eval_leaf, hex] <;> cases b start <;> simp

private lemma card_insert_clauseNatADD_le {α : Type v} [DecidableEq α]
    (pol : ℕ → Bool) (satVal unsatVal : α) (start k : ℕ) :
    (insert (leaf satVal) (clauseNatADD pol satVal unsatVal start k).subdiagrams).card ≤
      k + 2 := by
  induction k generalizing start with
  | zero =>
    rw [clauseNatADD_def, subdiagrams_leaf]; exact (Finset.card_insert_le _ _).trans (by simp)
  | succ k ih =>
    rw [clauseNatADD_def]
    let rest := insert (leaf satVal) (clauseNatADD pol satVal unsatVal (start + 1) k).subdiagrams
    have hsub : ∀ lo hi : AlgebraicDecisionDiagram ℕ α, lo.subdiagrams ⊆ rest →
        hi.subdiagrams ⊆ rest →
        insert (leaf satVal) (mkNode start lo hi).subdiagrams ⊆
          insert (branch start lo hi) rest := by
      intro lo hi hlo hhi z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · rcases Finset.mem_insert.mp (subdiagrams_mkNode_subset start lo hi hz') with rfl | hz''
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem ((Finset.union_subset hlo hhi) hz'')
    have hleaf : (leaf satVal : AlgebraicDecisionDiagram ℕ α).subdiagrams ⊆ rest := by
      rw [subdiagrams_leaf]; exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
    have hih : rest.card ≤ k + 2 := ih (start + 1)
    split_ifs
    · have hc := Finset.card_insert_le
        (branch start (clauseNatADD pol satVal unsatVal (start + 1) k) (leaf satVal)) rest
      exact (Finset.card_le_card (hsub _ _ (Finset.subset_insert _ _) hleaf)).trans (by omega)
    · have hc := Finset.card_insert_le
        (branch start (leaf satVal) (clauseNatADD pol satVal unsatVal (start + 1) k)) rest
      exact (Finset.card_le_card (hsub _ _ hleaf (Finset.subset_insert _ _))).trans (by omega)

/-- Linear DAG size upper bound for `clauseNatADD`: at most `k + 2` distinct subdiagrams. -/
theorem dagSize_clauseNatADD_le {α : Type v} [DecidableEq α]
    (pol : ℕ → Bool) (satVal unsatVal : α) (start k : ℕ) :
    (clauseNatADD pol satVal unsatVal start k).dagSize ≤ k + 2 := by
  rw [dagSize_def]
  exact (Finset.card_le_card (Finset.subset_insert (leaf satVal) _)).trans
    (card_insert_clauseNatADD_le pol satVal unsatVal start k)

/-- Reduced ordered ADD over `V` encoding the disjunctive clause
$\bigvee_{i : \mathrm{Fin}\, l} (x_{\mathrm{vars}(i)} = \mathrm{pol}(i))$. -/
@[expose] def clauseADD {V : Type u} {α : Type v} [DecidableEq α] {l : ℕ}
    (vars : Fin l → V) (pol : Fin l → Bool) (satVal unsatVal : α) :
    AlgebraicDecisionDiagram V α :=
  embedFinVars vars
    (clauseNatADD (fun i => if h : i < l then pol ⟨i, h⟩ else false) satVal unsatVal 0 l)

/-- Definitional characterization of `AlgebraicDecisionDiagram.clauseADD`. -/
lemma clauseADD_def {V : Type u} {α : Type v} [DecidableEq α] {l : ℕ}
    (vars : Fin l → V) (pol : Fin l → Bool) (satVal unsatVal : α) :
    clauseADD vars pol satVal unsatVal = embedFinVars vars
      (clauseNatADD (fun i => if h : i < l then pol ⟨i, h⟩ else false)
        satVal unsatVal 0 l) := rfl

/-- `clauseADD vars pol satVal unsatVal` is reduced and ordered whenever `vars` is strictly
monotone. -/
theorem isReduced_clauseADD {V : Type u} {α : Type v} [LinearOrder V] [DecidableEq α] {l : ℕ}
    {vars : Fin l → V} (hmono : StrictMono vars)
    (pol : Fin l → Bool) (satVal unsatVal : α) :
    (clauseADD vars pol satVal unsatVal).IsReduced :=
  isReduced_embedFinVars hmono (by simpa using vars_clauseNatADD_subset _ satVal unsatVal 0 l)
    (isReduced_clauseNatADD _ satVal unsatVal 0 l)

/-- Evaluation semantics of `clauseADD`. -/
@[simp, grind =] theorem eval_clauseADD {V : Type u} {α : Type v} [DecidableEq α]
    {l : ℕ} (vars : Fin l → V) (pol : Fin l → Bool) (satVal unsatVal : α) (b : V → Bool) :
    (clauseADD vars pol satVal unsatVal).eval b =
      if ∃ i : Fin l, b (vars i) = pol i then satVal else unsatVal := by
  rw [clauseADD_def, eval_embedFinVars_nat vars
    (by simpa using vars_clauseNatADD_subset _ satVal unsatVal 0 l) b, eval_clauseNatADD]
  have hex : (∃ j < l, (if h : 0 + j < l then b (vars ⟨0 + j, h⟩) else false) =
      (if h : 0 + j < l then pol ⟨0 + j, h⟩ else false)) ↔ ∃ i : Fin l, b (vars i) = pol i :=
    ⟨fun ⟨j, hj, hbj⟩ => ⟨⟨j, hj⟩, by simpa [hj] using hbj⟩,
      fun ⟨i, hi⟩ => ⟨i.1, i.2, by simpa [i.2] using hi⟩⟩
  simp only [hex]

/-- Variables appearing in `clauseADD vars pol satVal unsatVal` belong to
`Finset.univ.image vars`. -/
lemma vars_clauseADD_subset {V : Type u} {α : Type v} [DecidableEq V] [DecidableEq α] {l : ℕ}
    (vars : Fin l → V) (pol : Fin l → Bool) (satVal unsatVal : α) :
    (clauseADD vars pol satVal unsatVal).vars ⊆ Finset.univ.image vars :=
  vars_embedFinVars_subset vars (by simpa using vars_clauseNatADD_subset _ satVal unsatVal 0 l)

/-- Linear DAG size upper bound for `clauseADD`: at most `l + 2` distinct subdiagrams. -/
theorem dagSize_clauseADD_le {V : Type u} {α : Type v} [DecidableEq V] [DecidableEq α] {l : ℕ}
    (vars : Fin l → V) (pol : Fin l → Bool) (satVal unsatVal : α) :
    (clauseADD vars pol satVal unsatVal).dagSize ≤ l + 2 :=
  (dagSize_embedFinVars_le vars _).trans (dagSize_clauseNatADD_le _ satVal unsatVal 0 l)

end DisjunctiveClause

section XorParity

/-- Reduced ordered ADD over `ℕ` encoding the XOR parity constraint
$\bigoplus_{j < k} x_{\mathrm{start} + j} = \mathrm{rhs}$, returning `satVal` when satisfied
and `unsatVal` otherwise. -/
@[expose] def xorNatADD {α : Type v} [DecidableEq α] (satVal unsatVal : α) :
    ℕ → ℕ → Bool → AlgebraicDecisionDiagram ℕ α
  | _, 0, rhs => if rhs then leaf unsatVal else leaf satVal
  | start, k + 1, rhs =>
    mkNode start (xorNatADD satVal unsatVal (start + 1) k rhs)
      (xorNatADD satVal unsatVal (start + 1) k (!rhs))

/-- Definitional characterization of `AlgebraicDecisionDiagram.xorNatADD`. -/
lemma xorNatADD_def {α : Type v} [DecidableEq α] (satVal unsatVal : α)
    (start k : ℕ) (rhs : Bool) :
    xorNatADD satVal unsatVal start k rhs = match k with
      | 0 => if rhs then leaf unsatVal else leaf satVal
      | k' + 1 =>
        mkNode start (xorNatADD satVal unsatVal (start + 1) k' rhs)
          (xorNatADD satVal unsatVal (start + 1) k' (!rhs)) := by
  cases k <;> rfl

/-- Variables appearing in `xorNatADD satVal unsatVal start k rhs` lie in
`Finset.Ico start (start + k)`. -/
lemma vars_xorNatADD_subset {α : Type v} [DecidableEq α]
    (satVal unsatVal : α) (start k : ℕ) (rhs : Bool) :
    (xorNatADD satVal unsatVal start k rhs).vars ⊆ Finset.Ico start (start + k) := by
  induction k generalizing start rhs with
  | zero => rw [xorNatADD_def]; split_ifs <;> simp
  | succ k ih =>
    rw [xorNatADD_def]
    exact vars_mkNode_ico_subset start k (ih (start + 1) rhs) (ih (start + 1) (!rhs))

/-- `xorNatADD satVal unsatVal start k rhs` is reduced and ordered. -/
theorem isReduced_xorNatADD {α : Type v} [DecidableEq α]
    (satVal unsatVal : α) (start k : ℕ) (rhs : Bool) :
    (xorNatADD satVal unsatVal start k rhs).IsReduced := by
  induction k generalizing start rhs with
  | zero => rw [xorNatADD_def]; split_ifs <;> exact isReduced_leaf _
  | succ k ih =>
    rw [xorNatADD_def]
    exact isReduced_mkNode (ih (start + 1) rhs) (ih (start + 1) (!rhs))
      (allVarsGt_of_vars_ico (vars_xorNatADD_subset satVal unsatVal (start + 1) k rhs))
      (allVarsGt_of_vars_ico (vars_xorNatADD_subset satVal unsatVal (start + 1) k (!rhs)))

/-- Evaluation semantics of `xorNatADD`: returns `satVal` iff the XOR fold of
`b (start + j)` over `j < k` equals `rhs`. -/
@[simp, grind =] theorem eval_xorNatADD {α : Type v} [DecidableEq α]
    (satVal unsatVal : α) (start k : ℕ) (rhs : Bool) (b : ℕ → Bool) :
    (xorNatADD satVal unsatVal start k rhs).eval b =
      if Fin.foldr k (fun j acc => xor (b (start + j)) acc) false = rhs then satVal
      else unsatVal := by
  induction k generalizing start rhs with
  | zero => rw [xorNatADD_def, Fin.foldr_zero]; cases rhs <;> simp
  | succ k ih =>
    rw [xorNatADD_def, eval_mkNode, ih (start + 1) rhs, ih (start + 1) (!rhs), Fin.foldr_succ]
    rw [show (fun (j : Fin k) acc => xor (b (start + (j.succ : ℕ))) acc) =
        (fun (j : Fin k) acc => xor (b (start + 1 + j)) acc) by
      ext j acc; simp [Nat.add_assoc, Nat.add_comm 1 (j : ℕ)]]
    cases hb : b start <;> cases rhs <;>
      cases Fin.foldr k (fun (j : Fin k) acc => xor (b (start + 1 + j)) acc) false <;> simp [hb]

private lemma card_union_xorNatADD_le {α : Type v} [DecidableEq α]
    (satVal unsatVal : α) (start k : ℕ) :
    ((xorNatADD satVal unsatVal start k false).subdiagrams ∪
      (xorNatADD satVal unsatVal start k true).subdiagrams).card ≤ 2 * k + 2 := by
  induction k generalizing start with
  | zero =>
    simp only [xorNatADD_def, Bool.false_eq_true, ↓reduceIte, subdiagrams_leaf]
    exact (Finset.card_union_le _ _).trans (by simp)
  | succ k ih =>
    set f0 := xorNatADD satVal unsatVal (start + 1) k false
    set t0 := xorNatADD satVal unsatVal (start + 1) k true
    rw [show xorNatADD satVal unsatVal start (k + 1) false = mkNode start f0 t0 from rfl,
      show xorNatADD satVal unsatVal start (k + 1) true = mkNode start t0 f0 from rfl]
    have hsub : (mkNode start f0 t0).subdiagrams ∪ (mkNode start t0 f0).subdiagrams ⊆
        insert (branch start f0 t0)
          (insert (branch start t0 f0) (f0.subdiagrams ∪ t0.subdiagrams)) := by
      intro z hz; rcases Finset.mem_union.mp hz with hz1 | hz2
      · rcases Finset.mem_insert.mp (subdiagrams_mkNode_subset start f0 t0 hz1) with rfl | hz1'
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz1')
      · rcases Finset.mem_insert.mp (subdiagrams_mkNode_subset start t0 f0 hz2) with rfl | hz2'
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            ((Finset.union_subset Finset.subset_union_right Finset.subset_union_left) hz2'))
    have h1 := Finset.card_insert_le (branch start f0 t0)
      (insert (branch start t0 f0) (f0.subdiagrams ∪ t0.subdiagrams))
    have h2 := Finset.card_insert_le (branch start t0 f0) (f0.subdiagrams ∪ t0.subdiagrams)
    have h3 : (f0.subdiagrams ∪ t0.subdiagrams).card ≤ 2 * k + 2 := ih (start + 1)
    exact (Finset.card_le_card hsub).trans (by omega)

/-- Linear DAG size upper bound for `xorNatADD`: at most `2 * k + 2` distinct subdiagrams. -/
theorem dagSize_xorNatADD_le {α : Type v} [DecidableEq α]
    (satVal unsatVal : α) (start k : ℕ) (rhs : Bool) :
    (xorNatADD satVal unsatVal start k rhs).dagSize ≤ 2 * k + 2 := by
  rw [dagSize_def]
  cases rhs
  · exact (Finset.card_le_card Finset.subset_union_left).trans (card_union_xorNatADD_le _ _ _ _)
  · exact (Finset.card_le_card Finset.subset_union_right).trans (card_union_xorNatADD_le _ _ _ _)

/-- Reduced ordered ADD over `V` encoding the XOR parity constraint
$\bigoplus_{i : \mathrm{Fin}\, l} x_{\mathrm{vars}(i)} = \mathrm{rhs}$. -/
@[expose] def xorADD {V : Type u} {α : Type v} [DecidableEq α] {l : ℕ}
    (vars : Fin l → V) (rhs : Bool) (satVal unsatVal : α) : AlgebraicDecisionDiagram V α :=
  embedFinVars vars (xorNatADD satVal unsatVal 0 l rhs)

/-- Definitional characterization of `AlgebraicDecisionDiagram.xorADD`. -/
lemma xorADD_def {V : Type u} {α : Type v} [DecidableEq α] {l : ℕ}
    (vars : Fin l → V) (rhs : Bool) (satVal unsatVal : α) :
    xorADD vars rhs satVal unsatVal =
      embedFinVars vars (xorNatADD satVal unsatVal 0 l rhs) := rfl

/-- `xorADD vars rhs satVal unsatVal` is reduced and ordered whenever `vars` is strictly
monotone. -/
theorem isReduced_xorADD {V : Type u} {α : Type v} [LinearOrder V] [DecidableEq α] {l : ℕ}
    {vars : Fin l → V} (hmono : StrictMono vars) (rhs : Bool) (satVal unsatVal : α) :
    (xorADD vars rhs satVal unsatVal).IsReduced :=
  isReduced_embedFinVars hmono
    (by simpa using vars_xorNatADD_subset satVal unsatVal 0 l rhs)
    (isReduced_xorNatADD satVal unsatVal 0 l rhs)

/-- Evaluation semantics of `xorADD`. -/
@[simp, grind =] theorem eval_xorADD {V : Type u} {α : Type v} [DecidableEq α]
    {l : ℕ} (vars : Fin l → V) (rhs : Bool) (satVal unsatVal : α) (b : V → Bool) :
    (xorADD vars rhs satVal unsatVal).eval b =
      if Fin.foldr l (fun i acc => xor (b (vars i)) acc) false = rhs then
        satVal
      else
        unsatVal := by
  rw [xorADD_def, eval_embedFinVars_nat vars
    (by simpa using vars_xorNatADD_subset satVal unsatVal 0 l rhs) b, eval_xorNatADD]
  have hfold : Fin.foldr l
      (fun (j : Fin l) acc => xor (if h : 0 + j < l then b (vars ⟨0 + j, h⟩) else false) acc)
      false = Fin.foldr l (fun i acc => xor (b (vars i)) acc) false := by
    congr 1; ext i acc; simp [i.isLt]
  rw [hfold]

/-- Variables appearing in `xorADD vars rhs satVal unsatVal` belong to
`Finset.univ.image vars`. -/
lemma vars_xorADD_subset {V : Type u} {α : Type v} [DecidableEq V] [DecidableEq α] {l : ℕ}
    (vars : Fin l → V) (rhs : Bool) (satVal unsatVal : α) :
    (xorADD vars rhs satVal unsatVal).vars ⊆ Finset.univ.image vars :=
  vars_embedFinVars_subset vars (by simpa using vars_xorNatADD_subset satVal unsatVal 0 l rhs)

/-- Linear DAG size upper bound for `xorADD`: at most `2 * l + 2` distinct subdiagrams. -/
theorem dagSize_xorADD_le {V : Type u} {α : Type v} [DecidableEq V] [DecidableEq α] {l : ℕ}
    (vars : Fin l → V) (rhs : Bool) (satVal unsatVal : α) :
    (xorADD vars rhs satVal unsatVal).dagSize ≤ 2 * l + 2 :=
  (dagSize_embedFinVars_le vars _).trans (dagSize_xorNatADD_le satVal unsatVal 0 l rhs)

end XorParity

section CardinalityConstraint

/-- Reduced ordered ADD over `ℕ` encoding the cardinality threshold constraint
$\sum_{j < k} x_{\mathrm{start} + j} \ge \mathrm{need}$, returning `satVal` when satisfied
and `unsatVal` otherwise. -/
@[expose] def cardNatADD {α : Type v} [DecidableEq α] (satVal unsatVal : α) :
    ℕ → ℕ → ℕ → AlgebraicDecisionDiagram ℕ α
  | _, 0, need => if need == 0 then leaf satVal else leaf unsatVal
  | start, k + 1, need =>
    if need == 0 then leaf satVal
    else if k + 1 < need then leaf unsatVal
    else mkNode start (cardNatADD satVal unsatVal (start + 1) k need)
      (cardNatADD satVal unsatVal (start + 1) k (need - 1))

/-- Definitional characterization of `AlgebraicDecisionDiagram.cardNatADD`. -/
lemma cardNatADD_def {α : Type v} [DecidableEq α] (satVal unsatVal : α) (start k need : ℕ) :
    cardNatADD satVal unsatVal start k need = match k with
      | 0 => if need == 0 then leaf satVal else leaf unsatVal
      | k' + 1 =>
        if need == 0 then leaf satVal
        else if k' + 1 < need then leaf unsatVal
        else mkNode start (cardNatADD satVal unsatVal (start + 1) k' need)
          (cardNatADD satVal unsatVal (start + 1) k' (need - 1)) := by
  cases k <;> rfl

/-- Variables appearing in `cardNatADD satVal unsatVal start k need` lie in
`Finset.Ico start (start + k)`. -/
lemma vars_cardNatADD_subset {α : Type v} [DecidableEq α]
    (satVal unsatVal : α) (start k need : ℕ) :
    (cardNatADD satVal unsatVal start k need).vars ⊆ Finset.Ico start (start + k) := by
  induction k generalizing start need with
  | zero => rw [cardNatADD_def]; split_ifs <;> simp
  | succ k ih =>
    rw [cardNatADD_def]; by_cases h0 : need = 0
    · simp [h0]
    · by_cases hlt : k + 1 < need
      · simp [h0, hlt]
      · simp only [h0, beq_iff_eq, ↓reduceIte, hlt]
        exact vars_mkNode_ico_subset start k (ih (start + 1) need) (ih (start + 1) (need - 1))

/-- `cardNatADD satVal unsatVal start k need` is reduced and ordered. -/
theorem isReduced_cardNatADD {α : Type v} [DecidableEq α]
    (satVal unsatVal : α) (start k need : ℕ) :
    (cardNatADD satVal unsatVal start k need).IsReduced := by
  induction k generalizing start need with
  | zero => rw [cardNatADD_def]; split_ifs <;> exact isReduced_leaf _
  | succ k ih =>
    rw [cardNatADD_def]; by_cases h0 : need = 0
    · simp [h0]
    · by_cases hlt : k + 1 < need
      · simp [h0, hlt]
      · simp only [h0, beq_iff_eq, ↓reduceIte, hlt]
        exact isReduced_mkNode (ih (start + 1) need) (ih (start + 1) (need - 1))
          (allVarsGt_of_vars_ico (vars_cardNatADD_subset satVal unsatVal (start + 1) k need))
          (allVarsGt_of_vars_ico (vars_cardNatADD_subset satVal unsatVal (start + 1) k (need - 1)))

private lemma card_filter_range_succ {k : ℕ} (p : ℕ → Bool) :
    ((Finset.range (k + 1)).filter (fun j => p j = true)).card =
      ((Finset.range k).filter (fun j => p (j + 1) = true)).card +
        if p 0 = true then 1 else 0 := by
  have hdisj : Disjoint (if p 0 = true then ({0} : Finset ℕ) else ∅)
      (((Finset.range k).filter (fun j => p (j + 1) = true)).image Nat.succ) := by
    split_ifs <;> simp
  have heq : (Finset.range (k + 1)).filter (fun j => p j = true) =
      (if p 0 = true then ({0} : Finset ℕ) else ∅) ∪
        (((Finset.range k).filter (fun j => p (j + 1) = true)).image Nat.succ) := by
    ext x; rcases x with _ | x' <;> split_ifs with h0 <;> simp [h0]
  rw [heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Nat.succ_injective, Nat.add_comm]; split_ifs <;> simp

/-- Evaluation semantics of `cardNatADD`: returns `satVal` iff at least `need` of the
variables `start + j` (`j < k`) are `true`. -/
@[simp, grind =] theorem eval_cardNatADD {α : Type v} [DecidableEq α]
    (satVal unsatVal : α) (start k need : ℕ) (b : ℕ → Bool) :
    (cardNatADD satVal unsatVal start k need).eval b =
      if need ≤ ((Finset.range k).filter (fun j => b (start + j) = true)).card then
        satVal
      else
        unsatVal := by
  induction k generalizing start need with
  | zero => rw [cardNatADD_def]; rcases need with _ | need' <;> simp
  | succ k ih =>
    rw [cardNatADD_def]
    have hcnt : ((Finset.range (k + 1)).filter (fun j => b (start + j) = true)).card =
        ((Finset.range k).filter (fun j => b (start + 1 + j) = true)).card +
          if b start = true then 1 else 0 := by
      simpa [Nat.add_assoc, Nat.add_comm 1] using
        card_filter_range_succ (k := k) (fun j => b (start + j))
    by_cases h0 : need = 0
    · subst h0; simp
    · simp only [h0, beq_iff_eq, ↓reduceIte]
      by_cases hlt : k + 1 < need
      · have hle : ((Finset.range (k + 1)).filter (fun j => b (start + j) = true)).card ≤ k + 1 :=
          (Finset.card_filter_le _ _).trans (by simp)
        simp [hlt, show ¬ (need ≤ ((Finset.range (k + 1)).filter
          (fun j => b (start + j) = true)).card) by omega]
      · simp only [hlt, ↓reduceIte, eval_mkNode, ih (start + 1) need,
          ih (start + 1) (need - 1), hcnt]
        cases b start <;> simp [show need - 1 ≤ ((Finset.range k).filter
          (fun j => b (start + 1 + j) = true)).card ↔ need ≤ ((Finset.range k).filter
            (fun j => b (start + 1 + j) = true)).card + 1 by omega]

private def cardSubPool {α : Type v} [DecidableEq α]
    (satVal unsatVal : α) (start k : ℕ) : Finset (AlgebraicDecisionDiagram ℕ α) :=
  insert (leaf satVal) (insert (leaf unsatVal)
    ((Finset.Icc 1 k).biUnion (fun need => (cardNatADD satVal unsatVal start k need).subdiagrams)))

private lemma subdiagrams_cardNatADD_subset_pool {α : Type v} [DecidableEq α]
    (satVal unsatVal : α) (start k need : ℕ) :
    (cardNatADD satVal unsatVal start k need).subdiagrams ⊆
      cardSubPool satVal unsatVal start k := by
  by_cases h0 : need = 0
  · subst h0; have hleaf : cardNatADD satVal unsatVal start k 0 = leaf satVal := by
      cases k <;> simp [cardNatADD_def]
    rw [hleaf, subdiagrams_leaf]; exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  · by_cases hk : k < need
    · have hleaf : cardNatADD satVal unsatVal start k need = leaf unsatVal := by
        cases k with
        | zero => simp [cardNatADD_def, h0]
        | succ k' => rw [cardNatADD_def]; simp [h0, hk]
      rw [hleaf, subdiagrams_leaf]
      exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · exact Finset.Subset.trans (Finset.subset_biUnion_of_mem
          (fun m => (cardNatADD satVal unsatVal start k m).subdiagrams)
          (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0, by omega⟩))
        ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))

private lemma card_cardSubPool_le {α : Type v} [DecidableEq α]
    (satVal unsatVal : α) (start k : ℕ) :
    (cardSubPool satVal unsatVal start k).card ≤ k * (k + 1) / 2 + 2 := by
  induction k generalizing start with
  | zero =>
    rw [cardSubPool, show (Finset.Icc 1 0 : Finset ℕ) = ∅ from rfl, Finset.biUnion_empty]
    exact (Finset.card_insert_le _ _).trans (by simp)
  | succ k ih =>
    let newNodes : Finset (AlgebraicDecisionDiagram ℕ α) :=
      (Finset.Icc 1 (k + 1)).image (fun need =>
        branch start (cardNatADD satVal unsatVal (start + 1) k need)
          (cardNatADD satVal unsatVal (start + 1) k (need - 1)))
    have hsub : cardSubPool satVal unsatVal start (k + 1) ⊆
        cardSubPool satVal unsatVal (start + 1) k ∪ newNodes := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · rcases Finset.mem_biUnion.mp hz2 with ⟨need, hneed, hz3⟩
          have hne0 : need ≠ 0 := by have := (Finset.mem_Icc.mp hneed).1; omega
          have hnlt : ¬ (k + 1 < need) := by have := (Finset.mem_Icc.mp hneed).2; omega
          rw [cardNatADD_def] at hz3; simp only [hne0, beq_iff_eq, ↓reduceIte, hnlt] at hz3
          rcases Finset.mem_insert.mp (subdiagrams_mkNode_subset start _ _ hz3) with rfl | hz4
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hneed)
          · exact Finset.mem_union_left _ ((Finset.union_subset
              (subdiagrams_cardNatADD_subset_pool _ _ _ _ _)
              (subdiagrams_cardNatADD_subset_pool _ _ _ _ _)) hz4)
    have hcard_new : newNodes.card ≤ k + 1 := Finset.card_image_le.trans (by simp)
    have hih := ih (start + 1)
    have hsum : k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 1 + 1) / 2 := by
      rw [← Nat.add_mul_div_left (k * (k + 1)) (k + 1) (by decide : 0 < 2),
        show k * (k + 1) + 2 * (k + 1) = (k + 1) * (k + 1 + 1) by ring]
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

/-- Quadratic DAG size upper bound for `cardNatADD`: at most `k * (k + 1) / 2 + 2`
distinct subdiagrams. -/
theorem dagSize_cardNatADD_le {α : Type v} [DecidableEq α]
    (satVal unsatVal : α) (start k need : ℕ) :
    (cardNatADD satVal unsatVal start k need).dagSize ≤ k * (k + 1) / 2 + 2 := by
  rw [dagSize_def]
  exact (Finset.card_le_card (subdiagrams_cardNatADD_subset_pool _ _ _ _ _)).trans
    (card_cardSubPool_le satVal unsatVal start k)

/-- Coarse quadratic DAG size upper bound for `cardNatADD`: at most `(k + 1) ^ 2 + 2`
distinct subdiagrams. -/
theorem dagSize_cardNatADD_le_sq {α : Type v} [DecidableEq α]
    (satVal unsatVal : α) (start k need : ℕ) :
    (cardNatADD satVal unsatVal start k need).dagSize ≤ (k + 1) ^ 2 + 2 := by
  have h := dagSize_cardNatADD_le satVal unsatVal start k need
  have hsq : k * (k + 1) ≤ (k + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul_right (k + 1) (Nat.le_succ k)
  exact h.trans (Nat.add_le_add_right ((Nat.div_le_self _ 2).trans hsq) 2)

private lemma cardNatADD_mem_subdiagrams_of_le {α : Type v} [DecidableEq α]
    (satVal unsatVal : α) {m : ℕ} (hm : 0 < m) :
    ∀ start ≤ m, ∀ need, m - start ≤ need → need ≤ m →
      cardNatADD satVal unsatVal start (2 * m - start) need ∈
        (cardNatADD satVal unsatVal 0 (2 * m) m).subdiagrams
  | 0, _, need, hlo, hhi => by rw [show need = m by omega]; simp
  | start + 1, hstart, need, hlo, hhi => by
    have hsplit : 2 * m - start = (2 * m - (start + 1)) + 1 := by omega
    by_cases hlt : need < m
    · have ih := cardNatADD_mem_subdiagrams_of_le satVal unsatVal hm start (by omega)
        (need + 1) (by omega) (by omega)
      have heq : cardNatADD satVal unsatVal start (2 * m - start) (need + 1) =
          mkNode start (cardNatADD satVal unsatVal (start + 1) (2 * m - (start + 1)) (need + 1))
            (cardNatADD satVal unsatVal (start + 1) (2 * m - (start + 1)) need) := by
        rw [hsplit, cardNatADD_def]
        simp [show ¬ ((2 * m - (start + 1)) + 1 < need + 1) by omega]
      rw [heq] at ih
      exact subdiagrams_subset_of_mem ih
        (subdiagrams_hi_subset_mkNode start _ _ (self_mem_subdiagrams _))
    · have ih := cardNatADD_mem_subdiagrams_of_le satVal unsatVal hm start (by omega)
        m (by omega) le_rfl
      have heq : cardNatADD satVal unsatVal start (2 * m - start) m =
          mkNode start (cardNatADD satVal unsatVal (start + 1) (2 * m - (start + 1)) m)
            (cardNatADD satVal unsatVal (start + 1) (2 * m - (start + 1)) (m - 1)) := by
        rw [hsplit, cardNatADD_def]
        simp [show m ≠ 0 by omega, show ¬ ((2 * m - (start + 1)) + 1 < m) by omega]
      rw [heq] at ih; rw [show need = m by omega]
      exact subdiagrams_subset_of_mem ih
        (subdiagrams_lo_subset_mkNode start _ _ (self_mem_subdiagrams _))

private lemma leaf_satVal_mem_majority {α : Type v} [DecidableEq α]
    (satVal unsatVal : α) {m : ℕ} (hm : 0 < m) :
    leaf satVal ∈ (cardNatADD satVal unsatVal 0 (2 * m) m).subdiagrams := by
  have hmem := cardNatADD_mem_subdiagrams_of_le satVal unsatVal hm m le_rfl 0 (by omega) (by omega)
  rwa [show cardNatADD satVal unsatVal m (2 * m - m) 0 = leaf satVal by
    cases 2 * m - m <;> simp [cardNatADD_def]] at hmem

private lemma leaf_unsatVal_mem_majority {α : Type v} [DecidableEq α]
    (satVal unsatVal : α) {m : ℕ} (hm : 0 < m) :
    leaf unsatVal ∈ (cardNatADD satVal unsatVal 0 (2 * m) m).subdiagrams := by
  have hmem := cardNatADD_mem_subdiagrams_of_le satVal unsatVal hm m le_rfl m (by omega) le_rfl
  have hlo : cardNatADD satVal unsatVal (m + 1) (m - 1) m = leaf unsatVal := by
    cases h : m - 1 with
    | zero => simp [cardNatADD_def, show m ≠ 0 by omega]
    | succ k' => rw [cardNatADD_def]; simp [show m ≠ 0 by omega, show k' + 1 < m by omega]
  have heq : cardNatADD satVal unsatVal m (2 * m - m) m =
      mkNode m (leaf unsatVal) (cardNatADD satVal unsatVal (m + 1) (m - 1) (m - 1)) := by
    rw [show 2 * m - m = (m - 1) + 1 by omega, cardNatADD_def]
    simp [show m ≠ 0 by omega, show ¬ ((m - 1) + 1 < m) by omega, hlo]
  rw [heq] at hmem
  exact subdiagrams_subset_of_mem hmem
    (subdiagrams_lo_subset_mkNode m (leaf unsatVal) _ (self_mem_subdiagrams _))

private lemma card_filter_intervalAssign (start k r : ℕ) (hrk : r ≤ k) :
    ((Finset.range k).filter
      (fun j => decide (start ≤ start + j ∧ start + j < start + r) = true)).card = r := by
  have hfilt : (Finset.range k).filter
      (fun j => decide (start ≤ start + j ∧ start + j < start + r) = true) = Finset.range r := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]; omega
  rw [hfilt, Finset.card_range]

private lemma cardNatADD_majority_eq_branch {α : Type v} [DecidableEq α]
    {satVal unsatVal : α} (hne : satVal ≠ unsatVal) {m i j : ℕ} (hi : i < m) (hj : j ≤ i) :
    ∃ lo hiChild,
      cardNatADD satVal unsatVal i (2 * m - i) (m - j) = branch i lo hiChild := by
  set lo := cardNatADD satVal unsatVal (i + 1) (2 * m - i - 1) (m - j)
  set hiChild := cardNatADD satVal unsatVal (i + 1) (2 * m - i - 1) (m - j - 1)
  have heq : cardNatADD satVal unsatVal i (2 * m - i) (m - j) = mkNode i lo hiChild := by
    rw [show 2 * m - i = (2 * m - i - 1) + 1 by omega, cardNatADD_def]
    simp only [show m - j ≠ 0 by omega, beq_iff_eq, ↓reduceIte,
      show ¬ ((2 * m - i - 1) + 1 < m - j) by omega]; rfl
  have hlohi : lo ≠ hiChild := fun hsame => by
    let b : ℕ → Bool := fun x => decide (i + 1 ≤ x ∧ x < (i + 1) + (m - j - 1))
    have hcnt := card_filter_intervalAssign (i + 1) (2 * m - i - 1) (m - j - 1) (by omega)
    have hlo_eval : lo.eval b = unsatVal := by
      rw [eval_cardNatADD, hcnt]; simp [show ¬ (m - j ≤ m - j - 1) by omega]
    have hhi_eval : hiChild.eval b = satVal := by rw [eval_cardNatADD, hcnt]; simp
    rw [hsame, hhi_eval] at hlo_eval; exact hne hlo_eval
  rw [heq, mkNode_def]; split_ifs with h
  · exact False.elim (hlohi h)
  · exact ⟨lo, hiChild, rfl⟩

private lemma cardNatADD_majority_inj {α : Type v} [DecidableEq α]
    {satVal unsatVal : α} (hne : satVal ≠ unsatVal) {m i j₁ j₂ : ℕ}
    (hi : i < m) (hj₁ : j₁ ≤ i) (hj₂ : j₂ ≤ i)
    (heq : cardNatADD satVal unsatVal i (2 * m - i) (m - j₁) =
      cardNatADD satVal unsatVal i (2 * m - i) (m - j₂)) : j₁ = j₂ := by
  have hle : ∀ a b : ℕ, a < m → b < m →
      cardNatADD satVal unsatVal i (2 * m - i) (m - a) =
        cardNatADD satVal unsatVal i (2 * m - i) (m - b) → a ≤ b := fun a b ha hb h => by
    let p : ℕ → Bool := fun x => decide (i ≤ x ∧ x < i + (m - a))
    have ev := congrArg (fun D => D.eval p) h
    rw [eval_cardNatADD, eval_cardNatADD,
      card_filter_intervalAssign i (2 * m - i) (m - a) (by omega)] at ev
    simp only [le_refl, ↓reduceIte] at ev
    by_cases hab : m - b ≤ m - a
    · omega
    · simp only [hab, ↓reduceIte] at ev; exact False.elim (hne ev)
  exact le_antisymm (hle j₁ j₂ (lt_of_le_of_lt hj₁ hi) (lt_of_le_of_lt hj₂ hi) heq)
    (hle j₂ j₁ (lt_of_le_of_lt hj₂ hi) (lt_of_le_of_lt hj₁ hi) heq.symm)

/-- **Exact Quadratic Majority Lower Bound**: for `m > 0` and `satVal ≠ unsatVal`, the reduced
majority ADD on `2 * m` variables has at least `m * (m + 1) / 2 + 2` distinct subdiagrams. -/
theorem dagSize_cardNatADD_majority_ge {α : Type v} [DecidableEq α]
    {satVal unsatVal : α} (hne : satVal ≠ unsatVal) {m : ℕ} (hm : 0 < m) :
    (cardNatADD satVal unsatVal 0 (2 * m) m).dagSize ≥ m * (m + 1) / 2 + 2 := by
  let node : ℕ → ℕ → AlgebraicDecisionDiagram ℕ α :=
    fun i j => cardNatADD satVal unsatVal i (2 * m - i) (m - j)
  let B : Finset (AlgebraicDecisionDiagram ℕ α) :=
    (Finset.range m).biUnion (fun i => (Finset.range (i + 1)).image (fun j => node i j))
  have hB_branch : ∀ z ∈ B, ∃ v lo hi, z = branch v lo hi := fun z hz => by
    rcases Finset.mem_biUnion.mp hz with ⟨i, hi, hz'⟩
    rcases Finset.mem_image.mp hz' with ⟨j, hj, rfl⟩
    obtain ⟨lo, hi', hb⟩ := cardNatADD_majority_eq_branch hne
      (Finset.mem_range.mp hi) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    exact ⟨i, lo, hi', hb⟩
  have hB_sub : B ⊆ (cardNatADD satVal unsatVal 0 (2 * m) m).subdiagrams := fun z hz => by
    rcases Finset.mem_biUnion.mp hz with ⟨i, hi, hz'⟩
    rcases Finset.mem_image.mp hz' with ⟨j, hj, rfl⟩
    have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact cardNatADD_mem_subdiagrams_of_le satVal unsatVal hm i
      (Nat.le_of_lt (Finset.mem_range.mp hi)) (m - j) (by omega) (by omega)
  have hdisj : ∀ i₁ ∈ Finset.range m, ∀ i₂ ∈ Finset.range m, i₁ ≠ i₂ →
      Disjoint ((Finset.range (i₁ + 1)).image (fun j => node i₁ j))
        ((Finset.range (i₂ + 1)).image (fun j => node i₂ j)) := by
    intro i₁ hi₁ i₂ hi₂ hne_i; rw [Finset.disjoint_left]; intro z hz₁ hz₂
    rcases Finset.mem_image.mp hz₁ with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨j₂, hj₂, heq⟩
    obtain ⟨lo₁, hi₁', hb₁⟩ := cardNatADD_majority_eq_branch hne
      (Finset.mem_range.mp hi₁) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁))
    obtain ⟨lo₂, hi₂', hb₂⟩ := cardNatADD_majority_eq_branch hne
      (Finset.mem_range.mp hi₂) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂))
    exact hne_i (branch.inj (hb₁.symm.trans (heq.symm.trans hb₂))).1
  have hB_card : B.card = m * (m + 1) / 2 := by
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ i ∈ Finset.range m,
        ((Finset.range (i + 1)).image (fun j => node i j)).card = i + 1 := fun i hi => by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      exact fun j₁ hj₁ j₂ hj₂ heq => cardNatADD_majority_inj hne (Finset.mem_range.mp hi)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)) heq
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_range_id,
      Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      ← Nat.add_mul_div_left (m * (m - 1)) m (by decide : 0 < 2)]
    congr 1; rcases m with _ | m' <;> [omega; (simp only [Nat.add_sub_cancel]; ring)]
  have hnotB : ∀ a, leaf a ∉ B := fun a h => by obtain ⟨_, _, _, hb⟩ := hB_branch _ h; cases hb
  have hpool_sub : insert (leaf satVal) (insert (leaf unsatVal) B) ⊆
      (cardNatADD satVal unsatVal 0 (2 * m) m).subdiagrams :=
    Finset.insert_subset (leaf_satVal_mem_majority satVal unsatVal hm)
      (Finset.insert_subset (leaf_unsatVal_mem_majority satVal unsatVal hm) hB_sub)
  have hnot1 : (leaf satVal : AlgebraicDecisionDiagram ℕ α) ∉ insert (leaf unsatVal) B := by
    rw [Finset.mem_insert]; push Not; exact ⟨fun h => hne (leaf.inj h), hnotB satVal⟩
  have hpool_card : (insert (leaf satVal) (insert (leaf unsatVal) B)).card =
      m * (m + 1) / 2 + 2 := by
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem (hnotB unsatVal), hB_card]
  rw [dagSize_def, ← hpool_card]; exact Finset.card_le_card hpool_sub

/-- Quadratic majority lower bound `dagSize ≥ m * (m + 1) / 2` holding for all `m : ℕ`. -/
theorem dagSize_cardNatADD_majority_ge_half {α : Type v} [DecidableEq α]
    {satVal unsatVal : α} (hne : satVal ≠ unsatVal) (m : ℕ) :
    (cardNatADD satVal unsatVal 0 (2 * m) m).dagSize ≥ m * (m + 1) / 2 := by
  rcases m with _ | m'; · simp
  exact Nat.le_trans (Nat.le_add_right _ 2) (dagSize_cardNatADD_majority_ge hne (Nat.succ_pos m'))

/-- Separation against linear-size representations: for every `C : ℕ`, there exists `m : ℕ`
with `(cardNatADD (1 : ℝ) 0 0 (2 * m) m).dagSize > C * (1 * (2 * m))`. -/
theorem exists_pb_dagSize_gt_linear_bound :
    ∀ C : ℕ, ∃ m : ℕ, (cardNatADD (1 : ℝ) 0 0 (2 * m) m).dagSize > C * (1 * (2 * m)) := by
  intro C; refine ⟨4 * C + 1, ?_⟩
  have hge := dagSize_cardNatADD_majority_ge (one_ne_zero : (1 : ℝ) ≠ 0) (Nat.succ_pos (4 * C))
  have hmul : (4 * C + 1) * (4 * C + 1 + 1) / 2 = (4 * C + 1) * (2 * C + 1) := by
    rw [show (4 * C + 1) * (4 * C + 1 + 1) = ((4 * C + 1) * (2 * C + 1)) * 2 by ring,
      Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have hlt : C * (1 * (2 * (4 * C + 1))) < (4 * C + 1) * (2 * C + 1) + 2 := by
    rw [show (4 * C + 1) * (2 * C + 1) + 2 = 8 * C ^ 2 + 6 * C + 3 by ring,
      show C * (1 * (2 * (4 * C + 1))) = 8 * C ^ 2 + 2 * C by ring]; omega
  exact lt_of_lt_of_le hlt (hmul ▸ hge)

/-- Reduced ordered ADD over `V` encoding the cardinality threshold constraint
$\sum_{i : \mathrm{Fin}\, l} x_{\mathrm{vars}(i)} \ge \mathrm{need}$. -/
@[expose] def cardADD {V : Type u} {α : Type v} [DecidableEq α] {l : ℕ}
    (vars : Fin l → V) (need : ℕ) (satVal unsatVal : α) : AlgebraicDecisionDiagram V α :=
  embedFinVars vars (cardNatADD satVal unsatVal 0 l need)

/-- Definitional characterization of `AlgebraicDecisionDiagram.cardADD`. -/
lemma cardADD_def {V : Type u} {α : Type v} [DecidableEq α] {l : ℕ}
    (vars : Fin l → V) (need : ℕ) (satVal unsatVal : α) :
    cardADD vars need satVal unsatVal = embedFinVars vars (cardNatADD satVal unsatVal 0 l need) :=
  rfl

/-- `cardADD vars need satVal unsatVal` is reduced and ordered whenever `vars` is strictly
monotone. -/
theorem isReduced_cardADD {V : Type u} {α : Type v} [LinearOrder V] [DecidableEq α] {l : ℕ}
    {vars : Fin l → V} (hmono : StrictMono vars) (need : ℕ) (satVal unsatVal : α) :
    (cardADD vars need satVal unsatVal).IsReduced :=
  isReduced_embedFinVars hmono (by simpa using vars_cardNatADD_subset satVal unsatVal 0 l need)
    (isReduced_cardNatADD satVal unsatVal 0 l need)

/-- Evaluation semantics of `cardADD`. -/
@[simp, grind =] theorem eval_cardADD {V : Type u} {α : Type v} [DecidableEq α]
    {l : ℕ} (vars : Fin l → V) (need : ℕ) (satVal unsatVal : α) (b : V → Bool) :
    (cardADD vars need satVal unsatVal).eval b =
      if need ≤ (Finset.univ.filter (fun i : Fin l => b (vars i) = true)).card then satVal
      else unsatVal := by
  rw [cardADD_def, eval_embedFinVars_nat vars
    (by simpa using vars_cardNatADD_subset satVal unsatVal 0 l need) b, eval_cardNatADD]
  have hcard : ((Finset.range l).filter
      (fun j => (if h : 0 + j < l then b (vars ⟨0 + j, h⟩) else false) = true)).card =
      (Finset.univ.filter (fun i : Fin l => b (vars i) = true)).card :=
    Finset.card_bij (fun j hj => ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩)
      (fun j hj => by
        obtain ⟨hjl, hbj⟩ := Finset.mem_filter.mp hj
        have hlt := Finset.mem_range.mp hjl
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hlt] using hbj⟩)
      (fun _ _ _ _ h => Fin.mk.inj h)
      (fun i hi => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2,
        by simpa [i.isLt] using (Finset.mem_filter.mp hi).2⟩, rfl⟩)
  rw [hcard]

/-- Variables appearing in `cardADD vars need satVal unsatVal` belong to
`Finset.univ.image vars`. -/
lemma vars_cardADD_subset {V : Type u} {α : Type v} [DecidableEq V] [DecidableEq α] {l : ℕ}
    (vars : Fin l → V) (need : ℕ) (satVal unsatVal : α) :
    (cardADD vars need satVal unsatVal).vars ⊆ Finset.univ.image vars :=
  vars_embedFinVars_subset vars (by simpa using vars_cardNatADD_subset satVal unsatVal 0 l need)

/-- Quadratic DAG size upper bound for `cardADD`: at most `l * (l + 1) / 2 + 2`
distinct subdiagrams. -/
theorem dagSize_cardADD_le {V : Type u} {α : Type v} [DecidableEq V] [DecidableEq α] {l : ℕ}
    (vars : Fin l → V) (need : ℕ) (satVal unsatVal : α) :
    (cardADD vars need satVal unsatVal).dagSize ≤ l * (l + 1) / 2 + 2 :=
  (dagSize_embedFinVars_le vars _).trans (dagSize_cardNatADD_le satVal unsatVal 0 l need)

end CardinalityConstraint

section PseudoBooleanConstraint

/-- Reduced ordered ADD over `ℕ` encoding the linear pseudo-Boolean inequality
$\sum_{j < k} w(\mathrm{start} + j) x_{\mathrm{start} + j} \ge \mathrm{rem}$,
returning `satVal` when satisfied and `unsatVal` otherwise. -/
@[expose] def pbNatADD {α : Type v} [DecidableEq α] (w : ℕ → ℤ) (satVal unsatVal : α) :
    ℕ → ℕ → ℤ → AlgebraicDecisionDiagram ℕ α
  | _, 0, rem => if rem ≤ 0 then leaf satVal else leaf unsatVal
  | start, k + 1, rem =>
    mkNode start (pbNatADD w satVal unsatVal (start + 1) k rem)
      (pbNatADD w satVal unsatVal (start + 1) k (rem - w start))

/-- Definitional characterization of `AlgebraicDecisionDiagram.pbNatADD`. -/
lemma pbNatADD_def {α : Type v} [DecidableEq α] (w : ℕ → ℤ) (satVal unsatVal : α)
    (start k : ℕ) (rem : ℤ) :
    pbNatADD w satVal unsatVal start k rem = match k with
      | 0 => if rem ≤ 0 then leaf satVal else leaf unsatVal
      | k' + 1 => mkNode start (pbNatADD w satVal unsatVal (start + 1) k' rem)
          (pbNatADD w satVal unsatVal (start + 1) k' (rem - w start)) := by cases k <;> rfl

/-- Variables appearing in `pbNatADD w satVal unsatVal start k rhs` lie in
`Finset.Ico start (start + k)`. -/
lemma vars_pbNatADD_subset {α : Type v} [DecidableEq α]
    (w : ℕ → ℤ) (satVal unsatVal : α) (start k : ℕ) (rhs : ℤ) :
    (pbNatADD w satVal unsatVal start k rhs).vars ⊆ Finset.Ico start (start + k) := by
  induction k generalizing start rhs with
  | zero => rw [pbNatADD_def]; split_ifs <;> simp
  | succ k ih =>
    rw [pbNatADD_def]
    exact vars_mkNode_ico_subset start k (ih (start + 1) rhs) (ih (start + 1) (rhs - w start))

/-- `pbNatADD w satVal unsatVal start k rhs` is reduced and ordered. -/
theorem isReduced_pbNatADD {α : Type v} [DecidableEq α]
    (w : ℕ → ℤ) (satVal unsatVal : α) (start k : ℕ) (rhs : ℤ) :
    (pbNatADD w satVal unsatVal start k rhs).IsReduced := by
  induction k generalizing start rhs with
  | zero => rw [pbNatADD_def]; split_ifs <;> exact isReduced_leaf _
  | succ k ih =>
    rw [pbNatADD_def]
    exact isReduced_mkNode (ih (start + 1) rhs) (ih (start + 1) (rhs - w start))
      (allVarsGt_of_vars_ico (vars_pbNatADD_subset w satVal unsatVal (start + 1) k rhs))
      (allVarsGt_of_vars_ico (vars_pbNatADD_subset w satVal unsatVal (start + 1) k (rhs - w start)))

/-- Evaluation semantics of `pbNatADD`: returns `satVal` iff
`rhs ≤ ∑ j ∈ Finset.range k, (if b (start + j) then w (start + j) else 0)`. -/
@[simp, grind =] theorem eval_pbNatADD {α : Type v} [DecidableEq α]
    (w : ℕ → ℤ) (satVal unsatVal : α) (start k : ℕ) (rhs : ℤ) (b : ℕ → Bool) :
    (pbNatADD w satVal unsatVal start k rhs).eval b =
      if rhs ≤ ∑ j ∈ Finset.range k, (if b (start + j) then w (start + j) else 0) then satVal
      else unsatVal := by
  induction k generalizing start rhs with
  | zero => rw [pbNatADD_def, Finset.range_zero, Finset.sum_empty]; split_ifs <;> rfl
  | succ k ih =>
    rw [pbNatADD_def, eval_mkNode, ih (start + 1) rhs, ih (start + 1) (rhs - w start)]
    have hsum : (∑ j ∈ Finset.range (k + 1), if b (start + j) then w (start + j) else 0) =
        (∑ j ∈ Finset.range k, if b (start + 1 + j) then w (start + 1 + j) else 0) +
          (if b start then w start else 0) := by
      rw [Finset.sum_range_succ']; simp [Nat.add_assoc, Nat.add_comm 1]
    rw [hsum]; cases b start <;> simp

private def pbRemRange (rhs : ℤ) (M i : ℕ) : Finset ℤ :=
  Finset.Icc (rhs - ((i * M : ℕ) : ℤ)) (rhs + ((i * M : ℕ) : ℤ))

private lemma card_pbRemRange (rhs : ℤ) (M i : ℕ) : (pbRemRange rhs M i).card = 2 * i * M + 1 := by
  rw [pbRemRange, Int.card_Icc, show rhs + ((i * M : ℕ) : ℤ) + 1 - (rhs - ((i * M : ℕ) : ℤ)) =
    ((2 * (i * M) + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast, Nat.mul_assoc]

private lemma mem_pbRemRange_succ_of_mem {rhs : ℤ} {M i : ℕ} {rem : ℤ}
    (hrem : rem ∈ pbRemRange rhs M i) : rem ∈ pbRemRange rhs M (i + 1) := by
  rw [pbRemRange, Finset.mem_Icc] at hrem ⊢
  have : ((i * M : ℕ) : ℤ) ≤ (((i + 1) * M : ℕ) : ℤ) :=
    Int.ofNat_le.mpr (Nat.mul_le_mul_right M (Nat.le_succ i))
  omega

private lemma sub_mem_pbRemRange_succ_of_mem {rhs : ℤ} {M i : ℕ} {rem wi : ℤ}
    (hrem : rem ∈ pbRemRange rhs M i) (hwi : wi.natAbs ≤ M) :
    rem - wi ∈ pbRemRange rhs M (i + 1) := by
  rw [pbRemRange, Finset.mem_Icc] at hrem ⊢
  have h1 : wi ≤ (M : ℤ) := le_trans Int.le_natAbs (Int.ofNat_le.mpr hwi)
  have h2 : -(M : ℤ) ≤ wi := by
    have := Int.le_natAbs (a := -wi); rw [Int.natAbs_neg] at this; omega
  have : (((i + 1) * M : ℕ) : ℤ) = ((i * M : ℕ) : ℤ) + (M : ℤ) := by push_cast; ring
  omega

private def pbSubPool {α : Type v} [DecidableEq α]
    (w : ℕ → ℤ) (satVal unsatVal : α) (rhs : ℤ) (l M i : ℕ) :
    Finset (AlgebraicDecisionDiagram ℕ α) :=
  insert (leaf satVal) (insert (leaf unsatVal) ((pbRemRange rhs M i).biUnion
    (fun rem => (pbNatADD w satVal unsatVal i (l - i) rem).subdiagrams)))

private lemma subdiagrams_pbNatADD_subset_pool {α : Type v} [DecidableEq α]
    (w : ℕ → ℤ) (satVal unsatVal : α) (rhs : ℤ) (l M i : ℕ) {rem : ℤ}
    (hrem : rem ∈ pbRemRange rhs M i) :
    (pbNatADD w satVal unsatVal i (l - i) rem).subdiagrams ⊆
      pbSubPool w satVal unsatVal rhs l M i :=
  Finset.Subset.trans (Finset.subset_biUnion_of_mem
      (fun r => (pbNatADD w satVal unsatVal i (l - i) r).subdiagrams) hrem)
    ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))

private lemma card_pbSubPool_le {α : Type v} [DecidableEq α]
    (w : ℕ → ℤ) (satVal unsatVal : α) (rhs : ℤ) (l M : ℕ)
    (hw : ∀ j < l, Int.natAbs (w j) ≤ M) :
    ∀ k ≤ l, (pbSubPool w satVal unsatVal rhs l M (l - k)).card ≤
      2 + ∑ j ∈ Finset.Ico (l - k) l, (2 * j * M + 1)
  | 0, _ => by
    rw [show Finset.Ico (l - 0) l = ∅ by simp, Finset.sum_empty, Nat.add_zero]
    have hsub : pbSubPool w satVal unsatVal rhs l M (l - 0) ⊆
        ({leaf satVal, leaf unsatVal} : Finset (AlgebraicDecisionDiagram ℕ α)) := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1; · simp
      rcases Finset.mem_insert.mp hz1 with rfl | hz2; · simp
      rcases Finset.mem_biUnion.mp hz2 with ⟨rem, _, hz3⟩
      rw [Nat.sub_zero, Nat.sub_self, pbNatADD_def] at hz3
      split_ifs at hz3 <;> simp [subdiagrams_leaf] at hz3 <;> simp [hz3]
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  | k + 1, hk => by
    have hik : l - (k + 1) < l := by omega
    have hsucc : l - (k + 1) + 1 = l - k := by omega
    set i := l - (k + 1)
    let newNodes : Finset (AlgebraicDecisionDiagram ℕ α) :=
      (pbRemRange rhs M i).image (fun rem =>
        branch i (pbNatADD w satVal unsatVal (i + 1) k rem)
          (pbNatADD w satVal unsatVal (i + 1) k (rem - w i)))
    have heq : ∀ r, pbNatADD w satVal unsatVal (l - k) (l - (l - k)) r =
        pbNatADD w satVal unsatVal (i + 1) k r := fun r => by
      rw [show l - (l - k) = k by omega, ← hsucc]
    have hsub : pbSubPool w satVal unsatVal rhs l M i ⊆
        pbSubPool w satVal unsatVal rhs l M (l - k) ∪ newNodes := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      rcases Finset.mem_insert.mp hz1 with rfl | hz2
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      rcases Finset.mem_biUnion.mp hz2 with ⟨rem, hrem, hz3⟩
      change z ∈ (pbNatADD w satVal unsatVal i (l - i) rem).subdiagrams at hz3
      rw [show l - i = k + 1 by omega, pbNatADD_def] at hz3
      rcases Finset.mem_insert.mp (subdiagrams_mkNode_subset i _ _ hz3) with rfl | hz4
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hrem)
      rcases Finset.mem_union.mp hz4 with hzl | hzr
      · exact Finset.mem_union_left _ (subdiagrams_pbNatADD_subset_pool w satVal unsatVal
          rhs l M (l - k) (hsucc ▸ mem_pbRemRange_succ_of_mem hrem)
          (Finset.mem_of_subset (congrArg (subdiagrams (V := ℕ) (α := α)) (heq rem)).superset hzl))
      · exact Finset.mem_union_left _ (subdiagrams_pbNatADD_subset_pool w satVal unsatVal
          rhs l M (l - k) (hsucc ▸ sub_mem_pbRemRange_succ_of_mem hrem (hw i hik))
          (Finset.mem_of_subset
            (congrArg (subdiagrams (V := ℕ) (α := α)) (heq (rem - w i))).superset hzr))
    have hih := card_pbSubPool_le w satVal unsatVal rhs l M hw k (by omega)
    have hcard_new : newNodes.card ≤ 2 * i * M + 1 :=
      Finset.card_image_le.trans_eq (card_pbRemRange rhs M i)
    have hsum : ∑ j ∈ Finset.Ico i l, (2 * j * M + 1) =
        (2 * i * M + 1) + ∑ j ∈ Finset.Ico (l - k) l, (2 * j * M + 1) := by
      rw [show Finset.Ico i l = insert i (Finset.Ico (l - k) l) from
          hsucc ▸ (Finset.insert_Ico_succ_left_eq_Ico hik).symm,
        Finset.sum_insert (by rw [Finset.mem_Ico]; omega)]
    have hcard_pool := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega

private lemma sum_range_two_mul_mul (l M : ℕ) :
    ∑ j ∈ Finset.range l, 2 * j * M = M * l * (l - 1) := by
  induction l with | zero => simp | succ l ih =>
    rw [Finset.sum_range_succ, ih]
    rcases l with _ | l' <;> [simp; (simp only [Nat.add_sub_cancel]; ring)]

/-- Pseudo-polynomial DAG size upper bound for `pbNatADD`: when `|w j| ≤ M` for all `j < l`,
`(pbNatADD w satVal unsatVal 0 l rhs).dagSize ≤ 2 + l + M * l * (l - 1)`. -/
theorem dagSize_pbNatADD_le {α : Type v} [DecidableEq α]
    (w : ℕ → ℤ) (satVal unsatVal : α) {l M : ℕ}
    (hw : ∀ j < l, Int.natAbs (w j) ≤ M) (rhs : ℤ) :
    (pbNatADD w satVal unsatVal 0 l rhs).dagSize ≤ 2 + l + M * l * (l - 1) := by
  have hsub := subdiagrams_pbNatADD_subset_pool w satVal unsatVal rhs l M 0
    (by simp [pbRemRange] : rhs ∈ pbRemRange rhs M 0)
  have hcard := card_pbSubPool_le w satVal unsatVal rhs l M hw l le_rfl
  rw [Nat.sub_self, Nat.Ico_zero_eq_range, Finset.sum_add_distrib, sum_range_two_mul_mul,
    Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hcard
  rw [dagSize_def]; exact (Finset.card_le_card hsub).trans (by omega)

/-- Coarse quadratic-in-`l` DAG size upper bound for `pbNatADD`:
`(pbNatADD w satVal unsatVal 0 l rhs).dagSize ≤ 2 + (2 * M + 1) * l ^ 2`. -/
theorem dagSize_pbNatADD_le_sq {α : Type v} [DecidableEq α]
    (w : ℕ → ℤ) (satVal unsatVal : α) {l M : ℕ}
    (hw : ∀ j < l, Int.natAbs (w j) ≤ M) (rhs : ℤ) :
    (pbNatADD w satVal unsatVal 0 l rhs).dagSize ≤ 2 + (2 * M + 1) * l ^ 2 := by
  have h := dagSize_pbNatADD_le w satVal unsatVal hw rhs
  have hl1 : l ≤ l ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self l
  have hl2 : M * l * (l - 1) ≤ M * l ^ 2 := by
    rw [Nat.mul_assoc, Nat.pow_two]
    exact Nat.mul_le_mul_left M (Nat.mul_le_mul_left l (Nat.sub_le l 1))
  have hring : (2 * M + 1) * l ^ 2 = l ^ 2 + M * l ^ 2 + M * l ^ 2 := by ring
  omega

/-- Reduced ordered ADD over `V` encoding the linear pseudo-Boolean inequality
$\sum_{i : \mathrm{Fin}\, l} w_i x_{\mathrm{vars}(i)} \ge \mathrm{rhs}$. -/
@[expose] def pbADD {V : Type u} {α : Type v} [DecidableEq α] {l : ℕ}
    (vars : Fin l → V) (w : Fin l → ℤ) (rhs : ℤ) (satVal unsatVal : α) :
    AlgebraicDecisionDiagram V α :=
  embedFinVars vars (pbNatADD (fun i => if h : i < l then w ⟨i, h⟩ else 0) satVal unsatVal 0 l rhs)

/-- Definitional characterization of `AlgebraicDecisionDiagram.pbADD`. -/
lemma pbADD_def {V : Type u} {α : Type v} [DecidableEq α] {l : ℕ}
    (vars : Fin l → V) (w : Fin l → ℤ) (rhs : ℤ) (satVal unsatVal : α) :
    pbADD vars w rhs satVal unsatVal = embedFinVars vars
      (pbNatADD (fun i => if h : i < l then w ⟨i, h⟩ else 0) satVal unsatVal 0 l rhs) := rfl

/-- `pbADD vars w rhs satVal unsatVal` is reduced and ordered whenever `vars` is strictly
monotone. -/
theorem isReduced_pbADD {V : Type u} {α : Type v} [LinearOrder V] [DecidableEq α] {l : ℕ}
    {vars : Fin l → V} (hmono : StrictMono vars)
    (w : Fin l → ℤ) (rhs : ℤ) (satVal unsatVal : α) :
    (pbADD vars w rhs satVal unsatVal).IsReduced :=
  isReduced_embedFinVars hmono (by simpa using vars_pbNatADD_subset _ satVal unsatVal 0 l rhs)
    (isReduced_pbNatADD _ satVal unsatVal 0 l rhs)

/-- Evaluation semantics of `pbADD`. -/
@[simp, grind =] theorem eval_pbADD {V : Type u} {α : Type v} [DecidableEq α]
    {l : ℕ} (vars : Fin l → V) (w : Fin l → ℤ) (rhs : ℤ) (satVal unsatVal : α) (b : V → Bool) :
    (pbADD vars w rhs satVal unsatVal).eval b =
      if rhs ≤ ∑ i : Fin l, (if b (vars i) then w i else 0) then satVal else unsatVal := by
  rw [pbADD_def, eval_embedFinVars_nat vars
    (by simpa using vars_pbNatADD_subset _ satVal unsatVal 0 l rhs) b, eval_pbNatADD]
  have hsum : (∑ j ∈ Finset.range l,
      if (if h : 0 + j < l then b (vars ⟨0 + j, h⟩) else false) then
        (if h : 0 + j < l then w ⟨0 + j, h⟩ else 0) else 0) =
      ∑ i : Fin l, (if b (vars i) then w i else 0) :=
    Finset.sum_bij (fun j hj => ⟨j, Finset.mem_range.mp hj⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.mk.inj h)
      (fun i _ => ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩)
      (fun j hj => by simp [Finset.mem_range.mp hj])
  rw [hsum]

/-- Variables appearing in `pbADD vars w rhs satVal unsatVal` belong to
`Finset.univ.image vars`. -/
lemma vars_pbADD_subset {V : Type u} {α : Type v} [DecidableEq V] [DecidableEq α] {l : ℕ}
    (vars : Fin l → V) (w : Fin l → ℤ) (rhs : ℤ) (satVal unsatVal : α) :
    (pbADD vars w rhs satVal unsatVal).vars ⊆ Finset.univ.image vars :=
  vars_embedFinVars_subset vars (by simpa using vars_pbNatADD_subset _ satVal unsatVal 0 l rhs)

/-- Pseudo-polynomial DAG size upper bound for `pbADD`. -/
theorem dagSize_pbADD_le {V : Type u} {α : Type v} [DecidableEq V] [DecidableEq α] {l : ℕ}
    (vars : Fin l → V) (w : Fin l → ℤ) {M : ℕ}
    (hw : ∀ i : Fin l, Int.natAbs (w i) ≤ M) (rhs : ℤ) (satVal unsatVal : α) :
    (pbADD vars w rhs satVal unsatVal).dagSize ≤ 2 + l + M * l * (l - 1) :=
  (dagSize_embedFinVars_le vars _).trans
    (dagSize_pbNatADD_le _ satVal unsatVal (fun j hj => by simpa [hj] using hw ⟨j, hj⟩) rhs)

/-- Coarse quadratic-in-`l` DAG size upper bound for `pbADD`. -/
theorem dagSize_pbADD_le_sq {V : Type u} {α : Type v} [DecidableEq V] [DecidableEq α] {l : ℕ}
    (vars : Fin l → V) (w : Fin l → ℤ) {M : ℕ}
    (hw : ∀ i : Fin l, Int.natAbs (w i) ≤ M) (rhs : ℤ) (satVal unsatVal : α) :
    (pbADD vars w rhs satVal unsatVal).dagSize ≤ 2 + (2 * M + 1) * l ^ 2 :=
  (dagSize_embedFinVars_le vars _).trans
    (dagSize_pbNatADD_le_sq _ satVal unsatVal (fun j hj => by simpa [hj] using hw ⟨j, hj⟩) rhs)

/-- By Bryant–Bahar canonicity, a unit-weight `pbNatADD` equals `cardNatADD`. -/
theorem pbNatADD_const_one_eq_cardNatADD {α : Type v} [DecidableEq α]
    (satVal unsatVal : α) (l k : ℕ) :
    pbNatADD (fun _ => 1) satVal unsatVal 0 l (k : ℤ) =
      cardNatADD satVal unsatVal 0 l k := by
  refine eq_of_isReduced_of_eval_eq (isReduced_pbNatADD _ satVal unsatVal 0 l k)
    (isReduced_cardNatADD satVal unsatVal 0 l k) fun b => ?_
  rw [eval_pbNatADD, eval_cardNatADD, Finset.card_eq_sum_ones, Finset.sum_filter]
  have hsum : (∑ x ∈ Finset.range l, if b x = true then (1 : ℤ) else 0) =
      ((∑ x ∈ Finset.range l, if b x = true then 1 else 0 : ℕ) : ℤ) := by
    induction l with | zero => simp | succ l ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, ih]
      cases b l <;> simp
  simp [hsum]

end PseudoBooleanConstraint

section BenchmarkWitnesses

/-- Concrete benchmark witness for `clauseADD`: the 3-literal clause $x_0 \lor \neg x_1 \lor x_2$
is reduced, has DAG size `5 ≤ 3 + 2`, evaluates to `0` only on `(false, true, false)`, and
evaluates to `1` on `(true, true, false)`. -/
private theorem clauseADD_benchmark_witness :
    let vMap : Fin 3 → ℕ := Fin.val
    let pol : Fin 3 → Bool := fun i => match i with | 0 => true | 1 => false | 2 => true
    let D := clauseADD vMap pol (1 : ℕ) 0
    D.IsReduced ∧ D.dagSize = 5 ∧ D.dagSize ≤ 3 + 2 ∧
      D.eval (fun i => decide (i = 1)) = 0 ∧ D.eval (fun i => decide (i = 0 ∨ i = 1)) = 1 := by
  intro vMap pol D
  have hD : D = branch 0 (branch 1 (leaf 1) (branch 2 (leaf 0) (leaf 1))) (leaf 1) := by
    simp [D, clauseADD_def, embedFinVars_def, clauseNatADD_def, mkNode_def, vMap, pol]
  exact ⟨isReduced_clauseADD Fin.val_strictMono _ 1 0,
    by rw [hD, dagSize_def]; simp [subdiagrams_branch, subdiagrams_leaf],
    dagSize_clauseADD_le vMap pol 1 0,
    by rw [eval_clauseADD]; decide, by rw [eval_clauseADD]; decide⟩

/-- Concrete benchmark witness for `xorADD`: the 3-variable parity constraint
$x_0 \oplus x_1 \oplus x_2 = \mathrm{true}$ is reduced, has DAG size `7 ≤ 2 * 3 + 2`,
and distinguishes odd from even assignments. -/
private theorem xorADD_benchmark_witness :
    let vMap : Fin 3 → ℕ := Fin.val
    let D := xorADD vMap true (1 : ℕ) 0
    D.IsReduced ∧ D.dagSize = 7 ∧ D.dagSize ≤ 2 * 3 + 2 ∧
      D.eval (fun _ => true) = 1 ∧ D.eval (fun i => decide (i < 2)) = 0 := by
  intro vMap D
  let n2F : AlgebraicDecisionDiagram ℕ ℕ := branch 2 (leaf 0) (leaf 1)
  let n2T : AlgebraicDecisionDiagram ℕ ℕ := branch 2 (leaf 1) (leaf 0)
  have hD : D = branch 0 (branch 1 n2F n2T) (branch 1 n2T n2F) := by
    simp [D, xorADD_def, embedFinVars_def, xorNatADD_def, mkNode_def, vMap, n2F, n2T]
  exact ⟨isReduced_xorADD Fin.val_strictMono true 1 0,
    by rw [hD, dagSize_def]; simp [subdiagrams_branch, subdiagrams_leaf, n2F, n2T],
    dagSize_xorADD_le vMap true 1 0, by rw [eval_xorADD]; decide, by rw [eval_xorADD]; decide⟩

/-- Concrete benchmark witness for `cardADD`: the 2-of-4 cardinality constraint
$x_0 + x_1 + x_2 + x_3 \ge 2$ is reduced, has DAG size `8 ≤ 4 * (4 + 1) / 2 + 2`,
and separates weight-2 from weight-1 assignments. -/
private theorem cardADD_benchmark_witness :
    let vMap : Fin 4 → ℕ := Fin.val
    let D := cardADD vMap 2 (1 : ℕ) 0
    D.IsReduced ∧ D.dagSize = 8 ∧ D.dagSize ≤ 4 * (4 + 1) / 2 + 2 ∧
      D.eval (fun i => decide (i = 0 ∨ i = 3)) = 1 ∧ D.eval (fun i => decide (i = 2)) = 0 := by
  intro vMap D
  let c31 : AlgebraicDecisionDiagram ℕ ℕ := branch 3 (leaf 0) (leaf 1)
  let c22 : AlgebraicDecisionDiagram ℕ ℕ := branch 2 (leaf 0) c31
  let c21 : AlgebraicDecisionDiagram ℕ ℕ := branch 2 c31 (leaf 1)
  have hD : D = branch 0 (branch 1 c22 c21) (branch 1 c21 (leaf 1)) := by
    simp [D, cardADD_def, embedFinVars_def, cardNatADD_def, mkNode_def, vMap, c31, c22, c21]
  exact ⟨isReduced_cardADD Fin.val_strictMono 2 1 0,
    by rw [hD, dagSize_def]; simp [subdiagrams_branch, subdiagrams_leaf, c31, c22, c21],
    dagSize_cardADD_le vMap 2 1 0, by rw [eval_cardADD]; decide, by rw [eval_cardADD]; decide⟩

/-- Concrete benchmark witness for `pbADD`: the linear pseudo-Boolean inequality
$3x_1 + 5x_2 - 6x_3 \ge 2$ (`w = (3, 5, -6)`, `rhs = 2`) is reduced, exhibits subdiagram
sharing with `dagSize = 6 ≤ 2 + 3 + 6 * 3 * (3 - 1)`, and evaluates accurately on tight
boundary assignments (`3 - 6 = -3 < 2` vs `3 + 5 - 6 = 2 ≥ 2`). -/
private theorem pbADD_benchmark_witness :
    let vMap : Fin 3 → ℕ := Fin.val
    let w : Fin 3 → ℤ := fun i => match i with | 0 => 3 | 1 => 5 | 2 => -6
    let D := pbADD vMap w 2 (1 : ℕ) 0
    D.IsReduced ∧ D.dagSize = 6 ∧ D.dagSize ≤ 2 + 3 + 6 * 3 * (3 - 1) ∧
      D.eval (fun i => decide (i = 0)) = 1 ∧
      D.eval (fun i => decide (i = 0 ∨ i = 2)) = 0 ∧ D.eval (fun _ => true) = 1 := by
  intro vMap w D
  let n2 : AlgebraicDecisionDiagram ℕ ℕ := branch 2 (leaf 1) (leaf 0)
  have hD : D = branch 0 (branch 1 (leaf 0) n2) (branch 1 n2 (leaf 1)) := by
    simp [D, pbADD_def, embedFinVars_def, pbNatADD_def, mkNode_def, vMap, w, n2]
  exact ⟨isReduced_pbADD Fin.val_strictMono _ 2 1 0,
    by rw [hD, dagSize_def]; simp [subdiagrams_branch, subdiagrams_leaf, n2],
    dagSize_pbADD_le vMap w (by decide : ∀ i : Fin 3, Int.natAbs (w i) ≤ 6) 2 1 0,
    by rw [eval_pbADD]; decide, by rw [eval_pbADD]; decide, by rw [eval_pbADD]; decide⟩

/-- Concrete benchmark witness for the `m = 4` quadratic majority lower bound:
`(cardNatADD (1 : ℝ) 0 0 (2 * 4) 4).dagSize ≥ 12 > 8 = 1 * (2 * 4)`
(and `(cardNatADD (1 : ℕ) 0 0 (2 * 4) 4).dagSize ≥ 12`). -/
private theorem majority_m4_benchmark_witness :
    (cardNatADD (1 : ℝ) 0 0 (2 * 4) 4).dagSize ≥ 12 ∧ 12 > 1 * (2 * 4) ∧
      (cardNatADD (1 : ℕ) 0 0 (2 * 4) 4).dagSize ≥ 12 :=
  ⟨by have := dagSize_cardNatADD_majority_ge (one_ne_zero : (1 : ℝ) ≠ 0) (by decide : 0 < 4); omega,
   by decide,
   by have := dagSize_cardNatADD_majority_ge (by decide : (1 : ℕ) ≠ 0) (by decide : 0 < 4); omega⟩

end BenchmarkWitnesses

end AlgebraicDecisionDiagram

end PaperLib
