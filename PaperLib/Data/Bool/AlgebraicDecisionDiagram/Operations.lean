module

public import PaperLib.Data.Bool.AlgebraicDecisionDiagram.Basic
public import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sort

/-!
# Algebraic Decision Diagram Operations, Elimination, Differential Calculus, and Compilation

This module extends `PaperLib.Data.Bool.AlgebraicDecisionDiagram.Basic` with structural
transformations, binary synthesis, substitution, variable elimination, discrete Boolean
differential calculus, and canonical function compilation over `{V : Type u}` and arbitrary
terminal value types, all under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicDecisionDiagram.map`: unary terminal mapping.
- `PaperLib.AlgebraicDecisionDiagram.leafPair`, `PaperLib.AlgebraicDecisionDiagram.apply`:
  top-down synchronous binary synthesis.
- `PaperLib.AlgebraicDecisionDiagram.compose`: Boolean substitution.
- `PaperLib.AlgebraicDecisionDiagram.elimMax`, `PaperLib.AlgebraicDecisionDiagram.elimMin`,
  `PaperLib.AlgebraicDecisionDiagram.deriv`, `PaperLib.AlgebraicDecisionDiagram.sgn`,
  `PaperLib.AlgebraicDecisionDiagram.sgnBool`: variable elimination, discrete Boolean
  differential calculus, and sign thresholding.
- `PaperLib.AlgebraicDecisionDiagram.compileSorted`,
  `PaperLib.AlgebraicDecisionDiagram.compileOnFinset`: canonical compilation.

## Main results

- `PaperLib.AlgebraicDecisionDiagram.isReduced_map`,
  `PaperLib.AlgebraicDecisionDiagram.dagSize_map_le`: invariant preservation and DAG size
  contraction under unary terminal mapping.
- `PaperLib.AlgebraicDecisionDiagram.notMem_vars_restrict`,
  `PaperLib.AlgebraicDecisionDiagram.vars_restrict_subset_erase`,
  `PaperLib.AlgebraicDecisionDiagram.subdiagrams_restrict_subset`,
  `PaperLib.AlgebraicDecisionDiagram.dagSize_restrict_le`: cofactor restriction bounds.
- `PaperLib.AlgebraicDecisionDiagram.isReduced_apply`,
  `PaperLib.AlgebraicDecisionDiagram.dagSize_apply_le`,
  `PaperLib.AlgebraicDecisionDiagram.dagSize_apply_le_two_pow_sub_one`: correctness,
  reducedness, product DAG bound, and exponential bound for binary synthesis.
- `PaperLib.AlgebraicDecisionDiagram.eval_compose`,
  `PaperLib.AlgebraicDecisionDiagram.isReduced_compose`,
  `PaperLib.AlgebraicDecisionDiagram.dagSize_compose_le`: semantics, reducedness, and cubic
  DAG bound for composition.
- `PaperLib.AlgebraicDecisionDiagram.eval_elimMax`,
  `PaperLib.AlgebraicDecisionDiagram.isReduced_elimMax`,
  `PaperLib.AlgebraicDecisionDiagram.dagSize_elimMax_le`,
  `PaperLib.AlgebraicDecisionDiagram.eval_elimMin`,
  `PaperLib.AlgebraicDecisionDiagram.isReduced_elimMin`,
  `PaperLib.AlgebraicDecisionDiagram.dagSize_elimMin_le`,
  `PaperLib.AlgebraicDecisionDiagram.eval_deriv`,
  `PaperLib.AlgebraicDecisionDiagram.isReduced_deriv`,
  `PaperLib.AlgebraicDecisionDiagram.dagSize_deriv_le`,
  `PaperLib.AlgebraicDecisionDiagram.isReduced_sgn`,
  `PaperLib.AlgebraicDecisionDiagram.dagSize_sgn_le`,
  `PaperLib.AlgebraicDecisionDiagram.compose_sgnBool_deriv_eq_elimMax`: variable elimination,
  differential calculus, and the substitution-elimination identity.
- `PaperLib.AlgebraicDecisionDiagram.isReduced_compileOnFinset`,
  `PaperLib.AlgebraicDecisionDiagram.eval_compileOnFinset`,
  `PaperLib.AlgebraicDecisionDiagram.dagSize_compileOnFinset_le`: canonical compilation on
  finite supports.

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

universe u v w

namespace PaperLib

namespace AlgebraicDecisionDiagram

section InternalHelpers

variable {V : Type u} {α : Type v} {β : Type w}

private lemma subdiagrams_mkNode_subset [DecidableEq V] [DecidableEq α]
    (v : V) (lo hi : AlgebraicDecisionDiagram V α) :
    (mkNode v lo hi).subdiagrams ⊆
      insert (mkNode v lo hi) (lo.subdiagrams ∪ hi.subdiagrams) := by
  rw [mkNode_def]; split_ifs
  · exact Finset.subset_union_left.trans (Finset.subset_insert _ _)
  · rw [subdiagrams_branch]

private lemma restrict_branch_eq [DecidableEq V] [DecidableEq α]
    (w : V) (lo hi : AlgebraicDecisionDiagram V α) (v : V) (bit : Bool) :
    (branch w lo hi).restrict v bit = if w = v then (if bit then hi.restrict v bit
      else lo.restrict v bit) else mkNode w (lo.restrict v bit) (hi.restrict v bit) := by
  rw [restrict_def]

private lemma rootVar?_leaf (c : α) :
    (leaf c : AlgebraicDecisionDiagram V α).rootVar? = none := rfl

private lemma rootVar?_branch (v : V) (lo hi : AlgebraicDecisionDiagram V α) :
    (branch v lo hi : AlgebraicDecisionDiagram V α).rootVar? = some v := rfl

private lemma minOpt_none_none [LinearOrder V] :
    minOpt (none : Option V) none = none := rfl

private lemma minOpt_none_some [LinearOrder V] (y : V) :
    minOpt none (some y) = some y := rfl

private lemma minOpt_some_none [LinearOrder V] (x : V) :
    minOpt (some x) none = some x := rfl

private lemma minOpt_some_some [LinearOrder V] (x y : V) :
    minOpt (some x) (some y) = some (min x y) := rfl

private lemma step_leaf [DecidableEq V] (bit : Bool) (v : V) (c : α) :
    (leaf c : AlgebraicDecisionDiagram V α).step bit v = leaf c := rfl

private lemma step_branch [DecidableEq V] (bit : Bool) (v w : V)
    (lo hi : AlgebraicDecisionDiagram V α) :
    (branch w lo hi).step bit v =
      if w = v then (if bit then hi else lo) else branch w lo hi := rfl

private lemma minOpt_eq_none_iff [LinearOrder V] {a b : Option V} :
    minOpt a b = none ↔ a = none ∧ b = none := by
  cases a <;> cases b <;>
    simp [minOpt_none_none, minOpt_none_some, minOpt_some_none, minOpt_some_some]

private lemma minOpt_none_pair [LinearOrder V] {D₁ : AlgebraicDecisionDiagram V α}
    {D₂ : AlgebraicDecisionDiagram V β} (h : minOpt D₁.rootVar? D₂.rootVar? = none) :
    ∃ a b, D₁ = leaf a ∧ D₂ = leaf b := by
  rcases minOpt_eq_none_iff.mp h with ⟨h₁, h₂⟩
  cases D₁ <;> cases D₂ <;> simp_all [rootVar?_leaf, rootVar?_branch]

private lemma minOpt_none_triple [LinearOrder V] {cond : AlgebraicDecisionDiagram V Bool}
    {t e : AlgebraicDecisionDiagram V α}
    (h : minOpt cond.rootVar? (minOpt t.rootVar? e.rootVar?) = none) :
    ∃ b x y, cond = leaf b ∧ t = leaf x ∧ e = leaf y := by
  rcases minOpt_eq_none_iff.mp h with ⟨hc, hte⟩
  rcases minOpt_eq_none_iff.mp hte with ⟨ht, he⟩
  cases cond <;> cases t <;> cases e <;> simp_all [rootVar?_leaf, rootVar?_branch]

private lemma minOpt_eq_some_cases [LinearOrder V] {a b : Option V} {v : V}
    (h : minOpt a b = some v) :
    (a = some v ∨ b = some v) ∧ (∀ w, a = some w → v ≤ w) ∧ (∀ w, b = some w → v ≤ w) := by
  rcases a with _ | x <;> rcases b with _ | y <;>
    simp only [minOpt_none_none, minOpt_none_some, minOpt_some_none, minOpt_some_some,
      Option.some.injEq] at h
  · cases h
  · subst h; refine ⟨Or.inr rfl, ?_, ?_⟩ <;> intro w hw <;> cases hw; exact le_rfl
  · subst h; refine ⟨Or.inl rfl, ?_, ?_⟩ <;> intro w hw <;> cases hw; exact le_rfl
  · subst h; refine ⟨?_, fun _ hw => by cases hw; exact min_le_left x y,
      fun _ hw => by cases hw; exact min_le_right x y⟩
    rcases le_total x y with hle | hle <;>
      [exact Or.inl (by simp [min_eq_left hle]); exact Or.inr (by simp [min_eq_right hle])]

private lemma step_treeSize_le [DecidableEq V] (bit : Bool) (v : V) :
    ∀ D : AlgebraicDecisionDiagram V α, (D.step bit v).treeSize ≤ D.treeSize
  | leaf _ => le_rfl
  | branch w _ _ => by
    by_cases hw : w = v <;> [subst hw; simp [step_branch, hw]]
    cases bit <;> [ (simp [step_branch]; omega); simp [step_branch] ]

private lemma step_treeSize_lt [DecidableEq V] (bit : Bool) {v : V}
    {D : AlgebraicDecisionDiagram V α} (h : D.rootVar? = some v) :
    (D.step bit v).treeSize < D.treeSize := by
  cases D with
  | leaf _ => cases h
  | branch w _ _ => cases h; cases bit <;> (simp [step_branch]; omega)

private lemma step_treeSize_pair_lt [LinearOrder V] (bit : Bool) {v : V}
    {D₁ : AlgebraicDecisionDiagram V α} {D₂ : AlgebraicDecisionDiagram V β}
    (h : minOpt D₁.rootVar? D₂.rootVar? = some v) :
    (D₁.step bit v).treeSize + (D₂.step bit v).treeSize < D₁.treeSize + D₂.treeSize := by
  have h1 := step_treeSize_le bit v D₁
  have h2 := step_treeSize_le bit v D₂
  rcases minOpt_eq_some_cases h with ⟨ha | hb, _, _⟩ <;>
    [have ha' := step_treeSize_lt bit ha; have hb' := step_treeSize_lt bit hb] <;> omega

private lemma eval_step [DecidableEq V] {v : V} :
    ∀ (D : AlgebraicDecisionDiagram V α) {b : V → Bool} {bit : Bool},
      b v = bit → (D.step bit v).eval b = D.eval b
  | leaf _, _, _, _ => rfl
  | branch w _ _, b, bit, hb => by
    by_cases hw : w = v <;> [subst hw; simp [step_branch, hw]]; cases bit <;> simp [step_branch, hb]

private lemma allVarsGt_step [LT V] [DecidableEq V] (bit : Bool) {u v : V} :
    ∀ {D : AlgebraicDecisionDiagram V α}, D.AllVarsGt u → (D.step bit v).AllVarsGt u
  | leaf _, _ => trivial
  | branch _ _ _, h => by
    simp only [step_branch]; split_ifs <;> first | exact h.2.2 | exact h.2.1 | exact h

private lemma isOrdered_step [LT V] [DecidableEq V] (bit : Bool) (v : V) :
    ∀ {D : AlgebraicDecisionDiagram V α}, D.IsOrdered → (D.step bit v).IsOrdered
  | leaf _, _ => trivial
  | branch _ _ _, h => by
    simp only [step_branch]; split_ifs <;> first | exact h.2.2.2 | exact h.2.2.1 | exact h

private lemma allVarsGt_step_min [LinearOrder V] (bit : Bool) {v : V} :
    ∀ {D : AlgebraicDecisionDiagram V α},
      D.IsOrdered → (∀ w, D.rootVar? = some w → v ≤ w) → (D.step bit v).AllVarsGt v
  | leaf _, _, _ => trivial
  | branch w _ _, hord, hle => by
    have hvw : v ≤ w := hle w rfl; simp only [step_branch]; split_ifs with hw
    · subst hw; exact hord.2.1
    · subst hw; exact hord.1
    · have hlt : v < w := lt_of_le_of_ne hvw (Ne.symm hw)
      exact ⟨hlt, hord.1.mono hlt, hord.2.1.mono hlt⟩

private lemma vars_step_subset [DecidableEq V] (bit : Bool) (v : V) :
    ∀ D : AlgebraicDecisionDiagram V α, (D.step bit v).vars ⊆ D.vars
  | leaf _ => by simp [step_leaf]
  | branch w _ _ => fun u hu => by
    by_cases hw : w = v <;> [subst hw; (simp [step_branch, hw] at hu; simp [hu])]
    cases bit <;> simp [step_branch] at hu <;> simp [hu]

private lemma subdiagrams_step_subset [DecidableEq V] [DecidableEq α] (bit : Bool) (v : V) :
    ∀ D : AlgebraicDecisionDiagram V α, (D.step bit v).subdiagrams ⊆ D.subdiagrams
  | leaf _ => by simp [step_leaf]
  | branch w lo hi => by
    by_cases hw : w = v
    · subst hw; cases bit
      · simp only [step_branch, ↓reduceIte, Bool.false_eq_true, subdiagrams_branch]
        exact Finset.subset_union_left.trans (Finset.subset_insert _ _)
      · simp only [step_branch, ↓reduceIte, subdiagrams_branch]
        exact Finset.subset_union_right.trans (Finset.subset_insert _ _)
    · simp [step_branch, hw]

private lemma mem_vars_of_rootVar? [DecidableEq V] {v : V} {D : AlgebraicDecisionDiagram V α}
    (h : D.rootVar? = some v) : v ∈ D.vars := by
  cases D with | leaf _ => cases h | branch w _ _ => cases h; simp

private lemma lt_of_allVarsGt_of_rootVar? [LT V] {u v : V}
    {D : AlgebraicDecisionDiagram V α} (hu : D.AllVarsGt u) (hv : D.rootVar? = some v) :
    u < v := by
  cases D with | leaf _ => cases hv | branch _ _ _ => cases hv; exact hu.1

end InternalHelpers

section MapOperations

variable {V : Type u} {α : Type v} {β : Type w}

/-- Map a function `f : α → β` over all terminal leaves of an ADD while eliminating newly
created redundant branches via `mkNode`. -/
@[expose] def map [DecidableEq V] [DecidableEq β] (f : α → β) :
    AlgebraicDecisionDiagram V α → AlgebraicDecisionDiagram V β
  | leaf c => leaf (f c)
  | branch v lo hi => mkNode v (lo.map f) (hi.map f)

/-- Definitional characterization of `AlgebraicDecisionDiagram.map`. -/
lemma map_def [DecidableEq V] [DecidableEq β] (f : α → β) (D : AlgebraicDecisionDiagram V α) :
    D.map f = match D with
      | leaf c => leaf (f c)
      | branch v lo hi => mkNode v (lo.map f) (hi.map f) := by cases D <;> rfl

/-- Mapping a function over a terminal leaf applies `f` to its constant value. -/
@[simp, grind =] lemma map_leaf [DecidableEq V] [DecidableEq β] (f : α → β) (c : α) :
    (leaf c : AlgebraicDecisionDiagram V α).map f = leaf (f c) := rfl

/-- Evaluating `D.map f` under `b` yields `f (D.eval b)`. -/
@[simp, grind =] theorem eval_map [DecidableEq V] [DecidableEq β]
    (f : α → β) (D : AlgebraicDecisionDiagram V α) (b : V → Bool) :
    (D.map f).eval b = f (D.eval b) := by
  induction D with
  | leaf _ => rfl
  | branch v lo hi ih_lo ih_hi =>
    rw [map_def, eval_mkNode, eval_branch, ih_lo, ih_hi]; cases b v <;> rfl

/-- Mapping preserves strict lower variable bounds `AllVarsGt u`. -/
lemma allVarsGt_map [LT V] [DecidableEq V] [DecidableEq β] (f : α → β) {u : V}
    {D : AlgebraicDecisionDiagram V α} (h : D.AllVarsGt u) : (D.map f).AllVarsGt u := by
  induction D with
  | leaf _ => trivial
  | branch _ _ _ ih_lo ih_hi =>
    rw [map_def]; exact allVarsGt_mkNode h.1 (ih_lo h.2.1) (ih_hi h.2.2)

/-- Mapping preserves orderedness `IsOrdered`. -/
lemma IsOrdered.map [LT V] [DecidableEq V] [DecidableEq β] (f : α → β)
    {D : AlgebraicDecisionDiagram V α} (h : D.IsOrdered) : (D.map f).IsOrdered := by
  induction D with
  | leaf _ => trivial
  | branch _ _ _ ih_lo ih_hi =>
    rw [map_def]
    exact isOrdered_mkNode (ih_lo h.2.2.1) (ih_hi h.2.2.2)
      (allVarsGt_map f h.1) (allVarsGt_map f h.2.1)

/-- Mapping any ordered ADD produces a reduced ordered ADD (collapsing identical mapped
subdiagrams). -/
theorem isReduced_map [LT V] [DecidableEq V] [DecidableEq β] (f : α → β)
    {D : AlgebraicDecisionDiagram V α} (h : D.IsOrdered) : (D.map f).IsReduced := by
  induction D with
  | leaf _ => trivial
  | branch _ _ _ ih_lo ih_hi =>
    rw [map_def]
    exact isReduced_mkNode (ih_lo h.2.2.1) (ih_hi h.2.2.2)
      (allVarsGt_map f h.1) (allVarsGt_map f h.2.1)

/-- Mapping preserves the reduced invariant `IsReduced`. -/
theorem IsReduced.map [LT V] [DecidableEq V] [DecidableEq β] (f : α → β)
    {D : AlgebraicDecisionDiagram V α} (h : D.IsReduced) : (D.map f).IsReduced :=
  isReduced_map f h.isOrdered

/-- Mapping introduces no new decision variables. -/
lemma vars_map_subset [DecidableEq V] [DecidableEq β]
    (f : α → β) (D : AlgebraicDecisionDiagram V α) : (D.map f).vars ⊆ D.vars := by
  induction D with
  | leaf _ => simp
  | branch v lo hi ih_lo ih_hi =>
    rw [map_def]
    exact (vars_mkNode_subset v _ _).trans
      (Finset.insert_subset_insert v (Finset.union_subset_union ih_lo ih_hi))

/-- Every subdiagram of `D.map f` is the image under `(·.map f)` of a subdiagram of `D`. -/
theorem subdiagrams_map_subset [DecidableEq V] [DecidableEq α] [DecidableEq β]
    (f : α → β) (D : AlgebraicDecisionDiagram V α) :
    (D.map f).subdiagrams ⊆ D.subdiagrams.image (·.map f) := by
  induction D with
  | leaf _ => simp
  | branch v lo hi ih_lo ih_hi =>
    rw [map_def]
    have hself : mkNode v (lo.map f) (hi.map f) ∈
        (branch v lo hi).subdiagrams.image (·.map f) :=
      Finset.mem_image.mpr ⟨branch v lo hi, self_mem_subdiagrams _, rfl⟩
    have hlo : (lo.map f).subdiagrams ⊆ (branch v lo hi).subdiagrams.image (·.map f) :=
      ih_lo.trans (Finset.image_subset_image
        (Finset.subset_union_left.trans (Finset.subset_insert _ _)))
    have hhi : (hi.map f).subdiagrams ⊆ (branch v lo hi).subdiagrams.image (·.map f) :=
      ih_hi.trans (Finset.image_subset_image
        (Finset.subset_union_right.trans (Finset.subset_insert _ _)))
    exact (subdiagrams_mkNode_subset v _ _).trans
      (Finset.insert_subset hself (Finset.union_subset hlo hhi))

/-- Mapping never increases reduced DAG size. -/
theorem dagSize_map_le [DecidableEq V] [DecidableEq α] [DecidableEq β]
    (f : α → β) (D : AlgebraicDecisionDiagram V α) : (D.map f).dagSize ≤ D.dagSize := by
  rw [dagSize_def, dagSize_def]
  exact (Finset.card_le_card (subdiagrams_map_subset f D)).trans Finset.card_image_le

end MapOperations

section RestrictExtra

variable {V : Type u} {α : Type v}

/-- Restricting a diagram at variable `v` eliminates `v` from its decision variables. -/
lemma notMem_vars_restrict [DecidableEq V] [DecidableEq α]
    (D : AlgebraicDecisionDiagram V α) (v : V) (bit : Bool) :
    v ∉ (D.restrict v bit).vars := by
  induction D with
  | leaf _ => rw [restrict_def]; simp
  | branch w lo hi ih_lo ih_hi =>
    rw [restrict_branch_eq]; split_ifs with hw hbit
    · exact ih_hi
    · exact ih_lo
    · intro hv
      rcases Finset.mem_insert.mp (vars_mkNode_subset w _ _ hv) with rfl | hv1
      · exact hw rfl
      · rcases Finset.mem_union.mp hv1 with hv1 | hv1 <;> [exact ih_lo hv1; exact ih_hi hv1]

/-- Restricting a diagram at variable `v` yields a variable set contained in `D.vars.erase v`. -/
lemma vars_restrict_subset_erase [DecidableEq V] [DecidableEq α]
    (D : AlgebraicDecisionDiagram V α) (v : V) (bit : Bool) :
    (D.restrict v bit).vars ⊆ D.vars.erase v := by
  intro u hu
  exact Finset.mem_erase.mpr
    ⟨fun h => notMem_vars_restrict D v bit (h ▸ hu), vars_restrict_subset D v bit hu⟩

/-- Every subdiagram of `D.restrict v bit` is the restriction of a subdiagram of `D`. -/
theorem subdiagrams_restrict_subset [DecidableEq V] [DecidableEq α]
    (D : AlgebraicDecisionDiagram V α) (v : V) (bit : Bool) :
    (D.restrict v bit).subdiagrams ⊆ D.subdiagrams.image (·.restrict v bit) := by
  induction D with
  | leaf c =>
    have hleaf : (leaf c : AlgebraicDecisionDiagram V α).restrict v bit = leaf c := by
      rw [restrict_def]
    rw [hleaf]; simp [hleaf]
  | branch w lo hi ih_lo ih_hi =>
    rw [restrict_branch_eq]; split_ifs with hw hbit
    · exact ih_hi.trans (Finset.image_subset_image
        (Finset.subset_union_right.trans (Finset.subset_insert _ _)))
    · exact ih_lo.trans (Finset.image_subset_image
        (Finset.subset_union_left.trans (Finset.subset_insert _ _)))
    · have hself : mkNode w (lo.restrict v bit) (hi.restrict v bit) ∈
          (branch w lo hi).subdiagrams.image (·.restrict v bit) :=
        Finset.mem_image.mpr ⟨branch w lo hi, self_mem_subdiagrams _,
          by rw [restrict_branch_eq]; split_ifs; rfl⟩
      have hlo : (lo.restrict v bit).subdiagrams ⊆
          (branch w lo hi).subdiagrams.image (·.restrict v bit) :=
        ih_lo.trans (Finset.image_subset_image
          (Finset.subset_union_left.trans (Finset.subset_insert _ _)))
      have hhi : (hi.restrict v bit).subdiagrams ⊆
          (branch w lo hi).subdiagrams.image (·.restrict v bit) :=
        ih_hi.trans (Finset.image_subset_image
          (Finset.subset_union_right.trans (Finset.subset_insert _ _)))
      exact (subdiagrams_mkNode_subset w _ _).trans
        (Finset.insert_subset hself (Finset.union_subset hlo hhi))

/-- Restricting a diagram never increases its reduced DAG size. -/
theorem dagSize_restrict_le [DecidableEq V] [DecidableEq α]
    (D : AlgebraicDecisionDiagram V α) (v : V) (bit : Bool) :
    (D.restrict v bit).dagSize ≤ D.dagSize := by
  rw [dagSize_def, dagSize_def]
  exact (Finset.card_le_card (subdiagrams_restrict_subset D v bit)).trans Finset.card_image_le

end RestrictExtra

section ApplyOperations

variable {V : Type u} {α : Type v} {β : Type w} {γ : Type*}

/-- Base-case terminal combiner for binary `apply` when both diagrams are leaves. -/
@[expose] def leafPair (op : α → β → γ) (D₁ : AlgebraicDecisionDiagram V α)
    (D₂ : AlgebraicDecisionDiagram V β) : AlgebraicDecisionDiagram V γ :=
  match D₁, D₂ with
  | leaf a, leaf b => leaf (op a b)
  | _, _ => leaf (op (D₁.eval fun _ => false) (D₂.eval fun _ => false))

/-- Definitional characterization of `AlgebraicDecisionDiagram.leafPair`. -/
lemma leafPair_def (op : α → β → γ) (D₁ : AlgebraicDecisionDiagram V α)
    (D₂ : AlgebraicDecisionDiagram V β) :
    leafPair op D₁ D₂ = match D₁, D₂ with
      | leaf a, leaf b => leaf (op a b)
      | _, _ => leaf (op (D₁.eval fun _ => false) (D₂.eval fun _ => false)) := rfl

/-- Synchronous top-down binary synthesis `apply op D₁ D₂` combining two ADDs pointwise under
`op : α → β → γ` while reducing redundant nodes via `mkNode`. -/
@[expose] def apply [LinearOrder V] [DecidableEq γ] (op : α → β → γ)
    (D₁ : AlgebraicDecisionDiagram V α) (D₂ : AlgebraicDecisionDiagram V β) :
    AlgebraicDecisionDiagram V γ :=
  match _h : minOpt D₁.rootVar? D₂.rootVar? with
  | none => leafPair op D₁ D₂
  | some v => mkNode v (apply op (D₁.step false v) (D₂.step false v))
      (apply op (D₁.step true v) (D₂.step true v))
termination_by D₁.treeSize + D₂.treeSize
decreasing_by all_goals exact step_treeSize_pair_lt _ ‹_›

/-- Definitional unfolding equation for `AlgebraicDecisionDiagram.apply`. -/
lemma apply_def [LinearOrder V] [DecidableEq γ] (op : α → β → γ)
    (D₁ : AlgebraicDecisionDiagram V α) (D₂ : AlgebraicDecisionDiagram V β) :
    apply op D₁ D₂ =
      match _h : minOpt D₁.rootVar? D₂.rootVar? with
      | none => leafPair op D₁ D₂
      | some v => mkNode v (apply op (D₁.step false v) (D₂.step false v))
          (apply op (D₁.step true v) (D₂.step true v)) := by rw [apply]

/-- Base evaluation of `apply` on two terminal leaves. -/
@[simp, grind =] lemma apply_leaf_leaf [LinearOrder V] [DecidableEq γ]
    (op : α → β → γ) (a : α) (b : β) :
    apply op (leaf a : AlgebraicDecisionDiagram V α)
      (leaf b : AlgebraicDecisionDiagram V β) = leaf (op a b) := by
  rw [apply_def]; rfl

/-- Evaluating `apply op D₁ D₂` under `b` agrees with `op (D₁.eval b) (D₂.eval b)`. -/
@[simp, grind =] theorem eval_apply [LinearOrder V] [DecidableEq γ]
    (op : α → β → γ) (D₁ : AlgebraicDecisionDiagram V α)
    (D₂ : AlgebraicDecisionDiagram V β) (b : V → Bool) :
    (apply op D₁ D₂).eval b = op (D₁.eval b) (D₂.eval b) := by
  induction D₁, D₂ using apply.induct with
  | case1 D₁ D₂ h =>
    obtain ⟨a, c, rfl, rfl⟩ := minOpt_none_pair h
    rw [apply_leaf_leaf]; rfl
  | case2 D₁ D₂ v h ih_lo ih_hi =>
    rw [apply_def, h]; simp only [eval_mkNode, ih_lo, ih_hi]
    cases hbv : b v <;> simp [eval_step D₁ hbv, eval_step D₂ hbv]

/-- Binary `apply` preserves strict lower variable bounds `AllVarsGt u`. -/
lemma allVarsGt_apply [LinearOrder V] [DecidableEq γ] (op : α → β → γ)
    {u : V} {D₁ : AlgebraicDecisionDiagram V α} {D₂ : AlgebraicDecisionDiagram V β}
    (h₁ : D₁.AllVarsGt u) (h₂ : D₂.AllVarsGt u) :
    (apply op D₁ D₂).AllVarsGt u := by
  induction D₁, D₂ using apply.induct with
  | case1 D₁ D₂ h =>
    obtain ⟨a, c, rfl, rfl⟩ := minOpt_none_pair h
    rw [apply_leaf_leaf]; trivial
  | case2 D₁ D₂ v h ih_lo ih_hi =>
    rw [apply_def, h]
    have huv : u < v := by
      rcases minOpt_eq_some_cases h with ⟨ha | hb, _, _⟩ <;>
        [exact lt_of_allVarsGt_of_rootVar? h₁ ha; exact lt_of_allVarsGt_of_rootVar? h₂ hb]
    exact allVarsGt_mkNode huv
      (ih_lo (allVarsGt_step false h₁) (allVarsGt_step false h₂))
      (ih_hi (allVarsGt_step true h₁) (allVarsGt_step true h₂))

/-- Binary `apply` produces a reduced ordered ADD whenever both inputs are ordered. -/
theorem isReduced_apply [LinearOrder V] [DecidableEq γ] (op : α → β → γ)
    {D₁ : AlgebraicDecisionDiagram V α} {D₂ : AlgebraicDecisionDiagram V β}
    (h₁ : D₁.IsOrdered) (h₂ : D₂.IsOrdered) :
    (apply op D₁ D₂).IsReduced := by
  induction D₁, D₂ using apply.induct with
  | case1 D₁ D₂ h =>
    obtain ⟨a, c, rfl, rfl⟩ := minOpt_none_pair h
    rw [apply_leaf_leaf]; trivial
  | case2 D₁ D₂ v h ih_lo ih_hi =>
    rw [apply_def, h]
    rcases minOpt_eq_some_cases h with ⟨_, h₁_le, h₂_le⟩
    exact isReduced_mkNode
      (ih_lo (isOrdered_step false v h₁) (isOrdered_step false v h₂))
      (ih_hi (isOrdered_step true v h₁) (isOrdered_step true v h₂))
      (allVarsGt_apply op (allVarsGt_step_min false h₁ h₁_le) (allVarsGt_step_min false h₂ h₂_le))
      (allVarsGt_apply op (allVarsGt_step_min true h₁ h₁_le) (allVarsGt_step_min true h₂ h₂_le))

/-- Variables occurring in `apply op D₁ D₂` are contained in `D₁.vars ∪ D₂.vars`. -/
lemma vars_apply_subset [LinearOrder V] [DecidableEq γ] (op : α → β → γ)
    (D₁ : AlgebraicDecisionDiagram V α) (D₂ : AlgebraicDecisionDiagram V β) :
    (apply op D₁ D₂).vars ⊆ D₁.vars ∪ D₂.vars := by
  induction D₁, D₂ using apply.induct with
  | case1 D₁ D₂ h =>
    obtain ⟨a, c, rfl, rfl⟩ := minOpt_none_pair h
    rw [apply_leaf_leaf]; simp
  | case2 D₁ D₂ v h ih_lo ih_hi =>
    rw [apply_def, h]
    have hv : v ∈ D₁.vars ∪ D₂.vars := by
      rcases minOpt_eq_some_cases h with ⟨ha | hb, _, _⟩ <;> simp [mem_vars_of_rootVar? ‹_›]
    have hsub : ∀ bit, (D₁.step bit v).vars ∪ (D₂.step bit v).vars ⊆ D₁.vars ∪ D₂.vars :=
      fun bit => Finset.union_subset ((vars_step_subset bit v D₁).trans Finset.subset_union_left)
        ((vars_step_subset bit v D₂).trans Finset.subset_union_right)
    exact (vars_mkNode_subset v _ _).trans
      (Finset.insert_subset hv (Finset.union_subset (ih_lo.trans (hsub false))
        (ih_hi.trans (hsub true))))

/-- Every subdiagram of `apply op D₁ D₂` for ordered inputs arises from applying `op` to a pair
of subdiagrams of `D₁` and `D₂`. -/
theorem subdiagrams_apply_subset [LinearOrder V] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (op : α → β → γ) {D₁ : AlgebraicDecisionDiagram V α} {D₂ : AlgebraicDecisionDiagram V β}
    (h₁ : D₁.IsOrdered) (h₂ : D₂.IsOrdered) :
    (apply op D₁ D₂).subdiagrams ⊆
      (D₁.subdiagrams ×ˢ D₂.subdiagrams).image (fun p => apply op p.1 p.2) := by
  induction D₁, D₂ using apply.induct with
  | case1 D₁ D₂ h =>
    obtain ⟨a, c, rfl, rfl⟩ := minOpt_none_pair h
    rw [apply_leaf_leaf]; simp
  | case2 D₁ D₂ v h ih_lo ih_hi =>
    rw [apply_def, h]
    have hself : mkNode v (apply op (D₁.step false v) (D₂.step false v))
        (apply op (D₁.step true v) (D₂.step true v)) ∈
        (D₁.subdiagrams ×ˢ D₂.subdiagrams).image (fun p => apply op p.1 p.2) :=
      Finset.mem_image.mpr ⟨(D₁, D₂),
        Finset.mem_product.mpr ⟨D₁.self_mem_subdiagrams, D₂.self_mem_subdiagrams⟩,
        by rw [apply_def, h]⟩
    have hstep : ∀ bit,
        ((D₁.step bit v).subdiagrams ×ˢ (D₂.step bit v).subdiagrams).image
          (fun p => apply op p.1 p.2) ⊆
        (D₁.subdiagrams ×ˢ D₂.subdiagrams).image (fun p => apply op p.1 p.2) := fun bit =>
      Finset.image_subset_image (Finset.product_subset_product
        (subdiagrams_step_subset bit v D₁) (subdiagrams_step_subset bit v D₂))
    exact (subdiagrams_mkNode_subset v _ _).trans (Finset.insert_subset hself (Finset.union_subset
      ((ih_lo (isOrdered_step false v h₁) (isOrdered_step false v h₂)).trans (hstep false))
      ((ih_hi (isOrdered_step true v h₁) (isOrdered_step true v h₂)).trans (hstep true))))

/-- The DAG size of `apply op D₁ D₂` on ordered diagrams is at most `D₁.dagSize * D₂.dagSize`. -/
theorem dagSize_apply_le [LinearOrder V] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (op : α → β → γ) {D₁ : AlgebraicDecisionDiagram V α} {D₂ : AlgebraicDecisionDiagram V β}
    (h₁ : D₁.IsOrdered) (h₂ : D₂.IsOrdered) :
    (apply op D₁ D₂).dagSize ≤ D₁.dagSize * D₂.dagSize := by
  rw [dagSize_def, dagSize_def, dagSize_def, ← Finset.card_product]
  exact (Finset.card_le_card (subdiagrams_apply_subset op h₁ h₂)).trans Finset.card_image_le

/-- Every binary `apply` of ordered ADDs whose combined variable support has cardinality at most
`k` has DAG size at most `2 ^ (k + 1) - 1`. -/
theorem dagSize_apply_le_two_pow_sub_one [LinearOrder V] [DecidableEq γ]
    (op : α → β → γ) {D₁ : AlgebraicDecisionDiagram V α} {D₂ : AlgebraicDecisionDiagram V β}
    {k : ℕ} (h₁ : D₁.IsOrdered) (h₂ : D₂.IsOrdered) (hk : (D₁.vars ∪ D₂.vars).card ≤ k) :
    (apply op D₁ D₂).dagSize ≤ 2 ^ (k + 1) - 1 :=
  dagSize_le_two_pow_sub_one (isReduced_apply op h₁ h₂)
    ((Finset.card_le_card (vars_apply_subset op D₁ D₂)).trans hk)

end ApplyOperations

section ComposeOperations

variable {V : Type u} {α : Type v}

/-- Functional substitution (composition) `D.compose v G` replacing decision variable `v` in `D`
with the Boolean function represented by `G`. -/
@[expose] def compose [LinearOrder V] [DecidableEq α] (D : AlgebraicDecisionDiagram V α) (v : V)
    (G : AlgebraicDecisionDiagram V Bool) : AlgebraicDecisionDiagram V α :=
  ite G (D.restrict v true) (D.restrict v false)

/-- Definitional characterization of `AlgebraicDecisionDiagram.compose`. -/
lemma compose_def [LinearOrder V] [DecidableEq α] (D : AlgebraicDecisionDiagram V α) (v : V)
    (G : AlgebraicDecisionDiagram V Bool) :
    D.compose v G = ite G (D.restrict v true) (D.restrict v false) := rfl

/-- Evaluating `D.compose v G` under `b` agrees with `D.eval (Function.update b v (G.eval b))`. -/
@[simp, grind =] theorem eval_compose [LinearOrder V] [DecidableEq α]
    (D : AlgebraicDecisionDiagram V α) (v : V) (G : AlgebraicDecisionDiagram V Bool)
    (b : V → Bool) :
    (D.compose v G).eval b = D.eval (Function.update b v (G.eval b)) := by
  rw [compose_def, eval_ite]; cases G.eval b <;> simp

/-- Composition preserves reducedness whenever both `D` and `G` are ordered. -/
theorem isReduced_compose [LinearOrder V] [DecidableEq α]
    {D : AlgebraicDecisionDiagram V α} (v : V) {G : AlgebraicDecisionDiagram V Bool}
    (hD : D.IsOrdered) (hG : G.IsOrdered) : (D.compose v G).IsReduced := by
  rw [compose_def]; exact isReduced_ite hG (hD.restrict v true) (hD.restrict v false)

/-- Decision variables of `D.compose v G` are contained in `G.vars ∪ D.vars.erase v`. -/
lemma vars_compose_subset [LinearOrder V] [DecidableEq α]
    (D : AlgebraicDecisionDiagram V α) (v : V) (G : AlgebraicDecisionDiagram V Bool) :
    (D.compose v G).vars ⊆ G.vars ∪ D.vars.erase v := by
  rw [compose_def]
  exact (vars_ite_subset G (D.restrict v true) (D.restrict v false)).trans
    (Finset.union_subset (Finset.union_subset Finset.subset_union_left
      ((vars_restrict_subset_erase D v true).trans Finset.subset_union_right))
      ((vars_restrict_subset_erase D v false).trans Finset.subset_union_right))

/-- Every subdiagram of `ite cond t e` on ordered inputs arises from `ite` on a triple of
subdiagrams of `cond`, `t`, and `e`. -/
theorem subdiagrams_ite_subset [LinearOrder V] [DecidableEq α]
    {cond : AlgebraicDecisionDiagram V Bool} {t e : AlgebraicDecisionDiagram V α}
    (hcond : cond.IsOrdered) (ht : t.IsOrdered) (he : e.IsOrdered) :
    (ite cond t e).subdiagrams ⊆
      (cond.subdiagrams ×ˢ (t.subdiagrams ×ˢ e.subdiagrams)).image
        (fun p => ite p.1 p.2.1 p.2.2) := by
  induction cond, t, e using ite.induct with
  | case1 cond t e h =>
    obtain ⟨b, x, y, rfl, rfl, rfl⟩ := minOpt_none_triple h
    rw [ite_leaf_leaf_leaf]; cases b <;> simp
  | case2 cond t e v h ih_lo ih_hi =>
    rw [ite_def, h]
    have hself : mkNode v (ite (cond.step false v) (t.step false v) (e.step false v))
        (ite (cond.step true v) (t.step true v) (e.step true v)) ∈
        (cond.subdiagrams ×ˢ (t.subdiagrams ×ˢ e.subdiagrams)).image
          (fun p => ite p.1 p.2.1 p.2.2) :=
      Finset.mem_image.mpr ⟨(cond, t, e), Finset.mem_product.mpr
        ⟨cond.self_mem_subdiagrams, Finset.mem_product.mpr
          ⟨t.self_mem_subdiagrams, e.self_mem_subdiagrams⟩⟩, by rw [ite_def, h]⟩
    have hstep : ∀ bit,
        ((cond.step bit v).subdiagrams ×ˢ
          ((t.step bit v).subdiagrams ×ˢ (e.step bit v).subdiagrams)).image
          (fun p => ite p.1 p.2.1 p.2.2) ⊆
        (cond.subdiagrams ×ˢ (t.subdiagrams ×ˢ e.subdiagrams)).image
          (fun p => ite p.1 p.2.1 p.2.2) := fun bit =>
      Finset.image_subset_image (Finset.product_subset_product (subdiagrams_step_subset bit v cond)
        (Finset.product_subset_product (subdiagrams_step_subset bit v t)
          (subdiagrams_step_subset bit v e)))
    exact (subdiagrams_mkNode_subset v _ _).trans (Finset.insert_subset hself (Finset.union_subset
      ((ih_lo (isOrdered_step false v hcond) (isOrdered_step false v ht)
        (isOrdered_step false v he)).trans (hstep false))
      ((ih_hi (isOrdered_step true v hcond) (isOrdered_step true v ht)
        (isOrdered_step true v he)).trans (hstep true))))

/-- The DAG size of `ite cond t e` on ordered inputs is at most
`cond.dagSize * t.dagSize * e.dagSize`. -/
theorem dagSize_ite_le [LinearOrder V] [DecidableEq α]
    {cond : AlgebraicDecisionDiagram V Bool} {t e : AlgebraicDecisionDiagram V α}
    (hcond : cond.IsOrdered) (ht : t.IsOrdered) (he : e.IsOrdered) :
    (ite cond t e).dagSize ≤ cond.dagSize * t.dagSize * e.dagSize := by
  rw [dagSize_def, dagSize_def, dagSize_def, dagSize_def, mul_assoc, ← Finset.card_product,
    ← Finset.card_product]
  exact (Finset.card_le_card (subdiagrams_ite_subset hcond ht he)).trans Finset.card_image_le

/-- The DAG size of `D.compose v G` on ordered inputs is at most
`G.dagSize * D.dagSize * D.dagSize`. -/
theorem dagSize_compose_le [LinearOrder V] [DecidableEq α]
    {D : AlgebraicDecisionDiagram V α} (v : V) {G : AlgebraicDecisionDiagram V Bool}
    (hD : D.IsOrdered) (hG : G.IsOrdered) :
    (D.compose v G).dagSize ≤ G.dagSize * D.dagSize * D.dagSize := by
  rw [compose_def]
  exact (dagSize_ite_le hG (hD.restrict v true) (hD.restrict v false)).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (dagSize_restrict_le D v true))
      (dagSize_restrict_le D v false))

end ComposeOperations

section EliminationAndDifferential

variable {V : Type u} {α : Type v} {β : Type w}

/-- Variable elimination by pointwise maximum over cofactors `v = false` and `v = true`. -/
@[expose] def elimMax [LinearOrder V] [DecidableEq α] [Max α] (v : V)
    (D : AlgebraicDecisionDiagram V α) : AlgebraicDecisionDiagram V α :=
  apply max (D.restrict v false) (D.restrict v true)

/-- Definitional characterization of `AlgebraicDecisionDiagram.elimMax`. -/
lemma elimMax_def [LinearOrder V] [DecidableEq α] [Max α] (v : V)
    (D : AlgebraicDecisionDiagram V α) :
    D.elimMax v = apply max (D.restrict v false) (D.restrict v true) := rfl

/-- Evaluating `D.elimMax v` computes `max (D(b[v ↦ false])) (D(b[v ↦ true]))`. -/
@[simp, grind =] theorem eval_elimMax [LinearOrder V] [DecidableEq α] [Max α] (v : V)
    (D : AlgebraicDecisionDiagram V α) (b : V → Bool) :
    (D.elimMax v).eval b =
      max (D.eval (Function.update b v false)) (D.eval (Function.update b v true)) := by
  rw [elimMax_def, eval_apply, eval_restrict, eval_restrict]

/-- `elimMax` produces a reduced ordered ADD whenever `D` is ordered. -/
theorem isReduced_elimMax [LinearOrder V] [DecidableEq α] [Max α] (v : V)
    {D : AlgebraicDecisionDiagram V α} (hD : D.IsOrdered) : (D.elimMax v).IsReduced :=
  isReduced_apply max (hD.restrict v false) (hD.restrict v true)

/-- Eliminating `v` by maximum removes `v` and introduces no new variables. -/
lemma vars_elimMax_subset [LinearOrder V] [DecidableEq α] [Max α] (v : V)
    (D : AlgebraicDecisionDiagram V α) : (D.elimMax v).vars ⊆ D.vars.erase v :=
  (vars_apply_subset max _ _).trans
    (Finset.union_subset (vars_restrict_subset_erase D v false)
      (vars_restrict_subset_erase D v true))

/-- The DAG size of `D.elimMax v` on an ordered ADD is at most `D.dagSize * D.dagSize`. -/
theorem dagSize_elimMax_le [LinearOrder V] [DecidableEq α] [Max α] (v : V)
    {D : AlgebraicDecisionDiagram V α} (hD : D.IsOrdered) :
    (D.elimMax v).dagSize ≤ D.dagSize * D.dagSize :=
  (dagSize_apply_le max (hD.restrict v false) (hD.restrict v true)).trans
    (Nat.mul_le_mul (dagSize_restrict_le D v false) (dagSize_restrict_le D v true))

/-- Variable elimination by pointwise minimum over cofactors `v = false` and `v = true`. -/
@[expose] def elimMin [LinearOrder V] [DecidableEq α] [Min α] (v : V)
    (D : AlgebraicDecisionDiagram V α) : AlgebraicDecisionDiagram V α :=
  apply min (D.restrict v false) (D.restrict v true)

/-- Definitional characterization of `AlgebraicDecisionDiagram.elimMin`. -/
lemma elimMin_def [LinearOrder V] [DecidableEq α] [Min α] (v : V)
    (D : AlgebraicDecisionDiagram V α) :
    D.elimMin v = apply min (D.restrict v false) (D.restrict v true) := rfl

/-- Evaluating `D.elimMin v` computes `min (D(b[v ↦ false])) (D(b[v ↦ true]))`. -/
@[simp, grind =] theorem eval_elimMin [LinearOrder V] [DecidableEq α] [Min α] (v : V)
    (D : AlgebraicDecisionDiagram V α) (b : V → Bool) :
    (D.elimMin v).eval b =
      min (D.eval (Function.update b v false)) (D.eval (Function.update b v true)) := by
  rw [elimMin_def, eval_apply, eval_restrict, eval_restrict]

/-- `elimMin` produces a reduced ordered ADD whenever `D` is ordered. -/
theorem isReduced_elimMin [LinearOrder V] [DecidableEq α] [Min α] (v : V)
    {D : AlgebraicDecisionDiagram V α} (hD : D.IsOrdered) : (D.elimMin v).IsReduced :=
  isReduced_apply min (hD.restrict v false) (hD.restrict v true)

/-- Eliminating `v` by minimum removes `v` and introduces no new variables. -/
lemma vars_elimMin_subset [LinearOrder V] [DecidableEq α] [Min α] (v : V)
    (D : AlgebraicDecisionDiagram V α) : (D.elimMin v).vars ⊆ D.vars.erase v :=
  (vars_apply_subset min _ _).trans
    (Finset.union_subset (vars_restrict_subset_erase D v false)
      (vars_restrict_subset_erase D v true))

/-- The DAG size of `D.elimMin v` on an ordered ADD is at most `D.dagSize * D.dagSize`. -/
theorem dagSize_elimMin_le [LinearOrder V] [DecidableEq α] [Min α] (v : V)
    {D : AlgebraicDecisionDiagram V α} (hD : D.IsOrdered) :
    (D.elimMin v).dagSize ≤ D.dagSize * D.dagSize :=
  (dagSize_apply_le min (hD.restrict v false) (hD.restrict v true)).trans
    (Nat.mul_le_mul (dagSize_restrict_le D v false) (dagSize_restrict_le D v true))

/-- Discrete Boolean difference (partial derivative) `D|_{v = true} - D|_{v = false}`. -/
@[expose] def deriv [LinearOrder V] [DecidableEq α] [Sub α] (v : V)
    (D : AlgebraicDecisionDiagram V α) : AlgebraicDecisionDiagram V α :=
  apply (· - ·) (D.restrict v true) (D.restrict v false)

/-- Definitional characterization of `AlgebraicDecisionDiagram.deriv`. -/
lemma deriv_def [LinearOrder V] [DecidableEq α] [Sub α] (v : V)
    (D : AlgebraicDecisionDiagram V α) :
    D.deriv v = apply (· - ·) (D.restrict v true) (D.restrict v false) := rfl

/-- Evaluating `D.deriv v` computes `D(b[v ↦ true]) - D(b[v ↦ false])`. -/
@[simp, grind =] theorem eval_deriv [LinearOrder V] [DecidableEq α] [Sub α] (v : V)
    (D : AlgebraicDecisionDiagram V α) (b : V → Bool) :
    (D.deriv v).eval b =
      D.eval (Function.update b v true) - D.eval (Function.update b v false) := by
  rw [deriv_def, eval_apply, eval_restrict, eval_restrict]

/-- The discrete derivative `D.deriv v` is reduced whenever `D` is ordered. -/
theorem isReduced_deriv [LinearOrder V] [DecidableEq α] [Sub α] (v : V)
    {D : AlgebraicDecisionDiagram V α} (hD : D.IsOrdered) : (D.deriv v).IsReduced :=
  isReduced_apply (· - ·) (hD.restrict v true) (hD.restrict v false)

/-- Taking the discrete derivative with respect to `v` eliminates `v` from `vars`. -/
lemma vars_deriv_subset [LinearOrder V] [DecidableEq α] [Sub α] (v : V)
    (D : AlgebraicDecisionDiagram V α) : (D.deriv v).vars ⊆ D.vars.erase v :=
  (vars_apply_subset (· - ·) _ _).trans
    (Finset.union_subset (vars_restrict_subset_erase D v true)
      (vars_restrict_subset_erase D v false))

/-- The DAG size of `D.deriv v` on an ordered ADD is at most `D.dagSize * D.dagSize`. -/
theorem dagSize_deriv_le [LinearOrder V] [DecidableEq α] [Sub α] (v : V)
    {D : AlgebraicDecisionDiagram V α} (hD : D.IsOrdered) :
    (D.deriv v).dagSize ≤ D.dagSize * D.dagSize :=
  (dagSize_apply_le (· - ·) (hD.restrict v true) (hD.restrict v false)).trans
    (Nat.mul_le_mul (dagSize_restrict_le D v true) (dagSize_restrict_le D v false))

/-- Two-valued terminal sign thresholding mapping nonnegative leaves (`0 ≤ x`) to `one` and
negative leaves to `zero`. -/
@[expose] def sgn [DecidableEq V] [DecidableEq β] [Zero α] [LE α] [DecidableLE α]
    (one zero : β) (D : AlgebraicDecisionDiagram V α) : AlgebraicDecisionDiagram V β :=
  D.map (fun x => if 0 ≤ x then one else zero)

/-- Definitional characterization of `AlgebraicDecisionDiagram.sgn`. -/
lemma sgn_def [DecidableEq V] [DecidableEq β] [Zero α] [LE α] [DecidableLE α]
    (one zero : β) (D : AlgebraicDecisionDiagram V α) :
    D.sgn one zero = D.map (fun x => if 0 ≤ x then one else zero) := rfl

/-- Evaluating `D.sgn one zero` yields `if 0 ≤ D.eval b then one else zero`. -/
@[simp, grind =] theorem eval_sgn [DecidableEq V] [DecidableEq β] [Zero α] [LE α] [DecidableLE α]
    (one zero : β) (D : AlgebraicDecisionDiagram V α) (b : V → Bool) :
    (D.sgn one zero).eval b = if 0 ≤ D.eval b then one else zero := by
  rw [sgn_def, eval_map]

/-- Sign thresholding an ordered ADD produces a reduced ordered ADD. -/
theorem isReduced_sgn [LinearOrder V] [DecidableEq β] [Zero α] [LE α] [DecidableLE α]
    (one zero : β) {D : AlgebraicDecisionDiagram V α} (hD : D.IsOrdered) :
    (D.sgn one zero).IsReduced :=
  isReduced_map _ hD

/-- Sign thresholding introduces no new decision variables. -/
lemma vars_sgn_subset [DecidableEq V] [DecidableEq β] [Zero α] [LE α] [DecidableLE α]
    (one zero : β) (D : AlgebraicDecisionDiagram V α) : (D.sgn one zero).vars ⊆ D.vars :=
  vars_map_subset _ D

/-- Sign thresholding never increases reduced DAG size. -/
theorem dagSize_sgn_le [DecidableEq V] [DecidableEq α] [DecidableEq β]
    [Zero α] [LE α] [DecidableLE α] (one zero : β) (D : AlgebraicDecisionDiagram V α) :
    (D.sgn one zero).dagSize ≤ D.dagSize :=
  dagSize_map_le _ D

/-- Boolean sign predicate `D.sgn true false` testing `0 ≤ D.eval b`. -/
@[expose] def sgnBool [DecidableEq V] [Zero α] [LE α] [DecidableLE α]
    (D : AlgebraicDecisionDiagram V α) : AlgebraicDecisionDiagram V Bool :=
  D.sgn true false

/-- Definitional characterization of `AlgebraicDecisionDiagram.sgnBool`. -/
lemma sgnBool_def [DecidableEq V] [Zero α] [LE α] [DecidableLE α]
    (D : AlgebraicDecisionDiagram V α) : D.sgnBool = D.sgn true false := rfl

/-- Evaluating `D.sgnBool` computes `decide (0 ≤ D.eval b)`. -/
@[simp, grind =] theorem eval_sgnBool [DecidableEq V] [Zero α] [LE α] [DecidableLE α]
    (D : AlgebraicDecisionDiagram V α) (b : V → Bool) :
    D.sgnBool.eval b = decide (0 ≤ D.eval b) := by
  rw [sgnBool_def, eval_sgn]; simp

/-- Boolean sign thresholding an ordered ADD produces a reduced ordered BDD. -/
theorem isReduced_sgnBool [LinearOrder V] [Zero α] [LE α] [DecidableLE α]
    {D : AlgebraicDecisionDiagram V α} (hD : D.IsOrdered) : D.sgnBool.IsReduced :=
  isReduced_sgn true false hD

/-- Boolean sign thresholding introduces no new decision variables. -/
lemma vars_sgnBool_subset [DecidableEq V] [Zero α] [LE α] [DecidableLE α]
    (D : AlgebraicDecisionDiagram V α) : D.sgnBool.vars ⊆ D.vars :=
  vars_sgn_subset true false D

/-- Boolean sign thresholding never increases reduced DAG size. -/
theorem dagSize_sgnBool_le [DecidableEq V] [DecidableEq α] [Zero α] [LE α] [DecidableLE α]
    (D : AlgebraicDecisionDiagram V α) : D.sgnBool.dagSize ≤ D.dagSize :=
  dagSize_sgn_le true false D

/-- General substitution-elimination identity when nonnegativity of `a - b` characterizes
`b ≤ a`. -/
theorem compose_sgnBool_deriv_eq_elimMax_of_sub_nonneg [LinearOrder V] [LinearOrder α]
    [Zero α] [Sub α] (hsub : ∀ a b : α, 0 ≤ a - b ↔ b ≤ a)
    {D : AlgebraicDecisionDiagram V α} (v : V) (hD : D.IsOrdered) :
    D.compose v (D.deriv v).sgnBool = D.elimMax v := by
  refine eq_of_isReduced_of_eval_eq
    (isReduced_compose v hD (isReduced_sgnBool (isReduced_deriv v hD).isOrdered).isOrdered)
    (isReduced_elimMax v hD) fun b => ?_
  rw [eval_compose, eval_elimMax, eval_sgnBool, eval_deriv]
  by_cases hle : D.eval (Function.update b v false) ≤ D.eval (Function.update b v true)
  · have hnn : 0 ≤ D.eval (Function.update b v true) - D.eval (Function.update b v false) :=
      (hsub _ _).mpr hle
    simp [hnn, max_eq_right hle]
  · have hlt : D.eval (Function.update b v true) < D.eval (Function.update b v false) :=
      lt_of_not_ge hle
    have hneg : ¬ 0 ≤ D.eval (Function.update b v true) - D.eval (Function.update b v false) :=
      fun h => hle ((hsub _ _).mp h)
    simp [hneg, max_eq_left (le_of_lt hlt)]

/-- **Substitution-Elimination Identity**: For any ordered ADD over a linearly ordered additive
group, substituting the Boolean sign of the discrete derivative `D.deriv v` for `v` equals
max-elimination `D.elimMax v`. -/
theorem compose_sgnBool_deriv_eq_elimMax [LinearOrder V] [LinearOrder α]
    [AddGroup α] [AddRightMono α]
    {D : AlgebraicDecisionDiagram V α} (v : V) (hD : D.IsOrdered) :
    D.compose v (D.deriv v).sgnBool = D.elimMax v :=
  compose_sgnBool_deriv_eq_elimMax_of_sub_nonneg (fun _ _ => sub_nonneg) v hD

end EliminationAndDifferential

section CanonicalCompilation

variable {V : Type u} {α : Type v}

/-- Compile a function `f : (V → Bool) → α` into an ADD by recursively branching along a list `l`
of decision variables and reducing redundant nodes via `mkNode`. -/
@[expose] def compileSorted [DecidableEq V] [DecidableEq α] :
    List V → ((V → Bool) → α) → AlgebraicDecisionDiagram V α
  | [], f => leaf (f fun _ => false)
  | v :: vs, f =>
    mkNode v (compileSorted vs (fun b => f (Function.update b v false)))
      (compileSorted vs (fun b => f (Function.update b v true)))

/-- Definitional characterization of `AlgebraicDecisionDiagram.compileSorted`. -/
lemma compileSorted_def [DecidableEq V] [DecidableEq α]
    (l : List V) (f : (V → Bool) → α) :
    compileSorted l f = match l with
      | [] => leaf (f fun _ => false)
      | v :: vs => mkNode v (compileSorted vs (fun b => f (Function.update b v false)))
          (compileSorted vs (fun b => f (Function.update b v true))) := by
  cases l <;> rfl

/-- Compiling along the empty variable list yields a constant terminal leaf. -/
@[simp, grind =] lemma compileSorted_nil [DecidableEq V] [DecidableEq α] (f : (V → Bool) → α) :
    compileSorted ([] : List V) f = leaf (f fun _ => false) := rfl

/-- Compiling along `v :: vs` combines the `false` and `true` cofactor compilations at `v`. -/
lemma compileSorted_cons [DecidableEq V] [DecidableEq α]
    (v : V) (vs : List V) (f : (V → Bool) → α) :
    compileSorted (v :: vs) f =
      mkNode v (compileSorted vs (fun b => f (Function.update b v false)))
        (compileSorted vs (fun b => f (Function.update b v true))) := rfl

/-- Every variable in `compileSorted l f` exceeds `u` when `l` is strictly increasing above `u`. -/
lemma allVarsGt_compileSorted [LinearOrder V] [DecidableEq α] :
    ∀ {l : List V} (f : (V → Bool) → α) {u : V},
      l.Pairwise (· < ·) → (∀ w ∈ l, u < w) → (compileSorted l f).AllVarsGt u
  | [], _, _, _, _ => trivial
  | v :: vs, f, u, hpair, hlt => by
    rw [compileSorted_cons]
    have hvs_pair := (List.pairwise_cons.mp hpair).2
    have hvs_lt : ∀ w ∈ vs, u < w := fun w hw => hlt w (List.mem_cons_of_mem v hw)
    exact allVarsGt_mkNode (hlt v List.mem_cons_self)
      (allVarsGt_compileSorted _ hvs_pair hvs_lt)
      (allVarsGt_compileSorted _ hvs_pair hvs_lt)

/-- Compiling along any strictly increasing variable list yields a reduced ordered ADD. -/
theorem isReduced_compileSorted [LinearOrder V] [DecidableEq α] :
    ∀ (l : List V) (f : (V → Bool) → α), l.Pairwise (· < ·) → (compileSorted l f).IsReduced
  | [], _, _ => trivial
  | v :: vs, f, hpair => by
    rw [compileSorted_cons]
    rcases List.pairwise_cons.mp hpair with ⟨hv_lt, hvs_pair⟩
    exact isReduced_mkNode
      (isReduced_compileSorted vs _ hvs_pair)
      (isReduced_compileSorted vs _ hvs_pair)
      (allVarsGt_compileSorted _ hvs_pair hv_lt)
      (allVarsGt_compileSorted _ hvs_pair hv_lt)

/-- Variables occurring in `compileSorted l f` are contained in `l.toFinset`. -/
lemma vars_compileSorted_subset [DecidableEq V] [DecidableEq α] :
    ∀ (l : List V) (f : (V → Bool) → α), (compileSorted l f).vars ⊆ l.toFinset
  | [], _ => by simp
  | v :: vs, f => by
    rw [compileSorted_cons, List.toFinset_cons]
    exact (vars_mkNode_subset v _ _).trans
      (Finset.insert_subset_insert v
        (Finset.union_subset (vars_compileSorted_subset vs _) (vars_compileSorted_subset vs _)))

/-- Evaluating `compileSorted l f` recovers `f b` whenever `f` depends only on variables in `l`. -/
theorem eval_compileSorted [DecidableEq V] [DecidableEq α] :
    ∀ (l : List V) (f : (V → Bool) → α),
      (∀ b₁ b₂ : V → Bool, (∀ v ∈ l, b₁ v = b₂ v) → f b₁ = f b₂) →
      ∀ b : V → Bool, (compileSorted l f).eval b = f b
  | [], _f, hf, b => hf (fun _ => false) b (fun _ h => by cases h)
  | v :: vs, f, hf, b => by
    rw [compileSorted_cons, eval_mkNode]
    have hf_step : ∀ bit : Bool, ∀ c₁ c₂ : V → Bool, (∀ w ∈ vs, c₁ w = c₂ w) →
        f (Function.update c₁ v bit) = f (Function.update c₂ v bit) := by
      intro bit c₁ c₂ hc
      refine hf _ _ fun u hu => ?_
      rcases List.mem_cons.mp hu with rfl | hu'
      · simp
      · by_cases huv : u = v
        · subst huv; simp
        · simp [Function.update_of_ne huv, hc u hu']
    rw [eval_compileSorted vs _ (hf_step true) b, eval_compileSorted vs _ (hf_step false) b]
    cases hbv : b v
    · simp only [Bool.false_eq_true, ite_false]; rw [← hbv, Function.update_eq_self]
    · simp only [ite_true]; rw [← hbv, Function.update_eq_self]

/-- Canonical compilation of a function `f : (V → Bool) → α` supported on a finite variable
set `S : Finset V` into the unique reduced ordered ADD representing `f`. -/
@[expose] def compileOnFinset [LinearOrder V] [DecidableEq α]
    (S : Finset V) (f : (V → Bool) → α) : AlgebraicDecisionDiagram V α :=
  compileSorted (S.sort (· ≤ ·)) f

/-- Definitional characterization of `AlgebraicDecisionDiagram.compileOnFinset`. -/
lemma compileOnFinset_def [LinearOrder V] [DecidableEq α]
    (S : Finset V) (f : (V → Bool) → α) :
    compileOnFinset S f = compileSorted (S.sort (· ≤ ·)) f := rfl

/-- Canonical compilation on any finite variable support `S` produces a reduced ordered ADD. -/
theorem isReduced_compileOnFinset [LinearOrder V] [DecidableEq α]
    (S : Finset V) (f : (V → Bool) → α) :
    (compileOnFinset S f).IsReduced := by
  rw [compileOnFinset_def]
  exact isReduced_compileSorted (S.sort (· ≤ ·)) f
    (((S.pairwise_sort (· ≤ ·)).and
      (List.nodup_iff_pairwise_ne.mp (S.sort_nodup (· ≤ ·)))).imp
      fun h => lt_of_le_of_ne h.1 h.2)

/-- Decision variables occurring in `compileOnFinset S f` are contained in `S`. -/
lemma vars_compileOnFinset_subset [LinearOrder V] [DecidableEq α]
    (S : Finset V) (f : (V → Bool) → α) :
    (compileOnFinset S f).vars ⊆ S := by
  rw [compileOnFinset_def]
  intro v hv
  exact (Finset.mem_sort (· ≤ ·)).mp
    (List.mem_toFinset.mp (vars_compileSorted_subset (S.sort (· ≤ ·)) f hv))

/-- Evaluating `compileOnFinset S f` agrees with `f` everywhere whenever `f` depends only on
variable values in `S`. -/
theorem eval_compileOnFinset [LinearOrder V] [DecidableEq α]
    (S : Finset V) (f : (V → Bool) → α)
    (hdep : ∀ b₁ b₂ : V → Bool, (∀ v ∈ S, b₁ v = b₂ v) → f b₁ = f b₂)
    (b : V → Bool) :
    (compileOnFinset S f).eval b = f b := by
  rw [compileOnFinset_def]
  exact eval_compileSorted (S.sort (· ≤ ·)) f
    (fun b₁ b₂ hb => hdep b₁ b₂ fun v hv => hb v ((Finset.mem_sort (· ≤ ·)).mpr hv)) b

/-- Every ADD compiled on `S : Finset V` has reduced DAG size at most `2 ^ (S.card + 1) - 1`. -/
theorem dagSize_compileOnFinset_le [LinearOrder V] [DecidableEq α]
    (S : Finset V) (f : (V → Bool) → α) :
    (compileOnFinset S f).dagSize ≤ 2 ^ (S.card + 1) - 1 :=
  dagSize_le_two_pow_sub_one (isReduced_compileOnFinset S f)
    (Finset.card_le_card (vars_compileOnFinset_subset S f))

end CanonicalCompilation

section BenchmarkWitnesses

/-- Concrete benchmark witness verifying `elimMax`, `deriv`, `sgnBool`, and the
substitution-elimination identity `compose_sgnBool_deriv_eq_elimMax` on an ordered `ℤ`-ADD. -/
private theorem exists_elimMax_deriv_sgnBool_compose_witness :
    ∃ D : AlgebraicDecisionDiagram ℕ ℤ,
      D.IsOrdered ∧
        D.elimMax 0 = branch 1 (leaf 3) (leaf 4) ∧
        D.deriv 0 = branch 1 (leaf (-1)) (leaf 5) ∧
        (D.deriv 0).sgnBool = branch 1 (leaf false) (leaf true) ∧
        D.compose 0 (D.deriv 0).sgnBool = D.elimMax 0 := by
  let D : AlgebraicDecisionDiagram ℕ ℤ :=
    branch 0 (branch 1 (leaf 3) (leaf (-1))) (branch 1 (leaf 2) (leaf 4))
  have hD : D.IsOrdered := by
    simp only [D, isOrdered_branch, isOrdered_leaf, allVarsGt_branch, allVarsGt_leaf]; decide
  refine ⟨D, hD, ?_, ?_, ?_, compose_sgnBool_deriv_eq_elimMax 0 hD⟩
  · refine eq_of_isReduced_of_eval_eq (isReduced_elimMax 0 hD)
      (by simp)
      fun b => ?_
    simp only [D, eval_elimMax, eval_branch, eval_leaf, Function.update_self,
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 0)]
    cases b 1 <;> rfl
  · refine eq_of_isReduced_of_eval_eq (isReduced_deriv 0 hD)
      (by simp)
      fun b => ?_
    simp only [D, eval_deriv, eval_branch, eval_leaf, Function.update_self,
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 0)]
    cases b 1 <;> rfl
  · refine eq_of_isReduced_of_eval_eq (isReduced_sgnBool (isReduced_deriv 0 hD).isOrdered)
      (by simp)
      fun b => ?_
    simp only [D, eval_sgnBool, eval_deriv, eval_branch, eval_leaf, Function.update_self,
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 0)]
    cases b 1 <;> rfl

/-- Concrete benchmark witness verifying canonical compilation `compileOnFinset` and its
exponential DAG size bound. -/
private theorem exists_compileOnFinset_witness :
    ∃ D : AlgebraicDecisionDiagram ℕ ℤ,
      D.IsReduced ∧
        compileOnFinset ({0, 1} : Finset ℕ)
          (fun b => if b 0 then (if b 1 then (4 : ℤ) else 2) else (if b 1 then -1 else 3)) = D ∧
        D.dagSize ≤ 2 ^ (({0, 1} : Finset ℕ).card + 1) - 1 := by
  let f : (ℕ → Bool) → ℤ :=
    fun b => if b 0 then (if b 1 then 4 else 2) else (if b 1 then -1 else 3)
  refine ⟨compileOnFinset ({0, 1} : Finset ℕ) f,
    isReduced_compileOnFinset _ f, rfl, dagSize_compileOnFinset_le _ f⟩

end BenchmarkWitnesses

end AlgebraicDecisionDiagram

end PaperLib
