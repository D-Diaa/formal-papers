module

public import PaperLib.Combinatorics.MixedMetricDimension.Basic
public import PaperLib.Computability.Complexity.ThreeSAT

/-!
# 3-SAT Gadget Construction and Unconditional Soundness for Mixed Metric Dimension

This module constructs the 3-SAT-to-MDIM graph gadget `SimpleGraph.mdimSATGraph Φ` on
`MDimGadgetVert Φ.numVars Φ.clauses.length = (Fin n × Fin 6) ⊕ (Fin m × Fin 6)` together with its
canonical `Fin (6 * n + 6 * m)` representation `SimpleGraph.mdimSATFinGraph Φ`, establishes forced
generator membership in each variable and clause gadget, proves connectedness when `1 ≤ m`, and
proves unconditional soundness (`(mdimSATGraph Φ).mixedMetricDim ≤ 2 * m + n → Φ.IsSatisfiable`).

## Main declarations

* `SimpleGraph.MDimGadgetVert`, `SimpleGraph.mdimXAdj`, `SimpleGraph.mdimYAdj`,
  `SimpleGraph.mdimClauseHasLit`, `SimpleGraph.mdimEveryVarOccurs`,
  `SimpleGraph.mdimClauseConsistent`, `SimpleGraph.mdimCrossAdj`, `SimpleGraph.mdimSATAdjBool`,
  `SimpleGraph.mdimSATGraph`, `SimpleGraph.mdimGadgetEquiv`, `SimpleGraph.mdimSATFinGraph`,
  `SimpleGraph.mdimSATGraphIso`, `SimpleGraph.mdimXAdjNat`, `SimpleGraph.mdimYAdjNat`,
  `SimpleGraph.mdimSATFinGraph_adj_decide_eq`.
* `SimpleGraph.mem_clause_leaves_of_isMixedMetricGenerator_mdimSATGraph`,
  `SimpleGraph.mem_truth_pair_of_isMixedMetricGenerator_mdimSATGraph`,
  `SimpleGraph.two_mul_clauses_add_vars_le_mixedMetricDim_mdimSATGraph`.
* `SimpleGraph.connected_mdimSATGraph`, `SimpleGraph.connected_mdimSATFinGraph`,
  `SimpleGraph.isSatisfiable_of_mixedMetricDim_mdimSATGraph_le`.
-/

public section

namespace SimpleGraph

/-! ### 1. Gadget carrier, adjacency predicates, and `Fin` isomorphism -/

section GadgetConstruction

/-- Structured vertex type of the 3-SAT mixed-metric-dimension gadget with `n` variable components
`Fin n × Fin 6` and `m` clause components `Fin m × Fin 6`. -/
abbrev MDimGadgetVert (n m : ℕ) : Type := (Fin n × Fin 6) ⊕ (Fin m × Fin 6)

/-- Internal adjacency relation of each 6-vertex truth-setting component `X_i`
(`0 = T_i, 1 = F_i, 2 = a_i, 3 = b_i, 4 = c_i, 5 = d_i`). -/
def mdimXAdj (r₁ r₂ : Fin 6) : Bool :=
  (r₁ == 0 && r₂ == 4) || (r₁ == 4 && r₂ == 0) ||
  (r₁ == 2 && r₂ == 4) || (r₁ == 4 && r₂ == 2) ||
  (r₁ == 2 && r₂ == 3) || (r₁ == 3 && r₂ == 2) ||
  (r₁ == 3 && r₂ == 5) || (r₁ == 5 && r₂ == 3) ||
  (r₁ == 4 && r₂ == 5) || (r₁ == 5 && r₂ == 4) ||
  (r₁ == 5 && r₂ == 1) || (r₁ == 1 && r₂ == 5)

/-- Unfolding identity for `SimpleGraph.mdimXAdj`. -/
theorem mdimXAdj_def (r₁ r₂ : Fin 6) :
    mdimXAdj r₁ r₂ =
      ((r₁ == 0 && r₂ == 4) || (r₁ == 4 && r₂ == 0) ||
       (r₁ == 2 && r₂ == 4) || (r₁ == 4 && r₂ == 2) ||
       (r₁ == 2 && r₂ == 3) || (r₁ == 3 && r₂ == 2) ||
       (r₁ == 3 && r₂ == 5) || (r₁ == 5 && r₂ == 3) ||
       (r₁ == 4 && r₂ == 5) || (r₁ == 5 && r₂ == 4) ||
       (r₁ == 5 && r₂ == 1) || (r₁ == 1 && r₂ == 5)) := by rfl

/-- Internal adjacency relation of each 6-vertex satisfaction-testing component `Y_j`
(`0 = c_j^1, 1 = c_j^2, 2 = c_j^3, 3 = c_j^4, 4 = c_j^5, 5 = c_j^6`). -/
def mdimYAdj (s₁ s₂ : Fin 6) : Bool :=
  (s₁ == 0 && s₂ == 1) || (s₁ == 1 && s₂ == 0) ||
  (s₁ == 1 && s₂ == 4) || (s₁ == 4 && s₂ == 1) ||
  (s₁ == 0 && s₂ == 2) || (s₁ == 2 && s₂ == 0) ||
  (s₁ == 1 && s₂ == 3) || (s₁ == 3 && s₂ == 1) ||
  (s₁ == 2 && s₂ == 5) || (s₁ == 5 && s₂ == 2) ||
  (s₁ == 2 && s₂ == 3) || (s₁ == 3 && s₂ == 2)

/-- Unfolding identity for `SimpleGraph.mdimYAdj`. -/
theorem mdimYAdj_def (s₁ s₂ : Fin 6) :
    mdimYAdj s₁ s₂ =
      ((s₁ == 0 && s₂ == 1) || (s₁ == 1 && s₂ == 0) ||
       (s₁ == 1 && s₂ == 4) || (s₁ == 4 && s₂ == 1) ||
       (s₁ == 0 && s₂ == 2) || (s₁ == 2 && s₂ == 0) ||
       (s₁ == 1 && s₂ == 3) || (s₁ == 3 && s₂ == 1) ||
       (s₁ == 2 && s₂ == 5) || (s₁ == 5 && s₂ == 2) ||
       (s₁ == 2 && s₂ == 3) || (s₁ == 3 && s₂ == 2)) := by rfl

/-- Boolean test whether literal `(i, pol)` appears among the three literal slots of clause `j`
in `Φ : Computability.ThreeSATInstance`. -/
def mdimClauseHasLit (Φ : Computability.ThreeSATInstance) (j : Fin Φ.clauses.length)
    (i : Fin Φ.numVars) (pol : Bool) : Bool :=
  let c := Φ.clauses[j.1]'j.2
  (c.1 == (i, pol)) || (c.2.1 == (i, pol)) || (c.2.2 == (i, pol))

/-- Unfolding identity for `SimpleGraph.mdimClauseHasLit`. -/
theorem mdimClauseHasLit_def (Φ : Computability.ThreeSATInstance) (j : Fin Φ.clauses.length)
    (i : Fin Φ.numVars) (pol : Bool) :
    mdimClauseHasLit Φ j i pol =
      (let c := Φ.clauses[j.1]'j.2
       (c.1 == (i, pol)) || (c.2.1 == (i, pol)) || (c.2.2 == (i, pol))) := by rfl

/-- Regularity predicate stating that every variable of `Φ` occurs (positively or negatively) in at
least one clause of `Φ`. -/
def mdimEveryVarOccurs (Φ : Computability.ThreeSATInstance) : Prop :=
  ∀ i : Fin Φ.numVars, ∃ j : Fin Φ.clauses.length,
    mdimClauseHasLit Φ j i true = true ∨ mdimClauseHasLit Φ j i false = true

/-- Unfolding identity for `SimpleGraph.mdimEveryVarOccurs`. -/
theorem mdimEveryVarOccurs_def (Φ : Computability.ThreeSATInstance) :
    mdimEveryVarOccurs Φ =
      (∀ i : Fin Φ.numVars, ∃ j : Fin Φ.clauses.length,
        mdimClauseHasLit Φ j i true = true ∨ mdimClauseHasLit Φ j i false = true) := by rfl

/-- Regularity predicate stating that no clause of `Φ` simultaneously contains both complementary
literals `(i, true)` and `(i, false)` of the same variable `i`. -/
def mdimClauseConsistent (Φ : Computability.ThreeSATInstance) : Prop :=
  ∀ (j : Fin Φ.clauses.length) (i : Fin Φ.numVars),
    ¬ (mdimClauseHasLit Φ j i true = true ∧ mdimClauseHasLit Φ j i false = true)

/-- Unfolding identity for `SimpleGraph.mdimClauseConsistent`. -/
theorem mdimClauseConsistent_def (Φ : Computability.ThreeSATInstance) :
    mdimClauseConsistent Φ =
      (∀ (j : Fin Φ.clauses.length) (i : Fin Φ.numVars),
        ¬ (mdimClauseHasLit Φ j i true = true ∧ mdimClauseHasLit Φ j i false = true)) := by rfl

/-- Clause satisfaction characterized via `SimpleGraph.mdimClauseHasLit`. -/
theorem satisfies_iff_exists_mdimClauseHasLit (Φ : Computability.ThreeSATInstance)
    (j : Fin Φ.clauses.length) (τ : Fin Φ.numVars → Bool) :
    (Φ.clauses[j.1]'j.2).Satisfies τ ↔
      ∃ (i : Fin Φ.numVars) (pol : Bool), mdimClauseHasLit Φ j i pol = true ∧ τ i = pol := by
  rw [Computability.ThreeSATClause.satisfies_iff]
  simp only [mdimClauseHasLit_def]
  set c := Φ.clauses[j.1]'j.2
  simp only [Bool.or_eq_true, beq_iff_eq]
  refine ⟨?_, ?_⟩
  · rintro (h | h | h)
    · exact ⟨c.1.1, c.1.2, Or.inl (Or.inl (Prod.ext rfl rfl)), h⟩
    · exact ⟨c.2.1.1, c.2.1.2, Or.inl (Or.inr (Prod.ext rfl rfl)), h⟩
    · exact ⟨c.2.2.1, c.2.2.2, Or.inr (Prod.ext rfl rfl), h⟩
  · rintro ⟨i, pol, (h | h) | h, hτ⟩
    · left; rw [h]; exact hτ
    · right; left; rw [h]; exact hτ
    · right; right; rw [h]; exact hτ

/-- Communication and neutralizing cross-edge predicate between `.inl (i, r)` in `X_i` and
`.inr (j, s)` in `Y_j`. -/
def mdimCrossAdj (Φ : Computability.ThreeSATInstance) (i : Fin Φ.numVars) (r : Fin 6)
    (j : Fin Φ.clauses.length) (s : Fin 6) : Bool :=
  (mdimClauseHasLit Φ j i true && ((r == 0 && s == 0) || (r == 1 && s == 1))) ||
  (mdimClauseHasLit Φ j i false && ((r == 0 && s == 1) || (r == 1 && s == 0))) ||
  (!mdimClauseHasLit Φ j i true && !mdimClauseHasLit Φ j i false && r == 0 && s == 1)

/-- Unfolding identity for `SimpleGraph.mdimCrossAdj`. -/
theorem mdimCrossAdj_def (Φ : Computability.ThreeSATInstance) (i : Fin Φ.numVars) (r : Fin 6)
    (j : Fin Φ.clauses.length) (s : Fin 6) :
    mdimCrossAdj Φ i r j s =
      ((mdimClauseHasLit Φ j i true && ((r == 0 && s == 0) || (r == 1 && s == 1))) ||
       (mdimClauseHasLit Φ j i false && ((r == 0 && s == 1) || (r == 1 && s == 0))) ||
       (!mdimClauseHasLit Φ j i true && !mdimClauseHasLit Φ j i false && r == 0 && s == 1)) := by
  rfl

private lemma mdimXAdj_symm (r₁ r₂ : Fin 6) : mdimXAdj r₁ r₂ = mdimXAdj r₂ r₁ := by
  fin_cases r₁ <;> fin_cases r₂ <;> rfl

private lemma mdimXAdj_irrefl (r : Fin 6) : mdimXAdj r r = false := by
  fin_cases r <;> rfl

private lemma mdimYAdj_symm (s₁ s₂ : Fin 6) : mdimYAdj s₁ s₂ = mdimYAdj s₂ s₁ := by
  fin_cases s₁ <;> fin_cases s₂ <;> rfl

private lemma mdimYAdj_irrefl (s : Fin 6) : mdimYAdj s s = false := by
  fin_cases s <;> rfl

/-- Boolean adjacency function of the 3-SAT mixed-metric-dimension gadget graph. -/
def mdimSATAdjBool (Φ : Computability.ThreeSATInstance) :
    MDimGadgetVert Φ.numVars Φ.clauses.length →
      MDimGadgetVert Φ.numVars Φ.clauses.length → Bool
  | .inl (i₁, r₁), .inl (i₂, r₂) => (i₁ == i₂) && mdimXAdj r₁ r₂
  | .inr (j₁, s₁), .inr (j₂, s₂) =>
      if j₁ == j₂ then mdimYAdj s₁ s₂ else (s₁ == 1) && (s₂ == 1)
  | .inl (i, r), .inr (j, s) => mdimCrossAdj Φ i r j s
  | .inr (j, s), .inl (i, r) => mdimCrossAdj Φ i r j s

/-- The 3-SAT-to-MDIM gadget graph `SimpleGraph.mdimSATGraph Φ` on
`MDimGadgetVert Φ.numVars Φ.clauses.length`. -/
def mdimSATGraph (Φ : Computability.ThreeSATInstance) :
    SimpleGraph (MDimGadgetVert Φ.numVars Φ.clauses.length) where
  Adj u v := mdimSATAdjBool Φ u v = true
  symm := ⟨fun u v h ↦ by
    rcases u with ⟨i₁, r₁⟩ | ⟨j₁, s₁⟩ <;> rcases v with ⟨i₂, r₂⟩ | ⟨j₂, s₂⟩
    · simp only [mdimSATAdjBool, Bool.and_eq_true, beq_iff_eq] at h ⊢
      exact ⟨h.1.symm, (mdimXAdj_symm r₂ r₁).trans h.2⟩
    · exact h
    · exact h
    · dsimp only [mdimSATAdjBool] at h ⊢
      by_cases hj : j₁ = j₂
      · subst hj
        simp only [BEq.rfl, ↓reduceIte] at h ⊢
        rwa [mdimYAdj_symm]
      · have hj' : j₂ ≠ j₁ := Ne.symm hj
        rw [beq_eq_false_iff_ne.mpr hj] at h
        rw [beq_eq_false_iff_ne.mpr hj']
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h ⊢
        exact ⟨h.2, h.1⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases u with ⟨i, r⟩ | ⟨j, s⟩
    · simp [mdimSATAdjBool, mdimXAdj_irrefl] at h
    · simp [mdimSATAdjBool, mdimYAdj_irrefl] at h⟩

/-- Adjacency characterization for `SimpleGraph.mdimSATGraph`. -/
theorem mdimSATGraph_adj (Φ : Computability.ThreeSATInstance)
    (u v : MDimGadgetVert Φ.numVars Φ.clauses.length) :
    (mdimSATGraph Φ).Adj u v ↔ mdimSATAdjBool Φ u v = true := Iff.rfl

/-- `[Nontrivial]` instance on `SimpleGraph.MDimGadgetVert n m` whenever `1 ≤ n`. -/
instance instNontrivialMDimGadgetVertLeft (n m : ℕ) [NeZero n] :
    Nontrivial (MDimGadgetVert n m) :=
  ⟨.inl (⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, 0),
    .inl (⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, 1), by simp⟩

/-- `[Nontrivial]` instance on `SimpleGraph.MDimGadgetVert n m` whenever `1 ≤ m`. -/
instance instNontrivialMDimGadgetVertRight (n m : ℕ) [NeZero m] :
    Nontrivial (MDimGadgetVert n m) :=
  ⟨.inr (⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩, 0),
    .inr (⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩, 1), by simp⟩

/-- Adjacency between two variable-gadget vertices in `SimpleGraph.mdimSATGraph`. -/
@[simp]
theorem mdimSATGraph_adj_inl (Φ : Computability.ThreeSATInstance)
    (i₁ i₂ : Fin Φ.numVars) (r₁ r₂ : Fin 6) :
    (mdimSATGraph Φ).Adj (.inl (i₁, r₁)) (.inl (i₂, r₂)) ↔
      i₁ = i₂ ∧ mdimXAdj r₁ r₂ = true := by
  simp [mdimSATGraph_adj, mdimSATAdjBool]

/-- Adjacency between two vertices of the same clause gadget in `SimpleGraph.mdimSATGraph`. -/
@[simp]
theorem mdimSATGraph_adj_inr_same (Φ : Computability.ThreeSATInstance)
    (j : Fin Φ.clauses.length) (s₁ s₂ : Fin 6) :
    (mdimSATGraph Φ).Adj (.inr (j, s₁)) (.inr (j, s₂)) ↔ mdimYAdj s₁ s₂ = true := by
  simp [mdimSATGraph_adj, mdimSATAdjBool]

/-- Corridor adjacency between vertices of distinct clause gadgets in `SimpleGraph.mdimSATGraph`. -/
@[simp]
theorem mdimSATGraph_adj_inr_ne (Φ : Computability.ThreeSATInstance)
    {j₁ j₂ : Fin Φ.clauses.length} (hj : j₁ ≠ j₂) (s₁ s₂ : Fin 6) :
    (mdimSATGraph Φ).Adj (.inr (j₁, s₁)) (.inr (j₂, s₂)) ↔ s₁ = 1 ∧ s₂ = 1 := by
  simp [mdimSATGraph_adj, mdimSATAdjBool, hj]

/-- Cross-adjacency from a variable gadget to a clause gadget in `SimpleGraph.mdimSATGraph`. -/
@[simp]
theorem mdimSATGraph_adj_inl_inr (Φ : Computability.ThreeSATInstance)
    (i : Fin Φ.numVars) (r : Fin 6) (j : Fin Φ.clauses.length) (s : Fin 6) :
    (mdimSATGraph Φ).Adj (.inl (i, r)) (.inr (j, s)) ↔ mdimCrossAdj Φ i r j s = true :=
  Iff.rfl

/-- Cross-adjacency from a clause gadget to a variable gadget in `SimpleGraph.mdimSATGraph`. -/
@[simp]
theorem mdimSATGraph_adj_inr_inl (Φ : Computability.ThreeSATInstance)
    (j : Fin Φ.clauses.length) (s : Fin 6) (i : Fin Φ.numVars) (r : Fin 6) :
    (mdimSATGraph Φ).Adj (.inr (j, s)) (.inl (i, r)) ↔ mdimCrossAdj Φ i r j s = true :=
  Iff.rfl

/-- Canonical decidable adjacency instance for `SimpleGraph.mdimSATGraph Φ`. -/
instance instDecidableRelMdimSATGraphAdj (Φ : Computability.ThreeSATInstance) :
    DecidableRel (mdimSATGraph Φ).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (mdimSATAdjBool Φ u v = true))

/-- Canonical bijection between `MDimGadgetVert n m` and `Fin (6 * n + 6 * m)`, mapping
`.inl (i, r)` to `6 * i + r` and `.inr (j, s)` to `6 * n + 6 * j + s`. -/
def mdimGadgetEquiv (n m : ℕ) : MDimGadgetVert n m ≃ Fin (6 * n + 6 * m) where
  toFun
    | .inl (i, r) => ⟨6 * i.1 + r.1, by have := i.2; have := r.2; omega⟩
    | .inr (j, s) => ⟨6 * n + 6 * j.1 + s.1, by have := j.2; have := s.2; omega⟩
  invFun k :=
    if hk : k.1 < 6 * n then
      .inl (⟨k.1 / 6, by omega⟩, ⟨k.1 % 6, by omega⟩)
    else
      .inr (⟨(k.1 - 6 * n) / 6, by have := k.2; omega⟩, ⟨(k.1 - 6 * n) % 6, by omega⟩)
  left_inv x := by
    rcases x with ⟨i, r⟩ | ⟨j, s⟩
    · have hi := i.2; have hr := r.2
      have hlt : 6 * i.1 + r.1 < 6 * n := by omega
      simp only [hlt, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq]
      exact ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩
    · have hj := j.2; have hs := s.2
      have hge : ¬ (6 * n + 6 * j.1 + s.1 < 6 * n) := by omega
      simp only [hge, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq]
      exact ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩
  right_inv k := by
    have hk2 := k.2
    by_cases hk : k.1 < 6 * n
    · simp only [hk, ↓reduceDIte]
      exact Fin.ext (by dsimp only; omega)
    · simp only [hk, ↓reduceDIte]
      exact Fin.ext (by dsimp only; omega)

/-- Indexed `Fin (6 * n + 6 * m)` version of `SimpleGraph.mdimSATGraph Φ`, suitable for direct
packaging as a `SimpleGraph.FinGraph`. -/
def mdimSATFinGraph (Φ : Computability.ThreeSATInstance) :
    SimpleGraph (Fin (6 * Φ.numVars + 6 * Φ.clauses.length)) :=
  SimpleGraph.comap (mdimGadgetEquiv Φ.numVars Φ.clauses.length).symm (mdimSATGraph Φ)

/-- Canonical decidable adjacency instance for `SimpleGraph.mdimSATFinGraph Φ`. -/
instance instDecidableRelMdimSATFinGraphAdj (Φ : Computability.ThreeSATInstance) :
    DecidableRel (mdimSATFinGraph Φ).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((mdimSATGraph Φ).Adj ((mdimGadgetEquiv _ _).symm u)
      ((mdimGadgetEquiv _ _).symm v)))

/-- Canonical graph isomorphism `mdimSATGraph Φ ≃g mdimSATFinGraph Φ`. -/
def mdimSATGraphIso (Φ : Computability.ThreeSATInstance) :
    mdimSATGraph Φ ≃g mdimSATFinGraph Φ where
  toEquiv := mdimGadgetEquiv Φ.numVars Φ.clauses.length
  map_rel_iff' := by
    intro a b
    simp [mdimSATFinGraph]


/-- Arithmetic `ℕ`-indexed counterpart of `SimpleGraph.mdimXAdj`. -/
def mdimXAdjNat (r₁ r₂ : ℕ) : Bool :=
  (decide (r₁ = 0) && decide (r₂ = 4)) || (decide (r₁ = 4) && decide (r₂ = 0)) ||
  (decide (r₁ = 2) && decide (r₂ = 4)) || (decide (r₁ = 4) && decide (r₂ = 2)) ||
  (decide (r₁ = 2) && decide (r₂ = 3)) || (decide (r₁ = 3) && decide (r₂ = 2)) ||
  (decide (r₁ = 3) && decide (r₂ = 5)) || (decide (r₁ = 5) && decide (r₂ = 3)) ||
  (decide (r₁ = 4) && decide (r₂ = 5)) || (decide (r₁ = 5) && decide (r₂ = 4)) ||
  (decide (r₁ = 5) && decide (r₂ = 1)) || (decide (r₁ = 1) && decide (r₂ = 5))

/-- Unfolding identity for `SimpleGraph.mdimXAdjNat`. -/
theorem mdimXAdjNat_def (r₁ r₂ : ℕ) :
    mdimXAdjNat r₁ r₂ =
      ((decide (r₁ = 0) && decide (r₂ = 4)) || (decide (r₁ = 4) && decide (r₂ = 0)) ||
       (decide (r₁ = 2) && decide (r₂ = 4)) || (decide (r₁ = 4) && decide (r₂ = 2)) ||
       (decide (r₁ = 2) && decide (r₂ = 3)) || (decide (r₁ = 3) && decide (r₂ = 2)) ||
       (decide (r₁ = 3) && decide (r₂ = 5)) || (decide (r₁ = 5) && decide (r₂ = 3)) ||
       (decide (r₁ = 4) && decide (r₂ = 5)) || (decide (r₁ = 5) && decide (r₂ = 4)) ||
       (decide (r₁ = 5) && decide (r₂ = 1)) || (decide (r₁ = 1) && decide (r₂ = 5))) := by rfl

/-- Arithmetic `ℕ`-indexed counterpart of `SimpleGraph.mdimYAdj`. -/
def mdimYAdjNat (s₁ s₂ : ℕ) : Bool :=
  (decide (s₁ = 0) && decide (s₂ = 1)) || (decide (s₁ = 1) && decide (s₂ = 0)) ||
  (decide (s₁ = 1) && decide (s₂ = 4)) || (decide (s₁ = 4) && decide (s₂ = 1)) ||
  (decide (s₁ = 0) && decide (s₂ = 2)) || (decide (s₁ = 2) && decide (s₂ = 0)) ||
  (decide (s₁ = 1) && decide (s₂ = 3)) || (decide (s₁ = 3) && decide (s₂ = 1)) ||
  (decide (s₁ = 2) && decide (s₂ = 5)) || (decide (s₁ = 5) && decide (s₂ = 2)) ||
  (decide (s₁ = 2) && decide (s₂ = 3)) || (decide (s₁ = 3) && decide (s₂ = 2))

/-- Unfolding identity for `SimpleGraph.mdimYAdjNat`. -/
theorem mdimYAdjNat_def (s₁ s₂ : ℕ) :
    mdimYAdjNat s₁ s₂ =
      ((decide (s₁ = 0) && decide (s₂ = 1)) || (decide (s₁ = 1) && decide (s₂ = 0)) ||
       (decide (s₁ = 1) && decide (s₂ = 4)) || (decide (s₁ = 4) && decide (s₂ = 1)) ||
       (decide (s₁ = 0) && decide (s₂ = 2)) || (decide (s₁ = 2) && decide (s₂ = 0)) ||
       (decide (s₁ = 1) && decide (s₂ = 3)) || (decide (s₁ = 3) && decide (s₂ = 1)) ||
       (decide (s₁ = 2) && decide (s₂ = 5)) || (decide (s₁ = 5) && decide (s₂ = 2)) ||
       (decide (s₁ = 2) && decide (s₂ = 3)) || (decide (s₁ = 3) && decide (s₂ = 2))) := by rfl

private lemma mdimXAdj_eq_nat (r₁ r₂ : Fin 6) : mdimXAdj r₁ r₂ = mdimXAdjNat r₁.1 r₂.1 := by
  fin_cases r₁ <;> fin_cases r₂ <;> rfl

private lemma mdimYAdj_eq_nat (s₁ s₂ : Fin 6) : mdimYAdj s₁ s₂ = mdimYAdjNat s₁.1 s₂.1 := by
  fin_cases s₁ <;> fin_cases s₂ <;> rfl

private lemma fin6_beq_val (a : Fin 6) (k : Fin 6) : (a == k) = decide (a.1 = k.1) := by
  fin_cases a <;> fin_cases k <;> rfl

/-- Explicit `ℕ`-indexed Boolean adjacency formula for `SimpleGraph.mdimSATFinGraph Φ` given any
literal-occurrence function `hasLit` agreeing with `SimpleGraph.mdimClauseHasLit Φ` in range. -/
theorem mdimSATFinGraph_adj_decide_eq (Φ : Computability.ThreeSATInstance)
    (hasLit : ℕ → ℕ → Bool → Bool)
    (hLit : ∀ (j : Fin Φ.clauses.length) (i : Fin Φ.numVars) (pol : Bool),
      hasLit j.1 i.1 pol = mdimClauseHasLit Φ j i pol)
    (u v : Fin (6 * Φ.numVars + 6 * Φ.clauses.length)) :
    (let _ := Classical.decRel (mdimSATFinGraph Φ).Adj; decide ((mdimSATFinGraph Φ).Adj u v)) =
      let B := 6 * Φ.numVars
      let cross (i r j s : ℕ) : Bool :=
        (hasLit j i true &&
          ((decide (r = 0) && decide (s = 0)) || (decide (r = 1) && decide (s = 1)))) ||
        (hasLit j i false &&
          ((decide (r = 0) && decide (s = 1)) || (decide (r = 1) && decide (s = 0)))) ||
        (!hasLit j i true && !hasLit j i false && decide (r = 0) && decide (s = 1))
      if decide (u.1 < B) then
        if decide (v.1 < B) then
          decide (u.1 / 6 = v.1 / 6) && mdimXAdjNat (u.1 % 6) (v.1 % 6)
        else
          cross (u.1 / 6) (u.1 % 6) ((v.1 - B) / 6) ((v.1 - B) % 6)
      else
        if decide (v.1 < B) then
          cross (v.1 / 6) (v.1 % 6) ((u.1 - B) / 6) ((u.1 - B) % 6)
        else
          if decide ((u.1 - B) / 6 = (v.1 - B) / 6) then
            mdimYAdjNat ((u.1 - B) % 6) ((v.1 - B) % 6)
          else
            decide ((u.1 - B) % 6 = 1) && decide ((v.1 - B) % 6 = 1) := by
  have hdec : (let _ := Classical.decRel (mdimSATFinGraph Φ).Adj
      decide ((mdimSATFinGraph Φ).Adj u v)) =
      mdimSATAdjBool Φ ((mdimGadgetEquiv _ _).symm u) ((mdimGadgetEquiv _ _).symm v) := by
    let _ := Classical.decRel (mdimSATFinGraph Φ).Adj
    apply Bool.eq_iff_iff.mpr
    simp [mdimSATFinGraph, mdimSATGraph_adj]
  rw [hdec]
  dsimp only [mdimGadgetEquiv, Equiv.coe_fn_symm_mk]
  by_cases hu : u.1 < 6 * Φ.numVars <;> by_cases hv : v.1 < 6 * Φ.numVars
  · simp only [hu, hv, decide_true, ↓reduceDIte, ↓reduceIte, mdimSATAdjBool]
    have hbeq : ((⟨u.1 / 6, by omega⟩ : Fin Φ.numVars) == ⟨v.1 / 6, by omega⟩) =
        decide (u.1 / 6 = v.1 / 6) := by
      apply Bool.eq_iff_iff.mpr; simp [Fin.ext_iff]
    rw [hbeq, mdimXAdj_eq_nat]
  · simp only [hu, hv, decide_true, decide_false, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
      mdimSATAdjBool, mdimCrossAdj, ← hLit]
    simp [fin6_beq_val]
  · simp only [hu, hv, decide_true, decide_false, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
      mdimSATAdjBool, mdimCrossAdj, ← hLit]
    simp [fin6_beq_val]
  · simp only [hu, hv, decide_false, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, mdimSATAdjBool]
    rw [mdimYAdj_eq_nat]
    have hbeq : ((⟨(u.1 - 6 * Φ.numVars) / 6, by have := u.2; omega⟩ : Fin Φ.clauses.length) ==
        ⟨(v.1 - 6 * Φ.numVars) / 6, by have := v.2; omega⟩) =
        decide ((u.1 - 6 * Φ.numVars) / 6 = (v.1 - 6 * Φ.numVars) / 6) := by
      apply Bool.eq_iff_iff.mpr; simp [Fin.ext_iff]
    rw [hbeq]
    split_ifs
    · rfl
    · simp [fin6_beq_val]

end GadgetConstruction

/-! ### 2. Unconditional forced membership and lower bound (`2m + n ≤ mdim(G)`) -/

section ForcedMembership

private lemma adj_inl_two_iff {Φ : Computability.ThreeSATInstance} (i : Fin Φ.numVars)
    (w : MDimGadgetVert Φ.numVars Φ.clauses.length) :
    (mdimSATGraph Φ).Adj (.inl (i, 2)) w ↔ w = .inl (i, 3) ∨ w = .inl (i, 4) := by
  rcases w with ⟨k, r⟩ | ⟨j, s⟩
  · by_cases hik : i = k
    · subst hik
      fin_cases r <;> simp [mdimXAdj]
    · simp [hik, Ne.symm hik]
  · simp [mdimSATGraph_adj, mdimSATAdjBool, mdimCrossAdj]

private lemma adj_inl_three_iff {Φ : Computability.ThreeSATInstance} (i : Fin Φ.numVars)
    (w : MDimGadgetVert Φ.numVars Φ.clauses.length) :
    (mdimSATGraph Φ).Adj (.inl (i, 3)) w ↔ w = .inl (i, 2) ∨ w = .inl (i, 5) := by
  rcases w with ⟨k, r⟩ | ⟨j, s⟩
  · by_cases hik : i = k
    · subst hik
      fin_cases r <;> simp [mdimXAdj]
    · simp [hik, Ne.symm hik]
  · simp [mdimSATGraph_adj, mdimSATAdjBool, mdimCrossAdj]

private lemma isLeaf_clause_four (Φ : Computability.ThreeSATInstance) (j : Fin Φ.clauses.length) :
    (mdimSATGraph Φ).IsLeaf (.inr (j, 4)) := by
  refine ⟨.inr (j, 1), by simp [mdimSATGraph_adj, mdimSATAdjBool, mdimYAdj], fun w hw ↦ ?_⟩
  rcases w with ⟨i, r⟩ | ⟨k, s⟩
  · simp [mdimSATGraph_adj, mdimSATAdjBool, mdimCrossAdj] at hw
  · by_cases hjk : j = k
    · subst hjk
      fin_cases s <;> simp [mdimSATGraph_adj, mdimSATAdjBool, mdimYAdj] at hw ⊢
    · simp [mdimSATGraph_adj, mdimSATAdjBool, hjk] at hw

private lemma isLeaf_clause_five (Φ : Computability.ThreeSATInstance) (j : Fin Φ.clauses.length) :
    (mdimSATGraph Φ).IsLeaf (.inr (j, 5)) := by
  refine ⟨.inr (j, 2), by simp [mdimSATGraph_adj, mdimSATAdjBool, mdimYAdj], fun w hw ↦ ?_⟩
  rcases w with ⟨i, r⟩ | ⟨k, s⟩
  · simp [mdimSATGraph_adj, mdimSATAdjBool, mdimCrossAdj] at hw
  · by_cases hjk : j = k
    · subst hjk
      fin_cases s <;> simp [mdimSATGraph_adj, mdimSATAdjBool, mdimYAdj] at hw ⊢
    · simp [mdimSATGraph_adj, mdimSATAdjBool, hjk] at hw

/-- Every mixed metric generator of `SimpleGraph.mdimSATGraph Φ` contains both leaf vertices
`c_j^5 = .inr (j, 4)` and `c_j^6 = .inr (j, 5)` of every clause gadget `Y_j`. -/
theorem mem_clause_leaves_of_isMixedMetricGenerator_mdimSATGraph
    {Φ : Computability.ThreeSATInstance} {S : Set (MDimGadgetVert Φ.numVars Φ.clauses.length)}
    (hS : (mdimSATGraph Φ).IsMixedMetricGenerator S) (j : Fin Φ.clauses.length) :
    Sum.inr (j, 4) ∈ S ∧ Sum.inr (j, 5) ∈ S :=
  ⟨(isLeaf_clause_four Φ j).mem_of_isMixedMetricGenerator hS,
    (isLeaf_clause_five Φ j).mem_of_isMixedMetricGenerator hS⟩

/-- Every mixed metric generator of `SimpleGraph.mdimSATGraph Φ` contains at least one of the two
vertices `a_i = .inl (i, 2)` and `b_i = .inl (i, 3)` in every variable gadget `X_i`. -/
theorem mem_truth_pair_of_isMixedMetricGenerator_mdimSATGraph
    {Φ : Computability.ThreeSATInstance} {S : Set (MDimGadgetVert Φ.numVars Φ.clauses.length)}
    (hS : (mdimSATGraph Φ).IsMixedMetricGenerator S) (i : Fin Φ.numVars) :
    Sum.inl (i, 2) ∈ S ∨ Sum.inl (i, 3) ∈ S := by
  classical
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨ha_not, hb_not⟩
  have hadj_ac : (mdimSATGraph Φ).Adj (.inl (i, 2)) (.inl (i, 4)) := by
    simp [mdimSATGraph_adj, mdimSATAdjBool, mdimXAdj]
  have hadj_cd : (mdimSATGraph Φ).Adj (.inl (i, 4)) (.inl (i, 5)) := by
    simp [mdimSATGraph_adj, mdimSATAdjBool, mdimXAdj]
  let e : (mdimSATGraph Φ).edgeSet := ⟨s(.inl (i, 2), .inl (i, 4)), hadj_ac⟩
  obtain ⟨w, hwS, hdiff⟩ := hS (Sum.inl_ne_inr (a := .inl (i, 4)) (b := e))
  have hwa : w ≠ .inl (i, 2) := fun h ↦ ha_not (h ▸ hwS)
  have hwb : w ≠ .inl (i, 3) := fun h ↦ hb_not (h ▸ hwS)
  have hle : (mdimSATGraph Φ).edist w (.inl (i, 4)) ≤ (mdimSATGraph Φ).edist w (.inl (i, 2)) := by
    rw [edist_comm (u := w), edist_comm (u := w)]
    rcases eq_or_ne ((mdimSATGraph Φ).edist (.inl (i, 2)) w) ⊤ with htop | hfin
    · simp [htop]
    · obtain ⟨wlk, hwlk⟩ := exists_walk_of_edist_ne_top hfin
      let p : (mdimSATGraph Φ).Walk (.inl (i, 2)) w := (wlk.toPath : _).1
      have hp : p.IsPath := wlk.toPath.2
      have hp_len : (p.length : ℕ∞) ≤ (mdimSATGraph Φ).edist (.inl (i, 2)) w := by
        rw [← hwlk]
        exact Nat.cast_le.mpr wlk.length_bypass_le_length
      obtain ⟨u₁, hu₁, q₁, hp_eq⟩ := Walk.not_nil_iff.mp (p.not_nil_of_ne hwa.symm)
      rcases (adj_inl_two_iff i u₁).mp hu₁ with rfl | rfl
      · obtain ⟨u₂, hu₂, q₂, hq₁_eq⟩ := Walk.not_nil_iff.mp (q₁.not_nil_of_ne hwb.symm)
        rcases (adj_inl_three_iff i u₂).mp hu₂ with rfl | rfl
        · have hp_cons : (Walk.cons hu₁ (Walk.cons hu₂ q₂)).IsPath := by
            rwa [← hq₁_eq, ← hp_eq]
          have hnotMem := ((Walk.cons_isPath_iff hu₁ _).mp hp_cons).2
          exact (hnotMem (by simp)).elim
        · calc (mdimSATGraph Φ).edist (.inl (i, 4)) w
              ≤ ((Walk.cons hadj_cd q₂).length : ℕ∞) := edist_le _
            _ ≤ (p.length : ℕ∞) := by
                rw [hp_eq, hq₁_eq]; simp
            _ ≤ (mdimSATGraph Φ).edist (.inl (i, 2)) w := hp_len
      · calc (mdimSATGraph Φ).edist (.inl (i, 4)) w
            ≤ (q₁.length : ℕ∞) := edist_le q₁
          _ ≤ (p.length : ℕ∞) := by rw [hp_eq]; simp
          _ ≤ (mdimSATGraph Φ).edist (.inl (i, 2)) w := hp_len
  apply hdiff
  simp [elemEDist_inl, elemEDist_inr, e, edgeEDist_mk, min_eq_right hle]

/-- **Universal lower bound on the 3-SAT gadget**: for every 3-SAT instance `Φ`,
`2 * Φ.clauses.length + Φ.numVars ≤ (mdimSATGraph Φ).mixedMetricDim`. -/
theorem two_mul_clauses_add_vars_le_mixedMetricDim_mdimSATGraph
    (Φ : Computability.ThreeSATInstance) :
    2 * Φ.clauses.length + Φ.numVars ≤ (mdimSATGraph Φ).mixedMetricDim := by
  classical
  obtain ⟨S, hScard, hS⟩ := (mdimSATGraph Φ).exists_finset_card_eq_mixedMetricDim
  rw [← hScard]
  let fVar (i : Fin Φ.numVars) : MDimGadgetVert Φ.numVars Φ.clauses.length :=
    if Sum.inl (i, 2) ∈ S then .inl (i, 2) else .inl (i, 3)
  have hfVar_mem : ∀ i, fVar i ∈ S := fun i ↦ by
    dsimp [fVar]
    split_ifs with h
    · exact h
    · rcases mem_truth_pair_of_isMixedMetricGenerator_mdimSATGraph hS i with h2 | h3
      · exact (h h2).elim
      · exact h3
  have hfVar_inj : Function.Injective fVar := fun i₁ i₂ heq ↦ by
    dsimp [fVar] at heq
    split_ifs at heq <;> injection heq with hp <;> exact (Prod.mk.inj hp).1
  let A : Finset (MDimGadgetVert Φ.numVars Φ.clauses.length) :=
    Finset.univ.map ⟨fVar, hfVar_inj⟩
  let B₁ : Finset (MDimGadgetVert Φ.numVars Φ.clauses.length) :=
    Finset.univ.map ⟨fun j ↦ .inr (j, 4), fun j₁ j₂ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1⟩
  let B₂ : Finset (MDimGadgetVert Φ.numVars Φ.clauses.length) :=
    Finset.univ.map ⟨fun j ↦ .inr (j, 5), fun j₁ j₂ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1⟩
  have hsub : A ∪ (B₁ ∪ B₂) ⊆ S := by
    intro x hx
    simp only [A, B₁, B₂, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact hfVar_mem i
    · exact (mem_clause_leaves_of_isMixedMetricGenerator_mdimSATGraph hS j).1
    · exact (mem_clause_leaves_of_isMixedMetricGenerator_mdimSATGraph hS j).2
  have hdB : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_left]
    rintro x hx₁ hx₂
    simp only [B₁, B₂, Finset.mem_map, Finset.mem_univ, true_and] at hx₁ hx₂
    obtain ⟨j₁, rfl⟩ := hx₁
    obtain ⟨j₂, h⟩ := hx₂
    have hs := (Prod.mk.inj (Sum.inr.inj h)).2
    exact absurd hs (by decide)
  have hdA : Disjoint A (B₁ ∪ B₂) := by
    rw [Finset.disjoint_left]
    rintro x hxA hxB
    simp only [A, fVar, B₁, B₂, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hxA hxB
    obtain ⟨i, rfl⟩ := hxA
    split_ifs at hxB <;> rcases hxB with ⟨j, h⟩ | ⟨j, h⟩ <;> exact h.elim
  have hcard_union : (A ∪ (B₁ ∪ B₂)).card = 2 * Φ.clauses.length + Φ.numVars := by
    rw [Finset.card_union_of_disjoint hdA, Finset.card_union_of_disjoint hdB]
    simp [A, B₁, B₂]
    omega
  exact hcard_union ▸ Finset.card_le_card hsub

end ForcedMembership

/-! ### 3. Truncated Lipschitz distance engine, connectedness, and unconditional soundness -/

section ConnectedAndSoundness

@[simp]
private def vec6 (a b c d e f : ℕ) (r : Fin 6) : ℕ :=
  if r = 0 then a
  else if r = 1 then b
  else if r = 2 then c
  else if r = 3 then d
  else if r = 4 then e
  else f

private def xDist0 : Fin 6 → ℕ := vec6 0 3 2 3 1 2

private def xDist1 : Fin 6 → ℕ := vec6 3 0 3 2 2 1

private def yDist0 : Fin 6 → ℕ := vec6 0 1 1 2 2 2

private def yDist1 : Fin 6 → ℕ := vec6 1 0 2 1 1 3

private lemma xDist_portal_lip {a b : ℕ} (hab : a ≤ b + 3 ∧ b ≤ a + 3) {r₁ r₂ : Fin 6}
    (hadj : mdimXAdj r₁ r₂ = true) :
    min (a + xDist0 r₂) (b + xDist1 r₂) ≤ min (a + xDist0 r₁) (b + xDist1 r₁) + 1 := by
  fin_cases r₁ <;> fin_cases r₂ <;> simp [mdimXAdj, xDist0, xDist1] at hadj ⊢ <;> omega

private lemma yDist_portal_lip {a b : ℕ} (hab : a ≤ b + 1 ∧ b ≤ a + 1) {s₁ s₂ : Fin 6}
    (hadj : mdimYAdj s₁ s₂ = true) :
    min (a + yDist0 s₂) (b + yDist1 s₂) ≤ min (a + yDist0 s₁) (b + yDist1 s₁) + 1 := by
  fin_cases s₁ <;> fin_cases s₂ <;> simp [mdimYAdj, yDist0, yDist1] at hadj ⊢ <;> omega

private lemma le_dist_of_lipschitz {W : Type*} {G : SimpleGraph W} {s : W} {f : W → ℕ}
    (h0 : f s = 0) (hlip : ∀ {u v : W}, G.Adj u v → f v ≤ f u + 1)
    {v : W} (hreach : G.Reachable s v) : f v ≤ G.dist s v := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  rw [← hp]
  suffices hwalk : ∀ {u w : W} (q : G.Walk u w), f w ≤ f u + q.length by
    simpa [h0] using hwalk p
  intro u w q
  induction q with
  | nil => simp
  | @cons x y z hxy q' ih =>
    have hstep := hlip hxy
    rw [Walk.length_cons]
    omega

/-- Whenever `1 ≤ Φ.clauses.length`, `SimpleGraph.mdimSATGraph Φ` is connected. -/
theorem connected_mdimSATGraph {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) : (mdimSATGraph Φ).Connected := by
  let j₀ : Fin Φ.clauses.length := ⟨0, hm⟩
  let root : MDimGadgetVert Φ.numVars Φ.clauses.length := .inr (j₀, 1)
  have hY : ∀ (j : Fin Φ.clauses.length) (s : Fin 6),
      (mdimSATGraph Φ).Reachable root (.inr (j, s)) := by
    intro j s
    have h1 : (mdimSATGraph Φ).Reachable root (.inr (j, 1)) := by
      by_cases hj : j = j₀
      · subst hj; exact Reachable.refl _
      · exact Adj.reachable (by simp [root, mdimSATGraph_adj, mdimSATAdjBool, Ne.symm hj])
    have h01 : (mdimSATGraph Φ).Adj (.inr (j, 1)) (.inr (j, 0)) := by simp [mdimYAdj]
    have h13 : (mdimSATGraph Φ).Adj (.inr (j, 1)) (.inr (j, 3)) := by simp [mdimYAdj]
    have h14 : (mdimSATGraph Φ).Adj (.inr (j, 1)) (.inr (j, 4)) := by simp [mdimYAdj]
    have h02 : (mdimSATGraph Φ).Adj (.inr (j, 0)) (.inr (j, 2)) := by simp [mdimYAdj]
    have h25 : (mdimSATGraph Φ).Adj (.inr (j, 2)) (.inr (j, 5)) := by simp [mdimYAdj]
    fin_cases s
    · exact h1.trans h01.reachable
    · exact h1
    · exact h1.trans (h01.reachable.trans h02.reachable)
    · exact h1.trans h13.reachable
    · exact h1.trans h14.reachable
    · exact h1.trans (h01.reachable.trans (h02.reachable.trans h25.reachable))
  have hX : ∀ (i : Fin Φ.numVars) (r : Fin 6),
      (mdimSATGraph Φ).Reachable root (.inl (i, r)) := by
    intro i r
    have hT0 : (mdimSATGraph Φ).Reachable root (.inl (i, 0)) := by
      by_cases hp : mdimClauseHasLit Φ j₀ i true = true
      · exact (hY j₀ 0).trans (Adj.reachable
          (by simp [mdimSATGraph_adj, mdimSATAdjBool, mdimCrossAdj, hp]))
      · have hadj : (mdimSATGraph Φ).Adj (.inr (j₀, 1)) (.inl (i, 0)) := by
          by_cases hn : mdimClauseHasLit Φ j₀ i false = true <;>
            simp [mdimSATGraph_adj, mdimSATAdjBool, mdimCrossAdj, hp, hn]
        exact hadj.reachable
    have h04 : (mdimSATGraph Φ).Adj (.inl (i, 0)) (.inl (i, 4)) := by simp [mdimXAdj]
    have h42 : (mdimSATGraph Φ).Adj (.inl (i, 4)) (.inl (i, 2)) := by simp [mdimXAdj]
    have h45 : (mdimSATGraph Φ).Adj (.inl (i, 4)) (.inl (i, 5)) := by simp [mdimXAdj]
    have h53 : (mdimSATGraph Φ).Adj (.inl (i, 5)) (.inl (i, 3)) := by simp [mdimXAdj]
    have h51 : (mdimSATGraph Φ).Adj (.inl (i, 5)) (.inl (i, 1)) := by simp [mdimXAdj]
    fin_cases r
    · exact hT0
    · exact hT0.trans (h04.reachable.trans (h45.reachable.trans h51.reachable))
    · exact hT0.trans (h04.reachable.trans h42.reachable)
    · exact hT0.trans (h04.reachable.trans (h45.reachable.trans h53.reachable))
    · exact hT0.trans h04.reachable
    · exact hT0.trans (h04.reachable.trans h45.reachable)
  let _ : Nonempty (MDimGadgetVert Φ.numVars Φ.clauses.length) := ⟨root⟩
  refine ⟨fun u v ↦ ?_⟩
  have hu : (mdimSATGraph Φ).Reachable root u := by
    rcases u with ⟨i, r⟩ | ⟨j, s⟩
    · exact hX i r
    · exact hY j s
  have hv : (mdimSATGraph Φ).Reachable root v := by
    rcases v with ⟨i, r⟩ | ⟨j, s⟩
    · exact hX i r
    · exact hY j s
  exact hu.symm.trans hv

/-- Whenever `1 ≤ Φ.clauses.length`, `SimpleGraph.mdimSATFinGraph Φ` is connected. -/
theorem connected_mdimSATFinGraph {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) : (mdimSATFinGraph Φ).Connected :=
  (mdimSATGraphIso Φ).connected_iff.mp (connected_mdimSATGraph hm)

private def fC5 (Φ : Computability.ThreeSATInstance) (j : Fin Φ.clauses.length) :
    MDimGadgetVert Φ.numVars Φ.clauses.length → ℕ
  | .inr (k, s) => if k = j then vec6 2 1 3 2 0 4 s else 2 + yDist1 s
  | .inl (i, r) =>
      let dT := if mdimClauseHasLit Φ j i false || !mdimClauseHasLit Φ j i true then 2 else 3
      let dF := if mdimClauseHasLit Φ j i true then 2 else 3
      min (dT + xDist0 r) (dF + xDist1 r)

private lemma fC5_lip (Φ : Computability.ThreeSATInstance) (j : Fin Φ.clauses.length)
    {u v : MDimGadgetVert Φ.numVars Φ.clauses.length}
    (hadj : (mdimSATGraph Φ).Adj u v) : fC5 Φ j v ≤ fC5 Φ j u + 1 := by
  rcases u with ⟨i₁, r₁⟩ | ⟨k₁, s₁⟩ <;> rcases v with ⟨i₂, r₂⟩ | ⟨k₂, s₂⟩
  · simp only [mdimSATGraph_adj, mdimSATAdjBool, Bool.and_eq_true, beq_iff_eq] at hadj
    rcases hadj with ⟨rfl, hx⟩
    simp only [fC5]
    exact xDist_portal_lip (by split_ifs <;> omega) hx
  · simp only [mdimSATGraph_adj, mdimSATAdjBool, mdimCrossAdj] at hadj
    simp only [fC5]
    by_cases hk : k₂ = j
    · subst hk
      fin_cases r₁ <;> fin_cases s₂ <;>
        cases hp : mdimClauseHasLit Φ k₂ i₁ true <;>
        cases hn : mdimClauseHasLit Φ k₂ i₁ false <;>
        simp [hp, hn, xDist0, xDist1] at hadj ⊢
    · simp only [hk, ↓reduceIte]
      fin_cases r₁ <;> fin_cases s₂ <;>
        cases hp : mdimClauseHasLit Φ k₂ i₁ true <;>
        cases hn : mdimClauseHasLit Φ k₂ i₁ false <;>
        simp [hp, hn, xDist0, xDist1, yDist1] at hadj ⊢ <;>
        split_ifs <;> omega
  · simp only [mdimSATGraph_adj, mdimSATAdjBool, mdimCrossAdj] at hadj
    simp only [fC5]
    by_cases hk : k₁ = j
    · subst hk
      fin_cases r₂ <;> fin_cases s₁ <;>
        cases hp : mdimClauseHasLit Φ k₁ i₂ true <;>
        cases hn : mdimClauseHasLit Φ k₁ i₂ false <;>
        simp [hp, hn, xDist0, xDist1] at hadj ⊢
    · simp only [hk, ↓reduceIte]
      fin_cases r₂ <;> fin_cases s₁ <;>
        cases hp : mdimClauseHasLit Φ k₁ i₂ true <;>
        cases hn : mdimClauseHasLit Φ k₁ i₂ false <;>
        simp [hp, hn, xDist0, xDist1, yDist1] at hadj ⊢ <;>
        split_ifs <;> omega
  · simp only [fC5]
    by_cases hk12 : k₁ = k₂
    · subst hk12
      rw [mdimSATGraph_adj_inr_same] at hadj
      split_ifs <;> (fin_cases s₁ <;> fin_cases s₂ <;> simp [mdimYAdj, yDist1] at hadj ⊢)
    · rw [mdimSATGraph_adj_inr_ne Φ hk12] at hadj
      rcases hadj with ⟨rfl, rfl⟩
      split_ifs <;> simp [yDist1]

private lemma dist_c5_clause_verts {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) (k j : Fin Φ.clauses.length) :
    (mdimSATGraph Φ).dist (.inr (k, 4)) (.inr (j, 1)) = (if j = k then 1 else 2) ∧
    (if j = k then 2 else 3) ≤ (mdimSATGraph Φ).dist (.inr (k, 4)) (.inr (j, 0)) ∧
    (if j = k then 2 else 3) ≤ (mdimSATGraph Φ).dist (.inr (k, 4)) (.inr (j, 3)) := by
  have hconn := connected_mdimSATGraph hm
  have hlb1 := le_dist_of_lipschitz (f := fC5 Φ k) (by simp [fC5])
    (fun h ↦ fC5_lip Φ k h) (hconn (.inr (k, 4)) (.inr (j, 1)))
  have hlb0 := le_dist_of_lipschitz (f := fC5 Φ k) (by simp [fC5])
    (fun h ↦ fC5_lip Φ k h) (hconn (.inr (k, 4)) (.inr (j, 0)))
  have hlb3 := le_dist_of_lipschitz (f := fC5 Φ k) (by simp [fC5])
    (fun h ↦ fC5_lip Φ k h) (hconn (.inr (k, 4)) (.inr (j, 3)))
  have h41 : (mdimSATGraph Φ).Adj (.inr (k, 4)) (.inr (k, 1)) := by simp [mdimYAdj]
  by_cases hjk : j = k
  · subst hjk
    have hlb0' : 2 ≤ (mdimSATGraph Φ).dist (.inr (j, 4)) (.inr (j, 0)) := by simpa [fC5] using hlb0
    have hlb3' : 2 ≤ (mdimSATGraph Φ).dist (.inr (j, 4)) (.inr (j, 3)) := by simpa [fC5] using hlb3
    simp only [↓reduceIte]
    exact ⟨dist_eq_one_iff_adj.mpr h41, hlb0', hlb3'⟩
  · simp only [fC5, hjk, ↓reduceIte] at hlb1 hlb0 hlb3 ⊢
    have h11 : (mdimSATGraph Φ).Adj (.inr (k, 1)) (.inr (j, 1)) := by
      simp [mdimSATGraph_adj, mdimSATAdjBool, Ne.symm hjk]
    have hub1 := (mdimSATGraph Φ).dist_le (Walk.cons h41 (Walk.cons h11 Walk.nil))
    have hlb1' : 2 ≤ (mdimSATGraph Φ).dist (.inr (k, 4)) (.inr (j, 1)) := by
      simpa [yDist1] using hlb1
    have hlb0' : 3 ≤ (mdimSATGraph Φ).dist (.inr (k, 4)) (.inr (j, 0)) := by
      simpa [yDist1] using hlb0
    have hlb3' : 3 ≤ (mdimSATGraph Φ).dist (.inr (k, 4)) (.inr (j, 3)) := by
      simpa [yDist1] using hlb3
    dsimp at hub1
    exact ⟨le_antisymm hub1 hlb1', hlb0', hlb3'⟩

private def fC6Coarse (n m : ℕ) (k : Fin m) : MDimGadgetVert n m → ℕ
  | .inr (j, s) => if j = k then vec6 2 3 1 2 4 0 s else 4
  | .inl (_, _) => 3

private lemma fC6Coarse_lip (Φ : Computability.ThreeSATInstance) (k : Fin Φ.clauses.length)
    {u v : MDimGadgetVert Φ.numVars Φ.clauses.length}
    (hadj : (mdimSATGraph Φ).Adj u v) :
    fC6Coarse Φ.numVars Φ.clauses.length k v ≤
      fC6Coarse Φ.numVars Φ.clauses.length k u + 1 := by
  rcases u with ⟨i₁, r₁⟩ | ⟨j₁, s₁⟩ <;> rcases v with ⟨i₂, r₂⟩ | ⟨j₂, s₂⟩
  · simp [fC6Coarse]
  · simp only [mdimSATGraph_adj, mdimSATAdjBool, mdimCrossAdj] at hadj
    simp only [fC6Coarse]
    by_cases hj : j₂ = k
    · subst hj
      fin_cases r₁ <;> fin_cases s₂ <;>
        cases hp : mdimClauseHasLit Φ j₂ i₁ true <;>
        cases hn : mdimClauseHasLit Φ j₂ i₁ false <;>
        simp [hp, hn] at hadj ⊢
    · simp [hj]
  · simp only [mdimSATGraph_adj, mdimSATAdjBool, mdimCrossAdj] at hadj
    simp only [fC6Coarse]
    by_cases hj : j₁ = k
    · subst hj
      fin_cases r₂ <;> fin_cases s₁ <;>
        cases hp : mdimClauseHasLit Φ j₁ i₂ true <;>
        cases hn : mdimClauseHasLit Φ j₁ i₂ false <;>
        simp [hp, hn] at hadj ⊢
    · simp [hj]
  · simp only [fC6Coarse]
    by_cases hj12 : j₁ = j₂
    · subst hj12
      rw [mdimSATGraph_adj_inr_same] at hadj
      split_ifs <;> (fin_cases s₁ <;> fin_cases s₂ <;> simp [mdimYAdj] at hadj ⊢)
    · rw [mdimSATGraph_adj_inr_ne Φ hj12] at hadj
      rcases hadj with ⟨rfl, rfl⟩
      split_ifs <;> simp

private lemma edgeDist_clause_leaves_eq_on_D1 {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) (k j : Fin Φ.clauses.length) :
    (mdimSATGraph Φ).edgeDist (.inr (k, 4)) s(.inr (j, 0), .inr (j, 1)) =
      (mdimSATGraph Φ).edgeDist (.inr (k, 4)) s(.inr (j, 1), .inr (j, 3)) ∧
    (mdimSATGraph Φ).edgeDist (.inr (k, 5)) s(.inr (j, 0), .inr (j, 1)) =
      (mdimSATGraph Φ).edgeDist (.inr (k, 5)) s(.inr (j, 1), .inr (j, 3)) := by
  have hconn := connected_mdimSATGraph hm
  obtain ⟨hd1, hlb0, hlb3⟩ := dist_c5_clause_verts hm k j
  refine ⟨by
    rw [edgeDist_mk, edgeDist_mk, hd1]
    by_cases hjk : j = k <;> simp only [hjk, ↓reduceIte] at hlb0 hlb3 ⊢ <;> omega, ?_⟩
  rw [edgeDist_mk, edgeDist_mk]
  have hc0 := le_dist_of_lipschitz (f := fC6Coarse _ _ k) (by simp [fC6Coarse])
    (fun h ↦ fC6Coarse_lip Φ k h) (hconn (.inr (k, 5)) (.inr (j, 0)))
  have hc1 := le_dist_of_lipschitz (f := fC6Coarse _ _ k) (by simp [fC6Coarse])
    (fun h ↦ fC6Coarse_lip Φ k h) (hconn (.inr (k, 5)) (.inr (j, 1)))
  have hc3 := le_dist_of_lipschitz (f := fC6Coarse _ _ k) (by simp [fC6Coarse])
    (fun h ↦ fC6Coarse_lip Φ k h) (hconn (.inr (k, 5)) (.inr (j, 3)))
  simp only [fC6Coarse] at hc0 hc1 hc3
  have h52 : (mdimSATGraph Φ).Adj (.inr (k, 5)) (.inr (k, 2)) := by simp [mdimYAdj]
  have h20 : (mdimSATGraph Φ).Adj (.inr (k, 2)) (.inr (k, 0)) := by simp [mdimYAdj]
  have h23 : (mdimSATGraph Φ).Adj (.inr (k, 2)) (.inr (k, 3)) := by simp [mdimYAdj]
  have h31 : (mdimSATGraph Φ).Adj (.inr (k, 3)) (.inr (k, 1)) := by simp [mdimYAdj]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte] at hc0 hc1 hc3
    have u0 := (mdimSATGraph Φ).dist_le (Walk.cons h52 (Walk.cons h20 Walk.nil))
    have u3 := (mdimSATGraph Φ).dist_le (Walk.cons h52 (Walk.cons h23 Walk.nil))
    dsimp at hc0 hc1 hc3 u0 u3
    omega
  · simp only [hjk, ↓reduceIte] at hc0 hc1 hc3
    have h11 : (mdimSATGraph Φ).Adj (.inr (k, 1)) (.inr (j, 1)) := by
      simp [mdimSATGraph_adj, mdimSATAdjBool, Ne.symm hjk]
    have u1 := (mdimSATGraph Φ).dist_le
      (Walk.cons h52 (Walk.cons h23 (Walk.cons h31 (Walk.cons h11 Walk.nil))))
    dsimp at u1
    omega

private lemma pos_lit_of_a_sep_D1 {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) (i : Fin Φ.numVars) (j : Fin Φ.clauses.length)
    (hsep : (mdimSATGraph Φ).edgeDist (.inl (i, 2)) s(.inr (j, 0), .inr (j, 1)) ≠
      (mdimSATGraph Φ).edgeDist (.inl (i, 2)) s(.inr (j, 1), .inr (j, 3))) :
    mdimClauseHasLit Φ j i true = true := by
  by_contra hnp
  have hp_false : mdimClauseHasLit Φ j i true = false := Bool.eq_false_iff.mpr hnp
  have hconn := connected_mdimSATGraph hm
  let f : MDimGadgetVert Φ.numVars Φ.clauses.length → ℕ
    | .inl (k, r) => if k = i then vec6 2 3 0 1 1 2 r else 3
    | .inr (_, _) => 3
  have hlip : ∀ {u v}, (mdimSATGraph Φ).Adj u v → f v ≤ f u + 1 := by
    intro u v hadj
    rcases u with ⟨k₁, r₁⟩ | ⟨m₁, s₁⟩ <;> rcases v with ⟨k₂, r₂⟩ | ⟨m₂, s₂⟩
    · simp only [mdimSATGraph_adj, mdimSATAdjBool, Bool.and_eq_true, beq_iff_eq] at hadj
      rcases hadj with ⟨rfl, hx⟩
      simp only [f]
      split_ifs <;> (fin_cases r₁ <;> fin_cases r₂ <;> simp [mdimXAdj] at hx ⊢)
    · simp only [mdimSATGraph_adj, mdimSATAdjBool, mdimCrossAdj] at hadj
      simp only [f]
      split_ifs with hki
      · fin_cases r₁ <;> fin_cases s₂ <;>
          cases hp : mdimClauseHasLit Φ m₂ k₁ true <;>
          cases hn : mdimClauseHasLit Φ m₂ k₁ false <;>
          simp [hp, hn] at hadj ⊢
      · omega
    · simp only [mdimSATGraph_adj, mdimSATAdjBool, mdimCrossAdj] at hadj
      simp only [f]
      split_ifs with hki
      · fin_cases r₂ <;> fin_cases s₁ <;>
          cases hp : mdimClauseHasLit Φ m₁ k₂ true <;>
          cases hn : mdimClauseHasLit Φ m₁ k₂ false <;>
          simp [hp, hn] at hadj ⊢
      · omega
    · simp [f]
  have lb0 := le_dist_of_lipschitz (f := f) (by simp [f]) hlip (hconn (.inl (i, 2)) (.inr (j, 0)))
  have lb1 := le_dist_of_lipschitz (f := f) (by simp [f]) hlip (hconn (.inl (i, 2)) (.inr (j, 1)))
  have lb3 := le_dist_of_lipschitz (f := f) (by simp [f]) hlip (hconn (.inl (i, 2)) (.inr (j, 3)))
  have h24 : (mdimSATGraph Φ).Adj (.inl (i, 2)) (.inl (i, 4)) := by simp [mdimXAdj]
  have h40 : (mdimSATGraph Φ).Adj (.inl (i, 4)) (.inl (i, 0)) := by simp [mdimXAdj]
  have h01 : (mdimSATGraph Φ).Adj (.inl (i, 0)) (.inr (j, 1)) := by
    cases hn : mdimClauseHasLit Φ j i false <;>
      simp [mdimSATGraph_adj, mdimSATAdjBool, mdimCrossAdj, hp_false, hn]
  have ub1 := (mdimSATGraph Φ).dist_le (Walk.cons h24 (Walk.cons h40 (Walk.cons h01 Walk.nil)))
  simp [f] at lb0 lb1 lb3 ub1
  apply hsep
  rw [edgeDist_mk, edgeDist_mk]
  omega

private lemma neg_lit_of_b_sep_D1 {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) (i : Fin Φ.numVars) (j : Fin Φ.clauses.length)
    (hsep : (mdimSATGraph Φ).edgeDist (.inl (i, 3)) s(.inr (j, 0), .inr (j, 1)) ≠
      (mdimSATGraph Φ).edgeDist (.inl (i, 3)) s(.inr (j, 1), .inr (j, 3))) :
    mdimClauseHasLit Φ j i false = true := by
  by_contra hnn
  have hn_false : mdimClauseHasLit Φ j i false = false := Bool.eq_false_iff.mpr hnn
  have hconn := connected_mdimSATGraph hm
  by_cases hp : mdimClauseHasLit Φ j i true = true
  · let f : MDimGadgetVert Φ.numVars Φ.clauses.length → ℕ
      | .inl (k, r) => if k = i then vec6 3 2 1 0 2 1 r else 3
      | .inr (_, _) => 3
    have hlip : ∀ {u v}, (mdimSATGraph Φ).Adj u v → f v ≤ f u + 1 := by
      intro u v hadj
      rcases u with ⟨k₁, r₁⟩ | ⟨m₁, s₁⟩ <;> rcases v with ⟨k₂, r₂⟩ | ⟨m₂, s₂⟩
      · simp only [mdimSATGraph_adj, mdimSATAdjBool, Bool.and_eq_true, beq_iff_eq] at hadj
        rcases hadj with ⟨rfl, hx⟩
        simp only [f]
        split_ifs <;> (fin_cases r₁ <;> fin_cases r₂ <;> simp [mdimXAdj] at hx ⊢)
      · simp only [mdimSATGraph_adj, mdimSATAdjBool, mdimCrossAdj] at hadj
        simp only [f]
        split_ifs <;> [ (fin_cases r₁ <;> fin_cases s₂ <;>
          cases hp' : mdimClauseHasLit Φ m₂ k₁ true <;>
          cases hn' : mdimClauseHasLit Φ m₂ k₁ false <;>
          simp [hp', hn'] at hadj ⊢) ; omega ]
      · simp only [mdimSATGraph_adj, mdimSATAdjBool, mdimCrossAdj] at hadj
        simp only [f]
        split_ifs <;> [ (fin_cases r₂ <;> fin_cases s₁ <;>
          cases hp' : mdimClauseHasLit Φ m₁ k₂ true <;>
          cases hn' : mdimClauseHasLit Φ m₁ k₂ false <;>
          simp [hp', hn'] at hadj ⊢) ; omega ]
      · simp [f]
    have lb0 := le_dist_of_lipschitz (f := f) (by simp [f]) hlip (hconn (.inl (i, 3)) (.inr (j, 0)))
    have lb1 := le_dist_of_lipschitz (f := f) (by simp [f]) hlip (hconn (.inl (i, 3)) (.inr (j, 1)))
    have lb3 := le_dist_of_lipschitz (f := f) (by simp [f]) hlip (hconn (.inl (i, 3)) (.inr (j, 3)))
    have h35 : (mdimSATGraph Φ).Adj (.inl (i, 3)) (.inl (i, 5)) := by simp [mdimXAdj]
    have h51 : (mdimSATGraph Φ).Adj (.inl (i, 5)) (.inl (i, 1)) := by simp [mdimXAdj]
    have h11 : (mdimSATGraph Φ).Adj (.inl (i, 1)) (.inr (j, 1)) := by
      simp [mdimSATGraph_adj, mdimSATAdjBool, mdimCrossAdj, hp]
    have ub1 := (mdimSATGraph Φ).dist_le (Walk.cons h35 (Walk.cons h51 (Walk.cons h11 Walk.nil)))
    simp [f] at lb0 lb1 lb3 ub1
    apply hsep; rw [edgeDist_mk, edgeDist_mk]; omega
  · have hp_false : mdimClauseHasLit Φ j i true = false := Bool.eq_false_iff.mpr hp
    let f : MDimGadgetVert Φ.numVars Φ.clauses.length → ℕ
      | .inl (k, r) => if k = i then vec6 3 2 1 0 2 1 r else 4
      | .inr (m₀, _) => if m₀ = j then 4 else 3
    have hlip : ∀ {u v}, (mdimSATGraph Φ).Adj u v → f v ≤ f u + 1 := by
      intro u v hadj
      rcases u with ⟨k₁, r₁⟩ | ⟨m₁, s₁⟩ <;> rcases v with ⟨k₂, r₂⟩ | ⟨m₂, s₂⟩
      · simp only [mdimSATGraph_adj, mdimSATAdjBool, Bool.and_eq_true, beq_iff_eq] at hadj
        rcases hadj with ⟨rfl, hx⟩
        simp only [f]
        split_ifs <;> (fin_cases r₁ <;> fin_cases r₂ <;> simp [mdimXAdj] at hx ⊢)
      · simp only [mdimSATGraph_adj, mdimSATAdjBool, mdimCrossAdj] at hadj
        simp only [f]
        by_cases hki : k₁ = i <;> by_cases hmj : m₂ = j
        · subst hki; subst hmj
          fin_cases r₁ <;> fin_cases s₂ <;>
            simp [hp_false, hn_false] at hadj ⊢
        · subst hki
          simp only [↓reduceIte, hmj]
          fin_cases r₁ <;> fin_cases s₂ <;>
            cases hp' : mdimClauseHasLit Φ m₂ k₁ true <;>
            cases hn' : mdimClauseHasLit Φ m₂ k₁ false <;>
            simp [hp', hn'] at hadj ⊢
        · simp [hki, hmj]
        · simp [hki, hmj]
      · simp only [mdimSATGraph_adj, mdimSATAdjBool, mdimCrossAdj] at hadj
        simp only [f]
        by_cases hki : k₂ = i <;> by_cases hmj : m₁ = j
        · subst hki; subst hmj
          fin_cases r₂ <;> fin_cases s₁ <;>
            simp [hp_false, hn_false] at hadj ⊢
        · subst hki
          simp only [↓reduceIte, hmj]
          fin_cases r₂ <;> fin_cases s₁ <;>
            cases hp' : mdimClauseHasLit Φ m₁ k₂ true <;>
            cases hn' : mdimClauseHasLit Φ m₁ k₂ false <;>
            simp [hp', hn'] at hadj ⊢
        · simp [hki, hmj]
        · simp [hki, hmj]
      · simp only [f]
        split_ifs <;> omega
    have lb0 := le_dist_of_lipschitz (f := f) (by simp [f]) hlip (hconn (.inl (i, 3)) (.inr (j, 0)))
    have lb1 := le_dist_of_lipschitz (f := f) (by simp [f]) hlip (hconn (.inl (i, 3)) (.inr (j, 1)))
    have lb3 := le_dist_of_lipschitz (f := f) (by simp [f]) hlip (hconn (.inl (i, 3)) (.inr (j, 3)))
    have h32 : (mdimSATGraph Φ).Adj (.inl (i, 3)) (.inl (i, 2)) := by simp [mdimXAdj]
    have h24 : (mdimSATGraph Φ).Adj (.inl (i, 2)) (.inl (i, 4)) := by simp [mdimXAdj]
    have h40 : (mdimSATGraph Φ).Adj (.inl (i, 4)) (.inl (i, 0)) := by simp [mdimXAdj]
    have h01 : (mdimSATGraph Φ).Adj (.inl (i, 0)) (.inr (j, 1)) := by
      simp [mdimSATGraph_adj, mdimSATAdjBool, mdimCrossAdj, hp_false, hn_false]
    have ub1 := (mdimSATGraph Φ).dist_le
      (Walk.cons h32 (Walk.cons h24 (Walk.cons h40 (Walk.cons h01 Walk.nil))))
    simp [f] at lb0 lb1 lb3 ub1
    apply hsep; rw [edgeDist_mk, edgeDist_mk]; omega

/-- **Unconditional Soundness of the 3-SAT Gadget**: whenever `1 ≤ Φ.clauses.length` and
`(mdimSATGraph Φ).mixedMetricDim ≤ 2 * Φ.clauses.length + Φ.numVars`, the 3-SAT instance `Φ`
is satisfiable. -/
theorem isSatisfiable_of_mixedMetricDim_mdimSATGraph_le {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length)
    (hdim : (mdimSATGraph Φ).mixedMetricDim ≤ 2 * Φ.clauses.length + Φ.numVars) :
    Φ.IsSatisfiable := by
  classical
  have hconn := connected_mdimSATGraph hm
  obtain ⟨S, hScard, hS⟩ := (mdimSATGraph Φ).exists_finset_card_eq_mixedMetricDim
  have hScard_le : S.card ≤ 2 * Φ.clauses.length + Φ.numVars := hScard.trans_le hdim
  let fVar (i : Fin Φ.numVars) : MDimGadgetVert Φ.numVars Φ.clauses.length :=
    if Sum.inl (i, 2) ∈ S then .inl (i, 2) else .inl (i, 3)
  have hfVar_mem : ∀ i, fVar i ∈ S := fun i ↦ by
    dsimp [fVar]
    split_ifs with h
    · exact h
    · rcases mem_truth_pair_of_isMixedMetricGenerator_mdimSATGraph hS i with h2 | h3
      · exact (h h2).elim
      · exact h3
  have hfVar_inj : Function.Injective fVar := fun i₁ i₂ heq ↦ by
    dsimp [fVar] at heq
    split_ifs at heq <;> injection heq with hp <;> exact (Prod.mk.inj hp).1
  let A : Finset (MDimGadgetVert Φ.numVars Φ.clauses.length) :=
    Finset.univ.map ⟨fVar, hfVar_inj⟩
  let B₁ : Finset (MDimGadgetVert Φ.numVars Φ.clauses.length) :=
    Finset.univ.map ⟨fun j ↦ .inr (j, 4), fun j₁ j₂ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1⟩
  let B₂ : Finset (MDimGadgetVert Φ.numVars Φ.clauses.length) :=
    Finset.univ.map ⟨fun j ↦ .inr (j, 5), fun j₁ j₂ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1⟩
  have hsub : A ∪ (B₁ ∪ B₂) ⊆ S := by
    intro x hx
    simp only [A, B₁, B₂, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact hfVar_mem i
    · exact (mem_clause_leaves_of_isMixedMetricGenerator_mdimSATGraph hS j).1
    · exact (mem_clause_leaves_of_isMixedMetricGenerator_mdimSATGraph hS j).2
  have hdB : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_left]
    rintro x hx₁ hx₂
    simp only [B₁, B₂, Finset.mem_map, Finset.mem_univ, true_and] at hx₁ hx₂
    obtain ⟨j₁, rfl⟩ := hx₁
    obtain ⟨j₂, h⟩ := hx₂
    exact absurd (Prod.mk.inj (Sum.inr.inj h)).2 (by decide)
  have hdA : Disjoint A (B₁ ∪ B₂) := by
    rw [Finset.disjoint_left]
    rintro x hxA hxB
    simp only [A, fVar, B₁, B₂, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hxA hxB
    obtain ⟨i, rfl⟩ := hxA
    split_ifs at hxB <;> rcases hxB with ⟨j, h⟩ | ⟨j, h⟩ <;> exact h.elim
  have hcard_eq : (A ∪ (B₁ ∪ B₂)).card = 2 * Φ.clauses.length + Φ.numVars := by
    rw [Finset.card_union_of_disjoint hdA, Finset.card_union_of_disjoint hdB]
    simp [A, B₁, B₂]; omega
  have hS_eq : S = A ∪ (B₁ ∪ B₂) :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  let τ : Fin Φ.numVars → Bool := fun i ↦ decide (Sum.inl (i, 2) ∈ S)
  refine ⟨τ, fun c hc ↦ ?_⟩
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
  let j : Fin Φ.clauses.length := ⟨idx, hidx⟩
  rw [satisfies_iff_exists_mdimClauseHasLit Φ j τ]
  let e₁ : (mdimSATGraph Φ).edgeSet := ⟨s(.inr (j, 0), .inr (j, 1)), by simp [mdimYAdj]⟩
  let e₂ : (mdimSATGraph Φ).edgeSet := ⟨s(.inr (j, 1), .inr (j, 3)), by simp [mdimYAdj]⟩
  have he_ne : (Sum.inr e₁ : MDimGadgetVert Φ.numVars Φ.clauses.length ⊕ _) ≠ .inr e₂ := by
    intro h
    have hs := congrArg Subtype.val (Sum.inr.inj h)
    simp only [e₁, e₂, Sym2.eq_iff, Sum.inr.injEq, Prod.mk.injEq, true_and] at hs
    rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
  obtain ⟨w, hwS, hdiff⟩ := (hconn.isMixedMetricGenerator_iff_dist _).mp hS he_ne
  simp only [elemDist_inr, e₁, e₂] at hdiff
  have hw_mem : w ∈ A ∪ (B₁ ∪ B₂) := hS_eq ▸ Finset.mem_coe.mp hwS
  simp only [A, B₁, B₂, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk] at hw_mem
  rcases hw_mem with ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · dsimp only [fVar] at hdiff
    by_cases ha : Sum.inl (i, 2) ∈ S
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ha)] at hdiff
      exact ⟨i, true, pos_lit_of_a_sep_D1 hm i j hdiff, decide_eq_true ha⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ha)] at hdiff
      exact ⟨i, false, neg_lit_of_b_sep_D1 hm i j hdiff, decide_eq_false ha⟩
  · exact (hdiff (edgeDist_clause_leaves_eq_on_D1 hm k j).1).elim
  · exact (hdiff (edgeDist_clause_leaves_eq_on_D1 hm k j).2).elim

end ConnectedAndSoundness

end SimpleGraph
