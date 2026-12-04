module

public import PaperLib.Combinatorics.Young.SkewExcited
public import Mathlib.Logic.Relation
public import TauCeti.Combinatorics.Young.OfRowLens

/-!
# Excited Diagrams of Skew Shapes

Excited diagrams of a skew shape $\lambda / \mu$ are subsets of the cell set of $\lambda$
obtained from the inner diagram $\mu$ by a finite sequence of elementary **excited moves**
$(i, j) \mapsto (i + 1, j + 1)$, permitted whenever $(i, j)$ belongs to the current diagram while
$(i + 1, j)$, $(i, j + 1)$, and $(i + 1, j + 1)$ do not. Introduced by Ikeda–Naruse and
Kreiniman–Lakshmibai in the study of equivariant Schubert calculus and flag varieties, excited
diagrams index the terms in the Naruse hook-length formula for skew shapes.

This module extends the canonical finite collection `PaperLib.YoungDiagram.excitedDiagrams` from
`PaperLib.Combinatorics.Young.SkewExcited` with ambient-free elementary excited moves,
excitability predicates, single-step and reflexive-transitive excitation relations, invariants,
and finite closure principles:

1. **Elementary excited moves and excitability**: `YoungDiagram.excitedMove` replaces a cell
   $c = (i, j)$ by $(i + 1, j + 1)$, and `YoungDiagram.CanExcite` characterizes when $c$ is
   eligible to move, equipped with a constructive `DecidablePred` instance.
2. **Excitation steps, reflexive-transitive closure, and invariants**: `YoungDiagram.IsExcitedStep`
   and `YoungDiagram.IsExcitation` preserve cell cardinality (`IsExcitation.card_eq`), increment
   row and column coordinate sums by $1$ per step (`IsExcitedStep.sum_fst_eq`,
   `IsExcitedStep.sum_snd_eq`, `IsExcitation.sum_fst_le`, `IsExcitation.eq_of_sum_fst_eq`),
   satisfy bidirectional componentwise domination (`IsExcitation.exists_le_of_mem`,
   `IsExcitation.exists_ge_of_mem`), and preserve containment inside any outer Young diagram
   (`IsExcitation.subset_of_subset`).
3. **Unconditional membership and closure for `PaperLib.YoungDiagram.excitedDiagrams`**: connects
   the canonical `PaperLib.YoungDiagram.excitedDiagrams` of
   `PaperLib.Combinatorics.Young.SkewExcited` to ambient-free excitations
   (`YoungDiagram.mem_excitedDiagrams`), establishes emptiness when $\mu \not\le \lambda$
   (`YoungDiagram.excitedDiagrams_eq_empty_of_not_le`), and proves the finite closure principle
   `YoungDiagram.excitedDiagrams_subset_of_closed`.
4. **Concrete benchmark witnesses**: explicit positive excited move, blocked move, non-containment
   emptiness, and the exact $7$-element enumeration
   `YoungDiagram.excitedDiagrams_fourFourThree_threeOne` and
   `YoungDiagram.excitedDiagrams_fourFourThree_threeOne_card` for the skew shape
   $(4, 4, 3) / (3, 1)$.

## Main declarations

- `YoungDiagram.excitedMove`, `YoungDiagram.CanExcite`, `YoungDiagram.instDecidablePredCanExcite`,
  `YoungDiagram.IsExcitedStep`, `YoungDiagram.IsExcitation`: elementary excited move, decidable
  excitability predicate, single excited step, and reflexive-transitive excitation relation.
- `YoungDiagram.IsExcitedStep.card_eq`, `YoungDiagram.IsExcitation.card_eq`,
  `YoungDiagram.IsExcitedStep.sum_fst_eq`, `YoungDiagram.IsExcitedStep.sum_snd_eq`,
  `YoungDiagram.IsExcitation.sum_fst_le`, `YoungDiagram.IsExcitation.eq_of_sum_fst_eq`,
  `YoungDiagram.IsExcitation.exists_le_of_mem`, `YoungDiagram.IsExcitation.exists_ge_of_mem`,
  `YoungDiagram.IsExcitation.subset_of_subset`: cardinality, coordinate-sum, domination, and
  outer-diagram containment invariants.
- `YoungDiagram.mem_excitedDiagrams`, `YoungDiagram.excitedDiagrams_eq_empty_of_not_le`,
  `YoungDiagram.excitedDiagrams_subset_of_closed`: unconditional ambient-free membership,
  non-containment emptiness, and finite closure for `PaperLib.YoungDiagram.excitedDiagrams`.
- `YoungDiagram.isExcitedStep_fourFourThree_threeOne_witness`,
  `YoungDiagram.not_canExcite_witness`, `YoungDiagram.excitedDiagrams_not_le_witness`,
  `YoungDiagram.excitedDiagrams_fourFourThree_threeOne`,
  `YoungDiagram.excitedDiagrams_fourFourThree_threeOne_card`:
  concrete positive, negative, and $7$-element enumeration witnesses on $(4, 4, 3) / (3, 1)$.
-/

@[expose] public section

namespace YoungDiagram

open PaperLib.YoungDiagram

/-! ### Elementary excited moves and excitability -/

/-- Elementary excited move on a finite set of cells `D : Finset (ℕ × ℕ)` at cell `c`:
replaces `c` by `(c.1 + 1, c.2 + 1)`. -/
def excitedMove (c : ℕ × ℕ) (D : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  insert (c.1 + 1, c.2 + 1) (D.erase c)

/-- Definitional formula for `YoungDiagram.excitedMove`. -/
theorem excitedMove_def (c : ℕ × ℕ) (D : Finset (ℕ × ℕ)) :
    excitedMove c D = insert (c.1 + 1, c.2 + 1) (D.erase c) :=
  rfl

/-- Membership characterization for `YoungDiagram.excitedMove`. -/
@[simp, grind =]
theorem mem_excitedMove {c x : ℕ × ℕ} {D : Finset (ℕ × ℕ)} :
    x ∈ excitedMove c D ↔ x = (c.1 + 1, c.2 + 1) ∨ (x ∈ D ∧ x ≠ c) := by
  simp [excitedMove, and_comm]

/-- A cell `c` in `D` can undergo an elementary excited move (`YoungDiagram.CanExcite`) if `c ∈ D`
and none of `(c.1 + 1, c.2)`, `(c.1, c.2 + 1)`, and `(c.1 + 1, c.2 + 1)` belong to `D`. -/
def CanExcite (D : Finset (ℕ × ℕ)) (c : ℕ × ℕ) : Prop :=
  c ∈ D ∧ (c.1 + 1, c.2) ∉ D ∧ (c.1, c.2 + 1) ∉ D ∧ (c.1 + 1, c.2 + 1) ∉ D

/-- Defining characterization of `YoungDiagram.CanExcite`. -/
@[simp, grind =]
theorem canExcite_iff (D : Finset (ℕ × ℕ)) (c : ℕ × ℕ) :
    CanExcite D c ↔ c ∈ D ∧ (c.1 + 1, c.2) ∉ D ∧ (c.1, c.2 + 1) ∉ D ∧ (c.1 + 1, c.2 + 1) ∉ D :=
  Iff.rfl

/-- `YoungDiagram.CanExcite` is decidable for every finite cell set `D` and cell `c`. -/
instance instDecidablePredCanExcite (D : Finset (ℕ × ℕ)) : DecidablePred (CanExcite D) :=
  fun c ↦ inferInstanceAs
    (Decidable (c ∈ D ∧ (c.1 + 1, c.2) ∉ D ∧ (c.1, c.2 + 1) ∉ D ∧ (c.1 + 1, c.2 + 1) ∉ D))

theorem CanExcite.mem {D : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (hc : CanExcite D c) : c ∈ D :=
  hc.1

theorem CanExcite.notMem_fst {D : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (hc : CanExcite D c) :
    (c.1 + 1, c.2) ∉ D :=
  hc.2.1

theorem CanExcite.notMem_snd {D : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (hc : CanExcite D c) :
    (c.1, c.2 + 1) ∉ D :=
  hc.2.2.1

theorem CanExcite.notMem_diag {D : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (hc : CanExcite D c) :
    (c.1 + 1, c.2 + 1) ∉ D :=
  hc.2.2.2

theorem CanExcite.succ_notMem_erase {D : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (hc : CanExcite D c) :
    (c.1 + 1, c.2 + 1) ∉ D.erase c :=
  fun h ↦ hc.notMem_diag (Finset.mem_of_mem_erase h)

/-- An elementary excited move at an excitable cell preserves cardinality. -/
theorem CanExcite.card_excitedMove {D : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (hc : CanExcite D c) :
    (excitedMove c D).card = D.card := by
  rw [excitedMove_def, Finset.card_insert_of_notMem hc.succ_notMem_erase,
    Finset.card_erase_add_one hc.mem]

/-- An elementary excited move at an excitable cell increases the sum of row indices by `1`. -/
theorem CanExcite.sum_fst_excitedMove {D : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (hc : CanExcite D c) :
    ∑ x ∈ excitedMove c D, x.1 = (∑ x ∈ D, x.1) + 1 := by
  have hsum := Finset.add_sum_erase D Prod.fst hc.mem
  rw [excitedMove_def, Finset.sum_insert hc.succ_notMem_erase]
  dsimp only
  omega

/-- An elementary excited move at an excitable cell increases the sum of column indices by `1`. -/
theorem CanExcite.sum_snd_excitedMove {D : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (hc : CanExcite D c) :
    ∑ x ∈ excitedMove c D, x.2 = (∑ x ∈ D, x.2) + 1 := by
  have hsum := Finset.add_sum_erase D Prod.snd hc.mem
  rw [excitedMove_def, Finset.sum_insert hc.succ_notMem_erase]
  dsimp only
  omega

/-! ### Single excited steps and reflexive-transitive excitation -/

/-- Single excited step relation: `E` is obtained from `D` by a single valid excited move. -/
def IsExcitedStep (D E : Finset (ℕ × ℕ)) : Prop :=
  ∃ c, CanExcite D c ∧ E = excitedMove c D

/-- Defining characterization of `YoungDiagram.IsExcitedStep`. -/
@[simp, grind =]
theorem isExcitedStep_iff (D E : Finset (ℕ × ℕ)) :
    IsExcitedStep D E ↔ ∃ c, CanExcite D c ∧ E = excitedMove c D :=
  Iff.rfl

/-- Excitation relation: `E` is obtained from `D` by zero or more valid excited moves. -/
def IsExcitation (D E : Finset (ℕ × ℕ)) : Prop :=
  Relation.ReflTransGen IsExcitedStep D E

/-- Reflexivity of `YoungDiagram.IsExcitation`. -/
@[simp]
theorem isExcitation_refl (D : Finset (ℕ × ℕ)) : IsExcitation D D :=
  Relation.ReflTransGen.refl

/-- Transitivity of `YoungDiagram.IsExcitation`. -/
theorem IsExcitation.trans {D E F : Finset (ℕ × ℕ)}
    (h1 : IsExcitation D E) (h2 : IsExcitation E F) : IsExcitation D F :=
  Relation.ReflTransGen.trans h1 h2

/-- Every single excited step is an excitation. -/
theorem IsExcitedStep.isExcitation {D E : Finset (ℕ × ℕ)} (h : IsExcitedStep D E) :
    IsExcitation D E :=
  Relation.ReflTransGen.single h

/-- A single excited step preserves cardinality. -/
theorem IsExcitedStep.card_eq {D E : Finset (ℕ × ℕ)} (h : IsExcitedStep D E) :
    E.card = D.card := by
  rcases (isExcitedStep_iff D E).mp h with ⟨c, hc, rfl⟩
  exact hc.card_excitedMove

/-- Excitation preserves cardinality. -/
theorem IsExcitation.card_eq {D E : Finset (ℕ × ℕ)} (h : IsExcitation D E) :
    E.card = D.card := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact hbc.card_eq.trans ih

/-- A single excited step increases the sum of row indices by `1`. -/
theorem IsExcitedStep.sum_fst_eq {D E : Finset (ℕ × ℕ)} (h : IsExcitedStep D E) :
    ∑ c ∈ E, c.1 = (∑ c ∈ D, c.1) + 1 := by
  rcases (isExcitedStep_iff D E).mp h with ⟨c, hc, rfl⟩
  exact hc.sum_fst_excitedMove

/-- A single excited step increases the sum of column indices by `1`. -/
theorem IsExcitedStep.sum_snd_eq {D E : Finset (ℕ × ℕ)} (h : IsExcitedStep D E) :
    ∑ c ∈ E, c.2 = (∑ c ∈ D, c.2) + 1 := by
  rcases (isExcitedStep_iff D E).mp h with ⟨c, hc, rfl⟩
  exact hc.sum_snd_excitedMove

/-- Excitation weakly increases the sum of row indices. -/
theorem IsExcitation.sum_fst_le {D E : Finset (ℕ × ℕ)} (h : IsExcitation D E) :
    ∑ c ∈ D, c.1 ≤ ∑ c ∈ E, c.1 := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih =>
    have hstep := hbc.sum_fst_eq
    omega

/-- Excitation weakly increases the sum of column indices. -/
theorem IsExcitation.sum_snd_le {D E : Finset (ℕ × ℕ)} (h : IsExcitation D E) :
    ∑ c ∈ D, c.2 ≤ ∑ c ∈ E, c.2 := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih =>
    have hstep := hbc.sum_snd_eq
    omega

/-- An excitation that preserves the sum of row indices must be trivial (`D = E`). -/
theorem IsExcitation.eq_of_sum_fst_eq {D E : Finset (ℕ × ℕ)} (h : IsExcitation D E)
    (hsum : ∑ c ∈ D, c.1 = ∑ c ∈ E, c.1) : D = E := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨D', hstep, hrest⟩
  · rfl
  · have h1 := hstep.sum_fst_eq
    have h2 := IsExcitation.sum_fst_le hrest
    omega

/-- In a single excited step from `D` to `E`, every cell of `E` lies weakly down-and-right of
some cell of `D`. -/
theorem IsExcitedStep.exists_le_of_mem {D E : Finset (ℕ × ℕ)} (h : IsExcitedStep D E) :
    ∀ d ∈ E, ∃ c ∈ D, c.1 ≤ d.1 ∧ c.2 ≤ d.2 := by
  rcases (isExcitedStep_iff D E).mp h with ⟨c, hc, rfl⟩
  intro d hd
  rcases mem_excitedMove.mp hd with rfl | ⟨hdD, _⟩
  · exact ⟨c, hc.mem, Nat.le_succ c.1, Nat.le_succ c.2⟩
  · exact ⟨d, hdD, le_rfl, le_rfl⟩

/-- Every cell of an excitation `E` of `D` lies weakly down-and-right of some cell of `D`. -/
theorem IsExcitation.exists_le_of_mem {D E : Finset (ℕ × ℕ)} (h : IsExcitation D E) :
    ∀ d ∈ E, ∃ c ∈ D, c.1 ≤ d.1 ∧ c.2 ≤ d.2 := by
  induction h with
  | refl => intro d hd; exact ⟨d, hd, le_rfl, le_rfl⟩
  | tail _ hbc ih =>
    intro d hd
    obtain ⟨b, hb, hb1, hb2⟩ := hbc.exists_le_of_mem d hd
    obtain ⟨c, hc, hc1, hc2⟩ := ih b hb
    exact ⟨c, hc, hc1.trans hb1, hc2.trans hb2⟩

/-- In a single excited step from `D` to `E`, every cell of `D` lies weakly up-and-left of
some cell of `E`. -/
theorem IsExcitedStep.exists_ge_of_mem {D E : Finset (ℕ × ℕ)} (h : IsExcitedStep D E) :
    ∀ c ∈ D, ∃ d ∈ E, c.1 ≤ d.1 ∧ c.2 ≤ d.2 := by
  rcases (isExcitedStep_iff D E).mp h with ⟨x, _, rfl⟩
  intro c hc
  by_cases hcx : c = x
  · subst hcx
    exact ⟨(c.1 + 1, c.2 + 1), mem_excitedMove.mpr (.inl rfl),
      Nat.le_succ c.1, Nat.le_succ c.2⟩
  · exact ⟨c, mem_excitedMove.mpr (.inr ⟨hc, hcx⟩), le_rfl, le_rfl⟩

/-- Every cell of `D` lies weakly up-and-left of some cell of any excitation `E` of `D`. -/
theorem IsExcitation.exists_ge_of_mem {D E : Finset (ℕ × ℕ)} (h : IsExcitation D E) :
    ∀ c ∈ D, ∃ d ∈ E, c.1 ≤ d.1 ∧ c.2 ≤ d.2 := by
  induction h with
  | refl => intro c hc; exact ⟨c, hc, le_rfl, le_rfl⟩
  | tail _ hbc ih =>
    intro c hc
    obtain ⟨b, hb, hc1, hc2⟩ := ih c hc
    obtain ⟨d, hd, hb1, hb2⟩ := hbc.exists_ge_of_mem b hb
    exact ⟨d, hd, hc1.trans hb1, hc2.trans hb2⟩

/-- If the target of a single excited step lies inside a Young diagram `lam`, so does the
source. -/
theorem IsExcitedStep.subset_of_subset {D E : Finset (ℕ × ℕ)} {lam : YoungDiagram}
    (h : IsExcitedStep D E) (hE : E ⊆ lam.cells) : D ⊆ lam.cells := by
  rcases (isExcitedStep_iff D E).mp h with ⟨c, _, rfl⟩
  intro x hx
  by_cases hxc : x = c
  · subst hxc
    have hmem : (x.1 + 1, x.2 + 1) ∈ lam :=
      (mem_cells _).mp (hE (mem_excitedMove.mpr (.inl rfl)))
    exact (mem_cells _).mpr (lam.up_left_mem (Nat.le_succ x.1) (Nat.le_succ x.2) hmem)
  · exact hE (mem_excitedMove.mpr (.inr ⟨hx, hxc⟩))

/-- If an excitation `E` of `D` lies inside a Young diagram `lam`, then `D` itself lies inside
`lam`. -/
theorem IsExcitation.subset_of_subset {D E : Finset (ℕ × ℕ)} {lam : YoungDiagram}
    (h : IsExcitation D E) (hE : E ⊆ lam.cells) : D ⊆ lam.cells := by
  induction h with
  | refl => exact hE
  | tail _ hbc ih => exact ih (hbc.subset_of_subset hE)

/-- Induction principle along excitations staying inside a Young diagram `lam`: any finite family
`S` containing `D₀` and closed under valid excited moves remaining inside `lam.cells` contains
every excitation `E` of `D₀` with `E ⊆ lam.cells`. -/
theorem IsExcitation.mem_of_closed {D₀ E : Finset (ℕ × ℕ)} {lam : YoungDiagram}
    (h : IsExcitation D₀ E) (hE : E ⊆ lam.cells) (S : Finset (Finset (ℕ × ℕ)))
    (hinit : D₀ ∈ S)
    (hstep : ∀ D ∈ S, ∀ c ∈ D, CanExcite D c →
      excitedMove c D ⊆ lam.cells → excitedMove c D ∈ S) :
    E ∈ S := by
  induction h with
  | refl => exact hinit
  | tail _ hbc ih =>
    have hsub := hbc.subset_of_subset hE
    rcases (isExcitedStep_iff _ _).mp hbc with ⟨c, hc, rfl⟩
    exact hstep _ (ih hsub) c hc.mem hc hE

/-! ### Excited diagrams of a skew shape -/

private theorem isExcitation_of_isExcitedDiagram {μ lam : YoungDiagram} {E : Finset (ℕ × ℕ)}
    (h : IsExcitedDiagram μ lam E) : IsExcitation μ.cells E := by
  induction h with
  | refl => exact isExcitation_refl _
  | tail _ hstep ih =>
    rcases (excitedStep_def _ _ _).mp hstep with ⟨i, j, h1, h2, h3, h4, _, rfl⟩
    exact ih.trans (IsExcitedStep.isExcitation ⟨(i, j), ⟨h1, h2, h3, h4⟩, rfl⟩)

private theorem isExcitedDiagram_of_isExcitation_subset {μ lam : YoungDiagram}
    {E : Finset (ℕ × ℕ)} (h : IsExcitation μ.cells E) (hE : E ⊆ lam.cells) :
    IsExcitedDiagram μ lam E := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    have hsub := hstep.subset_of_subset hE
    rcases (isExcitedStep_iff _ _).mp hstep with ⟨⟨i, j⟩, hc, rfl⟩
    have hdest : (i + 1, j + 1) ∈ lam :=
      (mem_cells _).mp (hE (mem_excitedMove.mpr (.inl rfl)))
    exact (ih hsub).tail ⟨i, j, hc.mem, hc.notMem_fst, hc.notMem_snd, hc.notMem_diag, hdest, rfl⟩

/-- A finite set of cells `E` belongs to `excitedDiagrams μ lam` if and only if `E` is an
excitation of `μ.cells` and `E ⊆ lam.cells`. -/
theorem mem_excitedDiagrams {μ lam : YoungDiagram} {E : Finset (ℕ × ℕ)} :
    E ∈ excitedDiagrams μ lam ↔ IsExcitation μ.cells E ∧ E ⊆ lam.cells := by
  have hraw :
      E ∈ excitedDiagrams μ lam ↔ E ⊆ lam.cells ∧ IsExcitedDiagram μ lam E := by
    let _ := Classical.decPred (IsExcitedDiagram μ lam)
    change E ∈ lam.cells.powerset.filter (IsExcitedDiagram μ lam) ↔ _
    rw [Finset.mem_filter, Finset.mem_powerset]
  rw [hraw]
  constructor
  · rintro ⟨hsub, hE⟩
    exact ⟨isExcitation_of_isExcitedDiagram hE, hsub⟩
  · rintro ⟨hE, hsub⟩
    exact ⟨hsub, isExcitedDiagram_of_isExcitation_subset hE hsub⟩

/-- If `μ` is not contained in `lam`, then `excitedDiagrams μ lam` is empty. -/
theorem excitedDiagrams_eq_empty_of_not_le {μ lam : YoungDiagram} (h : ¬ μ ≤ lam) :
    excitedDiagrams μ lam = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro E hE
  rw [mem_excitedDiagrams] at hE
  apply h
  intro c hc
  obtain ⟨d, hd, h1, h2⟩ := hE.1.exists_ge_of_mem c hc
  exact lam.up_left_mem h1 h2 (hE.2 hd)

/-- Finite closure criterion for `excitedDiagrams μ lam`: any finite collection `S` containing
`μ.cells` and closed under valid excited moves remaining inside `lam.cells` contains
`excitedDiagrams μ lam`. -/
theorem excitedDiagrams_subset_of_closed {μ lam : YoungDiagram}
    (S : Finset (Finset (ℕ × ℕ))) (hinit : μ.cells ∈ S)
    (hstep : ∀ D ∈ S, ∀ c ∈ D, CanExcite D c →
      excitedMove c D ⊆ lam.cells → excitedMove c D ∈ S) :
    excitedDiagrams μ lam ⊆ S := by
  intro E hE
  rw [mem_excitedDiagrams] at hE
  exact hE.1.mem_of_closed hE.2 S hinit hstep

/-! ### Concrete benchmark witnesses -/

/-- Positive excited-step witness on the cell set of `(3, 1)`: cell `(0, 2)` excites to `(1, 3)`,
yielding `{(0, 0), (0, 1), (1, 0), (1, 3)}`. -/
theorem isExcitedStep_fourFourThree_threeOne_witness :
    IsExcitedStep
      ({(0, 0), (0, 1), (0, 2), (1, 0)} : Finset (ℕ × ℕ))
      ({(0, 0), (0, 1), (1, 0), (1, 3)} : Finset (ℕ × ℕ)) := by
  refine ⟨(0, 2), by decide, ?_⟩
  decide

/-- Blocked excited-move witness on the cell set of `(3, 1)`: cell `(0, 0)` cannot excite because
`(1, 0)` and `(0, 1)` are occupied. -/
theorem not_canExcite_witness :
    ¬ CanExcite ({(0, 0), (0, 1), (0, 2), (1, 0)} : Finset (ℕ × ℕ)) (0, 0) := by
  decide

/-- Non-containment emptiness witness: `(3, 2)` is not contained in `(4, 1)`, so
`excitedDiagrams (3, 2) (4, 1) = ∅`. -/
theorem excitedDiagrams_not_le_witness :
    excitedDiagrams
      (ofRowLensFin ![3, 2] (Fin.antitone_iff_succ_le.mpr (by decide)))
      (ofRowLensFin ![4, 1] (Fin.antitone_iff_succ_le.mpr (by decide))) = ∅ := by
  refine excitedDiagrams_eq_empty_of_not_le fun hle ↦ ?_
  have hmem : ((1, 1) : ℕ × ℕ) ∈
      ofRowLensFin ![3, 2] (Fin.antitone_iff_succ_le.mpr (by decide)) := by
    rw [mem_iff_lt_rowLen, rowLen_ofRowLensFin ![3, 2] _ ⟨1, by decide⟩]
    decide
  have hmem' := hle hmem
  rw [mem_iff_lt_rowLen, rowLen_ofRowLensFin ![4, 1] _ ⟨1, by decide⟩] at hmem'
  exact absurd hmem' (by decide)

/-- Explicit enumeration of the `7` excited diagrams of `(3, 1)` inside `(4, 4, 3)`. -/
theorem excitedDiagrams_fourFourThree_threeOne :
    excitedDiagrams
      (ofRowLensFin ![3, 1] (Fin.antitone_iff_succ_le.mpr (by decide)))
      (ofRowLensFin ![4, 4, 3] (Fin.antitone_iff_succ_le.mpr (by decide))) =
      ({ {(0, 0), (0, 1), (0, 2), (1, 0)},
         {(0, 0), (0, 1), (1, 0), (1, 3)},
         {(0, 0), (0, 1), (0, 2), (2, 1)},
         {(0, 0), (1, 0), (1, 2), (1, 3)},
         {(0, 0), (0, 1), (1, 3), (2, 1)},
         {(0, 0), (1, 2), (1, 3), (2, 1)},
         {(1, 1), (1, 2), (1, 3), (2, 1)} } : Finset (Finset (ℕ × ℕ))) := by
  let μ := ofRowLensFin ![3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  let lam := ofRowLensFin ![4, 4, 3] (Fin.antitone_iff_succ_le.mpr (by decide))
  let D₀ : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (0, 2), (1, 0)}
  let D₁ : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (1, 0), (1, 3)}
  let D₂ : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (0, 2), (2, 1)}
  let D₃ : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (1, 2), (1, 3)}
  let D₄ : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (1, 3), (2, 1)}
  let D₅ : Finset (ℕ × ℕ) := {(0, 0), (1, 2), (1, 3), (2, 1)}
  let D₆ : Finset (ℕ × ℕ) := {(1, 1), (1, 2), (1, 3), (2, 1)}
  let L : Finset (ℕ × ℕ) :=
    {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2)}
  let S : Finset (Finset (ℕ × ℕ)) := {D₀, D₁, D₂, D₃, D₄, D₅, D₆}
  have hμ : μ.cells = D₀ := by
    ext ⟨i, j⟩
    rw [mem_cells, mem_iff_lt_rowLen]
    rcases i with _ | _ | i
    · rw [rowLen_ofRowLensFin ![3, 1] _ ⟨0, by decide⟩]
      simp [D₀]
      omega
    · rw [rowLen_ofRowLensFin ![3, 1] _ ⟨1, by decide⟩]
      simp [D₀]
    · rw [rowLen_ofRowLensFin_eq_zero_of_le ![3, 1] _ (by omega)]
      simp [D₀]
  have hlam : lam.cells = L := by
    ext ⟨i, j⟩
    rw [mem_cells, mem_iff_lt_rowLen]
    rcases i with _ | _ | _ | i
    · rw [rowLen_ofRowLensFin ![4, 4, 3] _ ⟨0, by decide⟩]
      simp [L]
      omega
    · rw [rowLen_ofRowLensFin ![4, 4, 3] _ ⟨1, by decide⟩]
      simp [L]
      omega
    · rw [rowLen_ofRowLensFin ![4, 4, 3] _ ⟨2, by decide⟩]
      simp [L]
      omega
    · rw [rowLen_ofRowLensFin_eq_zero_of_le ![4, 4, 3] _ (by omega)]
      simp [L]
  have h01 : IsExcitation D₀ D₁ :=
    IsExcitedStep.isExcitation ⟨(0, 2), by decide, by decide⟩
  have h02 : IsExcitation D₀ D₂ :=
    IsExcitedStep.isExcitation ⟨(1, 0), by decide, by decide⟩
  have h03 : IsExcitation D₀ D₃ :=
    h01.trans (IsExcitedStep.isExcitation ⟨(0, 1), by decide, by decide⟩)
  have h04 : IsExcitation D₀ D₄ :=
    h01.trans (IsExcitedStep.isExcitation ⟨(1, 0), by decide, by decide⟩)
  have h05 : IsExcitation D₀ D₅ :=
    h03.trans (IsExcitedStep.isExcitation ⟨(1, 0), by decide, by decide⟩)
  have h06 : IsExcitation D₀ D₆ :=
    h05.trans (IsExcitedStep.isExcitation ⟨(0, 0), by decide, by decide⟩)
  refine Finset.Subset.antisymm (excitedDiagrams_subset_of_closed S ?_ ?_) ?_
  · rw [hμ]
    decide
  · intro D hD c hcD hcan hsub
    rw [hlam] at hsub
    revert D hD c hcD hcan hsub
    decide
  · intro E hE
    rw [mem_excitedDiagrams, hμ, hlam]
    rcases (by simpa [S] using hE :
        E = D₀ ∨ E = D₁ ∨ E = D₂ ∨ E = D₃ ∨ E = D₄ ∨ E = D₅ ∨ E = D₆) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨isExcitation_refl D₀, by decide⟩
    · exact ⟨h01, by decide⟩
    · exact ⟨h02, by decide⟩
    · exact ⟨h03, by decide⟩
    · exact ⟨h04, by decide⟩
    · exact ⟨h05, by decide⟩
    · exact ⟨h06, by decide⟩

/-- The skew shape `(4, 4, 3) / (3, 1)` has exactly `7` excited diagrams. -/
theorem excitedDiagrams_fourFourThree_threeOne_card :
    (excitedDiagrams
      (ofRowLensFin ![3, 1] (Fin.antitone_iff_succ_le.mpr (by decide)))
      (ofRowLensFin ![4, 4, 3] (Fin.antitone_iff_succ_le.mpr (by decide)))).card = 7 := by
  rw [excitedDiagrams_fourFourThree_threeOne]
  decide

end YoungDiagram
