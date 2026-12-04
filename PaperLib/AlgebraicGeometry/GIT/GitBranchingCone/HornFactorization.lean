/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.GIT.GitBranchingCone.LittlewoodRichardson

/-!
# Row Sub-Diagrams, Levi-Trace Horn Inequalities, and Block-Diagonal Face Factorization

Row sub-diagrams `PaperLib.YoungDiagram.rowSubdiagram` along subsets `I : Finset (Fin n)`, initial
Levi index sets `PaperLib.YoungDiagram.initialLeviFinset`, rectangular Horn complement index sets
`PaperLib.YoungDiagram.hornComplementFinset`, sub-diagram cardinality and complement identities, the
unconditional Levi-trace Horn inequality on `TauCeti.LRTableau`, and the constructive block-diagonal
bijection yielding exact Horn-face multiplicity factorization.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.YoungDiagram.rowSubdiagram`, `PaperLib.YoungDiagram.initialLeviFinset`,
  `PaperLib.YoungDiagram.hornComplementFinset`: row sub-diagrams along index subsets, initial
  Levi index sets, and rectangular Horn complement index sets.
- `PaperLib.AlgebraicGeometry.GIT.LRTableau.leviFaceTop`,
  `PaperLib.AlgebraicGeometry.GIT.LRTableau.leviFaceBot`,
  `PaperLib.AlgebraicGeometry.GIT.LRTableau.leviFaceGlue`,
  `PaperLib.AlgebraicGeometry.GIT.lrTableauLeviFaceEquiv`: top and bottom Levi-block restrictions,
  block-diagonal tableau gluing, and the canonical Horn-face equivalence.

## Main results

- `PaperLib.YoungDiagram.rowSubdiagram_def`, `PaperLib.YoungDiagram.rowLen_rowSubdiagram_of_lt`,
  `PaperLib.YoungDiagram.rowLen_rowSubdiagram_of_ge`,
  `PaperLib.YoungDiagram.colLen_zero_rowSubdiagram_le`, `PaperLib.YoungDiagram.card_rowSubdiagram`,
  `PaperLib.YoungDiagram.rowSubdiagram_mono`: basic API for row sub-diagrams.
- `PaperLib.YoungDiagram.initialLeviFinset_def`,
  `PaperLib.YoungDiagram.mem_initialLeviFinset_iff`,
  `PaperLib.YoungDiagram.card_initialLeviFinset`,
  `PaperLib.YoungDiagram.card_initialLeviFinset_compl`,
  `PaperLib.YoungDiagram.rowLen_rowSubdiagram_initialLeviFinset`,
  `PaperLib.YoungDiagram.rowLen_rowSubdiagram_initialLeviFinset_compl`,
  `PaperLib.YoungDiagram.rowLen_rowSubdiagram_initialLeviFinset_compl_eq`,
  `PaperLib.YoungDiagram.card_rowSubdiagram_initialLeviFinset`,
  `PaperLib.YoungDiagram.card_rowSubdiagram_initialLeviFinset_compl`: initial Levi index set row
  lengths and cardinalities.
- `PaperLib.YoungDiagram.hornComplementFinset_def`,
  `PaperLib.YoungDiagram.mem_hornComplementFinset_iff`,
  `PaperLib.YoungDiagram.mem_hornComplementFinset_compl_iff`,
  `PaperLib.YoungDiagram.card_rowSubdiagram_add_compl`,
  `PaperLib.YoungDiagram.rowSubdiagram_hornComplementFinset_compl`,
  `PaperLib.YoungDiagram.rowSubdiagram_hornComplementFinset`: rectangular Horn complement
  identities and sub-diagram complement relations.
- `PaperLib.AlgebraicGeometry.GIT.sum_range_rowLen_le_of_lrTableau`,
  `PaperLib.AlgebraicGeometry.GIT.sum_range_rowLen_le_of_natCard_lrTableau_ne_zero`: unconditional
  Levi-trace Horn inequalities.
- `PaperLib.AlgebraicGeometry.GIT.rowCount_eq_zero_of_leviFace_eq`,
  `PaperLib.AlgebraicGeometry.GIT.LRTableau.rowCount_leviFaceTop`,
  `PaperLib.AlgebraicGeometry.GIT.LRTableau.rowCount_leviFaceBot`,
  `PaperLib.AlgebraicGeometry.GIT.LRTableau.rowCount_leviFaceGlue`,
  `PaperLib.AlgebraicGeometry.GIT.rowCount_lrTableauLeviFaceEquiv_fst`,
  `PaperLib.AlgebraicGeometry.GIT.rowCount_lrTableauLeviFaceEquiv_snd`,
  `PaperLib.AlgebraicGeometry.GIT.rowCount_lrTableauLeviFaceEquiv_symm`,
  `PaperLib.AlgebraicGeometry.GIT.natCard_lrTableau_leviFace_eq_mul`: off-diagonal vanishing,
  row-count characterization, and exact Horn-face multiplicity factorization.
- `PaperLib.AlgebraicGeometry.GIT.exists_nontrivial_leviFace_factorization`,
  `PaperLib.AlgebraicGeometry.GIT.hook21_staircase321_strict_leviTrace`: positive `[Nontrivial]`
  Levi-face factorization and strict Levi-trace separation witnesses.

## References

- A. Horn, *Eigenvalues of sums of Hermitian matrices*, Pacific J. Math. **12** (1962), 225--241,
  `doi:10.2140/pjm.1962.12.225`.
- D. Mumford, J. Fogarty, and F. Kirwan, *Geometric Invariant Theory*, 3rd ed., Springer-Verlag,
  Berlin, 1994, `doi:10.1007/978-3-642-57916-5`.
- W. Fulton, *Young Tableaux*, London Math. Soc. Stud. Texts **35**, Cambridge Univ. Press,
  1997, `doi:10.1017/cbo9780511626241`.
- A. A. Klyachko, *Stable bundles, representation theory and Hermitian operators*, Selecta Math.
  (N.S.) **4** (1998), 419--445, `doi:10.1007/s000290050037`.
- A. Knutson, T. Tao, and C. Woodward, *The honeycomb model of $\mathrm{GL}_n(\mathbb{C})$ tensor
  products II: Puzzles determine facets of the Littlewood--Richardson cone*, J. Amer. Math. Soc.
  **17** (2004), no. 1, 19--48, `doi:10.1090/s0894-0347-03-00441-7` (published online 2003).
- P. Belkale, *Geometric proofs of Horn and saturation conjectures*, J. Algebraic Geom. **15**
  (2006), 133--173, `doi:10.1090/s1056-3911-05-00420-0` (published online 2005).
- N. Ressayre, *Geometric invariant theory and generalized eigenvalue problem II*, Ann. Inst.
  Fourier **61** (2011), 1467--1491, `doi:10.5802/aif.2647`.

## Tags

Young diagram, row sub-diagram, Horn inequalities, Levi face, Littlewood–Richardson tableau
-/

public section

namespace PaperLib

namespace YoungDiagram

open _root_.YoungDiagram

/-! ### Row Sub-Diagrams, Initial Levi Index Sets, and Rectangular Horn Complements -/

/-- The **row sub-diagram** `rowSubdiagram α I` indexed by `I : Finset (Fin n)`, keeping the row
lengths `α.rowLen i` for `i ∈ I` in strictly increasing order of `i` and zero rows beyond
`I.card`. -/
def rowSubdiagram (α : YoungDiagram) {n : ℕ} (I : Finset (Fin n)) : YoungDiagram :=
  ofRowLensFin (n := I.card) (fun p ↦ α.rowLen (I.orderEmbOfFin rfl p).1)
    fun _ _ h ↦ α.rowLen_anti _ _ (Fin.le_def.mp ((I.orderEmbOfFin rfl).monotone h))

/-- Definitional equation for `rowSubdiagram` via `YoungDiagram.ofRowLensFin`. -/
theorem rowSubdiagram_def (α : YoungDiagram) {n : ℕ} (I : Finset (Fin n)) :
    rowSubdiagram α I = ofRowLensFin (n := I.card)
      (fun p ↦ α.rowLen (I.orderEmbOfFin rfl p).1)
      (fun _ _ h ↦ α.rowLen_anti _ _ (Fin.le_def.mp ((I.orderEmbOfFin rfl).monotone h))) := by
  unfold rowSubdiagram; rfl

/-- For `p < I.card`, the `p`-th row length of `rowSubdiagram α I` is `α.rowLen i_p`, where `i_p`
is the `p`-th element of `I` in increasing order. -/
@[simp, grind =] theorem rowLen_rowSubdiagram_of_lt (α : YoungDiagram) {n : ℕ}
    (I : Finset (Fin n)) {p : ℕ} (hp : p < I.card) :
    (rowSubdiagram α I).rowLen p = α.rowLen (I.orderEmbOfFin rfl ⟨p, hp⟩).1 := by
  rw [rowSubdiagram_def]; exact rowLen_ofRowLensFin _ _ ⟨p, hp⟩

/-- For `I.card ≤ p`, the `p`-th row length of `rowSubdiagram α I` is `0`. -/
@[simp, grind =] theorem rowLen_rowSubdiagram_of_ge (α : YoungDiagram) {n : ℕ}
    (I : Finset (Fin n)) {p : ℕ} (hp : I.card ≤ p) :
    (rowSubdiagram α I).rowLen p = 0 := by
  rw [rowSubdiagram_def]; exact rowLen_ofRowLensFin_eq_zero_of_le _ _ hp

/-- The row sub-diagram `rowSubdiagram α I` has at most `I.card` nonempty rows. -/
theorem colLen_zero_rowSubdiagram_le (α : YoungDiagram) {n : ℕ} (I : Finset (Fin n)) :
    (rowSubdiagram α I).colLen 0 ≤ I.card := by
  rw [rowSubdiagram_def]; exact colLen_zero_ofRowLensFin_le _ _

/-- The cell count of `rowSubdiagram α I` equals `∑ i ∈ I, α.rowLen i.1`. -/
theorem card_rowSubdiagram (α : YoungDiagram) {n : ℕ} (I : Finset (Fin n)) :
    (rowSubdiagram α I).card = ∑ i ∈ I, α.rowLen i.1 := by
  rw [rowSubdiagram_def]
  refine (card_ofRowLensFin _ _).trans <| Finset.sum_bij (fun p _ ↦ I.orderEmbOfFin rfl p)
    (fun p _ ↦ Finset.orderEmbOfFin_mem I rfl p)
    (fun _ _ _ _ h ↦ (I.orderEmbOfFin rfl).injective h) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨p, hp⟩ : i ∈ Set.range (I.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hi
  exact ⟨p, Finset.mem_univ p, hp⟩

/-- Taking row sub-diagrams along `I` is monotone with respect to containment of Young diagrams. -/
theorem rowSubdiagram_mono {α γ : YoungDiagram} (h : α ≤ γ) {n : ℕ} (I : Finset (Fin n)) :
    rowSubdiagram α I ≤ rowSubdiagram γ I := by
  refine le_of_forall_rowLen_le fun p ↦ ?_
  by_cases hp : p < I.card
  · rw [rowLen_rowSubdiagram_of_lt _ _ hp, rowLen_rowSubdiagram_of_lt _ _ hp]
    exact rowLen_le_of_le h _
  · rw [rowLen_rowSubdiagram_of_ge _ _ (not_lt.mp hp),
      rowLen_rowSubdiagram_of_ge _ _ (not_lt.mp hp)]

/-- The **initial Levi index set** `{i : Fin n | i.1 < q}`. -/
def initialLeviFinset (n q : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.1 < q

/-- Definitional equation for `initialLeviFinset`. -/
theorem initialLeviFinset_def (n q : ℕ) :
    initialLeviFinset n q = Finset.univ.filter fun i : Fin n ↦ i.1 < q := by
  unfold initialLeviFinset; rfl

/-- Membership in `initialLeviFinset n q` is equivalent to `i.1 < q`. -/
@[simp, grind =] theorem mem_initialLeviFinset_iff {n q : ℕ} {i : Fin n} :
    i ∈ initialLeviFinset n q ↔ i.1 < q := by
  simp [initialLeviFinset_def]

/-- For `q ≤ n`, `initialLeviFinset n q` has cardinality `q`. -/
theorem card_initialLeviFinset {n q : ℕ} (hq : q ≤ n) :
    (initialLeviFinset n q).card = q := by
  have heq : initialLeviFinset n q = Finset.univ.map (Fin.castLEOrderEmb hq).toEmbedding := by
    ext i
    simp only [mem_initialLeviFinset_iff, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding, Fin.castLEOrderEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [heq, Finset.card_map, Finset.card_fin]

/-- For `q ≤ n`, the complement `(initialLeviFinset n q)ᶜ` has cardinality `n - q`. -/
theorem card_initialLeviFinset_compl {n q : ℕ} (hq : q ≤ n) :
    (initialLeviFinset n q)ᶜ.card = n - q := by
  rw [Finset.card_compl, Fintype.card_fin, card_initialLeviFinset hq]

private theorem orderEmbOfFin_initialLeviFinset_val {n q : ℕ} (hq : q ≤ n)
    (p : Fin (initialLeviFinset n q).card) :
    ((initialLeviFinset n q).orderEmbOfFin rfl p).1 = p.1 := by
  have hc := card_initialLeviFinset hq
  let f : Fin (initialLeviFinset n q).card → Fin n := fun x ↦ ⟨x.1, by omega⟩
  have huniq := Finset.orderEmbOfFin_unique (s := initialLeviFinset n q) (f := f) rfl
    (fun x ↦ by rw [mem_initialLeviFinset_iff]; dsimp only [f]; omega) (fun _ _ hab ↦ hab)
  exact (congrArg Fin.val (congrFun huniq p)).symm

private theorem orderEmbOfFin_initialLeviFinset_compl_val {n q : ℕ} (hq : q ≤ n)
    (p : Fin (initialLeviFinset n q)ᶜ.card) :
    ((initialLeviFinset n q)ᶜ.orderEmbOfFin rfl p).1 = q + p.1 := by
  have hc := card_initialLeviFinset_compl hq
  let f : Fin (initialLeviFinset n q)ᶜ.card → Fin n := fun x ↦ ⟨q + x.1, by omega⟩
  have huniq := Finset.orderEmbOfFin_unique (s := (initialLeviFinset n q)ᶜ) (f := f) rfl
    (fun x ↦ by rw [Finset.mem_compl, mem_initialLeviFinset_iff]; dsimp only [f]; omega)
    (fun a b hab ↦ show q + a.1 < q + b.1 from Nat.add_lt_add_left hab q)
  exact (congrArg Fin.val (congrFun huniq p)).symm

/-- For `q ≤ n`, the `p`-th row length of `rowSubdiagram α (initialLeviFinset n q)` is
`α.rowLen p` for `p < q` and `0` otherwise. -/
theorem rowLen_rowSubdiagram_initialLeviFinset (α : YoungDiagram) {n q : ℕ} (hq : q ≤ n) (p : ℕ) :
    (rowSubdiagram α (initialLeviFinset n q)).rowLen p = if p < q then α.rowLen p else 0 := by
  have hc := card_initialLeviFinset hq
  split_ifs with hp
  · have hp' : p < (initialLeviFinset n q).card := by omega
    rw [rowLen_rowSubdiagram_of_lt _ _ hp', orderEmbOfFin_initialLeviFinset_val hq ⟨p, hp'⟩]
  · exact rowLen_rowSubdiagram_of_ge _ _ (by omega)

/-- For `q ≤ n`, the `p`-th row length of `rowSubdiagram α (initialLeviFinset n q)ᶜ` is
`α.rowLen (q + p)` for `p < n - q` and `0` otherwise. -/
theorem rowLen_rowSubdiagram_initialLeviFinset_compl (α : YoungDiagram) {n q : ℕ} (hq : q ≤ n)
    (p : ℕ) :
    (rowSubdiagram α (initialLeviFinset n q)ᶜ).rowLen p =
      if p < n - q then α.rowLen (q + p) else 0 := by
  have hc := card_initialLeviFinset_compl hq
  split_ifs with hp
  · have hp' : p < (initialLeviFinset n q)ᶜ.card := by omega
    rw [rowLen_rowSubdiagram_of_lt _ _ hp', orderEmbOfFin_initialLeviFinset_compl_val hq ⟨p, hp'⟩]
  · exact rowLen_rowSubdiagram_of_ge _ _ (by omega)

/-- When `α.colLen 0 ≤ n` and `q ≤ n`, the `p`-th row length of
`rowSubdiagram α (initialLeviFinset n q)ᶜ` equals `α.rowLen (q + p)` for every `p : ℕ`. -/
theorem rowLen_rowSubdiagram_initialLeviFinset_compl_eq {α : YoungDiagram} {n q : ℕ}
    (hα : α.colLen 0 ≤ n) (hq : q ≤ n) (p : ℕ) :
    (rowSubdiagram α (initialLeviFinset n q)ᶜ).rowLen p = α.rowLen (q + p) := by
  rw [rowLen_rowSubdiagram_initialLeviFinset_compl α hq p]
  split_ifs with hp
  · rfl
  · exact (rowLen_eq_zero_of_colLen_le (hα.trans (by omega))).symm

/-- For `q ≤ n`, the cell count of `rowSubdiagram α (initialLeviFinset n q)` is
`∑ i ∈ Finset.range q, α.rowLen i`. -/
theorem card_rowSubdiagram_initialLeviFinset (α : YoungDiagram) {n q : ℕ} (hq : q ≤ n) :
    (rowSubdiagram α (initialLeviFinset n q)).card = ∑ i ∈ Finset.range q, α.rowLen i := by
  rw [card_eq_sum_range_rowLen _ ((colLen_zero_rowSubdiagram_le _ _).trans
    (card_initialLeviFinset hq).le)]
  exact Finset.sum_congr rfl fun p hp ↦ by
    rw [rowLen_rowSubdiagram_initialLeviFinset α hq p, ite_eq_left (Finset.mem_range.mp hp)]

/-- For `q ≤ n`, the cell count of `rowSubdiagram α (initialLeviFinset n q)ᶜ` is
`∑ p ∈ Finset.range (n - q), α.rowLen (q + p)`. -/
theorem card_rowSubdiagram_initialLeviFinset_compl (α : YoungDiagram) {n q : ℕ} (hq : q ≤ n) :
    (rowSubdiagram α (initialLeviFinset n q)ᶜ).card =
      ∑ p ∈ Finset.range (n - q), α.rowLen (q + p) := by
  rw [card_eq_sum_range_rowLen _ ((colLen_zero_rowSubdiagram_le _ _).trans
    (card_initialLeviFinset_compl hq).le)]
  exact Finset.sum_congr rfl fun p hp ↦ by
    rw [rowLen_rowSubdiagram_initialLeviFinset_compl α hq p, ite_eq_left (Finset.mem_range.mp hp)]

/-- The **rectangular Horn complement index set**
`\widetilde{I} = ({0, ..., e - 1} \ I) ∪ {e, ..., e + f - 1}` inside `Fin (e + f)`. -/
def hornComplementFinset (e f : ℕ) (I : Finset (Fin e)) : Finset (Fin (e + f)) :=
  Finset.univ.filter fun j : Fin (e + f) ↦ if h : j.1 < e then ⟨j.1, h⟩ ∉ I else True

/-- Definitional equation for `hornComplementFinset`. -/
theorem hornComplementFinset_def (e f : ℕ) (I : Finset (Fin e)) :
    hornComplementFinset e f I =
      Finset.univ.filter fun j : Fin (e + f) ↦ if h : j.1 < e then ⟨j.1, h⟩ ∉ I else True := by
  unfold hornComplementFinset; rfl

/-- Membership in `hornComplementFinset e f I`: every index `< e` belongs to `Iᶜ`, while all
indices `≥ e` belong unconditionally. -/
@[grind =] theorem mem_hornComplementFinset_iff {e f : ℕ} {I : Finset (Fin e)}
    {j : Fin (e + f)} :
    j ∈ hornComplementFinset e f I ↔ ∀ h : j.1 < e, ⟨j.1, h⟩ ∉ I := by
  rw [hornComplementFinset_def, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
  split_ifs with h
  · exact ⟨fun hnot _ ↦ hnot, fun hall ↦ hall h⟩
  · exact ⟨fun _ hlt ↦ (h hlt).elim, fun _ ↦ trivial⟩

/-- Membership in the complement `(hornComplementFinset e f I)ᶜ` is equivalent to lying below `e`
and belonging to `I`. -/
theorem mem_hornComplementFinset_compl_iff {e f : ℕ} {I : Finset (Fin e)} {j : Fin (e + f)} :
    j ∈ (hornComplementFinset e f I)ᶜ ↔ ∃ h : j.1 < e, ⟨j.1, h⟩ ∈ I := by
  rw [Finset.mem_compl, mem_hornComplementFinset_iff]; push Not; rfl

/-! ### Sub-Diagram Cardinality and Complement Identities -/

/-- For a Young diagram `α` with at most `n` rows and any `I : Finset (Fin n)`, the cell counts
of `rowSubdiagram α I` and `rowSubdiagram α Iᶜ` sum to `α.card`. -/
theorem card_rowSubdiagram_add_compl {α : YoungDiagram} {n : ℕ} (hα : α.colLen 0 ≤ n)
    (I : Finset (Fin n)) :
    (rowSubdiagram α I).card + (rowSubdiagram α Iᶜ).card = α.card := by
  rw [card_rowSubdiagram, card_rowSubdiagram, Finset.sum_add_sum_compl,
    Fin.sum_univ_eq_sum_range (fun i ↦ α.rowLen i), ← card_eq_sum_range_rowLen α hα]

private theorem card_hornComplementFinset_compl {e f : ℕ} (I : Finset (Fin e)) :
    (hornComplementFinset e f I)ᶜ.card = I.card := by
  have heq : (hornComplementFinset e f I)ᶜ = I.map (Fin.castAddOrderEmb f).toEmbedding := by
    ext j
    simp only [mem_hornComplementFinset_compl_iff, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Fin.castAddOrderEmb_apply]
    exact ⟨fun ⟨h, hI⟩ ↦ ⟨⟨j.1, h⟩, hI, Fin.ext rfl⟩, fun ⟨i, hI, hj⟩ ↦ ⟨hj ▸ i.2, by
      have : (⟨j.1, hj ▸ i.2⟩ : Fin e) = i := Fin.ext (congrArg Fin.val hj).symm
      rwa [this]⟩⟩
  rw [heq, Finset.card_map]

/-- For any Young diagram `α`, `f : ℕ`, and `I : Finset (Fin e)`, the row sub-diagram along
`(hornComplementFinset e f I)ᶜ` equals `rowSubdiagram α I`. -/
theorem rowSubdiagram_hornComplementFinset_compl (α : YoungDiagram) {e : ℕ} (f : ℕ)
    (I : Finset (Fin e)) :
    rowSubdiagram α (hornComplementFinset e f I)ᶜ = rowSubdiagram α I := by
  have hcard : (hornComplementFinset e f I)ᶜ.card = I.card := card_hornComplementFinset_compl I
  let g : Fin (hornComplementFinset e f I)ᶜ.card → Fin (e + f) := fun p ↦
    Fin.castAdd f (I.orderEmbOfFin rfl ⟨p.1, hcard ▸ p.2⟩)
  have huniq := Finset.orderEmbOfFin_unique (s := (hornComplementFinset e f I)ᶜ) (f := g) rfl
    (fun p ↦ (mem_hornComplementFinset_compl_iff).mpr
      ⟨(I.orderEmbOfFin rfl ⟨p.1, hcard ▸ p.2⟩).2, Finset.orderEmbOfFin_mem I rfl _⟩)
    (fun _ _ hab ↦ (I.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hab))
  refine rowLen_injective (funext fun p ↦ ?_)
  by_cases hp : p < I.card
  · have hp' : p < (hornComplementFinset e f I)ᶜ.card := by omega
    rw [rowLen_rowSubdiagram_of_lt _ _ hp', rowLen_rowSubdiagram_of_lt _ _ hp,
      (congrArg Fin.val (congrFun huniq ⟨p, hp'⟩)).symm]; rfl
  · rw [rowLen_rowSubdiagram_of_ge _ _ (by omega), rowLen_rowSubdiagram_of_ge _ _ (not_lt.mp hp)]

/-- For a Young diagram `α` with at most `e` rows, `f : ℕ`, and `I : Finset (Fin e)`, the row
sub-diagram along `hornComplementFinset e f I` equals `rowSubdiagram α Iᶜ`. -/
theorem rowSubdiagram_hornComplementFinset {α : YoungDiagram} {e : ℕ} (hα : α.colLen 0 ≤ e)
    (f : ℕ) (I : Finset (Fin e)) :
    rowSubdiagram α (hornComplementFinset e f I) = rowSubdiagram α Iᶜ := by
  have hcard : (hornComplementFinset e f I).card = Iᶜ.card + f := by
    have h1 := Finset.card_compl (hornComplementFinset e f I)
    have h2 := Finset.card_compl I
    have h3 := card_hornComplementFinset_compl (f := f) I
    rw [Fintype.card_fin] at h1 h2
    have := (Finset.card_le_univ I).trans_eq (Fintype.card_fin e)
    have := (Finset.card_le_univ (hornComplementFinset e f I)).trans_eq (Fintype.card_fin (e + f))
    omega
  let gFun : Fin (hornComplementFinset e f I).card → Fin (e + f) := fun p ↦
    if hp : p.1 < Iᶜ.card then Fin.castAdd f (Iᶜ.orderEmbOfFin rfl ⟨p.1, hp⟩)
    else ⟨e + (p.1 - Iᶜ.card), by omega⟩
  have huniq := Finset.orderEmbOfFin_unique (s := hornComplementFinset e f I) (f := gFun) rfl
    (fun p ↦ by
      rw [mem_hornComplementFinset_iff]; dsimp only [gFun]; split_ifs with hp
      · intro _; exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Iᶜ rfl ⟨p.1, hp⟩)
      · intro hlt; dsimp at hlt; omega)
    (fun a b hab ↦ by
      change (gFun a).1 < (gFun b).1; dsimp only [gFun]; split_ifs with ha hb hb
      · exact (Iᶜ.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hab)
      · have := (Iᶜ.orderEmbOfFin rfl ⟨a.1, ha⟩).2; dsimp; omega
      · have : a.1 < b.1 := hab; omega
      · dsimp; omega)
  refine rowLen_injective (funext fun p ↦ ?_)
  by_cases hp : p < Iᶜ.card
  · have hp' : p < (hornComplementFinset e f I).card := by omega
    rw [rowLen_rowSubdiagram_of_lt _ _ hp', rowLen_rowSubdiagram_of_lt _ _ hp,
      (congrArg Fin.val (congrFun huniq ⟨p, hp'⟩)).symm]
    dsimp only [gFun]; rw [dite_eq_left hp]; rfl
  · rw [rowLen_rowSubdiagram_of_ge _ _ (not_lt.mp hp)]
    by_cases hp' : p < (hornComplementFinset e f I).card
    · rw [rowLen_rowSubdiagram_of_lt _ _ hp', (congrArg Fin.val (congrFun huniq ⟨p, hp'⟩)).symm]
      dsimp only [gFun]; rw [dite_eq_right hp]
      exact rowLen_eq_zero_of_colLen_le (hα.trans (by dsimp; omega))
    · exact rowLen_rowSubdiagram_of_ge _ _ (not_lt.mp hp')

end YoungDiagram

namespace AlgebraicGeometry.GIT

open Finset
open TauCeti (LRTableau SkewSemistandardYoungTableau)
open TauCeti.SkewSemistandardYoungTableau
open scoped PaperLib.YoungDiagram

/-! ### Levi-Trace Horn Inequality -/

private theorem sum_range_rowCount_of_lt_q {α γ β : YoungDiagram} (T : LRTableau α γ β)
    {q i : ℕ} (hi : i < q) :
    ∑ k ∈ range q, T.1.rowCount i k = γ.rowLen i - α.rowLen i := by
  have hK := LRTableau.sum_rowCount_eq_sub T (le_max_right q (β.colLen 0)) i
  rw [sum_range_eq_min (q := q) (fun k hk ↦ LRTableau.rowCount_eq_zero_of_lt T (hi.trans_le hk)),
    min_eq_right (le_max_left q (β.colLen 0))] at hK
  exact hK

/-- **Levi-trace Horn inequality**: any Littlewood–Richardson tableau of shape `γ / α` and content
`β` satisfies `∑ i ∈ range q, γ.rowLen i ≤ ∑ i ∈ range q, α.rowLen i + ∑ k ∈ range q, β.rowLen k`
for every `q : ℕ`. -/
theorem sum_range_rowLen_le_of_lrTableau {α γ β : YoungDiagram} (T : LRTableau α γ β) (q : ℕ) :
    ∑ i ∈ range q, γ.rowLen i ≤
      ∑ i ∈ range q, α.rowLen i + ∑ k ∈ range q, β.rowLen k := by
  have hdiff : ∑ i ∈ range q, (γ.rowLen i - α.rowLen i) ≤ ∑ k ∈ range q, β.rowLen k :=
    calc ∑ i ∈ range q, (γ.rowLen i - α.rowLen i)
        = ∑ i ∈ range q, ∑ k ∈ range q, T.1.rowCount i k :=
          sum_congr rfl fun i hi ↦ (sum_range_rowCount_of_lt_q T (mem_range.mp hi)).symm
      _ = ∑ k ∈ range q, ∑ i ∈ range q, T.1.rowCount i k := sum_comm
      _ ≤ ∑ k ∈ range q, ∑ i ∈ range (max q (γ.colLen 0)), T.1.rowCount i k :=
          sum_le_sum fun _ _ ↦ sum_le_sum_of_subset (range_mono (le_max_left q (γ.colLen 0)))
      _ = ∑ k ∈ range q, β.rowLen k := sum_congr rfl fun k _ ↦ by
          rw [T.1.sum_range_rowCount_eq_content k (le_max_right q (γ.colLen 0)), congrFun T.2.1 k]
  rw [sum_range_tsub_of_le _ _ q (fun i _ ↦ _root_.YoungDiagram.rowLen_le_of_le T.1.le i)] at hdiff
  have hle : ∑ i ∈ range q, α.rowLen i ≤ ∑ i ∈ range q, γ.rowLen i :=
    sum_le_sum fun i _ ↦ _root_.YoungDiagram.rowLen_le_of_le T.1.le i
  omega

/-- **Levi-trace Horn inequality (multiplicity form)**: if `Nat.card (LRTableau α γ β) ≠ 0`, then
`∑ i ∈ range q, γ.rowLen i ≤ ∑ i ∈ range q, α.rowLen i + ∑ k ∈ range q, β.rowLen k` for every
`q : ℕ`. -/
theorem sum_range_rowLen_le_of_natCard_lrTableau_ne_zero {α γ β : YoungDiagram}
    (h : Nat.card (LRTableau α γ β) ≠ 0) (q : ℕ) :
    ∑ i ∈ range q, γ.rowLen i ≤
      ∑ i ∈ range q, α.rowLen i + ∑ k ∈ range q, β.rowLen k := by
  obtain ⟨T⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero h)).1
  exact sum_range_rowLen_le_of_lrTableau T q

/-! ### Block-Diagonal Horn-Face Bijection and Factorization -/

/-- On the initial Levi face `|γ_{I_q}| = |α_{I_q}| + |β_{I_q}|` (with `γ.colLen 0 ≤ n` and
`q ≤ n`), every Littlewood–Richardson tableau `T : LRTableau α γ β` has vanishing off-diagonal
lower-left block: `T.1.rowCount i k = 0` whenever `q ≤ i` and `k < q`. -/
theorem rowCount_eq_zero_of_leviFace_eq {α γ β : YoungDiagram} {n q : ℕ}
    (hγ : γ.colLen 0 ≤ n) (hq : q ≤ n)
    (hface : (YoungDiagram.rowSubdiagram γ (YoungDiagram.initialLeviFinset n q)).card =
      (YoungDiagram.rowSubdiagram α (YoungDiagram.initialLeviFinset n q)).card +
        (YoungDiagram.rowSubdiagram β (YoungDiagram.initialLeviFinset n q)).card)
    (T : LRTableau α γ β) {i k : ℕ} (hi : q ≤ i) (hk : k < q) :
    T.1.rowCount i k = 0 := by
  by_cases hin : n ≤ i
  · exact T.1.rowCount_eq_zero_of_colLen_le (hγ.trans hin) k
  · have hsum_eq : ∑ r ∈ range q, γ.rowLen r =
        ∑ r ∈ range q, α.rowLen r + ∑ l ∈ range q, β.rowLen l := by
      simpa only [YoungDiagram.card_rowSubdiagram_initialLeviFinset _ hq] using hface
    have hdiag : ∑ l ∈ range q, ∑ r ∈ range q, T.1.rowCount r l = ∑ l ∈ range q, β.rowLen l := by
      rw [sum_comm]
      calc ∑ r ∈ range q, ∑ l ∈ range q, T.1.rowCount r l
          = ∑ r ∈ range q, (γ.rowLen r - α.rowLen r) :=
            sum_congr rfl fun r hr ↦ sum_range_rowCount_of_lt_q T (mem_range.mp hr)
        _ = ∑ r ∈ range q, γ.rowLen r - ∑ r ∈ range q, α.rowLen r :=
            sum_range_tsub_of_le _ _ q (fun r _ ↦ _root_.YoungDiagram.rowLen_le_of_le T.1.le r)
        _ = ∑ l ∈ range q, β.rowLen l := by omega
    have hsplit : ∑ l ∈ range q, ∑ r ∈ range q, T.1.rowCount r l +
        ∑ l ∈ range q, ∑ p ∈ range (n - q), T.1.rowCount (q + p) l =
        ∑ l ∈ range q, β.rowLen l := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun l _ ↦ by
        rw [← sum_range_add, Nat.add_sub_of_le hq, T.1.sum_range_rowCount_eq_content l hγ,
          congrFun T.2.1 l]
    have hoff : ∑ l ∈ range q, ∑ p ∈ range (n - q), T.1.rowCount (q + p) l = 0 := by omega
    have hpi := sum_eq_zero_iff.mp (sum_eq_zero_iff.mp hoff k (mem_range.mpr hk))
      (i - q) (mem_range.mpr (by omega))
    rwa [Nat.add_sub_of_le hi] at hpi

namespace LRTableau

open PaperLib.YoungDiagram (rowSubdiagram initialLeviFinset
  rowLen_rowSubdiagram_initialLeviFinset rowLen_rowSubdiagram_initialLeviFinset_compl_eq
  colLen_zero_rowSubdiagram_le card_initialLeviFinset card_initialLeviFinset_compl
  rowSubdiagram_mono)

/-- Restrict a Littlewood–Richardson tableau on the initial Levi face to the top Levi block
`I_q = initialLeviFinset n q`. -/
def leviFaceTop {α γ β : YoungDiagram} {n q : ℕ}
    (hγ : γ.colLen 0 ≤ n) (hq : q ≤ n)
    (hface : (rowSubdiagram γ (initialLeviFinset n q)).card =
      (rowSubdiagram α (initialLeviFinset n q)).card +
        (rowSubdiagram β (initialLeviFinset n q)).card)
    (T : LRTableau α γ β) :
    LRTableau (rowSubdiagram α (initialLeviFinset n q))
      (rowSubdiagram γ (initialLeviFinset n q))
      (rowSubdiagram β (initialLeviFinset n q)) :=
  ofRowCountMatrix (rowSubdiagram_mono T.1.le _) q q
    ((colLen_zero_rowSubdiagram_le _ _).trans (card_initialLeviFinset hq).le)
    (fun i k ↦ if i < q ∧ k < q then T.1.rowCount i k else 0)
    (fun _ _ hl ↦ ite_eq_right fun h ↦ (not_lt.mpr hl) h.2)
    (fun i ↦ by
      rw [rowLen_rowSubdiagram_initialLeviFinset _ hq, rowLen_rowSubdiagram_initialLeviFinset _ hq]
      by_cases hi : i < q
      · rw [ite_eq_left hi, ite_eq_left hi,
          sum_congr rfl fun l hl ↦ ite_eq_left ⟨hi, mem_range.mp hl⟩,
          sum_range_rowCount_of_lt_q T hi]
      · rw [ite_eq_right hi, ite_eq_right hi, Nat.sub_self,
          sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hi h.1])
    (fun i x ↦ by
      by_cases hi : i + 1 < q
      · rw [rowLen_rowSubdiagram_initialLeviFinset _ hq,
          rowLen_rowSubdiagram_initialLeviFinset _ hq,
          ite_eq_left hi, ite_eq_left (by omega : i < q)]
        have hrow : ∀ j < q, ∀ l, (if j < q ∧ l < q then T.1.rowCount j l else 0) =
            T.1.rowCount j l := fun j hj l ↦ by
          by_cases hl : l < q
          · exact ite_eq_left ⟨hj, hl⟩
          · rw [ite_eq_right (fun h ↦ hl h.2), rowCount_eq_zero_of_lt T (by omega)]
        simp only [hrow (i + 1) hi, hrow i (by omega)]
        exact T.1.rowLen_add_sum_range_rowCount_succ_le i x
      · rw [rowLen_rowSubdiagram_initialLeviFinset _ hq (i + 1), ite_eq_right hi,
          sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hi h.1]; exact Nat.zero_le _)
    (fun k ↦ by
      rw [rowLen_rowSubdiagram_initialLeviFinset _ hq]
      by_cases hk : k < q
      · rw [ite_eq_left hk, sum_congr rfl fun r hr ↦ ite_eq_left ⟨mem_range.mp hr, hk⟩]
        calc ∑ r ∈ range q, T.1.rowCount r k
            = ∑ r ∈ range n, T.1.rowCount r k := by
              symm; rw [sum_range_eq_min (q := q)
                (fun r hr ↦ rowCount_eq_zero_of_leviFace_eq hγ hq hface T hr hk), min_eq_right hq]
          _ = β.rowLen k := by rw [T.1.sum_range_rowCount_eq_content k hγ, congrFun T.2.1 k]
      · rw [ite_eq_right hk, sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hk h.2])
    (fun k x ↦ by
      by_cases hk : k + 1 < q
      · have hcol : ∀ l < q, ∀ r, (if r < q ∧ l < q then T.1.rowCount r l else 0) =
            T.1.rowCount r l := fun l hl r ↦ by
          by_cases hr : r < q
          · exact ite_eq_left ⟨hr, hl⟩
          · rw [ite_eq_right (fun h ↦ hr h.1),
              rowCount_eq_zero_of_leviFace_eq hγ hq hface T (not_lt.mp hr) hl]
        simp only [hcol (k + 1) hk, hcol k (by omega)]
        exact T.1.isLatticeWord_readingWord_iff.mp T.2.2 k x
      · rw [sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hk h.2]; exact Nat.zero_le _)

/-- Row counts of `LRTableau.leviFaceTop`. -/
@[simp, grind =] theorem rowCount_leviFaceTop {α γ β : YoungDiagram} {n q : ℕ}
    (hγ : γ.colLen 0 ≤ n) (hq : q ≤ n)
    (hface : (rowSubdiagram γ (initialLeviFinset n q)).card =
      (rowSubdiagram α (initialLeviFinset n q)).card +
        (rowSubdiagram β (initialLeviFinset n q)).card)
    (T : LRTableau α γ β) (i k : ℕ) :
    (leviFaceTop hγ hq hface T).1.rowCount i k =
      if i < q ∧ k < q then T.1.rowCount i k else 0 := by
  unfold leviFaceTop
  exact rowCount_ofRowCountMatrix _ _ _ _ _ _ _ _ _ _ i k

/-- Restrict a Littlewood–Richardson tableau on the initial Levi face to the bottom Levi block
`(initialLeviFinset n q)ᶜ`. -/
def leviFaceBot {α γ β : YoungDiagram} {n q : ℕ}
    (hα : α.colLen 0 ≤ n) (hβ : β.colLen 0 ≤ n) (hγ : γ.colLen 0 ≤ n) (hq : q ≤ n)
    (hface : (rowSubdiagram γ (initialLeviFinset n q)).card =
      (rowSubdiagram α (initialLeviFinset n q)).card +
        (rowSubdiagram β (initialLeviFinset n q)).card)
    (T : LRTableau α γ β) :
    LRTableau (rowSubdiagram α (initialLeviFinset n q)ᶜ)
      (rowSubdiagram γ (initialLeviFinset n q)ᶜ)
      (rowSubdiagram β (initialLeviFinset n q)ᶜ) :=
  ofRowCountMatrix (rowSubdiagram_mono T.1.le _) (n - q) (n - q)
    ((colLen_zero_rowSubdiagram_le _ _).trans (card_initialLeviFinset_compl hq).le)
    (fun p l ↦ T.1.rowCount (q + p) (q + l))
    (fun _ _ hl ↦ rowCount_eq_zero_of_colLen_le_content T (hβ.trans (by omega)))
    (fun p ↦ by
      rw [rowLen_rowSubdiagram_initialLeviFinset_compl_eq hγ hq p,
        rowLen_rowSubdiagram_initialLeviFinset_compl_eq hα hq p]
      have htot := LRTableau.sum_rowCount_eq_sub T hβ (q + p)
      rw [← Nat.add_sub_of_le hq, sum_range_add,
        sum_eq_zero fun l hl ↦ rowCount_eq_zero_of_leviFace_eq hγ hq hface T
          (Nat.le_add_right q p) (mem_range.mp hl), zero_add] at htot
      exact htot)
    (fun p x ↦ by
      rw [rowLen_rowSubdiagram_initialLeviFinset_compl_eq hα hq (p + 1),
        rowLen_rowSubdiagram_initialLeviFinset_compl_eq hα hq p]
      have hcol := T.1.rowLen_add_sum_range_rowCount_succ_le (q + p) (q + x)
      have hshift : ∀ r y, ∑ l ∈ range (q + y), T.1.rowCount (q + r) l =
          ∑ l ∈ range y, T.1.rowCount (q + r) (q + l) := fun r y ↦ by
        rw [sum_range_add, sum_eq_zero fun l hl ↦ rowCount_eq_zero_of_leviFace_eq hγ hq hface T
          (Nat.le_add_right q r) (mem_range.mp hl), zero_add]
      rw [show q + x + 1 = q + (x + 1) by omega, show q + p + 1 = q + (p + 1) by omega,
        hshift (p + 1) (x + 1), hshift p x] at hcol
      exact hcol)
    (fun l ↦ by
      rw [rowLen_rowSubdiagram_initialLeviFinset_compl_eq hβ hq l]
      have hcon := T.1.sum_range_rowCount_eq_content (q + l) hγ
      rw [congrFun T.2.1 (q + l), ← Nat.add_sub_of_le hq, sum_range_add,
        sum_eq_zero fun r hr ↦ rowCount_eq_zero_of_lt T (by have := mem_range.mp hr; omega),
        zero_add] at hcon
      exact hcon)
    (fun l x ↦ by
      have hlat := T.1.isLatticeWord_readingWord_iff.mp T.2.2 (q + l) (q + x)
      have hshift : ∀ k y, ∑ r ∈ range (q + y), T.1.rowCount r (q + k) =
          ∑ r ∈ range y, T.1.rowCount (q + r) (q + k) := fun k y ↦ by
        rw [sum_range_add, sum_eq_zero fun r hr ↦ rowCount_eq_zero_of_lt T (by
          have := mem_range.mp hr; omega), zero_add]
      rw [show q + x + 1 = q + (x + 1) by omega, show q + l + 1 = q + (l + 1) by omega,
        hshift (l + 1) (x + 1), hshift l x] at hlat
      exact hlat)

/-- Row counts of `LRTableau.leviFaceBot`. -/
@[simp, grind =] theorem rowCount_leviFaceBot {α γ β : YoungDiagram} {n q : ℕ}
    (hα : α.colLen 0 ≤ n) (hβ : β.colLen 0 ≤ n) (hγ : γ.colLen 0 ≤ n) (hq : q ≤ n)
    (hface : (rowSubdiagram γ (initialLeviFinset n q)).card =
      (rowSubdiagram α (initialLeviFinset n q)).card +
        (rowSubdiagram β (initialLeviFinset n q)).card)
    (T : LRTableau α γ β) (p l : ℕ) :
    (leviFaceBot hα hβ hγ hq hface T).1.rowCount p l = T.1.rowCount (q + p) (q + l) := by
  unfold leviFaceBot
  exact rowCount_ofRowCountMatrix _ _ _ _ _ _ _ _ _ _ p l

/-- Block-diagonally glue a top Levi-block tableau and a bottom Levi-block tableau into a full
`LRTableau α γ β`. -/
def leviFaceGlue {α γ β : YoungDiagram} {n q : ℕ}
    (hα : α.colLen 0 ≤ n) (hβ : β.colLen 0 ≤ n) (hγ : γ.colLen 0 ≤ n) (hq : q ≤ n)
    (T₁ : LRTableau (rowSubdiagram α (initialLeviFinset n q))
      (rowSubdiagram γ (initialLeviFinset n q)) (rowSubdiagram β (initialLeviFinset n q)))
    (T₂ : LRTableau (rowSubdiagram α (initialLeviFinset n q)ᶜ)
      (rowSubdiagram γ (initialLeviFinset n q)ᶜ) (rowSubdiagram β (initialLeviFinset n q)ᶜ)) :
    LRTableau α γ β := by
  have hγ1 : (rowSubdiagram γ (initialLeviFinset n q)).colLen 0 ≤ q :=
    (colLen_zero_rowSubdiagram_le _ _).trans (card_initialLeviFinset hq).le
  have hβ1 : (rowSubdiagram β (initialLeviFinset n q)).colLen 0 ≤ q :=
    (colLen_zero_rowSubdiagram_le _ _).trans (card_initialLeviFinset hq).le
  have hγ2 : (rowSubdiagram γ (initialLeviFinset n q)ᶜ).colLen 0 ≤ n - q :=
    (colLen_zero_rowSubdiagram_le _ _).trans (card_initialLeviFinset_compl hq).le
  have hβ2 : (rowSubdiagram β (initialLeviFinset n q)ᶜ).colLen 0 ≤ n - q :=
    (colLen_zero_rowSubdiagram_le _ _).trans (card_initialLeviFinset_compl hq).le
  let m : ℕ → ℕ → ℕ := fun i k ↦
    if i < q ∧ k < q then T₁.1.rowCount i k
    else if q ≤ i ∧ q ≤ k then T₂.1.rowCount (i - q) (k - q) else 0
  have hm_off : ∀ i k, (i < q ∧ q ≤ k) ∨ (q ≤ i ∧ k < q) → m i k = 0 := fun i k h ↦ by
    dsimp only [m]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hm_ge_row : ∀ i ≥ q, ∀ y ≥ q, ∑ l ∈ range y, m i l =
      ∑ l ∈ range (y - q), T₂.1.rowCount (i - q) l := fun i hi y hy ↦ by
    calc ∑ l ∈ range y, m i l
        = ∑ l ∈ range (q + (y - q)), m i l := by rw [Nat.add_sub_of_le hy]
      _ = ∑ l ∈ range (y - q), T₂.1.rowCount (i - q) l := by
          rw [sum_range_add, sum_eq_zero (fun l hl ↦ hm_off i l (Or.inr ⟨hi, mem_range.mp hl⟩)),
            zero_add]
          exact sum_congr rfl fun l _ ↦ by
            dsimp only [m]
            rw [ite_eq_right (by omega), ite_eq_left ⟨hi, Nat.le_add_right q l⟩,
              Nat.add_sub_cancel_left]
  have hm_ge_col : ∀ k ≥ q, ∀ y ≥ q, ∑ r ∈ range y, m r k =
      ∑ r ∈ range (y - q), T₂.1.rowCount r (k - q) := fun k hk y hy ↦ by
    calc ∑ r ∈ range y, m r k
        = ∑ r ∈ range (q + (y - q)), m r k := by rw [Nat.add_sub_of_le hy]
      _ = ∑ r ∈ range (y - q), T₂.1.rowCount r (k - q) := by
          rw [sum_range_add, sum_eq_zero (fun r hr ↦ hm_off r k (Or.inl ⟨mem_range.mp hr, hk⟩)),
            zero_add]
          exact sum_congr rfl fun r _ ↦ by
            dsimp only [m]
            rw [ite_eq_right (by omega), ite_eq_left ⟨Nat.le_add_right q r, hk⟩,
              Nat.add_sub_cancel_left]
  have hle : α ≤ γ := _root_.YoungDiagram.le_of_forall_rowLen_le fun i ↦ by
    by_cases hi : i < q
    · have h := _root_.YoungDiagram.rowLen_le_of_le T₁.1.le i
      rwa [rowLen_rowSubdiagram_initialLeviFinset _ hq, ite_eq_left hi,
        rowLen_rowSubdiagram_initialLeviFinset _ hq, ite_eq_left hi] at h
    · have h := _root_.YoungDiagram.rowLen_le_of_le T₂.1.le (i - q)
      rwa [rowLen_rowSubdiagram_initialLeviFinset_compl_eq hα hq,
        rowLen_rowSubdiagram_initialLeviFinset_compl_eq hγ hq,
        Nat.add_sub_of_le (not_lt.mp hi)] at h
  have hzero : ∀ i l, n ≤ l → m i l = 0 := fun i l hl ↦ by
    dsimp only [m]; rw [ite_eq_right (by omega)]
    split_ifs with h
    · exact rowCount_eq_zero_of_colLen_le_content T₂ (hβ2.trans (by omega))
    · rfl
  have hsum : ∀ i, ∑ l ∈ range n, m i l = γ.rowLen i - α.rowLen i := fun i ↦ by
    by_cases hi : i < q
    · rw [← Nat.add_sub_of_le hq, sum_range_add,
        sum_eq_zero (fun l _ ↦ hm_off i (q + l) (Or.inl ⟨hi, Nat.le_add_right q l⟩)), add_zero,
        sum_congr rfl (fun l hl ↦ ite_eq_left ⟨hi, mem_range.mp hl⟩),
        LRTableau.sum_rowCount_eq_sub T₁ hβ1 i,
        rowLen_rowSubdiagram_initialLeviFinset _ hq, ite_eq_left hi,
        rowLen_rowSubdiagram_initialLeviFinset _ hq, ite_eq_left hi]
    · have hi' : q ≤ i := not_lt.mp hi
      rw [hm_ge_row i hi' n hq, LRTableau.sum_rowCount_eq_sub T₂ hβ2 (i - q),
        rowLen_rowSubdiagram_initialLeviFinset_compl_eq hγ hq,
        rowLen_rowSubdiagram_initialLeviFinset_compl_eq hα hq, Nat.add_sub_of_le hi']
  have hcon : ∀ k, ∑ r ∈ range n, m r k = β.rowLen k := fun k ↦ by
    by_cases hk : k < q
    · rw [← Nat.add_sub_of_le hq, sum_range_add,
        sum_eq_zero (fun r _ ↦ hm_off (q + r) k (Or.inr ⟨Nat.le_add_right q r, hk⟩)), add_zero,
        sum_congr rfl (fun r hr ↦ ite_eq_left ⟨mem_range.mp hr, hk⟩),
        T₁.1.sum_range_rowCount_eq_content k hγ1, congrFun T₁.2.1 k,
        rowLen_rowSubdiagram_initialLeviFinset _ hq, ite_eq_left hk]
    · have hk' : q ≤ k := not_lt.mp hk
      rw [hm_ge_col k hk' n hq, T₂.1.sum_range_rowCount_eq_content (k - q) hγ2,
        congrFun T₂.2.1 (k - q), rowLen_rowSubdiagram_initialLeviFinset_compl_eq hβ hq,
        Nat.add_sub_of_le hk']
  refine ofRowCountMatrix hle n n hγ m hzero hsum ?_ hcon ?_
  · intro i x
    by_cases hi1 : i + 1 < q
    · have hcol1 := T₁.1.rowLen_add_sum_range_rowCount_succ_le i x
      rw [rowLen_rowSubdiagram_initialLeviFinset _ hq, ite_eq_left hi1,
        rowLen_rowSubdiagram_initialLeviFinset _ hq, ite_eq_left (by omega : i < q)] at hcol1
      have hm1 : ∀ j < q, ∀ l, m j l = T₁.1.rowCount j l := fun j hj l ↦ by
        by_cases hl : l < q
        · exact ite_eq_left ⟨hj, hl⟩
        · rw [hm_off j l (Or.inl ⟨hj, not_lt.mp hl⟩),
            (rowCount_eq_zero_of_colLen_le_content T₁ (hβ1.trans (not_lt.mp hl))).symm]
      simp only [hm1 (i + 1) hi1, hm1 i (by omega)]; exact hcol1
    · by_cases hx : x < q
      · rw [sum_eq_zero fun l hl ↦ hm_off (i + 1) l (Or.inr ⟨by omega, by
            have := mem_range.mp hl; omega⟩), add_zero]
        exact (α.rowLen_anti _ _ (Nat.le_succ i)).trans (Nat.le_add_right _ _)
      · have hx' : q ≤ x := not_lt.mp hx
        by_cases hi : i < q
        · have hrhs : ∑ l ∈ range x, m i l = γ.rowLen i - α.rowLen i := by
            rw [sum_range_eq_min (q := q) (fun l hl ↦ hm_off i l (Or.inl ⟨hi, hl⟩)),
              min_eq_right hx', ← min_eq_right hq,
              ← sum_range_eq_min (q := q) (fun l hl ↦ hm_off i l (Or.inl ⟨hi, hl⟩)), hsum i]
          have hlhs : ∑ l ∈ range (x + 1), m (i + 1) l ≤ γ.rowLen (i + 1) - α.rowLen (i + 1) := by
            rw [← hsum (i + 1)]
            calc ∑ l ∈ range (x + 1), m (i + 1) l
                ≤ ∑ l ∈ range (max (x + 1) n), m (i + 1) l :=
                  sum_le_sum_of_subset (range_mono (le_max_left _ _))
              _ = ∑ l ∈ range n, m (i + 1) l := by
                  rw [sum_range_eq_min (q := n) (hzero (i + 1)), min_eq_right (le_max_right _ _)]
          have := _root_.YoungDiagram.rowLen_le_of_le hle (i + 1)
          have := _root_.YoungDiagram.rowLen_le_of_le hle i
          have := γ.rowLen_anti i (i + 1) (Nat.le_succ i); omega
        · have hi' : q ≤ i := not_lt.mp hi
          have hcol2 := T₂.1.rowLen_add_sum_range_rowCount_succ_le (i - q) (x - q)
          rw [rowLen_rowSubdiagram_initialLeviFinset_compl_eq hα hq,
            rowLen_rowSubdiagram_initialLeviFinset_compl_eq hα hq,
            show q + (i - q + 1) = i + 1 by omega, Nat.add_sub_of_le hi'] at hcol2
          rw [hm_ge_row (i + 1) (by omega) (x + 1) (by omega), hm_ge_row i hi' x hx',
            show x + 1 - q = x - q + 1 by omega, show i + 1 - q = i - q + 1 by omega]
          exact hcol2
  · intro k x
    by_cases hk1 : k + 1 < q
    · have hm1 : ∀ l < q, ∀ r, m r l = T₁.1.rowCount r l := fun l hl r ↦ by
        by_cases hr : r < q
        · exact ite_eq_left ⟨hr, hl⟩
        · rw [hm_off r l (Or.inr ⟨not_lt.mp hr, hl⟩),
            (T₁.1.rowCount_eq_zero_of_colLen_le (hγ1.trans (not_lt.mp hr)) l).symm]
      simp only [hm1 (k + 1) hk1, hm1 k (by omega)]
      exact T₁.1.isLatticeWord_readingWord_iff.mp T₁.2.2 k x
    · by_cases hx : x < q
      · rw [sum_eq_zero fun r hr ↦ hm_off r (k + 1) (Or.inl ⟨by
            have := mem_range.mp hr; omega, by omega⟩)]
        exact Nat.zero_le _
      · have hx' : q ≤ x := not_lt.mp hx
        by_cases hk : k < q
        · have hrhs : ∑ r ∈ range x, m r k = β.rowLen k := by
            rw [sum_range_eq_min (q := q) (fun r hr ↦ hm_off r k (Or.inr ⟨hr, hk⟩)),
              min_eq_right hx', ← min_eq_right hq,
              ← sum_range_eq_min (q := q) (fun r hr ↦ hm_off r k (Or.inr ⟨hr, hk⟩)), hcon k]
          have hlhs : ∑ r ∈ range (x + 1), m r (k + 1) ≤ β.rowLen (k + 1) := by
            rw [← hcon (k + 1)]
            calc ∑ r ∈ range (x + 1), m r (k + 1)
                ≤ ∑ r ∈ range (max (x + 1) n), m r (k + 1) :=
                  sum_le_sum_of_subset (range_mono (le_max_left _ _))
              _ = ∑ r ∈ range n, m r (k + 1) := by
                  rw [sum_range_eq_min (q := n) (fun r hr ↦ by
                      dsimp only [m]
                      rw [ite_eq_right (by omega), ite_eq_left ⟨hq.trans hr, by omega⟩]
                      exact T₂.1.rowCount_eq_zero_of_colLen_le (hγ2.trans (by omega)) _),
                    min_eq_right (le_max_right _ _)]
          rw [hrhs]; exact hlhs.trans (β.rowLen_anti k (k + 1) (Nat.le_succ k))
        · have hk' : q ≤ k := not_lt.mp hk
          rw [hm_ge_col (k + 1) (by omega) (x + 1) (by omega), hm_ge_col k hk' x hx',
            show x + 1 - q = x - q + 1 by omega, show k + 1 - q = k - q + 1 by omega]
          exact T₂.1.isLatticeWord_readingWord_iff.mp T₂.2.2 (k - q) (x - q)

/-- Row counts of `LRTableau.leviFaceGlue`. -/
@[simp, grind =] theorem rowCount_leviFaceGlue {α γ β : YoungDiagram} {n q : ℕ}
    (hα : α.colLen 0 ≤ n) (hβ : β.colLen 0 ≤ n) (hγ : γ.colLen 0 ≤ n) (hq : q ≤ n)
    (T₁ : LRTableau (rowSubdiagram α (initialLeviFinset n q))
      (rowSubdiagram γ (initialLeviFinset n q)) (rowSubdiagram β (initialLeviFinset n q)))
    (T₂ : LRTableau (rowSubdiagram α (initialLeviFinset n q)ᶜ)
      (rowSubdiagram γ (initialLeviFinset n q)ᶜ) (rowSubdiagram β (initialLeviFinset n q)ᶜ))
    (i k : ℕ) :
    (leviFaceGlue hα hβ hγ hq T₁ T₂).1.rowCount i k =
      if i < q ∧ k < q then T₁.1.rowCount i k
      else if q ≤ i ∧ q ≤ k then T₂.1.rowCount (i - q) (k - q) else 0 := by
  dsimp only [leviFaceGlue]
  exact rowCount_ofRowCountMatrix _ _ _ _ _ _ _ _ _ _ i k

end LRTableau

/-- **Block-diagonal Horn-face bijection**: whenever `α, β, γ` have at most `n` rows, `q ≤ n`,
and the initial Levi-face identity `|γ_{I_q}| = |α_{I_q}| + |β_{I_q}|` holds, restricting and
block-gluing row-count matrices gives a canonical equivalence
`LRTableau α γ β ≃ LRTableau α_{I_q} γ_{I_q} β_{I_q} × LRTableau α_{I_qᶜ} γ_{I_qᶜ} β_{I_qᶜ}`. -/
def lrTableauLeviFaceEquiv {α γ β : YoungDiagram} {n q : ℕ}
    (hα : α.colLen 0 ≤ n) (hβ : β.colLen 0 ≤ n) (hγ : γ.colLen 0 ≤ n) (hq : q ≤ n)
    (hface : (YoungDiagram.rowSubdiagram γ (YoungDiagram.initialLeviFinset n q)).card =
      (YoungDiagram.rowSubdiagram α (YoungDiagram.initialLeviFinset n q)).card +
        (YoungDiagram.rowSubdiagram β (YoungDiagram.initialLeviFinset n q)).card) :
    LRTableau α γ β ≃
      LRTableau (YoungDiagram.rowSubdiagram α (YoungDiagram.initialLeviFinset n q))
        (YoungDiagram.rowSubdiagram γ (YoungDiagram.initialLeviFinset n q))
        (YoungDiagram.rowSubdiagram β (YoungDiagram.initialLeviFinset n q)) ×
      LRTableau (YoungDiagram.rowSubdiagram α (YoungDiagram.initialLeviFinset n q)ᶜ)
        (YoungDiagram.rowSubdiagram γ (YoungDiagram.initialLeviFinset n q)ᶜ)
        (YoungDiagram.rowSubdiagram β (YoungDiagram.initialLeviFinset n q)ᶜ) where
  toFun T := (LRTableau.leviFaceTop hγ hq hface T, LRTableau.leviFaceBot hα hβ hγ hq hface T)
  invFun P := LRTableau.leviFaceGlue hα hβ hγ hq P.1 P.2
  left_inv T := Subtype.ext <| eq_of_rowCount_eq fun i k ↦ by
    rw [LRTableau.rowCount_leviFaceGlue]
    split_ifs with h1 h2
    · rw [LRTableau.rowCount_leviFaceTop, ite_eq_left h1]
    · rw [LRTableau.rowCount_leviFaceBot, Nat.add_sub_of_le h2.1, Nat.add_sub_of_le h2.2]
    · by_cases hi : i < q
      · exact (LRTableau.rowCount_eq_zero_of_lt T (by omega)).symm
      · exact (rowCount_eq_zero_of_leviFace_eq hγ hq hface T (by omega) (by omega)).symm
  right_inv P := by
    have hγ1 :
        (YoungDiagram.rowSubdiagram γ (YoungDiagram.initialLeviFinset n q)).colLen 0 ≤ q :=
      (YoungDiagram.colLen_zero_rowSubdiagram_le _ _).trans
        (YoungDiagram.card_initialLeviFinset hq).le
    have hβ1 :
        (YoungDiagram.rowSubdiagram β (YoungDiagram.initialLeviFinset n q)).colLen 0 ≤ q :=
      (YoungDiagram.colLen_zero_rowSubdiagram_le _ _).trans
        (YoungDiagram.card_initialLeviFinset hq).le
    refine Prod.ext (Subtype.ext <| eq_of_rowCount_eq fun i k ↦ ?_)
      (Subtype.ext <| eq_of_rowCount_eq fun p l ↦ ?_)
    · rw [LRTableau.rowCount_leviFaceTop]
      split_ifs with h1
      · rw [LRTableau.rowCount_leviFaceGlue, ite_eq_left h1]
      · by_cases hi : i < q
        · exact (LRTableau.rowCount_eq_zero_of_colLen_le_content P.1 (hβ1.trans (by omega))).symm
        · exact (P.1.1.rowCount_eq_zero_of_colLen_le (hγ1.trans (by omega)) k).symm
    · rw [LRTableau.rowCount_leviFaceBot, LRTableau.rowCount_leviFaceGlue,
        ite_eq_right (by omega), ite_eq_left ⟨Nat.le_add_right q p, Nat.le_add_right q l⟩,
        Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]

/-- Row-count characterization of the top block `(lrTableauLeviFaceEquiv ... T).1`. -/
@[simp, grind =] theorem rowCount_lrTableauLeviFaceEquiv_fst {α γ β : YoungDiagram} {n q : ℕ}
    (hα : α.colLen 0 ≤ n) (hβ : β.colLen 0 ≤ n) (hγ : γ.colLen 0 ≤ n) (hq : q ≤ n)
    (hface : (YoungDiagram.rowSubdiagram γ (YoungDiagram.initialLeviFinset n q)).card =
      (YoungDiagram.rowSubdiagram α (YoungDiagram.initialLeviFinset n q)).card +
        (YoungDiagram.rowSubdiagram β (YoungDiagram.initialLeviFinset n q)).card)
    (T : LRTableau α γ β) (i k : ℕ) :
    ((lrTableauLeviFaceEquiv hα hβ hγ hq hface T).1).1.rowCount i k =
      if i < q ∧ k < q then T.1.rowCount i k else 0 := by
  dsimp only [lrTableauLeviFaceEquiv]
  exact LRTableau.rowCount_leviFaceTop hγ hq hface T i k

/-- Row-count characterization of the bottom block `(lrTableauLeviFaceEquiv ... T).2`. -/
@[simp, grind =] theorem rowCount_lrTableauLeviFaceEquiv_snd {α γ β : YoungDiagram} {n q : ℕ}
    (hα : α.colLen 0 ≤ n) (hβ : β.colLen 0 ≤ n) (hγ : γ.colLen 0 ≤ n) (hq : q ≤ n)
    (hface : (YoungDiagram.rowSubdiagram γ (YoungDiagram.initialLeviFinset n q)).card =
      (YoungDiagram.rowSubdiagram α (YoungDiagram.initialLeviFinset n q)).card +
        (YoungDiagram.rowSubdiagram β (YoungDiagram.initialLeviFinset n q)).card)
    (T : LRTableau α γ β) (p l : ℕ) :
    ((lrTableauLeviFaceEquiv hα hβ hγ hq hface T).2).1.rowCount p l =
      T.1.rowCount (q + p) (q + l) := by
  dsimp only [lrTableauLeviFaceEquiv]
  exact LRTableau.rowCount_leviFaceBot hα hβ hγ hq hface T p l

/-- Row-count characterization of the block-glued inverse
`(lrTableauLeviFaceEquiv ...).symm P`. -/
@[simp, grind =] theorem rowCount_lrTableauLeviFaceEquiv_symm {α γ β : YoungDiagram} {n q : ℕ}
    (hα : α.colLen 0 ≤ n) (hβ : β.colLen 0 ≤ n) (hγ : γ.colLen 0 ≤ n) (hq : q ≤ n)
    (hface : (YoungDiagram.rowSubdiagram γ (YoungDiagram.initialLeviFinset n q)).card =
      (YoungDiagram.rowSubdiagram α (YoungDiagram.initialLeviFinset n q)).card +
        (YoungDiagram.rowSubdiagram β (YoungDiagram.initialLeviFinset n q)).card)
    (P : LRTableau (YoungDiagram.rowSubdiagram α (YoungDiagram.initialLeviFinset n q))
        (YoungDiagram.rowSubdiagram γ (YoungDiagram.initialLeviFinset n q))
        (YoungDiagram.rowSubdiagram β (YoungDiagram.initialLeviFinset n q)) ×
      LRTableau (YoungDiagram.rowSubdiagram α (YoungDiagram.initialLeviFinset n q)ᶜ)
        (YoungDiagram.rowSubdiagram γ (YoungDiagram.initialLeviFinset n q)ᶜ)
        (YoungDiagram.rowSubdiagram β (YoungDiagram.initialLeviFinset n q)ᶜ))
    (i k : ℕ) :
    ((lrTableauLeviFaceEquiv hα hβ hγ hq hface).symm P).1.rowCount i k =
      if i < q ∧ k < q then P.1.1.rowCount i k
      else if q ≤ i ∧ q ≤ k then P.2.1.rowCount (i - q) (k - q) else 0 := by
  dsimp only [lrTableauLeviFaceEquiv, Equiv.coe_fn_symm_mk]
  exact LRTableau.rowCount_leviFaceGlue hα hβ hγ hq P.1 P.2 i k

/-- **Exact Horn-face multiplicity factorization**: on the initial Levi face
`|γ_{I_q}| = |α_{I_q}| + |β_{I_q}|` (with `α, β, γ` having at most `n` rows and `q ≤ n`), the
Littlewood–Richardson coefficient factors as the product of the top and bottom Levi-block
coefficients. -/
theorem natCard_lrTableau_leviFace_eq_mul {α γ β : YoungDiagram} {n q : ℕ}
    (hα : α.colLen 0 ≤ n) (hβ : β.colLen 0 ≤ n) (hγ : γ.colLen 0 ≤ n) (hq : q ≤ n)
    (hface : (YoungDiagram.rowSubdiagram γ (YoungDiagram.initialLeviFinset n q)).card =
      (YoungDiagram.rowSubdiagram α (YoungDiagram.initialLeviFinset n q)).card +
        (YoungDiagram.rowSubdiagram β (YoungDiagram.initialLeviFinset n q)).card) :
    Nat.card (LRTableau α γ β) =
      Nat.card (LRTableau (YoungDiagram.rowSubdiagram α (YoungDiagram.initialLeviFinset n q))
        (YoungDiagram.rowSubdiagram γ (YoungDiagram.initialLeviFinset n q))
        (YoungDiagram.rowSubdiagram β (YoungDiagram.initialLeviFinset n q))) *
      Nat.card (LRTableau (YoungDiagram.rowSubdiagram α (YoungDiagram.initialLeviFinset n q)ᶜ)
        (YoungDiagram.rowSubdiagram γ (YoungDiagram.initialLeviFinset n q)ᶜ)
        (YoungDiagram.rowSubdiagram β (YoungDiagram.initialLeviFinset n q)ᶜ)) :=
  (Nat.card_congr (lrTableauLeviFaceEquiv hα hβ hγ hq hface)).trans (Nat.card_prod _ _)

/-! ### Concrete Non-Vacuity and Non-Tautology Witnesses -/

/-- Positive `[Nontrivial]` Levi-face factorization witness: for `n = 4`, `q = 1`,
`α = β = (3, 2, 1)`, and `γ = (6, 3, 2, 1)`, the Levi-face identity `6 = 3 + 3` holds, the top
block has multiplicity `1` (Pieri rule), the bottom block is `((2, 1), (3, 2, 1), (2, 1))` of
multiplicity `2`, and `LRTableau α γ β` is nontrivial of cardinality `2 = 1 * 2`. -/
theorem exists_nontrivial_leviFace_factorization :
    ∃ α β γ : YoungDiagram,
      α.colLen 0 ≤ 4 ∧ β.colLen 0 ≤ 4 ∧ γ.colLen 0 ≤ 4 ∧
      (YoungDiagram.rowSubdiagram γ (YoungDiagram.initialLeviFinset 4 1)).card =
        (YoungDiagram.rowSubdiagram α (YoungDiagram.initialLeviFinset 4 1)).card +
          (YoungDiagram.rowSubdiagram β (YoungDiagram.initialLeviFinset 4 1)).card ∧
      Nontrivial (LRTableau α γ β) ∧
      Nat.card (LRTableau α γ β) = 2 ∧
      Nat.card (LRTableau α γ β) =
        Nat.card (LRTableau
          (YoungDiagram.rowSubdiagram α (YoungDiagram.initialLeviFinset 4 1))
          (YoungDiagram.rowSubdiagram γ (YoungDiagram.initialLeviFinset 4 1))
          (YoungDiagram.rowSubdiagram β (YoungDiagram.initialLeviFinset 4 1))) *
        Nat.card (LRTableau
          (YoungDiagram.rowSubdiagram α (YoungDiagram.initialLeviFinset 4 1)ᶜ)
          (YoungDiagram.rowSubdiagram γ (YoungDiagram.initialLeviFinset 4 1)ᶜ)
          (YoungDiagram.rowSubdiagram β (YoungDiagram.initialLeviFinset 4 1)ᶜ)) := by
  let gRow : Fin 4 → ℕ := fun i ↦ match i.1 with | 0 => 6 | 1 => 3 | 2 => 2 | _ => 1
  have hgAnti : Antitone gRow := by decide
  let γ : YoungDiagram := _root_.YoungDiagram.ofRowLensFin gRow hgAnti
  have hγRow : ∀ p, γ.rowLen p =
      if p = 0 then 6 else if p = 1 then 3 else if p = 2 then 2 else if p = 3 then 1 else 0 := by
    rintro (_ | _ | _ | _ | p)
    · exact _root_.YoungDiagram.rowLen_ofRowLensFin gRow hgAnti ⟨0, by decide⟩
    · exact _root_.YoungDiagram.rowLen_ofRowLensFin gRow hgAnti ⟨1, by decide⟩
    · exact _root_.YoungDiagram.rowLen_ofRowLensFin gRow hgAnti ⟨2, by decide⟩
    · exact _root_.YoungDiagram.rowLen_ofRowLensFin gRow hgAnti ⟨3, by decide⟩
    · exact _root_.YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le gRow hgAnti (by omega)
  have hα4 : YoungDiagram.staircase321.colLen 0 ≤ 4 := by
    rw [YoungDiagram.colLen_zero_staircase321]; omega
  have hγ4 : γ.colLen 0 ≤ 4 := _root_.YoungDiagram.colLen_zero_ofRowLensFin_le gRow hgAnti
  have hq : (1 : ℕ) ≤ 4 := by decide
  have hface : (YoungDiagram.rowSubdiagram γ (YoungDiagram.initialLeviFinset 4 1)).card =
      (YoungDiagram.rowSubdiagram YoungDiagram.staircase321
        (YoungDiagram.initialLeviFinset 4 1)).card +
      (YoungDiagram.rowSubdiagram YoungDiagram.staircase321
        (YoungDiagram.initialLeviFinset 4 1)).card := by
    rw [YoungDiagram.card_rowSubdiagram_initialLeviFinset _ hq,
      YoungDiagram.card_rowSubdiagram_initialLeviFinset _ hq,
      sum_range_one, sum_range_one, hγRow 0, YoungDiagram.rowLen_staircase321]; decide
  have htop : Nat.card (LRTableau
      (YoungDiagram.rowSubdiagram YoungDiagram.staircase321 (YoungDiagram.initialLeviFinset 4 1))
      (YoungDiagram.rowSubdiagram γ (YoungDiagram.initialLeviFinset 4 1))
      (YoungDiagram.rowSubdiagram YoungDiagram.staircase321
        (YoungDiagram.initialLeviFinset 4 1))) = 1 := by
    have hβ1 :
        (YoungDiagram.rowSubdiagram YoungDiagram.staircase321
          (YoungDiagram.initialLeviFinset 4 1)).colLen 0 ≤ 1 :=
      (YoungDiagram.colLen_zero_rowSubdiagram_le _ _).trans
        (YoungDiagram.card_initialLeviFinset hq).le
    rw [natCard_lrTableau_of_colLen_le_one hβ1, ite_eq_left]
    have hle1 : ∀ p,
        (YoungDiagram.rowSubdiagram YoungDiagram.staircase321
          (YoungDiagram.initialLeviFinset 4 1)).rowLen p ≤
        (YoungDiagram.rowSubdiagram γ (YoungDiagram.initialLeviFinset 4 1)).rowLen p := fun p ↦ by
      rw [YoungDiagram.rowLen_rowSubdiagram_initialLeviFinset _ hq,
        YoungDiagram.rowLen_rowSubdiagram_initialLeviFinset _ hq]
      split_ifs with hp
      · obtain rfl : p = 0 := by omega
        rw [hγRow 0, YoungDiagram.rowLen_staircase321]; decide
      · exact le_rfl
    refine ⟨_root_.YoungDiagram.le_of_forall_rowLen_le hle1,
      _root_.YoungDiagram.interlacedBy_iff.mpr fun i ↦ ⟨?_, hle1 i⟩, hface⟩
    rw [YoungDiagram.rowLen_rowSubdiagram_initialLeviFinset _ hq (i + 1), ite_eq_right (by omega)]
    exact Nat.zero_le _
  have hbot_α :
      YoungDiagram.rowSubdiagram YoungDiagram.staircase321 (YoungDiagram.initialLeviFinset 4 1)ᶜ =
        YoungDiagram.hook21 :=
    _root_.YoungDiagram.rowLen_injective <| funext fun p ↦ by
      rw [YoungDiagram.rowLen_rowSubdiagram_initialLeviFinset_compl _ hq,
        YoungDiagram.rowLen_staircase321, YoungDiagram.rowLen_hook21]; split_ifs <;> omega
  have hbot_γ :
      YoungDiagram.rowSubdiagram γ (YoungDiagram.initialLeviFinset 4 1)ᶜ =
        YoungDiagram.staircase321 :=
    _root_.YoungDiagram.rowLen_injective <| funext fun p ↦ by
      rw [YoungDiagram.rowLen_rowSubdiagram_initialLeviFinset_compl _ hq, hγRow,
        YoungDiagram.rowLen_staircase321]
      match p with | 0 | 1 | 2 => decide | p + 3 => simp
  have hbot : Nat.card (LRTableau
      (YoungDiagram.rowSubdiagram YoungDiagram.staircase321 (YoungDiagram.initialLeviFinset 4 1)ᶜ)
      (YoungDiagram.rowSubdiagram γ (YoungDiagram.initialLeviFinset 4 1)ᶜ)
      (YoungDiagram.rowSubdiagram YoungDiagram.staircase321
        (YoungDiagram.initialLeviFinset 4 1)ᶜ)) = 2 := by
    rw [hbot_α, hbot_γ]; simpa only [one_nsmul] using natCard_lrTableau_nsmul_staircase 1
  have hfac := natCard_lrTableau_leviFace_eq_mul hα4 hα4 hγ4 hq hface
  have hcard2 : Nat.card (LRTableau YoungDiagram.staircase321 γ YoungDiagram.staircase321) = 2 := by
    rw [hfac, htop, hbot]
  have hnt : Nontrivial (LRTableau YoungDiagram.staircase321 γ YoungDiagram.staircase321) := by
    have hbot_nt : Nontrivial (LRTableau
        (YoungDiagram.rowSubdiagram YoungDiagram.staircase321
          (YoungDiagram.initialLeviFinset 4 1)ᶜ)
        (YoungDiagram.rowSubdiagram γ (YoungDiagram.initialLeviFinset 4 1)ᶜ)
        (YoungDiagram.rowSubdiagram YoungDiagram.staircase321
          (YoungDiagram.initialLeviFinset 4 1)ᶜ)) := by
      rw [hbot_α, hbot_γ]; exact nontrivial_lrTableau_hook21_staircase321
    have htop_ne : Nonempty (LRTableau
        (YoungDiagram.rowSubdiagram YoungDiagram.staircase321 (YoungDiagram.initialLeviFinset 4 1))
        (YoungDiagram.rowSubdiagram γ (YoungDiagram.initialLeviFinset 4 1))
        (YoungDiagram.rowSubdiagram YoungDiagram.staircase321
          (YoungDiagram.initialLeviFinset 4 1))) :=
      (Nat.card_pos_iff.mp (by omega)).1
    exact (lrTableauLeviFaceEquiv hα4 hα4 hγ4 hq hface).nontrivial
  exact ⟨YoungDiagram.staircase321, YoungDiagram.staircase321, γ, hα4, hα4, hγ4, hface, hnt,
    hcard2, hfac⟩

/-- Negative non-tautology witness: `(hook21, staircase321, hook21)` has nonzero
Littlewood–Richardson multiplicity yet satisfies the `q = 1` Levi-trace Horn inequality strictly
(`3 < 2 + 2`), so it lies off the `q = 1` Levi face. -/
theorem hook21_staircase321_strict_leviTrace :
    Nat.card (LRTableau YoungDiagram.hook21 YoungDiagram.staircase321 YoungDiagram.hook21) ≠ 0 ∧
    (YoungDiagram.rowSubdiagram YoungDiagram.staircase321
      (YoungDiagram.initialLeviFinset 3 1)).card <
      (YoungDiagram.rowSubdiagram YoungDiagram.hook21 (YoungDiagram.initialLeviFinset 3 1)).card +
        (YoungDiagram.rowSubdiagram YoungDiagram.hook21
          (YoungDiagram.initialLeviFinset 3 1)).card := by
  refine ⟨?_, ?_⟩
  · have h1 := natCard_lrTableau_nsmul_staircase 1
    rw [one_nsmul, one_nsmul] at h1; omega
  · have hq : (1 : ℕ) ≤ 3 := by decide
    rw [YoungDiagram.card_rowSubdiagram_initialLeviFinset _ hq,
      YoungDiagram.card_rowSubdiagram_initialLeviFinset _ hq, sum_range_one, sum_range_one,
      YoungDiagram.rowLen_staircase321, YoungDiagram.rowLen_hook21]; decide

end AlgebraicGeometry.GIT

end PaperLib
