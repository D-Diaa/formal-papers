module

public import PaperLib.ModelTheory.BackAndForth.EhrenfeuchtFraisse
public import PaperLib.ModelTheory.Interpretation.PrenexHierarchy
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.ModelTheory.LanguageMap

import PaperLib.ModelTheory.Algebra.ModelCompleteness
import TauCeti.ModelTheory.Complexity
import TauCeti.ModelTheory.Syntax

/-!
# Quantifier Rank, Prenex Normal Form, Alternation Hierarchy, and Finite-Relational Hintikka
Formulas

This module develops finitary quantifier count and quantifier-rank preservation laws under prenex
normal form conversion (`BoundedFormula.toPrenex`), explicit prefix-and-matrix prenex formulas
(`PrenexFormula` and `PrenexSentence`) with quantifier-count-preserving conversion and padding,
level-`1`/`2` and functoriality extensions for the canonical $\Sigma_n / \Pi_n$ alternation
hierarchy (`IsSigma`, `IsPi`), representative finiteness on `BoundedFormula.semanticSetoid`, and
rank-`k` type isolation and finite-disjunction decomposition directly on
`FirstOrder.Language.hintikkaFormula`, all under standard Lean axioms.

## Main definitions

- `PaperLib.ModelTheory.HintikkaEFPreservation.quantifierCount`: total number of quantifier
  occurrences in a bounded formula.
- `PaperLib.ModelTheory.HintikkaEFPreservation.Quantifier`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.Quantifier.dual`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.applyQuant`: quantifier tag (`ex` or `all`), De
  Morgan duality, and single-quantifier application on bounded formulas.
- `PaperLib.ModelTheory.HintikkaEFPreservation.PrenexFormula`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.PrenexSentence`: prenex `L`-formulas
  `Q₀ … Q_{r-1} θ` with quantifier-free matrix `θ`.
- `PaperLib.ModelTheory.HintikkaEFPreservation.PrenexFormula.evalPrefix`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.PrenexFormula.wrapPrefix`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.PrenexFormula.toFormula`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.PrenexFormula.appendVec`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.PrenexFormula.neg`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.PrenexFormula.castPrefix`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.PrenexFormula.cons`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.PrenexFormula.tail`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.PrenexFormula.liftOne`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.PrenexFormula.prenexImp`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.PrenexFormula.ofBoundedFormula`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.PrenexFormula.padAdd`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.PrenexFormula.padTo`: semantic evaluation, syntactic
  elaboration, prefix manipulation, count-preserving prenexification, and dummy-quantifier padding.

## Main results

- `PaperLib.ModelTheory.HintikkaEFPreservation.quantifierCount_eq_zero_iff_isQF`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.quantifierRank_le_quantifierCount`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.IsPrenex.quantifierCount_eq_quantifierRank`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.quantifierRank_toPrenex_eq_quantifierCount`:
  exact quantifier-count laws and quantifier rank comparison for `BoundedFormula.toPrenex`.
- `PaperLib.ModelTheory.HintikkaEFPreservation.quantifierRank_prenexNormalForm_preserved`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.exists_quantifierRank_lt_toPrenex`: semantic
  equivalence, prenex normality, rank bounds, strict rank preservation on prenex formulas, and a
  sharpness witness where prenexing strictly increases rank.
- `PaperLib.ModelTheory.HintikkaEFPreservation.PrenexFormula.isPrenex_toFormula`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.PrenexFormula.quantifierCount_toFormula`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.PrenexFormula.quantifierRank_toFormula`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.PrenexFormula.realize_toFormula_iff`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.PrenexFormula.realize_ofBoundedFormula`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.PrenexFormula.realize_padTo`,
  `PrenexFormula.exists_prenexSentence_of_quantifierCount_le` (in
  `PaperLib.ModelTheory.HintikkaEFPreservation`): exact prefix length and rank `r`, semantic
  evaluation via `evalPrefix`, and count-bounded prenex sentence existence across nonempty
  structures.
- `PaperLib.ModelTheory.HintikkaEFPreservation.isSigma_one_iff_isExistential`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.isPi_one_iff_isUniversal`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.isPi_two_iff_exists_isExistential_alls`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.isSigma_or_isPi_quantifierRank_of_isPrenex`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.isSigma_onBoundedFormula`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.isPi_onBoundedFormula`:
  characterizations, functoriality, and prenex rank inclusion for `IsSigma` and `IsPi`.
- `PaperLib.ModelTheory.HintikkaEFPreservation.finiteRelational_rankBounded_finitelyManyEquiv`:
  finiteness of `Quotient (BoundedFormula.semanticSetoid L k m)` and uniform finite rank-`≤ k`
  representative sets over any finite relational signature.
- `PaperLib.ModelTheory.HintikkaEFPreservation.hintikkaFormula_isolatesRankKType_iff`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.hintikkaFormula_mutuallyExclusive`,
  `PaperLib.ModelTheory.HintikkaEFPreservation.exists_finset_hintikkaDisjunction_iff`:
  rank-`k` type isolation, disjointness, and finite-disjunction decomposition on
  `L.hintikkaFormula`.

## References

- H.-D. Ebbinghaus and J. Flum, *Finite Model Theory*, 2nd ed., Springer, 1995
  (ISBN 978-3-540-28787-2).
- A. Ehrenfeucht, *An application of games to the completeness problem for formalized theories*,
  Fund. Math. **49** (1961), 129–141.
- H. B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed., Academic Press, 2001, §2.6
  (ISBN 978-0-12-238452-3).
- W. Hodges, *Model Theory*, Cambridge University Press, 1993, §§2.3, 3.3
  (ISBN 978-0-521-30442-9).
- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004, Chapter 3
  (ISBN 978-3-540-21202-7).
- K. Tent and M. Ziegler, *A Course in Model Theory*, Cambridge University Press, 2012, §§2.3, 3.1
  (ISBN 978-0-521-76324-0).
-/

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula

namespace PaperLib.ModelTheory.HintikkaEFPreservation

public section

universe u v u' u'' w w'

/-! ### Quantifier count and prenex normal form quantifier-rank laws -/

/-- Total number of quantifier occurrences in a bounded first-order formula. -/
@[expose] def quantifierCount {L : Language.{u, v}} {α : Type u'} :
    ∀ {n : ℕ}, L.BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => quantifierCount φ + quantifierCount ψ
  | _, .all φ => quantifierCount φ + 1

@[simp, grind =]
theorem quantifierCount_falsum {L : Language.{u, v}} {α : Type u'} {n : ℕ} :
    quantifierCount (BoundedFormula.falsum : L.BoundedFormula α n) = 0 := rfl

@[simp, grind =]
theorem quantifierCount_bot {L : Language.{u, v}} {α : Type u'} {n : ℕ} :
    quantifierCount (⊥ : L.BoundedFormula α n) = 0 := rfl

@[simp, grind =]
theorem quantifierCount_equal {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    quantifierCount (BoundedFormula.equal t₁ t₂) = 0 := rfl

@[simp, grind =]
theorem quantifierCount_bdEqual {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    quantifierCount (t₁.bdEqual t₂) = 0 := rfl

@[simp, grind =]
theorem quantifierCount_rel {L : Language.{u, v}} {α : Type u'} {n l : ℕ}
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    quantifierCount (BoundedFormula.rel R ts) = 0 := rfl

@[simp, grind =]
theorem quantifierCount_boundedFormula {L : Language.{u, v}} {α : Type u'} {n l : ℕ}
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    quantifierCount (R.boundedFormula ts) = 0 := rfl

@[simp, grind =]
theorem quantifierCount_imp {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    (φ ψ : L.BoundedFormula α n) :
    quantifierCount (φ.imp ψ) = quantifierCount φ + quantifierCount ψ := rfl

@[simp, grind =]
theorem quantifierCount_all {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    (φ : L.BoundedFormula α (n + 1)) :
    quantifierCount φ.all = quantifierCount φ + 1 := rfl

@[simp, grind =]
theorem quantifierCount_not {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    (φ : L.BoundedFormula α n) :
    quantifierCount φ.not = quantifierCount φ := by
  change quantifierCount (φ.imp .falsum) = quantifierCount φ
  simp

@[simp, grind =]
theorem quantifierCount_top {L : Language.{u, v}} {α : Type u'} {n : ℕ} :
    quantifierCount (⊤ : L.BoundedFormula α n) = 0 := by
  change quantifierCount ((⊥ : L.BoundedFormula α n).not) = 0
  simp

@[simp, grind =]
theorem quantifierCount_ex {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    (φ : L.BoundedFormula α (n + 1)) :
    quantifierCount φ.ex = quantifierCount φ + 1 := by
  change quantifierCount φ.not.all.not = quantifierCount φ + 1
  simp

@[simp, grind =]
theorem quantifierCount_inf {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    (φ ψ : L.BoundedFormula α n) :
    quantifierCount (φ ⊓ ψ) = quantifierCount φ + quantifierCount ψ := by
  change quantifierCount (φ.imp ψ.not).not = quantifierCount φ + quantifierCount ψ
  simp

@[simp, grind =]
theorem quantifierCount_sup {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    (φ ψ : L.BoundedFormula α n) :
    quantifierCount (φ ⊔ ψ) = quantifierCount φ + quantifierCount ψ := by
  change quantifierCount (φ.not.imp ψ) = quantifierCount φ + quantifierCount ψ
  simp

@[simp, grind =]
theorem quantifierCount_castLE {L : Language.{u, v}} {α : Type u'} :
    ∀ {m n : ℕ} (h : m ≤ n) (φ : L.BoundedFormula α m),
      quantifierCount (φ.castLE h) = quantifierCount φ
  | _, _, _, .falsum => rfl
  | _, _, _, .equal _ _ => rfl
  | _, _, _, .rel _ _ => rfl
  | _, _, h, .imp φ ψ => by
      simp [BoundedFormula.castLE, quantifierCount_castLE h φ, quantifierCount_castLE h ψ]
  | _, _, h, .all φ => by
      simp [BoundedFormula.castLE, quantifierCount_castLE (Nat.add_le_add_right h 1) φ]

@[simp, grind =]
theorem quantifierCount_liftAt {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    (n' m : ℕ) (φ : L.BoundedFormula α n) :
    quantifierCount (φ.liftAt n' m) = quantifierCount φ := by
  unfold BoundedFormula.liftAt
  induction φ generalizing m with
  | falsum => simp [BoundedFormula.mapTermRel]
  | equal => simp [BoundedFormula.mapTermRel]
  | rel => simp [BoundedFormula.mapTermRel]
  | imp φ ψ ihφ ihψ => simp [BoundedFormula.mapTermRel, ihφ, ihψ]
  | all φ ih => simp [BoundedFormula.mapTermRel, ih]

@[simp, grind =]
theorem quantifierCount_relabel {L : Language.{u, v}} {α : Type u'} {β : Type u''} {k : ℕ}
    (g : α → β ⊕ Fin k) :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n),
      quantifierCount (φ.relabel g) = quantifierCount φ
  | _, .falsum => rfl
  | _, .equal _ _ => rfl
  | _, .rel _ _ => rfl
  | _, .imp φ ψ => by
    rw [BoundedFormula.relabel_imp, quantifierCount_imp, quantifierCount_imp,
      quantifierCount_relabel g φ, quantifierCount_relabel g ψ]
  | _, .all φ => by
    rw [BoundedFormula.relabel_all, quantifierCount_all, quantifierCount_all,
      quantifierCount_relabel g φ]

/-- Closing all `n` bound variables by universal quantifiers adds `n` to the quantifier count. -/
@[simp, grind =]
theorem quantifierCount_alls {L : Language.{u, v}} {α : Type u'} :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n),
      quantifierCount φ.alls = quantifierCount φ + n
  | 0, φ => by simp [BoundedFormula.alls]
  | n + 1, φ => by
    simp only [BoundedFormula.alls, quantifierCount_alls, quantifierCount_all]
    omega

/-- Closing all `n` bound variables by existential quantifiers adds `n` to the quantifier count.
-/
@[simp, grind =]
theorem quantifierCount_exs {L : Language.{u, v}} {α : Type u'} :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n),
      quantifierCount φ.exs = quantifierCount φ + n
  | 0, φ => by simp [BoundedFormula.exs]
  | n + 1, φ => by
    simp only [BoundedFormula.exs, quantifierCount_exs, quantifierCount_ex]
    omega

/-- Quantifier-free formulas have zero quantifier count. -/
theorem IsQF.quantifierCount_eq_zero {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    {φ : L.BoundedFormula α n} (h : φ.IsQF) : quantifierCount φ = 0 := by
  induction h with
  | falsum => rfl
  | of_isAtomic hA => cases hA <;> rfl
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- A bounded formula has zero quantifier count iff it is quantifier-free. -/
theorem quantifierCount_eq_zero_iff_isQF {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    {φ : L.BoundedFormula α n} : quantifierCount φ = 0 ↔ φ.IsQF := by
  induction φ with
  | falsum => simp [IsQF.falsum]
  | equal t₁ t₂ => exact ⟨fun _ => (IsAtomic.equal t₁ t₂).isQF, fun _ => rfl⟩
  | rel R ts => exact ⟨fun _ => (IsAtomic.rel R ts).isQF, fun _ => rfl⟩
  | imp φ ψ ihφ ihψ =>
      simp only [quantifierCount_imp, Nat.add_eq_zero_iff, ihφ, ihψ, isQF_imp_iff]
  | all φ =>
      simp [BoundedFormula.not_all_isQF]

/-- Quantifier rank is always bounded above by total quantifier count. -/
theorem quantifierRank_le_quantifierCount {L : Language.{u, v}} {α : Type u'} :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n), φ.quantifierRank ≤ quantifierCount φ
  | _, .falsum => le_rfl
  | _, .equal _ _ => le_rfl
  | _, .rel _ _ => le_rfl
  | _, .imp φ ψ => by
      simp only [quantifierRank_imp, quantifierCount_imp, max_le_iff]
      exact ⟨le_trans (quantifierRank_le_quantifierCount φ) (Nat.le_add_right _ _),
        le_trans (quantifierRank_le_quantifierCount ψ) (Nat.le_add_left _ _)⟩
  | _, .all φ => by
      simp only [quantifierRank_all, quantifierCount_all]
      exact Nat.add_le_add_right (quantifierRank_le_quantifierCount φ) 1

/-- On prenex formulas, quantifier count coincides with quantifier rank. -/
theorem IsPrenex.quantifierCount_eq_quantifierRank {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsPrenex) :
    quantifierCount φ = φ.quantifierRank := by
  induction hφ with
  | of_isQF h => rw [IsQF.quantifierCount_eq_zero h, h.quantifierRank_eq_zero]
  | all _ ih => simp [ih]
  | ex _ ih => simp [ih]

/-- Pulling quantifiers out of the consequent of an implication with quantifier-free antecedent
preserves quantifier rank exactly. -/
theorem quantifierRank_toPrenexImpRight {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    {φ ψ : L.BoundedFormula α n} (hφ : φ.IsQF) (hψ : ψ.IsPrenex) :
    (φ.toPrenexImpRight ψ).quantifierRank = ψ.quantifierRank := by
  induction hψ with
  | of_isQF hψ =>
      rw [hψ.toPrenexImpRight, quantifierRank_imp, hφ.quantifierRank_eq_zero,
        hψ.quantifierRank_eq_zero, max_self]
  | all _ ih =>
      unfold BoundedFormula.toPrenexImpRight
      rw [quantifierRank_all, quantifierRank_all, ih hφ.liftAt]
  | ex _ ih =>
      unfold BoundedFormula.toPrenexImpRight
      rw [quantifierRank_ex, quantifierRank_ex, ih hφ.liftAt]

/-- Prenexing an implication of two prenex formulas adds their quantifier ranks. -/
theorem quantifierRank_toPrenexImp {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    {φ ψ : L.BoundedFormula α n} (hφ : φ.IsPrenex) (hψ : ψ.IsPrenex) :
    (φ.toPrenexImp ψ).quantifierRank = φ.quantifierRank + ψ.quantifierRank := by
  revert ψ
  induction hφ with
  | of_isQF hφ =>
      intro ψ hψ
      rw [hφ.toPrenexImp, quantifierRank_toPrenexImpRight hφ hψ, hφ.quantifierRank_eq_zero,
        zero_add]
  | all _ ih =>
      intro ψ hψ
      unfold BoundedFormula.toPrenexImp
      rw [quantifierRank_ex, quantifierRank_all, ih hψ.liftAt, quantifierRank_liftAt]
      omega
  | ex _ ih =>
      intro ψ hψ
      unfold BoundedFormula.toPrenexImp
      rw [quantifierRank_all, quantifierRank_ex, ih hψ.liftAt, quantifierRank_liftAt]
      omega

/-- Exact quantifier rank of `BoundedFormula.toPrenex`: it equals the total quantifier count. -/
theorem quantifierRank_toPrenex_eq_quantifierCount {L : Language.{u, v}} {α : Type u'} :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n), φ.toPrenex.quantifierRank = quantifierCount φ
  | _, .falsum => rfl
  | _, .equal _ _ => rfl
  | _, .rel _ _ => rfl
  | _, .imp φ ψ => by
      change (φ.toPrenex.toPrenexImp ψ.toPrenex).quantifierRank =
        quantifierCount φ + quantifierCount ψ
      rw [quantifierRank_toPrenexImp φ.toPrenex_isPrenex ψ.toPrenex_isPrenex,
        quantifierRank_toPrenex_eq_quantifierCount φ,
        quantifierRank_toPrenex_eq_quantifierCount ψ]
  | _, .all φ => by
      change φ.toPrenex.all.quantifierRank = quantifierCount φ + 1
      rw [quantifierRank_all, quantifierRank_toPrenex_eq_quantifierCount φ]

/-- Prenex normal form conversion never decreases quantifier rank. -/
theorem quantifierRank_le_toPrenex {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    (φ : L.BoundedFormula α n) : φ.quantifierRank ≤ φ.toPrenex.quantifierRank := by
  rw [quantifierRank_toPrenex_eq_quantifierCount]
  exact quantifierRank_le_quantifierCount φ

/-- Prenex normal form conversion preserves quantifier rank strictly on prenex formulas. -/
theorem IsPrenex.quantifierRank_toPrenex {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsPrenex) :
    φ.toPrenex.quantifierRank = φ.quantifierRank := by
  rw [quantifierRank_toPrenex_eq_quantifierCount,
    IsPrenex.quantifierCount_eq_quantifierRank hφ]

@[simp, grind =]
theorem quantifierRank_toPrenex_not {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    (φ : L.BoundedFormula α n) :
    φ.not.toPrenex.quantifierRank = φ.toPrenex.quantifierRank := by
  rw [quantifierRank_toPrenex_eq_quantifierCount, quantifierCount_not,
    ← quantifierRank_toPrenex_eq_quantifierCount]

@[simp, grind =]
theorem quantifierRank_toPrenex_all {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    (φ : L.BoundedFormula α (n + 1)) :
    φ.all.toPrenex.quantifierRank = φ.toPrenex.quantifierRank + 1 := by
  rw [quantifierRank_toPrenex_eq_quantifierCount, quantifierCount_all,
    ← quantifierRank_toPrenex_eq_quantifierCount]

@[simp, grind =]
theorem quantifierRank_toPrenex_ex {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    (φ : L.BoundedFormula α (n + 1)) :
    φ.ex.toPrenex.quantifierRank = φ.toPrenex.quantifierRank + 1 := by
  rw [quantifierRank_toPrenex_eq_quantifierCount, quantifierCount_ex,
    ← quantifierRank_toPrenex_eq_quantifierCount]

/-- **Prenex Normal Form Rank & Semantics Preservation**: for every bounded first-order formula
`φ`, `φ.toPrenex` is in prenex normal form, semantically equivalent to `φ` in every nonempty
structure, satisfies `φ.quantifierRank ≤ φ.toPrenex.quantifierRank` and
`φ.toPrenex.quantifierRank = quantifierCount φ`, and preserves quantifier rank strictly whenever
`φ` is already prenex. -/
theorem quantifierRank_prenexNormalForm_preserved
    {L : Language.{u, v}} {α : Type u'} {n : ℕ} (φ : L.BoundedFormula α n) :
    φ.toPrenex.IsPrenex ∧
      (∀ (M : Type w) [L.Structure M] [Nonempty M] (v : α → M) (xs : Fin n → M),
        φ.toPrenex.Realize v xs ↔ φ.Realize v xs) ∧
      φ.quantifierRank ≤ φ.toPrenex.quantifierRank ∧
      φ.toPrenex.quantifierRank = quantifierCount φ ∧
      (φ.IsPrenex → φ.toPrenex.quantifierRank = φ.quantifierRank) :=
  ⟨φ.toPrenex_isPrenex,
   fun _ _ _ _ _ => φ.realize_toPrenex,
   quantifierRank_le_toPrenex φ,
   quantifierRank_toPrenex_eq_quantifierCount φ,
   fun h => IsPrenex.quantifierRank_toPrenex h⟩

/-- Sharpness witness: prenexing a non-prenex conjunction of two existential sentences strictly
increases quantifier rank from `1` to `2`. -/
theorem exists_quantifierRank_lt_toPrenex :
    ∃ φ : Language.empty.Sentence,
      φ.quantifierRank = 1 ∧ φ.toPrenex.quantifierRank = 2 ∧
        φ.quantifierRank < φ.toPrenex.quantifierRank := by
  let ψ : Language.empty.Sentence :=
    ((&0 : Language.empty.Term (Empty ⊕ Fin 1)).bdEqual &0).ex
  refine ⟨ψ ⊓ ψ, ?_, ?_, ?_⟩
  · simp [ψ]
  · rw [quantifierRank_toPrenex_eq_quantifierCount]
    simp [ψ]
  · rw [quantifierRank_toPrenex_eq_quantifierCount]
    simp [ψ]

/-! ### Explicit prefix-and-matrix prenex normal forms -/

/-- A first-order quantifier symbol (`∃` or `∀`). -/
inductive Quantifier : Type
  /-- Existential quantifier `∃`. -/
  | ex : Quantifier
  /-- Universal quantifier `∀`. -/
  | all : Quantifier
  deriving DecidableEq, Repr

instance instFintypeQuantifier : Fintype Quantifier where
  elems := {.ex, .all}
  complete q := by cases q <;> simp

/-- De Morgan dual of a first-order quantifier (`∃ ↔ ∀`). -/
@[expose] def Quantifier.dual : Quantifier → Quantifier
  | .ex => .all
  | .all => .ex

@[simp, grind =]
theorem Quantifier.dual_ex : Quantifier.ex.dual = .all := rfl

@[simp, grind =]
theorem Quantifier.dual_all : Quantifier.all.dual = .ex := rfl

@[simp, grind =]
theorem Quantifier.dual_dual (q : Quantifier) : q.dual.dual = q := by
  cases q <;> rfl

/-- Apply a single quantifier symbol to the outermost bound variable of a bounded formula. -/
@[expose] def applyQuant {L : Language.{u, v}} {α : Type u'} {n : ℕ} :
    Quantifier → L.BoundedFormula α (n + 1) → L.BoundedFormula α n
  | .ex, φ => φ.ex
  | .all, φ => φ.all

@[simp, grind =]
theorem applyQuant_ex {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    (φ : L.BoundedFormula α (n + 1)) :
    applyQuant .ex φ = φ.ex := rfl

@[simp, grind =]
theorem applyQuant_all {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    (φ : L.BoundedFormula α (n + 1)) :
    applyQuant .all φ = φ.all := rfl

@[simp, grind =]
theorem quantifierCount_applyQuant {L : Language.{u, v}} {α : Type u'} {n : ℕ} (q : Quantifier)
    (φ : L.BoundedFormula α (n + 1)) :
    quantifierCount (applyQuant q φ) = quantifierCount φ + 1 := by
  cases q <;> simp

/-- A prenex `L`-formula with free variables `α`, `n` outer bound variables, and `r` explicit
quantifiers `Q₀ … Q_{r-1}` wrapping a quantifier-free matrix `θ`. -/
@[ext]
structure PrenexFormula (L : Language.{u, v}) (α : Type u') (n r : ℕ) where
  /-- The sequence of `r` quantifiers from outermost (`0`) to innermost (`r - 1`). -/
  prefixQ : Fin r → Quantifier
  /-- The inner matrix in `n + r` bound variables. -/
  matrix : L.BoundedFormula α (n + r)
  /-- Proof that `matrix` is quantifier-free. -/
  matrix_isQF : matrix.IsQF

/-- A prenex `L`-sentence with `r` quantifiers `Q₀ x₀ … Q_{r-1} x_{r-1} θ(x₀, …, x_{r-1})`. -/
abbrev PrenexSentence (L : Language.{u, v}) (r : ℕ) := PrenexFormula L Empty 0 r

namespace PrenexFormula

/-- Semantic evaluation of a quantifier prefix `Q : Fin r → Quantifier` over a relation
`P : (Fin r → M) → Prop`. -/
@[expose] def evalPrefix (M : Type w) :
    ∀ {r : ℕ}, (Fin r → Quantifier) → ((Fin r → M) → Prop) → Prop
  | 0, _, P => P Fin.elim0
  | _ + 1, Q, P => match Q 0 with
    | .ex => ∃ y : M, evalPrefix M (Q ∘ Fin.succ) (fun ys ↦ P (Fin.cons y ys))
    | .all => ∀ y : M, evalPrefix M (Q ∘ Fin.succ) (fun ys ↦ P (Fin.cons y ys))

@[simp, grind =]
theorem evalPrefix_zero (M : Type w) (Q : Fin 0 → Quantifier) (P : (Fin 0 → M) → Prop) :
    evalPrefix M Q P = P Fin.elim0 := rfl

/-- Step characterization of `evalPrefix` when the leading quantifier is `∃`. -/
theorem evalPrefix_succ_ex (M : Type w) {r : ℕ} (Q : Fin (r + 1) → Quantifier)
    (hQ : Q 0 = .ex) (P : (Fin (r + 1) → M) → Prop) :
    evalPrefix M Q P ↔ ∃ y : M, evalPrefix M (Q ∘ Fin.succ) (fun ys ↦ P (Fin.cons y ys)) := by
  simp only [evalPrefix, hQ]

/-- Step characterization of `evalPrefix` when the leading quantifier is `∀`. -/
theorem evalPrefix_succ_all (M : Type w) {r : ℕ} (Q : Fin (r + 1) → Quantifier)
    (hQ : Q 0 = .all) (P : (Fin (r + 1) → M) → Prop) :
    evalPrefix M Q P ↔ ∀ y : M, evalPrefix M (Q ∘ Fin.succ) (fun ys ↦ P (Fin.cons y ys)) := by
  simp only [evalPrefix, hQ]

/-- Congruence of `evalPrefix` under pointwise equivalence of predicates. -/
theorem evalPrefix_congr (M : Type w) :
    ∀ {r : ℕ} (Q : Fin r → Quantifier) {P₁ P₂ : (Fin r → M) → Prop},
      (∀ ys, P₁ ys ↔ P₂ ys) → (evalPrefix M Q P₁ ↔ evalPrefix M Q P₂)
  | 0, _, _, _, h => h Fin.elim0
  | _ + 1, Q, P₁, P₂, h => by
    cases hQ : Q 0
    · rw [evalPrefix_succ_ex M Q hQ, evalPrefix_succ_ex M Q hQ]
      exact exists_congr fun y ↦ evalPrefix_congr M (Q ∘ Fin.succ) fun ys ↦ h (Fin.cons y ys)
    · rw [evalPrefix_succ_all M Q hQ, evalPrefix_succ_all M Q hQ]
      exact forall_congr' fun y ↦ evalPrefix_congr M (Q ∘ Fin.succ) fun ys ↦ h (Fin.cons y ys)

/-- De Morgan law for `evalPrefix`: dualizing every quantifier negates the evaluated relation. -/
theorem evalPrefix_not (M : Type w) :
    ∀ {r : ℕ} (Q : Fin r → Quantifier) (P : (Fin r → M) → Prop),
      evalPrefix M (fun i ↦ (Q i).dual) (fun ys ↦ ¬ P ys) ↔ ¬ evalPrefix M Q P
  | 0, _, _ => Iff.rfl
  | _ + 1, Q, P => by
    have hcomp : (fun i ↦ ((Q ∘ Fin.succ) i).dual) = (fun i ↦ (Q i).dual) ∘ Fin.succ := rfl
    cases hQ : Q 0
    · rw [evalPrefix_succ_all M (fun i ↦ (Q i).dual) (by simp [hQ]),
        evalPrefix_succ_ex M Q hQ, not_exists]
      exact forall_congr' fun y ↦ by
        rw [← hcomp]
        exact evalPrefix_not M (Q ∘ Fin.succ) (fun ys ↦ P (Fin.cons y ys))
    · rw [evalPrefix_succ_ex M (fun i ↦ (Q i).dual) (by simp [hQ]),
        evalPrefix_succ_all M Q hQ, not_forall]
      exact exists_congr fun y ↦ by
        rw [← hcomp]
        exact evalPrefix_not M (Q ∘ Fin.succ) (fun ys ↦ P (Fin.cons y ys))

/-- Wrap a quantifier prefix `Q : Fin r → Quantifier` around a bounded formula in `n + r` bound
variables. -/
@[expose] def wrapPrefix {L : Language.{u, v}} {α : Type u'} :
    ∀ {n r : ℕ}, (Fin r → Quantifier) → L.BoundedFormula α (n + r) → L.BoundedFormula α n
  | _, 0, _, θ => θ
  | n, r + 1, Q, θ =>
    applyQuant (Q 0) (wrapPrefix (n := n + 1) (r := r) (Q ∘ Fin.succ)
      (θ.castLE (by omega)))

/-- The underlying `L.BoundedFormula` represented by a `PrenexFormula`. -/
@[expose] def toFormula {L : Language.{u, v}} {α : Type u'} {n r : ℕ}
    (ψ : PrenexFormula L α n r) : L.BoundedFormula α n :=
  wrapPrefix ψ.prefixQ ψ.matrix

/-- Wrapping a quantifier-free matrix with a prefix of length `r` produces a formula satisfying
`BoundedFormula.IsPrenex`. -/
theorem isPrenex_wrapPrefix {L : Language.{u, v}} {α : Type u'} :
    ∀ {n r : ℕ} (Q : Fin r → Quantifier) (θ : L.BoundedFormula α (n + r)),
      θ.IsQF → (wrapPrefix Q θ).IsPrenex
  | _, 0, _, _, hθ => hθ.isPrenex
  | n, r + 1, Q, θ, hθ => by
    have ih := isPrenex_wrapPrefix (n := n + 1) (r := r)
      (Q ∘ Fin.succ) (θ.castLE (by omega)) hθ.castLE
    cases hQ : Q 0
    · simpa only [wrapPrefix, hQ, applyQuant_ex] using ih.ex
    · simpa only [wrapPrefix, hQ, applyQuant_all] using ih.all

/-- Every `PrenexFormula` elaborates to a formula satisfying `BoundedFormula.IsPrenex`. -/
theorem isPrenex_toFormula {L : Language.{u, v}} {α : Type u'} {n r : ℕ}
    (ψ : PrenexFormula L α n r) : ψ.toFormula.IsPrenex :=
  isPrenex_wrapPrefix ψ.prefixQ ψ.matrix ψ.matrix_isQF

/-- Wrapping a quantifier-free matrix with `r` quantifiers produces exact quantifier count `r`. -/
theorem quantifierCount_wrapPrefix {L : Language.{u, v}} {α : Type u'} :
    ∀ {n r : ℕ} (Q : Fin r → Quantifier) (θ : L.BoundedFormula α (n + r)),
      θ.IsQF → quantifierCount (wrapPrefix Q θ) = r
  | _, 0, _, θ, hθ => (quantifierCount_eq_zero_iff_isQF (φ := θ)).mpr hθ
  | _, _ + 1, Q, θ, hθ => by
    simp only [wrapPrefix, quantifierCount_applyQuant]
    rw [quantifierCount_wrapPrefix (Q ∘ Fin.succ) _ hθ.castLE]

/-- The underlying `BoundedFormula` of `ψ : PrenexFormula L α n r` has exact quantifier count `r`.
-/
@[simp, grind =]
theorem quantifierCount_toFormula {L : Language.{u, v}} {α : Type u'} {n r : ℕ}
    (ψ : PrenexFormula L α n r) :
    quantifierCount ψ.toFormula = r :=
  quantifierCount_wrapPrefix ψ.prefixQ ψ.matrix ψ.matrix_isQF

/-- The underlying `BoundedFormula` of `ψ : PrenexFormula L α n r` has exact quantifier rank `r`.
-/
@[simp, grind =]
theorem quantifierRank_toFormula {L : Language.{u, v}} {α : Type u'} {n r : ℕ}
    (ψ : PrenexFormula L α n r) :
    ψ.toFormula.quantifierRank = r := by
  rw [← IsPrenex.quantifierCount_eq_quantifierRank ψ.isPrenex_toFormula, quantifierCount_toFormula]

/-- Concatenate `xs : Fin n → M` and `ys : Fin r → M` into `Fin (n + r) → M`. -/
@[expose] def appendVec {M : Type w} {n r : ℕ} (xs : Fin n → M) (ys : Fin r → M) :
    Fin (n + r) → M :=
  Fin.addCases xs ys

@[simp, grind =]
theorem appendVec_zero {M : Type w} {n : ℕ} (xs : Fin n → M) (ys : Fin 0 → M) :
    appendVec xs ys = xs := by
  ext i
  simp only [appendVec, Fin.addCases]
  split_ifs with h
  · exact congrArg xs (Fin.ext rfl)
  · exfalso; exact h i.isLt

/-- Reassociating `Fin.snoc` and `Fin.cons` inside `appendVec`. -/
theorem appendVec_snoc_cons {M : Type w} {n r : ℕ} (xs : Fin n → M) (y : M) (ys : Fin r → M) :
    appendVec (Fin.snoc xs y) ys ∘ Fin.cast (by omega : n + (r + 1) = n + 1 + r) =
      appendVec xs (Fin.cons y ys) := by
  ext i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · have hcast : Fin.cast (by omega : n + (r + 1) = n + 1 + r) (Fin.castAdd (r + 1) a) =
        Fin.castAdd r a.castSucc := by ext; rfl
    simp only [Function.comp_apply, hcast, appendVec, Fin.addCases_left, Fin.snoc_castSucc]
  · refine Fin.cases ?_ (fun b' ↦ ?_) b
    · have hcast : Fin.cast (by omega : n + (r + 1) = n + 1 + r) (Fin.natAdd n 0) =
          Fin.castAdd r (Fin.last n) := by ext; simp
      simp only [Function.comp_apply, hcast, appendVec, Fin.addCases_left, Fin.snoc_last,
        Fin.addCases_right, Fin.cons_zero]
    · have hcast : Fin.cast (by omega : n + (r + 1) = n + 1 + r) (Fin.natAdd n b'.succ) =
          Fin.natAdd (n + 1) b' := by ext; simp [Nat.add_assoc, Nat.add_comm 1]
      simp only [Function.comp_apply, hcast, appendVec, Fin.addCases_right, Fin.cons_succ]

/-- Symmetric form of `appendVec_snoc_cons`. -/
theorem appendVec_snoc_cons_symm {M : Type w} {n r : ℕ} (xs : Fin n → M) (y : M)
    (ys : Fin r → M) :
    appendVec xs (Fin.cons y ys) ∘ Fin.cast (by omega : n + 1 + r = n + (r + 1)) =
      appendVec (Fin.snoc xs y) ys := by
  ext i
  have h := congrFun (appendVec_snoc_cons xs y ys)
    (Fin.cast (by omega : n + 1 + r = n + (r + 1)) i)
  simpa using h.symm

/-- Satisfaction of `wrapPrefix Q θ` agrees with `evalPrefix` over `appendVec`. -/
theorem realize_wrapPrefix_iff {L : Language.{u, v}} {α : Type u'} {M : Type w} [L.Structure M]
    (v : α → M) :
    ∀ {n r : ℕ} (Q : Fin r → Quantifier) (θ : L.BoundedFormula α (n + r)) (xs : Fin n → M),
      (wrapPrefix Q θ).Realize v xs ↔ evalPrefix M Q (fun ys ↦ θ.Realize v (appendVec xs ys))
  | _, 0, _, θ, xs => by
    simp only [wrapPrefix, evalPrefix_zero, appendVec_zero]
  | n, r + 1, Q, θ, xs => by
    simp only [wrapPrefix]
    have hstep : ∀ y : M,
        (wrapPrefix (n := n + 1) (Q ∘ Fin.succ) (θ.castLE (by omega))).Realize v
          (Fin.snoc xs y) ↔
        evalPrefix M (Q ∘ Fin.succ)
          (fun ys ↦ θ.Realize v (appendVec xs (Fin.cons y ys))) := by
      intro y
      rw [realize_wrapPrefix_iff v (Q ∘ Fin.succ) (θ.castLE (by omega)) (Fin.snoc xs y)]
      refine evalPrefix_congr M (Q ∘ Fin.succ) fun ys ↦ ?_
      rw [BoundedFormula.realize_castLE_of_eq (by omega : n + (r + 1) = n + 1 + r)]
      rw [appendVec_snoc_cons]
    cases hQ : Q 0
    · rw [applyQuant_ex, BoundedFormula.realize_ex, evalPrefix_succ_ex M Q hQ]
      exact exists_congr hstep
    · rw [applyQuant_all, BoundedFormula.realize_all, evalPrefix_succ_all M Q hQ]
      exact forall_congr' hstep

/-- Satisfaction of `ψ.toFormula` agrees with `evalPrefix` applied to `ψ.prefixQ` and `ψ.matrix`.
-/
theorem realize_toFormula_iff {L : Language.{u, v}} {α : Type u'} {n r : ℕ}
    (ψ : PrenexFormula L α n r) {M : Type w} [L.Structure M] (v : α → M) (xs : Fin n → M) :
    ψ.toFormula.Realize v xs ↔
      evalPrefix M ψ.prefixQ (fun ys ↦ ψ.matrix.Realize v (appendVec xs ys)) :=
  realize_wrapPrefix_iff v ψ.prefixQ ψ.matrix xs

/-- Negate a `PrenexFormula` by dualizing every quantifier in its prefix and negating its matrix.
-/
def neg {L : Language.{u, v}} {α : Type u'} {n r : ℕ} (ψ : PrenexFormula L α n r) :
    PrenexFormula L α n r where
  prefixQ := fun i ↦ (ψ.prefixQ i).dual
  matrix := ∼ψ.matrix
  matrix_isQF := ψ.matrix_isQF.not

@[simp, grind =]
theorem neg_prefixQ {L : Language.{u, v}} {α : Type u'} {n r : ℕ} (ψ : PrenexFormula L α n r) :
    ψ.neg.prefixQ = fun i ↦ (ψ.prefixQ i).dual := by rfl

@[simp, grind =]
theorem neg_matrix {L : Language.{u, v}} {α : Type u'} {n r : ℕ} (ψ : PrenexFormula L α n r) :
    ψ.neg.matrix = ∼ψ.matrix := by rfl

/-- `ψ.neg` realizes the logical negation of `ψ`. -/
theorem realize_neg {L : Language.{u, v}} {α : Type u'} {n r : ℕ} (ψ : PrenexFormula L α n r)
    {M : Type w} [L.Structure M] (v : α → M) (xs : Fin n → M) :
    ψ.neg.toFormula.Realize v xs ↔ ¬ ψ.toFormula.Realize v xs := by
  rw [realize_toFormula_iff, realize_toFormula_iff]
  simp only [neg_prefixQ, neg_matrix, BoundedFormula.realize_not]
  exact evalPrefix_not M ψ.prefixQ _

/-- Re-index the prefix length of a `PrenexFormula` along `r₁ = r₂`. -/
def castPrefix {L : Language.{u, v}} {α : Type u'} {n r₁ r₂ : ℕ} (h : r₁ = r₂)
    (ψ : PrenexFormula L α n r₁) : PrenexFormula L α n r₂ :=
  h ▸ ψ

@[simp, grind =]
theorem castPrefix_rfl {L : Language.{u, v}} {α : Type u'} {n r : ℕ}
    (ψ : PrenexFormula L α n r) :
    ψ.castPrefix rfl = ψ := by rfl

@[simp]
theorem realize_castPrefix {L : Language.{u, v}} {α : Type u'} {n r₁ r₂ : ℕ} (h : r₁ = r₂)
    (ψ : PrenexFormula L α n r₁) {M : Type w} [L.Structure M] (v : α → M) (xs : Fin n → M) :
    (ψ.castPrefix h).toFormula.Realize v xs ↔ ψ.toFormula.Realize v xs := by
  subst h; rfl

/-- Prepend an outer quantifier `q` to a `PrenexFormula`. -/
def cons {L : Language.{u, v}} {α : Type u'} {n r : ℕ} (q : Quantifier)
    (ψ : PrenexFormula L α (n + 1) r) : PrenexFormula L α n (r + 1) where
  prefixQ := Fin.cases q ψ.prefixQ
  matrix := ψ.matrix.castLE (by omega)
  matrix_isQF := ψ.matrix_isQF.castLE

@[simp, grind =]
theorem cons_prefixQ {L : Language.{u, v}} {α : Type u'} {n r : ℕ} (q : Quantifier)
    (ψ : PrenexFormula L α (n + 1) r) :
    (ψ.cons q).prefixQ = Fin.cases q ψ.prefixQ := by rfl

@[simp, grind =]
theorem cons_matrix {L : Language.{u, v}} {α : Type u'} {n r : ℕ} (q : Quantifier)
    (ψ : PrenexFormula L α (n + 1) r) :
    (ψ.cons q).matrix = ψ.matrix.castLE (by omega) := by rfl

/-- `ψ.cons q` realizes `applyQuant q ψ.toFormula`. -/
theorem realize_cons {L : Language.{u, v}} {α : Type u'} {n r : ℕ} (q : Quantifier)
    (ψ : PrenexFormula L α (n + 1) r) {M : Type w} [L.Structure M] (v : α → M) (xs : Fin n → M) :
    (ψ.cons q).toFormula.Realize v xs ↔
      (applyQuant q ψ.toFormula).Realize v xs := by
  rw [realize_toFormula_iff]
  have hcast : ∀ y : M,
      evalPrefix M ψ.prefixQ (fun ys ↦
        (ψ.matrix.castLE (by omega : n + 1 + r ≤ n + (r + 1))).Realize v
          (appendVec xs (Fin.cons y ys))) ↔
      ψ.toFormula.Realize v (Fin.snoc xs y) := by
    intro y
    rw [realize_toFormula_iff]
    refine evalPrefix_congr M ψ.prefixQ fun ys ↦ ?_
    rw [BoundedFormula.realize_castLE_of_eq (by omega : n + 1 + r = n + (r + 1))]
    exact iff_of_eq (congrArg (ψ.matrix.Realize v) (appendVec_snoc_cons_symm xs y ys))
  cases q
  · simp only [cons_prefixQ, cons_matrix, evalPrefix, Fin.cases_zero, applyQuant_ex,
      BoundedFormula.realize_ex]
    exact exists_congr fun y ↦ by simpa [Function.comp_def] using hcast y
  · simp only [cons_prefixQ, cons_matrix, evalPrefix, Fin.cases_zero, applyQuant_all,
      BoundedFormula.realize_all]
    exact forall_congr' fun y ↦ by simpa [Function.comp_def] using hcast y

/-- Peel off the outermost quantifier from a `PrenexFormula` of prefix length `r + 1`. -/
def tail {L : Language.{u, v}} {α : Type u'} {n r : ℕ} (ψ : PrenexFormula L α n (r + 1)) :
    PrenexFormula L α (n + 1) r where
  prefixQ := ψ.prefixQ ∘ Fin.succ
  matrix := ψ.matrix.castLE (by omega)
  matrix_isQF := ψ.matrix_isQF.castLE

@[simp, grind =]
theorem tail_prefixQ {L : Language.{u, v}} {α : Type u'} {n r : ℕ}
    (ψ : PrenexFormula L α n (r + 1)) :
    ψ.tail.prefixQ = ψ.prefixQ ∘ Fin.succ := by rfl

@[simp, grind =]
theorem tail_matrix {L : Language.{u, v}} {α : Type u'} {n r : ℕ}
    (ψ : PrenexFormula L α n (r + 1)) :
    ψ.tail.matrix = ψ.matrix.castLE (by omega) := by rfl

/-- Decomposing satisfaction of `ψ : PrenexFormula L α n (r + 1)` into `ψ.prefixQ 0` and `ψ.tail`.
-/
theorem realize_tail_iff {L : Language.{u, v}} {α : Type u'} {n r : ℕ}
    (ψ : PrenexFormula L α n (r + 1)) {M : Type w} [L.Structure M] (v : α → M) (xs : Fin n → M) :
    ψ.toFormula.Realize v xs ↔ (applyQuant (ψ.prefixQ 0) ψ.tail.toFormula).Realize v xs := by
  rw [realize_toFormula_iff]
  have hcast : ∀ y : M,
      evalPrefix M (ψ.prefixQ ∘ Fin.succ)
        (fun ys ↦ ψ.matrix.Realize v (appendVec xs (Fin.cons y ys))) ↔
      ψ.tail.toFormula.Realize v (Fin.snoc xs y) := by
    intro y
    rw [realize_toFormula_iff]
    refine evalPrefix_congr M (ψ.prefixQ ∘ Fin.succ) fun ys ↦ ?_
    simp only [tail_matrix]
    rw [BoundedFormula.realize_castLE_of_eq (by omega : n + (r + 1) = n + 1 + r)]
    rw [appendVec_snoc_cons]
  cases hQ : ψ.prefixQ 0
  · rw [evalPrefix_succ_ex _ _ hQ, applyQuant_ex, BoundedFormula.realize_ex]
    exact exists_congr hcast
  · rw [evalPrefix_succ_all _ _ hQ, applyQuant_all, BoundedFormula.realize_all]
    exact forall_congr' hcast

/-- Insert an unused bound variable at slot `n` inside a `PrenexFormula`. -/
def liftOne {L : Language.{u, v}} {α : Type u'} {n r : ℕ} (ψ : PrenexFormula L α n r) :
    PrenexFormula L α (n + 1) r where
  prefixQ := ψ.prefixQ
  matrix := (ψ.matrix.liftAt 1 n).castLE (by omega)
  matrix_isQF := ψ.matrix_isQF.liftAt.castLE

@[simp, grind =]
theorem liftOne_prefixQ {L : Language.{u, v}} {α : Type u'} {n r : ℕ}
    (ψ : PrenexFormula L α n r) :
    ψ.liftOne.prefixQ = ψ.prefixQ := by rfl

@[simp, grind =]
theorem liftOne_matrix {L : Language.{u, v}} {α : Type u'} {n r : ℕ}
    (ψ : PrenexFormula L α n r) :
    ψ.liftOne.matrix = (ψ.matrix.liftAt 1 n).castLE (by omega) := by rfl

/-- `ψ.liftOne` ignores the bound variable at index `n`. -/
theorem realize_liftOne {L : Language.{u, v}} {α : Type u'} {n r : ℕ}
    (ψ : PrenexFormula L α n r) {M : Type w} [L.Structure M] (v : α → M)
    (xs : Fin (n + 1) → M) :
    ψ.liftOne.toFormula.Realize v xs ↔ ψ.toFormula.Realize v (xs ∘ Fin.castSucc) := by
  rw [realize_toFormula_iff, realize_toFormula_iff]
  refine evalPrefix_congr M ψ.prefixQ fun ys ↦ ?_
  simp only [liftOne_matrix]
  rw [BoundedFormula.realize_castLE_of_eq (by omega : n + r + 1 = n + 1 + r)]
  rw [BoundedFormula.realize_liftAt_one (by omega : n ≤ n + r)]
  refine iff_of_eq (congrArg (ψ.matrix.Realize v) ?_)
  ext i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · simp only [Function.comp_apply, appendVec, Fin.addCases_left]
    split_ifs with h
    · have h1 : Fin.cast (by omega : n + r + 1 = n + 1 + r)
          (Fin.castAdd r a).castSucc = Fin.castAdd r a.castSucc := by
        ext; rfl
      rw [h1, Fin.addCases_left]
    · exfalso; exact h a.isLt
  · simp only [Function.comp_apply, appendVec, Fin.addCases_right]
    split_ifs with h
    · exfalso
      have : n + b.1 < n := h
      omega
    · have h1 : Fin.cast (by omega : n + r + 1 = n + 1 + r)
          (Fin.natAdd n b).succ = Fin.natAdd (n + 1) b := by
        ext; simp [Nat.add_assoc, Nat.add_comm 1]
      rw [h1, Fin.addCases_right]

/-- Combine two prenex formulas under implication while preserving total quantifier count
`q₁ + q₂` (sound across all nonempty structures). -/
def prenexImp {L : Language.{u, v}} {α : Type u'} :
    ∀ {n q₁ q₂ : ℕ}, PrenexFormula L α n q₁ → PrenexFormula L α n q₂ →
      PrenexFormula L α n (q₁ + q₂)
  | _, 0, 0, p₁, p₂ => ⟨Fin.elim0, p₁.matrix.imp p₂.matrix, p₁.matrix_isQF.imp p₂.matrix_isQF⟩
  | _, q₁ + 1, q₂, p₁, p₂ =>
    ((prenexImp p₁.tail p₂.liftOne).cons (p₁.prefixQ 0).dual).castPrefix (by omega)
  | _, 0, q₂ + 1, p₁, p₂ =>
    ((prenexImp p₁.liftOne p₂.tail).cons (p₂.prefixQ 0)).castPrefix (by omega)

/-- On any nonempty `L`-structure `M`, `prenexImp p₁ p₂` is logically equivalent to
`p₁.toFormula.imp p₂.toFormula`. -/
theorem realize_prenexImp {L : Language.{u, v}} {α : Type u'} {M : Type w} [L.Structure M]
    [Nonempty M] (v : α → M) :
    ∀ {n q₁ q₂ : ℕ} (p₁ : PrenexFormula L α n q₁) (p₂ : PrenexFormula L α n q₂)
      (xs : Fin n → M),
      (prenexImp p₁ p₂).toFormula.Realize v xs ↔
        (p₁.toFormula.Realize v xs → p₂.toFormula.Realize v xs)
  | _, 0, 0, p₁, p₂, xs => by
    simp only [prenexImp, toFormula, wrapPrefix, BoundedFormula.realize_imp]
  | n, q₁ + 1, q₂, p₁, p₂, xs => by
    simp only [prenexImp, realize_castPrefix, realize_cons]
    rw [realize_tail_iff p₁]
    have ih : ∀ y : M, (prenexImp p₁.tail p₂.liftOne).toFormula.Realize v (Fin.snoc xs y) ↔
        (p₁.tail.toFormula.Realize v (Fin.snoc xs y) → p₂.toFormula.Realize v xs) := by
      intro y
      rw [realize_prenexImp v p₁.tail p₂.liftOne (Fin.snoc xs y), realize_liftOne]
      have hcomp : (Fin.snoc xs y ∘ Fin.castSucc) = xs := by ext i; simp
      rw [hcomp]
    cases hQ : p₁.prefixQ 0
    · simp only [Quantifier.dual_ex, applyQuant_all, applyQuant_ex, BoundedFormula.realize_all,
        BoundedFormula.realize_ex, exists_imp]
      exact forall_congr' fun y ↦ ih y
    · simp only [Quantifier.dual_all, applyQuant_ex, applyQuant_all, BoundedFormula.realize_ex,
        BoundedFormula.realize_all]
      constructor
      · rintro ⟨y, hy⟩ hall
        exact (ih y).mp hy (hall y)
      · intro himp
        by_cases hall : ∀ y : M, p₁.tail.toFormula.Realize v (Fin.snoc xs y)
        · obtain ⟨y₀⟩ := ‹Nonempty M›
          exact ⟨y₀, (ih y₀).mpr fun _ ↦ himp hall⟩
        · push Not at hall
          obtain ⟨y₀, hy₀⟩ := hall
          exact ⟨y₀, (ih y₀).mpr fun h ↦ absurd h hy₀⟩
  | n, 0, q₂ + 1, p₁, p₂, xs => by
    simp only [prenexImp, realize_castPrefix, realize_cons]
    rw [realize_tail_iff p₂]
    have ih : ∀ y : M, (prenexImp p₁.liftOne p₂.tail).toFormula.Realize v (Fin.snoc xs y) ↔
        (p₁.toFormula.Realize v xs → p₂.tail.toFormula.Realize v (Fin.snoc xs y)) := by
      intro y
      rw [realize_prenexImp v p₁.liftOne p₂.tail (Fin.snoc xs y), realize_liftOne]
      have hcomp : (Fin.snoc xs y ∘ Fin.castSucc) = xs := by ext i; simp
      rw [hcomp]
    cases hQ : p₂.prefixQ 0
    · simp only [applyQuant_ex, BoundedFormula.realize_ex]
      constructor
      · rintro ⟨y, hy⟩ hp₁
        exact ⟨y, (ih y).mp hy hp₁⟩
      · intro himp
        by_cases hp₁ : p₁.toFormula.Realize v xs
        · obtain ⟨y₀, hy₀⟩ := himp hp₁
          exact ⟨y₀, (ih y₀).mpr fun _ ↦ hy₀⟩
        · obtain ⟨y₀⟩ := ‹Nonempty M›
          exact ⟨y₀, (ih y₀).mpr fun h ↦ absurd h hp₁⟩
    · simp only [applyQuant_all, BoundedFormula.realize_all]
      constructor
      · intro h hp₁ y
        exact (ih y).mp (h y) hp₁
      · intro h y
        exact (ih y).mpr (fun hp₁ ↦ h hp₁ y)

/-- Convert any bounded formula `φ` into an equivalent `PrenexFormula` of exact prefix length
`quantifierCount φ`. -/
def ofBoundedFormula {L : Language.{u, v}} {α : Type u'} :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n), PrenexFormula L α n (quantifierCount φ)
  | _, .falsum => ⟨Fin.elim0, .falsum, .falsum⟩
  | _, .equal t₁ t₂ => ⟨Fin.elim0, .equal t₁ t₂, (BoundedFormula.IsAtomic.equal t₁ t₂).isQF⟩
  | _, .rel R ts => ⟨Fin.elim0, .rel R ts, (BoundedFormula.IsAtomic.rel R ts).isQF⟩
  | _, .imp φ ψ => prenexImp (ofBoundedFormula φ) (ofBoundedFormula ψ)
  | _, .all φ => (ofBoundedFormula φ).cons .all

/-- On any nonempty `L`-structure `M`, `(ofBoundedFormula φ).toFormula` is logically equivalent to
`φ`. -/
theorem realize_ofBoundedFormula {L : Language.{u, v}} {α : Type u'} {M : Type w} [L.Structure M]
    [Nonempty M] (v : α → M) :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n) (xs : Fin n → M),
      (ofBoundedFormula φ).toFormula.Realize v xs ↔ φ.Realize v xs
  | _, .falsum, _ => by rw [ofBoundedFormula, toFormula]; rfl
  | _, .equal _ _, _ => by rw [ofBoundedFormula, toFormula]; rfl
  | _, .rel _ _, _ => by rw [ofBoundedFormula, toFormula]; rfl
  | _, .imp φ ψ, xs => by
    change (prenexImp (ofBoundedFormula φ) (ofBoundedFormula ψ)).toFormula.Realize v xs ↔ _
    rw [realize_prenexImp, realize_ofBoundedFormula v φ xs, realize_ofBoundedFormula v ψ xs,
      BoundedFormula.realize_imp]
  | _, .all φ, xs => by
    change ((ofBoundedFormula φ).cons .all).toFormula.Realize v xs ↔ _
    rw [realize_cons, applyQuant_all, BoundedFormula.realize_all]
    exact forall_congr' fun y ↦ realize_ofBoundedFormula v φ (Fin.snoc xs y)

/-- Pad a `PrenexFormula` with `d` dummy universal quantifiers. -/
def padAdd {L : Language.{u, v}} {α : Type u'} {n q : ℕ} (d : ℕ)
    (ψ : PrenexFormula L α n q) : PrenexFormula L α n (q + d) :=
  match d with
  | 0 => ψ
  | d + 1 => (padAdd d ψ).liftOne.cons .all

@[simp, grind =]
theorem padAdd_zero {L : Language.{u, v}} {α : Type u'} {n q : ℕ}
    (ψ : PrenexFormula L α n q) :
    ψ.padAdd 0 = ψ := by rfl

@[simp, grind =]
theorem padAdd_succ {L : Language.{u, v}} {α : Type u'} {n q : ℕ} (d : ℕ)
    (ψ : PrenexFormula L α n q) :
    ψ.padAdd (d + 1) = (ψ.padAdd d).liftOne.cons .all := by rfl

/-- Padding with `d` dummy universal quantifiers preserves truth on every nonempty structure. -/
theorem realize_padAdd {L : Language.{u, v}} {α : Type u'} {M : Type w} [L.Structure M]
    [Nonempty M] (v : α → M) :
    ∀ {n q : ℕ} (d : ℕ) (ψ : PrenexFormula L α n q) (xs : Fin n → M),
      (padAdd d ψ).toFormula.Realize v xs ↔ ψ.toFormula.Realize v xs
  | _, _, 0, _, _ => Iff.rfl
  | _, _, d + 1, ψ, xs => by
    simp only [padAdd_succ, realize_cons, applyQuant_all, BoundedFormula.realize_all,
      realize_liftOne]
    have hcomp : ∀ y : M, (Fin.snoc xs y ∘ Fin.castSucc) = xs := fun _ ↦ by ext i; simp
    simp only [hcomp, realize_padAdd v d ψ xs]
    exact forall_const M

/-- Pad a `PrenexFormula` of prefix length `q` to target length `r` given `q ≤ r`. -/
def padTo {L : Language.{u, v}} {α : Type u'} {n q r : ℕ} (h : q ≤ r)
    (ψ : PrenexFormula L α n q) : PrenexFormula L α n r :=
  (ψ.padAdd (r - q)).castPrefix (Nat.add_sub_of_le h)

/-- `ψ.padTo h` preserves truth on every nonempty structure. -/
theorem realize_padTo {L : Language.{u, v}} {α : Type u'} {n q r : ℕ} (h : q ≤ r)
    (ψ : PrenexFormula L α n q) {M : Type w} [L.Structure M] [Nonempty M] (v : α → M)
    (xs : Fin n → M) :
    (ψ.padTo h).toFormula.Realize v xs ↔ ψ.toFormula.Realize v xs := by
  rw [padTo, realize_castPrefix, realize_padAdd]

/-- Every sentence `φ` with `quantifierCount φ ≤ r` is equivalent across all nonempty
`L`-structures to a `PrenexSentence L r` of exact quantifier count `r`. -/
theorem exists_prenexSentence_of_quantifierCount_le {L : Language.{u, v}} {r : ℕ} (φ : L.Sentence)
    (hφ : quantifierCount φ ≤ r) :
    ∃ ψ : PrenexSentence L r,
      ∀ (M : Type w) [L.Structure M] [Nonempty M], M ⊨ ψ.toFormula ↔ M ⊨ φ := by
  refine ⟨(ofBoundedFormula φ).padTo hφ, fun M _ _ ↦ ?_⟩
  simp only [Sentence.Realize, Formula.Realize]
  exact (realize_padTo hφ (ofBoundedFormula φ) default default).trans
    (realize_ofBoundedFormula default φ default)

end PrenexFormula

-- Non-vacuity benchmark on a two-quantifier nontrivial sentence `∃ x, ∀ y, x = y` over `Bool`.
private theorem nonvacuity_prenex_bool :
    let _ : Language.empty.Structure Bool := Language.emptyStructure
    let φ : Language.empty.Sentence := ((&0).bdEqual (&1)).all.ex
    quantifierCount φ = 2 ∧
      (BoundedFormula.Realize (M := Bool) (PrenexFormula.ofBoundedFormula φ).toFormula
        Empty.elim Fin.elim0 ↔
        BoundedFormula.Realize (M := Bool) φ Empty.elim Fin.elim0) ∧
      ¬ BoundedFormula.Realize (M := Bool) φ Empty.elim Fin.elim0 := by
  let _ : Language.empty.Structure Bool := Language.emptyStructure
  refine ⟨by simp, PrenexFormula.realize_ofBoundedFormula Empty.elim _ Fin.elim0, ?_⟩
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_bdEqual]
  decide

/-! ### Extensions to the canonical $\Sigma_n / \Pi_n$ alternation hierarchy -/

/-- Bounded existential quantifier block `.exs` preserves syntactic $\Sigma_{k+1}$. -/
theorem isSigma_exs {L : Language.{u, v}} {α : Type u'} {k : ℕ} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n},
      BoundedFormula.IsSigma (k + 1) φ → BoundedFormula.IsSigma (k + 1) φ.exs
  | 0, _, h => h
  | _ + 1, φ, h => isSigma_exs (φ := φ.ex) h.ex

/-- Bounded universal quantifier block `.alls` preserves syntactic $\Pi_{k+1}$. -/
theorem isPi_alls {L : Language.{u, v}} {α : Type u'} {k : ℕ} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n},
      BoundedFormula.IsPi (k + 1) φ → BoundedFormula.IsPi (k + 1) φ.alls
  | 0, _, h => h
  | _ + 1, φ, h => isPi_alls (φ := φ.all) h.all

/-- Level $\Sigma_1$ coincides exactly with Mathlib's `BoundedFormula.IsExistential`. -/
theorem isSigma_one_iff_isExistential {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    {φ : L.BoundedFormula α n} :
    BoundedFormula.IsSigma 1 φ ↔ φ.IsExistential := by
  constructor
  · intro h
    change BoundedFormula.IsSigmaSucc (fun _ ψ ↦ BoundedFormula.IsPi 0 ψ) φ at h
    induction h with
    | base h => exact h.isExistential
    | ex _ ih => exact ih.ex
  · intro h
    induction h with
    | of_isQF hqf => exact hqf.isSigma 1
    | ex _ ih => exact ih.ex

/-- Level $\Pi_1$ coincides exactly with Mathlib's `BoundedFormula.IsUniversal`. -/
theorem isPi_one_iff_isUniversal {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    {φ : L.BoundedFormula α n} :
    BoundedFormula.IsPi 1 φ ↔ φ.IsUniversal := by
  constructor
  · intro h
    change BoundedFormula.IsPiSucc (fun _ ψ ↦ BoundedFormula.IsSigma 0 ψ) φ at h
    induction h with
    | base h => exact h.isUniversal
    | all _ ih => exact ih.all
  · intro h
    induction h with
    | of_isQF hqf => exact hqf.isPi 1
    | all _ ih => exact ih.all

/-- Characterization of $\Pi_2$ sentences as universal closures of existential formulas. -/
theorem isPi_two_iff_exists_isExistential_alls {L : Language.{u, v}} {α : Type u'}
    {φ : L.Formula α} :
    BoundedFormula.IsPi 2 φ ↔
      ∃ (m : ℕ) (ψ : L.BoundedFormula α m), ψ.IsExistential ∧ φ = ψ.alls := by
  constructor
  · intro h
    have haux : ∀ {n : ℕ} {χ : L.BoundedFormula α n},
        BoundedFormula.IsPiSucc (fun _ ψ ↦ BoundedFormula.IsSigma 1 ψ) χ →
          ∃ (m : ℕ) (ψ : L.BoundedFormula α (n + m)), ψ.IsExistential ∧ χ.alls = ψ.alls := by
      intro n χ hχ
      induction hχ with
      | base h' => exact ⟨0, _, isSigma_one_iff_isExistential.mp h', rfl⟩
      | @all n' ψ _ ih =>
        obtain ⟨m, θ, hθ, hEq⟩ := ih
        refine ⟨m + 1, θ.castLE (by omega), hθ.castLE, ?_⟩
        have hcast : ∀ {a b : ℕ} (hab : a = b) (η : L.BoundedFormula α a),
            (η.castLE hab.le).alls = η.alls := by
          rintro a _ rfl η; simp
        change ψ.alls = (θ.castLE (by omega)).alls
        rw [hEq]
        exact (hcast (by omega) θ).symm
    obtain ⟨m, ψ, hψ, hEq⟩ := haux h
    have hcast : ∀ {a b : ℕ} (hab : a = b) (η : L.BoundedFormula α a),
        (η.castLE hab.le).alls = η.alls := by
      rintro a _ rfl η; simp
    refine ⟨m, ψ.castLE (by omega), hψ.castLE, ?_⟩
    rw [hcast (by omega) ψ]
    exact hEq
  · rintro ⟨m, ψ, hψ, rfl⟩
    exact isPi_alls (isSigma_one_iff_isExistential.mpr hψ).isPi_succ

private lemma isSigma_and_isPi_onBoundedFormula {L : Language.{u, v}} {L' : Language.{u', u''}}
    {α : Type w} (g : L →ᴸ L') : ∀ k : ℕ,
    (∀ {n : ℕ} {φ : L.BoundedFormula α n},
      BoundedFormula.IsSigma k φ → BoundedFormula.IsSigma k (g.onBoundedFormula φ)) ∧
    (∀ {n : ℕ} {φ : L.BoundedFormula α n},
      BoundedFormula.IsPi k φ → BoundedFormula.IsPi k (g.onBoundedFormula φ))
  | 0 => ⟨fun hφ ↦ hφ.onBoundedFormula g, fun hφ ↦ hφ.onBoundedFormula g⟩
  | k + 1 =>
    let ih := isSigma_and_isPi_onBoundedFormula g k
    ⟨fun hφ ↦ BoundedFormula.IsSigmaSucc.recOn hφ
        (fun h ↦ (ih.2 h).isSigma_succ)
        (fun {n} ψ _ ihEx ↦ by
          have hon : g.onBoundedFormula ψ.ex = (g.onBoundedFormula ψ).ex := rfl
          rw [hon]; exact ihEx.ex),
     fun hφ ↦ BoundedFormula.IsPiSucc.recOn hφ
        (fun h ↦ (ih.1 h).isPi_succ)
        (fun _ ihAll ↦ ihAll.all)⟩

/-- Language homomorphisms preserve syntactic $\Sigma_k$. -/
theorem isSigma_onBoundedFormula {L : Language.{u, v}} {L' : Language.{u', u''}}
    {α : Type w} {k n : ℕ} {φ : L.BoundedFormula α n}
    (h : BoundedFormula.IsSigma k φ) (g : L →ᴸ L') :
    BoundedFormula.IsSigma k (g.onBoundedFormula φ) :=
  (isSigma_and_isPi_onBoundedFormula g k).1 h

/-- Language homomorphisms preserve syntactic $\Pi_k$. -/
theorem isPi_onBoundedFormula {L : Language.{u, v}} {L' : Language.{u', u''}}
    {α : Type w} {k n : ℕ} {φ : L.BoundedFormula α n}
    (h : BoundedFormula.IsPi k φ) (g : L →ᴸ L') :
    BoundedFormula.IsPi k (g.onBoundedFormula φ) :=
  (isSigma_and_isPi_onBoundedFormula g k).2 h

/-- Every prenex formula belongs to $\Sigma_{\mathrm{qr}(\varphi)} \cup \Pi_{\mathrm{qr}(\varphi)}$,
and in particular to both $\Sigma_{\mathrm{qr}(\varphi)+1}$ and $\Pi_{\mathrm{qr}(\varphi)+1}$. -/
theorem isSigma_or_isPi_quantifierRank_of_isPrenex {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsPrenex) :
    BoundedFormula.IsSigma φ.quantifierRank φ ∨ BoundedFormula.IsPi φ.quantifierRank φ := by
  induction hφ with
  | of_isQF hqf =>
    left; rw [hqf.quantifierRank_eq_zero]; exact hqf
  | all _ ih =>
    right; rw [quantifierRank_all]
    rcases ih with hS | hP
    · exact hS.isPi_succ.all
    · exact (hP.mono (Nat.le_succ _)).all
  | ex _ ih =>
    left; rw [quantifierRank_ex]
    rcases ih with hS | hP
    · exact (hS.mono (Nat.le_succ _)).ex
    · exact hP.isSigma_succ.ex

-- Non-vacuity and strict-separation witnesses for the canonical alternation hierarchy: there exist
-- concrete sentences witnessing `IsSigma 1 ∧ ¬ IsQF`, `IsPi 1 ∧ ¬ IsQF`, and
-- `IsPi 2 ∧ ¬ IsPi 1`.
private theorem exists_alternationHierarchy_witnesses :
    (∃ φ : Language.empty.Sentence, BoundedFormula.IsSigma 1 φ ∧ ¬ φ.IsQF) ∧
    (∃ φ : Language.empty.Sentence, BoundedFormula.IsPi 1 φ ∧ ¬ φ.IsQF) ∧
    (∃ φ : Language.empty.Sentence,
      BoundedFormula.IsPi 2 φ ∧ ¬ BoundedFormula.IsPi 1 φ) := by
  let eq0 : Language.empty.BoundedFormula Empty 1 :=
    (&0 : Language.empty.Term (Empty ⊕ Fin 1)).bdEqual &0
  let eq1 : Language.empty.BoundedFormula Empty 2 :=
    (&0 : Language.empty.Term (Empty ⊕ Fin 2)).bdEqual &1
  refine ⟨⟨eq0.ex, ?_, BoundedFormula.not_ex_isQF eq0⟩,
    ⟨eq0.all, ?_, BoundedFormula.not_all_isQF eq0⟩,
    ⟨eq1.ex.all, ?_, ?_⟩⟩
  · exact ((IsAtomic.equal _ _).isQF.isSigma 1).ex
  · exact ((IsAtomic.equal _ _).isQF.isPi 1).all
  · exact (((IsAtomic.equal _ _).isQF.isSigma 1).ex.isPi_succ).all
  · intro hPi1
    have hU : eq1.ex.all.IsUniversal := isPi_one_iff_isUniversal.mp hPi1
    cases hU with
    | of_isQF hqf => exact BoundedFormula.not_all_isQF _ hqf
    | all hU' =>
      cases hU' with
      | of_isQF hqf => exact BoundedFormula.not_ex_isQF _ hqf

/-! ### Finiteness of rank-bounded formulas over finite relational signatures -/

/-- **Finite-Relational Rank-Bounded Finiteness Theorem**: over any finite relational signature
`L`, `BoundedFormula.semanticSetoid L k m` has finite quotient, and there exists a single finite set
`S` of formulas of rank at most `k` representing every rank-`≤ k` formula across all structures
in any universe `Type w`. -/
theorem finiteRelational_rankBounded_finitelyManyEquiv
    (L : Language.{u, v}) [L.IsRelational] [Finite (Σ l, L.Relations l)] (k m : ℕ) :
    Finite (Quotient (BoundedFormula.semanticSetoid L k m)) ∧
      ∃ S : Finset (L.BoundedFormula Empty m),
        (∀ ψ ∈ S, ψ.quantifierRank ≤ k) ∧
        ∀ φ : L.BoundedFormula Empty m, φ.quantifierRank ≤ k →
          ∃ ψ ∈ S, ∀ (M : Type w) [L.Structure M] (a : Fin m → M),
            φ.Realize Empty.elim a ↔ ψ.Realize Empty.elim a := by
  classical
  have hFin : Finite (Quotient (BoundedFormula.semanticSetoid L k m)) :=
    BoundedFormula.instFiniteQuotientSemanticSetoid k m
  refine ⟨hFin, ?_⟩
  let _ : Fintype (Quotient (BoundedFormula.semanticSetoid L k m)) := Fintype.ofFinite _
  let rep : Quotient (BoundedFormula.semanticSetoid L k m) →
      {φ : L.BoundedFormula Empty m // φ.quantifierRank ≤ k} :=
    fun q => Quotient.out q
  refine ⟨Finset.univ.image (fun q => (rep q).1), ?_, ?_⟩
  · intro ψ hψ
    rcases Finset.mem_image.mp hψ with ⟨q, _, rfl⟩
    exact (rep q).2
  · intro φ hφ
    let q : Quotient (BoundedFormula.semanticSetoid L k m) := Quotient.mk _ ⟨φ, hφ⟩
    refine ⟨(rep q).1, Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩, ?_⟩
    have hEq : (BoundedFormula.semanticSetoid L k m).r ⟨φ, hφ⟩ (rep q) :=
      (BoundedFormula.semanticSetoid L k m).symm (Quotient.exact (Quotient.out_eq q))
    exact (BoundedFormula.semanticSetoid_iff_forall_univ.{u, v, w}).mp hEq

/-! ### Rank-$k$ Hintikka characteristic formulas and rank-$k$ type partition -/

/-- **Hintikka Formula Rank-$k$ Type Isolation Theorem**: over a finite relational signature, a
tuple `b : Fin m → N` realizes `L.hintikkaFormula k a` if and only if `a` and `b` have the same
rank-`k` $m$-type (`L.BoundedRankEquiv k a b`). -/
theorem hintikkaFormula_isolatesRankKType_iff
    {L : Language.{u, v}} [L.IsRelational] [Finite (Σ l, L.Relations l)]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {k m : ℕ} (a : Fin m → M) (b : Fin m → N) :
    (L.hintikkaFormula k a).Realize Empty.elim b ↔ L.BoundedRankEquiv k a b := by
  rw [L.realize_hintikkaFormula_iff_bfEquiv.{u, v, w, w', 0},
    L.bfEquiv_natCast_iff_boundedRankEquiv.{u, v, w, w', 0}]

/-- Disjointness of distinct rank-`k` Hintikka types: if `a` and `b` are not rank-`k` equivalent,
no tuple in any structure simultaneously realizes both Hintikka formulas. -/
theorem hintikkaFormula_mutuallyExclusive
    {L : Language.{u, v}} [L.IsRelational] [Finite (Σ l, L.Relations l)]
    {M : Type w} {N : Type w'} {P : Type u''}
    [L.Structure M] [L.Structure N] [L.Structure P]
    {k m : ℕ} {a : Fin m → M} {b : Fin m → N}
    (hneq : ¬ L.BoundedRankEquiv k a b) (c : Fin m → P) :
    ¬ ((L.hintikkaFormula k a).Realize Empty.elim c ∧
       (L.hintikkaFormula k b).Realize Empty.elim c) := by
  rintro ⟨ha, hb⟩
  rw [hintikkaFormula_isolatesRankKType_iff] at ha hb
  exact hneq (ha.trans hb.symm)

/-- **Hintikka Disjunction Partition Theorem**: every formula `φ` of quantifier rank at most `k`
in `m` free variables over a finite relational signature is logically equivalent across all
structures in any universe `Type w` to a finite disjunction of realized rank-`k` Hintikka
characteristic formulas `L.hintikkaFormula k q`. -/
theorem exists_finset_hintikkaDisjunction_iff
    {L : Language.{u, v}} [L.IsRelational] [Finite (Σ l, L.Relations l)]
    {k m : ℕ} {φ : L.BoundedFormula Empty m} (hφ : φ.quantifierRank ≤ k) :
    ∃ S : Finset (L.BoundedFormula Empty m),
      (∀ χ ∈ S, χ.quantifierRank ≤ k ∧
        ∃ (Q : Type) (_ : L.Structure Q) (q : Fin m → Q), χ = L.hintikkaFormula k q) ∧
      ∀ (N : Type w) [L.Structure N] (b : Fin m → N),
        φ.Realize Empty.elim b ↔ ∃ χ ∈ S, χ.Realize Empty.elim b := by
  classical
  obtain ⟨C, hCfin, hCeq, hCiff⟩ := L.exists_hintikkaCode_set_realize_iff.{u, v, w} hφ
  let S : Finset (L.BoundedFormula Empty m) := hCfin.toFinset.image HintikkaCode.toFormula
  refine ⟨S, ?_, ?_⟩
  · intro χ hχ
    rcases Finset.mem_image.mp hχ with ⟨c, hc, rfl⟩
    have hc' : c ∈ φ.realizedHintikkaCodes k := by
      rw [← hCeq]
      exact (Set.Finite.mem_toFinset hCfin).mp hc
    rw [BoundedFormula.realizedHintikkaCodes_def] at hc'
    rcases hc' with ⟨Q, instQ, q, rfl, _⟩
    exact ⟨HintikkaCode.quantifierRank_toFormula_le _,
      ⟨Q, instQ, q, rfl⟩⟩
  · intro N _ b
    rw [hCiff N b, BoundedFormula.realize_iSup]
    constructor
    · rintro ⟨⟨c, hc⟩, hreal⟩
      exact ⟨c.toFormula,
        Finset.mem_image.mpr ⟨c, (Set.Finite.mem_toFinset hCfin).mpr hc, rfl⟩,
        hreal⟩
    · rintro ⟨χ, hχ, hreal⟩
      rcases Finset.mem_image.mp hχ with ⟨c, hc, rfl⟩
      exact ⟨⟨c, (Set.Finite.mem_toFinset hCfin).mp hc⟩, hreal⟩

-- Concrete non-vacuity and separation witness for Hintikka characteristic formulas in the empty
-- signature: the rank-`2` Hintikka sentence of `Fin 2` holds in `Fin 3`, whereas its rank-`3`
-- Hintikka sentence separates `Fin 2` from `Fin 3`.
private theorem exists_hintikkaFormula_separation_witness :
    @Sentence.Realize Language.empty (Fin 3) Language.emptyStructure
      (@hintikkaFormula Language.empty _ _ (Fin 2) Language.emptyStructure 2 0 Fin.elim0) ∧
    ¬ @Sentence.Realize Language.empty (Fin 3) Language.emptyStructure
      (@hintikkaFormula Language.empty _ _ (Fin 2) Language.emptyStructure 3 0 Fin.elim0) := by
  let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
  let _ : Language.empty.Structure (Fin 3) := Language.emptyStructure
  constructor
  · rw [Sentence.Realize, Formula.Realize]
    convert (hintikkaFormula_isolatesRankKType_iff (M := Fin 2) (N := Fin 3)
      Fin.elim0 Fin.elim0).mpr boundedRankEquiv_two_fin_two_fin_three
  · intro h
    rw [Sentence.Realize, Formula.Realize] at h
    have h' : (@hintikkaFormula Language.empty _ _ (Fin 2) Language.emptyStructure 3 0
        Fin.elim0).Realize (Empty.elim : Empty → Fin 3) (Fin.elim0 : Fin 0 → Fin 3) := by
      convert h
    exact not_boundedRankEquiv_three_fin_two_fin_three
      ((hintikkaFormula_isolatesRankKType_iff (M := Fin 2) (N := Fin 3)
        Fin.elim0 Fin.elim0).mp h')

end

end PaperLib.ModelTheory.HintikkaEFPreservation
