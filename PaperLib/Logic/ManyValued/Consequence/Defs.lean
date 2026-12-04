module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Order.Closure

import Mathlib.Data.Finset.Insert

/-!
# Abstract Consequence Relations, Tarski's Closure Isomorphism, and `q`-Consequence

This module develops the foundational set-theoretic theory of abstract consequence relations and
quasi-consequence operators over an arbitrary formula carrier `L : Type u` (proved under standard
Lean axioms):

1. **Consequence relations and complete lattice structure**: bundled set-to-formula entailment
   relations `PaperLib.ConsequenceRel L`, their consequence operators
   `PaperLib.ConsequenceRel.conseq` and entailment predicates `PaperLib.ConsequenceRel.entails`,
   and the pointwise `CompleteLattice (PaperLib.ConsequenceRel L)` ordered by inclusion of
   entailments.
2. **Structural axioms**: reflexivity (`PaperLib.ConsequenceRel.IsReflexive`), monotonicity
   (`PaperLib.ConsequenceRel.IsMonotone`), transitivity or cut
   (`PaperLib.ConsequenceRel.IsTransitive`), Tarskian consequence
   (`PaperLib.ConsequenceRel.IsTarskian`), and finitariness (`PaperLib.ConsequenceRel.IsFinitary`),
   together with operator-level characterizations and lattice permanence under infima.
3. **Purely reflexive consequence and Tarski's closure-operator isomorphism**: the least reflexive
   (and least Tarskian) consequence relation `PaperLib.ConsequenceRel.purelyReflexive L`, the scoped
   pointwise partial order `PaperLib.ConsequenceRel.instPartialOrderClosureOperator`
   (`PaperLib.ConsequenceRel.closureOperator_le_def`), mutual conversions
   `PaperLib.ConsequenceRel.ofClosureOperator` and
   `PaperLib.ConsequenceRel.IsTarskian.toClosureOperator`, and the canonical order isomorphism
   `PaperLib.ConsequenceRel.tarskianOrderIsoClosureOperator` between Tarskian consequence relations
   on `L` and `ClosureOperator (Set L)`.
4. **Malinowski's `q`-consequence operators**: bundled monotone set operators
   `PaperLib.QConsequenceOp L` satisfying the quasi-closure identity `W (Γ ∪ W Γ) = W Γ`,
   sub-idempotence `W (W Γ) ⊆ W Γ`, monotonicity and transitivity of the induced entailment
   `PaperLib.QConsequenceOp.toConsequenceRel`, characterization of reflexivity and Tarskianity via
   extensivity `∀ Γ, Γ ⊆ W Γ`, and non-reflexive constant `q`-consequence counterexamples
   `PaperLib.QConsequenceOp.const S₀` for `S₀ ≠ Set.univ`.

## Main definitions

- `PaperLib.ConsequenceRel`, `PaperLib.ConsequenceRel.conseq`, `PaperLib.ConsequenceRel.entails`,
  `PaperLib.ConsequenceRel.ofRel`, `PaperLib.ConsequenceRel.instCompleteLattice`: abstract
  consequence relations, their set-to-formula entailment predicates, and their complete lattice.
- `PaperLib.ConsequenceRel.IsReflexive`, `PaperLib.ConsequenceRel.IsMonotone`,
  `PaperLib.ConsequenceRel.IsTransitive`, `PaperLib.ConsequenceRel.IsTarskian`,
  `PaperLib.ConsequenceRel.IsFinitary`, `PaperLib.ConsequenceRel.IsTheory`: structural axioms and
  deductively closed theories on consequence relations.
- `PaperLib.ConsequenceRel.purelyReflexive`, `PaperLib.ConsequenceRel.ofSetOp`,
  `PaperLib.ConsequenceRel.orderIsoSetOp`,
  `PaperLib.ConsequenceRel.instPartialOrderClosureOperator`,
  `PaperLib.ConsequenceRel.ofClosureOperator`,
  `PaperLib.ConsequenceRel.IsTarskian.toClosureOperator`,
  `PaperLib.ConsequenceRel.tarskianOrderIsoClosureOperator`: purely reflexive consequence, the
  ambient operator order isomorphism `PaperLib.ConsequenceRel L ≃o (Set L → Set L)`, and Tarski's
  restricted order isomorphism
  `{ R : PaperLib.ConsequenceRel L // R.IsTarskian } ≃o ClosureOperator (Set L)`.
- `PaperLib.QConsequenceOp`, `PaperLib.QConsequenceOp.mk'`,
  `PaperLib.QConsequenceOp.ofClosureOperator`, `PaperLib.QConsequenceOp.toClosureOperator`,
  `PaperLib.QConsequenceOp.const`, `PaperLib.QConsequenceOp.toConsequenceRel`: Malinowski's
  `q`-consequence operators, closure bridges, constant operators, and induced consequence relations.

## Main results

- `PaperLib.ConsequenceRel.IsReflexive.isTransitive_iff_conseq_idem`,
  `PaperLib.ConsequenceRel.isTarskian_iff_conseq`, `PaperLib.ConsequenceRel.isTarskian_sInf`,
  `PaperLib.ConsequenceRel.IsFinitary.isMonotone`: operator-level characterizations of Tarskian
  consequence, infimum permanence, and monotonicity of finitary relations.
- `PaperLib.ConsequenceRel.isTarskian_purelyReflexive`,
  `PaperLib.ConsequenceRel.isFinitary_purelyReflexive`,
  `PaperLib.ConsequenceRel.purelyReflexive_le_iff`,
  `PaperLib.ConsequenceRel.ofClosureOperator_le_ofClosureOperator_iff`,
  `PaperLib.ConsequenceRel.tarskianOrderIsoClosureOperator`: minimality of purely reflexive
  consequence and Tarski's closure-operator isomorphism.
- `PaperLib.QConsequenceOp.apply_idem_subset`,
  `PaperLib.QConsequenceOp.isMonotone_toConsequenceRel`,
  `PaperLib.QConsequenceOp.isTransitive_toConsequenceRel`,
  `PaperLib.QConsequenceOp.isTarskian_toConsequenceRel_iff`,
  `PaperLib.QConsequenceOp.isReflexive_toConsequenceRel_const_iff`,
  `PaperLib.QConsequenceOp.isTarskian_toConsequenceRel_const_iff`,
  `PaperLib.QConsequenceOp.not_isReflexive_toConsequenceRel_const`,
  `PaperLib.QConsequenceOp.not_isTarskian_toConsequenceRel_const`: sub-idempotence, induced
  monotonicity and cut, Tarskianity criterion, and non-reflexive constant counterexamples.

## References

- R. Wójcicki, *Theory of Logical Calculi*, Kluwer Academic Publishers, Dordrecht (1988),
  DOI: `10.1007/978-94-015-6942-2`.
- G. Malinowski, *Q-consequence operation*, Reports on Mathematical Logic (1990).
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, Cambridge University Press
  (2002), DOI: `10.1017/cbo9780511809088`, ISBN `0-521-78451-4`.
-/

public section

universe u

namespace PaperLib

/-! ### Abstract consequence relations and complete lattice structure -/

/-- An abstract set-to-formula consequence relation on a carrier `L` of formulas, represented by
its consequence operator `conseq : Set L → Set L`. -/
structure ConsequenceRel (L : Type u) : Type u where
  /-- Consequence operator `Γ ↦ { α : L | Γ ⊢ α }` underlying the consequence relation. -/
  conseq : Set L → Set L

namespace ConsequenceRel

section ClosureOrder

/-- Pointwise partial order on `ClosureOperator α`: `c₁ ≤ c₂` iff `∀ x, c₁ x ≤ c₂ x`, scoped to
`PaperLib.ConsequenceRel`. -/
scoped instance instPartialOrderClosureOperator {α : Type u} [PartialOrder α] :
    PartialOrder (ClosureOperator α) where
  le c₁ c₂ := ∀ x, c₁ x ≤ c₂ x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ x := (h₁₂ x).trans (h₂₃ x)
  le_antisymm _ _ h₁₂ h₂₁ := ClosureOperator.ext _ _ fun x ↦ (h₁₂ x).antisymm (h₂₁ x)

/-- Pointwise characterization of `c₁ ≤ c₂` on `ClosureOperator α`. -/
@[scoped grind =]
theorem closureOperator_le_def {α : Type u} [PartialOrder α] {c₁ c₂ : ClosureOperator α} :
    c₁ ≤ c₂ ↔ ∀ x, c₁ x ≤ c₂ x := Iff.rfl

end ClosureOrder

section Basic

variable {L : Type u}

/-- Construct a `ConsequenceRel L` from a binary set-to-formula entailment relation
`r : Set L → L → Prop`. -/
@[expose]
def ofRel (r : Set L → L → Prop) : ConsequenceRel L :=
  ⟨fun Γ ↦ { α : L | r Γ α }⟩

/-- Set-to-formula entailment relation `Γ ⊢ α` induced by `R`, defined by `α ∈ R.conseq Γ`. -/
@[expose]
def entails (R : ConsequenceRel L) (Γ : Set L) (α : L) : Prop :=
  α ∈ R.conseq Γ

/-- Definitional unfolding of `PaperLib.ConsequenceRel.entails`. -/
theorem entails_def (R : ConsequenceRel L) (Γ : Set L) (α : L) :
    R.entails Γ α = (α ∈ R.conseq Γ) := rfl

/-- Entailment in `ofRel r` is `r Γ α`. -/
@[simp, grind =]
theorem ofRel_entails (r : Set L → L → Prop) (Γ : Set L) (α : L) :
    (ofRel r).entails Γ α ↔ r Γ α := Iff.rfl

/-- Consequence set of `ofRel r` at `Γ` is `{ α : L | r Γ α }`. -/
@[simp, grind =]
theorem conseq_ofRel (r : Set L → L → Prop) (Γ : Set L) :
    (ofRel r).conseq Γ = { α : L | r Γ α } := rfl

/-- Two consequence relations are equal if they agree on all entailment pairs `(Γ, α)`. -/
@[ext]
theorem ext {R₁ R₂ : ConsequenceRel L} (h : ∀ Γ α, R₁.entails Γ α ↔ R₂.entails Γ α) :
    R₁ = R₂ := by
  cases R₁; cases R₂; congr 1; funext Γ; exact Set.ext (h Γ)

/-- Definitional unfolding of `PaperLib.ConsequenceRel.conseq`. -/
theorem conseq_def (R : ConsequenceRel L) (Γ : Set L) :
    R.conseq Γ = { α : L | R.entails Γ α } := rfl

/-- Membership in `R.conseq Γ` is equivalent to entailment `R.entails Γ α`. -/
@[simp, grind =]
theorem mem_conseq_iff {R : ConsequenceRel L} {Γ : Set L} {α : L} :
    α ∈ R.conseq Γ ↔ R.entails Γ α := Iff.rfl

/-- `R.conseq Γ = Set.univ` holds if and only if `Γ` entails every formula of `L`. -/
theorem conseq_eq_univ_iff {R : ConsequenceRel L} {Γ : Set L} :
    R.conseq Γ = Set.univ ↔ ∀ α : L, R.entails Γ α := Set.eq_univ_iff_forall

/-- `R.conseq Γ ≠ Set.univ` holds if and only if some formula of `L` is not entailed by `Γ`. -/
theorem conseq_ne_univ_iff {R : ConsequenceRel L} {Γ : Set L} :
    R.conseq Γ ≠ Set.univ ↔ ∃ α : L, ¬ R.entails Γ α := by
  rw [ne_eq, conseq_eq_univ_iff, not_forall]

/-- Two consequence relations are equal if their consequence operators agree on every set. -/
theorem ext_conseq {R₁ R₂ : ConsequenceRel L} (h : ∀ Γ, R₁.conseq Γ = R₂.conseq Γ) : R₁ = R₂ :=
  ConsequenceRel.ext fun Γ α ↦ Set.ext_iff.mp (h Γ) α

/-- Equality of induced consequence operators is equivalent to equality of consequence
relations. -/
@[simp]
theorem conseq_inj {R₁ R₂ : ConsequenceRel L} : R₁.conseq = R₂.conseq ↔ R₁ = R₂ :=
  ⟨fun h ↦ ext_conseq (congrFun h), fun h ↦ h ▸ rfl⟩

/-- Pointwise complete lattice structure on `ConsequenceRel L`, ordered by entailment inclusion
(`R₁ ≤ R₂ ↔ ∀ Γ α, R₁.entails Γ α → R₂.entails Γ α`). -/
instance instCompleteLattice : CompleteLattice (ConsequenceRel L) where
  le R₁ R₂ := ∀ Γ α, R₁.entails Γ α → R₂.entails Γ α
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ Γ α h := h₂₃ Γ α (h₁₂ Γ α h)
  le_antisymm _ _ h₁₂ h₂₁ := ConsequenceRel.ext fun Γ α ↦ ⟨h₁₂ Γ α, h₂₁ Γ α⟩
  sup R₁ R₂ := ⟨fun Γ ↦ R₁.conseq Γ ∪ R₂.conseq Γ⟩
  le_sup_left _ _ _ _ := Or.inl
  le_sup_right _ _ _ _ := Or.inr
  sup_le _ _ _ h₁ h₂ Γ α h := h.elim (h₁ Γ α) (h₂ Γ α)
  inf R₁ R₂ := ⟨fun Γ ↦ R₁.conseq Γ ∩ R₂.conseq Γ⟩
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ Γ α h := ⟨h₁ Γ α h, h₂ Γ α h⟩
  sSup S := ofRel fun Γ α ↦ ∃ R ∈ S, R.entails Γ α
  isLUB_sSup _ := ⟨fun R hR _ _ h ↦ ⟨R, hR, h⟩, fun _ hU Γ α ⟨R, hR, h⟩ ↦ hU hR Γ α h⟩
  sInf S := ofRel fun Γ α ↦ ∀ R ∈ S, R.entails Γ α
  isGLB_sInf _ := ⟨fun R hR _ _ h ↦ h R hR, fun _ hL Γ α h R hR ↦ hL hR Γ α h⟩
  top := ⟨fun _ ↦ Set.univ⟩
  le_top _ _ _ _ := trivial
  bot := ⟨fun _ ↦ ∅⟩
  bot_le _ _ _ h := False.elim h

/-- Default consequence relation on `L` (the empty entailment `⊥`). -/
instance instInhabited : Inhabited (ConsequenceRel L) := ⟨⊥⟩

/-- Pointwise characterization of the partial order on `ConsequenceRel L`. -/
@[grind =]
theorem le_iff {R₁ R₂ : ConsequenceRel L} :
    R₁ ≤ R₂ ↔ ∀ Γ α, R₁.entails Γ α → R₂.entails Γ α := Iff.rfl

/-- Ordering of consequence relations via pointwise inclusion of consequence sets. -/
theorem le_iff_conseq_subset {R₁ R₂ : ConsequenceRel L} :
    R₁ ≤ R₂ ↔ ∀ Γ, R₁.conseq Γ ⊆ R₂.conseq Γ := Iff.rfl

/-- The bottom consequence relation `⊥` entails no formula from any premise set. -/
@[simp, grind .]
theorem bot_entails (Γ : Set L) (α : L) : ¬ (⊥ : ConsequenceRel L).entails Γ α := id

/-- The top consequence relation `⊤` entails every formula from every premise set. -/
@[simp, grind .]
theorem top_entails (Γ : Set L) (α : L) : (⊤ : ConsequenceRel L).entails Γ α := trivial

/-- Pointwise join of consequence relations is disjunction of entailments. -/
@[simp, grind =]
theorem sup_entails (R₁ R₂ : ConsequenceRel L) (Γ : Set L) (α : L) :
    (R₁ ⊔ R₂).entails Γ α ↔ R₁.entails Γ α ∨ R₂.entails Γ α := Iff.rfl

/-- Pointwise meet of consequence relations is conjunction of entailments. -/
@[simp, grind =]
theorem inf_entails (R₁ R₂ : ConsequenceRel L) (Γ : Set L) (α : L) :
    (R₁ ⊓ R₂).entails Γ α ↔ R₁.entails Γ α ∧ R₂.entails Γ α := Iff.rfl

/-- Pointwise supremum `sSup S` of a set of consequence relations. -/
@[simp, grind =]
theorem sSup_entails (S : Set (ConsequenceRel L)) (Γ : Set L) (α : L) :
    (sSup S).entails Γ α ↔ ∃ R ∈ S, R.entails Γ α := Iff.rfl

/-- Pointwise infimum `sInf S` of a set of consequence relations. -/
@[simp, grind =]
theorem sInf_entails (S : Set (ConsequenceRel L)) (Γ : Set L) (α : L) :
    (sInf S).entails Γ α ↔ ∀ R ∈ S, R.entails Γ α := Iff.rfl

/-- Indexed supremum `⨆ i, f i` of a family of consequence relations. -/
@[simp, grind =]
theorem iSup_entails {ι : Sort*} (f : ι → ConsequenceRel L) (Γ : Set L) (α : L) :
    (⨆ i, f i).entails Γ α ↔ ∃ i, (f i).entails Γ α := by simp [iSup]

/-- Indexed infimum `⨅ i, f i` of a family of consequence relations. -/
@[simp, grind =]
theorem iInf_entails {ι : Sort*} (f : ι → ConsequenceRel L) (Γ : Set L) (α : L) :
    (⨅ i, f i).entails Γ α ↔ ∀ i, (f i).entails Γ α := by simp [iInf]

/-- Consequence set of `⊥` is always empty. -/
@[simp, grind =]
theorem conseq_bot (Γ : Set L) : (⊥ : ConsequenceRel L).conseq Γ = ∅ := rfl

/-- Consequence set of `⊤` is always `Set.univ`. -/
@[simp, grind =]
theorem conseq_top (Γ : Set L) : (⊤ : ConsequenceRel L).conseq Γ = Set.univ := rfl

/-- Consequence set of `R₁ ⊔ R₂` is the union of consequence sets. -/
@[simp, grind =]
theorem conseq_sup (R₁ R₂ : ConsequenceRel L) (Γ : Set L) :
    (R₁ ⊔ R₂).conseq Γ = R₁.conseq Γ ∪ R₂.conseq Γ := rfl

/-- Consequence set of `R₁ ⊓ R₂` is the intersection of consequence sets. -/
@[simp, grind =]
theorem conseq_inf (R₁ R₂ : ConsequenceRel L) (Γ : Set L) :
    (R₁ ⊓ R₂).conseq Γ = R₁.conseq Γ ∩ R₂.conseq Γ := rfl

/-- Consequence set of `sSup S` is the bounded union of consequence sets over `R ∈ S`. -/
@[simp, grind =]
theorem conseq_sSup (S : Set (ConsequenceRel L)) (Γ : Set L) :
    (sSup S).conseq Γ = ⋃ R ∈ S, R.conseq Γ := by ext; simp

/-- Consequence set of `sInf S` is the bounded intersection of consequence sets over `R ∈ S`. -/
@[simp, grind =]
theorem conseq_sInf (S : Set (ConsequenceRel L)) (Γ : Set L) :
    (sInf S).conseq Γ = ⋂ R ∈ S, R.conseq Γ := by ext; simp

/-- Consequence set of `⨆ i, f i` is the indexed union of consequence sets. -/
@[simp, grind =]
theorem conseq_iSup {ι : Sort*} (f : ι → ConsequenceRel L) (Γ : Set L) :
    (⨆ i, f i).conseq Γ = ⋃ i, (f i).conseq Γ := by ext; simp

/-- Consequence set of `⨅ i, f i` is the indexed intersection of consequence sets. -/
@[simp, grind =]
theorem conseq_iInf {ι : Sort*} (f : ι → ConsequenceRel L) (Γ : Set L) :
    (⨅ i, f i).conseq Γ = ⋂ i, (f i).conseq Γ := by ext; simp

end Basic

/-! ### Structural axioms on `ConsequenceRel L` -/

section Axioms

variable {L : Type u}

/-- A consequence relation `R` is **reflexive** (extensive) if every `α ∈ Γ` is entailed by `Γ`. -/
@[expose]
def IsReflexive (R : ConsequenceRel L) : Prop :=
  ∀ ⦃Γ : Set L⦄ ⦃α : L⦄, α ∈ Γ → R.entails Γ α

/-- Definitional unfolding of `PaperLib.ConsequenceRel.IsReflexive`. -/
theorem isReflexive_def (R : ConsequenceRel L) :
    R.IsReflexive = ∀ ⦃Γ : Set L⦄ ⦃α : L⦄, α ∈ Γ → R.entails Γ α := rfl

/-- Equivalence unfolding `PaperLib.ConsequenceRel.IsReflexive`. -/
@[grind =]
theorem isReflexive_iff {R : ConsequenceRel L} :
    R.IsReflexive ↔ ∀ ⦃Γ : Set L⦄ ⦃α : L⦄, α ∈ Γ → R.entails Γ α := Iff.rfl

/-- Reflexivity of `R` is equivalent to extensivity `∀ Γ, Γ ⊆ R.conseq Γ`. -/
theorem isReflexive_iff_subset_conseq {R : ConsequenceRel L} :
    R.IsReflexive ↔ ∀ Γ, Γ ⊆ R.conseq Γ := Iff.rfl

/-- Extensivity `Γ ⊆ R.conseq Γ` of a reflexive consequence relation. -/
theorem IsReflexive.subset_conseq {R : ConsequenceRel L} (hR : R.IsReflexive) (Γ : Set L) :
    Γ ⊆ R.conseq Γ := fun _ hα ↦ hR hα

/-- Under a reflexive consequence relation, membership `α ∈ Γ` yields `R.entails Γ α`. -/
theorem IsReflexive.entails_of_mem {R : ConsequenceRel L} (hR : R.IsReflexive) {Γ : Set L}
    {α : L} (hα : α ∈ Γ) : R.entails Γ α := hR hα

/-- Arbitrary infima `sInf S` preserve reflexivity of consequence relations. -/
theorem isReflexive_sInf {S : Set (ConsequenceRel L)} (hS : ∀ R ∈ S, R.IsReflexive) :
    (sInf S).IsReflexive := fun _ _ hα R hR ↦ hS R hR hα

/-- A consequence relation `R` is **monotone** if expanding the premise set preserves entailment. -/
@[expose]
def IsMonotone (R : ConsequenceRel L) : Prop :=
  ∀ ⦃Γ Δ : Set L⦄, Γ ⊆ Δ → ∀ ⦃α : L⦄, R.entails Γ α → R.entails Δ α

/-- Definitional unfolding of `PaperLib.ConsequenceRel.IsMonotone`. -/
theorem isMonotone_def (R : ConsequenceRel L) :
    R.IsMonotone = ∀ ⦃Γ Δ : Set L⦄, Γ ⊆ Δ → ∀ ⦃α : L⦄, R.entails Γ α → R.entails Δ α := rfl

/-- Equivalence unfolding `PaperLib.ConsequenceRel.IsMonotone`. -/
@[grind =]
theorem isMonotone_iff {R : ConsequenceRel L} :
    R.IsMonotone ↔ ∀ ⦃Γ Δ : Set L⦄, Γ ⊆ Δ → ∀ ⦃α : L⦄, R.entails Γ α → R.entails Δ α := Iff.rfl

/-- Monotonicity of `R` is equivalent to `Monotone R.conseq`. -/
theorem isMonotone_iff_monotone_conseq {R : ConsequenceRel L} :
    R.IsMonotone ↔ Monotone R.conseq := Iff.rfl

/-- The consequence operator `R.conseq` of a monotone consequence relation is monotone. -/
theorem IsMonotone.monotone_conseq {R : ConsequenceRel L} (hR : R.IsMonotone) :
    Monotone R.conseq := hR

/-- Inclusion `Γ ⊆ Δ` implies `R.conseq Γ ⊆ R.conseq Δ` when `R` is monotone. -/
theorem IsMonotone.conseq_mono {R : ConsequenceRel L} (hR : R.IsMonotone) {Γ Δ : Set L}
    (h : Γ ⊆ Δ) : R.conseq Γ ⊆ R.conseq Δ := hR h

/-- Weakening of premises for a monotone consequence relation. -/
theorem IsMonotone.entails_of_subset {R : ConsequenceRel L} (hR : R.IsMonotone) {Γ Δ : Set L}
    (h : Γ ⊆ Δ) {α : L} (hα : R.entails Γ α) : R.entails Δ α := hR h hα

/-- Arbitrary infima `sInf S` preserve monotonicity of consequence relations. -/
theorem isMonotone_sInf {S : Set (ConsequenceRel L)} (hS : ∀ R ∈ S, R.IsMonotone) :
    (sInf S).IsMonotone := fun _ _ h _ hα R hR ↦ hS R hR h (hα R hR)

/-- A consequence relation `R` is **transitive** (satisfies **cut**) if whenever `Γ` entails every
formula in `Δ` and `Δ` entails `α`, `Γ` entails `α`. -/
@[expose]
def IsTransitive (R : ConsequenceRel L) : Prop :=
  ∀ ⦃Γ Δ : Set L⦄ ⦃α : L⦄, (∀ σ ∈ Δ, R.entails Γ σ) → R.entails Δ α → R.entails Γ α

/-- Definitional unfolding of `PaperLib.ConsequenceRel.IsTransitive`. -/
theorem isTransitive_def (R : ConsequenceRel L) :
    R.IsTransitive =
      ∀ ⦃Γ Δ : Set L⦄ ⦃α : L⦄, (∀ σ ∈ Δ, R.entails Γ σ) → R.entails Δ α → R.entails Γ α := rfl

/-- Equivalence unfolding `PaperLib.ConsequenceRel.IsTransitive`. -/
@[grind =]
theorem isTransitive_iff {R : ConsequenceRel L} :
    R.IsTransitive ↔
      ∀ ⦃Γ Δ : Set L⦄ ⦃α : L⦄, (∀ σ ∈ Δ, R.entails Γ σ) → R.entails Δ α → R.entails Γ α :=
  Iff.rfl

/-- Transitivity of `R` is equivalent to `∀ Γ Δ, Δ ⊆ R.conseq Γ → R.conseq Δ ⊆ R.conseq Γ`. -/
theorem isTransitive_iff_conseq_subset {R : ConsequenceRel L} :
    R.IsTransitive ↔ ∀ Γ Δ, Δ ⊆ R.conseq Γ → R.conseq Δ ⊆ R.conseq Γ :=
  ⟨fun hR _ _ hΔ _ hα ↦ hR hΔ hα, fun h _ _ _ hΔ hα ↦ h _ _ hΔ hα⟩

/-- Under a transitive consequence relation, `Δ ⊆ R.conseq Γ` implies `R.conseq Δ ⊆ R.conseq Γ`. -/
theorem IsTransitive.conseq_subset {R : ConsequenceRel L} (hR : R.IsTransitive) {Γ Δ : Set L}
    (h : Δ ⊆ R.conseq Γ) : R.conseq Δ ⊆ R.conseq Γ := fun _ hα ↦ hR h hα

/-- Under a transitive consequence relation, `R.conseq (R.conseq Γ) ⊆ R.conseq Γ` for all `Γ`. -/
theorem IsTransitive.conseq_conseq_subset {R : ConsequenceRel L} (hR : R.IsTransitive)
    (Γ : Set L) : R.conseq (R.conseq Γ) ⊆ R.conseq Γ := hR.conseq_subset Set.Subset.rfl

/-- Arbitrary infima `sInf S` preserve transitivity of consequence relations. -/
theorem isTransitive_sInf {S : Set (ConsequenceRel L)} (hS : ∀ R ∈ S, R.IsTransitive) :
    (sInf S).IsTransitive :=
  fun _ _ _ hΔ hα R hR ↦ hS R hR (fun σ hσ ↦ hΔ σ hσ R hR) (hα R hR)

/-- A consequence relation `R` is **Tarskian** if it is reflexive, monotone, and transitive. -/
@[expose]
def IsTarskian (R : ConsequenceRel L) : Prop :=
  R.IsReflexive ∧ R.IsMonotone ∧ R.IsTransitive

/-- Definitional unfolding of `PaperLib.ConsequenceRel.IsTarskian`. -/
theorem isTarskian_def (R : ConsequenceRel L) :
    R.IsTarskian = (R.IsReflexive ∧ R.IsMonotone ∧ R.IsTransitive) := rfl

/-- Equivalence unfolding `PaperLib.ConsequenceRel.IsTarskian`. -/
@[grind =]
theorem isTarskian_iff {R : ConsequenceRel L} :
    R.IsTarskian ↔ R.IsReflexive ∧ R.IsMonotone ∧ R.IsTransitive := Iff.rfl

/-- Every Tarskian consequence relation is reflexive. -/
theorem IsTarskian.isReflexive {R : ConsequenceRel L} (hR : R.IsTarskian) : R.IsReflexive := hR.1

/-- Every Tarskian consequence relation is monotone. -/
theorem IsTarskian.isMonotone {R : ConsequenceRel L} (hR : R.IsTarskian) : R.IsMonotone := hR.2.1

/-- Every Tarskian consequence relation is transitive. -/
theorem IsTarskian.isTransitive {R : ConsequenceRel L} (hR : R.IsTarskian) : R.IsTransitive :=
  hR.2.2

/-- Idempotence of the consequence operator of a Tarskian consequence relation:
`R.conseq (R.conseq Γ) = R.conseq Γ` for every `Γ : Set L`. -/
theorem IsTarskian.conseq_idem {R : ConsequenceRel L} (hR : R.IsTarskian) (Γ : Set L) :
    R.conseq (R.conseq Γ) = R.conseq Γ :=
  Set.Subset.antisymm (hR.isTransitive.conseq_conseq_subset Γ)
    (hR.isReflexive.subset_conseq (R.conseq Γ))

/-- For a reflexive and monotone consequence relation `R`, transitivity is equivalent to idempotence
`R.conseq (R.conseq Γ) = R.conseq Γ` for every `Γ : Set L`. -/
theorem IsReflexive.isTransitive_iff_conseq_idem {R : ConsequenceRel L} (hR : R.IsReflexive)
    (hM : R.IsMonotone) :
    R.IsTransitive ↔ ∀ Γ : Set L, R.conseq (R.conseq Γ) = R.conseq Γ :=
  ⟨fun hT ↦ IsTarskian.conseq_idem ⟨hR, hM, hT⟩,
   fun hidem Γ _ _ hΔ hα ↦ (hidem Γ).subset (hM.conseq_mono (fun _ hσ ↦ hΔ _ hσ) hα)⟩

/-- Tarski's operator characterization: `R` is Tarskian if and only if `R.conseq` is extensive,
monotone, and satisfies `R.conseq (R.conseq Γ) ⊆ R.conseq Γ` for all `Γ : Set L`. -/
theorem isTarskian_iff_conseq {R : ConsequenceRel L} :
    R.IsTarskian ↔
      (∀ Γ, Γ ⊆ R.conseq Γ) ∧ Monotone R.conseq ∧ ∀ Γ, R.conseq (R.conseq Γ) ⊆ R.conseq Γ :=
  ⟨fun hR ↦ ⟨hR.isReflexive.subset_conseq, hR.isMonotone.monotone_conseq,
    hR.isTransitive.conseq_conseq_subset⟩,
   fun ⟨hrefl, hmono, hidem⟩ ↦
    ⟨hrefl, hmono, fun Γ _ _ hΔ hα ↦ hidem Γ (hmono (fun _ hσ ↦ hΔ _ hσ) hα)⟩⟩

/-- Arbitrary infima `sInf S` preserve Tarskianity of consequence relations. -/
theorem isTarskian_sInf {S : Set (ConsequenceRel L)} (hS : ∀ R ∈ S, R.IsTarskian) :
    (sInf S).IsTarskian :=
  ⟨isReflexive_sInf fun R hR ↦ (hS R hR).isReflexive,
    isMonotone_sInf fun R hR ↦ (hS R hR).isMonotone,
    isTransitive_sInf fun R hR ↦ (hS R hR).isTransitive⟩

/-- A consequence relation `R` is **finitary** (algebraic/compact) if entailment from `Γ` is
equivalent to entailment from some finite subset `Δ : Finset L` with `(↑Δ : Set L) ⊆ Γ`. -/
@[expose]
def IsFinitary (R : ConsequenceRel L) : Prop :=
  ∀ ⦃Γ : Set L⦄ ⦃α : L⦄, R.entails Γ α ↔ ∃ Δ : Finset L, (↑Δ : Set L) ⊆ Γ ∧ R.entails (↑Δ) α

/-- Definitional unfolding of `PaperLib.ConsequenceRel.IsFinitary`. -/
theorem isFinitary_def (R : ConsequenceRel L) :
    R.IsFinitary =
      ∀ ⦃Γ : Set L⦄ ⦃α : L⦄,
        R.entails Γ α ↔ ∃ Δ : Finset L, (↑Δ : Set L) ⊆ Γ ∧ R.entails (↑Δ) α := rfl

/-- Equivalence unfolding `PaperLib.ConsequenceRel.IsFinitary`. -/
@[grind =]
theorem isFinitary_iff {R : ConsequenceRel L} :
    R.IsFinitary ↔
      ∀ ⦃Γ : Set L⦄ ⦃α : L⦄,
        R.entails Γ α ↔ ∃ Δ : Finset L, (↑Δ : Set L) ⊆ Γ ∧ R.entails (↑Δ) α := Iff.rfl

/-- Every finitary consequence relation is monotone. -/
theorem IsFinitary.isMonotone {R : ConsequenceRel L} (hR : R.IsFinitary) : R.IsMonotone :=
  fun _ _ hΓΔ _ hα ↦ (hR.mp hα).elim fun Δ ⟨hΔ, hΔα⟩ ↦ hR.mpr ⟨Δ, hΔ.trans hΓΔ, hΔα⟩

/-- The empty consequence relation `⊥` is finitary. -/
@[simp]
theorem isFinitary_bot : (⊥ : ConsequenceRel L).IsFinitary :=
  fun _ _ ↦ ⟨fun h ↦ False.elim h, fun ⟨_, _, h⟩ ↦ h⟩

/-- The trivial consequence relation `⊤` is finitary. -/
@[simp]
theorem isFinitary_top : (⊤ : ConsequenceRel L).IsFinitary :=
  fun _ _ ↦ ⟨fun _ ↦ ⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h), trivial⟩, fun _ ↦ trivial⟩

/-- A subset `T : Set L` is a deductively closed **theory** of `R` if `R.conseq T ⊆ T`. -/
@[expose]
def IsTheory (R : ConsequenceRel L) (T : Set L) : Prop :=
  R.conseq T ⊆ T

/-- Definitional unfolding of `PaperLib.ConsequenceRel.IsTheory`. -/
theorem isTheory_def (R : ConsequenceRel L) (T : Set L) :
    R.IsTheory T = (R.conseq T ⊆ T) := rfl

/-- Equivalence unfolding `PaperLib.ConsequenceRel.IsTheory`. -/
@[simp, grind =]
theorem isTheory_iff {R : ConsequenceRel L} {T : Set L} :
    R.IsTheory T ↔ R.conseq T ⊆ T := Iff.rfl

/-- Under a reflexive consequence relation `R`, `R.IsTheory T` is equivalent to `R.conseq T = T`. -/
theorem IsReflexive.isTheory_iff_conseq_eq {R : ConsequenceRel L} (hR : R.IsReflexive)
    {T : Set L} : R.IsTheory T ↔ R.conseq T = T :=
  ⟨fun h ↦ Set.Subset.antisymm h (hR.subset_conseq T), fun h ↦ h.subset⟩

/-- Under a transitive consequence relation `R`, every consequence set `R.conseq Γ` is an
`R`-theory. -/
theorem IsTransitive.isTheory_conseq {R : ConsequenceRel L} (hR : R.IsTransitive) (Γ : Set L) :
    R.IsTheory (R.conseq Γ) :=
  hR.conseq_conseq_subset Γ

end Axioms

/-! ### Purely reflexive consequence and Tarski's closure-operator isomorphism -/

section TarskiIsomorphism

/-- The **purely reflexive** (identity) consequence relation on `L`, in which `Γ` entails `α` if
and only if `α ∈ Γ`. -/
@[expose]
def purelyReflexive (L : Type u) : ConsequenceRel L := ⟨fun Γ ↦ Γ⟩

/-- Definitional unfolding of `PaperLib.ConsequenceRel.purelyReflexive`. -/
theorem purelyReflexive_def (L : Type u) :
    purelyReflexive L = ofRel (fun Γ α ↦ α ∈ Γ) := rfl

variable {L : Type u}

/-- Entailment in `purelyReflexive L` is set membership `α ∈ Γ`. -/
@[simp, grind =]
theorem purelyReflexive_entails {Γ : Set L} {α : L} :
    (purelyReflexive L).entails Γ α ↔ α ∈ Γ := Iff.rfl

/-- The consequence operator of `purelyReflexive L` is the identity on `Set L`. -/
@[simp, grind =]
theorem conseq_purelyReflexive (Γ : Set L) : (purelyReflexive L).conseq Γ = Γ := rfl

/-- `purelyReflexive L` is reflexive. -/
@[simp]
theorem isReflexive_purelyReflexive : (purelyReflexive L).IsReflexive := fun _ _ h ↦ h

/-- `purelyReflexive L` is monotone. -/
@[simp]
theorem isMonotone_purelyReflexive : (purelyReflexive L).IsMonotone := fun _ _ h _ hα ↦ h hα

/-- `purelyReflexive L` is transitive. -/
@[simp]
theorem isTransitive_purelyReflexive : (purelyReflexive L).IsTransitive :=
  fun _ _ _ hΔ hα ↦ hΔ _ hα

/-- `purelyReflexive L` is Tarskian. -/
theorem isTarskian_purelyReflexive : (purelyReflexive L).IsTarskian :=
  ⟨isReflexive_purelyReflexive, isMonotone_purelyReflexive, isTransitive_purelyReflexive⟩

/-- `purelyReflexive L` is finitary, witnessed by singleton subsets `{α}`. -/
@[simp]
theorem isFinitary_purelyReflexive : (purelyReflexive L).IsFinitary :=
  fun _ α ↦
    ⟨fun hα ↦ ⟨{α}, fun _ hx ↦ (Finset.mem_singleton.mp hx) ▸ hα, Finset.mem_singleton_self α⟩,
     fun ⟨_, hΔ, hα⟩ ↦ hΔ hα⟩

/-- `purelyReflexive L` is the least reflexive consequence relation on `L`. -/
theorem purelyReflexive_le_iff {R : ConsequenceRel L} :
    purelyReflexive L ≤ R ↔ R.IsReflexive := Iff.rfl

/-- The abstract consequence relation induced by an arbitrary set operator `C : Set L → Set L`, in
which `Γ` entails `α` if and only if `α ∈ C Γ`. -/
@[expose]
def ofSetOp (C : Set L → Set L) : ConsequenceRel L := ⟨C⟩

/-- Definitional unfolding of `PaperLib.ConsequenceRel.ofSetOp`. -/
theorem ofSetOp_def (C : Set L → Set L) :
    ofSetOp C = ⟨C⟩ := rfl

/-- Entailment in `ofSetOp C` is membership in `C Γ`. -/
@[simp, grind =]
theorem ofSetOp_entails (C : Set L → Set L) (Γ : Set L) (α : L) :
    (ofSetOp C).entails Γ α ↔ α ∈ C Γ := Iff.rfl

/-- The consequence operator of `ofSetOp C` evaluates to `C Γ`. -/
@[simp, grind =]
theorem conseq_ofSetOp (C : Set L → Set L) (Γ : Set L) :
    (ofSetOp C).conseq Γ = C Γ := rfl

/-- Reconstructing a consequence relation from `R.conseq` via `ofSetOp` recovers `R`. -/
@[simp]
theorem ofSetOp_conseq (R : ConsequenceRel L) : ofSetOp R.conseq = R := rfl

/-- Order isomorphism between abstract consequence relations `ConsequenceRel L` and all operators
`Set L → Set L` ordered pointwise by subset inclusion. -/
@[expose]
def orderIsoSetOp (L : Type u) : ConsequenceRel L ≃o (Set L → Set L) where
  toFun R := R.conseq
  invFun C := ofSetOp C
  left_inv := ofSetOp_conseq
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h Γ _ hα ↦ h Γ hα, fun h Γ _ hα ↦ h Γ _ hα⟩

/-- Forward evaluation of `orderIsoSetOp L`. -/
@[simp, grind =]
theorem orderIsoSetOp_apply (R : ConsequenceRel L) : orderIsoSetOp L R = R.conseq := rfl

/-- Inverse evaluation of `orderIsoSetOp L`. -/
@[simp, grind =]
theorem orderIsoSetOp_symm_apply (C : Set L → Set L) :
    (orderIsoSetOp L).symm C = ofSetOp C := rfl

/-- The Tarskian consequence relation induced by a bundled `ClosureOperator (Set L)`. -/
@[expose]
def ofClosureOperator (c : ClosureOperator (Set L)) : ConsequenceRel L := ⟨fun Γ ↦ c Γ⟩

/-- Definitional unfolding of `PaperLib.ConsequenceRel.ofClosureOperator`. -/
theorem ofClosureOperator_def (c : ClosureOperator (Set L)) :
    ofClosureOperator c = ⟨fun Γ ↦ c Γ⟩ := rfl

/-- Entailment in `ofClosureOperator c` is membership in `c Γ`. -/
@[simp, grind =]
theorem ofClosureOperator_entails (c : ClosureOperator (Set L)) (Γ : Set L) (α : L) :
    (ofClosureOperator c).entails Γ α ↔ α ∈ c Γ := Iff.rfl

/-- The consequence operator of `ofClosureOperator c` evaluates to `c Γ`. -/
@[simp, grind =]
theorem conseq_ofClosureOperator (c : ClosureOperator (Set L)) (Γ : Set L) :
    (ofClosureOperator c).conseq Γ = c Γ := rfl

/-- Every `ofClosureOperator c` is reflexive. -/
@[simp]
theorem isReflexive_ofClosureOperator (c : ClosureOperator (Set L)) :
    (ofClosureOperator c).IsReflexive := fun Γ _ hα ↦ c.le_closure Γ hα

/-- Every `ofClosureOperator c` is monotone. -/
@[simp]
theorem isMonotone_ofClosureOperator (c : ClosureOperator (Set L)) :
    (ofClosureOperator c).IsMonotone := fun _ _ h _ hα ↦ c.monotone h hα

/-- Every `ofClosureOperator c` is transitive. -/
@[simp]
theorem isTransitive_ofClosureOperator (c : ClosureOperator (Set L)) :
    (ofClosureOperator c).IsTransitive := fun _ _ _ hΔ hα ↦ c.le_closure_iff.mp hΔ hα

/-- Every `ofClosureOperator c` is Tarskian. -/
theorem isTarskian_ofClosureOperator (c : ClosureOperator (Set L)) :
    (ofClosureOperator c).IsTarskian :=
  ⟨isReflexive_ofClosureOperator c, isMonotone_ofClosureOperator c,
    isTransitive_ofClosureOperator c⟩

/-- `ofClosureOperator` is an order embedding into `ConsequenceRel L`. -/
@[simp]
theorem ofClosureOperator_le_ofClosureOperator_iff {c₁ c₂ : ClosureOperator (Set L)} :
    ofClosureOperator c₁ ≤ ofClosureOperator c₂ ↔ c₁ ≤ c₂ := Iff.rfl

/-- Bundle the consequence operator of a Tarskian consequence relation `R` as a
`ClosureOperator (Set L)`. -/
@[expose]
def IsTarskian.toClosureOperator {R : ConsequenceRel L} (hR : R.IsTarskian) :
    ClosureOperator (Set L) where
  toFun := R.conseq
  monotone' := hR.isMonotone.monotone_conseq
  le_closure' := hR.isReflexive.subset_conseq
  idempotent' := hR.conseq_idem
  IsClosed Γ := R.conseq Γ = Γ
  isClosed_iff := Iff.rfl

/-- Pointwise evaluation of `PaperLib.ConsequenceRel.IsTarskian.toClosureOperator`. -/
@[simp, grind =]
theorem toClosureOperator_apply {R : ConsequenceRel L} (hR : R.IsTarskian) (Γ : Set L) :
    hR.toClosureOperator Γ = R.conseq Γ := rfl

/-- Closedness under `hR.toClosureOperator` is deductive closedness `R.conseq Γ = Γ`. -/
@[simp, grind =]
theorem isClosed_toClosureOperator_iff {R : ConsequenceRel L} (hR : R.IsTarskian) {Γ : Set L} :
    hR.toClosureOperator.IsClosed Γ ↔ R.conseq Γ = Γ := Iff.rfl

/-- Reconstructing a consequence relation from `hR.toClosureOperator` recovers `R`. -/
@[simp]
theorem ofClosureOperator_toClosureOperator {R : ConsequenceRel L} (hR : R.IsTarskian) :
    ofClosureOperator hR.toClosureOperator = R := rfl

/-- Bundling `ofClosureOperator c` back into a closure operator recovers `c`. -/
@[simp]
theorem toClosureOperator_ofClosureOperator (c : ClosureOperator (Set L))
    (h : (ofClosureOperator c).IsTarskian := isTarskian_ofClosureOperator c) :
    h.toClosureOperator = c := by
  ext Γ
  rfl

/-- **Tarski's closure-operator isomorphism**: Tarskian consequence relations on `L` (ordered by
entailment inclusion) are order-isomorphic to closure operators on `Set L` (ordered pointwise by
subset inclusion). -/
@[expose]
def tarskianOrderIsoClosureOperator (L : Type u) :
    { R : ConsequenceRel L // R.IsTarskian } ≃o ClosureOperator (Set L) where
  toFun R := R.2.toClosureOperator
  invFun c := ⟨ofClosureOperator c, isTarskian_ofClosureOperator c⟩
  left_inv R := Subtype.ext (ofClosureOperator_toClosureOperator R.2)
  right_inv c := toClosureOperator_ofClosureOperator c
  map_rel_iff' := ⟨fun h Γ _ hα ↦ h Γ hα, fun h Γ _ hα ↦ h Γ _ hα⟩

/-- Forward evaluation of `tarskianOrderIsoClosureOperator L`. -/
@[simp, grind =]
theorem tarskianOrderIsoClosureOperator_apply (R : { R : ConsequenceRel L // R.IsTarskian }) :
    tarskianOrderIsoClosureOperator L R = R.2.toClosureOperator := rfl

/-- Inverse evaluation of `tarskianOrderIsoClosureOperator L`. -/
@[simp, grind =]
theorem tarskianOrderIsoClosureOperator_symm_apply (c : ClosureOperator (Set L)) :
    (tarskianOrderIsoClosureOperator L).symm c =
      ⟨ofClosureOperator c, isTarskian_ofClosureOperator c⟩ := rfl

/-- Underlying consequence relation of `(tarskianOrderIsoClosureOperator L).symm c`. -/
theorem coe_tarskianOrderIsoClosureOperator_symm_apply (c : ClosureOperator (Set L)) :
    ((tarskianOrderIsoClosureOperator L).symm c : ConsequenceRel L) = ofClosureOperator c := rfl

end TarskiIsomorphism

end ConsequenceRel

/-! ### Malinowski's `q`-consequence operators -/

/-- A **Malinowski `q`-consequence operator** on a carrier `L` of formulas: a monotone set operator
`W : Set L →o Set L` satisfying the quasi-closure condition `W (Γ ∪ W Γ) = W Γ` for every
`Γ : Set L`. -/
structure QConsequenceOp (L : Type u) : Type u extends Set L →o Set L where
  /-- Malinowski's quasi-closure condition `W (Γ ∪ W Γ) = W Γ`. -/
  quasi_idempotent' : ∀ Γ : Set L, toFun (Γ ∪ toFun Γ) = toFun Γ

namespace QConsequenceOp

variable {L : Type u}

/-- `FunLike` coercion of a `QConsequenceOp L` to its underlying operator `Set L → Set L`. -/
instance instFunLike : FunLike (QConsequenceOp L) (Set L) (Set L) where
  coe W := W.toFun
  coe_injective := fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by cases h; rfl

/-- `OrderHomClass` instance witnessing monotonicity of every `QConsequenceOp L`. -/
instance instOrderHomClass : OrderHomClass (QConsequenceOp L) (Set L) (Set L) where
  map_rel W _ _ h := W.monotone' h

/-- Pointwise partial order on `QConsequenceOp L`: `W₁ ≤ W₂` iff `∀ Γ, W₁ Γ ⊆ W₂ Γ`. -/
instance instPartialOrder : PartialOrder (QConsequenceOp L) where
  le W₁ W₂ := ∀ Γ, W₁ Γ ⊆ W₂ Γ
  le_refl _ _ := Set.Subset.rfl
  le_trans _ _ _ h₁₂ h₂₃ Γ := (h₁₂ Γ).trans (h₂₃ Γ)
  le_antisymm _ _ h₁₂ h₂₁ := DFunLike.ext _ _ fun Γ ↦ Set.Subset.antisymm (h₁₂ Γ) (h₂₁ Γ)

/-- Pointwise characterization of the partial order on `QConsequenceOp L`. -/
@[grind =]
theorem le_iff {W₁ W₂ : QConsequenceOp L} : W₁ ≤ W₂ ↔ ∀ Γ, W₁ Γ ⊆ W₂ Γ := Iff.rfl

/-- Two `q`-consequence operators are equal if they agree on every premise set `Γ : Set L`. -/
@[ext]
theorem ext {W₁ W₂ : QConsequenceOp L} (h : ∀ Γ : Set L, W₁ Γ = W₂ Γ) : W₁ = W₂ :=
  DFunLike.ext W₁ W₂ h

/-- Coercion of `W.toOrderHom` agrees with `⇑W`. -/
@[simp]
theorem coe_toOrderHom (W : QConsequenceOp L) : ⇑W.toOrderHom = W := rfl

/-- Evaluating `W.toOrderHom` at `Γ` agrees with `W Γ`. -/
theorem toOrderHom_apply (W : QConsequenceOp L) (Γ : Set L) : W.toOrderHom Γ = W Γ := rfl

/-- Every `q`-consequence operator is monotone with respect to subset inclusion. -/
protected theorem monotone (W : QConsequenceOp L) : Monotone W := W.monotone'

/-- Construct a `QConsequenceOp L` from a monotone map `f : Set L → Set L` satisfying the one-way
quasi-closure inclusion `f (Γ ∪ f Γ) ⊆ f Γ`. -/
@[expose]
def mk' (f : Set L → Set L) (hf : Monotone f) (hquasi : ∀ Γ : Set L, f (Γ ∪ f Γ) ⊆ f Γ) :
    QConsequenceOp L where
  toFun := f
  monotone' := hf
  quasi_idempotent' Γ := Set.Subset.antisymm (hquasi Γ) (hf Set.subset_union_left)

/-- Pointwise evaluation of `PaperLib.QConsequenceOp.mk'`. -/
@[simp, grind =]
theorem mk'_apply (f : Set L → Set L) (hf : Monotone f)
    (hquasi : ∀ Γ : Set L, f (Γ ∪ f Γ) ⊆ f Γ) (Γ : Set L) :
    mk' f hf hquasi Γ = f Γ := rfl

/-- Malinowski's quasi-closure identity `W (Γ ∪ W Γ) = W Γ`. -/
@[simp, grind =]
theorem apply_union_self (W : QConsequenceOp L) (Γ : Set L) : W (Γ ∪ W Γ) = W Γ :=
  W.quasi_idempotent' Γ

/-- Commuted quasi-closure identity `W (W Γ ∪ Γ) = W Γ`. -/
@[simp, grind =]
theorem apply_self_union (W : QConsequenceOp L) (Γ : Set L) : W (W Γ ∪ Γ) = W Γ := by
  rw [Set.union_comm, W.apply_union_self]

/-- Cut absorption for a `q`-consequence operator: if `Δ ⊆ W Γ`, then `W (Γ ∪ Δ) = W Γ`. -/
theorem apply_union_of_subset (W : QConsequenceOp L) {Γ Δ : Set L} (hΔ : Δ ⊆ W Γ) :
    W (Γ ∪ Δ) = W Γ :=
  Set.Subset.antisymm
    ((W.monotone (Set.union_subset_union_right Γ hΔ)).trans_eq (W.apply_union_self Γ))
    (W.monotone Set.subset_union_left)

/-- Sub-idempotence of a `q`-consequence operator: `W (W Γ) ⊆ W Γ` for every `Γ : Set L`. -/
theorem apply_idem_subset (W : QConsequenceOp L) (Γ : Set L) : W (W Γ) ⊆ W Γ :=
  (W.monotone (Set.subset_union_right (s := Γ))).trans_eq (W.apply_union_self Γ)

/-- Cut inclusion for a `q`-consequence operator: if `Δ ⊆ W Γ`, then `W Δ ⊆ W Γ`. -/
theorem apply_subset_of_subset (W : QConsequenceOp L) {Γ Δ : Set L} (hΔ : Δ ⊆ W Γ) :
    W Δ ⊆ W Γ :=
  (W.monotone hΔ).trans (W.apply_idem_subset Γ)

/-- Any extensive `q`-consequence operator (`∀ Γ, Γ ⊆ W Γ`) is idempotent: `W (W Γ) = W Γ`. -/
theorem apply_idem_of_subset (W : QConsequenceOp L) (hW : ∀ Γ : Set L, Γ ⊆ W Γ) (Γ : Set L) :
    W (W Γ) = W Γ :=
  Set.Subset.antisymm (W.apply_idem_subset Γ) (W.monotone (hW Γ))

/-- View a bundled `ClosureOperator (Set L)` as a `QConsequenceOp L`. -/
@[expose]
def ofClosureOperator (c : ClosureOperator (Set L)) : QConsequenceOp L where
  toOrderHom := c.toOrderHom
  quasi_idempotent' Γ := by
    change c (Γ ∪ c Γ) = c Γ
    rw [Set.union_eq_self_of_subset_left (c.le_closure Γ), c.idempotent]

/-- Function-level unfolding of `PaperLib.QConsequenceOp.ofClosureOperator`. -/
theorem ofClosureOperator_def (c : ClosureOperator (Set L)) : ⇑(ofClosureOperator c) = ⇑c := rfl

/-- Pointwise evaluation of `PaperLib.QConsequenceOp.ofClosureOperator`. -/
@[simp, grind =]
theorem ofClosureOperator_apply (c : ClosureOperator (Set L)) (Γ : Set L) :
    ofClosureOperator c Γ = c Γ := rfl

/-- Promote an extensive `QConsequenceOp L` to a bundled `ClosureOperator (Set L)`. -/
@[expose]
def toClosureOperator (W : QConsequenceOp L) (hW : ∀ Γ : Set L, Γ ⊆ W Γ) :
    ClosureOperator (Set L) where
  toOrderHom := W.toOrderHom
  le_closure' := hW
  idempotent' := W.apply_idem_of_subset hW
  IsClosed Γ := W Γ = Γ
  isClosed_iff := Iff.rfl

/-- Pointwise evaluation of `PaperLib.QConsequenceOp.toClosureOperator`. -/
@[simp, grind =]
theorem toClosureOperator_apply (W : QConsequenceOp L) (hW : ∀ Γ : Set L, Γ ⊆ W Γ) (Γ : Set L) :
    W.toClosureOperator hW Γ = W Γ := rfl

/-- The constant `q`-consequence operator mapping every premise set `Γ : Set L` to `S₀ : Set L`. -/
@[expose]
def const (S₀ : Set L) : QConsequenceOp L where
  toFun _ := S₀
  monotone' _ _ _ := Set.Subset.rfl
  quasi_idempotent' _ := rfl

/-- Function-level unfolding of `PaperLib.QConsequenceOp.const`. -/
theorem const_def (S₀ : Set L) : ⇑(const S₀) = Function.const (Set L) S₀ := rfl

/-- Pointwise evaluation of `PaperLib.QConsequenceOp.const`. -/
@[simp, grind =]
theorem const_apply (S₀ Γ : Set L) : const S₀ Γ = S₀ := rfl

/-- Default `q`-consequence operator (`const ∅`). -/
instance instInhabited : Inhabited (QConsequenceOp L) := ⟨const ∅⟩

/-- The set-to-formula consequence relation induced by a `q`-consequence operator `W`. -/
@[expose]
def toConsequenceRel (W : QConsequenceOp L) : ConsequenceRel L := ⟨fun Γ ↦ W Γ⟩

/-- Definitional unfolding of `PaperLib.QConsequenceOp.toConsequenceRel`. -/
theorem toConsequenceRel_def (W : QConsequenceOp L) :
    W.toConsequenceRel = ⟨fun Γ ↦ W Γ⟩ := rfl

/-- Entailment in `W.toConsequenceRel` is membership `α ∈ W Γ`. -/
@[simp, grind =]
theorem toConsequenceRel_entails (W : QConsequenceOp L) (Γ : Set L) (α : L) :
    W.toConsequenceRel.entails Γ α ↔ α ∈ W Γ := Iff.rfl

/-- The consequence operator of `W.toConsequenceRel` recovers `W Γ`. -/
@[simp, grind =]
theorem conseq_toConsequenceRel (W : QConsequenceOp L) (Γ : Set L) :
    W.toConsequenceRel.conseq Γ = W Γ := rfl

/-- Compatibility between `QConsequenceOp.ofClosureOperator` and
`ConsequenceRel.ofClosureOperator`. -/
@[simp]
theorem toConsequenceRel_ofClosureOperator (c : ClosureOperator (Set L)) :
    (ofClosureOperator c).toConsequenceRel = ConsequenceRel.ofClosureOperator c := rfl

/-- For every `q`-consequence operator `W`, the induced consequence relation `W.toConsequenceRel`
is monotone. -/
@[simp]
theorem isMonotone_toConsequenceRel (W : QConsequenceOp L) :
    W.toConsequenceRel.IsMonotone := fun _ _ h _ hα ↦ W.monotone h hα

/-- For every `q`-consequence operator `W`, the induced consequence relation `W.toConsequenceRel`
is transitive (satisfies cut). -/
@[simp]
theorem isTransitive_toConsequenceRel (W : QConsequenceOp L) :
    W.toConsequenceRel.IsTransitive := fun _ _ _ hΔ hα ↦ W.apply_subset_of_subset hΔ hα

/-- The induced consequence relation `W.toConsequenceRel` is reflexive if and only if `W` is
extensive (`∀ Γ, Γ ⊆ W Γ`). -/
theorem isReflexive_toConsequenceRel_iff (W : QConsequenceOp L) :
    W.toConsequenceRel.IsReflexive ↔ ∀ Γ : Set L, Γ ⊆ W Γ := Iff.rfl

/-- Suszko-style bridge criterion: `W.toConsequenceRel` is Tarskian if and only if `W` is
extensive (`∀ Γ, Γ ⊆ W Γ`). -/
theorem isTarskian_toConsequenceRel_iff (W : QConsequenceOp L) :
    W.toConsequenceRel.IsTarskian ↔ ∀ Γ : Set L, Γ ⊆ W Γ :=
  ⟨fun h ↦ h.isReflexive.subset_conseq,
   fun h ↦ ⟨h, W.isMonotone_toConsequenceRel, W.isTransitive_toConsequenceRel⟩⟩

/-- The consequence relation induced by the constant `q`-consequence operator `const S₀` is
reflexive if and only if `S₀ = Set.univ`. -/
@[simp]
theorem isReflexive_toConsequenceRel_const_iff {S₀ : Set L} :
    (const S₀).toConsequenceRel.IsReflexive ↔ S₀ = Set.univ :=
  ⟨fun h ↦ Set.univ_subset_iff.mp fun _ hα ↦ h hα,
   fun h _ _ _ ↦ by simp [h]⟩

/-- The consequence relation induced by the constant `q`-consequence operator `const S₀` is
Tarskian if and only if `S₀ = Set.univ`. -/
theorem isTarskian_toConsequenceRel_const_iff {S₀ : Set L} :
    (const S₀).toConsequenceRel.IsTarskian ↔ S₀ = Set.univ := by
  rw [isTarskian_toConsequenceRel_iff, ← isReflexive_toConsequenceRel_iff,
    isReflexive_toConsequenceRel_const_iff]

/-- For any proper subset `S₀ ≠ Set.univ`, the constant `q`-consequence operator `const S₀` induces
a non-reflexive consequence relation. -/
theorem not_isReflexive_toConsequenceRel_const {S₀ : Set L} (hS : S₀ ≠ Set.univ) :
    ¬ (const S₀).toConsequenceRel.IsReflexive :=
  mt isReflexive_toConsequenceRel_const_iff.mp hS

/-- For any proper subset `S₀ ≠ Set.univ`, the constant `q`-consequence operator `const S₀` induces
a non-Tarskian consequence relation (despite being monotone and transitive). -/
theorem not_isTarskian_toConsequenceRel_const {S₀ : Set L} (hS : S₀ ≠ Set.univ) :
    ¬ (const S₀).toConsequenceRel.IsTarskian :=
  mt isTarskian_toConsequenceRel_const_iff.mp hS

/-- Over any nonempty formula carrier `L`, `const ∅` is a `q`-consequence operator whose induced
consequence relation is not reflexive. -/
theorem not_isReflexive_toConsequenceRel_const_empty [Nonempty L] :
    ¬ (const (∅ : Set L)).toConsequenceRel.IsReflexive :=
  not_isReflexive_toConsequenceRel_const Set.empty_ne_univ

/-- Over any nonempty formula carrier `L`, `const ∅` is a `q`-consequence operator whose induced
consequence relation is not Tarskian. -/
theorem not_isTarskian_toConsequenceRel_const_empty [Nonempty L] :
    ¬ (const (∅ : Set L)).toConsequenceRel.IsTarskian :=
  not_isTarskian_toConsequenceRel_const Set.empty_ne_univ

end QConsequenceOp

end PaperLib
