/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Intuitionistic.Disjunction

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Order

/-!
# Intuitionistic Filtration, Finite Model Property, Harrop Disjunction Property, and KC

A self-contained development of intuitionistic propositional canonical Kripke completeness
properties, quantitative subformula filtration with an explicit `2 ^ |Sub(φ)|` finite-model bound
and computable finite decision procedure, Kleene–Aczel slash and the Harrop Disjunction Rule, and
strict separation of Jankov–De Morgan logic `KC` between intuitionistic and classical
propositional logic (`IPC ⊊ KC ⊊ CPC`), all proved under standard Lean axioms over an arbitrary
universe-polymorphic propositional variable carrier `P : Type u`.

## Main definitions

- `PaperLib.IntFormula.subformulaFinset`, `PaperLib.IntFormula.varFinset`: finite subformula
  closure and variable support of intuitionistic formulas.
- `PaperLib.IntFormula.filtrationSignature`, `PaperLib.IntFormula.FiltrationWorld`,
  `PaperLib.IntFormula.filtrationProj`, `PaperLib.IntFormula.filtrationValuation`: Kripke
  subformula filtration poset and persistent valuation.
- `PaperLib.IntFormula.IsPosetRel`, `PaperLib.IntFormula.IsPersistentVal`,
  `PaperLib.IntFormula.finForces`, `PaperLib.IntFormula.FinModelValid`: computable boolean poset
  forcing and bounded finite-model validity predicate.
- `PaperLib.IntProvable.decideEmpty`: computable boolean decision procedure for intuitionistic
  theoremhood `IntProvable ∅ φ`.
- `PaperLib.IntProvable.AczelSlash`: Kleene–Aczel slash relation for intuitionistic theories.
- `PaperLib.IntFormula.twoChainValuation`: persistent valuation on the two-element chain `Bool`.
- `PaperLib.JankovLogic.weakEMSet`, `PaperLib.JankovLogic.Provable`: axiom schema of weak
  excluded middle and provability in Jankov–De Morgan logic `KC`.

## Main results

- `PaperLib.IntLindenbaum.validInKripke_spectrumValuation_iff_intProvable`,
  `PaperLib.IntProvable.iff_kripkeEntails_and_heytingEntails`,
  `PaperLib.IntFormula.heytingEntails_iff_kripkeEntails`: canonical prime-filter spectrum
  validity equivalence and four-way syntactic/Kripke/Heyting/spectrum equivalence.
- `PaperLib.IntFormula.KripkeEntails.mono`, `PaperLib.IntFormula.KripkeEntails.insert_iff`,
  `PaperLib.IntFormula.KripkeEntails.compactness`: structural and compactness laws for Kripke
  entailment.
- `PaperLib.IntFormula.mem_subformulaFinset_iff`, `PaperLib.IntFormula.filtration_truth_iff`,
  `PaperLib.IntFormula.card_filtrationWorld_le`: exact subformula characterization, Filtration Truth
  Lemma, and explicit `2 ^ |Sub(φ)|` filtered-poset cardinality bound.
- `PaperLib.IntProvable.exists_fin_poset_countermodel_card_le`,
  `PaperLib.IntProvable.exists_finite_kripke_countermodel_card_le`,
  `PaperLib.IntProvable.empty_iff_forall_card_le`,
  `PaperLib.IntProvable.empty_iff_finModelValid`, `PaperLib.IntProvable.decidableEmpty`,
  `PaperLib.IntProvable.finiteModelProperty_decidable`: quantitative Finite Model Property and
  decidability of intuitionistic propositional theoremhood.
- `PaperLib.IntProvable.aczelSlash_iff_intProvable_of_forall_isHarrop`,
  `PaperLib.IntProvable.harropRule_imp_or_iff`: Fundamental Theorem of Kleene–Aczel slash and
  Harrop's implication-disjunction rule.
- `PaperLib.JankovLogic.Provable.validInKripke_of_isUpwardDirectedAbove`,
  `PaperLib.JankovLogic.Provable.kripkeValidOn_of_orderTop`,
  `PaperLib.JankovLogic.strict_separation_ipc_kc_cpc`,
  `PaperLib.JankovLogic.not_disjunctionProperty`: upward-directed Kripke soundness, strict
  separation `IPC ⊊ KC ⊊ CPC`, and failure of the disjunction property in `KC`.

## References

* R. Harrop, *Concerning formulas of the types $A \to B \lor C$, $A \to (\exists x) B(x)$ in
  intuitionistic formal systems*, J. Symbolic Logic 25 (1960), no. 1, 27–32,
  doi:10.2307/2964334.
* S. A. Kripke, *Semantical analysis of intuitionistic logic I*, in *Formal Systems and Recursive
  Functions*, Studies in Logic and the Foundations of Mathematics 40, North-Holland, 1965, 92–130.
* P. H. G. Aczel, *Saturated intuitionistic theories*, in *Contributions to Mathematical Logic*,
  Studies in Logic and the Foundations of Mathematics 50, North-Holland, 1968, 1–11,
  doi:10.1016/s0049-237x(08)70515-9.
* C. G. McKay, *The decidability of certain intermediate propositional logics*, J. Symbolic Logic
  33 (1968), no. 2, 258–264, doi:10.2307/2269871.
* V. A. Jankov, *The calculus of the weak "law of excluded middle"*, Math. USSR-Izvestija 2
  (1968), no. 5, 997–1004, doi:10.1070/im1968v002n05abeh000690.
* A. S. Troelstra and D. van Dalen, *Constructivism in Mathematics: An Introduction*, Vol. I,
  Studies in Logic and the Foundations of Mathematics 121, North-Holland, 1988,
  doi:10.1016/s0049-237x(09)x7019-9.
* D. van Dalen, *Logic and Structure*, Universitext, Springer, 1980,
  doi:10.1007/978-1-4471-4558-5.

## Tags

intuitionistic logic, Kripke semantics, subformula filtration, finite model property, decidability,
Kleene-Aczel slash, Harrop rule, Jankov-De Morgan logic
-/

open IntFormula IntProvable ClassicIntProvable IntLindenbaum HeytingSpectrum Order

public section

namespace PaperLib

universe u

/-! ### Section 1: Prime-Filter Spectrum Completeness and Kripke Entailment Structure -/

section CanonicalKripke

namespace IntLindenbaum

variable {P : Type u} {Γ : Set (IntFormula P)} {φ : IntFormula P}

/-- A formula `φ` is globally valid in the canonical prime-filter Kripke model
`HeytingSpectrum (IntLindenbaum Γ)` under `IntLindenbaum.spectrumValuation Γ` if and only if
`Γ ⊢_IPC φ`. -/
theorem validInKripke_spectrumValuation_iff_intProvable :
    IntFormula.ValidInKripke (spectrumValuation Γ) φ ↔ IntProvable Γ φ := by
  refine ⟨fun hvalid ↦ ?_, fun hprov ↦
    hprov.validInKripke_of_forall_validInKripke fun _ hψ ↦
      validInKripke_spectrumValuation_of_mem hψ⟩
  have htop : φ.eval (fun p ↦ mk Γ (.var p)) = ⊤ :=
    (HeytingSpectrum.validInKripke_kripkeValuation_iff
      (fun p ↦ mk Γ (.var p)) φ).mp hvalid
  rw [eval_mk_var] at htop
  exact mk_eq_top_iff.mp htop

end IntLindenbaum

namespace IntProvable

variable {P : Type u} {Γ : Set (IntFormula P)} {φ : IntFormula P}

/-- Four-way equivalence between syntactic intuitionistic provability `IntProvable Γ φ`,
Kripke entailment `IntFormula.KripkeEntails Γ φ`, Heyting algebraic entailment
`IntFormula.HeytingEntails Γ φ`, and global validity in the canonical prime-filter Kripke model
`HeytingSpectrum (IntLindenbaum Γ)`. -/
theorem iff_kripkeEntails_and_heytingEntails :
    (IntProvable Γ φ ↔ IntFormula.KripkeEntails Γ φ) ∧
    (IntProvable Γ φ ↔ IntFormula.HeytingEntails Γ φ) ∧
    (IntProvable Γ φ ↔ IntFormula.ValidInKripke (IntLindenbaum.spectrumValuation Γ) φ) :=
  ⟨IntProvable.iff_kripkeEntails,
    IntProvable.iff_heytingEntails,
    IntLindenbaum.validInKripke_spectrumValuation_iff_intProvable.symm⟩

end IntProvable

namespace IntFormula

variable {P : Type u} {Γ Δ : Set (IntFormula P)} {φ ψ : IntFormula P}

/-- Equivalence between Heyting algebraic entailment and Kripke entailment. -/
theorem heytingEntails_iff_kripkeEntails :
    HeytingEntails Γ φ ↔ KripkeEntails Γ φ :=
  IntProvable.iff_heytingEntails.symm.trans IntProvable.iff_kripkeEntails

/-- Monotonicity of Kripke entailment under premise inclusion `Γ ⊆ Δ`. -/
theorem KripkeEntails.mono (hsub : Γ ⊆ Δ) (h : KripkeEntails Γ φ) :
    KripkeEntails Δ φ :=
  IntProvable.iff_kripkeEntails.mp ((IntProvable.iff_kripkeEntails.mpr h).mono hsub)

/-- Semantic deduction theorem for intuitionistic Kripke entailment. -/
theorem KripkeEntails.insert_iff :
    KripkeEntails (insert φ Γ) ψ ↔ KripkeEntails Γ (φ.imp ψ) := by
  rw [← IntProvable.iff_kripkeEntails, ← IntProvable.iff_kripkeEntails]
  exact IntProvable.insert_iff

/-- Semantic compactness of intuitionistic Kripke entailment. -/
theorem KripkeEntails.compactness :
    KripkeEntails Γ φ ↔
      ∃ Γ₀ : Finset (IntFormula P),
        (↑Γ₀ : Set (IntFormula P)) ⊆ Γ ∧ KripkeEntails (↑Γ₀) φ := by
  rw [← IntProvable.iff_kripkeEntails, IntProvable.iff_exists_finset_subset]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ IntProvable.iff_kripkeEntails

end IntFormula

end CanonicalKripke

/-! ### Section 2: Quantitative Subformula Filtration, FMP, and Exact Decidability -/

namespace IntFormula

section SubformulaFiltration

variable {P : Type u} [DecidableEq P]

/-- Finite set of all subformulas of `φ : IntFormula P`. -/
def subformulaFinset : IntFormula P → Finset (IntFormula P)
  | .var p => {.var p}
  | .bot => {.bot}
  | .and φ ψ => insert (.and φ ψ) (subformulaFinset φ ∪ subformulaFinset ψ)
  | .or φ ψ => insert (.or φ ψ) (subformulaFinset φ ∪ subformulaFinset ψ)
  | .imp φ ψ => insert (.imp φ ψ) (subformulaFinset φ ∪ subformulaFinset ψ)

/-- Subformulas of an atomic variable `var p` form the singleton `{var p}`. -/
@[simp] theorem subformulaFinset_var (p : P) :
    subformulaFinset (.var p) = {.var p} := by rfl

/-- Subformulas of falsum `bot` form the singleton `{bot}`. -/
@[simp] theorem subformulaFinset_bot :
    subformulaFinset (.bot : IntFormula P) = {.bot} := by rfl

/-- Subformulas of a conjunction `φ.and ψ`. -/
@[simp] theorem subformulaFinset_and (φ ψ : IntFormula P) :
    subformulaFinset (φ.and ψ) =
      insert (φ.and ψ) (subformulaFinset φ ∪ subformulaFinset ψ) := by rfl

/-- Subformulas of a disjunction `φ.or ψ`. -/
@[simp] theorem subformulaFinset_or (φ ψ : IntFormula P) :
    subformulaFinset (φ.or ψ) =
      insert (φ.or ψ) (subformulaFinset φ ∪ subformulaFinset ψ) := by rfl

/-- Subformulas of an implication `φ.imp ψ`. -/
@[simp] theorem subformulaFinset_imp (φ ψ : IntFormula P) :
    subformulaFinset (φ.imp ψ) =
      insert (φ.imp ψ) (subformulaFinset φ ∪ subformulaFinset ψ) := by rfl

/-- Every formula belongs to its own subformula finset. -/
@[simp] theorem self_mem_subformulaFinset (φ : IntFormula P) :
    φ ∈ subformulaFinset φ := by
  cases φ <;> simp

/-- Every subformula finset is nonempty. -/
theorem subformulaFinset_nonempty (φ : IntFormula P) :
    (subformulaFinset φ).Nonempty :=
  ⟨φ, self_mem_subformulaFinset φ⟩

/-- Every subformula finset has strictly positive cardinality. -/
theorem card_subformulaFinset_pos (φ : IntFormula P) :
    0 < (subformulaFinset φ).card :=
  Finset.card_pos.mpr (subformulaFinset_nonempty φ)

/-- Transitivity of `subformulaFinset`: if `ψ ∈ subformulaFinset φ`, then every subformula of `ψ`
is a subformula of `φ`. -/
theorem subformulaFinset_subset_of_mem {ψ φ : IntFormula P}
    (h : ψ ∈ subformulaFinset φ) :
    subformulaFinset ψ ⊆ subformulaFinset φ := by
  induction φ with
  | var p =>
    rw [subformulaFinset_var, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.rfl
  | bot =>
    rw [subformulaFinset_bot, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.rfl
  | and α β ih₁ ih₂ =>
    rw [subformulaFinset_and, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | hα | hβ
    · exact Finset.Subset.rfl
    · exact (ih₁ hα).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ih₂ hβ).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | or α β ih₁ ih₂ =>
    rw [subformulaFinset_or, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | hα | hβ
    · exact Finset.Subset.rfl
    · exact (ih₁ hα).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ih₂ hβ).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | imp α β ih₁ ih₂ =>
    rw [subformulaFinset_imp, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | hα | hβ
    · exact Finset.Subset.rfl
    · exact (ih₁ hα).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ih₂ hβ).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

/-- Left conjunct closure for `subformulaFinset`. -/
theorem mem_subformulaFinset_of_and_left {α β φ : IntFormula P}
    (h : α.and β ∈ subformulaFinset φ) : α ∈ subformulaFinset φ :=
  subformulaFinset_subset_of_mem h (by simp)

/-- Right conjunct closure for `subformulaFinset`. -/
theorem mem_subformulaFinset_of_and_right {α β φ : IntFormula P}
    (h : α.and β ∈ subformulaFinset φ) : β ∈ subformulaFinset φ :=
  subformulaFinset_subset_of_mem h (by simp)

/-- Left disjunct closure for `subformulaFinset`. -/
theorem mem_subformulaFinset_of_or_left {α β φ : IntFormula P}
    (h : α.or β ∈ subformulaFinset φ) : α ∈ subformulaFinset φ :=
  subformulaFinset_subset_of_mem h (by simp)

/-- Right disjunct closure for `subformulaFinset`. -/
theorem mem_subformulaFinset_of_or_right {α β φ : IntFormula P}
    (h : α.or β ∈ subformulaFinset φ) : β ∈ subformulaFinset φ :=
  subformulaFinset_subset_of_mem h (by simp)

/-- Antecedent closure for `subformulaFinset`. -/
theorem mem_subformulaFinset_of_imp_left {α β φ : IntFormula P}
    (h : α.imp β ∈ subformulaFinset φ) : α ∈ subformulaFinset φ :=
  subformulaFinset_subset_of_mem h (by simp)

/-- Consequent closure for `subformulaFinset`. -/
theorem mem_subformulaFinset_of_imp_right {α β φ : IntFormula P}
    (h : α.imp β ∈ subformulaFinset φ) : β ∈ subformulaFinset φ :=
  subformulaFinset_subset_of_mem h (by simp)

private theorem mem_subformulaFinset_of_immediate {χ θ : IntFormula P}
    (h : ImmediateSubformula χ θ) : χ ∈ subformulaFinset θ := by
  cases θ with
  | var _ | bot => exact h.elim
  | and α β =>
    rw [immediateSubformula_and] at h
    rcases h with rfl | rfl <;> simp
  | or α β =>
    rw [immediateSubformula_or] at h
    rcases h with rfl | rfl <;> simp
  | imp α β =>
    rw [immediateSubformula_imp] at h
    rcases h with rfl | rfl <;> simp

/-- Exact characterization of `subformulaFinset`: `ψ ∈ subformulaFinset φ` if and only if
`IntFormula.IsSubformula ψ φ`. -/
theorem mem_subformulaFinset_iff {ψ φ : IntFormula P} :
    ψ ∈ subformulaFinset φ ↔ IsSubformula ψ φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction φ with
    | var p =>
      rw [subformulaFinset_var, Finset.mem_singleton] at h
      subst h; exact IsSubformula.refl _
    | bot =>
      rw [subformulaFinset_bot, Finset.mem_singleton] at h
      subst h; exact IsSubformula.refl _
    | and α β ih₁ ih₂ =>
      rw [subformulaFinset_and, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | hα | hβ
      · exact IsSubformula.refl _
      · exact (ih₁ hα).and_left β
      · exact (ih₂ hβ).and_right α
    | or α β ih₁ ih₂ =>
      rw [subformulaFinset_or, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | hα | hβ
      · exact IsSubformula.refl _
      · exact (ih₁ hα).or_left β
      · exact (ih₂ hβ).or_right α
    | imp α β ih₁ ih₂ =>
      rw [subformulaFinset_imp, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | hα | hβ
      · exact IsSubformula.refl _
      · exact (ih₁ hα).imp_left β
      · exact (ih₂ hβ).imp_right α
  · rw [isSubformula_iff] at h
    exact h.trans_induction_on
      (fun θ ↦ self_mem_subformulaFinset θ)
      (fun h_imm ↦ mem_subformulaFinset_of_immediate h_imm)
      (fun _ _ h₁ h₂ ↦ subformulaFinset_subset_of_mem h₂ h₁)

/-- Finite set of propositional variables occurring in `φ`. -/
def varFinset (φ : IntFormula P) : Finset P :=
  φ.varList.toFinset

/-- Definitional unfolding of `varFinset`. -/
lemma varFinset_def (φ : IntFormula P) :
    varFinset φ = φ.varList.toFinset := by rfl

/-- Membership in `varFinset φ` coincides with membership in `φ.varSet`. -/
@[simp] theorem mem_varFinset_iff {φ : IntFormula P} {p : P} :
    p ∈ varFinset φ ↔ p ∈ φ.varSet := by
  simp [varFinset, mem_varList_iff]

section FiltrationConstruction

variable {W : Type*} [Preorder W]

/-- Subformula forcing signature `{ψ ∈ subformulaFinset φ | Forces V w ψ}` of a world `w : W`. -/
noncomputable def filtrationSignature (V : P → UpperSet W) (φ : IntFormula P) (w : W) :
    Finset (IntFormula P) := by
  classical
  exact (subformulaFinset φ).filter (fun ψ ↦ Forces V w ψ)

/-- Membership in `filtrationSignature V φ w` holds iff `ψ ∈ subformulaFinset φ` and `w` forces
`ψ`. -/
@[simp] theorem mem_filtrationSignature_iff {V : P → UpperSet W} {φ : IntFormula P}
    {w : W} {ψ : IntFormula P} :
    ψ ∈ filtrationSignature V φ w ↔ ψ ∈ subformulaFinset φ ∧ Forces V w ψ := by
  classical
  simp [filtrationSignature]

/-- Every filtration signature is a subset of `subformulaFinset φ`. -/
theorem filtrationSignature_subset (V : P → UpperSet W) (φ : IntFormula P) (w : W) :
    filtrationSignature V φ w ⊆ subformulaFinset φ := fun _ h ↦
  (mem_filtrationSignature_iff.mp h).1

/-- Persistence of forcing implies monotonicity of `filtrationSignature` with respect to `⊆`. -/
theorem filtrationSignature_mono (V : P → UpperSet W) (φ : IntFormula P)
    {w u : W} (hwu : w ≤ u) :
    filtrationSignature V φ w ⊆ filtrationSignature V φ u := fun _ h ↦ by
  rw [mem_filtrationSignature_iff] at h ⊢
  exact ⟨h.1, h.2.mono hwu⟩

/-- Carrier of the filtered Kripke poset of `(W, ≤, V)` modulo `subformulaFinset φ`: realizable
subformula forcing signatures ordered by inclusion. -/
@[ext] structure FiltrationWorld (V : P → UpperSet W) (φ : IntFormula P) : Type u where
  /-- The underlying finite set of forced subformulas of `φ`. -/
  carrier : Finset (IntFormula P)
  /-- Witness that `carrier` is realized as the signature of some world `w : W`. -/
  exists_world : ∃ w : W, filtrationSignature V φ w = carrier

/-- Every `FiltrationWorld` carrier is a subset of `subformulaFinset φ`. -/
theorem FiltrationWorld.carrier_subset {V : P → UpperSet W} {φ : IntFormula P}
    (s : FiltrationWorld V φ) : s.carrier ⊆ subformulaFinset φ := by
  obtain ⟨w, hw⟩ := s.exists_world
  rw [← hw]
  exact filtrationSignature_subset V φ w

/-- Canonical partial order on `FiltrationWorld V φ` given by inclusion `⊆` on carriers. -/
instance instPartialOrderFiltrationWorld (V : P → UpperSet W) (φ : IntFormula P) :
    PartialOrder (FiltrationWorld V φ) :=
  PartialOrder.lift FiltrationWorld.carrier fun _ _ h ↦ FiltrationWorld.ext h

/-- Order characterization on `FiltrationWorld V φ`: `s ≤ t ↔ s.carrier ⊆ t.carrier`. -/
@[simp] theorem filtrationWorld_le_iff {V : P → UpperSet W} {φ : IntFormula P}
    {s t : FiltrationWorld V φ} :
    s ≤ t ↔ s.carrier ⊆ t.carrier := Iff.rfl

private def filtrationWorldToPowerset (V : P → UpperSet W) (φ : IntFormula P)
    (s : FiltrationWorld V φ) : (subformulaFinset φ).powerset :=
  ⟨s.carrier, Finset.mem_powerset.mpr s.carrier_subset⟩

private theorem filtrationWorldToPowerset_injective (V : P → UpperSet W) (φ : IntFormula P) :
    Function.Injective (filtrationWorldToPowerset V φ) := fun _ _ h ↦
  FiltrationWorld.ext (congrArg Subtype.val h)

/-- Canonical `Fintype` structure on `FiltrationWorld V φ` via its embedding into the powerset
of `subformulaFinset φ`. -/
noncomputable instance instFintypeFiltrationWorld (V : P → UpperSet W) (φ : IntFormula P) :
    Fintype (FiltrationWorld V φ) :=
  let _ : Finite (FiltrationWorld V φ) :=
    Finite.of_injective
      (fun s : FiltrationWorld V φ ↦
        (⟨s.carrier, Finset.mem_powerset.mpr s.carrier_subset⟩ : (subformulaFinset φ).powerset))
      (fun _ _ h ↦ FiltrationWorld.ext (congrArg Subtype.val h))
  Fintype.ofFinite (FiltrationWorld V φ)

/-- Quantitative cardinality bound on the filtered Kripke poset:
`Fintype.card (FiltrationWorld V φ) ≤ 2 ^ (subformulaFinset φ).card`. -/
theorem card_filtrationWorld_le (V : P → UpperSet W) (φ : IntFormula P) :
    Fintype.card (FiltrationWorld V φ) ≤ 2 ^ (subformulaFinset φ).card := by
  calc
    Fintype.card (FiltrationWorld V φ)
      ≤ Fintype.card (subformulaFinset φ).powerset :=
        Fintype.card_le_of_injective (filtrationWorldToPowerset V φ)
          (filtrationWorldToPowerset_injective V φ)
    _ = (subformulaFinset φ).powerset.card := Fintype.card_coe _
    _ = 2 ^ (subformulaFinset φ).card := Finset.card_powerset _

/-- Filtration projection sending each world `w : W` to its signature in `FiltrationWorld V φ`. -/
noncomputable def filtrationProj (V : P → UpperSet W) (φ : IntFormula P) (w : W) :
    FiltrationWorld V φ :=
  ⟨filtrationSignature V φ w, ⟨w, rfl⟩⟩

/-- Carrier of `filtrationProj V φ w` is `filtrationSignature V φ w`. -/
@[simp] theorem filtrationProj_carrier (V : P → UpperSet W) (φ : IntFormula P) (w : W) :
    (filtrationProj V φ w).carrier = filtrationSignature V φ w := by rfl

/-- Monotonicity of `filtrationProj V φ`. -/
theorem filtrationProj_mono (V : P → UpperSet W) (φ : IntFormula P)
    {w u : W} (hwu : w ≤ u) :
    filtrationProj V φ w ≤ filtrationProj V φ u :=
  filtrationSignature_mono V φ hwu

/-- Surjectivity of `filtrationProj V φ` onto `FiltrationWorld V φ`. -/
theorem filtrationProj_surjective (V : P → UpperSet W) (φ : IntFormula P) :
    Function.Surjective (filtrationProj V φ) := fun s ↦ by
  obtain ⟨w, hw⟩ := s.exists_world
  exact ⟨w, FiltrationWorld.ext hw⟩

/-- Filtered persistent valuation on `FiltrationWorld V φ`: `s` forces `var p` iff
`IntFormula.var p ∈ s.carrier`. -/
def filtrationValuation (V : P → UpperSet W) (φ : IntFormula P) (p : P) :
    UpperSet (FiltrationWorld V φ) :=
  ⟨{s : FiltrationWorld V φ | var p ∈ s.carrier}, fun _ _ hle hmem ↦ hle hmem⟩

/-- Definitional unfolding of `filtrationValuation`. -/
lemma filtrationValuation_def (V : P → UpperSet W) (φ : IntFormula P) (p : P) :
    filtrationValuation V φ p =
      ⟨{s : FiltrationWorld V φ | var p ∈ s.carrier}, fun _ _ hle hmem ↦ hle hmem⟩ := by rfl

/-- Membership in `filtrationValuation V φ p` holds iff `IntFormula.var p ∈ s.carrier`. -/
@[simp] theorem mem_filtrationValuation_iff {V : P → UpperSet W} {φ : IntFormula P}
    {p : P} {s : FiltrationWorld V φ} :
    s ∈ filtrationValuation V φ p ↔ var p ∈ s.carrier := Iff.rfl

/-- **Filtration Truth Lemma**: for every subformula `ψ ∈ subformulaFinset φ` and every world
`w : W`, forcing of `ψ` in the filtered model at `filtrationProj V φ w` coincides with forcing
of `ψ` in `(W, ≤, V)` at `w`. -/
theorem filtration_truth_iff (V : P → UpperSet W) (φ : IntFormula P)
    {ψ : IntFormula P} (hψ : ψ ∈ subformulaFinset φ) (w : W) :
    Forces (filtrationValuation V φ) (filtrationProj V φ w) ψ ↔ Forces V w ψ := by
  induction ψ generalizing w with
  | var p =>
    simp [hψ]
  | bot =>
    simp
  | and α β ih₁ ih₂ =>
    have hα : α ∈ subformulaFinset φ := mem_subformulaFinset_of_and_left hψ
    have hβ : β ∈ subformulaFinset φ := mem_subformulaFinset_of_and_right hψ
    simp [ih₁ hα w, ih₂ hβ w]
  | or α β ih₁ ih₂ =>
    have hα : α ∈ subformulaFinset φ := mem_subformulaFinset_of_or_left hψ
    have hβ : β ∈ subformulaFinset φ := mem_subformulaFinset_of_or_right hψ
    simp [ih₁ hα w, ih₂ hβ w]
  | imp α β ih₁ ih₂ =>
    have hα : α ∈ subformulaFinset φ := mem_subformulaFinset_of_imp_left hψ
    have hβ : β ∈ subformulaFinset φ := mem_subformulaFinset_of_imp_right hψ
    refine ⟨fun h u hwu huα ↦ ?_, fun h s hle hsα ↦ ?_⟩
    · have hproj : filtrationProj V φ w ≤ filtrationProj V φ u :=
        filtrationProj_mono V φ hwu
      exact (ih₂ hβ u).mp (h hproj ((ih₁ hα u).mpr huα))
    · obtain ⟨u, rfl⟩ := filtrationProj_surjective V φ s
      have himp_mem : α.imp β ∈ filtrationSignature V φ w :=
        mem_filtrationSignature_iff.mpr ⟨hψ, h⟩
      have hu_imp : Forces V u (α.imp β) :=
        (mem_filtrationSignature_iff.mp (hle himp_mem)).2
      have hu_α : Forces V u α := (ih₁ hα u).mp hsα
      exact (ih₂ hβ u).mpr (hu_imp le_rfl hu_α)

end FiltrationConstruction

end SubformulaFiltration

/-! #### Finite-Poset Relations and Order-Isomorphism Invariance -/

section FinPosetSemantics

variable {P : Type u}

/-- Decidable predicate expressing that a boolean relation `R : Fin k → Fin k → Bool` defines a
partial order on `Fin k`. -/
def IsPosetRel {k : ℕ} (R : Fin k → Fin k → Bool) : Prop :=
  (∀ x, R x x = true) ∧
  (∀ x y z, R x y = true → R y z = true → R x z = true) ∧
  (∀ x y, R x y = true → R y x = true → x = y)

/-- Characterization of `IsPosetRel`. -/
theorem isPosetRel_iff {k : ℕ} {R : Fin k → Fin k → Bool} :
    IsPosetRel R ↔
      (∀ x, R x x = true) ∧
      (∀ x y z, R x y = true → R y z = true → R x z = true) ∧
      (∀ x y, R x y = true → R y x = true → x = y) := Iff.rfl

/-- Decidable predicate expressing that a boolean valuation `val : vars → Fin k → Bool` is
upward-closed (persistent) along `R`. -/
def IsPersistentVal {k : ℕ} (R : Fin k → Fin k → Bool) {vars : Finset P}
    (val : vars → Fin k → Bool) : Prop :=
  ∀ (p : vars) (x y : Fin k), R x y = true → val p x = true → val p y = true

/-- Characterization of `IsPersistentVal`. -/
theorem isPersistentVal_iff {k : ℕ} {R : Fin k → Fin k → Bool} {vars : Finset P}
    {val : vars → Fin k → Bool} :
    IsPersistentVal R val ↔
      ∀ (p : vars) (x y : Fin k), R x y = true → val p x = true → val p y = true := Iff.rfl

private structure FinPosetCarrier {k : ℕ} (R : Fin k → Fin k → Bool) (hR : IsPosetRel R) :
    Type where
  val : Fin k

private instance instPartialOrderFinPosetCarrier {k : ℕ} {R : Fin k → Fin k → Bool}
    {hR : IsPosetRel R} : PartialOrder (FinPosetCarrier R hR) where
  le x y := R x.val y.val = true
  lt x y := R x.val y.val = true ∧ ¬ R y.val x.val = true
  le_refl x := hR.1 x.val
  le_trans _ _ _ := hR.2.1 _ _ _
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y hxy hyx := by
    cases x; cases y
    congr
    exact hR.2.2 _ _ hxy hyx

private def finPosetCarrierEquiv {k : ℕ} (R : Fin k → Fin k → Bool) (hR : IsPosetRel R) :
    FinPosetCarrier R hR ≃ Fin k where
  toFun := FinPosetCarrier.val
  invFun := FinPosetCarrier.mk
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFintypeFinPosetCarrier {k : ℕ} {R : Fin k → Fin k → Bool}
    {hR : IsPosetRel R} : Fintype (FinPosetCarrier R hR) :=
  Fintype.ofEquiv (Fin k) (finPosetCarrierEquiv R hR).symm

private lemma card_finPosetCarrier {k : ℕ} (R : Fin k → Fin k → Bool) (hR : IsPosetRel R) :
    Fintype.card (FinPosetCarrier R hR) = k := by
  rw [Fintype.card_congr (finPosetCarrierEquiv R hR), Fintype.card_fin]

private def upperSetOfPersistentVal {k : ℕ} {R : Fin k → Fin k → Bool}
    (hR : IsPosetRel R) {vars : Finset P} {val : vars → Fin k → Bool}
    (hV : IsPersistentVal R val) (p : P) : UpperSet (FinPosetCarrier R hR) :=
  ⟨{x : FinPosetCarrier R hR | ∃ h : p ∈ vars, val ⟨p, h⟩ x.val = true},
    fun _ _ hle ⟨hmem, hval⟩ ↦ ⟨hmem, hV ⟨p, hmem⟩ _ _ hle hval⟩⟩

private theorem forces_orderIso_iff {W₁ W₂ : Type*} [PartialOrder W₁] [PartialOrder W₂]
    (e : W₁ ≃o W₂) (V₁ : P → UpperSet W₁) (V₂ : P → UpperSet W₂) (ψ : IntFormula P)
    (hV : ∀ p ∈ ψ.varSet, ∀ x : W₁, x ∈ V₁ p ↔ e x ∈ V₂ p) (x : W₁) :
    Forces V₁ x ψ ↔ Forces V₂ (e x) ψ := by
  induction ψ generalizing x with
  | var p =>
    exact hV p (Set.mem_singleton p) x
  | bot => rfl
  | and α β ih₁ ih₂ =>
    exact and_congr
      (ih₁ (fun p hp ↦ hV p (Set.mem_union_left _ hp)) x)
      (ih₂ (fun p hp ↦ hV p (Set.mem_union_right _ hp)) x)
  | or α β ih₁ ih₂ =>
    exact or_congr
      (ih₁ (fun p hp ↦ hV p (Set.mem_union_left _ hp)) x)
      (ih₂ (fun p hp ↦ hV p (Set.mem_union_right _ hp)) x)
  | imp α β ih₁ ih₂ =>
    have hV₁ : ∀ p ∈ α.varSet, ∀ y : W₁, y ∈ V₁ p ↔ e y ∈ V₂ p :=
      fun p hp ↦ hV p (Set.mem_union_left _ hp)
    have hV₂ : ∀ p ∈ β.varSet, ∀ y : W₁, y ∈ V₁ p ↔ e y ∈ V₂ p :=
      fun p hp ↦ hV p (Set.mem_union_right _ hp)
    refine ⟨fun h u hle huα ↦ ?_, fun h y hle hyα ↦ ?_⟩
    · have hle' : x ≤ e.symm u := by
        rw [← e.le_iff_le]
        simpa using hle
      have hα' : Forces V₁ (e.symm u) α :=
        (ih₁ hV₁ (e.symm u)).mpr (by simpa using huα)
      simpa using (ih₂ hV₂ (e.symm u)).mp (h hle' hα')
    · exact (ih₂ hV₂ y).mpr (h (e.monotone hle) ((ih₁ hV₁ y).mp hyα))

end FinPosetSemantics

/-! #### Computable Finite-Poset Forcing, Quantitative FMP, and Exact Decision Procedure -/

section DecidableFiniteModelProperty

variable {P : Type u} [DecidableEq P]

/-- Computable boolean Kripke forcing on `(Fin k, R, val)` restricted to variables in `vars`. -/
def finForces {k : ℕ} (R : Fin k → Fin k → Bool) (vars : Finset P)
    (val : vars → Fin k → Bool) (w : Fin k) : IntFormula P → Bool
  | .var p => if h : p ∈ vars then val ⟨p, h⟩ w else false
  | .bot => false
  | .and α β => finForces R vars val w α && finForces R vars val w β
  | .or α β => finForces R vars val w α || finForces R vars val w β
  | .imp α β =>
    decide (∀ u : Fin k, R w u = true → finForces R vars val u α = true →
      finForces R vars val u β = true)

/-- Atomic clause for `finForces`. -/
@[simp] theorem finForces_var {k : ℕ} (R : Fin k → Fin k → Bool) (vars : Finset P)
    (val : vars → Fin k → Bool) (w : Fin k) (p : P) :
    finForces R vars val w (.var p) = if h : p ∈ vars then val ⟨p, h⟩ w else false := by rfl

/-- Falsum clause for `finForces`. -/
@[simp] theorem finForces_bot {k : ℕ} (R : Fin k → Fin k → Bool) (vars : Finset P)
    (val : vars → Fin k → Bool) (w : Fin k) :
    finForces R vars val w .bot = false := by rfl

/-- Conjunction clause for `finForces`. -/
@[simp] theorem finForces_and {k : ℕ} (R : Fin k → Fin k → Bool) (vars : Finset P)
    (val : vars → Fin k → Bool) (w : Fin k) (α β : IntFormula P) :
    finForces R vars val w (α.and β) =
      (finForces R vars val w α && finForces R vars val w β) := by rfl

/-- Disjunction clause for `finForces`. -/
@[simp] theorem finForces_or {k : ℕ} (R : Fin k → Fin k → Bool) (vars : Finset P)
    (val : vars → Fin k → Bool) (w : Fin k) (α β : IntFormula P) :
    finForces R vars val w (α.or β) =
      (finForces R vars val w α || finForces R vars val w β) := by rfl

/-- Implication clause for `finForces`. -/
@[simp] theorem finForces_imp {k : ℕ} (R : Fin k → Fin k → Bool) (vars : Finset P)
    (val : vars → Fin k → Bool) (w : Fin k) (α β : IntFormula P) :
    finForces R vars val w (α.imp β) =
      decide (∀ u : Fin k, R w u = true → finForces R vars val u α = true →
        finForces R vars val u β = true) := by rfl

private theorem finForces_eq_true_iff_forces {k : ℕ} {R : Fin k → Fin k → Bool}
    (hR : IsPosetRel R) {vars : Finset P} {val : vars → Fin k → Bool}
    (hV : IsPersistentVal R val) (w : Fin k) (ψ : IntFormula P) :
    finForces R vars val w ψ = true ↔
      Forces (upperSetOfPersistentVal hR hV) (⟨w⟩ : FinPosetCarrier R hR) ψ := by
  induction ψ generalizing w with
  | var p =>
    by_cases hp : p ∈ vars
    · simp [finForces, upperSetOfPersistentVal, hp]
    · simp [finForces, upperSetOfPersistentVal, hp]
  | bot =>
    simp [finForces]
  | and α β ih₁ ih₂ =>
    simp [finForces, ih₁ w, ih₂ w]
  | or α β ih₁ ih₂ =>
    simp [finForces, ih₁ w, ih₂ w]
  | imp α β ih₁ ih₂ =>
    simp only [finForces, decide_eq_true_eq, forces_imp]
    constructor
    · intro h ⟨u⟩ hle huα
      exact (ih₂ u).mp (h u hle ((ih₁ u).mpr huα))
    · intro h u hle huα
      exact (ih₂ u).mpr (h (u := ⟨u⟩) hle ((ih₁ u).mp huα))

/-- Bounded finite-poset validity predicate checking `φ` over all boolean partial orders on
`Fin k` (`k ≤ 2 ^ (subformulaFinset φ).card`) and all persistent valuations on `varFinset φ`. -/
def FinModelValid (φ : IntFormula P) : Prop :=
  ∀ (k : Fin (2 ^ (subformulaFinset φ).card + 1))
    (R : Fin k.1 → Fin k.1 → Bool), IsPosetRel R →
    ∀ (val : varFinset φ → Fin k.1 → Bool), IsPersistentVal R val →
    ∀ (w : Fin k.1), finForces R (varFinset φ) val w φ = true

/-- Unfolding characterization of `FinModelValid`. -/
theorem finModelValid_iff (φ : IntFormula P) :
    FinModelValid φ ↔
      ∀ (k : Fin (2 ^ (subformulaFinset φ).card + 1))
        (R : Fin k.1 → Fin k.1 → Bool), IsPosetRel R →
        ∀ (val : varFinset φ → Fin k.1 → Bool), IsPersistentVal R val →
        ∀ (w : Fin k.1), finForces R (varFinset φ) val w φ = true := Iff.rfl

private def decidableFinModelValid (φ : IntFormula P) : Decidable (FinModelValid φ) := by
  unfold FinModelValid IsPosetRel IsPersistentVal
  infer_instance

end DecidableFiniteModelProperty

end IntFormula

namespace IntProvable

section DecidableFiniteModelProperty

open IntFormula

variable {P : Type u} [DecidableEq P]

/-- Quantitative finite countermodel on `Fin n` with `1 ≤ n ≤ 2 ^ (subformulaFinset φ).card`
given explicitly as a boolean partial order `R` and persistent valuation `val` on `varFinset φ`. -/
theorem exists_fin_poset_countermodel_card_le {φ : IntFormula P}
    (hnot : ¬ IntProvable (∅ : Set (IntFormula P)) φ) :
    ∃ (n : ℕ), 1 ≤ n ∧ n ≤ 2 ^ (subformulaFinset φ).card ∧
      ∃ (R : Fin n → Fin n → Bool) (_ : IsPosetRel R)
        (val : varFinset φ → Fin n → Bool) (_ : IsPersistentVal R val) (w : Fin n),
        finForces R (varFinset φ) val w φ = false := by
  let V₀ := IntLindenbaum.spectrumValuation (∅ : Set (IntFormula P))
  have hnot_valid : ¬ ValidInKripke V₀ φ :=
    fun hv ↦ hnot (IntLindenbaum.validInKripke_spectrumValuation_iff_intProvable.mp hv)
  rw [validInKripke_iff] at hnot_valid
  push Not at hnot_valid
  obtain ⟨F₀, hF₀⟩ := hnot_valid
  let Wf := FiltrationWorld V₀ φ
  let n := Fintype.card Wf
  have hpos : 1 ≤ n := by
    have : Nonempty Wf := ⟨filtrationProj V₀ φ F₀⟩
    exact Fintype.card_pos
  have hle : n ≤ 2 ^ (subformulaFinset φ).card := card_filtrationWorld_le V₀ φ
  let e : Wf ≃ Fin n := Fintype.equivFin Wf
  classical
  let R : Fin n → Fin n → Bool := fun x y ↦ decide (e.symm x ≤ e.symm y)
  have hR : IsPosetRel R :=
    ⟨fun x ↦ decide_eq_true le_rfl,
      fun x y z hxy hyz ↦ decide_eq_true ((of_decide_eq_true hxy).trans (of_decide_eq_true hyz)),
      fun x y hxy hyx ↦ e.symm.injective (le_antisymm (of_decide_eq_true hxy)
        (of_decide_eq_true hyx))⟩
  let val : varFinset φ → Fin n → Bool := fun p x ↦
    decide (e.symm x ∈ filtrationValuation V₀ φ p.1)
  have hV : IsPersistentVal R val := fun p x y hxy hx ↦
    decide_eq_true ((filtrationValuation V₀ φ p.1).upper (of_decide_eq_true hxy)
      (of_decide_eq_true hx))
  let eIso : FinPosetCarrier R hR ≃o Wf :=
    { toEquiv := (finPosetCarrierEquiv R hR).trans e.symm
      map_rel_iff' := fun {a b} ↦ by
        change (e.symm a.val ≤ e.symm b.val) ↔ decide (e.symm a.val ≤ e.symm b.val) = true
        exact decide_eq_true_iff.symm }
  refine ⟨n, hpos, hle, R, hR, val, hV, e (filtrationProj V₀ φ F₀), ?_⟩
  rw [Bool.eq_false_iff]
  intro htrue
  have hforces_car : Forces (upperSetOfPersistentVal hR hV)
      (⟨e (filtrationProj V₀ φ F₀)⟩ : FinPosetCarrier R hR) φ :=
    (finForces_eq_true_iff_forces hR hV (e (filtrationProj V₀ φ F₀)) φ).mp htrue
  have hV_agree : ∀ p ∈ φ.varSet, ∀ x : FinPosetCarrier R hR,
      x ∈ upperSetOfPersistentVal hR hV p ↔ eIso x ∈ filtrationValuation V₀ φ p := by
    intro p hp x
    have hp' : p ∈ varFinset φ := mem_varFinset_iff.mpr hp
    simp only [upperSetOfPersistentVal]
    constructor
    · rintro ⟨_, hx⟩
      exact of_decide_eq_true hx
    · intro hx
      exact ⟨hp', decide_eq_true hx⟩
  have hforces_Wf : Forces (filtrationValuation V₀ φ)
      (eIso ⟨e (filtrationProj V₀ φ F₀)⟩) φ :=
    (forces_orderIso_iff eIso (upperSetOfPersistentVal hR hV) (filtrationValuation V₀ φ)
      φ hV_agree ⟨e (filtrationProj V₀ φ F₀)⟩).mp hforces_car
  have heq_w : eIso ⟨e (filtrationProj V₀ φ F₀)⟩ = filtrationProj V₀ φ F₀ := by
    change e.symm (e (filtrationProj V₀ φ F₀)) = filtrationProj V₀ φ F₀
    exact e.symm_apply_apply _
  rw [heq_w] at hforces_Wf
  exact hF₀ ((filtration_truth_iff V₀ φ (self_mem_subformulaFinset φ) F₀).mp hforces_Wf)

/-- Quantitative Finite Model Property: every intuitionistically unprovable formula `φ` has a
finite Kripke poset countermodel of cardinality at most `2 ^ (subformulaFinset φ).card`. -/
theorem exists_finite_kripke_countermodel_card_le {φ : IntFormula P}
    (hnot : ¬ IntProvable (∅ : Set (IntFormula P)) φ) :
    ∃ (W : Type) (_ : PartialOrder W) (_ : Fintype W) (V : P → UpperSet W) (w : W),
      Fintype.card W ≤ 2 ^ (subformulaFinset φ).card ∧ ¬ Forces V w φ := by
  obtain ⟨n, _, hle, R, hR, val, hV, w, hfalse⟩ := exists_fin_poset_countermodel_card_le hnot
  refine ⟨FinPosetCarrier R hR, inferInstance, inferInstance,
    upperSetOfPersistentVal hR hV, ⟨w⟩, ?_, fun hforces ↦ ?_⟩
  · rw [card_finPosetCarrier]
    exact hle
  · have htrue : finForces R (varFinset φ) val w φ = true :=
      (finForces_eq_true_iff_forces hR hV w φ).mpr hforces
    rw [hfalse] at htrue
    exact Bool.false_ne_true htrue

/-- Quantitative Kripke completeness on finite posets of cardinality at most
`2 ^ (subformulaFinset φ).card`. -/
theorem empty_iff_forall_card_le (φ : IntFormula P) :
    IntProvable (∅ : Set (IntFormula P)) φ ↔
      ∀ (W : Type) [PartialOrder W] [Fintype W],
        Fintype.card W ≤ 2 ^ (subformulaFinset φ).card →
        KripkeValidOn W φ := by
  refine ⟨fun h W _ _ _ ↦ h.kripkeValidOn, fun h ↦ ?_⟩
  by_contra hnot
  obtain ⟨W, instP, instF, V, w, hcard, hnotF⟩ :=
    exists_finite_kripke_countermodel_card_le hnot
  exact hnotF (@h W instP instF hcard V w)

/-- Exact equivalence between intuitionistic provability `IntProvable ∅ φ` and bounded finite
poset validity `IntFormula.FinModelValid φ`. -/
theorem empty_iff_finModelValid (φ : IntFormula P) :
    IntProvable (∅ : Set (IntFormula P)) φ ↔ FinModelValid φ := by
  refine ⟨fun hprov k R hR val hV w ↦ ?_, fun hvalid ↦ ?_⟩
  · exact (finForces_eq_true_iff_forces hR hV w φ).mpr
      (hprov.kripkeValidOn (W := FinPosetCarrier R hR) (upperSetOfPersistentVal hR hV) ⟨w⟩)
  · by_contra hnot
    obtain ⟨n, _, hle, R, hR, val, hV, w, hfalse⟩ :=
      exists_fin_poset_countermodel_card_le hnot
    have htrue : finForces R (varFinset φ) val w φ = true :=
      hvalid ⟨n, Nat.lt_succ_of_le hle⟩ R hR val hV w
    rw [hfalse] at htrue
    exact Bool.false_ne_true htrue

/-- Computable decision procedure for intuitionistic tautology provability `IntProvable ∅ φ`
obtained by exhaustive verification over all finite posets of cardinality at most
`2 ^ (subformulaFinset φ).card`. -/
def decidableEmpty (φ : IntFormula P) :
    Decidable (IntProvable (∅ : Set (IntFormula P)) φ) :=
  let _ : Decidable (FinModelValid φ) := decidableFinModelValid φ
  decidable_of_iff (FinModelValid φ) (empty_iff_finModelValid φ).symm

/-- Boolean decision function for intuitionistic propositional theoremhood `IntProvable ∅ φ`. -/
def decideEmpty (φ : IntFormula P) : Bool :=
  @decide (IntProvable (∅ : Set (IntFormula P)) φ) (decidableEmpty φ)

/-- Soundness and completeness of `decideEmpty`: `decideEmpty φ = true` iff
`IntProvable ∅ φ`. -/
@[simp] theorem decideEmpty_eq_true_iff (φ : IntFormula P) :
    decideEmpty φ = true ↔ IntProvable (∅ : Set (IntFormula P)) φ := by
  simp [decideEmpty]

/-- Refutation characterization of `decideEmpty`: `decideEmpty φ = false` iff
`¬ IntProvable ∅ φ`. -/
@[simp] theorem decideEmpty_eq_false_iff (φ : IntFormula P) :
    decideEmpty φ = false ↔ ¬ IntProvable (∅ : Set (IntFormula P)) φ := by
  simp [decideEmpty]

/-- **Quantitative Finite Model Property and Exact Decidability of IPC**:
intuitionistic theoremhood `IntProvable ∅ φ` is equivalent to Kripke validity on all finite
partial orders of cardinality at most `2 ^ (subformulaFinset φ).card`, and admits an explicit
finite-search decision procedure. -/
theorem finiteModelProperty_decidable (φ : IntFormula P) :
    (IntProvable (∅ : Set (IntFormula P)) φ ↔
      ∀ (W : Type) [PartialOrder W] [Fintype W],
        Fintype.card W ≤ 2 ^ (subformulaFinset φ).card →
        KripkeValidOn W φ) ∧
    Nonempty (Decidable (IntProvable (∅ : Set (IntFormula P)) φ)) :=
  ⟨empty_iff_forall_card_le φ, ⟨decidableEmpty φ⟩⟩

end DecidableFiniteModelProperty

end IntProvable

/-! ### Section 3: Kleene–Aczel Slash, Harrop Rule, and Jankov–De Morgan Logic `KC` -/

section HarropSlashAndKC

namespace IntProvable

variable {P : Type u} {Γ : Set (IntFormula P)} {φ ψ : IntFormula P}

/-- Kleene–Aczel slash relation `IntProvable.AczelSlash Γ φ`, giving a direct
realizability-style characterization of provability under Harrop premise sets. -/
def AczelSlash (Γ : Set (IntFormula P)) : IntFormula P → Prop
  | .var p => IntProvable Γ (.var p)
  | .bot => IntProvable Γ .bot
  | .and φ ψ => AczelSlash Γ φ ∧ AczelSlash Γ ψ
  | .or φ ψ => AczelSlash Γ φ ∨ AczelSlash Γ ψ
  | .imp φ ψ => IntProvable Γ (φ.imp ψ) ∧ (AczelSlash Γ φ → AczelSlash Γ ψ)

/-- Atomic clause for `AczelSlash`. -/
@[simp] theorem aczelSlash_var (p : P) :
    AczelSlash Γ (.var p) ↔ IntProvable Γ (.var p) := Iff.rfl

/-- Falsum clause for `AczelSlash`. -/
@[simp] theorem aczelSlash_bot :
    AczelSlash Γ .bot ↔ IntProvable Γ .bot := Iff.rfl

/-- Conjunction clause for `AczelSlash`. -/
@[simp] theorem aczelSlash_and :
    AczelSlash Γ (φ.and ψ) ↔ AczelSlash Γ φ ∧ AczelSlash Γ ψ := Iff.rfl

/-- Disjunction clause for `AczelSlash`. -/
@[simp] theorem aczelSlash_or :
    AczelSlash Γ (φ.or ψ) ↔ AczelSlash Γ φ ∨ AczelSlash Γ ψ := Iff.rfl

/-- Implication clause for `AczelSlash`. -/
@[simp] theorem aczelSlash_imp :
    AczelSlash Γ (φ.imp ψ) ↔
      IntProvable Γ (φ.imp ψ) ∧ (AczelSlash Γ φ → AczelSlash Γ ψ) := Iff.rfl

/-- Soundness of Kleene–Aczel slash: `AczelSlash Γ φ` always implies `IntProvable Γ φ`. -/
theorem aczelSlash_imp_intProvable {φ : IntFormula P} (h : AczelSlash Γ φ) :
    IntProvable Γ φ := by
  induction φ with
  | var _ | bot => exact h
  | and _ _ ih₁ ih₂ => exact IntProvable.and_intro (ih₁ h.1) (ih₂ h.2)
  | or α β ih₁ ih₂ =>
    exact h.elim (fun h₁ ↦ .mp (.axD1 α β) (ih₁ h₁)) (fun h₂ ↦ .mp (.axD2 α β) (ih₂ h₂))
  | imp _ _ _ _ => exact h.1

/-- Ex falso for Kleene–Aczel slash: if `Γ ⊢_IPC ⊥`, then `AczelSlash Γ φ` holds for every `φ`. -/
theorem aczelSlash_of_intProvable_bot (hbot : IntProvable Γ .bot) (φ : IntFormula P) :
    AczelSlash Γ φ := by
  induction φ with
  | var p => exact .mp (.axEFQ (.var p)) hbot
  | bot => exact hbot
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | or _ _ ih₁ _ => exact Or.inl ih₁
  | imp α β _ ih₂ => exact ⟨.mp (.axEFQ (α.imp β)) hbot, fun _ ↦ ih₂⟩

/-- Every provable Harrop formula satisfies the Kleene–Aczel slash relation. -/
theorem aczelSlash_of_isHarrop {θ : IntFormula P}
    (hθ : θ.IsHarrop) (hprov : IntProvable Γ θ) : AczelSlash Γ θ := by
  induction hθ with
  | var _ => exact hprov
  | bot => exact hprov
  | and _ _ ih₁ ih₂ =>
    exact ⟨ih₁ hprov.and_elim_left, ih₂ hprov.and_elim_right⟩
  | imp _ _ ih₂ =>
    exact ⟨hprov, fun hα ↦ ih₂ (.mp hprov (aczelSlash_imp_intProvable hα))⟩

/-- Fundamental theorem of Kleene–Aczel slash: whenever every formula in `Γ` is Harrop,
every formula provable from `Γ` satisfies `AczelSlash Γ`. -/
theorem aczelSlash_of_intProvable_of_forall_isHarrop
    (hΓ : ∀ θ ∈ Γ, θ.IsHarrop) (hprov : IntProvable Γ φ) :
    AczelSlash Γ φ := by
  induction hprov with
  | hyp hmem =>
    exact aczelSlash_of_isHarrop (hΓ _ hmem) (.hyp hmem)
  | mp _ _ ih₁ ih₂ =>
    exact ih₁.2 ih₂
  | axI1 α β =>
    exact ⟨.axI1 α β, fun hα ↦ ⟨.mp (.axI1 α β) (aczelSlash_imp_intProvable hα), fun _ ↦ hα⟩⟩
  | axI2 α β γ =>
    refine ⟨.axI2 α β γ, fun h₁ ↦ ⟨.mp (.axI2 α β γ) h₁.1, fun h₂ ↦ ?_⟩⟩
    exact ⟨.mp (.mp (.axI2 α β γ) h₁.1) h₂.1, fun h₃ ↦ (h₁.2 h₃).2 (h₂.2 h₃)⟩
  | axC1 α β =>
    exact ⟨.axC1 α β, fun h ↦ h.1⟩
  | axC2 α β =>
    exact ⟨.axC2 α β, fun h ↦ h.2⟩
  | axC3 α β =>
    exact ⟨.axC3 α β, fun hα ↦
      ⟨.mp (.axC3 α β) (aczelSlash_imp_intProvable hα), fun hβ ↦ ⟨hα, hβ⟩⟩⟩
  | axD1 α β =>
    exact ⟨.axD1 α β, fun hα ↦ Or.inl hα⟩
  | axD2 α β =>
    exact ⟨.axD2 α β, fun hβ ↦ Or.inr hβ⟩
  | axD3 α β γ =>
    refine ⟨.axD3 α β γ, fun h₁ ↦ ⟨.mp (.axD3 α β γ) h₁.1, fun h₂ ↦ ?_⟩⟩
    exact ⟨.mp (.mp (.axD3 α β γ) h₁.1) h₂.1, fun h₃ ↦ h₃.elim h₁.2 h₂.2⟩
  | axEFQ α =>
    exact ⟨.axEFQ α, fun hbot ↦ aczelSlash_of_intProvable_bot hbot α⟩

/-- Exact Kleene–Aczel slash characterization for Harrop theories: if every premise in `Γ` is
Harrop, then `AczelSlash Γ φ ↔ IntProvable Γ φ`. -/
theorem aczelSlash_iff_intProvable_of_forall_isHarrop
    (hΓ : ∀ θ ∈ Γ, θ.IsHarrop) :
    AczelSlash Γ φ ↔ IntProvable Γ φ :=
  ⟨aczelSlash_imp_intProvable, aczelSlash_of_intProvable_of_forall_isHarrop hΓ⟩

/-- Harrop's implication-disjunction rule proved directly via `AczelSlash`: for Harrop premises
`Γ` and a Harrop antecedent `α`, `Γ ⊢_IPC α → (φ ∨ ψ)` iff `Γ ⊢_IPC α → φ` or
`Γ ⊢_IPC α → ψ`. -/
theorem harropRule_imp_or_iff {α : IntFormula P}
    (hΓ : ∀ θ ∈ Γ, θ.IsHarrop) (hα : α.IsHarrop) :
    IntProvable Γ (α.imp (φ.or ψ)) ↔
      IntProvable Γ (α.imp φ) ∨ IntProvable Γ (α.imp ψ) := by
  rw [← IntProvable.insert_iff, ← IntProvable.insert_iff, ← IntProvable.insert_iff]
  have hΓ' : ∀ θ ∈ insert α Γ, θ.IsHarrop := fun θ hθ ↦ by
    rcases Set.mem_insert_iff.mp hθ with rfl | hmem
    · exact hα
    · exact hΓ θ hmem
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (.mp (.axD1 φ ψ)) (.mp (.axD2 φ ψ))⟩
  exact ((aczelSlash_iff_intProvable_of_forall_isHarrop hΓ').mpr h).imp
    aczelSlash_imp_intProvable aczelSlash_imp_intProvable

end IntProvable

/-! #### Explicit 2-Element Chain Countermodel for Excluded Middle -/

namespace IntFormula

variable {P : Type u}

/-- Persistent valuation on the 2-element chain `Bool` (`false < true`) assigning `{true}` to
every propositional variable. -/
def twoChainValuation (P : Type u) : P → UpperSet Bool :=
  fun _ ↦ UpperSet.Ici true

/-- Definitional unfolding of `twoChainValuation`. -/
lemma twoChainValuation_def (P : Type u) :
    twoChainValuation P = fun _ ↦ UpperSet.Ici true := by rfl

/-- Pointwise evaluation of `twoChainValuation`. -/
@[simp] theorem mem_twoChainValuation_iff (p : P) (b : Bool) :
    b ∈ twoChainValuation P p ↔ b = true := by
  simp only [twoChainValuation, UpperSet.mem_Ici_iff]
  cases b <;> decide

/-- At the root `false` of the 2-element chain `Bool`, excluded middle `var p ∨ ¬(var p)` is
falsified under `twoChainValuation P`. -/
theorem not_forces_twoChain_excludedMiddle (p : P) :
    ¬ Forces (twoChainValuation P) false ((var p).or (var p).neg) := by
  rintro (hvar | hneg)
  · simp at hvar
  · have htrue : Forces (twoChainValuation P) true (.var p) := by simp
    exact hneg (Bool.false_le true) htrue

end IntFormula

/-! #### Jankov–De Morgan Logic `KC` and Strict Separation `IPC ⊊ KC ⊊ CPC` -/

namespace JankovLogic

variable {P : Type u} {Γ Δ : Set (IntFormula P)} {φ ψ : IntFormula P}

/-- Axiom schema set `{¬α ∨ ¬¬α | α : IntFormula P}` defining Jankov–De Morgan logic `KC`. -/
def weakEMSet (P : Type u) : Set (IntFormula P) :=
  {θ | ∃ α : IntFormula P, θ = IntFormula.weakEM α}

/-- Definitional unfolding of `weakEMSet`. -/
lemma weakEMSet_def (P : Type u) :
    weakEMSet P = {θ | ∃ α : IntFormula P, θ = IntFormula.weakEM α} := by rfl

/-- Membership characterization for `weakEMSet P`. -/
theorem mem_weakEMSet_iff {θ : IntFormula P} :
    θ ∈ weakEMSet P ↔ ∃ α : IntFormula P, θ = IntFormula.weakEM α := Iff.rfl

/-- Provability in Jankov–De Morgan logic `KC = IPC + {¬α ∨ ¬¬α}` from premises `Γ`. -/
def Provable (Γ : Set (IntFormula P)) (φ : IntFormula P) : Prop :=
  IntProvable (Γ ∪ weakEMSet P) φ

/-- Definitional unfolding of `JankovLogic.Provable`. -/
lemma provable_def (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    Provable Γ φ = IntProvable (Γ ∪ weakEMSet P) φ := by rfl

/-- Characterization of `JankovLogic.Provable Γ φ` as intuitionistic provability from
`Γ ∪ weakEMSet P`. -/
@[simp] theorem provable_iff :
    Provable Γ φ ↔ IntProvable (Γ ∪ weakEMSet P) φ := Iff.rfl

/-- Every theorem of `IPC` from `Γ` is provable in `KC` from `Γ`. -/
theorem Provable.of_intProvable (h : IntProvable Γ φ) : Provable Γ φ :=
  h.mono Set.subset_union_left

/-- Every instance of weak excluded middle `¬φ ∨ ¬¬φ` is provable in `KC`. -/
theorem Provable.weakEM (φ : IntFormula P) :
    Provable Γ (IntFormula.weakEM φ) :=
  IntProvable.hyp (Set.mem_union_right _ ⟨φ, rfl⟩)

/-- Monotonicity of `KC` provability under premise inclusion `Γ ⊆ Δ`. -/
theorem Provable.mono (hsub : Γ ⊆ Δ) (h : Provable Γ φ) : Provable Δ φ :=
  IntProvable.mono (Set.union_subset_union_left _ hsub) h

/-- Deduction theorem for Jankov–De Morgan logic `KC`. -/
theorem Provable.insert_iff :
    Provable (insert φ Γ) ψ ↔ Provable Γ (φ.imp ψ) := by
  rw [provable_iff, provable_iff, Set.insert_union, IntProvable.insert_iff]

/-- Every theorem of `KC` from `Γ` is classically provable (`CPC`) from `Γ`. -/
theorem Provable.toClassic (h : Provable Γ φ) : ClassicIntProvable Γ φ := by
  refine IntProvable.of_forall_provable h fun θ hθ ↦ ?_
  rcases hθ with hΓ | ⟨α, rfl⟩
  · exact ClassicIntProvable.hyp hΓ
  · exact ClassicIntProvable.em α.neg

/-- Soundness of `KC` on every upward-directed Kripke preorder (`Order.IsUpwardDirectedAbove W`). -/
theorem Provable.validInKripke_of_isUpwardDirectedAbove
    {W : Type*} [Preorder W] (hdir : Order.IsUpwardDirectedAbove W)
    {V : P → UpperSet W} (hprov : Provable Γ φ)
    (hΓ : ∀ ψ ∈ Γ, IntFormula.ValidInKripke V ψ) :
    IntFormula.ValidInKripke V φ := by
  refine hprov.validInKripke_of_forall_validInKripke fun θ hθ ↦ ?_
  rcases hθ with hmem | ⟨α, rfl⟩
  · exact hΓ θ hmem
  · exact hdir.kripkeValidOn_weakEM α V

/-- Frame soundness of `KC` on every upward-directed preorder. -/
theorem Provable.kripkeValidOn_of_isUpwardDirectedAbove
    {W : Type*} [Preorder W] (hdir : Order.IsUpwardDirectedAbove W)
    (hprov : Provable (∅ : Set (IntFormula P)) φ) :
    IntFormula.KripkeValidOn W φ := fun _ ↦
  hprov.validInKripke_of_isUpwardDirectedAbove hdir fun _ h ↦ h.elim

/-- Frame soundness of `KC` on every preorder with a top element `⊤`. -/
theorem Provable.kripkeValidOn_of_orderTop
    {W : Type*} [Preorder W] [OrderTop W]
    (hprov : Provable (∅ : Set (IntFormula P)) φ) :
    IntFormula.KripkeValidOn W φ :=
  hprov.kripkeValidOn_of_isUpwardDirectedAbove (fun _ _ _ _ _ ↦ ⟨⊤, le_top, le_top⟩)

/-- Excluded middle `p ∨ ¬p` is not provable in Jankov–De Morgan logic `KC`, witnessed by the
2-element chain `Bool` (which has a top element and therefore validates `KC`). -/
theorem Provable.not_empty_em (p : P) :
    ¬ Provable (∅ : Set (IntFormula P)) ((IntFormula.var p).or (IntFormula.var p).neg) := by
  intro hprov
  have hvalid : IntFormula.KripkeValidOn Bool ((IntFormula.var p).or (IntFormula.var p).neg) :=
    hprov.kripkeValidOn_of_orderTop
  exact IntFormula.not_forces_twoChain_excludedMiddle p
    (hvalid (IntFormula.twoChainValuation P) false)

/-- **Strict Separation Theorem `IPC ⊊ KC ⊊ CPC`**:
1. `IPC ⊆ KC` and `weakEM (var p)` witnesses `IPC ≠ KC` (via `Order.ForkPoset`);
2. `KC ⊆ CPC` and `(var p) ∨ ¬(var p)` witnesses `KC ≠ CPC` (via `Bool`). -/
theorem strict_separation_ipc_kc_cpc (p : P) :
    (∀ φ : IntFormula P, IntProvable ∅ φ → Provable ∅ φ) ∧
    (∃ φ : IntFormula P, Provable ∅ φ ∧ ¬ IntProvable ∅ φ) ∧
    (∀ φ : IntFormula P, Provable ∅ φ → ClassicIntProvable ∅ φ) ∧
    (∃ φ : IntFormula P, ClassicIntProvable ∅ φ ∧ ¬ Provable ∅ φ) :=
  ⟨fun _ ↦ Provable.of_intProvable,
    ⟨IntFormula.weakEM (.var p),
      Provable.weakEM (.var p),
      IntProvable.not_intProvable_empty_weakEM p⟩,
    fun _ ↦ Provable.toClassic,
    ⟨(IntFormula.var p).or (IntFormula.var p).neg,
      ClassicIntProvable.em (.var p),
      Provable.not_empty_em p⟩⟩

/-- Jankov–De Morgan logic `KC` fails the Disjunction Property: it proves `¬p ∨ ¬¬p`, while
neither `¬p` nor `¬¬p` is provable in `KC`. -/
theorem not_disjunctionProperty (p : P) :
    Provable (∅ : Set (IntFormula P)) ((IntFormula.var p).neg.or (IntFormula.var p).neg.neg) ∧
    ¬ Provable (∅ : Set (IntFormula P)) (IntFormula.var p).neg ∧
    ¬ Provable (∅ : Set (IntFormula P)) (IntFormula.var p).neg.neg := by
  refine ⟨Provable.weakEM (.var p), ?_, ?_⟩
  · intro h
    exact ClassicIntProvable.not_classicIntProvable_empty_neg_var p h.toClassic
  · intro h
    have hcl : ClassicIntProvable (∅ : Set (IntFormula P)) (IntFormula.var p).neg.neg :=
      h.toClassic
    have hev := hcl.eval_eq_top (B := Bool) (v := fun _ ↦ false) (IntFormula.modelsTheory_empty _)
    simp at hev

end JankovLogic

end HarropSlashAndKC

/-! ### Section 4: Non-Vacuity Witnesses -/

section NonVacuity

namespace IntFormula

variable {P : Type u}

/-- Non-vacuity witness for `subformulaFinset`: `IntFormula.top` has at least two distinct
subformulas (`bot` and `bot.imp bot`). -/
theorem exists_subformulaFinset_nontrivial [DecidableEq P] :
    ∃ φ : IntFormula P, 2 ≤ (subformulaFinset φ).card := by
  refine ⟨top, ?_⟩
  have hcard : (subformulaFinset (top : IntFormula P)).card = 2 := by
    simp [top_def, Finset.card_insert_of_notMem]
  omega

/-- Non-vacuity witness for `FiltrationWorld`: filtering the 2-element chain
`(Bool, twoChainValuation)` on `var p` yields a nontrivial finite poset with two distinct
signatures. -/
theorem exists_filtrationWorld_nontrivial [DecidableEq P] (p : P) :
    ∃ (W : Type) (_ : PartialOrder W) (V : P → UpperSet W) (φ : IntFormula P),
      Nontrivial (FiltrationWorld V φ) := by
  refine ⟨Bool, inferInstance, twoChainValuation P, .var p, ?_⟩
  refine ⟨⟨filtrationProj (twoChainValuation P) (.var p) false,
    filtrationProj (twoChainValuation P) (.var p) true, ?_⟩⟩
  intro heq
  have hmem_true : var p ∈
      (filtrationProj (twoChainValuation P) (.var p) true).carrier := by
    simp
  rw [← heq] at hmem_true
  simp at hmem_true

end IntFormula

namespace IntProvable

variable {P : Type u}

/-- Non-vacuity witness for `AczelSlash`: `IntFormula.top` satisfies `AczelSlash ∅` while
`IntFormula.bot` does not. -/
theorem exists_aczelSlash_and_not :
    (∃ φ : IntFormula P, AczelSlash (∅ : Set (IntFormula P)) φ) ∧
    (∃ ψ : IntFormula P, ¬ AczelSlash (∅ : Set (IntFormula P)) ψ) := by
  refine ⟨⟨IntFormula.top, ⟨IntProvable.top, fun h ↦ h⟩⟩, ⟨.bot, ?_⟩⟩
  exact IntProvable.not_intProvable_empty_bot

end IntProvable

namespace JankovLogic

variable {P : Type u}

/-- Non-vacuity witness for `JankovLogic.Provable`: `IntFormula.top` is provable in `KC` while
`IntFormula.bot` is not. -/
theorem exists_provable_and_not :
    (∃ φ : IntFormula P, Provable (∅ : Set (IntFormula P)) φ) ∧
    (∃ ψ : IntFormula P, ¬ Provable (∅ : Set (IntFormula P)) ψ) :=
  ⟨⟨IntFormula.top, Provable.of_intProvable IntProvable.top⟩,
    ⟨.bot, fun h ↦ ClassicIntProvable.not_classicIntProvable_empty_bot h.toClassic⟩⟩

end JankovLogic

end NonVacuity

end PaperLib
