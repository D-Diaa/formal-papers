module

public import PaperLib.ModelTheory.UniversalAlgebra.TermEquivalence

import Mathlib.Tactic.FinCases

/-!
# Abstract Algebraic Logic and Blok–Pigozzi Algebraizability

This module develops finitary structural deductive systems (`IsDeductiveClosure`,
`DeductiveSystem`) built on Mathlib's `ClosureOperator (Set (L.Term ℕ))`, Hilbert-style calculi
(`InferenceRule`, `HilbertPresentation`, `HilbertPresentation.Derives`), axiomatic extensions
(`DeductiveSystem.axiomaticExtension`, `AxiomaticExtension`) and their complete lattice structure,
algebraic semantics and equivalent algebraic semantics (`DefiningEquations`, `EquivalenceFormulas`,
`IsAlgebraicSemantics`, `IsEquivalentAlgebraicSemantics`), Blok–Pigozzi algebraizability
(`IsBPAlgebraizable`), the Blok–Pigozzi axiomatic-extension and dual-isomorphism theorems
(`AxiomaticExtension S ≃o (Subvariety K)ᵒᵈ`), and a concrete non-degenerate instantiation via the
`0`-assertional deductive system of associative unital rings (`ringZeroLogic`).

## Main declarations

- `FirstOrder.Language.IsDeductiveClosure`, `FirstOrder.Language.DeductiveSystem`,
  `FirstOrder.Language.DeductiveSystem.ofEntails`, `FirstOrder.Language.DeductiveSystem.entails`,
  `FirstOrder.Language.DeductiveSystem.theorems`, `FirstOrder.Language.InferenceRule`,
  `FirstOrder.Language.HilbertPresentation`, `FirstOrder.Language.HilbertPresentation.Derives`,
  `FirstOrder.Language.HilbertPresentation.toDeductiveSystem`: finitary structural Tarski closure
  operators, syntactic inference rules, Hilbert presentations, and generated deductive systems.
- `FirstOrder.Language.substClosure`, `FirstOrder.Language.DeductiveSystem.axiomaticExtension`,
  `FirstOrder.Language.HilbertPresentation.addAxioms`,
  `FirstOrder.Language.HilbertPresentation.toDeductiveSystem_addAxioms`,
  `FirstOrder.Language.AxiomaticExtension`,
  `FirstOrder.Language.AxiomaticExtension.le_iff_theorems_subset`,
  `FirstOrder.Language.AxiomaticExtension.instCompleteLattice`: substitution closure, axiomatic
  extensions of deductive systems and Hilbert calculi, and the complete lattice `Ext(S)`.
- `FirstOrder.Language.DefiningEquations`, `FirstOrder.Language.EquivalenceFormulas`,
  `FirstOrder.Language.IsAlgebraicSemantics`,
  `FirstOrder.Language.HilbertPresentation.soundness_of_axioms_and_rules`,
  `FirstOrder.Language.isAlgebraicSemantics_of_quotient`,
  `FirstOrder.Language.IsEquivalentAlgebraicSemantics`,
  `FirstOrder.Language.isEquivalentAlgebraicSemantics_iff_pointwise`,
  `FirstOrder.Language.IsEquivalentAlgebraicSemantics.to_classS`,
  `FirstOrder.Language.IsBPAlgebraizable`,
  `FirstOrder.Language.IsEquivalentAlgebraicSemantics.isBPAlgebraizable`: defining equations,
  equivalence formulas, algebraic and equivalent algebraic semantics, Lindenbaum–Tarski quotient
  completeness, and Blok–Pigozzi algebraizability.
- `FirstOrder.Language.modOfAxioms`, `FirstOrder.Language.isEquationalVariety_modOfAxioms`,
  `FirstOrder.Language.axiomsOfClass`,
  `FirstOrder.Language.IsEquivalentAlgebraicSemantics.axiomaticExtensionOfClassS`,
  `FirstOrder.Language.IsEquivalentAlgebraicSemantics.axiomaticExtension`,
  `FirstOrder.Language.modOfAxioms_theorems_axiomaticExtension`,
  `FirstOrder.Language.modOfAxioms_axiomsOfClass`,
  `FirstOrder.Language.axiomsOfClass_modOfAxioms_theorems`,
  `FirstOrder.Language.IsEquivalentAlgebraicSemantics.axiomaticExtensionOrderIsoSubvariety`,
  `FirstOrder.Language.IsEquivalentAlgebraicSemantics.card_axiomaticExtension_eq_card_subvariety`,
  `FirstOrder.Language.IsEquivalentAlgebraicSemantics.card_axiomaticExtension_eq_continuum`,
  `FirstOrder.Language.IsBPAlgebraizable.axiomaticExtension`,
  `FirstOrder.Language.IsBPAlgebraizable.ofAxiomaticExtension`: the Blok–Pigozzi axiomatic
  extension theorem, dual order isomorphism between `AxiomaticExtension S` and `(Subvariety K)ᵒᵈ`,
  and induced cardinality identities.
- `FirstOrder.Language.ringZeroHilbert`, `FirstOrder.Language.ringZeroLogic`,
  `FirstOrder.Language.ringDefiningEquations`, `FirstOrder.Language.ringEquivalenceFormulas`,
  `FirstOrder.Language.isEquivalentAlgebraicSemantics_ringZeroLogic`,
  `FirstOrder.Language.isBPAlgebraizable_ringZeroLogic`,
  `FirstOrder.Language.instNontrivialAxiomaticExtensionRingZeroLogic`: non-degenerate instantiation
  of Blok–Pigozzi algebraizability for the `0`-assertional logic of associative unital rings.

## References

- W. J. Blok and D. Pigozzi, *Algebraizable Logics*, Memoirs of the American Mathematical Society
  396, 1989.
- J. M. Font, *Abstract Algebraic Logic: An Introductory Textbook*, Studies in Logic 60, College
  Publications, 2016.
- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in
  Mathematics 78, Springer, 1981.
-/

public section

universe u v w

open FirstOrder CategoryTheory

namespace FirstOrder.Language

/-! ### Consequence Relations, Deductive Systems, and Hilbert Presentations -/

section DeductiveSystems

variable {L : Language.{u, v}}

/-- Predicate characterizing finitary structural Tarski consequence operators on `Set (L.Term ℕ)`:
every consequence `φ ∈ C Γ` is witnessed by a finite subset `Γ' ⊆ Γ`, and consequence is preserved
under simultaneous substitutions `σ : ℕ → L.Term ℕ`. -/
structure IsDeductiveClosure (C : ClosureOperator (Set (L.Term ℕ))) : Prop where
  /-- Finitariness: every `φ ∈ C Γ` belongs to `C Γ'` for some finite subset `Γ' ⊆ Γ`. -/
  finitary : ∀ {Γ : Set (L.Term ℕ)} {φ : L.Term ℕ},
    φ ∈ C Γ → ∃ Γ' : Finset (L.Term ℕ), (Γ' : Set (L.Term ℕ)) ⊆ Γ ∧ φ ∈ C Γ'
  /-- Structurality: simultaneous substitution `σ` maps `C Γ` into `C (subst σ '' Γ)`. -/
  structural : ∀ (σ : ℕ → L.Term ℕ) {Γ : Set (L.Term ℕ)} {φ : L.Term ℕ},
    φ ∈ C Γ → φ.subst σ ∈ C ((fun t ↦ t.subst σ) '' Γ)

/-- A *deductive system* (finitary structural logic) over `L`, represented as a Mathlib
`ClosureOperator (Set (L.Term ℕ))` satisfying finitariness and substitution structurality. -/
@[expose]
def DeductiveSystem (L : Language.{u, v}) : Type u :=
  {C : ClosureOperator (Set (L.Term ℕ)) // IsDeductiveClosure C}

namespace DeductiveSystem

/-- Consequence relation `Γ ⊢_S φ` (`φ ∈ S.1 Γ`) associated to a deductive system `S`. -/
def entails (S : DeductiveSystem L) (Γ : Set (L.Term ℕ)) (φ : L.Term ℕ) : Prop :=
  φ ∈ S.1 Γ

/-- Definitional equality for `DeductiveSystem.entails`. -/
theorem entails_def (S : DeductiveSystem L) (Γ : Set (L.Term ℕ)) (φ : L.Term ℕ) :
    S.entails Γ φ = (φ ∈ S.1 Γ) := by rfl

/-- Construct a `DeductiveSystem` from a binary entailment relation `entails` satisfying
reflexivity, monotonicity, cut, finitariness, and substitution structurality. -/
def ofEntails (entails : Set (L.Term ℕ) → L.Term ℕ → Prop)
    (refl : ∀ {Γ : Set (L.Term ℕ)} {φ : L.Term ℕ}, φ ∈ Γ → entails Γ φ)
    (mono : ∀ {Γ Δ : Set (L.Term ℕ)} {φ : L.Term ℕ}, Γ ⊆ Δ → entails Γ φ → entails Δ φ)
    (cut : ∀ {Γ Δ : Set (L.Term ℕ)} {φ : L.Term ℕ},
      entails Γ φ → (∀ β ∈ Γ, entails Δ β) → entails Δ φ)
    (finitary : ∀ {Γ : Set (L.Term ℕ)} {φ : L.Term ℕ},
      entails Γ φ → ∃ Γ' : Finset (L.Term ℕ), (Γ' : Set (L.Term ℕ)) ⊆ Γ ∧ entails Γ' φ)
    (structural : ∀ (σ : ℕ → L.Term ℕ) {Γ : Set (L.Term ℕ)} {φ : L.Term ℕ},
      entails Γ φ → entails ((fun t ↦ t.subst σ) '' Γ) (φ.subst σ)) :
    DeductiveSystem L :=
  ⟨ClosureOperator.mk' (fun Γ ↦ {φ | entails Γ φ})
    (fun _ _ hΓΔ _ h ↦ mono hΓΔ h) (fun _ _ h ↦ refl h) (fun _ _ h ↦ cut h fun _ ↦ id),
   ⟨finitary, structural⟩⟩

/-- Entailment in `DeductiveSystem.ofEntails` recovers the given relation `entails`. -/
@[simp, grind =] theorem ofEntails_entails (entails : Set (L.Term ℕ) → L.Term ℕ → Prop)
    (refl : ∀ {Γ : Set (L.Term ℕ)} {φ : L.Term ℕ}, φ ∈ Γ → entails Γ φ)
    (mono : ∀ {Γ Δ : Set (L.Term ℕ)} {φ : L.Term ℕ}, Γ ⊆ Δ → entails Γ φ → entails Δ φ)
    (cut : ∀ {Γ Δ : Set (L.Term ℕ)} {φ : L.Term ℕ},
      entails Γ φ → (∀ β ∈ Γ, entails Δ β) → entails Δ φ)
    (finitary : ∀ {Γ : Set (L.Term ℕ)} {φ : L.Term ℕ},
      entails Γ φ → ∃ Γ' : Finset (L.Term ℕ), (Γ' : Set (L.Term ℕ)) ⊆ Γ ∧ entails Γ' φ)
    (structural : ∀ (σ : ℕ → L.Term ℕ) {Γ : Set (L.Term ℕ)} {φ : L.Term ℕ},
      entails Γ φ → entails ((fun t ↦ t.subst σ) '' Γ) (φ.subst σ))
    (Γ : Set (L.Term ℕ)) (φ : L.Term ℕ) :
    (ofEntails entails refl mono cut finitary structural).entails Γ φ ↔ entails Γ φ := by rfl

/-- Reflexivity: every member of `Γ` is entailed by `Γ`. -/
theorem refl (S : DeductiveSystem L) {Γ : Set (L.Term ℕ)} {φ : L.Term ℕ} (h : φ ∈ Γ) :
    S.entails Γ φ := S.1.le_closure Γ h

/-- Monotonicity: enlarging the premise set preserves entailment. -/
theorem mono (S : DeductiveSystem L) {Γ Δ : Set (L.Term ℕ)} {φ : L.Term ℕ}
    (hΓΔ : Γ ⊆ Δ) (h : S.entails Γ φ) : S.entails Δ φ := S.1.monotone hΓΔ h

/-- Cut (transitivity): if `Γ ⊢ φ` and `Δ ⊢ β` for all `β ∈ Γ`, then `Δ ⊢ φ`. -/
theorem cut (S : DeductiveSystem L) {Γ Δ : Set (L.Term ℕ)} {φ : L.Term ℕ}
    (h₁ : S.entails Γ φ) (h₂ : ∀ β ∈ Γ, S.entails Δ β) : S.entails Δ φ := by
  rw [entails_def]
  have hidem : S.1 (S.1 Δ) = S.1 Δ := S.1.idempotent' Δ
  exact hidem ▸ S.1.monotone h₂ h₁

/-- Finitariness: every entailment from `Γ` is witnessed by a finite subset `Γ' ⊆ Γ`. -/
theorem finitary (S : DeductiveSystem L) {Γ : Set (L.Term ℕ)} {φ : L.Term ℕ}
    (h : S.entails Γ φ) :
    ∃ Γ' : Finset (L.Term ℕ), (Γ' : Set (L.Term ℕ)) ⊆ Γ ∧ S.entails Γ' φ :=
  S.2.finitary h

/-- Structurality: entailment is preserved under simultaneous substitution `σ : ℕ → L.Term ℕ`. -/
theorem structural (S : DeductiveSystem L) (σ : ℕ → L.Term ℕ) {Γ : Set (L.Term ℕ)} {φ : L.Term ℕ}
    (h : S.entails Γ φ) : S.entails ((fun t ↦ t.subst σ) '' Γ) (φ.subst σ) :=
  S.2.structural σ h

/-- Two deductive systems on `L` are equal iff they have the same consequence relation. -/
@[ext] theorem ext {S₁ S₂ : DeductiveSystem L}
    (h : ∀ (Γ : Set (L.Term ℕ)) (φ : L.Term ℕ), S₁.entails Γ φ ↔ S₂.entails Γ φ) : S₁ = S₂ :=
  Subtype.ext (DFunLike.ext _ _ fun Γ ↦ Set.ext fun φ ↦ h Γ φ)

/-- The set of *theorems* `{φ | S.entails ∅ φ}` of a deductive system `S`. -/
def theorems (S : DeductiveSystem L) : Set (L.Term ℕ) := {φ : L.Term ℕ | S.entails ∅ φ}

/-- Definitional equality for `DeductiveSystem.theorems`. -/
theorem theorems_def (S : DeductiveSystem L) : S.theorems = {φ : L.Term ℕ | S.entails ∅ φ} := by
  rfl

/-- Membership characterization of `S.theorems`. -/
@[simp, grind =] theorem mem_theorems_iff {S : DeductiveSystem L} {φ : L.Term ℕ} :
    φ ∈ S.theorems ↔ S.entails ∅ φ := by rfl

/-- Every theorem of `S` is entailed by any premise set `Γ`. -/
theorem entails_of_mem_theorems {S : DeductiveSystem L} {Γ : Set (L.Term ℕ)} {φ : L.Term ℕ}
    (h : φ ∈ S.theorems) : S.entails Γ φ := S.mono (Set.empty_subset Γ) (mem_theorems_iff.mp h)

/-- The set of theorems of a deductive system is closed under formula substitutions. -/
theorem subst_mem_theorems {S : DeductiveSystem L} {φ : L.Term ℕ} (σ : ℕ → L.Term ℕ)
    (h : φ ∈ S.theorems) : φ.subst σ ∈ S.theorems := by
  simpa only [mem_theorems_iff, Set.image_empty] using S.structural σ (mem_theorems_iff.mp h)

end DeductiveSystem

/-- A finitary *rule of inference* over `L`, consisting of finite `premises` and a `conclusion`. -/
@[ext] structure InferenceRule (L : Language.{u, v}) where
  /-- Finite set of premise formulas of the rule. -/
  premises : Finset (L.Term ℕ)
  /-- Conclusion formula of the rule. -/
  conclusion : L.Term ℕ

/-- A syntactic *Hilbert-style presentation* over `L`, given by axiom schemas and rules. -/
@[ext] structure HilbertPresentation (L : Language.{u, v}) where
  /-- Axiom schemas of the Hilbert presentation. -/
  axioms : Set (L.Term ℕ)
  /-- Inference rules of the Hilbert presentation. -/
  rules : Set (InferenceRule L)

namespace HilbertPresentation

/-- Inductive Hilbert-style derivability of a formula from `Γ` in a presentation `H`. -/
inductive Derives (H : HilbertPresentation L) (Γ : Set (L.Term ℕ)) : L.Term ℕ → Prop
  /-- Any hypothesis in `Γ` is derivable from `Γ`. -/
  | hyp {φ : L.Term ℕ} : φ ∈ Γ → Derives H Γ φ
  /-- Any substitution instance `ψ.subst σ` of `ψ ∈ H.axioms` is derivable. -/
  | ax {ψ : L.Term ℕ} : ψ ∈ H.axioms → ∀ σ : ℕ → L.Term ℕ, Derives H Γ (ψ.subst σ)
  /-- Closure under substitution instances of inference rules `r ∈ H.rules`. -/
  | rule (r : InferenceRule L) : r ∈ H.rules → ∀ σ : ℕ → L.Term ℕ,
      (∀ δ ∈ r.premises, Derives H Γ (δ.subst σ)) → Derives H Γ (r.conclusion.subst σ)

/-- Monotonicity of Hilbert derivability in the hypothesis set `Γ`. -/
theorem Derives.mono {H : HilbertPresentation L} {Γ Δ : Set (L.Term ℕ)} {φ : L.Term ℕ}
    (hΓΔ : Γ ⊆ Δ) (h : H.Derives Γ φ) : H.Derives Δ φ := by
  induction h with
  | hyp hφ => exact .hyp (hΓΔ hφ)
  | ax hψ σ => exact .ax hψ σ
  | rule r hr σ _ ih => exact .rule r hr σ ih

/-- Cut admissibility for Hilbert derivability. -/
theorem Derives.cut {H : HilbertPresentation L} {Γ Δ : Set (L.Term ℕ)} {φ : L.Term ℕ}
    (h₁ : H.Derives Γ φ) (h₂ : ∀ β ∈ Γ, H.Derives Δ β) : H.Derives Δ φ := by
  induction h₁ with
  | hyp hφ => exact h₂ _ hφ
  | ax hψ σ => exact .ax hψ σ
  | rule r hr σ _ ih => exact .rule r hr σ ih

/-- Finitariness of Hilbert derivability. -/
theorem Derives.finitary {H : HilbertPresentation L} {Γ : Set (L.Term ℕ)} {φ : L.Term ℕ}
    (h : H.Derives Γ φ) :
    ∃ Γ' : Finset (L.Term ℕ), (Γ' : Set (L.Term ℕ)) ⊆ Γ ∧ H.Derives Γ' φ := by
  induction h with
  | @hyp ψ hψ => exact ⟨{ψ}, by simpa using hψ, .hyp (by simp)⟩
  | ax hψ σ => exact ⟨∅, by simp, .ax hψ σ⟩
  | rule r hr σ _ ih =>
    classical
    choose f hf_sub hf_der using fun x : r.premises ↦ ih x.1 x.2
    refine ⟨r.premises.attach.biUnion f, fun x hx ↦ ?_, .rule r hr σ fun δ hδ ↦ ?_⟩
    · rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hx) with ⟨y, _, hy⟩
      exact hf_sub y (Finset.mem_coe.mpr hy)
    · refine Derives.mono (fun x hx ↦ ?_) (hf_der ⟨δ, hδ⟩)
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨δ, hδ⟩, Finset.mem_attach _ _, hx⟩)

/-- Structurality (substitution invariance) of Hilbert derivability. -/
theorem Derives.structural {H : HilbertPresentation L} (τ : ℕ → L.Term ℕ)
    {Γ : Set (L.Term ℕ)} {φ : L.Term ℕ} (h : H.Derives Γ φ) :
    H.Derives ((fun t ↦ t.subst τ) '' Γ) (φ.subst τ) := by
  induction h with
  | hyp hφ => exact .hyp (Set.mem_image_of_mem _ hφ)
  | ax hψ σ => rw [Term.subst_subst]; exact .ax hψ fun n ↦ (σ n).subst τ
  | rule r hr σ _ ih =>
    rw [Term.subst_subst]; exact .rule r hr (fun n ↦ (σ n).subst τ) fun δ hδ ↦ by
      simpa only [Term.subst_subst] using ih δ hδ

/-- The deductive system generated by a Hilbert-style presentation `H`. -/
def toDeductiveSystem (H : HilbertPresentation L) : DeductiveSystem L :=
  DeductiveSystem.ofEntails H.Derives Derives.hyp Derives.mono Derives.cut Derives.finitary
    Derives.structural

/-- Definitional equality for `HilbertPresentation.toDeductiveSystem`. -/
theorem toDeductiveSystem_def (H : HilbertPresentation L) : H.toDeductiveSystem =
    DeductiveSystem.ofEntails H.Derives Derives.hyp Derives.mono Derives.cut Derives.finitary
      Derives.structural := by rfl

/-- Entailment in `H.toDeductiveSystem` coincides with `H.Derives`. -/
@[simp, grind =] theorem toDeductiveSystem_entails (H : HilbertPresentation L)
    (Γ : Set (L.Term ℕ)) (φ : L.Term ℕ) : H.toDeductiveSystem.entails Γ φ ↔ H.Derives Γ φ := by
  rfl

end HilbertPresentation

/-- The substitution closure of a set `E` of formula schemas over `L.Term ℕ`. -/
def substClosure (E : Set (L.Term ℕ)) : Set (L.Term ℕ) :=
  {ψ : L.Term ℕ | ∃ φ ∈ E, ∃ σ : ℕ → L.Term ℕ, ψ = φ.subst σ}

/-- Definitional equality for `substClosure`. -/
theorem substClosure_def (E : Set (L.Term ℕ)) :
    substClosure E = {ψ : L.Term ℕ | ∃ φ ∈ E, ∃ σ : ℕ → L.Term ℕ, ψ = φ.subst σ} := by rfl

/-- Membership characterization of `substClosure E`. -/
@[simp, grind =] theorem mem_substClosure_iff {E : Set (L.Term ℕ)} {ψ : L.Term ℕ} :
    ψ ∈ substClosure E ↔ ∃ φ ∈ E, ∃ σ : ℕ → L.Term ℕ, ψ = φ.subst σ := by rfl

/-- Every set of formulas `E` is contained in `substClosure E`. -/
theorem subset_substClosure (E : Set (L.Term ℕ)) : E ⊆ substClosure E :=
  fun φ hφ ↦ ⟨φ, hφ, Term.var, (Term.subst_var φ).symm⟩

/-- `substClosure E` is invariant under further substitutions. -/
theorem subst_mem_substClosure {E : Set (L.Term ℕ)} {ψ : L.Term ℕ} (hψ : ψ ∈ substClosure E)
    (τ : ℕ → L.Term ℕ) : ψ.subst τ ∈ substClosure E := by
  rcases hψ with ⟨φ, hφ, σ, rfl⟩; exact ⟨φ, hφ, fun n ↦ (σ n).subst τ, Term.subst_subst φ σ τ⟩

/-- Substitution closure of the empty set is empty. -/
@[simp] theorem substClosure_empty : substClosure (∅ : Set (L.Term ℕ)) = ∅ := by ext; simp

/-- `substClosure` is monotone with respect to set inclusion. -/
theorem substClosure_mono {E₁ E₂ : Set (L.Term ℕ)} (h : E₁ ⊆ E₂) :
    substClosure E₁ ⊆ substClosure E₂ := fun _ ⟨φ, hφ, σ, hEq⟩ ↦ ⟨φ, h hφ, σ, hEq⟩

/-- `substClosure` distributes over binary unions. -/
@[simp] theorem substClosure_union (E₁ E₂ : Set (L.Term ℕ)) :
    substClosure (E₁ ∪ E₂) = substClosure E₁ ∪ substClosure E₂ := by
  ext ψ; simp only [mem_substClosure_iff, Set.mem_union]
  exact ⟨fun ⟨φ, hφ, σ, hEq⟩ ↦ hφ.elim (fun h₁ ↦ Or.inl ⟨φ, h₁, σ, hEq⟩)
      (fun h₂ ↦ Or.inr ⟨φ, h₂, σ, hEq⟩),
    fun h ↦ h.elim (fun ⟨φ, h₁, σ, hEq⟩ ↦ ⟨φ, Or.inl h₁, σ, hEq⟩)
      (fun ⟨φ, h₂, σ, hEq⟩ ↦ ⟨φ, Or.inr h₂, σ, hEq⟩)⟩

namespace DeductiveSystem

/-- The *axiomatic extension* of `S` by new axiom schemas `E`. -/
def axiomaticExtension (S : DeductiveSystem L) (E : Set (L.Term ℕ)) : DeductiveSystem L :=
  ofEntails
    (fun Γ φ ↦ S.entails (Γ ∪ substClosure E) φ)
    (fun hφ ↦ S.refl (Or.inl hφ))
    (fun hΓΔ h ↦ S.mono (Set.union_subset_union_left _ hΓΔ) h)
    (fun h₁ h₂ ↦ S.cut h₁ fun β hβ ↦ hβ.elim (h₂ β) (fun hE ↦ S.refl (Or.inr hE)))
    (fun {Γ _} h ↦ by
      obtain ⟨F, hF_sub, hF_ent⟩ := S.finitary h; classical
      exact ⟨F.filter (· ∈ Γ), fun x hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2,
        S.mono (fun x hx ↦ (hF_sub hx).elim
          (fun hxΓ ↦ Or.inl
            (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hx, hxΓ⟩)))
          Or.inr) hF_ent⟩)
    (fun σ {_ _} h ↦ by
      refine S.mono ?_ (S.structural σ h); rw [Set.image_union]
      exact Set.union_subset_union_right _ fun _ ⟨_, hψ, hEq⟩ ↦ hEq ▸ subst_mem_substClosure hψ σ)

/-- Definitional equality for `(S.axiomaticExtension E).entails`. -/
theorem axiomaticExtension_def (S : DeductiveSystem L) (E : Set (L.Term ℕ)) :
    (S.axiomaticExtension E).entails = fun Γ φ ↦ S.entails (Γ ∪ substClosure E) φ := by rfl

/-- Entailment characterization for `S.axiomaticExtension E`. -/
@[simp, grind =] theorem axiomaticExtension_entails (S : DeductiveSystem L) (E : Set (L.Term ℕ))
    (Γ : Set (L.Term ℕ)) (φ : L.Term ℕ) :
    (S.axiomaticExtension E).entails Γ φ ↔ S.entails (Γ ∪ substClosure E) φ := by rfl

/-- Every entailment in `S` remains valid in `S.axiomaticExtension E`. -/
theorem entails_axiomaticExtension_of_entails {S : DeductiveSystem L} (E : Set (L.Term ℕ))
    {Γ : Set (L.Term ℕ)} {φ : L.Term ℕ} (h : S.entails Γ φ) :
    (S.axiomaticExtension E).entails Γ φ := S.mono Set.subset_union_left h

/-- Every adjoined axiom `φ ∈ E` is a theorem of `S.axiomaticExtension E`. -/
theorem mem_theorems_axiomaticExtension_of_mem {S : DeductiveSystem L} {E : Set (L.Term ℕ)}
    {φ : L.Term ℕ} (hφ : φ ∈ E) : φ ∈ (S.axiomaticExtension E).theorems :=
  S.refl (Or.inr (subset_substClosure E hφ))

/-- Adjoining the empty set of axioms leaves `S` unchanged. -/
@[simp] theorem axiomaticExtension_empty (S : DeductiveSystem L) : S.axiomaticExtension ∅ = S := by
  ext Γ φ; simp

/-- Iterated axiomatic extensions compose by union of axiom sets. -/
@[simp] theorem axiomaticExtension_axiomaticExtension (S : DeductiveSystem L)
    (E₁ E₂ : Set (L.Term ℕ)) :
    (S.axiomaticExtension E₁).axiomaticExtension E₂ = S.axiomaticExtension (E₁ ∪ E₂) := by
  ext Γ φ; simp only [axiomaticExtension_entails, substClosure_union, Set.union_assoc]
  rw [Set.union_comm (substClosure E₂) (substClosure E₁)]

/-- Adjoining the theorems of `S` itself leaves `S` unchanged. -/
@[simp] theorem axiomaticExtension_theorems (S : DeductiveSystem L) :
    S.axiomaticExtension S.theorems = S := by
  ext Γ φ; simp only [axiomaticExtension_entails]
  refine ⟨fun h ↦ S.cut h fun β hβ ↦ ?_, S.mono Set.subset_union_left⟩
  rcases hβ with hβΓ | ⟨_, hψ, σ, rfl⟩
  · exact S.refl hβΓ
  · exact S.entails_of_mem_theorems (S.subst_mem_theorems σ hψ)

end DeductiveSystem

namespace HilbertPresentation

/-- The Hilbert presentation obtained from `H` by adjoining new axiom schemas `E`. -/
def addAxioms (H : HilbertPresentation L) (E : Set (L.Term ℕ)) : HilbertPresentation L :=
  ⟨H.axioms ∪ E, H.rules⟩

/-- Definitional equality for `HilbertPresentation.addAxioms`. -/
theorem addAxioms_def (H : HilbertPresentation L) (E : Set (L.Term ℕ)) :
    H.addAxioms E = ⟨H.axioms ∪ E, H.rules⟩ := by rfl

/-- Axiom schemas of `H.addAxioms E`. -/
@[simp] theorem addAxioms_axioms (H : HilbertPresentation L) (E : Set (L.Term ℕ)) :
    (H.addAxioms E).axioms = H.axioms ∪ E := by rfl

/-- Inference rules of `H.addAxioms E`. -/
@[simp] theorem addAxioms_rules (H : HilbertPresentation L) (E : Set (L.Term ℕ)) :
    (H.addAxioms E).rules = H.rules := by rfl

/-- Adjoining axioms `E` to `H` induces `H.toDeductiveSystem.axiomaticExtension E`. -/
@[simp] theorem toDeductiveSystem_addAxioms (H : HilbertPresentation L) (E : Set (L.Term ℕ)) :
    (H.addAxioms E).toDeductiveSystem = H.toDeductiveSystem.axiomaticExtension E := by
  ext Γ φ; simp only [toDeductiveSystem_entails, DeductiveSystem.axiomaticExtension_entails]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | hyp hφ => exact .hyp (Or.inl hφ)
    | ax hψ σ => exact hψ.elim (fun hH ↦ .ax hH σ) (fun hE ↦ .hyp (Or.inr ⟨_, hE, σ, rfl⟩))
    | rule r hr σ _ ih => exact Derives.rule (H := H) r hr σ ih
  · induction h with
    | hyp hφ => exact hφ.elim .hyp fun ⟨_, hE, σ, hEq⟩ ↦ hEq ▸ .ax (Or.inr hE) σ
    | ax hψ σ => exact .ax (Or.inl hψ) σ
    | rule r hr σ _ ih => exact Derives.rule (H := H.addAxioms E) r hr σ ih

end HilbertPresentation

/-- The type `Ext(S)` of all axiomatic extensions of a deductive system `S`. -/
@[expose]
def AxiomaticExtension (S : DeductiveSystem L) : Type u :=
  {S' : DeductiveSystem L // ∃ E : Set (L.Term ℕ), S' = S.axiomaticExtension E}

namespace AxiomaticExtension

/-- Bundled axiomatic extension of `S` generated by axiom schemas `E`. -/
def ofSet (S : DeductiveSystem L) (E : Set (L.Term ℕ)) : AxiomaticExtension S :=
  ⟨S.axiomaticExtension E, E, rfl⟩

/-- Definitional equality for `AxiomaticExtension.ofSet`. -/
theorem ofSet_def (S : DeductiveSystem L) (E : Set (L.Term ℕ)) :
    ofSet S E = ⟨S.axiomaticExtension E, E, rfl⟩ := by rfl

/-- Underlying deductive system of `AxiomaticExtension.ofSet S E`. -/
@[simp] theorem coe_ofSet (S : DeductiveSystem L) (E : Set (L.Term ℕ)) :
    (ofSet S E).1 = S.axiomaticExtension E := by rfl

/-- Two axiomatic extensions of `S` are equal iff their underlying deductive systems coincide. -/
@[ext] theorem ext {S : DeductiveSystem L} {S₁ S₂ : AxiomaticExtension S} (h : S₁.1 = S₂.1) :
    S₁ = S₂ := Subtype.ext h

/-- Partial order on `AxiomaticExtension S` ordered by inclusion of consequence relations. -/
instance instPartialOrder (S : DeductiveSystem L) : PartialOrder (AxiomaticExtension S) where
  le S₁ S₂ := ∀ (Γ : Set (L.Term ℕ)) (φ : L.Term ℕ), S₁.1.entails Γ φ → S₂.1.entails Γ φ
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ Γ φ h := h₂₃ Γ φ (h₁₂ Γ φ h)
  le_antisymm _ _ h₁₂ h₂₁ := ext (DeductiveSystem.ext fun Γ φ ↦ ⟨h₁₂ Γ φ, h₂₁ Γ φ⟩)

/-- Definitional characterization of `≤` on `AxiomaticExtension S`. -/
theorem le_def {S : DeductiveSystem L} {S₁ S₂ : AxiomaticExtension S} :
    S₁ ≤ S₂ ↔ ∀ (Γ : Set (L.Term ℕ)) (φ : L.Term ℕ), S₁.1.entails Γ φ → S₂.1.entails Γ φ := by
  rfl

/-- Every axiomatic extension `S'` of `S` extends `S`. -/
theorem entails_of_base {S : DeductiveSystem L} (S' : AxiomaticExtension S)
    {Γ : Set (L.Term ℕ)} {φ : L.Term ℕ} (h : S.entails Γ φ) : S'.1.entails Γ φ := by
  obtain ⟨E, hE⟩ := S'.2; rw [hE]; exact S.entails_axiomaticExtension_of_entails E h

/-- For axiomatic extensions of `S`, `S₁ ≤ S₂` holds iff `S₁.1.theorems ⊆ S₂.1.theorems`. -/
theorem le_iff_theorems_subset {S : DeductiveSystem L} {S₁ S₂ : AxiomaticExtension S} :
    S₁ ≤ S₂ ↔ S₁.1.theorems ⊆ S₂.1.theorems := by
  refine ⟨fun h φ hφ ↦ h ∅ φ hφ, fun hth Γ φ h₁ ↦ ?_⟩
  obtain ⟨E₁, hE₁⟩ := S₁.2; rw [hE₁, DeductiveSystem.axiomaticExtension_entails] at h₁
  refine S₂.1.cut (S₂.entails_of_base h₁) fun β hβ ↦ hβ.elim S₂.1.refl fun hβE ↦
    S₂.1.entails_of_mem_theorems (hth ?_)
  rw [hE₁, DeductiveSystem.mem_theorems_iff, DeductiveSystem.axiomaticExtension_entails]
  exact S.refl (Or.inr hβE)

/-- Every `S' : AxiomaticExtension S` equals `S.axiomaticExtension S'.1.theorems`. -/
@[simp] theorem axiomaticExtension_theorems_eq {S : DeductiveSystem L} (S' : AxiomaticExtension S) :
    S.axiomaticExtension S'.1.theorems = S'.1 := by
  have hEq : ofSet S S'.1.theorems = S' := le_antisymm
    (le_iff_theorems_subset.mpr fun φ hφ ↦ by
      rw [coe_ofSet, DeductiveSystem.mem_theorems_iff,
        DeductiveSystem.axiomaticExtension_entails, Set.empty_union] at hφ
      exact S'.1.cut (S'.entails_of_base hφ) fun _ ⟨_, hψ, σ, hEq'⟩ ↦
        hEq' ▸ S'.1.subst_mem_theorems σ hψ)
    (le_iff_theorems_subset.mpr fun _ ↦ DeductiveSystem.mem_theorems_axiomaticExtension_of_mem)
  exact congrArg Subtype.val hEq

/-- Supremum on `AxiomaticExtension S` given by adjoining the union of theorem sets. -/
instance instSupSet (S : DeductiveSystem L) : SupSet (AxiomaticExtension S) :=
  ⟨fun 𝒜 ↦ ofSet S (⋃ A ∈ 𝒜, A.1.theorems)⟩

/-- Complete lattice structure on `AxiomaticExtension S`. -/
instance instCompleteLattice (S : DeductiveSystem L) : CompleteLattice (AxiomaticExtension S) :=
  completeLatticeOfSup (AxiomaticExtension S) fun 𝒜 ↦
    ⟨fun A hA Γ φ hEnt ↦ by
      rw [← A.axiomaticExtension_theorems_eq] at hEnt
      exact S.mono
        (Set.union_subset_union_right _ (substClosure_mono (Set.subset_biUnion_of_mem hA))) hEnt,
     fun B hB ↦ le_iff_theorems_subset.mpr fun φ hφ ↦ by
      change S.entails (∅ ∪ substClosure (⋃ A ∈ 𝒜, A.1.theorems)) φ at hφ
      rw [Set.empty_union] at hφ
      refine B.1.cut (B.entails_of_base hφ) fun _ ⟨_, hψ, σ, hEq⟩ ↦ ?_
      rcases Set.mem_iUnion₂.mp hψ with ⟨A, hA, hψA⟩
      exact hEq ▸ B.1.subst_mem_theorems σ (le_iff_theorems_subset.mp (hB hA) hψA)⟩

end AxiomaticExtension

end DeductiveSystems

/-! ### Algebraic Semantics, Equivalent Algebraic Semantics, and BP-Algebraizability -/

section AlgebraicSemantics

variable {L : Language.{u, v}}

/-- A finite list of unary *defining equations* `δᵢ(p) ≈ εᵢ(p)` in `L.Term (Fin 1)`. -/
@[ext] structure DefiningEquations (L : Language.{u, v}) where
  /-- Underlying list of pairs of unary terms `(δᵢ(p), εᵢ(p))`. -/
  eqs : List (L.Term (Fin 1) × L.Term (Fin 1))

namespace DefiningEquations

/-- Substitute `φ : L.Term ℕ` for the single variable of each defining equation in `d`. -/
def apply (d : DefiningEquations L) (φ : L.Term ℕ) : Set (L.Term ℕ × L.Term ℕ) :=
  {e : L.Term ℕ × L.Term ℕ | ∃ p ∈ d.eqs, e = (p.1.subst (fun _ ↦ φ), p.2.subst (fun _ ↦ φ))}

/-- Definitional equality for `DefiningEquations.apply`. -/
theorem apply_def (d : DefiningEquations L) (φ : L.Term ℕ) : d.apply φ =
    {e : L.Term ℕ × L.Term ℕ |
      ∃ p ∈ d.eqs, e = (p.1.subst (fun _ ↦ φ), p.2.subst (fun _ ↦ φ))} := by rfl

/-- Membership characterization for `d.apply φ`. -/
@[simp, grind =] theorem mem_apply_iff {d : DefiningEquations L} {φ : L.Term ℕ}
    {e : L.Term ℕ × L.Term ℕ} :
    e ∈ d.apply φ ↔ ∃ p ∈ d.eqs, e = (p.1.subst (fun _ ↦ φ), p.2.subst (fun _ ↦ φ)) := by rfl

/-- Substitution commutes with `DefiningEquations.apply`. -/
theorem image_subst_apply (d : DefiningEquations L) (φ : L.Term ℕ) (σ : ℕ → L.Term ℕ) :
    (fun e : L.Term ℕ × L.Term ℕ ↦ (e.1.subst σ, e.2.subst σ)) '' d.apply φ =
      d.apply (φ.subst σ) := by
  ext e; simp only [Set.mem_image, mem_apply_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, Prod.ext (Term.subst_subst p.1 _ σ) (Term.subst_subst p.2 _ σ)⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨(p.1.subst (fun _ ↦ φ), p.2.subst (fun _ ↦ φ)), ⟨p, hp, rfl⟩,
      Prod.ext (Term.subst_subst p.1 _ σ) (Term.subst_subst p.2 _ σ)⟩

/-- Pointwise realization characterization of `d.apply φ` under a valuation `v : ℕ → M`. -/
theorem forall_apply_realize_iff {M : Type*} [L.Structure M] (d : DefiningEquations L)
    (φ : L.Term ℕ) (v : ℕ → M) :
    (∀ e ∈ d.apply φ, e.1.realize v = e.2.realize v) ↔
      ∀ p ∈ d.eqs, p.1.realize (fun _ ↦ φ.realize v) = p.2.realize (fun _ ↦ φ.realize v) := by
  simp only [mem_apply_iff, forall_exists_index, and_imp]
  exact ⟨fun h p hp ↦ by simpa only [Term.realize_subst] using h _ p hp rfl,
    fun h _ p hp he ↦ by subst he; simpa only [Term.realize_subst] using h p hp⟩

end DefiningEquations

/-- A finite list of binary *equivalence formulas* `Δⱼ(p, q)` in `L.Term (Fin 2)`. -/
@[ext] structure EquivalenceFormulas (L : Language.{u, v}) where
  /-- Underlying list of binary terms `Δⱼ(p, q)`. -/
  forms : List (L.Term (Fin 2))

namespace EquivalenceFormulas

/-- Substitute `φ, ψ : L.Term ℕ` into each binary equivalence formula of `Δ`. -/
def apply (Δ : EquivalenceFormulas L) (φ ψ : L.Term ℕ) : Set (L.Term ℕ) :=
  {θ : L.Term ℕ | ∃ δ ∈ Δ.forms, θ = δ.subst ![φ, ψ]}

/-- Definitional equality for `EquivalenceFormulas.apply`. -/
theorem apply_def (Δ : EquivalenceFormulas L) (φ ψ : L.Term ℕ) :
    Δ.apply φ ψ = {θ : L.Term ℕ | ∃ δ ∈ Δ.forms, θ = δ.subst ![φ, ψ]} := by rfl

/-- Membership characterization for `Δ.apply φ ψ`. -/
@[simp, grind =] theorem mem_apply_iff {Δ : EquivalenceFormulas L} {φ ψ θ : L.Term ℕ} :
    θ ∈ Δ.apply φ ψ ↔ ∃ δ ∈ Δ.forms, θ = δ.subst ![φ, ψ] := by rfl

/-- Substitution commutes with `EquivalenceFormulas.apply`. -/
theorem image_subst_apply (Δ : EquivalenceFormulas L) (φ ψ : L.Term ℕ) (σ : ℕ → L.Term ℕ) :
    (fun θ : L.Term ℕ ↦ θ.subst σ) '' Δ.apply φ ψ = Δ.apply (φ.subst σ) (ψ.subst σ) := by
  have hvec : (fun i : Fin 2 ↦ (![φ, ψ] i).subst σ) = ![φ.subst σ, ψ.subst σ] := by
    ext i; fin_cases i <;> rfl
  ext θ; simp only [Set.mem_image, mem_apply_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨δ, hδ, rfl⟩, rfl⟩
    exact ⟨δ, hδ, (Term.subst_subst δ ![φ, ψ] σ).trans (congrArg δ.subst hvec)⟩
  · rintro ⟨δ, hδ, rfl⟩
    exact ⟨δ.subst ![φ, ψ], ⟨δ, hδ, rfl⟩,
      (Term.subst_subst δ ![φ, ψ] σ).trans (congrArg δ.subst hvec)⟩

end EquivalenceFormulas

/-- A class `K` is an *algebraic semantics* for `S` with defining equations `d` when
`Γ ⊢_S φ ↔ d(Γ) ⊨_K d(φ)` for all `Γ` and `φ`. -/
def IsAlgebraicSemantics (S : DeductiveSystem L) (K : Set (Bundled.{w} L.Structure))
    (d : DefiningEquations L) : Prop :=
  ∀ (Γ : Set (L.Term ℕ)) (φ : L.Term ℕ),
    S.entails Γ φ ↔ ∀ e ∈ d.apply φ, SemEqConsequence K (⋃ ψ ∈ Γ, d.apply ψ) e

/-- Definitional equality for `IsAlgebraicSemantics`. -/
theorem isAlgebraicSemantics_def (S : DeductiveSystem L) (K : Set (Bundled.{w} L.Structure))
    (d : DefiningEquations L) : IsAlgebraicSemantics S K d =
    ∀ (Γ : Set (L.Term ℕ)) (φ : L.Term ℕ),
      S.entails Γ φ ↔ ∀ e ∈ d.apply φ, SemEqConsequence K (⋃ ψ ∈ Γ, d.apply ψ) e := by rfl

/-- Characterization of `IsAlgebraicSemantics S K d`. -/
@[grind =] theorem isAlgebraicSemantics_iff {S : DeductiveSystem L}
    {K : Set (Bundled.{w} L.Structure)} {d : DefiningEquations L} :
    IsAlgebraicSemantics S K d ↔ ∀ (Γ : Set (L.Term ℕ)) (φ : L.Term ℕ),
      S.entails Γ φ ↔ ∀ e ∈ d.apply φ, SemEqConsequence K (⋃ ψ ∈ Γ, d.apply ψ) e := by rfl

/-- `IsAlgebraicSemantics` is preserved under replacing `K` by `classS K`. -/
theorem IsAlgebraicSemantics.to_classS {S : DeductiveSystem L} {K : Set (Bundled.{w} L.Structure)}
    {d : DefiningEquations L} (h : IsAlgebraicSemantics S K d) :
    IsAlgebraicSemantics S (classS K) d := by
  intro Γ φ; simp only [semEqConsequence_classS_iff]; exact h Γ φ

/-- Soundness criterion for Hilbert presentations with respect to `(K, d)`. -/
theorem HilbertPresentation.soundness_of_axioms_and_rules (H : HilbertPresentation L)
    (K : Set (Bundled.{w} L.Structure)) (d : DefiningEquations L)
    (hAx : ∀ ψ ∈ H.axioms, ∀ A ∈ K, ∀ e ∈ d.apply ψ, SatisfiesEquation A e.1 e.2)
    (hRules : ∀ r ∈ H.rules, ∀ e ∈ d.apply r.conclusion,
      SemEqConsequence K (⋃ δ ∈ (r.premises : Set (L.Term ℕ)), d.apply δ) e)
    {Γ : Set (L.Term ℕ)} {φ : L.Term ℕ} (h : H.Derives Γ φ) :
    ∀ e ∈ d.apply φ, SemEqConsequence K (⋃ ψ ∈ Γ, d.apply ψ) e := by
  induction h with
  | hyp hφ => exact fun _ he ↦ SemEqConsequence.refl (Set.mem_biUnion hφ he)
  | @ax ψ hψ σ =>
    intro e he; rw [semEqConsequence_iff]; intro A hA v _
    rw [← d.image_subst_apply ψ σ] at he; rcases he with ⟨e₀, he₀, rfl⟩
    exact satisfiesEquation_iff.mp ((hAx ψ hψ A hA e₀ he₀).subst σ) v
  | rule r hr σ _ ih =>
    intro e he; rw [← d.image_subst_apply r.conclusion σ] at he; rcases he with ⟨e₀, he₀, rfl⟩
    refine SemEqConsequence.cut ((hRules r hr e₀ he₀).subst σ) ?_
    rintro _ ⟨p₀, hp₀, rfl⟩; rcases Set.mem_iUnion₂.mp hp₀ with ⟨δ, hδ, hpδ⟩
    exact ih δ hδ (p₀.1.subst σ, p₀.2.subst σ)
      (by rw [← d.image_subst_apply δ σ]; exact ⟨p₀, hpδ, rfl⟩)

/-- Lindenbaum–Tarski completeness criterion for `IsAlgebraicSemantics S K d` via term quotients. -/
theorem isAlgebraicSemantics_of_quotient {S : DeductiveSystem L}
    {K : Set (Bundled.{u} L.Structure)} {d : DefiningEquations L}
    (hSound : ∀ (Γ : Set (L.Term ℕ)) (φ : L.Term ℕ),
      S.entails Γ φ → ∀ e ∈ d.apply φ, SemEqConsequence K (⋃ ψ ∈ Γ, d.apply ψ) e)
    (hCompl : ∀ Γ : Set (L.Term ℕ), ∃ c : L.Congruence (L.Term ℕ),
      Bundled.of (c := L.Structure) c.Quotient ∈ K ∧
        (∀ ψ ∈ Γ, ∀ e ∈ d.apply ψ, c e.1 e.2) ∧
        (∀ φ : L.Term ℕ, (∀ e ∈ d.apply φ, c e.1 e.2) → S.entails Γ φ)) :
    IsAlgebraicSemantics S K d := by
  intro Γ φ; refine ⟨hSound Γ φ, fun hSem ↦ ?_⟩; obtain ⟨c, hcK, hcΓ, hcφ⟩ := hCompl Γ
  refine hcφ φ fun e he ↦ c.quotMk_eq_iff.mp ?_
  have hreal : ∀ t : L.Term ℕ, t.realize (c.quotMk ∘ Term.var) = c.quotMk t := fun t ↦ by
    rw [HomClass.realize_term c.quotMk, Term.realize_var_id]
  rw [← hreal e.1, ← hreal e.2]
  refine (semEqConsequence_iff.mp (hSem e he)) (Bundled.of (c := L.Structure) c.Quotient) hcK
    (c.quotMk ∘ Term.var) fun p hp ↦ ?_
  rcases Set.mem_iUnion₂.mp hp with ⟨ψ, hψ, hpψ⟩
  rw [hreal p.1, hreal p.2, c.quotMk_eq_iff]; exact hcΓ ψ hψ p hpψ

/-- A class `K` is an *equivalent algebraic semantics* of `S` via `(d, Δ)` when `K` is an algebraic
semantics of `S` via `d` and `(φ, ψ)` is mutually `⊨_K`-interderivable with `d(Δ(φ, ψ))`. -/
def IsEquivalentAlgebraicSemantics (S : DeductiveSystem L) (K : Set (Bundled.{w} L.Structure))
    (d : DefiningEquations L) (Δ : EquivalenceFormulas L) : Prop :=
  IsAlgebraicSemantics S K d ∧ ∀ φ ψ : L.Term ℕ,
    (∀ θ ∈ Δ.apply φ ψ, ∀ e ∈ d.apply θ, SemEqConsequence K {(φ, ψ)} e) ∧
      SemEqConsequence K (⋃ θ ∈ Δ.apply φ ψ, d.apply θ) (φ, ψ)

/-- Definitional equality for `IsEquivalentAlgebraicSemantics`. -/
theorem isEquivalentAlgebraicSemantics_def (S : DeductiveSystem L)
    (K : Set (Bundled.{w} L.Structure)) (d : DefiningEquations L) (Δ : EquivalenceFormulas L) :
    IsEquivalentAlgebraicSemantics S K d Δ = (IsAlgebraicSemantics S K d ∧ ∀ φ ψ : L.Term ℕ,
      (∀ θ ∈ Δ.apply φ ψ, ∀ e ∈ d.apply θ, SemEqConsequence K {(φ, ψ)} e) ∧
        SemEqConsequence K (⋃ θ ∈ Δ.apply φ ψ, d.apply θ) (φ, ψ)) := by rfl

/-- Characterization of `IsEquivalentAlgebraicSemantics S K d Δ`. -/
@[grind =] theorem isEquivalentAlgebraicSemantics_iff {S : DeductiveSystem L}
    {K : Set (Bundled.{w} L.Structure)} {d : DefiningEquations L} {Δ : EquivalenceFormulas L} :
    IsEquivalentAlgebraicSemantics S K d Δ ↔ IsAlgebraicSemantics S K d ∧ ∀ φ ψ : L.Term ℕ,
      (∀ θ ∈ Δ.apply φ ψ, ∀ e ∈ d.apply θ, SemEqConsequence K {(φ, ψ)} e) ∧
        SemEqConsequence K (⋃ θ ∈ Δ.apply φ ψ, d.apply θ) (φ, ψ) := by rfl

private lemma realize_subst_pair {M : Type w} [L.Structure M] (δ : L.Term (Fin 2))
    (φ ψ : L.Term ℕ) (v : ℕ → M) :
    (δ.subst ![φ, ψ]).realize v = δ.realize ![φ.realize v, ψ.realize v] := by
  rw [Term.realize_subst]; refine congrArg (Term.realize · δ) ?_; ext i; fin_cases i <;> rfl

/-- Elementwise characterization of `IsEquivalentAlgebraicSemantics` on algebras `A ∈ K`. -/
theorem isEquivalentAlgebraicSemantics_iff_pointwise {S : DeductiveSystem L}
    {K : Set (Bundled.{w} L.Structure)} {d : DefiningEquations L} {Δ : EquivalenceFormulas L} :
    IsEquivalentAlgebraicSemantics S K d Δ ↔ IsAlgebraicSemantics S K d ∧
      ∀ A ∈ K, ∀ a b : A, a = b ↔ ∀ δ ∈ Δ.forms, ∀ p ∈ d.eqs,
        p.1.realize (fun _ ↦ δ.realize ![a, b]) = p.2.realize (fun _ ↦ δ.realize ![a, b]) := by
  rw [isEquivalentAlgebraicSemantics_iff]
  refine and_congr_right fun _ ↦ ⟨fun hEq A hA a b ↦ ?_, fun hPt φ ψ ↦ ⟨?_, ?_⟩⟩
  · let v : ℕ → A := fun k ↦ if k = 0 then a else b
    have hv0 : (Term.var 0 : L.Term ℕ).realize v = a := rfl
    have hv1 : (Term.var 1 : L.Term ℕ).realize v = b := rfl
    obtain ⟨h1, h2⟩ := hEq (Term.var 0) (Term.var 1)
    refine ⟨fun hab δ hδ p hp ↦ ?_, fun hall ↦ ?_⟩
    · have hres := (semEqConsequence_iff.mp (h1 _ ⟨δ, hδ, rfl⟩ _ ⟨p, hp, rfl⟩)) A hA v fun _ hq ↦
        Set.mem_singleton_iff.mp hq ▸ hab
      dsimp only at hres
      rwa [Term.realize_subst (t := p.1), Term.realize_subst (t := p.2),
        realize_subst_pair, hv0, hv1] at hres
    · refine (semEqConsequence_iff.mp h2) A hA v fun e he ↦ ?_
      rcases Set.mem_iUnion₂.mp he with ⟨_, ⟨δ, hδ, rfl⟩, ⟨p, hp, rfl⟩⟩; dsimp only
      rw [Term.realize_subst (t := p.1), Term.realize_subst (t := p.2),
        realize_subst_pair, hv0, hv1]; exact hall δ hδ p hp
  · rintro _ ⟨δ, hδ, rfl⟩ _ ⟨p, hp, rfl⟩; rw [semEqConsequence_iff]; intro A hA v hv; dsimp only
    rw [Term.realize_subst (t := p.1), Term.realize_subst (t := p.2), realize_subst_pair]
    exact (hPt A hA (φ.realize v) (ψ.realize v)).mp (hv (φ, ψ) (Set.mem_singleton _)) δ hδ p hp
  · rw [semEqConsequence_iff]; intro A hA v hv
    refine (hPt A hA (φ.realize v) (ψ.realize v)).mpr fun δ hδ p hp ↦ ?_
    have hm := hv _ (Set.mem_biUnion (s := Δ.apply φ ψ) ⟨δ, hδ, rfl⟩ ⟨p, hp, rfl⟩)
    dsimp only at hm
    rwa [Term.realize_subst (t := p.1), Term.realize_subst (t := p.2), realize_subst_pair] at hm

/-- `IsEquivalentAlgebraicSemantics` is preserved under passing from `K` to `classS K`. -/
theorem IsEquivalentAlgebraicSemantics.to_classS {S : DeductiveSystem L}
    {K : Set (Bundled.{w} L.Structure)} {d : DefiningEquations L} {Δ : EquivalenceFormulas L}
    (h : IsEquivalentAlgebraicSemantics S K d Δ) :
    IsEquivalentAlgebraicSemantics S (classS K) d Δ := by
  refine ⟨h.1.to_classS, fun φ ψ ↦ ?_⟩; simp only [semEqConsequence_classS_iff]; exact h.2 φ ψ

/-- A deductive system `S` is *BP-algebraizable* (in the sense of Blok and Pigozzi) if it admits an
equivalent algebraic semantics. -/
def IsBPAlgebraizable (S : DeductiveSystem L) : Prop :=
  ∃ (K : Set (Bundled.{u} L.Structure)) (d : DefiningEquations L) (Δ : EquivalenceFormulas L),
    IsEquivalentAlgebraicSemantics S K d Δ

/-- Definitional equality for `IsBPAlgebraizable`. -/
theorem isBPAlgebraizable_def (S : DeductiveSystem L) : IsBPAlgebraizable S =
    ∃ (K : Set (Bundled.{u} L.Structure)) (d : DefiningEquations L) (Δ : EquivalenceFormulas L),
      IsEquivalentAlgebraicSemantics S K d Δ := by rfl

/-- Characterization of `IsBPAlgebraizable S`. -/
@[grind =] theorem isBPAlgebraizable_iff {S : DeductiveSystem L} : IsBPAlgebraizable S ↔
    ∃ (K : Set (Bundled.{u} L.Structure)) (d : DefiningEquations L) (Δ : EquivalenceFormulas L),
      IsEquivalentAlgebraicSemantics S K d Δ := by rfl

/-- Any equivalent algebraic semantics in carrier universe `u` witnesses `IsBPAlgebraizable S`. -/
theorem IsEquivalentAlgebraicSemantics.isBPAlgebraizable {S : DeductiveSystem L}
    {K : Set (Bundled.{u} L.Structure)} {d : DefiningEquations L} {Δ : EquivalenceFormulas L}
    (h : IsEquivalentAlgebraicSemantics S K d Δ) : IsBPAlgebraizable S := ⟨K, d, Δ, h⟩

end AlgebraicSemantics

/-! ### Blok–Pigozzi Axiomatic-Extension and Dual-Isomorphism Theorems -/

section BlokPigozzi

variable {L : Language.{u, v}}

/-- The subclass `Mod_K(E)` of algebras `A ∈ K` satisfying `d.apply φ` for all `φ ∈ E`. -/
def modOfAxioms (K : Set (Bundled.{w} L.Structure)) (d : DefiningEquations L)
    (E : Set (L.Term ℕ)) : Set (Bundled.{w} L.Structure) :=
  {A ∈ K | ∀ φ ∈ E, ∀ e ∈ d.apply φ, SatisfiesEquation A e.1 e.2}

/-- Definitional equality for `modOfAxioms`. -/
theorem modOfAxioms_def (K : Set (Bundled.{w} L.Structure)) (d : DefiningEquations L)
    (E : Set (L.Term ℕ)) :
    modOfAxioms K d E = {A ∈ K | ∀ φ ∈ E, ∀ e ∈ d.apply φ, SatisfiesEquation A e.1 e.2} := by rfl

/-- Membership characterization for `modOfAxioms K d E`. -/
@[simp, grind =] theorem mem_modOfAxioms_iff {K : Set (Bundled.{w} L.Structure)}
    {d : DefiningEquations L} {E : Set (L.Term ℕ)} {A : Bundled.{w} L.Structure} :
    A ∈ modOfAxioms K d E ↔ A ∈ K ∧ ∀ φ ∈ E, ∀ e ∈ d.apply φ, SatisfiesEquation A e.1 e.2 := by
  rfl

/-- `modOfAxioms K d E` is contained in `K`. -/
theorem modOfAxioms_subset (K : Set (Bundled.{w} L.Structure)) (d : DefiningEquations L)
    (E : Set (L.Term ℕ)) : modOfAxioms K d E ⊆ K := fun _ h ↦ h.1

/-- `modOfAxioms K d` reverses axiom-set inclusion. -/
theorem modOfAxioms_anti (K : Set (Bundled.{w} L.Structure)) (d : DefiningEquations L)
    {E₁ E₂ : Set (L.Term ℕ)} (h : E₁ ⊆ E₂) : modOfAxioms K d E₂ ⊆ modOfAxioms K d E₁ :=
  fun _ ⟨hAK, hE₂⟩ ↦ ⟨hAK, fun φ hφ ↦ hE₂ φ (h hφ)⟩

/-- Relative model class of the empty axiom set is `K`. -/
@[simp] theorem modOfAxioms_empty (K : Set (Bundled.{w} L.Structure)) (d : DefiningEquations L) :
    modOfAxioms K d ∅ = K := by ext; simp

/-- `modOfAxioms` turns binary unions of axiom sets into class intersections. -/
@[simp] theorem modOfAxioms_union (K : Set (Bundled.{w} L.Structure)) (d : DefiningEquations L)
    (E₁ E₂ : Set (L.Term ℕ)) :
    modOfAxioms K d (E₁ ∪ E₂) = modOfAxioms K d E₁ ∩ modOfAxioms K d E₂ := by
  ext A; simp only [mem_modOfAxioms_iff, Set.mem_union, Set.mem_inter_iff]
  exact ⟨fun ⟨hK, h⟩ ↦ ⟨⟨hK, fun φ h₁ ↦ h φ (Or.inl h₁)⟩, ⟨hK, fun φ h₂ ↦ h φ (Or.inr h₂)⟩⟩,
    fun ⟨⟨hK, h₁⟩, ⟨_, h₂⟩⟩ ↦ ⟨hK, fun φ hφ ↦ hφ.elim (h₁ φ) (h₂ φ)⟩⟩

private lemma relabel_eq_self_of_varFinset {α : Type*} [DecidableEq α] {t : L.Term α} {f : α → α}
    (hf : ∀ x ∈ t.varFinset, f x = x) : t.relabel f = t := by
  induction t with
  | var a => exact congrArg Term.var (hf a (by simp))
  | func F ts ih =>
    simp only [Term.relabel]; congr 1; ext i; exact ih i fun x hx ↦ hf x (by
      simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨i, hx⟩)

private def natPairToFinEquation (p : L.Term ℕ × L.Term ℕ) : L.FinEquation :=
  let m : ℕ := (p.1.varFinset ∪ p.2.varFinset).sup id
  ⟨m + 1, p.1.relabel (fun k ↦ if hk : k < m + 1 then ⟨k, hk⟩ else ⟨0, Nat.succ_pos m⟩),
    p.2.relabel (fun k ↦ if hk : k < m + 1 then ⟨k, hk⟩ else ⟨0, Nat.succ_pos m⟩)⟩

private lemma satisfiesEquation_natPairToFinEquation_iff {M : Type*} [L.Structure M]
    (p : L.Term ℕ × L.Term ℕ) :
    SatisfiesEquation M (natPairToFinEquation p).2.1 (natPairToFinEquation p).2.2 ↔
      SatisfiesEquation M p.1 p.2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.relabel _⟩
  have hrel := h.relabel Fin.val
  have hhalf : ∀ {t : L.Term ℕ} (ht : t.varFinset ⊆ p.1.varFinset ∪ p.2.varFinset),
      (t.relabel fun k ↦ if hk : k < (p.1.varFinset ∪ p.2.varFinset).sup id + 1 then ⟨k, hk⟩
        else ⟨0, Nat.succ_pos _⟩).relabel Fin.val = t := fun ht ↦ by
    rw [Term.relabel_relabel]; refine relabel_eq_self_of_varFinset fun x hx ↦ ?_
    have hlt : x < (p.1.varFinset ∪ p.2.varFinset).sup id + 1 :=
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (ht hx))
    simp only [Function.comp_apply, hlt, ↓reduceDIte]
  have h₁ : ((natPairToFinEquation p).2.1).relabel Fin.val = p.1 := hhalf Finset.subset_union_left
  have h₂ : ((natPairToFinEquation p).2.2).relabel Fin.val = p.2 := hhalf Finset.subset_union_right
  rwa [h₁, h₂] at hrel

/-- If `K` is an equational variety, then `modOfAxioms K d E` is an equational variety. -/
theorem isEquationalVariety_modOfAxioms {K : Set (Bundled.{w} L.Structure)}
    (hK : IsEquationalVariety K) (d : DefiningEquations L) (E : Set (L.Term ℕ)) :
    IsEquationalVariety (modOfAxioms K d E) := by
  obtain ⟨E₀, hE₀⟩ := isEquationalVariety_iff.mp hK
  refine isEquationalVariety_iff.mpr ⟨E₀ ∪ natPairToFinEquation '' (⋃ φ ∈ E, d.apply φ), ?_⟩
  ext A; simp only [mem_modOfAxioms_iff, hE₀, mem_modelsFinEquations_iff, Set.mem_union,
    Set.mem_image, Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨hA₀, hAE⟩ e he ↦ ?_, fun hA ↦ ⟨fun e he ↦ hA e (Or.inl he), fun φ hφ p hp ↦ ?_⟩⟩
  · rcases he with he₀ | ⟨p, ⟨φ, hφ, hp⟩, rfl⟩
    · exact hA₀ e he₀
    · exact (satisfiesEquation_natPairToFinEquation_iff p).mpr (hAE φ hφ p hp)
  · exact (satisfiesEquation_natPairToFinEquation_iff p).mp
      (hA (natPairToFinEquation p) (Or.inr ⟨p, ⟨φ, hφ, hp⟩, rfl⟩))

/-- The set of formulas `θ` whose defining equations `d.apply θ` hold in every algebra of `V`. -/
def axiomsOfClass (d : DefiningEquations L) (V : Set (Bundled.{w} L.Structure)) :
    Set (L.Term ℕ) := {θ : L.Term ℕ | ∀ B ∈ V, ∀ e ∈ d.apply θ, SatisfiesEquation B e.1 e.2}

/-- Definitional equality for `axiomsOfClass`. -/
theorem axiomsOfClass_def (d : DefiningEquations L) (V : Set (Bundled.{w} L.Structure)) :
    axiomsOfClass d V =
      {θ : L.Term ℕ | ∀ B ∈ V, ∀ e ∈ d.apply θ, SatisfiesEquation B e.1 e.2} := by rfl

/-- Membership characterization for `axiomsOfClass d V`. -/
@[simp, grind =] theorem mem_axiomsOfClass_iff {d : DefiningEquations L}
    {V : Set (Bundled.{w} L.Structure)} {θ : L.Term ℕ} :
    θ ∈ axiomsOfClass d V ↔ ∀ B ∈ V, ∀ e ∈ d.apply θ, SatisfiesEquation B e.1 e.2 := by rfl

/-- `axiomsOfClass d` reverses class inclusion. -/
theorem axiomsOfClass_anti (d : DefiningEquations L)
    {V₁ V₂ : Set (Bundled.{w} L.Structure)} (h : V₁ ⊆ V₂) :
    axiomsOfClass d V₂ ⊆ axiomsOfClass d V₁ := fun _ hθ B hB ↦ hθ B (h hB)

section WithSemantics

variable {S : DeductiveSystem L} {K : Set (Bundled.{w} L.Structure)}
  {d : DefiningEquations L} {Δ : EquivalenceFormulas L}

/-- **Blok–Pigozzi Axiomatic Extension Theorem (`classS`-closed form)**: if `classS K ⊆ K` and
`IsEquivalentAlgebraicSemantics S K d Δ`, then `modOfAxioms K d E` is an equivalent algebraic
semantics of `S.axiomaticExtension E` via `(d, Δ)`. -/
theorem IsEquivalentAlgebraicSemantics.axiomaticExtensionOfClassS
    (hS : classS K ⊆ K) (hBP : IsEquivalentAlgebraicSemantics S K d Δ) (E : Set (L.Term ℕ)) :
    IsEquivalentAlgebraicSemantics (S.axiomaticExtension E) (modOfAxioms K d E) d Δ := by
  refine ⟨fun Γ φ ↦ ?_, fun φ ψ ↦ ⟨fun θ hθ e he ↦
    ((hBP.2 φ ψ).1 θ hθ e he).anti_class (modOfAxioms_subset K d E),
    ((hBP.2 φ ψ).2).anti_class (modOfAxioms_subset K d E)⟩⟩
  rw [DeductiveSystem.axiomaticExtension_entails, hBP.1]
  simp only [semEqConsequence_iff]
  refine ⟨fun hSem e he A ⟨hAK, hAE⟩ v hv ↦ ?_, fun hMod e he A hAK v hv ↦ ?_⟩
  · refine hSem e he A hAK v fun p hp ↦ ?_
    rcases Set.mem_iUnion₂.mp hp with ⟨ψ, hψΓ | ⟨α, hα, σ, rfl⟩, hpψ⟩
    · exact hv p (Set.mem_biUnion hψΓ hpψ)
    · rw [← d.image_subst_apply α σ] at hpψ; rcases hpψ with ⟨e₀, he₀, rfl⟩
      exact satisfiesEquation_iff.mp ((hAE α hα e₀ he₀).subst σ) v
  · let B_sub : L.Substructure A := (Term.evalHom v).range
    let B : Bundled.{w} L.Structure := Bundled.of (c := L.Structure) B_sub
    have hBMod : B ∈ modOfAxioms K d E := by
      refine ⟨hS (mem_classS_of_embedding hAK B_sub.subtype),
        fun α hα e₀ he₀ ↦ satisfiesEquation_iff.mpr fun u ↦ ?_⟩
      choose σ hσ using fun n ↦ Hom.mem_range.mp (u n).2
      have hu : (B_sub.subtype : B → A) ∘ u = fun n ↦ (σ n).realize v :=
        funext fun n ↦ (hσ n).symm
      refine B_sub.subtype.injective ?_
      rw [← HomClass.realize_term B_sub.subtype, ← HomClass.realize_term B_sub.subtype,
        hu, ← Term.realize_subst, ← Term.realize_subst]
      exact hv (e₀.1.subst σ, e₀.2.subst σ) (Set.mem_biUnion (Or.inr ⟨α, hα, σ, rfl⟩)
        (by rw [← d.image_subst_apply α σ]; exact ⟨e₀, he₀, rfl⟩))
    let vB : ℕ → B := fun n ↦ ⟨v n, Term.var n, rfl⟩
    have hvB_comp : (B_sub.subtype : B → A) ∘ vB = v := rfl
    have hB_res : e.1.realize vB = e.2.realize vB :=
      hMod e he B hBMod vB fun p hp ↦ B_sub.subtype.injective <| by
        rcases Set.mem_iUnion₂.mp hp with ⟨ψ, hψ, hpψ⟩
        rw [← HomClass.realize_term B_sub.subtype, ← HomClass.realize_term B_sub.subtype, hvB_comp]
        exact hv p (Set.mem_biUnion (Or.inl hψ) hpψ)
    have hsub := congrArg B_sub.subtype hB_res
    rwa [← HomClass.realize_term B_sub.subtype, ← HomClass.realize_term B_sub.subtype,
      hvB_comp] at hsub

/-- **Blok–Pigozzi Axiomatic Extension Theorem**: if an equational variety `K` is an equivalent
algebraic semantics of `S` via `(d, Δ)`, then `modOfAxioms K d E` is an equivalent algebraic
semantics of `S.axiomaticExtension E` via `(d, Δ)` for every `E`. -/
theorem IsEquivalentAlgebraicSemantics.axiomaticExtension
    (hK : IsEquationalVariety K) (hBP : IsEquivalentAlgebraicSemantics S K d Δ)
    (E : Set (L.Term ℕ)) :
    IsEquivalentAlgebraicSemantics (S.axiomaticExtension E) (modOfAxioms K d E) d Δ := by
  obtain ⟨E₀, hE₀⟩ := isEquationalVariety_iff.mp hK
  have hS : classS K ⊆ K := by rw [hE₀]; exact (classS_modelsFinEquations E₀).le
  exact IsEquivalentAlgebraicSemantics.axiomaticExtensionOfClassS hS hBP E

/-- Under `IsEquivalentAlgebraicSemantics S K d Δ` on a variety `K`, `modOfAxioms K d E` agrees with
`modOfAxioms K d (S.axiomaticExtension E).theorems`. -/
theorem modOfAxioms_theorems_axiomaticExtension
    (hK : IsEquationalVariety K) (hBP : IsEquivalentAlgebraicSemantics S K d Δ)
    (E : Set (L.Term ℕ)) :
    modOfAxioms K d (S.axiomaticExtension E).theorems = modOfAxioms K d E := by
  have hExt := hBP.axiomaticExtension hK E
  refine Set.Subset.antisymm
    (modOfAxioms_anti K d fun _ hφ ↦ DeductiveSystem.mem_theorems_axiomaticExtension_of_mem hφ)
    fun A hA ↦ ⟨hA.1, fun φ hφ e he ↦ ?_⟩
  have hSem := (hExt.1 ∅ φ).mp hφ e he
  have hEmpty : (⋃ ψ ∈ (∅ : Set (L.Term ℕ)), d.apply ψ) = ∅ := by simp
  rw [hEmpty, semEqConsequence_empty_iff] at hSem; exact hSem A hA

/-- Under `IsEquivalentAlgebraicSemantics S K d Δ`, every subvariety `V` of `K` satisfies
`modOfAxioms K d (axiomsOfClass d V.1) = V.1`. -/
theorem modOfAxioms_axiomsOfClass
    (hBP : IsEquivalentAlgebraicSemantics S K d Δ) (V : Subvariety K) :
    modOfAxioms K d (axiomsOfClass d V.1) = V.1 := by
  refine Set.Subset.antisymm ?_ fun B hB ↦ ⟨V.2.2 hB, fun _ hθ ↦ hθ B hB⟩
  intro A ⟨hAK, hAE⟩
  rw [isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp V.2.1,
    mem_modelsFinEquations_iff]
  rintro ⟨n, s₁, s₂⟩ hs
  let φ : L.Term ℕ := s₁.relabel Fin.val; let ψ : L.Term ℕ := s₂.relabel Fin.val
  have hΔ_mem : Δ.apply φ ψ ⊆ axiomsOfClass d V.1 := fun θ hθ B hBV e he ↦
    satisfiesEquation_iff.mpr fun v ↦
      (semEqConsequence_iff.mp ((hBP.2 φ ψ).1 θ hθ e he)) B (V.2.2 hBV) v fun _ hq ↦
        Set.mem_singleton_iff.mp hq ▸
          satisfiesEquation_iff.mp ((mem_finEquationalTheory_iff.mp hs B hBV).relabel Fin.val) v
  have hA_φψ : SatisfiesEquation A φ ψ := satisfiesEquation_iff.mpr fun v ↦
    (semEqConsequence_iff.mp (hBP.2 φ ψ).2) A hAK v fun e he ↦ by
      rcases Set.mem_iUnion₂.mp he with ⟨θ, hθ, heθ⟩
      exact satisfiesEquation_iff.mp (hAE θ (hΔ_mem hθ) e heθ) v
  rw [satisfiesEquation_iff]; intro u
  let uNat : ℕ → A := fun k ↦ if hk : k < n then u ⟨k, hk⟩ else s₁.realize u
  have huNat : uNat ∘ (Fin.val : Fin n → ℕ) = u := by
    ext i; simp only [Function.comp_apply, uNat, i.2, ↓reduceDIte]
  have h₁ : φ.realize uNat = s₁.realize u := by
    change (s₁.relabel Fin.val).realize uNat = s₁.realize u; rw [Term.realize_relabel, huNat]
  have h₂ : ψ.realize uNat = s₂.realize u := by
    change (s₂.relabel Fin.val).realize uNat = s₂.realize u; rw [Term.realize_relabel, huNat]
  rw [← h₁, ← h₂]; exact satisfiesEquation_iff.mp hA_φψ uNat

/-- Under `IsEquivalentAlgebraicSemantics S K d Δ` on a variety `K`, every `S'` in
`AxiomaticExtension S` satisfies `axiomsOfClass d (modOfAxioms K d S'.1.theorems) = S'.1.theorems`.
-/
theorem axiomsOfClass_modOfAxioms_theorems
    (hK : IsEquationalVariety K) (hBP : IsEquivalentAlgebraicSemantics S K d Δ)
    (S' : AxiomaticExtension S) :
    axiomsOfClass d (modOfAxioms K d S'.1.theorems) = S'.1.theorems := by
  have hExt := hBP.axiomaticExtension hK S'.1.theorems
  rw [S'.axiomaticExtension_theorems_eq] at hExt
  ext θ; rw [mem_axiomsOfClass_iff, DeductiveSystem.mem_theorems_iff, hExt.1 ∅ θ]
  have hEmpty : (⋃ ψ ∈ (∅ : Set (L.Term ℕ)), d.apply ψ) = ∅ := by simp
  simp only [hEmpty, semEqConsequence_empty_iff]
  exact ⟨fun h e he B hB ↦ h B hB e he, fun h B hB e he ↦ h e he B hB⟩

/-- **Blok–Pigozzi Dual Isomorphism Theorem**: if `S` is BP-algebraizable with an equational variety
`K` as equivalent algebraic semantics via `(d, Δ)`, then `AxiomaticExtension S ≃o (Subvariety K)ᵒᵈ`.
-/
def IsEquivalentAlgebraicSemantics.axiomaticExtensionOrderIsoSubvariety
    (hK : IsEquationalVariety K) (hBP : IsEquivalentAlgebraicSemantics S K d Δ) :
    AxiomaticExtension S ≃o (Subvariety K)ᵒᵈ where
  toFun S' := OrderDual.toDual ⟨modOfAxioms K d S'.1.theorems,
    isEquationalVariety_modOfAxioms hK d S'.1.theorems, modOfAxioms_subset K d S'.1.theorems⟩
  invFun V := AxiomaticExtension.ofSet S (axiomsOfClass d (OrderDual.ofDual V).1)
  left_inv S' := AxiomaticExtension.ext <| by
    change S.axiomaticExtension (axiomsOfClass d (modOfAxioms K d S'.1.theorems)) = S'.1
    rw [axiomsOfClass_modOfAxioms_theorems hK hBP S', S'.axiomaticExtension_theorems_eq]
  right_inv V := OrderDual.ofDual.injective <| Subvariety.ext <| by
    change modOfAxioms K d
      (S.axiomaticExtension (axiomsOfClass d (OrderDual.ofDual V).1)).theorems =
      (OrderDual.ofDual V).1
    rw [modOfAxioms_theorems_axiomaticExtension hK hBP, modOfAxioms_axiomsOfClass hBP]
  map_rel_iff' {S₁ S₂} := by
    change modOfAxioms K d S₂.1.theorems ⊆ modOfAxioms K d S₁.1.theorems ↔ S₁ ≤ S₂
    refine ⟨fun h ↦ ?_,
      fun h ↦ modOfAxioms_anti K d (AxiomaticExtension.le_iff_theorems_subset.mp h)⟩
    rw [AxiomaticExtension.le_iff_theorems_subset,
      ← axiomsOfClass_modOfAxioms_theorems hK hBP S₁,
      ← axiomsOfClass_modOfAxioms_theorems hK hBP S₂]
    exact axiomsOfClass_anti d h

/-- Underlying class of `OrderDual.ofDual (hBP.axiomaticExtensionOrderIsoSubvariety hK S')`. -/
@[simp] theorem IsEquivalentAlgebraicSemantics.ofDual_axiomaticExtensionOrderIsoSubvariety_apply
    (hK : IsEquationalVariety K) (hBP : IsEquivalentAlgebraicSemantics S K d Δ)
    (S' : AxiomaticExtension S) :
    (OrderDual.ofDual (hBP.axiomaticExtensionOrderIsoSubvariety hK S')).1 =
      modOfAxioms K d S'.1.theorems := by rfl

/-- Underlying deductive system of `(hBP.axiomaticExtensionOrderIsoSubvariety hK).symm V`. -/
@[simp] theorem IsEquivalentAlgebraicSemantics.axiomaticExtensionOrderIsoSubvariety_symm_apply
    (hK : IsEquationalVariety K) (hBP : IsEquivalentAlgebraicSemantics S K d Δ)
    (V : (Subvariety K)ᵒᵈ) :
    ((hBP.axiomaticExtensionOrderIsoSubvariety hK).symm V).1 =
      S.axiomaticExtension (axiomsOfClass d (OrderDual.ofDual V).1) := by rfl

/-- Cardinality identity between `AxiomaticExtension S` and `Subvariety K` induced by the
Blok–Pigozzi dual order isomorphism `AxiomaticExtension S ≃o (Subvariety K)ᵒᵈ`. -/
theorem IsEquivalentAlgebraicSemantics.card_axiomaticExtension_eq_card_subvariety
    (hK : IsEquationalVariety K) (hBP : IsEquivalentAlgebraicSemantics S K d Δ) :
    Cardinal.lift.{max (w + 1) v} (Cardinal.mk (AxiomaticExtension S)) =
      Cardinal.mk (Subvariety K) := by
  have h := Cardinal.mk_congr_lift
    ((hBP.axiomaticExtensionOrderIsoSubvariety hK).toEquiv.trans OrderDual.ofDual)
  rw [Cardinal.lift_id'.{u, max (w + 1) v}, Cardinal.lift_umax.{u, max (w + 1) v}] at h; exact h

/-- When `Subvariety K` has continuum cardinality `Cardinal.continuum` (`2 ^ ℵ₀`), so does
`AxiomaticExtension S`. -/
theorem IsEquivalentAlgebraicSemantics.card_axiomaticExtension_eq_continuum
    (hK : IsEquationalVariety K) (hBP : IsEquivalentAlgebraicSemantics S K d Δ)
    (hCard : Cardinal.mk (Subvariety K) = Cardinal.continuum) :
    Cardinal.mk (AxiomaticExtension S) = Cardinal.continuum := by
  apply Cardinal.lift_inj.{u, max (w + 1) v}.mp
  rw [hBP.card_axiomaticExtension_eq_card_subvariety hK, hCard, Cardinal.lift_continuum]

end WithSemantics

/-- **Blok–Pigozzi Algebraizability of Axiomatic Extensions**: every axiomatic extension
`S.axiomaticExtension E` of a BP-algebraizable logic `S` is BP-algebraizable. -/
theorem IsBPAlgebraizable.axiomaticExtension {S : DeductiveSystem L}
    (h : IsBPAlgebraizable S) (E : Set (L.Term ℕ)) :
    IsBPAlgebraizable (S.axiomaticExtension E) := by
  obtain ⟨K, d, Δ, hBP⟩ := isBPAlgebraizable_iff.mp h
  exact ⟨modOfAxioms (classS K) d E, d, Δ,
    IsEquivalentAlgebraicSemantics.axiomaticExtensionOfClassS (classS_idem K).le hBP.to_classS E⟩

/-- Every bundled axiomatic extension `S' : AxiomaticExtension S` of a BP-algebraizable logic `S`
is BP-algebraizable. -/
theorem IsBPAlgebraizable.ofAxiomaticExtension {S : DeductiveSystem L}
    (h : IsBPAlgebraizable S) (S' : AxiomaticExtension S) : IsBPAlgebraizable S'.1 := by
  obtain ⟨E, hE⟩ := S'.2; rw [hE]; exact h.axiomaticExtension E

end BlokPigozzi

/-! ### Non-Degenerate Instantiation: The `0`-Assertional Logic of Rings -/

section RingZeroLogic

private def rZeroTerm {α : Type*} : Language.ring.Term α :=
  Term.func FirstOrder.ringFunc.zero ![]

private def rNegTerm {α : Type*} (t : Language.ring.Term α) : Language.ring.Term α :=
  Term.func FirstOrder.ringFunc.neg ![t]

private def rAddTerm {α : Type*} (t₁ t₂ : Language.ring.Term α) : Language.ring.Term α :=
  Term.func FirstOrder.ringFunc.add ![t₁, t₂]

private def rMulTerm {α : Type*} (t₁ t₂ : Language.ring.Term α) : Language.ring.Term α :=
  Term.func FirstOrder.ringFunc.mul ![t₁, t₂]

private def rSubTerm {α : Type*} (t₁ t₂ : Language.ring.Term α) : Language.ring.Term α :=
  rAddTerm t₁ (rNegTerm t₂)

@[simp] private lemma subst_rZeroTerm {α β : Type*} (σ : α → Language.ring.Term β) :
    (rZeroTerm : Language.ring.Term α).subst σ = rZeroTerm := by
  simp only [rZeroTerm, Term.subst]
  congr 1; exact Subsingleton.elim _ ![]

@[simp] private lemma subst_rNegTerm {α β : Type*} (t : Language.ring.Term α)
    (σ : α → Language.ring.Term β) :
    (rNegTerm t).subst σ = rNegTerm (t.subst σ) := by
  simp only [rNegTerm, Term.subst]
  congr 1; funext i; fin_cases i; rfl

@[simp] private lemma subst_rAddTerm {α β : Type*} (t₁ t₂ : Language.ring.Term α)
    (σ : α → Language.ring.Term β) :
    (rAddTerm t₁ t₂).subst σ = rAddTerm (t₁.subst σ) (t₂.subst σ) := by
  simp only [rAddTerm, Term.subst]
  congr 1; funext i; fin_cases i <;> rfl

@[simp] private lemma subst_rMulTerm {α β : Type*} (t₁ t₂ : Language.ring.Term α)
    (σ : α → Language.ring.Term β) :
    (rMulTerm t₁ t₂).subst σ = rMulTerm (t₁.subst σ) (t₂.subst σ) := by
  simp only [rMulTerm, Term.subst]
  congr 1; funext i; fin_cases i <;> rfl

@[simp] private lemma subst_rSubTerm {α β : Type*} (t₁ t₂ : Language.ring.Term α)
    (σ : α → Language.ring.Term β) :
    (rSubTerm t₁ t₂).subst σ = rSubTerm (t₁.subst σ) (t₂.subst σ) := by
  rw [rSubTerm, subst_rAddTerm, subst_rNegTerm, rSubTerm]

@[simp] private lemma realize_rZeroTerm {M : Type*} [Language.ring.Structure M] {α : Type*}
    (v : α → M) :
    (rZeroTerm : Language.ring.Term α).realize v =
      Structure.funMap (L := Language.ring) FirstOrder.ringFunc.zero ![] := by
  rw [rZeroTerm]
  exact congrArg (Structure.funMap (L := Language.ring) FirstOrder.ringFunc.zero)
    (Subsingleton.elim _ ![])

@[simp] private lemma realize_rNegTerm {M : Type*} [Language.ring.Structure M] {α : Type*}
    (t : Language.ring.Term α) (v : α → M) :
    (rNegTerm t).realize v =
      Structure.funMap (L := Language.ring) FirstOrder.ringFunc.neg ![t.realize v] := by
  rw [rNegTerm]
  exact congrArg (Structure.funMap (L := Language.ring) FirstOrder.ringFunc.neg)
    (funext fun i ↦ by fin_cases i; rfl)

@[simp] private lemma realize_rAddTerm {M : Type*} [Language.ring.Structure M] {α : Type*}
    (t₁ t₂ : Language.ring.Term α) (v : α → M) :
    (rAddTerm t₁ t₂).realize v =
      Structure.funMap (L := Language.ring) FirstOrder.ringFunc.add
        ![t₁.realize v, t₂.realize v] := by
  rw [rAddTerm]
  exact congrArg (Structure.funMap (L := Language.ring) FirstOrder.ringFunc.add)
    (funext fun i ↦ by fin_cases i <;> rfl)

@[simp] private lemma realize_rMulTerm {M : Type*} [Language.ring.Structure M] {α : Type*}
    (t₁ t₂ : Language.ring.Term α) (v : α → M) :
    (rMulTerm t₁ t₂).realize v =
      Structure.funMap (L := Language.ring) FirstOrder.ringFunc.mul
        ![t₁.realize v, t₂.realize v] := by
  rw [rMulTerm]
  exact congrArg (Structure.funMap (L := Language.ring) FirstOrder.ringFunc.mul)
    (funext fun i ↦ by fin_cases i <;> rfl)

private def rFirstArgVar : Language.ring.Term ℕ → ℕ
  | .func (l := 2) _ ts =>
    match ts 0 with
    | .var k => k
    | .func _ _ => 0
  | _ => 0

private lemma rSubTerm_var0_ne_var1 (u₁ u₂ : Language.ring.Term ℕ) :
    rSubTerm (Term.var 0) u₁ ≠ rSubTerm (Term.var 1) u₂ :=
  fun h ↦ absurd (congrArg rFirstArgVar h) Nat.zero_ne_one

private inductive RingZeroRuleTag : Type
  | symm | trans | addCong | mulCong | negCong | toZero | fromZero

private def RingZeroRuleTag.toRule : RingZeroRuleTag → InferenceRule Language.ring
  | .symm => ⟨{rSubTerm (Term.var 0) (Term.var 1)}, rSubTerm (Term.var 1) (Term.var 0)⟩
  | .trans =>
    ⟨Finset.cons (rSubTerm (Term.var 0) (Term.var 1)) {rSubTerm (Term.var 1) (Term.var 2)}
        (Finset.mem_singleton.not.mpr (rSubTerm_var0_ne_var1 _ _)),
      rSubTerm (Term.var 0) (Term.var 2)⟩
  | .addCong =>
    ⟨Finset.cons (rSubTerm (Term.var 0) (Term.var 2)) {rSubTerm (Term.var 1) (Term.var 3)}
        (Finset.mem_singleton.not.mpr (rSubTerm_var0_ne_var1 _ _)),
      rSubTerm (rAddTerm (Term.var 0) (Term.var 1)) (rAddTerm (Term.var 2) (Term.var 3))⟩
  | .mulCong =>
    ⟨Finset.cons (rSubTerm (Term.var 0) (Term.var 2)) {rSubTerm (Term.var 1) (Term.var 3)}
        (Finset.mem_singleton.not.mpr (rSubTerm_var0_ne_var1 _ _)),
      rSubTerm (rMulTerm (Term.var 0) (Term.var 1)) (rMulTerm (Term.var 2) (Term.var 3))⟩
  | .negCong =>
    ⟨{rSubTerm (Term.var 0) (Term.var 1)},
      rSubTerm (rNegTerm (Term.var 0)) (rNegTerm (Term.var 1))⟩
  | .toZero => ⟨{Term.var 0}, rSubTerm (Term.var 0) rZeroTerm⟩
  | .fromZero => ⟨{rSubTerm (Term.var 0) rZeroTerm}, Term.var 0⟩

/-- Hilbert presentation of the `0`-assertional deductive system over `Language.ring`, axiomatizing
difference terms `s₁ - s₂` of ring identities together with equational congruence and `0`-detachment
rules. -/
def ringZeroHilbert : HilbertPresentation Language.ring where
  axioms := insert (rSubTerm (Term.var 0) (Term.var 0))
    ((fun e : Language.ring.FinEquation ↦
      rSubTerm (e.2.1.relabel Fin.val) (e.2.2.relabel Fin.val)) '' ringFinEquations)
  rules := Set.range RingZeroRuleTag.toRule

/-- The `0`-assertional deductive system over `Language.ring` generated by `ringZeroHilbert`. -/
def ringZeroLogic : DeductiveSystem Language.ring := ringZeroHilbert.toDeductiveSystem

/-- Unary defining equation `p ≈ 0` for the `0`-assertional logic of rings. -/
def ringDefiningEquations : DefiningEquations Language.ring := ⟨[(Term.var 0, rZeroTerm)]⟩

/-- Binary equivalence formula `p + (-q)` for the `0`-assertional logic of rings. -/
def ringEquivalenceFormulas : EquivalenceFormulas Language.ring :=
  ⟨[rSubTerm (Term.var 0) (Term.var 1)]⟩

private lemma mem_ringDefiningEquations_apply_iff {φ : Language.ring.Term ℕ}
    {e : Language.ring.Term ℕ × Language.ring.Term ℕ} :
    e ∈ ringDefiningEquations.apply φ ↔ e = (φ, rZeroTerm) := by
  simp only [ringDefiningEquations, DefiningEquations.mem_apply_iff, List.mem_singleton,
    exists_eq_left, Term.subst, subst_rZeroTerm]

private lemma realize_rSubTerm_eq_rZeroTerm_iff {A : Bundled.{0} Language.ring.Structure}
    (hA : A ∈ ringClass.{0}) {α : Type*} (t₁ t₂ : Language.ring.Term α) (v : α → A) :
    (rSubTerm t₁ t₂).realize v = (rZeroTerm : Language.ring.Term α).realize v ↔
      t₁.realize v = t₂.realize v := by
  rcases A with ⟨R, str⟩
  obtain ⟨inst, hstr⟩ := mem_ringClass_iff.mp hA
  change Ring R at inst
  change (@FirstOrder.Ring.compatibleRingOfRing R
    inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero).toStructure = str at hstr
  subst hstr
  let c := @FirstOrder.Ring.compatibleRingOfRing R
    inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero
  let _ : Language.ring.Structure R := c.toStructure
  let _ : Ring R := inst
  let v' : α → R := v
  change (rSubTerm t₁ t₂).realize v' = (rZeroTerm : Language.ring.Term α).realize v' ↔
    t₁.realize v' = t₂.realize v'
  rw [rSubTerm, realize_rAddTerm, realize_rNegTerm, realize_rZeroTerm,
    c.funMap_add, c.funMap_neg, c.funMap_zero]
  exact add_neg_eq_zero

private lemma ringZeroHilbert_derives_rule (Γ : Set (Language.ring.Term ℕ))
    (tag : RingZeroRuleTag) (σ : ℕ → Language.ring.Term ℕ)
    (hprem : ∀ δ ∈ tag.toRule.premises, ringZeroHilbert.Derives Γ (δ.subst σ)) :
    ringZeroHilbert.Derives Γ (tag.toRule.conclusion.subst σ) :=
  HilbertPresentation.Derives.rule tag.toRule
    (show tag.toRule ∈ ringZeroHilbert.rules from ⟨tag, rfl⟩) σ hprem

private lemma ringZeroHilbert_refl (Γ : Set (Language.ring.Term ℕ)) (t : Language.ring.Term ℕ) :
    ringZeroHilbert.Derives Γ (rSubTerm t t) := by
  simpa only [subst_rSubTerm, Term.subst] using
    HilbertPresentation.Derives.ax (H := ringZeroHilbert) (Γ := Γ) (Set.mem_insert _ _) (fun _ ↦ t)

private lemma ringZeroHilbert_binCong (Γ : Set (Language.ring.Term ℕ)) (tag : RingZeroRuleTag)
    (op : Language.ring.Term ℕ → Language.ring.Term ℕ → Language.ring.Term ℕ)
    (hrule : tag.toRule =
      ⟨Finset.cons (rSubTerm (Term.var 0) (Term.var 2)) {rSubTerm (Term.var 1) (Term.var 3)}
          (Finset.mem_singleton.not.mpr (rSubTerm_var0_ne_var1 _ _)),
        rSubTerm (op (Term.var 0) (Term.var 1)) (op (Term.var 2) (Term.var 3))⟩)
    (hsubst : ∀ (t₁ t₂ : Language.ring.Term ℕ) (σ : ℕ → Language.ring.Term ℕ),
      (op t₁ t₂).subst σ = op (t₁.subst σ) (t₂.subst σ))
    {ts₁ ts₂ : Fin 2 → Language.ring.Term ℕ}
    (hts : ∀ i, ringZeroHilbert.Derives Γ (rSubTerm (ts₁ i) (ts₂ i))) :
    ringZeroHilbert.Derives Γ (rSubTerm (op (ts₁ 0) (ts₁ 1)) (op (ts₂ 0) (ts₂ 1))) := by
  let σ : ℕ → Language.ring.Term ℕ := fun k ↦
    if k = 0 then ts₁ 0 else if k = 1 then ts₁ 1 else if k = 2 then ts₂ 0 else ts₂ 1
  have hr := ringZeroHilbert_derives_rule Γ tag σ fun δ hδ ↦ by
    rw [hrule, Finset.mem_cons, Finset.mem_singleton] at hδ
    rcases hδ with rfl | rfl
    · simpa only [subst_rSubTerm, Term.subst, σ, ↓reduceIte,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide] using hts 0
    · simpa only [subst_rSubTerm, Term.subst, σ, ↓reduceIte, Nat.one_ne_zero,
        show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide] using hts 1
  simpa only [hrule, subst_rSubTerm, hsubst, Term.subst, σ, ↓reduceIte, Nat.one_ne_zero,
    show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
    show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide] using hr

private def ringZeroCongruence (Γ : Set (Language.ring.Term ℕ)) :
    Language.ring.Congruence (Language.ring.Term ℕ) where
  r t₁ t₂ := ringZeroHilbert.Derives Γ (rSubTerm t₁ t₂)
  iseqv :=
    { refl := ringZeroHilbert_refl Γ
      symm := fun {t₁ t₂} h ↦ by
        let σ : ℕ → Language.ring.Term ℕ := fun k ↦ if k = 0 then t₁ else t₂
        have hr := ringZeroHilbert_derives_rule Γ .symm σ fun δ hδ ↦ by
          rw [RingZeroRuleTag.toRule, Finset.mem_singleton] at hδ
          subst hδ; simpa only [subst_rSubTerm, Term.subst, σ, ↓reduceIte, Nat.one_ne_zero] using h
        simpa only [RingZeroRuleTag.toRule, subst_rSubTerm, Term.subst, σ, ↓reduceIte,
          Nat.one_ne_zero] using hr
      trans := fun {t₁ t₂ t₃} h₁₂ h₂₃ ↦ by
        let σ : ℕ → Language.ring.Term ℕ := fun k ↦
          if k = 0 then t₁ else if k = 1 then t₂ else t₃
        have hr := ringZeroHilbert_derives_rule Γ .trans σ fun δ hδ ↦ by
          rw [RingZeroRuleTag.toRule, Finset.mem_cons, Finset.mem_singleton] at hδ
          rcases hδ with rfl | rfl
          · simpa only [subst_rSubTerm, Term.subst, σ, ↓reduceIte, Nat.one_ne_zero] using h₁₂
          · simpa only [subst_rSubTerm, Term.subst, σ, ↓reduceIte, Nat.one_ne_zero,
              show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide] using h₂₃
        simpa only [RingZeroRuleTag.toRule, subst_rSubTerm, Term.subst, σ, ↓reduceIte,
          show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide] using hr }
  fun_equiv' {_} f {ts₁ ts₂} hts := by
    rcases f with _ | _ | _ | _ | _
    · change ringZeroHilbert.Derives Γ
        (rSubTerm (Term.func FirstOrder.ringFunc.add ts₁) (Term.func FirstOrder.ringFunc.add ts₂))
      have heq : ∀ ts : Fin 2 → Language.ring.Term ℕ,
          Term.func FirstOrder.ringFunc.add ts = rAddTerm (ts 0) (ts 1) := fun ts ↦ by
        rw [rAddTerm]; congr 1; funext i; fin_cases i <;> rfl
      rw [heq ts₁, heq ts₂]
      exact ringZeroHilbert_binCong Γ .addCong rAddTerm rfl subst_rAddTerm hts
    · change ringZeroHilbert.Derives Γ
        (rSubTerm (Term.func FirstOrder.ringFunc.mul ts₁) (Term.func FirstOrder.ringFunc.mul ts₂))
      have heq : ∀ ts : Fin 2 → Language.ring.Term ℕ,
          Term.func FirstOrder.ringFunc.mul ts = rMulTerm (ts 0) (ts 1) := fun ts ↦ by
        rw [rMulTerm]; congr 1; funext i; fin_cases i <;> rfl
      rw [heq ts₁, heq ts₂]
      exact ringZeroHilbert_binCong Γ .mulCong rMulTerm rfl subst_rMulTerm hts
    · change ringZeroHilbert.Derives Γ
        (rSubTerm (Term.func FirstOrder.ringFunc.neg ts₁) (Term.func FirstOrder.ringFunc.neg ts₂))
      have heq : ∀ ts : Fin 1 → Language.ring.Term ℕ,
          Term.func FirstOrder.ringFunc.neg ts = rNegTerm (ts 0) := fun ts ↦ by
        rw [rNegTerm]; congr 1; funext i; fin_cases i; rfl
      rw [heq ts₁, heq ts₂]
      let σ : ℕ → Language.ring.Term ℕ := fun k ↦ if k = 0 then ts₁ 0 else ts₂ 0
      have hr := ringZeroHilbert_derives_rule Γ .negCong σ fun δ hδ ↦ by
        rw [RingZeroRuleTag.toRule, Finset.mem_singleton] at hδ
        subst hδ
        simpa only [subst_rSubTerm, Term.subst, σ, ↓reduceIte, Nat.one_ne_zero] using hts 0
      simpa only [RingZeroRuleTag.toRule, subst_rSubTerm, subst_rNegTerm, Term.subst, σ,
        ↓reduceIte, Nat.one_ne_zero] using hr
    · change ringZeroHilbert.Derives Γ
        (rSubTerm (Term.func FirstOrder.ringFunc.zero ts₁) (Term.func FirstOrder.ringFunc.zero ts₂))
      rw [Subsingleton.elim ts₁ ts₂]; exact ringZeroHilbert_refl Γ _
    · change ringZeroHilbert.Derives Γ
        (rSubTerm (Term.func FirstOrder.ringFunc.one ts₁) (Term.func FirstOrder.ringFunc.one ts₂))
      rw [Subsingleton.elim ts₁ ts₂]; exact ringZeroHilbert_refl Γ _

@[simp] private lemma ringZeroCongruence_apply (Γ : Set (Language.ring.Term ℕ))
    (t₁ t₂ : Language.ring.Term ℕ) :
    ringZeroCongruence Γ t₁ t₂ ↔ ringZeroHilbert.Derives Γ (rSubTerm t₁ t₂) := Iff.rfl

private lemma ringZeroLogic_isAlgebraicSemantics :
    IsAlgebraicSemantics ringZeroLogic ringClass.{0} ringDefiningEquations := by
  refine isAlgebraicSemantics_of_quotient (fun Γ φ hEnt ↦ ?_) (fun Γ ↦ ?_)
  · refine ringZeroHilbert.soundness_of_axioms_and_rules ringClass.{0} ringDefiningEquations
      (fun ψ hψ A hA e he ↦ ?_) (fun r hr e he ↦ ?_)
      ((ringZeroHilbert.toDeductiveSystem_entails Γ φ).mp hEnt)
    · rw [mem_ringDefiningEquations_apply_iff.mp he, satisfiesEquation_iff]; intro v
      change ψ.realize v = (rZeroTerm : Language.ring.Term ℕ).realize v
      rcases hψ with rfl | ⟨eq₀, heq₀, rfl⟩
      · exact (realize_rSubTerm_eq_rZeroTerm_iff hA (Term.var 0) (Term.var 0) v).mpr rfl
      · refine (realize_rSubTerm_eq_rZeroTerm_iff hA _ _ v).mpr ?_
        exact satisfiesEquation_iff.mp
          ((mem_modelsFinEquations_iff.mp hA eq₀ heq₀).relabel Fin.val) v
    · rcases hr with ⟨tag, rfl⟩
      rw [mem_ringDefiningEquations_apply_iff.mp he, semEqConsequence_iff]
      intro A hA v hv
      change tag.toRule.conclusion.realize v = (rZeroTerm : Language.ring.Term ℕ).realize v
      have hprem : ∀ δ ∈ tag.toRule.premises,
          δ.realize v = (rZeroTerm : Language.ring.Term ℕ).realize v := fun δ hδ ↦
        hv (δ, rZeroTerm) (Set.mem_biUnion (Finset.mem_coe.mpr hδ)
          (mem_ringDefiningEquations_apply_iff.mpr rfl))
      cases tag
      · have h01 := (realize_rSubTerm_eq_rZeroTerm_iff hA (Term.var 0) (Term.var 1) v).mp
          (hprem _ (by simp [RingZeroRuleTag.toRule]))
        exact (realize_rSubTerm_eq_rZeroTerm_iff hA (Term.var 1) (Term.var 0) v).mpr h01.symm
      · have h01 := (realize_rSubTerm_eq_rZeroTerm_iff hA (Term.var 0) (Term.var 1) v).mp
          (hprem _ (by simp [RingZeroRuleTag.toRule]))
        have h12 := (realize_rSubTerm_eq_rZeroTerm_iff hA (Term.var 1) (Term.var 2) v).mp
          (hprem _ (by simp [RingZeroRuleTag.toRule]))
        exact (realize_rSubTerm_eq_rZeroTerm_iff hA (Term.var 0) (Term.var 2) v).mpr
          (h01.trans h12)
      · have h02 := (realize_rSubTerm_eq_rZeroTerm_iff hA (Term.var 0) (Term.var 2) v).mp
          (hprem _ (by simp [RingZeroRuleTag.toRule]))
        have h13 := (realize_rSubTerm_eq_rZeroTerm_iff hA (Term.var 1) (Term.var 3) v).mp
          (hprem _ (by simp [RingZeroRuleTag.toRule]))
        refine (realize_rSubTerm_eq_rZeroTerm_iff hA _ _ v).mpr ?_
        rw [realize_rAddTerm, realize_rAddTerm, h02, h13]
      · have h02 := (realize_rSubTerm_eq_rZeroTerm_iff hA (Term.var 0) (Term.var 2) v).mp
          (hprem _ (by simp [RingZeroRuleTag.toRule]))
        have h13 := (realize_rSubTerm_eq_rZeroTerm_iff hA (Term.var 1) (Term.var 3) v).mp
          (hprem _ (by simp [RingZeroRuleTag.toRule]))
        refine (realize_rSubTerm_eq_rZeroTerm_iff hA _ _ v).mpr ?_
        rw [realize_rMulTerm, realize_rMulTerm, h02, h13]
      · have h01 := (realize_rSubTerm_eq_rZeroTerm_iff hA (Term.var 0) (Term.var 1) v).mp
          (hprem _ (by simp [RingZeroRuleTag.toRule]))
        refine (realize_rSubTerm_eq_rZeroTerm_iff hA _ _ v).mpr ?_
        rw [realize_rNegTerm, realize_rNegTerm, h01]
      · have h0 := hprem (Term.var 0) (by simp [RingZeroRuleTag.toRule])
        exact (realize_rSubTerm_eq_rZeroTerm_iff hA (Term.var 0) rZeroTerm v).mpr h0
      · exact (realize_rSubTerm_eq_rZeroTerm_iff hA (Term.var 0) rZeroTerm v).mp
          (hprem _ (by simp [RingZeroRuleTag.toRule]))
  · refine ⟨ringZeroCongruence Γ, ?_, ?_, ?_⟩
    · rw [ringClass_def, mem_modelsFinEquations_iff]
      intro eq₀ heq₀
      rw [satisfiesEquation_iff]; intro u
      choose w hw using fun i : Fin eq₀.1 ↦ (ringZeroCongruence Γ).quotMk_surjective (u i)
      let σ : ℕ → Language.ring.Term ℕ := fun k ↦
        if hk : k < eq₀.1 then w ⟨k, hk⟩ else rZeroTerm
      have hsub : ∀ s : Language.ring.Term (Fin eq₀.1),
          (s.relabel Fin.val).subst σ = s.subst w := fun s ↦ by
        rw [Term.subst_relabel]
        congr 1; funext i; simp only [Function.comp_apply, σ, i.2, ↓reduceDIte]
      have hax := HilbertPresentation.Derives.ax (H := ringZeroHilbert) (Γ := Γ)
        (Set.mem_insert_of_mem _ ⟨eq₀, heq₀, rfl⟩) σ
      rw [subst_rSubTerm, hsub eq₀.2.1, hsub eq₀.2.2] at hax
      have hq : (ringZeroCongruence Γ).quotMk (eq₀.2.1.subst w) =
          (ringZeroCongruence Γ).quotMk (eq₀.2.2.subst w) :=
        (ringZeroCongruence Γ).quotMk_eq_iff.mpr hax
      have hreal : ∀ s : Language.ring.Term (Fin eq₀.1),
          (ringZeroCongruence Γ).quotMk (s.subst w) = s.realize u := fun s ↦ by
        have hv : ∀ t : Language.ring.Term ℕ,
            t.realize ((ringZeroCongruence Γ).quotMk ∘ Term.var) =
              (ringZeroCongruence Γ).quotMk t := fun t ↦ by
          rw [HomClass.realize_term (ringZeroCongruence Γ).quotMk, Term.realize_var_id]
        rw [← hv (s.subst w), Term.realize_subst]
        congr 1; funext i; exact (hv (w i)).trans (hw i)
      rwa [hreal eq₀.2.1, hreal eq₀.2.2] at hq
    · intro ψ hψ e he
      rw [mem_ringDefiningEquations_apply_iff.mp he, ringZeroCongruence_apply]
      have hr := ringZeroHilbert_derives_rule Γ .toZero (fun _ ↦ ψ) fun δ hδ ↦ by
        rw [RingZeroRuleTag.toRule, Finset.mem_singleton] at hδ
        subst hδ; exact .hyp hψ
      simpa only [RingZeroRuleTag.toRule, subst_rSubTerm, subst_rZeroTerm, Term.subst] using hr
    · intro φ hφ
      refine (ringZeroHilbert.toDeductiveSystem_entails Γ φ).mpr ?_
      have hc : ringZeroHilbert.Derives Γ (rSubTerm φ rZeroTerm) :=
        (ringZeroCongruence_apply Γ φ rZeroTerm).mp
          (hφ (φ, rZeroTerm) (mem_ringDefiningEquations_apply_iff.mpr rfl))
      have hr := ringZeroHilbert_derives_rule Γ .fromZero (fun _ ↦ φ) fun δ hδ ↦ by
        rw [RingZeroRuleTag.toRule, Finset.mem_singleton] at hδ
        subst hδ; simpa only [subst_rSubTerm, subst_rZeroTerm, Term.subst] using hc
      simpa only [RingZeroRuleTag.toRule, Term.subst] using hr

/-- The variety `ringClass.{0}` is an equivalent algebraic semantics of `ringZeroLogic` via
`ringDefiningEquations` (`p ≈ 0`) and `ringEquivalenceFormulas` (`p + (-q)`). -/
theorem isEquivalentAlgebraicSemantics_ringZeroLogic :
    IsEquivalentAlgebraicSemantics ringZeroLogic ringClass.{0}
      ringDefiningEquations ringEquivalenceFormulas := by
  rw [isEquivalentAlgebraicSemantics_iff_pointwise]
  refine ⟨ringZeroLogic_isAlgebraicSemantics, fun A hA a b ↦ ?_⟩
  simp only [ringEquivalenceFormulas, ringDefiningEquations, List.mem_singleton, forall_eq]
  have hiff := realize_rSubTerm_eq_rZeroTerm_iff hA (Term.var (0 : Fin 2)) (Term.var (1 : Fin 2))
    ![a, b]
  have hz : (rZeroTerm : Language.ring.Term (Fin 1)).realize
      (fun _ ↦ (rSubTerm (Term.var 0) (Term.var 1)).realize ![a, b]) =
      (rZeroTerm : Language.ring.Term (Fin 2)).realize ![a, b] := by
    rw [realize_rZeroTerm, realize_rZeroTerm]
  change a = b ↔ (rSubTerm (Term.var 0) (Term.var 1)).realize ![a, b] =
    (rZeroTerm : Language.ring.Term (Fin 1)).realize
      (fun _ ↦ (rSubTerm (Term.var 0) (Term.var 1)).realize ![a, b])
  rw [hz, hiff]; rfl

/-- The `0`-assertional logic of associative unital rings `ringZeroLogic` is BP-algebraizable. -/
theorem isBPAlgebraizable_ringZeroLogic : IsBPAlgebraizable ringZeroLogic :=
  isEquivalentAlgebraicSemantics_ringZeroLogic.isBPAlgebraizable

/-- Non-degeneracy witness: the complete lattice `AxiomaticExtension ringZeroLogic` is nontrivial,
being dually order-isomorphic to `Subvariety ringClass.{0}`. -/
instance instNontrivialAxiomaticExtensionRingZeroLogic :
    Nontrivial (AxiomaticExtension ringZeroLogic) :=
  let iso := isEquivalentAlgebraicSemantics_ringZeroLogic.axiomaticExtensionOrderIsoSubvariety
    isEquationalVariety_ringClass
  let ⟨x, y, hxy⟩ := instNontrivialSubvarietyRingClass.{0}
  ⟨⟨iso.symm (OrderDual.toDual x), iso.symm (OrderDual.toDual y),
    fun h ↦ hxy (OrderDual.toDual.injective (iso.symm.injective h))⟩⟩

end RingZeroLogic

end FirstOrder.Language
