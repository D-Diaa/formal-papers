module

public import PaperLib.ModelTheory.SequentialTheory.CraigMorleyization
public import PaperLib.ModelTheory.SequentialTheory.Hierarchy
public import PaperLib.ModelTheory.SequentialTheory.Sequential

/-!
# Sequentiality and Infinite-Signature Counterexamples via First-Order Morleyization

This module bridges first-order Morleyization (`FirstOrder.Language.foMorleyTheory`) with Pudlák
sequentiality (`FirstOrder.Language.Theory.IsSequential`) and the quantifier-alternation depth
hierarchy (`FirstOrder.Language.BoundedFormula.IsSigmaStar`), showing that the finite-signature
hypothesis for the incompleteness of bounded-complexity sequential theories cannot be dropped.

Specifically, first-order Morleyization preserves sequentiality and completeness while reducing the
axioms to `Π₂` (hence `Σ₃*`) sentences over an infinite-relation signature. Applying this to true
arithmetic `Language.arithmetic.completeTheory ℕ` yields a complete, satisfiable (on the
`[Nontrivial]` structure `foMorleyExpansion Language.arithmetic ℕ`), sequential theory
`foMorleyTheory (Language.arithmetic.completeTheory ℕ)` over the infinite-signature language
`Language.arithmetic.foMorleyize` that is axiomatized by `IsSigmaStar 3` (in fact `IsPi 2`)
sentences, together with a sharpness witness showing that `IsSigmaStar 2` does not suffice.

## Main declarations

- `FirstOrder.Language.Theory.IsSequentialVia.foMorleyTheory`,
  `FirstOrder.Language.Theory.IsSequential.foMorleyTheory`: Morleyization preserves Pudlák
  sequentiality.
- `FirstOrder.Language.BoundedFormula.IsPi.isSigmaStar_succ`,
  `FirstOrder.Language.isSigmaStar_three_of_mem_foMorleyTheory`: every `Πₘ` formula is `Σ*_{m + 1}`,
  so every sentence in `foMorleyTheory T` satisfies `IsSigmaStar 3`.
- `FirstOrder.Language.infinite_relations_foMorleyize`: `L.foMorleyize` always has infinitely many
  relation symbols.
- `FirstOrder.Language.isSequential_completeTheory_arithmetic_nat`,
  `FirstOrder.Language.isSequential_foMorleyTheory_completeTheory_nat`,
  `FirstOrder.Language.exists_complete_isSequential_bounded_of_infinite_language`,
  `FirstOrder.Language.exists_mem_morleyizationAxioms_not_isSigmaStar_two`,
  `FirstOrder.Language.not_isSequential_foMorleyTheory_completeTheory_fin_two`:
  infinite-signature counterexample witness, sharpness of the `Σ₃*` complexity bound, and
  negative witness for Morleyization sequentiality.
-/

@[expose] public section

universe u v

namespace FirstOrder.Language

open FirstOrder

/-! ### 1. Quantifier-Alternation Depth of `Πₘ` Formulas and `foMorleyTheory` -/

namespace BoundedFormula

/-- Every syntactic prenex `Πₘ` formula belongs to `Σ*_{m + 1}` (`BoundedFormula.IsSigmaStar`). -/
theorem IsPi.isSigmaStar_succ {L : Language} {α : Type*} {k m : ℕ}
    {φ : L.BoundedFormula α k} (h : IsPi m φ) : φ.IsSigmaStar (m + 1) :=
  h.isPiStar.isSigmaStar_succ

end BoundedFormula

/-- Every sentence in `foMorleyTheory T` belongs to `Σ₃*` (`BoundedFormula.IsSigmaStar 3`). -/
theorem isSigmaStar_three_of_mem_foMorleyTheory {L : Language.{u, v}} (T : L.Theory) :
    ∀ ψ ∈ foMorleyTheory T, ψ.IsSigmaStar 3 :=
  fun ψ hψ ↦ (isPi_two_of_mem_foMorleyTheory T ψ hψ).isSigmaStar_succ

/-! ### 2. Infinite Relation Signature of `L.foMorleyize` -/

private lemma not_iterate_injective_rel {L : Language.{u, v}} :
    Function.Injective
      (fun n : ℕ ↦ (BoundedFormula.not^[n] (⊥ : L.BoundedFormula Empty 0))) := by
  intro m n h
  induction m generalizing n with
  | zero => cases n with
    | zero => rfl
    | succ _ => simp [Function.iterate_succ_apply', BoundedFormula.not] at h
  | succ m ih => cases n with
    | zero => simp [Function.iterate_succ_apply', BoundedFormula.not] at h
    | succ k =>
      simp only [Function.iterate_succ_apply', BoundedFormula.not, BoundedFormula.imp.injEq,
        and_true] at h
      exact congrArg Nat.succ (ih h)

/-- The Morleyized language `L.foMorleyize` always has infinitely many relation symbols. -/
theorem infinite_relations_foMorleyize (L : Language.{u, v}) :
    Infinite (Σ k, L.foMorleyize.Relations k) := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ ⟨0, foMorleyRel (BoundedFormula.not^[n] (⊥ : L.BoundedFormula Empty 0))⟩)
    fun m n h ↦ not_iterate_injective_rel
      (Sum.inr_injective (eq_of_heq (Sigma.mk.inj_iff.mp h).2))

/-! ### 3. Preservation of Sequentiality under First-Order Morleyization -/

namespace Theory

/-- If `T` is sequential via `(I, β)`, then `foMorleyTheory T` is sequential via the pushforward
interpretation and formula along `lhomFoMorleyize L`. -/
theorem IsSequentialVia.foMorleyTheory {L : Language.{u, v}} {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (h : T.IsSequentialVia I β) :
    (Language.foMorleyTheory T).IsSequentialVia
      (I.onLHom (lhomFoMorleyize L)) ((lhomFoMorleyize L).onBoundedFormula β) := by
  refine (h.onLHom (lhomFoMorleyize L)).of_entails fun τ hτ ↦ ?_
  obtain ⟨σ, hσ, rfl⟩ := (LHom.mem_onTheory).mp hτ
  exact (models_foMorleyTheory_onSentence_iff T σ).mpr (models_sentence_of_mem hσ)

/-- If `T` is sequential, then its first-order Morleyization `foMorleyTheory T` is sequential. -/
theorem IsSequential.foMorleyTheory {L : Language.{u, v}} {T : L.Theory} (h : T.IsSequential) :
    (Language.foMorleyTheory T).IsSequential :=
  let ⟨I, β, hI⟩ := h
  ⟨I.onLHom (lhomFoMorleyize L), (lhomFoMorleyize L).onBoundedFormula β, hI.foMorleyTheory⟩

end Theory

/-! ### 4. Infinite-Language Counterexample Witness and Sharpness -/

/-- True arithmetic `Language.arithmetic.completeTheory ℕ` is sequential, as it extends
`FirstOrder.Arithmetic.peanoTheory`. -/
theorem isSequential_completeTheory_arithmetic_nat :
    (Language.arithmetic.completeTheory ℕ).IsSequential :=
  FirstOrder.Arithmetic.peanoTheory_isSequential.mono
    (Theory.model_iff_subset_completeTheory.mp inferInstance)

/-- `foMorleyTheory (Language.arithmetic.completeTheory ℕ)` is sequential. -/
theorem isSequential_foMorleyTheory_completeTheory_nat :
    (foMorleyTheory (Language.arithmetic.completeTheory ℕ)).IsSequential :=
  isSequential_completeTheory_arithmetic_nat.foMorleyTheory

/-- **Infinite-Signature Witness**: dropping the finite-signature hypothesis allows complete
bounded-complexity sequential theories. Over the infinite-signature language
`Language.arithmetic.foMorleyize`, the theory
`foMorleyTheory (Language.arithmetic.completeTheory ℕ)` is satisfiable on the `[Nontrivial]`
structure `foMorleyExpansion Language.arithmetic ℕ`, complete, sequential, and axiomatized by
`IsSigmaStar 3` (in fact `IsPi 2`) sentences. -/
theorem exists_complete_isSequential_bounded_of_infinite_language :
    ∃ (L : Language.{0, 0}) (T : L.Theory) (M : Type) (_ : Nontrivial M)
      (_ : L.Structure M),
      Infinite L.Symbols ∧ Infinite (Σ k, L.Relations k) ∧
      M ⊨ T ∧ T.IsComplete ∧ T.IsSequential ∧
      (∀ ψ ∈ T, ψ.IsSigmaStar 3 ∧ ψ.IsPi 2) := by
  refine ⟨Language.arithmetic.foMorleyize,
    foMorleyTheory (Language.arithmetic.completeTheory ℕ),
    ℕ, inferInstance, foMorleyExpansion Language.arithmetic ℕ,
    infinite_symbols_foMorleyize Language.arithmetic,
    infinite_relations_foMorleyize Language.arithmetic, ?_, ?_,
    isSequential_foMorleyTheory_completeTheory_nat, fun ψ hψ ↦
      ⟨isSigmaStar_three_of_mem_foMorleyTheory _ ψ hψ,
        isPi_two_of_mem_foMorleyTheory _ ψ hψ⟩⟩
  · exact foMorleyExpansion_models_foMorleyTheory inferInstance
  · exact isComplete_foMorleyTheory_of_isComplete
      (Language.completeTheory.isComplete Language.arithmetic ℕ)

/-- Sharpness of the `Σ₃*` bound for Morleyization: `morleyizationAxioms L` (and hence
`foMorleyTheory T`) contains a sentence of exact `sigmaStarDepth` `3`, so `IsSigmaStar 2` does not
hold uniformly across all Morleyization axioms. -/
theorem exists_mem_morleyizationAxioms_not_isSigmaStar_two (L : Language.{u, v}) :
    ∃ σ ∈ morleyizationAxioms L, ¬ σ.IsSigmaStar 2 := by
  refine ⟨_, mem_morleyizationAxioms_iff.2
    (IsMorleyizationAxiom.all₂ (⊥ : L.BoundedFormula Empty 2)), fun hsig ↦ ?_⟩
  change BoundedFormula.IsSigmaStar 2 (∀' (∃' _)) at hsig
  simp only [BoundedFormula.isSigmaStar_iff, BoundedFormula.sigmaStarDepth_all,
    BoundedFormula.piStarDepth_ex, BoundedFormula.sigmaStarDepth_imp] at hsig
  omega

/-- Negative `[Nontrivial]` witness for sequentiality after Morleyization:
`foMorleyTheory (Language.empty.completeTheory (Fin 2))` is complete and `Σ₃*`-axiomatized, yet
not sequential, since `foMorleyExpansion Language.empty (Fin 2)` is a finite model. -/
theorem not_isSequential_foMorleyTheory_completeTheory_fin_two :
    ¬ (foMorleyTheory (@Language.completeTheory Language.empty (Fin 2)
      Language.emptyStructure)).IsSequential := by
  let instEmpty : Language.empty.Structure (Fin 2) := Language.emptyStructure
  let instMorley : Language.empty.foMorleyize.Structure (Fin 2) :=
    foMorleyExpansion Language.empty (Fin 2)
  have hMod : (Fin 2) ⊨ foMorleyTheory (@Language.completeTheory Language.empty (Fin 2)
      Language.emptyStructure) :=
    foMorleyExpansion_models_foMorleyTheory inferInstance
  rintro hSeq
  obtain ⟨I, hI⟩ := hSeq.interprets_theoryR
  have hV := hI.validIn_of_models (Fin 2)
  let Q := I.InterpretedQuotient (Fin 2) hV.equivalence
  let instArith : Language.arithmetic.Structure Q := hV.quotientStructure
  have hQ : Q ⊨ FirstOrder.Arithmetic.theoryR := hI.models_quotient (Fin 2)
  have hFin : Finite Q := Finite.of_surjective (I.quotientMk hV.equivalence) Quotient.mk_surjective
  have hInf : Infinite Q :=
    Infinite.of_injective _ (FirstOrder.Arithmetic.evalNumeral_injective (M := Q))
  exact not_finite Q

end FirstOrder.Language
