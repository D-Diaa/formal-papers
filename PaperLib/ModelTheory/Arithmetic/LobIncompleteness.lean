module

public import PaperLib.ModelTheory.Arithmetic.GodelIncompleteness
public import PaperLib.ModelTheory.Arithmetic.Sigma1Completeness

/-!
# HBL Derivability Condition 3, Löb's Theorem, and Gödel's Second Incompleteness Theorem

This module completes the arithmetized derivability and incompleteness hierarchy over
`FirstOrder.Arithmetic.peanoTheory` for general `ArithTheoryPresentation`s extending Peano
Arithmetic and for `peanoPresentation`:

1. **HBL Derivability Condition 3** (`ArithTheoryPresentation.models_provFormula_provFormula`,
   `models_peano_provFormula_provFormula`): internal $\Sigma_1$-completeness applied to the
   `IsOrderSigma1` sentence `substNumeral P.provFormula (encodeSentence σ)`.
2. **Formalized and External Löb's Theorem** (`ArithTheoryPresentation.models_provFormula_lob`,
   `ArithTheoryPresentation.models_of_models_provFormula_imp`,
   `models_peano_provFormula_lob`, `models_peanoTheory_of_models_provFormula_imp`): proved via the
   $\mathsf{PA}$-provable Gödel–Carnap Diagonal Lemma (`exists_pa_diagonal_fixedPoint`) and HBL
   Conditions 1–3.
3. **Gödel's Second Incompleteness Theorem and Independence of $\mathrm{Con}(\mathsf{PA})$**
   (`ArithTheoryPresentation.not_models_conSentence_of_consistent`,
   `ArithTheoryPresentation.not_models_conSentence_of_isSatisfiable`,
   `not_models_peano_conSentence`, `not_models_peano_not_conSentence`,
   `peanoTheory_isSemanticallyIndependent_conSentence`,
   `isSatisfiable_insert_conSentence_peanoTheory`,
   `isSatisfiable_insert_not_conSentence_peanoTheory`,
   `models_peano_conSentence_imp_conAdd_not_conSentence`).

## Main declarations

- `FirstOrder.Arithmetic.ArithTheoryPresentation.models_provFormula_provFormula`,
  `FirstOrder.Arithmetic.models_peano_provFormula_provFormula`: HBL Derivability Condition 3.
- `FirstOrder.Arithmetic.ArithTheoryPresentation.models_provFormula_lob`,
  `FirstOrder.Arithmetic.models_peano_provFormula_lob`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.models_of_models_provFormula_imp`,
  `FirstOrder.Arithmetic.models_peanoTheory_of_models_provFormula_imp`: formalized and external
  Löb's Theorem.
- `FirstOrder.Arithmetic.ArithTheoryPresentation.not_models_conSentence_of_consistent`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.not_models_conSentence_of_isSatisfiable`,
  `FirstOrder.Arithmetic.not_models_peano_conSentence`,
  `FirstOrder.Arithmetic.not_models_peano_not_conSentence`,
  `FirstOrder.Arithmetic.peanoTheory_isSemanticallyIndependent_conSentence`,
  `FirstOrder.Arithmetic.isSatisfiable_insert_conSentence_peanoTheory`,
  `FirstOrder.Arithmetic.isSatisfiable_insert_not_conSentence_peanoTheory`,
  `FirstOrder.Arithmetic.models_peano_conSentence_imp_conAdd_not_conSentence`:
  Gödel's Second Incompleteness Theorem, semantic independence of `peanoPresentation.conSentence`,
  satisfiability of `PA + Con(PA)` and `PA + ¬Con(PA)`, and formalized Second Incompleteness
  `PA ⊨ Con(PA) ⟹ Con(PA + ¬Con(PA))`.
-/

@[expose] public section

namespace FirstOrder.Arithmetic

open FirstOrder FirstOrder.Language
open PaperLib.FirstOrder.Language.Theory
  (IsSyntacticallyConsistent hilbertProves_iff_models
    isSyntacticallyConsistent_iff_isSatisfiable)

/-! ### 1. HBL Derivability Condition 3 -/

section HBL3

private lemma peanoPresentation_axiom_imp :
    peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ peanoPresentation.axiomFormula) :=
  peanoTheory_models_of_compat fun M _ _ _ _ ↦ by
    rw [ArithTheoryPresentation.realize_all1_M]; intro x
    rw [BoundedFormula.realize_imp, peanoPresentation_def]; exact id

/-- **HBL Derivability Condition 3**: if `peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula)`,
then for every arithmetic sentence `σ`,
`peanoTheory ⊨ᵇ Prov_P(⌈σ⌉) ⟹ Prov_P(⌈Prov_P(⌈σ⌉)⌉)`. -/
theorem ArithTheoryPresentation.models_provFormula_provFormula {P : ArithTheoryPresentation}
    (hPA : peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula))
    (σ : Language.arithmetic.Sentence) :
    peanoTheory ⊨ᵇ
      (substNumeral P.provFormula (encodeSentence σ) ⟹
        substNumeral P.provFormula
          (encodeSentence (substNumeral P.provFormula (encodeSentence σ)))) :=
  P.models_provFormula_of_isOrderSigma1 hPA
    (isOrderSigma1_substNumeral P.isOrderSigma1_provFormula (encodeSentence σ))

/-- **HBL Derivability Condition 3 for Peano Arithmetic**: for every arithmetic sentence `σ`,
`peanoTheory ⊨ᵇ Prov_PA(⌈σ⌉) ⟹ Prov_PA(⌈Prov_PA(⌈σ⌉)⌉)`. -/
theorem models_peano_provFormula_provFormula (σ : Language.arithmetic.Sentence) :
    peanoTheory ⊨ᵇ
      (substNumeral peanoPresentation.provFormula (encodeSentence σ) ⟹
        substNumeral peanoPresentation.provFormula
          (encodeSentence (substNumeral peanoPresentation.provFormula (encodeSentence σ)))) :=
  peanoPresentation.models_provFormula_provFormula peanoPresentation_axiom_imp σ

end HBL3

/-! ### 2. Formalized and External Löb's Theorem -/

section Lob

private lemma models_mono {T₁ T₂ : Language.arithmetic.Theory} (hsub : T₁ ⊆ T₂)
    {σ : Language.arithmetic.Sentence} (h : T₁ ⊨ᵇ σ) : T₂ ⊨ᵇ σ :=
  Theory.models_sentence_iff.mpr fun M ↦ by
    have : ↑M ⊨ T₁ := (Theory.model_iff T₁).mpr fun τ hτ ↦
      Theory.realize_sentence_of_mem T₂ (hsub hτ)
    exact h.realize_sentence M

private lemma realize_provFormula_mp_sentence {P : ArithTheoryPresentation}
    {M : Type*} [Language.arithmetic.Structure M] [Nonempty M] [M ⊨ peanoTheory]
    {σ τ : Language.arithmetic.Sentence}
    (h1 : M ⊨ substNumeral P.provFormula (encodeSentence (σ ⟹ τ)))
    (h2 : M ⊨ substNumeral P.provFormula (encodeSentence σ)) :
    M ⊨ substNumeral P.provFormula (encodeSentence τ) := by
  have hmp := (P.models_provFormula_mp (σ := σ) (τ := τ)).realize_sentence M
  rw [Sentence.realize_imp, Sentence.realize_imp] at hmp
  exact hmp h1 h2

/-- **Formalized Löb's Theorem**: for any arithmetical theory presentation `P` with
`peanoTheory ⊆ P.theory` and `peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula)`, and every
sentence `σ`,
`peanoTheory ⊨ᵇ Prov_P(⌈Prov_P(⌈σ⌉) ⟹ σ⌉) ⟹ Prov_P(⌈σ⌉)`. -/
theorem ArithTheoryPresentation.models_provFormula_lob {P : ArithTheoryPresentation}
    (hsub : peanoTheory ⊆ P.theory)
    (hPA : peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula))
    (σ : Language.arithmetic.Sentence) :
    peanoTheory ⊨ᵇ
      (substNumeral P.provFormula
        (encodeSentence (substNumeral P.provFormula (encodeSentence σ) ⟹ σ)) ⟹
        substNumeral P.provFormula (encodeSentence σ)) := by
  -- Diagonalize `ψ(x) := P.provFormula(x) ⟹ σ` via the PA-provable Diagonal Lemma.
  let ψ : Language.arithmetic.BoundedFormula Empty 1 :=
    P.provFormula ⟹ σ.substBound Fin.elim0
  obtain ⟨θ, hdiag⟩ := exists_pa_diagonal_fixedPoint ψ
  let pθ : Language.arithmetic.Sentence := substNumeral P.provFormula (encodeSentence θ)
  let pσ : Language.arithmetic.Sentence := substNumeral P.provFormula (encodeSentence σ)
  -- Check that `substNumeral ψ c` is semantically equivalent in PA to `Prov_P(c) ⟹ σ`.
  have hdiag' : peanoTheory ⊨ᵇ (θ ⇔ (pθ ⟹ σ)) :=
    peanoTheory_models_of_compat fun M _ _ _ _ ↦ by
      have hd := hdiag.realize_sentence M
      rw [Sentence.realize_iff] at hd ⊢
      refine hd.trans ?_
      rw [realize_substNumeral_iff, Sentence.realize_imp, realize_substNumeral_iff]
      simp only [ψ, BoundedFormula.realize_imp, BoundedFormula.realize_substBound]
      refine imp_congr Iff.rfl ?_
      have h0 : (fun i : Fin 0 ↦ (Fin.elim0 i : Language.arithmetic.Term _).realize
          (Sum.elim Empty.elim ![(encodeSentence θ : M)])) = ![] :=
        funext fun i ↦ Fin.elim0 i
      rw [h0]
      exact ⟨fun h ↦ (realize_alls_iff (M := M) σ).mpr fun xs ↦ by
          have hxs : xs = ![] := funext fun i ↦ Fin.elim0 i
          exact hxs ▸ h,
        fun h ↦ (realize_alls_iff (M := M) σ).mp h ![]⟩
  -- Step 1: `P.theory ⊨ᵇ θ ⟹ (pθ ⟹ σ)`, hence `PA ⊨ᵇ Prov_P(⌈θ ⟹ (pθ ⟹ σ)⌉)`.
  have h1_P : P.theory ⊨ᵇ (θ ⟹ (pθ ⟹ σ)) :=
    models_mono hsub <| Theory.models_sentence_iff.mpr fun M ↦ by
      have hd := hdiag'.realize_sentence M
      rw [Sentence.realize_iff] at hd
      rw [Sentence.realize_imp]; exact hd.mp
  have h1_prov : peanoTheory ⊨ᵇ substNumeral P.provFormula (encodeSentence (θ ⟹ (pθ ⟹ σ))) :=
    P.models_provFormula_of_models h1_P
  -- Step 2: Propositional helper `(pθ ⟹ pσ) ⟹ ((pσ ⟹ σ) ⟹ (pθ ⟹ σ))` is valid in `P.theory`.
  have hprop_P : P.theory ⊨ᵇ ((pθ ⟹ pσ) ⟹ ((pσ ⟹ σ) ⟹ (pθ ⟹ σ))) :=
    Theory.models_sentence_iff.mpr fun M ↦ by
      simp only [Sentence.realize_imp]
      exact fun h12 h23 h1 ↦ h23 (h12 h1)
  have hprop_prov : peanoTheory ⊨ᵇ
      substNumeral P.provFormula (encodeSentence ((pθ ⟹ pσ) ⟹ ((pσ ⟹ σ) ⟹ (pθ ⟹ σ)))) :=
    P.models_provFormula_of_models hprop_P
  -- Step 3: `(pθ ⟹ σ) ⟹ θ` is in `P.theory`, hence `PA ⊨ᵇ Prov_P(⌈(pθ ⟹ σ) ⟹ θ⌉)`.
  have h2_P : P.theory ⊨ᵇ ((pθ ⟹ σ) ⟹ θ) :=
    models_mono hsub <| Theory.models_sentence_iff.mpr fun M ↦ by
      have hd := hdiag'.realize_sentence M
      rw [Sentence.realize_iff] at hd
      rw [Sentence.realize_imp]; exact hd.mpr
  have h2_prov : peanoTheory ⊨ᵇ substNumeral P.provFormula (encodeSentence ((pθ ⟹ σ) ⟹ θ)) :=
    P.models_provFormula_of_models h2_P
  -- Step 4: Show `PA ⊨ᵇ pθ ⟹ pσ`, hence `P.theory ⊨ᵇ pθ ⟹ pσ`, hence `PA ⊨ᵇ Prov_P(⌈pθ ⟹ pσ⌉)`.
  have hpθ_imp_pσ : peanoTheory ⊨ᵇ (pθ ⟹ pσ) :=
    Theory.models_sentence_iff.mpr fun M ↦ by
      rw [Sentence.realize_imp]; intro hpθ_M
      -- By HBL 3, `M ⊨ Prov_P(⌈pθ⌉)`.
      have hppθ_M : ↑M ⊨ substNumeral P.provFormula (encodeSentence pθ) := by
        have h3 := (P.models_provFormula_provFormula hPA θ).realize_sentence M
        rw [Sentence.realize_imp] at h3
        exact h3 hpθ_M
      -- By HBL 2 on `θ ⟹ (pθ ⟹ σ)` and `hpθ_M`, get `M ⊨ Prov_P(⌈pθ ⟹ σ⌉)`.
      have hp_pθ_σ : ↑M ⊨ substNumeral P.provFormula (encodeSentence (pθ ⟹ σ)) :=
        realize_provFormula_mp_sentence (h1_prov.realize_sentence M) hpθ_M
      -- By HBL 2 with `hppθ_M`, get `M ⊨ pσ`.
      exact realize_provFormula_mp_sentence hp_pθ_σ hppθ_M
  have hprov_pθ_pσ : peanoTheory ⊨ᵇ substNumeral P.provFormula (encodeSentence (pθ ⟹ pσ)) :=
    P.models_provFormula_of_models (models_mono hsub hpθ_imp_pσ)
  -- Step 5: Assemble inside any model `M ⊨ peanoTheory`.
  refine Theory.models_sentence_iff.mpr fun M ↦ ?_
  rw [Sentence.realize_imp]; intro hlob_hyp
  -- Combine `hprop_prov` and `hprov_pθ_pσ` via HBL 2, then apply to `hlob_hyp`.
  have hmid1 := realize_provFormula_mp_sentence (hprop_prov.realize_sentence M)
    (hprov_pθ_pσ.realize_sentence M)
  have hprov_pθ_σ : ↑M ⊨ substNumeral P.provFormula (encodeSentence (pθ ⟹ σ)) :=
    realize_provFormula_mp_sentence hmid1 hlob_hyp
  -- Combine with `h2_prov` (`Prov_P(⌈(pθ ⟹ σ) ⟹ θ⌉)`) to get `M ⊨ pθ`.
  have hpθ_M : ↑M ⊨ pθ :=
    realize_provFormula_mp_sentence (h2_prov.realize_sentence M) hprov_pθ_σ
  -- Finally apply `hpθ_imp_pσ`.
  have hfin := hpθ_imp_pσ.realize_sentence M
  rw [Sentence.realize_imp] at hfin
  exact hfin hpθ_M

/-- **Formalized Löb's Theorem for Peano Arithmetic**: for every sentence `σ`,
`peanoTheory ⊨ᵇ Prov_PA(⌈Prov_PA(⌈σ⌉) ⟹ σ⌉) ⟹ Prov_PA(⌈σ⌉)`. -/
theorem models_peano_provFormula_lob (σ : Language.arithmetic.Sentence) :
    peanoTheory ⊨ᵇ
      (substNumeral peanoPresentation.provFormula
        (encodeSentence (substNumeral peanoPresentation.provFormula (encodeSentence σ) ⟹ σ)) ⟹
        substNumeral peanoPresentation.provFormula (encodeSentence σ)) :=
  peanoPresentation.models_provFormula_lob (by rw [peanoPresentation_def])
    peanoPresentation_axiom_imp σ

/-- **Löb's Theorem (external form)**: for any arithmetical theory presentation `P` with
`peanoTheory ⊆ P.theory` and `peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula)`, if
`P.theory ⊨ᵇ Prov_P(⌈σ⌉) ⟹ σ`, then `P.theory ⊨ᵇ σ`. -/
theorem ArithTheoryPresentation.models_of_models_provFormula_imp {P : ArithTheoryPresentation}
    (hsub : peanoTheory ⊆ P.theory)
    (hPA : peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula))
    {σ : Language.arithmetic.Sentence}
    (h : P.theory ⊨ᵇ (substNumeral P.provFormula (encodeSentence σ) ⟹ σ)) :
    P.theory ⊨ᵇ σ := by
  have hprov_imp : peanoTheory ⊨ᵇ
      substNumeral P.provFormula
        (encodeSentence (substNumeral P.provFormula (encodeSentence σ) ⟹ σ)) :=
    P.models_provFormula_of_models h
  have hpσ_PA : peanoTheory ⊨ᵇ substNumeral P.provFormula (encodeSentence σ) :=
    Theory.models_sentence_iff.mpr fun M ↦ by
      have hlob := (P.models_provFormula_lob hsub hPA σ).realize_sentence M
      rw [Sentence.realize_imp] at hlob
      exact hlob (hprov_imp.realize_sentence M)
  have hpσ_P : P.theory ⊨ᵇ substNumeral P.provFormula (encodeSentence σ) :=
    models_mono hsub hpσ_PA
  exact Theory.models_sentence_iff.mpr fun M ↦ by
    have himp := h.realize_sentence M
    rw [Sentence.realize_imp] at himp
    exact himp (hpσ_P.realize_sentence M)

/-- **Löb's Theorem for Peano Arithmetic**: if
`peanoTheory ⊨ᵇ Prov_PA(⌈σ⌉) ⟹ σ`, then `peanoTheory ⊨ᵇ σ`. -/
theorem models_peanoTheory_of_models_provFormula_imp {σ : Language.arithmetic.Sentence}
    (h : peanoTheory ⊨ᵇ (substNumeral peanoPresentation.provFormula (encodeSentence σ) ⟹ σ)) :
    peanoTheory ⊨ᵇ σ :=
  peanoPresentation.models_of_models_provFormula_imp (by rw [peanoPresentation_def])
    peanoPresentation_axiom_imp (by simpa [peanoPresentation_def] using h)

end Lob

/-! ### 3. Gödel's Second Incompleteness Theorem and Independence of `Con(PA)` -/

section SecondIncompleteness

/-- **Gödel's Second Incompleteness Theorem (syntactic-consistency form)**: if `P` extends
`peanoTheory` (`peanoTheory ⊆ P.theory`, `peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula)`)
and `IsSyntacticallyConsistent P.theory`, then `¬ (P.theory ⊨ᵇ P.conSentence)`. -/
theorem ArithTheoryPresentation.not_models_conSentence_of_consistent {P : ArithTheoryPresentation}
    (hsub : peanoTheory ⊆ P.theory)
    (hPA : peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula))
    (hcons : IsSyntacticallyConsistent P.theory) :
    ¬ (P.theory ⊨ᵇ P.conSentence) := fun hcon ↦ by
  have himp_bot : P.theory ⊨ᵇ (substNumeral P.provFormula (encodeSentence ⊥) ⟹ ⊥) :=
    Theory.models_sentence_iff.mpr fun M ↦ by
      have hc := hcon.realize_sentence M
      rw [P.conSentence_def, botCode_eq_encodeSentence_bot, Sentence.realize_not] at hc
      rw [Sentence.realize_imp]
      exact fun hp ↦ False.elim (hc hp)
  have hbot : P.theory ⊨ᵇ (⊥ : Language.arithmetic.Sentence) :=
    P.models_of_models_provFormula_imp hsub hPA himp_bot
  exact hcons ((hilbertProves_iff_models (T := P.theory) (σ := ⊥)).mpr hbot)

/-- **Gödel's Second Incompleteness Theorem (satisfiability form)**: if `P` extends `peanoTheory`
and `P.theory.IsSatisfiable`, then `¬ (P.theory ⊨ᵇ P.conSentence)`. -/
theorem ArithTheoryPresentation.not_models_conSentence_of_isSatisfiable
    {P : ArithTheoryPresentation}
    (hsub : peanoTheory ⊆ P.theory)
    (hPA : peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula))
    (hsat : P.theory.IsSatisfiable) :
    ¬ (P.theory ⊨ᵇ P.conSentence) :=
  P.not_models_conSentence_of_consistent hsub hPA
    (isSyntacticallyConsistent_iff_isSatisfiable.mpr hsat)

/-- **Gödel's Second Incompleteness Theorem for Peano Arithmetic**: Peano Arithmetic does not
entail its own consistency sentence `peanoPresentation.conSentence`. -/
theorem not_models_peano_conSentence :
    ¬ (peanoTheory ⊨ᵇ peanoPresentation.conSentence) := by
  have h := peanoPresentation.not_models_conSentence_of_consistent
    (by rw [peanoPresentation_def]) peanoPresentation_axiom_imp
    (by simpa [peanoPresentation_def] using peanoTheory_isSyntacticallyConsistent)
  simpa [peanoPresentation_def] using h

/-- Peano Arithmetic does not entail the negation `∼peanoPresentation.conSentence` (by soundness in
the standard model `ℕ`). -/
theorem not_models_peano_not_conSentence :
    ¬ (peanoTheory ⊨ᵇ ∼peanoPresentation.conSentence) := fun href ↦ by
  have hnat_con : ℕ ⊨ peanoPresentation.conSentence :=
    (peanoPresentation.realize_conSentence_iff).mpr
      (by simpa [peanoPresentation_def] using peanoTheory_isSyntacticallyConsistent)
  have hnat_not : ℕ ⊨ ∼peanoPresentation.conSentence := href.realize_sentence ℕ
  rw [Sentence.realize_not] at hnat_not
  exact hnat_not hnat_con

/-- **Semantic Independence of $\mathrm{Con}(\mathsf{PA})$**: `peanoPresentation.conSentence` is
semantically independent of `peanoTheory`. -/
theorem peanoTheory_isSemanticallyIndependent_conSentence :
    peanoTheory.IsSemanticallyIndependent peanoPresentation.conSentence :=
  ⟨not_models_peano_conSentence, not_models_peano_not_conSentence⟩

/-- The theory `PA + Con(PA)` (`insert peanoPresentation.conSentence peanoTheory`) is
satisfiable. -/
theorem isSatisfiable_insert_conSentence_peanoTheory :
    (insert peanoPresentation.conSentence peanoTheory).IsSatisfiable :=
  (Theory.isSemanticallyIndependent_iff_satisfiable_extensions.mp
    peanoTheory_isSemanticallyIndependent_conSentence).1

/-- The ω-inconsistent theory `PA + ¬Con(PA)`
(`insert (∼peanoPresentation.conSentence) peanoTheory`) is satisfiable. -/
theorem isSatisfiable_insert_not_conSentence_peanoTheory :
    (insert (∼peanoPresentation.conSentence) peanoTheory).IsSatisfiable :=
  (Theory.isSemanticallyIndependent_iff_satisfiable_extensions.mp
    peanoTheory_isSemanticallyIndependent_conSentence).2

/-- **Formalized Second Incompleteness in $\mathsf{PA}$**: Peano Arithmetic proves that its own
consistency implies the consistency of `PA + ¬Con(PA)`:
`peanoTheory ⊨ᵇ Con(PA) ⟹ Con(PA + ∼Con(PA))`. -/
theorem models_peano_conSentence_imp_conAdd_not_conSentence :
    peanoTheory ⊨ᵇ
      (peanoPresentation.conSentence ⟹
        peanoPresentation.conAddSentence (∼peanoPresentation.conSentence)) := by
  -- Inside PA:
  -- 1. `Con(PA + ∼Con(PA)) ⇔ ∼Prov_PA(⌈∼∼Con(PA)⌉)` via
  --    `models_conAddSentence_iff_not_provFormula_not`.
  -- 2. `PA ⊨ᵇ ∼∼Con(PA) ⟹ (Prov_PA(⌈⊥⌉) ⟹ ⊥)` in pure logic, so by HBL 1 + HBL 2,
  --    `Prov_PA(⌈∼∼Con(PA)⌉)` implies `Prov_PA(⌈Prov_PA(⌈⊥⌉) ⟹ ⊥⌉)`.
  -- 3. By Formalized Löb (`models_peano_provFormula_lob ⊥`), `Prov_PA(⌈Prov_PA(⌈⊥⌉) ⟹ ⊥⌉)`
  --    implies `Prov_PA(⌈⊥⌉)`, contradicting `Con(PA)`.
  have hclass : peanoPresentation.theory ⊨ᵇ
      (∼∼peanoPresentation.conSentence ⟹
        (substNumeral peanoPresentation.provFormula (encodeSentence ⊥) ⟹ ⊥)) :=
    Theory.models_sentence_iff.mpr fun M ↦ by
      simp only [peanoPresentation.conSentence_def, botCode_eq_encodeSentence_bot,
        Sentence.realize_imp, Sentence.realize_not, Classical.not_not]
      exact fun hcon hp ↦ False.elim (hcon hp)
  have hprov_class := peanoPresentation.models_provFormula_of_models hclass
  refine Theory.models_sentence_iff.mpr fun M ↦ ?_
  rw [Sentence.realize_imp]; intro hconM
  have hiff := (peanoPresentation.models_conAddSentence_iff_not_provFormula_not
    (∼peanoPresentation.conSentence)).realize_sentence M
  rw [Sentence.realize_iff, Sentence.realize_not] at hiff
  refine hiff.mpr fun hprov_nn ↦ ?_
  have hprov_imp_bot :=
    realize_provFormula_mp_sentence (hprov_class.realize_sentence M) hprov_nn
  have hlob := (models_peano_provFormula_lob ⊥).realize_sentence M
  rw [Sentence.realize_imp] at hlob
  have hprov_bot : ↑M ⊨ substNumeral peanoPresentation.provFormula (encodeSentence ⊥) :=
    hlob hprov_imp_bot
  rw [peanoPresentation.conSentence_def, botCode_eq_encodeSentence_bot,
    Sentence.realize_not] at hconM
  exact hconM hprov_bot

end SecondIncompleteness

end FirstOrder.Arithmetic
