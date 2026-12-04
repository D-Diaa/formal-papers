module

public import PaperLib.Computability.TuringDegree.ArithmeticalInseparability
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import PaperLib.ModelTheory.Decidability.ProofSystem
public import PaperLib.ModelTheory.SequentialTheory.TheoryR
public import PaperLib.ModelTheory.Arithmetic.RobinsonSemiring
public import PaperLib.ModelTheory.Interpretation.InterpretationComposition

import PaperLib.ModelTheory.Decidability.EffectiveProof
import PaperLib.ModelTheory.SequentialTheory.TarskiRosser
import PaperLib.Computability.Primrec.NormalForm
import TauCeti.Computability.RE

/-!
# Smullyan's Recursive Inseparability Theorem and Theory Interpretability

This module develops refutation Gödel codes `Theory.refutationCodes` for first-order theories over
computable languages, establishes transitivity of syntactic theory interpretability
`Theory.InterpretsVia` and `Theory.Interprets`, proves Smullyan's recursive inseparability theorem
for satisfiable theories interpreting `FirstOrder.Arithmetic.theoryR` (with corollaries for
$\Delta^0_1$-inseparability, `robinsonQ`, `paMinusTheory`, subtheories, and language
homomorphisms), proves the decidability converse, and records concrete examples of decidable
and computably inseparable theories.

## Main declarations

- `FirstOrder.Language.Theory.refutationCodes`, `refutationCodes_def`, `refutationCodes_iff`,
  `refutationCodes_encodeSentence_iff`, `refutationCodes_iff_consequenceCodes_negCode`,
  `consequenceCodes_congr`, `refutationCodes_congr`, `consequenceCodes_iff_provable`,
  `refutationCodes_iff_provable`, `disjoint_consequenceCodes_refutationCodes_of_isSatisfiable`,
  `isRE_refutationCodes_of_isRE`, `isSigma_one_consequenceCodes_of_isRE`,
  `isSigma_one_refutationCodes_of_isRE`: refutation Gödel codes, proof-theoretic bridges,
  satisfiable disjointness, and $\Sigma^0_1$/RE classification.
- `FirstOrder.Language.Theory.InterpretsVia.comp`, `FirstOrder.Language.Theory.Interprets.trans`,
  `FirstOrder.Language.Theory.Interprets.of_interprets_robinsonQ`,
  `FirstOrder.Language.Theory.Interprets.of_interprets_paMinusTheory`:
  transitivity of syntactic theory interpretability and reductions to `theoryR`.
- `FirstOrder.Language.Theory.`
  `computablyInseparable_consequenceCodes_refutationCodes_of_interpretsVia_theoryR`,
  `computablyInseparable_consequenceCodes_refutationCodes`,
  `isDeltaInseparable_consequenceCodes_refutationCodes`,
  `computablyInseparable_consequenceCodes_refutationCodes_of_interprets_robinsonQ`,
  `computablyInseparable_consequenceCodes_refutationCodes_of_interprets_paMinusTheory`,
  `computablyInseparable_consequenceCodes_refutationCodes_of_theoryR_subset`,
  `computablyInseparable_consequenceCodes_refutationCodes_of_robinsonQ_subset`,
  `computablyInseparable_consequenceCodes_refutationCodes_of_paMinusTheory_subset`,
  `computablyInseparable_consequenceCodes_refutationCodes_of_onLHom_theoryR_subset`,
  `FirstOrder.Arithmetic.theoryR_computablyInseparable`,
  `FirstOrder.Arithmetic.robinsonQ_computablyInseparable`,
  `FirstOrder.Arithmetic.paMinusTheory_computablyInseparable`:
  Smullyan's recursive inseparability theorem and arithmetic specializations.
- `FirstOrder.Language.Theory.IsDecidable.computablePred_consequenceCodes`,
  `IsDecidable.computablePred_refutationCodes`,
  `IsDecidable.not_computablyInseparable_consequenceCodes_refutationCodes`,
  `IsDecidable.not_isDeltaInseparable_consequenceCodes_refutationCodes`,
  `FirstOrder.Arithmetic.exists_isRE_computablyInseparable_theories`,
  `FirstOrder.Language.Theory.not_computablyInseparable_completeTheory_punit`:
  decidability separation barriers and concrete examples.
-/

public section

namespace FirstOrder.Language

open FirstOrder

/-! ### 1. Refutation Gödel Codes and Arithmetical Complexity -/

namespace Theory

section RefutationCodes

variable {L : Language.{0, 0}} [ComputableLanguage L]

private lemma computablePred_comp_computable {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} (hp : ComputablePred p) {f : α → β} (hf : Computable f) :
    ComputablePred fun x ↦ p (f x) := by
  obtain ⟨b, hb, hbeq⟩ := ComputablePred.computable_iff.mp hp
  refine ComputablePred.computable_iff.mpr ⟨fun x ↦ b (f x), hb.comp hf, funext fun x ↦ ?_⟩
  exact congrFun hbeq (f x)

private lemma isSigma_one_of_rePred {p : ℕ → Prop} (hp : REPred p) :
    TauCeti.ArithmeticalHierarchy.IsSigma ∅ 1 p := by
  obtain ⟨r, hr, hiff⟩ := rePred_iff_exists_primrec₂_bool.mp hp
  have hb : Computable fun q : ℕ × ℕ ↦ r q.1 q.2 := (Primrec₂.uncurry.mp hr).to_comp
  exact TauCeti.ArithmeticalHierarchy.isSigma_one_iff.mpr
    ⟨fun q ↦ r q.1 q.2, hb.computableIn, hiff⟩

private lemma encodeSentence_not (σ : L.Sentence) :
    encodeSentence (∼σ) = negCode (encodeSentence σ) := by
  rw [encodeSentence_def, encodeFormula_def]
  exact encodeBoundedFormula_not σ

/-- The predicate of Gödel codes of sentences refuted by a first-order theory `T`, i.e. sentences
`σ` such that `T ⊨ᵇ ∼σ`. -/
def refutationCodes (T : L.Theory) : ℕ → Prop :=
  fun n ↦ ∃ σ : L.Sentence, T ⊨ᵇ ∼σ ∧ encodeSentence σ = n

/-- Definitional unfolding of `Theory.refutationCodes`. -/
theorem refutationCodes_def (T : L.Theory) :
    T.refutationCodes = fun n ↦ ∃ σ : L.Sentence, T ⊨ᵇ ∼σ ∧ encodeSentence σ = n := (rfl)

/-- A natural number `n` is a refutation code of `T` iff it encodes a sentence refuted by `T`. -/
theorem refutationCodes_iff (T : L.Theory) (n : ℕ) :
    T.refutationCodes n ↔ ∃ σ : L.Sentence, T ⊨ᵇ ∼σ ∧ encodeSentence σ = n := Iff.rfl

/-- `encodeSentence σ` belongs to `T.refutationCodes` if and only if `T ⊨ᵇ ∼σ`. -/
theorem refutationCodes_encodeSentence_iff (T : L.Theory) (σ : L.Sentence) :
    T.refutationCodes (encodeSentence σ) ↔ T ⊨ᵇ ∼σ :=
  ⟨fun ⟨_, hτ, heq⟩ ↦ encodeSentence_injective heq ▸ hτ, fun hσ ↦ ⟨σ, hσ, rfl⟩⟩

/-- A natural number `n` is a refutation code of `T` iff `n` is a sentence code and `negCode n`
is a consequence code of `T`. -/
theorem refutationCodes_iff_consequenceCodes_negCode (T : L.Theory) (n : ℕ) :
    T.refutationCodes n ↔ isSentenceCode L n ∧ T.consequenceCodes (negCode n) := by
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨(isSentenceCode_iff (L := L) (encodeSentence σ)).mpr ⟨σ, rfl⟩, ?_⟩
    rw [← encodeSentence_not]
    exact (consequenceCodes_encodeSentence_iff T (∼σ)).mpr hσ
  · rintro ⟨hs, hc⟩
    obtain ⟨σ, rfl⟩ := (isSentenceCode_iff (L := L) n).mp hs
    rw [← encodeSentence_not, consequenceCodes_encodeSentence_iff] at hc
    exact ⟨σ, hc, rfl⟩

/-- Semantic equivalence preserves consequence Gödel-code predicates. -/
theorem consequenceCodes_congr {T₁ T₂ : L.Theory}
    (h : ∀ σ : L.Sentence, T₁ ⊨ᵇ σ ↔ T₂ ⊨ᵇ σ) :
    T₁.consequenceCodes = T₂.consequenceCodes :=
  funext fun _ ↦ propext (exists_congr fun σ ↦ and_congr_left fun _ ↦ h σ)

/-- Semantic equivalence preserves refutation Gödel-code predicates. -/
theorem refutationCodes_congr {T₁ T₂ : L.Theory}
    (h : ∀ σ : L.Sentence, T₁ ⊨ᵇ σ ↔ T₂ ⊨ᵇ σ) :
    T₁.refutationCodes = T₂.refutationCodes :=
  funext fun _ ↦ propext (exists_congr fun σ ↦ and_congr_left fun _ ↦ h (∼σ))

/-- Characterization of `T.consequenceCodes` in terms of syntactic provability `T.Provable`. -/
theorem consequenceCodes_iff_provable (T : L.Theory) (n : ℕ) :
    T.consequenceCodes n ↔ ∃ σ : L.Sentence, T.Provable σ ∧ encodeSentence σ = n :=
  exists_congr fun σ ↦ and_congr_left fun _ ↦ (provable_iff_models T σ).symm

/-- Characterization of `T.refutationCodes` in terms of syntactic provability `T.Provable`. -/
theorem refutationCodes_iff_provable (T : L.Theory) (n : ℕ) :
    T.refutationCodes n ↔ ∃ σ : L.Sentence, T.Provable (∼σ) ∧ encodeSentence σ = n :=
  exists_congr fun σ ↦ and_congr_left fun _ ↦ (provable_iff_models T (∼σ)).symm

/-- For every satisfiable theory `T`, its consequence codes and refutation codes are disjoint. -/
theorem disjoint_consequenceCodes_refutationCodes_of_isSatisfiable {T : L.Theory}
    (hsat : T.IsSatisfiable) :
    Disjoint {n | T.consequenceCodes n} {n | T.refutationCodes n} := by
  refine Set.disjoint_left.mpr fun n h1 h2 ↦ ?_
  obtain ⟨σ₁, hσ₁, rfl⟩ := (consequenceCodes_iff T n).mp (Set.mem_ofPred.mp h1)
  obtain ⟨σ₂, hσ₂, heq⟩ := (refutationCodes_iff T (encodeSentence σ₁)).mp (Set.mem_ofPred.mp h2)
  have hEq : σ₂ = σ₁ := encodeSentence_injective heq
  subst hEq
  obtain ⟨M⟩ := hsat
  exact (hσ₂.realize_sentence M) (hσ₁.realize_sentence M)

/-- If `T` is recursively enumerable, then `T.refutationCodes` is computably enumerable
(`REPred`). -/
theorem isRE_refutationCodes_of_isRE {T : L.Theory} (hT : T.IsRE) :
    REPred T.refutationCodes := by
  obtain ⟨r, hr, hriff⟩ := rePred_iff_exists_primrec₂_bool.mp (isRE_consequenceCodes_of_isRE hT)
  have hneg : ComputablePred fun p : ℕ × ℕ ↦ r (negCode p.1) p.2 = true :=
    (Primrec.eq.comp (hr.comp (primrec_negCode.comp Primrec.fst) Primrec.snd)
      (Primrec.const true)).primrecRel.computablePred
  have hs : ComputablePred fun p : ℕ × ℕ ↦ isSentenceCode L p.1 :=
    computablePred_comp_computable (computablePred_isSentenceCode L) Computable.fst
  refine (ComputablePred.rePred_exists
    (p := fun n w ↦ isSentenceCode L n ∧ r (negCode n) w = true)
    (ComputablePred.and hs hneg)).of_eq fun n ↦ ?_
  rw [refutationCodes_iff_consequenceCodes_negCode, hriff]
  exact ⟨fun ⟨w, hw1, hw2⟩ ↦ ⟨hw1, w, hw2⟩, fun ⟨hn, w, hw⟩ ↦ ⟨w, hn, hw⟩⟩

/-- If `T` is recursively enumerable, then `T.consequenceCodes` belongs to $\Sigma^0_1$. -/
theorem isSigma_one_consequenceCodes_of_isRE {T : L.Theory} (hT : T.IsRE) :
    TauCeti.ArithmeticalHierarchy.IsSigma ∅ 1 T.consequenceCodes :=
  isSigma_one_of_rePred (isRE_consequenceCodes_of_isRE hT)

/-- If `T` is recursively enumerable, then `T.refutationCodes` belongs to $\Sigma^0_1$. -/
theorem isSigma_one_refutationCodes_of_isRE {T : L.Theory} (hT : T.IsRE) :
    TauCeti.ArithmeticalHierarchy.IsSigma ∅ 1 T.refutationCodes :=
  isSigma_one_of_rePred (isRE_refutationCodes_of_isRE hT)

end RefutationCodes

/-! ### 2. Transitivity of Syntactic Theory Interpretability -/

section InterpretabilityTransitivity

universe u₁ v₁ u₂ v₂ u₃ v₃

/-- Composition of syntactic theory interpretations: if `T₂` interprets `T₃` via `I₂` and `T₁`
interprets `T₂` via `I₁`, then `T₁` interprets `T₃` via `I₂.comp I₁`. -/
theorem InterpretsVia.comp
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {L₃ : Language.{u₃, v₃}}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} {T₃ : L₃.Theory}
    {I₂ : L₂.SyntacticInterpretation L₃} {I₁ : L₁.SyntacticInterpretation L₂}
    (h₂ : T₂.InterpretsVia T₃ I₂) (h₁ : T₁.InterpretsVia T₂ I₁) :
    T₁.InterpretsVia T₃ (I₂.comp I₁) := by
  rw [interpretsVia_iff]
  refine ⟨fun σ hσ ↦ models_sentence_iff.2 fun M ↦ ?_,
    fun σ hσ ↦ models_sentence_iff.2 fun M ↦ ?_⟩
  · have hV₁ : I₁.ValidIn M := h₁.validIn_of_models M
    let Q₂ := I₁.InterpretedQuotient M hV₁.equivalence
    let _ : L₂.Structure Q₂ := hV₁.quotientStructure
    have _ : Q₂ ⊨ T₂ := h₁.models_quotient M
    have _ : Nonempty Q₂ := ⟨hV₁.proj (Classical.arbitrary M)⟩
    have hV₂ : I₂.ValidIn Q₂ := h₂.validIn_of_models Q₂
    let Q₃ := I₂.InterpretedQuotient Q₂ hV₂.equivalence
    let _ : L₃.Structure Q₃ := hV₂.quotientStructure
    have _ : Nonempty Q₃ := ⟨hV₂.proj (Classical.arbitrary Q₂)⟩
    have J₁₂ := hV₂.interprets_quotient.comp hV₁.interprets_quotient
    exact ((SyntacticInterpretation.models_validityTheory_iff (I₂.comp I₁) M).mpr
      J₁₂.validIn).realize_of_mem σ hσ
  · have hV₁ : I₁.ValidIn M := h₁.validIn_of_models M
    let Q₂ := I₁.InterpretedQuotient M hV₁.equivalence
    let _ : L₂.Structure Q₂ := hV₁.quotientStructure
    have _ : Q₂ ⊨ T₂ := h₁.models_quotient M
    have _ : Nonempty Q₂ := ⟨hV₁.proj (Classical.arbitrary M)⟩
    have hV₂ : I₂.ValidIn Q₂ := h₂.validIn_of_models Q₂
    let Q₃ := I₂.InterpretedQuotient Q₂ hV₂.equivalence
    let _ : L₃.Structure Q₃ := hV₂.quotientStructure
    have hQ₃ : Q₃ ⊨ T₃ := h₂.models_quotient Q₂
    rw [SyntacticInterpretation.realize_comp_translateSentence_iff I₂ I₁
      hV₂.interprets_quotient hV₁.interprets_quotient σ,
      I₁.realize_translateSentence_iff hV₁.interprets_quotient (I₂.translateSentence σ),
      I₂.realize_translateSentence_iff hV₂.interprets_quotient σ]
    exact hQ₃.realize_of_mem σ hσ

/-- Transitivity of relative interpretability `Theory.Interprets`. -/
theorem Interprets.trans
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {L₃ : Language.{u₃, v₃}}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} {T₃ : L₃.Theory}
    (h₁ : T₁.Interprets T₂) (h₂ : T₂.Interprets T₃) :
    T₁.Interprets T₃ :=
  let ⟨I₁, hI₁⟩ := h₁
  let ⟨I₂, hI₂⟩ := h₂
  ⟨I₂.comp I₁, hI₂.comp hI₁⟩

/-- Any theory interpreting Robinson's arithmetic `robinsonQ` interprets `theoryR`. -/
theorem Interprets.of_interprets_robinsonQ
    {L : Language.{u₁, v₁}} {T : L.Theory}
    (h : T.Interprets FirstOrder.Arithmetic.robinsonQ) :
    T.Interprets FirstOrder.Arithmetic.theoryR :=
  h.trans ⟨_, FirstOrder.Arithmetic.robinsonQ_interpretsVia_theoryR⟩

/-- Any theory interpreting `paMinusTheory` ($\mathsf{PA}^-$) interprets `theoryR`. -/
theorem Interprets.of_interprets_paMinusTheory
    {L : Language.{u₁, v₁}} {T : L.Theory}
    (h : T.Interprets FirstOrder.Arithmetic.paMinusTheory) :
    T.Interprets FirstOrder.Arithmetic.theoryR :=
  h.trans FirstOrder.Arithmetic.paMinusTheory_interprets_theoryR

end InterpretabilityTransitivity

/-! ### 3. Smullyan's Recursive Inseparability Theorem -/

section SmullyanInseparability

private lemma models_atNumeral_translateFormula_of_models {L : Language}
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    (hI : T.InterpretsVia FirstOrder.Arithmetic.theoryR I)
    (φ : Language.arithmetic.BoundedFormula Empty 1) (n : ℕ)
    (hent : FirstOrder.Arithmetic.theoryR ⊨ᵇ
      φ.substBound ![(n : Language.arithmetic.Term (Empty ⊕ Fin 0))]) :
    T ⊨ᵇ I.atNumeral (I.translateFormula false φ) n := by
  refine models_sentence_iff.2 fun M ↦ ?_
  have hV := hI.validIn_of_models M
  let N := I.InterpretedQuotient M hV.equivalence
  let _ : Language.arithmetic.Structure N := hV.quotientStructure
  have _ : N ⊨ FirstOrder.Arithmetic.theoryR := hI.models_quotient M
  have _ : Nonempty N := ⟨hV.proj (Classical.arbitrary M)⟩
  have hM := hent.realize_sentence N
  rw [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → N) Empty.elim,
    BoundedFormula.realize_substBound] at hM
  have harg : (fun i : Fin 1 ↦ (![(n : Language.arithmetic.Term (Empty ⊕ Fin 0))] i).realize
        (Sum.elim Empty.elim default)) =
      ![FirstOrder.Arithmetic.evalNumeral N n] := by
    ext i; fin_cases i
    exact FirstOrder.Arithmetic.realize_natCast_eq_evalNumeral N _ _
  rw [harg] at hM
  exact (I.realize_atNumeral_translateFormula_iff hV.interprets_quotient φ n).mpr hM

private lemma models_not_atNumeral_translateFormula_of_models {L : Language}
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    (hI : T.InterpretsVia FirstOrder.Arithmetic.theoryR I)
    (φ : Language.arithmetic.BoundedFormula Empty 1) (n : ℕ)
    (hent : FirstOrder.Arithmetic.theoryR ⊨ᵇ
      ∼(φ.substBound ![(n : Language.arithmetic.Term (Empty ⊕ Fin 0))])) :
    T ⊨ᵇ ∼(I.atNumeral (I.translateFormula false φ) n) := by
  refine models_sentence_iff.2 fun M ↦ ?_
  have hV := hI.validIn_of_models M
  let N := I.InterpretedQuotient M hV.equivalence
  let _ : Language.arithmetic.Structure N := hV.quotientStructure
  have _ : N ⊨ FirstOrder.Arithmetic.theoryR := hI.models_quotient M
  have _ : Nonempty N := ⟨hV.proj (Classical.arbitrary M)⟩
  have hM := hent.realize_sentence N
  rw [Sentence.realize_not, Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → N) Empty.elim,
    BoundedFormula.realize_substBound] at hM
  have harg : (fun i : Fin 1 ↦ (![(n : Language.arithmetic.Term (Empty ⊕ Fin 0))] i).realize
        (Sum.elim Empty.elim default)) =
      ![FirstOrder.Arithmetic.evalNumeral N n] := by
    ext i; fin_cases i
    exact FirstOrder.Arithmetic.realize_natCast_eq_evalNumeral N _ _
  rw [harg] at hM
  rw [Sentence.realize_not]
  exact fun hsatσ ↦
    hM ((I.realize_atNumeral_translateFormula_iff hV.interprets_quotient φ n).mp hsatσ)

variable {L : Language.{0, 0}} [ComputableLanguage L]

/-- **Smullyan's Recursive Inseparability Theorem** (explicit interpretation form): if `T` is a
satisfiable theory over a computable language `L` interpreting `FirstOrder.Arithmetic.theoryR` via
`I`, then the consequence codes and refutation codes of `T` are computably inseparable. -/
theorem computablyInseparable_consequenceCodes_refutationCodes_of_interpretsVia_theoryR
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    (hsat : T.IsSatisfiable) (hI : T.InterpretsVia FirstOrder.Arithmetic.theoryR I) :
    Set.ComputablyInseparable {n | T.consequenceCodes n} {n | T.refutationCodes n} := by
  refine ⟨disjoint_consequenceCodes_refutationCodes_of_isSatisfiable hsat, fun C hC hTC ↦ ?_⟩
  by_contra hdisj
  let P : ℕ → Prop := fun n ↦ diagCode I n ∉ C
  have hP : ComputablePred P := computablePred_comp_computable hC.not (computable_diagCode I)
  obtain ⟨φ, h1, h2⟩ := FirstOrder.Arithmetic.exists_strong_rep_entails_of_computablePred hP
  let θ : L.BoundedFormula Empty 1 := I.translateFormula false φ
  let σ : L.Sentence := I.atNumeral θ (encodeBoundedFormula θ)
  have hdiag : diagCode I (encodeBoundedFormula θ) = encodeSentence σ :=
    diagCode_encodeBoundedFormula I θ
  by_cases hc : encodeSentence σ ∈ C
  · have hPf : ¬ P (encodeBoundedFormula θ) := fun hPt ↦ hPt (hdiag.symm ▸ hc)
    have hneg : T ⊨ᵇ ∼σ :=
      models_not_atNumeral_translateFormula_of_models hI φ _ (h2 _ hPf)
    have href : encodeSentence σ ∈ {n | T.refutationCodes n} :=
      Set.mem_ofPred.mpr ((refutationCodes_encodeSentence_iff T σ).mpr hneg)
    exact hdisj ⟨encodeSentence σ, hc, href⟩
  · have hPt : P (encodeBoundedFormula θ) := by simpa [P, hdiag] using hc
    have hpos : T ⊨ᵇ σ :=
      models_atNumeral_translateFormula_of_models hI φ _ (h1 _ hPt)
    have hcons : encodeSentence σ ∈ {n | T.consequenceCodes n} :=
      Set.mem_ofPred.mpr ((consequenceCodes_encodeSentence_iff T σ).mpr hpos)
    exact hc (hTC hcons)

/-- **Smullyan's Recursive Inseparability Theorem**: every satisfiable theory `T` over a
computable language `L` that interprets `FirstOrder.Arithmetic.theoryR` has computably
inseparable consequence codes and refutation codes. -/
theorem computablyInseparable_consequenceCodes_refutationCodes
    {T : L.Theory} (hsat : T.IsSatisfiable) (hI : T.Interprets FirstOrder.Arithmetic.theoryR) :
    Set.ComputablyInseparable {n | T.consequenceCodes n} {n | T.refutationCodes n} :=
  let ⟨_, h⟩ := hI
  computablyInseparable_consequenceCodes_refutationCodes_of_interpretsVia_theoryR hsat h

/-- $\Delta^0_1$-inseparability form of Smullyan's theorem for satisfiable theories interpreting
`FirstOrder.Arithmetic.theoryR`. -/
theorem isDeltaInseparable_consequenceCodes_refutationCodes
    {T : L.Theory} (hsat : T.IsSatisfiable) (hI : T.Interprets FirstOrder.Arithmetic.theoryR) :
    Set.IsDeltaInseparable ∅ 1 {n | T.consequenceCodes n} {n | T.refutationCodes n} :=
  Set.isDeltaInseparable_empty_one_iff_computablyInseparable.mpr
    (computablyInseparable_consequenceCodes_refutationCodes hsat hI)

/-- Every satisfiable theory interpreting Robinson's arithmetic `robinsonQ` has computably
inseparable consequence and refutation codes. -/
theorem computablyInseparable_consequenceCodes_refutationCodes_of_interprets_robinsonQ
    {T : L.Theory} (hsat : T.IsSatisfiable)
    (hI : T.Interprets FirstOrder.Arithmetic.robinsonQ) :
    Set.ComputablyInseparable {n | T.consequenceCodes n} {n | T.refutationCodes n} :=
  computablyInseparable_consequenceCodes_refutationCodes hsat
    (Interprets.of_interprets_robinsonQ hI)

/-- Every satisfiable theory interpreting `paMinusTheory` ($\mathsf{PA}^-$) has computably
inseparable consequence and refutation codes. -/
theorem computablyInseparable_consequenceCodes_refutationCodes_of_interprets_paMinusTheory
    {T : L.Theory} (hsat : T.IsSatisfiable)
    (hI : T.Interprets FirstOrder.Arithmetic.paMinusTheory) :
    Set.ComputablyInseparable {n | T.consequenceCodes n} {n | T.refutationCodes n} :=
  computablyInseparable_consequenceCodes_refutationCodes hsat
    (Interprets.of_interprets_paMinusTheory hI)

/-- Every satisfiable arithmetic theory containing `theoryR` has computably inseparable
consequence and refutation codes. -/
theorem computablyInseparable_consequenceCodes_refutationCodes_of_theoryR_subset
    {T : Language.arithmetic.Theory} (hsat : T.IsSatisfiable)
    (hsub : FirstOrder.Arithmetic.theoryR ⊆ T) :
    Set.ComputablyInseparable {n | T.consequenceCodes n} {n | T.refutationCodes n} :=
  computablyInseparable_consequenceCodes_refutationCodes hsat
    ((Interprets.refl FirstOrder.Arithmetic.theoryR).mono_left hsub)

/-- Every satisfiable arithmetic theory containing `robinsonQ` has computably inseparable
consequence and refutation codes. -/
theorem computablyInseparable_consequenceCodes_refutationCodes_of_robinsonQ_subset
    {T : Language.arithmetic.Theory} (hsat : T.IsSatisfiable)
    (hsub : FirstOrder.Arithmetic.robinsonQ ⊆ T) :
    Set.ComputablyInseparable {n | T.consequenceCodes n} {n | T.refutationCodes n} :=
  computablyInseparable_consequenceCodes_refutationCodes_of_interprets_robinsonQ hsat
    ((Interprets.refl FirstOrder.Arithmetic.robinsonQ).mono_left hsub)

/-- Every satisfiable arithmetic theory containing `paMinusTheory` has computably inseparable
consequence and refutation codes. -/
theorem computablyInseparable_consequenceCodes_refutationCodes_of_paMinusTheory_subset
    {T : Language.arithmetic.Theory} (hsat : T.IsSatisfiable)
    (hsub : FirstOrder.Arithmetic.paMinusTheory ⊆ T) :
    Set.ComputablyInseparable {n | T.consequenceCodes n} {n | T.refutationCodes n} :=
  computablyInseparable_consequenceCodes_refutationCodes_of_interprets_paMinusTheory hsat
    ((Interprets.refl FirstOrder.Arithmetic.paMinusTheory).mono_left hsub)

/-- Every satisfiable theory in a computable language `L` containing the image of `theoryR` along
a language homomorphism `g : Language.arithmetic →ᴸ L` has computably inseparable consequence and
refutation codes. -/
theorem computablyInseparable_consequenceCodes_refutationCodes_of_onLHom_theoryR_subset
    {T : L.Theory} (hsat : T.IsSatisfiable) (g : Language.arithmetic →ᴸ L)
    (hsub : g.onTheory FirstOrder.Arithmetic.theoryR ⊆ T) :
    Set.ComputablyInseparable {n | T.consequenceCodes n} {n | T.refutationCodes n} :=
  computablyInseparable_consequenceCodes_refutationCodes_of_interpretsVia_theoryR hsat
    (((InterpretsVia.id FirstOrder.Arithmetic.theoryR).onLHom g).mono_left hsub)

end SmullyanInseparability

/-! ### 4. Decidable Converse -/

section DecidableConverse

variable {L : Language.{0, 0}} [ComputableLanguage L]

/-- The consequence codes of a decidable theory form a computable predicate. -/
theorem IsDecidable.computablePred_consequenceCodes {T : L.Theory} (hdec : T.IsDecidable) :
    ComputablePred T.consequenceCodes :=
  (isDecidable_iff T).mp hdec

/-- The refutation codes of a decidable theory form a computable predicate. -/
theorem IsDecidable.computablePred_refutationCodes {T : L.Theory} (hdec : T.IsDecidable) :
    ComputablePred T.refutationCodes := by
  have hneg : ComputablePred fun n ↦ T.consequenceCodes (negCode n) :=
    computablePred_comp_computable hdec.computablePred_consequenceCodes primrec_negCode.to_comp
  exact (ComputablePred.and (computablePred_isSentenceCode L) hneg).of_eq fun n ↦
    (refutationCodes_iff_consequenceCodes_negCode T n).symm

/-- A decidable theory cannot have computably inseparable consequence and refutation codes. -/
theorem IsDecidable.not_computablyInseparable_consequenceCodes_refutationCodes
    {T : L.Theory} (hdec : T.IsDecidable) :
    ¬ Set.ComputablyInseparable {n | T.consequenceCodes n} {n | T.refutationCodes n} :=
  fun hinsep ↦ hinsep.not_computablePred_left
    (hdec.computablePred_consequenceCodes.of_eq fun _ ↦ Set.mem_ofPred.symm)

/-- A decidable theory cannot have $\Delta^0_1$-inseparable consequence and refutation codes. -/
theorem IsDecidable.not_isDeltaInseparable_consequenceCodes_refutationCodes
    {T : L.Theory} (hdec : T.IsDecidable) :
    ¬ Set.IsDeltaInseparable ∅ 1 {n | T.consequenceCodes n} {n | T.refutationCodes n} :=
  fun hinsep ↦ hdec.not_computablyInseparable_consequenceCodes_refutationCodes
    (Set.isDeltaInseparable_empty_one_iff_computablyInseparable.mp hinsep)

/-- The complete theory of `PUnit` in `Language.empty` is satisfiable and decidable, so its
consequence and refutation codes are not computably inseparable. -/
theorem not_computablyInseparable_completeTheory_punit :
    (@Language.completeTheory Language.empty PUnit.{1} Language.emptyStructure).IsSatisfiable ∧
      (@Language.completeTheory Language.empty PUnit.{1} Language.emptyStructure).IsDecidable ∧
      ¬ Set.ComputablyInseparable
        {n | (@Language.completeTheory Language.empty PUnit.{1}
          Language.emptyStructure).consequenceCodes n}
        {n | (@Language.completeTheory Language.empty PUnit.{1}
          Language.emptyStructure).refutationCodes n} := by
  let _ : Language.empty.Structure PUnit.{1} := Language.emptyStructure
  refine ⟨Language.completeTheory.isSatisfiable Language.empty PUnit.{1},
    isDecidable_completeTheory_punit,
    isDecidable_completeTheory_punit.not_computablyInseparable_consequenceCodes_refutationCodes⟩

end DecidableConverse

end Theory

end FirstOrder.Language

namespace FirstOrder.Arithmetic

open FirstOrder.Language

/-- The consequence and refutation codes of `theoryR` are computably inseparable. -/
theorem theoryR_computablyInseparable :
    Set.ComputablyInseparable {n | theoryR.consequenceCodes n} {n | theoryR.refutationCodes n} :=
  Theory.computablyInseparable_consequenceCodes_refutationCodes_of_theoryR_subset
    (Theory.Model.isSatisfiable ℕ) Set.Subset.rfl

/-- The consequence and refutation codes of Robinson's arithmetic `robinsonQ` are computably
inseparable. -/
theorem robinsonQ_computablyInseparable :
    Set.ComputablyInseparable
      {n | robinsonQ.consequenceCodes n} {n | robinsonQ.refutationCodes n} :=
  Theory.computablyInseparable_consequenceCodes_refutationCodes_of_robinsonQ_subset
    (Theory.Model.isSatisfiable ℕ) Set.Subset.rfl

/-- The consequence and refutation codes of `paMinusTheory` ($\mathsf{PA}^-$) are computably
inseparable. -/
theorem paMinusTheory_computablyInseparable :
    Set.ComputablyInseparable
      {n | paMinusTheory.consequenceCodes n} {n | paMinusTheory.refutationCodes n} :=
  Theory.computablyInseparable_consequenceCodes_refutationCodes_of_paMinusTheory_subset
    (Theory.Model.isSatisfiable ℕ) Set.Subset.rfl

/-- `robinsonQ` and `paMinusTheory` are distinct satisfiable, recursively enumerable arithmetic
theories whose consequence and refutation codes are computably inseparable. -/
theorem exists_isRE_computablyInseparable_theories :
    ∃ T₁ T₂ : Language.arithmetic.Theory, T₁ ≠ T₂ ∧
      (T₁.IsSatisfiable ∧ T₁.IsRE ∧
        Set.ComputablyInseparable {n | T₁.consequenceCodes n} {n | T₁.refutationCodes n}) ∧
      (T₂.IsSatisfiable ∧ T₂.IsRE ∧
        Set.ComputablyInseparable {n | T₂.consequenceCodes n} {n | T₂.refutationCodes n}) := by
  have hne : robinsonQ ≠ paMinusTheory := by
    intro h
    have hmem : zeroNeOneSentence ∈ robinsonQ := by
      rw [h, paMinusTheory_def]
      simp
    rw [robinsonQ_def, zeroNeOneSentence_def] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with hmem | hmem | hmem | hmem | hmem | hmem | hmem | hmem <;> cases hmem
  exact ⟨robinsonQ, paMinusTheory, hne,
    ⟨Theory.Model.isSatisfiable ℕ, Theory.IsRE.of_finite robinsonQ_finite,
      robinsonQ_computablyInseparable⟩,
    ⟨Theory.Model.isSatisfiable ℕ, Theory.IsRE.of_finite paMinusTheory_finite,
      paMinusTheory_computablyInseparable⟩⟩

end FirstOrder.Arithmetic
