module

public import PaperLib.ModelTheory.SequentialTheory.IteratedTruthLang

import TauCeti.ModelTheory.Semantics

/-!
# Iterated Compositional Truth $\mathsf{CT}_\omega^-[T]$ and Infinite-Language Counterexamples

Formalizes the $\omega$-iterated compositional truth theory $\mathsf{CT}_\omega^-[T]$ over a
computable first-order language `L : Language.{0, 0}` with arithmetic interpretation `I` and
sequence-coding formula `β`, building on
`PaperLib.ModelTheory.SequentialTheory.IteratedTruthLang`:

1. **Compositional Truth Axioms & Sequentiality**: `IsCtOmegaAxiom`, `ctOmegaAxioms`,
   `ctOmegaTheory`, and preservation of `Theory.IsSequentialVia` / `Theory.IsSequential`.
2. **$\Sigma_n^*$ Complexity Bounds**: uniform `IsSigmaStar` bounds for `ctOmegaAxioms`,
   `ctOmegaTheory`, and `ctTruthSentence` (`isSigmaStar_ctOmegaAxioms_of_isQF`,
   `isSigmaStar_ctOmegaTheory_of_isQF`, `exists_isSigmaStar_ctOmegaAxioms`,
   `exists_isSigmaStar_ctOmegaTheory`).
3. **Tarski Biconditionals, `HasTruthPredicateFor`, and Completeness**:
   `realize_ctSatAtFormula_iff_of_models_ctOmegaTheory`,
   `models_ctOmegaTheory_iff_ctTruthSentence`, `hasTruthPredicateFor_ctOmegaTheory`,
   `ctOmegaTheory_union_ctTruthSentences_entails_iff`, and
   `exists_axiomatization_isSigmaStar_of_isComplete_ctOmegaTheory`.
4. **`[Nontrivial]` Positive & Negative Witnesses**: standard model `ctOmegaNatStructure` on `ℕ`,
   `nat_models_ctOmegaAxioms`, `exists_nontrivial_complete_ctOmegaTheory_model`,
   `exists_nontrivial_complete_bounded_ctOmega_extension`,
   `exists_nontrivial_not_models_ctOmegaAxioms`, and
   `not_isSequential_ctOmegaCompleteTheory_fin_two`.

## Main declarations

- `FirstOrder.Language.IsCtOmegaAxiom`, `FirstOrder.Language.ctOmegaAxioms`,
  `FirstOrder.Language.ctOmegaTheory`, `FirstOrder.Language.Theory.IsSequentialVia.ctOmegaTheory`,
  `FirstOrder.Language.Theory.IsSequential.ctOmegaTheory`.
- `FirstOrder.Language.isSigmaStar_ctOmegaAxioms_of_isQF`,
  `FirstOrder.Language.isSigmaStar_ctOmegaTheory_of_isQF`,
  `FirstOrder.Language.isSigmaStar_ctTruthSentence_of_isQF`,
  `FirstOrder.Language.exists_isSigmaStar_ctOmegaAxioms`,
  `FirstOrder.Language.exists_isSigmaStar_ctOmegaTheory`.
- `FirstOrder.Language.realize_ctSatAtFormula_iff_of_models_ctOmegaTheory`,
  `FirstOrder.Language.models_ctOmegaTheory_iff_ctTruthSentence`,
  `FirstOrder.Language.hasTruthPredicateFor_ctOmegaTheory`,
  `FirstOrder.Language.ctOmegaTheory_union_truthEntailed_entails_iff`,
  `FirstOrder.Language.ctOmegaTheory_union_ctTruthSentences_entails_iff`,
  `FirstOrder.Language.exists_axiomatization_isSigmaStar_of_isComplete_ctOmegaTheory`.
- `FirstOrder.Language.ctOmegaNatStructure`, `FirstOrder.Language.nat_models_ctOmegaAxioms`,
  `FirstOrder.Language.exists_nontrivial_complete_ctOmegaTheory_model`,
  `FirstOrder.Language.exists_nontrivial_complete_bounded_ctOmega_extension`,
  `FirstOrder.Language.exists_nontrivial_not_models_ctOmegaAxioms`,
  `FirstOrder.Language.not_isSequential_ctOmegaCompleteTheory_fin_two`.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder FirstOrder.Arithmetic BoundedFormula

/-! ### 1. Compositional Truth Axioms $\mathsf{CT}_\omega^-[T]$ and Sequentiality -/

section AxiomsAndSequentiality

variable {L : Language.{0, 0}}

/-- Tarski-style compositional truth axioms for `T_{n+1}` on `ctStageLanguage L n`-formulas. -/
inductive IsCtOmegaAxiom [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3) :
    (ctOmegaLanguage L).Sentence → Prop
  | falsum (n k : ℕ) : IsCtOmegaAxiom I β
      (∀' ∼(ctSatAtFormula I β n
        (ctCode (⊥ : (ctStageLanguage L n).BoundedFormula Empty k))))
  | equal (n k : ℕ) (t₁ t₂ : (ctStageLanguage L n).Term (Empty ⊕ Fin k)) :
      IsCtOmegaAxiom I β
        (BoundedFormula.alls
        ((listInf (List.ofFn fun i : Fin k ↦
            (ctSeqAtNumeral I β i.1).substBound ![&(Fin.castSucc i), &(Fin.last k)])) ⟹
          ((ctSatAtFormula I β n (ctCode (t₁ =' t₂))).substBound ![&(Fin.last k)] ⇔
            (((lhomCtStage L n).onBoundedFormula (t₁ =' t₂)).castLE (Nat.le_succ k)))))
  | rel (n k l : ℕ) (r : (ctStageLanguage L n).Relations l)
      (ts : Fin l → (ctStageLanguage L n).Term (Empty ⊕ Fin k)) : IsCtOmegaAxiom I β
      (BoundedFormula.alls
        ((listInf (List.ofFn fun i : Fin k ↦
            (ctSeqAtNumeral I β i.1).substBound ![&(Fin.castSucc i), &(Fin.last k)])) ⟹
          ((ctSatAtFormula I β n (ctCode (BoundedFormula.rel r ts))).substBound
              ![&(Fin.last k)] ⇔
            (((lhomCtStage L n).onBoundedFormula (BoundedFormula.rel r ts)).castLE
              (Nat.le_succ k)))))
  | imp (n k : ℕ) (φ ψ : (ctStageLanguage L n).BoundedFormula Empty k) : IsCtOmegaAxiom I β
      (∀' ((ctSatAtFormula I β n (ctCode (φ ⟹ ψ))) ⇔
        ((ctSatAtFormula I β n (ctCode φ)) ⟹ (ctSatAtFormula I β n (ctCode ψ)))))
  | all (n k : ℕ) (φ : (ctStageLanguage L n).BoundedFormula Empty (k + 1)) : IsCtOmegaAxiom I β
      (∀' ((ctSatAtFormula I β n (ctCode φ.all)) ⇔
        ∀' ∀' ((ctSeqExtendFormula I β k).substBound ![&0, &1, &2] ⟹
          (ctSatAtFormula I β n (ctCode φ)).substBound ![&2])))

/-- The compositional truth axioms `ctOmegaAxioms I β` in `ctOmegaLanguage L`. -/
def ctOmegaAxioms [ComputableLanguage L] (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) : (ctOmegaLanguage L).Theory := {σ | IsCtOmegaAxiom I β σ}

/-- Definitional equation unfolding `ctOmegaAxioms`. -/
theorem ctOmegaAxioms_def [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3) :
    ctOmegaAxioms I β = {σ | IsCtOmegaAxiom I β σ} := rfl

/-- Membership characterization for `ctOmegaAxioms`. -/
@[simp, grind =] theorem mem_ctOmegaAxioms_iff [ComputableLanguage L]
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {σ : (ctOmegaLanguage L).Sentence} :
    σ ∈ ctOmegaAxioms I β ↔ IsCtOmegaAxiom I β σ := Iff.rfl

/-- Iterated compositional truth theory $\mathsf{CT}_\omega^-[T]$ over `T`, `I`, and `β`. -/
def ctOmegaTheory [ComputableLanguage L] (T : L.Theory)
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3) :
    (ctOmegaLanguage L).Theory := (lhomBaseCtOmega L).onTheory T ∪ ctOmegaAxioms I β

/-- Definitional equation unfolding `ctOmegaTheory`. -/
theorem ctOmegaTheory_def [ComputableLanguage L] (T : L.Theory)
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3) :
    ctOmegaTheory T I β = (lhomBaseCtOmega L).onTheory T ∪ ctOmegaAxioms I β := rfl

/-- Membership characterization for `ctOmegaTheory`. -/
@[simp, grind =] theorem mem_ctOmegaTheory_iff [ComputableLanguage L] {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {σ : (ctOmegaLanguage L).Sentence} :
    σ ∈ ctOmegaTheory T I β ↔
      σ ∈ (lhomBaseCtOmega L).onTheory T ∨ σ ∈ ctOmegaAxioms I β :=
  Iff.rfl

/-- If `T` is sequential via `(I, β)`, then `ctOmegaTheory T I β` is sequential via the
pushforward of `(I, β)` along `lhomBaseCtOmega L`. -/
theorem Theory.IsSequentialVia.ctOmegaTheory [ComputableLanguage L] {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (h : T.IsSequentialVia I β) :
    (FirstOrder.Language.ctOmegaTheory T I β).IsSequentialVia
      (I.onLHom (lhomBaseCtOmega L)) ((lhomBaseCtOmega L).onBoundedFormula β) :=
  (h.onLHom (lhomBaseCtOmega L)).mono Set.subset_union_left

/-- If `T` is sequential via `(I, β)`, then `ctOmegaTheory T I β` is sequential. -/
theorem Theory.IsSequential.ctOmegaTheory [ComputableLanguage L] {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (h : T.IsSequentialVia I β) : (FirstOrder.Language.ctOmegaTheory T I β).IsSequential :=
  ⟨_, _, h.ctOmegaTheory⟩

/-- If `T` is sequential, then there exist `(I, β)` making `ctOmegaTheory T I β` sequential. -/
theorem Theory.IsSequential.exists_ctOmegaTheory [ComputableLanguage L] {T : L.Theory}
    (h : T.IsSequential) :
    ∃ (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3),
      (FirstOrder.Language.ctOmegaTheory T I β).IsSequential :=
  let ⟨I, β, hI⟩ := h; ⟨I, β, Theory.IsSequential.ctOmegaTheory hI⟩

end AxiomsAndSequentiality

/-! ### 2. $\Sigma_n^*$ Complexity Bounds for $\mathsf{CT}_\omega^-[T]$ -/

section ComplexityBounds

variable {L : Language.{0, 0}}

private lemma ctStarDepth_ctOmegaAxiom_le [ComputableLanguage L]
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3} {d s : ℕ}
    (hI : CtStarBounded I d) (hs1 : 1 ≤ s) (hds : d ≤ s) (hβ : sigmaStarDepth β ≤ s)
    {σ : (ctOmegaLanguage L).Sentence} (hσ : IsCtOmegaAxiom I β σ) :
    σ.IsSigmaStar (s + 5) := by
  have hsat := ctStarDepth_ctSatAtFormula_le (I := I) (β := β) hI hs1 hds hβ
  have hseq := ctStarDepth_ctSeqAtNumeral_le (I := I) (β := β) hI hs1 hds hβ
  have hatom : ∀ {n k : ℕ} (φ₀ : (ctStageLanguage L n).BoundedFormula Empty k),
      (sigmaStarDepth ((lhomCtStage L n).onBoundedFormula φ₀) = 0 ∧
        piStarDepth ((lhomCtStage L n).onBoundedFormula φ₀) = 0) →
      sigmaStarDepth (BoundedFormula.alls
        ((listInf (List.ofFn fun i : Fin k ↦
            (ctSeqAtNumeral I β i.1).substBound ![&(Fin.castSucc i), &(Fin.last k)])) ⟹
          ((ctSatAtFormula I β n (ctCode φ₀)).substBound ![&(Fin.last k)] ⇔
            (((lhomCtStage L n).onBoundedFormula φ₀).castLE (Nat.le_succ k))))) ≤ s + 5 := by
    intro n k φ₀ hφ₀
    have hl := ctStarDepth_listInf_ofFn_le (s + 1) (s + 2) (fun i : Fin k ↦
        (ctSeqAtNumeral I β i.1).substBound ![&(Fin.castSucc i), &(Fin.last k)]) fun i ↦ by
      have hsub := ctStarDepth_substBound (ctSeqAtNumeral I β i.1)
        ![&(Fin.castSucc i), &(Fin.last k)]
      have hi := hseq i.1; omega
    have hsub := ctStarDepth_substBound (ctSatAtFormula I β n (ctCode φ₀)) ![&(Fin.last k)]
    have hc1 : sigmaStarDepth
        (((lhomCtStage L n).onBoundedFormula φ₀).castLE (Nat.le_succ k)) ≤ 0 :=
      (isSigmaStar_iff _ _).mp <|
        ((isSigmaStar_iff _ _).mpr hφ₀.1.le).castLE (hle := Nat.le_succ k)
    have hc2 : piStarDepth
        (((lhomCtStage L n).onBoundedFormula φ₀).castLE (Nat.le_succ k)) ≤ 0 :=
      (isPiStar_iff _ _).mp <| ((isPiStar_iff _ _).mpr hφ₀.2.le).castLE (hle := Nat.le_succ k)
    have hs := hsat n (ctCode φ₀)
    refine le_trans (ctStarDepth_alls_le (by omega : 1 ≤ s + 2) _ ?_ ?_).1 (by omega) <;>
    · simp only [BoundedFormula.iff, sigmaStarDepth_imp, piStarDepth_imp,
        sigmaStarDepth_inf, piStarDepth_inf]; omega
  rw [isSigmaStar_iff]; induction hσ with
  | falsum n k =>
    have hs := hsat n (ctCode (⊥ : (ctStageLanguage L n).BoundedFormula Empty k))
    simp only [sigmaStarDepth_all, piStarDepth_not]; omega
  | equal n k t₁ t₂ =>
    exact hatom (t₁ =' t₂) (ctStarDepth_onBoundedFormula (lhomCtStage L n) _)
  | rel n k _ r ts =>
    exact hatom (BoundedFormula.rel r ts) (ctStarDepth_onBoundedFormula (lhomCtStage L n) _)
  | imp n k φ ψ =>
    have h1 := hsat n (ctCode (φ ⟹ ψ))
    have h2 := hsat n (ctCode φ)
    have h3 := hsat n (ctCode ψ)
    change sigmaStarDepth (∀' ((_ ⟹ _) ⊓ (_ ⟹ _))) ≤ _
    simp only [sigmaStarDepth_all, piStarDepth_inf, piStarDepth_imp, sigmaStarDepth_imp]; omega
  | all n k φ =>
    have h0 := hsat n (ctCode φ.all); have h1 := hsat n (ctCode φ); have hk := hseq k
    have hext : sigmaStarDepth (ctSeqExtendFormula I β k) ≤ s + 3 ∧
        piStarDepth (ctSeqExtendFormula I β k) ≤ s + 2 := by
      have hsub := ctStarDepth_substBound (ctSeqAtNumeral I β k) (m := 3) ![&1, &2]
      have hl := ctStarDepth_listInf_ofFn_le (s + 3) (s + 2) (fun i : Fin k ↦
          ∀' ((ctSeqAtNumeral I β i.1).substBound ![&3, &0] ⇔
            (ctSeqAtNumeral I β i.1).substBound ![&3, &2])) fun i ↦ by
        have ha := ctStarDepth_substBound (ctSeqAtNumeral I β i.1) (m := 4) ![&3, &0]
        have hb := ctStarDepth_substBound (ctSeqAtNumeral I β i.1) (m := 4) ![&3, &2]
        have hi := hseq i.1
        change sigmaStarDepth (∀' ((_ ⟹ _) ⊓ (_ ⟹ _))) ≤ _ ∧
          piStarDepth (∀' ((_ ⟹ _) ⊓ (_ ⟹ _))) ≤ _
        simp only [sigmaStarDepth_all, piStarDepth_all, piStarDepth_inf, piStarDepth_imp]; omega
      change sigmaStarDepth (_ ⊓ _) ≤ _ ∧ piStarDepth (_ ⊓ _) ≤ _
      simp only [sigmaStarDepth_inf, piStarDepth_inf]; omega
    have hs_ext := ctStarDepth_substBound (ctSeqExtendFormula I β k) (m := 3) ![&0, &1, &2]
    have hs_sat := ctStarDepth_substBound (ctSatAtFormula I β n (ctCode φ)) (m := 3) ![&2]
    change sigmaStarDepth (∀' ((_ ⟹ _) ⊓ (_ ⟹ _))) ≤ _
    simp only [sigmaStarDepth_all, piStarDepth_inf, piStarDepth_imp, piStarDepth_all]; omega

/-- When `I.IsQF` and `β.IsSigmaStar 1`, every axiom of `ctOmegaAxioms I β` lies in
$\Sigma_6^*$ (`BoundedFormula.IsSigmaStar 6`). -/
theorem isSigmaStar_ctOmegaAxioms_of_isQF [ComputableLanguage L]
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hI : I.IsQF) (hβ : β.IsSigmaStar 1) : ∀ ψ ∈ ctOmegaAxioms I β, ψ.IsSigmaStar 6 :=
  fun _ hψ ↦ ctStarDepth_ctOmegaAxiom_le (ctStarBounded_of_isQF hI) le_rfl (Nat.zero_le 1)
    ((isSigmaStar_iff 1 β).mp hβ) hψ

/-- When `I.IsQF`, `β.IsSigmaStar 1`, and `∀ φ ∈ T, φ.IsSigmaStar m`, every axiom of
`ctOmegaTheory T I β` lies in $\Sigma_{\max m 6}^*$. -/
theorem isSigmaStar_ctOmegaTheory_of_isQF [ComputableLanguage L] {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hI : I.IsQF) (hβ : β.IsSigmaStar 1) {m : ℕ} (hT : ∀ φ ∈ T, φ.IsSigmaStar m) :
    ∀ ψ ∈ ctOmegaTheory T I β, ψ.IsSigmaStar (max m 6) := by
  intro ψ hψ; rcases mem_ctOmegaTheory_iff.mp hψ with hBase | hAx
  · obtain ⟨φ, hφ, rfl⟩ := LHom.mem_onTheory.mp hBase
    have h1 := (ctStarDepth_onBoundedFormula (lhomBaseCtOmega L) φ).1
    have hφm := hT φ hφ; rw [isSigmaStar_iff] at hφm ⊢
    change sigmaStarDepth ((lhomBaseCtOmega L).onBoundedFormula φ) ≤ _; omega
  · exact (isSigmaStar_ctOmegaAxioms_of_isQF hI hβ ψ hAx).mono (le_max_right m 6)

/-- When `I.IsQF` and `β.IsSigmaStar 1`, every truth sentence `ctTruthSentence I β n φ` lies
in $\Sigma_2^*$ (`BoundedFormula.IsSigmaStar 2`). -/
theorem isSigmaStar_ctTruthSentence_of_isQF [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3)
    (hI : I.IsQF) (hβ : β.IsSigmaStar 1) (n : ℕ) (φ : (ctStageLanguage L n).Sentence) :
    (ctTruthSentence I β n φ).IsSigmaStar 2 := by
  have hI0 := ctStarBounded_of_isQF hI
  have hIω := ctStarDepth_onLHom_bound (lhomBaseCtOmega L) hI0; have hdom0 := hIω.1
  have hrelω : ∀ {r} (R : Language.arithmetic.Relations r),
      sigmaStarDepth ((I.onLHom (lhomBaseCtOmega L)).relFormula R) ≤ 0 ∧
      piStarDepth ((I.onLHom (lhomBaseCtOmega L)).relFormula R) ≤ 0 := fun R ↦ by
    rw [SyntacticInterpretation.onLHom_relFormula]
    have h := ctStarDepth_onBoundedFormula (lhomBaseCtOmega L) (I.relFormula R)
    have hr := isQF_ctStarDepth_le_zero (hI.rel_isQF R); omega
  have hnum0 := ctStarDepth_numeralFormula_le hIω 0
  have hnumC := ctStarDepth_numeralFormula_le hIω (encodeSentence φ)
  have h0 := ctStarDepth_ctSeqAtNumeral_le (I := I) (β := β) hI0 le_rfl (Nat.zero_le 1)
    ((isSigmaStar_iff 1 β).mp hβ) 0
  have h1 := ctStarDepth_ctSeqAtNumeral_le (I := I) (β := β) hI0 le_rfl (Nat.zero_le 1)
    ((isSigmaStar_iff 1 β).mp hβ) 1
  have hdom2 := ctStarDepth_relabelVars_le (α := Empty) (k := 4)
    (fun _ ↦ Sum.inr (2 : Fin 4)) (I.onLHom (lhomBaseCtOmega L)).domFormula
  have hpair_qf : (pairFormula : Language.arithmetic.BoundedFormula Empty 3).IsQF := by
    rw [pairFormula_def]
    exact (((IsAtomic.rel _ _).isQF.inf (IsAtomic.rel _ _).isQF.not).inf
      (IsAtomic.equal _ _).isQF).sup ((IsAtomic.rel _ _).isQF.inf (IsAtomic.equal _ _).isQF)
  have hpair := (ctStarDepth_translateFormula_of_isQF hIω hrelω pairFormula hpair_qf).1
  have hs0 := ctStarDepth_substBound ((I.onLHom (lhomBaseCtOmega L)).numeralFormula 0)
    (m := 4) ![&1]
  have hsp := ctStarDepth_substBound
    ((I.onLHom (lhomBaseCtOmega L)).translateFormula false pairFormula) (m := 4) ![&1, &0, &2]
  have hs1 := ctStarDepth_substBound (ctSeqAtNumeral I β 0) (m := 4) ![&2, &3]
  have hs2 := ctStarDepth_substBound (ctSeqAtNumeral I β 1) (m := 4) ![&1, &3]
  have hτ : sigmaStarDepth (ctTruthFormula I β n) ≤ 2 := by
    rw [ctTruthFormula_def]
    simp only [sigmaStarDepth_ex, sigmaStarDepth_inf,
      show sigmaStarDepth (Relations.boundedFormula (ctTruthPred L n) ![&3]) = 0 by
        change sigmaStarDepth (BoundedFormula.rel _ _) = 0; simp]
    omega
  rw [ctTruthSentence_def, SyntacticInterpretation.atNumeral_def, isSigmaStar_iff]
  simp only [sigmaStarDepth_ex, sigmaStarDepth_inf]; omega

/-- For any `I` and `β`, `ctOmegaAxioms I β` has a uniform `IsSigmaStar` bound `C`. -/
theorem exists_isSigmaStar_ctOmegaAxioms [ComputableLanguage L]
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3) :
    ∃ C : ℕ, ∀ ψ ∈ ctOmegaAxioms I β, ψ.IsSigmaStar C := by
  obtain ⟨d, hI⟩ := exists_arithInterp_ctStarBounded I
  exact ⟨max 1 (max d (sigmaStarDepth β)) + 5, fun _ hψ ↦
    ctStarDepth_ctOmegaAxiom_le hI (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _)) hψ⟩

/-- If every sentence in `T` is `IsSigmaStar m`, then every sentence in `ctOmegaTheory T I β`
is `IsSigmaStar (max m C)` for a uniform constant `C`. -/
theorem exists_isSigmaStar_ctOmegaTheory [ComputableLanguage L] {T : L.Theory}
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3)
    {m : ℕ} (hT : ∀ φ ∈ T, φ.IsSigmaStar m) :
    ∃ C : ℕ, ∀ ψ ∈ ctOmegaTheory T I β, ψ.IsSigmaStar (max m C) := by
  obtain ⟨C, hC⟩ := exists_isSigmaStar_ctOmegaAxioms I β
  refine ⟨C, fun ψ hψ ↦ ?_⟩
  rcases mem_ctOmegaTheory_iff.mp hψ with hBase | hAx
  · obtain ⟨φ, hφ, rfl⟩ := LHom.mem_onTheory.mp hBase
    have h1 := (ctStarDepth_onBoundedFormula (lhomBaseCtOmega L) φ).1
    have hφm := hT φ hφ; rw [isSigmaStar_iff] at hφm ⊢
    change sigmaStarDepth ((lhomBaseCtOmega L).onBoundedFormula φ) ≤ _; omega
  · exact (hC ψ hAx).mono (le_max_right m C)

end ComplexityBounds

/-! ### 3. Tarski Biconditionals, `HasTruthPredicateFor`, and Completeness -/

section TarskiAndCompleteness

universe w
variable {L : Language.{0, 0}}

private lemma realize_subst1' {L' : Language} {M : Type w} [L'.Structure M] {k : ℕ}
    (φ : L'.BoundedFormula Empty 1) (t : L'.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i; rfl)

private lemma realize_subst2' {L' : Language} {M : Type w} [L'.Structure M] {k : ℕ}
    (φ : L'.BoundedFormula Empty 2) (t₀ t₁ : L'.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_subst3' {L' : Language} {M : Type w} [L'.Structure M] {k : ℕ}
    (φ : L'.BoundedFormula Empty 3) (t₀ t₁ t₂ : L'.Term (Empty ⊕ Fin k))
    (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma isQF_onBoundedFormula {L₁ L₂ : Language} (g : L₁ →ᴸ L₂) {α : Type*} :
    ∀ {k : ℕ} {φ : L₁.BoundedFormula α k}, φ.IsQF → (g.onBoundedFormula φ).IsQF
  | _, .falsum, _ => .falsum | _, .equal _ _, _ => (IsAtomic.equal _ _).isQF
  | _, .rel _ _, _ => (IsAtomic.rel _ _).isQF
  | _, .imp _ _, h => by
    cases h with | of_isAtomic ha => cases ha | imp h1 h2 =>
      exact (isQF_onBoundedFormula g h1).imp (isQF_onBoundedFormula g h2)

private lemma realize_castLE_of_isQF {L' : Language} {M : Type w} [L'.Structure M] {α : Type*} :
    ∀ {m n : ℕ} (h : m ≤ n) {φ : L'.BoundedFormula α m}, φ.IsQF →
      ∀ (v : α → M) (xs : Fin n → M),
        (φ.castLE h).Realize v xs ↔ φ.Realize v (xs ∘ Fin.castLE h)
  | _, _, _, .falsum, _, _, _ => Iff.rfl
  | _, _, h, .equal t₁ t₂, _, v, xs => by
    have hs : Sum.elim v xs ∘ Sum.map _root_.id (Fin.castLE h) =
        Sum.elim v (xs ∘ Fin.castLE h) := funext fun | .inl _ => rfl | .inr _ => rfl
    simp only [BoundedFormula.castLE, BoundedFormula.Realize, Term.realize_relabel, hs]
  | _, _, h, .rel R ts, _, v, xs => by
    have hs : Sum.elim v xs ∘ Sum.map _root_.id (Fin.castLE h) =
        Sum.elim v (xs ∘ Fin.castLE h) := funext fun | .inl _ => rfl | .inr _ => rfl
    simp only [BoundedFormula.castLE, BoundedFormula.Realize, Term.realize_relabel,
      Function.comp_apply, hs]
  | _, _, h, .imp φ ψ, hqf, v, xs => by
    cases hqf with
    | of_isAtomic ha => cases ha
    | imp h1 h2 =>
      simp only [BoundedFormula.castLE, BoundedFormula.Realize,
        realize_castLE_of_isQF h h1 v xs, realize_castLE_of_isQF h h2 v xs]

private lemma realize_pairFormula_evalNumeral_iff {M : Type*} [Language.arithmetic.Structure M]
    [M ⊨ theoryR] (m n : ℕ) (p : M) :
    pairFormula.Realize Empty.elim ![evalNumeral M m, evalNumeral M n, p] ↔
      p = evalNumeral M (Nat.pair m n) := by
  let _ := zeroOfStructure M; let _ := oneOfStructure M; let _ := addOfStructure M
  let _ := mulOfStructure M; let _ := Arithmetic.leOfStructure M
  let _ := compatibleArithmeticOfStructure M
  have hlt :
      (evalNumeral M m ≤ evalNumeral M n ∧ ¬ evalNumeral M n ≤ evalNumeral M m) ↔
        m < n := by
    rw [Arithmetic.leOfStructure_le_iff, Arithmetic.leOfStructure_le_iff,
      evalNumeral_le_evalNumeral_iff, evalNumeral_le_evalNumeral_iff]; omega
  have hle : evalNumeral M n ≤ evalNumeral M m ↔ n ≤ m := by
    rw [Arithmetic.leOfStructure_le_iff, evalNumeral_le_evalNumeral_iff]
  have hm : ∀ a b : ℕ, evalNumeral M a * evalNumeral M b = evalNumeral M (a * b) :=
    evalNumeral_mul
  have ha : ∀ a b : ℕ, evalNumeral M a + evalNumeral M b = evalNumeral M (a + b) :=
    evalNumeral_add
  rw [pairFormula_def]
  simp only [Term.lt, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, Term.realize_le, BoundedFormula.realize_bdEqual, realize_add,
    realize_mul, Term.realize_var, Function.comp_apply, Sum.elim_inr, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [hlt, hle, hm, ha, hm, ha, ha, Nat.pair]; split_ifs with h
  · exact ⟨fun h1 ↦ h1.elim And.right fun ⟨hl, _⟩ ↦ absurd hl (Nat.not_le_of_lt h),
      fun hp ↦ Or.inl ⟨h, hp⟩⟩
  · exact ⟨fun h1 ↦ h1.elim (fun ⟨hl, _⟩ ↦ (h hl).elim) And.right,
      fun hp ↦ Or.inr ⟨Nat.le_of_not_lt h, hp⟩⟩

private lemma fin_snoc3 {M : Type*} (w x w' : M) :
    Fin.snoc (Fin.snoc ![w] x) w' = ![w, x, w'] := by ext i; fin_cases i <;> rfl

/-- **Structural Tarski Biconditional**: in every model `M ⊨ ctOmegaTheory T I β`,
`ctSatAtFormula I β n (ctCode φ) w` holds whenever `w` codes `xs` iff
`((lhomCtStage L n).onBoundedFormula φ).Realize Empty.elim xs`. -/
theorem realize_ctSatAtFormula_iff_of_models_ctOmegaTheory [ComputableLanguage L] {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hSeq : T.IsSequentialVia I β) {M : Type w} [Nonempty M] [(ctOmegaLanguage L).Structure M]
    [M ⊨ ctOmegaTheory T I β] (n : ℕ) :
    ∀ {k : ℕ} (φ : (ctStageLanguage L n).BoundedFormula Empty k) (xs : Fin k → M) (w : M),
      (∀ i : Fin k, (ctSeqAtNumeral I β i.1).Realize Empty.elim ![xs i, w]) →
      ((ctSatAtFormula I β n (ctCode φ)).Realize Empty.elim ![w] ↔
        ((lhomCtStage L n).onBoundedFormula φ).Realize Empty.elim xs) := by
  have hSeqω := hSeq.ctOmegaTheory
  let hV := hSeqω.interpretsVia_robinsonQ.validIn_of_models M
  let _ : Language.arithmetic.Structure _ := hV.quotientStructure
  have hIω := hV.interprets_quotient
  have hax : ∀ σ, IsCtOmegaAxiom I β σ → M ⊨ σ := fun σ hσ ↦
    Theory.realize_sentence_of_mem (ctOmegaTheory T I β) (mem_ctOmegaTheory_iff.mpr (Or.inr hσ))
  have hatom : ∀ {k : ℕ} (φ₀ : (ctStageLanguage L n).BoundedFormula Empty k), φ₀.IsQF →
      M ⊨ BoundedFormula.alls
        ((listInf (List.ofFn fun i : Fin k ↦
            (ctSeqAtNumeral I β i.1).substBound ![&(Fin.castSucc i), &(Fin.last k)])) ⟹
          ((ctSatAtFormula I β n (ctCode φ₀)).substBound ![&(Fin.last k)] ⇔
            (((lhomCtStage L n).onBoundedFormula φ₀).castLE (Nat.le_succ k)))) →
      ∀ (xs : Fin k → M) (w : M),
        (∀ i : Fin k, (ctSeqAtNumeral I β i.1).Realize Empty.elim ![xs i, w]) →
        ((ctSatAtFormula I β n (ctCode φ₀)).Realize Empty.elim ![w] ↔
          ((lhomCtStage L n).onBoundedFormula φ₀).Realize Empty.elim xs) := by
    intro k φ₀ hqf h xs w hw
    simp only [Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_imp,
      BoundedFormula.realize_listInf, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff, BoundedFormula.realize_iff,
      Subsingleton.elim (default : Empty → M) Empty.elim, realize_subst1', realize_subst2',
      Term.realize_var, Function.comp_apply, Sum.elim_inr] at h
    have heq := h (Fin.snoc xs w) fun i ↦ by rw [Fin.snoc_castSucc, Fin.snoc_last]; exact hw i
    simp only [Fin.snoc_last] at heq; rw [heq]
    rw [realize_castLE_of_isQF (Nat.le_succ k) (isQF_onBoundedFormula (lhomCtStage L n) hqf)]
    exact iff_of_eq <| congrArg (((lhomCtStage L n).onBoundedFormula φ₀).Realize Empty.elim)
      (funext fun i ↦ by
        change Fin.snoc (α := fun _ ↦ M) xs w i.castSucc = xs i
        rw [Fin.snoc_castSucc])
  intro k φ; induction φ with
  | @falsum k =>
    intro xs w _
    have h := hax _ (IsCtOmegaAxiom.falsum (I := I) (β := β) n k)
    simp only [Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
      BoundedFormula.realize_not] at h
    have hw0 := h w
    rw [show Fin.snoc (default : Fin 0 → M) w = ![w] from funext fun i ↦ by fin_cases i; rfl]
      at hw0
    exact ⟨fun hs ↦ (hw0 hs).elim, False.elim⟩
  | @equal k t₁ t₂ =>
    exact hatom (t₁ =' t₂) (IsAtomic.equal _ _).isQF
      (hax _ (IsCtOmegaAxiom.equal (I := I) (β := β) n k t₁ t₂))
  | @rel k l r ts =>
    exact hatom (BoundedFormula.rel r ts) (IsAtomic.rel _ _).isQF
      (hax _ (IsCtOmegaAxiom.rel (I := I) (β := β) n k l r ts))
  | @imp k φ ψ ih₁ ih₂ =>
    intro xs w hw
    have h := hax _ (IsCtOmegaAxiom.imp (I := I) (β := β) n k φ ψ)
    simp only [Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
      BoundedFormula.realize_iff, BoundedFormula.realize_imp] at h
    have hw' := h w
    rw [show Fin.snoc (default : Fin 0 → M) w = ![w] from funext fun i ↦ by fin_cases i; rfl]
      at hw'
    rw [hw', ih₁ xs w hw, ih₂ xs w hw]; rfl
  | @all k φ ih =>
    intro xs w hw
    have h := hax _ (IsCtOmegaAxiom.all (I := I) (β := β) n k φ)
    simp only [Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
      BoundedFormula.realize_iff, BoundedFormula.realize_imp, realize_subst3', realize_subst1',
      Term.realize_var, Function.comp_apply, Sum.elim_inr] at h
    have hw' := h w
    rw [show Fin.snoc (default : Fin 0 → M) w = ![w] from funext fun i ↦ by fin_cases i; rfl]
      at hw'
    change _ ↔ ∀ x : M,
      ((lhomCtStage L n).onBoundedFormula φ).Realize Empty.elim (Fin.snoc xs x)
    rw [hw']; refine ⟨fun hall x ↦ ?_, fun hall x w' hext ↦ ?_⟩
    · obtain ⟨w', hw's⟩ := exists_seqCode_ctSeqAtNumeral hSeqω (Fin.snoc xs x)
      have hext : (ctSeqExtendFormula I β k).Realize Empty.elim ![w, x, w'] := by
        rw [realize_ctSeqExtendFormula_iff]
        refine ⟨by simpa using hw's (Fin.last k), fun i y ↦ ?_⟩
        have hwi := hw's i.castSucc; simp only [Fin.val_castSucc, Fin.snoc_castSucc] at hwi
        exact ⟨fun hy ↦ (ctSeqAtNumeral_unique hIω hy (hw i)) ▸ hwi,
          fun hy ↦ (ctSeqAtNumeral_unique hIω hy hwi) ▸ hw i⟩
      have h1 := hall x w'; rw [fin_snoc3] at h1
      exact (ih (Fin.snoc xs x) w' hw's).mp (h1 hext)
    · rw [fin_snoc3] at hext
      have hext' := (realize_ctSeqExtendFormula_iff k w x w').mp hext
      let ys : Fin (k + 1) → M := Fin.snoc xs x
      have hw's : ∀ i : Fin (k + 1),
          (ctSeqAtNumeral I β i.1).Realize Empty.elim ![ys i, w'] := fun i ↦ by
        by_cases hi : i = Fin.last k
        · subst hi; simp only [Fin.val_last, ys, Fin.snoc_last]; exact hext'.1
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
          simp only [Fin.val_castSucc, ys, Fin.snoc_castSucc]; exact (hext'.2 j (xs j)).mp (hw j)
      exact (ih ys w' hw's).mpr (hall x)

/-- **Tarski Biconditionals for `ctOmegaTheory`**: in `ctOmegaTheory T I β` (for sequential `T`),
every `ctStageLanguage L n`-sentence `φ` is equivalent to `ctTruthSentence I β n φ`. -/
theorem models_ctOmegaTheory_iff_ctTruthSentence [ComputableLanguage L] {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hSeq : T.IsSequentialVia I β) (n : ℕ) (φ : (ctStageLanguage L n).Sentence) :
    ctOmegaTheory T I β ⊨ᵇ
      ((lhomCtStage L n).onSentence φ ⇔ ctTruthSentence I β n φ) := by
  rw [Theory.models_sentence_iff]; intro M
  have hSeqω := hSeq.ctOmegaTheory
  let Iω := I.onLHom (lhomBaseCtOmega L)
  let hV := hSeqω.interpretsVia_robinsonQ.validIn_of_models M
  let Q := Iω.InterpretedQuotient M hV.equivalence
  let _ : Language.arithmetic.Structure Q := hV.quotientStructure
  have hQ : Q ⊨ robinsonQ := hSeqω.interpretsVia_robinsonQ.models_quotient M
  have hR : Q ⊨ theoryR := models_theoryR_of_models_robinsonQ Q
  have hIω := hV.interprets_quotient
  rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_iff]
  change (M ⊨ (lhomCtStage L n).onSentence φ) ↔ M ⊨ ctTruthSentence I β n φ
  rw [ctTruthSentence_def, Iω.realize_atNumeral_iff hIω]
  have hsat : ∀ w : M, (ctSatAtFormula I β n (ctCode φ)).Realize Empty.elim ![w] ↔
      M ⊨ (lhomCtStage L n).onSentence φ := fun w ↦ by
    have h := realize_ctSatAtFormula_iff_of_models_ctOmegaTheory hSeq n φ Fin.elim0 w
      (fun i ↦ i.elim0)
    change _ ↔ ((lhomCtStage L n).onBoundedFormula φ).Realize default default
    simpa [Subsingleton.elim (default : Empty → M) Empty.elim,
      Subsingleton.elim (default : Fin 0 → M) Fin.elim0] using h
  refine ⟨fun hφ ↦ ?_, fun ⟨x, hx, hπx, hτ⟩ ↦ ?_⟩
  · obtain ⟨x, hx, hπx⟩ := hIω.surjOn_dom (evalNumeral Q (encodeSentence φ))
    obtain ⟨z₀, hz₀, hπz₀⟩ := hIω.surjOn_dom (evalNumeral Q 0)
    obtain ⟨z, hcode, hTz⟩ :=
      (realize_ctSatAtFormula_iff n (ctCode φ) z₀).mp ((hsat z₀).mpr hφ)
    obtain ⟨cm, hcm, hπcm, hcz0, hcz1⟩ := (realize_ctHasCodeFormula_iff hIω _ _ _).mp hcode
    refine ⟨x, hx, hπx, (realize_ctTruthFormula_iff hIω n hx).mpr
      ⟨z₀, cm, z, hz₀, hπz₀, hcm, ?_, hcz0, hcz1, hTz⟩⟩
    rw [hπz₀, hπx, hπcm, realize_pairFormula_evalNumeral_iff]; rfl
  · obtain ⟨z₀, c₀, z, _, hπz₀, hc₀, hpair, hs0, hs1, hTz⟩ :=
      (realize_ctTruthFormula_iff hIω n hx).mp hτ
    rw [hπz₀, hπx, realize_pairFormula_evalNumeral_iff] at hpair
    exact (hsat z₀).mp ((realize_ctSatAtFormula_iff n (ctCode φ) z₀).mpr
      ⟨z, (realize_ctHasCodeFormula_iff hIω _ _ _).mpr
        ⟨c₀, hc₀, hpair, hs0, hs1⟩, hTz⟩)

/-- `ctTruthFormula I β n` is a partial truth predicate for all stage-`n` sentences in
`ctOmegaTheory T I β` (`Theory.HasTruthPredicateFor`). -/
theorem hasTruthPredicateFor_ctOmegaTheory [ComputableLanguage L] {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hSeq : T.IsSequentialVia I β) (n : ℕ) :
    (ctOmegaTheory T I β).HasTruthPredicateFor (I.onLHom (lhomBaseCtOmega L))
      (Set.range (fun φ : (ctStageLanguage L n).Sentence ↦ (lhomCtStage L n).onSentence φ))
      (ctTruthFormula I β n) := by
  let Iω := I.onLHom (lhomBaseCtOmega L)
  refine ⟨(Iω.isExtensional_iff _ _).mpr (Theory.models_sentence_iff.2 fun M ↦ ?_), ?_⟩
  · let hV := hSeq.ctOmegaTheory.interpretsVia_robinsonQ.validIn_of_models M
    let _ : Language.arithmetic.Structure _ := hV.quotientStructure
    rw [SyntacticInterpretation.realize_extensionalitySentence_iff]; intro x y hx hy heq
    have hπ : hV.proj x = hV.proj y := (hV.interprets_quotient.eqFormula_iff hx hy).mp heq
    rw [realize_ctTruthFormula_iff hV.interprets_quotient n hx,
      realize_ctTruthFormula_iff hV.interprets_quotient n hy, hπ]
  · rintro _ ⟨φ, rfl⟩
    rw [encodeSentence_lhomCtStage]
    exact models_ctOmegaTheory_iff_ctTruthSentence hSeq n φ

/-- **Completeness Characterization (semantic form)**: any theory `V` entailing
`ctOmegaTheory T I β` is semantically equivalent to `ctOmegaTheory T I β` together with the
truth instances `ctTruthSentence I β n φ` for stage-`n` sentences `φ` entailed by `V`. -/
theorem ctOmegaTheory_union_truthEntailed_entails_iff [ComputableLanguage L] {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hSeq : T.IsSequentialVia I β) {V : (ctOmegaLanguage L).Theory}
    (hsub : ∀ ψ ∈ ctOmegaTheory T I β, V ⊨ᵇ ψ) (σ : (ctOmegaLanguage L).Sentence) :
    (ctOmegaTheory T I β ∪ {ψ | ∃ (n : ℕ) (φ : (ctStageLanguage L n).Sentence),
        (V ⊨ᵇ (lhomCtStage L n).onSentence φ) ∧
          ψ = ctTruthSentence I β n φ} ⊨ᵇ σ) ↔
      (V ⊨ᵇ σ) := by
  let A : (ctOmegaLanguage L).Theory := {ψ | ∃ (n : ℕ) (φ : (ctStageLanguage L n).Sentence),
    (V ⊨ᵇ (lhomCtStage L n).onSentence φ) ∧ ψ = ctTruthSentence I β n φ}
  refine ⟨fun hU ↦ Theory.models_of_models_theory (fun ψ hψ ↦ ?_) hU, fun hVσ ↦ ?_⟩
  · rcases hψ with hBase | ⟨n, φ, hφ, rfl⟩
    · exact hsub ψ hBase
    · have hbic := Theory.models_of_models_theory hsub
        (models_ctOmegaTheory_iff_ctTruthSentence hSeq n φ)
      exact Theory.models_sentence_iff.2 fun M ↦
        ((BoundedFormula.realize_iff).mp (hbic.realize_sentence M)).mp (hφ.realize_sentence M)
  · obtain ⟨n, φ, hφ⟩ := exists_ctStageLanguage_of_sentence σ
    have hmem : ctTruthSentence I β n φ ∈ A := ⟨n, φ, hφ.symm ▸ hVσ, rfl⟩
    have hbic := Theory.models_of_models_theory
      (fun _ h ↦ Theory.models_sentence_of_mem (T := ctOmegaTheory T I β ∪ A) (Or.inl h))
      (models_ctOmegaTheory_iff_ctTruthSentence hSeq n φ)
    have htr := Theory.models_sentence_of_mem (T := ctOmegaTheory T I β ∪ A) (Or.inr hmem)
    rw [← hφ]; exact Theory.models_sentence_iff.2 fun M ↦
      ((BoundedFormula.realize_iff).mp (hbic.realize_sentence M)).mpr (htr.realize_sentence M)

/-- **Completeness Characterization (deductively closed form)**: for a deductively closed
extension `V ⊇ ctOmegaTheory T I β`, `V` is axiomatized by `ctOmegaTheory T I β` together with
`ctTruthSentence I β n φ` for stage-`n` sentences `φ ∈ V`. -/
theorem ctOmegaTheory_union_ctTruthSentences_entails_iff [ComputableLanguage L] {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hSeq : T.IsSequentialVia I β) {V : (ctOmegaLanguage L).Theory}
    (hclosed : V.IsDeductivelyClosed) (hsub : ctOmegaTheory T I β ⊆ V)
    (σ : (ctOmegaLanguage L).Sentence) :
    (ctOmegaTheory T I β ∪ {ψ | ∃ (n : ℕ) (φ : (ctStageLanguage L n).Sentence),
        (lhomCtStage L n).onSentence φ ∈ V ∧ ψ = ctTruthSentence I β n φ} ⊨ᵇ σ) ↔
      (V ⊨ᵇ σ) := by
  have heq : {ψ | ∃ (n : ℕ) (φ : (ctStageLanguage L n).Sentence),
      (lhomCtStage L n).onSentence φ ∈ V ∧ ψ = ctTruthSentence I β n φ} =
      {ψ | ∃ (n : ℕ) (φ : (ctStageLanguage L n).Sentence),
        (V ⊨ᵇ (lhomCtStage L n).onSentence φ) ∧ ψ = ctTruthSentence I β n φ} :=
    Set.ext fun _ ↦
      ⟨fun ⟨n, φ, hm, he⟩ ↦ ⟨n, φ, Theory.models_sentence_of_mem hm, he⟩,
       fun ⟨n, φ, hent, he⟩ ↦ ⟨n, φ, hclosed _ hent, he⟩⟩
  rw [heq]; exact ctOmegaTheory_union_truthEntailed_entails_iff hSeq
    (fun _ hψ ↦ Theory.models_sentence_of_mem (hsub hψ)) σ

/-- **Bounded Axiomatizability of Extensions**: if `T` is sequential via quantifier-free `I` and
$\Sigma_1^*$ formula `β`, and every sentence in `T` is $\Sigma_m^*$, then every extension
`V` entailing `ctOmegaTheory T I β` is semantically equivalent to a $\Sigma_{\max m 6}^*$ theory.
-/
theorem exists_axiomatization_isSigmaStar_of_isComplete_ctOmegaTheory [ComputableLanguage L]
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    {β : L.BoundedFormula Empty 3} (hSeq : T.IsSequentialVia I β) (hI : I.IsQF)
    (hβ : β.IsSigmaStar 1) {m : ℕ} (hT : ∀ φ ∈ T, φ.IsSigmaStar m)
    {V : (ctOmegaLanguage L).Theory} (hsub : ∀ ψ ∈ ctOmegaTheory T I β, V ⊨ᵇ ψ) :
    ∃ U : (ctOmegaLanguage L).Theory,
      (∀ σ : (ctOmegaLanguage L).Sentence, (U ⊨ᵇ σ) ↔ (V ⊨ᵇ σ)) ∧
      (∀ ψ ∈ U, ψ.IsSigmaStar (max m 6)) := by
  refine ⟨ctOmegaTheory T I β ∪ {ψ | ∃ (n : ℕ) (φ : (ctStageLanguage L n).Sentence),
      (V ⊨ᵇ (lhomCtStage L n).onSentence φ) ∧ ψ = ctTruthSentence I β n φ},
    ctOmegaTheory_union_truthEntailed_entails_iff hSeq hsub, fun ψ hψ ↦ ?_⟩
  rcases hψ with hBase | ⟨n, φ, _, rfl⟩
  · exact isSigmaStar_ctOmegaTheory_of_isQF hI hβ hT ψ hBase
  · exact (isSigmaStar_ctTruthSentence_of_isQF I β hI hβ n φ).mono
      (le_trans (by omega : 2 ≤ 6) (le_max_right m 6))

end TarskiAndCompleteness

/-! ### 4. `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

/-- Standard Gödel $\beta$-formula oriented for `ctOmegaAxioms` (`&0 = y, &1 = i, &2 = w`). -/
def ctNatBeta : Language.arithmetic.BoundedFormula Empty 3 := betaFormula.substBound ![&2, &1, &0]

private lemma realize_ctNatBeta_iff (y i w : ℕ) :
    ctNatBeta.Realize Empty.elim ![y, i, w] ↔ Nat.beta w i = y := by
  rw [ctNatBeta, realize_subst3']; exact realize_betaFormula_iff w i y

private lemma isSigmaStar_ctNatBeta : ctNatBeta.IsSigmaStar 1 := by
  rw [ctNatBeta, isSigmaStar_iff, (ctStarDepth_substBound betaFormula ![&2, &1, &0]).1,
    betaFormula_def]
  have hp : sigmaStarDepth (pairFormula.substBound (m := 5) ![&3, &4, &0]) = 0 := by
    rw [(ctStarDepth_substBound pairFormula (m := 5) ![&3, &4, &0]).1,
      sigmaStarDepth_eq_zero_iff, pairFormula_def]
    exact (((IsAtomic.rel _ _).isQF.inf (IsAtomic.rel _ _).isQF.not).inf
      (IsAtomic.equal _ _).isQF).sup ((IsAtomic.rel _ _).isQF.inf (IsAtomic.equal _ _).isQF)
  simp only [bdExLe, Term.lt, Term.le, Relations.boundedFormula₂, Relations.boundedFormula,
    sigmaStarDepth_ex, sigmaStarDepth_inf, sigmaStarDepth_not, sigmaStarDepth_bdEqual,
    sigmaStarDepth_rel, piStarDepth_rel, hp]; omega

/-- Inductive truth step on `ℕ` defining `T_{n+1}` from `T_1, ..., T_n`. -/
def ctNatPredStep (n : ℕ) (P : Fin n → ℕ → Prop) (z : ℕ) : Prop :=
  ∃ (k : ℕ) (φ : (ctStageLanguage Language.arithmetic n).BoundedFormula Empty k),
    Nat.beta z 0 = ctCode φ ∧
    @BoundedFormula.Realize _ ℕ (ctExtendStructure ℕ P) Empty k φ Empty.elim
      (fun i : Fin k ↦ Nat.beta (Nat.beta z 1) i.1)

/-- Prefix table `Fin n → ℕ → Prop` of standard truth predicates `T_1, ..., T_n` on `ℕ`. -/
def ctNatFun : (n : ℕ) → Fin n → ℕ → Prop
  | 0 => fun j ↦ j.elim0
  | n + 1 => Fin.snoc (ctNatFun n) (ctNatPredStep n (ctNatFun n))

/-- Standard $(n+1)$-st compositional truth predicate $\mathsf{T}_{n+1}$ on `ℕ`. -/
def ctNatPred (n : ℕ) (z : ℕ) : Prop := ctNatFun (n + 1) (Fin.last n) z

private lemma ctNatPred_iff (n z : ℕ) : ctNatPred n z ↔ ctNatPredStep n (ctNatFun n) z := by
  simp [ctNatPred, ctNatFun, Fin.snoc]

private lemma ctNatFun_eq_ctNatPred : ∀ (n : ℕ) (j : Fin n), ctNatFun n j = ctNatPred j.1
  | 0, j => j.elim0
  | n + 1, j => Fin.lastCases rfl
      (fun i ↦ by simpa [ctNatFun, Fin.snoc_castSucc] using ctNatFun_eq_ctNatPred n i) j

/-- Canonical standard `(ctOmegaLanguage Language.arithmetic)`-structure on `ℕ`. -/
@[instance_reducible]
def ctOmegaNatStructure : (ctOmegaLanguage Language.arithmetic).Structure ℕ :=
  ctExtendStructure ℕ ctNatPred

private lemma mem_domSet_onLHom_id_nat {Idx : Type} (P : Idx → ℕ → Prop) (a : ℕ) :
    let _ : (ctExtendLanguage Language.arithmetic Idx).Structure ℕ :=
      ctExtendStructure (L := Language.arithmetic) ℕ P
    a ∈ ((SyntacticInterpretation.id Language.arithmetic).onLHom
      (lhomCtExtendBase Language.arithmetic Idx)).domSet ℕ := by
  let _ : (ctExtendLanguage Language.arithmetic Idx).Structure ℕ :=
    ctExtendStructure (L := Language.arithmetic) ℕ P
  have hid := SyntacticInterpretation.interprets_id (L := Language.arithmetic) ℕ
  have ha : a ∈ (SyntacticInterpretation.id Language.arithmetic).domSet ℕ :=
    let ⟨x, hx, hxa⟩ := hid.surjOn_dom a; hxa ▸ hx
  rw [SyntacticInterpretation.mem_domSet_iff, SyntacticInterpretation.onLHom_domFormula,
    LHom.realize_onBoundedFormula]
  exact (SyntacticInterpretation.mem_domSet_iff
    (I := SyntacticInterpretation.id Language.arithmetic) (a := a)).mp ha

private lemma interprets_onLHom_id_nat {Idx : Type} (P : Idx → ℕ → Prop) :
    @SyntacticInterpretation.Interprets (ctExtendLanguage Language.arithmetic Idx)
      Language.arithmetic ((SyntacticInterpretation.id Language.arithmetic).onLHom
        (lhomCtExtendBase Language.arithmetic Idx)) ℕ
      (ctExtendStructure (L := Language.arithmetic) ℕ P) ℕ _ _root_.id := by
  let _ : (ctExtendLanguage Language.arithmetic Idx).Structure ℕ :=
    ctExtendStructure (L := Language.arithmetic) ℕ P
  have hid := SyntacticInterpretation.interprets_id (L := Language.arithmetic) ℕ
  have hdom : ∀ b : ℕ, b ∈ (SyntacticInterpretation.id Language.arithmetic).domSet ℕ :=
    fun b ↦ let ⟨x, hx, hxb⟩ := hid.surjOn_dom b; hxb ▸ hx
  refine ⟨fun b ↦ ⟨b, mem_domSet_onLHom_id_nat P b, rfl⟩, fun {a₁ a₂} _ _ ↦ ?_,
    fun f zs y _ _ ↦ ?_, fun R zs _ ↦ ?_⟩
  · rw [SyntacticInterpretation.onLHom_eqFormula, LHom.realize_onBoundedFormula]
    exact hid.eqFormula_iff (hdom a₁) (hdom a₂)
  · rw [SyntacticInterpretation.onLHom_funFormula, LHom.realize_onBoundedFormula]
    exact hid.funFormula_iff f zs y (fun i ↦ hdom (zs i)) (hdom y)
  · rw [SyntacticInterpretation.onLHom_relFormula, LHom.realize_onBoundedFormula]
    exact hid.relFormula_iff R zs (fun i ↦ hdom (zs i))

private lemma realize_lhomCtStage_ctOmegaNat (n k : ℕ)
    (φ : (ctStageLanguage Language.arithmetic n).BoundedFormula Empty k) (xs : Fin k → ℕ) :
    @BoundedFormula.Realize _ ℕ ctOmegaNatStructure Empty k
        ((lhomCtStage Language.arithmetic n).onBoundedFormula φ) Empty.elim xs ↔
      @BoundedFormula.Realize _ ℕ (ctExtendStructure ℕ (ctNatFun n)) Empty k
        φ Empty.elim xs := by
  let _ : (ctStageLanguage Language.arithmetic n).Structure ℕ :=
    ctExtendStructure ℕ (ctNatFun n)
  let _ : (ctOmegaLanguage Language.arithmetic).Structure ℕ := ctOmegaNatStructure
  have hexp : @LHom.IsExpansionOn _ _ (lhomCtStage Language.arithmetic n) ℕ
      (ctExtendStructure ℕ (ctNatFun n)) ctOmegaNatStructure :=
    isExpansionOn_ctExtend_of_comp Fin.val ℕ (ctNatFun n) ctNatPred
      fun j a ↦ by rw [ctNatFun_eq_ctNatPred]
  exact LHom.realize_onBoundedFormula (lhomCtStage Language.arithmetic n) φ

private lemma nat_realize_ctSeqAtNumeral_iff (y i w : ℕ) :
    @BoundedFormula.Realize _ ℕ ctOmegaNatStructure Empty 2
        (ctSeqAtNumeral (SyntacticInterpretation.id Language.arithmetic) ctNatBeta i)
        Empty.elim ![y, w] ↔ Nat.beta w i = y := by
  let _ : (ctOmegaLanguage Language.arithmetic).Structure ℕ := ctOmegaNatStructure
  have hIω := interprets_onLHom_id_nat ctNatPred
  have hbeta : ∀ y' i',
      (extSeqFormula ((SyntacticInterpretation.id Language.arithmetic).onLHom
        (lhomBaseCtOmega Language.arithmetic))
        ((lhomBaseCtOmega Language.arithmetic).onBoundedFormula ctNatBeta)).Realize
        Empty.elim ![y', i', w] ↔ Nat.beta w i' = y' := fun y' i' ↦ by
    rw [realize_extSeqFormula_iff hIω (mem_domSet_onLHom_id_nat ctNatPred i')]
    simp [LHom.realize_onBoundedFormula, realize_ctNatBeta_iff]
  rw [realize_ctSeqAtNumeral_iff hIω i y w]
  refine ⟨fun ⟨im, _, hπ, he⟩ ↦ ?_, fun hy ↦ ⟨i, mem_domSet_onLHom_id_nat ctNatPred i,
    by rw [evalNumeral_nat]; rfl, (realize_ctSeqEntryFormula_iff y i w).mpr ⟨(hbeta y i).mpr hy,
      fun y' hy' ↦ ((hbeta y' i).mp hy').symm.trans hy⟩⟩⟩
  obtain ⟨h1, _⟩ := (realize_ctSeqEntryFormula_iff y im w).mp he
  have hπ' : im = i := by simpa [evalNumeral_nat] using hπ
  rw [← (hbeta y im).mp h1, hπ']

/-- Positive standard-model theorem: `(ℕ, ctOmegaNatStructure)` models all axioms of
`ctOmegaAxioms (SyntacticInterpretation.id Language.arithmetic) ctNatBeta`. -/
theorem nat_models_ctOmegaAxioms :
    @Theory.Model _ ℕ ctOmegaNatStructure
      (ctOmegaAxioms (SyntacticInterpretation.id Language.arithmetic) ctNatBeta) := by
  let _ : (ctOmegaLanguage Language.arithmetic).Structure ℕ := ctOmegaNatStructure
  have hIω := interprets_onLHom_id_nat ctNatPred
  have hseq := nat_realize_ctSeqAtNumeral_iff
  have hreal_v : ∀ {k : ℕ} (ψ : (ctOmegaLanguage Language.arithmetic).BoundedFormula Empty k)
      (v : Empty → ℕ) (xs : Fin k → ℕ), ψ.Realize v xs = ψ.Realize Empty.elim xs :=
    fun ψ v xs ↦ congrArg (fun f ↦ ψ.Realize f xs) (funext fun a ↦ a.elim)
  have hsnoc0 : ∀ (xs : Fin 0 → ℕ) (w : ℕ), Fin.snoc xs w = ![w] :=
    fun _ w ↦ funext fun i ↦ by fin_cases i; rfl
  have hsat : ∀ (n k : ℕ) (φ : (ctStageLanguage Language.arithmetic n).BoundedFormula Empty k)
      (w : ℕ), (ctSatAtFormula (SyntacticInterpretation.id Language.arithmetic) ctNatBeta n
        (ctCode φ)).Realize Empty.elim ![w] ↔
      ((lhomCtStage Language.arithmetic n).onBoundedFormula φ).Realize Empty.elim
        (fun i : Fin k ↦ Nat.beta w i.1) := fun n k φ w ↦ by
    rw [realize_ctSatAtFormula_iff n (ctCode φ) w]; refine ⟨?_, ?_⟩
    · rintro ⟨z, hcode, hTz⟩
      obtain ⟨cm, _, hπ, hz0, hz1⟩ :=
        (realize_ctHasCodeFormula_iff hIω (ctCode φ) w z).mp hcode
      have hz0' : Nat.beta z 0 = ctCode φ :=
        ((hseq cm 0 z).mp hz0).trans (by simpa [evalNumeral_nat] using hπ)
      have hz1' : Nat.beta z 1 = w := (hseq w 1 z).mp hz1
      obtain ⟨k', φ', hc', hR⟩ := (ctNatPred_iff n z).mp hTz
      have hk : k' = k := ctCode_eq_fst (hc'.symm.trans hz0')
      subst hk; obtain rfl := ctCode_inj_same.mp (hc'.symm.trans hz0')
      rw [realize_lhomCtStage_ctOmegaNat]; simpa [hz1'] using hR
    · intro hR; refine ⟨Nat.unbeta [ctCode φ, w], (realize_ctHasCodeFormula_iff hIω _ w _).mpr
        ⟨ctCode φ, mem_domSet_onLHom_id_nat ctNatPred _, by rw [evalNumeral_nat]; rfl,
          (hseq _ 0 _).mpr (Nat.beta_unbeta_coe [ctCode φ, w] ⟨0, by simp⟩),
          (hseq _ 1 _).mpr (Nat.beta_unbeta_coe [ctCode φ, w] ⟨1, by simp⟩)⟩, ?_⟩
      refine (ctNatPred_iff n _).mpr
        ⟨k, φ, Nat.beta_unbeta_coe [ctCode φ, w] ⟨0, by simp⟩, ?_⟩
      rw [← realize_lhomCtStage_ctOmegaNat]
      simpa [Nat.beta_unbeta_coe [ctCode φ, w] ⟨1, by simp⟩] using hR
  have hatom : ∀ (n k : ℕ)
      (φ₀ : (ctStageLanguage Language.arithmetic n).BoundedFormula Empty k),
      φ₀.IsQF → ℕ ⊨ BoundedFormula.alls
        ((listInf (List.ofFn fun i : Fin k ↦
            (ctSeqAtNumeral (SyntacticInterpretation.id Language.arithmetic)
              ctNatBeta i.1).substBound ![&(Fin.castSucc i), &(Fin.last k)])) ⟹
          ((ctSatAtFormula (SyntacticInterpretation.id Language.arithmetic) ctNatBeta n
              (ctCode φ₀)).substBound ![&(Fin.last k)] ⇔
            (((lhomCtStage Language.arithmetic n).onBoundedFormula φ₀).castLE
              (Nat.le_succ k)))) := by
    intro n k φ₀ hqf
    simp only [Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_imp,
      BoundedFormula.realize_listInf, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff, BoundedFormula.realize_iff]
    intro xs hxs
    have hw : (fun i : Fin k ↦ Nat.beta (xs (Fin.last k)) i.1) = xs ∘ Fin.castSucc :=
      funext fun i ↦ by
        have hxi := hxs i
        rw [hreal_v] at hxi
        simp only [realize_subst2', Function.comp_apply, Term.realize_var, Sum.elim_inr] at hxi
        exact (hseq (xs i.castSucc) i.1 (xs (Fin.last k))).mp hxi
    rw [hreal_v ((ctSatAtFormula _ _ _ _).substBound _),
      hreal_v (((lhomCtStage Language.arithmetic n).onBoundedFormula φ₀).castLE _),
      realize_subst1', realize_castLE_of_isQF (Nat.le_succ k)
        (isQF_onBoundedFormula (lhomCtStage Language.arithmetic n) hqf)]
    simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr,
      hsat n k φ₀ (xs (Fin.last k)), hw]; rfl
  rw [ctOmegaAxioms_def, Theory.model_iff]; intro σ hσ; induction hσ with
  | falsum n k =>
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_not]
    intro w h
    rw [hsnoc0, hreal_v] at h
    exact (hsat n k ⊥ w).mp h
  | equal n k t₁ t₂ => exact hatom n k (t₁ =' t₂) (IsAtomic.equal _ _).isQF
  | rel n k _ r ts => exact hatom n k (BoundedFormula.rel r ts) (IsAtomic.rel _ _).isQF
  | imp n k φ ψ =>
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_iff, BoundedFormula.realize_imp]
    intro w
    rw [hsnoc0, hreal_v (ctSatAtFormula _ _ _ (ctCode (φ ⟹ ψ))),
      hreal_v (ctSatAtFormula _ _ _ (ctCode φ)), hreal_v (ctSatAtFormula _ _ _ (ctCode ψ)),
      hsat n k (φ ⟹ ψ) w, hsat n k φ w, hsat n k ψ w]; rfl
  | all n k φ =>
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_iff, BoundedFormula.realize_imp]
    intro w
    rw [hsnoc0, hreal_v, hsat n k φ.all w]
    change (∀ x : ℕ, ((lhomCtStage Language.arithmetic n).onBoundedFormula φ).Realize
        Empty.elim (Fin.snoc (fun i : Fin k ↦ Nat.beta w i.1) x)) ↔ _
    refine ⟨fun hall x w' hext ↦ ?_, fun hall x ↦ ?_⟩
    · rw [hreal_v] at hext ⊢
      simp only [realize_subst3', realize_subst1', Function.comp_apply, Term.realize_var,
        Sum.elim_inr, fin_snoc3] at hext ⊢
      have hext' := (realize_ctSeqExtendFormula_iff k w x w').mp hext
      have hvec : (fun j : Fin (k + 1) ↦ Nat.beta w' j.1) =
          Fin.snoc (fun i : Fin k ↦ Nat.beta w i.1) x := funext <|
        Fin.lastCases (by simpa using (hseq x k w').mp hext'.1) fun i ↦ by
          simpa [Fin.snoc_castSucc] using (hseq (Nat.beta w i.1) i.1 w').mp
            ((hext'.2 i (Nat.beta w i.1)).mp ((hseq _ _ _).mpr rfl))
      simpa [hsat n (k + 1) φ w', hvec] using hall x
    · let xs' : Fin (k + 1) → ℕ := Fin.snoc (fun i : Fin k ↦ Nat.beta w i.1) x
      let w' := Nat.unbeta (List.ofFn xs')
      have hw' : ∀ j : Fin (k + 1), Nat.beta w' j.1 = xs' j := fun j ↦ by
        refine (Nat.beta_unbeta_coe (List.ofFn xs')
          ⟨j.1, (List.length_ofFn (f := xs')).symm ▸ j.isLt⟩).trans ?_
        simp only [Fin.getElem_fin, List.getElem_ofFn]
      have hext : (ctSeqExtendFormula (SyntacticInterpretation.id Language.arithmetic)
          ctNatBeta k).Realize Empty.elim ![w, x, w'] := by
        rw [realize_ctSeqExtendFormula_iff]
        refine ⟨(hseq x k w').mpr (by simpa [xs'] using hw' (Fin.last k)), fun i y ↦ ?_⟩
        rw [hseq y i.1 w, hseq y i.1 w']
        have hwi := hw' i.castSucc; simp only [Fin.val_castSucc, xs', Fin.snoc_castSucc] at hwi
        rw [hwi]
      have hsat' := hall x w'
      rw [hreal_v, hreal_v ((ctSatAtFormula _ _ _ _).substBound _)] at hsat'
      simp only [realize_subst3', realize_subst1', Function.comp_apply, Term.realize_var,
        Sum.elim_inr, fin_snoc3] at hsat'
      simpa [hsat n (k + 1) φ w', show (fun j : Fin (k + 1) ↦ Nat.beta w' j.1) = xs' from
        funext hw'] using hsat' hext

/-- Finite bounded sequential arithmetic base theory `robinsonQ` plus Pudlák's sequence-extension
axiom for `ctNatBeta`. -/
def ctBaseArithTheory : Language.arithmetic.Theory :=
  robinsonQ ∪
    {pudlakSeqExtensionSentence (SyntacticInterpretation.id Language.arithmetic) ctNatBeta}

/-- Standard `ℕ` models `ctBaseArithTheory`. -/
theorem nat_models_ctBaseArithTheory : ℕ ⊨ ctBaseArithTheory := by
  rw [ctBaseArithTheory, Theory.model_iff]; rintro σ (hQ | rfl)
  · exact Theory.realize_sentence_of_mem robinsonQ hQ
  · rw [realize_pudlakSeqExtensionSentence_iff (SyntacticInterpretation.interprets_id ℕ)]
    intro w x k
    let xs : Fin (k + 1) → ℕ := fun i ↦ if i.1 < k then Nat.beta w i.1 else x
    refine ⟨Nat.unbeta (List.ofFn xs), fun i y _ _ hle ↦ ?_⟩
    have hle' : i ≤ k := (relMap_le ![i, k]).mp hle
    have hk := Nat.beta_unbeta_coe (List.ofFn xs) ⟨i, by simp; omega⟩
    simp only [List.getElem_ofFn, Fin.getElem_fin, xs] at hk
    rw [realize_ctNatBeta_iff, realize_ctNatBeta_iff]
    simp only [relMap_le, Matrix.cons_val_zero, Matrix.cons_val_one, id_eq, ← lt_iff_le_not_ge]
    rcases lt_or_eq_of_le hle' with hlt | heq
    · simp only [hlt, ↓reduceIte] at hk
      simp only [hlt, true_and, ne_of_lt hlt, false_and, or_false]; rw [hk]
    · subst heq; simp only [lt_irrefl, ↓reduceIte] at hk
      simp only [lt_self_iff_false, false_and, true_and, false_or]; rw [hk, eq_comm]

/-- `ctBaseArithTheory` is sequential via `(id, ctNatBeta)`. -/
theorem isSequentialVia_ctBaseArithTheory :
    ctBaseArithTheory.IsSequentialVia (SyntacticInterpretation.id Language.arithmetic) ctNatBeta :=
  ⟨(Theory.InterpretsVia.id robinsonQ).mono_left Set.subset_union_left,
   Theory.models_sentence_of_mem (T := ctBaseArithTheory) (Set.mem_union_right _ rfl)⟩

/-- Every axiom of `ctBaseArithTheory` has quantifier-alternation complexity `IsSigmaStar 5`. -/
theorem isSigmaStar_ctBaseArithTheory : ∀ φ ∈ ctBaseArithTheory, φ.IsSigmaStar 5 := by
  rintro φ (hQ | rfl)
  · rw [robinsonQ_def] at hQ
    rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [isSigmaStar_iff]
      simp only [BoundedFormula.iff, Term.le, Relations.boundedFormula₂, Relations.boundedFormula,
        sigmaStarDepth_all, sigmaStarDepth_ex, sigmaStarDepth_bdEqual, sigmaStarDepth_rel,
        piStarDepth_all, piStarDepth_ex, piStarDepth_inf, piStarDepth_sup, piStarDepth_imp,
        piStarDepth_not, piStarDepth_bdEqual, piStarDepth_rel]
      omega
  · rw [pudlakSeqExtensionSentence_def, isSigmaStar_iff]
    have hI : (SyntacticInterpretation.id Language.arithmetic).IsQF :=
      SyntacticInterpretation.isQF_id
    have hI0 := ctStarBounded_of_isQF hI
    have hrel : ∀ {r} (R : Language.arithmetic.Relations r),
        sigmaStarDepth ((SyntacticInterpretation.id Language.arithmetic).relFormula R) ≤ 0 ∧
        piStarDepth ((SyntacticInterpretation.id Language.arithmetic).relFormula R) ≤ 0 :=
      fun R ↦ isQF_ctStarDepth_le_zero (hI.rel_isQF R)
    have hle1 := (ctStarDepth_translateFormula_of_isQF hI0 hrel
      (Term.le (&0 : Language.arithmetic.Term (Empty ⊕ Fin 2)) (&1))
      (IsAtomic.rel _ _).isQF).1
    have hlt1 := (ctStarDepth_translateFormula_of_isQF hI0 hrel
      (Term.lt (&0 : Language.arithmetic.Term (Empty ⊕ Fin 2)) (&1))
      ((IsAtomic.rel _ _).isQF.inf (IsAtomic.rel _ _).isQF.not)).1
    have hle_b := ctStarDepth_bound
      ((SyntacticInterpretation.id Language.arithmetic).translateFormula false
        (Term.le (&0 : Language.arithmetic.Term (Empty ⊕ Fin 2)) (&1)))
    have hlt_b := ctStarDepth_bound
      ((SyntacticInterpretation.id Language.arithmetic).translateFormula false
        (Term.lt (&0 : Language.arithmetic.Term (Empty ⊕ Fin 2)) (&1)))
    have hs_le := ctStarDepth_substBound
      ((SyntacticInterpretation.id Language.arithmetic).translateFormula false
        (Term.le (&0 : Language.arithmetic.Term (Empty ⊕ Fin 2)) (&1))) (m := 6) ![&4, &2]
    have hs_lt := ctStarDepth_substBound
      ((SyntacticInterpretation.id Language.arithmetic).translateFormula false
        (Term.lt (&0 : Language.arithmetic.Term (Empty ⊕ Fin 2)) (&1))) (m := 6) ![&4, &2]
    have hd2 := ctStarDepth_relabelVars_le (α := Empty) (k := 6) (fun _ ↦ Sum.inr (2 : Fin 6))
      (SyntacticInterpretation.id Language.arithmetic).domFormula
    have hd4 := ctStarDepth_relabelVars_le (α := Empty) (k := 6) (fun _ ↦ Sum.inr (4 : Fin 6))
      (SyntacticInterpretation.id Language.arithmetic).domFormula
    have heq24 := ctStarDepth_relabelVars_le (α := Empty) (k := 6)
      (Fin.cases (Sum.inr (4 : Fin 6)) fun _ ↦ Sum.inr 2)
      (SyntacticInterpretation.id Language.arithmetic).eqFormula
    have hdom0 := hI0.1; have heq0 := hI0.2.1
    have hβ1 : sigmaStarDepth ctNatBeta ≤ 1 := (isSigmaStar_iff _ _).mp isSigmaStar_ctNatBeta
    have hβb := ctStarDepth_bound ctNatBeta
    have hb1 := ctStarDepth_substBound ctNatBeta (m := 6) ![&5, &4, &3]
    have hb0 := ctStarDepth_substBound ctNatBeta (m := 6) ![&5, &4, &0]
    simp only [BoundedFormula.iff, sigmaStarDepth_all, piStarDepth_all, piStarDepth_ex,
      piStarDepth_imp, sigmaStarDepth_inf, piStarDepth_inf, sigmaStarDepth_sup, piStarDepth_sup,
      sigmaStarDepth_bdEqual, piStarDepth_bdEqual]; omega

/-- Positive `[Nontrivial]` witness: `ℕ` with `ctOmegaNatStructure` is a nontrivial model of a
complete, sequential, infinite-language `ctOmegaTheory` over `ℕ`. -/
theorem exists_nontrivial_complete_ctOmegaTheory_model :
    ∃ (S : (ctOmegaLanguage Language.arithmetic).Structure ℕ)
      (V : (ctOmegaLanguage Language.arithmetic).Theory),
      Nontrivial ℕ ∧
      Infinite (Σ k, (ctOmegaLanguage Language.arithmetic).Relations k) ∧
      @Theory.Model _ ℕ S V ∧ V.IsComplete ∧ V.IsSequential ∧
      (ctOmegaTheory (Language.arithmetic.completeTheory ℕ)
        (SyntacticInterpretation.id Language.arithmetic) ctNatBeta ⊆ V) := by
  let _ : (ctOmegaLanguage Language.arithmetic).Structure ℕ := ctOmegaNatStructure
  have hNatBase : ℕ ⊨ ctBaseArithTheory := nat_models_ctBaseArithTheory
  have hModAx : ℕ ⊨ ctOmegaAxioms (SyntacticInterpretation.id Language.arithmetic) ctNatBeta :=
    nat_models_ctOmegaAxioms
  have hSub : ctOmegaTheory (Language.arithmetic.completeTheory ℕ)
      (SyntacticInterpretation.id Language.arithmetic) ctNatBeta ⊆
      (ctOmegaLanguage Language.arithmetic).completeTheory ℕ := by
    intro σ hσ; rcases mem_ctOmegaTheory_iff.mp hσ with hBase | hAx
    · obtain ⟨φ, hφ, rfl⟩ := LHom.mem_onTheory.mp hBase
      exact Language.mem_completeTheory.mpr
        ((LHom.realize_onSentence (M := ℕ) (lhomBaseCtOmega Language.arithmetic) φ).mpr
          (Language.mem_completeTheory.mp hφ))
    · exact Language.mem_completeTheory.mpr (Theory.realize_sentence_of_mem _ hAx)
  have hSeqT : (Language.arithmetic.completeTheory ℕ).IsSequentialVia
      (SyntacticInterpretation.id Language.arithmetic) ctNatBeta :=
    isSequentialVia_ctBaseArithTheory.mono fun σ hσ ↦
      Language.mem_completeTheory.mpr (Theory.realize_sentence_of_mem ctBaseArithTheory hσ)
  exact ⟨ctOmegaNatStructure, (ctOmegaLanguage Language.arithmetic).completeTheory ℕ,
    inferInstance, infinite_relations_ctOmegaLanguage _, inferInstance,
    Language.completeTheory.isComplete _ ℕ,
    (Theory.IsSequential.ctOmegaTheory hSeqT).mono hSub, hSub⟩

/-- Positive `[Nontrivial]` witness: over the infinite language
`ctOmegaLanguage Language.arithmetic`, there exists a complete sequential theory `V` (modeled by
`[Nontrivial]` `ℕ`) axiomatized by a theory `U` of bounded quantifier-alternation depth
`IsSigmaStar 6`. -/
theorem exists_nontrivial_complete_bounded_ctOmega_extension :
    ∃ (S : (ctOmegaLanguage Language.arithmetic).Structure ℕ)
      (V U : (ctOmegaLanguage Language.arithmetic).Theory),
      Nontrivial ℕ ∧
      Infinite (Σ k, (ctOmegaLanguage Language.arithmetic).Relations k) ∧
      @Theory.Model _ ℕ S V ∧ V.IsComplete ∧ V.IsSequential ∧
      (∀ σ : (ctOmegaLanguage Language.arithmetic).Sentence, (U ⊨ᵇ σ) ↔ (V ⊨ᵇ σ)) ∧
      (∀ ψ ∈ U, ψ.IsSigmaStar 6) := by
  let _ : (ctOmegaLanguage Language.arithmetic).Structure ℕ := ctOmegaNatStructure
  let V := (ctOmegaLanguage Language.arithmetic).completeTheory ℕ
  have hsub : ctOmegaTheory ctBaseArithTheory (SyntacticInterpretation.id Language.arithmetic)
      ctNatBeta ⊆ V := by
    intro σ hσ; rcases mem_ctOmegaTheory_iff.mp hσ with hBase | hAx
    · obtain ⟨φ, hφ, rfl⟩ := LHom.mem_onTheory.mp hBase
      exact Language.mem_completeTheory.mpr
        ((LHom.realize_onSentence (M := ℕ) (lhomBaseCtOmega Language.arithmetic) φ).mpr
          (@Theory.realize_sentence_of_mem _ ℕ _ _ nat_models_ctBaseArithTheory _ hφ))
    · exact Language.mem_completeTheory.mpr
        (@Theory.realize_sentence_of_mem _ ℕ _ _ nat_models_ctOmegaAxioms _ hAx)
  obtain ⟨U, hUV, hU6⟩ := exists_axiomatization_isSigmaStar_of_isComplete_ctOmegaTheory
    isSequentialVia_ctBaseArithTheory SyntacticInterpretation.isQF_id
    isSigmaStar_ctNatBeta isSigmaStar_ctBaseArithTheory
    fun _ hψ ↦ Theory.models_sentence_of_mem (hsub hψ)
  refine ⟨ctOmegaNatStructure, V, U, inferInstance, infinite_relations_ctOmegaLanguage _,
    inferInstance, Language.completeTheory.isComplete _ ℕ,
    (Theory.IsSequential.ctOmegaTheory isSequentialVia_ctBaseArithTheory).mono hsub, hUV, ?_⟩
  simpa using hU6

/-- Negative `[Nontrivial]` witness for `ctOmegaAxioms`: equipping `ℕ` with everywhere-false
truth predicates `fun _ _ ↦ False` fails `ctOmegaAxioms`. -/
theorem exists_nontrivial_not_models_ctOmegaAxioms :
    ∃ (S : (ctOmegaLanguage Language.arithmetic).Structure ℕ), Nontrivial ℕ ∧
      ¬ @Theory.Model _ ℕ S
        (ctOmegaAxioms (SyntacticInterpretation.id Language.arithmetic) ctNatBeta) := by
  let S : (ctOmegaLanguage Language.arithmetic).Structure ℕ :=
    ctExtendStructure (L := Language.arithmetic) ℕ fun _ _ ↦ False
  refine ⟨S, inferInstance, fun hMod ↦ ?_⟩
  let _ : (ctOmegaLanguage Language.arithmetic).Structure ℕ := S
  let zTerm : (ctStageLanguage Language.arithmetic 0).Term (Empty ⊕ Fin 0) :=
    (lhomBaseCtStage Language.arithmetic 0).onTerm 0
  have hax := @Theory.realize_sentence_of_mem _ ℕ S _ hMod _
    (IsCtOmegaAxiom.equal (L := Language.arithmetic)
      (I := SyntacticInterpretation.id Language.arithmetic) (β := ctNatBeta) 0 0 zTerm zTerm)
  simp only [Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_imp,
    BoundedFormula.realize_listInf, List.mem_ofFn, BoundedFormula.realize_iff] at hax
  have hrhs : ((((lhomCtStage Language.arithmetic 0).onBoundedFormula
      (zTerm =' zTerm)).castLE (Nat.le_succ 0))).Realize default (![0] : Fin 1 → ℕ) := by
    rw [realize_castLE_of_isQF (Nat.le_succ 0)
      (isQF_onBoundedFormula (lhomCtStage Language.arithmetic 0) (IsAtomic.equal _ _).isQF)]
    rfl
  have h0 := (hax ![0] fun _ h ↦ absurd h (by rintro ⟨i, _⟩; exact i.elim0)).mpr hrhs
  have hreal_v : ∀ {k : ℕ} (ψ : (ctOmegaLanguage Language.arithmetic).BoundedFormula Empty k)
      (v : Empty → ℕ) (xs : Fin k → ℕ), ψ.Realize v xs = ψ.Realize Empty.elim xs :=
    fun ψ v xs ↦ congrArg (fun f ↦ ψ.Realize f xs) (funext fun a ↦ a.elim)
  rw [hreal_v] at h0
  simp only [realize_substBound] at h0
  rw [show (fun i : Fin 1 ↦ _) = ![0] from funext fun i ↦ by fin_cases i; rfl] at h0
  rw [realize_ctSatAtFormula_iff 0 _ 0] at h0
  obtain ⟨_, _, hF⟩ := h0
  exact hF

/-- Negative `[Nontrivial]` witness for sequentiality over `ctOmegaLanguage`: the complete theory
of `Fin 2` in `ctOmegaLanguage Language.empty` is not sequential. -/
theorem not_isSequential_ctOmegaCompleteTheory_fin_two :
    ∃ (S : (ctOmegaLanguage Language.empty).Structure (Fin 2)), Nontrivial (Fin 2) ∧
      ¬ (@Language.completeTheory (ctOmegaLanguage Language.empty) (Fin 2) S).IsSequential := by
  let S : (ctOmegaLanguage Language.empty).Structure (Fin 2) :=
    @ctExtendStructure Language.empty ℕ (Fin 2) Language.emptyStructure (fun _ _ ↦ False)
  refine ⟨S, inferInstance, fun hSeq ↦ ?_⟩
  let _ : (ctOmegaLanguage Language.empty).Structure (Fin 2) := S
  obtain ⟨I, hI⟩ := hSeq.interprets_theoryR
  have hV := hI.validIn_of_models (Fin 2)
  let Q := I.InterpretedQuotient (Fin 2) hV.equivalence
  let _ : Language.arithmetic.Structure Q := hV.quotientStructure
  have hQ : Q ⊨ theoryR := hI.models_quotient (Fin 2)
  have hFin : Finite Q := Finite.of_surjective (I.quotientMk hV.equivalence) Quotient.mk_surjective
  have hInf : Infinite Q := Infinite.of_injective _ (evalNumeral_injective (M := Q))
  exact not_finite Q

end Witnesses

end FirstOrder.Language
