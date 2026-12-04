module

public import PaperLib.ModelTheory.Arithmetic.GodelCoding

/-!
# Semantic Independence, Tarski's Theorem, and Gödel's First Incompleteness Theorem

This module develops general first-order semantic independence
`FirstOrder.Language.Theory.IsSemanticallyIndependent` over arbitrary first-order languages `L`
(with concrete positive and negative witnesses on `FirstOrder.Arithmetic.paMinusTheory`), proves
the Gödel–Carnap Diagonal Lemma in `FirstOrder.Language.arithmetic` (including its
$\Sigma_1$-preserving refinement), deduces Tarski's Undefinability of Truth and the Church–Tarski
non-RE theorem for true arithmetic codes, and establishes Gödel's First Incompleteness Theorem for
every sound theory `T : Language.arithmetic.Theory` whose theorem-code set `theoremCodes T` is
computably enumerable (`REPred`).

## Main declarations

- `FirstOrder.Language.Theory.IsSemanticallyIndependent`,
  `FirstOrder.Language.Theory.isSemanticallyIndependent_def`,
  `FirstOrder.Language.Theory.isSemanticallyIndependent_iff`,
  `FirstOrder.Language.Theory.isSemanticallyIndependent_iff_satisfiable_extensions`,
  `FirstOrder.Language.Theory.isSemanticallyIndependent_of_models_and_not_models`,
  `FirstOrder.Language.Theory.IsSemanticallyIndependent.isSatisfiable`,
  `FirstOrder.Language.Theory.IsSemanticallyIndependent.not_isComplete`,
  `FirstOrder.Language.Theory.IsSemanticallyIndependent.symm`,
  `FirstOrder.Language.Theory.isSemanticallyIndependent_not_iff`,
  `FirstOrder.Language.Theory.not_isSemanticallyIndependent_of_mem`,
  `FirstOrder.Language.Theory.not_isSemanticallyIndependent_top`,
  `FirstOrder.Language.Theory.not_isSemanticallyIndependent_bot`:
  general first-order semantic independence API.
- `FirstOrder.Arithmetic.paMinusTheory_isSemanticallyIndependent_paritySentence`,
  `FirstOrder.Arithmetic.not_paMinusTheory_isSemanticallyIndependent_top`:
  concrete positive and negative witnesses of semantic independence over `paMinusTheory`.
- `FirstOrder.Arithmetic.exists_diagonal_fixedPoint`,
  `FirstOrder.Arithmetic.exists_diagonal_fixedPoint_isOrderSigma1`:
  Gödel–Carnap Diagonal Lemma and its $\Sigma_1$-preserving refinement.
- `FirstOrder.Arithmetic.not_exists_truth_formula`,
  `FirstOrder.Arithmetic.not_rePred_trueArithmetic_codes`:
  Tarski's Undefinability of Truth and non-computable-enumerability of true arithmetic codes.
- `FirstOrder.Arithmetic.theoremCodes`, `FirstOrder.Arithmetic.theoremCodes_def`,
  `FirstOrder.Arithmetic.theoremCodes_iff`,
  `FirstOrder.Arithmetic.theoremCodes_encodeSentence_iff`,
  `FirstOrder.Arithmetic.theoremCodes_encodeSentence_top`,
  `FirstOrder.Arithmetic.not_theoremCodes_encodeSentence_bot`,
  `FirstOrder.Arithmetic.exists_godel_sentence_of_re_sound`,
  `FirstOrder.Arithmetic.godel_first_incompleteness_of_re_sound`,
  `FirstOrder.Arithmetic.not_isComplete_of_re_sound`,
  `FirstOrder.Arithmetic.not_rePred_theoremCodes_of_isComplete_sound`:
  Gödel's First Incompleteness Theorem for sound computably enumerable arithmetic theories.
-/

@[expose] public section

namespace FirstOrder.Language.Theory

/-! ### 1. General First-Order Semantic Independence -/

section SemanticIndependence

variable {L : Language} {T : L.Theory} {φ : L.Sentence}

/-- A sentence `φ` is *semantically independent* of a first-order theory `T` if neither `φ` nor
its negation `∼φ` is semantically entailed by `T`. -/
def IsSemanticallyIndependent (T : L.Theory) (φ : L.Sentence) : Prop :=
  ¬ (T ⊨ᵇ φ) ∧ ¬ (T ⊨ᵇ ∼φ)

/-- Definitional equation unfolding `Theory.IsSemanticallyIndependent`. -/
theorem isSemanticallyIndependent_def (T : L.Theory) (φ : L.Sentence) :
    T.IsSemanticallyIndependent φ = (¬ (T ⊨ᵇ φ) ∧ ¬ (T ⊨ᵇ ∼φ)) := rfl

/-- Unfolding characterization of `Theory.IsSemanticallyIndependent`. -/
@[grind =]
theorem isSemanticallyIndependent_iff :
    T.IsSemanticallyIndependent φ ↔ ¬ (T ⊨ᵇ φ) ∧ ¬ (T ⊨ᵇ ∼φ) := Iff.rfl

/-- Double negation preserves semantic entailment `T ⊨ᵇ ·`. -/
@[simp]
theorem models_not_not_iff : (T ⊨ᵇ ∼∼φ) ↔ (T ⊨ᵇ φ) := by
  simp only [models_sentence_iff, Sentence.realize_not, Classical.not_not]

private lemma isSatisfiable_insert_not_not_iff :
    (insert (∼∼φ) T).IsSatisfiable ↔ (insert φ T).IsSatisfiable := by
  constructor
  · rintro ⟨M⟩
    have hM : M ⊨ insert φ T := by
      rw [model_iff]
      intro ψ hψ
      rcases Set.mem_insert_iff.mp hψ with rfl | hT
      · have hnn : M ⊨ ∼∼ψ := realize_sentence_of_mem (insert (∼∼ψ) T) (Set.mem_insert _ _)
        simpa [Sentence.realize_not] using hnn
      · exact realize_sentence_of_mem (insert (∼∼φ) T) (Set.mem_insert_of_mem _ hT)
    exact Model.isSatisfiable M
  · rintro ⟨M⟩
    have hM : M ⊨ insert (∼∼φ) T := by
      rw [model_iff]
      intro ψ hψ
      rcases Set.mem_insert_iff.mp hψ with rfl | hT
      · have hφ : M ⊨ φ := realize_sentence_of_mem (insert φ T) (Set.mem_insert _ _)
        simpa [Sentence.realize_not] using hφ
      · exact realize_sentence_of_mem (insert φ T) (Set.mem_insert_of_mem _ hT)
    exact Model.isSatisfiable M

/-- A sentence `φ` is semantically independent of `T` if and only if both `insert φ T` and
`insert (∼φ) T` are satisfiable. -/
theorem isSemanticallyIndependent_iff_satisfiable_extensions :
    T.IsSemanticallyIndependent φ ↔
      (insert φ T).IsSatisfiable ∧ (insert (∼φ) T).IsSatisfiable := by
  rw [isSemanticallyIndependent_iff, models_iff_not_satisfiable φ,
    models_iff_not_satisfiable (∼φ), Set.union_singleton, Set.union_singleton,
    Classical.not_not, Classical.not_not, isSatisfiable_insert_not_not_iff, and_comm]

/-- If `T` has a nonempty model realizing `φ` and a nonempty model refuting `φ`, then `φ` is
semantically independent of `T`. -/
theorem isSemanticallyIndependent_of_models_and_not_models
    {M₁ M₂ : Type*} [L.Structure M₁] [L.Structure M₂] [Nonempty M₁] [Nonempty M₂]
    [M₁ ⊨ T] [M₂ ⊨ T] (h₁ : M₁ ⊨ φ) (h₂ : ¬ M₂ ⊨ φ) :
    T.IsSemanticallyIndependent φ := by
  refine ⟨fun hT ↦ h₂ (hT.realize_sentence M₂), fun hT ↦ ?_⟩
  have hnot : M₁ ⊨ ∼φ := hT.realize_sentence M₁
  rw [Sentence.realize_not] at hnot
  exact hnot h₁

/-- A theory admitting a semantically independent sentence is satisfiable. -/
theorem IsSemanticallyIndependent.isSatisfiable (h : T.IsSemanticallyIndependent φ) :
    T.IsSatisfiable :=
  ((isSemanticallyIndependent_iff_satisfiable_extensions.mp h).1).mono (Set.subset_insert φ T)

/-- A theory admitting a semantically independent sentence is not complete. -/
theorem IsSemanticallyIndependent.not_isComplete (h : T.IsSemanticallyIndependent φ) :
    ¬ T.IsComplete := by
  intro hC
  rcases hC.2 φ with hφ | hnot
  · exact h.1 hφ
  · exact h.2 hnot

/-- Semantic independence is invariant under negation: if `φ` is independent of `T`, so is `∼φ`. -/
theorem IsSemanticallyIndependent.symm (h : T.IsSemanticallyIndependent φ) :
    T.IsSemanticallyIndependent (∼φ) :=
  ⟨h.2, by simpa [models_not_not_iff] using h.1⟩

/-- Negating a sentence preserves semantic independence over `T`. -/
@[simp]
theorem isSemanticallyIndependent_not_iff :
    T.IsSemanticallyIndependent (∼φ) ↔ T.IsSemanticallyIndependent φ :=
  ⟨fun h ↦ by simpa [isSemanticallyIndependent_iff, models_not_not_iff, and_comm] using h,
    IsSemanticallyIndependent.symm⟩

/-- No sentence belonging to `T` is semantically independent of `T`. -/
theorem not_isSemanticallyIndependent_of_mem (h : φ ∈ T) :
    ¬ T.IsSemanticallyIndependent φ :=
  fun hind ↦ hind.1 (models_sentence_of_mem h)

/-- The truth constant `⊤` is never semantically independent of any theory `T`. -/
@[simp]
theorem not_isSemanticallyIndependent_top :
    ¬ T.IsSemanticallyIndependent (⊤ : L.Sentence) := by
  intro hind
  exact hind.1 (models_sentence_iff.mpr fun _ ↦ by simp)

/-- The falsity constant `⊥` is never semantically independent of any theory `T`. -/
@[simp]
theorem not_isSemanticallyIndependent_bot :
    ¬ T.IsSemanticallyIndependent (⊥ : L.Sentence) := by
  intro hind
  exact hind.2 (models_sentence_iff.mpr fun _ ↦ by simp)

end SemanticIndependence

end FirstOrder.Language.Theory

namespace FirstOrder.Arithmetic

open Language Structure BoundedFormula

/-! ### 2. Concrete Semantic-Independence Witnesses on `paMinusTheory` -/

/-- Positive witness of semantic independence: `paritySentence` is semantically independent of
Robinson's base theory `paMinusTheory`, witnessed by `ℕ` and Kaye's polynomial semiring
`NonnegIntPoly`. -/
theorem paMinusTheory_isSemanticallyIndependent_paritySentence :
    paMinusTheory.IsSemanticallyIndependent paritySentence :=
  Theory.isSemanticallyIndependent_of_models_and_not_models (M₁ := ℕ) (M₂ := NonnegIntPoly)
    not_entails_paritySentence_paMinusTheory.1.2
    NonnegIntPoly.not_realize_paritySentence_nonnegIntPoly

/-- Negative witness of semantic independence: `⊤` is not semantically independent of
`paMinusTheory`. -/
theorem not_paMinusTheory_isSemanticallyIndependent_top :
    ¬ paMinusTheory.IsSemanticallyIndependent ⊤ :=
  Theory.not_isSemanticallyIndependent_top

/-! ### 3. Gödel–Carnap Diagonal Lemma -/

private lemma realize_diag_subst (φDiag : Language.arithmetic.BoundedFormula Empty 2)
    (hφDiag : ∀ x y : ℕ, φDiag.Realize Empty.elim ![x, y] ↔ diagSub x = y)
    (ψ : Language.arithmetic.BoundedFormula Empty 1) :
    let θ : Language.arithmetic.BoundedFormula Empty 1 :=
      ∃' (φDiag.substBound ![&0, &1] ⊓ ψ.substBound ![&1])
    (ℕ ⊨ substNumeral θ (encodeFormula1 θ)) ↔
      ψ.Realize Empty.elim ![encodeSentence (substNumeral θ (encodeFormula1 θ))] := by
  intro θ
  have h1 : ∀ c y : ℕ,
      (fun i : Fin 2 ↦
        (![(&0 : Language.arithmetic.Term (Empty ⊕ Fin 2)), &1] i).realize
          (Sum.elim Empty.elim (Fin.snoc ![c] y))) = ![c, y] := by
    intro c y; ext i; fin_cases i <;> rfl
  have h2 : ∀ c y : ℕ,
      (fun i : Fin 1 ↦
        (![(&1 : Language.arithmetic.Term (Empty ⊕ Fin 2))] i).realize
          (Sum.elim Empty.elim (Fin.snoc ![c] y))) = ![y] := by
    intro c y; ext i; fin_cases i; rfl
  rw [realize_substNumeral_nat_iff, ← diagSub_encodeFormula1 θ]
  generalize encodeFormula1 θ = c
  simp only [θ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_substBound,
    h1, h2, hφDiag]
  exact ⟨fun ⟨y, hy, hψy⟩ ↦ hy ▸ hψy, fun hψd ↦ ⟨diagSub c, rfl, hψd⟩⟩

/-- **Gödel–Carnap Diagonal Lemma ($\Sigma_1$-preserving form)**: for every `IsOrderSigma1`
unary formula `ψ` in `Language.arithmetic`, there exists an `IsOrderSigma1` sentence `σ` whose
truth in `ℕ` is equivalent to `ψ` holding at the Gödel code `encodeSentence σ`. -/
theorem exists_diagonal_fixedPoint_isOrderSigma1
    {ψ : Language.arithmetic.BoundedFormula Empty 1} (hψ : ψ.IsOrderSigma1) :
    ∃ σ : Language.arithmetic.Sentence, σ.IsOrderSigma1 ∧
      ((ℕ ⊨ σ) ↔ ψ.Realize Empty.elim ![encodeSentence σ]) := by
  obtain ⟨φDiag, hφDiag_s1, hφDiag⟩ := exists_isOrderSigma1_graph_of_primrec primrec_diagSub
  let θ : Language.arithmetic.BoundedFormula Empty 1 :=
    ∃' (φDiag.substBound ![&0, &1] ⊓ ψ.substBound ![&1])
  have hθ_s1 : θ.IsOrderSigma1 := ((hφDiag_s1.substBound _).inf (hψ.substBound _)).ex
  exact ⟨substNumeral θ (encodeFormula1 θ), isOrderSigma1_substNumeral hθ_s1 _,
    realize_diag_subst φDiag hφDiag ψ⟩

/-- **Gödel–Carnap Diagonal Lemma**: for every unary formula `ψ` in `Language.arithmetic`, there
exists a sentence `σ` such that `ℕ ⊨ σ ↔ ψ.Realize Empty.elim ![encodeSentence σ]`. -/
theorem exists_diagonal_fixedPoint (ψ : Language.arithmetic.BoundedFormula Empty 1) :
    ∃ σ : Language.arithmetic.Sentence,
      (ℕ ⊨ σ) ↔ ψ.Realize Empty.elim ![encodeSentence σ] := by
  obtain ⟨φDiag, _, hφDiag⟩ := exists_isOrderSigma1_graph_of_primrec primrec_diagSub
  let θ : Language.arithmetic.BoundedFormula Empty 1 :=
    ∃' (φDiag.substBound ![&0, &1] ⊓ ψ.substBound ![&1])
  exact ⟨substNumeral θ (encodeFormula1 θ), realize_diag_subst φDiag hφDiag ψ⟩

/-! ### 4. Tarski's Undefinability of Truth and Church–Tarski Non-RE Truth -/

/-- **Tarski's Undefinability of Truth**: no unary formula `τ` in `Language.arithmetic` defines
the set of Gödel codes of sentences true in `ℕ`. -/
theorem not_exists_truth_formula :
    ¬ ∃ τ : Language.arithmetic.BoundedFormula Empty 1,
      ∀ σ : Language.arithmetic.Sentence,
        τ.Realize Empty.elim ![encodeSentence σ] ↔ ℕ ⊨ σ := by
  rintro ⟨τ, hτ⟩
  obtain ⟨σ, hσ⟩ := exists_diagonal_fixedPoint (∼τ)
  simp only [BoundedFormula.realize_not, hτ σ] at hσ
  exact iff_not_self hσ

/-- **Church–Tarski Non-RE Truth**: the set of Gödel codes of sentences true in `ℕ` is not
computably enumerable (`REPred`). -/
theorem not_rePred_trueArithmetic_codes :
    ¬ REPred (fun n ↦ ∃ σ : Language.arithmetic.Sentence, encodeSentence σ = n ∧ ℕ ⊨ σ) := by
  intro hRE
  obtain ⟨τ, _, hτ⟩ := exists_isOrderSigma1_of_rePred hRE
  refine not_exists_truth_formula ⟨τ, fun σ ↦ ?_⟩
  rw [hτ (encodeSentence σ)]
  exact ⟨fun ⟨_, hEq, hSat⟩ ↦ encodeSentence_injective hEq ▸ hSat,
    fun hSat ↦ ⟨σ, rfl, hSat⟩⟩

/-! ### 5. Gödel's First Incompleteness Theorem -/

/-- The set of Gödel codes of `Language.arithmetic`-sentences semantically entailed by `T`. -/
def theoremCodes (T : Language.arithmetic.Theory) : ℕ → Prop :=
  fun n ↦ ∃ σ : Language.arithmetic.Sentence, encodeSentence σ = n ∧ T ⊨ᵇ σ

/-- Definitional equation unfolding `theoremCodes`. -/
theorem theoremCodes_def (T : Language.arithmetic.Theory) :
    theoremCodes T =
      fun n ↦ ∃ σ : Language.arithmetic.Sentence, encodeSentence σ = n ∧ T ⊨ᵇ σ := rfl

/-- Unfolding characterization of `theoremCodes`. -/
@[grind =]
theorem theoremCodes_iff {T : Language.arithmetic.Theory} {n : ℕ} :
    theoremCodes T n ↔ ∃ σ : Language.arithmetic.Sentence, encodeSentence σ = n ∧ T ⊨ᵇ σ :=
  Iff.rfl

/-- Evaluating `theoremCodes T` at `encodeSentence σ` recovers semantic entailment `T ⊨ᵇ σ`. -/
@[simp, grind =]
theorem theoremCodes_encodeSentence_iff (T : Language.arithmetic.Theory)
    (σ : Language.arithmetic.Sentence) :
    theoremCodes T (encodeSentence σ) ↔ T ⊨ᵇ σ :=
  ⟨fun ⟨_, hEq, hEnt⟩ ↦ encodeSentence_injective hEq ▸ hEnt, fun hEnt ↦ ⟨σ, rfl, hEnt⟩⟩

/-- Positive witness for `theoremCodes`: `encodeSentence ⊤` lies in `theoremCodes T` for every
theory `T`. -/
theorem theoremCodes_encodeSentence_top (T : Language.arithmetic.Theory) :
    theoremCodes T (encodeSentence ⊤) :=
  ⟨⊤, rfl, Theory.models_sentence_iff.mpr fun _ ↦ by simp⟩

/-- Negative witness for `theoremCodes`: if `T` is satisfiable, then `encodeSentence ⊥` does not
lie in `theoremCodes T`. -/
theorem not_theoremCodes_encodeSentence_bot {T : Language.arithmetic.Theory}
    (hSat : T.IsSatisfiable) :
    ¬ theoremCodes T (encodeSentence ⊥) := by
  rw [theoremCodes_encodeSentence_iff]
  intro hBot
  obtain ⟨M⟩ := hSat
  have hM : M ⊨ (⊥ : Language.arithmetic.Sentence) := hBot.realize_sentence M
  simp at hM

/-- **Gödel's First Incompleteness Theorem (explicit $\Sigma_1$ provability predicate form)**:
for every sound arithmetic theory `T` (`[ℕ ⊨ T]`) whose set of theorem codes `theoremCodes T`
is computably enumerable (`REPred`), there exist an `IsOrderSigma1` provability predicate `prov`
defining `T ⊨ᵇ ·` on sentence codes and a Gödel sentence `G` asserting its own unprovability
(`ℕ ⊨ G ↔ ¬ prov(⌈G⌉)`) such that `G` is true in `ℕ`, semantically independent of `T`, and hence
`T` is incomplete. -/
theorem exists_godel_sentence_of_re_sound {T : Language.arithmetic.Theory} [ℕ ⊨ T]
    (hRE : REPred (theoremCodes T)) :
    ∃ prov : Language.arithmetic.BoundedFormula Empty 1, prov.IsOrderSigma1 ∧
      (∀ σ : Language.arithmetic.Sentence,
        prov.Realize Empty.elim ![encodeSentence σ] ↔ T ⊨ᵇ σ) ∧
      ∃ G : Language.arithmetic.Sentence,
        ((ℕ ⊨ G) ↔ ¬ prov.Realize Empty.elim ![encodeSentence G]) ∧
        (ℕ ⊨ G) ∧ T.IsSemanticallyIndependent G ∧ ¬ T.IsComplete := by
  obtain ⟨prov, hprov_s1, hprov⟩ := exists_isOrderSigma1_of_rePred hRE
  have hprov_ent : ∀ σ : Language.arithmetic.Sentence,
      prov.Realize Empty.elim ![encodeSentence σ] ↔ T ⊨ᵇ σ := fun σ ↦
    (hprov (encodeSentence σ)).trans (theoremCodes_encodeSentence_iff T σ)
  obtain ⟨G, hG_diag⟩ := exists_diagonal_fixedPoint (∼prov)
  simp only [BoundedFormula.realize_not] at hG_diag
  have hG_iff : (ℕ ⊨ G) ↔ ¬ (T ⊨ᵇ G) := hG_diag.trans (not_congr (hprov_ent G))
  have hnot_ent : ¬ (T ⊨ᵇ G) := fun hEnt ↦
    (hG_iff.mp (hEnt.realize_sentence ℕ)) hEnt
  have htrue : ℕ ⊨ G := hG_iff.mpr hnot_ent
  have hnot_ref : ¬ (T ⊨ᵇ ∼G) := fun hRef ↦ by
    have hfalse : ℕ ⊨ ∼G := hRef.realize_sentence ℕ
    rw [Sentence.realize_not] at hfalse
    exact hfalse htrue
  have hind : T.IsSemanticallyIndependent G := ⟨hnot_ent, hnot_ref⟩
  exact ⟨prov, hprov_s1, hprov_ent, G, hG_diag, htrue, hind, hind.not_isComplete⟩

/-- **Gödel's First Incompleteness Theorem**: every sound arithmetic theory `T` (`[ℕ ⊨ T]`)
whose set of theorem codes `theoremCodes T` is computably enumerable (`REPred`) admits a
sentence `G` that is true in `ℕ` and semantically independent of `T`, and is therefore
incomplete. -/
theorem godel_first_incompleteness_of_re_sound {T : Language.arithmetic.Theory} [ℕ ⊨ T]
    (hRE : REPred (theoremCodes T)) :
    ∃ G : Language.arithmetic.Sentence,
      (ℕ ⊨ G) ∧ T.IsSemanticallyIndependent G ∧ ¬ T.IsComplete := by
  obtain ⟨_, _, _, G, _, htrue, hind, hincomp⟩ := exists_godel_sentence_of_re_sound hRE
  exact ⟨G, htrue, hind, hincomp⟩

/-- No sound arithmetic theory `T` (`[ℕ ⊨ T]`) with computably enumerable theorem codes
`REPred (theoremCodes T)` is complete. -/
theorem not_isComplete_of_re_sound {T : Language.arithmetic.Theory} [ℕ ⊨ T]
    (hRE : REPred (theoremCodes T)) :
    ¬ T.IsComplete :=
  let ⟨_, _, _, hincomp⟩ := godel_first_incompleteness_of_re_sound hRE
  hincomp

/-- Contrapositive form of Gödel's First Incompleteness Theorem: no sound complete theory `T` of
arithmetic has a computably enumerable set of theorem codes `theoremCodes T`. -/
theorem not_rePred_theoremCodes_of_isComplete_sound {T : Language.arithmetic.Theory} [ℕ ⊨ T]
    (hComp : T.IsComplete) :
    ¬ REPred (theoremCodes T) :=
  fun hRE ↦ not_isComplete_of_re_sound hRE hComp

end FirstOrder.Arithmetic
