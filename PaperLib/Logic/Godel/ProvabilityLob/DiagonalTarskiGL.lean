/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Modal.ProvabilityCompleteness
public import PaperLib.ModelTheory.Arithmetic.FirstOrderProof
public import PaperLib.ModelTheory.Arithmetic.SemiringLanguage

import PaperLib.ModelTheory.Arithmetic.LobIncompleteness
import PaperLib.ModelTheory.Arithmetic.RobinsonDiagonal
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Diagonal Lemma, Tarski's Undefinability, Gödel–Rosser–Löb Theorems, and Provability Logic GL

Formalization under standard Lean axioms of abstract diagonalizable Hilbert–Bernays–Löb (HBL)
provability systems over canonical first-order languages (`FirstOrder.Language`), the
Carnap–Gödel fixed-point lemma, Tarski's undefinability of truth, Löb's derivability and
formalized theorems, Gödel's first and second incompleteness theorems and the abstract Rosser
diagonal theorem, concrete Peano Arithmetic and inconsistent arithmetic instantiations
(`peanoHBLSystem` and `inconsistentArithHBLSystem`), and the modal provability logic $\mathbf{GL}$
over canonical `UnimodalFormula.DerivesGL ∅`: Segerberg soundness and completeness on finite
transitive irreflexive frames and finite irreflexive transitive rooted predecessor-linear trees via
`KripkeFrame.RootedChain`, bounded-model counterexamples and decidability, concrete frame and
consistency examples, and the de Jongh–Sambin explicit fixed-point theorem.

## Main definitions

* `PaperLib.Logic.Godel.DiagonalizableTheory`, `PaperLib.Logic.Godel.HilbertBernaysLobSystem`:
  abstract diagonalizable first-order HBL provability systems over `FirstOrder.Language`.
* `PaperLib.Logic.Godel.HilbertBernaysLobSystem.Consistent`,
  `PaperLib.Logic.Godel.HilbertBernaysLobSystem.SigmaOneSound`: semantic consistency and abstract
  provability reflection ($T \models \Box \varphi \implies T \models \varphi$).
* `PaperLib.Logic.Godel.peanoHBLSystem`, `PaperLib.Logic.Godel.inconsistentArithHBLSystem`:
  concrete Peano Arithmetic and inconsistent arithmetic HBL systems.
* `PaperLib.Logic.Godel.decidableProvabilityGL`: constructive decision procedure for
  `UnimodalFormula.DerivesGL ∅` via bounded finite irreflexive transitive frames.
* `PaperLib.Logic.Godel.IsModalized`, `PaperLib.Logic.Godel.sambinFixedPoint`: modalized
  variable occurrences and Sambin's explicit modal fixed-point construction in $\mathbf{GL}$.

## Main results

* `PaperLib.Logic.Godel.HilbertBernaysLobSystem.consistent_iff_isSatisfiable`,
  `PaperLib.Logic.Godel.HilbertBernaysLobSystem.consistent_iff_isSyntacticallyConsistent`:
  equivalence of semantic consistency, satisfiability, and syntactic consistency.
* `PaperLib.Logic.Godel.carnapGodel_fixedPoint`: Carnap–Gödel diagonal fixed-point lemma.
* `PaperLib.Logic.Godel.tarski_undefinability_of_truth`: Tarski's undefinability of truth.
* `PaperLib.Logic.Godel.lob_derivabilityTheorem`: Löb's rule and formalized Löb's theorem.
* `PaperLib.Logic.Godel.godel_first_incompleteness`,
  `PaperLib.Logic.Godel.godel_second_incompleteness`,
  `PaperLib.Logic.Godel.rosser_incompleteness`,
  `PaperLib.Logic.Godel.godel_firstSecond_incompleteness`: Gödel's first and second
  incompleteness theorems and the abstract Rosser diagonal theorem for a representable Rosser
  predicate.
* `PaperLib.Logic.Godel.peanoHBLSystem_consistent_sigmaOneSound`,
  `PaperLib.Logic.Godel.inconsistentArithHBLSystem_not_consistent`,
  `PaperLib.Logic.Godel.inconsistentArithHBLSystem_models_not_box_bot`: consistency and
  provability reflection of Peano Arithmetic, together with an inconsistent arithmetic example.
* `PaperLib.Logic.Godel.provabilityLogicGL_finiteIrreflTree_soundComplete`,
  `PaperLib.Logic.Godel.exists_bounded_fin_trans_irrefl_countermodel_of_not_derivesGL`:
  Segerberg finite-frame, finite-tree, and bounded-countermodel completeness for $\mathbf{GL}$.
* `PaperLib.Logic.Godel.deJonghSambin_fixedPoint_unique`,
  `PaperLib.Logic.Godel.deJonghSambin_fixedPoint_exists`: uniqueness and explicit existence of
  modalized fixed points in $\mathbf{GL}$.

## References

* George Boolos, *The Logic of Provability*, Cambridge University Press, 1993
  (doi:10.1017/cbo9780511625183).
* Craig Smoryński, *Self-Reference and Modal Logic*, Universitext, Springer, 1985
  (doi:10.1007/978-1-4613-8601-8).
* Petr Hájek and Pavel Pudlák, *Metamathematics of First-Order Arithmetic*, Springer, 1993
  (doi:10.1007/978-3-662-22156-3).
* M. H. Löb, *Solution of a problem of Leon Henkin*, Journal of Symbolic Logic 20 (1955),
  115–118 (doi:10.2307/2266895).
* J. Barkley Rosser, *Extensions of some theorems of Gödel and Church*, Journal of Symbolic
  Logic 1 (1936), 87–91 (doi:10.2307/2269028).
* Robert M. Solovay, *Provability interpretations of modal logic*, Israel Journal of
  Mathematics 25 (1976), 287–304 (doi:10.1007/bf02757006).
* Roberto Magari, *The fixed-point theorem for diagonalizable algebras*, Studia Logica 34
  (1975), 305–313 (doi:10.1007/bf02125226).
* Claudio Bernardi, *The uniqueness of the fixed-point in every diagonalizable algebra*, Studia
  Logica 35 (1976), 335–343 (doi:10.1007/bf02123401).
-/

public section

universe u v w

namespace PaperLib.Logic.Godel

/-! ### Part 1: Abstract Hilbert–Bernays–Löb Diagonalizable Theories -/

section Diagonalizable

open _root_.FirstOrder _root_.FirstOrder.Language
open PaperLib.FirstOrder.Language.BoundedFormula (weakenLast realize_weakenLast)
open PaperLib.FirstOrder.Language.Theory
  (IsSyntacticallyConsistent isSyntacticallyConsistent_iff_isSatisfiable)

/-- A diagonalizable Hilbert–Bernays–Löb (HBL) provability system over a canonical first-order
language `L : FirstOrder.Language.{u, v}` and code type `Code : Type w`: a first-order theory
`theory : L.Theory` equipped with coding maps `codeSent` and `codeForm`, unary substitution
`subst`, a provability predicate `provForm` representing `box`, connective compatibility laws
(`subst_not`, `subst_imp`, `subst_const` via `weakenLast`), a diagonal operator
`diagOp`, and the three HBL derivability conditions (`hbl1`, `hbl2`, `hbl3`) via `theory ⊨ᵇ ·`. -/
structure DiagonalizableTheory (L : FirstOrder.Language.{u, v}) (Code : Type w) where
  /-- Underlying first-order theory $T$. -/
  theory : L.Theory
  /-- Coding map on sentences. -/
  codeSent : L.Sentence → Code
  /-- Coding map on unary formulas. -/
  codeForm : L.BoundedFormula Empty 1 → Code
  /-- Substitution of a syntactic code into a unary formula. -/
  subst : L.BoundedFormula Empty 1 → Code → L.Sentence
  /-- Unary provability predicate $\mathrm{Pr}(x)$. -/
  provForm : L.BoundedFormula Empty 1
  /-- Internal provability modality $\Box \varphi$. -/
  box : L.Sentence → L.Sentence
  /-- `provForm` represents `box` on sentence codes. -/
  subst_provForm : ∀ φ : L.Sentence, subst provForm (codeSent φ) = box φ
  /-- Substitution commutes semantically with negation. -/
  subst_not : ∀ (ψ : L.BoundedFormula Empty 1) (c : Code),
    theory ⊨ᵇ (subst (∼ψ) c ⇔ ∼(subst ψ c))
  /-- Substitution commutes semantically with implication. -/
  subst_imp : ∀ (ψ χ : L.BoundedFormula Empty 1) (c : Code),
    theory ⊨ᵇ (subst (ψ ⟹ χ) c ⇔ (subst ψ c ⟹ subst χ c))
  /-- Substitution into a weakened sentence returns the sentence up to semantic equivalence. -/
  subst_const : ∀ (φ : L.Sentence) (c : Code),
    theory ⊨ᵇ (subst (weakenLast φ) c ⇔ φ)
  /-- Diagonal substitution operator. -/
  diagOp : L.BoundedFormula Empty 1 → L.BoundedFormula Empty 1
  /-- Diagonal biconditional in `theory`. -/
  diagOp_spec : ∀ (ψ χ : L.BoundedFormula Empty 1),
    theory ⊨ᵇ (subst (diagOp ψ) (codeForm χ) ⇔ subst ψ (codeSent (subst χ (codeForm χ))))
  /-- HBL1 (Necessitation): $T \models \varphi \implies T \models \Box \varphi$. -/
  hbl1 : ∀ {φ : L.Sentence}, (theory ⊨ᵇ φ) → (theory ⊨ᵇ box φ)
  /-- HBL2 (Distribution): $T \models \Box(\varphi \to \psi) \to (\Box \varphi \to \Box \psi)$. -/
  hbl2 : ∀ φ ψ : L.Sentence, theory ⊨ᵇ (box (φ ⟹ ψ) ⟹ box φ ⟹ box ψ)
  /-- HBL3 (Internalized HBL1 / Axiom 4): $T \models \Box \varphi \to \Box \Box \varphi$. -/
  hbl3 : ∀ φ : L.Sentence, theory ⊨ᵇ (box φ ⟹ box (box φ))

/-- Alias for `DiagonalizableTheory`: abstract Hilbert–Bernays–Löb provability system over a
canonical first-order language `L` and code type `Code`. -/
abbrev HilbertBernaysLobSystem := DiagonalizableTheory

namespace HilbertBernaysLobSystem

variable {L : FirstOrder.Language.{u, v}} {Code : Type w}

/-- Semantic consistency: falsum $\bot$ is not entailed by `H.theory`. -/
def Consistent (H : HilbertBernaysLobSystem L Code) : Prop :=
  ¬ (H.theory ⊨ᵇ (⊥ : L.Sentence))

/-- Definitional unfolding of `HilbertBernaysLobSystem.Consistent`. -/
lemma consistent_def (H : HilbertBernaysLobSystem L Code) :
    H.Consistent = ¬ (H.theory ⊨ᵇ (⊥ : L.Sentence)) := by rfl

/-- Characterization of `HilbertBernaysLobSystem.Consistent`. -/
@[simp, grind =] lemma consistent_iff (H : HilbertBernaysLobSystem L Code) :
    H.Consistent ↔ ¬ (H.theory ⊨ᵇ (⊥ : L.Sentence)) := by rfl

/-- Semantic consistency coincides with satisfiability `H.theory.IsSatisfiable`. -/
theorem consistent_iff_isSatisfiable (H : HilbertBernaysLobSystem L Code) :
    H.Consistent ↔ H.theory.IsSatisfiable := by
  rw [consistent_iff, Theory.models_sentence_iff]
  refine ⟨fun h ↦ by by_contra hns; exact h fun M ↦ (hns ⟨M⟩).elim,
    fun ⟨M⟩ hbot ↦ Sentence.not_realize_bot M (hbot M)⟩

/-- Semantic consistency coincides with syntactic consistency
`IsSyntacticallyConsistent H.theory`. -/
theorem consistent_iff_isSyntacticallyConsistent (H : HilbertBernaysLobSystem L Code) :
    H.Consistent ↔ IsSyntacticallyConsistent H.theory :=
  H.consistent_iff_isSatisfiable.trans isSyntacticallyConsistent_iff_isSatisfiable.symm

/-- Abstract provability reflection: $T \models \Box \varphi \implies T \models \varphi$.
For arithmetic theories with a $\Sigma_1$ provability predicate, this property follows from
$\Sigma_1$-soundness. -/
def SigmaOneSound (H : HilbertBernaysLobSystem L Code) : Prop :=
  ∀ φ : L.Sentence, (H.theory ⊨ᵇ H.box φ) → (H.theory ⊨ᵇ φ)

/-- Definitional unfolding of `HilbertBernaysLobSystem.SigmaOneSound`. -/
lemma sigmaOneSound_def (H : HilbertBernaysLobSystem L Code) :
    H.SigmaOneSound = ∀ φ : L.Sentence, (H.theory ⊨ᵇ H.box φ) → (H.theory ⊨ᵇ φ) := by rfl

/-- Characterization of `HilbertBernaysLobSystem.SigmaOneSound`. -/
lemma sigmaOneSound_iff (H : HilbertBernaysLobSystem L Code) :
    H.SigmaOneSound ↔ ∀ φ : L.Sentence, (H.theory ⊨ᵇ H.box φ) → (H.theory ⊨ᵇ φ) := by rfl

/-- Provability reflection projection: an HBL system satisfying `SigmaOneSound` entails `φ`
whenever it entails `H.box φ`. -/
theorem SigmaOneSound.models_of_box {H : HilbertBernaysLobSystem L Code}
    (hSound : H.SigmaOneSound) {φ : L.Sentence} (h : H.theory ⊨ᵇ H.box φ) :
    H.theory ⊨ᵇ φ :=
  hSound φ h

end HilbertBernaysLobSystem

private lemma models_mp {L : FirstOrder.Language.{u, v}} {T : L.Theory} {φ ψ : L.Sentence}
    (h1 : T ⊨ᵇ (φ ⟹ ψ)) (h2 : T ⊨ᵇ φ) : T ⊨ᵇ ψ := Theory.models_sentence_iff.mpr fun M ↦
  (Sentence.realize_imp (↑M)).mp ((Theory.models_sentence_iff.mp h1) M)
    ((Theory.models_sentence_iff.mp h2) M)

private lemma models_imp_trans {L : FirstOrder.Language.{u, v}} {T : L.Theory} {φ ψ χ : L.Sentence}
    (h1 : T ⊨ᵇ (φ ⟹ ψ)) (h2 : T ⊨ᵇ (ψ ⟹ χ)) : T ⊨ᵇ (φ ⟹ χ) :=
  Theory.models_sentence_iff.mpr fun M ↦ (Sentence.realize_imp (↑M)).mpr fun h ↦
    (Sentence.realize_imp (↑M)).mp ((Theory.models_sentence_iff.mp h2) M)
      ((Sentence.realize_imp (↑M)).mp ((Theory.models_sentence_iff.mp h1) M) h)

private lemma models_bot_of_iff_not {L : FirstOrder.Language.{u, v}} {T : L.Theory}
    {φ ψ : L.Sentence} (h1 : T ⊨ᵇ (φ ⇔ ∼ψ)) (h2 : T ⊨ᵇ ψ) (h3 : T ⊨ᵇ φ) :
    T ⊨ᵇ (⊥ : L.Sentence) := Theory.models_sentence_iff.mpr fun M ↦ by
  have m1 := (Theory.models_sentence_iff.mp h1) M
  rw [Sentence.realize_iff, Sentence.realize_not] at m1
  exact m1.mp ((Theory.models_sentence_iff.mp h3) M) ((Theory.models_sentence_iff.mp h2) M)

/-- **Carnap–Gödel Diagonal Fixed-Point Lemma**: every unary formula $\psi$ admits a fixed-point
sentence $\varphi$ with $T \models \varphi \leftrightarrow \psi(\ulcorner \varphi \urcorner)$,
constructed directly from `diagOp` (without using the provability modality or HBL conditions). -/
theorem carnapGodel_fixedPoint {L : FirstOrder.Language.{u, v}} {Code : Type w}
    (H : HilbertBernaysLobSystem L Code) (ψ : L.BoundedFormula Empty 1) :
    ∃ φ : L.Sentence, H.theory ⊨ᵇ (φ ⇔ H.subst ψ (H.codeSent φ)) :=
  ⟨H.subst (H.diagOp ψ) (H.codeForm (H.diagOp ψ)), H.diagOp_spec ψ (H.diagOp ψ)⟩

/-- **Tarski's Undefinability of Truth**: in any consistent diagonalizable system `H`, no unary
formula $T$ satisfies the T-schema $T_{\mathrm{th}} \models T(\ulcorner \varphi \urcorner)
\leftrightarrow \varphi$ for all sentences $\varphi$ (using only diagonalization and negation
compatibility, not the provability modality or HBL conditions). -/
theorem tarski_undefinability_of_truth {L : FirstOrder.Language.{u, v}} {Code : Type w}
    (H : HilbertBernaysLobSystem L Code) (hCons : H.Consistent) :
    ¬ ∃ T : L.BoundedFormula Empty 1,
      ∀ φ : L.Sentence, H.theory ⊨ᵇ (H.subst T (H.codeSent φ) ⇔ φ) := by
  rintro ⟨T, hT⟩
  obtain ⟨L₀, hL₀⟩ := carnapGodel_fixedPoint H (∼T)
  refine hCons (Theory.models_sentence_iff.mpr fun M ↦ ?_)
  have h1 := (Theory.models_sentence_iff.mp hL₀) M
  have h2 := (Theory.models_sentence_iff.mp (H.subst_not T (H.codeSent L₀))) M
  have h3 := (Theory.models_sentence_iff.mp (hT L₀)) M
  rw [Sentence.realize_iff] at h1 h2 h3
  rw [Sentence.realize_not] at h2
  exact iff_not_self (h1.trans (h2.trans (not_congr h3)))

/-- **Löb's Derivability Theorem**: in any diagonalizable system `H`, both Löb's rule
($T \models \Box \varphi \to \varphi \implies T \models \varphi$) and formalized Löb's theorem
($T \models \Box(\Box \varphi \to \varphi) \to \Box \varphi$) hold for every $\varphi$. -/
theorem lob_derivabilityTheorem {L : FirstOrder.Language.{u, v}} {Code : Type w}
    (H : HilbertBernaysLobSystem L Code) (φ : L.Sentence) :
    ((H.theory ⊨ᵇ (H.box φ ⟹ φ)) → H.theory ⊨ᵇ φ) ∧
    (H.theory ⊨ᵇ (H.box (H.box φ ⟹ φ) ⟹ H.box φ)) := by
  -- Step 1: construct a diagonal fixed point `L₀ ↔ (□L₀ → φ)`.
  let ψ : L.BoundedFormula Empty 1 := H.provForm ⟹ weakenLast φ
  obtain ⟨L₀, hL₀⟩ := carnapGodel_fixedPoint H ψ
  have hψ : ∀ χ : L.Sentence, H.theory ⊨ᵇ (H.subst ψ (H.codeSent χ) ⇔ (H.box χ ⟹ φ)) := fun χ ↦
    Theory.models_sentence_iff.mpr fun M ↦ by
      have hi := (Theory.models_sentence_iff.mp (H.subst_imp H.provForm (weakenLast φ)
        (H.codeSent χ))) M
      have hc := (Theory.models_sentence_iff.mp (H.subst_const φ (H.codeSent χ))) M
      rw [Sentence.realize_iff, Sentence.realize_imp, H.subst_provForm] at hi
      rw [Sentence.realize_iff] at hc ⊢
      rw [Sentence.realize_imp]
      exact hi.trans (imp_congr Iff.rfl hc)
  have hL_imp : H.theory ⊨ᵇ (L₀ ⟹ (H.box L₀ ⟹ φ)) := Theory.models_sentence_iff.mpr fun M ↦ by
    have h1 := (Theory.models_sentence_iff.mp hL₀) M
    have h2 := (Theory.models_sentence_iff.mp (hψ L₀)) M
    rw [Sentence.realize_iff] at h1 h2
    rw [Sentence.realize_imp]
    exact fun hM ↦ h2.mp (h1.mp hM)
  have himp_L : H.theory ⊨ᵇ ((H.box L₀ ⟹ φ) ⟹ L₀) := Theory.models_sentence_iff.mpr fun M ↦ by
    have h1 := (Theory.models_sentence_iff.mp hL₀) M
    have h2 := (Theory.models_sentence_iff.mp (hψ L₀)) M
    rw [Sentence.realize_iff] at h1 h2
    rw [Sentence.realize_imp]
    exact fun hM ↦ h1.mpr (h2.mpr hM)
  -- Step 2: apply HBL1, HBL2 twice, and HBL3 to deduce `□L₀ → □φ`.
  have hBL_Bφ : H.theory ⊨ᵇ (H.box L₀ ⟹ H.box φ) := Theory.models_sentence_iff.mpr fun M ↦ by
    have m1 := (Theory.models_sentence_iff.mp (H.hbl1 hL_imp)) M
    have m2 := (Theory.models_sentence_iff.mp (H.hbl2 L₀ (H.box L₀ ⟹ φ))) M
    have m2' := (Theory.models_sentence_iff.mp (H.hbl2 (H.box L₀) φ)) M
    have m3 := (Theory.models_sentence_iff.mp (H.hbl3 L₀)) M
    simp only [Sentence.realize_imp] at m2 m2' m3 ⊢
    exact fun hBL ↦ m2' (m2 m1 hBL) (m3 hBL)
  -- Step 3: conclude `(□φ → φ) → L₀`, then formalize via HBL1 and HBL2.
  have hStep : H.theory ⊨ᵇ ((H.box φ ⟹ φ) ⟹ L₀) := Theory.models_sentence_iff.mpr fun M ↦ by
    have mBL := (Theory.models_sentence_iff.mp hBL_Bφ) M
    have mL := (Theory.models_sentence_iff.mp himp_L) M
    simp only [Sentence.realize_imp] at mBL mL ⊢
    exact fun hBφ ↦ mL fun hBL ↦ hBφ (mBL hBL)
  have hFormLob := models_imp_trans (models_mp (H.hbl2 (H.box φ ⟹ φ) L₀) (H.hbl1 hStep)) hBL_Bφ
  exact ⟨fun h ↦ models_mp h (models_mp hFormLob (H.hbl1 h)), hFormLob⟩

/-- **Gödel's First Incompleteness Theorem**: any consistent HBL system `H` satisfying provability
reflection (`H.SigmaOneSound`) admits an independent Gödel sentence $G$ with $T \not\models G$ and
$T \not\models \neg G$. -/
theorem godel_first_incompleteness {L : FirstOrder.Language.{u, v}} {Code : Type w}
    (H : HilbertBernaysLobSystem L Code)
    (hCons : H.Consistent) (hSound : H.SigmaOneSound) :
    ∃ G : L.Sentence, ¬ (H.theory ⊨ᵇ G) ∧ ¬ (H.theory ⊨ᵇ ∼G) := by
  obtain ⟨G, hG⟩ := carnapGodel_fixedPoint H (∼H.provForm)
  have hG_iff : H.theory ⊨ᵇ (G ⇔ ∼(H.box G)) := Theory.models_sentence_iff.mpr fun M ↦ by
    have h1 := (Theory.models_sentence_iff.mp hG) M
    have h2 := (Theory.models_sentence_iff.mp (H.subst_not H.provForm (H.codeSent G))) M
    rw [Sentence.realize_iff] at h1 h2 ⊢; rw [H.subst_provForm] at h2; exact h1.trans h2
  have hNotG : ¬ (H.theory ⊨ᵇ G) := fun hPG ↦ hCons (models_bot_of_iff_not hG_iff (H.hbl1 hPG) hPG)
  refine ⟨G, hNotG, fun hPnG ↦ hNotG (hSound G (Theory.models_sentence_iff.mpr fun M ↦ ?_))⟩
  have mnG := (Sentence.realize_not (↑M)).mp ((Theory.models_sentence_iff.mp hPnG) M)
  have mIff := (Theory.models_sentence_iff.mp hG_iff) M
  rw [Sentence.realize_iff, Sentence.realize_not] at mIff
  by_contra hnb; exact mnG (mIff.mpr hnb)

/-- **Gödel's Second Incompleteness Theorem**: no consistent HBL system `H` entails
$\neg \Box \bot$. -/
theorem godel_second_incompleteness {L : FirstOrder.Language.{u, v}} {Code : Type w}
    (H : HilbertBernaysLobSystem L Code) (hCons : H.Consistent) :
    ¬ (H.theory ⊨ᵇ ∼(H.box (⊥ : L.Sentence))) := fun h ↦ hCons ((lob_derivabilityTheorem H ⊥).1
  (Theory.models_sentence_iff.mpr fun M ↦ (Sentence.realize_imp (↑M)).mpr fun hb ↦
    False.elim ((Sentence.realize_not (↑M)).mp ((Theory.models_sentence_iff.mp h) M) hb)))

/-- **Abstract Rosser Incompleteness Theorem**: under simple consistency alone, any pre-supplied
unary formula `rosserForm` satisfying the Rosser representability conditions `hR_pos` and `hR_neg`
yields (via diagonalization and negation compatibility alone) an independent sentence $R$ with
$T \not\models R$ and $T \not\models \neg R$. -/
theorem rosser_incompleteness {L : FirstOrder.Language.{u, v}} {Code : Type w}
    (H : HilbertBernaysLobSystem L Code) (hCons : H.Consistent)
    (rosserForm : L.BoundedFormula Empty 1)
    (hR_pos : ∀ φ : L.Sentence,
      (H.theory ⊨ᵇ φ) → (H.theory ⊨ᵇ H.subst rosserForm (H.codeSent φ)))
    (hR_neg : ∀ φ : L.Sentence,
      (H.theory ⊨ᵇ ∼φ) → (H.theory ⊨ᵇ ∼(H.subst rosserForm (H.codeSent φ)))) :
    ∃ R : L.Sentence, ¬ (H.theory ⊨ᵇ R) ∧ ¬ (H.theory ⊨ᵇ ∼R) := by
  obtain ⟨R, hR⟩ := carnapGodel_fixedPoint H (∼rosserForm)
  have hR_iff : H.theory ⊨ᵇ (R ⇔ ∼(H.subst rosserForm (H.codeSent R))) :=
    Theory.models_sentence_iff.mpr fun M ↦ by
      have h1 := (Theory.models_sentence_iff.mp hR) M
      have h2 := (Theory.models_sentence_iff.mp (H.subst_not rosserForm (H.codeSent R))) M
      rw [Sentence.realize_iff] at h1 h2 ⊢; exact h1.trans h2
  refine ⟨R, fun hPR ↦ hCons (models_bot_of_iff_not hR_iff (hR_pos R hPR) hPR),
      fun hPnR ↦ hCons (Theory.models_sentence_iff.mpr fun M ↦ ?_)⟩
  have m1 := (Sentence.realize_not (↑M)).mp ((Theory.models_sentence_iff.mp hPnR) M)
  have m2 := (Sentence.realize_not (↑M)).mp ((Theory.models_sentence_iff.mp (hR_neg R hPnR)) M)
  have m3 := (Theory.models_sentence_iff.mp hR_iff) M
  rw [Sentence.realize_iff, Sentence.realize_not] at m3; exact m1 (m3.mpr m2)

/-- **Gödel's First and Second Incompleteness Theorems** (combined). -/
theorem godel_firstSecond_incompleteness {L : FirstOrder.Language.{u, v}} {Code : Type w}
    (H : HilbertBernaysLobSystem L Code) :
    (H.Consistent → H.SigmaOneSound →
      ∃ G : L.Sentence, ¬ (H.theory ⊨ᵇ G) ∧ ¬ (H.theory ⊨ᵇ ∼G)) ∧
    (H.Consistent → ¬ (H.theory ⊨ᵇ ∼(H.box (⊥ : L.Sentence)))) :=
  ⟨fun hC hS ↦ godel_first_incompleteness H hC hS, fun hC ↦ godel_second_incompleteness H hC⟩

/-! ### Peano Arithmetic and Inconsistent Arithmetic Instances -/

section PeanoWitness

open FirstOrder.Arithmetic

private lemma fin_snoc_1_arith {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i
  fin_cases i <;> rfl

private lemma realize_substBound_arith {M : Type*} [Language.arithmetic.Structure M] {k n : ℕ}
    {φ : Language.arithmetic.BoundedFormula Empty k}
    {σ : Fin k → Language.arithmetic.Term (Empty ⊕ Fin n)} {xs : Fin n → M} (ys : Fin k → M)
    (hy : ∀ i, (σ i).realize (Sum.elim Empty.elim xs) = ys i) :
    (φ.substBound σ).Realize Empty.elim xs ↔ φ.Realize Empty.elim ys := by
  rw [BoundedFormula.realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (funext hy))

private noncomputable def diagFunSigma1Formula : Language.arithmetic.BoundedFormula Empty 2 :=
  subCodeFormula.substBound ![&0, &0, &1]

private noncomputable def peanoDiagOp
    (ψ : Language.arithmetic.BoundedFormula Empty 1) : Language.arithmetic.BoundedFormula Empty 1 :=
  ∃' (diagFunSigma1Formula.substBound ![&0, &1] ⊓ ψ.substBound ![&1])

private lemma peanoDiagOp_spec (ψ χ : Language.arithmetic.BoundedFormula Empty 1) :
    peanoTheory ⊨ᵇ
      (substNumeral (peanoDiagOp ψ) (encodeFormula1 χ) ⇔
        substNumeral ψ (Arithmetic.encodeSentence (substNumeral χ (encodeFormula1 χ)))) := by
  refine peanoTheory_models_of_compat fun M _ _ _ _ ↦ ?_
  rw [Sentence.realize_iff, realize_substNumeral_iff, realize_substNumeral_iff]
  simp only [peanoDiagOp, diagFunSigma1Formula, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, fin_snoc_1_arith]
  have h1 : ∀ y : M, ((subCodeFormula.substBound ![&0, &0, &1]).substBound ![&0, &1]).Realize
      Empty.elim ![(encodeFormula1 χ : M), y] ↔
      y = (Arithmetic.encodeSentence (substNumeral χ (encodeFormula1 χ)) : M) := fun y ↦ by
    rw [realize_substBound_arith ![(encodeFormula1 χ : M), y] (fun i ↦ by fin_cases i <;> rfl),
      realize_substBound_arith ![(encodeFormula1 χ : M), (encodeFormula1 χ : M), y]
        (fun i ↦ by fin_cases i <;> rfl),
      realize_subCodeFormula_natCast_iff, ← diagSub_def (encodeFormula1 χ), diagSub_encodeFormula1]
  have h2 : ∀ y : M, (ψ.substBound ![&1]).Realize Empty.elim ![(encodeFormula1 χ : M), y] ↔
      ψ.Realize Empty.elim ![y] := fun y ↦
    realize_substBound_arith ![y] (fun i ↦ by fin_cases i; rfl)
  simp_rw [h1, h2]
  exact ⟨fun ⟨_, hy, hψ⟩ ↦ hy ▸ hψ,
    fun hψ ↦ ⟨(Arithmetic.encodeSentence (substNumeral χ (encodeFormula1 χ)) : M), rfl, hψ⟩⟩

/-- Peano Arithmetic instance of `HilbertBernaysLobSystem Language.arithmetic ℕ`, built from
`peanoTheory`, `peanoPresentation.provFormula`, `encodeSentence`, `encodeFormula1`,
`substNumeral`, `diagFunSigma1Formula`, and `models_peano_provFormula_provFormula`. -/
noncomputable def peanoHBLSystem : HilbertBernaysLobSystem Language.arithmetic ℕ where
  theory := peanoTheory
  codeSent := Arithmetic.encodeSentence
  codeForm := encodeFormula1
  subst := substNumeral
  provForm := peanoPresentation.provFormula
  box := fun φ ↦ substNumeral peanoPresentation.provFormula (Arithmetic.encodeSentence φ)
  subst_provForm := fun _ ↦ rfl
  subst_not := fun ψ c ↦ Theory.models_sentence_iff.mpr fun M ↦ by
    rw [Sentence.realize_iff, Sentence.realize_not, realize_substNumeral_evalNumeral_iff,
      realize_substNumeral_evalNumeral_iff, BoundedFormula.realize_not]
  subst_imp := fun ψ χ c ↦ Theory.models_sentence_iff.mpr fun M ↦ by
    rw [Sentence.realize_iff, Sentence.realize_imp, realize_substNumeral_evalNumeral_iff,
      realize_substNumeral_evalNumeral_iff, realize_substNumeral_evalNumeral_iff,
      BoundedFormula.realize_imp]
  subst_const := fun φ c ↦ Theory.models_sentence_iff.mpr fun M ↦ by
    rw [Sentence.realize_iff, realize_substNumeral_evalNumeral_iff, realize_weakenLast]
    simp only [Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → ↑M) Empty.elim,
      Subsingleton.elim (![evalNumeral (↑M) c] ∘ Fin.castSucc) default]
  diagOp := peanoDiagOp
  diagOp_spec := peanoDiagOp_spec
  hbl1 := fun h ↦
    peanoPresentation.models_provFormula_of_models (by simpa [peanoPresentation_def] using h)
  hbl2 := fun _ _ ↦ peanoPresentation.models_provFormula_mp
  hbl3 := models_peano_provFormula_provFormula

private lemma peanoHBLSystem_theory : peanoHBLSystem.theory = peanoTheory := by rfl

private lemma peanoHBLSystem_box (φ : Language.arithmetic.Sentence) :
    peanoHBLSystem.box φ =
      substNumeral peanoPresentation.provFormula (Arithmetic.encodeSentence φ) := by rfl

/-- `peanoHBLSystem` is consistent (since `ℕ ⊨ peanoTheory`) and satisfies provability
reflection (`peanoHBLSystem.SigmaOneSound`). -/
theorem peanoHBLSystem_consistent_sigmaOneSound :
    peanoHBLSystem.Consistent ∧ peanoHBLSystem.SigmaOneSound := by
  refine ⟨peanoHBLSystem.consistent_iff_isSatisfiable.mpr ?_, fun φ h ↦ ?_⟩
  · rw [peanoHBLSystem_theory]
    exact Theory.Model.isSatisfiable (T := peanoTheory) ℕ
  · rw [peanoHBLSystem_theory, peanoHBLSystem_box] at h
    have hnat : ℕ ⊨ substNumeral peanoPresentation.provFormula (Arithmetic.encodeSentence φ) :=
      h.realize_sentence ℕ
    rw [realize_substNumeral_nat_iff, peanoPresentation.realize_provFormula_iff_models] at hnat
    rw [peanoHBLSystem_theory]
    simpa [peanoPresentation_def] using hnat

private lemma models_insert_bot_peano (σ : Language.arithmetic.Sentence) :
    insert (⊥ : Language.arithmetic.Sentence) peanoTheory ⊨ᵇ σ :=
  Theory.models_sentence_iff.mpr fun M ↦ False.elim (Theory.realize_sentence_of_mem
    (insert (⊥ : Language.arithmetic.Sentence) peanoTheory) (Set.mem_insert _ _) (M := M))

/-- Inconsistent arithmetic HBL system obtained by adjoining `⊥` to `peanoTheory`. -/
noncomputable def inconsistentArithHBLSystem : HilbertBernaysLobSystem Language.arithmetic ℕ where
  theory := insert (⊥ : Language.arithmetic.Sentence) peanoTheory
  codeSent := Arithmetic.encodeSentence
  codeForm := encodeFormula1
  subst := substNumeral
  provForm := peanoPresentation.provFormula
  box := fun φ ↦ substNumeral peanoPresentation.provFormula (Arithmetic.encodeSentence φ)
  subst_provForm := fun _ ↦ rfl
  subst_not := fun _ _ ↦ models_insert_bot_peano _
  subst_imp := fun _ _ _ ↦ models_insert_bot_peano _
  subst_const := fun _ _ ↦ models_insert_bot_peano _
  diagOp := peanoDiagOp
  diagOp_spec := fun _ _ ↦ models_insert_bot_peano _
  hbl1 := fun _ ↦ models_insert_bot_peano _
  hbl2 := fun _ _ ↦ models_insert_bot_peano _
  hbl3 := fun _ ↦ models_insert_bot_peano _

private lemma inconsistentArithHBLSystem_theory :
    inconsistentArithHBLSystem.theory =
      insert (⊥ : Language.arithmetic.Sentence) peanoTheory := by rfl

/-- `inconsistentArithHBLSystem` is inconsistent. -/
theorem inconsistentArithHBLSystem_not_consistent :
    ¬ inconsistentArithHBLSystem.Consistent := fun h ↦ by
  rw [inconsistentArithHBLSystem.consistent_iff, inconsistentArithHBLSystem_theory] at h
  exact h (Theory.models_sentence_of_mem (Set.mem_insert _ _))

/-- `inconsistentArithHBLSystem` entails `∼(inconsistentArithHBLSystem.box ⊥)`, showing that the
consistency hypothesis in `godel_second_incompleteness` cannot be dropped. -/
theorem inconsistentArithHBLSystem_models_not_box_bot :
    inconsistentArithHBLSystem.theory ⊨ᵇ ∼(inconsistentArithHBLSystem.box ⊥) := by
  rw [inconsistentArithHBLSystem_theory]
  exact models_insert_bot_peano _

end PeanoWitness

end Diagonalizable

/-! ### Part 2: Propositional Provability Logic GL, Segerberg Completeness, and Decidability -/

section Modal
open UnimodalFormula

/-- **Segerberg Soundness and Completeness of $\mathbf{GL}$**: `DerivesGL ∅ φ` holds iff `φ` is
valid on all finite irreflexive transitive rooted predecessor-linear frames `(W : Type v)` (and
equivalently on all finite transitive irreflexive frames `(W : Type v)`). -/
theorem provabilityLogicGL_finiteIrreflTree_soundComplete {P : Type u} (φ : UnimodalFormula P) :
    (DerivesGL ∅ φ ↔
      ∀ (W : Type v) [Finite W] (R : W → W → Prop),
        (∀ x y z : W, R x y → R y z → R x z) →
        (∀ x : W, ¬ R x x) →
        (∃ r : W, ∀ x : W, x = r ∨ R r x) →
        (∀ x y z : W, R x z → R y z → x = y ∨ R x y ∨ R y x) →
        FrameValid R φ) ∧
    (DerivesGL ∅ φ ↔
      ∀ (W : Type v) [Finite W] (R : W → W → Prop),
        (∀ x y z : W, R x y → R y z → R x z) →
        (∀ x : W, ¬ R x x) →
        FrameValid R φ) := by
  refine ⟨⟨fun h W _ R hTrans hIrrefl _ _ ↦
        h.frameValid_of_finite_trans_irrefl R hTrans hIrrefl,
      fun hTree ↦ derivesGL_empty_iff_forall_finite_trans_irrefl_tree.mpr
        fun W _ _ R hTrans hIrrefl _ V w₀ ↦ ?_⟩,
    ⟨fun h W _ R hTrans hIrrefl ↦ h.frameValid_of_finite_trans_irrefl R hTrans hIrrefl,
      fun hFin ↦ derivesGL_empty_iff_forall_finite_trans_irrefl.mpr
        fun W _ _ R hTrans hIrrefl V w ↦ hFin W R hTrans hIrrefl V w⟩⟩
  let _ : Finite (KripkeFrame.RootedChain R w₀) :=
    KripkeFrame.finite_rootedChain hTrans hIrrefl w₀
  let r₀ : KripkeFrame.RootedChain R w₀ := KripkeFrame.RootedChain.root R w₀
  have hVal := hTree (KripkeFrame.RootedChain R w₀) KripkeFrame.rootedChainRel
    KripkeFrame.rootedChainRel_trans KripkeFrame.rootedChainRel_irrefl
    ⟨r₀, KripkeFrame.eq_root_or_rootedChainRel⟩ KripkeFrame.rootedChainRel_tree
    (fun p ↦ KripkeFrame.RootedChain.last ⁻¹' V p) r₀
  simpa [r₀] using (satisfies_rootedChain_iff hTrans V r₀ φ).mp hVal

/-- Consistency and non-reflexivity witness for $\mathbf{GL}$: $\bot$ and $\Box p \to p$ are
unprovable in `DerivesGL ∅`. -/
theorem gl_consistent_and_axiomT_unprovable {P : Type u} :
    ¬ DerivesGL (∅ : Set (UnimodalFormula P)) .bot ∧
    ∀ p : P, ¬ DerivesGL ∅ ((box (var p)).imp (var p)) :=
  ⟨not_derivesGL_bot, not_derivesGL_axiomT⟩

/-- Positive finite tree witness: the rooted-chain unraveling of `(Fin 2, <)` at `0` is a
finite transitive irreflexive rooted predecessor-linear tree. -/
theorem rootedChain_fin2_lt_tree :
    let R : Fin 2 → Fin 2 → Prop := (· < ·)
    let T := KripkeFrame.RootedChain R 0
    Finite T ∧
    (∀ x y z : T, KripkeFrame.rootedChainRel x y →
      KripkeFrame.rootedChainRel y z → KripkeFrame.rootedChainRel x z) ∧
    (∀ x : T, ¬ KripkeFrame.rootedChainRel x x) ∧
    (∃ r : T, ∀ x : T, x = r ∨ KripkeFrame.rootedChainRel r x) ∧
    (∀ u v z : T, KripkeFrame.rootedChainRel u z → KripkeFrame.rootedChainRel v z →
      u = v ∨ KripkeFrame.rootedChainRel u v ∨ KripkeFrame.rootedChainRel v u) :=
  ⟨KripkeFrame.finite_rootedChain (W := Fin 2) (R := (· < ·))
      (fun _ _ _ ↦ lt_trans) (fun _ ↦ lt_irrefl _) 0,
    KripkeFrame.rootedChainRel_trans, KripkeFrame.rootedChainRel_irrefl,
    ⟨KripkeFrame.RootedChain.root _ 0, KripkeFrame.eq_root_or_rootedChainRel⟩,
    KripkeFrame.rootedChainRel_tree⟩

/-- Negative tree witnesses: `(Fin 2, ≤)` fails irreflexivity, and the four-element diamond order
on `Fin 4` is finite, transitive, irreflexive, and rooted at `0` yet fails predecessor-linearity
(whereas its `KripkeFrame.RootedChain` unraveling satisfies `KripkeFrame.rootedChainRel_tree`). -/
theorem fin2_le_not_irrefl_and_diamond_not_predecessorLinear :
    (¬ ∀ x : Fin 2, ¬ (x ≤ x)) ∧
    (let R₄ : Fin 4 → Fin 4 → Prop := fun x y ↦
      (x = 0 ∧ (y = 1 ∨ y = 2 ∨ y = 3)) ∨ ((x = 1 ∨ x = 2) ∧ y = 3)
    (∀ x y z, R₄ x y → R₄ y z → R₄ x z) ∧
    (∀ x, ¬ R₄ x x) ∧
    (∀ x, x = 0 ∨ R₄ 0 x) ∧
    ¬ (∀ u v z, R₄ u z → R₄ v z → u = v ∨ R₄ u v ∨ R₄ v u) ∧
    (∀ u v z : KripkeFrame.RootedChain R₄ 0,
      KripkeFrame.rootedChainRel u z → KripkeFrame.rootedChainRel v z →
        u = v ∨ KripkeFrame.rootedChainRel u v ∨ KripkeFrame.rootedChainRel v u)) := by
  refine ⟨fun h ↦ h 0 le_rfl, ?_⟩
  intro R₄
  refine ⟨?_, ?_, ?_, ?_, KripkeFrame.rootedChainRel_tree⟩
  · intro x y z hxy hyz; fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [R₄]
  · intro x hx; fin_cases x <;> simp [R₄] at hx
  · intro x; fin_cases x <;> simp [R₄]
  · intro hLin
    rcases hLin 1 2 3 (by simp [R₄]) (by simp [R₄]) with h12 | h12 | h21
    · exact (by decide : (1 : Fin 4) ≠ 2) h12
    · simp [R₄] at h12
    · simp [R₄] at h21

/-! #### Bounded-Model Decidability of GL -/

private noncomputable def segerbergProfile {P : Type u} [DecidableEq P]
    (φ : UnimodalFormula P) : GLWorld φ → ({ψ // ψ ∈ subformulas φ} → Bool) :=
  Quotient.lift (s := glSetoid φ)
    (fun w ψ ↦ by classical exact decide (ψ.1 ∈ w.1))
    (fun _ _ h ↦ by funext ψ; classical exact decide_eq_decide.mpr (h ψ.1 ψ.2))

private lemma segerbergProfile_injective {P : Type u} [DecidableEq P]
    (φ : UnimodalFormula P) : Function.Injective (segerbergProfile φ) := by
  refine Quotient.ind₂ fun _ _ hEq ↦ toGLWorld_eq_iff.mpr fun ψ hψ ↦ ?_
  have hψEq := congrFun hEq ⟨ψ, hψ⟩
  classical simpa [segerbergProfile, decide_eq_decide] using hψEq

/-- **Bounded Segerberg Countermodel Theorem for $\mathbf{GL}$**: every non-theorem `φ` of
`DerivesGL ∅` is falsified on a finite transitive irreflexive frame on `Fin (n + 1)` with
cardinality bound `n + 1 ≤ 2 ^ (subformulas φ).card`. -/
theorem exists_bounded_fin_trans_irrefl_countermodel_of_not_derivesGL
    {P : Type u} [DecidableEq P] {φ : UnimodalFormula P} (hnot : ¬ DerivesGL ∅ φ) :
    ∃ (n : ℕ) (R : Fin (n + 1) → Fin (n + 1) → Prop)
      (V : P → Set (Fin (n + 1))) (w : Fin (n + 1)),
      n + 1 ≤ 2 ^ (subformulas φ).card ∧
      (∀ x y z, R x y → R y z → R x z) ∧ (∀ x, ¬ R x x) ∧ ¬ satisfies R V w φ := by
  classical
  obtain ⟨w₀, hφw₀⟩ := exists_canonicalWorld_not_mem isNormalLogic_derivesGL hnot
  let x₀ : GLWorld φ := toGLWorld φ w₀
  have hnsat : ¬ satisfies (segerbergRel φ) (segerbergVal φ) x₀ φ :=
    fun hsat ↦ hφw₀ ((satisfies_segerbergRel_iff (self_mem_subformulas φ) w₀).mp hsat)
  let _ : Fintype (GLWorld φ) := Fintype.ofFinite (GLWorld φ)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨x₀⟩).ne'
  have hcard : n + 1 ≤ 2 ^ (subformulas φ).card := by
    rw [← Nat.succ_eq_add_one, ← hn]
    calc
      Fintype.card (GLWorld φ)
        ≤ Fintype.card ({ψ // ψ ∈ subformulas φ} → Bool) :=
          Fintype.card_le_of_injective (segerbergProfile φ) (segerbergProfile_injective φ)
      _ = 2 ^ (subformulas φ).card := by simp [Fintype.card_bool]
  let e : GLWorld φ ≃ Fin (n + 1) := (Fintype.equivFin (GLWorld φ)).trans (finCongr hn)
  exact ⟨n, fun x y ↦ segerbergRel φ (e.symm x) (e.symm y),
    fun p ↦ e.symm ⁻¹' segerbergVal φ p, e x₀, hcard,
    fun _ _ _ hxy hyz ↦ segerbergRel_trans φ _ _ _ hxy hyz,
    fun x ↦ segerbergRel_irrefl φ (e.symm x),
    fun hsat ↦ hnsat ((satisfies_equiv_iff e (segerbergRel φ) (segerbergVal φ) x₀ φ).mp hsat)⟩

private lemma satisfies_congr_vars {P W : Type*} {R : W → W → Prop} [DecidableEq P]
    {V₁ V₂ : P → Set W} {ψ : UnimodalFormula P} (hV : ∀ p ∈ ψ.vars, V₁ p = V₂ p) (w : W) :
    satisfies R V₁ w ψ ↔ satisfies R V₂ w ψ := by
  induction ψ generalizing w with
  | var p => simp only [satisfies_var]; rw [hV p (by simp)]
  | bot => rfl
  | imp _ _ ih1 ih2 =>
    simp only [satisfies_imp]
    rw [ih1 (fun p hp ↦ hV p (by simp [hp])), ih2 (fun p hp ↦ hV p (by simp [hp]))]
  | box _ ih =>
    simp only [satisfies_box]
    exact forall_congr' fun u ↦ imp_congr_right fun _ ↦ ih hV u

private def evalBool {P : Type*} {n : ℕ} (R : Fin n → Fin n → Bool) (V : P → Fin n → Bool) :
    Fin n → UnimodalFormula P → Bool
  | w, .var p => V p w
  | _, .bot => false
  | w, .imp φ ψ => !(evalBool R V w φ) || evalBool R V w ψ
  | w, .box φ => decide (∀ u : Fin n, R w u = true → evalBool R V u φ = true)

private lemma evalBool_eq_true_iff {P : Type*} {n : ℕ} (R : Fin n → Fin n → Bool)
    (V : P → Fin n → Bool) (ψ : UnimodalFormula P) (w : Fin n) :
    evalBool R V w ψ = true ↔
      satisfies (fun x y ↦ R x y = true) (fun p ↦ {x | V p x = true}) w ψ := by
  induction ψ generalizing w with
  | var _ | bot => simp [evalBool]
  | imp α β ih1 ih2 =>
    simp only [evalBool, satisfies_imp, ← ih1, ← ih2]
    cases evalBool R V w α <;> cases evalBool R V w β <;> simp
  | box _ ih => simp only [evalBool, decide_eq_true_eq, satisfies_box, ih]

private abbrev ValidOnBoundedFinFrames {P : Type*} [DecidableEq P]
    (φ : UnimodalFormula P) : Prop :=
  ∀ (n : Fin (2 ^ (subformulas φ).card)) (R : Fin (n.1 + 1) → Fin (n.1 + 1) → Bool)
    (V : {p // p ∈ φ.vars} → Fin (n.1 + 1) → Bool) (w : Fin (n.1 + 1)),
    (∀ x y z : Fin (n.1 + 1), R x y = true → R y z = true → R x z = true) →
    (∀ x : Fin (n.1 + 1), R x x = false) →
    evalBool R (fun p x ↦ if h : p ∈ φ.vars then V ⟨p, h⟩ x else false) w φ = true

private lemma derivesGL_iff_validOnBoundedFinFrames {P : Type u} [DecidableEq P]
    (φ : UnimodalFormula P) : DerivesGL ∅ φ ↔ ValidOnBoundedFinFrames φ := by
  refine ⟨fun hGL n R V w hT hI ↦ (evalBool_eq_true_iff R _ φ w).mpr
      (hGL.frameValid_of_finite_trans_irrefl (fun x y ↦ R x y = true) hT
        (fun x hx ↦ Bool.false_ne_true (hI x ▸ hx)) _ w),
    fun hValid ↦ by_contra fun hnot ↦ ?_⟩
  obtain ⟨n₀, R, V, w₀, hcard, hT, hI, hnsat⟩ :=
    exists_bounded_fin_trans_irrefl_countermodel_of_not_derivesGL hnot
  classical
  let n : Fin (2 ^ (subformulas φ).card) := ⟨n₀, by omega⟩
  let Rb : Fin (n.1 + 1) → Fin (n.1 + 1) → Bool := fun x y ↦ decide (R x y)
  let Vb : {p // p ∈ φ.vars} → Fin (n.1 + 1) → Bool := fun p x ↦ decide (x ∈ V p.1)
  have heval := (evalBool_eq_true_iff Rb _ φ w₀).mp (hValid n Rb Vb w₀
    (fun _ _ _ h1 h2 ↦ decide_eq_true (hT _ _ _ (of_decide_eq_true h1) (of_decide_eq_true h2)))
    (fun _ ↦ decide_eq_false (hI _)))
  rw [satisfies_congr_vars (V₂ := V) (fun p hp ↦ by ext x; simp [hp, Vb])] at heval
  have hR : (fun x y : Fin (n.1 + 1) ↦ Rb x y = true) = R := by
    funext x y; exact propext (by simp [Rb])
  exact hnsat (hR ▸ heval)

/-- **Decidability of $\mathbf{GL}$**: constructive decision procedure for `DerivesGL ∅` via
bounded finite irreflexive transitive frames. -/
@[instance_reducible] def decidableProvabilityGL {P : Type u} [DecidableEq P] :
    DecidablePred (fun φ : UnimodalFormula P ↦ DerivesGL ∅ φ) := fun φ ↦
  decidable_of_iff (ValidOnBoundedFinFrames φ) (derivesGL_iff_validOnBoundedFinFrames φ).symm

/-! ### Part 3: de Jongh–Sambin Fixed-Point Theorem in GL -/

/-- Modalized occurrence predicate: every occurrence of `var p` lies under at least one `box`. -/
@[expose] def IsModalized {P : Type*} (p : P) : UnimodalFormula P → Prop
  | .var q => p ≠ q
  | .bot => True
  | .imp φ ψ => IsModalized p φ ∧ IsModalized p ψ
  | .box _ => True

/-- Definitional case-split equation for `IsModalized`. -/
lemma isModalized_def {P : Type*} (p : P) (φ : UnimodalFormula P) :
    IsModalized p φ = UnimodalFormula.casesOn φ (fun q ↦ p ≠ q) True
      (fun ψ χ ↦ IsModalized p ψ ∧ IsModalized p χ) (fun _ ↦ True) := by cases φ <;> rfl

/-- Simplification lemma for `IsModalized` on variables. -/
@[simp, grind =] lemma isModalized_var {P : Type*} (p q : P) :
    IsModalized p (.var q) ↔ p ≠ q := Iff.rfl

/-- Simplification lemma for `IsModalized` on falsum. -/
@[simp] lemma isModalized_bot {P : Type*} (p : P) :
    IsModalized p (.bot : UnimodalFormula P) := trivial

/-- Simplification lemma for `IsModalized` on implications. -/
@[simp, grind =] lemma isModalized_imp {P : Type*} (p : P) (φ ψ : UnimodalFormula P) :
    IsModalized p (φ.imp ψ) ↔ IsModalized p φ ∧ IsModalized p ψ := Iff.rfl

/-- Simplification lemma for `IsModalized` on boxed formulas. -/
@[simp] lemma isModalized_box {P : Type*} (p : P) (φ : UnimodalFormula P) :
    IsModalized p (.box φ) := trivial

/-- A variable `p` is modalized in `φ` iff it does not belong to `φ.unboxedVars`. -/
theorem isModalized_iff_not_mem_unboxedVars {P : Type*} [DecidableEq P]
    (p : P) (φ : UnimodalFormula P) : IsModalized p φ ↔ p ∉ φ.unboxedVars := by
  induction φ <;> simp [*]

private def renameVar {P Q : Type*} (f : P → Q) : UnimodalFormula P → UnimodalFormula Q
  | .var p => .var (f p)
  | .bot => .bot
  | .imp φ ψ => (renameVar f φ).imp (renameVar f ψ)
  | .box φ => .box (renameVar f φ)

private lemma mem_vars_renameVar_iff {P Q : Type*} [DecidableEq P] [DecidableEq Q]
    (f : P → Q) (φ : UnimodalFormula P) (q : Q) :
    q ∈ (renameVar f φ).vars ↔ ∃ p ∈ φ.vars, f p = q := by
  induction φ with
  | var p => simp [renameVar, eq_comm]
  | bot => simp [renameVar]
  | imp _ _ ih1 ih2 =>
    simp only [renameVar, vars_imp, Finset.mem_union, ih1, ih2]
    exact ⟨fun h ↦ h.elim (fun ⟨p, hp, hq⟩ ↦ ⟨p, Or.inl hp, hq⟩)
      (fun ⟨p, hp, hq⟩ ↦ ⟨p, Or.inr hp, hq⟩),
      fun ⟨p, hp, hq⟩ ↦ hp.elim (fun h ↦ Or.inl ⟨p, h, hq⟩) (fun h ↦ Or.inr ⟨p, h, hq⟩)⟩
  | box _ ih => exact ih

private lemma mem_vars_subst_iff {P : Type*} [DecidableEq P] (σ : P → UnimodalFormula P)
    (φ : UnimodalFormula P) (q : P) :
    q ∈ (φ.subst σ).vars ↔ ∃ r ∈ φ.vars, q ∈ (σ r).vars := by
  induction φ with
  | var _ | bot => simp
  | imp _ _ ih1 ih2 =>
    simp only [subst_imp, vars_imp, Finset.mem_union, ih1, ih2]
    exact ⟨fun h ↦ h.elim (fun ⟨r, hr, hq⟩ ↦ ⟨r, Or.inl hr, hq⟩)
      (fun ⟨r, hr, hq⟩ ↦ ⟨r, Or.inr hr, hq⟩),
      fun ⟨r, hr, hq⟩ ↦ hr.elim (fun h ↦ Or.inl ⟨r, h, hq⟩) (fun h ↦ Or.inr ⟨r, h, hq⟩)⟩
  | box _ ih => exact ih

private lemma not_mem_vars_substSingle {P : Type*} [DecidableEq P] {p q : P}
    {θ φ : UnimodalFormula P} (hθ : q ∉ θ.vars) (hφ : q ≠ p → q ∉ φ.vars) :
    q ∉ (φ.subst (fun r ↦ if r = p then θ else .var r)).vars := by
  rw [mem_vars_subst_iff]
  rintro ⟨r, hr, hq⟩
  by_cases hrp : r = p
  · simp only [hrp, ↓reduceIte] at hq
    exact hθ hq
  · simp only [hrp, ↓reduceIte, vars_var, Finset.mem_singleton] at hq
    exact hφ (hq ▸ hrp) (hq ▸ hr)

private lemma satisfies_renameVar_iff {P Q W : Type*} {R : W → W → Prop} (V : Q → Set W)
    (f : P → Q) (ψ : UnimodalFormula P) (w : W) :
    satisfies R V w (renameVar f ψ) ↔ satisfies R (V ∘ f) w ψ := by
  induction ψ generalizing w with
  | var _ | bot => rfl
  | imp _ _ ih1 ih2 => simp [renameVar, ih1, ih2]
  | box _ ih => simp [renameVar, ih]

private lemma satisfies_subst_congr {P W : Type*} {R : W → W → Prop}
    (hT : ∀ w u v : W, R w u → R u v → R w v) (V : P → Set W) {σ₁ σ₂ : P → UnimodalFormula P}
    (w : W) (hEq : ∀ p (x : W), (x = w ∨ R w x) → (satisfies R V x (σ₁ p) ↔ satisfies R V x (σ₂ p)))
    (ψ : UnimodalFormula P) :
    satisfies R V w (ψ.subst σ₁) ↔ satisfies R V w (ψ.subst σ₂) := by
  induction ψ generalizing w with
  | var p => exact hEq p w (Or.inl rfl)
  | bot => rfl
  | imp _ _ ih1 ih2 =>
    simp only [subst_imp, satisfies_imp]
    rw [ih1 w hEq, ih2 w hEq]
  | box _ ih =>
    simp only [subst_box, satisfies_box]
    refine forall_congr' fun u ↦ imp_congr_right fun hwu ↦ ih u fun p x hx ↦ hEq p x ?_
    exact hx.elim (fun h ↦ h ▸ Or.inr hwu) (fun hux ↦ Or.inr (hT w u x hwu hux))

private lemma satisfies_subst_modalized_congr {P W : Type*} [DecidableEq P] {R : W → W → Prop}
    (hT : ∀ w u v : W, R w u → R u v → R w v) (V : P → Set W) (p : P)
    (θ₁ θ₂ : UnimodalFormula P) (w : W)
    (hEq : ∀ u : W, R w u → (satisfies R V u θ₁ ↔ satisfies R V u θ₂))
    {ψ : UnimodalFormula P} (hmod : IsModalized p ψ) :
    satisfies R V w (ψ.subst (fun q ↦ if q = p then θ₁ else .var q)) ↔
      satisfies R V w (ψ.subst (fun q ↦ if q = p then θ₂ else .var q)) := by
  induction ψ with
  | var q =>
    by_cases hqp : q = p
    · exact absurd hqp.symm hmod
    · simp [hqp]
  | bot => rfl
  | imp _ _ ih1 ih2 =>
    simp only [subst_imp, satisfies_imp]
    rw [ih1 hmod.1, ih2 hmod.2]
  | box α _ =>
    simp only [subst_box, satisfies_box]
    refine forall_congr' fun u ↦ imp_congr_right fun hwu ↦
      satisfies_subst_congr hT V u (fun q x hx ↦ ?_) α
    by_cases hq : q = p
    · subst hq
      simpa using hx.elim (fun h ↦ h ▸ hEq u hwu) (fun hux ↦ hEq x (hT w u x hwu hux))
    · simp [hq]

private lemma wellFounded_inv_of_trans_irrefl {W : Type*} [Finite W] {R : W → W → Prop}
    (hT : ∀ w u v : W, R w u → R u v → R w v) (hI : ∀ w : W, ¬ R w w) :
    WellFounded (fun u v : W ↦ R v u) := by
  let _ : IsTrans W (fun u v : W ↦ R v u) := ⟨fun u v z huv hvz ↦ hT z v u hvz huv⟩
  let _ : Std.Irrefl (fun u v : W ↦ R v u) := ⟨hI⟩
  exact Finite.wellFounded_of_trans_of_irrefl (fun u v : W ↦ R v u)

/-- **de Jongh–Sambin Fixed-Point Uniqueness in $\mathbf{GL}$**: if `p` is modalized in `φ`, any
two fixed points `θ₁, θ₂` satisfy
$\mathbf{GL} \vdash (\boxdot(\theta_1 \leftrightarrow \varphi(\theta_1)) \land
\boxdot(\theta_2 \leftrightarrow \varphi(\theta_2))) \to (\theta_1 \leftrightarrow \theta_2)$. -/
theorem deJonghSambin_fixedPoint_unique {P : Type u} [DecidableEq P] {p : P}
    {φ : UnimodalFormula P} (hmod : IsModalized p φ) (θ₁ θ₂ : UnimodalFormula P) :
    DerivesGL ∅
      ((((θ₁.iff (φ.subst (fun q ↦ if q = p then θ₁ else .var q))).boxdot).and
        ((θ₂.iff (φ.subst (fun q ↦ if q = p then θ₂ else .var q))).boxdot)).imp
        (θ₁.iff θ₂)) := by
  refine derivesGL_empty_iff_forall_finite_trans_irrefl.{u, 0}.mpr
    fun W _ _ R hT hI V w ↦ ?_
  simp only [satisfies_imp, satisfies_and, satisfies_boxdot, satisfies_iff_connective]
  rintro ⟨⟨h1w, h1r⟩, ⟨h2w, h2r⟩⟩
  refine (wellFounded_inv_of_trans_irrefl hT hI).induction
    (C := fun u ↦ (u = w ∨ R w u) → (satisfies R V u θ₁ ↔ satisfies R V u θ₂)) w
    (fun u ih hu ↦ ?_) (Or.inl rfl)
  have h1u := hu.elim (fun h ↦ h ▸ h1w) (h1r u)
  have h2u := hu.elim (fun h ↦ h ▸ h2w) (h2r u)
  have hφu := satisfies_subst_modalized_congr hT V p θ₁ θ₂ u
    (fun v huv ↦ ih v huv (hu.elim (fun h ↦ h ▸ Or.inr huv)
      (fun hwu ↦ Or.inr (hT w u v hwu huv)))) hmod
  exact h1u.trans (hφu.trans h2u.symm)

private lemma singleBox_fixedPoint_sem {P W : Type*} [DecidableEq P] [Finite W]
    {R : W → W → Prop} (hT : ∀ w u v : W, R w u → R u v → R w v) (hI : ∀ w : W, ¬ R w w)
    (V : P → Set W) (p : P) (α : UnimodalFormula P) (w : W) :
    satisfies R V w (box (α.subst (fun q ↦ if q = p then .top else .var q))) ↔
      satisfies R V w (box (α.subst (fun q ↦
        if q = p then box (α.subst (fun q' ↦ if q' = p then .top else .var q')) else .var q))) := by
  set σ := box (α.subst (fun q ↦ if q = p then .top else .var q))
  refine ⟨fun hσ u hwu ↦ (satisfies_subst_congr hT V u (fun q x hx ↦ ?_) α).mpr (hσ u hwu),
    fun hBox ↦ ?_⟩
  · by_cases hq : q = p
    · subst hq
      simp only [↓reduceIte, satisfies_top, iff_true, σ, satisfies_box]
      exact fun z hxz ↦ hσ z (hx.elim (fun h ↦ hT w u z hwu (h ▸ hxz))
        (fun hux ↦ hT w u z hwu (hT u x z hux hxz)))
    · simp [hq]
  · by_contra hnot
    simp only [σ, satisfies_box, not_forall] at hnot
    obtain ⟨m, ⟨hwm, hm_not⟩, hm_max⟩ := (KripkeFrame.wellFounded_inv_iff_has_max R).mp
      (wellFounded_inv_of_trans_irrefl hT hI)
      {u | R w u ∧ ¬ satisfies R V u (α.subst (fun q ↦ if q = p then .top else .var q))}
      (let ⟨u, hwu, hu⟩ := hnot; ⟨u, hwu, hu⟩)
    have hEq : ∀ q (x : W), (x = m ∨ R m x) →
        (satisfies R V x (if q = p then σ else .var q) ↔
          satisfies R V x (if q = p then .top else .var q)) := by
      intro q x hx
      by_cases hq : q = p
      · subst hq
        simp only [↓reduceIte, satisfies_top, iff_true, σ, satisfies_box]
        intro z hxz
        have hmz : R m z := hx.elim (fun h ↦ h ▸ hxz) (fun hmx ↦ hT m x z hmx hxz)
        by_contra hz
        exact hm_max z ⟨hT w m z hwm hmz, hz⟩ hmz
      · simp [hq]
    exact hm_not ((satisfies_subst_congr hT V m hEq α).mp (hBox m hwm))

private def topBoxCount {P : Type*} [DecidableEq P] (p : P) : UnimodalFormula P → ℕ
  | .var _ | .bot => 0
  | .imp φ ψ => topBoxCount p φ + topBoxCount p ψ
  | .box α => if p ∈ α.vars then 1 else 0

private def findTopBox {P : Type*} [DecidableEq P] (p : P) :
    UnimodalFormula P → Option (UnimodalFormula P)
  | .var _ | .bot => none
  | .box α => if p ∈ α.vars then some α else none
  | .imp φ ψ => match findTopBox p φ with | some α => some α | none => findTopBox p ψ

private def replaceTopBox {P : Type*} [DecidableEq P] (α : UnimodalFormula P) :
    UnimodalFormula P → UnimodalFormula (Option P)
  | .var q => .var (some q)
  | .bot => .bot
  | .imp φ ψ => (replaceTopBox α φ).imp (replaceTopBox α ψ)
  | .box γ => if γ = α then .var none else .box (renameVar some γ)

private lemma not_mem_vars_of_findTopBox_none {P : Type*} [DecidableEq P] {p : P}
    {φ : UnimodalFormula P} (hmod : IsModalized p φ) (hnone : findTopBox p φ = none) :
    p ∉ φ.vars := by
  induction φ with
  | var _ => simpa using hmod
  | bot => simp
  | imp φ₁ φ₂ ih1 ih2 =>
    simp only [findTopBox] at hnone
    cases hf1 : findTopBox p φ₁ <;> rw [hf1] at hnone
    · simp only [vars_imp, Finset.mem_union, not_or]
      exact ⟨ih1 hmod.1 hf1, ih2 hmod.2 hnone⟩
    · cases hnone
  | box α =>
    simp only [findTopBox] at hnone
    split_ifs at hnone with hmem
    simpa using hmem

private lemma mem_vars_renameVar_some_iff {P : Type*} [DecidableEq P] (p : P)
    (φ : UnimodalFormula P) : some p ∈ (renameVar some φ).vars ↔ p ∈ φ.vars := by
  rw [mem_vars_renameVar_iff]
  exact ⟨fun ⟨q, hq, hEq⟩ ↦ (Option.some.inj hEq) ▸ hq, fun hp ↦ ⟨p, hp, rfl⟩⟩

private lemma topBoxCount_replaceTopBox_le {P : Type*} [DecidableEq P] (p : P)
    (α φ : UnimodalFormula P) : topBoxCount (some p) (replaceTopBox α φ) ≤ topBoxCount p φ := by
  induction φ with
  | var _ | bot => simp [replaceTopBox, topBoxCount]
  | imp _ _ ih1 ih2 =>
    simp only [replaceTopBox, topBoxCount]
    omega
  | box _ =>
    simp only [replaceTopBox]
    split_ifs <;> simp [topBoxCount, mem_vars_renameVar_some_iff]

private lemma topBoxCount_replaceTopBox_lt {P : Type*} [DecidableEq P] {p : P}
    {α φ : UnimodalFormula P} (h : findTopBox p φ = some α) :
    topBoxCount (some p) (replaceTopBox α φ) < topBoxCount p φ := by
  induction φ with
  | var _ | bot => cases h
  | box _ =>
    simp only [findTopBox] at h
    split_ifs at h with hocc
    cases h
    simp [replaceTopBox, topBoxCount, hocc]
  | imp φ₁ φ₂ ih1 ih2 =>
    simp only [findTopBox] at h
    cases hf1 : findTopBox p φ₁ <;> rw [hf1] at h
    · have := topBoxCount_replaceTopBox_le p α φ₁
      have := ih2 h
      simp only [replaceTopBox, topBoxCount]
      omega
    · cases h
      have := ih1 hf1
      have := topBoxCount_replaceTopBox_le p α φ₂
      simp only [replaceTopBox, topBoxCount]
      omega

private lemma isModalized_replaceTopBox {P : Type*} [DecidableEq P] {p : P}
    (α : UnimodalFormula P) {φ : UnimodalFormula P} (hmod : IsModalized p φ) :
    IsModalized (some p) (replaceTopBox α φ) := by
  induction φ with
  | var _ => exact fun heq ↦ hmod (Option.some.inj heq)
  | bot => trivial
  | imp _ _ ih1 ih2 => exact ⟨ih1 hmod.1, ih2 hmod.2⟩
  | box _ =>
    simp only [replaceTopBox]
    split_ifs <;> simp [Option.some_ne_none]

private lemma not_mem_vars_elim_of_not_mem_some {P : Type*} [DecidableEq P] (p : P)
    {τ : UnimodalFormula (Option P)} (hnone : none ∉ τ.vars) (hsome : some p ∉ τ.vars) :
    p ∉ (renameVar (Option.elim' p id) τ).vars := by
  rw [mem_vars_renameVar_iff]
  rintro ⟨o, ho, hEq⟩
  cases o with
  | none => exact hnone ho
  | some q =>
    simp only [Option.elim', id_eq] at hEq
    exact hsome (hEq ▸ ho)

private def sambinAux : (n : ℕ) → {P : Type u} → [DecidableEq P] → (p : P) →
    UnimodalFormula P → UnimodalFormula P
  | 0, _, _, _, φ => φ
  | n + 1, _, _, p, φ =>
    match findTopBox p φ with
    | none => φ
    | some α =>
      let ψ := replaceTopBox α φ
      let δ := sambinAux n (some p) ψ
      let β := (renameVar some α).subst (fun q ↦ if q = some p then δ else .var q)
      let σ := box (β.subst (fun q ↦ if q = none then .top else .var q))
      renameVar (Option.elim' p id) (δ.subst (fun q ↦ if q = none then σ else .var q))

/-- Explicit Sambin fixed-point formula (containing no occurrence of `p`) for a formula `φ` in
which `p` is modalized. -/
def sambinFixedPoint {P : Type u} [DecidableEq P] (p : P) (φ : UnimodalFormula P) :
    UnimodalFormula P := sambinAux (topBoxCount p φ) p φ

private lemma topBoxCount_eq_zero_of_not_mem_vars {P : Type*} [DecidableEq P] {p : P}
    {φ : UnimodalFormula P} (h : p ∉ φ.vars) : topBoxCount p φ = 0 := by
  induction φ with
  | var _ | bot => rfl
  | imp _ _ ih1 ih2 =>
    simp only [vars_imp, Finset.mem_union, not_or] at h
    simp [topBoxCount, ih1 h.1, ih2 h.2]
  | box α => simp [topBoxCount, show p ∉ α.vars from h]

/-- If `p` does not occur in `φ`, `sambinFixedPoint p φ` equals `φ`. -/
theorem sambinFixedPoint_of_not_mem_vars {P : Type u} [DecidableEq P] {p : P}
    {φ : UnimodalFormula P} (h : p ∉ φ.vars) : sambinFixedPoint p φ = φ := by
  simp [sambinFixedPoint, topBoxCount_eq_zero_of_not_mem_vars h, sambinAux]

/-- `sambinFixedPoint` on a propositional variable `var q`. -/
@[simp] theorem sambinFixedPoint_var {P : Type u} [DecidableEq P] (p q : P) :
    sambinFixedPoint p (.var q) = .var q := by
  simp [sambinFixedPoint, topBoxCount, sambinAux]

/-- `sambinFixedPoint` on falsum `bot`. -/
@[simp] theorem sambinFixedPoint_bot {P : Type u} [DecidableEq P] (p : P) :
    sambinFixedPoint p (.bot : UnimodalFormula P) = .bot := by
  simp [sambinFixedPoint, topBoxCount, sambinAux]

private lemma elim_rename_subst_box_aux {P : Type*} [DecidableEq P] (p : P)
    (α : UnimodalFormula P) :
    renameVar (Option.elim' p id)
      (((renameVar some α).subst (fun q ↦ if q = some p then .var none else .var q)).subst
        (fun q ↦ if q = none then .top else .var q)) =
      α.subst (fun q ↦ if q = p then .top else .var q) := by
  induction α with
  | var r =>
    by_cases hr : r = p
    · subst hr
      simp [renameVar, top_def, neg_def]
    · simp [renameVar, hr]
  | bot => rfl
  | imp _ _ ih1 ih2 => simp [renameVar, ih1, ih2]
  | box _ ih => simp [renameVar, ih]

/-- Explicit single-box Sambin fixed-point equation:
`sambinFixedPoint p (.box α) = .box (α.subst (fun q ↦ if q = p then .top else .var q))`. -/
@[simp] theorem sambinFixedPoint_box {P : Type u} [DecidableEq P] (p : P)
    (α : UnimodalFormula P) :
    sambinFixedPoint p (.box α) =
      .box (α.subst (fun q ↦ if q = p then .top else .var q)) := by
  by_cases hmem : p ∈ α.vars
  · simp only [sambinFixedPoint, topBoxCount, hmem, ↓reduceIte, sambinAux, findTopBox,
      replaceTopBox]
    simpa [renameVar] using elim_rename_subst_box_aux p α
  · rw [sambinFixedPoint_of_not_mem_vars (by simpa using hmem)]
    congr 1
    symm
    induction α with
    | var q => simp [show q ≠ p from fun h ↦ hmem (by simp [h])]
    | bot => rfl
    | imp _ _ ih1 ih2 =>
      simp only [vars_imp, Finset.mem_union, not_or] at hmem
      simp [ih1 hmem.1, ih2 hmem.2]
    | box _ ih => simp [ih hmem]

private lemma sambin_base_spec {P : Type*} [DecidableEq P] {p : P} {φ : UnimodalFormula P}
    (hmod : IsModalized p φ) (hnone : findTopBox p φ = none) :
    p ∉ φ.vars ∧ ∀ (W : Type v) [Finite W] (R : W → W → Prop),
      (∀ w u v : W, R w u → R u v → R w v) → (∀ w : W, ¬ R w w) → ∀ (V : P → Set W) (w : W),
        satisfies R V w φ ↔
          satisfies R V w (φ.subst (fun q ↦ if q = p then φ else .var q)) := by
  have hnot := not_mem_vars_of_findTopBox_none hmod hnone
  refine ⟨hnot, fun _ _ _ _ _ V w ↦ ?_⟩
  rw [satisfies_subst]
  exact satisfies_congr_vars (fun q hq ↦ by simp [show q ≠ p from fun h ↦ hnot (h ▸ hq)]) w

private lemma sambinAux_spec : ∀ (n : ℕ) {P : Type u} [DecidableEq P] (p : P)
    (φ : UnimodalFormula P), IsModalized p φ → topBoxCount p φ ≤ n →
    p ∉ (sambinAux n p φ).vars ∧
    ∀ (W : Type v) [Finite W] (R : W → W → Prop),
      (∀ w u v : W, R w u → R u v → R w v) → (∀ w : W, ¬ R w w) → ∀ (V : P → Set W) (w : W),
        satisfies R V w (sambinAux n p φ) ↔
          satisfies R V w (φ.subst (fun q ↦ if q = p then sambinAux n p φ else .var q)) := by
  intro n
  induction n with
  | zero =>
    intro P _ p φ hmod hcnt
    simp only [sambinAux]
    refine sambin_base_spec hmod ?_
    cases hf : findTopBox p φ with
    | none => rfl
    | some _ =>
      have := topBoxCount_replaceTopBox_lt hf
      omega
  | succ n ih =>
    intro P _ p φ hmod hcnt
    simp only [sambinAux]
    cases hf : findTopBox p φ with
    | none => exact sambin_base_spec hmod hf
    | some α =>
      -- Step 1: replace the selected top-level `□α` by a fresh placeholder `none` and apply IH.
      let ψ := replaceTopBox α φ
      obtain ⟨hδ_nop, hδ_sem⟩ := ih (some p) ψ (isModalized_replaceTopBox α hmod)
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (topBoxCount_replaceTopBox_lt hf) hcnt))
      let δ := sambinAux n (some p) ψ
      let β := (renameVar some α).subst (fun q ↦ if q = some p then δ else .var q)
      let σ := box (β.subst (fun q ↦ if q = none then .top else .var q))
      let τ := δ.subst (fun q ↦ if q = none then σ else .var q)
      let τ₀ := renameVar (Option.elim' p id) τ
      -- Step 2: verify `none` and `some p` are eliminated from `τ`, hence `p ∉ τ₀.vars`.
      have hσ_nn : none ∉ σ.vars :=
        not_mem_vars_substSingle (by simp) (fun h ↦ absurd rfl h)
      have hσ_np : some p ∉ σ.vars := not_mem_vars_substSingle (by simp)
        fun _ ↦ not_mem_vars_substSingle hδ_nop (fun h ↦ absurd rfl h)
      have hτ_nn : none ∉ τ.vars := not_mem_vars_substSingle hσ_nn (fun h ↦ absurd rfl h)
      refine ⟨not_mem_vars_elim_of_not_mem_some p hτ_nn
        (not_mem_vars_substSingle hσ_np fun _ ↦ hδ_nop), fun W _ R hT hI V w ↦ ?_⟩
      -- Step 3: relate valuations `V₀`, `V₁`, `Vp` via the single-box fixed-point equivalence.
      let V₀ : Option P → Set W := Option.elim' ∅ V
      let V₁ : Option P → Set W := Option.elim' (truthSet R V₀ σ) V
      let Vp : P → Set W := fun q ↦ if q = p then truthSet R V τ₀ else V q
      have hF1 : ∀ x : W, satisfies R V x τ₀ ↔ satisfies R V₁ x δ := fun x ↦ by
        rw [satisfies_renameVar_iff, satisfies_congr_vars (V₂ := V₀) (fun o ho ↦ by
          cases o with
          | none => exact absurd ho hτ_nn
          | some _ => rfl), satisfies_subst]
        exact satisfies_congr_vars (fun o _ ↦ by cases o <;> rfl) x
      have hTEq : truthSet R V τ₀ = truthSet R V₁ δ := Set.ext fun x ↦ hF1 x
      have hML : ∀ (γ : UnimodalFormula P) (x : W),
          satisfies R V₁ x ((renameVar some γ).subst (fun q ↦ if q = some p then δ else .var q)) ↔
            satisfies R Vp x γ := by
        intro γ x
        rw [satisfies_subst, satisfies_renameVar_iff]
        refine satisfies_congr_vars (fun q _ ↦ ?_) x
        by_cases hq : q = p <;> simp [hq, V₁, Vp, hTEq]
      have hF3 : ∀ x : W, satisfies R V₀ x σ ↔ satisfies R Vp x (box α) := fun x ↦ by
        rw [singleBox_fixedPoint_sem hT hI V₀ none β x]
        simp only [satisfies_box]
        refine forall_congr' fun u ↦ imp_congr_right fun _ ↦ ?_
        rw [satisfies_subst, satisfies_congr_vars (V₂ := V₁) (fun o _ ↦ by cases o <;> rfl)]
        exact hML α u
      -- Step 4: transfer satisfaction across `replaceTopBox α φ` and close the fixed point.
      have hF4 : ∀ (χ : UnimodalFormula P) (x : W),
          satisfies R V₁ x ((replaceTopBox α χ).subst (fun q ↦ if q = some p then δ else .var q)) ↔
            satisfies R Vp x χ := by
        intro χ
        induction χ with
        | var q =>
          intro x
          by_cases hq : q = p
          · subst hq
            simp only [replaceTopBox, subst_var, ↓reduceIte, satisfies_var,
              Vp, mem_truthSet_iff]
            exact (hF1 x).symm
          · simp [replaceTopBox, hq, V₁, Vp]
        | bot => intro _; rfl
        | imp _ _ i1 i2 => intro x; simp [replaceTopBox, i1, i2]
        | box γ =>
          intro x
          simp only [replaceTopBox]
          split_ifs with hγ
          · subst hγ
            simp only [subst_var, (Option.some_ne_none p).symm, ↓reduceIte,
              satisfies_var, V₁, Option.elim', mem_truthSet_iff]
            exact hF3 x
          · simp only [subst_box, satisfies_box]
            exact forall_congr' fun u ↦ imp_congr_right fun _ ↦ hML γ u
      change satisfies R V w τ₀ ↔ satisfies R V w (φ.subst (fun q ↦ if q = p then τ₀ else .var q))
      rw [hF1 w, hδ_sem W R hT hI V₁ w, hF4 φ w, satisfies_subst]
      exact satisfies_congr_vars (fun q _ ↦ by by_cases hq : q = p <;> simp [hq, Vp]) w

/-- **de Jongh–Sambin Explicit Fixed-Point Existence Theorem in $\mathbf{GL}$**: for every formula
`φ` in which `p` is modalized, `sambinFixedPoint p φ` contains no occurrence of `p`
(`p ∉ (sambinFixedPoint p φ).vars`) and satisfies $\mathbf{GL} \vdash \chi \leftrightarrow
\varphi(\chi)$. -/
theorem deJonghSambin_fixedPoint_exists {P : Type u} [DecidableEq P] {p : P}
    {φ : UnimodalFormula P} (hmod : IsModalized p φ) :
    p ∉ (sambinFixedPoint p φ).vars ∧
    DerivesGL ∅ ((sambinFixedPoint p φ).iff
      (φ.subst (fun q ↦ if q = p then sambinFixedPoint p φ else .var q))) := by
  obtain ⟨hnot, hsem⟩ := sambinAux_spec (topBoxCount p φ) p φ hmod (Nat.le_refl _)
  exact ⟨hnot, derivesGL_empty_iff_forall_finite_trans_irrefl.{u, 0}.mpr
    fun W _ _ R hT hI V w ↦ (satisfies_iff_connective R V w _ _).mpr (hsem W R hT hI V w)⟩

end Modal

end PaperLib.Logic.Godel
