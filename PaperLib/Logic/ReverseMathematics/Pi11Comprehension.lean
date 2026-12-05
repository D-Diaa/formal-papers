module

public import PaperLib.Logic.ReverseMathematics.TransfiniteHierarchy
public import PaperLib.Logic.ReverseMathematics.TuringIdeal
public import PaperLib.Logic.ReverseMathematics.UnsecuredTree

import Mathlib.Tactic.FinCases

/-!
# $\Pi^1_1$-Comprehension, Internal Simpson Normal Form, and the Subsystem Hierarchy

This module formalizes syntactic external and internal $\Pi^1_1$-comprehension, minimal-branch
prefix comprehension and the internal Simpson normal-form theorem over $\mathsf{ACA}_0$
$\omega$-models, the $\Pi^1_1$ Skolem-refutation representation of Knaster–Tarski least fixed
points of positive arithmetical operators, and the parameter-uniform $\omega$-model implication
hierarchy $\Pi^1_1\text{-}\mathsf{CA}_0 \implies \mathsf{FP} \implies \mathsf{ATR}_0 \implies
\mathsf{ACA}_0$:
- syntactic external $\Pi^1_1$-comprehension `pi11Comp` and `ModelsExtPi11CA0At`, unsecured-tree
  well-foundedness characterizations, Suslin functional bridges, the coded unsecured-tree relation
  `formulaUnsecuredKBRel` with its arithmetical definition `unsecuredKBRelFormula`, and internal
  $\Pi^1_1$-comprehension `ModelsIntPi11`, `intPi11Comp`, and `ModelsIntPi11CA0At`;
- coded-function closure (`IsACA0Model.isCodedFunction_const`, `IsACA0Model.isCodedFunction_id`,
  `IsACA0Model.range_encodeNatPrefix_mem`), comprehension of minimal-branch prefix codes
  (`IsACA0Model.minimalBranchPrefixCodes_mem`), coding of `minimalBranch V` in $\mathsf{ACA}_0$
  (`IsACA0Model.isCodedFunction_minimalBranch`), and the internal Simpson normal-form theorem
  (`IsACA0Model.modelsIntPi11_iff_isRelWellFounded`);
- Skolem refutation formulas `lfpPi11FormulaSingle` and `lfpPi11Formula` proving
  `PosArithFormula.lfp_eq_pi11Comp` ($\mathrm{lfp}(\Phi_{\varphi, Y}) =
  \Pi^1_1\text{-}\mathrm{Comp}(\psi_\varphi, \langle Y \rangle)$);
- parameter-uniform external and internal $\Pi^1_1\text{-}\mathsf{CA}_0$ $\omega$-models
  (`IsExtPi11CA0Model`, `IsIntPi11CA0Model`), the full subsystem implication chain, and nontrivial
  positive and negative model witnesses.

## Main declarations

* `formulaSecuringRel`, `pi11Comp`, `ModelsExtPi11CA0At`,
  `mem_pi11Comp_iff_wellFoundedOn_unsecuredSeqTree`, `IsSuslinFunctional.mem_pi11Comp_iff`,
  `formulaUnsecuredKBRel`, `unsecuredKBRelFormula`, `ModelsIntPi11`, `intPi11Comp`,
  `ModelsIntPi11CA0At`: external and internal $\Pi^1_1$-comprehension and unsecured-tree relations.
* `IsACA0Model.isCodedFunction_const`, `IsACA0Model.isCodedFunction_id`,
  `IsACA0Model.range_encodeNatPrefix_mem`, `IsACA0Model.minimalBranchPrefixCodes_mem`,
  `IsACA0Model.isCodedFunction_of_forall_isMinimalBranchPrefix`,
  `IsACA0Model.isCodedFunction_minimalBranch`,
  `IsACA0Model.modelsIntPi11_iff_isRelWellFounded`: minimal-branch prefixes in $\mathsf{ACA}_0$ and
  the internal Simpson normal-form theorem.
* `lfpPi11FormulaSingle`, `lfpPi11Formula`, `PosArithFormula.lfp_eq_pi11Comp`: $\Pi^1_1$
  Skolem-refutation normal form for least fixed points of positive arithmetical operators.
* `IsExtPi11CA0Model`, `IsIntPi11CA0Model`, `IsExtPi11CA0Model.isACA0Model`,
  `IsExtPi11CA0Model.lfp_mem`, `IsExtPi11CA0Model.isFPModel`, `IsExtPi11CA0Model.isATR0Model`,
  `IsExtPi11CA0Model.isIntPi11CA0Model`, `IsIntPi11CA0Model.isACA0Model`,
  `isExtPi11CA0Model_univ`, `isIntPi11CA0Model_univ`, `not_isExtPi11CA0Model_empty`,
  `not_isIntPi11CA0Model_empty`, `not_isExtPi11CA0Model_singleton_empty`,
  `not_isIntPi11CA0Model_singleton_empty`, `exists_isExtPi11CA0Model_nontrivial`,
  `exists_not_isExtPi11CA0Model_nontrivial`: parameter-uniform $\Pi^1_1\text{-}\mathsf{CA}_0$
  $\omega$-models, subsystem hierarchy implications, and witnesses.
-/

@[expose] public section

section SyntacticPi11Comprehension

/-- Securing relation $(u, \sigma) \mapsto \mathbb{N} \vDash \varphi[u, \ulcorner \sigma \urcorner,
Z]$ induced by a binary arithmetical formula $\varphi \in \mathrm{ArithFormula}\;2\;1$. -/
def formulaSecuringRel (φ : ArithFormula 2 1) (Z : Set ℕ) (u : ℕ) (σ : List ℕ) : Prop :=
  φ.Holds ![u, encodeSeq σ] ![Z]

/-- Definitional unfolding of `formulaSecuringRel`. -/
theorem formulaSecuringRel_def (φ : ArithFormula 2 1) (Z : Set ℕ) (u : ℕ) (σ : List ℕ) :
    formulaSecuringRel φ Z u σ = φ.Holds ![u, encodeSeq σ] ![Z] := rfl

/-- Characterization of `formulaSecuringRel`. -/
@[simp, grind =] theorem formulaSecuringRel_iff {φ : ArithFormula 2 1} {Z : Set ℕ} {u : ℕ}
    {σ : List ℕ} : formulaSecuringRel φ Z u σ ↔ φ.Holds ![u, encodeSeq σ] ![Z] := Iff.rfl

/-- External $\Pi^1_1$-comprehension set $\Pi^1_1\text{-}\mathrm{Comp}(\varphi, Z) = \{x \in
\mathbb{N} \mid \forall f : \mathbb{N} \to \mathbb{N},\; \exists n \in \mathbb{N},\;
\mathbb{N} \vDash \varphi[x, \overline{f}n, Z]\}$. -/
def pi11Comp (φ : ArithFormula 2 1) (Z : Set ℕ) : Set ℕ :=
  {x : ℕ | ∀ f : ℕ → ℕ, ∃ n : ℕ, φ.Holds ![x, encodeNatPrefix f n] ![Z]}

/-- Definitional unfolding of `pi11Comp`. -/
theorem pi11Comp_def (φ : ArithFormula 2 1) (Z : Set ℕ) :
    pi11Comp φ Z =
      {x : ℕ | ∀ f : ℕ → ℕ, ∃ n : ℕ, φ.Holds ![x, encodeNatPrefix f n] ![Z]} := rfl

/-- Membership characterization of `pi11Comp`. -/
theorem mem_pi11Comp_iff {φ : ArithFormula 2 1} {Z : Set ℕ} {x : ℕ} :
    x ∈ pi11Comp φ Z ↔
      ∀ f : ℕ → ℕ, ∃ n : ℕ, φ.Holds ![x, encodeNatPrefix f n] ![Z] := Iff.rfl

/-- $\mathcal{M}$ models external $\Pi^1_1$-comprehension at $Z$ if $Z \in \mathcal{M}$,
$\mathcal{M} \vDash \mathsf{ACA}_0$, and `pi11Comp φ Z ∈ M` for all $\varphi$. -/
def ModelsExtPi11CA0At (M : Set (Set ℕ)) (Z : Set ℕ) : Prop :=
  Z ∈ M ∧ IsACA0Model M ∧ ∀ φ : ArithFormula 2 1, pi11Comp φ Z ∈ M

/-- Definitional unfolding of `ModelsExtPi11CA0At`. -/
theorem modelsExtPi11CA0At_def (M : Set (Set ℕ)) (Z : Set ℕ) :
    ModelsExtPi11CA0At M Z =
      (Z ∈ M ∧ IsACA0Model M ∧ ∀ φ : ArithFormula 2 1, pi11Comp φ Z ∈ M) :=
  rfl

/-- Characterization of `ModelsExtPi11CA0At`. -/
theorem modelsExtPi11CA0At_iff {M : Set (Set ℕ)} {Z : Set ℕ} :
    ModelsExtPi11CA0At M Z ↔
      Z ∈ M ∧ IsACA0Model M ∧ ∀ φ : ArithFormula 2 1, pi11Comp φ Z ∈ M :=
  Iff.rfl

/-- A model of external $\Pi^1_1$-comprehension at $Z$ contains its parameter $Z$. -/
theorem ModelsExtPi11CA0At.param_mem {M : Set (Set ℕ)} {Z : Set ℕ}
    (h : ModelsExtPi11CA0At M Z) : Z ∈ M := h.1

/-- A model of external $\Pi^1_1$-comprehension at $Z$ is an $\mathsf{ACA}_0$ $\omega$-model. -/
theorem ModelsExtPi11CA0At.isACA0Model {M : Set (Set ℕ)} {Z : Set ℕ}
    (h : ModelsExtPi11CA0At M Z) : IsACA0Model M := h.2.1

/-- A model of external $\Pi^1_1$-comprehension at $Z$ contains `pi11Comp φ Z` for every `φ`. -/
theorem ModelsExtPi11CA0At.pi11Comp_mem {M : Set (Set ℕ)} {Z : Set ℕ}
    (h : ModelsExtPi11CA0At M Z) (φ : ArithFormula 2 1) : pi11Comp φ Z ∈ M := h.2.2 φ

/-- External Simpson normal form for `pi11Comp`: $x \in \Pi^1_1\text{-}\mathrm{Comp}(\varphi, Z)$
iff `List.unsecuredSeqTree (formulaSecuringRel φ Z) x` is well-founded under
`List.kleeneBrouwerLT`. -/
theorem mem_pi11Comp_iff_wellFoundedOn_unsecuredSeqTree (φ : ArithFormula 2 1) (Z : Set ℕ)
    (x : ℕ) :
    x ∈ pi11Comp φ Z ↔
      (List.unsecuredSeqTree (formulaSecuringRel φ Z) x).WellFoundedOn List.kleeneBrouwerLT := by
  rw [mem_pi11Comp_iff, ← List.forall_exists_prefix_iff_wellFoundedOn_unsecuredSeqTree]
  simp only [formulaSecuringRel_iff, encodeSeq_ofFn_eq_encodeNatPrefix]

/-- `pi11Comp φ Z` equals the `<_KB`-well-foundedness locus of its unsecured sequence trees. -/
theorem pi11Comp_eq_wellFoundedOn_locus (φ : ArithFormula 2 1) (Z : Set ℕ) :
    pi11Comp φ Z =
      {x : ℕ |
        (List.unsecuredSeqTree (formulaSecuringRel φ Z) x).WellFoundedOn
          List.kleeneBrouwerLT} :=
  Set.ext (mem_pi11Comp_iff_wellFoundedOn_unsecuredSeqTree φ Z)

/-- Bundled `List.KleeneBrouwer ℕ` external normal form for `pi11Comp φ Z`. -/
theorem mem_pi11Comp_iff_kleeneBrouwer_wellFoundedOn (φ : ArithFormula 2 1) (Z : Set ℕ)
    (x : ℕ) :
    x ∈ pi11Comp φ Z ↔
      (List.KleeneBrouwer.toList ⁻¹'
        List.unsecuredSeqTree (formulaSecuringRel φ Z) x).WellFoundedOn (· < ·) :=
  (mem_pi11Comp_iff_wellFoundedOn_unsecuredSeqTree φ Z x).trans
    (List.KleeneBrouwer.wellFoundedOn_iff_wellFoundedOn_kleeneBrouwerLT _).symm

/-- External $\Pi^1_1$-comprehension of `.bot` is empty. -/
@[simp, grind =] theorem pi11Comp_bot (Z : Set ℕ) : pi11Comp .bot Z = ∅ := by
  ext x; simp [mem_pi11Comp_iff]

/-- External $\Pi^1_1$-comprehension of `.top` is `Set.univ`. -/
@[simp, grind =] theorem pi11Comp_top (Z : Set ℕ) : pi11Comp .top Z = Set.univ := by
  ext x; simp only [mem_pi11Comp_iff, ArithFormula.holds_top, exists_const, forall_const,
    Set.mem_univ]

/-- Suslin functional characterization of `pi11Comp φ Z`. -/
theorem IsSuslinFunctional.mem_pi11Comp_iff {S : (ℕ → ℕ) → ℕ} (hS : IsSuslinFunctional S)
    (φ : ArithFormula 2 1) (Z : Set ℕ) (x : ℕ) :
    x ∈ pi11Comp φ Z ↔ S ({s : ℕ | φ.Holds ![x, s] ![Z]}.indicator 1) = 1 := by
  rw [mem_pi11Comp_iff_wellFoundedOn_unsecuredSeqTree,
    hS.apply_indicator_eq_one_iff_wellFoundedOn_unsecuredSeqTree]
  have htree : List.unsecuredSeqTree (formulaSecuringRel φ Z) x =
      List.unsecuredSeqTree (fun _ σ ↦ Encodable.encode σ ∈ {s : ℕ | φ.Holds ![x, s] ![Z]})
        0 := by
    ext σ; simp [encodeSeq_eq_encode]
  rw [htree]

/-- Canonical `suslinFunctional` characterization of `pi11Comp φ Z`. -/
theorem mem_pi11Comp_iff_suslinFunctional (φ : ArithFormula 2 1) (Z : Set ℕ) (x : ℕ) :
    x ∈ pi11Comp φ Z ↔ suslinFunctional ({s : ℕ | φ.Holds ![x, s] ![Z]}.indicator 1) = 1 :=
  isSuslinFunctional_suslinFunctional.mem_pi11Comp_iff φ Z x

/-- Coded unsecured-tree Kleene–Brouwer relation $s \prec_{\mathrm{KB}}^{\varphi, Z, x} t$. -/
def formulaUnsecuredKBRel (φ : ArithFormula 2 1) (Z : Set ℕ) (x s t : ℕ) : Prop :=
  codedUnsecuredKBRel (formulaSecuringRel φ Z) x s t

/-- Definitional unfolding of `formulaUnsecuredKBRel`. -/
theorem formulaUnsecuredKBRel_def (φ : ArithFormula 2 1) (Z : Set ℕ) (x s t : ℕ) :
    formulaUnsecuredKBRel φ Z x s t = codedUnsecuredKBRel (formulaSecuringRel φ Z) x s t := rfl

/-- Characterization of `formulaUnsecuredKBRel`. -/
@[simp, grind =] theorem formulaUnsecuredKBRel_iff {φ : ArithFormula 2 1} {Z : Set ℕ}
    {x s t : ℕ} :
    formulaUnsecuredKBRel φ Z x s t ↔
      codedUnsecuredKBRel (formulaSecuringRel φ Z) x s t := Iff.rfl

/-- Characterization of `formulaUnsecuredKBRel` in terms of `decodeSeq` and
`List.kleeneBrouwerLT`. -/
theorem formulaUnsecuredKBRel_iff_decodeSeq {φ : ArithFormula 2 1} {Z : Set ℕ} {x s t : ℕ} :
    formulaUnsecuredKBRel φ Z x s t ↔
      decodeSeq s ∈ List.unsecuredSeqTree (formulaSecuringRel φ Z) x ∧
      decodeSeq t ∈ List.unsecuredSeqTree (formulaSecuringRel φ Z) x ∧
      List.kleeneBrouwerLT (decodeSeq s) (decodeSeq t) := by
  simp only [formulaUnsecuredKBRel_iff, codedUnsecuredKBRel_iff, ← decodeSeq_eq_ofNat]

/-- Irreflexivity of `formulaUnsecuredKBRel`. -/
theorem formulaUnsecuredKBRel_irrefl (φ : ArithFormula 2 1) (Z : Set ℕ) (x s : ℕ) :
    ¬ formulaUnsecuredKBRel φ Z x s s := codedUnsecuredKBRel_irrefl (formulaSecuringRel φ Z) x s

/-- Transitivity of `formulaUnsecuredKBRel`. -/
theorem formulaUnsecuredKBRel_trans {φ : ArithFormula 2 1} {Z : Set ℕ} {x r s t : ℕ}
    (h₁ : formulaUnsecuredKBRel φ Z x r s) (h₂ : formulaUnsecuredKBRel φ Z x s t) :
    formulaUnsecuredKBRel φ Z x r t := codedUnsecuredKBRel_trans h₁ h₂

/-- For `.bot`, every prefix step `n + 1` strictly precedes `n` in `formulaUnsecuredKBRel`. -/
theorem formulaUnsecuredKBRel_bot_encodeNatPrefix_succ (Z : Set ℕ) (x : ℕ) (f : ℕ → ℕ)
    (n : ℕ) :
    formulaUnsecuredKBRel .bot Z x (encodeNatPrefix f (n + 1)) (encodeNatPrefix f n) :=
  codedUnsecuredKBRel_encodeNatPrefix_succ (fun _ h ↦ h) n

/-- For `.top`, `formulaUnsecuredKBRel` is everywhere false. -/
theorem not_formulaUnsecuredKBRel_top (Z : Set ℕ) (x s t : ℕ) :
    ¬ formulaUnsecuredKBRel .top Z x s t := by
  intro h; have hs := h.1
  rw [List.unsecuredSeqTree_eq_empty_of_nil (by simp)] at hs; exact hs

/-- Ternary first-order arithmetical formula in one set parameter defining
`formulaUnsecuredKBRel φ Z x s t` at assignment `![x, s, t]`. -/
def unsecuredKBRelFormula (φ : ArithFormula 2 1) : ArithFormula 3 1 :=
  let inTree (tu : ArithTerm 3) : ArithFormula 3 1 :=
    .ball (.succ (.seqLength tu)) (.not (φ.substVars ![.var 1, .seqTake tu.lift (.var 0)]))
  .and (inTree (.var 1)) (.and (inTree (.var 2)) (.kbLt (.var 1) (.var 2)))

/-- Definitional unfolding of `unsecuredKBRelFormula`. -/
theorem unsecuredKBRelFormula_def (φ : ArithFormula 2 1) :
    unsecuredKBRelFormula φ =
      let inTree (tu : ArithTerm 3) : ArithFormula 3 1 :=
        .ball (.succ (.seqLength tu)) (.not (φ.substVars ![.var 1, .seqTake tu.lift (.var 0)]))
      .and (inTree (.var 1)) (.and (inTree (.var 2)) (.kbLt (.var 1) (.var 2))) := rfl

/-- `unsecuredKBRelFormula φ` holds at `![x, s, t]` and `![Z]` iff
`formulaUnsecuredKBRel φ Z x s t` holds. -/
@[simp, grind =] theorem holds_unsecuredKBRelFormula_iff (φ : ArithFormula 2 1) (Z : Set ℕ)
    (x s t : ℕ) :
    (unsecuredKBRelFormula φ).Holds ![x, s, t] ![Z] ↔ formulaUnsecuredKBRel φ Z x s t := by
  have hin : ∀ (tu : ArithTerm 3),
      (ArithFormula.ball (.succ (.seqLength tu))
        (.not (φ.substVars ![.var 1, .seqTake tu.lift (.var 0)]))).Holds ![x, s, t] ![Z] ↔
        decodeSeq (tu.eval ![x, s, t]) ∈ List.unsecuredSeqTree (formulaSecuringRel φ Z) x := by
    intro tu
    simp only [ArithFormula.holds_ball, ArithTerm.eval_succ, ArithTerm.eval_seqLength,
      seqLength_def, Nat.lt_succ_iff, ArithFormula.holds_not, ArithFormula.holds_substVars,
      List.mem_unsecuredSeqTree_iff, formulaSecuringRel_iff]
    refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ not_congr ?_
    refine ArithFormula.holds_congr φ (fun j ↦ ?_) (fun _ ↦ rfl)
    fin_cases j <;> simp [seqTake_def]
  rw [unsecuredKBRelFormula_def, ArithFormula.holds_and, ArithFormula.holds_and, hin, hin,
    ArithFormula.holds_kbLt, formulaUnsecuredKBRel_iff_decodeSeq]
  rfl

/-- Internal $\omega$-model $\Pi^1_1$ evaluation $\mathcal{M} \vDash_{\Pi^1_1} \varphi(x, Z)$. -/
def ModelsIntPi11 (M : Set (Set ℕ)) (φ : ArithFormula 2 1) (x : ℕ) (Z : Set ℕ) : Prop :=
  ∀ f : ℕ → ℕ, IsCodedFunction M f → ∃ n : ℕ, φ.Holds ![x, encodeNatPrefix f n] ![Z]

/-- Definitional unfolding of `ModelsIntPi11`. -/
theorem modelsIntPi11_def (M : Set (Set ℕ)) (φ : ArithFormula 2 1) (x : ℕ) (Z : Set ℕ) :
    ModelsIntPi11 M φ x Z =
      (∀ f : ℕ → ℕ, IsCodedFunction M f →
        ∃ n : ℕ, φ.Holds ![x, encodeNatPrefix f n] ![Z]) :=
  rfl

/-- Characterization of `ModelsIntPi11`. -/
theorem modelsIntPi11_iff {M : Set (Set ℕ)} {φ : ArithFormula 2 1} {x : ℕ}
    {Z : Set ℕ} :
    ModelsIntPi11 M φ x Z ↔
      ∀ f : ℕ → ℕ, IsCodedFunction M f →
        ∃ n : ℕ, φ.Holds ![x, encodeNatPrefix f n] ![Z] :=
  Iff.rfl

/-- Internal $\Pi^1_1$-comprehension set $\{x \in \mathbb{N} \mid \mathcal{M} \vDash_{\Pi^1_1}
\varphi(x, Z)\}$. -/
def intPi11Comp (M : Set (Set ℕ)) (φ : ArithFormula 2 1) (Z : Set ℕ) : Set ℕ :=
  {x : ℕ | ModelsIntPi11 M φ x Z}

/-- Definitional unfolding of `intPi11Comp`. -/
theorem intPi11Comp_def (M : Set (Set ℕ)) (φ : ArithFormula 2 1) (Z : Set ℕ) :
    intPi11Comp M φ Z = {x : ℕ | ModelsIntPi11 M φ x Z} := rfl

/-- Membership characterization of `intPi11Comp`. -/
@[simp, grind =] theorem mem_intPi11Comp_iff {M : Set (Set ℕ)} {φ : ArithFormula 2 1}
    {Z : Set ℕ} {x : ℕ} : x ∈ intPi11Comp M φ Z ↔ ModelsIntPi11 M φ x Z := Iff.rfl

/-- $\mathcal{M}$ models internal $\Pi^1_1$-comprehension at $Z$
($\mathcal{M} \vDash \Pi^1_1\text{-}\mathsf{CA}_0(Z)$). -/
def ModelsIntPi11CA0At (M : Set (Set ℕ)) (Z : Set ℕ) : Prop :=
  Z ∈ M ∧ IsACA0Model M ∧ ∀ φ : ArithFormula 2 1, intPi11Comp M φ Z ∈ M

/-- Definitional unfolding of `ModelsIntPi11CA0At`. -/
theorem modelsIntPi11CA0At_def (M : Set (Set ℕ)) (Z : Set ℕ) :
    ModelsIntPi11CA0At M Z =
      (Z ∈ M ∧ IsACA0Model M ∧ ∀ φ : ArithFormula 2 1, intPi11Comp M φ Z ∈ M) := rfl

/-- Characterization of `ModelsIntPi11CA0At`. -/
theorem modelsIntPi11CA0At_iff {M : Set (Set ℕ)} {Z : Set ℕ} :
    ModelsIntPi11CA0At M Z ↔
      Z ∈ M ∧ IsACA0Model M ∧ ∀ φ : ArithFormula 2 1, intPi11Comp M φ Z ∈ M := Iff.rfl

/-- A model of internal $\Pi^1_1$-comprehension at $Z$ contains its parameter $Z$. -/
theorem ModelsIntPi11CA0At.param_mem {M : Set (Set ℕ)} {Z : Set ℕ}
    (h : ModelsIntPi11CA0At M Z) : Z ∈ M := h.1

/-- A model of internal $\Pi^1_1$-comprehension at $Z$ is an $\mathsf{ACA}_0$ $\omega$-model. -/
theorem ModelsIntPi11CA0At.isACA0Model {M : Set (Set ℕ)} {Z : Set ℕ}
    (h : ModelsIntPi11CA0At M Z) : IsACA0Model M := h.2.1

/-- A model of internal $\Pi^1_1$-comprehension at $Z$ contains `intPi11Comp M φ Z` for all `φ`. -/
theorem ModelsIntPi11CA0At.intPi11Comp_mem {M : Set (Set ℕ)} {Z : Set ℕ}
    (h : ModelsIntPi11CA0At M Z) (φ : ArithFormula 2 1) : intPi11Comp M φ Z ∈ M := h.2.2 φ

/-- External $\Pi^1_1$-comprehension is always contained in internal $\Pi^1_1$-comprehension. -/
theorem pi11Comp_subset_intPi11Comp (M : Set (Set ℕ)) (φ : ArithFormula 2 1) (Z : Set ℕ) :
    pi11Comp φ Z ⊆ intPi11Comp M φ Z := fun _ hx f _ ↦ hx f

/-- Over `Set.univ`, internal and external $\Pi^1_1$-comprehension coincide. -/
@[simp, grind =] theorem intPi11Comp_univ (φ : ArithFormula 2 1) (Z : Set ℕ) :
    intPi11Comp Set.univ φ Z = pi11Comp φ Z := by
  ext x; simp [modelsIntPi11_iff, mem_pi11Comp_iff, isCodedFunction_univ]

/-- Antitonicity of `intPi11Comp M φ Z` in the $\omega$-model $\mathcal{M}$. -/
theorem intPi11Comp_anti {M₁ M₂ : Set (Set ℕ)} (hM : M₁ ⊆ M₂) (φ : ArithFormula 2 1)
    (Z : Set ℕ) :
    intPi11Comp M₂ φ Z ⊆ intPi11Comp M₁ φ Z := fun _ hx f hf ↦ hx f (hf.mono hM)

/-- Internal $\Pi^1_1$-comprehension of `.top` is `Set.univ`. -/
@[simp, grind =] theorem intPi11Comp_top (M : Set (Set ℕ)) (Z : Set ℕ) :
    intPi11Comp M .top Z = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun _ ↦ pi11Comp_subset_intPi11Comp M .top Z (by simp)

end SyntacticPi11Comprehension

section MinimalBranchesAndInternalNormalForm

namespace IsACA0Model

/-- Every constant function $n \mapsto c$ is coded in any $\mathsf{ACA}_0$ $\omega$-model. -/
theorem isCodedFunction_const {M : Set (Set ℕ)} (hM : IsACA0Model M) (c : ℕ) :
    IsCodedFunction M (fun _ : ℕ ↦ c) := by
  rw [isCodedFunction_iff]
  exact hM.mem_of_arith0 (.eq (.const c) (.unpair2 (.var 0))) fun _ ↦ by
    simp [mem_cantorGraph_iff]

/-- The identity function $\mathrm{id}_{\mathbb{N}}$ is coded in any $\mathsf{ACA}_0$
$\omega$-model. -/
theorem isCodedFunction_id {M : Set (Set ℕ)} (hM : IsACA0Model M) :
    IsCodedFunction M (id : ℕ → ℕ) := by
  rw [isCodedFunction_iff]
  exact hM.mem_of_arith0 (.eq (.unpair1 (.var 0)) (.unpair2 (.var 0))) fun _ ↦ by
    simp [mem_cantorGraph_iff]

/-- If $f : \mathbb{N} \to \mathbb{N}$ is coded in an $\mathsf{ACA}_0$ $\omega$-model $\mathcal{M}$,
its prefix-code range $\{\overline{f}n \mid n \in \mathbb{N}\}$ belongs to $\mathcal{M}$. -/
theorem range_encodeNatPrefix_mem {M : Set (Set ℕ)} (hM : IsACA0Model M) {f : ℕ → ℕ}
    (hf : IsCodedFunction M f) : Set.range (encodeNatPrefix f) ∈ M := by
  refine hM.mem_of_arith1 (isCodedFunction_iff.mp hf)
    (.ball (.seqLength (.var 0)) (.mem 0 (.pair (.var 0) (.seqGet (.var 1) (.var 0))))) fun s ↦ ?_
  simp only [Set.mem_range, ArithFormula.holds_ball, ArithTerm.eval_seqLength,
    Matrix.cons_val_zero, ArithFormula.holds_mem, ArithTerm.eval_pair, ArithTerm.eval_var,
    ArithTerm.eval_seqGet, Fin.cons_zero, Fin.cons_one, pair_mem_cantorGraph_iff]
  constructor
  · rintro ⟨n, rfl⟩ i hi
    rw [seqLength_encodeNatPrefix] at hi
    rw [seqGet_encodeNatPrefix_of_lt f hi]
  · intro hall
    refine ⟨seqLength s, decodeSeq_injective ?_⟩
    rw [decodeSeq_encodeNatPrefix]
    refine List.ext_getElem (by simp [seqLength_def]) fun i _ hi₂ ↦ ?_
    have hi_len : i < seqLength s := by simpa [seqLength_def] using hi₂
    have hget : (decodeSeq s)[i] = seqGet s i := by
      rw [seqGet_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]
      rfl
    rw [List.getElem_ofFn]
    exact (hall i hi_len).trans hget.symm

/-- For $V \in \mathcal{M}$ in an $\mathsf{ACA}_0$ $\omega$-model $\mathcal{M}$, the code set
$\{w \in \mathbb{N} \mid \mathrm{IsMinimalBranchPrefix}\;V\;(\mathrm{decodeSeq}\;w)\}$ belongs to
$\mathcal{M}$. -/
theorem minimalBranchPrefixCodes_mem {M : Set (Set ℕ)} (hM : IsACA0Model M) {V : Set ℕ}
    (hV : V ∈ M) : {w : ℕ | IsMinimalBranchPrefix V (decodeSeq w)} ∈ M := by
  let isPref (tw ts : ArithTerm 2) : ArithFormula 2 1 :=
    .and (.le (.seqLength tw) (.seqLength ts)) (.eq (.seqTake ts (.seqLength tw)) tw)
  let φ : ArithFormula 1 1 :=
    .and
      (.ex (.and (.mem 0 (.var 0)) (.and (isPref (.var 1) (.var 0)) (.ne (.var 0) (.var 1)))))
      (.all (.imp (.and (.mem 0 (.var 0)) (.kbLt (.var 0) (.var 1))) (isPref (.var 1) (.var 0))))
  refine hM.mem_of_arith1 hV φ fun w ↦ ?_
  simp only [Set.mem_ofPred_eq, isMinimalBranchPrefix_iff, ← decodeSeq_eq_ofNat, ne_eq,
    decodeSeq_inj, isPrefix_decodeSeq_iff, φ, isPref, ArithFormula.holds_and,
    ArithFormula.holds_ex, ArithFormula.holds_all, ArithFormula.holds_imp, ArithFormula.holds_mem,
    ArithFormula.holds_le, ArithFormula.holds_eq, ArithFormula.holds_ne, ArithFormula.holds_kbLt,
    ArithTerm.eval_seqLength, ArithTerm.eval_seqTake, ArithTerm.eval_var, Fin.cons_zero,
    Fin.cons_one, Matrix.cons_val_zero, and_imp]

/-- Over $\mathsf{ACA}_0$, if $V \in \mathcal{M}$ and every finite prefix of $f : \mathbb{N} \to
\mathbb{N}$ is a minimal-branch prefix for $V$, then $f$ is coded in $\mathcal{M}$. -/
theorem isCodedFunction_of_forall_isMinimalBranchPrefix {M : Set (Set ℕ)} (hM : IsACA0Model M)
    {V : Set ℕ} (hV : V ∈ M) {f : ℕ → ℕ}
    (hf : ∀ n : ℕ, IsMinimalBranchPrefix V (List.ofFn (fun i : Fin n ↦ f i))) :
    IsCodedFunction M f := by
  rw [isCodedFunction_iff]
  refine hM.mem_of_arith1 (hM.minimalBranchPrefixCodes_mem hV)
    (.ex (.and (.mem 0 (.var 0))
      (.and (.eq (.seqLength (.var 0)) (.succ (.unpair1 (.var 1))))
        (.eq (.seqLast (.var 0)) (.unpair2 (.var 1)))))) fun p ↦ ?_
  simp only [mem_cantorGraph_iff, ArithFormula.holds_ex, ArithFormula.holds_and,
    ArithFormula.holds_mem, ArithFormula.holds_eq, ArithTerm.eval_seqLength, ArithTerm.eval_succ,
    ArithTerm.eval_unpair1, ArithTerm.eval_seqLast, ArithTerm.eval_unpair2, ArithTerm.eval_var,
    Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Set.mem_ofPred_eq]
  constructor
  · intro hp
    refine ⟨encodeNatPrefix f (p.unpair.1 + 1), ?_, seqLength_encodeNatPrefix f _, ?_⟩
    · rw [decodeSeq_encodeNatPrefix]; exact hf (p.unpair.1 + 1)
    · rw [seqLast_encodeNatPrefix_succ, hp]
  · rintro ⟨w, hwW, hlen, hlast⟩
    have hdec_eq : decodeSeq w = List.ofFn (fun i : Fin (p.unpair.1 + 1) ↦ f i) :=
      hwW.eq_of_length_eq (hf (p.unpair.1 + 1)) (by simpa [seqLength_def] using hlen)
    have hw_eq : w = encodeNatPrefix f (p.unpair.1 + 1) := by
      rw [← encodeSeq_ofFn_eq_encodeNatPrefix, ← hdec_eq, encodeSeq_decodeSeq]
    rw [← hlast, hw_eq, seqLast_encodeNatPrefix_succ]

/-- Over $\mathsf{ACA}_0$, for any nonempty $V \in \mathcal{M}$ with no `<_KB`-minimal decoded
sequence, `minimalBranch V` is coded in $\mathcal{M}$. -/
theorem isCodedFunction_minimalBranch {M : Set (Set ℕ)} (hM : IsACA0Model M) {V : Set ℕ}
    (hVM : V ∈ M) (hV : V.Nonempty)
    (hno_min : ∀ s ∈ V, ∃ t ∈ V,
      List.kleeneBrouwerLT (Denumerable.ofNat (List ℕ) t) (Denumerable.ofNat (List ℕ) s)) :
    IsCodedFunction M (minimalBranch V) :=
  hM.isCodedFunction_of_forall_isMinimalBranchPrefix hVM
    (isMinimalBranchPrefix_ofFn_minimalBranch hV hno_min)

/-- **Internal Simpson Normal-Form Theorem**: over any $\mathsf{ACA}_0$ $\omega$-model
$\mathcal{M}$, $\mathcal{M} \vDash_{\Pi^1_1} \varphi(x, Z)$ holds if and only if
`formulaUnsecuredKBRel φ Z x` is well-founded relative to $\mathcal{M}$. -/
theorem modelsIntPi11_iff_isRelWellFounded {M : Set (Set ℕ)} (hM : IsACA0Model M)
    (φ : ArithFormula 2 1) (x : ℕ) (Z : Set ℕ) :
    ModelsIntPi11 M φ x Z ↔ IsRelWellFounded M (formulaUnsecuredKBRel φ Z x) := by
  have h := forall_mem_exists_prefix_iff_isRelWellFounded_codedUnsecuredKBRel
    (M := M) (C := {f : ℕ → ℕ | IsCodedFunction M f}) (θ := formulaSecuringRel φ Z) (x := x)
    (fun _ hf ↦ hM.range_encodeNatPrefix_mem hf)
    (fun _ hVM hV hno ↦ hM.isCodedFunction_minimalBranch hVM hV hno)
  rw [modelsIntPi11_iff]
  change (∀ f : ℕ → ℕ, IsCodedFunction M f →
      ∃ n : ℕ, φ.Holds ![x, encodeNatPrefix f n] ![Z]) ↔
    IsRelWellFounded M (codedUnsecuredKBRel (formulaSecuringRel φ Z) x)
  simpa only [Set.mem_ofPred_eq, formulaSecuringRel_iff,
    encodeSeq_ofFn_eq_encodeNatPrefix] using h

/-- Over $\mathsf{ACA}_0$, `intPi11Comp M φ Z` equals the $\mathcal{M}$-well-foundedness locus of
`formulaUnsecuredKBRel φ Z`. -/
theorem intPi11Comp_eq_isRelWellFounded_locus {M : Set (Set ℕ)} (hM : IsACA0Model M)
    (φ : ArithFormula 2 1) (Z : Set ℕ) :
    intPi11Comp M φ Z = {x : ℕ | IsRelWellFounded M (formulaUnsecuredKBRel φ Z x)} :=
  Set.ext fun x ↦ hM.modelsIntPi11_iff_isRelWellFounded φ x Z

end IsACA0Model

/-- Characterization of `ModelsIntPi11CA0At M Z` via the $\mathcal{M}$-well-foundedness locus of
`formulaUnsecuredKBRel`. -/
theorem modelsIntPi11CA0At_iff_isRelWellFounded_locus_mem {M : Set (Set ℕ)} {Z : Set ℕ} :
    ModelsIntPi11CA0At M Z ↔
      Z ∈ M ∧ IsACA0Model M ∧
        ∀ φ : ArithFormula 2 1,
          {x : ℕ | IsRelWellFounded M (formulaUnsecuredKBRel φ Z x)} ∈ M := by
  rw [modelsIntPi11CA0At_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun hM ↦ forall_congr' fun φ ↦ by
    rw [hM.intPi11Comp_eq_isRelWellFounded_locus φ Z]

/-- `Set.univ` models external $\Pi^1_1$-comprehension at every parameter $Z$. -/
theorem modelsExtPi11CA0At_univ (Z : Set ℕ) : ModelsExtPi11CA0At Set.univ Z :=
  ⟨Set.mem_univ Z, isACA0Model_univ, fun _ ↦ Set.mem_univ _⟩

/-- `Set.univ` models internal $\Pi^1_1$-comprehension at every parameter $Z$. -/
theorem modelsIntPi11CA0At_univ (Z : Set ℕ) : ModelsIntPi11CA0At Set.univ Z :=
  ⟨Set.mem_univ Z, isACA0Model_univ, fun _ ↦ Set.mem_univ _⟩

/-- $\emptyset$ fails external $\Pi^1_1$-comprehension at every parameter $Z$. -/
theorem not_modelsExtPi11CA0At_empty (Z : Set ℕ) : ¬ ModelsExtPi11CA0At ∅ Z :=
  fun h ↦ h.param_mem

/-- $\emptyset$ fails internal $\Pi^1_1$-comprehension at every parameter $Z$. -/
theorem not_modelsIntPi11CA0At_empty (Z : Set ℕ) : ¬ ModelsIntPi11CA0At ∅ Z :=
  fun h ↦ h.param_mem

/-- $\{\emptyset\}$ fails external $\Pi^1_1$-comprehension at $Z = \emptyset$. -/
theorem not_modelsExtPi11CA0At_singleton_empty : ¬ ModelsExtPi11CA0At {∅} ∅ := by
  intro h
  have huniv : (Set.univ : Set ℕ) ∈ ({∅} : Set (Set ℕ)) := by
    simpa only [pi11Comp_top] using h.pi11Comp_mem .top
  have h0 : (0 : ℕ) ∈ (∅ : Set ℕ) := Set.mem_singleton_iff.mp huniv ▸ Set.mem_univ 0
  exact h0

/-- $\{\emptyset\}$ fails internal $\Pi^1_1$-comprehension at $Z = \emptyset$. -/
theorem not_modelsIntPi11CA0At_singleton_empty : ¬ ModelsIntPi11CA0At {∅} ∅ := by
  intro h
  have huniv : (Set.univ : Set ℕ) ∈ ({∅} : Set (Set ℕ)) := by
    simpa only [intPi11Comp_top] using h.intPi11Comp_mem .top
  have h0 : (0 : ℕ) ∈ (∅ : Set ℕ) := Set.mem_singleton_iff.mp huniv ▸ Set.mem_univ 0
  exact h0

end MinimalBranchesAndInternalNormalForm

end

public section

section SkolemRefutationLfp

private def tupleCodeTerm : (m : ℕ) → ArithTerm m
  | 0 => .const 0
  | m + 1 => .seqCons (.var 0) (tupleCodeTerm m).lift

private theorem eval_tupleCodeTerm {m : ℕ} (v : Fin m → ℕ) :
    (tupleCodeTerm m).eval v = encodeSeq (List.ofFn v) := by
  induction m with
  | zero => simp [tupleCodeTerm]
  | succ m ih =>
    have hv : v = Fin.cons (v 0) (v ∘ Fin.succ) := (Fin.cons_self_tail v).symm
    conv_lhs => rw [hv]
    simp [tupleCodeTerm, ih (v ∘ Fin.succ), seqCons_def, List.ofFn_succ]; rfl

private def skolemKey {m k : ℕ} (ψ : PosArithFormula m k) (v : Fin m → ℕ) : ℕ :=
  2 * Nat.pair m (Nat.pair ψ.encode (encodeSeq (List.ofFn v))) + 1

private def skolemKeyTerm {m k : ℕ} (ψ : PosArithFormula m k) : ArithTerm m :=
  .succ (.double (.pair (.const m) (.pair (.const ψ.encode) (tupleCodeTerm m))))

private theorem eval_skolemKeyTerm {m k : ℕ} (ψ : PosArithFormula m k) (v : Fin m → ℕ) :
    (skolemKeyTerm ψ).eval v = skolemKey ψ v := by
  simp [skolemKeyTerm, skolemKey, eval_tupleCodeTerm]

private def Refutes {k : ℕ} (f : ℕ → ℕ) (Y : Fin k → Set ℕ) :
    ∀ {m : ℕ}, PosArithFormula m k → (Fin m → ℕ) → Prop
  | _, .base χ, v => ¬ χ.Holds v Y
  | _, .memTarget t, v => f (2 * t.eval v) ≠ 0
  | _, .and ψ₁ ψ₂, v =>
      (f (skolemKey (.and ψ₁ ψ₂) v) = 0 ∧ Refutes f Y ψ₁ v) ∨
      (f (skolemKey (.and ψ₁ ψ₂) v) ≠ 0 ∧ Refutes f Y ψ₂ v)
  | _, .or ψ₁ ψ₂, v => Refutes f Y ψ₁ v ∧ Refutes f Y ψ₂ v
  | _, .all ψ₁, v => Refutes f Y ψ₁ (Fin.cons (f (skolemKey (.all ψ₁) v)) v)
  | _, .ex ψ₁, v => ∀ u : ℕ, Refutes f Y ψ₁ (Fin.cons u v)

private theorem not_holds_of_refutes {m k : ℕ} (ψ : PosArithFormula m k) (f : ℕ → ℕ)
    (Y : Fin k → Set ℕ) (v : Fin m → ℕ) (hr : Refutes f Y ψ v) :
    ¬ ψ.Holds v {a : ℕ | f (2 * a) = 0} Y := by
  induction ψ with
  | base _ => exact hr
  | memTarget _ => exact hr
  | and _ _ ih₁ ih₂ =>
    exact fun ⟨h₁, h₂⟩ ↦
      hr.elim (fun ⟨_, hr₁⟩ ↦ ih₁ Y v hr₁ h₁)
        (fun ⟨_, hr₂⟩ ↦ ih₂ Y v hr₂ h₂)
  | or _ _ ih₁ ih₂ => exact fun h ↦ h.elim (ih₁ Y v hr.1) (ih₂ Y v hr.2)
  | all _ ih => exact fun hall ↦ ih Y _ hr (hall _)
  | ex _ ih => exact fun ⟨u, hu⟩ ↦ ih Y _ (hr u) hu

private noncomputable def skolemOdd {k : ℕ} (X : Set ℕ) (Y : Fin k → Set ℕ)
    (m code vcode : ℕ) : ℕ := by
  classical
  let v : Fin m → ℕ := fun i ↦ seqGet vcode i.val
  exact match PosArithFormula.decode m k code with
    | some (.and ψ₁ _) => if ¬ ψ₁.Holds v X Y then 0 else 1
    | some (.all ψ₁) =>
        if h : ∃ u : ℕ, ¬ ψ₁.Holds (Fin.cons u v) X Y then Classical.choose h else 0
    | _ => 0

private noncomputable def skolemFunc {k : ℕ} (X : Set ℕ) (Y : Fin k → Set ℕ)
    (n : ℕ) : ℕ := by
  classical
  exact if n % 2 = 0 then (if n / 2 ∈ X then 0 else 1)
  else skolemOdd X Y (n / 2).unpair.1 (n / 2).unpair.2.unpair.1 (n / 2).unpair.2.unpair.2

private theorem skolemFunc_even_eq_zero_iff {k : ℕ} (X : Set ℕ) (Y : Fin k → Set ℕ)
    (a : ℕ) :
    skolemFunc X Y (2 * a) = 0 ↔ a ∈ X := by classical simp [skolemFunc]

private theorem skolemFunc_skolemKey {m k : ℕ} (X : Set ℕ) (Y : Fin k → Set ℕ)
    (ψ : PosArithFormula m k) (v : Fin m → ℕ) :
    skolemFunc X Y (skolemKey ψ v) = skolemOdd X Y m ψ.encode (encodeSeq (List.ofFn v)) := by
  have hmod : skolemKey ψ v % 2 = 1 := by simp [skolemKey]
  have hdiv : skolemKey ψ v / 2 = Nat.pair m (Nat.pair ψ.encode (encodeSeq (List.ofFn v))) := by
    simp only [skolemKey]; omega
  simp [skolemFunc, hmod, hdiv]

private theorem refutes_skolemFunc_of_not_holds {m k : ℕ} (ψ : PosArithFormula m k) (X : Set ℕ)
    (Y : Fin k → Set ℕ) (v : Fin m → ℕ) (hnot : ¬ ψ.Holds v X Y) :
    Refutes (skolemFunc X Y) Y ψ v := by
  classical
  induction ψ with
  | base _ => exact hnot
  | memTarget t => exact mt (skolemFunc_even_eq_zero_iff X Y (t.eval v)).mp hnot
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [PosArithFormula.holds_and, not_and_or] at hnot
    simp only [Refutes, skolemFunc_skolemKey, skolemOdd, PosArithFormula.decode_encode,
      seqGet_encodeSeq_ofFn]
    by_cases h₁ : ¬ ψ₁.Holds v X Y
    · exact Or.inl ⟨ite_eq_left h₁, ih₁ Y v h₁⟩
    · exact Or.inr
        ⟨by rw [ite_eq_right h₁]; exact one_ne_zero, ih₂ Y v (hnot.resolve_left h₁)⟩
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [PosArithFormula.holds_or, not_or] at hnot
    exact ⟨ih₁ Y v hnot.1, ih₂ Y v hnot.2⟩
  | all ψ₁ ih =>
    simp only [PosArithFormula.holds_all, not_forall] at hnot
    simp only [Refutes, skolemFunc_skolemKey, skolemOdd, PosArithFormula.decode_encode,
      seqGet_encodeSeq_ofFn, dite_eq_left hnot]
    exact ih Y _ (Classical.choose_spec hnot)
  | ex ψ₁ ih =>
    simp only [PosArithFormula.holds_ex, not_exists] at hnot
    exact fun u ↦ ih Y _ (hnot u)

private def substSecond {m : ℕ} (tu : ArithTerm (m + 1)) : Fin (m + 2) → ArithTerm (m + 1) :=
  Fin.cases (.var 0) (Fin.cases tu (fun j ↦ .var j.succ))

private def swap01 {m : ℕ} : Fin (m + 2) → Fin (m + 2) :=
  Fin.cases 1 (Fin.cases 0 (fun j ↦ j.succ.succ))

private def violatesFormula : ∀ {m k : ℕ}, PosArithFormula m k → ArithFormula (m + 1) k
  | _, _, .base χ => χ.liftVar
  | _, _, .memTarget t =>
      .and (.lt (.double t.lift) (.seqLength (.var 0)))
        (.eq (.seqGet (.var 0) (.double t.lift)) (.const 0))
  | _, _, .and ψ₁ ψ₂ =>
      let kt := (skolemKeyTerm (.and ψ₁ ψ₂)).lift
      .and (.lt kt (.seqLength (.var 0)))
        (.or (.and (.eq (.seqGet (.var 0) kt) (.const 0)) (violatesFormula ψ₁))
             (.and (.ne (.seqGet (.var 0) kt) (.const 0)) (violatesFormula ψ₂)))
  | _, _, .or ψ₁ ψ₂ => .or (violatesFormula ψ₁) (violatesFormula ψ₂)
  | _, _, .all ψ₁ =>
      let kt := (skolemKeyTerm (.all ψ₁)).lift
      .and (.lt kt (.seqLength (.var 0)))
        ((violatesFormula ψ₁).substVars (substSecond (.seqGet (.var 0) kt)))
  | _, _, .ex ψ₁ => .ex ((violatesFormula ψ₁).renameVars swap01)

private theorem holds_violatesFormula_memTarget_iff {m k : ℕ} (t : ArithTerm m) (f : ℕ → ℕ)
    (Y : Fin k → Set ℕ) (v : Fin m → ℕ) (n : ℕ) :
    (violatesFormula (.memTarget (k := k) t)).Holds (Fin.cons (encodeNatPrefix f n) v) Y ↔
      2 * t.eval v < n ∧ f (2 * t.eval v) = 0 := by
  simp only [violatesFormula, ArithFormula.holds_and, ArithFormula.holds_lt, ArithFormula.holds_eq,
    ArithTerm.eval_double, ArithTerm.eval_lift, ArithTerm.eval_seqLength, ArithTerm.eval_seqGet,
    ArithTerm.eval_var, ArithTerm.eval_const, Fin.cons_zero, seqLength_encodeNatPrefix]
  exact and_congr_right fun hlt ↦ by rw [seqGet_encodeNatPrefix_of_lt f hlt]

private theorem holds_violatesFormula_and_iff {m k : ℕ} (ψ₁ ψ₂ : PosArithFormula m k)
    (f : ℕ → ℕ) (Y : Fin k → Set ℕ) (v : Fin m → ℕ) (n : ℕ) :
    (violatesFormula (ψ₁.and ψ₂)).Holds (Fin.cons (encodeNatPrefix f n) v) Y ↔
      skolemKey (ψ₁.and ψ₂) v < n ∧
        ((f (skolemKey (ψ₁.and ψ₂) v) = 0 ∧
            (violatesFormula ψ₁).Holds (Fin.cons (encodeNatPrefix f n) v) Y) ∨
         (f (skolemKey (ψ₁.and ψ₂) v) ≠ 0 ∧
            (violatesFormula ψ₂).Holds (Fin.cons (encodeNatPrefix f n) v) Y)) := by
  simp only [violatesFormula, ArithFormula.holds_and, ArithFormula.holds_or, ArithFormula.holds_lt,
    ArithFormula.holds_eq, ArithFormula.holds_ne, ArithTerm.eval_lift, ArithTerm.eval_seqLength,
    ArithTerm.eval_seqGet, ArithTerm.eval_var, ArithTerm.eval_const, Fin.cons_zero,
    seqLength_encodeNatPrefix, eval_skolemKeyTerm]
  exact and_congr_right fun hkn ↦ by rw [seqGet_encodeNatPrefix_of_lt f hkn]

private theorem holds_violatesFormula_all_iff {m k : ℕ} (ψ₁ : PosArithFormula (m + 1) k)
    (f : ℕ → ℕ) (Y : Fin k → Set ℕ) (v : Fin m → ℕ) (n : ℕ) :
    (violatesFormula ψ₁.all).Holds (Fin.cons (encodeNatPrefix f n) v) Y ↔
      skolemKey ψ₁.all v < n ∧
        (violatesFormula ψ₁).Holds
          (Fin.cons (encodeNatPrefix f n) (Fin.cons (f (skolemKey ψ₁.all v)) v)) Y := by
  simp only [violatesFormula, ArithFormula.holds_and, ArithFormula.holds_lt,
    ArithFormula.holds_substVars, ArithTerm.eval_lift, ArithTerm.eval_seqLength, ArithTerm.eval_var,
    Fin.cons_zero, seqLength_encodeNatPrefix, eval_skolemKeyTerm]
  refine and_congr_right fun hkn ↦ ArithFormula.holds_congr _ (fun i ↦ ?_) (fun _ ↦ rfl)
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      dsimp only [substSecond, Fin.cases_succ, Fin.cases_zero]
      simp [eval_skolemKeyTerm, seqGet_encodeNatPrefix_of_lt f hkn]
    | succ _ => rfl

private theorem holds_violatesFormula_ex_iff {m k : ℕ} (ψ₁ : PosArithFormula (m + 1) k)
    (f : ℕ → ℕ) (Y : Fin k → Set ℕ) (v : Fin m → ℕ) (n : ℕ) :
    (violatesFormula ψ₁.ex).Holds (Fin.cons (encodeNatPrefix f n) v) Y ↔
      ∃ u : ℕ,
        (violatesFormula ψ₁).Holds (Fin.cons (encodeNatPrefix f n) (Fin.cons u v)) Y := by
  simp only [violatesFormula, ArithFormula.holds_ex, ArithFormula.holds_renameVars]
  refine exists_congr fun u ↦ ArithFormula.holds_congr _ (fun i ↦ ?_) (fun _ ↦ rfl)
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

private theorem violatesFormula_mono {m k : ℕ} (ψ : PosArithFormula m k) (f : ℕ → ℕ)
    (Y : Fin k → Set ℕ) (v : Fin m → ℕ) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂)
    (h₁ : (violatesFormula ψ).Holds (Fin.cons (encodeNatPrefix f n₁) v) Y) :
    (violatesFormula ψ).Holds (Fin.cons (encodeNatPrefix f n₂) v) Y := by
  induction ψ with
  | base _ => simpa [violatesFormula] using h₁
  | memTarget t =>
    rw [holds_violatesFormula_memTarget_iff] at h₁ ⊢
    exact ⟨lt_of_lt_of_le h₁.1 hle, h₁.2⟩
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    rw [holds_violatesFormula_and_iff] at h₁ ⊢
    exact ⟨lt_of_lt_of_le h₁.1 hle,
      h₁.2.elim (fun h ↦ Or.inl ⟨h.1, ih₁ Y v h.2⟩)
        (fun h ↦ Or.inr ⟨h.1, ih₂ Y v h.2⟩)⟩
  | or _ _ ih₁ ih₂ =>
    simp only [violatesFormula, ArithFormula.holds_or] at h₁ ⊢
    exact h₁.elim (Or.inl ∘ ih₁ Y v) (Or.inr ∘ ih₂ Y v)
  | all ψ₁ ih =>
    rw [holds_violatesFormula_all_iff] at h₁ ⊢
    exact ⟨lt_of_lt_of_le h₁.1 hle, ih Y _ h₁.2⟩
  | ex ψ₁ ih =>
    rw [holds_violatesFormula_ex_iff] at h₁ ⊢
    rcases h₁ with ⟨u, hu⟩; exact ⟨u, ih Y _ hu⟩

private theorem exists_violatesFormula_iff_not_refutes {m k : ℕ} (ψ : PosArithFormula m k)
    (f : ℕ → ℕ) (Y : Fin k → Set ℕ) (v : Fin m → ℕ) :
    (∃ n : ℕ, (violatesFormula ψ).Holds (Fin.cons (encodeNatPrefix f n) v) Y) ↔
      ¬ Refutes f Y ψ v := by
  classical
  induction ψ with
  | base χ => simp [violatesFormula, Refutes]
  | memTarget t =>
    simp only [holds_violatesFormula_memTarget_iff, Refutes, not_not]
    exact ⟨fun ⟨_, _, h0⟩ ↦ h0, fun h0 ↦ ⟨2 * t.eval v + 1, Nat.lt_succ_self _, h0⟩⟩
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    let key := skolemKey (ψ₁.and ψ₂) v
    have hnotR : ¬ Refutes f Y (ψ₁.and ψ₂) v ↔
        (f key = 0 ∧ ¬ Refutes f Y ψ₁ v) ∨ (f key ≠ 0 ∧ ¬ Refutes f Y ψ₂ v) := by
      dsimp only [Refutes, key]
      by_cases hfk : f (skolemKey (ψ₁.and ψ₂) v) = 0 <;> simp [hfk]
    simp only [holds_violatesFormula_and_iff, hnotR, ← ih₁ Y v, ← ih₂ Y v]
    constructor
    · rintro ⟨n, _, (⟨h0, h₁⟩ | ⟨hne, h₂⟩)⟩
      · exact Or.inl ⟨h0, n, h₁⟩
      · exact Or.inr ⟨hne, n, h₂⟩
    · rintro (⟨h0, n₁, h₁⟩ | ⟨hne, n₂, h₂⟩)
      · exact ⟨max (key + 1) n₁, lt_of_lt_of_le (Nat.lt_succ_self key) (le_max_left _ _),
          Or.inl ⟨h0, violatesFormula_mono ψ₁ f Y v (le_max_right _ _) h₁⟩⟩
      · exact ⟨max (key + 1) n₂, lt_of_lt_of_le (Nat.lt_succ_self key) (le_max_left _ _),
          Or.inr ⟨hne, violatesFormula_mono ψ₂ f Y v (le_max_right _ _) h₂⟩⟩
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [violatesFormula, ArithFormula.holds_or, exists_or, ih₁ Y v, ih₂ Y v, Refutes,
      not_and_or]
  | all ψ₁ ih =>
    let key := skolemKey ψ₁.all v
    simp only [holds_violatesFormula_all_iff, Refutes,
      ← ih Y (Fin.cons (f (skolemKey ψ₁.all v)) v)]
    exact ⟨fun ⟨n, _, h⟩ ↦ ⟨n, h⟩, fun ⟨n₁, h₁⟩ ↦
      ⟨max (key + 1) n₁, lt_of_lt_of_le (Nat.lt_succ_self key) (le_max_left _ _),
        violatesFormula_mono ψ₁ f Y _ (le_max_right _ _) h₁⟩⟩
  | ex ψ₁ ih =>
    simp only [holds_violatesFormula_ex_iff, Refutes, not_forall, ← ih Y]
    exact exists_comm

/-- Binary first-order arithmetical Skolem-refutation formula $\psi_\varphi(x, s; Z)$ representing
the least fixed point of $\varphi \in \mathrm{PosArithFormula}\;1\;1$. -/
def lfpPi11FormulaSingle (φ : PosArithFormula 1 1) : ArithFormula 2 1 :=
  .or
    (.and (.lt (.double (.var 0)) (.seqLength (.var 1)))
      (.eq (.seqGet (.var 1) (.double (.var 0))) (.const 0)))
    (.ex (.and (.lt (.double (.var 0)) (.seqLength (.var 2)))
      (.and (.ne (.seqGet (.var 2) (.double (.var 0))) (.const 0))
        ((violatesFormula φ).substVars ![.var 2, .var 0]))))

private theorem lfp_eq_pi11Comp_single (φ : PosArithFormula 1 1) (Z : Set ℕ) :
    φ.lfp ![Z] = pi11Comp (lfpPi11FormulaSingle φ) Z := by
  classical
  ext x
  rw [PosArithFormula.mem_lfp_iff, mem_pi11Comp_iff]
  have hsub_eq (y s : ℕ) :
      (fun i : Fin 2 ↦ (![ArithTerm.var 2, .var 0] i).eval (Fin.cons y ![x, s])) =
        Fin.cons s ![y] := by ext i; fin_cases i <;> rfl
  constructor
  · intro hx f
    let Xf : Set ℕ := {a : ℕ | f (2 * a) = 0}
    by_cases hpre : φ.operator ![Z] Xf ⊆ Xf
    · have hxf : f (2 * x) = 0 := hx Xf hpre
      refine ⟨2 * x + 1, ?_⟩
      rw [lfpPi11FormulaSingle, ArithFormula.holds_or]
      exact Or.inl (by simp [seqGet_encodeNatPrefix_of_lt f (Nat.lt_succ_self (2 * x)), hxf])
    · obtain ⟨y, hyOp, hyNot⟩ := Set.not_subset.mp hpre
      have hnotR : ¬ Refutes f ![Z] φ ![y] :=
        fun hr ↦ not_holds_of_refutes φ f ![Z] ![y] hr
          ((PosArithFormula.mem_operator_iff φ ![Z] Xf y).mp hyOp)
      obtain ⟨n₁, hn₁⟩ := (exists_violatesFormula_iff_not_refutes φ f ![Z] ![y]).mpr hnotR
      let n := max (2 * y + 1) n₁
      have hyn : 2 * y < n := lt_of_lt_of_le (Nat.lt_succ_self (2 * y)) (le_max_left _ _)
      refine ⟨n, ?_⟩
      rw [lfpPi11FormulaSingle, ArithFormula.holds_or]
      refine Or.inr ⟨y, ?_⟩
      have hv_n := violatesFormula_mono φ f ![Z] ![y] (le_max_right (2 * y + 1) n₁) hn₁
      have hs2 :
          (Fin.cons y ![x, encodeNatPrefix f n] : Fin 3 → ℕ) 2 = encodeNatPrefix f n := rfl
      simp only [ArithFormula.holds_and, ArithFormula.holds_lt, ArithFormula.holds_ne,
        ArithFormula.holds_substVars, ArithTerm.eval_double, ArithTerm.eval_var,
        ArithTerm.eval_seqLength, ArithTerm.eval_seqGet, ArithTerm.eval_const, Fin.cons_zero, hs2,
        seqLength_encodeNatPrefix, hsub_eq]
      rw [seqGet_encodeNatPrefix_of_lt f hyn]
      exact ⟨hyn, hyNot, hv_n⟩
  · intro hall S hS
    obtain ⟨n, hn⟩ := hall (skolemFunc S ![Z])
    rw [lfpPi11FormulaSingle, ArithFormula.holds_or] at hn
    rcases hn with hleft | ⟨y, hright⟩
    · simp only [ArithFormula.holds_and, ArithFormula.holds_lt, ArithFormula.holds_eq,
        ArithTerm.eval_double, ArithTerm.eval_var, ArithTerm.eval_seqLength, ArithTerm.eval_seqGet,
        ArithTerm.eval_const, Matrix.cons_val_zero, Matrix.cons_val_one,
        seqLength_encodeNatPrefix] at hleft
      rw [seqGet_encodeNatPrefix_of_lt _ hleft.1, skolemFunc_even_eq_zero_iff] at hleft
      exact hleft.2
    · have hs2 : (Fin.cons y ![x, encodeNatPrefix (skolemFunc S ![Z]) n] : Fin 3 → ℕ) 2 =
          encodeNatPrefix (skolemFunc S ![Z]) n := rfl
      simp only [ArithFormula.holds_and, ArithFormula.holds_lt, ArithFormula.holds_ne,
        ArithFormula.holds_substVars, ArithTerm.eval_double, ArithTerm.eval_var,
        ArithTerm.eval_seqLength, ArithTerm.eval_seqGet, ArithTerm.eval_const, Fin.cons_zero, hs2,
        seqLength_encodeNatPrefix, hsub_eq] at hright
      rcases hright with ⟨hyn, hyne, hviol⟩
      rw [seqGet_encodeNatPrefix_of_lt _ hyn] at hyne
      have hyNotS : y ∉ S := mt (skolemFunc_even_eq_zero_iff S ![Z] y).mpr hyne
      have hnotR : ¬ Refutes (skolemFunc S ![Z]) ![Z] φ ![y] :=
        (exists_violatesFormula_iff_not_refutes φ (skolemFunc S ![Z]) ![Z] ![y]).mp ⟨n, hviol⟩
      have hyHold : φ.Holds ![y] S ![Z] :=
        by_contra fun hnh ↦ hnotR (refutes_skolemFunc_of_not_holds φ S ![Z] ![y] hnh)
      exact False.elim (hyNotS (hS hyHold))

/-- Binary first-order arithmetical formula $\psi_\varphi(x, s; Z) \in \mathrm{ArithFormula}\;2\;1$
realizing the Knaster–Tarski least fixed point of any $k$-parameter unary positive formula
$\varphi \in \mathrm{PosArithFormula}\;1\;k$ via `pi11Comp` over `packParams Y`. -/
@[expose] def lfpPi11Formula {k : ℕ} (φ : PosArithFormula 1 k) : ArithFormula 2 1 :=
  lfpPi11FormulaSingle φ.packToSingleParam

/-- Definitional unfolding of `lfpPi11Formula`. -/
theorem lfpPi11Formula_def {k : ℕ} (φ : PosArithFormula 1 k) :
    lfpPi11Formula φ = lfpPi11FormulaSingle φ.packToSingleParam := rfl

/-- **$\Pi^1_1$ least-fixed-point representation**: for every unary $X$-positive formula $\varphi$
and parameter tuple $Y \in \mathcal{P}(\mathbb{N})^k$,
$\mathrm{lfp}(\Phi_{\varphi, Y}) = \Pi^1_1\text{-}\mathrm{Comp}(\psi_\varphi, \langle Y \rangle)$.
-/
theorem PosArithFormula.lfp_eq_pi11Comp {k : ℕ} (φ : PosArithFormula 1 k)
    (Y : Fin k → Set ℕ) :
    φ.lfp Y = pi11Comp (lfpPi11Formula φ) (packParams Y) := by
  rw [← φ.lfp_packToSingleParam Y, lfpPi11Formula_def, lfp_eq_pi11Comp_single]

end SkolemRefutationLfp

end

@[expose] public section

section SubsystemHierarchy

/-- Parameter-uniform external $\Pi^1_1\text{-}\mathsf{CA}_0$ $\omega$-model. -/
def IsExtPi11CA0Model (M : Set (Set ℕ)) : Prop :=
  M.Nonempty ∧ ∀ ⦃Z : Set ℕ⦄, Z ∈ M → ModelsExtPi11CA0At M Z

/-- Definitional unfolding of `IsExtPi11CA0Model`. -/
theorem isExtPi11CA0Model_def (M : Set (Set ℕ)) :
    IsExtPi11CA0Model M =
      (M.Nonempty ∧ ∀ ⦃Z : Set ℕ⦄, Z ∈ M → ModelsExtPi11CA0At M Z) := rfl

/-- Characterization of `IsExtPi11CA0Model`. -/
theorem isExtPi11CA0Model_iff {M : Set (Set ℕ)} :
    IsExtPi11CA0Model M ↔
      M.Nonempty ∧ ∀ ⦃Z : Set ℕ⦄, Z ∈ M → ModelsExtPi11CA0At M Z := Iff.rfl

/-- Parameter-uniform internal $\Pi^1_1\text{-}\mathsf{CA}_0$ $\omega$-model. -/
def IsIntPi11CA0Model (M : Set (Set ℕ)) : Prop :=
  M.Nonempty ∧ ∀ ⦃Z : Set ℕ⦄, Z ∈ M → ModelsIntPi11CA0At M Z

/-- Definitional unfolding of `IsIntPi11CA0Model`. -/
theorem isIntPi11CA0Model_def (M : Set (Set ℕ)) :
    IsIntPi11CA0Model M =
      (M.Nonempty ∧ ∀ ⦃Z : Set ℕ⦄, Z ∈ M → ModelsIntPi11CA0At M Z) := rfl

/-- Characterization of `IsIntPi11CA0Model`. -/
theorem isIntPi11CA0Model_iff {M : Set (Set ℕ)} :
    IsIntPi11CA0Model M ↔
      M.Nonempty ∧ ∀ ⦃Z : Set ℕ⦄, Z ∈ M → ModelsIntPi11CA0At M Z := Iff.rfl

/-- Every parameter-uniform internal $\Pi^1_1\text{-}\mathsf{CA}_0$ $\omega$-model satisfies
$\mathsf{ACA}_0$. -/
theorem IsIntPi11CA0Model.isACA0Model {M : Set (Set ℕ)} (hM : IsIntPi11CA0Model M) :
    IsACA0Model M :=
  let ⟨_, hZ⟩ := hM.1; (hM.2 hZ).isACA0Model

/-- Every parameter-uniform internal $\Pi^1_1\text{-}\mathsf{CA}_0$ $\omega$-model contains `∅`. -/
theorem IsIntPi11CA0Model.empty_mem {M : Set (Set ℕ)} (hM : IsIntPi11CA0Model M) : ∅ ∈ M :=
  hM.isACA0Model.empty_mem

/-- Every parameter-uniform internal $\Pi^1_1\text{-}\mathsf{CA}_0$ $\omega$-model is nontrivial. -/
theorem IsIntPi11CA0Model.nontrivial {M : Set (Set ℕ)} (hM : IsIntPi11CA0Model M) :
    M.Nontrivial :=
  hM.isACA0Model.nontrivial

namespace IsExtPi11CA0Model

/-- Every parameter-uniform external $\Pi^1_1\text{-}\mathsf{CA}_0$ $\omega$-model satisfies
$\mathsf{ACA}_0$. -/
theorem isACA0Model {M : Set (Set ℕ)} (hM : IsExtPi11CA0Model M) : IsACA0Model M :=
  let ⟨_, hZ⟩ := hM.1; (hM.2 hZ).isACA0Model

/-- External $\Pi^1_1$-comprehension closure for any parameter $Z \in \mathcal{M}$. -/
theorem pi11Comp_mem {M : Set (Set ℕ)} (hM : IsExtPi11CA0Model M) (φ : ArithFormula 2 1)
    {Z : Set ℕ} (hZ : Z ∈ M) : pi11Comp φ Z ∈ M :=
  (hM.2 hZ).pi11Comp_mem φ

/-- Every parameter-uniform external $\Pi^1_1\text{-}\mathsf{CA}_0$ $\omega$-model contains the
Knaster–Tarski least fixed point `φ.lfp Y` for all parameters $Y_i \in \mathcal{M}$. -/
theorem lfp_mem {M : Set (Set ℕ)} (hM : IsExtPi11CA0Model M) {k : ℕ} (φ : PosArithFormula 1 k)
    {Y : Fin k → Set ℕ} (hY : ∀ i, Y i ∈ M) : φ.lfp Y ∈ M := by
  rw [φ.lfp_eq_pi11Comp Y]
  exact hM.pi11Comp_mem (lfpPi11Formula φ) (hM.isACA0Model.packParams_mem hY)

/-- **$\Pi^1_1\text{-}\mathsf{CA}_0 \implies \mathsf{FP}$** on $\omega$-models. -/
theorem isFPModel {M : Set (Set ℕ)} (hM : IsExtPi11CA0Model M) : IsFPModel M :=
  ⟨hM.isACA0Model.empty_mem, fun _ ⟨_, φ, _, hY, hΦ⟩ ↦
    ⟨φ.lfp _, hM.lfp_mem φ hY, hΦ ▸ φ.operator_lfp_eq _⟩⟩

/-- **$\Pi^1_1\text{-}\mathsf{CA}_0 \implies \mathsf{ATR}_0$** on $\omega$-models. -/
theorem isATR0Model {M : Set (Set ℕ)} (hM : IsExtPi11CA0Model M) : IsATR0Model M :=
  hM.isFPModel.isATR0Model

/-- Every parameter-uniform external $\Pi^1_1\text{-}\mathsf{CA}_0$ $\omega$-model is also a
parameter-uniform internal $\Pi^1_1\text{-}\mathsf{CA}_0$ $\omega$-model. -/
theorem isIntPi11CA0Model {M : Set (Set ℕ)} (hM : IsExtPi11CA0Model M) : IsIntPi11CA0Model M := by
  have hACA := hM.isACA0Model
  refine ⟨hM.1, fun Z hZM ↦ ⟨hZM, hACA, fun φ ↦ ?_⟩⟩
  let ρ := unsecuredKBRelFormula φ
  have hR : ∀ x s t : ℕ, formulaUnsecuredKBRel φ Z x s t ↔ ρ.Holds ![x, s, t] ![Z] :=
    fun x s t ↦ (holds_unsecuredKBRelFormula_iff φ Z x s t).symm
  let W := (PosArithFormula.paramProgFormula ρ).lfp ![Z]
  have hWM : W ∈ M := hM.lfp_mem (PosArithFormula.paramProgFormula ρ)
    (fun i ↦ by fin_cases i; exact hZM)
  refine hACA.mem_of_arith1 hWM (.all (.mem 0 (.pair (.var 1) (.var 0)))) fun x ↦ ?_
  rw [mem_intPi11Comp_iff, hACA.modelsIntPi11_iff_isRelWellFounded φ x Z,
    ← hACA.forall_pair_mem_lfp_paramProgFormula_iff_isRelWellFounded ρ ![Z] hR hWM x]
  simp [W]

/-- Every parameter-uniform external $\Pi^1_1\text{-}\mathsf{CA}_0$ $\omega$-model is nontrivial. -/
theorem nontrivial {M : Set (Set ℕ)} (hM : IsExtPi11CA0Model M) : M.Nontrivial :=
  hM.isACA0Model.nontrivial

end IsExtPi11CA0Model

/-- `Set.univ` is a parameter-uniform external $\Pi^1_1\text{-}\mathsf{CA}_0$ $\omega$-model. -/
theorem isExtPi11CA0Model_univ : IsExtPi11CA0Model Set.univ :=
  ⟨⟨∅, Set.mem_univ ∅⟩, fun Z _ ↦ modelsExtPi11CA0At_univ Z⟩

/-- `Set.univ` is a parameter-uniform internal $\Pi^1_1\text{-}\mathsf{CA}_0$ $\omega$-model. -/
theorem isIntPi11CA0Model_univ : IsIntPi11CA0Model Set.univ :=
  ⟨⟨∅, Set.mem_univ ∅⟩, fun Z _ ↦ modelsIntPi11CA0At_univ Z⟩

/-- $\emptyset$ fails parameter-uniform external $\Pi^1_1\text{-}\mathsf{CA}_0$. -/
theorem not_isExtPi11CA0Model_empty : ¬ IsExtPi11CA0Model ∅ :=
  fun h ↦ not_isACA0Model_empty h.isACA0Model

/-- $\emptyset$ fails parameter-uniform internal $\Pi^1_1\text{-}\mathsf{CA}_0$. -/
theorem not_isIntPi11CA0Model_empty : ¬ IsIntPi11CA0Model ∅ :=
  fun h ↦ not_isACA0Model_empty h.isACA0Model

/-- $\{\emptyset\}$ fails parameter-uniform external $\Pi^1_1\text{-}\mathsf{CA}_0$. -/
theorem not_isExtPi11CA0Model_singleton_empty : ¬ IsExtPi11CA0Model {∅} :=
  fun h ↦ not_isACA0Model_singleton_empty h.isACA0Model

/-- $\{\emptyset\}$ fails parameter-uniform internal $\Pi^1_1\text{-}\mathsf{CA}_0$. -/
theorem not_isIntPi11CA0Model_singleton_empty : ¬ IsIntPi11CA0Model {∅} :=
  fun h ↦ not_isACA0Model_singleton_empty h.isACA0Model

/-- $\{\mathbb{N}\}$ fails parameter-uniform external $\Pi^1_1\text{-}\mathsf{CA}_0$. -/
theorem not_isExtPi11CA0Model_singleton_univ : ¬ IsExtPi11CA0Model {Set.univ} :=
  fun h ↦ not_isACA0Model_singleton_univ h.isACA0Model

/-- $\{\mathbb{N}\}$ fails parameter-uniform internal $\Pi^1_1\text{-}\mathsf{CA}_0$. -/
theorem not_isIntPi11CA0Model_singleton_univ : ¬ IsIntPi11CA0Model {Set.univ} :=
  fun h ↦ not_isACA0Model_singleton_univ h.isACA0Model

/-- Nontrivial positive witness for `IsExtPi11CA0Model`. -/
theorem exists_isExtPi11CA0Model_nontrivial :
    ∃ M : Set (Set ℕ), M.Nontrivial ∧ IsExtPi11CA0Model M :=
  ⟨Set.univ, isExtPi11CA0Model_univ.nontrivial, isExtPi11CA0Model_univ⟩

/-- Nontrivial negative witness for `IsExtPi11CA0Model`. -/
theorem exists_not_isExtPi11CA0Model_nontrivial :
    ∃ M : Set (Set ℕ), M.Nontrivial ∧ ¬ IsExtPi11CA0Model M := by
  obtain ⟨M, hnt, hnot⟩ := exists_not_isACA0Model_nontrivial
  exact ⟨M, hnt, fun h ↦ hnot h.isACA0Model⟩

/-- Nontrivial positive witness for `IsIntPi11CA0Model`. -/
theorem exists_isIntPi11CA0Model_nontrivial :
    ∃ M : Set (Set ℕ), M.Nontrivial ∧ IsIntPi11CA0Model M :=
  ⟨Set.univ, isIntPi11CA0Model_univ.nontrivial, isIntPi11CA0Model_univ⟩

/-- Nontrivial negative witness for `IsIntPi11CA0Model`. -/
theorem exists_not_isIntPi11CA0Model_nontrivial :
    ∃ M : Set (Set ℕ), M.Nontrivial ∧ ¬ IsIntPi11CA0Model M := by
  obtain ⟨M, hnt, hnot⟩ := exists_not_isACA0Model_nontrivial
  exact ⟨M, hnt, fun h ↦ hnot h.isACA0Model⟩

end SubsystemHierarchy
