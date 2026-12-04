/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.ReverseMathematics.ThirdOrderPrinciple

/-!
# The Countable $\mathsf{Z}_2^\omega$ Separation Hierarchy $\mathcal{M}_{\mathrm{cnt}}$

This module constructs the $\omega$-stage countable predicative higher-order separation hierarchy
`PaperLib.Logic.ReverseMathematics.countableHierarchy` ($\mathcal{M}_{\mathrm{cnt}}$)
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), proves its
stage monotonicity and countability, and establishes simultaneous positive and negative subsystem
separations:

- **Stage construction and countability**: $\omega$-stage carriers `cntSeqStage` ($S_n$),
  `cntRealStage` ($R_n$), `cntRealSeqStage` ($U_n$), `cntRealFunStage` ($F_n$), and stage-monotone
  injective real code `cntRealCode` ($e_n$), converging to countable $\omega$-limit carriers
  `cntSeqOmega` ($S_\omega$), `cntRealOmega` ($R_\omega$), `cntRealSeqOmega` ($U_\omega$), and
  `cntRealFunBase` ($F_{\mathrm{base}}$) with injective global real code `cntRealCodeOmega`
  ($e_\omega$).
- **Positive subsystem closures**: `countableHierarchy` models $\mathsf{RCA}_0^\omega$,
  $(\exists^2)$, arithmetical closure, $\mathsf{ACA}_0^\omega$, $(\mathcal{S}^2)$,
  $\mathsf{Z}_2^\omega$, $\mathsf{WKL}_0$, $\mathsf{QF\text{-}AC}^{0, 1}$,
  $\Sigma\text{-}\mathsf{IND}$, and Cantor non-enumeration $\mathsf{NBI}$ (including the general
  bridge `HenkinHierarchy.ModelsQFAC01.modelsSigmaInd` over $\mathsf{RCA}_0^\omega$).
- **Diagonal refutations and separations**: via the diagonal probes `bootProbe`
  ($Y_{\mathrm{boot}}$) and `rangeProbe` ($\Phi_{\mathrm{rng}}$), the global real code
  `cntRealCodeOmega`, and code-level singletons `cntCodeSingleton`, `countableHierarchy`
  simultaneously refutes $\mathsf{Z}_2^\Omega$, $\mathsf{BOOT}$, $\mathsf{RANGE}$,
  $\mathsf{NIN}_{[0, 1]}$, $\mathsf{cocode}_0^{\mathrm{cl}}$, $\mathsf{range}_0^{\mathrm{cl, inv}}$,
  $\mathsf{cocode}_0$, $\mathsf{range}_0^{\mathrm{inv}}$, and $\mathsf{enum}$.

## Main definitions

* `PaperLib.Logic.ReverseMathematics.arithCompIndicator`,
  `PaperLib.Logic.ReverseMathematics.cntSeqBinOp`,
  `PaperLib.Logic.ReverseMathematics.cntNextReals`,
  `PaperLib.Logic.ReverseMathematics.cntNextRealCode`,
  `PaperLib.Logic.ReverseMathematics.cntNextRealFuns`,
  `PaperLib.Logic.ReverseMathematics.cntNextRealSeqs`,
  `PaperLib.Logic.ReverseMathematics.cntNextSeqs`: one-step stage closure operators and
  arithmetical comprehension indicator.
* `PaperLib.Logic.ReverseMathematics.cntStageTuple`,
  `PaperLib.Logic.ReverseMathematics.cntSeqStage`,
  `PaperLib.Logic.ReverseMathematics.cntRealStage`,
  `PaperLib.Logic.ReverseMathematics.cntRealSeqStage`,
  `PaperLib.Logic.ReverseMathematics.cntRealFunStage`,
  `PaperLib.Logic.ReverseMathematics.cntRealCode`: $\omega$-stage inductive carriers and real code.
* `PaperLib.Logic.ReverseMathematics.cntSeqOmega`,
  `PaperLib.Logic.ReverseMathematics.cntRealOmega`,
  `PaperLib.Logic.ReverseMathematics.cntRealSeqOmega`,
  `PaperLib.Logic.ReverseMathematics.cntRealFunBase`,
  `PaperLib.Logic.ReverseMathematics.cntRealCodeOmega`: $\omega$-limit carriers and global real
  code $e_\omega$.
* `PaperLib.Logic.ReverseMathematics.cntSeqEnc`,
  `PaperLib.Logic.ReverseMathematics.bootProbe`,
  `PaperLib.Logic.ReverseMathematics.rangeProbe`,
  `PaperLib.Logic.ReverseMathematics.PreservesCodedFamilies1`,
  `PaperLib.Logic.ReverseMathematics.PreservesCodedFamilies2`,
  `PaperLib.Logic.ReverseMathematics.cntCodeSingleton`,
  `PaperLib.Logic.ReverseMathematics.countableHierarchy`: diagonal probes, coded-family
  preservation predicates, code-level singletons, and the countable Henkin hierarchy
  $\mathcal{M}_{\mathrm{cnt}}$.

## Main results

* `PaperLib.Logic.ReverseMathematics.cntSeqStage_countable`,
  `PaperLib.Logic.ReverseMathematics.cntRealStage_countable`,
  `PaperLib.Logic.ReverseMathematics.cntRealSeqStage_countable`,
  `PaperLib.Logic.ReverseMathematics.cntRealFunStage_countable`,
  `PaperLib.Logic.ReverseMathematics.cntSeqOmega_countable`,
  `PaperLib.Logic.ReverseMathematics.cntRealOmega_countable`,
  `PaperLib.Logic.ReverseMathematics.cntRealSeqOmega_countable`,
  `PaperLib.Logic.ReverseMathematics.cntRealFunBase_countable`,
  `PaperLib.Logic.ReverseMathematics.injOn_cntRealCodeOmega`,
  `PaperLib.Logic.ReverseMathematics.countableHierarchy_omegaModel_countable`,
  `PaperLib.Logic.ReverseMathematics.countableHierarchy_omegaModel_ssubset_univ`,
  `PaperLib.Logic.ReverseMathematics.countableHierarchy_seqs_ssubset_univ`,
  `PaperLib.Logic.ReverseMathematics.countableHierarchy_reals_ssubset_univ`: countability,
  injectivity of $e_\omega$, and properness of $\mathcal{M}_{\mathrm{cnt}}$.
* `PaperLib.Logic.ReverseMathematics.isRCA0Omega_countableHierarchy`,
  `PaperLib.Logic.ReverseMathematics.modelsExists2_countableHierarchy`,
  `PaperLib.Logic.ReverseMathematics.hasArithClosure_countableHierarchy`,
  `PaperLib.Logic.ReverseMathematics.isACA0Omega_countableHierarchy`,
  `PaperLib.Logic.ReverseMathematics.modelsSuslin2_countableHierarchy`,
  `PaperLib.Logic.ReverseMathematics.isZ2Omega_countableHierarchy`,
  `PaperLib.Logic.ReverseMathematics.modelsWKL0_countableHierarchy`,
  `PaperLib.Logic.ReverseMathematics.modelsQFAC01_countableHierarchy`,
  `PaperLib.Logic.ReverseMathematics.HenkinHierarchy.ModelsQFAC01.modelsSigmaInd`,
  `PaperLib.Logic.ReverseMathematics.modelsSigmaInd_countableHierarchy`,
  `PaperLib.Logic.ReverseMathematics.modelsNBI_countableHierarchy`: positive subsystem closures.
* `PaperLib.Logic.ReverseMathematics.representsRealSetSeq_cntCodeSingleton`,
  `PaperLib.Logic.ReverseMathematics.not_isZ2BigOmega_countableHierarchy`,
  `PaperLib.Logic.ReverseMathematics.not_modelsBOOT_countableHierarchy`,
  `PaperLib.Logic.ReverseMathematics.not_modelsRANGE_countableHierarchy`,
  `PaperLib.Logic.ReverseMathematics.not_modelsNIN_countableHierarchy`,
  `PaperLib.Logic.ReverseMathematics.not_modelsCocode0Closed_countableHierarchy`,
  `PaperLib.Logic.ReverseMathematics.not_modelsRange0Closed_countableHierarchy`,
  `PaperLib.Logic.ReverseMathematics.not_modelsCocode0_countableHierarchy`,
  `PaperLib.Logic.ReverseMathematics.not_modelsRange0_countableHierarchy`,
  `PaperLib.Logic.ReverseMathematics.not_modelsEnum_countableHierarchy`,
  `PaperLib.Logic.ReverseMathematics.countableHierarchy_separation`,
  `PaperLib.Logic.ReverseMathematics.exists_isZ2Omega_modelsNBI_separations`: diagonal
  refutations, uniform code-singleton representation, and packaged separation results.

## References

* U. Kohlenbach, *Higher order reverse mathematics*, in *Reverse Mathematics 2001*, Lecture Notes
  in Logic 21, Association for Symbolic Logic, 2005, pp. 281--295.
* D. Normann and S. Sanders, *On the uncountability of $\mathbb{R}$*, Journal of Symbolic Logic
  87 (2022), no. 4, 1474--1521.
* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009.
* [A. S. Kechris, *Classical Descriptive Set Theory*][kechris1995] (1995), Graduate Texts in
  Mathematics 156, Springer-Verlag, New York, Sections 3, 4, 7, and 25, ISBN 0-387-94374-9,
  doi:10.1007/978-1-4612-4190-4, MR1321597.
* [P. Odifreddi, *Classical Recursion Theory*][odifreddi1989] (1989), Elsevier Science
  Publishing Co., Inc., Chapters I and IV, ISBN 9780444872951, doi:10.2307/2274492.
* [R. I. Soare, *Recursively Enumerable Sets and Degrees*][soare1987] (1987), Springer-Verlag,
  Berlin, Chapters I and VI, ISBN 3-540-15299-7, doi:10.1007/978-3-662-02460-7, MR882921.

## Tags

reverse mathematics, Henkin hierarchy, countable hierarchy, separation models, uncountability
-/

public section

namespace PaperLib.Logic.ReverseMathematics

/-! ### Stage Construction -/

section StageConstruction

private lemma countable_subfield_closure {s : Set ℝ} (hs : s.Countable) :
    (Subfield.closure s : Set ℝ).Countable :=
  Cardinal.le_aleph0_iff_set_countable.mp <|
    (Subfield.cardinalMk_closure_le_max s).trans (max_le hs.le_aleph0 le_rfl)

/-- $\{0, 1\}$-valued comprehension indicator of $\varphi \in \mathrm{ArithFormula}\;1\;k$. -/
noncomputable def arithCompIndicator {k : ℕ} (φ : ArithFormula 1 k) (Y : Fin k → ℕ → ℕ)
    (m : ℕ) : ℕ := by
  classical exact if φ.Holds ![m] (fun i ↦ {x : ℕ | Y i x = 1}) then 1 else 0

/-- `arithCompIndicator φ Y m = 1` iff `φ` holds of `m` and the $\{0, 1\}$-coded sets of `Y`. -/
@[simp, grind =] theorem arithCompIndicator_eq_one_iff {k : ℕ} {φ : ArithFormula 1 k}
    {Y : Fin k → ℕ → ℕ} {m : ℕ} :
    arithCompIndicator φ Y m = 1 ↔ φ.Holds ![m] (fun i ↦ {x : ℕ | Y i x = 1}) := by
  classical
  dsimp [arithCompIndicator]
  by_cases h : φ.Holds ![m] (fun i ↦ {x : ℕ | Y i x = 1}) <;> simp [h]

/-- Indexed binary sequence combinators (`+`, `-`, `*`, `min`, `∘`, `Nat.pair`, equality indicator,
`bddMin`, and `seqGet`) adjoined at each stage of $\mathcal{M}_{\mathrm{cnt}}$. -/
def cntSeqBinOp : Fin 9 → (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ
  | 0, f, g => fun m ↦ f m + g m
  | 1, f, g => fun m ↦ f m - g m
  | 2, f, g => fun m ↦ f m * g m
  | 3, f, g => fun m ↦ min (f m) (g m)
  | 4, f, g => f ∘ g
  | 5, f, g => fun m ↦ Nat.pair (f m) (g m)
  | 6, f, g => fun m ↦ if f m = g m then 1 else 0
  | 7, f, g => bddMin f g
  | 8, f, g => fun m ↦ seqGet (f m) (g m)

/-- Next-stage subfield $\mathbb{Q}(R \cup \iota_{\mathrm{bin}}(\rho(S)) \cup \iota_3(\rho(S)))$. -/
noncomputable def cntNextReals (S : Set (ℕ → ℕ)) (R : Set ℝ) : Set ℝ :=
  (Subfield.closure (R ∪ (fun f ↦ MeasureTheory.binaryCantorToReal (seqToCantor f)) '' S ∪
    (fun f ↦ cantorToIcc (seqToCantor f)) '' S) : Set ℝ)

/-- Stage-$n$ extension of $e : \mathbb{R} \to \mathbb{N}$ to $R'$ via Cantor pairing. -/
noncomputable def cntNextRealCode (n : ℕ) (e : ℝ → ℕ) (R' : Set ℝ) (x : ℝ) : ℕ := by
  classical
  exact if e x ≠ 0 then e x else if x ∈ R' then
    Nat.pair n (if h : R'.Countable then
      Classical.choose (Set.countable_iff_exists_injOn.mp h) x else 0) + 1 else 0

/-- Next-stage real-function step adjoining tents and Euclidean distances over $R'$. -/
def cntNextRealFuns (F : Set (ℝ → ℝ)) (R' : Set ℝ) : Set (ℝ → ℝ) :=
  F ∪ (fun p : ℝ × ℝ ↦ fun x : ℝ ↦ max 0 (min (x - p.1) (p.2 - x))) '' (R' ×ˢ R') ∪
    (fun c : ℝ ↦ fun x : ℝ ↦ |x - c|) '' R'

/-- Next-stage real-sequence step closing under constants, casts, ternary-reciprocal sequences,
updates, and compositions. -/
noncomputable def cntNextRealSeqs (S : Set (ℕ → ℕ)) (U : Set (ℕ → ℝ)) (R' : Set ℝ)
    (F' : Set (ℝ → ℝ)) : Set (ℕ → ℝ) :=
  U ∪ (fun (r : ℝ) (_ : ℕ) ↦ r) '' R' ∪ (fun (f : ℕ → ℕ) (k : ℕ) ↦ (f k : ℝ)) '' S ∪
    (fun p : ((ℕ → ℝ) × ℕ) × ℝ ↦ Function.update p.1.1 p.1.2 p.2) '' ((U ×ˢ Set.univ) ×ˢ R') ∪
    (fun p : (ℕ → ℝ) × (ℕ → ℕ) ↦ p.1 ∘ p.2) '' (U ×ˢ S) ∪
    (fun p : (ℝ → ℝ) × (ℕ → ℝ) ↦ p.1 ∘ p.2) '' (F' ×ˢ U) ∪
    (fun (f : ℕ → ℕ) (k : ℕ) ↦ if f k = 0 then (0 : ℝ) else (1 : ℝ) / (3 : ℝ) ^ (f k)) '' S

/-- Next-stage sequence step closing under $\mathsf{RCA}_0^\omega$ operations, `seqGet`,
`unbddMin`, $E_2$/$S_2$-sections, arithmetical comprehension, binary digits, and $e' \circ u$. -/
noncomputable def cntNextSeqs (S : Set (ℕ → ℕ)) (U : Set (ℕ → ℝ)) (R' : Set ℝ)
    (e' : ℝ → ℕ) : Set (ℕ → ℕ) :=
  S ∪ Set.range (fun (c : ℕ) (_ : ℕ) ↦ c) ∪
    {id, (fun m : ℕ ↦ m.unpair.1), (fun m : ℕ ↦ m.unpair.2)} ∪
    (⋃ j : Fin 9, (fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ cntSeqBinOp j p.1 p.2) '' (S ×ˢ S)) ∪
    (fun p : (ℕ → ℕ) × ℕ × ℕ ↦ Function.update p.1 p.2.1 p.2.2) '' (S ×ˢ Set.univ) ∪
    (fun p : ℕ × (ℕ → ℕ) ↦ fun m ↦ Nat.rec p.1 (fun k y ↦ p.2 (Nat.pair k y)) m) ''
      (Set.univ ×ˢ S) ∪ unbddMin '' S ∪
    (fun g : ℕ → ℕ ↦ fun m ↦ kleeneExists2 (fun k ↦ g (Nat.pair m k))) '' S ∪
    (fun g : ℕ → ℕ ↦ fun m ↦ suslinFunctional (fun k ↦ g (Nat.pair m k))) '' S ∪
    {h | ∃ (k : ℕ) (φ : ArithFormula 1 k) (Y : Fin k → ℕ → ℕ),
      (∀ i, Y i ∈ S) ∧ h = arithCompIndicator φ Y} ∪
    (fun x : ℝ ↦ cantorToSeq (MeasureTheory.realToCantor x)) '' R' ∪
    (fun u : ℕ → ℝ ↦ fun m : ℕ ↦
      cantorToSeq (MeasureTheory.realToCantor (u m.unpair.1)) m.unpair.2) '' U ∪
    (fun u : ℕ → ℝ ↦ fun m : ℕ ↦ e' (u m)) '' U

/-- Bundled $\omega$-stage tuple $(S_n, R_n, U_n, F_n, e_n)$ of $\mathcal{M}_{\mathrm{cnt}}$. -/
noncomputable def cntStageTuple (n : ℕ) :
    Set (ℕ → ℕ) × Set ℝ × Set (ℕ → ℝ) × Set (ℝ → ℝ) × (ℝ → ℕ) :=
  Nat.rec
    ({fun _ : ℕ ↦ 0}, Set.range ((↑) : ℚ → ℝ), {fun _ : ℕ ↦ 0}, ∅,
      cntNextRealCode 0 (fun _ ↦ 0) (Set.range ((↑) : ℚ → ℝ)))
    (fun m st ↦
      let R' := cntNextReals st.1 st.2.1
      let e' := cntNextRealCode (m + 1) st.2.2.2.2 R'
      let F' := cntNextRealFuns st.2.2.2.1 R'
      (cntNextSeqs st.1 st.2.2.1 R' e', R', cntNextRealSeqs st.1 st.2.2.1 R' F', F', e')) n

/-- Stage-$n$ sequence carrier $S_n$ of $\mathcal{M}_{\mathrm{cnt}}$. -/
noncomputable def cntSeqStage (n : ℕ) : Set (ℕ → ℕ) := (cntStageTuple n).1

/-- Stage-$n$ real carrier $R_n$ of $\mathcal{M}_{\mathrm{cnt}}$. -/
noncomputable def cntRealStage (n : ℕ) : Set ℝ := (cntStageTuple n).2.1

/-- Stage-$n$ real-sequence carrier $U_n$ of $\mathcal{M}_{\mathrm{cnt}}$. -/
noncomputable def cntRealSeqStage (n : ℕ) : Set (ℕ → ℝ) := (cntStageTuple n).2.2.1

/-- Stage-$n$ real-function carrier $F_n$ of $\mathcal{M}_{\mathrm{cnt}}$. -/
noncomputable def cntRealFunStage (n : ℕ) : Set (ℝ → ℝ) := (cntStageTuple n).2.2.2.1

/-- Stage-$n$ real code $e_n : \mathbb{R} \to \mathbb{N}$ of $\mathcal{M}_{\mathrm{cnt}}$. -/
noncomputable def cntRealCode (n : ℕ) : ℝ → ℕ := (cntStageTuple n).2.2.2.2

/-- Base stage $S_0 = \{0^\omega\}$. -/
theorem cntSeqStage_zero : cntSeqStage 0 = {fun _ : ℕ ↦ 0} := by rfl

/-- Base stage $R_0 = \mathbb{Q}$. -/
theorem cntRealStage_zero : cntRealStage 0 = Set.range ((↑) : ℚ → ℝ) := by rfl

/-- Base stage $U_0 = \{0^\omega\}$. -/
theorem cntRealSeqStage_zero : cntRealSeqStage 0 = {fun _ : ℕ ↦ 0} := by rfl

/-- Base stage $F_0 = \emptyset$. -/
theorem cntRealFunStage_zero : cntRealFunStage 0 = ∅ := by rfl

/-- Base stage real code $e_0$. -/
theorem cntRealCode_zero :
    cntRealCode 0 = cntNextRealCode 0 (fun _ ↦ 0) (cntRealStage 0) := by rfl

/-- Successor recurrence for $R_{n + 1}$. -/
theorem cntRealStage_succ (n : ℕ) :
    cntRealStage (n + 1) = cntNextReals (cntSeqStage n) (cntRealStage n) := by rfl

/-- Successor recurrence for $e_{n + 1}$. -/
theorem cntRealCode_succ (n : ℕ) :
    cntRealCode (n + 1) = cntNextRealCode (n + 1) (cntRealCode n) (cntRealStage (n + 1)) := by rfl

/-- Successor recurrence for $F_{n + 1}$. -/
theorem cntRealFunStage_succ (n : ℕ) :
    cntRealFunStage (n + 1) = cntNextRealFuns (cntRealFunStage n) (cntRealStage (n + 1)) := by
  rfl

/-- Successor recurrence for $U_{n + 1}$. -/
theorem cntRealSeqStage_succ (n : ℕ) : cntRealSeqStage (n + 1) =
    cntNextRealSeqs (cntSeqStage n) (cntRealSeqStage n) (cntRealStage (n + 1))
      (cntRealFunStage (n + 1)) := by rfl

/-- Successor recurrence for $S_{n + 1}$. -/
theorem cntSeqStage_succ (n : ℕ) : cntSeqStage (n + 1) =
    cntNextSeqs (cntSeqStage n) (cntRealSeqStage n) (cntRealStage (n + 1))
      (cntRealCode (n + 1)) := by rfl

private lemma mem_cntNextSeqs_of_mem {S : Set (ℕ → ℕ)} {U : Set (ℕ → ℝ)} {R' : Set ℝ}
    {e' : ℝ → ℕ} {f : ℕ → ℕ} (hf : f ∈ S) : f ∈ cntNextSeqs S U R' e' :=
  Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
    Or.inl <| Or.inl <| Or.inl hf

private lemma mem_cntNextRealSeqs_of_mem {S : Set (ℕ → ℕ)} {U : Set (ℕ → ℝ)} {R' : Set ℝ}
    {F' : Set (ℝ → ℝ)} {u : ℕ → ℝ} (hu : u ∈ U) : u ∈ cntNextRealSeqs S U R' F' :=
  Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl hu

/-- Stage-$n$ sequence carrier is monotone in $n$. -/
theorem cntSeqStage_mono : Monotone cntSeqStage :=
  monotone_nat_of_le_succ fun _ _ hx ↦ mem_cntNextSeqs_of_mem hx

/-- Stage-$n$ real carrier is monotone in $n$. -/
theorem cntRealStage_mono : Monotone cntRealStage :=
  monotone_nat_of_le_succ fun _ _ hx ↦ Subfield.subset_closure (Or.inl (Or.inl hx))

/-- Stage-$n$ real-sequence carrier is monotone in $n$. -/
theorem cntRealSeqStage_mono : Monotone cntRealSeqStage :=
  monotone_nat_of_le_succ fun _ _ hx ↦ mem_cntNextRealSeqs_of_mem hx

/-- Stage-$n$ real-function carrier is monotone in $n$. -/
theorem cntRealFunStage_mono : Monotone cntRealFunStage :=
  monotone_nat_of_le_succ fun _ _ hx ↦ Or.inl (Or.inl hx)

end StageConstruction

/-! ### Countability and Stage-Monotone Real Code -/

section CountabilityAndRealCode

private lemma cntNextRealFuns_countable {F : Set (ℝ → ℝ)} {R' : Set ℝ}
    (hF : F.Countable) (hR' : R'.Countable) : (cntNextRealFuns F R').Countable :=
  (hF.union ((hR'.prod hR').image _)).union (hR'.image _)

private lemma cntNextRealSeqs_countable {S : Set (ℕ → ℕ)} {U : Set (ℕ → ℝ)} {R' : Set ℝ}
    {F' : Set (ℝ → ℝ)} (hS : S.Countable) (hU : U.Countable) (hR' : R'.Countable)
    (hF' : F'.Countable) : (cntNextRealSeqs S U R' F').Countable :=
  ((((((hU.union (hR'.image _)).union (hS.image _)).union
    (((hU.prod Set.countable_univ).prod hR').image _)).union ((hU.prod hS).image _)).union
    ((hF'.prod hU).image _)).union (hS.image _))

private lemma cntNextSeqs_countable {S : Set (ℕ → ℕ)} {U : Set (ℕ → ℝ)} {R' : Set ℝ}
    {e' : ℝ → ℕ} (hS : S.Countable) (hU : U.Countable) (hR' : R'.Countable) :
    (cntNextSeqs S U R' e').Countable := by
  have : Countable ↥S := hS.to_subtype
  have hbin : (⋃ j : Fin 9,
      (fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ cntSeqBinOp j p.1 p.2) '' (S ×ˢ S)).Countable :=
    Set.countable_iUnion fun j ↦ (hS.prod hS).image (fun p ↦ cntSeqBinOp j p.1 p.2)
  have harith : {h : ℕ → ℕ | ∃ (k : ℕ) (φ : ArithFormula 1 k) (Y : Fin k → ℕ → ℕ),
      (∀ i, Y i ∈ S) ∧ h = arithCompIndicator φ Y}.Countable := by
    refine (Set.countable_range (fun p : Σ k : ℕ, ArithFormula 1 k × (Fin k → ↥S) ↦
      arithCompIndicator p.2.1 (fun i ↦ (p.2.2 i : ℕ → ℕ)))).mono ?_
    rintro _ ⟨k, φ, Y, hY, rfl⟩
    exact ⟨⟨k, φ, fun i ↦ ⟨Y i, hY i⟩⟩, rfl⟩
  have hbase :
      ({id, (fun m : ℕ ↦ m.unpair.1), (fun m : ℕ ↦ m.unpair.2)} : Set (ℕ → ℕ)).Countable :=
    ((Set.countable_singleton _).insert _).insert _
  exact ((((((((((((hS.union (Set.countable_range _)).union hbase).union hbin).union
    ((hS.prod Set.countable_univ).image _)).union ((Set.countable_univ.prod hS).image _)).union
    (hS.image _)).union (hS.image _)).union (hS.image _)).union harith).union (hR'.image _)).union
    (hU.image _)).union (hU.image _))

private lemma cntStage_countable (n : ℕ) :
    (cntSeqStage n).Countable ∧ (cntRealStage n).Countable ∧
      (cntRealSeqStage n).Countable ∧ (cntRealFunStage n).Countable := by
  induction n with
  | zero =>
    exact ⟨Set.countable_singleton _, Set.countable_range _, Set.countable_singleton _,
      Set.countable_empty⟩
  | succ n ih =>
    rcases ih with ⟨hS, hR, hU, hF⟩
    have hR' : (cntRealStage (n + 1)).Countable :=
      countable_subfield_closure ((hR.union (hS.image _)).union (hS.image _))
    have hF' : (cntRealFunStage (n + 1)).Countable := cntNextRealFuns_countable hF hR'
    exact ⟨cntNextSeqs_countable hS hU hR', hR', cntNextRealSeqs_countable hS hU hR' hF', hF'⟩

/-- Every stage $S_n$ of $\mathcal{M}_{\mathrm{cnt}}$ is countable. -/
theorem cntSeqStage_countable (n : ℕ) : (cntSeqStage n).Countable := (cntStage_countable n).1

/-- Every stage $R_n$ of $\mathcal{M}_{\mathrm{cnt}}$ is countable. -/
theorem cntRealStage_countable (n : ℕ) : (cntRealStage n).Countable := (cntStage_countable n).2.1

/-- Every stage $U_n$ of $\mathcal{M}_{\mathrm{cnt}}$ is countable. -/
theorem cntRealSeqStage_countable (n : ℕ) : (cntRealSeqStage n).Countable :=
  (cntStage_countable n).2.2.1

/-- Every stage $F_n$ of $\mathcal{M}_{\mathrm{cnt}}$ is countable. -/
theorem cntRealFunStage_countable (n : ℕ) : (cntRealFunStage n).Countable :=
  (cntStage_countable n).2.2.2

/-- Limit sequence carrier $S_\omega = \bigcup_{n \in \mathbb{N}} S_n$. -/
noncomputable def cntSeqOmega : Set (ℕ → ℕ) := ⋃ n : ℕ, cntSeqStage n

/-- Definitional unfolding of `cntSeqOmega`. -/
theorem cntSeqOmega_def : cntSeqOmega = ⋃ n : ℕ, cntSeqStage n := by rfl

/-- Membership in `cntSeqOmega` as membership in some stage `cntSeqStage n`. -/
@[grind =] theorem mem_cntSeqOmega_iff {f : ℕ → ℕ} :
    f ∈ cntSeqOmega ↔ ∃ n : ℕ, f ∈ cntSeqStage n := Set.mem_iUnion

/-- Limit real carrier $R_\omega = \bigcup_{n \in \mathbb{N}} R_n$. -/
noncomputable def cntRealOmega : Set ℝ := ⋃ n : ℕ, cntRealStage n

/-- Definitional unfolding of `cntRealOmega`. -/
theorem cntRealOmega_def : cntRealOmega = ⋃ n : ℕ, cntRealStage n := by rfl

/-- Membership in `cntRealOmega` as membership in some stage `cntRealStage n`. -/
@[grind =] theorem mem_cntRealOmega_iff {x : ℝ} :
    x ∈ cntRealOmega ↔ ∃ n : ℕ, x ∈ cntRealStage n := Set.mem_iUnion

/-- Limit real-sequence carrier $U_\omega = \bigcup_{n \in \mathbb{N}} U_n$. -/
noncomputable def cntRealSeqOmega : Set (ℕ → ℝ) := ⋃ n : ℕ, cntRealSeqStage n

/-- Definitional unfolding of `cntRealSeqOmega`. -/
theorem cntRealSeqOmega_def : cntRealSeqOmega = ⋃ n : ℕ, cntRealSeqStage n := by rfl

/-- Membership in `cntRealSeqOmega` as membership in some stage `cntRealSeqStage n`. -/
@[grind =] theorem mem_cntRealSeqOmega_iff {u : ℕ → ℝ} :
    u ∈ cntRealSeqOmega ↔ ∃ n : ℕ, u ∈ cntRealSeqStage n := Set.mem_iUnion

/-- Base real-function union $\bigcup_{n \in \mathbb{N}} F_n$ of tents and distances. -/
noncomputable def cntRealFunBase : Set (ℝ → ℝ) := ⋃ n : ℕ, cntRealFunStage n

/-- Definitional unfolding of `cntRealFunBase`. -/
theorem cntRealFunBase_def : cntRealFunBase = ⋃ n : ℕ, cntRealFunStage n := by rfl

/-- Membership in `cntRealFunBase` as membership in some stage `cntRealFunStage n`. -/
@[grind =] theorem mem_cntRealFunBase_iff {F : ℝ → ℝ} :
    F ∈ cntRealFunBase ↔ ∃ n : ℕ, F ∈ cntRealFunStage n := Set.mem_iUnion

/-- The limit sequence carrier $S_\omega$ is countable. -/
theorem cntSeqOmega_countable : cntSeqOmega.Countable := Set.countable_iUnion cntSeqStage_countable

/-- The limit real carrier $R_\omega$ is countable. -/
theorem cntRealOmega_countable : cntRealOmega.Countable :=
  Set.countable_iUnion cntRealStage_countable

/-- The limit real-sequence carrier $U_\omega$ is countable. -/
theorem cntRealSeqOmega_countable : cntRealSeqOmega.Countable :=
  Set.countable_iUnion cntRealSeqStage_countable

/-- The base real-function carrier $\bigcup_n F_n$ is countable. -/
theorem cntRealFunBase_countable : cntRealFunBase.Countable :=
  Set.countable_iUnion cntRealFunStage_countable

private lemma ratCast_mem_cntRealStage (n : ℕ) (q : ℚ) : (q : ℝ) ∈ cntRealStage n :=
  cntRealStage_mono (Nat.zero_le n) ⟨q, rfl⟩

private lemma zero_mem_cntRealStage (n : ℕ) : (0 : ℝ) ∈ cntRealStage n := by
  simpa using ratCast_mem_cntRealStage n 0

private lemma sub_mem_cntRealStage {n : ℕ} {a b : ℝ} (ha : a ∈ cntRealStage n)
    (hb : b ∈ cntRealStage n) : a - b ∈ cntRealStage n := by
  cases n with
  | zero =>
    rcases ha with ⟨qa, rfl⟩
    rcases hb with ⟨qb, rfl⟩
    exact ⟨qa - qb, Rat.cast_sub qa qb⟩
  | succ _ => exact (Subfield.closure _).sub_mem ha hb

private lemma neg_mem_cntRealStage {n : ℕ} {a : ℝ} (ha : a ∈ cntRealStage n) :
    -a ∈ cntRealStage n := by
  simpa using sub_mem_cntRealStage (zero_mem_cntRealStage n) ha

private lemma cntRealFunStage_apply_mem {n m : ℕ} (hnm : n ≤ m) {G : ℝ → ℝ}
    (hG : G ∈ cntRealFunStage n) {x : ℝ} (hx : x ∈ cntRealStage m) : G x ∈ cntRealStage m := by
  induction n with
  | zero => cases hG
  | succ n ih =>
    rcases hG with (hG | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩) | ⟨c, hc, rfl⟩
    · exact ih (Nat.le_of_succ_le hnm) hG
    · dsimp only
      have ha' := cntRealStage_mono hnm ha
      have hb' := cntRealStage_mono hnm hb
      have hmin : min (x - a) (b - x) ∈ cntRealStage m := by
        rcases min_choice (x - a) (b - x) with h | h <;> rw [h]
        exacts [sub_mem_cntRealStage hx ha', sub_mem_cntRealStage hb' hx]
      rcases max_choice 0 (min (x - a) (b - x)) with h | h <;> rw [h]
      exacts [zero_mem_cntRealStage m, hmin]
    · dsimp only
      have hc' := cntRealStage_mono hnm hc
      rcases abs_choice (x - c) with h | h <;> rw [h]
      exacts [sub_mem_cntRealStage hx hc', neg_mem_cntRealStage (sub_mem_cntRealStage hx hc')]

private lemma cntRealSeqStage_apply_mem {n : ℕ} {u : ℕ → ℝ} (hu : u ∈ cntRealSeqStage n)
    (k : ℕ) : u k ∈ cntRealStage n := by
  induction n generalizing u k with
  | zero =>
    rcases hu with rfl
    exact zero_mem_cntRealStage 0
  | succ n ih =>
    rcases hu with (((((hu | ⟨r, hr, rfl⟩) | ⟨f, -, rfl⟩) | ⟨⟨⟨u₀, j⟩, r⟩, ⟨⟨hu₀, -⟩, hr⟩, rfl⟩) |
      ⟨⟨u₀, i⟩, ⟨hu₀, -⟩, rfl⟩) | ⟨⟨G, u₀⟩, ⟨hG, hu₀⟩, rfl⟩) | ⟨f, -, rfl⟩
    · exact cntRealStage_mono (Nat.le_succ n) (ih hu k)
    · exact hr
    · simpa using ratCast_mem_cntRealStage (n + 1) (f k : ℚ)
    · dsimp only
      by_cases hkj : k = j
      · subst hkj
        rw [Function.update_self]
        exact hr
      · simpa [Function.update, hkj] using cntRealStage_mono (Nat.le_succ n) (ih hu₀ k)
    · exact cntRealStage_mono (Nat.le_succ n) (ih hu₀ (i k))
    · exact cntRealFunStage_apply_mem le_rfl hG (cntRealStage_mono (Nat.le_succ n) (ih hu₀ k))
    · dsimp only
      by_cases hfk : f k = 0
      · simp only [hfk, ↓reduceIte]
        exact zero_mem_cntRealStage (n + 1)
      · simp only [hfk, ↓reduceIte]
        simpa using ratCast_mem_cntRealStage (n + 1) (1 / 3 ^ (f k))

/-- `cntRealCode n x` is positive iff `x ∈ cntRealStage n`. -/
@[simp, grind =] theorem cntRealCode_pos_iff {n : ℕ} {x : ℝ} :
    0 < cntRealCode n x ↔ x ∈ cntRealStage n := by
  induction n with
  | zero =>
    rw [cntRealCode_zero]
    by_cases hx : x ∈ cntRealStage 0 <;> simp [cntNextRealCode, hx]
  | succ n ih =>
    rw [cntRealCode_succ]
    by_cases h0 : cntRealCode n x ≠ 0
    · have hpos : 0 < cntRealCode n x := Nat.pos_of_ne_zero h0
      simp [cntNextRealCode, h0, hpos, cntRealStage_mono (Nat.le_succ n) (ih.mp hpos)]
    · by_cases hx : x ∈ cntRealStage (n + 1) <;> simp [cntNextRealCode, not_ne_iff.mp h0, hx]

/-- `cntRealCode n x` vanishes iff `x ∉ cntRealStage n`. -/
@[simp, grind =] theorem cntRealCode_eq_zero_iff {n : ℕ} {x : ℝ} :
    cntRealCode n x = 0 ↔ x ∉ cntRealStage n := by
  rw [← cntRealCode_pos_iff]
  omega

/-- Stage-monotonicity of `cntRealCode` on `cntRealStage n`. -/
theorem cntRealCode_eq_of_mem {n m : ℕ} (hnm : n ≤ m) {x : ℝ} (hx : x ∈ cntRealStage n) :
    cntRealCode m x = cntRealCode n x := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hnm
    rfl
  | succ m ih =>
    rcases Nat.of_le_succ hnm with hle | rfl
    · have hne : cntRealCode m x ≠ 0 := (cntRealCode_pos_iff.mpr (cntRealStage_mono hle hx)).ne'
      rw [cntRealCode_succ, cntNextRealCode, ite_eq_left hne, ih hle]
    · rfl

private lemma cntRealCode_unpair_fst_le {n : ℕ} {x : ℝ} (hx : x ∈ cntRealStage n) :
    (cntRealCode n x - 1).unpair.1 ≤ n := by
  induction n with
  | zero =>
    rw [cntRealCode_zero]
    simp [cntNextRealCode, hx]
  | succ n ih =>
    by_cases hxn : x ∈ cntRealStage n
    · rw [cntRealCode_eq_of_mem (Nat.le_succ n) hxn]
      exact (ih hxn).trans (Nat.le_succ n)
    · rw [cntRealCode_succ]
      simp [cntNextRealCode, cntRealCode_eq_zero_iff.mpr hxn, hx]

private lemma eq_of_cntNextRealCode_eq {n : ℕ} {e : ℝ → ℕ} {R' : Set ℝ} (hR' : R'.Countable)
    {x y : ℝ} (hx : x ∈ R') (hy : y ∈ R') (hx0 : e x = 0) (hy0 : e y = 0)
    (heq : cntNextRealCode n e R' x = cntNextRealCode n e R' y) : x = y := by
  simp only [cntNextRealCode, hx0, hy0, ne_eq, not_true_eq_false, ↓reduceIte, hx, hy, hR',
    ↓reduceDIte, Nat.add_right_cancel_iff] at heq
  have hinj := congrArg (fun p ↦ p.unpair.2) heq
  simp only [Nat.unpair_pair] at hinj
  exact Classical.choose_spec (Set.countable_iff_exists_injOn.mp hR') hx hy hinj

private lemma cntRealCode_ne_of_mem_notMem {n : ℕ} {x y : ℝ} (hx : x ∈ cntRealStage n)
    (hyn : y ∉ cntRealStage n) (hy : y ∈ cntRealStage (n + 1)) :
    cntRealCode (n + 1) x ≠ cntRealCode (n + 1) y := fun heq ↦ by
  have hle : (cntRealCode (n + 1) x - 1).unpair.1 ≤ n := by
    rw [cntRealCode_eq_of_mem (Nat.le_succ n) hx]
    exact cntRealCode_unpair_fst_le hx
  have hy_val : (cntRealCode (n + 1) y - 1).unpair.1 = n + 1 := by
    rw [cntRealCode_succ]
    simp [cntNextRealCode, cntRealCode_eq_zero_iff.mpr hyn, hy]
  rw [heq, hy_val] at hle
  omega

/-- Stage-$n$ real code `cntRealCode n` is injective on `cntRealStage n`. -/
theorem injOn_cntRealCode (n : ℕ) : Set.InjOn (cntRealCode n) (cntRealStage n) := by
  induction n with
  | zero =>
    intro x hx y hy heq
    rw [cntRealCode_zero] at heq
    exact eq_of_cntNextRealCode_eq (cntRealStage_countable 0) hx hy rfl rfl heq
  | succ n ih =>
    intro x hx y hy heq
    by_cases hxn : x ∈ cntRealStage n <;> by_cases hyn : y ∈ cntRealStage n
    · rw [cntRealCode_eq_of_mem (Nat.le_succ n) hxn,
        cntRealCode_eq_of_mem (Nat.le_succ n) hyn] at heq
      exact ih hxn hyn heq
    · exact False.elim (cntRealCode_ne_of_mem_notMem hxn hyn hy heq)
    · exact False.elim (cntRealCode_ne_of_mem_notMem hyn hxn hx heq.symm)
    · rw [cntRealCode_succ] at heq
      exact eq_of_cntNextRealCode_eq (cntRealStage_countable (n + 1)) hx hy
        (cntRealCode_eq_zero_iff.mpr hxn) (cntRealCode_eq_zero_iff.mpr hyn) heq

/-- Global stage-monotone real code $e_\omega : \mathbb{R} \to \mathbb{N}$ on $R_\omega$. -/
noncomputable def cntRealCodeOmega (x : ℝ) : ℕ := by
  classical exact if hex : ∃ n : ℕ, x ∈ cntRealStage n then cntRealCode (Nat.find hex) x else 0

/-- On `cntRealStage n`, `cntRealCodeOmega` agrees with `cntRealCode n`. -/
theorem cntRealCodeOmega_eq_of_mem {n : ℕ} {x : ℝ} (hx : x ∈ cntRealStage n) :
    cntRealCodeOmega x = cntRealCode n x := by
  classical
  have hex : ∃ m : ℕ, x ∈ cntRealStage m := ⟨n, hx⟩
  dsimp [cntRealCodeOmega]
  rw [dite_eq_left hex]
  exact (cntRealCode_eq_of_mem (Nat.find_min' hex hx) (Nat.find_spec hex)).symm

/-- Outside `cntRealOmega`, `cntRealCodeOmega` evaluates to `0`. -/
theorem cntRealCodeOmega_eq_zero_of_notMem {x : ℝ} (hx : x ∉ cntRealOmega) :
    cntRealCodeOmega x = 0 := by
  classical
  dsimp [cntRealCodeOmega]
  exact dite_eq_right fun h ↦ hx (mem_cntRealOmega_iff.mpr h)

/-- `cntRealCodeOmega x` is positive iff `x ∈ cntRealOmega`. -/
@[simp, grind =] theorem cntRealCodeOmega_pos_iff {x : ℝ} :
    0 < cntRealCodeOmega x ↔ x ∈ cntRealOmega := by
  by_cases hx : x ∈ cntRealOmega
  · obtain ⟨n, hn⟩ := mem_cntRealOmega_iff.mp hx
    rw [cntRealCodeOmega_eq_of_mem hn, cntRealCode_pos_iff]
    exact ⟨fun _ ↦ hx, fun _ ↦ hn⟩
  · simp [cntRealCodeOmega_eq_zero_of_notMem hx, hx]

/-- `cntRealCodeOmega x = 0` iff `x ∉ cntRealOmega`. -/
@[simp, grind =] theorem cntRealCodeOmega_eq_zero_iff {x : ℝ} :
    cntRealCodeOmega x = 0 ↔ x ∉ cntRealOmega := by
  rw [← cntRealCodeOmega_pos_iff]
  omega

/-- `cntRealCodeOmega` is injective on `cntRealOmega`. -/
theorem injOn_cntRealCodeOmega : Set.InjOn cntRealCodeOmega cntRealOmega := by
  intro x hx y hy heq
  obtain ⟨n₁, hn₁⟩ := mem_cntRealOmega_iff.mp hx
  obtain ⟨n₂, hn₂⟩ := mem_cntRealOmega_iff.mp hy
  have hx' := cntRealStage_mono (le_max_left n₁ n₂) hn₁
  have hy' := cntRealStage_mono (le_max_right n₁ n₂) hn₂
  rw [cntRealCodeOmega_eq_of_mem hx', cntRealCodeOmega_eq_of_mem hy'] at heq
  exact injOn_cntRealCode (max n₁ n₂) hx' hy' heq

end CountabilityAndRealCode

/-! ### Diagonal Probes and the Countable Hierarchy $\mathcal{M}_{\mathrm{cnt}}$ -/

section ProbesAndCountableHierarchy

/-- Countability injection $\iota_{S_\omega} : S_\omega \hookrightarrow \mathbb{N}$. -/
noncomputable def cntSeqEnc : cntSeqOmega → ℕ :=
  have : Countable cntSeqOmega := cntSeqOmega_countable.to_subtype
  Classical.choose (exists_injective_nat cntSeqOmega)

/-- `cntSeqEnc` is injective on `cntSeqOmega`. -/
theorem cntSeqEnc_injective : Function.Injective cntSeqEnc := by
  have : Countable cntSeqOmega := cntSeqOmega_countable.to_subtype
  exact Classical.choose_spec (exists_injective_nat cntSeqOmega)

/-- Injectivity simplification lemma for `cntSeqEnc`. -/
@[simp, grind =] theorem cntSeqEnc_inj {a b : cntSeqOmega} :
    cntSeqEnc a = cntSeqEnc b ↔ a = b := cntSeqEnc_injective.eq_iff

/-- Diagonal third-order comprehension probe $Y_{\mathrm{boot}}$. -/
noncomputable def bootProbe (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  @dite ℕ (f ∈ cntSeqOmega) (Classical.propDecidable _)
    (fun hf ↦ @ite ℕ (n = cntSeqEnc ⟨f, hf⟩ + 1 ∧ f n ≠ 1) (Classical.propDecidable _) 0 1)
    (fun _ ↦ 1)

/-- Definitional unfolding of `bootProbe`. -/
theorem bootProbe_def (f : ℕ → ℕ) (n : ℕ) : bootProbe f n =
    @dite ℕ (f ∈ cntSeqOmega) (Classical.propDecidable _)
      (fun hf ↦ @ite ℕ (n = cntSeqEnc ⟨f, hf⟩ + 1 ∧ f n ≠ 1) (Classical.propDecidable _) 0 1)
      (fun _ ↦ 1) := by rfl

/-- Characterization of `bootProbe f n = 0`. -/
@[grind =] theorem bootProbe_eq_zero_iff {f : ℕ → ℕ} {n : ℕ} :
    bootProbe f n = 0 ↔ ∃ hf : f ∈ cntSeqOmega, n = cntSeqEnc ⟨f, hf⟩ + 1 ∧ f n ≠ 1 := by
  rw [bootProbe_def]
  by_cases hf : f ∈ cntSeqOmega
  · rw [dite_eq_left hf]
    by_cases hc : n = cntSeqEnc ⟨f, hf⟩ + 1 ∧ f n ≠ 1 <;> simp [hf, hc]
  · simp [hf]

/-- `bootProbe f 0` always equals $1$. -/
@[simp, grind =] theorem bootProbe_zero (f : ℕ → ℕ) : bootProbe f 0 = 1 := by
  by_cases hf : f ∈ cntSeqOmega <;> simp [bootProbe_def, hf]

/-- `bootProbe f n` is $\{0, 1\}$-valued. -/
theorem bootProbe_le_one (f : ℕ → ℕ) (n : ℕ) : bootProbe f n ≤ 1 := by
  rw [bootProbe_def]
  split_ifs <;> omega

/-- Diagonal binary-range probe $\Phi_{\mathrm{rng}} : \mathbb{N}^{\mathbb{N}} \to \mathbb{N}$. -/
noncomputable def rangeProbe (f : ℕ → ℕ) : ℕ :=
  @dite ℕ (f ∈ cntSeqOmega) (Classical.propDecidable _)
    (fun hf ↦ @ite ℕ ((∀ k : ℕ, f k ≤ 1) ∧ f (cntSeqEnc ⟨f, hf⟩ + 1) ≠ 1)
      (Classical.propDecidable _) (cntSeqEnc ⟨f, hf⟩ + 1) 0) (fun _ ↦ 0)

/-- Definitional unfolding of `rangeProbe`. -/
theorem rangeProbe_def (f : ℕ → ℕ) : rangeProbe f =
    @dite ℕ (f ∈ cntSeqOmega) (Classical.propDecidable _)
      (fun hf ↦ @ite ℕ ((∀ k : ℕ, f k ≤ 1) ∧ f (cntSeqEnc ⟨f, hf⟩ + 1) ≠ 1)
        (Classical.propDecidable _) (cntSeqEnc ⟨f, hf⟩ + 1) 0) (fun _ ↦ 0) := by rfl

/-- Value of `rangeProbe f` on a binary sequence $f \in S_\omega$ differing from $1$ at its
diagonal index. -/
theorem rangeProbe_eq_succ_of_mem {f : ℕ → ℕ} (hf : f ∈ cntSeqOmega) (hb : ∀ k : ℕ, f k ≤ 1)
    (hne : f (cntSeqEnc ⟨f, hf⟩ + 1) ≠ 1) : rangeProbe f = cntSeqEnc ⟨f, hf⟩ + 1 := by
  rw [rangeProbe_def, dite_eq_left hf, ite_eq_left ⟨hb, hne⟩]

/-- Characterization of positive values `rangeProbe f = m + 1`. -/
theorem rangeProbe_eq_succ_iff {f : ℕ → ℕ} {m : ℕ} :
    rangeProbe f = m + 1 ↔ ∃ hf : f ∈ cntSeqOmega, (∀ k : ℕ, f k ≤ 1) ∧
      f (cntSeqEnc ⟨f, hf⟩ + 1) ≠ 1 ∧ cntSeqEnc ⟨f, hf⟩ = m := by
  rw [rangeProbe_def]
  by_cases hf : f ∈ cntSeqOmega
  · rw [dite_eq_left hf]
    by_cases hc : (∀ k : ℕ, f k ≤ 1) ∧ f (cntSeqEnc ⟨f, hf⟩ + 1) ≠ 1
    · rw [ite_eq_left hc]
      exact ⟨fun h ↦ ⟨hf, hc.1, hc.2, Nat.succ.inj h⟩, fun ⟨_, _, _, h⟩ ↦ congrArg Nat.succ h⟩
    · rw [ite_eq_right hc]
      exact ⟨fun h ↦ absurd h (Nat.zero_ne_add_one m), fun ⟨_, h1, h2, _⟩ ↦ absurd ⟨h1, h2⟩ hc⟩
  · rw [dite_eq_right hf]
    exact ⟨fun h ↦ absurd h (Nat.zero_ne_add_one m), fun ⟨h, _⟩ ↦ absurd h hf⟩

/-- $G : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ preserves $S$-coded sequence families. -/
def PreservesCodedFamilies1 (S : Set (ℕ → ℕ)) (G : (ℕ → ℕ) → ℕ) : Prop :=
  ∀ g ∈ S, (fun m : ℕ ↦ G (fun k : ℕ ↦ g (Nat.pair m k))) ∈ S

/-- Characterization of `PreservesCodedFamilies1`. -/
@[grind =] theorem preservesCodedFamilies1_iff {S : Set (ℕ → ℕ)} {G : (ℕ → ℕ) → ℕ} :
    PreservesCodedFamilies1 S G ↔
      ∀ g ∈ S, (fun m : ℕ ↦ G (fun k : ℕ ↦ g (Nat.pair m k))) ∈ S := Iff.rfl

/-- $Y : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N} \to \mathbb{N}$ preserves $S$-coded families. -/
def PreservesCodedFamilies2 (S : Set (ℕ → ℕ)) (Y : (ℕ → ℕ) → ℕ → ℕ) : Prop :=
  ∀ g ∈ S, (fun p : ℕ ↦ Y (fun k : ℕ ↦ g (Nat.pair p.unpair.1 k)) p.unpair.2) ∈ S

/-- Characterization of `PreservesCodedFamilies2`. -/
@[grind =] theorem preservesCodedFamilies2_iff {S : Set (ℕ → ℕ)} {Y : (ℕ → ℕ) → ℕ → ℕ} :
    PreservesCodedFamilies2 S Y ↔
      ∀ g ∈ S, (fun p : ℕ ↦ Y (fun k : ℕ ↦ g (Nat.pair p.unpair.1 k)) p.unpair.2) ∈ S := Iff.rfl

/-- Code-level singleton fiber $A_k = \{x \in \mathbb{R} \mid e_\omega(x) = k + 1\}$. -/
noncomputable def cntCodeSingleton (k : ℕ) : Set ℝ := {x : ℝ | cntRealCodeOmega x = k + 1}

/-- Definitional unfolding of `cntCodeSingleton`. -/
theorem cntCodeSingleton_def (k : ℕ) :
    cntCodeSingleton k = {x : ℝ | cntRealCodeOmega x = k + 1} := by rfl

/-- Membership in `cntCodeSingleton k` as `cntRealCodeOmega x = k + 1`. -/
@[simp, grind =] theorem mem_cntCodeSingleton_iff {k : ℕ} {x : ℝ} :
    x ∈ cntCodeSingleton k ↔ cntRealCodeOmega x = k + 1 := Iff.rfl

/-- The countable $\mathsf{Z}_2^\omega$ separation hierarchy $\mathcal{M}_{\mathrm{cnt}}$. -/
noncomputable def countableHierarchy : HenkinHierarchy where
  seqs := cntSeqOmega
  reals := cntRealOmega
  realSeqs := cntRealSeqOmega
  realFuns := cntRealFunBase ∪ {(fun x : ℝ ↦ (cntRealCodeOmega x : ℝ))} ∪
    Set.range (fun k : ℕ ↦ fun x : ℝ ↦ if cntRealCodeOmega x = k + 1 then (1 : ℝ) else 0) ∪
    {(fun x : ℝ ↦
      if cntRealCodeOmega x = 0 then (0 : ℝ) else (1 : ℝ) / (3 : ℝ) ^ (cntRealCodeOmega x))}
  baireFuns1 := {G | PreservesCodedFamilies1 cntSeqOmega G} ∪ {rangeProbe}
  baireFuns2 := {Y | Continuous Y ∧ PreservesCodedFamilies2 cntSeqOmega Y} ∪ {bootProbe}
  type3Funs := Set.univ

/-- Definitional unfolding of `countableHierarchy`. -/
theorem countableHierarchy_def : countableHierarchy =
    { seqs := cntSeqOmega, reals := cntRealOmega, realSeqs := cntRealSeqOmega
      realFuns := cntRealFunBase ∪ {(fun x : ℝ ↦ (cntRealCodeOmega x : ℝ))} ∪
        Set.range (fun k : ℕ ↦ fun x : ℝ ↦ if cntRealCodeOmega x = k + 1 then (1 : ℝ) else 0) ∪
        {(fun x : ℝ ↦ if cntRealCodeOmega x = 0 then (0 : ℝ)
          else (1 : ℝ) / (3 : ℝ) ^ (cntRealCodeOmega x))}
      baireFuns1 := {G | PreservesCodedFamilies1 cntSeqOmega G} ∪ {rangeProbe}
      baireFuns2 := {Y | Continuous Y ∧ PreservesCodedFamilies2 cntSeqOmega Y} ∪ {bootProbe}
      type3Funs := Set.univ } := by rfl

/-- Sequence carrier of `countableHierarchy`. -/
@[simp, grind =] theorem countableHierarchy_seqs : countableHierarchy.seqs = cntSeqOmega := by rfl

/-- Real-number carrier of `countableHierarchy`. -/
@[simp, grind =] theorem countableHierarchy_reals :
    countableHierarchy.reals = cntRealOmega := by rfl

/-- Real-sequence carrier of `countableHierarchy`. -/
@[simp, grind =] theorem countableHierarchy_realSeqs :
    countableHierarchy.realSeqs = cntRealSeqOmega := by rfl

/-- Real-function carrier of `countableHierarchy`. -/
@[simp, grind =] theorem countableHierarchy_realFuns : countableHierarchy.realFuns =
    cntRealFunBase ∪ {(fun x : ℝ ↦ (cntRealCodeOmega x : ℝ))} ∪
      Set.range (fun k : ℕ ↦ fun x : ℝ ↦ if cntRealCodeOmega x = k + 1 then (1 : ℝ) else 0) ∪
      {(fun x : ℝ ↦ if cntRealCodeOmega x = 0 then (0 : ℝ)
        else (1 : ℝ) / (3 : ℝ) ^ (cntRealCodeOmega x))} := by
  rfl

/-- Unary Baire-functional carrier of `countableHierarchy`. -/
@[simp, grind =] theorem countableHierarchy_baireFuns1 :
    countableHierarchy.baireFuns1 = {G | PreservesCodedFamilies1 cntSeqOmega G} ∪ {rangeProbe} := by
  rfl

/-- Binary Baire-functional carrier of `countableHierarchy`. -/
@[simp, grind =] theorem countableHierarchy_baireFuns2 : countableHierarchy.baireFuns2 =
    {Y | Continuous Y ∧ PreservesCodedFamilies2 cntSeqOmega Y} ∪ {bootProbe} := by rfl

/-- Type-$3$ functional carrier of `countableHierarchy`. -/
@[simp, grind =] theorem countableHierarchy_type3Funs :
    countableHierarchy.type3Funs = Set.univ := by rfl

/-- The second-order projection $\mathcal{M}_2(\mathcal{M}_{\mathrm{cnt}})$ is countable. -/
theorem countableHierarchy_omegaModel_countable : countableHierarchy.omegaModel.Countable := by
  refine (cntSeqOmega_countable.image (fun χ : ℕ → ℕ ↦ {n : ℕ | χ n = 1})).mono ?_
  intro X hX
  obtain ⟨χ, hχ, hiff⟩ := HenkinHierarchy.mem_omegaModel_iff.mp hX
  exact ⟨χ, hχ, Set.ext fun n ↦ (hiff n).symm⟩

/-- Properness $\mathcal{M}_2(\mathcal{M}_{\mathrm{cnt}}) \subsetneq \mathcal{P}(\mathbb{N})$. -/
theorem countableHierarchy_omegaModel_ssubset_univ : countableHierarchy.omegaModel ⊂ Set.univ := by
  refine ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun heq ↦ ?_⟩
  have hcnt : (Set.univ : Set (Set ℕ)).Countable := heq ▸ countableHierarchy_omegaModel_countable
  obtain ⟨enc, henc⟩ := Set.countable_iff_exists_injOn.mp hcnt
  exact Function.cantor_injective enc fun A B hAB ↦ henc (Set.mem_univ A) (Set.mem_univ B) hAB

/-- Properness $\mathcal{S}_{\mathcal{M}_{\mathrm{cnt}}} \subsetneq \mathbb{N}^{\mathbb{N}}$. -/
theorem countableHierarchy_seqs_ssubset_univ : countableHierarchy.seqs ⊂ Set.univ :=
  ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun heq ↦
    countableHierarchy_omegaModel_ssubset_univ.ne
      (HenkinHierarchy.omegaModel_eq_univ_of_seqs_eq_univ heq)⟩

/-- Properness $\mathcal{R}_{\mathcal{M}_{\mathrm{cnt}}} \subsetneq \mathbb{R}$. -/
theorem countableHierarchy_reals_ssubset_univ : countableHierarchy.reals ⊂ Set.univ := by
  refine ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun heq ↦ ?_⟩
  rw [countableHierarchy_reals] at heq
  have hIcc := (heq ▸ cntRealOmega_countable).mono (Set.subset_univ (Set.Icc (0 : ℝ) 1))
  exact not_isRMCountable_Icc_zero_one (isRMCountable_iff_countable.mpr hIcc)

end ProbesAndCountableHierarchy

/-! ### Positive Subsystem Closures in $\mathcal{M}_{\mathrm{cnt}}$ -/

section PositiveSubsystems

private lemma const_mem_cntSeqStage_one (c : ℕ) : (fun _ : ℕ ↦ c) ∈ cntSeqStage 1 :=
  Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
    Or.inl <| Or.inl <| Or.inr ⟨c, rfl⟩

private lemma base_mem_cntSeqOmega {f : ℕ → ℕ}
    (hf : f ∈ Set.range (fun (c : ℕ) (_ : ℕ) ↦ c) ∪
      {id, (fun m : ℕ ↦ m.unpair.1), (fun m : ℕ ↦ m.unpair.2)}) : f ∈ cntSeqOmega :=
  mem_cntSeqOmega_iff.mpr ⟨1, Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
    Or.inl <| Or.inl <| Or.inl <| hf.elim (Or.inl ∘ Or.inr) Or.inr⟩

private lemma const_mem_cntSeqOmega (c : ℕ) : (fun _ : ℕ ↦ c) ∈ cntSeqOmega :=
  base_mem_cntSeqOmega (Or.inl ⟨c, rfl⟩)

private lemma id_mem_cntSeqOmega : (id : ℕ → ℕ) ∈ cntSeqOmega :=
  base_mem_cntSeqOmega (Or.inr (Or.inl rfl))

private lemma unpair_fst_mem_cntSeqOmega : (fun m : ℕ ↦ m.unpair.1) ∈ cntSeqOmega :=
  base_mem_cntSeqOmega (Or.inr (Or.inr (Or.inl rfl)))

private lemma unpair_snd_mem_cntSeqOmega : (fun m : ℕ ↦ m.unpair.2) ∈ cntSeqOmega :=
  base_mem_cntSeqOmega (Or.inr (Or.inr (Or.inr rfl)))

private lemma binOp_mem_cntSeqStage_succ (j : Fin 9) {n : ℕ} {f g : ℕ → ℕ}
    (hf : f ∈ cntSeqStage n) (hg : g ∈ cntSeqStage n) :
    cntSeqBinOp j f g ∈ cntSeqStage (n + 1) :=
  Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
    Or.inr <| Set.mem_iUnion.mpr ⟨j, (f, g), ⟨hf, hg⟩, rfl⟩

private lemma binOp_mem_cntSeqOmega (j : Fin 9) {f g : ℕ → ℕ} (hf : f ∈ cntSeqOmega)
    (hg : g ∈ cntSeqOmega) : cntSeqBinOp j f g ∈ cntSeqOmega := by
  obtain ⟨n₁, hn₁⟩ := mem_cntSeqOmega_iff.mp hf
  obtain ⟨n₂, hn₂⟩ := mem_cntSeqOmega_iff.mp hg
  exact mem_cntSeqOmega_iff.mpr ⟨max n₁ n₂ + 1, binOp_mem_cntSeqStage_succ j
    (cntSeqStage_mono (le_max_left n₁ n₂) hn₁) (cntSeqStage_mono (le_max_right n₁ n₂) hn₂)⟩

private lemma comp_mem_cntSeqOmega {f g : ℕ → ℕ} (hf : f ∈ cntSeqOmega) (hg : g ∈ cntSeqOmega) :
    f ∘ g ∈ cntSeqOmega :=
  binOp_mem_cntSeqOmega 4 hf hg

private lemma pair_mem_cntSeqOmega {f g : ℕ → ℕ} (hf : f ∈ cntSeqOmega) (hg : g ∈ cntSeqOmega) :
    (fun m : ℕ ↦ Nat.pair (f m) (g m)) ∈ cntSeqOmega :=
  binOp_mem_cntSeqOmega 5 hf hg

private lemma update_mem_cntSeqOmega {f : ℕ → ℕ} (hf : f ∈ cntSeqOmega) (k v : ℕ) :
    Function.update f k v ∈ cntSeqOmega := by
  obtain ⟨n, hn⟩ := mem_cntSeqOmega_iff.mp hf
  exact mem_cntSeqOmega_iff.mpr ⟨n + 1, Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
    Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨(f, k, v), ⟨hn, trivial⟩, rfl⟩⟩

private lemma primRec_mem_cntSeqOmega (a : ℕ) {step : ℕ → ℕ} (hst : step ∈ cntSeqOmega) :
    (fun m : ℕ ↦ Nat.rec a (fun k y ↦ step (Nat.pair k y)) m) ∈ cntSeqOmega := by
  obtain ⟨n, hn⟩ := mem_cntSeqOmega_iff.mp hst
  exact mem_cntSeqOmega_iff.mpr ⟨n + 1, Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
    Or.inl <| Or.inl <| Or.inr ⟨(a, step), ⟨trivial, hn⟩, rfl⟩⟩

private lemma unbddMin_mem_cntSeqOmega {h : ℕ → ℕ} (hh : h ∈ cntSeqOmega) :
    unbddMin h ∈ cntSeqOmega := by
  obtain ⟨n, hn⟩ := mem_cntSeqOmega_iff.mp hh
  exact mem_cntSeqOmega_iff.mpr ⟨n + 1,
    Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨h, hn, rfl⟩⟩

private lemma kleeneExists2_section_mem_cntSeqOmega {g : ℕ → ℕ} (hg : g ∈ cntSeqOmega) :
    (fun m : ℕ ↦ kleeneExists2 (fun k ↦ g (Nat.pair m k))) ∈ cntSeqOmega := by
  obtain ⟨n, hn⟩ := mem_cntSeqOmega_iff.mp hg
  exact mem_cntSeqOmega_iff.mpr ⟨n + 1,
    Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨g, hn, rfl⟩⟩

private lemma suslin_section_mem_cntSeqOmega {g : ℕ → ℕ} (hg : g ∈ cntSeqOmega) :
    (fun m : ℕ ↦ suslinFunctional (fun k ↦ g (Nat.pair m k))) ∈ cntSeqOmega := by
  obtain ⟨n, hn⟩ := mem_cntSeqOmega_iff.mp hg
  exact mem_cntSeqOmega_iff.mpr ⟨n + 1,
    Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨g, hn, rfl⟩⟩

private lemma arithCompIndicator_mem_cntSeqOmega {k : ℕ} (φ : ArithFormula 1 k)
    {χ : Fin k → ℕ → ℕ} {N : ℕ} (hχ : ∀ i : Fin k, χ i ∈ cntSeqStage N) :
    arithCompIndicator φ χ ∈ cntSeqOmega :=
  mem_cntSeqOmega_iff.mpr ⟨N + 1,
    Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨k, φ, χ, hχ, rfl⟩⟩

private lemma realCantor_mem_cntSeqStage_succ {n : ℕ} {x : ℝ} (hx : x ∈ cntRealStage (n + 1)) :
    cantorToSeq (MeasureTheory.realToCantor x) ∈ cntSeqStage (n + 1) :=
  Or.inl <| Or.inl <| Or.inr ⟨x, hx, rfl⟩

private lemma realSeqCantor_mem_cntSeqStage_succ {n : ℕ} {u : ℕ → ℝ}
    (hu : u ∈ cntRealSeqStage n) :
    (fun m : ℕ ↦ cantorToSeq (MeasureTheory.realToCantor (u m.unpair.1)) m.unpair.2) ∈
      cntSeqStage (n + 1) :=
  Or.inl <| Or.inr ⟨u, hu, rfl⟩

private lemma const_mem_cntRealSeqStage_succ {n : ℕ} {r : ℝ} (hr : r ∈ cntRealStage (n + 1)) :
    (fun _ : ℕ ↦ r) ∈ cntRealSeqStage (n + 1) :=
  Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨r, hr, rfl⟩

private lemma natCast_mem_cntRealSeqStage_succ {n : ℕ} {f : ℕ → ℕ} (hf : f ∈ cntSeqStage n) :
    (fun k : ℕ ↦ (f k : ℝ)) ∈ cntRealSeqStage (n + 1) :=
  Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨f, hf, rfl⟩

private lemma update_mem_cntRealSeqStage_succ {n : ℕ} {u : ℕ → ℝ} (hu : u ∈ cntRealSeqStage n)
    (k : ℕ) {r : ℝ} (hr : r ∈ cntRealStage (n + 1)) :
    Function.update u k r ∈ cntRealSeqStage (n + 1) :=
  Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨((u, k), r), ⟨⟨hu, trivial⟩, hr⟩, rfl⟩

private lemma comp_seq_mem_cntRealSeqStage_succ {n : ℕ} {u : ℕ → ℝ} (hu : u ∈ cntRealSeqStage n)
    {i : ℕ → ℕ} (hi : i ∈ cntSeqStage n) : u ∘ i ∈ cntRealSeqStage (n + 1) :=
  Or.inl <| Or.inl <| Or.inr ⟨(u, i), ⟨hu, hi⟩, rfl⟩

private lemma comp_realFun_mem_cntRealSeqStage_succ {n : ℕ} {F : ℝ → ℝ}
    (hF : F ∈ cntRealFunStage (n + 1)) {u : ℕ → ℝ} (hu : u ∈ cntRealSeqStage n) :
    F ∘ u ∈ cntRealSeqStage (n + 1) :=
  Or.inl <| Or.inr ⟨(F, u), ⟨hF, hu⟩, rfl⟩

private lemma ternaryInv_mem_cntRealSeqStage_succ {n : ℕ} {f : ℕ → ℕ} (hf : f ∈ cntSeqStage n) :
    (fun k : ℕ ↦ if f k = 0 then (0 : ℝ) else (1 : ℝ) / (3 : ℝ) ^ (f k)) ∈
      cntRealSeqStage (n + 1) :=
  Or.inr ⟨f, hf, rfl⟩

private lemma bootProbe_apply_mem_cntSeqOmega (f : ℕ → ℕ) : bootProbe f ∈ cntSeqOmega := by
  classical
  by_cases hf : f ∈ cntSeqOmega
  · let n₀ := cntSeqEnc ⟨f, hf⟩ + 1
    by_cases hne : f n₀ ≠ 1
    · have heq : bootProbe f = Function.update (fun _ ↦ 1) n₀ 0 := by
        ext n
        rw [bootProbe_def, dite_eq_left hf]
        by_cases hn : n = n₀ <;> [subst hn; skip] <;> simp [n₀, *]
      exact heq ▸ update_mem_cntSeqOmega (const_mem_cntSeqOmega 1) n₀ 0
    · have heq : bootProbe f = fun _ ↦ 1 := funext fun n ↦ by
        rw [bootProbe_def, dite_eq_left hf]
        exact ite_eq_right fun ⟨hn, hfn⟩ ↦ hne (by simpa [n₀, hn] using hfn)
      exact heq ▸ const_mem_cntSeqOmega 1
  · have heq : bootProbe f = fun _ ↦ 1 := funext fun n ↦ by rw [bootProbe_def, dite_eq_right hf]
    exact heq ▸ const_mem_cntSeqOmega 1

/-- `countableHierarchy` satisfies `HasConstClosure`. -/
theorem hasConstClosure_countableHierarchy : countableHierarchy.HasConstClosure := by
  rw [HenkinHierarchy.hasConstClosure_iff]
  refine ⟨const_mem_cntSeqOmega, fun r hr ↦ ?_⟩
  obtain ⟨n, hn⟩ := mem_cntRealOmega_iff.mp hr
  exact mem_cntRealSeqOmega_iff.mpr
    ⟨n + 1, const_mem_cntRealSeqStage_succ (cntRealStage_mono (Nat.le_succ n) hn)⟩

/-- `countableHierarchy` satisfies `HasSeqArithClosure`. -/
theorem hasSeqArithClosure_countableHierarchy : countableHierarchy.HasSeqArithClosure :=
  HenkinHierarchy.hasSeqArithClosure_iff.mpr
    ⟨id_mem_cntSeqOmega, unpair_fst_mem_cntSeqOmega, unpair_snd_mem_cntSeqOmega, fun _ hf _ hg ↦
      ⟨binOp_mem_cntSeqOmega 0 hf hg, binOp_mem_cntSeqOmega 1 hf hg,
        binOp_mem_cntSeqOmega 2 hf hg, binOp_mem_cntSeqOmega 3 hf hg,
        binOp_mem_cntSeqOmega 4 hf hg, binOp_mem_cntSeqOmega 5 hf hg,
        binOp_mem_cntSeqOmega 6 hf hg⟩⟩

/-- `countableHierarchy` satisfies `HasBaireEvalClosure`. -/
theorem hasBaireEvalClosure_countableHierarchy : countableHierarchy.HasBaireEvalClosure := by
  rw [HenkinHierarchy.hasBaireEvalClosure_iff]
  refine ⟨fun k ↦ Or.inl fun g hg ↦ ?_, Or.inl ⟨continuous_id, fun g hg ↦ ?_⟩, fun Y hY f hf ↦ ?_⟩
  · exact comp_mem_cntSeqOmega hg
      (pair_mem_cntSeqOmega id_mem_cntSeqOmega (const_mem_cntSeqOmega k))
  · simpa [Nat.pair_unpair] using hg
  · rcases hY with ⟨-, hpres⟩ | rfl
    · have hh : (fun p : ℕ ↦ Y f p.unpair.2) ∈ cntSeqOmega := by
        simpa [Nat.unpair_pair] using hpres _ (comp_mem_cntSeqOmega hf unpair_snd_mem_cntSeqOmega)
      simpa [Function.comp_def, Nat.unpair_pair] using
        comp_mem_cntSeqOmega hh (pair_mem_cntSeqOmega (const_mem_cntSeqOmega 0) id_mem_cntSeqOmega)
    · exact bootProbe_apply_mem_cntSeqOmega f

/-- `countableHierarchy` satisfies `HasRealRingClosure`. -/
theorem hasRealRingClosure_countableHierarchy : countableHierarchy.HasRealRingClosure := by
  rw [HenkinHierarchy.hasRealRingClosure_iff]
  refine ⟨fun q ↦ mem_cntRealOmega_iff.mpr ⟨0, ⟨q, rfl⟩⟩, fun a ha b hb ↦ ?_⟩
  obtain ⟨n₁, hn₁⟩ := mem_cntRealOmega_iff.mp ha
  obtain ⟨n₂, hn₂⟩ := mem_cntRealOmega_iff.mp hb
  let N := max n₁ n₂ + 1
  have ha' := cntRealStage_mono ((le_max_left n₁ n₂).trans (Nat.le_succ _)) hn₁
  have hb' := cntRealStage_mono ((le_max_right n₁ n₂).trans (Nat.le_succ _)) hn₂
  exact ⟨mem_cntRealOmega_iff.mpr ⟨N, (Subfield.closure _).add_mem ha' hb'⟩,
    mem_cntRealOmega_iff.mpr ⟨N, (Subfield.closure _).sub_mem ha' hb'⟩,
    mem_cntRealOmega_iff.mpr ⟨N, (Subfield.closure _).mul_mem ha' hb'⟩⟩

/-- `countableHierarchy` satisfies `HasRealSeqEvalClosure`. -/
theorem hasRealSeqEvalClosure_countableHierarchy : countableHierarchy.HasRealSeqEvalClosure := by
  rw [HenkinHierarchy.hasRealSeqEvalClosure_iff]
  refine ⟨fun u hu m ↦ ?_, fun u hu i hi ↦ ?_⟩
  · obtain ⟨n, hn⟩ := mem_cntRealSeqOmega_iff.mp hu
    exact mem_cntRealOmega_iff.mpr ⟨n, cntRealSeqStage_apply_mem hn m⟩
  · obtain ⟨n₁, hn₁⟩ := mem_cntRealSeqOmega_iff.mp hu
    obtain ⟨n₂, hn₂⟩ := mem_cntSeqOmega_iff.mp hi
    exact mem_cntRealSeqOmega_iff.mpr ⟨max n₁ n₂ + 1, comp_seq_mem_cntRealSeqStage_succ
      (cntRealSeqStage_mono (le_max_left n₁ n₂) hn₁) (cntSeqStage_mono (le_max_right n₁ n₂) hn₂)⟩

/-- `countableHierarchy` satisfies `HasRealFunClosure`. -/
theorem hasRealFunClosure_countableHierarchy : countableHierarchy.HasRealFunClosure := by
  rw [HenkinHierarchy.hasRealFunClosure_iff]
  refine ⟨fun F hF x hx ↦ ?_, fun F hF u hu ↦ ?_, fun a ha b hb ↦ ?_, fun c hc ↦ ?_⟩
  · -- Step 1: Real-point evaluation
    rcases hF with ((hFb | rfl) | ⟨k, rfl⟩) | rfl
    · obtain ⟨n₁, hn₁⟩ := mem_cntRealFunBase_iff.mp hFb
      obtain ⟨n₂, hn₂⟩ := mem_cntRealOmega_iff.mp hx
      exact mem_cntRealOmega_iff.mpr ⟨max n₁ n₂, cntRealFunStage_apply_mem (le_max_left n₁ n₂) hn₁
        (cntRealStage_mono (le_max_right n₁ n₂) hn₂)⟩
    · exact mem_cntRealOmega_iff.mpr ⟨0, ⟨(cntRealCodeOmega x : ℚ), by simp⟩⟩
    · by_cases hk : cntRealCodeOmega x = k + 1 <;> simp only [hk, ↓reduceIte]
      exacts [mem_cntRealOmega_iff.mpr ⟨0, ⟨1, by simp⟩⟩,
        mem_cntRealOmega_iff.mpr ⟨0, ⟨0, by simp⟩⟩]
    · by_cases h0 : cntRealCodeOmega x = 0 <;> simp only [h0, ↓reduceIte]
      exacts [mem_cntRealOmega_iff.mpr ⟨0, ⟨0, by simp⟩⟩,
        mem_cntRealOmega_iff.mpr ⟨0, ⟨1 / 3 ^ (cntRealCodeOmega x), by simp⟩⟩]
  · -- Step 2: Real-sequence postcomposition
    obtain ⟨n, hn⟩ := mem_cntRealSeqOmega_iff.mp hu
    have hcode_seq : (fun m : ℕ ↦ cntRealCodeOmega (u m)) ∈ cntSeqStage (n + 1) := by
      have heq : (fun m : ℕ ↦ cntRealCodeOmega (u m)) = fun m : ℕ ↦ cntRealCode (n + 1) (u m) :=
        funext fun m ↦ cntRealCodeOmega_eq_of_mem
          (cntRealStage_mono (Nat.le_succ n) (cntRealSeqStage_apply_mem hn m))
      exact heq ▸ Or.inr ⟨u, hn, rfl⟩
    rcases hF with ((hFb | rfl) | ⟨k, rfl⟩) | rfl
    · obtain ⟨m, hm⟩ := mem_cntRealFunBase_iff.mp hFb
      let N := max m n
      exact mem_cntRealSeqOmega_iff.mpr ⟨N + 1, comp_realFun_mem_cntRealSeqStage_succ
        (cntRealFunStage_mono ((le_max_left m n).trans (Nat.le_succ N)) hm)
        (cntRealSeqStage_mono (le_max_right m n) hn)⟩
    · exact mem_cntRealSeqOmega_iff.mpr ⟨n + 2, natCast_mem_cntRealSeqStage_succ hcode_seq⟩
    · have hind := binOp_mem_cntSeqStage_succ 6 hcode_seq
        (cntSeqStage_mono (Nat.succ_le_succ (Nat.zero_le n)) (const_mem_cntSeqStage_one (k + 1)))
      have heq : ((fun x : ℝ ↦ if cntRealCodeOmega x = k + 1 then (1 : ℝ) else 0) ∘ u) =
          fun m : ℕ ↦ ((if cntRealCodeOmega (u m) = k + 1 then 1 else 0 : ℕ) : ℝ) := by
        ext m
        by_cases hm : cntRealCodeOmega (u m) = k + 1 <;> simp [hm]
      exact heq ▸ mem_cntRealSeqOmega_iff.mpr ⟨n + 3, natCast_mem_cntRealSeqStage_succ hind⟩
    · exact mem_cntRealSeqOmega_iff.mpr ⟨n + 2, ternaryInv_mem_cntRealSeqStage_succ hcode_seq⟩
  · -- Step 3: Tent functions
    obtain ⟨n₁, hn₁⟩ := mem_cntRealOmega_iff.mp ha
    obtain ⟨n₂, hn₂⟩ := mem_cntRealOmega_iff.mp hb
    let N := max n₁ n₂ + 1
    exact Or.inl <| Or.inl <| Or.inl <| mem_cntRealFunBase_iff.mpr ⟨N, Or.inl <| Or.inr
      ⟨(a, b), ⟨cntRealStage_mono ((le_max_left n₁ n₂).trans (Nat.le_succ _)) hn₁,
        cntRealStage_mono ((le_max_right n₁ n₂).trans (Nat.le_succ _)) hn₂⟩, rfl⟩⟩
  · -- Step 4: Distance functions
    obtain ⟨n, hn⟩ := mem_cntRealOmega_iff.mp hc
    exact Or.inl <| Or.inl <| Or.inl <| mem_cntRealFunBase_iff.mpr
      ⟨n + 1, Or.inr ⟨c, cntRealStage_mono (Nat.le_succ n) hn, rfl⟩⟩

/-- `countableHierarchy` satisfies `HasCantorBinaryClosure`. -/
theorem hasCantorBinaryClosure_countableHierarchy : countableHierarchy.HasCantorBinaryClosure := by
  rw [HenkinHierarchy.hasCantorBinaryClosure_iff]
  refine ⟨fun f hf ↦ ?_, fun x hx ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨n, hn⟩ := mem_cntSeqOmega_iff.mp hf
    exact ⟨mem_cntRealOmega_iff.mpr ⟨n + 1, Subfield.subset_closure (Or.inl (Or.inr ⟨f, hn, rfl⟩))⟩,
      mem_cntRealOmega_iff.mpr ⟨n + 1, Subfield.subset_closure (Or.inr ⟨f, hn, rfl⟩)⟩⟩
  · obtain ⟨n, hn⟩ := mem_cntRealOmega_iff.mp hx.2
    exact mem_cntSeqOmega_iff.mpr
      ⟨n + 1, realCantor_mem_cntSeqStage_succ (cntRealStage_mono (Nat.le_succ n) hn)⟩
  · obtain ⟨n, hn⟩ := mem_cntRealSeqOmega_iff.mp hu
    exact mem_cntSeqOmega_iff.mpr ⟨n + 1, realSeqCantor_mem_cntSeqStage_succ hn⟩

/-- `countableHierarchy` satisfies `HasPrimRecMuClosure`. -/
theorem hasPrimRecMuClosure_countableHierarchy : countableHierarchy.HasPrimRecMuClosure := by
  rw [HenkinHierarchy.hasPrimRecMuClosure_iff]
  refine ⟨fun f hf k v ↦ update_mem_cntSeqOmega hf k v, fun a step hst ↦
    primRec_mem_cntSeqOmega a hst, fun _ hb _ hh ↦ binOp_mem_cntSeqOmega 7 hb hh,
    fun f hf ↦ ?_, fun u hu k r hr ↦ ?_⟩
  · obtain ⟨n, hn⟩ := mem_cntSeqOmega_iff.mp hf
    exact mem_cntRealSeqOmega_iff.mpr ⟨n + 1, natCast_mem_cntRealSeqStage_succ hn⟩
  · obtain ⟨n₁, hn₁⟩ := mem_cntRealSeqOmega_iff.mp hu
    obtain ⟨n₂, hn₂⟩ := mem_cntRealOmega_iff.mp hr
    let N := max n₁ n₂
    exact mem_cntRealSeqOmega_iff.mpr ⟨N + 1, update_mem_cntRealSeqStage_succ
      (cntRealSeqStage_mono (le_max_left n₁ n₂) hn₁) k
      (cntRealStage_mono ((le_max_right n₁ n₂).trans (Nat.le_succ N)) hn₂)⟩

/-- $\mathcal{M}_{\mathrm{cnt}}$ models the higher-order base subsystem $\mathsf{RCA}_0^\omega$. -/
theorem isRCA0Omega_countableHierarchy : countableHierarchy.IsRCA0Omega :=
  HenkinHierarchy.isRCA0Omega_iff.mpr
    ⟨hasConstClosure_countableHierarchy, hasSeqArithClosure_countableHierarchy,
      hasBaireEvalClosure_countableHierarchy, hasRealRingClosure_countableHierarchy,
      hasRealSeqEvalClosure_countableHierarchy, hasRealFunClosure_countableHierarchy,
      hasCantorBinaryClosure_countableHierarchy, hasPrimRecMuClosure_countableHierarchy⟩

/-- $\mathcal{M}_{\mathrm{cnt}}$ models Kleene's quantifier $(\exists^2)$. -/
theorem modelsExists2_countableHierarchy : countableHierarchy.ModelsExists2 := by
  rw [HenkinHierarchy.modelsExists2_iff]
  exact ⟨kleeneExists2, Or.inl fun _ hg ↦ kleeneExists2_section_mem_cntSeqOmega hg,
    isKleeneExists2_kleeneExists2⟩

/-- $\mathcal{M}_2(\mathcal{M}_{\mathrm{cnt}})$ is an $\omega$-model of $\mathsf{ACA}_0$. -/
theorem isACA0Model_countableHierarchy_omegaModel : IsACA0Model countableHierarchy.omegaModel := by
  classical
  rw [isACA0Model_iff]
  refine ⟨⟨fun _ ↦ 0, const_mem_cntSeqOmega 0, fun _ ↦ by simp⟩, fun {k} φ Y hY ↦ ?_⟩
  choose χ hχ_mem hχ_spec using fun i ↦ HenkinHierarchy.mem_omegaModel_iff.mp (hY i)
  choose st hst using fun i ↦ mem_cntSeqOmega_iff.mp (hχ_mem i)
  have hχ_stage : ∀ i : Fin k, χ i ∈ cntSeqStage (Finset.univ.sup st) := fun i ↦
    cntSeqStage_mono (Finset.le_sup (Finset.mem_univ i)) (hst i)
  refine HenkinHierarchy.mem_omegaModel_iff.mpr ⟨arithCompIndicator φ χ,
    arithCompIndicator_mem_cntSeqOmega φ hχ_stage, fun m ↦ ?_⟩
  rw [ArithFormula.mem_comprehensionSet_iff, arithCompIndicator_eq_one_iff]
  exact ArithFormula.holds_congr φ (fun _ ↦ rfl) fun i ↦ Set.ext (hχ_spec i)

/-- $\mathcal{M}_{\mathrm{cnt}}$ satisfies `HasArithClosure`. -/
theorem hasArithClosure_countableHierarchy : countableHierarchy.HasArithClosure :=
  HenkinHierarchy.hasArithClosure_iff.mpr
    ⟨isACA0Model_countableHierarchy_omegaModel, modelsExists2_countableHierarchy,
      fun _ hh _ ↦ unbddMin_mem_cntSeqOmega hh⟩

/-- $\mathcal{M}_{\mathrm{cnt}}$ models $\mathsf{ACA}_0^\omega$. -/
theorem isACA0Omega_countableHierarchy : countableHierarchy.IsACA0Omega :=
  HenkinHierarchy.isACA0Omega_iff.mpr
    ⟨isRCA0Omega_countableHierarchy, hasArithClosure_countableHierarchy⟩

/-- $\mathcal{M}_{\mathrm{cnt}}$ models the Suslin functional $(\mathcal{S}^2)$. -/
theorem modelsSuslin2_countableHierarchy : countableHierarchy.ModelsSuslin2 := by
  rw [HenkinHierarchy.modelsSuslin2_iff]
  exact ⟨suslinFunctional, Or.inl fun _ hg ↦ suslin_section_mem_cntSeqOmega hg,
    isSuslinFunctional_suslinFunctional⟩

/-- $\mathcal{M}_{\mathrm{cnt}}$ models predicative higher-order analysis $\mathsf{Z}_2^\omega$. -/
theorem isZ2Omega_countableHierarchy : countableHierarchy.IsZ2Omega :=
  HenkinHierarchy.isZ2Omega_iff.mpr
    ⟨isACA0Omega_countableHierarchy, modelsSuslin2_countableHierarchy⟩

/-- $\mathcal{M}_{\mathrm{cnt}}$ models Weak König's Lemma $\mathsf{WKL}_0$. -/
theorem modelsWKL0_countableHierarchy : countableHierarchy.ModelsWKL0 :=
  isACA0Omega_countableHierarchy.modelsWKL0

private lemma exists_prefix_code_of_continuous {Y : (ℕ → ℕ) → ℕ → ℕ} (hY : Continuous Y)
    (f : ℕ → ℕ) (n : ℕ) : ∃ c : ℕ, Y (fun k ↦ seqGet c k) n = Y f n := by
  have hGn : Continuous (fun α : ℕ → ℕ ↦ Y α n) := (continuous_apply n).comp hY
  let u : ℕ → ℕ → ℕ := fun m k ↦ seqGet (encodeNatPrefix f m) k
  have hu : Filter.Tendsto u Filter.atTop (nhds f) := tendsto_pi_nhds.mpr fun k ↦
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
      ⟨k + 1, fun m hm ↦ (seqGet_encodeNatPrefix_of_lt f (Nat.lt_of_succ_le hm)).symm⟩)
  obtain ⟨m, hm⟩ := (((hGn.tendsto f).comp hu).eventually
    (IsOpen.mem_nhds (isOpen_discrete {Y f n}) rfl)).exists
  exact ⟨encodeNatPrefix f m, hm⟩

/-- $\mathcal{M}_{\mathrm{cnt}}$ models $\mathsf{QF\text{-}AC}^{0, 1}$. -/
theorem modelsQFAC01_countableHierarchy : countableHierarchy.ModelsQFAC01 := by
  rw [HenkinHierarchy.modelsQFAC01_iff]
  intro Y hY hall
  rcases hY with ⟨hcont, hpres⟩ | rfl
  · -- Step 1: Continuous coded-family functional admits prefix-code minimization
    have hh₀ : (fun p : ℕ ↦ Y (fun k ↦ seqGet p.unpair.1 k) p.unpair.2) ∈ cntSeqOmega := by
      simpa [cntSeqBinOp, Nat.unpair_pair] using
        hpres _ (binOp_mem_cntSeqOmega 8 unpair_fst_mem_cntSeqOmega unpair_snd_mem_cntSeqOmega)
    let h : ℕ → ℕ := fun p ↦ Y (fun k ↦ seqGet p.unpair.2 k) p.unpair.1
    have hh : h ∈ cntSeqOmega := by
      simpa [h, Function.comp_def, Nat.unpair_pair] using
        comp_mem_cntSeqOmega hh₀
          (pair_mem_cntSeqOmega unpair_snd_mem_cntSeqOmega unpair_fst_mem_cntSeqOmega)
    have htot : ∀ n : ℕ, ∃ c : ℕ, h (Nat.pair n c) = 0 := fun n ↦ by
      obtain ⟨f, -, hfn⟩ := hall n
      obtain ⟨c, hc⟩ := exists_prefix_code_of_continuous hcont f n
      exact ⟨c, by simp [h, hc, hfn]⟩
    -- Step 2: Select minimal prefix codes via `unbddMin h`
    let cSeq := unbddMin h
    refine ⟨fun n k ↦ seqGet (cSeq n) k,
      fun n ↦ binOp_mem_cntSeqOmega 8 (const_mem_cntSeqOmega (cSeq n)) id_mem_cntSeqOmega,
      binOp_mem_cntSeqOmega 8
        (comp_mem_cntSeqOmega (unbddMin_mem_cntSeqOmega hh) unpair_fst_mem_cntSeqOmega)
        unpair_snd_mem_cntSeqOmega,
      fun n ↦ by simpa [h, cSeq] using unbddMin_spec (h := h) (n := n) (htot n)⟩
  · obtain ⟨f₀, -, hf₀⟩ := hall 0
    rw [bootProbe_zero] at hf₀
    exact absurd hf₀ Nat.one_ne_zero

/-- Over $\mathsf{RCA}_0^\omega$, `ModelsQFAC01` implies `ModelsSigmaInd`. -/
theorem HenkinHierarchy.ModelsQFAC01.modelsSigmaInd {M : HenkinHierarchy}
    (hRCA : M.IsRCA0Omega) (hAC : M.ModelsQFAC01) : M.ModelsSigmaInd := by
  rw [HenkinHierarchy.modelsSigmaInd_iff]
  intro Y hY h0 hstep N
  obtain ⟨Φ, hΦ_mem, hΦ_pair, hΦ_spec⟩ :=
    HenkinHierarchy.modelsQFAC01_iff.mp hAC Y hY (fun n ↦ Nat.rec h0 hstep n)
  rcases hRCA.hasSeqArithClosure with ⟨_, hu1, _, harith⟩
  have hc := hRCA.hasConstClosure.1
  have hsubN : (fun p : ℕ ↦ p.unpair.1 - N) ∈ M.seqs := (harith _ hu1 _ (hc N)).2.1
  have hle_ind : (fun p : ℕ ↦ if p.unpair.1 - N = 0 then 1 else 0) ∈ M.seqs :=
    (harith _ hsubN _ (hc 0)).2.2.2.2.2.2
  have heq : (fun p : ℕ ↦ (if p.unpair.1 - N = 0 then 1 else 0) * Φ p.unpair.1 p.unpair.2) =
      fun p : ℕ ↦ if p.unpair.1 ≤ N then Φ p.unpair.1 p.unpair.2 else 0 := by
    ext p
    by_cases hp : p.unpair.1 ≤ N
    · rw [Nat.sub_eq_zero_iff_le.mpr hp]
      simp [hp]
    · simp [hp, mt Nat.sub_eq_zero_iff_le.mp hp]
  exact ⟨Φ, fun n _ ↦ hΦ_mem n, heq ▸ (harith _ hle_ind _ hΦ_pair).2.2.1, fun n _ ↦ hΦ_spec n⟩

/-- $\mathcal{M}_{\mathrm{cnt}}$ models $\Sigma\text{-}\mathsf{IND}$. -/
theorem modelsSigmaInd_countableHierarchy : countableHierarchy.ModelsSigmaInd :=
  HenkinHierarchy.ModelsQFAC01.modelsSigmaInd
    isRCA0Omega_countableHierarchy modelsQFAC01_countableHierarchy

/-- $\mathcal{M}_{\mathrm{cnt}}$ models Cantor non-enumeration $\mathsf{NBI}$. -/
theorem modelsNBI_countableHierarchy : HenkinHierarchy.ModelsNBI countableHierarchy :=
  HenkinHierarchy.IsRCA0Omega.modelsNBI isRCA0Omega_countableHierarchy

end PositiveSubsystems

/-! ### Diagonal Refutations and Separations -/

section NegativeSubsystemsAndSeparations

/-- $\mathcal{M}_{\mathrm{cnt}}$ refutes full third-order comprehension $\mathsf{Z}_2^\Omega$. -/
theorem not_isZ2BigOmega_countableHierarchy : ¬ countableHierarchy.IsZ2BigOmega :=
  fun h ↦ countableHierarchy_omegaModel_ssubset_univ.ne h.omegaModel_eq_univ

/-- `bootProbe` belongs to `countableHierarchy.baireFuns2`. -/
theorem bootProbe_mem_baireFuns2 : bootProbe ∈ countableHierarchy.baireFuns2 := Or.inr rfl

/-- Cantor diagonalization on `bootProbe` refuting $\mathsf{BOOT}$. -/
theorem not_exists_omegaModel_bootProbe :
    ¬ ∃ X ∈ countableHierarchy.omegaModel,
      ∀ n : ℕ, n ∈ X ↔ ∃ f ∈ countableHierarchy.seqs, bootProbe f n = 0 := by
  rintro ⟨X, hX, hiff⟩
  obtain ⟨χ, hχ, hχ_spec⟩ := HenkinHierarchy.mem_omegaModel_iff.mp hX
  let n₀ := cntSeqEnc ⟨χ, hχ⟩ + 1
  by_cases h1 : χ n₀ = 1
  · obtain ⟨f, -, hf0⟩ := (hiff n₀).mp ((hχ_spec n₀).mpr h1)
    obtain ⟨_, henc, hne⟩ := bootProbe_eq_zero_iff.mp hf0
    have hfun : χ = f := congrArg Subtype.val (cntSeqEnc_injective (Nat.succ.inj henc))
    subst hfun
    exact hne h1
  · exact (fun hm ↦ h1 ((hχ_spec n₀).mp hm))
      ((hiff n₀).mpr ⟨χ, hχ, bootProbe_eq_zero_iff.mpr ⟨hχ, rfl, h1⟩⟩)

/-- `rangeProbe` belongs to `countableHierarchy.baireFuns1`. -/
theorem rangeProbe_mem_baireFuns1 : rangeProbe ∈ countableHierarchy.baireFuns1 := Or.inr rfl

/-- Cantor diagonalization on `rangeProbe` refuting $\mathsf{RANGE}$. -/
theorem not_exists_omegaModel_rangeProbe :
    ¬ ∃ Z ∈ countableHierarchy.omegaModel, ∀ n : ℕ, n ∈ Z ↔
      ∃ f ∈ countableHierarchy.seqs, (∀ k : ℕ, f k ≤ 1) ∧ rangeProbe f = n := by
  rintro ⟨Z, hZ, hiff⟩
  obtain ⟨χ₀, hχ₀, hχ₀_spec⟩ := HenkinHierarchy.mem_omegaModel_iff.mp hZ
  let χ : ℕ → ℕ := fun m ↦ if χ₀ m = 1 then 1 else 0
  have hχ : χ ∈ cntSeqOmega := binOp_mem_cntSeqOmega 6 hχ₀ (const_mem_cntSeqOmega 1)
  have hχ_bin : ∀ k : ℕ, χ k ≤ 1 := fun k ↦ by
    dsimp only [χ]
    split_ifs <;> omega
  have hχ_iff : ∀ n : ℕ, n ∈ Z ↔ χ n = 1 := fun n ↦ by
    rw [hχ₀_spec n]
    dsimp only [χ]
    by_cases h : χ₀ n = 1 <;> simp [h]
  let n₀ := cntSeqEnc ⟨χ, hχ⟩ + 1
  by_cases h1 : χ n₀ = 1
  · obtain ⟨f, -, -, hrf⟩ := (hiff n₀).mp ((hχ_iff n₀).mpr h1)
    obtain ⟨_, -, hne, henc⟩ := rangeProbe_eq_succ_iff.mp hrf
    have hfun : f = χ := congrArg Subtype.val (cntSeqEnc_injective henc)
    subst hfun
    exact hne h1
  · exact (fun hm ↦ h1 ((hχ_iff n₀).mp hm))
      ((hiff n₀).mpr ⟨χ, hχ, hχ_bin, rangeProbe_eq_succ_of_mem hχ hχ_bin h1⟩)

/-- Real-cast postcomposition of `cntRealCodeOmega` belongs to `countableHierarchy.realFuns`. -/
theorem cast_cntRealCodeOmega_mem_realFuns :
    (fun x : ℝ ↦ (cntRealCodeOmega x : ℝ)) ∈ countableHierarchy.realFuns :=
  Or.inl (Or.inl (Or.inr rfl))

/-- `cntRealCodeOmega` is injective on $[0, 1] \cap \mathcal{R}_{\mathcal{M}_{\mathrm{cnt}}}$. -/
theorem injOn_cntRealCodeOmega_Icc_inter_reals :
    Set.InjOn cntRealCodeOmega (Set.Icc (0 : ℝ) 1 ∩ countableHierarchy.reals) :=
  injOn_cntRealCodeOmega.mono Set.inter_subset_right

/-- Explicit $\mathsf{NIN}_{[0, 1]}$-refutation witness on $\mathcal{M}_{\mathrm{cnt}}$. -/
theorem exists_nat_realFun_injOn_Icc_countableHierarchy :
    ∃ Y : ℝ → ℕ, (fun x : ℝ ↦ (Y x : ℝ)) ∈ countableHierarchy.realFuns ∧
      Set.InjOn Y (Set.Icc (0 : ℝ) 1 ∩ countableHierarchy.reals) :=
  ⟨cntRealCodeOmega, cast_cntRealCodeOmega_mem_realFuns, injOn_cntRealCodeOmega_Icc_inter_reals⟩

/-- Each code fiber `cntCodeSingleton k` has at most one element. -/
theorem subsingleton_cntCodeSingleton (k : ℕ) : (cntCodeSingleton k).Subsingleton := by
  intro x hx y hy
  rw [mem_cntCodeSingleton_iff] at hx hy
  exact injOn_cntRealCodeOmega (cntRealCodeOmega_pos_iff.mp (by omega))
    (cntRealCodeOmega_pos_iff.mp (by omega)) (hx.trans hy.symm)

/-- Each code fiber `cntCodeSingleton k` is finite. -/
theorem finite_cntCodeSingleton (k : ℕ) : (cntCodeSingleton k).Finite :=
  (subsingleton_cntCodeSingleton k).finite

/-- Each code fiber `cntCodeSingleton k` is represented in $\mathcal{M}_{\mathrm{cnt}}$. -/
theorem representsRealSet_cntCodeSingleton (k : ℕ) :
    countableHierarchy.RepresentsRealSet (cntCodeSingleton k) := by
  rw [HenkinHierarchy.representsRealSet_iff]
  refine ⟨fun x : ℝ ↦ if cntRealCodeOmega x = k + 1 then (1 : ℝ) else 0,
    Or.inl (Or.inr ⟨k, rfl⟩), fun x ↦ ?_⟩
  by_cases hx : cntRealCodeOmega x = k + 1 <;> simp [hx]

/-- The code-level singleton family `cntCodeSingleton` is uniformly represented in
$\mathcal{M}_{\mathrm{cnt}}$. -/
theorem representsRealSetSeq_cntCodeSingleton :
    HenkinHierarchy.RepresentsRealSetSeq countableHierarchy cntCodeSingleton := by
  rw [HenkinHierarchy.representsRealSetSeq_iff]
  refine ⟨⟨fun x : ℝ ↦
    if cntRealCodeOmega x = 0 then (0 : ℝ) else (1 : ℝ) / (3 : ℝ) ^ (cntRealCodeOmega x),
    Or.inr rfl, fun x ↦ ?_⟩, representsRealSet_cntCodeSingleton⟩
  by_cases h0 : cntRealCodeOmega x = 0
  · refine ⟨fun _ ↦ false, fun n ↦ ?_, ?_⟩
    · simp [h0]
    · simp [h0]
  · obtain ⟨k₀, hk₀⟩ := Nat.exists_eq_succ_of_ne_zero h0
    refine ⟨fun k ↦ decide (k = k₀), fun n ↦ ?_, ?_⟩
    · simp [hk₀, eq_comm]
    · dsimp only
      rw [ite_eq_right (fun h ↦ h0 h), hk₀, cantorToIcc_def]
      symm
      calc
        (∑' n : ℕ, (if decide (n = k₀) then (1 : ℝ) else 0) / (3 : ℝ) ^ (n + 1))
            = (if decide (k₀ = k₀) then (1 : ℝ) else 0) / (3 : ℝ) ^ (k₀ + 1) := by
              refine tsum_eq_single k₀ fun n hn ↦ ?_
              simp [hn]
        _ = (1 : ℝ) / (3 : ℝ) ^ (k₀ + 1) := by simp

/-- The union of `cntCodeSingleton k` over $k \in \mathbb{N}$ equals `cntRealOmega`. -/
@[simp, grind =] theorem iUnion_cntCodeSingleton :
    (⋃ k : ℕ, cntCodeSingleton k) = cntRealOmega := by
  ext x
  simp only [Set.mem_iUnion, mem_cntCodeSingleton_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ cntRealCodeOmega_pos_iff.mp (by omega), fun hx ↦ ?_⟩
  have hpos : 0 < cntRealCodeOmega x := cntRealCodeOmega_pos_iff.mpr hx
  exact ⟨cntRealCodeOmega x - 1, by omega⟩

/-- The union of `cntCodeSingleton k` intersected with `countableHierarchy.reals` is all of
`countableHierarchy.reals`. -/
theorem iUnion_cntCodeSingleton_inter_reals :
    (⋃ k : ℕ, cntCodeSingleton k) ∩ countableHierarchy.reals = countableHierarchy.reals := by
  simp

/-- $[0, 1] \cap \mathcal{R}_{\mathcal{M}_{\mathrm{cnt}}}$ is covered by `cntCodeSingleton k`. -/
theorem Icc_inter_reals_subset_iUnion_cntCodeSingleton :
    Set.Icc (0 : ℝ) 1 ∩ countableHierarchy.reals ⊆
      (⋃ k : ℕ, cntCodeSingleton k) ∩ countableHierarchy.reals := by
  rw [iUnion_cntCodeSingleton_inter_reals]
  exact Set.inter_subset_right

/-- $\mathcal{M}_{\mathrm{cnt}}$ refutes $\mathsf{BOOT}$. -/
theorem not_modelsBOOT_countableHierarchy : ¬ HenkinHierarchy.ModelsBOOT countableHierarchy :=
  fun h ↦ not_exists_omegaModel_bootProbe
    (HenkinHierarchy.modelsBOOT_iff.mp h bootProbe bootProbe_mem_baireFuns2)

/-- $\mathcal{M}_{\mathrm{cnt}}$ refutes $\mathsf{RANGE}$. -/
theorem not_modelsRANGE_countableHierarchy : ¬ HenkinHierarchy.ModelsRANGE countableHierarchy :=
  fun h ↦ not_exists_omegaModel_rangeProbe
    (HenkinHierarchy.modelsRANGE_iff.mp h rangeProbe rangeProbe_mem_baireFuns1)

/-- $\mathcal{M}_{\mathrm{cnt}}$ refutes $\mathsf{NIN}_{[0, 1]}$. -/
theorem not_modelsNIN_countableHierarchy : ¬ HenkinHierarchy.ModelsNIN countableHierarchy :=
  fun h ↦ HenkinHierarchy.modelsNIN_iff.mp h exists_nat_realFun_injOn_Icc_countableHierarchy

/-- $\mathcal{M}_{\mathrm{cnt}}$ refutes $\mathsf{cocode}_0^{\mathrm{cl}}$. -/
theorem not_modelsCocode0Closed_countableHierarchy :
    ¬ HenkinHierarchy.ModelsCocode0Closed countableHierarchy :=
  fun h ↦ not_modelsNIN_countableHierarchy
    (HenkinHierarchy.IsRCA0Omega.modelsNIN_of_modelsCocode0Closed
      isRCA0Omega_countableHierarchy h)

/-- $\mathcal{M}_{\mathrm{cnt}}$ refutes $\mathsf{range}_0^{\mathrm{cl, inv}}$. -/
theorem not_modelsRange0Closed_countableHierarchy :
    ¬ HenkinHierarchy.ModelsRange0Closed countableHierarchy :=
  fun h ↦ not_modelsCocode0Closed_countableHierarchy
    (HenkinHierarchy.ModelsRange0Closed.modelsCocode0Closed h)

/-- $\mathcal{M}_{\mathrm{cnt}}$ refutes $\mathsf{cocode}_0$. -/
theorem not_modelsCocode0_countableHierarchy :
    ¬ HenkinHierarchy.ModelsCocode0 countableHierarchy :=
  fun h ↦ not_modelsNIN_countableHierarchy
    (HenkinHierarchy.IsRCA0Omega.modelsNIN_of_modelsCocode0 isRCA0Omega_countableHierarchy h)

/-- $\mathcal{M}_{\mathrm{cnt}}$ refutes $\mathsf{range}_0^{\mathrm{inv}}$. -/
theorem not_modelsRange0_countableHierarchy : ¬ HenkinHierarchy.ModelsRange0 countableHierarchy :=
  fun h ↦ not_modelsCocode0_countableHierarchy (HenkinHierarchy.ModelsRange0.modelsCocode0 h)

/-- $\mathcal{M}_{\mathrm{cnt}}$ refutes $\mathsf{enum}$. -/
theorem not_modelsEnum_countableHierarchy : ¬ HenkinHierarchy.ModelsEnum countableHierarchy :=
  HenkinHierarchy.ModelsNBI.not_modelsEnum_of_cover modelsNBI_countableHierarchy
    finite_cntCodeSingleton representsRealSetSeq_cntCodeSingleton
    (by rw [countableHierarchy_reals, iUnion_cntCodeSingleton]; exact Set.inter_subset_right)

/-- Packaged positive and negative separation clauses on $\mathcal{M}_{\mathrm{cnt}}$. -/
theorem countableHierarchy_separation :
    countableHierarchy.IsRCA0Omega ∧ countableHierarchy.HasArithClosure ∧
      countableHierarchy.ModelsExists2 ∧ countableHierarchy.IsACA0Omega ∧
      countableHierarchy.ModelsSuslin2 ∧ countableHierarchy.IsZ2Omega ∧
      countableHierarchy.ModelsWKL0 ∧ HenkinHierarchy.ModelsNBI countableHierarchy ∧
      countableHierarchy.ModelsQFAC01 ∧ countableHierarchy.ModelsSigmaInd ∧
      ¬ HenkinHierarchy.ModelsBOOT countableHierarchy ∧
      ¬ HenkinHierarchy.ModelsRANGE countableHierarchy ∧
      ¬ HenkinHierarchy.ModelsNIN countableHierarchy ∧
      ¬ HenkinHierarchy.ModelsCocode0Closed countableHierarchy ∧
      ¬ HenkinHierarchy.ModelsRange0Closed countableHierarchy ∧
      ¬ HenkinHierarchy.ModelsCocode0 countableHierarchy ∧
      ¬ HenkinHierarchy.ModelsRange0 countableHierarchy ∧
      ¬ HenkinHierarchy.ModelsEnum countableHierarchy ∧
      ¬ countableHierarchy.IsZ2BigOmega :=
  ⟨isRCA0Omega_countableHierarchy, hasArithClosure_countableHierarchy,
    modelsExists2_countableHierarchy, isACA0Omega_countableHierarchy,
    modelsSuslin2_countableHierarchy, isZ2Omega_countableHierarchy,
    modelsWKL0_countableHierarchy, modelsNBI_countableHierarchy,
    modelsQFAC01_countableHierarchy, modelsSigmaInd_countableHierarchy,
    not_modelsBOOT_countableHierarchy, not_modelsRANGE_countableHierarchy,
    not_modelsNIN_countableHierarchy, not_modelsCocode0Closed_countableHierarchy,
    not_modelsRange0Closed_countableHierarchy, not_modelsCocode0_countableHierarchy,
    not_modelsRange0_countableHierarchy, not_modelsEnum_countableHierarchy,
    not_isZ2BigOmega_countableHierarchy⟩

/-- Independence witness modeling $\mathsf{Z}_2^\omega + \mathsf{NBI}$ while refuting coding,
range, enumeration, $\mathsf{NIN}_{[0, 1]}$, and $\mathsf{Z}_2^\Omega$ principles. -/
theorem exists_isZ2Omega_modelsNBI_separations :
    ∃ M : HenkinHierarchy, M.IsZ2Omega ∧ HenkinHierarchy.ModelsNBI M ∧
      ¬ HenkinHierarchy.ModelsNIN M ∧ ¬ HenkinHierarchy.ModelsBOOT M ∧
      ¬ HenkinHierarchy.ModelsRANGE M ∧ ¬ HenkinHierarchy.ModelsCocode0Closed M ∧
      ¬ HenkinHierarchy.ModelsRange0Closed M ∧ ¬ HenkinHierarchy.ModelsCocode0 M ∧
      ¬ HenkinHierarchy.ModelsRange0 M ∧ ¬ HenkinHierarchy.ModelsEnum M ∧
      ¬ M.IsZ2BigOmega :=
  ⟨countableHierarchy, isZ2Omega_countableHierarchy, modelsNBI_countableHierarchy,
    not_modelsNIN_countableHierarchy, not_modelsBOOT_countableHierarchy,
    not_modelsRANGE_countableHierarchy, not_modelsCocode0Closed_countableHierarchy,
    not_modelsRange0Closed_countableHierarchy, not_modelsCocode0_countableHierarchy,
    not_modelsRange0_countableHierarchy, not_modelsEnum_countableHierarchy,
    not_isZ2BigOmega_countableHierarchy⟩

end NegativeSubsystemsAndSeparations

end PaperLib.Logic.ReverseMathematics
