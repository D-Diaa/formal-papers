/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.ReverseMathematics.ThirdOrderPrinciple

import Mathlib.NumberTheory.Real.Irrational

/-!
# Continuous-Functional and Cauchy-Incomplete Rational Separation Hierarchies

This module constructs and analyzes two higher-order Henkin separation hierarchies unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- the **topological continuous-functional hierarchy**
  `PaperLib.Logic.ReverseMathematics.continuousHierarchy` ($\mathcal{M}_{\mathrm{cont}}$),
  equipping $\mathbb{N}$ with the discrete topology, $\mathbb{N}^{\mathbb{N}}$ with the product
  topology, and $\mathbb{R}$ with the Euclidean topology: every real subset represented in
  `continuousHierarchy` is Euclidean open, so no nonempty proper closed subset of $\mathbb{R}$
  (in particular $[a, b]$ for $a \le b$, including $[0, 1]$) is represented;
  `continuousHierarchy` models $\mathsf{RCA}_0^\omega$, $\mathsf{WKL}_0$,
  $\mathsf{QF\text{-}AC}^{0, 1}$, $\Sigma\text{-}\mathsf{IND}$, $\mathsf{BOOT}$, $\mathsf{RANGE}$,
  $\mathsf{NIN}_{[0, 1]}$, $\mathsf{NBI}$, $\mathsf{cocode}_0$, $\mathsf{cocode}_0^{\mathrm{cl}}$,
  $\mathsf{range}_0^{\mathrm{inv}}$, $\mathsf{range}_0^{\mathrm{cl, inv}}$, and $\mathsf{enum}$,
  while refuting $(\exists^2)$, arithmetical closure, $\mathsf{ACA}_0^\omega$, $(\mathcal{S}^2)$,
  $\mathsf{Z}_2^\omega$, and $\mathsf{Z}_2^\Omega$;
- the **Cauchy-incomplete rational hierarchy**
  `PaperLib.Logic.ReverseMathematics.rationalHierarchy` ($\mathcal{M}_{\mathbb{Q}}$), together
  with the injective rational real-code `PaperLib.Logic.ReverseMathematics.ratCodeReal`, rational
  enumeration `PaperLib.Logic.ReverseMathematics.ratEnumSeq`, and unique-branch binary-expansion
  prefix tree `PaperLib.Logic.ReverseMathematics.binaryExpansionTree`: `rationalHierarchy`
  satisfies constant-sequence, real-ring, and real-sequence evaluation closures, induces the full
  second-order $\omega$-model $\mathcal{P}(\mathbb{N})$, and models $(\exists^2)$ and
  $(\mathcal{S}^2)$, while refuting arithmetical closure, Cantor binary-expansion closure,
  $\mathsf{RCA}_0^\omega$, $\mathsf{ACA}_0^\omega$, $\mathsf{Z}_2^\omega$, $\mathsf{Z}_2^\Omega$,
  $\mathsf{WKL}_0$, $\mathsf{NIN}_{[0, 1]}$, and $\mathsf{NBI}$ (witnessed at
  $\sqrt{2} / 2 \in (0, 1) \setminus \mathbb{Q}$).

## Main definitions

* `PaperLib.Logic.ReverseMathematics.continuousHierarchy`: the topological continuous-functional
  Henkin hierarchy $\mathcal{M}_{\mathrm{cont}}$.
* `PaperLib.Logic.ReverseMathematics.ratCodeReal`: Gödel real-to-natural code
  $\varepsilon_{\mathbb{Q}} : \mathbb{R} \to \mathbb{N}$.
* `PaperLib.Logic.ReverseMathematics.ratEnumSeq`: enumeration $e_{\mathbb{Q}} : \mathbb{N} \to
  \mathbb{R}$ of the rational reals.
* `PaperLib.Logic.ReverseMathematics.binaryExpansionTree`: binary-expansion prefix tree
  $T_x : \mathbb{N} \to \mathbb{N}$ of $x \in \mathbb{R}$.
* `PaperLib.Logic.ReverseMathematics.rationalHierarchy`: the Cauchy-incomplete rational Henkin
  hierarchy $\mathcal{M}_{\mathbb{Q}}$.

## Main results

* `PaperLib.Logic.ReverseMathematics.isOpen_of_representsRealSet_continuousHierarchy`,
  `PaperLib.Logic.ReverseMathematics.representsRealSet_continuousHierarchy_iff`,
  `PaperLib.Logic.ReverseMathematics.not_representsRealSet_continuousHierarchy_of_isClosed`,
  `PaperLib.Logic.ReverseMathematics.not_representsRealSet_continuousHierarchy_Icc`,
  `PaperLib.Logic.ReverseMathematics.not_representsRealSet_continuousHierarchy_Icc_zero_one`:
  characterization of represented real sets in $\mathcal{M}_{\mathrm{cont}}$ as Euclidean open sets
  and closed-interval obstructions.
* `PaperLib.Logic.ReverseMathematics.isRCA0Omega_continuousHierarchy`,
  `PaperLib.Logic.ReverseMathematics.modelsWKL0_continuousHierarchy`,
  `PaperLib.Logic.ReverseMathematics.modelsQFAC01_continuousHierarchy`,
  `PaperLib.Logic.ReverseMathematics.modelsSigmaInd_continuousHierarchy`,
  `PaperLib.Logic.ReverseMathematics.modelsBOOT_continuousHierarchy`,
  `PaperLib.Logic.ReverseMathematics.modelsRANGE_continuousHierarchy`,
  `PaperLib.Logic.ReverseMathematics.modelsNIN_continuousHierarchy`,
  `PaperLib.Logic.ReverseMathematics.modelsNBI_continuousHierarchy`,
  `PaperLib.Logic.ReverseMathematics.modelsCocode0_continuousHierarchy`,
  `PaperLib.Logic.ReverseMathematics.modelsCocode0Closed_continuousHierarchy`,
  `PaperLib.Logic.ReverseMathematics.modelsRange0_continuousHierarchy`,
  `PaperLib.Logic.ReverseMathematics.modelsRange0Closed_continuousHierarchy`,
  `PaperLib.Logic.ReverseMathematics.modelsEnum_continuousHierarchy`,
  `PaperLib.Logic.ReverseMathematics.not_modelsExists2_continuousHierarchy`,
  `PaperLib.Logic.ReverseMathematics.not_hasArithClosure_continuousHierarchy`,
  `PaperLib.Logic.ReverseMathematics.not_isACA0Omega_continuousHierarchy`,
  `PaperLib.Logic.ReverseMathematics.not_modelsSuslin2_continuousHierarchy`,
  `PaperLib.Logic.ReverseMathematics.not_isZ2Omega_continuousHierarchy`,
  `PaperLib.Logic.ReverseMathematics.not_isZ2BigOmega_continuousHierarchy`,
  `PaperLib.Logic.ReverseMathematics.continuousHierarchy_separation`,
  `PaperLib.Logic.ReverseMathematics.exists_isRCA0Omega_modelsWKL0_not_modelsExists2`,
  `PaperLib.Logic.ReverseMathematics.bot_lt_continuousHierarchy`,
  `PaperLib.Logic.ReverseMathematics.continuousHierarchy_lt_top`: positive and negative subsystem
  separations and strict lattice bounds for $\mathcal{M}_{\mathrm{cont}}$.
* `PaperLib.Logic.ReverseMathematics.injOn_ratCodeReal_range`,
  `PaperLib.Logic.ReverseMathematics.injOn_ratCodeReal_Icc_inter_range`,
  `PaperLib.Logic.ReverseMathematics.isCodedBinaryTree_binaryExpansionTree`,
  `PaperLib.Logic.ReverseMathematics.isInfiniteCodedTree_binaryExpansionTree`,
  `PaperLib.Logic.ReverseMathematics.isBinaryBranch_binaryExpansionTree_iff`: injectivity of
  `ratCodeReal`, surjectivity of `ratEnumSeq` onto $\mathbb{Q}$, and unique-branch tree
  properties of `binaryExpansionTree`.
* `PaperLib.Logic.ReverseMathematics.rationalHierarchy_omegaModel`,
  `PaperLib.Logic.ReverseMathematics.hasConstClosure_rationalHierarchy`,
  `PaperLib.Logic.ReverseMathematics.hasRealRingClosure_rationalHierarchy`,
  `PaperLib.Logic.ReverseMathematics.hasRealSeqEvalClosure_rationalHierarchy`,
  `PaperLib.Logic.ReverseMathematics.modelsExists2_rationalHierarchy`,
  `PaperLib.Logic.ReverseMathematics.modelsSuslin2_rationalHierarchy`,
  `PaperLib.Logic.ReverseMathematics.not_mem_seqs_cantorToSeq_sqrt_two_div_two`,
  `PaperLib.Logic.ReverseMathematics.not_hasArithClosure_rationalHierarchy`,
  `PaperLib.Logic.ReverseMathematics.not_hasCantorBinaryClosure_rationalHierarchy`,
  `PaperLib.Logic.ReverseMathematics.not_isRCA0Omega_rationalHierarchy`,
  `PaperLib.Logic.ReverseMathematics.not_isACA0Omega_rationalHierarchy`,
  `PaperLib.Logic.ReverseMathematics.not_isZ2Omega_rationalHierarchy`,
  `PaperLib.Logic.ReverseMathematics.not_isZ2BigOmega_rationalHierarchy`,
  `PaperLib.Logic.ReverseMathematics.not_modelsWKL0_rationalHierarchy`,
  `PaperLib.Logic.ReverseMathematics.not_modelsNIN_rationalHierarchy`,
  `PaperLib.Logic.ReverseMathematics.not_modelsNBI_rationalHierarchy`,
  `PaperLib.Logic.ReverseMathematics.rationalHierarchy_separation`,
  `PaperLib.Logic.ReverseMathematics.bot_lt_rationalHierarchy`,
  `PaperLib.Logic.ReverseMathematics.rationalHierarchy_lt_top`,
  `PaperLib.Logic.ReverseMathematics.continuousHierarchy_ne_rationalHierarchy`: positive closures,
  $\sqrt{2} / 2$ Cauchy-incompleteness refutations, strict lattice bounds, and distinctness of
  $\mathcal{M}_{\mathrm{cont}}$ and $\mathcal{M}_{\mathbb{Q}}$.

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

reverse mathematics, Henkin hierarchy, continuous functionals, rational hierarchy, separation models
-/

public section

namespace PaperLib.Logic.ReverseMathematics

/-! ### Continuous-Functional Henkin Hierarchy -/

section ContinuousFunctionalHierarchy

/-- The topological continuous-functional Henkin hierarchy $\mathcal{M}_{\mathrm{cont}}$, with full
sequence, real, real-sequence, and type-3 carriers and continuous functional carriers
$C(\mathbb{R}, \mathbb{R})$, $C(\mathbb{N}^{\mathbb{N}}, \mathbb{N})$, and
$C(\mathbb{N}^{\mathbb{N}}, \mathbb{N}^{\mathbb{N}})$. -/
def continuousHierarchy : HenkinHierarchy where
  seqs := Set.univ
  reals := Set.univ
  realSeqs := Set.univ
  realFuns := {F : ℝ → ℝ | Continuous F}
  baireFuns1 := {G : (ℕ → ℕ) → ℕ | Continuous G}
  baireFuns2 := {Y : (ℕ → ℕ) → ℕ → ℕ | Continuous Y}
  type3Funs := Set.univ

/-- Definitional unfolding of `continuousHierarchy`. -/
theorem continuousHierarchy_def :
    continuousHierarchy =
      ⟨Set.univ, Set.univ, Set.univ, {F : ℝ → ℝ | Continuous F},
        {G : (ℕ → ℕ) → ℕ | Continuous G}, {Y : (ℕ → ℕ) → ℕ → ℕ | Continuous Y},
        Set.univ⟩ := by rfl

/-- Sequence carrier of `continuousHierarchy`. -/
@[simp, grind =] theorem continuousHierarchy_seqs : continuousHierarchy.seqs = Set.univ := by rfl

/-- Real-number carrier of `continuousHierarchy`. -/
@[simp, grind =] theorem continuousHierarchy_reals :
    continuousHierarchy.reals = Set.univ := by rfl

/-- Real-sequence carrier of `continuousHierarchy`. -/
@[simp, grind =] theorem continuousHierarchy_realSeqs :
    continuousHierarchy.realSeqs = Set.univ := by rfl

/-- Real-function carrier of `continuousHierarchy`. -/
@[simp, grind =] theorem continuousHierarchy_realFuns :
    continuousHierarchy.realFuns = {F : ℝ → ℝ | Continuous F} := by rfl

/-- Unary Baire-functional carrier of `continuousHierarchy`. -/
@[simp, grind =] theorem continuousHierarchy_baireFuns1 :
    continuousHierarchy.baireFuns1 = {G : (ℕ → ℕ) → ℕ | Continuous G} := by rfl

/-- Binary Baire-functional carrier of `continuousHierarchy`. -/
@[simp, grind =] theorem continuousHierarchy_baireFuns2 :
    continuousHierarchy.baireFuns2 = {Y : (ℕ → ℕ) → ℕ → ℕ | Continuous Y} := by rfl

/-- Type-$3$ functional carrier of `continuousHierarchy`. -/
@[simp, grind =] theorem continuousHierarchy_type3Funs :
    continuousHierarchy.type3Funs = Set.univ := by rfl

/-- The $\omega$-model induced by `continuousHierarchy` is `Set.univ`. -/
@[simp, grind =] theorem continuousHierarchy_omegaModel :
    continuousHierarchy.omegaModel = Set.univ :=
  HenkinHierarchy.omegaModel_eq_univ_of_seqs_eq_univ rfl

/-- Every subset $A \subseteq \mathbb{R}$ represented in `continuousHierarchy` is Euclidean open. -/
theorem isOpen_of_representsRealSet_continuousHierarchy {A : Set ℝ}
    (hA : continuousHierarchy.RepresentsRealSet A) : IsOpen A := by
  rcases hA with ⟨F, hFcont, hF⟩
  have hEq : A = F ⁻¹' Set.Ioi (0 : ℝ) := Set.ext fun x ↦ (hF x).2
  rw [hEq]
  exact isOpen_Ioi.preimage hFcont

/-- A subset $A \subseteq \mathbb{R}$ is represented in `continuousHierarchy` iff $A$ is Euclidean
open. -/
@[grind =] theorem representsRealSet_continuousHierarchy_iff {A : Set ℝ} :
    continuousHierarchy.RepresentsRealSet A ↔ IsOpen A := by
  refine ⟨isOpen_of_representsRealSet_continuousHierarchy, fun hA ↦ ?_⟩
  rcases Aᶜ.eq_empty_or_nonempty with hAc | hAc
  · rw [Set.compl_empty_iff.mp hAc]
    exact ⟨fun _ ↦ 1, continuous_const, fun _ ↦ ⟨zero_le_one, by simp⟩⟩
  · refine ⟨fun x ↦ Metric.infDist x Aᶜ, Metric.continuous_infDist_pt Aᶜ,
      fun x ↦ ⟨Metric.infDist_nonneg, ?_⟩⟩
    simpa using hA.isClosed_compl.notMem_iff_infDist_pos hAc

/-- No nonempty proper closed subset $C \subseteq \mathbb{R}$ is represented in
`continuousHierarchy`. -/
theorem not_representsRealSet_continuousHierarchy_of_isClosed {C : Set ℝ} (hCne : C.Nonempty)
    (hCuniv : C ≠ Set.univ) (hCcl : IsClosed C) :
    ¬ continuousHierarchy.RepresentsRealSet C := by
  intro hrep
  have hclop : IsClopen C := ⟨hCcl, isOpen_of_representsRealSet_continuousHierarchy hrep⟩
  rcases isClopen_iff.mp hclop with rfl | rfl
  · exact hCne.ne_empty rfl
  · exact hCuniv rfl

/-- For all $a \le b$ in $\mathbb{R}$, the closed interval $[a, b]$ is not represented in
`continuousHierarchy`. -/
theorem not_representsRealSet_continuousHierarchy_Icc {a b : ℝ} (hab : a ≤ b) :
    ¬ continuousHierarchy.RepresentsRealSet (Set.Icc a b) := by
  refine not_representsRealSet_continuousHierarchy_of_isClosed ⟨a, le_rfl, hab⟩ (fun huniv ↦ ?_)
    isClosed_Icc
  have hmem : b + 1 ∈ Set.Icc a b := by rw [huniv]; trivial
  linarith [hmem.2]

/-- The closed unit interval $[0, 1] \subseteq \mathbb{R}$ is not represented in
`continuousHierarchy`. -/
theorem not_representsRealSet_continuousHierarchy_Icc_zero_one :
    ¬ continuousHierarchy.RepresentsRealSet (Set.Icc (0 : ℝ) 1) :=
  not_representsRealSet_continuousHierarchy_Icc zero_le_one

/-- `continuousHierarchy` satisfies `HasConstClosure`. -/
theorem hasConstClosure_continuousHierarchy : continuousHierarchy.HasConstClosure :=
  ⟨fun _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- `continuousHierarchy` satisfies `HasSeqArithClosure`. -/
theorem hasSeqArithClosure_continuousHierarchy : continuousHierarchy.HasSeqArithClosure :=
  ⟨trivial, trivial, trivial,
    fun _ _ _ _ ↦ ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩⟩

/-- `continuousHierarchy` satisfies `HasBaireEvalClosure`. -/
theorem hasBaireEvalClosure_continuousHierarchy : continuousHierarchy.HasBaireEvalClosure :=
  ⟨fun k ↦ continuous_apply k, continuous_id, fun _ _ _ _ ↦ trivial⟩

/-- `continuousHierarchy` satisfies `HasRealRingClosure`. -/
theorem hasRealRingClosure_continuousHierarchy : continuousHierarchy.HasRealRingClosure :=
  ⟨fun _ ↦ trivial, fun _ _ _ _ ↦ ⟨trivial, trivial, trivial⟩⟩

/-- `continuousHierarchy` satisfies `HasRealSeqEvalClosure`. -/
theorem hasRealSeqEvalClosure_continuousHierarchy : continuousHierarchy.HasRealSeqEvalClosure :=
  ⟨fun _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

/-- `continuousHierarchy` satisfies `HasRealFunClosure`. -/
theorem hasRealFunClosure_continuousHierarchy : continuousHierarchy.HasRealFunClosure := by
  refine ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun a _ b _ ↦ ?_, fun c _ ↦ ?_⟩
  · exact continuous_const.max
      ((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id))
  · exact (continuous_id.sub continuous_const).abs

/-- `continuousHierarchy` satisfies `HasCantorBinaryClosure`. -/
theorem hasCantorBinaryClosure_continuousHierarchy :
    continuousHierarchy.HasCantorBinaryClosure :=
  ⟨fun _ _ ↦ ⟨trivial, trivial⟩, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- `continuousHierarchy` satisfies `HasPrimRecMuClosure`. -/
theorem hasPrimRecMuClosure_continuousHierarchy : continuousHierarchy.HasPrimRecMuClosure :=
  ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial,
    fun _ _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩

/-- `continuousHierarchy` ($\mathcal{M}_{\mathrm{cont}}$) models the base subsystem
$\mathsf{RCA}_0^\omega$. -/
theorem isRCA0Omega_continuousHierarchy : continuousHierarchy.IsRCA0Omega :=
  ⟨hasConstClosure_continuousHierarchy, hasSeqArithClosure_continuousHierarchy,
    hasBaireEvalClosure_continuousHierarchy, hasRealRingClosure_continuousHierarchy,
    hasRealSeqEvalClosure_continuousHierarchy, hasRealFunClosure_continuousHierarchy,
    hasCantorBinaryClosure_continuousHierarchy, hasPrimRecMuClosure_continuousHierarchy⟩

/-- `continuousHierarchy` models $\mathsf{WKL}_0$. -/
theorem modelsWKL0_continuousHierarchy : continuousHierarchy.ModelsWKL0 :=
  HenkinHierarchy.modelsWKL0_of_seqs_eq_univ rfl

/-- `continuousHierarchy` models $\mathsf{QF\text{-}AC}^{0, 1}$. -/
theorem modelsQFAC01_continuousHierarchy : continuousHierarchy.ModelsQFAC01 :=
  HenkinHierarchy.modelsQFAC01_of_seqs_eq_univ rfl

/-- `continuousHierarchy` models $\Sigma\text{-}\mathsf{IND}$. -/
theorem modelsSigmaInd_continuousHierarchy : continuousHierarchy.ModelsSigmaInd :=
  HenkinHierarchy.modelsSigmaInd_of_seqs_eq_univ rfl

/-- `continuousHierarchy` models $\mathsf{BOOT}$. -/
theorem modelsBOOT_continuousHierarchy : HenkinHierarchy.ModelsBOOT continuousHierarchy :=
  HenkinHierarchy.modelsBOOT_of_seqs_eq_univ rfl

/-- `continuousHierarchy` models $\mathsf{RANGE}$. -/
theorem modelsRANGE_continuousHierarchy : HenkinHierarchy.ModelsRANGE continuousHierarchy :=
  HenkinHierarchy.modelsRANGE_of_seqs_eq_univ rfl

/-- `continuousHierarchy` models $\mathsf{NIN}_{[0, 1]}$. -/
theorem modelsNIN_continuousHierarchy : HenkinHierarchy.ModelsNIN continuousHierarchy :=
  HenkinHierarchy.modelsNIN_of_reals_eq_univ rfl

/-- `continuousHierarchy` models $\mathsf{NBI}$. -/
theorem modelsNBI_continuousHierarchy : HenkinHierarchy.ModelsNBI continuousHierarchy :=
  HenkinHierarchy.modelsNBI_of_reals_eq_univ rfl

/-- `continuousHierarchy` models $\mathsf{cocode}_0$. -/
theorem modelsCocode0_continuousHierarchy : HenkinHierarchy.ModelsCocode0 continuousHierarchy :=
  HenkinHierarchy.modelsCocode0_of_realSeqs_eq_univ rfl

/-- `continuousHierarchy` models $\mathsf{cocode}_0^{\mathrm{cl}}$. -/
theorem modelsCocode0Closed_continuousHierarchy :
    HenkinHierarchy.ModelsCocode0Closed continuousHierarchy :=
  HenkinHierarchy.modelsCocode0Closed_of_realSeqs_eq_univ rfl

/-- `continuousHierarchy` models $\mathsf{range}_0^{\mathrm{inv}}$ (and hence
$\mathsf{range}_0$). -/
theorem modelsRange0_continuousHierarchy : HenkinHierarchy.ModelsRange0 continuousHierarchy :=
  HenkinHierarchy.modelsRange0_of_seqs_realSeqs_eq_univ rfl rfl

/-- `continuousHierarchy` models $\mathsf{range}_0^{\mathrm{cl, inv}}$ (and hence
$\mathsf{range}_0^{\mathrm{cl}}$). -/
theorem modelsRange0Closed_continuousHierarchy :
    HenkinHierarchy.ModelsRange0Closed continuousHierarchy :=
  HenkinHierarchy.modelsRange0Closed_of_seqs_realSeqs_eq_univ rfl rfl

/-- `continuousHierarchy` models $\mathsf{enum}$. -/
theorem modelsEnum_continuousHierarchy : HenkinHierarchy.ModelsEnum continuousHierarchy :=
  HenkinHierarchy.modelsEnum_of_realSeqs_eq_univ rfl

/-- `continuousHierarchy` refutes $(\exists^2)$ since no witness for `IsKleeneExists2` is continuous
on Baire space. -/
theorem not_modelsExists2_continuousHierarchy : ¬ continuousHierarchy.ModelsExists2 := by
  rintro ⟨E, hEcont, hE⟩
  exact hE.not_continuous hEcont

/-- `continuousHierarchy` refutes `HasArithClosure`. -/
theorem not_hasArithClosure_continuousHierarchy : ¬ continuousHierarchy.HasArithClosure :=
  fun h ↦ not_modelsExists2_continuousHierarchy h.2.1

/-- `continuousHierarchy` refutes $\mathsf{ACA}_0^\omega$. -/
theorem not_isACA0Omega_continuousHierarchy : ¬ continuousHierarchy.IsACA0Omega :=
  fun h ↦ not_hasArithClosure_continuousHierarchy h.2

/-- `continuousHierarchy` refutes $(\mathcal{S}^2)$ since no Suslin functional is continuous on
Baire space. -/
theorem not_modelsSuslin2_continuousHierarchy : ¬ continuousHierarchy.ModelsSuslin2 := by
  rintro ⟨S, hScont, hS⟩
  exact hS.not_continuous hScont

/-- `continuousHierarchy` refutes $\mathsf{Z}_2^\omega$. -/
theorem not_isZ2Omega_continuousHierarchy : ¬ continuousHierarchy.IsZ2Omega :=
  fun h ↦ not_isACA0Omega_continuousHierarchy h.1

/-- `continuousHierarchy` refutes $\mathsf{Z}_2^\Omega$. -/
theorem not_isZ2BigOmega_continuousHierarchy : ¬ continuousHierarchy.IsZ2BigOmega :=
  fun h ↦ not_isACA0Omega_continuousHierarchy h.isACA0Omega

/-- Complete topological continuous-functional separation:
`continuousHierarchy` ($\mathcal{M}_{\mathrm{cont}}$) represents only open real subsets (refuting
representation of every nonempty proper closed real subset), models $\mathsf{RCA}_0^\omega$,
$\mathsf{WKL}_0$, $\mathsf{QF\text{-}AC}^{0, 1}$, $\Sigma\text{-}\mathsf{IND}$, $\mathsf{BOOT}$,
$\mathsf{RANGE}$, $\mathsf{NIN}_{[0, 1]}$, $\mathsf{NBI}$, $\mathsf{cocode}_0$,
$\mathsf{cocode}_0^{\mathrm{cl}}$, $\mathsf{range}_0^{\mathrm{inv}}$,
$\mathsf{range}_0^{\mathrm{cl, inv}}$, and $\mathsf{enum}$, and refutes $(\exists^2)$,
arithmetical closure, $\mathsf{ACA}_0^\omega$, $(\mathcal{S}^2)$, $\mathsf{Z}_2^\omega$, and
$\mathsf{Z}_2^\Omega$. -/
theorem continuousHierarchy_separation :
    (∀ A : Set ℝ, continuousHierarchy.RepresentsRealSet A → IsOpen A) ∧
      (∀ C : Set ℝ, C.Nonempty → C ≠ Set.univ → IsClosed C →
        ¬ continuousHierarchy.RepresentsRealSet C) ∧
      continuousHierarchy.IsRCA0Omega ∧ continuousHierarchy.ModelsWKL0 ∧
      continuousHierarchy.ModelsQFAC01 ∧ continuousHierarchy.ModelsSigmaInd ∧
      HenkinHierarchy.ModelsBOOT continuousHierarchy ∧
      HenkinHierarchy.ModelsRANGE continuousHierarchy ∧
      HenkinHierarchy.ModelsNIN continuousHierarchy ∧
      HenkinHierarchy.ModelsNBI continuousHierarchy ∧
      HenkinHierarchy.ModelsCocode0 continuousHierarchy ∧
      HenkinHierarchy.ModelsCocode0Closed continuousHierarchy ∧
      HenkinHierarchy.ModelsRange0 continuousHierarchy ∧
      HenkinHierarchy.ModelsRange0Closed continuousHierarchy ∧
      HenkinHierarchy.ModelsEnum continuousHierarchy ∧
      ¬ continuousHierarchy.ModelsExists2 ∧ ¬ continuousHierarchy.HasArithClosure ∧
      ¬ continuousHierarchy.IsACA0Omega ∧ ¬ continuousHierarchy.ModelsSuslin2 ∧
      ¬ continuousHierarchy.IsZ2Omega ∧ ¬ continuousHierarchy.IsZ2BigOmega :=
  ⟨fun _ ↦ isOpen_of_representsRealSet_continuousHierarchy,
    fun _ ↦ not_representsRealSet_continuousHierarchy_of_isClosed,
    isRCA0Omega_continuousHierarchy, modelsWKL0_continuousHierarchy,
    modelsQFAC01_continuousHierarchy, modelsSigmaInd_continuousHierarchy,
    modelsBOOT_continuousHierarchy, modelsRANGE_continuousHierarchy,
    modelsNIN_continuousHierarchy, modelsNBI_continuousHierarchy,
    modelsCocode0_continuousHierarchy, modelsCocode0Closed_continuousHierarchy,
    modelsRange0_continuousHierarchy, modelsRange0Closed_continuousHierarchy,
    modelsEnum_continuousHierarchy, not_modelsExists2_continuousHierarchy,
    not_hasArithClosure_continuousHierarchy, not_isACA0Omega_continuousHierarchy,
    not_modelsSuslin2_continuousHierarchy, not_isZ2Omega_continuousHierarchy,
    not_isZ2BigOmega_continuousHierarchy⟩

/-- Packaged separation: there exists a Henkin type hierarchy modeling
$\mathsf{RCA}_0^\omega + \mathsf{WKL}_0$ while refuting $(\exists^2)$. -/
theorem exists_isRCA0Omega_modelsWKL0_not_modelsExists2 :
    ∃ M : HenkinHierarchy, M.IsRCA0Omega ∧ M.ModelsWKL0 ∧ ¬ M.ModelsExists2 :=
  ⟨continuousHierarchy, isRCA0Omega_continuousHierarchy, modelsWKL0_continuousHierarchy,
    not_modelsExists2_continuousHierarchy⟩

/-- `continuousHierarchy` strictly dominates `⊥`. -/
theorem bot_lt_continuousHierarchy : (⊥ : HenkinHierarchy) < continuousHierarchy :=
  lt_of_le_of_ne bot_le fun h ↦ HenkinHierarchy.not_isRCA0Omega_bot
    (h.symm ▸ isRCA0Omega_continuousHierarchy)

/-- `continuousHierarchy` is strictly below `⊤`. -/
theorem continuousHierarchy_lt_top : continuousHierarchy < (⊤ : HenkinHierarchy) :=
  lt_of_le_of_ne le_top fun h ↦ not_isZ2BigOmega_continuousHierarchy
    (h.symm ▸ HenkinHierarchy.isZ2BigOmega_top)

end ContinuousFunctionalHierarchy

/-! ### Rational Coding, Enumeration, and Binary-Expansion Trees -/

section RationalSeparationHierarchy

/-- Gödel real-to-natural code $\varepsilon_{\mathbb{Q}} : \mathbb{R} \to \mathbb{N}$, sending
$(q : \mathbb{R})$ to `Encodable.encode q + 1` and irrationals to $0$. -/
noncomputable def ratCodeReal (x : ℝ) : ℕ := by
  classical
  exact if h : ∃ q : ℚ, (q : ℝ) = x then Encodable.encode (Classical.choose h) + 1 else 0

/-- Definitional unfolding of `ratCodeReal`. -/
theorem ratCodeReal_def (x : ℝ) :
    ratCodeReal x =
      @dite ℕ (∃ q : ℚ, (q : ℝ) = x) (Classical.propDecidable _)
        (fun h ↦ Encodable.encode (Classical.choose h) + 1) (fun _ ↦ 0) := by rfl

/-- Value of `ratCodeReal` on a rational cast `(q : ℝ)`. -/
@[simp, grind =] theorem ratCodeReal_ratCast (q : ℚ) :
    ratCodeReal (q : ℝ) = Encodable.encode q + 1 := by
  have hex : ∃ r : ℚ, (r : ℝ) = (q : ℝ) := ⟨q, rfl⟩
  rw [ratCodeReal_def, dite_eq_left hex]
  have hq : Classical.choose hex = q := Rat.cast_injective (Classical.choose_spec hex)
  rw [hq]

/-- `ratCodeReal` vanishes on irrational real numbers. -/
@[simp, grind =] theorem ratCodeReal_of_notMem_range {x : ℝ}
    (hx : x ∉ Set.range ((↑) : ℚ → ℝ)) : ratCodeReal x = 0 := by
  have hne : ¬ ∃ q : ℚ, (q : ℝ) = x := hx
  rw [ratCodeReal_def, dite_eq_right hne]

/-- `ratCodeReal x` is strictly positive if and only if $x$ is rational. -/
theorem ratCodeReal_pos_iff_mem_range {x : ℝ} :
    0 < ratCodeReal x ↔ x ∈ Set.range ((↑) : ℚ → ℝ) := by
  by_cases hx : x ∈ Set.range ((↑) : ℚ → ℝ)
  · rcases hx with ⟨q, rfl⟩
    simp
  · simp [hx]

/-- `ratCodeReal` is injective on the rational reals $\mathrm{range}((↑) : \mathbb{Q} \to
\mathbb{R})$. -/
theorem injOn_ratCodeReal_range : Set.InjOn ratCodeReal (Set.range ((↑) : ℚ → ℝ)) := by
  rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ h
  rw [ratCodeReal_ratCast, ratCodeReal_ratCast, add_left_inj, Encodable.encode_inj] at h
  rw [h]

/-- `ratCodeReal` is injective on $[0, 1] \cap \mathrm{range}((↑) : \mathbb{Q} \to \mathbb{R})$. -/
theorem injOn_ratCodeReal_Icc_inter_range :
    Set.InjOn ratCodeReal (Set.Icc (0 : ℝ) 1 ∩ Set.range ((↑) : ℚ → ℝ)) :=
  injOn_ratCodeReal_range.mono Set.inter_subset_right

/-- Enumeration `ratEnumSeq : ℕ → ℝ` of all rational real numbers via `Encodable.decode (α := ℚ)`,
defaulting to $0$. -/
noncomputable def ratEnumSeq (n : ℕ) : ℝ :=
  match Encodable.decode (α := ℚ) n with
  | some q => (q : ℝ)
  | none => 0

/-- Definitional unfolding of `ratEnumSeq`. -/
theorem ratEnumSeq_def (n : ℕ) :
    ratEnumSeq n =
      match Encodable.decode (α := ℚ) n with
      | some q => (q : ℝ)
      | none => 0 := by rfl

/-- Evaluating `ratEnumSeq` at `Encodable.encode q` recovers `(q : ℝ)`. -/
@[simp, grind =] theorem ratEnumSeq_encode (q : ℚ) :
    ratEnumSeq (Encodable.encode q) = (q : ℝ) := by
  rw [ratEnumSeq_def, Encodable.encodek]

/-- Every value `ratEnumSeq n` is a rational real number. -/
theorem ratEnumSeq_mem_range (n : ℕ) : ratEnumSeq n ∈ Set.range ((↑) : ℚ → ℝ) := by
  rw [ratEnumSeq_def]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨0, Rat.cast_zero⟩

/-- `ratEnumSeq` hits every rational real number. -/
theorem exists_ratEnumSeq_eq_of_mem_range {x : ℝ} (hx : x ∈ Set.range ((↑) : ℚ → ℝ)) :
    ∃ n : ℕ, ratEnumSeq n = x := by
  rcases hx with ⟨q, rfl⟩
  exact ⟨Encodable.encode q, ratEnumSeq_encode q⟩

/-- Binary-expansion prefix tree $T_x : \mathbb{N} \to \mathbb{N}$ of $x \in \mathbb{R}$, sending a
sequence code $s$ to $1$ iff `decodeSeq s` equals the length-$|\mathrm{dec}(s)|$ prefix of
$\eta(\beta(x))$. -/
noncomputable def binaryExpansionTree (x : ℝ) (s : ℕ) : ℕ :=
  if decodeSeq s = List.ofFn
      (fun i : Fin (decodeSeq s).length ↦ cantorToSeq (MeasureTheory.realToCantor x) i) then 1
  else 0

/-- Definitional unfolding of `binaryExpansionTree`. -/
theorem binaryExpansionTree_def (x : ℝ) (s : ℕ) :
    binaryExpansionTree x s =
      if decodeSeq s = List.ofFn
          (fun i : Fin (decodeSeq s).length ↦ cantorToSeq (MeasureTheory.realToCantor x) i) then 1
      else 0 := by rfl

/-- A coded sequence $\sigma$ belongs to `binaryExpansionTree x` iff it is a prefix of the binary
expansion of $x$. -/
@[simp, grind =] theorem binaryExpansionTree_encodeSeq_eq_one_iff (x : ℝ) (σ : List ℕ) :
    binaryExpansionTree x (encodeSeq σ) = 1 ↔
      σ = List.ofFn (fun i : Fin σ.length ↦ cantorToSeq (MeasureTheory.realToCantor x) i) := by
  rw [binaryExpansionTree_def, decodeSeq_encodeSeq]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨False.elim, fun hσ ↦ absurd hσ h⟩

/-- Every prefix of `cantorToSeq (MeasureTheory.realToCantor x)` lies in `binaryExpansionTree x`. -/
@[simp, grind =] theorem binaryExpansionTree_encodeNatPrefix (x : ℝ) (n : ℕ) :
    binaryExpansionTree x
      (encodeNatPrefix (cantorToSeq (MeasureTheory.realToCantor x)) n) = 1 := by
  rw [← encodeSeq_ofFn_eq_encodeNatPrefix, binaryExpansionTree_encodeSeq_eq_one_iff]
  exact List.ext_getElem (by simp) fun i _ _ ↦ by simp

/-- For every $x \in \mathbb{R}$, `binaryExpansionTree x` codes a binary tree. -/
theorem isCodedBinaryTree_binaryExpansionTree (x : ℝ) :
    IsCodedBinaryTree (binaryExpansionTree x) := by
  intro σ hσ
  rw [binaryExpansionTree_encodeSeq_eq_one_iff] at hσ
  refine ⟨fun a ha ↦ ?_, fun τ ⟨w, hw⟩ ↦ ?_⟩
  · rw [hσ] at ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact cantorToSeq_le_one (MeasureTheory.realToCantor x) i
  · rw [binaryExpansionTree_encodeSeq_eq_one_iff]
    have hlen : τ.length ≤ σ.length := by rw [← hw]; simp
    have htake : σ.take τ.length = τ := by rw [← hw, List.take_left]
    have h1 := List.take_ofFn_of_le (cantorToSeq (MeasureTheory.realToCantor x)) hlen
    rwa [← hσ, htake] at h1

/-- For every $x \in \mathbb{R}$, `binaryExpansionTree x` is an infinite coded tree. -/
theorem isInfiniteCodedTree_binaryExpansionTree (x : ℝ) :
    IsInfiniteCodedTree (binaryExpansionTree x) := by
  intro n
  refine ⟨List.ofFn (fun i : Fin n ↦ cantorToSeq (MeasureTheory.realToCantor x) i),
    List.length_ofFn, ?_⟩
  rw [encodeSeq_ofFn_eq_encodeNatPrefix]
  exact binaryExpansionTree_encodeNatPrefix x n

/-- `cantorToSeq (MeasureTheory.realToCantor x)` is the unique infinite binary branch of
`binaryExpansionTree x`. -/
@[grind =] theorem isBinaryBranch_binaryExpansionTree_iff {x : ℝ} {f : ℕ → ℕ} :
    IsBinaryBranch (binaryExpansionTree x) f ↔
      f = cantorToSeq (MeasureTheory.realToCantor x) := by
  constructor
  · rintro ⟨_, hbr⟩
    ext n
    have hn1 := hbr (n + 1)
    rw [← encodeSeq_ofFn_eq_encodeNatPrefix, binaryExpansionTree_encodeSeq_eq_one_iff] at hn1
    have hnlt1 : n < (List.ofFn fun i : Fin (n + 1) ↦ f i).length := by simp
    have hnlt2 : n < (List.ofFn fun i :
        Fin (List.ofFn fun i : Fin (n + 1) ↦ f i).length ↦
        cantorToSeq (MeasureTheory.realToCantor x) i).length := by simp
    have hget := congrArg (fun l : List ℕ ↦ l[n]?) hn1
    rw [List.getElem?_eq_getElem hnlt1, List.getElem_ofFn,
      List.getElem?_eq_getElem hnlt2, List.getElem_ofFn] at hget
    exact Option.some.inj hget
  · rintro rfl
    exact ⟨cantorToSeq_le_one (MeasureTheory.realToCantor x),
      binaryExpansionTree_encodeNatPrefix x⟩

/-! ### Cauchy-Incomplete Rational Henkin Hierarchy -/

/-- The Cauchy-incomplete rational Henkin hierarchy $\mathcal{M}_{\mathbb{Q}}$, with rational real
and real-sequence carriers, sequence carrier admitting $\{0, 1\}$-sequences only when they either
evaluate via `MeasureTheory.binaryCantorToReal ∘ seqToCantor` to a rational real or code a binary
tree, and full higher-type functional carriers. -/
def rationalHierarchy : HenkinHierarchy where
  seqs := {f : ℕ → ℕ | (∀ n : ℕ, f n ≤ 1) →
    MeasureTheory.binaryCantorToReal (seqToCantor f) ∈ Set.range ((↑) : ℚ → ℝ) ∨
      IsCodedBinaryTree f}
  reals := Set.range ((↑) : ℚ → ℝ)
  realSeqs := {u : ℕ → ℝ | ∀ n : ℕ, u n ∈ Set.range ((↑) : ℚ → ℝ)}
  realFuns := Set.univ
  baireFuns1 := Set.univ
  baireFuns2 := Set.univ
  type3Funs := Set.univ

/-- Definitional unfolding of `rationalHierarchy`. -/
theorem rationalHierarchy_def :
    rationalHierarchy =
      ⟨{f : ℕ → ℕ | (∀ n : ℕ, f n ≤ 1) →
          MeasureTheory.binaryCantorToReal (seqToCantor f) ∈ Set.range ((↑) : ℚ → ℝ) ∨
            IsCodedBinaryTree f},
        Set.range ((↑) : ℚ → ℝ),
        {u : ℕ → ℝ | ∀ n : ℕ, u n ∈ Set.range ((↑) : ℚ → ℝ)},
        Set.univ, Set.univ, Set.univ, Set.univ⟩ := by rfl

/-- Sequence carrier of `rationalHierarchy`. -/
@[simp, grind =] theorem rationalHierarchy_seqs :
    rationalHierarchy.seqs =
      {f : ℕ → ℕ | (∀ n : ℕ, f n ≤ 1) →
        MeasureTheory.binaryCantorToReal (seqToCantor f) ∈ Set.range ((↑) : ℚ → ℝ) ∨
          IsCodedBinaryTree f} := by rfl

/-- Real-number carrier of `rationalHierarchy`. -/
@[simp, grind =] theorem rationalHierarchy_reals :
    rationalHierarchy.reals = Set.range ((↑) : ℚ → ℝ) := by rfl

/-- Real-sequence carrier of `rationalHierarchy`. -/
@[simp, grind =] theorem rationalHierarchy_realSeqs :
    rationalHierarchy.realSeqs = {u : ℕ → ℝ | ∀ n : ℕ, u n ∈ Set.range ((↑) : ℚ → ℝ)} := by rfl

/-- Real-function carrier of `rationalHierarchy`. -/
@[simp, grind =] theorem rationalHierarchy_realFuns :
    rationalHierarchy.realFuns = Set.univ := by rfl

/-- Unary Baire-functional carrier of `rationalHierarchy`. -/
@[simp, grind =] theorem rationalHierarchy_baireFuns1 :
    rationalHierarchy.baireFuns1 = Set.univ := by rfl

/-- Binary Baire-functional carrier of `rationalHierarchy`. -/
@[simp, grind =] theorem rationalHierarchy_baireFuns2 :
    rationalHierarchy.baireFuns2 = Set.univ := by rfl

/-- Type-$3$ functional carrier of `rationalHierarchy`. -/
@[simp, grind =] theorem rationalHierarchy_type3Funs :
    rationalHierarchy.type3Funs = Set.univ := by rfl

/-- `rationalHierarchy` satisfies `HasConstClosure`. -/
theorem hasConstClosure_rationalHierarchy : rationalHierarchy.HasConstClosure := by
  refine ⟨fun c ↦ ?_, fun r hr _ ↦ hr⟩
  simp only [rationalHierarchy_seqs, Set.mem_ofPred_eq]
  intro hc
  have hc1 : c ≤ 1 := hc 0
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · refine Or.inl ⟨1, ?_⟩
    have htrue : seqToCantor (fun _ : ℕ ↦ 0) = fun _ ↦ true := by ext n; simp [seqToCantor_apply]
    rw [htrue, MeasureTheory.binaryCantorToReal_const_true, Rat.cast_one]
  · refine Or.inl ⟨0, ?_⟩
    have hfalse : seqToCantor (fun _ : ℕ ↦ 1) = fun _ ↦ false := by ext n; simp [seqToCantor_apply]
    rw [hfalse, MeasureTheory.binaryCantorToReal_const_false, Rat.cast_zero]

/-- `rationalHierarchy` satisfies `HasRealRingClosure`. -/
theorem hasRealRingClosure_rationalHierarchy : rationalHierarchy.HasRealRingClosure := by
  refine ⟨fun q ↦ ⟨q, rfl⟩, ?_⟩
  rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩
  exact ⟨⟨q₁ + q₂, by push_cast; rfl⟩, ⟨q₁ - q₂, by push_cast; rfl⟩,
    ⟨q₁ * q₂, by push_cast; rfl⟩⟩

/-- `rationalHierarchy` satisfies `HasRealSeqEvalClosure`. -/
theorem hasRealSeqEvalClosure_rationalHierarchy : rationalHierarchy.HasRealSeqEvalClosure :=
  ⟨fun _ hu n ↦ hu n, fun _ hu i _ n ↦ hu (i n)⟩

/-- The second-order $\omega$-model projection of `rationalHierarchy` is all of
$\mathcal{P}(\mathbb{N})$. -/
@[simp, grind =] theorem rationalHierarchy_omegaModel :
    rationalHierarchy.omegaModel = Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun X ↦ ?_
  by_cases hX : X = Set.univ
  · subst hX
    exact ⟨fun _ ↦ 1, hasConstClosure_rationalHierarchy.1 1, fun _ ↦ by simp⟩
  · obtain ⟨n₀, hn₀⟩ := Set.nonempty_compl.mpr hX
    refine ⟨fun n ↦ if n ∈ X then 1 else 2, fun hle ↦ ?_, fun n ↦ ?_⟩
    · have hn₀_le : (if n₀ ∈ X then 1 else 2) ≤ 1 := hle n₀
      rw [Set.mem_compl_iff] at hn₀
      simp [hn₀] at hn₀_le
    · by_cases hn : n ∈ X <;> simp [hn]

/-- `rationalHierarchy` models $(\exists^2)$ since `rationalHierarchy.baireFuns1 = Set.univ`. -/
theorem modelsExists2_rationalHierarchy : rationalHierarchy.ModelsExists2 :=
  ⟨kleeneExists2, trivial, isKleeneExists2_kleeneExists2⟩

/-- `rationalHierarchy` models $(\mathcal{S}^2)$ since `rationalHierarchy.baireFuns1 = Set.univ`. -/
theorem modelsSuslin2_rationalHierarchy : rationalHierarchy.ModelsSuslin2 :=
  ⟨suslinFunctional, trivial, isSuslinFunctional_suslinFunctional⟩

/-- $\sqrt{2} / 2 \in (0, 1)$. -/
theorem sqrt_two_div_two_mem_Ioo : Real.sqrt 2 / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hlt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' zero_lt_two).mpr (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- $\sqrt{2} / 2$ is irrational (`∉ Set.range ((↑) : ℚ → ℝ)`). -/
theorem sqrt_two_div_two_notMem_ratCast_range :
    Real.sqrt 2 / 2 ∉ Set.range ((↑) : ℚ → ℝ) := by
  rintro ⟨q, hq⟩
  refine irrational_sqrt_two ⟨2 * q, ?_⟩
  push_cast
  linarith

private theorem cantorToSeq_realToCantor_sqrt_two_div_two_zero :
    cantorToSeq (MeasureTheory.realToCantor (Real.sqrt 2 / 2)) 0 = 0 := by
  have hIoo := sqrt_two_div_two_mem_Ioo
  rw [cantorToSeq_apply, MeasureTheory.realToCantor_of_mem_Ico hIoo.1.le hIoo.2 0]
  have hmul : (2 : ℝ) ^ (0 + 1) * (Real.sqrt 2 / 2) = Real.sqrt 2 := by ring
  rw [hmul]
  have h1le : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hlt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' zero_lt_two).mpr (by norm_num)
  have hfl : ⌊Real.sqrt 2⌋₊ = 1 :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨by norm_num [h1le], by norm_num [hlt2]⟩
  simp [hfl]

private theorem exists_cantorToSeq_realToCantor_sqrt_two_div_two_eq_one :
    ∃ n₀ : ℕ, cantorToSeq (MeasureTheory.realToCantor (Real.sqrt 2 / 2)) n₀ = 1 := by
  have hIoo := sqrt_two_div_two_mem_Ioo
  obtain ⟨n₀, hn₀⟩ := exists_realToCantor_eq_false_of_lt_one hIoo.1.le hIoo.2
  exact ⟨n₀, by simp [cantorToSeq_apply, hn₀]⟩

private theorem not_isCodedBinaryTree_cantorToSeq_sqrt_two_div_two :
    ¬ IsCodedBinaryTree (cantorToSeq (MeasureTheory.realToCantor (Real.sqrt 2 / 2))) := by
  intro hT
  let f := cantorToSeq (MeasureTheory.realToCantor (Real.sqrt 2 / 2))
  have hf0 : f 0 = 0 := cantorToSeq_realToCantor_sqrt_two_div_two_zero
  obtain ⟨n₀, hfn₀⟩ := exists_cantorToSeq_realToCantor_sqrt_two_div_two_eq_one
  have hn₀_enc : f (encodeSeq (decodeSeq n₀)) = 1 := by rwa [encodeSeq_decodeSeq]
  have hnil : f (encodeSeq []) = 1 := (hT (decodeSeq n₀) hn₀_enc).2 [] List.nil_prefix
  rw [encodeSeq_nil, hf0] at hnil
  exact Nat.zero_ne_one hnil

/-- The binary expansion sequence of $\sqrt{2} / 2$ does not belong to
`rationalHierarchy.seqs`. -/
theorem not_mem_seqs_cantorToSeq_sqrt_two_div_two :
    cantorToSeq (MeasureTheory.realToCantor (Real.sqrt 2 / 2)) ∉ rationalHierarchy.seqs := by
  intro hf_mem
  rcases hf_mem (cantorToSeq_le_one (MeasureTheory.realToCantor (Real.sqrt 2 / 2))) with
    hrat | htree
  · have hIcc : Real.sqrt 2 / 2 ∈ Set.Icc (0 : ℝ) 1 :=
      Set.Ioo_subset_Icc_self sqrt_two_div_two_mem_Ioo
    rw [seqToCantor_cantorToSeq, MeasureTheory.binaryCantorToReal_realToCantor hIcc] at hrat
    exact sqrt_two_div_two_notMem_ratCast_range hrat
  · exact not_isCodedBinaryTree_cantorToSeq_sqrt_two_div_two htree

/-- `rationalHierarchy` ($\mathcal{M}_{\mathbb{Q}}$) refutes `HasArithClosure` (via failure of
total `unbddMin` closure on `rationalHierarchy.seqs`, despite having full `omegaModel` and modeling
`ModelsExists2`). -/
theorem not_hasArithClosure_rationalHierarchy : ¬ rationalHierarchy.HasArithClosure := by
  intro hArith
  let f := cantorToSeq (MeasureTheory.realToCantor (Real.sqrt 2 / 2))
  let h : ℕ → ℕ := fun p ↦ if p.unpair.2 = f p.unpair.1 then 0 else 2
  have hh_mem : h ∈ rationalHierarchy.seqs := by
    intro hle
    have h01 : h (Nat.pair 0 1) ≤ 1 := hle (Nat.pair 0 1)
    have hf0 : f 0 = 0 := cantorToSeq_realToCantor_sqrt_two_div_two_zero
    simp [h, hf0] at h01
  have htot : ∀ n : ℕ, ∃ m : ℕ, h (Nat.pair n m) = 0 := fun n ↦
    ⟨f n, by simp [h]⟩
  have hmu_mem := hArith.2.2 h hh_mem htot
  have hmu_eq : unbddMin h = f := by
    ext n
    have h0 : h (Nat.pair n (unbddMin h n)) = 0 := unbddMin_spec (htot n)
    simp only [h, Nat.unpair_pair] at h0
    split_ifs at h0 with heq
    exact heq
  rw [hmu_eq] at hmu_mem
  exact not_mem_seqs_cantorToSeq_sqrt_two_div_two hmu_mem

/-- `rationalHierarchy` ($\mathcal{M}_{\mathbb{Q}}$) refutes `HasCantorBinaryClosure`. -/
theorem not_hasCantorBinaryClosure_rationalHierarchy :
    ¬ rationalHierarchy.HasCantorBinaryClosure := by
  intro hC
  let ξ := Real.sqrt 2 / 2
  let f := cantorToSeq (MeasureTheory.realToCantor ξ)
  let g : ℕ → ℕ := fun n ↦ 2 * f n
  obtain ⟨n₀, hfn₀⟩ := exists_cantorToSeq_realToCantor_sqrt_two_div_two_eq_one
  have hg_mem : g ∈ rationalHierarchy.seqs := by
    simp only [rationalHierarchy_seqs, Set.mem_ofPred_eq]
    intro hle
    have hgn₀ : g n₀ ≤ 1 := hle n₀
    dsimp only [g, f, ξ] at hgn₀
    rw [hfn₀] at hgn₀
    omega
  have hseq_eq : seqToCantor g = MeasureTheory.realToCantor ξ := by
    ext n
    rw [← seqToCantor_cantorToSeq (MeasureTheory.realToCantor ξ)]
    simp [seqToCantor_apply, g, f]
  have hmem := (hC.1 g hg_mem).1
  have hIcc : ξ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self sqrt_two_div_two_mem_Ioo
  rw [hseq_eq, MeasureTheory.binaryCantorToReal_realToCantor hIcc, rationalHierarchy_reals] at hmem
  exact sqrt_two_div_two_notMem_ratCast_range hmem

/-- `rationalHierarchy` refutes $\mathsf{RCA}_0^\omega$. -/
theorem not_isRCA0Omega_rationalHierarchy : ¬ rationalHierarchy.IsRCA0Omega :=
  fun h ↦ not_hasCantorBinaryClosure_rationalHierarchy h.hasCantorBinaryClosure

/-- `rationalHierarchy` refutes $\mathsf{ACA}_0^\omega$. -/
theorem not_isACA0Omega_rationalHierarchy : ¬ rationalHierarchy.IsACA0Omega :=
  fun h ↦ not_isRCA0Omega_rationalHierarchy h.1

/-- `rationalHierarchy` refutes $\mathsf{Z}_2^\omega$. -/
theorem not_isZ2Omega_rationalHierarchy : ¬ rationalHierarchy.IsZ2Omega :=
  fun h ↦ not_isACA0Omega_rationalHierarchy h.1

/-- `rationalHierarchy` refutes $\mathsf{Z}_2^\Omega$. -/
theorem not_isZ2BigOmega_rationalHierarchy : ¬ rationalHierarchy.IsZ2BigOmega :=
  fun h ↦ not_isRCA0Omega_rationalHierarchy h.1

/-- `rationalHierarchy` refutes $\mathsf{WKL}_0$, witnessed by
`binaryExpansionTree (Real.sqrt 2 / 2)`. -/
theorem not_modelsWKL0_rationalHierarchy : ¬ rationalHierarchy.ModelsWKL0 := by
  intro hWKL
  let ξ := Real.sqrt 2 / 2
  have hT_mem : binaryExpansionTree ξ ∈ rationalHierarchy.seqs :=
    fun _ ↦ Or.inr (isCodedBinaryTree_binaryExpansionTree ξ)
  obtain ⟨f, hf_mem, hbr⟩ := hWKL (binaryExpansionTree ξ) hT_mem
    (isCodedBinaryTree_binaryExpansionTree ξ) (isInfiniteCodedTree_binaryExpansionTree ξ)
  rw [isBinaryBranch_binaryExpansionTree_iff] at hbr
  subst hbr
  exact not_mem_seqs_cantorToSeq_sqrt_two_div_two hf_mem

/-- `ratCodeReal` witnesses an injection of $[0, 1] \cap \mathcal{R}_{\mathcal{M}_{\mathbb{Q}}}$
into $\mathbb{N}$ whose real postcomposition lies in `rationalHierarchy.realFuns` (refuting
$\mathsf{NIN}_{[0, 1]}$ on $\mathcal{M}_{\mathbb{Q}}$). -/
theorem exists_realFuns_injOn_Icc_rationalHierarchy :
    ∃ Y : ℝ → ℕ, (fun x : ℝ ↦ (Y x : ℝ)) ∈ rationalHierarchy.realFuns ∧
      Set.InjOn Y (Set.Icc (0 : ℝ) 1 ∩ rationalHierarchy.reals) :=
  ⟨ratCodeReal, trivial, injOn_ratCodeReal_Icc_inter_range⟩

/-- `ratEnumSeq` belongs to `rationalHierarchy.realSeqs` and enumerates
$[0, 1] \cap \mathcal{R}_{\mathcal{M}_{\mathbb{Q}}}$ (refuting $\mathsf{NBI}$ on
$\mathcal{M}_{\mathbb{Q}}$). -/
theorem exists_realSeqs_surjOn_Icc_rationalHierarchy :
    ∃ x ∈ rationalHierarchy.realSeqs,
      ∀ y ∈ Set.Icc (0 : ℝ) 1 ∩ rationalHierarchy.reals, ∃ n : ℕ, x n = y :=
  ⟨ratEnumSeq, ratEnumSeq_mem_range, fun _ hy ↦ exists_ratEnumSeq_eq_of_mem_range hy.2⟩

/-- `rationalHierarchy` ($\mathcal{M}_{\mathbb{Q}}$) refutes $\mathsf{NIN}_{[0, 1]}$. -/
theorem not_modelsNIN_rationalHierarchy : ¬ HenkinHierarchy.ModelsNIN rationalHierarchy :=
  fun hNIN ↦ HenkinHierarchy.modelsNIN_iff.mp hNIN exists_realFuns_injOn_Icc_rationalHierarchy

/-- `rationalHierarchy` ($\mathcal{M}_{\mathbb{Q}}$) refutes $\mathsf{NBI}$. -/
theorem not_modelsNBI_rationalHierarchy : ¬ HenkinHierarchy.ModelsNBI rationalHierarchy := by
  intro hNBI
  rw [HenkinHierarchy.modelsNBI_iff] at hNBI
  obtain ⟨x, hx, hsurj⟩ := exists_realSeqs_surjOn_Icc_rationalHierarchy
  obtain ⟨y, hy, hne⟩ := hNBI x hx
  obtain ⟨n, rfl⟩ := hsurj y hy
  exact hne n rfl

/-- Complete rational Cauchy-incompleteness separation:
`rationalHierarchy` ($\mathcal{M}_{\mathbb{Q}}$) satisfies constant-sequence, real-ring, and
real-sequence evaluation closures, while refuting Cantor binary-expansion closure,
$\mathsf{RCA}_0^\omega$, $\mathsf{WKL}_0$, $\mathsf{NIN}_{[0, 1]}$, $\mathsf{NBI}$,
$\mathsf{ACA}_0^\omega$, $\mathsf{Z}_2^\omega$, and $\mathsf{Z}_2^\Omega$. -/
theorem rationalHierarchy_separation :
    rationalHierarchy.HasConstClosure ∧ rationalHierarchy.HasRealRingClosure ∧
      rationalHierarchy.HasRealSeqEvalClosure ∧ ¬ rationalHierarchy.HasCantorBinaryClosure ∧
      ¬ rationalHierarchy.IsRCA0Omega ∧ ¬ rationalHierarchy.ModelsWKL0 ∧
      ¬ HenkinHierarchy.ModelsNIN rationalHierarchy ∧
      ¬ HenkinHierarchy.ModelsNBI rationalHierarchy ∧
      ¬ rationalHierarchy.IsACA0Omega ∧ ¬ rationalHierarchy.IsZ2Omega ∧
      ¬ rationalHierarchy.IsZ2BigOmega :=
  ⟨hasConstClosure_rationalHierarchy, hasRealRingClosure_rationalHierarchy,
    hasRealSeqEvalClosure_rationalHierarchy, not_hasCantorBinaryClosure_rationalHierarchy,
    not_isRCA0Omega_rationalHierarchy, not_modelsWKL0_rationalHierarchy,
    not_modelsNIN_rationalHierarchy, not_modelsNBI_rationalHierarchy,
    not_isACA0Omega_rationalHierarchy, not_isZ2Omega_rationalHierarchy,
    not_isZ2BigOmega_rationalHierarchy⟩

/-- `rationalHierarchy` strictly dominates `⊥`. -/
theorem bot_lt_rationalHierarchy : (⊥ : HenkinHierarchy) < rationalHierarchy :=
  lt_of_le_of_ne bot_le fun h ↦ by
    have h0 : (0 : ℝ) ∈ (⊥ : HenkinHierarchy).reals := h.symm ▸ ⟨0, Rat.cast_zero⟩
    exact h0

/-- `rationalHierarchy` is strictly below `⊤`. -/
theorem rationalHierarchy_lt_top : rationalHierarchy < (⊤ : HenkinHierarchy) :=
  lt_of_le_of_ne le_top fun h ↦ not_isZ2BigOmega_rationalHierarchy
    (h.symm ▸ HenkinHierarchy.isZ2BigOmega_top)

/-- `continuousHierarchy` and `rationalHierarchy` are distinct Henkin hierarchies. -/
theorem continuousHierarchy_ne_rationalHierarchy : continuousHierarchy ≠ rationalHierarchy :=
  fun h ↦ not_isRCA0Omega_rationalHierarchy (h ▸ isRCA0Omega_continuousHierarchy)

end RationalSeparationHierarchy

end PaperLib.Logic.ReverseMathematics
