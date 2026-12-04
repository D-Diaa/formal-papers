/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Semantics.Interpolation.Lyndon.Positivity
public import TauCeti.ModelTheory.RelationalConfiguration.Isomorphism
public import TauCeti.ModelTheory.RelationalConfiguration.ModelsOf

import PaperLib.ModelTheory.Encoding.RelationalConfiguration.ProjectiveClass
import PaperLib.ModelTheory.Semantics.Interpolation.Lyndon.Monotonicity
import TauCeti.ModelTheory.Interpolation.Craig
import TauCeti.ModelTheory.ModelExistence.CountableModel

/-!
# Bianalytic López–Escobar Equivalence and Signed Monotone Borel Definability

This module connects the descriptive set theory of relational configuration spaces
`TauCeti.RelationalConfiguration L V` with Lyndon's polarity-sensitive interpolation and signed
monotonicity theorems for $L_{\omega_1\omega}$:

1. **Disjoint-invariant analytic separation and bianalytic López–Escobar equivalence.**
   Over a countable relational language `L` and any countable carrier `V`, disjoint analytic sets
   `A, B` with `IsomorphismInvariant A` are separated by `modelsOf θ` for some `θ : L.Sentenceω`,
   giving the three-way `List.TFAE` characterization of $L_{\omega_1\omega}$ model classes as
   isomorphism-invariant Borel sets and as isomorphism-invariant bianalytic sets (`AnalyticSet B ∧
   AnalyticSet Bᶜ`), specialized in particular to `V = ℕ`.
2. **Pointwise partial order and signed configuration monotonicity.**
   Configurations carry the pointwise Boolean product partial order (`c ≤ d ↔ ∀ a, c.eval a ≤
   d.eval a`). For relation-symbol budgets `P, N : Set (Σ n, L.Relations n)`, the signed preorder
   `PaperLib.RelationalConfiguration.SignedConfigLe P N c d` requires atoms in `P` to grow and
   atoms in `N` to shrink from `c` to `d`, and `PaperLib.RelationalConfiguration.IsSignedMonotone`
   expresses upward closure under `SignedConfigLe P N`, recovering `IsUpperSet B` at
   `(Set.univ, ∅)` and `IsLowerSet B` at `(∅, Set.univ)`.
3. **The signed and monotone López–Escobar theorem.**
   On every carrier `V`, any `θ : L.SentenceInf ι` with `θ.positiveRelationsIn ⊆ P` and
   `θ.negativeRelationsIn ⊆ N` defines a `(P, N)`-monotone model class. Conversely, over a
   countable relational language `L` and any countably infinite carrier `V` (`[Countable V]
   [Infinite V]`, in particular `V = ℕ`), combining López–Escobar definability,
   `L.infiniteSentence`, downward Löwenheim–Skolem on `L.sum L`, and Lyndon's signed monotonicity
   theorem characterizes `(P, N)`-monotone isomorphism-invariant Borel (equivalently, bianalytic)
   subsets of `RelationalConfiguration L V` as model classes `modelsOf θ` with
   `θ.positiveRelationsIn ⊆ P` and `θ.negativeRelationsIn ⊆ N`, specializing to `IsUpperSet`
   (`negativeRelationsIn = ∅`) and `IsLowerSet` (`positiveRelationsIn = ∅`).
4. **Nontrivial positive, non-invariance, and polarity-obstruction witnesses on `ℕ`.**
   Over `FirstOrder.Language.graph` on `ℕ`, reflexive configurations
   `modelsOf graphReflexiveSentence` form a nonempty proper isomorphism-invariant Borel upper set;
   the clopen cylinder `{c | c.eval (atom Language.adj ![0, 1]) = true}` is a nonempty proper
   Borel upper set equal to no `modelsOf θ`; and loopless configurations
   `modelsOf graphLooplessSentence` form a nonempty proper isomorphism-invariant Borel lower set
   that fails `IsUpperSet` and equals `modelsOf θ` for no relationally positive sentence `θ`
   (`θ.negativeRelationsIn = ∅`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.RelationalConfiguration.instPartialOrderRelationalConfiguration`: scoped pointwise
  Boolean partial order on `TauCeti.RelationalConfiguration L V`.
* `PaperLib.RelationalConfiguration.SignedConfigLe`: signed configuration preorder
  `c ≼_{P, N} d` for relation-symbol budgets `P, N`.
* `PaperLib.RelationalConfiguration.IsSignedMonotone`: `(P, N)`-monotone configuration classes.
* `PaperLib.RelationalConfiguration.graphReflexiveSentence`: the relationally positive sentence
  `∀ x, adj(x, x)` over `FirstOrder.Language.graph`.

## Main results

Inside `PaperLib.RelationalConfiguration`:

* `exists_modelsOf_separating_of_isomorphismInvariant`, `exists_modelsOf_eq_tfae`,
  `analyticSet_and_compl_and_isomorphismInvariant_iff_exists_modelsOf`,
  `measurableSet_and_isomorphismInvariant_iff_exists_modelsOf_nat`: disjoint-invariant analytic
  separation and bianalytic López–Escobar characterizations.
* `le_def`, `le_iff_forall_eval_eq_true`, `restrict_mono`, `restrict_le_restrict`,
  `perm_smul_le_perm_smul_iff`: pointwise partial order characterization, restriction monotonicity,
  and permutation order-invariance.
* `isSignedMonotone_compl_iff`, `isSignedMonotone_univ_empty_iff`,
  `isSignedMonotone_empty_univ_iff`: duality and upper/lower-set specializations of signed
  configuration monotonicity.
* `isSignedMonotone_modelsOf`, `exists_modelsOf_signed_of_measurableSet`,
  `exists_modelsOf_signed_tfae`, `measurableSet_and_isSignedMonotone_iff_exists_modelsOf`,
  `measurableSet_and_isUpperSet_iff_exists_negativeRelationsIn_eq_empty`,
  `measurableSet_and_isLowerSet_iff_exists_positiveRelationsIn_eq_empty`: the signed, positive
  (`IsUpperSet`), and negative (`IsLowerSet`) López–Escobar theorems on countably infinite
  carriers.
* `exists_nontrivial_invariant_borel_upperSet_modelsOf_graph`,
  `exists_measurableSet_isUpperSet_not_exists_modelsOf_graph`,
  `not_exists_negativeRelationsIn_eq_empty_modelsOf_graphLooplessSentence_nat`,
  `exists_invariant_borel_isLowerSet_not_positive_modelsOf_graph`: nontrivial positive,
  non-invariance, and polarity-obstruction witnesses on `ℕ`.

## References

* E. G. K. López–Escobar, *An interpolation theorem for denumerably long formulas* (1965),
  Fundamenta Mathematicae 57(3), 253–272, doi:10.4064/fm-57-3-253-272.
* R. L. Vaught, *Invariant sets in topology and logic* (1974), Fundamenta Mathematicae 82(3),
  269–294, doi:10.4064/fm-82-3-269-294.
* R. C. Lyndon, *An interpolation theorem in the predicate calculus* (1959), Pacific Journal of
  Mathematics 9(1), 129–142, doi:10.2140/pjm.1959.9.129.
* H. J. Keisler, *Model Theory for Infinitary Logic* (1971), Studies in Logic and the
  Foundations of Mathematics 62, North-Holland, Amsterdam, ISBN 0-7204-2258-2.
* [A. S. Kechris, *Classical Descriptive Set Theory*][kechris1995] (1995), Graduate Texts in
  Mathematics 156, Springer-Verlag, New York, Section 16.C (Theorem 16.8), ISBN 0-387-94374-9,
  doi:10.1007/978-1-4612-4190-4, MR1321597.

## Tags

model theory, infinitary logic, descriptive set theory, López–Escobar theorem, Lyndon
interpolation, monotone Borel set, relational configuration
-/

public section

universe u v w w₁ w₂ uι

open FirstOrder FirstOrder.Language MeasureTheory Set
open PaperLib.FirstOrder.Language

namespace PaperLib.RelationalConfiguration

open TauCeti TauCeti.RelationalConfiguration

/-! ### Local separation helpers via Craig separation and projective classes -/

private theorem isomorphismInvariant_modelsOf_local {L : Language.{u, v}} [L.IsRelational]
    {V : Type w} {ι : Type uι} (φ : L.SentenceInf ι) :
    IsomorphismInvariant (modelsOf (V := V) φ) :=
  isomorphismInvariant_iff.mpr fun _ _ hcd hc ↦ by
    obtain ⟨e⟩ := isoSetoid_apply.mp hcd
    exact (e.mem_modelsOf_iff φ).mp hc

private theorem exists_modelsOf_preimage_eval_of_isEmpty_local {L : Language.{u, v}}
    [L.IsRelational] {V : Type w} [IsEmpty V] (a : Atom L V) (T : Set Bool) :
    ∃ θ : L.Sentenceω, {c : RelationalConfiguration L V | c.eval a ∈ T} = modelsOf θ := by
  induction a using Atom.induction_atom with
  | h R x =>
    rename_i n
    cases n with
    | succ n => exact isEmptyElim (x 0)
    | zero =>
      let φ : L.Sentenceω := BoundedFormulaInf.rel R Fin.elim0
      have hφ : modelsOf (V := V) φ = {c | c.eval (atom R x) = true} := by
        ext c
        let _ : L.Structure V := c.toStructure
        rw [mem_modelsOf, SentenceInf.realize_def, FormulaInf.realize_def,
          BoundedFormulaInf.realize_rel, mem_ofPred_eq, ← toStructure_relMap]
        exact Iff.of_eq
          (congrArg (@Structure.RelMap L V c.toStructure 0 R) (Subsingleton.elim _ x))
      by_cases ht : true ∈ T <;> by_cases hf : false ∈ T
      · refine ⟨⊤, ?_⟩
        rw [modelsOf_top]
        ext c
        rcases Bool.dichotomy (c.eval (atom R x)) with h | h <;> rw [mem_ofPred_eq, h]
        · exact ⟨fun _ ↦ mem_univ _, fun _ ↦ hf⟩
        · exact ⟨fun _ ↦ mem_univ _, fun _ ↦ ht⟩
      · refine ⟨φ, ?_⟩
        rw [hφ]
        ext c
        rcases Bool.dichotomy (c.eval (atom R x)) with h | h <;> simp [h, hf, ht]
      · refine ⟨φ.not, ?_⟩
        rw [modelsOf_not, hφ]
        ext c
        rcases Bool.dichotomy (c.eval (atom R x)) with h | h <;> simp [h, hf, ht]
      · refine ⟨⊥, ?_⟩
        rw [modelsOf_bot]
        ext c
        rcases Bool.dichotomy (c.eval (atom R x)) with h | h <;> simp [h, hf, ht]

private theorem exists_modelsOf_eq_of_isEmpty_local {L : Language.{u, v}} [L.IsRelational]
    {V : Type w} [IsEmpty V] {B : Set (RelationalConfiguration L V)}
    (hB : MeasurableSet B) : ∃ θ : L.Sentenceω, B = modelsOf θ := by
  let toPi : RelationalConfiguration L V → (Atom L V → Bool) := fun c a ↦ c.eval a
  let mModels : MeasurableSpace (Atom L V → Bool) :=
    { MeasurableSet' S := ∃ θ : L.Sentenceω, toPi ⁻¹' S = modelsOf (V := V) θ
      measurableSet_empty := ⟨⊥, by simp [toPi]⟩
      measurableSet_compl := fun S ⟨θ, hθ⟩ ↦ ⟨θ.not, by rw [preimage_compl, hθ, modelsOf_not]⟩
      measurableSet_iUnion := fun f hf ↦ by
        choose θ hθ using hf
        exact ⟨BoundedFormulaInf.iSup θ, by rw [preimage_iUnion, modelsOf_iSup]; simp [hθ]⟩ }
  have hle : (MeasurableSpace.pi : MeasurableSpace (Atom L V → Bool)) ≤ mModels := by
    refine iSup_le fun a S hS ↦ ?_
    rcases hS with ⟨T, -, rfl⟩
    exact exists_modelsOf_preimage_eval_of_isEmpty_local a T
  have hmk : MeasurableSet[MeasurableSpace.pi] (TauCeti.RelationalConfiguration.mk ⁻¹' B) :=
    measurable_mk hB
  obtain ⟨θ, hθ⟩ := hle (TauCeti.RelationalConfiguration.mk ⁻¹' B) hmk
  refine ⟨θ, ?_⟩
  have hcomp : toPi ⁻¹' (TauCeti.RelationalConfiguration.mk ⁻¹' B) = B := by
    ext c
    have hmkc : TauCeti.RelationalConfiguration.mk (toPi c) = c :=
      TauCeti.RelationalConfiguration.ext fun a ↦ eval_mk _ a
    simp [hmkc]
  rwa [hcomp] at hθ

private theorem exists_sentence_separating_of_analyticSet_local {L : Language.{u, v}}
    [L.IsRelational] [∀ n, Countable (L.Relations n)] {V : Type w} [Countable V] [Nonempty V]
    {A B : Set (RelationalConfiguration L V)} (hA : AnalyticSet A) (hB : AnalyticSet B)
    (hdisj : ∀ a ∈ A, ∀ b ∈ B, ¬ isoSetoid L V a b) :
    ∃ θ : L.Sentenceω,
      (∀ (M : Type w₁) [iM : L.Structure M],
        (∃ a ∈ A, Nonempty (@Language.Equiv L V M a.toStructure iM)) →
          SentenceInf.Realize θ M) ∧
      (∀ (N : Type w₂) [iN : L.Structure N],
        (∃ b ∈ B, Nonempty (@Language.Equiv L V N b.toStructure iN)) →
          ¬ SentenceInf.Realize θ N) := by
  have hNoCommon : ∀ (M : Type w) [iM : L.Structure M] [Nonempty M] [Countable M],
      LHom.sumInl.PCMem (analyticAuxSentence hA) M →
        ¬ LHom.sumInl.PCMem (analyticAuxSentence hB) M := by
    intro M iM _ _ hMA hMB
    obtain ⟨a, ha, ⟨e₁⟩⟩ := (pcMem_analyticAuxSentence_iff hA M).mp hMA
    obtain ⟨b, hb, ⟨e₂⟩⟩ := (pcMem_analyticAuxSentence_iff hB M).mp hMB
    have hab : isoSetoid L V a b := isoSetoid_apply.mpr
      ⟨@Language.Equiv.comp L V M a.toStructure iM V b.toStructure
        (@Language.Equiv.symm L V M b.toStructure iM e₂) e₁⟩
    exact hdisj a ha b hb hab
  obtain ⟨θ, hEnt₁, hEnt₂⟩ :=
    FirstOrder.Language.pcSeparation_entails.{u, v, 0, 0, 0, 0, w}
      (analyticAuxSentence hA) (analyticAuxSentence hB) hNoCommon
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨θ, fun M iM ⟨a, ha, ⟨e⟩⟩ ↦ ?_, fun N iN ⟨b, hb, ⟨f⟩⟩ ↦ ?_⟩
  · have _ : Nonempty M := ⟨(@Language.Equiv.toEquiv L V M a.toStructure iM e) v₀⟩
    have hpc : LHom.sumInl.PCMem (analyticAuxSentence hA) M :=
      (pcMem_analyticAuxSentence_iff hA M).mpr ⟨a, ha, ⟨e⟩⟩
    exact hpc.realize_of_entails hEnt₁
  · have _ : Nonempty N := ⟨(@Language.Equiv.toEquiv L V N b.toStructure iN f) v₀⟩
    have hpc : LHom.sumInl.PCMem (analyticAuxSentence hB) N :=
      (pcMem_analyticAuxSentence_iff hB N).mpr ⟨b, hb, ⟨f⟩⟩
    have hnot : SentenceInf.Realize θ.not N :=
      hpc.realize_of_entails (φ := θ.not) (by simpa using hEnt₂)
    exact SentenceInf.realize_not.mp hnot

private theorem exists_modelsOf_separating_of_analyticSet_local {L : Language.{u, v}}
    [L.IsRelational] [∀ n, Countable (L.Relations n)] {V : Type w} [Countable V]
    {A B : Set (RelationalConfiguration L V)} (hA : AnalyticSet A) (hB : AnalyticSet B)
    (hdisj : ∀ a ∈ A, ∀ b ∈ B, ¬ isoSetoid L V a b) :
    ∃ θ : L.Sentenceω, A ⊆ modelsOf θ ∧ Disjoint (modelsOf θ) B := by
  rcases isEmpty_or_nonempty V with _ | _
  · have hAB : Disjoint A B := disjoint_left.mpr fun c hcA hcB ↦
      hdisj c hcA c hcB ((isoSetoid L V).refl c)
    obtain ⟨C, hAC, hBC, hC⟩ := hA.measurablySeparable hB hAB
    obtain ⟨θ, rfl⟩ := exists_modelsOf_eq_of_isEmpty_local hC
    exact ⟨θ, hAC, hBC.symm⟩
  · obtain ⟨θ, hθA, hθB⟩ :=
      exists_sentence_separating_of_analyticSet_local.{u, v, w, w, w} hA hB hdisj
    refine ⟨θ, fun a ha ↦ ?_, disjoint_left.mpr fun b hbθ hbB ↦ ?_⟩
    · rw [mem_modelsOf]
      exact @hθA V a.toStructure ⟨a, ha, ⟨@Language.Equiv.refl L V a.toStructure⟩⟩
    · rw [mem_modelsOf] at hbθ
      exact @hθB V b.toStructure ⟨b, hbB, ⟨@Language.Equiv.refl L V b.toStructure⟩⟩ hbθ

private theorem exists_modelsOf_eq_of_measurableSet_local {L : Language.{u, v}}
    [L.IsRelational] [∀ n, Countable (L.Relations n)] {V : Type w} [Countable V]
    {B : Set (RelationalConfiguration L V)} (hB : MeasurableSet B)
    (hinv : IsomorphismInvariant B) : ∃ θ : L.Sentenceω, B = modelsOf θ := by
  obtain ⟨θ, hsub, hdisj⟩ := exists_modelsOf_separating_of_analyticSet_local
    hB.analyticSet hB.compl.analyticSet fun a ha b hb hab ↦ hb ((hinv.mem_iff hab).mp ha)
  exact ⟨θ, Subset.antisymm hsub (disjoint_compl_right_iff_subset.mp hdisj)⟩

/-! ### Disjoint-invariant analytic separation and bianalytic López–Escobar equivalence -/

section BianalyticLopezEscobar

variable {L : Language.{u, v}} [L.IsRelational] [∀ n, Countable (L.Relations n)]

/-- **Disjoint-invariant analytic separation by an `L_{ω₁ω}` model class.** Over a countable
relational language `L` and any countable carrier `V`, if `A` and `B` are disjoint analytic
subsets of `RelationalConfiguration L V` and `A` is isomorphism invariant, then there exists a
sentence `θ : L.Sentenceω` with `A ⊆ modelsOf θ` and `Disjoint (modelsOf θ) B`. -/
theorem exists_modelsOf_separating_of_isomorphismInvariant {V : Type w} [Countable V]
    {A B : Set (RelationalConfiguration L V)} (hA : AnalyticSet A) (hB : AnalyticSet B)
    (hinv : IsomorphismInvariant A) (hAB : Disjoint A B) :
    ∃ θ : L.Sentenceω, A ⊆ modelsOf θ ∧ Disjoint (modelsOf θ) B :=
  exists_modelsOf_separating_of_analyticSet_local hA hB fun _ ha _ hb hab ↦
    disjoint_left.mp hAB ((hinv.mem_iff hab).mp ha) hb

/-- **Three-way López–Escobar definability equivalence (`List.TFAE`).** Over a countable relational
language `L` and any countable carrier `V`, the following are equivalent for every subset
`B : Set (RelationalConfiguration L V)`:
1. `B = modelsOf θ` for some `θ : L.Sentenceω`;
2. `B` is Borel (`MeasurableSet B`) and isomorphism invariant;
3. both `B` and `Bᶜ` are analytic (`AnalyticSet B ∧ AnalyticSet Bᶜ`) and `B` is isomorphism
   invariant. -/
theorem exists_modelsOf_eq_tfae {V : Type w} [Countable V]
    (B : Set (RelationalConfiguration L V)) :
    List.TFAE
      [∃ θ : L.Sentenceω, B = modelsOf (V := V) θ,
        MeasurableSet B ∧ IsomorphismInvariant B,
        AnalyticSet B ∧ AnalyticSet Bᶜ ∧ IsomorphismInvariant B] := by
  tfae_have 1 → 2 := by
    rintro ⟨θ, rfl⟩
    exact ⟨measurableSet_modelsOf θ, isomorphismInvariant_modelsOf_local θ⟩
  tfae_have 2 → 3 := fun ⟨hB, hinv⟩ ↦ ⟨hB.analyticSet, hB.compl.analyticSet, hinv⟩
  tfae_have 3 → 1 := by
    rintro ⟨hB, hBc, hinv⟩
    obtain ⟨θ, hsub, hdisj⟩ :=
      exists_modelsOf_separating_of_isomorphismInvariant hB hBc hinv disjoint_compl_right
    exact ⟨θ, Subset.antisymm hsub (disjoint_compl_right_iff_subset.mp hdisj)⟩
  tfae_finish

/-- **Bianalytic López–Escobar equivalence.** Over a countable relational language `L` and any
countable carrier `V`, a subset `B` of `RelationalConfiguration L V` has both `B` and `Bᶜ`
analytic and is isomorphism invariant if and only if `B = modelsOf θ` for some
`θ : L.Sentenceω`. -/
theorem analyticSet_and_compl_and_isomorphismInvariant_iff_exists_modelsOf
    {V : Type w} [Countable V] {B : Set (RelationalConfiguration L V)} :
    AnalyticSet B ∧ AnalyticSet Bᶜ ∧ IsomorphismInvariant B ↔
      ∃ θ : L.Sentenceω, B = modelsOf (V := V) θ :=
  (exists_modelsOf_eq_tfae B).out 3 1

/-- **López–Escobar theorem on the standard countably infinite carrier `ℕ`.** Over a countable
relational language `L`, a subset `B : Set (RelationalConfiguration L ℕ)` is Borel and isomorphism
invariant if and only if `B = modelsOf θ` for some `θ : L.Sentenceω`. -/
theorem measurableSet_and_isomorphismInvariant_iff_exists_modelsOf_nat
    {B : Set (RelationalConfiguration L ℕ)} :
    MeasurableSet B ∧ IsomorphismInvariant B ↔ ∃ θ : L.Sentenceω, B = modelsOf (V := ℕ) θ :=
  ⟨fun ⟨hB, hinv⟩ ↦ exists_modelsOf_eq_of_measurableSet_local hB hinv,
    fun ⟨θ, hθ⟩ ↦ hθ ▸ ⟨measurableSet_modelsOf θ, isomorphismInvariant_modelsOf_local θ⟩⟩

end BianalyticLopezEscobar

/-! ### Pointwise partial order and signed configuration monotonicity -/

section SignedOrder

variable {L : Language.{u, v}} {V : Type w₁} {W : Type w₂}

/-- Pointwise product partial order on `RelationalConfiguration L V`: `c ≤ d` holds when
`c.eval a ≤ d.eval a` in `Bool` (`false ≤ true`) at every atom `a : Atom L V`. -/
scoped instance instPartialOrderRelationalConfiguration :
    PartialOrder (RelationalConfiguration L V) :=
  PartialOrder.lift eval fun _ _ h ↦ TauCeti.RelationalConfiguration.ext (congrFun h)

/-- Defining pointwise inequality characterization on `RelationalConfiguration L V`. -/
theorem le_def {c d : RelationalConfiguration L V} :
    c ≤ d ↔ ∀ a, c.eval a ≤ d.eval a :=
  Iff.rfl

/-- Boolean implication characterization of the pointwise order on `RelationalConfiguration L V`:
`c ≤ d` if and only if every atom true in `c` is true in `d`. -/
theorem le_iff_forall_eval_eq_true {c d : RelationalConfiguration L V} :
    c ≤ d ↔ ∀ a, c.eval a = true → d.eval a = true := by
  rw [le_def]
  refine forall_congr' fun a ↦ ?_
  cases c.eval a <;> cases d.eval a <;> decide

/-- Restriction along any vertex map `f : V → W` is monotone for the pointwise order. -/
theorem restrict_mono (f : V → W) : Monotone (restrict (L := L) f) := fun _ _ hcd a ↦ by
  rw [eval_restrict, eval_restrict]
  exact hcd (a.map f)

/-- Congruence monotonicity of `restrict f` in the pointwise configuration order. -/
@[scoped gcongr]
theorem restrict_le_restrict (f : V → W) {c d : RelationalConfiguration L W} (hcd : c ≤ d) :
    c.restrict f ≤ d.restrict f :=
  restrict_mono f hcd

/-- Relabelling by a permutation `σ : Equiv.Perm V` is an order embedding on configurations. -/
@[scoped simp]
theorem perm_smul_le_perm_smul_iff (σ : Equiv.Perm V) {c d : RelationalConfiguration L V} :
    σ • c ≤ σ • d ↔ c ≤ d :=
  ⟨fun h a ↦ by simpa [eval_perm_smul, ← Atom.map_comp] using h (a.map σ),
    fun h a ↦ by rw [eval_perm_smul, eval_perm_smul]; exact h (a.map σ.symm)⟩

/-- **Signed configuration preorder (`c ≼_{P, N} d`).** Given sets `P, N` of arity-tagged relation
symbols of `L`, `SignedConfigLe P N c d` holds when every atom whose relation symbol lies in `P`
is preserved forward from `c` to `d` and every atom whose relation symbol lies in `N` is reflected
backward from `d` to `c`. -/
def SignedConfigLe (P N : Set (Σ n, L.Relations n))
    (c d : RelationalConfiguration L V) : Prop :=
  (∀ {k : ℕ} (R : L.Relations k), ⟨k, R⟩ ∈ P →
    ∀ x : Fin k → V, c.eval (atom R x) = true → d.eval (atom R x) = true) ∧
  (∀ {k : ℕ} (R : L.Relations k), ⟨k, R⟩ ∈ N →
    ∀ x : Fin k → V, d.eval (atom R x) = true → c.eval (atom R x) = true)

/-- Unfolding equivalence for `SignedConfigLe`. -/
theorem signedConfigLe_iff {P N : Set (Σ n, L.Relations n)}
    {c d : RelationalConfiguration L V} :
    SignedConfigLe P N c d ↔
      (∀ {k : ℕ} (R : L.Relations k), ⟨k, R⟩ ∈ P →
        ∀ x : Fin k → V, c.eval (atom R x) = true → d.eval (atom R x) = true) ∧
      (∀ {k : ℕ} (R : L.Relations k), ⟨k, R⟩ ∈ N →
        ∀ x : Fin k → V, d.eval (atom R x) = true → c.eval (atom R x) = true) :=
  Iff.rfl

/-- Forward preservation of positive-budget atoms under `SignedConfigLe P N`. -/
theorem SignedConfigLe.eval_pos {P N : Set (Σ n, L.Relations n)}
    {c d : RelationalConfiguration L V} (h : SignedConfigLe P N c d)
    {k : ℕ} {R : L.Relations k} (hR : ⟨k, R⟩ ∈ P) {x : Fin k → V}
    (hc : c.eval (atom R x) = true) : d.eval (atom R x) = true :=
  h.1 R hR x hc

/-- Backward reflection of negative-budget atoms under `SignedConfigLe P N`. -/
theorem SignedConfigLe.eval_neg {P N : Set (Σ n, L.Relations n)}
    {c d : RelationalConfiguration L V} (h : SignedConfigLe P N c d)
    {k : ℕ} {R : L.Relations k} (hR : ⟨k, R⟩ ∈ N) {x : Fin k → V}
    (hd : d.eval (atom R x) = true) : c.eval (atom R x) = true :=
  h.2 R hR x hd

/-- Reflexivity of `SignedConfigLe P N`. -/
@[simp, refl]
theorem SignedConfigLe.refl (P N : Set (Σ n, L.Relations n))
    (c : RelationalConfiguration L V) : SignedConfigLe P N c c :=
  ⟨fun _ _ _ ↦ id, fun _ _ _ ↦ id⟩

/-- Transitivity of `SignedConfigLe P N`. -/
theorem SignedConfigLe.trans {P N : Set (Σ n, L.Relations n)}
    {c d e : RelationalConfiguration L V}
    (h₁ : SignedConfigLe P N c d) (h₂ : SignedConfigLe P N d e) :
    SignedConfigLe P N c e :=
  ⟨fun _ hR _ hc ↦ h₂.eval_pos hR (h₁.eval_pos hR hc),
    fun _ hR _ he ↦ h₁.eval_neg hR (h₂.eval_neg hR he)⟩

/-- Shrinking the relation budgets `(P, N)` weakens `SignedConfigLe P N`. -/
theorem SignedConfigLe.anti_sets {P P' N N' : Set (Σ n, L.Relations n)}
    {c d : RelationalConfiguration L V} (hP : P' ⊆ P) (hN : N' ⊆ N)
    (h : SignedConfigLe P N c d) : SignedConfigLe P' N' c d :=
  ⟨fun _ hR _ ↦ h.eval_pos (hP hR), fun _ hR _ ↦ h.eval_neg (hN hR)⟩

/-- Permutation relabelling preserves `SignedConfigLe P N`. -/
theorem SignedConfigLe.perm_smul {P N : Set (Σ n, L.Relations n)} (σ : Equiv.Perm V)
    {c d : RelationalConfiguration L V} (h : SignedConfigLe P N c d) :
    SignedConfigLe P N (σ • c) (σ • d) :=
  ⟨fun _ hR _ hx ↦ by
      rw [eval_perm_smul, Atom.map_atom] at hx ⊢
      exact h.eval_pos hR hx,
    fun _ hR _ hx ↦ by
      rw [eval_perm_smul, Atom.map_atom] at hx ⊢
      exact h.eval_neg hR hx⟩

/-- Duality of `SignedConfigLe`: swapping `P` and `N` reverses the configuration order. -/
theorem signedConfigLe_comm {P N : Set (Σ n, L.Relations n)}
    {c d : RelationalConfiguration L V} :
    SignedConfigLe P N c d ↔ SignedConfigLe N P d c :=
  and_comm

/-- For `(P, N) = (Set.univ, ∅)`, `SignedConfigLe Set.univ ∅ c d` coincides with `c ≤ d`. -/
@[scoped simp]
theorem signedConfigLe_univ_empty_iff {c d : RelationalConfiguration L V} :
    SignedConfigLe (Set.univ : Set (Σ n, L.Relations n)) ∅ c d ↔ c ≤ d := by
  rw [signedConfigLe_iff, le_iff_forall_eval_eq_true]
  constructor
  · intro h a
    induction a using Atom.induction_atom with
    | h R x => exact h.1 R (mem_univ _) x
  · exact fun h ↦ ⟨fun R _ x ↦ h (atom R x), fun _ hR ↦ absurd hR (notMem_empty _)⟩

/-- For `(P, N) = (∅, Set.univ)`, `SignedConfigLe ∅ Set.univ c d` coincides with `d ≤ c`. -/
@[scoped simp]
theorem signedConfigLe_empty_univ_iff {c d : RelationalConfiguration L V} :
    SignedConfigLe (∅ : Set (Σ n, L.Relations n)) Set.univ c d ↔ d ≤ c := by
  rw [signedConfigLe_comm, signedConfigLe_univ_empty_iff]

/-- **Signed monotone configuration classes.** A subset `B : Set (RelationalConfiguration L V)` is
`(P, N)`-monotone when it is upward closed with respect to `SignedConfigLe P N`. -/
def IsSignedMonotone (P N : Set (Σ n, L.Relations n))
    (B : Set (RelationalConfiguration L V)) : Prop :=
  ∀ ⦃c d : RelationalConfiguration L V⦄, SignedConfigLe P N c d → c ∈ B → d ∈ B

/-- Unfolding equivalence for `IsSignedMonotone`. -/
theorem isSignedMonotone_iff {P N : Set (Σ n, L.Relations n)}
    {B : Set (RelationalConfiguration L V)} :
    IsSignedMonotone P N B ↔
      ∀ ⦃c d : RelationalConfiguration L V⦄, SignedConfigLe P N c d → c ∈ B → d ∈ B :=
  Iff.rfl

/-- The empty configuration class is `(P, N)`-monotone for all budgets `P, N`. -/
@[simp]
theorem isSignedMonotone_empty (P N : Set (Σ n, L.Relations n)) :
    IsSignedMonotone P N (∅ : Set (RelationalConfiguration L V)) :=
  fun _ _ _ h ↦ h

/-- The full configuration space is `(P, N)`-monotone for all budgets `P, N`. -/
@[simp]
theorem isSignedMonotone_univ (P N : Set (Σ n, L.Relations n)) :
    IsSignedMonotone P N (Set.univ : Set (RelationalConfiguration L V)) :=
  fun _ _ _ _ ↦ mem_univ _

/-- Binary intersections preserve `IsSignedMonotone P N`. -/
theorem IsSignedMonotone.inter {P N : Set (Σ n, L.Relations n)}
    {A B : Set (RelationalConfiguration L V)}
    (hA : IsSignedMonotone P N A) (hB : IsSignedMonotone P N B) :
    IsSignedMonotone P N (A ∩ B) :=
  fun _ _ hcd hc ↦ ⟨hA hcd hc.1, hB hcd hc.2⟩

/-- Binary unions preserve `IsSignedMonotone P N`. -/
theorem IsSignedMonotone.union {P N : Set (Σ n, L.Relations n)}
    {A B : Set (RelationalConfiguration L V)}
    (hA : IsSignedMonotone P N A) (hB : IsSignedMonotone P N B) :
    IsSignedMonotone P N (A ∪ B) :=
  fun _ _ hcd hc ↦ hc.imp (hA hcd) (hB hcd)

/-- Arbitrary intersections preserve `IsSignedMonotone P N`. -/
theorem IsSignedMonotone.sInter {P N : Set (Σ n, L.Relations n)}
    {S : Set (Set (RelationalConfiguration L V))}
    (hS : ∀ B ∈ S, IsSignedMonotone P N B) :
    IsSignedMonotone P N (⋂₀ S) :=
  fun _ _ hcd hc B hB ↦ hS B hB hcd (hc B hB)

/-- Arbitrary unions preserve `IsSignedMonotone P N`. -/
theorem IsSignedMonotone.sUnion {P N : Set (Σ n, L.Relations n)}
    {S : Set (Set (RelationalConfiguration L V))}
    (hS : ∀ B ∈ S, IsSignedMonotone P N B) :
    IsSignedMonotone P N (⋃₀ S) :=
  fun _ _ hcd ⟨B, hB, hcB⟩ ↦ ⟨B, hB, hS B hB hcd hcB⟩

/-- Enlarging the budgets `P ⊆ P'` and `N ⊆ N'` preserves `(P, N)`-monotonicity. -/
theorem IsSignedMonotone.mono_sets {P P' N N' : Set (Σ n, L.Relations n)}
    {B : Set (RelationalConfiguration L V)} (hP : P ⊆ P') (hN : N ⊆ N')
    (hB : IsSignedMonotone P N B) : IsSignedMonotone P' N' B :=
  fun _ _ hcd ↦ hB (hcd.anti_sets hP hN)

/-- **Complementation duality for `IsSignedMonotone`.** The complement `Bᶜ` is `(P, N)`-monotone if
and only if `B` is `(N, P)`-monotone. -/
@[simp]
theorem isSignedMonotone_compl_iff {P N : Set (Σ n, L.Relations n)}
    {B : Set (RelationalConfiguration L V)} :
    IsSignedMonotone P N Bᶜ ↔ IsSignedMonotone N P B := by
  constructor
  · intro h c d hcd hc
    by_contra hd
    exact h (signedConfigLe_comm.mpr hcd) hd hc
  · intro h c d hcd hc hd
    exact hc (h (signedConfigLe_comm.mp hcd) hd)

/-- `(Set.univ, ∅)`-monotonicity coincides with `IsUpperSet` in the pointwise order. -/
@[scoped simp]
theorem isSignedMonotone_univ_empty_iff {B : Set (RelationalConfiguration L V)} :
    IsSignedMonotone (Set.univ : Set (Σ n, L.Relations n)) ∅ B ↔ IsUpperSet B :=
  ⟨fun h _ _ hcd ↦ h (signedConfigLe_univ_empty_iff.mpr hcd),
    fun h _ _ hcd ↦ h (signedConfigLe_univ_empty_iff.mp hcd)⟩

/-- `(∅, Set.univ)`-monotonicity coincides with `IsLowerSet` in the pointwise order. -/
@[scoped simp]
theorem isSignedMonotone_empty_univ_iff {B : Set (RelationalConfiguration L V)} :
    IsSignedMonotone (∅ : Set (Σ n, L.Relations n)) Set.univ B ↔ IsLowerSet B :=
  ⟨fun h _ _ hcd ↦ h (signedConfigLe_empty_univ_iff.mpr hcd),
    fun h _ _ hcd ↦ h (signedConfigLe_empty_univ_iff.mp hcd)⟩

end SignedOrder

/-! ### The signed and monotone López–Escobar theorem -/

section SignedMonotoneLopezEscobar

/-- **Unconditional signed monotonicity of infinitary model classes.** Over any relational language
`L`, on any carrier `V` (without countability or infinitude assumptions), and for any branching
type `ι`, if `θ : L.SentenceInf ι` has `θ.positiveRelationsIn ⊆ P` and
`θ.negativeRelationsIn ⊆ N`, then `modelsOf θ` is `(P, N)`-monotone. -/
theorem isSignedMonotone_modelsOf {L : Language.{u, v}} [L.IsRelational] {V : Type w}
    {ι : Type uι} {P N : Set (Σ n, L.Relations n)} {θ : L.SentenceInf ι}
    (hP : θ.positiveRelationsIn ⊆ P) (hN : θ.negativeRelationsIn ⊆ N) :
    IsSignedMonotone P N (modelsOf (V := V) θ) := by
  intro c d hcd hc
  rw [mem_modelsOf] at hc ⊢
  refine SentenceInf.realize_mono_of_signed θ c.toStructure d.toStructure
    (fun R hR x hx ↦ ?_) (fun R hR x hx ↦ ?_) hc
  · rw [toStructure_relMap] at hx ⊢
    exact hcd.eval_pos (hP hR) hx
  · rw [toStructure_relMap] at hx ⊢
    exact hcd.eval_neg (hN hR) hx

/-- Any infinitary sentence `θ` with `θ.negativeRelationsIn = ∅` defines an upper set `modelsOf θ`
on every carrier `V`. -/
theorem isUpperSet_modelsOf_of_negativeRelationsIn_eq_empty {L : Language.{u, v}} [L.IsRelational]
    {V : Type w} {ι : Type uι} {θ : L.SentenceInf ι} (hN : θ.negativeRelationsIn = ∅) :
    IsUpperSet (modelsOf (V := V) θ) :=
  isSignedMonotone_univ_empty_iff.mp
    (isSignedMonotone_modelsOf (subset_univ _) (subset_empty_iff.mpr hN))

/-- Any infinitary sentence `θ` with `θ.positiveRelationsIn = ∅` defines a lower set `modelsOf θ`
on every carrier `V`. -/
theorem isLowerSet_modelsOf_of_positiveRelationsIn_eq_empty {L : Language.{u, v}} [L.IsRelational]
    {V : Type w} {ι : Type uι} {θ : L.SentenceInf ι} (hP : θ.positiveRelationsIn = ∅) :
    IsLowerSet (modelsOf (V := V) θ) :=
  isSignedMonotone_empty_univ_iff.mp
    (isSignedMonotone_modelsOf (subset_empty_iff.mpr hP) (subset_univ _))

private def relMonoAtomPos {L : Language.{u, v}} {k : ℕ} (R : L.Relations k) :
    (L.sum L).Sentenceω :=
  ((BoundedFormulaInf.rel ((LHom.sumInl : L →ᴸ L.sum L).onRelation R)
      fun i ↦ Term.var (Sum.inr i)).imp
    (BoundedFormulaInf.rel ((LHom.sumInr : L →ᴸ L.sum L).onRelation R)
      fun i ↦ Term.var (Sum.inr i))).alls

private def relMonoAtomNeg {L : Language.{u, v}} {k : ℕ} (R : L.Relations k) :
    (L.sum L).Sentenceω :=
  ((BoundedFormulaInf.rel ((LHom.sumInr : L →ᴸ L.sum L).onRelation R)
      fun i ↦ Term.var (Sum.inr i)).imp
    (BoundedFormulaInf.rel ((LHom.sumInl : L →ᴸ L.sum L).onRelation R)
      fun i ↦ Term.var (Sum.inr i))).alls

private noncomputable def relMonoSentence {L : Language.{u, v}}
    (P₀ N₀ : Set (Σ k, L.Relations k)) (hP₀ : P₀.Countable) (hN₀ : N₀.Countable) :
    (L.sum L).Sentenceω :=
  BoundedFormulaInf.iInfAlong (IndexCoding.ofEncodableWith hP₀.toEncodable)
    (fun r : P₀ ↦ relMonoAtomPos r.1.2) ⊓
  BoundedFormulaInf.iInfAlong (IndexCoding.ofEncodableWith hN₀.toEncodable)
    (fun r : N₀ ↦ relMonoAtomNeg r.1.2)

private theorem realize_relMonoSentence_iff {L : Language.{u, v}}
    {P₀ N₀ : Set (Σ k, L.Relations k)} {hP₀ : P₀.Countable} {hN₀ : N₀.Countable}
    {M : Type w} [D : (L.sum L).Structure M] :
    SentenceInf.Realize (relMonoSentence P₀ N₀ hP₀ hN₀) M ↔
      (∀ {k : ℕ} (R : L.Relations k), ⟨k, R⟩ ∈ P₀ → ∀ xs : Fin k → M,
        @Structure.RelMap _ M D k ((LHom.sumInl : L →ᴸ L.sum L).onRelation R) xs →
          @Structure.RelMap _ M D k ((LHom.sumInr : L →ᴸ L.sum L).onRelation R) xs) ∧
      (∀ {k : ℕ} (R : L.Relations k), ⟨k, R⟩ ∈ N₀ → ∀ xs : Fin k → M,
        @Structure.RelMap _ M D k ((LHom.sumInr : L →ᴸ L.sum L).onRelation R) xs →
          @Structure.RelMap _ M D k ((LHom.sumInl : L →ᴸ L.sum L).onRelation R) xs) := by
  simp only [relMonoSentence, relMonoAtomPos, relMonoAtomNeg, SentenceInf.realize_def,
    FormulaInf.realize_def, BoundedFormulaInf.realize_inf, BoundedFormulaInf.realize_iInfAlong,
    BoundedFormulaInf.realize_alls, BoundedFormulaInf.realize_imp, BoundedFormulaInf.realize_rel,
    Term.realize_var, Sum.elim_inr, Subtype.forall, Sigma.forall]

@[instance_reducible]
private noncomputable def patchRelOutside {L : Language.{u, v}} [L.IsRelational] {M : Type w}
    (R₀ : Set (Σ k, L.Relations k)) (S₀ S₁ : L.Structure M) : L.Structure M where
  funMap f := isEmptyElim f
  RelMap {k} R xs :=
    @dite _ (⟨k, R⟩ ∈ R₀) (Classical.propDecidable _)
      (fun _ ↦ @Structure.RelMap L M S₁ k R xs)
      (fun _ ↦ @Structure.RelMap L M S₀ k R xs)

private theorem realize_patchRelOutside_iff {L : Language.{u, v}} [L.IsRelational] {M : Type w}
    (φ : L.Sentenceω) (S₀ S₁ : L.Structure M) :
    @SentenceInf.Realize L ℕ φ M (patchRelOutside φ.relationsIn S₀ S₁) ↔
      @SentenceInf.Realize L ℕ φ M S₁ := by
  let S₁' := patchRelOutside φ.relationsIn S₀ S₁
  rw [@SentenceInf.realize_def L ℕ φ M S₁', @FormulaInf.realize_def L ℕ Empty M S₁' φ,
    @SentenceInf.realize_def L ℕ φ M S₁, @FormulaInf.realize_def L ℕ Empty M S₁ φ]
  exact φ.realize_congr_of_agreeOn S₁' S₁
    (fun f ↦ isEmptyElim f)
    (fun {_} _ hr _ ↦ Iff.of_eq (dite_eq_left_of_eq_true (eq_true hr)))
    Empty.elim default

private theorem signedConfigLe_encodeVia_patchRelOutside {L : Language.{u, v}} [L.IsRelational]
    {M : Type w₁} {V : Type w₂} {P N R₀ : Set (Σ k, L.Relations k)}
    (S₀ S₁ : L.Structure M) (e : M ≃ V)
    (hpos : ∀ {k : ℕ} (R : L.Relations k), ⟨k, R⟩ ∈ P ∩ R₀ → ∀ xs : Fin k → M,
      @Structure.RelMap L M S₀ k R xs → @Structure.RelMap L M S₁ k R xs)
    (hneg : ∀ {k : ℕ} (R : L.Relations k), ⟨k, R⟩ ∈ N ∩ R₀ → ∀ xs : Fin k → M,
      @Structure.RelMap L M S₁ k R xs → @Structure.RelMap L M S₀ k R xs) :
    SignedConfigLe P N (@Equiv.encodeVia L M V S₀ e)
      (@Equiv.encodeVia L M V (patchRelOutside R₀ S₀ S₁) e) := by
  let S₁' : L.Structure M := patchRelOutside R₀ S₀ S₁
  refine ⟨fun {k} R hRP x hx ↦ ?_, fun {k} R hRN x hx ↦ ?_⟩
  · classical
    rw [@Equiv.eval_encodeVia L M V S₀ e, decide_eq_true_eq] at hx
    rw [@Equiv.eval_encodeVia L M V S₁' e, decide_eq_true_eq]
    by_cases hRφ : ⟨k, R⟩ ∈ R₀
    · exact (Iff.of_eq (dite_eq_left_of_eq_true (eq_true hRφ))).mpr
        (hpos R ⟨hRP, hRφ⟩ (e.symm ∘ x) hx)
    · exact (Iff.of_eq (dite_eq_right_of_eq_false (eq_false hRφ))).mpr hx
  · classical
    rw [@Equiv.eval_encodeVia L M V S₁' e, decide_eq_true_eq] at hx
    rw [@Equiv.eval_encodeVia L M V S₀ e, decide_eq_true_eq]
    by_cases hRφ : ⟨k, R⟩ ∈ R₀
    · exact hneg R ⟨hRN, hRφ⟩ (e.symm ∘ x)
        ((Iff.of_eq (dite_eq_left_of_eq_true (eq_true hRφ))).mp hx)
    · exact (Iff.of_eq (dite_eq_right_of_eq_false (eq_false hRφ))).mp hx

variable {L : Language.{u, v}} [L.IsRelational] [∀ n, Countable (L.Relations n)]
  {V : Type w} [Countable V] [Infinite V]

/-- **Hard direction of the signed López–Escobar theorem.** Over a countable relational language
`L` and a countably infinite carrier `V`, every `(P, N)`-monotone isomorphism-invariant Borel
subset `B : Set (RelationalConfiguration L V)` is equal to `modelsOf θ` for some `θ : L.Sentenceω`
with `θ.positiveRelationsIn ⊆ P` and `θ.negativeRelationsIn ⊆ N`. -/
theorem exists_modelsOf_signed_of_measurableSet {P N : Set (Σ n, L.Relations n)}
    {B : Set (RelationalConfiguration L V)} (hB : MeasurableSet B) (hinv : IsomorphismInvariant B)
    (hmono : IsSignedMonotone P N B) :
    ∃ θ : L.Sentenceω, θ.positiveRelationsIn ⊆ P ∧ θ.negativeRelationsIn ⊆ N ∧
      B = modelsOf (V := V) θ := by
  -- Step 1: Represent `B` as `modelsOf (φ₀ ⊓ L.infiniteSentence)` via López–Escobar.
  obtain ⟨φ₀, hφ₀⟩ := exists_modelsOf_eq_of_measurableSet_local hB hinv
  let φ : L.Sentenceω := φ₀ ⊓ L.infiniteSentence
  have hBφ : B = modelsOf (V := V) φ := by
    rw [hφ₀, modelsOf_inf, modelsOf_infiniteSentence_of_infinite, inter_univ]
  let P₀ : Set (Σ k, L.Relations k) := P ∩ φ.relationsIn
  let N₀ : Set (Σ k, L.Relations k) := N ∩ φ.relationsIn
  have hP₀ : P₀.Countable := φ.relationsIn_countable.mono inter_subset_right
  have hN₀ : N₀.Countable := φ.relationsIn_countable.mono inter_subset_right
  let g₀ : L →ᴸ L.sum L := LHom.sumInl
  let g₁ : L →ᴸ L.sum L := LHom.sumInr
  -- Step 2: Establish the doubled-language entailment on all structures via countable models.
  have hent : Sentenceω.Entails (g₀.onBoundedFormulaInf φ ⊓ relMonoSentence P₀ N₀ hP₀ hN₀)
      (g₁.onBoundedFormulaInf φ) := by
    rw [Sentenceω.entails_iff_countable.{u, v, w}]
    intro M iD _ _ hM
    obtain ⟨hφ₀M, hmonoM⟩ := SentenceInf.realize_inf.mp hM
    rw [realize_relMonoSentence_iff] at hmonoM
    let S₀ : L.Structure M := g₀.reduct M
    let S₁ : L.Structure M := g₁.reduct M
    let S₁' : L.Structure M := patchRelOutside φ.relationsIn S₀ S₁
    have hφS₀ : @SentenceInf.Realize L ℕ φ M S₀ :=
      (@LHom.realize_sentenceInf_onBoundedFormulaInf L (L.sum L) ℕ g₀ M S₀ iD
        (LHom.isExpansionOn_reduct g₀ M) φ).mp hφ₀M
    have hφ₀S₀ : @SentenceInf.Realize L ℕ φ₀ M S₀ :=
      (let _ : L.Structure M := S₀; SentenceInf.realize_inf.mp hφS₀).1
    have _ : Infinite M :=
      (@realize_infiniteSentence_iff L M S₀).mp
        (let _ : L.Structure M := S₀; SentenceInf.realize_inf.mp hφS₀).2
    obtain ⟨e⟩ := nonempty_equiv_of_countable (α := M) (β := V)
    have hcd : SignedConfigLe P N (@Equiv.encodeVia L M V S₀ e) (@Equiv.encodeVia L M V S₁' e) :=
      signedConfigLe_encodeVia_patchRelOutside S₀ S₁ e hmonoM.1 hmonoM.2
    have hcB : @Equiv.encodeVia L M V S₀ e ∈ B := by
      rw [hφ₀, mem_modelsOf]
      exact (@Equiv.realize_encodeVia L M V S₀ _ ℕ e φ₀).mpr hφ₀S₀
    have hdB : @Equiv.encodeVia L M V S₁' e ∈ B := hmono hcd hcB
    rw [hφ₀, mem_modelsOf] at hdB
    have hφ₀S₁' : @SentenceInf.Realize L ℕ φ₀ M S₁' :=
      (@Equiv.realize_encodeVia L M V S₁' _ ℕ e φ₀).mp hdB
    have hφS₁' : @SentenceInf.Realize L ℕ φ M S₁' := by
      let _ : L.Structure M := S₁'
      exact SentenceInf.realize_inf.mpr
        ⟨hφ₀S₁', (@realize_infiniteSentence_iff L M S₁').mpr ‹Infinite M›⟩
    exact (@LHom.realize_sentenceInf_onBoundedFormulaInf L (L.sum L) ℕ g₁ M S₁ iD
      (LHom.isExpansionOn_reduct g₁ M) φ).mpr ((realize_patchRelOutside_iff φ S₀ S₁).mp hφS₁')
  -- Step 3: Apply Lyndon's signed monotonicity theorem to obtain a `(P, N)`-bounded sentence `θ`.
  obtain ⟨θ, -, hθP, hθN, hφθ, hθφ⟩ :=
    (PaperLib.FirstOrder.Language.Sentenceω.exists_equiv_relationsInSigned_subset_iff φ ∅ P N).mpr
      fun M _ S S' _ hPS hNS hφS ↦ by
        let D : (L.sum L).Structure M := @sumStructure L L M S S'
        let _ : (L.sum L).Structure M := D
        have hExp₀ : @LHom.IsExpansionOn L (L.sum L) g₀ M S D :=
          @LHom.sumInl_isExpansionOn L L M S S'
        have hExp₁ : @LHom.IsExpansionOn L (L.sum L) g₁ M S' D :=
          @LHom.sumInr_isExpansionOn L L M S S'
        have hmonoD : @SentenceInf.Realize (L.sum L) ℕ (relMonoSentence P₀ N₀ hP₀ hN₀) M D :=
          realize_relMonoSentence_iff.mpr
            ⟨fun R hR xs hxs ↦ hPS R hR.1 xs hxs, fun R hR xs hxs ↦ hNS R hR.1 xs hxs⟩
        have hD := hent.realize M
          (SentenceInf.realize_inf.mpr
            ⟨(@LHom.realize_sentenceInf_onBoundedFormulaInf L (L.sum L) ℕ g₀ M S D hExp₀ φ).mpr
              hφS, hmonoD⟩)
        exact (@LHom.realize_sentenceInf_onBoundedFormulaInf L (L.sum L) ℕ g₁ M S' D hExp₁ φ).mp hD
  refine ⟨θ, hθP, hθN, ?_⟩
  rw [hBφ]
  ext c
  rw [mem_modelsOf, mem_modelsOf]
  let _ : L.Structure V := c.toStructure
  exact ⟨hφθ.realize V, hθφ.realize V⟩

/-- **Signed and monotone López–Escobar theorem (`List.TFAE`).** Over a countable relational
language `L` and any countably infinite carrier `V`, the following are equivalent for all symbol
budgets `P, N : Set (Σ n, L.Relations n)` and every subset `B : Set (RelationalConfiguration L V)`:
1. `B = modelsOf θ` for some `θ : L.Sentenceω` with `θ.positiveRelationsIn ⊆ P` and
   `θ.negativeRelationsIn ⊆ N`;
2. `B` is Borel, isomorphism invariant, and `(P, N)`-monotone;
3. both `B` and `Bᶜ` are analytic, `B` is isomorphism invariant, and `B` is `(P, N)`-monotone. -/
theorem exists_modelsOf_signed_tfae (P N : Set (Σ n, L.Relations n))
    (B : Set (RelationalConfiguration L V)) :
    List.TFAE
      [∃ θ : L.Sentenceω,
          θ.positiveRelationsIn ⊆ P ∧ θ.negativeRelationsIn ⊆ N ∧ B = modelsOf (V := V) θ,
        MeasurableSet B ∧ IsomorphismInvariant B ∧ IsSignedMonotone P N B,
        AnalyticSet B ∧ AnalyticSet Bᶜ ∧ IsomorphismInvariant B ∧ IsSignedMonotone P N B] := by
  tfae_have 1 → 2 := by
    rintro ⟨θ, hP, hN, rfl⟩
    exact ⟨measurableSet_modelsOf θ, isomorphismInvariant_modelsOf_local θ,
      isSignedMonotone_modelsOf hP hN⟩
  tfae_have 2 → 3 := fun ⟨hB, hinv, hmono⟩ ↦
    ⟨hB.analyticSet, hB.compl.analyticSet, hinv, hmono⟩
  tfae_have 3 → 2 := fun ⟨hB, hBc, hinv, hmono⟩ ↦ by
    obtain ⟨θ, rfl⟩ :=
      analyticSet_and_compl_and_isomorphismInvariant_iff_exists_modelsOf.mp ⟨hB, hBc, hinv⟩
    exact ⟨measurableSet_modelsOf θ, isomorphismInvariant_modelsOf_local θ, hmono⟩
  tfae_have 2 → 1 := fun ⟨hB, hinv, hmono⟩ ↦ exists_modelsOf_signed_of_measurableSet hB hinv hmono
  tfae_finish

/-- **Signed López–Escobar equivalence.** Over a countable relational language `L` and a countably
infinite carrier `V`, `B` is Borel, isomorphism invariant, and `(P, N)`-monotone if and only if
`B = modelsOf θ` for some `θ : L.Sentenceω` with `θ.positiveRelationsIn ⊆ P` and
`θ.negativeRelationsIn ⊆ N`. -/
theorem measurableSet_and_isSignedMonotone_iff_exists_modelsOf
    {P N : Set (Σ n, L.Relations n)} {B : Set (RelationalConfiguration L V)} :
    MeasurableSet B ∧ IsomorphismInvariant B ∧ IsSignedMonotone P N B ↔
      ∃ θ : L.Sentenceω,
        θ.positiveRelationsIn ⊆ P ∧ θ.negativeRelationsIn ⊆ N ∧ B = modelsOf (V := V) θ :=
  (exists_modelsOf_signed_tfae P N B).out 2 1

/-- **Positive (monotone) López–Escobar theorem.** Over a countable relational language `L` and a
countably infinite carrier `V`, a subset `B : Set (RelationalConfiguration L V)` is Borel,
isomorphism invariant, and an upper set (`IsUpperSet B`) if and only if `B = modelsOf θ` for some
relationally positive sentence `θ : L.Sentenceω` (`θ.negativeRelationsIn = ∅`). -/
theorem measurableSet_and_isUpperSet_iff_exists_negativeRelationsIn_eq_empty
    {B : Set (RelationalConfiguration L V)} :
    MeasurableSet B ∧ IsomorphismInvariant B ∧ IsUpperSet B ↔
      ∃ θ : L.Sentenceω, θ.negativeRelationsIn = ∅ ∧ B = modelsOf (V := V) θ := by
  rw [← isSignedMonotone_univ_empty_iff, measurableSet_and_isSignedMonotone_iff_exists_modelsOf]
  exact exists_congr fun θ ↦ by simp

/-- **Negative (antitone) López–Escobar theorem.** Over a countable relational language `L` and a
countably infinite carrier `V`, a subset `B : Set (RelationalConfiguration L V)` is Borel,
isomorphism invariant, and a lower set (`IsLowerSet B`) if and only if `B = modelsOf θ` for some
relationally negative sentence `θ : L.Sentenceω` (`θ.positiveRelationsIn = ∅`). -/
theorem measurableSet_and_isLowerSet_iff_exists_positiveRelationsIn_eq_empty
    {B : Set (RelationalConfiguration L V)} :
    MeasurableSet B ∧ IsomorphismInvariant B ∧ IsLowerSet B ↔
      ∃ θ : L.Sentenceω, θ.positiveRelationsIn = ∅ ∧ B = modelsOf (V := V) θ := by
  rw [← isSignedMonotone_empty_univ_iff, measurableSet_and_isSignedMonotone_iff_exists_modelsOf]
  exact exists_congr fun θ ↦ by simp

end SignedMonotoneLopezEscobar

/-! ### Nontrivial positive, non-invariance, and polarity-obstruction witnesses on `ℕ` -/

section GraphWitnesses

/-- The strictly positive sentence `∀ x, adj(x, x)` over `FirstOrder.Language.graph` axiomatizing
reflexive binary relations. -/
def graphReflexiveSentence : Language.graph.Sentenceω :=
  (BoundedFormulaInf.rel Language.adj (fun _ ↦ Term.var (Sum.inr (0 : Fin 1)))).all

/-- `graphReflexiveSentence` has no negative relation occurrences. -/
@[simp]
theorem negativeRelationsIn_graphReflexiveSentence :
    graphReflexiveSentence.negativeRelationsIn = ∅ := by
  simp [graphReflexiveSentence]

/-- Semantic satisfaction of `graphReflexiveSentence` on any `Language.graph`-structure. -/
theorem realize_graphReflexiveSentence {M : Type w} [Language.graph.Structure M] :
    SentenceInf.Realize graphReflexiveSentence M ↔
      ∀ x : M, Structure.RelMap Language.adj ![x, x] := by
  simp only [graphReflexiveSentence, SentenceInf.realize_def, FormulaInf.realize_def,
    BoundedFormulaInf.realize_all, BoundedFormulaInf.realize_rel, Term.realize_var, Sum.elim_inr,
    Fin.snoc_zero]
  refine forall_congr' fun x ↦ Iff.of_eq (congrArg (Structure.RelMap Language.adj) ?_)
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl

/-- On every vertex carrier `V`, `modelsOf graphReflexiveSentence` is the set of configurations
satisfying `c.eval (atom Language.adj ![v, v]) = true` at every vertex `v : V`. -/
theorem modelsOf_graphReflexiveSentence {V : Type w} :
    modelsOf (V := V) graphReflexiveSentence =
      {c : RelationalConfiguration Language.graph V |
        ∀ v : V, c.eval (atom Language.adj ![v, v]) = true} := by
  ext c
  let _ : Language.graph.Structure V := c.toStructure
  rw [mem_modelsOf, realize_graphReflexiveSentence]
  simp only [toStructure_relMap, mem_ofPred_eq]

/-- **Positive witness on `ℕ`.** The class of reflexive graph configurations on `ℕ` is a nonempty
proper Borel isomorphism-invariant upper set realized as `modelsOf graphReflexiveSentence` with
`graphReflexiveSentence.negativeRelationsIn = ∅`. -/
theorem exists_nontrivial_invariant_borel_upperSet_modelsOf_graph :
    ∃ B : Set (RelationalConfiguration Language.graph ℕ),
      B.Nonempty ∧ B ≠ Set.univ ∧ MeasurableSet B ∧ IsomorphismInvariant B ∧ IsUpperSet B ∧
        B = {c | ∀ n : ℕ, c.eval (atom Language.adj ![n, n]) = true} ∧
        ∃ θ : Language.graph.Sentenceω, θ.negativeRelationsIn = ∅ ∧ B = modelsOf (V := ℕ) θ := by
  refine ⟨modelsOf (V := ℕ) graphReflexiveSentence, ?_, ?_,
    measurableSet_modelsOf graphReflexiveSentence,
    isomorphismInvariant_modelsOf_local graphReflexiveSentence,
    isUpperSet_modelsOf_of_negativeRelationsIn_eq_empty negativeRelationsIn_graphReflexiveSentence,
    modelsOf_graphReflexiveSentence, graphReflexiveSentence,
    negativeRelationsIn_graphReflexiveSentence, rfl⟩
  · rw [modelsOf_graphReflexiveSentence]
    exact ⟨mk fun _ ↦ true, fun _ ↦ eval_mk _ _⟩
  · rw [modelsOf_graphReflexiveSentence]
    intro huniv
    have hfalse : mk (fun _ ↦ false) ∈
        {c : RelationalConfiguration Language.graph ℕ |
          ∀ n : ℕ, c.eval (atom Language.adj ![n, n]) = true} :=
      huniv ▸ mem_univ _
    have h0 := hfalse 0
    rw [eval_mk] at h0
    exact Bool.false_ne_true h0

@[instance_reducible]
private def singleDirectedEdgeStructureNat : Language.graph.Structure ℕ where
  RelMap | .adj, x => x 0 = 0 ∧ x 1 = 1

/-- The directed-edge clopen cylinder `{c | c.eval (atom Language.adj ![0, 1]) = true}` on `ℕ` is
not equal to `modelsOf θ` for any branching type `ι` and any `θ : Language.graph.SentenceInf ι`. -/
theorem ne_modelsOf_setOf_eval_atom_adj_zero_one_nat {ι : Type uι}
    (θ : Language.graph.SentenceInf ι) :
    {c : RelationalConfiguration Language.graph ℕ |
        c.eval (atom Language.adj ![0, 1]) = true} ≠
      modelsOf θ := by
  classical
  intro heq
  have hinv : IsomorphismInvariant
      {c : RelationalConfiguration Language.graph ℕ |
        c.eval (atom Language.adj ![0, 1]) = true} :=
    heq ▸ isomorphismInvariant_modelsOf_local θ
  let _ : Language.graph.Structure ℕ := singleDirectedEdgeStructureNat
  let c₀ : RelationalConfiguration Language.graph ℕ := ofStructure Language.graph ℕ
  have hc₀ : c₀ ∈ {c : RelationalConfiguration Language.graph ℕ |
      c.eval (atom Language.adj ![0, 1]) = true} := by
    change (ofStructure Language.graph ℕ).eval (atom Language.adj ![0, 1]) = true
    rw [eval_ofStructure, decide_eq_true_eq]
    exact ⟨rfl, rfl⟩
  have hswap := (hinv.mem_iff (isoSetoid_perm_smul (Equiv.swap (0 : ℕ) 1) c₀)).mp hc₀
  change ((Equiv.swap (0 : ℕ) 1) • c₀).eval (atom Language.adj ![0, 1]) = true at hswap
  rw [eval_perm_smul, Atom.map_atom, eval_ofStructure, decide_eq_true_eq] at hswap
  exact Nat.one_ne_zero hswap.1

/-- **Non-invariance obstruction witness on `ℕ`.** The clopen cylinder
`{c | c.eval (atom Language.adj ![0, 1]) = true}` on `ℕ` is a nonempty proper Borel upper set that
equals `modelsOf θ` for no sentence `θ : Language.graph.Sentenceω`. -/
theorem exists_measurableSet_isUpperSet_not_exists_modelsOf_graph :
    ∃ B : Set (RelationalConfiguration Language.graph ℕ),
      B.Nonempty ∧ B ≠ Set.univ ∧ MeasurableSet B ∧ IsUpperSet B ∧
        B = {c | c.eval (atom Language.adj ![0, 1]) = true} ∧
        ¬ ∃ θ : Language.graph.Sentenceω, B = modelsOf (V := ℕ) θ := by
  let C : Set (RelationalConfiguration Language.graph ℕ) :=
    {c | c.eval (atom Language.adj ![0, 1]) = true}
  refine ⟨C, ⟨mk fun _ ↦ true, eval_mk _ _⟩, ?_,
    measurableSet_setOf_eval (atom Language.adj ![(0 : ℕ), 1]) true, ?_, rfl, ?_⟩
  · intro huniv
    have hfalse : mk (fun _ ↦ false) ∈ C := huniv ▸ mem_univ _
    rw [mem_ofPred_eq, eval_mk] at hfalse
    exact Bool.false_ne_true hfalse
  · intro c d hcd hc
    exact le_iff_forall_eval_eq_true.mp hcd (atom Language.adj ![0, 1]) hc
  · rintro ⟨θ, hCθ⟩
    exact ne_modelsOf_setOf_eval_atom_adj_zero_one_nat θ hCθ

/-- On every vertex carrier `V`, `modelsOf graphLooplessSentence` is a lower set in the pointwise
configuration order. -/
theorem isLowerSet_modelsOf_graphLooplessSentence {V : Type w} :
    IsLowerSet (modelsOf (V := V) graphLooplessSentence) :=
  isLowerSet_modelsOf_of_positiveRelationsIn_eq_empty positiveRelationsIn_graphLooplessSentence

private theorem mk_false_mem_modelsOf_graphLooplessSentence {V : Type w} :
    mk (fun _ ↦ false) ∈ modelsOf (V := V) graphLooplessSentence := by
  let c₀ : RelationalConfiguration Language.graph V := mk fun _ ↦ false
  let _ : Language.graph.Structure V := c₀.toStructure
  rw [mem_modelsOf, graphLooplessSentence_def, SentenceInf.realize_def, FormulaInf.realize_def,
    BoundedFormulaInf.realize_all]
  intro v
  rw [BoundedFormulaInf.realize_not, BoundedFormulaInf.realize_rel, toStructure_relMap]
  simp

private theorem mk_true_notMem_modelsOf_graphLooplessSentence {V : Type w} [Nonempty V] :
    mk (fun _ ↦ true) ∉ modelsOf (V := V) graphLooplessSentence := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let c₁ : RelationalConfiguration Language.graph V := mk fun _ ↦ true
  let _ : Language.graph.Structure V := c₁.toStructure
  rw [mem_modelsOf, graphLooplessSentence_def, SentenceInf.realize_def, FormulaInf.realize_def,
    BoundedFormulaInf.realize_all]
  intro hall
  have hv := hall v₀
  rw [BoundedFormulaInf.realize_not, BoundedFormulaInf.realize_rel, toStructure_relMap] at hv
  exact hv (eval_mk _ _)

/-- On every nonempty carrier `V`, `modelsOf graphLooplessSentence` is not an upper set in the
pointwise configuration order. -/
theorem not_isUpperSet_modelsOf_graphLooplessSentence {V : Type w} [Nonempty V] :
    ¬ IsUpperSet (modelsOf (V := V) graphLooplessSentence) := by
  intro hup
  have hle : (mk fun _ ↦ false : RelationalConfiguration Language.graph V) ≤ mk fun _ ↦ true :=
    le_iff_forall_eval_eq_true.mpr fun _ _ ↦ eval_mk _ _
  exact mk_true_notMem_modelsOf_graphLooplessSentence
    (hup hle mk_false_mem_modelsOf_graphLooplessSentence)

/-- **Polarity obstruction on `ℕ`.** The loopless model class
`modelsOf (V := ℕ) graphLooplessSentence` is not equal to `modelsOf (V := ℕ) θ` for any
relationally positive sentence `θ : Language.graph.Sentenceω` (`θ.negativeRelationsIn = ∅`). -/
theorem not_exists_negativeRelationsIn_eq_empty_modelsOf_graphLooplessSentence_nat :
    ¬ ∃ θ : Language.graph.Sentenceω,
      θ.negativeRelationsIn = ∅ ∧
        modelsOf (V := ℕ) graphLooplessSentence = modelsOf (V := ℕ) θ := by
  rintro ⟨θ, hθneg, heq⟩
  exact not_isUpperSet_modelsOf_graphLooplessSentence
    (measurableSet_and_isUpperSet_iff_exists_negativeRelationsIn_eq_empty.mpr ⟨θ, hθneg, heq⟩).2.2

/-- **Polarity-obstruction witness summary on `ℕ`.** There exists a nonempty proper Borel
isomorphism-invariant lower set in `RelationalConfiguration Language.graph ℕ` (namely
`modelsOf graphLooplessSentence`) that fails `IsUpperSet` and equals `modelsOf θ` for no sentence
`θ : Language.graph.Sentenceω` with `θ.negativeRelationsIn = ∅`. -/
theorem exists_invariant_borel_isLowerSet_not_positive_modelsOf_graph :
    ∃ B : Set (RelationalConfiguration Language.graph ℕ),
      B.Nonempty ∧ B ≠ Set.univ ∧ MeasurableSet B ∧ IsomorphismInvariant B ∧
        IsLowerSet B ∧ ¬ IsUpperSet B ∧
        ¬ ∃ θ : Language.graph.Sentenceω,
          θ.negativeRelationsIn = ∅ ∧ B = modelsOf (V := ℕ) θ :=
  ⟨modelsOf (V := ℕ) graphLooplessSentence,
    ⟨mk fun _ ↦ false, mk_false_mem_modelsOf_graphLooplessSentence⟩,
    fun huniv ↦ mk_true_notMem_modelsOf_graphLooplessSentence (huniv ▸ mem_univ _),
    measurableSet_modelsOf graphLooplessSentence,
    isomorphismInvariant_modelsOf_local graphLooplessSentence,
    isLowerSet_modelsOf_graphLooplessSentence,
    not_isUpperSet_modelsOf_graphLooplessSentence,
    not_exists_negativeRelationsIn_eq_empty_modelsOf_graphLooplessSentence_nat⟩

end GraphWitnesses

end PaperLib.RelationalConfiguration
