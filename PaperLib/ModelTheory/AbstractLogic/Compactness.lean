module

public import PaperLib.ModelTheory.AbstractLogic.Regular.Defs

import PaperLib.ModelTheory.AbstractLogic.PairCoding
import PaperLib.ModelTheory.BackAndForth.RelationalBridge
import TauCeti.ModelTheory.ModelExistence.CountableModel

/-!
# Compactness, Countable Compactness, Löwenheim–Skolem, and Karp Properties

This module develops the semantic model-existence and back-and-forth metatheorems for abstract
model-theoretic logics (`FirstOrder.Language.AbstractLogic`):

1. **Metatheoretic `Prop`-Classes (`\label{def:al_cmp_properties}`)**: full compactness
   (`AbstractLogic.IsCompact`), countable compactness (`AbstractLogic.IsCountablyCompact`),
   sentence-level and theory-level countable downward Löwenheim–Skolem properties
   (`AbstractLogic.HasCountableDLS`, `AbstractLogic.HasTheoryCountableDLS`), and the Karp
   back-and-forth property (`AbstractLogic.HasKarpProperty`).
2. **Hierarchy, Sequence Compactness, and Finitary Entailment
   (`\label{thm:al_cmp_hierarchy_entailment}`)**: full compactness implies countable compactness,
   theory-level $\mathrm{DLS}_{\aleph_0}$ implies sentence-level $\mathrm{DLS}_{\aleph_0}$,
   countable compactness is equivalent to sequence compactness over `ℕ`, and negation-closed
   compact (or countably compact) logics have finitary semantic entailment.
3. **Expressive Invariance (`\label{thm:al_cmp_expressive_invariance}`)**: downward transfer of
   `HasKarpProperty` along `ExpressivelyLe` and full invariance of all five metatheoretic classes
   across `ExpressivelyEquiv`.
4. **From Regularity, Finite Occurrence, and $\mathrm{DLS}_{\aleph_0}$ to Karp
   (`\label{thm:al_cmp_regular_dls_karp}`)**: every regular abstract logic satisfying finite
   occurrence and `HasCountableDLS` satisfies `HasKarpProperty`, proved via finite-sublanguage
   descent, two-structure back-and-forth coding (`bfPairSentence`), and countable Karp rigidity.
5. **Profiles of Canonical Logics and Nontrivial Separations
   (`\label{thm:al_cmp_canonical_profiles}`)**: metatheoretic profiles and strict counterexamples
   for `AbstractLogic.firstOrder`, `AbstractLogic.infinitary`, `AbstractLogic.omega1`, and
   `AbstractLogic.cardLogic`.

## Main declarations

- `FirstOrder.Language.AbstractLogic.IsCompact`,
  `FirstOrder.Language.AbstractLogic.IsCountablyCompact`,
  `FirstOrder.Language.AbstractLogic.HasCountableDLS`,
  `FirstOrder.Language.AbstractLogic.HasTheoryCountableDLS`,
  `FirstOrder.Language.AbstractLogic.HasKarpProperty`
- `FirstOrder.Language.AbstractLogic.instIsCountablyCompactOfIsCompact`,
  `FirstOrder.Language.AbstractLogic.instHasCountableDLSOfHasTheoryCountableDLS`,
  `FirstOrder.Language.AbstractLogic.isCountablyCompact_iff_seq`,
  `FirstOrder.Language.AbstractLogic.entails_iff_exists_neg_not_isSatisfiable`,
  `FirstOrder.Language.AbstractLogic.entails_iff_exists_finite_entails`,
  `FirstOrder.Language.AbstractLogic.entails_iff_exists_finite_entails_of_countable`
- `FirstOrder.Language.AbstractLogic.ExpressivelyLe.hasKarpProperty`,
  `FirstOrder.Language.AbstractLogic.ExpressivelyEquiv.isCompact_iff`,
  `FirstOrder.Language.AbstractLogic.ExpressivelyEquiv.isCountablyCompact_iff`,
  `FirstOrder.Language.AbstractLogic.ExpressivelyEquiv.hasCountableDLS_iff`,
  `FirstOrder.Language.AbstractLogic.ExpressivelyEquiv.hasTheoryCountableDLS_iff`,
  `FirstOrder.Language.AbstractLogic.ExpressivelyEquiv.hasKarpProperty_iff`
- `AbstractLogic.hasKarpProperty_of_isRegular_of_hasFiniteOccurrence_of_hasCountableDLS`
- `FirstOrder.Language.AbstractLogic.instIsCompactFirstOrder`,
  `FirstOrder.Language.AbstractLogic.instIsCountablyCompactFirstOrder`,
  `FirstOrder.Language.AbstractLogic.instHasTheoryCountableDLSFirstOrder`,
  `FirstOrder.Language.AbstractLogic.instHasCountableDLSFirstOrder`,
  `FirstOrder.Language.AbstractLogic.instHasKarpPropertyFirstOrder`,
  `FirstOrder.Language.AbstractLogic.instHasKarpPropertyInfinitary`,
  `FirstOrder.Language.AbstractLogic.instHasKarpPropertyOmega1`,
  `FirstOrder.Language.AbstractLogic.instHasTheoryCountableDLSOmega1`,
  `FirstOrder.Language.AbstractLogic.instHasCountableDLSOmega1`,
  `FirstOrder.Language.AbstractLogic.not_isCountablyCompact_omega1`,
  `FirstOrder.Language.AbstractLogic.not_isCompact_omega1`,
  `FirstOrder.Language.AbstractLogic.not_hasCountableDLS_cardLogic`,
  `FirstOrder.Language.AbstractLogic.not_hasKarpProperty_cardLogic`
-/

@[expose] public section

open Cardinal FirstOrder

namespace FirstOrder.Language

universe u v w s s₁ s₂ uι

namespace AbstractLogic

/-! ### 1. Metatheoretic `Prop`-Classes on `AbstractLogic` -/

/-- Full compactness of an abstract logic `ℒ`: every finitely satisfiable `ℒ`-theory over any
signature `L` is satisfiable in `Type w`. -/
class IsCompact (ℒ : AbstractLogic.{u, v, w, s}) : Prop where
  /-- Every finitely satisfiable `ℒ`-theory has a nonempty model in `Type w`. -/
  isSatisfiable_of_isFinitelySatisfiable :
    ∀ {L : Language.{u, v}} {T : ℒ.Theory L}, ℒ.IsFinitelySatisfiable T → ℒ.IsSatisfiable T

/-- Countable ($\omega$-)compactness of an abstract logic `ℒ`: every countable finitely satisfiable
`ℒ`-theory over any signature `L` is satisfiable in `Type w`. -/
class IsCountablyCompact (ℒ : AbstractLogic.{u, v, w, s}) : Prop where
  /-- Every countable finitely satisfiable `ℒ`-theory has a nonempty model in `Type w`. -/
  isSatisfiable_of_countable_of_isFinitelySatisfiable :
    ∀ {L : Language.{u, v}} {T : ℒ.Theory L},
      T.Countable → ℒ.IsFinitelySatisfiable T → ℒ.IsSatisfiable T

/-- Sentence-level countable downward Löwenheim–Skolem property ($\mathrm{DLS}_{\aleph_0}$) of an
abstract logic `ℒ`: over any signature with countably many function and relation symbols across all
arities, every satisfiable singleton `{φ}` has a countable nonempty model in `Type w`. -/
class HasCountableDLS (ℒ : AbstractLogic.{u, v, w, s}) : Prop where
  /-- Existence of a countable nonempty model in `Type w` for any satisfiable sentence over a
  countable signature. -/
  exists_countable_model :
    ∀ {L : Language.{u, v}} [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)]
      (φ : ℒ.Sentence L), ℒ.IsSatisfiable ({φ} : ℒ.Theory L) →
        ∃ (M : Type w) (S : L.Structure M),
          Countable M ∧ Nonempty M ∧ @AbstractLogic.Realize ℒ L M S φ

/-- Theory-level countable downward Löwenheim–Skolem property of an abstract logic `ℒ`: over any
signature with countably many function and relation symbols across all arities, every countable
satisfiable `ℒ`-theory has a countable nonempty model in `Type w`. -/
class HasTheoryCountableDLS (ℒ : AbstractLogic.{u, v, w, s}) : Prop where
  /-- Existence of a countable nonempty model in `Type w` for any countable satisfiable `ℒ`-theory
  over a countable signature. -/
  exists_countable_theory_model :
    ∀ {L : Language.{u, v}} [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)]
      {T : ℒ.Theory L}, T.Countable → ℒ.IsSatisfiable T →
        ∃ (M : Type w) (S : L.Structure M),
          Countable M ∧ Nonempty M ∧ @AbstractLogic.ModelsTheory ℒ L M S T

/-- The Karp (back-and-forth invariance) property of an abstract logic `ℒ`: over every signature
`L`, potentially isomorphic `L`-structures in `Type w` satisfy the same `ℒ`-sentences. -/
class HasKarpProperty (ℒ : AbstractLogic.{u, v, w, s}) : Prop where
  /-- Potential isomorphism implies `ℒ`-equivalence of structures. -/
  equiv_of_potentialIso :
    ∀ {L : Language.{u, v}} {M N : Type w} [L.Structure M] [L.Structure N],
      TauCeti.PotentialIso (L := L) M N → ℒ.Equiv (L := L) M N

section MetatheoreticClassAPI

variable {ℒ : AbstractLogic.{u, v, w, s}} {L : Language.{u, v}}

/-- Characterization of `AbstractLogic.IsCompact` via finite satisfiability implying
satisfiability. -/
@[grind =] theorem isCompact_iff :
    ℒ.IsCompact ↔
      ∀ {L : Language.{u, v}} {T : ℒ.Theory L}, ℒ.IsFinitelySatisfiable T → ℒ.IsSatisfiable T :=
  ⟨fun h ↦ h.isSatisfiable_of_isFinitelySatisfiable, fun h ↦ ⟨h⟩⟩

/-- Full compactness is equivalent to bidirectional agreement of satisfiability and finite
satisfiability across all signatures and theories. -/
theorem isCompact_iff_forall_iff :
    ℒ.IsCompact ↔
      ∀ {L : Language.{u, v}} (T : ℒ.Theory L), ℒ.IsSatisfiable T ↔ ℒ.IsFinitelySatisfiable T :=
  ⟨fun h _ _ ↦ ⟨IsSatisfiable.isFinitelySatisfiable, h.isSatisfiable_of_isFinitelySatisfiable⟩,
    fun h ↦ ⟨fun hT ↦ (h _).mpr hT⟩⟩

/-- In any compact abstract logic, an `ℒ`-theory is satisfiable if and only if it is finitely
satisfiable. -/
theorem isSatisfiable_iff_isFinitelySatisfiable [ℒ.IsCompact] {T : ℒ.Theory L} :
    ℒ.IsSatisfiable T ↔ ℒ.IsFinitelySatisfiable T :=
  ⟨IsSatisfiable.isFinitelySatisfiable, IsCompact.isSatisfiable_of_isFinitelySatisfiable⟩

/-- Characterization of `AbstractLogic.IsCountablyCompact` for countable finitely satisfiable
theories. -/
@[grind =] theorem isCountablyCompact_iff :
    ℒ.IsCountablyCompact ↔
      ∀ {L : Language.{u, v}} {T : ℒ.Theory L},
        T.Countable → ℒ.IsFinitelySatisfiable T → ℒ.IsSatisfiable T :=
  ⟨fun h ↦ h.isSatisfiable_of_countable_of_isFinitelySatisfiable, fun h ↦ ⟨h⟩⟩

/-- Countable compactness is equivalent to bidirectional agreement of satisfiability and finite
satisfiability across all signatures and countable theories. -/
theorem isCountablyCompact_iff_forall_iff :
    ℒ.IsCountablyCompact ↔
      ∀ {L : Language.{u, v}} {T : ℒ.Theory L},
        T.Countable → (ℒ.IsSatisfiable T ↔ ℒ.IsFinitelySatisfiable T) :=
  ⟨fun h _ _ hT ↦
      ⟨IsSatisfiable.isFinitelySatisfiable,
        h.isSatisfiable_of_countable_of_isFinitelySatisfiable hT⟩,
    fun h ↦ ⟨fun hT hfsat ↦ (h hT).mpr hfsat⟩⟩

/-- In any countably compact abstract logic, a countable `ℒ`-theory is satisfiable if and only if
it is finitely satisfiable. -/
theorem isSatisfiable_iff_isFinitelySatisfiable_of_countable [ℒ.IsCountablyCompact]
    {T : ℒ.Theory L} (hT : T.Countable) :
    ℒ.IsSatisfiable T ↔ ℒ.IsFinitelySatisfiable T :=
  ⟨IsSatisfiable.isFinitelySatisfiable,
    IsCountablyCompact.isSatisfiable_of_countable_of_isFinitelySatisfiable hT⟩

/-- Characterization of `AbstractLogic.HasCountableDLS` via countable models of satisfiable
sentences over countable signatures. -/
@[grind =] theorem hasCountableDLS_iff :
    ℒ.HasCountableDLS ↔
      ∀ {L : Language.{u, v}} [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)]
        (φ : ℒ.Sentence L), ℒ.IsSatisfiable ({φ} : ℒ.Theory L) →
          ∃ (M : Type w) (S : L.Structure M),
            Countable M ∧ Nonempty M ∧ @AbstractLogic.Realize ℒ L M S φ :=
  ⟨fun h ↦ h.exists_countable_model, fun h ↦ ⟨h⟩⟩

namespace HasCountableDLS

/-- Convenience form of `HasCountableDLS`: any sentence `φ` realized in a nonempty `L`-structure
`M : Type w` over a countable signature has a countable nonempty model in `Type w`. -/
theorem exists_countable_of_realize [ℒ.HasCountableDLS]
    [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)] (M : Type w)
    [L.Structure M] [Nonempty M] {φ : ℒ.Sentence L} (hφ : ℒ.Realize M φ) :
    ∃ (M₀ : Type w) (S₀ : L.Structure M₀),
      Countable M₀ ∧ Nonempty M₀ ∧ @AbstractLogic.Realize ℒ L M₀ S₀ φ :=
  HasCountableDLS.exists_countable_model φ
    ((ℒ.modelsTheory_singleton M φ).mpr hφ).isSatisfiable

end HasCountableDLS

/-- Characterization of `AbstractLogic.HasTheoryCountableDLS` via countable models of countable
satisfiable theories over countable signatures. -/
@[grind =] theorem hasTheoryCountableDLS_iff :
    ℒ.HasTheoryCountableDLS ↔
      ∀ {L : Language.{u, v}} [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)]
        {T : ℒ.Theory L}, T.Countable → ℒ.IsSatisfiable T →
          ∃ (M : Type w) (S : L.Structure M),
            Countable M ∧ Nonempty M ∧ @AbstractLogic.ModelsTheory ℒ L M S T :=
  ⟨fun h ↦ h.exists_countable_theory_model, fun h ↦ ⟨h⟩⟩

/-- Characterization of `AbstractLogic.HasKarpProperty` via invariance under
`TauCeti.PotentialIso`. -/
@[grind =] theorem hasKarpProperty_iff :
    ℒ.HasKarpProperty ↔
      ∀ {L : Language.{u, v}} {M N : Type w} [L.Structure M] [L.Structure N],
        TauCeti.PotentialIso (L := L) M N → ℒ.Equiv (L := L) M N :=
  ⟨fun h ↦ h.equiv_of_potentialIso, fun h ↦ ⟨h⟩⟩

end MetatheoreticClassAPI

/-! ### 2. Hierarchy, Sequence Compactness, and Finitary Entailment -/

section HierarchyAndEntailment

variable {ℒ : AbstractLogic.{u, v, w, s}} {L : Language.{u, v}}

/-- Every compact abstract logic is countably compact. -/
instance instIsCountablyCompactOfIsCompact [ℒ.IsCompact] : ℒ.IsCountablyCompact where
  isSatisfiable_of_countable_of_isFinitelySatisfiable _ hfsat :=
    IsCompact.isSatisfiable_of_isFinitelySatisfiable hfsat

/-- Theory-level countable downward Löwenheim–Skolem implies sentence-level
`HasCountableDLS`. -/
instance instHasCountableDLSOfHasTheoryCountableDLS [ℒ.HasTheoryCountableDLS] :
    ℒ.HasCountableDLS where
  exists_countable_model {L'} _ _ φ hsat := by
    obtain ⟨M, S, hcnt, hne, hM⟩ :=
      HasTheoryCountableDLS.exists_countable_theory_model (Set.countable_singleton φ) hsat
    exact ⟨M, S, hcnt, hne, (@modelsTheory_singleton ℒ L' M S φ).mp hM⟩

/-- Countable compactness is equivalent to sequence compactness over `ℕ`: every sequence of
sentences whose finite initial segments are satisfiable has a simultaneous nonempty model. -/
theorem isCountablyCompact_iff_seq :
    ℒ.IsCountablyCompact ↔
      ∀ {L : Language.{u, v}} (φs : ℕ → ℒ.Sentence L),
        (∀ N : ℕ, ∃ (M : Type w) (S : L.Structure M),
          Nonempty M ∧ ∀ k < N, @AbstractLogic.Realize ℒ L M S (φs k)) →
        ∃ (M : Type w) (S : L.Structure M),
          Nonempty M ∧ ∀ n : ℕ, @AbstractLogic.Realize ℒ L M S (φs n) := by
  classical
  constructor
  · intro hcc L φs hinit
    have hfsat : ℒ.IsFinitelySatisfiable (Set.range φs) := by
      refine (isFinitelySatisfiable_iff_finset (ℒ := ℒ)).mpr fun T₀ hT₀ ↦ ?_
      let idx : T₀ → ℕ := fun x ↦ (hT₀ x.2).choose
      have hidx : ∀ x : T₀, φs (idx x) = x.1 := fun x ↦ (hT₀ x.2).choose_spec
      let N : ℕ := Finset.univ.sup idx + 1
      obtain ⟨M, S, hne, hM⟩ := hinit N
      refine ⟨M, S, hne, fun ψ hψ ↦ ?_⟩
      let x : T₀ := ⟨ψ, hψ⟩
      have hlt : idx x < N := Nat.lt_succ_of_le (Finset.le_sup (f := idx) (Finset.mem_univ x))
      have hreal : @AbstractLogic.Realize ℒ L M S (φs (idx x)) := hM (idx x) hlt
      rwa [hidx x] at hreal
    obtain ⟨M, S, hne, hM⟩ :=
      hcc.isSatisfiable_of_countable_of_isFinitelySatisfiable (Set.countable_range φs) hfsat
    exact ⟨M, S, hne, fun n ↦ hM (φs n) (Set.mem_range_self n)⟩
  · refine fun hseq ↦ ⟨fun {L' T} hT hfsat ↦ ?_⟩
    rcases T.eq_empty_or_nonempty with rfl | hneT
    · exact ℒ.isSatisfiable_empty L'
    · obtain ⟨φs, rfl⟩ := hT.exists_eq_range hneT
      have hinit : ∀ N : ℕ, ∃ (M : Type w) (S : L'.Structure M),
          Nonempty M ∧ ∀ k < N, @AbstractLogic.Realize ℒ L' M S (φs k) := fun N ↦ by
        let T₀ : Set (ℒ.Sentence L') := φs '' {k : ℕ | k < N}
        have hfin : T₀.Finite := (Set.finite_lt_nat N).image φs
        have hsub : T₀ ⊆ Set.range φs := Set.image_subset_range φs _
        obtain ⟨M, S, hne, hM⟩ := hfsat T₀ hfin hsub
        exact ⟨M, S, hne, fun k hk ↦ hM (φs k) ⟨k, hk, rfl⟩⟩
      obtain ⟨M, S, hne, hM⟩ := hseq φs hinit
      refine ⟨M, S, hne, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact hM n

/-- Refutation characterization of semantic entailment in a negation-closed abstract logic `ℒ`:
`T` entails `φ` if and only if `φ` admits a semantic negation `ψ` with `insert ψ T`
unsatisfiable. -/
theorem entails_iff_exists_neg_not_isSatisfiable [ℒ.IsNegationClosed] {T : ℒ.Theory L}
    {φ : ℒ.Sentence L} :
    ℒ.Entails T φ ↔
      ∃ ψ : ℒ.Sentence L,
        (∀ (M : Type w) [L.Structure M], ℒ.Realize M ψ ↔ ¬ ℒ.Realize M φ) ∧
          ¬ ℒ.IsSatisfiable (insert ψ T) := by
  obtain ⟨ψ, hψ⟩ := IsNegationClosed.exists_neg (ℒ := ℒ) φ
  refine ⟨fun hent ↦ ⟨ψ, hψ, ?_⟩, fun ⟨ψ', hψ', hunsat⟩ M _ _ hM ↦ ?_⟩
  · rintro ⟨M, S, hne, hM⟩
    let : L.Structure M := S
    let : Nonempty M := hne
    obtain ⟨hMψ, hMT⟩ := (ℒ.modelsTheory_insert M ψ T).mp hM
    exact (hψ M).mp hMψ (hent M hMT)
  · by_contra hnot
    exact hunsat ((ℒ.modelsTheory_insert M ψ' T).mpr ⟨(hψ' M).mpr hnot, hM⟩).isSatisfiable

private theorem exists_finite_entails_of_not_isFinitelySatisfiable_insert {T : ℒ.Theory L}
    {φ ψ : ℒ.Sentence L}
    (hψ : ∀ (M : Type w) [L.Structure M], ℒ.Realize M ψ ↔ ¬ ℒ.Realize M φ)
    (hunsat : ¬ ℒ.IsFinitelySatisfiable (insert ψ T)) :
    ∃ T₀ : Set (ℒ.Sentence L), T₀.Finite ∧ T₀ ⊆ T ∧ ℒ.Entails T₀ φ := by
  rw [isFinitelySatisfiable_iff] at hunsat
  push Not at hunsat
  obtain ⟨T₁, hT₁fin, hT₁sub, hT₁unsat⟩ := hunsat
  refine ⟨T₁ \ {ψ}, hT₁fin.sdiff,
    Set.sdiff_subset_iff.mpr (by simpa [Set.singleton_union] using hT₁sub), fun M _ _ hM ↦ ?_⟩
  by_contra hnot
  have hsub₁ : T₁ ⊆ insert ψ (T₁ \ {ψ}) := fun θ hθ ↦ by
    rcases eq_or_ne θ ψ with rfl | hθψ
    · exact Set.mem_insert θ (T₁ \ {θ})
    · exact Set.mem_insert_of_mem ψ ⟨hθ, hθψ⟩
  have hMins : ℒ.ModelsTheory M (insert ψ (T₁ \ {ψ})) :=
    (ℒ.modelsTheory_insert M ψ (T₁ \ {ψ})).mpr ⟨(hψ M).mpr hnot, hM⟩
  exact hT₁unsat (hMins.mono hsub₁).isSatisfiable

/-- In a compact negation-closed abstract logic, semantic entailment is finitary: `T` entails `φ`
if and only if some finite subset `T₀ ⊆ T` entails `φ`. -/
theorem entails_iff_exists_finite_entails [ℒ.IsCompact] [ℒ.IsNegationClosed] {T : ℒ.Theory L}
    {φ : ℒ.Sentence L} :
    ℒ.Entails T φ ↔ ∃ T₀ : Set (ℒ.Sentence L), T₀.Finite ∧ T₀ ⊆ T ∧ ℒ.Entails T₀ φ := by
  refine ⟨fun hent ↦ ?_, fun ⟨_, _, hsub, h₀⟩ ↦ h₀.mono hsub⟩
  obtain ⟨ψ, hψ, hunsat⟩ := (entails_iff_exists_neg_not_isSatisfiable (ℒ := ℒ)).mp hent
  exact exists_finite_entails_of_not_isFinitelySatisfiable_insert hψ
    (mt isSatisfiable_iff_isFinitelySatisfiable.mpr hunsat)

/-- In a countably compact negation-closed abstract logic, semantic entailment from any countable
theory `T` is finitary. -/
theorem entails_iff_exists_finite_entails_of_countable [ℒ.IsCountablyCompact]
    [ℒ.IsNegationClosed] {T : ℒ.Theory L} (hT : T.Countable) {φ : ℒ.Sentence L} :
    ℒ.Entails T φ ↔ ∃ T₀ : Set (ℒ.Sentence L), T₀.Finite ∧ T₀ ⊆ T ∧ ℒ.Entails T₀ φ := by
  refine ⟨fun hent ↦ ?_, fun ⟨_, _, hsub, h₀⟩ ↦ h₀.mono hsub⟩
  obtain ⟨ψ, hψ, hunsat⟩ := (entails_iff_exists_neg_not_isSatisfiable (ℒ := ℒ)).mp hent
  exact exists_finite_entails_of_not_isFinitelySatisfiable_insert hψ
    (mt (isSatisfiable_iff_isFinitelySatisfiable_of_countable (hT.insert ψ)).mpr hunsat)

end HierarchyAndEntailment

/-! ### 3. Expressive Invariance of Metatheoretic Properties -/

section ExpressiveInvariance

variable {ℒ₁ : AbstractLogic.{u, v, w, s₁}} {ℒ₂ : AbstractLogic.{u, v, w, s₂}}

namespace ExpressivelyLe

/-- The Karp property transfers downward along expressive reducibility `ℒ₁ ≤_expr ℒ₂`. -/
theorem hasKarpProperty (hle : ℒ₁.ExpressivelyLe ℒ₂) [ℒ₂.HasKarpProperty] :
    ℒ₁.HasKarpProperty where
  equiv_of_potentialIso hpot := hle.equiv_of_equiv (HasKarpProperty.equiv_of_potentialIso hpot)

end ExpressivelyLe

private theorem isFinitelySatisfiable_image_of_translation {L : Language.{u, v}}
    {τ : ℒ₂.Sentence L → ℒ₁.Sentence L}
    (hτ : ∀ (φ : ℒ₂.Sentence L) (M : Type w) [L.Structure M], ℒ₂.Realize M φ ↔ ℒ₁.Realize M (τ φ))
    {T : ℒ₂.Theory L} (hfsat : ℒ₂.IsFinitelySatisfiable T) :
    ℒ₁.IsFinitelySatisfiable (τ '' T) := by
  classical
  refine (isFinitelySatisfiable_iff_finset (ℒ := ℒ₁)).mpr fun S₀ hS₀ ↦ ?_
  let pre : S₀ → ℒ₂.Sentence L := fun x ↦ (hS₀ x.2).choose
  have hpre_mem : ∀ x : S₀, pre x ∈ T := fun x ↦ (hS₀ x.2).choose_spec.1
  have hpre_eq : ∀ x : S₀, τ (pre x) = x.1 := fun x ↦ (hS₀ x.2).choose_spec.2
  let T₀ : Set (ℒ₂.Sentence L) := Set.range pre
  have hT₀sub : T₀ ⊆ T := by rintro _ ⟨x, rfl⟩; exact hpre_mem x
  obtain ⟨M, S, hne, hM⟩ := hfsat T₀ (Set.finite_range pre) hT₀sub
  refine ⟨M, S, hne, fun ψ hψ ↦ ?_⟩
  let : L.Structure M := S
  have hMpre : ℒ₁.Realize M (τ (pre ⟨ψ, hψ⟩)) :=
    (hτ (pre ⟨ψ, hψ⟩) M).mp (hM (pre ⟨ψ, hψ⟩) ⟨⟨ψ, hψ⟩, rfl⟩)
  rwa [hpre_eq ⟨ψ, hψ⟩] at hMpre

private theorem isCompact_of_equiv (h : ℒ₁.ExpressivelyEquiv ℒ₂) [ℒ₁.IsCompact] :
    ℒ₂.IsCompact where
  isSatisfiable_of_isFinitelySatisfiable {L T} hfsat := by
    classical
    choose τ hτ using fun φ : ℒ₂.Sentence L ↦ h.2 φ
    obtain ⟨M, S, hne, hM⟩ :=
      IsCompact.isSatisfiable_of_isFinitelySatisfiable
        (isFinitelySatisfiable_image_of_translation hτ hfsat)
    refine ⟨M, S, hne, fun φ hφ ↦ ?_⟩
    let : L.Structure M := S
    exact (hτ φ M).mpr (hM (τ φ) ⟨φ, hφ, rfl⟩)

namespace ExpressivelyEquiv

/-- Full compactness is invariant under expressive equivalence of abstract logics. -/
theorem isCompact_iff (h : ℒ₁.ExpressivelyEquiv ℒ₂) :
    ℒ₁.IsCompact ↔ ℒ₂.IsCompact :=
  ⟨fun _ ↦ isCompact_of_equiv h, fun _ ↦ isCompact_of_equiv h.symm⟩

end ExpressivelyEquiv

private theorem isCountablyCompact_of_equiv (h : ℒ₁.ExpressivelyEquiv ℒ₂)
    [ℒ₁.IsCountablyCompact] : ℒ₂.IsCountablyCompact where
  isSatisfiable_of_countable_of_isFinitelySatisfiable {L T} hT hfsat := by
    classical
    choose τ hτ using fun φ : ℒ₂.Sentence L ↦ h.2 φ
    obtain ⟨M, S, hne, hM⟩ :=
      IsCountablyCompact.isSatisfiable_of_countable_of_isFinitelySatisfiable (hT.image τ)
        (isFinitelySatisfiable_image_of_translation hτ hfsat)
    refine ⟨M, S, hne, fun φ hφ ↦ ?_⟩
    let : L.Structure M := S
    exact (hτ φ M).mpr (hM (τ φ) ⟨φ, hφ, rfl⟩)

namespace ExpressivelyEquiv

/-- Countable compactness is invariant under expressive equivalence of abstract logics. -/
theorem isCountablyCompact_iff (h : ℒ₁.ExpressivelyEquiv ℒ₂) :
    ℒ₁.IsCountablyCompact ↔ ℒ₂.IsCountablyCompact :=
  ⟨fun _ ↦ isCountablyCompact_of_equiv h, fun _ ↦ isCountablyCompact_of_equiv h.symm⟩

end ExpressivelyEquiv

private theorem hasCountableDLS_of_equiv (h : ℒ₁.ExpressivelyEquiv ℒ₂) [ℒ₁.HasCountableDLS] :
    ℒ₂.HasCountableDLS where
  exists_countable_model {L} _ _ φ hsat := by
    obtain ⟨ψ, hψ⟩ := h.2 φ
    obtain ⟨M, S, hne, hM⟩ := hsat
    let : L.Structure M := S
    let : Nonempty M := hne
    have hMψ : ℒ₁.Realize M ψ := (hψ M).mp ((ℒ₂.modelsTheory_singleton M φ).mp hM)
    obtain ⟨M₀, S₀, hcnt₀, hne₀, hM₀⟩ := HasCountableDLS.exists_countable_of_realize M hMψ
    exact ⟨M₀, S₀, hcnt₀, hne₀, (@hψ M₀ S₀).mpr hM₀⟩

namespace ExpressivelyEquiv

/-- Sentence-level countable downward Löwenheim–Skolem (`HasCountableDLS`) is invariant under
expressive equivalence of abstract logics. -/
theorem hasCountableDLS_iff (h : ℒ₁.ExpressivelyEquiv ℒ₂) :
    ℒ₁.HasCountableDLS ↔ ℒ₂.HasCountableDLS :=
  ⟨fun _ ↦ hasCountableDLS_of_equiv h, fun _ ↦ hasCountableDLS_of_equiv h.symm⟩

end ExpressivelyEquiv

private theorem hasTheoryCountableDLS_of_equiv (h : ℒ₁.ExpressivelyEquiv ℒ₂)
    [ℒ₁.HasTheoryCountableDLS] : ℒ₂.HasTheoryCountableDLS where
  exists_countable_theory_model {L} _ _ {T} hT hsat := by
    classical
    choose τ hτ using fun φ : ℒ₂.Sentence L ↦ h.2 φ
    obtain ⟨M, S, hne, hM⟩ := hsat
    have hsat' : ℒ₁.IsSatisfiable (τ '' T) := by
      refine ⟨M, S, hne, ?_⟩
      rintro _ ⟨φ, hφ, rfl⟩
      let : L.Structure M := S
      exact (hτ φ M).mp (hM φ hφ)
    obtain ⟨M₀, S₀, hcnt₀, hne₀, hM₀⟩ :=
      HasTheoryCountableDLS.exists_countable_theory_model (hT.image τ) hsat'
    refine ⟨M₀, S₀, hcnt₀, hne₀, fun φ hφ ↦ ?_⟩
    let : L.Structure M₀ := S₀
    exact (hτ φ M₀).mpr (hM₀ (τ φ) ⟨φ, hφ, rfl⟩)

namespace ExpressivelyEquiv

/-- Theory-level countable downward Löwenheim–Skolem (`HasTheoryCountableDLS`) is invariant under
expressive equivalence of abstract logics. -/
theorem hasTheoryCountableDLS_iff (h : ℒ₁.ExpressivelyEquiv ℒ₂) :
    ℒ₁.HasTheoryCountableDLS ↔ ℒ₂.HasTheoryCountableDLS :=
  ⟨fun _ ↦ hasTheoryCountableDLS_of_equiv h, fun _ ↦ hasTheoryCountableDLS_of_equiv h.symm⟩

/-- The Karp property is invariant under expressive equivalence of abstract logics. -/
theorem hasKarpProperty_iff (h : ℒ₁.ExpressivelyEquiv ℒ₂) :
    ℒ₁.HasKarpProperty ↔ ℒ₂.HasKarpProperty :=
  ⟨fun _ ↦ ExpressivelyLe.hasKarpProperty h.2, fun _ ↦ ExpressivelyLe.hasKarpProperty h.1⟩

end ExpressivelyEquiv

end ExpressiveInvariance

/-! ### 4. From Regularity, Finite Occurrence, and $\mathrm{DLS}_{\aleph_0}$ to the Karp Property -/

section RegularDLSImpliesKarp

private theorem potentialIso_reduct {L₀ L : Language.{u, v}} (g : L₀ →ᴸ L) {M N : Type w}
    [L.Structure M] [L.Structure N] (hpot : TauCeti.PotentialIso (L := L) M N) :
    @TauCeti.PotentialIso L₀ M N (g.reduct M) (g.reduct N) := by
  let : L₀.Structure M := g.reduct M
  let : L₀.Structure N := g.reduct N
  rw [potentialIso_iff_infEquivW, TauCeti.infEquivW_iff]
  intro κ
  rw [← infinitary_equiv_iff_infEquivAt (L := L₀) κ M N]
  exact Equiv.reduct (ℒ := AbstractLogic.infinitary.{u, v, w, w} κ) g
    ((infinitary_equiv_iff_infEquivAt (L := L) κ M N).mpr (hpot.infEquivAt_any κ))

private theorem not_realize_and_realize_neg_of_not_iff {ℒ : AbstractLogic.{u, v, w, s}}
    [ℒ.IsNegationClosed] {L : Language.{u, v}} {M N : Type w} [L.Structure M] [L.Structure N]
    {φ : ℒ.Sentence L} (hnot : ¬ (ℒ.Realize M φ ↔ ℒ.Realize N φ)) :
    ∃ θ : ℒ.Sentence L, ℒ.Realize M θ ∧ ¬ ℒ.Realize N θ := by
  by_cases hM : ℒ.Realize M φ
  · exact ⟨φ, hM, fun hN ↦ hnot ⟨fun _ ↦ hN, fun _ ↦ hM⟩⟩
  · have hN : ℒ.Realize N φ := by
      by_contra hN
      exact hnot ⟨fun h ↦ (hM h).elim, fun h ↦ (hN h).elim⟩
    obtain ⟨ψ, hψ⟩ := IsNegationClosed.exists_neg (ℒ := ℒ) φ
    exact ⟨ψ, (hψ M).mpr hM, fun hNψ ↦ (hψ N).mp hNψ hN⟩

/-- **Regularity + Finite Occurrence + $\mathrm{DLS}_{\aleph_0}$ Implies Karp**: every regular
abstract logic satisfying the finite occurrence property and the sentence-level countable downward
Löwenheim–Skolem property satisfies the Karp back-and-forth property. -/
theorem hasKarpProperty_of_isRegular_of_hasFiniteOccurrence_of_hasCountableDLS
    {ℒ : AbstractLogic.{u, v, w, s}} [ℒ.IsRegular] [ℒ.HasFiniteOccurrence]
    [ℒ.HasCountableDLS] : ℒ.HasKarpProperty where
  equiv_of_potentialIso {L M N} _ _ hpot φ := by
    by_cases hMN : Nonempty M
    · by_cases hNN : Nonempty N
      · by_contra hnot
        obtain ⟨θ, hMθ, hNθ⟩ := not_realize_and_realize_neg_of_not_iff hnot
        obtain ⟨F, R, hFfin, hRfin, θ₀, hθ₀⟩ :=
          HasFiniteOccurrence.exists_finite_sublang (ℒ := ℒ) θ
        let L₀ := symbSublang F R
        have : Finite F := hFfin.to_subtype
        have : Finite R := hRfin.to_subtype
        let SM₀ : L₀.Structure M := (symbSublangIncl F R).reduct M
        let SN₀ : L₀.Structure N := (symbSublangIncl F R).reduct N
        have hM₀θ : @AbstractLogic.Realize ℒ L₀ M SM₀ θ₀ := (hθ₀ M).mp hMθ
        have hN₀θ : ¬ @AbstractLogic.Realize ℒ L₀ N SN₀ θ₀ := fun h ↦ hNθ ((hθ₀ N).mpr h)
        obtain ⟨nθ₀, hnθ₀⟩ := IsNegationClosed.exists_neg (ℒ := ℒ) θ₀
        have hN₀nθ : @AbstractLogic.Realize ℒ L₀ N SN₀ nθ₀ := (@hnθ₀ N SN₀).mpr hN₀θ
        have hpot₀ : @TauCeti.PotentialIso L₀ M N SM₀ SN₀ :=
          potentialIso_reduct (symbSublangIncl F R) hpot
        obtain ⟨W, instW, hWbf, hWne, ⟨eL⟩, ⟨eR⟩⟩ :=
          @exists_bfPairSentence_model_of_potentialIso L₀ _ _ M N SM₀ SN₀ hMN hNN hpot₀
        obtain ⟨ψbf, hψbf⟩ := IsRegular.firstOrder_le (ℒ := ℒ) (bfPairSentence L₀)
        obtain ⟨ψL, hψL⟩ :=
          HasRelativization.exists_relativize_along (ℒ := ℒ) (inlL L₀) (bfLeftPred L₀) θ₀
        obtain ⟨ψR, hψR⟩ :=
          HasRelativization.exists_relativize_along (ℒ := ℒ) (inrL L₀) (bfRightPred L₀) nθ₀
        obtain ⟨χ₁, hχ₁⟩ := IsConjunctionClosed.exists_conj (ℒ := ℒ) ψbf ψL
        obtain ⟨Θ, hΘ⟩ := IsConjunctionClosed.exists_conj (ℒ := ℒ) χ₁ ψR
        have hWΘ : @AbstractLogic.Realize ℒ (bfPairLanguage L₀) W instW Θ := by
          let : (bfPairLanguage L₀).Structure W := instW
          rw [hΘ W, hχ₁ W]
          refine ⟨⟨(hψbf W).mp ((firstOrder_realize W (bfPairSentence L₀)).mpr hWbf), ?_⟩, ?_⟩
          · rw [hψL W (bfLeftSub hWbf) (coe_bfLeftSub hWbf)]
            exact (@realize_iff_of_equiv ℒ L₀ M (bfLeftSub hWbf) SM₀ _ eL θ₀).mp hM₀θ
          · rw [hψR W (bfRightSub hWbf) (coe_bfRightSub hWbf)]
            exact (@realize_iff_of_equiv ℒ L₀ N (bfRightSub hWbf) SN₀ _ eR nθ₀).mp hN₀nθ
        obtain ⟨W', instW', hW'cnt, _, hW'Θ⟩ :=
          @HasCountableDLS.exists_countable_of_realize ℒ (bfPairLanguage L₀) _ _ _ W instW hWne
            Θ hWΘ
        let : (bfPairLanguage L₀).Structure W' := instW'
        let : Countable W' := hW'cnt
        obtain ⟨⟨hW'ψbf, hW'L⟩, hW'R⟩ := (hΘ W').mp hW'Θ |>.imp_left (hχ₁ W').mp
        have hW'bf : W' ⊨ bfPairSentence L₀ :=
          (firstOrder_realize W' (bfPairSentence L₀)).mp ((hψbf W').mpr hW'ψbf)
        obtain ⟨e'⟩ := nonempty_equiv_bfLeftSub_bfRightSub_of_countable hW'bf
        have hL'θ : @AbstractLogic.Realize ℒ L₀ (bfLeftSub hW'bf)
            (@Substructure.inducedStructure L₀ W' ((inlL L₀).reduct W') (bfLeftSub hW'bf)) θ₀ :=
          (hψL W' (bfLeftSub hW'bf) (coe_bfLeftSub hW'bf)).mp hW'L
        have hR'nθ : @AbstractLogic.Realize ℒ L₀ (bfRightSub hW'bf)
            (@Substructure.inducedStructure L₀ W' ((inrL L₀).reduct W') (bfRightSub hW'bf)) nθ₀ :=
          (hψR W' (bfRightSub hW'bf) (coe_bfRightSub hW'bf)).mp hW'R
        have hR'θ : @AbstractLogic.Realize ℒ L₀ (bfRightSub hW'bf)
            (@Substructure.inducedStructure L₀ W' ((inrL L₀).reduct W') (bfRightSub hW'bf)) θ₀ :=
          (@realize_iff_of_equiv ℒ L₀ (bfLeftSub hW'bf) (bfRightSub hW'bf) _ _ e' θ₀).mp hL'θ
        exact (@hnθ₀ (bfRightSub hW'bf) _).mp hR'nθ hR'θ
      · have : IsEmpty N := not_nonempty_iff.mp hNN
        obtain ⟨e⟩ := finite_potentialIso_iff_nonempty_equiv.mp hpot.symm
        exact ℒ.realize_iff_of_equiv e.symm φ
    · have : IsEmpty M := not_nonempty_iff.mp hMN
      obtain ⟨e⟩ := finite_potentialIso_iff_nonempty_equiv.mp hpot
      exact ℒ.realize_iff_of_equiv e φ

end RegularDLSImpliesKarp

/-! ### 5. Profiles of Canonical Logics and Nontrivial Separations -/

section CanonicalProfiles

private theorem firstOrder_theory_isSatisfiable_of_isFinitelySatisfiable {L : Language.{u, v}}
    {T : (AbstractLogic.firstOrder.{u, v, w}).Theory L}
    (hfsat : (AbstractLogic.firstOrder.{u, v, w}).IsFinitelySatisfiable T) :
    Language.Theory.IsSatisfiable (T : L.Theory) := by
  refine Language.Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr fun T₀ hT₀ ↦ ?_
  obtain ⟨M₀, S₀, hne₀, hM₀⟩ :=
    hfsat (T₀ : Set L.Sentence) T₀.finite_toSet hT₀
  let : L.Structure M₀ := S₀
  let : Nonempty M₀ := hne₀
  have : M₀ ⊨ (T₀ : L.Theory) :=
    (firstOrder_modelsTheory_iff M₀ (T₀ : L.Theory)).mp hM₀
  exact Language.Theory.Model.isSatisfiable M₀

/-- Finitary first-order logic `AbstractLogic.firstOrder.{u, v, max u v w}` is fully compact
whenever the carrier universe `Type (max u v w)` accommodates signature cardinalities. -/
instance instIsCompactFirstOrder :
    (AbstractLogic.firstOrder.{u, v, max u v w}).IsCompact where
  isSatisfiable_of_isFinitelySatisfiable {L T} hfsat := by
    obtain ⟨M⟩ := firstOrder_theory_isSatisfiable_of_isFinitelySatisfiable hfsat
    let M' : Language.Theory.ModelType.{u, v, max u v w} (T : L.Theory) :=
      M.equivInduced (_root_.Equiv.ulift.{w, max u v}.symm)
    let : L.Structure M'.Carrier := M'.struc
    exact ⟨M'.Carrier, M'.struc, M'.nonempty',
      (firstOrder_modelsTheory_iff M'.Carrier T).mpr M'.is_model⟩

/-- Finitary first-order logic `AbstractLogic.firstOrder.{u, v, w}` is countably compact across all
signature and carrier universes `u, v, w` without universe restriction. -/
instance instIsCountablyCompactFirstOrder :
    (AbstractLogic.firstOrder.{u, v, w}).IsCountablyCompact where
  isSatisfiable_of_countable_of_isFinitelySatisfiable {L T} hT hfsat := by
    have hsat : Language.Theory.IsSatisfiable (T : L.Theory) :=
      firstOrder_theory_isSatisfiable_of_isFinitelySatisfiable hfsat
    have hsatω : Theoryω.IsSatisfiable (BoundedFormula.toOmega '' (T : L.Theory)) :=
      Theoryω.isSatisfiable_image_toOmega_iff.mpr hsat
    obtain ⟨N, SN, _, hNne, hNTω⟩ :=
      Theoryω.exists_countable_model.{u, v, w} (hT.image BoundedFormula.toOmega) hsatω
    let : L.Structure N := SN
    have hNT : N ⊨ (T : L.Theory) := Theoryω.model_image_toOmega_iff.mp hNTω
    exact ⟨N, SN, hNne, (firstOrder_modelsTheory_iff N T).mpr hNT⟩

/-- Countably infinitary logic `AbstractLogic.omega1.{u, v, w}` satisfies theory-level countable
downward Löwenheim–Skolem across all universes `u, v, w`. -/
instance instHasTheoryCountableDLSOmega1 :
    (AbstractLogic.omega1.{u, v, w}).HasTheoryCountableDLS where
  exists_countable_theory_model {L} _ _ {T} hT hsat := by
    obtain ⟨M, SM, hMne, hMT⟩ := hsat
    let : L.Structure M := SM
    let : Nonempty M := hMne
    have hMT' : Theoryω.Model (T : L.Theoryω) M :=
      Theoryω.model_iff.mpr fun φ hφ ↦ (omega1_realize M φ).mp (hMT φ hφ)
    obtain ⟨N, SN, hNcnt, hNne, hNT⟩ :=
      Theoryω.Model.exists_countable_model.{u, v, w, w} hT hMT'
    refine ⟨N, SN, hNcnt, hNne, fun φ hφ ↦ ?_⟩
    let : L.Structure N := SN
    exact (omega1_realize N φ).mpr (hNT.realize_of_mem hφ)

/-- Countably infinitary logic `AbstractLogic.omega1.{u, v, w}` satisfies sentence-level countable
downward Löwenheim–Skolem (`HasCountableDLS`). -/
instance instHasCountableDLSOmega1 : (AbstractLogic.omega1.{u, v, w}).HasCountableDLS :=
  inferInstance

/-- Finitary first-order logic `AbstractLogic.firstOrder.{u, v, w}` satisfies theory-level
countable downward Löwenheim–Skolem across all universes `u, v, w`. -/
instance instHasTheoryCountableDLSFirstOrder :
    (AbstractLogic.firstOrder.{u, v, w}).HasTheoryCountableDLS where
  exists_countable_theory_model {L} _ _ {T} hT hsat := by
    obtain ⟨M, SM, hMne, hMT⟩ := hsat
    let : L.Structure M := SM
    let : Nonempty M := hMne
    have hMT' : M ⊨ (T : L.Theory) := (firstOrder_modelsTheory_iff M T).mp hMT
    have hMTω : Theoryω.Model (BoundedFormula.toOmega '' (T : L.Theory)) M :=
      Theoryω.model_image_toOmega_iff.mpr hMT'
    obtain ⟨N, SN, hNcnt, hNne, hNTω⟩ :=
      Theoryω.Model.exists_countable_model.{u, v, w, w} (hT.image BoundedFormula.toOmega) hMTω
    let : L.Structure N := SN
    have hNT : N ⊨ (T : L.Theory) := Theoryω.model_image_toOmega_iff.mp hNTω
    exact ⟨N, SN, hNcnt, hNne, (firstOrder_modelsTheory_iff N T).mpr hNT⟩

/-- Finitary first-order logic `AbstractLogic.firstOrder.{u, v, w}` satisfies sentence-level
countable downward Löwenheim–Skolem (`HasCountableDLS`). -/
instance instHasCountableDLSFirstOrder : (AbstractLogic.firstOrder.{u, v, w}).HasCountableDLS :=
  inferInstance

/-- Infinitary first-order logic `AbstractLogic.infinitary ι` satisfies the Karp property at every
branching carrier `ι` across all universes. -/
instance instHasKarpPropertyInfinitary (ι : Type uι) :
    (AbstractLogic.infinitary.{u, v, w, uι} ι).HasKarpProperty where
  equiv_of_potentialIso {L M N} _ _ hpot :=
    (infinitary_equiv_iff_infEquivAt (L := L) ι M N).mpr (hpot.infEquivAt_any ι)

/-- Countably infinitary logic `AbstractLogic.omega1` satisfies the Karp property. -/
instance instHasKarpPropertyOmega1 : (AbstractLogic.omega1.{u, v, w}).HasKarpProperty :=
  omega1_def ▸ instHasKarpPropertyInfinitary ℕ

/-- Finitary first-order logic `AbstractLogic.firstOrder` satisfies the Karp property. -/
instance instHasKarpPropertyFirstOrder : (AbstractLogic.firstOrder.{u, v, w}).HasKarpProperty :=
  ExpressivelyLe.hasKarpProperty expressivelyLe_firstOrder_omega1

/-- Countably infinitary logic `AbstractLogic.omega1` is not countably compact, witnessed over
`pemptyLanguage.{u, v}` by the countable theory asserting carrier finiteness together with all
finite lower cardinality bounds. -/
theorem not_isCountablyCompact_omega1 : ¬ (AbstractLogic.omega1.{u, v, w}).IsCountablyCompact := by
  intro hcc
  obtain ⟨_, hTcnt, hfsat, hunsat⟩ :=
    exists_countable_theory_omega1_isFinitelySatisfiable_and_not_isSatisfiable.{u, v, w}
  exact hunsat (hcc.isSatisfiable_of_countable_of_isFinitelySatisfiable hTcnt hfsat)

/-- Countably infinitary logic `AbstractLogic.omega1` is not compact. -/
theorem not_isCompact_omega1 : ¬ (AbstractLogic.omega1.{u, v, w}).IsCompact :=
  fun _ ↦ not_isCountablyCompact_omega1 inferInstance

/-- For every uncountable cardinal `κ > ℵ₀`, `AbstractLogic.cardLogic κ` fails sentence-level
countable downward Löwenheim–Skolem (`HasCountableDLS`) over `pemptyLanguage.{u, v}`. -/
theorem not_hasCountableDLS_cardLogic {κ : Cardinal.{w}} (hκ : ℵ₀ < κ) :
    ¬ (AbstractLogic.cardLogic.{u, v, w} κ).HasCountableDLS := by
  intro hdls
  let M₁ : Type w := κ.out
  let : pemptyLanguage.{u, v}.Structure M₁ := pemptyStructure M₁
  have hcard₁ : #M₁ = κ := Cardinal.mk_out κ
  have : Infinite M₁ := Cardinal.infinite_iff.mpr (hκ.le.trans_eq hcard₁.symm)
  have hreal₁ : (AbstractLogic.cardLogic.{u, v, w} κ).Realize M₁
      (.inr (⊤ : pemptyLanguage.{u, v}.Sentence)) :=
    (cardLogic_realize_inr κ M₁ ⊤).mpr ⟨Sentence.realize_top M₁, hcard₁.ge⟩
  obtain ⟨M₀, SM₀, hcnt₀, _, hreal₀⟩ :=
    HasCountableDLS.exists_countable_of_realize (L := pemptyLanguage.{u, v}) M₁ hreal₁
  let : pemptyLanguage.{u, v}.Structure M₀ := SM₀
  let : Countable M₀ := hcnt₀
  have hle : κ ≤ #M₀ := ((cardLogic_realize_inr κ M₀ ⊤).mp hreal₀).2
  exact hκ.not_ge (hle.trans Cardinal.mk_le_aleph0)

/-- For every uncountable cardinal `κ > ℵ₀`, `AbstractLogic.cardLogic κ` fails theory-level
countable downward Löwenheim–Skolem (`HasTheoryCountableDLS`). -/
theorem not_hasTheoryCountableDLS_cardLogic {κ : Cardinal.{w}} (hκ : ℵ₀ < κ) :
    ¬ (AbstractLogic.cardLogic.{u, v, w} κ).HasTheoryCountableDLS :=
  fun _ ↦ not_hasCountableDLS_cardLogic hκ inferInstance

/-- `AbstractLogic.cardLogic (Cardinal.aleph 1)` fails `HasCountableDLS`. -/
theorem not_hasCountableDLS_cardLogic_aleph1 :
    ¬ (AbstractLogic.cardLogic.{u, v, w} (Cardinal.aleph 1)).HasCountableDLS :=
  not_hasCountableDLS_cardLogic Cardinal.aleph0_lt_aleph_one

/-- `AbstractLogic.cardLogic (Cardinal.aleph 1)` fails `HasTheoryCountableDLS`. -/
theorem not_hasTheoryCountableDLS_cardLogic_aleph1 :
    ¬ (AbstractLogic.cardLogic.{u, v, w} (Cardinal.aleph 1)).HasTheoryCountableDLS :=
  not_hasTheoryCountableDLS_cardLogic Cardinal.aleph0_lt_aleph_one

/-- For every uncountable cardinal `κ > ℵ₀`, `AbstractLogic.cardLogic κ` fails the Karp property
over `pemptyLanguage.{u, v}`, separating potentially isomorphic pure sets of sizes `ℵ₀` and `κ`. -/
theorem not_hasKarpProperty_cardLogic {κ : Cardinal.{w}} (hκ : ℵ₀ < κ) :
    ¬ (AbstractLogic.cardLogic.{u, v, w} κ).HasKarpProperty := by
  intro hkarp
  let M₀ : Type w := ULift.{w} ℕ
  let M₁ : Type w := κ.out
  let : pemptyLanguage.{u, v}.Structure M₀ := pemptyStructure M₀
  let : pemptyLanguage.{u, v}.Structure M₁ := pemptyStructure M₁
  have hcard₀ : #M₀ = ℵ₀ := by simp [M₀]
  have hcard₁ : #M₁ = κ := Cardinal.mk_out κ
  have : Infinite M₁ := Cardinal.infinite_iff.mpr (hκ.le.trans_eq hcard₁.symm)
  have hpot : TauCeti.PotentialIso (L := pemptyLanguage.{u, v}) M₀ M₁ :=
    potentialIso_of_infinite_of_isAlgebraic_of_isRelational M₀ M₁
  have heq := hkarp.equiv_of_potentialIso hpot (.inr (⊤ : pemptyLanguage.{u, v}.Sentence))
  have hM₁ : (AbstractLogic.cardLogic.{u, v, w} κ).Realize M₁
      (.inr (⊤ : pemptyLanguage.{u, v}.Sentence)) :=
    (cardLogic_realize_inr κ M₁ ⊤).mpr ⟨Sentence.realize_top M₁, hcard₁.ge⟩
  have hle : κ ≤ #M₀ := ((cardLogic_realize_inr κ M₀ ⊤).mp (heq.mpr hM₁)).2
  exact hκ.not_ge (hle.trans_eq hcard₀)

/-- `AbstractLogic.cardLogic (Cardinal.aleph 1)` fails the Karp property. -/
theorem not_hasKarpProperty_cardLogic_aleph1 :
    ¬ (AbstractLogic.cardLogic.{u, v, w} (Cardinal.aleph 1)).HasKarpProperty :=
  not_hasKarpProperty_cardLogic Cardinal.aleph0_lt_aleph_one

/-- Summary non-vacuity and separation witness on nontrivial carriers (`ULift.{w} ℕ` and
`(Cardinal.aleph 1).out`): `firstOrder` satisfies compactness, countable compactness,
`HasTheoryCountableDLS`, `HasCountableDLS`, and `HasKarpProperty`; `omega1` satisfies
`HasTheoryCountableDLS` and `HasKarpProperty` while failing `IsCountablyCompact`; and
`cardLogic (Cardinal.aleph 1)` fails both `HasCountableDLS` and `HasKarpProperty`. -/
theorem exists_nontrivial_compactness_dls_karp_separations :
    Nontrivial (ULift.{w} ℕ) ∧
      Nontrivial (Cardinal.aleph 1 : Cardinal.{w}).out ∧
      (AbstractLogic.firstOrder.{u, v, max u v w}).IsCompact ∧
      (AbstractLogic.firstOrder.{u, v, w}).IsCountablyCompact ∧
      (AbstractLogic.firstOrder.{u, v, w}).HasTheoryCountableDLS ∧
      (AbstractLogic.firstOrder.{u, v, w}).HasCountableDLS ∧
      (AbstractLogic.firstOrder.{u, v, w}).HasKarpProperty ∧
      (AbstractLogic.omega1.{u, v, w}).HasTheoryCountableDLS ∧
      (AbstractLogic.omega1.{u, v, w}).HasCountableDLS ∧
      (AbstractLogic.omega1.{u, v, w}).HasKarpProperty ∧
      ¬ (AbstractLogic.omega1.{u, v, w}).IsCountablyCompact ∧
      ¬ (AbstractLogic.omega1.{u, v, w}).IsCompact ∧
      ¬ (AbstractLogic.cardLogic.{u, v, w} (Cardinal.aleph 1)).HasCountableDLS ∧
      ¬ (AbstractLogic.cardLogic.{u, v, w} (Cardinal.aleph 1)).HasKarpProperty :=
  have hcard₁ : #(Cardinal.aleph 1 : Cardinal.{w}).out = Cardinal.aleph 1 := Cardinal.mk_out _
  have : Infinite (Cardinal.aleph 1 : Cardinal.{w}).out :=
    Cardinal.infinite_iff.mpr (Cardinal.aleph0_lt_aleph_one.le.trans_eq hcard₁.symm)
  ⟨⟨ULift.up 0, ULift.up 1, fun h ↦ by cases ULift.up.inj h⟩,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, not_isCountablyCompact_omega1,
    not_isCompact_omega1, not_hasCountableDLS_cardLogic_aleph1,
    not_hasKarpProperty_cardLogic_aleph1⟩

end CanonicalProfiles

end AbstractLogic

end FirstOrder.Language
