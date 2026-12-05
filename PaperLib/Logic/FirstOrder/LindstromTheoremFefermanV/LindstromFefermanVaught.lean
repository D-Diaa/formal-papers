module

public import PaperLib.ModelTheory.AbstractLogic.Lindstrom
public import PaperLib.ModelTheory.BackAndForth.PartialIsomorphism
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import PaperLib.ModelTheory.Decidability.ProofSystem
public import PaperLib.ModelTheory.UniversalAlgebra.Product

import PaperLib.Computability.Halting.Completeness
import PaperLib.ModelTheory.AbstractLogic.ChainCoding
import PaperLib.ModelTheory.AbstractLogic.Compactness
import PaperLib.ModelTheory.AbstractLogic.Defs
import PaperLib.ModelTheory.AbstractLogic.PairCoding
import PaperLib.ModelTheory.AbstractLogic.Regular.Basic
import PaperLib.ModelTheory.AbstractLogic.Regular.Defs
import PaperLib.ModelTheory.AbstractLogic.Regular.Examples
import PaperLib.ModelTheory.BackAndForth.EhrenfeuchtFraisse
import PaperLib.ModelTheory.BackAndForth.GraphExpanded
import PaperLib.ModelTheory.BackAndForth.QuantifierRank
import PaperLib.ModelTheory.BackAndForth.RelationalBridge
import PaperLib.ModelTheory.Decidability.EffectiveProof
import PaperLib.ModelTheory.Decidability.FiniteValidity
import PaperLib.ModelTheory.Decidability.Trakhtenbrot
import PaperLib.ModelTheory.Semantics.DirectPower
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.ModelTheory.Basic
import Mathlib.ModelTheory.Bundled
import Mathlib.ModelTheory.FinitelyGenerated
import Mathlib.ModelTheory.LanguageMap
import Mathlib.ModelTheory.PartialEquiv
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.ModelTheory.BackAndForth.Countable
import TauCeti.ModelTheory.BackAndForth.Karp
import TauCeti.ModelTheory.BackAndForth.Presentation
import TauCeti.ModelTheory.BackAndForth.TupleSystem
import TauCeti.ModelTheory.Semantics
import TauCeti.ModelTheory.Sublanguage

/-!
# Lindström's Characterization Theorems and Feferman–Vaught Product Decomposition

Develops four pillars of first-order and abstract model theory over `FirstOrder.Language` under
standard Lean axioms: (1) Fraïssé back-and-forth systems (`IsBackAndForthSystem`) and countable
isomorphism (`backForthSystem_partialIso_countableElemEq`); (2) Lindström's First Theorem
(`lindstromFirstTheorem_compactLowenheim_isFO`) and sharpness witnesses; (3) Lindström's Second
Theorem (`lindstromSecondTheorem_reValiditiesLowenheim_isFO`) via `HasREValidities` and
Trakhtenbrot reduction; (4) Feferman–Vaught decomposition for binary direct products
(`fefermanVaught_finiteProduct_foDecomposition`), congruence, and ring separation witnesses.
-/

public section
open FirstOrder Cardinal
namespace Logic.LindstromFaginJankov
universe u v w w' w'' w₁ w₂ w₁' w₂' s uα

/-! ### 1. Fraïssé Back-and-Forth Systems and Countable Isomorphism -/

section BackAndForth
open FirstOrder.Language
section WithStructures
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
/-- A family `S : Set (M ≃ₚ[L] N)` is a *back-and-forth system* if it is nonempty and closed under
extending domains to any `m : M` and codomains to any `n : N`. -/
@[expose] def IsBackAndForthSystem (S : Set (M ≃ₚ[L] N)) : Prop :=
  S.Nonempty ∧ (∀ f ∈ S, ∀ m : M, ∃ g ∈ S, m ∈ g.dom ∧ f ≤ g) ∧
    (∀ f ∈ S, ∀ n : N, ∃ g ∈ S, n ∈ g.cod ∧ f ≤ g)

/-- Definitional unfolding of `IsBackAndForthSystem`. -/
theorem isBackAndForthSystem_def (S : Set (M ≃ₚ[L] N)) : IsBackAndForthSystem S =
    (S.Nonempty ∧ (∀ f ∈ S, ∀ m : M, ∃ g ∈ S, m ∈ g.dom ∧ f ≤ g) ∧
      (∀ f ∈ S, ∀ n : N, ∃ g ∈ S, n ∈ g.cod ∧ f ≤ g)) := rfl

/-- Characterization of `IsBackAndForthSystem`. -/
@[simp, grind =] theorem isBackAndForthSystem_iff (S : Set (M ≃ₚ[L] N)) :
    IsBackAndForthSystem S ↔ S.Nonempty ∧ (∀ f ∈ S, ∀ m : M, ∃ g ∈ S, m ∈ g.dom ∧ f ≤ g) ∧
      (∀ f ∈ S, ∀ n : N, ∃ g ∈ S, n ∈ g.cod ∧ f ≤ g) := Iff.rfl

/-- Symmetry of a back-and-forth system by inverting its partial `L`-isomorphisms. -/
theorem IsBackAndForthSystem.symm {S : Set (M ≃ₚ[L] N)} (hS : IsBackAndForthSystem S) :
    IsBackAndForthSystem {g : N ≃ₚ[L] M | g.symm ∈ S} :=
  ⟨let ⟨f, hf⟩ := hS.1; ⟨f.symm, (PartialEquiv.symm_symm f).symm ▸ hf⟩,
   fun g hg n ↦ let ⟨f, hf, hn, h⟩ := hS.2.2 g.symm hg n
     ⟨f.symm, (PartialEquiv.symm_symm f).symm ▸ hf, hn, PartialEquiv.symm_le_iff.mp h⟩,
   fun g hg m ↦ let ⟨f, hf, hm, h⟩ := hS.2.1 g.symm hg m
     ⟨f.symm, (PartialEquiv.symm_symm f).symm ▸ hf, hm, PartialEquiv.symm_le_iff.mp h⟩⟩

/-- Every `L`-isomorphism `e : M ≃[L] N` induces a canonical back-and-forth system. -/
theorem isBackAndForthSystem_ofEquiv (e : M ≃[L] N) :
    IsBackAndForthSystem {f : M ≃ₚ[L] N | f ≤ e.toEmbedding.toPartialEquiv} :=
  let F := e.toEmbedding.toPartialEquiv
  have hcod : F.cod = ⊤ := eq_top_iff.mpr fun y _ ↦ e.surjective y
  ⟨⟨F.domRestrict bot_le, F.domRestrict_le bot_le⟩,
   fun f hf m ↦ ⟨F.domRestrict (le_top : _ ≤ F.dom), F.domRestrict_le le_top,
     mem_of_le_of_mem le_sup_left (Substructure.subset_closure (Set.mem_singleton m)),
     PartialEquiv.le_domRestrict f F le_sup_right le_top hf⟩,
   fun f hf n ↦ ⟨F.codRestrict (hcod.symm ▸ le_top), F.codRestrict_le _,
     mem_of_le_of_mem le_sup_left (Substructure.subset_closure (Set.mem_singleton n)),
     PartialEquiv.le_codRestrict f F le_sup_right _ hf⟩⟩

/-- A back-and-forth system restricts to finitely generated partial equivalences witnessing
`TauCeti.PotentialIso`. -/
theorem IsBackAndForthSystem.toPotentialIso {S : Set (M ≃ₚ[L] N)} (hS : IsBackAndForthSystem S) :
    TauCeti.PotentialIso (L := L) M N := by
  rw [TauCeti.potentialIso_def]
  refine ⟨{g : L.FGEquiv M N | ∃ f ∈ S, g.1 ≤ f}, let ⟨f₀, hf₀⟩ := hS.1
    ⟨⟨f₀.domRestrict bot_le, Substructure.fg_bot⟩, f₀, hf₀, f₀.domRestrict_le bot_le⟩, ?_, ?_⟩
  · rintro g ⟨f, hf, hgf⟩ m; obtain ⟨f', hf', hm, hff'⟩ := hS.2.1 f hf m
    have hA := sup_le (Substructure.closure_le.mpr (Set.singleton_subset_iff.mpr hm))
      (PartialEquiv.dom_le_dom (hgf.trans hff'))
    exact ⟨⟨f'.domRestrict hA, (Substructure.fg_closure_singleton m).sup g.2⟩,
      ⟨f', hf', f'.domRestrict_le hA⟩, mem_of_le_of_mem le_sup_left (Substructure.subset_closure
        (Set.mem_singleton m)), PartialEquiv.le_domRestrict g.1 f' le_sup_right hA (hgf.trans hff')⟩
  · rintro g ⟨f, hf, hgf⟩ n; obtain ⟨f', hf', hn, hff'⟩ := hS.2.2 f hf n
    have hA := sup_le (Substructure.closure_le.mpr (Set.singleton_subset_iff.mpr hn))
      (PartialEquiv.cod_le_cod (hgf.trans hff'))
    exact ⟨⟨f'.codRestrict hA, (f'.codRestrict hA).dom_fg_iff_cod_fg.mpr
        ((Substructure.fg_closure_singleton n).sup (g.1.dom_fg_iff_cod_fg.mp g.2))⟩,
      ⟨f', hf', f'.codRestrict_le hA⟩, mem_of_le_of_mem le_sup_left (Substructure.subset_closure
        (Set.mem_singleton n)), PartialEquiv.le_codRestrict g.1 f' le_sup_right hA (hgf.trans hff')⟩

/-- Existence of a back-and-forth system is equivalent to `TauCeti.PotentialIso`. -/
theorem exists_isBackAndForthSystem_iff_potentialIso :
    (∃ S : Set (M ≃ₚ[L] N), IsBackAndForthSystem S) ↔ TauCeti.PotentialIso (L := L) M N :=
  ⟨fun ⟨_, hS⟩ ↦ hS.toPotentialIso, fun h ↦
    let ⟨S, ⟨f₀, hf₀⟩, hforth, hback⟩ := TauCeti.potentialIso_def.mp h
    ⟨Subtype.val '' S, ⟨f₀.1, f₀, hf₀, rfl⟩,
      fun _ ⟨f, hf, hfeq⟩ m ↦
        let ⟨g, hg, hm, h'⟩ := hforth f hf m; ⟨g.1, ⟨g, hg, rfl⟩, hm, hfeq ▸ h'⟩,
      fun _ ⟨f, hf, hfeq⟩ n ↦
        let ⟨g, hg, hn, h'⟩ := hback f hf n; ⟨g.1, ⟨g, hg, rfl⟩, hn, hfeq ▸ h'⟩⟩⟩

/-- Any back-and-forth system between countably generated `L`-structures yields an isomorphism. -/
theorem IsBackAndForthSystem.nonempty_equiv_of_cg (hM : Structure.CG L M) (hN : Structure.CG L N)
    {S : Set (M ≃ₚ[L] N)} (hS : IsBackAndForthSystem S) : Nonempty (M ≃[L] N) :=
  hS.toPotentialIso.nonempty_equiv_of_cg hM hN

private noncomputable def bfChain {S : Set (M ≃ₚ[L] N)} (hS : IsBackAndForthSystem S)
    (eM : ℕ → M) (eN : ℕ → N) : ℕ → {f : M ≃ₚ[L] N // f ∈ S}
  | 0 => ⟨hS.1.some, hS.1.some_mem⟩
  | k + 1 => let cur := bfChain hS eM eN k; let hm := (hS.2.1 cur.1 cur.2 (eM k)).choose_spec
    ⟨(hS.2.2 _ hm.1 (eN k)).choose, (hS.2.2 _ hm.1 (eN k)).choose_spec.1⟩

private lemma bfChain_step {S : Set (M ≃ₚ[L] N)} (hS : IsBackAndForthSystem S)
    (eM : ℕ → M) (eN : ℕ → N) (k : ℕ) : (bfChain hS eM eN k).1 ≤ (bfChain hS eM eN (k + 1)).1 ∧
      eM k ∈ (bfChain hS eM eN (k + 1)).1.dom ∧ eN k ∈ (bfChain hS eM eN (k + 1)).1.cod := by
  dsimp only [bfChain]; set cur := bfChain hS eM eN k
  have hm := (hS.2.1 cur.1 cur.2 (eM k)).choose_spec; have hn := (hS.2.2 _ hm.1 (eN k)).choose_spec
  exact ⟨hm.2.2.trans hn.2.2, PartialEquiv.dom_le_dom hn.2.2 hm.2.1, hn.2.1⟩

/-- Any back-and-forth system between countable `L`-structures yields a global `L`-isomorphism
via a monotone chain of partial `L`-isomorphisms and `DirectLimit.partialEquivLimit`. -/
theorem IsBackAndForthSystem.nonempty_equiv_of_countable [Countable M] [Countable N]
    {S : Set (M ≃ₚ[L] N)} (hS : IsBackAndForthSystem S) : Nonempty (M ≃[L] N) := by
  classical
  by_cases hM : Nonempty M <;> by_cases hN : Nonempty N
  · have := hM; have := hN; obtain ⟨eM, hsurjM⟩ := exists_surjective_nat M
    obtain ⟨eN, hsurjN⟩ := exists_surjective_nat N
    let ch : ℕ →o M ≃ₚ[L] N := ⟨fun k ↦ (bfChain hS eM eN k).1,
      monotone_nat_of_le_succ fun k ↦ (bfChain_step hS eM eN k).1⟩
    exact ⟨(DirectLimit.partialEquivLimit ch).toEquivOfEqTop
      (eq_top_iff.mpr fun m _ ↦ let ⟨k, hk⟩ := hsurjM m; DirectLimit.dom_partialEquivLimit ch ▸
        le_iSup (fun i ↦ (ch i).dom) (k + 1) (hk ▸ (bfChain_step hS eM eN k).2.1))
      (eq_top_iff.mpr fun n _ ↦ let ⟨k, hk⟩ := hsurjN n; DirectLimit.cod_partialEquivLimit ch ▸
        le_iSup (fun i ↦ (ch i).cod) (k + 1) (hk ▸ (bfChain_step hS eM eN k).2.2))⟩
  · obtain ⟨m₀⟩ := hM; obtain ⟨f₀, hf₀⟩ := hS.1; obtain ⟨g, _, hm, _⟩ := hS.2.1 f₀ hf₀ m₀
    exact False.elim (hN ⟨(g.toEquiv ⟨m₀, hm⟩ : N)⟩)
  · obtain ⟨n₀⟩ := hN; obtain ⟨f₀, hf₀⟩ := hS.1; obtain ⟨g, _, hn, _⟩ := hS.2.2 f₀ hf₀ n₀
    exact False.elim (hM ⟨(g.toEquiv.symm ⟨n₀, hn⟩ : M)⟩)
  · have : IsEmpty M := not_nonempty_iff.mp hM; have : IsEmpty N := not_nonempty_iff.mp hN
    obtain ⟨f₀, _⟩ := hS.1; exact ⟨f₀.toEquivOfEqTop
      (Substructure.ext fun m ↦ isEmptyElim m) (Substructure.ext fun n' ↦ isEmptyElim n')⟩

/-- **Fraïssé–Karp Countable Back-and-Forth Theorem**: every `IsBackAndForthSystem` between
countable `L`-structures yields `M ≃[L] N` and elementary equivalence `M ≅[L] N`. -/
theorem backForthSystem_partialIso_countableElemEq [Countable M] [Countable N]
    {S : Set (M ≃ₚ[L] N)} (hS : IsBackAndForthSystem S) : Nonempty (M ≃[L] N) ∧ (M ≅[L] N) :=
  let ⟨e⟩ := hS.nonempty_equiv_of_countable; ⟨⟨e⟩, StrongHomClass.elementarilyEquivalent e⟩
end WithStructures
/-- Any back-and-forth system between `L`-structures induces `ℒ`-equivalence in every abstract
logic satisfying `AbstractLogic.HasKarpProperty`. -/
theorem IsBackAndForthSystem.abstractLogic_equiv_of_hasKarpProperty
    {ℒ : AbstractLogic.{u, v, w, s}} [ℒ.HasKarpProperty] {L : Language.{u, v}} {M N : Type w}
    [L.Structure M] [L.Structure N] {S : Set (M ≃ₚ[L] N)} (hS : IsBackAndForthSystem S) :
    ℒ.Equiv (L := L) M N := AbstractLogic.HasKarpProperty.equiv_of_potentialIso hS.toPotentialIso

/-- Over a finite relational language, existence of a depth-`k` `IsFiniteBackAndForthSeq` is
equivalent to rank-`k` first-order equivalence `BoundedRankEquiv`. -/
theorem exists_isFiniteBackAndForthSeq_iff_boundedRankEquiv {L : Language.{u, v}}
    [L.IsRelational] [Finite (Σ l, L.Relations l)] {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (k : ℕ) :
    (∃ P : Ordinal.{0} → Set (FinitePartialIso L M N), IsFiniteBackAndForthSeq (k : Ordinal.{0}) P)
      ↔ L.BoundedRankEquiv k (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) :=
  (bfEquiv_iff_exists_isFiniteBackAndForthSeq (L := L)).symm.trans
    ((ehrenfeucht_fraisse_tfae k (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)).out 1 3)

/-- Over a finite relational language, existence of depth-`k` finite back-and-forth sequences for
every `k : ℕ` characterizes elementary equivalence `M ≅[L] N`. -/
theorem forall_isFiniteBackAndForthSeq_iff_elementarilyEquivalent {L : Language.{u, v}}
    [L.IsRelational] [Finite (Σ l, L.Relations l)] {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    (∀ k : ℕ, ∃ P : Ordinal.{0} → Set (FinitePartialIso L M N),
      IsFiniteBackAndForthSeq (k : Ordinal.{0}) P) ↔ (M ≅[L] N) := by
  simp_rw [exists_isFiniteBackAndForthSeq_iff_boundedRankEquiv]
  exact forall_boundedRankEquiv_elim0_iff_elementarilyEquivalent

/-- Non-degenerate countable back-and-forth, finite-rank, and infinite-signature witnesses. -/
theorem exists_nontrivial_backForthSystem_and_rank_separations :
    let _ : Language.empty.Structure (ULift.{w} ℕ) := Language.emptyStructure
    let _ : Language.empty.Structure (ULift.{w'} ℕ) := Language.emptyStructure
    let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
    let _ : Language.empty.Structure (Fin 3) := Language.emptyStructure
    Nontrivial (ULift.{w} ℕ) ∧ Nontrivial (ULift.{w'} ℕ) ∧
      (∃ S : Set (ULift.{w} ℕ ≃ₚ[Language.empty] ULift.{w'} ℕ), IsBackAndForthSystem S) ∧
      Nonempty (ULift.{w} ℕ ≃[Language.empty] ULift.{w'} ℕ) ∧
      (ULift.{w} ℕ ≅[Language.empty] ULift.{w'} ℕ) ∧ Language.empty.BoundedRankEquiv 2
        (Fin.elim0 : Fin 0 → Fin 2) (Fin.elim0 : Fin 0 → Fin 3) ∧
      ¬ Language.empty.BoundedRankEquiv 3 (Fin.elim0 : Fin 0 → Fin 2)
        (Fin.elim0 : Fin 0 → Fin 3) ∧
      (FinSuppBits ≅[TauCeti.natPredicateLanguage] FinSuppBitsWithAllTrue) ∧ ¬ (∃ S :
        Set (FinSuppBits ≃ₚ[TauCeti.natPredicateLanguage] FinSuppBitsWithAllTrue),
          IsBackAndForthSystem S) := by
  intro _ _ _ _
  have hS := isBackAndForthSystem_ofEquiv (⟨Equiv.ulift.trans Equiv.ulift.symm, fun f ↦ f.elim,
    fun R ↦ R.elim⟩ : ULift.{w} ℕ ≃[Language.empty] ULift.{w'} ℕ)
  obtain ⟨hIso, hElem⟩ := backForthSystem_partialIso_countableElemEq hS
  refine ⟨⟨⟨ULift.up 0, ULift.up 1, by simp⟩⟩, ⟨⟨ULift.up 0, ULift.up 1, by simp⟩⟩, ⟨_, hS⟩,
    hIso, hElem, boundedRankEquiv_two_fin_two_fin_three,
    not_boundedRankEquiv_three_fin_two_fin_three,
    elementarilyEquivalent_finSuppBits_finSuppBitsWithAllTrue, fun ⟨_, hS'⟩ ↦ ?_⟩
  obtain ⟨T, hT⟩ := TauCeti.potentialIso_iff_exists_isTupleBFSystem.mp hS'.toPotentialIso
  exact not_bfEquiv_omega0_finSuppBits_finSuppBitsWithAllTrue.{0}
    (hT.bfEquiv.{0} .omega0 hT.empty_mem)
end BackAndForth

/-! ### 2. Lindström's First Characterization Theorem -/

section LindstromFirst
open FirstOrder.Language
/-- Summary of Ebbinghaus–Flum–Thomas regularity closure properties from `IsRegular`. -/
theorem abstractLogic_regular_closure_summary (ℒ : AbstractLogic.{u, v, w, s}) [ℒ.IsRegular] :
    ℒ.IsNegationClosed ∧ ℒ.IsConjunctionClosed ∧ ℒ.IsDisjunctionClosed ∧
      ℒ.HasTopSentence ∧ ℒ.IsExistentiallyClosed ∧ ℒ.IsUniversallyClosed ∧
      ℒ.HasRelativization :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance⟩

/-- **Lindström's First Theorem (Countable-Compactness Form)**: for every regular abstract logic `ℒ`
with finite occurrence, expressive equivalence to `firstOrder` is equivalent to countable
compactness plus countable DLS, and no strict extension satisfies both. -/
theorem lindstromFirstTheorem_compactLowenheim_isFO (ℒ : AbstractLogic.{u, v, w, s})
    [ℒ.IsRegular] [ℒ.HasFiniteOccurrence] :
    (ℒ.ExpressivelyEquiv AbstractLogic.firstOrder.{u, v, w} ↔
        ℒ.IsCountablyCompact ∧ ℒ.HasCountableDLS) ∧
      ((AbstractLogic.firstOrder.{u, v, w}).ExpressivelyLt ℒ →
        ¬ (ℒ.IsCountablyCompact ∧ ℒ.HasCountableDLS)) :=
  ⟨AbstractLogic.expressivelyEquiv_firstOrder_iff_isCountablyCompact_and_hasCountableDLS,
    fun h ↦ AbstractLogic.not_isCountablyCompact_and_hasCountableDLS_of_expressivelyLt h⟩

/-- **Lindström's First Theorem (Full-Compactness Form)**: over `Type (max u v w)`, expressive
equivalence of a regular finite-occurrence logic `ℒ` to `firstOrder` is equivalent to full
compactness plus `HasCountableDLS`, and no strict extension satisfies both. -/
theorem lindstromFirstTheorem_fullCompactness (ℒ : AbstractLogic.{u, v, max u v w, s})
    [ℒ.IsRegular] [ℒ.HasFiniteOccurrence] :
    (ℒ.ExpressivelyEquiv AbstractLogic.firstOrder.{u, v, max u v w} ↔
        ℒ.IsCompact ∧ ℒ.HasCountableDLS) ∧
      ((AbstractLogic.firstOrder.{u, v, max u v w}).ExpressivelyLt ℒ →
        ¬ (ℒ.IsCompact ∧ ℒ.HasCountableDLS)) :=
  ⟨AbstractLogic.expressivelyEquiv_firstOrder_iff_isCompact_and_hasCountableDLS,
    fun h ↦ AbstractLogic.not_isCompact_and_hasCountableDLS_of_expressivelyLt h⟩

/-- Four-way Karp equivalence for Lindström's First Theorem. -/
theorem lindstromFirstTheorem_karp_tfae (ℒ : AbstractLogic.{u, v, w, s})
    [ℒ.IsRegular] [ℒ.HasFiniteOccurrence] :
    List.TFAE [ℒ.ExpressivelyEquiv AbstractLogic.firstOrder.{u, v, w},
       ℒ.ExpressivelyLe AbstractLogic.firstOrder.{u, v, w},
       ℒ.IsCountablyCompact ∧ ℒ.HasCountableDLS, ℒ.IsCountablyCompact ∧ ℒ.HasKarpProperty] :=
  AbstractLogic.lindstrom_first_countable_tfae ℒ

/-- The finite-even-cardinality logic `evenFinite` satisfies `HasCountableDLS`. -/
theorem evenFinite_hasCountableDLS : (AbstractLogic.evenFinite.{u, v, w}).HasCountableDLS where
  exists_countable_model {L} _ _ φ hsat := by
    let _ := Language.Inhabited.trivialStructure L (α := ULift.{w} PUnit)
    let _ := Language.Inhabited.trivialStructure L (α := ULift.{w} Bool)
    cases φ with
    | bot =>
      obtain ⟨M, _, _, hM⟩ := hsat
      exact False.elim
        ((AbstractLogic.evenFinite_realize M .bot).mp (hM _ (Set.mem_singleton _)))
    | top => exact ⟨ULift.{w} PUnit, inferInstance, inferInstance, inferInstance,
        (AbstractLogic.evenFinite_realize _ .top).mpr trivial⟩
    | evenFin => exact ⟨ULift.{w} Bool, inferInstance, inferInstance, inferInstance,
        (AbstractLogic.evenFinite_realize _ .evenFin).mpr ⟨inferInstance, ⟨1, by simp⟩⟩⟩
    | notEvenFin => exact ⟨ULift.{w} PUnit, inferInstance, inferInstance, inferInstance,
        (AbstractLogic.evenFinite_realize _ .notEvenFin).mpr fun ⟨_, k, hk⟩ ↦ by
          simp only [Nat.card_unique] at hk; omega⟩

open AbstractLogic in
/-- Sharpness witnesses across `firstOrder`, `omega1`, `cardLogic (aleph 1)`, and `evenFinite`. -/
theorem lindstromFirst_sharpness_witnesses :
    (firstOrder.{u, v, max u v w}).IsRegular ∧ (firstOrder.{u, v, max u v w}).HasFiniteOccurrence ∧
      (firstOrder.{u, v, max u v w}).IsCompact ∧ (firstOrder.{u, v, max u v w}).HasCountableDLS ∧
      (firstOrder.{u, v, w}).ExpressivelyLt omega1.{u, v, w} ∧ (omega1.{u, v, w}).IsRegular ∧
      (omega1.{u, v, w}).HasCountableDLS ∧ ¬ (omega1.{u, v, w}).IsCountablyCompact ∧
      ¬ (omega1.{u, v, w}).HasFiniteOccurrence ∧
      (firstOrder.{u, v, w}).ExpressivelyLt (cardLogic.{u, v, w} (Cardinal.aleph 1)) ∧
      ¬ (cardLogic.{u, v, w} (Cardinal.aleph 1)).HasCountableDLS ∧
      (evenFinite.{u, v, w}).IsBooleanClosed ∧ (evenFinite.{u, v, w}).IsCompact ∧
      (evenFinite.{u, v, w}).HasCountableDLS ∧ (evenFinite.{u, v, w}).HasKarpProperty ∧
      ¬ (firstOrder.{u, v, w}).ExpressivelyLe evenFinite.{u, v, w} :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, expressivelyLt_firstOrder_omega1,
    inferInstance, inferInstance, not_isCountablyCompact_omega1, not_hasFiniteOccurrence_omega1,
    expressivelyLt_firstOrder_cardLogic Cardinal.aleph0_lt_aleph_one,
    not_hasCountableDLS_cardLogic_aleph1, evenFinite_sharpness_summary.1,
    evenFinite_sharpness_summary.2.1, evenFinite_hasCountableDLS,
    evenFinite_sharpness_summary.2.2.1, evenFinite_sharpness_summary.2.2.2.1⟩
end LindstromFirst

/-! ### 3. Lindström's Second Characterization Theorem -/

section LindstromSecond
open FirstOrder.Language
open ComputableLanguage (encodeRel)
/-- Effective Gödel syntax and recursively enumerable validity presentation for an abstract logic
`ℒ : AbstractLogic.{0, 0, 0, s}` over a computable language `L`. -/
structure EffectiveValidityCoding (ℒ : AbstractLogic.{0, 0, 0, s})
    (L : Language.{0, 0}) [ComputableLanguage L] where
  /-- Injective Gödel numbering of `ℒ`-sentences over `L`. -/ code : ℒ.Sentence L → ℕ
  /-- Injectivity of `code`. -/ code_injective : Function.Injective code
  /-- Effective embedding of first-order `L`-sentences. -/ ofFO : L.Sentence → ℒ.Sentence L
  /-- Semantic faithfulness of `ofFO`. -/
  realize_ofFO : ∀ (M : Type) [L.Structure M] (α : L.Sentence), ℒ.Realize M (ofFO α) ↔ M ⊨ α
  /-- Computable compiler tracking `encodeSentence α ↦ code (ofFO α)`. -/ ofFOCode : ℕ → ℕ
  /-- Computability of `ofFOCode`. -/ computable_ofFOCode : Computable ofFOCode
  /-- Equivariance of `ofFOCode`. -/
  ofFOCode_spec : ∀ α : L.Sentence, ofFOCode (encodeSentence α) = code (ofFO α)
  /-- Effective implication connective. -/ imp : ℒ.Sentence L → ℒ.Sentence L → ℒ.Sentence L
  /-- Semantic faithfulness of `imp`. -/ realize_imp : ∀ (M : Type) [L.Structure M]
    (φ ψ : ℒ.Sentence L), ℒ.Realize M (imp φ ψ) ↔ (ℒ.Realize M φ → ℒ.Realize M ψ)
  /-- Computable binary code operation tracking `imp`. -/ impCode : ℕ → ℕ → ℕ
  /-- Computability of `impCode`. -/ computable₂_impCode : Computable₂ impCode
  /-- Equivariance of `impCode`. -/
  impCode_spec : ∀ φ ψ : ℒ.Sentence L, impCode (code φ) (code ψ) = code (imp φ ψ)
  /-- Recursively enumerable predicate of Gödel codes of `ℒ`-valid sentences. -/ rePred_validCodes :
    REPred fun c : ℕ ↦ ∃ φ : ℒ.Sentence L, ℒ.Entails (∅ : ℒ.Theory L) φ ∧ code φ = c
namespace EffectiveValidityCoding
variable {ℒ : AbstractLogic.{0, 0, 0, s}} {L : Language.{0, 0}} [ComputableLanguage L]
  (E : EffectiveValidityCoding ℒ L)
/-- The predicate of Gödel codes of `ℒ`-valid sentences with respect to `E`. -/
@[expose] def validCodes : ℕ → Prop :=
  fun c ↦ ∃ φ : ℒ.Sentence L, ℒ.Entails (∅ : ℒ.Theory L) φ ∧ E.code φ = c

/-- Definitional unfolding of `EffectiveValidityCoding.validCodes`. -/
theorem validCodes_def :
    E.validCodes = fun c ↦ ∃ φ : ℒ.Sentence L, ℒ.Entails (∅ : ℒ.Theory L) φ ∧ E.code φ = c := rfl

/-- Membership characterization for `EffectiveValidityCoding.validCodes`. -/
@[simp, grind =] theorem validCodes_iff (c : ℕ) :
    E.validCodes c ↔ ∃ φ : ℒ.Sentence L, ℒ.Entails (∅ : ℒ.Theory L) φ ∧ E.code φ = c := Iff.rfl

/-- An encoded sentence `φ` has its code in `E.validCodes` iff `φ` is `ℒ`-valid. -/
theorem validCodes_code_iff (φ : ℒ.Sentence L) :
    E.validCodes (E.code φ) ↔ ℒ.Entails (∅ : ℒ.Theory L) φ :=
  ⟨fun ⟨_, hval, heq⟩ ↦ E.code_injective heq ▸ hval, fun hval ↦ ⟨φ, hval, rfl⟩⟩
end EffectiveValidityCoding
/-- An abstract logic `ℒ` has recursively enumerable validities if every finite computable
language admits an `EffectiveValidityCoding ℒ L`. -/
class HasREValidities (ℒ : AbstractLogic.{0, 0, 0, s}) : Prop where
  /-- Every finite computable signature admits an effective validity coding. -/ effective_coding :
    ∀ (L : Language.{0, 0}) [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
      [ComputableLanguage L], Nonempty (EffectiveValidityCoding ℒ L)

/-- Characterization of `HasREValidities`. -/
@[simp, grind =] theorem hasREValidities_iff (ℒ : AbstractLogic.{0, 0, 0, s}) :
    HasREValidities ℒ ↔ ∀ (L : Language.{0, 0}) [Finite (Σ n, L.Functions n)]
      [Finite (Σ n, L.Relations n)] [ComputableLanguage L],
      Nonempty (EffectiveValidityCoding ℒ L) := ⟨fun h ↦ h.effective_coding, fun h ↦ ⟨h⟩⟩

/-- Definitional unfolding of `HasREValidities`. -/
theorem hasREValidities_def (ℒ : AbstractLogic.{0, 0, 0, s}) : HasREValidities ℒ =
    (∀ (L : Language.{0, 0}) [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
      [ComputableLanguage L], Nonempty (EffectiveValidityCoding ℒ L)) :=
  propext (hasREValidities_iff ℒ)

/-- `firstOrder`-validity over nonempty structures coincides with Hilbert provability from `∅`. -/
theorem firstOrder_entails_empty_iff_provable {L : Language.{0, 0}} (σ : L.Sentence) :
    (AbstractLogic.firstOrder.{0, 0, 0}).Entails (∅ : (AbstractLogic.firstOrder).Theory L) σ ↔
      Theory.Provable (∅ : L.Theory) σ := by
  rw [Theory.provable_iff_models (∅ : L.Theory) σ, Theory.models_sentence_iff]
  exact ⟨fun h M ↦ h M.Carrier (fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem)),
    fun h M _ _ _ ↦ h (Theory.ModelType.of (∅ : L.Theory) M)⟩

/-- Canonical `EffectiveValidityCoding` for `AbstractLogic.firstOrder.{0, 0, 0}`. -/
@[expose] def firstOrderEffectiveValidityCoding (L : Language.{0, 0}) [ComputableLanguage L] :
    EffectiveValidityCoding AbstractLogic.firstOrder.{0, 0, 0} L where
  code := encodeSentence; code_injective := encodeSentence_injective; ofFO := id
  realize_ofFO M _ α := AbstractLogic.firstOrder_realize M α
  ofFOCode := id; computable_ofFOCode := Computable.id; ofFOCode_spec _ := rfl
  imp := BoundedFormula.imp
  realize_imp M _ φ ψ := BoundedFormula.realize_imp (M := M) (φ := (φ : L.Sentence)) (ψ := ψ)
  impCode := FirstOrder.Language.impCode; computable₂_impCode := primrec₂_impCode.to_comp
  impCode_spec φ ψ := encodeBoundedFormula_imp (φ : L.Sentence) ψ
  rePred_validCodes := by
    refine (Theory.isRE_consequenceCodes_of_isRE (L := L)
      (Theory.IsRE.of_finite Set.finite_empty)).of_eq fun c ↦
        exists_congr fun σ ↦ and_congr_left fun _ ↦ ?_
    rw [← Theory.provable_iff_models (∅ : L.Theory) σ, ← firstOrder_entails_empty_iff_provable σ]

/-- Non-vacuity witness: `AbstractLogic.firstOrder.{0, 0, 0}` satisfies `HasREValidities`. -/
instance instHasREValiditiesFirstOrder : HasREValidities AbstractLogic.firstOrder.{0, 0, 0} where
  effective_coding L _ _ _ := ⟨firstOrderEffectiveValidityCoding L⟩

private inductive SecExtraRel : ℕ → Type
  | domPred : SecExtraRel 1 | ordLe : SecExtraRel 2 | leftPred : SecExtraRel 1
  | rightPred : SecExtraRel 1 | idxPred : SecExtraRel 1 | atDepth : SecExtraRel 2
  | graphRel : SecExtraRel 3

private def secLang (L₀ : Language.{0, 0}) : Language.{0, 0} :=
  ⟨fun n ↦ L₀.Functions n ⊕ L₀.Functions n,
   fun n ↦ ((L₀.Relations n ⊕ L₀.Relations n) ⊕ ArithRel n) ⊕ SecExtraRel n⟩

private def secInl (L₀ : Language.{0, 0}) : L₀ →ᴸ secLang L₀ :=
  ⟨fun _ ↦ .inl, fun _ ↦ .inl ∘ .inl ∘ .inl⟩

private def secInr (L₀ : Language.{0, 0}) : L₀ →ᴸ secLang L₀ :=
  ⟨fun _ ↦ .inr, fun _ ↦ .inl ∘ .inl ∘ .inr⟩

private noncomputable def secArith (L₀ : Language.{0, 0}) : arithRelLang →ᴸ secLang L₀ :=
  ⟨fun _ ↦ Empty.elim, fun _ ↦ .inl ∘ .inr⟩
section SecHelper
variable (L₀ : Language.{0, 0})
private abbrev secDomPred : (secLang L₀).Relations 1 := .inr .domPred

private abbrev secOrdLe : (secLang L₀).Relations 2 := .inr .ordLe

private abbrev secLeftPred : (secLang L₀).Relations 1 := .inr .leftPred

private abbrev secRightPred : (secLang L₀).Relations 1 := .inr .rightPred

private abbrev secIdxPred : (secLang L₀).Relations 1 := .inr .idxPred

private abbrev secAtDepth : (secLang L₀).Relations 2 := .inr .atDepth

private abbrev secGraphRel : (secLang L₀).Relations 3 := .inr .graphRel
end SecHelper
private abbrev IsDom (L₀ : Language.{0, 0}) {W : Type} [(secLang L₀).Structure W] (d : W) :=
  Structure.RelMap (secDomPred L₀) ![d]

private abbrev OrdLe (L₀ : Language.{0, 0}) {W : Type} [(secLang L₀).Structure W] (a b : W) :=
  Structure.RelMap (secOrdLe L₀) ![a, b]

private abbrev IsLeft (L₀ : Language.{0, 0}) {W : Type} [(secLang L₀).Structure W] (x : W) :=
  Structure.RelMap (secLeftPred L₀) ![x]

private abbrev IsRight (L₀ : Language.{0, 0}) {W : Type} [(secLang L₀).Structure W] (y : W) :=
  Structure.RelMap (secRightPred L₀) ![y]

private abbrev IsIdx (L₀ : Language.{0, 0}) {W : Type} [(secLang L₀).Structure W] (s : W) :=
  Structure.RelMap (secIdxPred L₀) ![s]

private abbrev AtDepth (L₀ : Language.{0, 0}) {W : Type} [(secLang L₀).Structure W] (s d : W) :=
  Structure.RelMap (secAtDepth L₀) ![s, d]

private abbrev InGraph (L₀ : Language.{0, 0}) {W : Type} [(secLang L₀).Structure W] (s x y : W) :=
  Structure.RelMap (secGraphRel L₀) ![s, x, y]

private abbrev IsImmPred (L₀ : Language.{0, 0}) {W : Type} [(secLang L₀).Structure W] (p x : W) :=
  IsDom L₀ p ∧ IsDom L₀ x ∧ OrdLe L₀ p x ∧ p ≠ x ∧
    ∀ w : W, IsDom L₀ w → OrdLe L₀ p w → p ≠ w → OrdLe L₀ x w

private instance instFiniteFunctionsSecLang {L₀ : Language.{0, 0}} [Finite (Σ n, L₀.Functions n)] :
    Finite (Σ n, (secLang L₀).Functions n) :=
  Finite.of_equiv _ (Equiv.sigmaSumDistrib L₀.Functions L₀.Functions).symm

private instance instFiniteRelationsSecLang {L₀ : Language.{0, 0}} [Finite (Σ n, L₀.Relations n)] :
    Finite (Σ n, (secLang L₀).Relations n) :=
  have : Finite (Σ n, ArithRel n) := Finite.of_surjective (![⟨1, .zero⟩, ⟨2, .le⟩, ⟨3, .add⟩,
    ⟨3, .mul⟩] : Fin 4 → Σ n, ArithRel n) fun ⟨_, r⟩ ↦ by
      cases r; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  have : Finite (Σ n, SecExtraRel n) := Finite.of_surjective (![⟨1, .domPred⟩, ⟨2, .ordLe⟩,
      ⟨1, .leftPred⟩, ⟨1, .rightPred⟩, ⟨1, .idxPred⟩, ⟨2, .atDepth⟩, ⟨3, .graphRel⟩] :
      Fin 7 → Σ n, SecExtraRel n) fun ⟨_, r⟩ ↦ by
        cases r; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩]
  have : Finite (Σ n, L₀.Relations n ⊕ L₀.Relations n) :=
    Finite.of_equiv _ (Equiv.sigmaSumDistrib _ _).symm
  have : Finite (Σ n, (L₀.Relations n ⊕ L₀.Relations n) ⊕ ArithRel n) :=
    Finite.of_equiv _ (Equiv.sigmaSumDistrib _ _).symm
  Finite.of_equiv _ (Equiv.sigmaSumDistrib _ _).symm

private lemma realize_rel2 {L' : Language.{0, 0}} {W : Type} [L'.Structure W] (R : L'.Relations 2)
    {n : ℕ} (t₀ t₁ : L'.Term (Empty ⊕ Fin n)) (v : Empty → W) (xs : Fin n → W) :
    (R.boundedFormula ![t₀, t₁]).Realize v xs ↔
      Structure.RelMap R ![t₀.realize (Sum.elim v xs), t₁.realize (Sum.elim v xs)] :=
  BoundedFormula.realize_rel.trans (Eq.to_iff (congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)))

private lemma realize_rel3 {L' : Language.{0, 0}} {W : Type} [L'.Structure W] (R : L'.Relations 3)
    {n : ℕ} (t₀ t₁ t₂ : L'.Term (Empty ⊕ Fin n)) (v : Empty → W) (xs : Fin n → W) :
    (R.boundedFormula ![t₀, t₁, t₂]).Realize v xs ↔ Structure.RelMap R
      ![t₀.realize (Sum.elim v xs), t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] :=
  BoundedFormula.realize_rel.trans (Eq.to_iff (congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)))

private def secImmPredF (L₀ : Language.{0, 0}) {n : ℕ} (p x : Fin n) :
    (secLang L₀).BoundedFormula Empty n :=
  (secDomPred L₀).boundedFormula₁ (&p) ⊓ ((secDomPred L₀).boundedFormula₁ (&x) ⊓
    ((secOrdLe L₀).boundedFormula ![&p, &x] ⊓ (∼((&p).bdEqual (&x)) ⊓
      (((secDomPred L₀).boundedFormula₁ (&(Fin.last n)) ⊓ (secOrdLe L₀).boundedFormula
          ![&p.castSucc, &(Fin.last n)] ⊓ ∼((&p.castSucc).bdEqual (&(Fin.last n)))).imp
        ((secOrdLe L₀).boundedFormula ![&x.castSucc, &(Fin.last n)])).all)))

private def secOrderSentence (L₀ : Language.{0, 0}) : (secLang L₀).Sentence :=
  let dom {n : ℕ} (i : Fin n) := (secDomPred L₀).boundedFormula₁ (&i)
  let le {n : ℕ} (i j : Fin n) := (secOrdLe L₀).boundedFormula ![&i, &j]
  (dom 0).ex ⊓ (((dom 0).imp (le 0 0)).all ⊓
    (((dom 0 ⊓ dom 1 ⊓ le 0 1 ⊓ le 1 0).imp ((&0).bdEqual (&1))).all.all ⊓
      (((dom 0 ⊓ dom 1).imp (le 0 1 ⊔ le 1 0)).all.all ⊓
        ((dom 0 ⊓ ((dom 1).imp (le 0 1)).all).ex ⊓
          ((dom 0).imp (((dom 1).imp (le 0 1)).all ⊔ (secImmPredF L₀ 1 0).ex)).all))))

private noncomputable def secMapFunsFormula (L₀ : Language.{0, 0})
    [Finite (Σ l, L₀.Functions l)] : (secLang L₀).BoundedFormula Empty 1 :=
  BoundedFormula.iInf fun s : Σ m, L₀.Functions m ↦
    let v0 : Fin (1 + s.1 + s.1 + 2) := Fin.castAdd 2 (Fin.castAdd s.1 (Fin.castAdd s.1 0))
    let vx (i : Fin s.1) := Fin.castAdd 2 (Fin.castAdd s.1 (Fin.natAdd 1 i))
    let vy (i : Fin s.1) := Fin.castAdd 2 (Fin.natAdd (1 + s.1) i)
    allLast (n := 1) (k := s.1) (allLast (n := 1 + s.1) (k := s.1) (allLast (n := 1 + s.1 + s.1)
      (k := 2) ((BoundedFormula.iInf fun i : Fin s.1 ↦ (secGraphRel L₀).boundedFormula
          ![&v0, &(vx i), &(vy i)]) ⊓ (secGraphRel L₀).boundedFormula ![&v0,
            &(Fin.natAdd (1 + s.1 + s.1) 0), &(Fin.natAdd (1 + s.1 + s.1) 1)] |>.imp
        (((Term.func ((secInl L₀).onFunction s.2) (fun i ↦ &(vx i))).bdEqual
            (&(Fin.natAdd (1 + s.1 + s.1) 0))).iff
          ((Term.func ((secInr L₀).onFunction s.2) (fun i ↦ &(vy i))).bdEqual
            (&(Fin.natAdd (1 + s.1 + s.1) 1)))))))

private noncomputable def secMapRelsFormula (L₀ : Language.{0, 0})
    [Finite (Σ l, L₀.Relations l)] : (secLang L₀).BoundedFormula Empty 1 :=
  BoundedFormula.iInf fun s : Σ m, L₀.Relations m ↦
    allLast (n := 1) (k := s.1) (allLast (n := 1 + s.1) (k := s.1)
      ((BoundedFormula.iInf fun i : Fin s.1 ↦ (secGraphRel L₀).boundedFormula
          ![&(Fin.castAdd s.1 (Fin.castAdd s.1 0)),
            &(Fin.castAdd s.1 (Fin.natAdd 1 i)), &(Fin.natAdd (1 + s.1) i)]).imp
        ((((secInl L₀).onRelation s.2).boundedFormula
            (fun i ↦ &(Fin.castAdd s.1 (Fin.natAdd 1 i)))).iff
          (((secInr L₀).onRelation s.2).boundedFormula (fun i ↦ &(Fin.natAdd (1 + s.1) i))))))

private noncomputable def secBFSentence (L₀ : Language.{0, 0})
    [Finite (Σ l, L₀.Functions l)] [Finite (Σ l, L₀.Relations l)] : (secLang L₀).Sentence :=
  let idx {n : ℕ} (i : Fin n) := (secIdxPred L₀).boundedFormula₁ (&i)
  let lf {n : ℕ} (i : Fin n) := (secLeftPred L₀).boundedFormula₁ (&i)
  let rf {n : ℕ} (i : Fin n) := (secRightPred L₀).boundedFormula₁ (&i)
  let dom {n : ℕ} (i : Fin n) := (secDomPred L₀).boundedFormula₁ (&i)
  let le {n : ℕ} (i j : Fin n) := (secOrdLe L₀).boundedFormula ![&i, &j]
  let ad {n : ℕ} (s d : Fin n) := (secAtDepth L₀).boundedFormula ![&s, &d]
  let gr {n : ℕ} (s x y : Fin n) := (secGraphRel L₀).boundedFormula ![&s, &x, &y]
  secOrderSentence L₀ ⊓ (predSubstructureSentence (secInl L₀) (secLeftPred L₀) ⊓
    (predSubstructureSentence (secInr L₀) (secRightPred L₀) ⊓
      ((idx 0 ⊓ (dom 1 ⊓ (((dom 2).imp (le 2 1)).all ⊓ ad 0 1))).ex.ex ⊓
        (((idx 0).imp (((gr 0 1 2).imp (lf 1 ⊓ rf 2)).all.all ⊓
          (((gr 0 1 2 ⊓ gr 0 1 3).imp ((&2).bdEqual (&3))).all.all.all ⊓
            (((gr 0 1 3 ⊓ gr 0 2 3).imp ((&1).bdEqual (&2))).all.all.all ⊓
              (secMapFunsFormula L₀ ⊓ secMapRelsFormula L₀))))).all ⊓
          (((idx 0 ⊓ (ad 0 1 ⊓ (secImmPredF L₀ 2 1 ⊓ lf 3))).imp ((idx 4 ⊓ (ad 4 2 ⊓
            (((gr 0 5 6).imp (gr 4 5 6)).all.all ⊓ (rf 5 ⊓ gr 4 3 5).ex))).ex)).all.all.all.all ⊓
          ((idx 0 ⊓ (ad 0 1 ⊓ (secImmPredF L₀ 2 1 ⊓ rf 3))).imp ((idx 4 ⊓ (ad 4 2 ⊓
            (((gr 0 5 6).imp (gr 4 5 6)).all.all ⊓ (lf 5 ⊓ gr 4 5 3).ex))).ex)).all.all.all.all)))))

private lemma realize_secImmPredF {L₀ : Language.{0, 0}} {W : Type} [(secLang L₀).Structure W]
    {n : ℕ} (p x : Fin n) (v : Empty → W) (xs : Fin n → W) :
    (secImmPredF L₀ p x).Realize v xs ↔ IsImmPred L₀ (xs p) (xs x) := by
  simp only [secImmPredF, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    BoundedFormula.realize_rel₁, realize_rel2, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Fin.snoc_castSucc, Fin.snoc_last, and_imp]

private lemma snoc_at {W : Type w} {n : ℕ} (v : Fin n → W) (a : W) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ ↦ W) v a i = if h : i.1 < n then v ⟨i.1, h⟩ else a := by
  split_ifs with h
  · exact Fin.snoc_castSucc (α := fun _ ↦ W) a v ⟨i.1, h⟩
  · rw [show i = Fin.last n from Fin.ext (by rw [Fin.val_last]; omega), Fin.snoc_last]

private lemma realize_secBFSentence_iff {L₀ : Language.{0, 0}} [Finite (Σ l, L₀.Functions l)]
    [Finite (Σ l, L₀.Relations l)] {W : Type} [(secLang L₀).Structure W] :
    W ⊨ secBFSentence L₀ ↔
      ((∃ d : W, IsDom L₀ d) ∧ (∀ d : W, IsDom L₀ d → OrdLe L₀ d d) ∧
        (∀ a b : W, IsDom L₀ a → IsDom L₀ b → OrdLe L₀ a b → OrdLe L₀ b a → a = b) ∧
        (∀ a b : W, IsDom L₀ a → IsDom L₀ b → OrdLe L₀ a b ∨ OrdLe L₀ b a) ∧
        (∃ z : W, IsDom L₀ z ∧ ∀ d : W, IsDom L₀ d → OrdLe L₀ z d) ∧
        (∀ x : W, IsDom L₀ x → (∀ y : W, IsDom L₀ y → OrdLe L₀ x y) ∨ ∃ p : W, IsImmPred L₀ p x)) ∧
      ((∃ x : W, IsLeft L₀ x) ∧ ∀ {m} (f : L₀.Functions m) (xs : Fin m → W),
        (∀ i, IsLeft L₀ (xs i)) → IsLeft L₀ (Structure.funMap ((secInl L₀).onFunction f) xs)) ∧
      ((∃ y : W, IsRight L₀ y) ∧ ∀ {m} (f : L₀.Functions m) (ys : Fin m → W),
        (∀ i, IsRight L₀ (ys i)) → IsRight L₀ (Structure.funMap ((secInr L₀).onFunction f) ys)) ∧
      (∃ s m : W, IsIdx L₀ s ∧ IsDom L₀ m ∧ (∀ d : W, IsDom L₀ d → OrdLe L₀ d m) ∧
        AtDepth L₀ s m) ∧
      (∀ {s : W}, IsIdx L₀ s → (∀ x y : W, InGraph L₀ s x y → IsLeft L₀ x ∧ IsRight L₀ y) ∧
        (∀ x y₁ y₂ : W, InGraph L₀ s x y₁ → InGraph L₀ s x y₂ → y₁ = y₂) ∧
        (∀ x₁ x₂ y : W, InGraph L₀ s x₁ y → InGraph L₀ s x₂ y → x₁ = x₂) ∧
        (∀ {m} (f : L₀.Functions m) (xs ys : Fin m → W) (x' y' : W), (∀ i, InGraph L₀ s (xs i)
            (ys i)) → InGraph L₀ s x' y' → (Structure.funMap ((secInl L₀).onFunction f) xs = x' ↔
              Structure.funMap ((secInr L₀).onFunction f) ys = y')) ∧
        (∀ {m} (R : L₀.Relations m) (xs ys : Fin m → W), (∀ i, InGraph L₀ s (xs i) (ys i)) →
          (Structure.RelMap ((secInl L₀).onRelation R) xs ↔
            Structure.RelMap ((secInr L₀).onRelation R) ys))) ∧
      (∀ {s d d' x : W}, IsIdx L₀ s → AtDepth L₀ s d → IsImmPred L₀ d' d → IsLeft L₀ x → ∃ t : W,
        IsIdx L₀ t ∧ AtDepth L₀ t d' ∧ (∀ u v : W, InGraph L₀ s u v → InGraph L₀ t u v) ∧
          ∃ y : W, IsRight L₀ y ∧ InGraph L₀ t x y) ∧
      (∀ {s d d' y : W}, IsIdx L₀ s → AtDepth L₀ s d → IsImmPred L₀ d' d → IsRight L₀ y → ∃ t : W,
        IsIdx L₀ t ∧ AtDepth L₀ t d' ∧ (∀ u v : W, InGraph L₀ s u v → InGraph L₀ t u v) ∧
          ∃ x : W, IsLeft L₀ x ∧ InGraph L₀ t x y) := by
  have hmf (v : Empty → W) (ws : Fin 1 → W) : (secMapFunsFormula L₀).Realize v ws ↔
      ∀ {m} (f : L₀.Functions m) (xs ys : Fin m → W) (x' y' : W), (∀ i, InGraph L₀ (ws 0) (xs i)
        (ys i)) → InGraph L₀ (ws 0) x' y' → (Structure.funMap ((secInl L₀).onFunction f) xs = x' ↔
          Structure.funMap ((secInr L₀).onFunction f) ys = y') := by
    simp only [secMapFunsFormula, BoundedFormula.realize_iInf, realize_allLast, realize_rel3,
      BoundedFormula.realize_imp, BoundedFormula.realize_inf, Sigma.forall, Term.realize_func,
      BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual, Function.comp_apply,
      Term.realize_var, Sum.elim_inr, Fin.append_left, Fin.append_right]
    exact ⟨fun h _ f xs ys x' y' hxy hxy' ↦ h _ f xs ys ![x', y'] ⟨hxy, hxy'⟩,
      fun h _ f xs ys zs ⟨hxy, hxy'⟩ ↦ h f xs ys (zs 0) (zs 1) hxy hxy'⟩
  have hmr (v : Empty → W) (ws : Fin 1 → W) : (secMapRelsFormula L₀).Realize v ws ↔
      ∀ {m} (R : L₀.Relations m) (xs ys : Fin m → W), (∀ i, InGraph L₀ (ws 0) (xs i) (ys i)) →
        (Structure.RelMap ((secInl L₀).onRelation R) xs ↔
          Structure.RelMap ((secInr L₀).onRelation R) ys) := by
    simp only [secMapRelsFormula, BoundedFormula.realize_iInf, realize_allLast,
      BoundedFormula.realize_imp, BoundedFormula.realize_iff, realize_rel3, Sigma.forall]
    simp only [BoundedFormula.realize_rel, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      Fin.append_left, Fin.append_right]
  rw [secBFSentence, secOrderSentence]; simp only [Sentence.realize_inf]
  rw [realize_predSubstructureSentence (W := W) (secInl L₀) (secLeftPred L₀),
    realize_predSubstructureSentence (W := W) (secInr L₀) (secRightPred L₀)]
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, BoundedFormula.realize_rel₁,
    realize_rel2, realize_rel3, realize_secImmPredF, hmf, hmr, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, snoc_at, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl, show (3 : Fin 6).1 = 3
    from rfl, show (4 : Fin 6).1 = 4 from rfl, show (5 : Fin 6).1 = 5 from rfl,
    show (4 : Fin 7).1 = 4 from rfl, show (5 : Fin 7).1 = 5 from rfl, show (6 : Fin 7).1 = 6
    from rfl, Nat.lt_irrefl, Nat.zero_lt_succ, Nat.succ_lt_succ_iff, dite_true, dite_false, and_imp]

private def secLeftSub {L₀ : Language.{0, 0}} [Finite (Σ l, L₀.Functions l)]
    [Finite (Σ l, L₀.Relations l)] {W : Type} [(secLang L₀).Structure W]
    (hW : W ⊨ secBFSentence L₀) : @Substructure L₀ W ((secInl L₀).reduct W) :=
  let _ := (secInl L₀).reduct W
  ⟨{w | IsLeft L₀ w}, fun {_} f xs hxs ↦ (realize_secBFSentence_iff.mp hW).2.1.2 f xs hxs⟩

private def secRightSub {L₀ : Language.{0, 0}} [Finite (Σ l, L₀.Functions l)]
    [Finite (Σ l, L₀.Relations l)] {W : Type} [(secLang L₀).Structure W]
    (hW : W ⊨ secBFSentence L₀) : @Substructure L₀ W ((secInr L₀).reduct W) :=
  let _ := (secInr L₀).reduct W
  ⟨{w | IsRight L₀ w}, fun {_} f ys hys ↦ (realize_secBFSentence_iff.mp hW).2.2.1.2 f ys hys⟩

private noncomputable def secDomSub {L₀ : Language.{0, 0}} {W : Type} [(secLang L₀).Structure W] :
    @Substructure arithRelLang W ((secArith L₀).reduct W) :=
  let _ := (secArith L₀).reduct W; ⟨{w | IsDom L₀ w}, fun {_} f ↦ f.elim⟩

private lemma secDom_infinite_chain {L₀ : Language.{0, 0}} [Finite (Σ l, L₀.Functions l)]
    [Finite (Σ l, L₀.Relations l)] {W : Type} [(secLang L₀).Structure W]
    (hW : W ⊨ secBFSentence L₀) (hinf : Infinite (secDomSub (L₀ := L₀) (W := W))) :
    ∃ (s₀ : W) (d : ℕ → W), IsIdx L₀ s₀ ∧ AtDepth L₀ s₀ (d 0) ∧
      ∀ m, IsImmPred L₀ (d (m + 1)) (d m) := by
  obtain ⟨⟨_, hrefl, hanti, htot, ⟨z, hz, hz_min⟩, hpred⟩, _, _,
    ⟨s₀, m₀, hs₀, hm₀, hm₀_max, had₀⟩, _, _, _⟩ := realize_secBFSentence_iff.mp hW
  let D := secDomSub (L₀ := L₀) (W := W); let zD : D := ⟨z, hz⟩; let mD : D := ⟨m₀, hm₀⟩
  let Reach : ℕ → D → Prop :=
    Nat.rec (fun x ↦ x = zD) fun _ prev x ↦ ∃ p : D, prev p ∧ IsImmPred L₀ p.1 x.1
  have hReach_fin : ∀ k : ℕ, ∀ x : D, Reach k x → {w : D | OrdLe L₀ w.1 x.1}.Finite := by
    intro k; induction k with
    | zero => rintro x rfl; exact (Set.finite_singleton zD).subset fun w hw ↦
        Subtype.ext (hanti w.1 zD.1 w.2 zD.2 hw (hz_min w.1 w.2))
    | succ k ih =>
      rintro x ⟨p, hp, hpx⟩; refine ((ih p hp).insert x).subset fun w hw ↦ ?_
      by_cases hwx : w = x; · exact .inl hwx
      · by_cases hwp : w = p; · exact .inr (hwp ▸ hrefl p.1 p.2)
        · exact (htot w.1 p.1 w.2 p.2).elim .inr fun hpw ↦ False.elim (hwx (Subtype.ext (hanti
            w.1 x.1 w.2 x.2 hw (hpx.2.2.2.2 w.1 w.2 hpw fun h ↦ hwp (Subtype.ext h.symm)))))
  have hm_nr : ∀ k : ℕ, ¬ Reach k mD := fun k hk ↦ hinf.not_finite (Set.finite_univ_iff.mp
    ((hReach_fin k mD hk).subset fun w _ ↦ hm₀_max w.1 w.2))
  have hstep : ∀ x : D, (∀ k : ℕ, ¬ Reach k x) → ∃ p : D, IsImmPred L₀ p.1 x.1 ∧
      ∀ k : ℕ, ¬ Reach k p := fun x hx ↦ match hpred x.1 x.2 with
    | .inl hmin => False.elim (hx 0 (Subtype.ext (hanti x.1 zD.1 x.2 zD.2 (hmin zD.1 zD.2)
        (hz_min x.1 x.2))))
    | .inr ⟨p, himm⟩ => ⟨⟨p, himm.1⟩, himm, fun k hk ↦ hx (k + 1) ⟨⟨p, himm.1⟩, hk, himm⟩⟩
  let seq : ℕ → {x : D // ∀ k : ℕ, ¬ Reach k x} := Nat.rec ⟨mD, hm_nr⟩ fun _ c ↦
    ⟨(hstep c.1 c.2).choose, (hstep c.1 c.2).choose_spec.2⟩
  exact ⟨s₀, fun m ↦ (seq m).1.1, hs₀, had₀, fun m ↦ (hstep (seq m).1 (seq m).2).choose_spec.1⟩

private lemma potentialIso_secLeftSub_secRightSub_of_infinite {L₀ : Language.{0, 0}}
    [Finite (Σ l, L₀.Functions l)] [Finite (Σ l, L₀.Relations l)]
    {W : Type} [(secLang L₀).Structure W] (hW : W ⊨ secBFSentence L₀)
    (hinf : Infinite (secDomSub (L₀ := L₀) (W := W))) :
    @TauCeti.PotentialIso L₀ (secLeftSub hW) (secRightSub hW)
      (@Substructure.inducedStructure L₀ W ((secInl L₀).reduct W) (secLeftSub hW))
      (@Substructure.inducedStructure L₀ W ((secInr L₀).reduct W) (secRightSub hW)) := by
  let M' := secLeftSub hW; let N' := secRightSub hW
  let _ := @Substructure.inducedStructure L₀ W ((secInl L₀).reduct W) M'
  let _ := @Substructure.inducedStructure L₀ W ((secInr L₀).reduct W) N'
  obtain ⟨_, _, _, _, hslice, hforth, hback⟩ := realize_secBFSentence_iff.mp hW
  obtain ⟨s₀, d, hs₀, had₀, hchain⟩ := secDom_infinite_chain hW hinf
  let S : Set (Σ n, (Fin n → L₀.GraphExpanded M') × (Fin n → L₀.GraphExpanded N')) :=
    {p | ∃ (m : ℕ) (s : W), IsIdx L₀ s ∧ AtDepth L₀ s (d m) ∧ ∀ i : Fin p.1,
      InGraph L₀ s (L₀.ofGraphExpanded (p.2.1 i)).1 (L₀.ofGraphExpanded (p.2.2 i)).1}
  refine potentialIso_iff_graphExpanded.mpr (TauCeti.IsTupleBFSystem.potentialIso (S := S)
    ⟨⟨0, s₀, hs₀, had₀, fun i ↦ i.elim0⟩, ?_, ?_, ?_⟩)
  · rintro n a b ⟨m, s, hs, _, hab⟩
    let a' : Fin n → M' := L₀.ofGraphExpanded ∘ a; let b' : Fin n → N' := L₀.ofGraphExpanded ∘ b
    suffices hcomp : TauCeti.SameAtomicType (L := L₀.graphLanguage)
        (L₀.toGraphExpanded ∘ a') (L₀.toGraphExpanded ∘ b') by
      simpa only [a', b', ← Function.comp_assoc, L₀.toGraphExpanded_comp_ofGraphExpanded,
        Function.id_comp] using hcomp
    rw [sameAtomicType_graphExpanded_iff]
    refine ⟨fun i j ↦ ⟨fun hij ↦ Subtype.ext ((hslice hs).2.1 _ _ _ (hab i) (by
        dsimp only [a', Function.comp_apply] at hij ⊢; rw [hij]; exact hab j)),
      fun hij ↦ Subtype.ext ((hslice hs).2.2.1 _ _ _ (hab i) (by
        dsimp only [b', Function.comp_apply] at hij ⊢; rw [hij]; exact hab j))⟩,
      fun {k} f g r ↦ ?_, fun {l} R g ↦ (hslice hs).2.2.2.2 R _ _ (fun i ↦ hab (g i))⟩
    have hM : ((Structure.funMap f (a' ∘ g) : M') : W) = Structure.funMap ((secInl L₀).onFunction
      f) ((fun j ↦ (a' j).1) ∘ g) := let _ := (secInl L₀).reduct W; M'.subtype.map_fun f _
    have hN : ((Structure.funMap f (b' ∘ g) : N') : W) = Structure.funMap ((secInr L₀).onFunction
      f) ((fun j ↦ (b' j).1) ∘ g) := let _ := (secInr L₀).reduct W; N'.subtype.map_fun f _
    rw [Subtype.ext_iff, Subtype.ext_iff, hM, hN]
    exact (hslice hs).2.2.2.1 f _ _ (a' r).1 (b' r).1 (fun i ↦ hab (g i)) (hab r)
  · rintro n a b ⟨m, s, hs, had, hab⟩ x; obtain ⟨t, ht, htd, hsub, yW, hyR, htxy⟩ :=
      hforth hs had (hchain m) (L₀.ofGraphExpanded x).2
    exact ⟨L₀.toGraphExpanded (⟨yW, hyR⟩ : N'), m + 1, t, ht, htd,
      Fin.lastCases (by simpa using htxy) (fun j ↦ by simpa using hsub _ _ (hab j))⟩
  · rintro n a b ⟨m, s, hs, had, hab⟩ y; obtain ⟨t, ht, htd, hsub, xW, hxL, htxy⟩ :=
      hback hs had (hchain m) (L₀.ofGraphExpanded y).2
    exact ⟨L₀.toGraphExpanded (⟨xW, hxL⟩ : M'), m + 1, t, ht, htd,
      Fin.lastCases (by simpa using htxy) (fun j ↦ by simpa using hsub _ _ (hab j))⟩

private def SecIdxType (L₀ : Language.{0, 0}) (U V : Type) [L₀.Structure U] [L₀.Structure V]
    (K : ℕ) : Type :=
  Σ n : Fin (K + 1), {p : (Fin n.1 → U) × (Fin n.1 → V) // TauCeti.BFEquiv (L := L₀.graphLanguage)
    ((K - n.1 : ℕ) : Ordinal.{0}) n.1 (L₀.toGraphExpanded ∘ p.1) (L₀.toGraphExpanded ∘ p.2)}

private def secEvalU {L₀ : Language.{0, 0}} {U V D : Type} [L₀.Structure U] [L₀.Structure V]
    {K : ℕ} (u₀ : U) : (((U ⊕ V) ⊕ D) ⊕ SecIdxType L₀ U V K) → U
  | .inl (.inl (.inl u)) => u | _ => u₀

private def secEvalV {L₀ : Language.{0, 0}} {U V D : Type} [L₀.Structure U] [L₀.Structure V]
    {K : ℕ} (v₀ : V) : (((U ⊕ V) ⊕ D) ⊕ SecIdxType L₀ U V K) → V
  | .inl (.inl (.inr v)) => v | _ => v₀

@[instance_reducible]
private noncomputable def secModelStructure {L₀ : Language.{0, 0}} (U V D : Type)
    [L₀.Structure U] [L₀.Structure V] [arithRelLang.Structure D]
    (u₀ : U) (v₀ : V) (K : ℕ) (eD : Fin (K + 1) ≃ D) :
    (secLang L₀).Structure (((U ⊕ V) ⊕ D) ⊕ SecIdxType L₀ U V K) where
  funMap {_} F := match F with
    | .inl f => fun ws ↦ .inl (.inl (.inl (Structure.funMap f (secEvalU u₀ ∘ ws))))
    | .inr f => fun ws ↦ .inl (.inl (.inr (Structure.funMap f (secEvalV v₀ ∘ ws))))
  RelMap {m} R := match R with
    | .inl (.inl (.inl r)) => fun ws ↦
      (∀ i, ∃ u : U, ws i = .inl (.inl (.inl u))) ∧ Structure.RelMap r (secEvalU u₀ ∘ ws)
    | .inl (.inl (.inr r)) => fun ws ↦
      (∀ i, ∃ v : V, ws i = .inl (.inl (.inr v))) ∧ Structure.RelMap r (secEvalV v₀ ∘ ws)
    | .inl (.inr r) => fun ws ↦ ∃ xs : Fin m → D, (∀ i, ws i = .inl (.inr (xs i))) ∧
        Structure.RelMap (L := arithRelLang) r xs
    | .inr .domPred => fun ws ↦ ∃ d : D, ws 0 = .inl (.inr d)
    | .inr .ordLe => fun ws ↦ ∃ i j : Fin (K + 1),
      ws 0 = .inl (.inr (eD i)) ∧ ws 1 = .inl (.inr (eD j)) ∧ i.1 ≤ j.1
    | .inr .leftPred => fun ws ↦ ∃ u : U, ws 0 = .inl (.inl (.inl u))
    | .inr .rightPred => fun ws ↦ ∃ v : V, ws 0 = .inl (.inl (.inr v))
    | .inr .idxPred => fun ws ↦ ∃ s : SecIdxType L₀ U V K, ws 0 = .inr s
    | .inr .atDepth => fun ws ↦ ∃ s : SecIdxType L₀ U V K,
      ws 0 = .inr s ∧ ws 1 = .inl (.inr (eD ⟨K - s.1.1, by omega⟩))
    | .inr .graphRel => fun ws ↦ ∃ (s : SecIdxType L₀ U V K) (i : Fin s.1.1),
      ws 0 = .inr s ∧ ws 1 = .inl (.inl (.inl (s.2.1.1 i))) ∧
        ws 2 = .inl (.inl (.inr (s.2.1.2 i)))

private lemma secModel_unpack {L₀ : Language.{0, 0}} {U V D : Type}
    [L₀.Structure U] [L₀.Structure V] [arithRelLang.Structure D]
    {u₀ : U} {v₀ : V} {K : ℕ} {eD : Fin (K + 1) ≃ D} (s : SecIdxType L₀ U V K) {m : ℕ}
    {xs ys : Fin m → (((U ⊕ V) ⊕ D) ⊕ SecIdxType L₀ U V K)}
    (hxy : let _ := secModelStructure (L₀ := L₀) U V D u₀ v₀ K eD
      ∀ i, InGraph L₀ (.inr s) (xs i) (ys i)) :
    ∃ g : Fin m → Fin s.1.1, (∀ i, xs i = .inl (.inl (.inl (s.2.1.1 (g i))))) ∧
      (∀ i, ys i = .inl (.inl (.inr (s.2.1.2 (g i))))) ∧
      secEvalU u₀ ∘ xs = s.2.1.1 ∘ g ∧ secEvalV v₀ ∘ ys = s.2.1.2 ∘ g := by
  let _ := secModelStructure (L₀ := L₀) U V D u₀ v₀ K eD
  have hpair (i : Fin m) : ∃ j : Fin s.1.1, xs i = .inl (.inl (.inl (s.2.1.1 j))) ∧
      ys i = .inl (.inl (.inr (s.2.1.2 j))) := by
    obtain ⟨s', j, hss, hxs, hys⟩ := hxy i; obtain rfl : s = s' :=
      Sum.inr.inj hss; exact ⟨j, hxs, hys⟩
  choose g hxs' hys' using hpair; exact ⟨g, hxs', hys',
    funext fun i ↦ by simp [secEvalU, hxs' i], funext fun i ↦ by simp [secEvalV, hys' i]⟩

private lemma inl_inr_inj {α β γ : Type*} {x y : γ}
    (h : (Sum.inl (Sum.inr x) : (α ⊕ γ) ⊕ β) = .inl (.inr y)) : x = y := Sum.inr.inj (Sum.inl.inj h)

private lemma secModel_step_bf {L₀ : Language.{0, 0}} {U V D : Type}
    [L₀.Structure U] [L₀.Structure V] [arithRelLang.Structure D]
    {u₀ : U} {v₀ : V} {K : ℕ} {eD : Fin (K + 1) ≃ D}
    {s : SecIdxType L₀ U V K} {d d' : (((U ⊕ V) ⊕ D) ⊕ SecIdxType L₀ U V K)}
    (hd : let _ := secModelStructure (L₀ := L₀) U V D u₀ v₀ K eD; AtDepth L₀ (.inr s) d)
    (himm : let _ := secModelStructure (L₀ := L₀) U V D u₀ v₀ K eD; IsImmPred L₀ d' d) :
    ∃ i : Fin (K + 1), d' = .inl (.inr (eD i)) ∧ i.1 = K - (s.1.1 + 1) ∧ s.1.1 < K ∧
      TauCeti.BFEquiv (L := L₀.graphLanguage) ((i.1 : Ordinal.{0}) + 1) s.1.1
        (L₀.toGraphExpanded ∘ s.2.1.1) (L₀.toGraphExpanded ∘ s.2.1.2) := by
  let _ := secModelStructure (L₀ := L₀) U V D u₀ v₀ K eD
  obtain ⟨s', hs', hd_eq⟩ := hd; obtain rfl : s = s' := Sum.inr.inj hs'
  obtain ⟨_, _, ⟨i, j, hi, hj, hij⟩, hne, hmin⟩ := himm
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hs' hd_eq hi hj
  have hij_lt : i.1 < j.1 := lt_of_le_of_ne hij fun h ↦ hne (by rw [hi, hj, Fin.ext h])
  have hk_eq : i.1 + 1 = j.1 := by
    by_contra hneq; let k : Fin (K + 1) := ⟨i.1 + 1, by omega⟩
    obtain ⟨j', k', hj', hk', hjk⟩ := hmin (.inl (.inr (eD k))) ⟨_, rfl⟩
      ⟨i, k, by simp [hi], rfl, by dsimp [k]; omega⟩ fun h ↦ by
        have hv := congrArg Fin.val (eD.injective (inl_inr_inj (hi.symm.trans h)))
        dsimp [k] at hv; omega
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hj' hk'
    have := congrArg Fin.val (eD.injective (inl_inr_inj (hj.symm.trans hj')))
    have := congrArg Fin.val (eD.injective (inl_inr_inj hk')); dsimp only [k] at this; omega
  have hj_val : j.1 = K - s.1.1 :=
    (congrArg Fin.val (eD.injective (inl_inr_inj (hd_eq.symm.trans hj)))).symm
  exact ⟨i, hi, by omega, by omega, by simpa [← hj_val, ← hk_eq, Nat.cast_succ] using s.2.2⟩

private lemma secModel_realize_secBFSentence {L₀ : Language.{0, 0}}
    [Finite (Σ l, L₀.Functions l)] [Finite (Σ l, L₀.Relations l)]
    {U V D : Type} [L₀.Structure U] [L₀.Structure V] [arithRelLang.Structure D]
    (u₀ : U) (v₀ : V) (K : ℕ) (eD : Fin (K + 1) ≃ D)
    (hbf : TauCeti.BFEquiv (L := L₀.graphLanguage) (K : Ordinal.{0}) 0
      (Fin.elim0 : Fin 0 → L₀.GraphExpanded U) (Fin.elim0 : Fin 0 → L₀.GraphExpanded V)) :
    let _ := secModelStructure (L₀ := L₀) U V D u₀ v₀ K eD
    (((U ⊕ V) ⊕ D) ⊕ SecIdxType L₀ U V K) ⊨ secBFSentence L₀ := by
  let W := ((U ⊕ V) ⊕ D) ⊕ SecIdxType L₀ U V K
  let _ : (secLang L₀).Structure W := secModelStructure U V D u₀ v₀ K eD
  rw [realize_secBFSentence_iff]
  let injU : U → W := fun u ↦ .inl (.inl (.inl u))
  let injV : V → W := fun v ↦ .inl (.inl (.inr v))
  let injD : D → W := fun d ↦ .inl (.inr d)
  have hdom {w : W} (h : IsDom L₀ w) : ∃ d : D, w = injD d := h
  have hord {a b : W} (h : OrdLe L₀ a b) :
      ∃ i j : Fin (K + 1), a = injD (eD i) ∧ b = injD (eD j) ∧ i.1 ≤ j.1 := h
  have hleft {x : W} (h : IsLeft L₀ x) : ∃ u : U, x = injU u := h
  have hright {y : W} (h : IsRight L₀ y) : ∃ v : V, y = injV v := h
  have hidx {s : W} (h : IsIdx L₀ s) : ∃ s' : SecIdxType L₀ U V K, s = .inr s' := h
  have hingr {s x y : W} (h : InGraph L₀ s x y) : ∃ (s' : SecIdxType L₀ U V K) (i : Fin s'.1.1),
      s = .inr s' ∧ x = injU (s'.2.1.1 i) ∧ y = injV (s'.2.1.2 i) := h
  have hmk {x y : W} {i j : Fin (K + 1)} (hi : x = injD (eD i)) (hj : y = injD (eD j))
      (hij : i.1 ≤ j.1) : OrdLe L₀ x y := ⟨i, j, hi, hj, hij⟩
  have hdm (d : D) : injD d = injD (eD (eD.symm d)) := congrArg injD (eD.apply_symm_apply d).symm
  have hinj {x y : Fin (K + 1)} (h : injD (eD x) = injD (eD y)) : x.1 = y.1 :=
    congrArg Fin.val (eD.injective (inl_inr_inj h))
  let s₀ : SecIdxType L₀ U V K := ⟨0, ⟨(Fin.elim0, Fin.elim0), by
    simpa only [Fin.val_zero, Nat.sub_zero,
      Subsingleton.elim (L₀.toGraphExpanded ∘ (Fin.elim0 : Fin 0 → U)) Fin.elim0,
      Subsingleton.elim (L₀.toGraphExpanded ∘ (Fin.elim0 : Fin 0 → V)) Fin.elim0] using hbf⟩⟩
  have hext (s : SecIdxType L₀ U V K) {d' : W} {i : Fin (K + 1)} (hi : d' = injD (eD i))
      (hi_val : i.1 = K - (s.1.1 + 1)) (hlt : s.1.1 < K) (x' : U) (y' : V)
      (hbf' : TauCeti.BFEquiv (L := L₀.graphLanguage) (i.1 : Ordinal.{0}) (s.1.1 + 1)
        (L₀.toGraphExpanded ∘ Fin.snoc s.2.1.1 x') (L₀.toGraphExpanded ∘ Fin.snoc s.2.1.2 y')) :
      ∃ t : W, IsIdx L₀ t ∧ AtDepth L₀ t d' ∧ (∀ u v, InGraph L₀ (.inr s) u v → InGraph L₀ t u v)
        ∧ InGraph L₀ t (injU x') (injV y') :=
    let t : SecIdxType L₀ U V K := ⟨⟨s.1.1 + 1, by omega⟩,
      ⟨(Fin.snoc s.2.1.1 x', Fin.snoc s.2.1.2 y'), by simpa only [hi_val] using hbf'⟩⟩
    ⟨.inr t, ⟨t, rfl⟩, ⟨t, rfl, hi.trans (congrArg (injD ∘ eD) (Fin.ext (by dsimp [t]; omega)))⟩,
      fun u v huv ↦ by
        obtain ⟨s₁, r, hs₁, hu, hv⟩ := hingr huv; obtain rfl : s = s₁ := Sum.inr.inj hs₁
        exact ⟨t, r.castSucc, rfl, by dsimp only [t, injU] at *; rw [Fin.snoc_castSucc]; exact hu,
          by dsimp only [t, injV] at *; rw [Fin.snoc_castSucc]; exact hv⟩,
      ⟨t, Fin.last s.1.1, rfl, by dsimp only [t, injU]; rw [Fin.snoc_last]; rfl,
        by dsimp only [t, injV]; rw [Fin.snoc_last]; rfl⟩⟩
  refine ⟨⟨⟨injD (eD 0), eD 0, rfl⟩,
      fun w hw ↦ let ⟨d, hd⟩ := hdom hw; hd.symm ▸ hmk (hdm d) (hdm d) le_rfl, ?_, ?_,
      ⟨injD (eD ⟨0, Nat.succ_pos K⟩), ⟨_, rfl⟩, fun w hw ↦ let ⟨d, hd⟩ := hdom hw
        hd.symm ▸ hmk rfl (hdm d) (Nat.zero_le _)⟩, ?_⟩,
    ⟨⟨injU u₀, u₀, rfl⟩, fun _ _ _ ↦ ⟨_, rfl⟩⟩, ⟨⟨injV v₀, v₀, rfl⟩, fun _ _ _ ↦ ⟨_, rfl⟩⟩,
    ⟨.inr s₀, injD (eD ⟨K, by omega⟩), ⟨s₀, rfl⟩, ⟨_, rfl⟩, fun w hw ↦ let ⟨d, hd⟩ := hdom hw
      hd.symm ▸ hmk (hdm d) rfl (Nat.le_of_lt_succ (eD.symm d).2), ⟨s₀, rfl, rfl⟩⟩, ?_, ?_, ?_⟩
  · rintro a b _ _ h12 h21; obtain ⟨i₁, j₁, h1, h2, hle1⟩ := hord h12
    obtain ⟨j₂, i₂, h3, h4, _⟩ := hord h21; have := hinj (h1.symm.trans h4)
    have := hinj (h2.symm.trans h3); rw [h1, h2, Fin.ext (le_antisymm hle1 (by omega))]
  · rintro a b ha hb; obtain ⟨da, ha'⟩ := hdom ha; obtain ⟨db, hb'⟩ := hdom hb; rw [ha', hb']
    exact (le_total (eD.symm da).1 (eD.symm db).1).elim
      (fun h ↦ .inl (hmk (hdm da) (hdm db) h)) (fun h ↦ .inr (hmk (hdm db) (hdm da) h))
  · rintro x hx; obtain ⟨d, hd⟩ := hdom hx; rw [hd]; by_cases h0 : (eD.symm d).1 = 0
    · exact .inl fun w hw ↦ let ⟨d', hd'⟩ := hdom hw; hd'.symm ▸ hmk (hdm d) (hdm d') (by omega)
    · refine .inr ⟨injD (eD ⟨(eD.symm d).1 - 1, by omega⟩), ⟨_, rfl⟩, ⟨_, rfl⟩, hmk rfl (hdm d)
        (by dsimp; omega), fun h ↦ by have := hinj (h.trans (hdm d)); dsimp only at this; omega,
        fun w hw hle hpne ↦ ?_⟩
      obtain ⟨d', hd'⟩ := hdom hw; obtain ⟨i, j, hi, hj, _⟩ := hord hle; rw [hd'] at hj ⊢
      have hi' := hinj hi; have hj' := hinj (hj.symm.trans (hdm d'))
      have hne' : i.1 ≠ j.1 := fun h ↦ hpne (by rw [hi, Fin.ext h, ← hj, ← hd'])
      dsimp only at hi'; exact hmk (hdm d) (hdm d') (by omega)
  · rintro _ hsr; obtain ⟨s, hs⟩ := hidx hsr; rw [hs]
    have hsame := (sameAtomicType_graphExpanded_iff s.2.1.1 s.2.1.2).mp s.2.2.sameAtomicType
    refine ⟨fun x y hxy ↦ let ⟨_, _, _, hx, hy⟩ := hingr hxy; ⟨⟨_, hx⟩, ⟨_, hy⟩⟩,
      fun x y₁ y₂ h₁ h₂ ↦ ?_, fun x₁ x₂ y h₁ h₂ ↦ ?_,
      fun f xs ys x' y' hxy hxy' ↦ ?_, fun R xs ys hxy ↦ ?_⟩
    · obtain ⟨s₁, i₁, hs₁, hx₁, hy₁⟩ := hingr h₁; obtain ⟨s₂, i₂, hs₂, hx₂, hy₂⟩ := hingr h₂
      obtain rfl : s = s₁ := Sum.inr.inj hs₁; obtain rfl : s = s₂ := Sum.inr.inj hs₂
      rw [hy₁, hy₂]; exact congrArg injV ((hsame.1 i₁ i₂).mp
        (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (hx₁.symm.trans hx₂)))))
    · obtain ⟨s₁, i₁, hs₁, hx₁, hy₁⟩ := hingr h₁; obtain ⟨s₂, i₂, hs₂, hx₂, hy₂⟩ := hingr h₂
      obtain rfl : s = s₁ := Sum.inr.inj hs₁; obtain rfl : s = s₂ := Sum.inr.inj hs₂
      rw [hx₁, hx₂]; exact congrArg injU ((hsame.1 i₁ i₂).mpr
        (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj (hy₁.symm.trans hy₂)))))
    · obtain ⟨s'', r, hsr, hxr, hyr⟩ := hingr hxy'; obtain rfl : s = s'' := Sum.inr.inj hsr
      obtain ⟨g, _, _, hx_ev, hy_ev⟩ := secModel_unpack s hxy
      rw [hxr, hyr]; change injU (Structure.funMap f (secEvalU u₀ ∘ xs)) = injU (s.2.1.1 r) ↔
        injV (Structure.funMap f (secEvalV v₀ ∘ ys)) = injV (s.2.1.2 r)
      have hInjU : Function.Injective injU :=
        Sum.inl_injective.comp (Sum.inl_injective.comp Sum.inl_injective)
      have hInjV : Function.Injective injV :=
        Sum.inl_injective.comp (Sum.inl_injective.comp Sum.inr_injective)
      rw [hx_ev, hy_ev, hInjU.eq_iff, hInjV.eq_iff]; exact hsame.2.1 f g r
    · obtain ⟨g, hxs', hys', hx_ev, hy_ev⟩ := secModel_unpack s hxy
      change ((∀ i, ∃ u : U, xs i = injU u) ∧ Structure.RelMap R (secEvalU u₀ ∘ xs)) ↔
        ((∀ i, ∃ v : V, ys i = injV v) ∧ Structure.RelMap R (secEvalV v₀ ∘ ys))
      rw [and_iff_right (fun i ↦ ⟨_, hxs' i⟩), and_iff_right (fun i ↦ ⟨_, hys' i⟩), hx_ev, hy_ev]
      exact hsame.2.2 R g
  · rintro _ _ _ _ hs hd himm hx; obtain ⟨s, hs⟩ := hidx hs; obtain ⟨x, hx⟩ := hleft hx
    rw [hs] at hd ⊢; rw [hx]; obtain ⟨i, hi, hi_val, hlt, hbf_i⟩ := secModel_step_bf hd himm
    obtain ⟨y_gr, hy⟩ := ((TauCeti.BFEquiv.add_one (i.1 : Ordinal.{0}) (L₀.toGraphExpanded ∘
      s.2.1.1) (L₀.toGraphExpanded ∘ s.2.1.2)).mp hbf_i).2.1 (L₀.toGraphExpanded x)
    obtain ⟨t, ht, htd, hsub, hxy⟩ := hext s hi hi_val hlt x (L₀.ofGraphExpanded y_gr)
      (by rw [Fin.comp_snoc, Fin.comp_snoc, L₀.toGraphExpanded_ofGraphExpanded]; exact hy)
    exact ⟨t, ht, htd, hsub, _, ⟨_, rfl⟩, hxy⟩
  · rintro _ _ _ _ hs hd himm hy; obtain ⟨s, hs⟩ := hidx hs; obtain ⟨y, hy⟩ := hright hy
    rw [hs] at hd ⊢; rw [hy]; obtain ⟨i, hi, hi_val, hlt, hbf_i⟩ := secModel_step_bf hd himm
    obtain ⟨x_gr, hx⟩ := ((TauCeti.BFEquiv.add_one (i.1 : Ordinal.{0}) (L₀.toGraphExpanded ∘
      s.2.1.1) (L₀.toGraphExpanded ∘ s.2.1.2)).mp hbf_i).2.2 (L₀.toGraphExpanded y)
    obtain ⟨t, ht, htd, hsub, hxy⟩ := hext s hi hi_val hlt (L₀.ofGraphExpanded x_gr) y
      (by rw [Fin.comp_snoc, Fin.comp_snoc, L₀.toGraphExpanded_ofGraphExpanded]; exact hx)
    exact ⟨t, ht, htd, hsub, _, ⟨_, rfl⟩, hxy⟩

private theorem exists_secLang_model_of_bfEquiv {L₀ : Language.{0, 0}}
    [Finite (Σ l, L₀.Functions l)] [Finite (Σ l, L₀.Relations l)]
    {U V D : Type} [L₀.Structure U] [L₀.Structure V] [Nonempty U] [Nonempty V]
    [Finite D] [arithRelLang.Structure D] {K : ℕ} (hcard : Nat.card D = K + 1)
    (hbf : TauCeti.BFEquiv (L := L₀.graphLanguage) (K : Ordinal.{0}) 0
      (Fin.elim0 : Fin 0 → L₀.GraphExpanded U) (Fin.elim0 : Fin 0 → L₀.GraphExpanded V)) :
    ∃ (W : Type) (instW : (secLang L₀).Structure W)
      (hW : @Sentence.Realize (secLang L₀) W instW (secBFSentence L₀)), Nonempty W ∧
      Nonempty (@Language.Equiv L₀ U (@secLeftSub L₀ _ _ W instW hW) _
        (@Substructure.inducedStructure L₀ W (@LHom.reduct L₀ (secLang L₀) (secInl L₀) W instW)
          (@secLeftSub L₀ _ _ W instW hW))) ∧
      Nonempty (@Language.Equiv L₀ V (@secRightSub L₀ _ _ W instW hW) _
        (@Substructure.inducedStructure L₀ W (@LHom.reduct L₀ (secLang L₀) (secInr L₀) W instW)
          (@secRightSub L₀ _ _ W instW hW))) ∧
      Nonempty (@Language.Equiv arithRelLang D (@secDomSub L₀ W instW) _
        (@Substructure.inducedStructure arithRelLang W
          (@LHom.reduct arithRelLang (secLang L₀) (secArith L₀) W instW)
          (@secDomSub L₀ W instW))) := by
  obtain ⟨u₀⟩ := ‹Nonempty U›; obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨n, ⟨e₀⟩⟩ := Finite.exists_equiv_fin D
  have hn : n = K + 1 := by have hc := Nat.card_congr e₀; rwa [hcard, Nat.card_fin, eq_comm] at hc
  let eD : Fin (K + 1) ≃ D := (Fin.castOrderIso hn.symm).toEquiv.trans e₀.symm
  let W := ((U ⊕ V) ⊕ D) ⊕ SecIdxType L₀ U V K
  let instW := secModelStructure (L₀ := L₀) U V D u₀ v₀ K eD; let _ := instW
  have hW : W ⊨ secBFSentence L₀ := secModel_realize_secBFSentence u₀ v₀ K eD hbf
  have hD_rel : ∀ {k : ℕ} (R : arithRelLang.Relations k) (xs : Fin k → D),
      @Structure.RelMap (secLang L₀) W instW k ((secArith L₀).onRelation R)
        ((Sum.inl ∘ Sum.inr) ∘ xs) ↔ Structure.RelMap R xs := fun R xs ↦
    ⟨fun ⟨xs', hxs', hrel⟩ ↦ (funext fun i ↦ inl_inr_inj (hxs' i).symm : xs' = xs) ▸ hrel,
      fun hrel ↦ ⟨xs, fun _ ↦ rfl, hrel⟩⟩
  exact ⟨W, instW, hW, ⟨.inl (.inl (.inl u₀))⟩,
    ⟨injSubEquiv (secInl L₀) (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inl_injective.comp
      (Sum.inl_injective.comp Sum.inl_injective)) (secLeftSub hW) (fun _ ↦ Iff.rfl)
      (fun _ _ ↦ rfl) (fun _ xs ↦ ⟨(·.2), fun h ↦ ⟨fun i ↦ ⟨xs i, rfl⟩, h⟩⟩)⟩,
    ⟨injSubEquiv (secInr L₀) (Sum.inl ∘ Sum.inl ∘ Sum.inr) (Sum.inl_injective.comp
      (Sum.inl_injective.comp Sum.inr_injective)) (secRightSub hW) (fun _ ↦ Iff.rfl)
      (fun _ _ ↦ rfl) (fun _ ys ↦ ⟨(·.2), fun h ↦ ⟨fun i ↦ ⟨ys i, rfl⟩, h⟩⟩)⟩,
    ⟨injSubEquiv (secArith L₀) (Sum.inl ∘ Sum.inr) (Sum.inl_injective.comp Sum.inr_injective)
      (secDomSub (L₀ := L₀) (W := W)) (fun _ ↦ Iff.rfl) (fun f ↦ f.elim) hD_rel⟩⟩

private def relativizeArithCell (dCode c0 c1 c2 c3 e2 : ℕ) (hist : List (List ℕ)) (c : ℕ) : ℕ :=
  let k := hist.length - c; let b := c.unpair.2
  let r := if b.unpair.1 = 1 then c0 else if b.unpair.1 = 2 then c1
    else if b.unpair.2.unpair.1 = e2 then c2 else c3
  if c.unpair.1 = 0 then falsumCode else if c.unpair.1 = 1 then c
  else if c.unpair.1 = 2 then relCode b.unpair.1 r b.unpair.2.unpair.2
  else if c.unpair.1 = 3 then impCode ((hist.getD (k + b.unpair.1) []).getD b.unpair.1 0)
    ((hist.getD (k + b.unpair.2) []).getD b.unpair.2 0)
  else if c.unpair.1 = 4 then allCode (impCode (relCode 1 dCode
    (Encodable.encode [varCode (2 * k + 1)])) ((hist.getD (k + 1 + b) []).getD b 0)) else c

private def relativizeArithTable (dCode c0 c1 c2 c3 e2 s : ℕ) : List ℕ :=
  (List.range (s + 1)).map (relativizeArithCell dCode c0 c1 c2 c3 e2
    ((List.range s).attach.map fun i ↦ relativizeArithTable dCode c0 c1 c2 c3 e2 i.1))
termination_by s
decreasing_by exact List.mem_range.mp i.2

private lemma relativizeArithTable_eq (dCode c0 c1 c2 c3 e2 s : ℕ) :
    relativizeArithTable dCode c0 c1 c2 c3 e2 s = (List.range (s + 1)).map (relativizeArithCell
      dCode c0 c1 c2 c3 e2 ((List.range s).map (relativizeArithTable dCode c0 c1 c2 c3 e2))) := by
  conv_lhs => rw [relativizeArithTable]
  rw [show ((List.range s).attach.map fun i ↦ relativizeArithTable dCode c0 c1 c2 c3 e2 i.1) =
    (List.range s).map (relativizeArithTable dCode c0 c1 c2 c3 e2) from List.ext_getElem
      (by simp) fun _ _ _ ↦ by simp]

private def relativizeArithCode (dCode c0 c1 c2 c3 e2 k c : ℕ) : ℕ :=
  (relativizeArithTable dCode c0 c1 c2 c3 e2 (k + c)).getD c 0

open Primrec (fst snd unpair const ite eq pair nat_add nat_sub nat_mul succ
  list_length list_getD list_cons list_map list_range option_some nat_strong_rec encode) in
private lemma primrec_relativizeArithTable (dCode c0 c1 c2 c3 e2 : ℕ) :
    Primrec (relativizeArithTable dCode c0 c1 c2 c3 e2) := by
  have hc : Primrec fun p : List (List ℕ) × ℕ ↦ p.2 := snd
  have hk := nat_sub.comp (list_length.comp fst) hc
  have htag := fst.comp (unpair.comp hc); have hb := snd.comp (unpair.comp hc)
  have hb1 := fst.comp (unpair.comp hb); have hb2 := snd.comp (unpair.comp hb)
  have hg2 (iS iC : List (List ℕ) × ℕ → ℕ) (hS : Primrec iS) (hC : Primrec iC) :=
    (list_getD 0).comp ((list_getD ([] : List ℕ)).comp fst hS) hC
  have hr := ite (eq.comp hb1 (const 1)) (const c0) (ite (eq.comp hb1 (const 2)) (const c1)
    (ite (eq.comp (fst.comp (unpair.comp hb2)) (const e2)) (const c2) (const c3)))
  have hrelB := primrec_relCode.comp ((hb1.pair hr).pair (snd.comp (unpair.comp hb2)))
  have himpB := primrec₂_impCode.comp (hg2 _ _ (nat_add.comp hk hb1) hb1)
    (hg2 _ _ (nat_add.comp hk hb2) hb2)
  have hallB := primrec_allCode.comp (primrec₂_impCode.comp (primrec_relCode.comp ((const
    (1, dCode)).pair (encode.comp (list_cons.comp (primrec_varCode.comp (succ.comp (nat_mul.comp
      (const 2) hk))) (const ([] : List ℕ)))))) (hg2 _ _ (nat_add.comp (succ.comp hk) hb) hb))
  have hcell : Primrec₂ (relativizeArithCell dCode c0 c1 c2 c3 e2) := (ite (eq.comp htag
    (const 0)) (const falsumCode) (ite (eq.comp htag (const 1)) hc (ite (eq.comp htag (const 2))
      hrelB (ite (eq.comp htag (const 3)) himpB (ite (eq.comp htag (const 4)) hallB hc))))).to₂
  exact (nat_strong_rec (fun (_ : Unit) s ↦ relativizeArithTable dCode c0 c1 c2 c3 e2 s)
    ((option_some.comp (list_map (list_range.comp (succ.comp list_length)) hcell)).comp snd).to₂
      fun _ s ↦ by dsimp only; rw [relativizeArithTable_eq]; simp only [List.length_map,
        List.length_range]).comp (const ()) .id

private lemma relativizeArithCode_unfold (dCode c0 c1 c2 c3 e2 k c : ℕ) :
    relativizeArithCode dCode c0 c1 c2 c3 e2 k c = let b := c.unpair.2
      let r := if b.unpair.1 = 1 then c0 else if b.unpair.1 = 2 then c1
        else if b.unpair.2.unpair.1 = e2 then c2 else c3
      if c.unpair.1 = 0 then falsumCode else if c.unpair.1 = 1 then c
      else if c.unpair.1 = 2 then relCode b.unpair.1 r b.unpair.2.unpair.2
      else if c.unpair.1 = 3 then impCode (relativizeArithCode dCode c0 c1 c2 c3 e2 k b.unpair.1)
        (relativizeArithCode dCode c0 c1 c2 c3 e2 k b.unpair.2)
      else if c.unpair.1 = 4 then allCode (impCode (relCode 1 dCode (Encodable.encode
        [varCode (2 * k + 1)])) (relativizeArithCode dCode c0 c1 c2 c3 e2 (k + 1) b)) else c := by
  dsimp only [relativizeArithCode]; rw [relativizeArithTable_eq, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some, relativizeArithCell, List.length_map,
    List.length_range, show k + c - c = k by omega]
  rcases htag : c.unpair.1 with _ | _ | _ | _ | _ | _ <;> try rfl
  · simp only [Nat.reduceAdd] at htag
    have hc : Nat.pair 3 (Nat.pair c.unpair.2.unpair.1 c.unpair.2.unpair.2) = c := by
      rw [Nat.pair_unpair, ← htag, Nat.pair_unpair]
    have h1 := lt_impCode_left c.unpair.2.unpair.1 c.unpair.2.unpair.2
    have h2 := lt_impCode_right c.unpair.2.unpair.1 c.unpair.2.unpair.2
    rw [impCode_def, hc] at h1 h2; simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show k + c.unpair.2.unpair.1 < k + c by omega),
      List.getElem?_range (show k + c.unpair.2.unpair.2 < k + c by omega)]
  · simp only [Nat.reduceAdd] at htag
    have := Nat.unpair_add_le (Nat.pair 4 c.unpair.2)
    rw [Nat.unpair_pair, ← htag, Nat.pair_unpair] at this
    simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show k + 1 + c.unpair.2 < k + c by omega)]

private lemma arithTerm_relativize_unchanged {L₀ : Language.{0, 0}}
    [ComputableLanguage (secLang L₀)] {k : ℕ} (t : arithRelLang.Term (Empty ⊕ Fin k)) :
    encodeTerm ((lhomFromWithUnaryPred (secArith L₀) (secDomPred L₀)).onTerm
      ((lhomWithUnaryPred arithRelLang).onTerm t)) = encodeTerm t := by
  induction t with | var _ => rfl | func f _ => exact f.elim

private noncomputable def secRelArith (L₀ : Language.{0, 0}) [ComputableLanguage (secLang L₀)]
    (k c : ℕ) : ℕ :=
  relativizeArithCode (encodeRel (secDomPred L₀)) (encodeRel ((secArith L₀).onRelation .zero))
    (encodeRel ((secArith L₀).onRelation .le)) (encodeRel ((secArith L₀).onRelation .add))
    (encodeRel ((secArith L₀).onRelation .mul)) (encodeRel (L := arithRelLang) ArithRel.add) k c

private lemma pair_unpair_eq {a b c : ℕ} (h : c = Nat.pair a b) : c.unpair = (a, b) :=
  h ▸ Nat.unpair_pair a b

private lemma secRelArith_encodeBoundedFormula {L₀ : Language.{0, 0}}
    [ComputableLanguage (secLang L₀)] : ∀ {k : ℕ} (φ : arithRelLang.BoundedFormula Empty k),
      secRelArith L₀ k (encodeBoundedFormula φ) = encodeBoundedFormula
        ((lhomFromWithUnaryPred (secArith L₀) (secDomPred L₀)).onBoundedFormula φ.relativize)
  | _, .falsum => by
    rw [secRelArith, relativizeArithCode_unfold, encodeBoundedFormula_falsum,
      pair_unpair_eq falsumCode_def]; simp only [↓reduceIte, BoundedFormula.relativize_falsum,
      LHom.onBoundedFormula, encodeBoundedFormula_falsum]
  | _, .equal t₁ t₂ => by
    rw [secRelArith, relativizeArithCode_unfold, encodeBoundedFormula_equal,
      pair_unpair_eq (equalCode_def _ _)]
    simp only [one_ne_zero, ↓reduceIte, BoundedFormula.relativize_equal, LHom.onBoundedFormula,
      encodeBoundedFormula_bdEqual, arithTerm_relativize_unchanged]
  | _, .rel R ts => by
    rw [secRelArith, relativizeArithCode_unfold, encodeBoundedFormula_rel,
      pair_unpair_eq (relCode_def _ _ _)]; simp only [Nat.reduceEqDiff, ↓reduceIte,
      Nat.unpair_pair, BoundedFormula.relativize_rel, LHom.onBoundedFormula,
      Relations.boundedFormula, encodeBoundedFormula_rel, lhomWithUnaryPred_onRelation,
      lhomFromWithUnaryPred_onRelation_inl, Function.comp_apply, arithTerm_relativize_unchanged]
    cases R with | zero | le | add => simp | mul => simp [show encodeRel (L := arithRelLang)
      ArithRel.mul ≠ encodeRel (L := arithRelLang) ArithRel.add from fun h ↦ by
        cases ComputableLanguage.encodeRel_injective h]
  | _, .imp φ₁ φ₂ => by
    rw [secRelArith, relativizeArithCode_unfold, encodeBoundedFormula_imp,
      pair_unpair_eq (impCode_def _ _)]; simp only [Nat.reduceEqDiff, ↓reduceIte,
      Nat.unpair_pair]; rw [← secRelArith, ← secRelArith, secRelArith_encodeBoundedFormula φ₁,
      secRelArith_encodeBoundedFormula φ₂, BoundedFormula.relativize_imp, LHom.onBoundedFormula,
      encodeBoundedFormula_imp]
  | _, .all ψ => by
    rw [secRelArith, relativizeArithCode_unfold, encodeBoundedFormula_all,
      pair_unpair_eq (allCode_def _)]; simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [← secRelArith, secRelArith_encodeBoundedFormula ψ, BoundedFormula.relativize_all]
    simp only [LHom.onBoundedFormula, encodeBoundedFormula_all, encodeBoundedFormula_imp,
      Relations.boundedFormula, encodeBoundedFormula_rel, lhomFromWithUnaryPred_onRelation_inr]
    congr 4

/-- **Lindström's Second Characterization Theorem**: every regular abstract logic
`ℒ : AbstractLogic.{0, 0, 0, s}` satisfying finite occurrence, countable DLS, and recursively
enumerable validities (`HasREValidities`) is expressively equivalent to `firstOrder.{0, 0, 0}`. -/
theorem lindstromSecondTheorem_reValiditiesLowenheim_isFO (ℒ : AbstractLogic.{0, 0, 0, s})
    [ℒ.IsRegular] [ℒ.HasFiniteOccurrence] [ℒ.HasCountableDLS] [HasREValidities ℒ] :
    ℒ.ExpressivelyEquiv AbstractLogic.firstOrder.{0, 0, 0} := by
  have hkarp :=
    AbstractLogic.hasKarpProperty_of_isRegular_of_hasFiniteOccurrence_of_hasCountableDLS (ℒ := ℒ)
  refine ⟨fun {L} φ ↦ ?_, AbstractLogic.IsRegular.firstOrder_le (ℒ := ℒ)⟩
  obtain ⟨F, R, hF, hR, φ₀, hφ₀⟩ := AbstractLogic.HasFiniteOccurrence.exists_finite_sublang φ
  let L₀ := symbSublang F R; have : Finite F := hF.to_subtype; have : Finite R := hR.to_subtype
  suffices hFO₀ : ∃ ψ₀ : L₀.Sentence, ∀ (M : Type) [L₀.Structure M], ℒ.Realize M φ₀ ↔ M ⊨ ψ₀ by
    obtain ⟨ψ₀, hψ₀⟩ := hFO₀; refine ⟨(symbSublangIncl F R).onSentence ψ₀, fun M _ ↦ ?_⟩
    let _ := (symbSublangIncl F R).reduct M
    have : (symbSublangIncl F R).IsExpansionOn M := (symbSublangIncl F R).isExpansionOn_reduct M
    rw [hφ₀ M, hψ₀ M, AbstractLogic.firstOrder_realize, LHom.realize_onSentence]
  by_contra hnotFO
  have hsep : ∀ K : ℕ, ∃ (U V : Type) (_ : L₀.Structure U) (_ : L₀.Structure V), Nonempty U ∧
      Nonempty V ∧ TauCeti.BFEquiv (L := L₀.graphLanguage) (K : Ordinal.{0}) 0
        (Fin.elim0 : Fin 0 → L₀.GraphExpanded U) (Fin.elim0 : Fin 0 → L₀.GraphExpanded V) ∧
      ℒ.Realize U φ₀ ∧ ¬ ℒ.Realize V φ₀ := fun K ↦ by
    by_contra hno; push Not at hno; exact hnotFO (exists_sentence_of_bfEquiv_invariant φ₀ K
      fun U V _ _ _ _ hbf hU ↦ hno U V inferInstance inferInstance inferInstance inferInstance
        hbf hU)
  classical
  let _ : ComputableLanguage (secLang L₀) := ComputableLanguage.ofFinite (secLang L₀)
  obtain ⟨E⟩ := HasREValidities.effective_coding (ℒ := ℒ) (L := secLang L₀)
  obtain ⟨nφ₀, hnφ₀⟩ := AbstractLogic.IsNegationClosed.exists_neg (ℒ := ℒ) φ₀
  obtain ⟨φL, hφL⟩ := AbstractLogic.HasRelativization.exists_relativize_along (ℒ := ℒ)
    (secInl L₀) (secLeftPred L₀) φ₀
  obtain ⟨nφR, hnφR⟩ := AbstractLogic.HasRelativization.exists_relativize_along (ℒ := ℒ)
    (secInr L₀) (secRightPred L₀) nφ₀
  obtain ⟨χ₁, hχ₁⟩ :=
    AbstractLogic.IsConjunctionClosed.exists_conj (ℒ := ℒ) (E.ofFO (secBFSentence L₀)) φL
  obtain ⟨χ, hχ⟩ := AbstractLogic.IsConjunctionClosed.exists_conj (ℒ := ℒ) χ₁ nφR
  let botCode := E.code (E.ofFO (⊥ : (secLang L₀).Sentence))
  let redFn : ℕ → ℕ := fun c ↦ if isSentenceCode arithRelLang c then
    E.impCode (E.code χ) (E.ofFOCode (secRelArith L₀ 0 c)) else botCode
  have hrel0_prim : Primrec (secRelArith L₀ 0) := ((Primrec.list_getD 0).comp
    (primrec_relativizeArithTable (encodeRel (secDomPred L₀)) (encodeRel ((secArith L₀).onRelation
      .zero)) (encodeRel ((secArith L₀).onRelation .le)) (encodeRel ((secArith L₀).onRelation
      .add)) (encodeRel ((secArith L₀).onRelation .mul)) (encodeRel (L := arithRelLang)
      ArithRel.add)) Primrec.id).of_eq fun c ↦ by simp [secRelArith, relativizeArithCode]
  have hredFn_comp : Computable redFn := (Computable.cond (computablePred_isSentenceCode
    arithRelLang).decide (E.computable₂_impCode.comp (Computable.const (E.code χ))
      (E.computable_ofFOCode.comp hrel0_prim.to_comp)) (Computable.const botCode)).of_eq fun c ↦ by
    by_cases hc : isSentenceCode arithRelLang c <;> simp [redFn]
  have hred : finitelyValidCodes arithRelLang ≤₀ E.validCodes := by
    refine ⟨redFn, hredFn_comp, fun c ↦ ?_⟩; by_cases hsc : isSentenceCode arithRelLang c
    · obtain ⟨α, rfl⟩ := hsc; let ι := lhomFromWithUnaryPred (secArith L₀) (secDomPred L₀)
      let relSent : (secLang L₀).Sentence := ι.onSentence α.relativize
      have hcode : redFn (encodeSentence α) = E.code (E.imp χ (E.ofFO relSent)) := by
        have hsc' : isSentenceCode arithRelLang (encodeSentence α) := ⟨α, rfl⟩
        simp only [redFn, hsc', ↓reduceIte]; rw [encodeSentence_def, encodeFormula_def,
          secRelArith_encodeBoundedFormula α, ← encodeFormula_def, ← encodeSentence_def,
          E.ofFOCode_spec, E.impCode_spec]; rfl
      have hrel_iff (W : Type) [instW : (secLang L₀).Structure W]
          (hD_ne : Nonempty (secDomSub (L₀ := L₀) (W := W))) :
          let _ := (secArith L₀).reduct W
          let _ := @Substructure.inducedStructure arithRelLang W ((secArith L₀).reduct W)
            (secDomSub (L₀ := L₀) (W := W))
          (W ⊨ relSent) ↔ (secDomSub (L₀ := L₀) (W := W)) ⊨ α := by
        let _ := (secArith L₀).reduct W; let _ := @Substructure.inducedStructure arithRelLang W
          ((secArith L₀).reduct W) (secDomSub (L₀ := L₀) (W := W))
        let _ := ι.reduct W; have : ι.IsExpansionOn W := ι.isExpansionOn_reduct W
        dsimp only [relSent]; rw [LHom.realize_onSentence]
        change @Sentence.Realize (withUnaryPred arithRelLang) W (ι.reduct W) α.relativize ↔ _
        rw [reduct_lhomFromWithUnaryPred (secArith L₀) (secDomPred L₀) W]
        exact Sentence.realize_relativize_iff (secDomSub (L₀ := L₀) (W := W)) α
      rw [finitelyValidCodes_encodeSentence_iff, hcode, E.validCodes_code_iff]; constructor
      · intro hval W _ _ _; rw [E.realize_imp]; intro hWχ; rw [E.realize_ofFO]
        obtain ⟨hWχ₁, hWR⟩ := (hχ W).mp hWχ; obtain ⟨hWψbf, hWL⟩ := (hχ₁ W).mp hWχ₁
        have hWbf : W ⊨ secBFSentence L₀ := (E.realize_ofFO W (secBFSentence L₀)).mp hWψbf
        have hD_fin : Finite (secDomSub (L₀ := L₀) (W := W)) := by
          by_contra hD_inf
          let _ := @Substructure.inducedStructure L₀ W ((secInl L₀).reduct W) (secLeftSub hWbf)
          let _ := @Substructure.inducedStructure L₀ W ((secInr L₀).reduct W) (secRightSub hWbf)
          exact (hnφ₀ (secRightSub hWbf)).mp ((hnφR W (secRightSub hWbf) rfl).mp hWR)
            ((hkarp.equiv_of_potentialIso (potentialIso_secLeftSub_secRightSub_of_infinite hWbf
              (not_finite_iff_infinite.mp hD_inf)) φ₀).mp ((hφL W (secLeftSub hWbf) rfl).mp hWL))
        let _ := (secArith L₀).reduct W; let _ := @Substructure.inducedStructure arithRelLang W
          ((secArith L₀).reduct W) (secDomSub (L₀ := L₀) (W := W))
        have hD_ne : Nonempty (secDomSub (L₀ := L₀) (W := W)) :=
          let ⟨d, hd⟩ := (realize_secBFSentence_iff.mp hWbf).1.1; ⟨⟨d, hd⟩⟩
        exact (hrel_iff W hD_ne).mpr (hval.realize _)
      · intro hEnt; rw [finitelyValid_iff_forall_universe.{0, 0, 0}]; intro D _ _ _
        have hpos : 0 < Nat.card D := Nat.card_pos; set K : ℕ := Nat.card D - 1
        have hcard : Nat.card D = K + 1 := by omega
        obtain ⟨U, V, SU, SV, hUne, hVne, hbf, hUφ, hVnφ⟩ := hsep K
        let _ : L₀.Structure U := SU; let _ : L₀.Structure V := SV
        obtain ⟨W, instW, hWbf, hWne, ⟨eL⟩, ⟨eR⟩, ⟨eD⟩⟩ :=
          @exists_secLang_model_of_bfEquiv L₀ _ _ U V D SU SV hUne hVne _ _ K hcard hbf
        let _ : (secLang L₀).Structure W := instW; have : Nonempty W := hWne
        have hWχ : ℒ.Realize W χ := by
          rw [hχ W, hχ₁ W]; exact ⟨⟨(E.realize_ofFO W (secBFSentence L₀)).mpr hWbf,
            (hφL W (secLeftSub hWbf) rfl).mpr ((ℒ.realize_iff_of_equiv eL φ₀).mp hUφ)⟩,
            (hnφR W (secRightSub hWbf) rfl).mpr ((hnφ₀ (secRightSub hWbf)).mpr
              fun hVφ ↦ hVnφ ((ℒ.realize_iff_of_equiv eR φ₀).mpr hVφ))⟩
        let _ := (secArith L₀).reduct W; let _ := @Substructure.inducedStructure arithRelLang W
          ((secArith L₀).reduct W) (secDomSub (L₀ := L₀) (W := W))
        exact (StrongHomClass.realize_sentence eD α).mpr ((hrel_iff W
          ⟨eD (Classical.arbitrary D)⟩).mp ((E.realize_ofFO W relSent).mp
            ((E.realize_imp W _ _).mp (hEnt W (AbstractLogic.modelsTheory_empty ℒ W)) hWχ)))
    · rw [show redFn c = botCode from ite_eq_right_iff.mpr fun h ↦ absurd h hsc]
      refine ⟨fun ⟨α, _, hα⟩ ↦ False.elim (hsc ⟨α, hα⟩), fun h ↦ ?_⟩
      dsimp only [botCode] at h; rw [E.validCodes_code_iff] at h
      let _ : (secLang L₀).Structure PUnit := Language.Inhabited.trivialStructure (secLang L₀)
      exact False.elim ((Sentence.not_realize_bot PUnit) ((E.realize_ofFO PUnit ⊥).mp
        (h PUnit (AbstractLogic.modelsTheory_empty ℒ PUnit))))
  exact not_rePred_finitelyValidCodes_arithRelLang
    (REPred.of_manyOneReducible hred E.rePred_validCodes)

/-- **Maximality of `FO` under R.E. Validities and $\mathrm{DLS}_{\aleph_0}$**: no strict
regular finite-occurrence extension of `AbstractLogic.firstOrder.{0, 0, 0}` satisfies both
`HasREValidities` and `HasCountableDLS`. -/
theorem lindstromSecondTheorem_noStrictExtension (ℒ : AbstractLogic.{0, 0, 0, s})
    [ℒ.IsRegular] [ℒ.HasFiniteOccurrence]
    (hlt : (AbstractLogic.firstOrder.{0, 0, 0}).ExpressivelyLt ℒ) :
    ¬ (HasREValidities ℒ ∧ ℒ.HasCountableDLS) := fun ⟨_, _⟩ ↦
  hlt.2 (lindstromSecondTheorem_reValiditiesLowenheim_isFO ℒ).1
end LindstromSecond

/-! ### 4. Feferman–Vaught Reduction for Finite Direct Products -/

section FefermanVaught
open FirstOrder.Language
/-- Boolean combinations of left- and right-factor first-order bounded formulas in `n` bound
variables and free-variable type `α`. -/
inductive ProdBoolFormula (L : Language.{u, v}) (α : Type uα) (n : ℕ) : Type (max u v uα)
  | /-- First-factor atom. -/ left : L.BoundedFormula α n → ProdBoolFormula L α n
  | /-- Second-factor atom. -/ right : L.BoundedFormula α n → ProdBoolFormula L α n
  | /-- Truth constant `⊤`. -/ top : ProdBoolFormula L α n
  | /-- Falsity constant `⊥`. -/ bot : ProdBoolFormula L α n
  | /-- Propositional negation. -/ neg : ProdBoolFormula L α n → ProdBoolFormula L α n
  | /-- Propositional conjunction. -/
    and : ProdBoolFormula L α n → ProdBoolFormula L α n → ProdBoolFormula L α n
  | /-- Propositional disjunction. -/
    or : ProdBoolFormula L α n → ProdBoolFormula L α n → ProdBoolFormula L α n

/-- Boolean combinations of coordinate first-order `L`-sentences for binary direct products. -/
abbrev ProdBoolSentence (L : Language.{u, v}) : Type (max u v) := ProdBoolFormula L Empty 0
namespace ProdBoolFormula
/-- Coordinatewise semantic evaluation of a `ProdBoolFormula` on factor structures `M₁`, `M₂`. -/
@[expose] def Eval {L : Language.{u, v}} {α : Type uα} {n : ℕ} {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂] (v₁ : α → M₁) (xs₁ : Fin n → M₁)
    (v₂ : α → M₂) (xs₂ : Fin n → M₂) : ProdBoolFormula L α n → Prop
  | .left φ => φ.Realize v₁ xs₁ | .right ψ => ψ.Realize v₂ xs₂
  | .top => True | .bot => False | .neg B => ¬ B.Eval v₁ xs₁ v₂ xs₂
  | .and B₁ B₂ => B₁.Eval v₁ xs₁ v₂ xs₂ ∧ B₂.Eval v₁ xs₁ v₂ xs₂
  | .or B₁ B₂ => B₁.Eval v₁ xs₁ v₂ xs₂ ∨ B₂.Eval v₁ xs₁ v₂ xs₂
section EvalSimp
variable {L : Language.{u, v}} {α : Type uα} {n : ℕ} {M₁ : Type w₁} {M₂ : Type w₂}
  [L.Structure M₁] [L.Structure M₂] (v₁ : α → M₁) (xs₁ : Fin n → M₁)
  (v₂ : α → M₂) (xs₂ : Fin n → M₂)
@[simp] theorem eval_left (φ : L.BoundedFormula α n) :
    (left φ).Eval v₁ xs₁ v₂ xs₂ ↔ φ.Realize v₁ xs₁ := Iff.rfl

@[simp] theorem eval_right (ψ : L.BoundedFormula α n) :
    (right ψ).Eval v₁ xs₁ v₂ xs₂ ↔ ψ.Realize v₂ xs₂ := Iff.rfl

@[simp] theorem eval_top : (top : ProdBoolFormula L α n).Eval v₁ xs₁ v₂ xs₂ ↔ True := Iff.rfl

@[simp] theorem eval_bot : (bot : ProdBoolFormula L α n).Eval v₁ xs₁ v₂ xs₂ ↔ False := Iff.rfl

@[simp] theorem eval_neg (B : ProdBoolFormula L α n) :
    B.neg.Eval v₁ xs₁ v₂ xs₂ ↔ ¬ B.Eval v₁ xs₁ v₂ xs₂ := Iff.rfl

@[simp] theorem eval_and (B₁ B₂ : ProdBoolFormula L α n) :
    (B₁.and B₂).Eval v₁ xs₁ v₂ xs₂ ↔ B₁.Eval v₁ xs₁ v₂ xs₂ ∧ B₂.Eval v₁ xs₁ v₂ xs₂ := Iff.rfl

@[simp] theorem eval_or (B₁ B₂ : ProdBoolFormula L α n) :
    (B₁.or B₂).Eval v₁ xs₁ v₂ xs₂ ↔ B₁.Eval v₁ xs₁ v₂ xs₂ ∨ B₂.Eval v₁ xs₁ v₂ xs₂ := Iff.rfl
end EvalSimp
end ProdBoolFormula
namespace ProdBoolSentence
/-- Sentence-level evaluation of a `ProdBoolSentence L` on factor structures `M₁` and `M₂`. -/
@[expose] def Eval {L : Language.{u, v}} (M₁ : Type w₁) (M₂ : Type w₂)
    [L.Structure M₁] [L.Structure M₂] (B : ProdBoolSentence L) : Prop :=
  ProdBoolFormula.Eval (Empty.elim : Empty → M₁) (Fin.elim0 : Fin 0 → M₁)
    (Empty.elim : Empty → M₂) (Fin.elim0 : Fin 0 → M₂) B

/-- Definitional unfolding of `ProdBoolSentence.Eval`. -/
theorem eval_def {L : Language.{u, v}} (M₁ : Type w₁) (M₂ : Type w₂)
    [L.Structure M₁] [L.Structure M₂] (B : ProdBoolSentence L) :
    Eval M₁ M₂ B = ProdBoolFormula.Eval (Empty.elim : Empty → M₁) (Fin.elim0 : Fin 0 → M₁)
      (Empty.elim : Empty → M₂) (Fin.elim0 : Fin 0 → M₂) B := rfl
section SentenceSimp
variable {L : Language.{u, v}} (M₁ : Type w₁) (M₂ : Type w₂) [L.Structure M₁] [L.Structure M₂]
@[simp] theorem eval_left (φ : L.Sentence) : Eval M₁ M₂ (ProdBoolFormula.left φ) ↔ M₁ ⊨ φ := by
  simp only [Eval, ProdBoolFormula.eval_left, Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M₁) Empty.elim, Subsingleton.elim _ Fin.elim0]

@[simp] theorem eval_right (ψ : L.Sentence) : Eval M₁ M₂ (ProdBoolFormula.right ψ) ↔ M₂ ⊨ ψ := by
  simp only [Eval, ProdBoolFormula.eval_right, Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M₂) Empty.elim, Subsingleton.elim _ Fin.elim0]

@[simp] theorem eval_top : Eval M₁ M₂ (ProdBoolFormula.top : ProdBoolSentence L) ↔ True := Iff.rfl

@[simp] theorem eval_bot : Eval M₁ M₂ (ProdBoolFormula.bot : ProdBoolSentence L) ↔ False := Iff.rfl

@[simp] theorem eval_neg (B : ProdBoolSentence L) : Eval M₁ M₂ B.neg ↔ ¬ Eval M₁ M₂ B := Iff.rfl

@[simp] theorem eval_and (B₁ B₂ : ProdBoolSentence L) :
    Eval M₁ M₂ (B₁.and B₂) ↔ Eval M₁ M₂ B₁ ∧ Eval M₁ M₂ B₂ := Iff.rfl

@[simp] theorem eval_or (B₁ B₂ : ProdBoolSentence L) :
    Eval M₁ M₂ (B₁.or B₂) ↔ Eval M₁ M₂ B₁ ∨ Eval M₁ M₂ B₂ := Iff.rfl
end SentenceSimp
end ProdBoolSentence
private def cnfDisj {L : Language.{u, v}} {α : Type uα} {n : ℕ}
    (L₁ L₂ : List (L.BoundedFormula α n × L.BoundedFormula α n)) :
    List (L.BoundedFormula α n × L.BoundedFormula α n) :=
  L₁.flatMap fun c₁ ↦ L₂.map fun c₂ ↦ (c₁.1 ⊔ c₂.1, c₁.2 ⊔ c₂.2)

private def prodBoolToDualCNF {L : Language.{u, v}} {α : Type uα} {n : ℕ} :
    Bool → ProdBoolFormula L α n → List (L.BoundedFormula α n × L.BoundedFormula α n)
  | false, .left φ => [(φ, ⊥)] | true, .left φ => [(∼φ, ⊥)]
  | false, .right ψ => [(⊥, ψ)] | true, .right ψ => [(⊥, ∼ψ)]
  | false, .top | true, .bot => [] | true, .top | false, .bot => [(⊥, ⊥)]
  | pol, .neg B => prodBoolToDualCNF (!pol) B
  | false, .and B₁ B₂ => prodBoolToDualCNF false B₁ ++ prodBoolToDualCNF false B₂
  | true, .and B₁ B₂ => cnfDisj (prodBoolToDualCNF true B₁) (prodBoolToDualCNF true B₂)
  | false, .or B₁ B₂ => cnfDisj (prodBoolToDualCNF false B₁) (prodBoolToDualCNF false B₂)
  | true, .or B₁ B₂ => prodBoolToDualCNF true B₁ ++ prodBoolToDualCNF true B₂

private lemma eval_cnfDisj {L : Language.{u, v}} {α : Type uα} {n : ℕ}
    {M₁ : Type w₁} {M₂ : Type w₂} [L.Structure M₁] [L.Structure M₂] (v₁ : α → M₁)
    (xs₁ : Fin n → M₁) (v₂ : α → M₂) (xs₂ : Fin n → M₂)
    (L₁ L₂ : List (L.BoundedFormula α n × L.BoundedFormula α n)) :
    (∀ c ∈ cnfDisj L₁ L₂, c.1.Realize v₁ xs₁ ∨ c.2.Realize v₂ xs₂) ↔
      (∀ c ∈ L₁, c.1.Realize v₁ xs₁ ∨ c.2.Realize v₂ xs₂) ∨
        (∀ c ∈ L₂, c.1.Realize v₁ xs₁ ∨ c.2.Realize v₂ xs₂) := by
  simp only [cnfDisj, List.mem_flatMap, List.mem_map, forall_exists_index, and_imp]; constructor
  · intro h; by_cases h₁ : ∀ c ∈ L₁, c.1.Realize v₁ xs₁ ∨ c.2.Realize v₂ xs₂; · exact .inl h₁
    refine .inr fun c₂ hc₂ ↦ ?_; push Not at h₁; obtain ⟨c₁, hc₁, _⟩ := h₁
    have hd := h _ c₁ hc₁ c₂ hc₂ rfl; simp only [BoundedFormula.realize_sup] at hd; tauto
  · intro h _ c₁ hc₁ c₂ hc₂ rfl; simp only [BoundedFormula.realize_sup]
    exact h.elim (fun h₁ ↦ (h₁ c₁ hc₁).imp .inl .inl) (fun h₂ ↦ (h₂ c₂ hc₂).imp .inr .inr)

private lemma eval_prodBoolToDualCNF {L : Language.{u, v}} {α : Type uα} {n : ℕ}
    {M₁ : Type w₁} {M₂ : Type w₂} [L.Structure M₁] [L.Structure M₂]
    (v₁ : α → M₁) (xs₁ : Fin n → M₁) (v₂ : α → M₂) (xs₂ : Fin n → M₂) :
    ∀ (pol : Bool) (B : ProdBoolFormula L α n),
      (∀ c ∈ prodBoolToDualCNF pol B, c.1.Realize v₁ xs₁ ∨ c.2.Realize v₂ xs₂) ↔
        (if pol then ¬ B.Eval v₁ xs₁ v₂ xs₂ else B.Eval v₁ xs₁ v₂ xs₂)
  | false, .left _ | true, .left _ | false, .right _ | true, .right _
  | false, .top | true, .top | false, .bot | true, .bot => by simp [prodBoolToDualCNF]
  | false, .neg B => by simpa [prodBoolToDualCNF] using eval_prodBoolToDualCNF v₁ xs₁ v₂ xs₂ true B
  | true, .neg B => by simpa [prodBoolToDualCNF] using eval_prodBoolToDualCNF v₁ xs₁ v₂ xs₂ false B
  | false, .and B₁ B₂ => by simp only [prodBoolToDualCNF, List.mem_append, or_imp, forall_and,
      eval_prodBoolToDualCNF _ _ _ _ false, Bool.false_eq_true, ↓reduceIte]; rfl
  | true, .and B₁ B₂ => by simp only [prodBoolToDualCNF, eval_cnfDisj,
      eval_prodBoolToDualCNF _ _ _ _ true, ↓reduceIte, ProdBoolFormula.eval_and, not_and_or]
  | false, .or B₁ B₂ => by simp only [prodBoolToDualCNF, eval_cnfDisj,
      eval_prodBoolToDualCNF _ _ _ _ false, Bool.false_eq_true, ↓reduceIte]; rfl
  | true, .or B₁ B₂ => by simp only [prodBoolToDualCNF, List.mem_append, or_imp, forall_and,
      eval_prodBoolToDualCNF _ _ _ _ true, ↓reduceIte, ProdBoolFormula.eval_or, not_or]

private def prodBoolAllOfCNF {L : Language.{u, v}} {α : Type uα} {n : ℕ} :
    List (L.BoundedFormula α (n + 1) × L.BoundedFormula α (n + 1)) → ProdBoolFormula L α n
  | [] => .top | c :: cs => .and (.or (.left c.1.all) (.right c.2.all)) (prodBoolAllOfCNF cs)

private lemma eval_prodBoolAllOfCNF {L : Language.{u, v}} {α : Type uα} {n : ℕ}
    {M₁ : Type w₁} {M₂ : Type w₂} [L.Structure M₁] [L.Structure M₂]
    (v₁ : α → M₁) (xs₁ : Fin n → M₁) (v₂ : α → M₂) (xs₂ : Fin n → M₂) :
    ∀ C : List (L.BoundedFormula α (n + 1) × L.BoundedFormula α (n + 1)),
      (prodBoolAllOfCNF C).Eval v₁ xs₁ v₂ xs₂ ↔ ∀ c ∈ C,
        (∀ x₁ : M₁, c.1.Realize v₁ (Fin.snoc xs₁ x₁)) ∨
          (∀ x₂ : M₂, c.2.Realize v₂ (Fin.snoc xs₂ x₂))
  | [] => by simp [prodBoolAllOfCNF]
  | c :: cs => by simp only [prodBoolAllOfCNF, ProdBoolFormula.eval_and, ProdBoolFormula.eval_or,
      ProdBoolFormula.eval_left, ProdBoolFormula.eval_right, BoundedFormula.realize_all,
      List.mem_cons, forall_eq_or_imp, eval_prodBoolAllOfCNF v₁ xs₁ v₂ xs₂ cs]

private lemma forall_prod_or_iff {M₁ : Type w₁} {M₂ : Type w₂} (P : M₁ → Prop) (Q : M₂ → Prop) :
    (∀ x₁ : M₁, ∀ x₂ : M₂, P x₁ ∨ Q x₂) ↔ (∀ x₁ : M₁, P x₁) ∨ (∀ x₂ : M₂, Q x₂) := by
  refine ⟨fun h ↦ ?_, fun h x₁ x₂ ↦ h.elim (fun h₁ ↦ .inl (h₁ x₁)) (fun h₂ ↦ .inr (h₂ x₂))⟩
  by_cases h₁ : ∀ x₁ : M₁, P x₁; · exact .inl h₁
  push Not at h₁; obtain ⟨x₁, hx₁⟩ := h₁; exact .inr fun x₂ ↦ (h x₁ x₂).resolve_left hx₁

private def prodDecomp {L : Language.{u, v}} {α : Type uα} :
    ∀ {n : ℕ}, L.BoundedFormula α n → ProdBoolFormula L α n
  | _, .falsum => .bot
  | _, .equal t₁ t₂ => .and (.left (t₁.bdEqual t₂)) (.right (t₁.bdEqual t₂))
  | _, .rel R ts => .and (.left (BoundedFormula.rel R ts)) (.right (BoundedFormula.rel R ts))
  | _, .imp φ₁ φ₂ => .or (.neg (prodDecomp φ₁)) (prodDecomp φ₂)
  | _, .all ψ => prodBoolAllOfCNF (prodBoolToDualCNF false (prodDecomp ψ))

private lemma prodDecomp_realize {L : Language.{u, v}} {α : Type uα} :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n) {M₁ : Type w₁} {M₂ : Type w₂}
      [L.Structure M₁] [L.Structure M₂] (v : α → M₁ × M₂) (xs : Fin n → M₁ × M₂),
      φ.Realize v xs ↔
        (prodDecomp φ).Eval (Prod.fst ∘ v) (Prod.fst ∘ xs) (Prod.snd ∘ v) (Prod.snd ∘ xs)
  | _, .falsum, _, _, _, _, _, _ => Iff.rfl
  | _, .equal t₁ t₂, _, _, _, _, v, xs => (BoundedFormula.IsAtomic.equal t₁ t₂).realize_prod v xs
  | _, .rel R ts, _, _, _, _, v, xs => (BoundedFormula.IsAtomic.rel R ts).realize_prod v xs
  | _, .imp φ₁ φ₂, _, _, _, _, v, xs => by rw [prodDecomp, BoundedFormula.realize_imp,
      prodDecomp_realize φ₁ v xs, prodDecomp_realize φ₂ v xs, ProdBoolFormula.eval_or,
      ProdBoolFormula.eval_neg, imp_iff_not_or]
  | _, .all ψ, M₁, M₂, _, _, v, xs => by
    rw [prodDecomp, BoundedFormula.realize_all, eval_prodBoolAllOfCNF, Prod.forall]
    have hstep : (∀ x₁ : M₁, ∀ x₂ : M₂, ψ.Realize v (Fin.snoc xs (x₁, x₂))) ↔
        ∀ (x₁ : M₁) (x₂ : M₂), ∀ c ∈ prodBoolToDualCNF false (prodDecomp ψ),
          c.1.Realize (Prod.fst ∘ v) (Fin.snoc (Prod.fst ∘ xs) x₁) ∨
            c.2.Realize (Prod.snd ∘ v) (Fin.snoc (Prod.snd ∘ xs) x₂) := by
      refine forall₂_congr fun x₁ x₂ ↦ ?_
      rw [prodDecomp_realize ψ v (Fin.snoc xs (x₁, x₂)), Fin.comp_snoc Prod.fst,
        Fin.comp_snoc Prod.snd]
      exact (eval_prodBoolToDualCNF _ _ _ _ false (prodDecomp ψ)).symm
    rw [hstep]; exact ⟨fun h c hc ↦ (forall_prod_or_iff _ _).mp fun x₁ x₂ ↦ h x₁ x₂ c hc,
      fun h x₁ x₂ c hc ↦ ((forall_prod_or_iff _ _).mpr (h c hc)) x₁ x₂⟩

private lemma realize_prod_sentence {L : Language.{u, v}} (φ : L.Sentence)
    (M₁ : Type w₁) (M₂ : Type w₂) [L.Structure M₁] [L.Structure M₂] :
    (M₁ × M₂) ⊨ φ ↔ ProdBoolSentence.Eval M₁ M₂ (prodDecomp φ) := by
  rw [Sentence.Realize, Formula.Realize, prodDecomp_realize φ default default]
  simp only [ProdBoolSentence.Eval,
    Subsingleton.elim (Prod.fst ∘ (default : Empty → M₁ × M₂)) Empty.elim,
    Subsingleton.elim (Prod.fst ∘ (default : Fin 0 → M₁ × M₂)) Fin.elim0,
    Subsingleton.elim (Prod.snd ∘ (default : Empty → M₁ × M₂)) Empty.elim,
    Subsingleton.elim (Prod.snd ∘ (default : Fin 0 → M₁ × M₂)) Fin.elim0]

/-- **Feferman–Vaught Reduction for Bounded Formulas on Binary Products**: every bounded
first-order formula `φ : L.BoundedFormula α n` decomposes into a single `ProdBoolFormula L α n`
uniformly across all pairs `(M₁, M₂)` (with no `[Nonempty]` assumptions). -/
theorem fefermanVaught_finiteProduct_boundedFormula {L : Language.{u, v}} {α : Type uα}
    {n : ℕ} (φ : L.BoundedFormula α n) : ∃ B : ProdBoolFormula L α n,
      ∀ {M₁ : Type w₁} {M₂ : Type w₂} [L.Structure M₁] [L.Structure M₂]
        (v : α → M₁ × M₂) (xs : Fin n → M₁ × M₂),
        φ.Realize v xs ↔ B.Eval (Prod.fst ∘ v) (Prod.fst ∘ xs) (Prod.snd ∘ v) (Prod.snd ∘ xs) :=
  ⟨prodDecomp φ, fun v xs ↦ prodDecomp_realize φ v xs⟩

/-- **Feferman–Vaught Theorem for Finite Direct Products**: every first-order `L`-sentence `φ` is
equivalent on `M₁ × M₂` to a uniform Boolean combination `B : ProdBoolSentence L` of coordinate
sentences on `M₁` and `M₂` across all `L`-structures `M₁, M₂` in independent universes. -/
theorem fefermanVaught_finiteProduct_foDecomposition {L : Language.{u, v}} (φ : L.Sentence) :
    ∃ B : ProdBoolSentence L, ∀ {M₁ : Type w₁} {M₂ : Type w₂} [L.Structure M₁] [L.Structure M₂],
      (M₁ × M₂) ⊨ φ ↔ B.Eval M₁ M₂ :=
  ⟨prodDecomp φ, fun {M₁ M₂} _ _ ↦ realize_prod_sentence φ M₁ M₂⟩

/-- Elementary equivalence is a congruence for binary direct products across independent
universes. -/
theorem elementarilyEquivalent_prod_congr {L : Language.{u, v}}
    {M₁ : Type w₁} {M₁' : Type w₁'} {M₂ : Type w₂} {M₂' : Type w₂'}
    [L.Structure M₁] [L.Structure M₁'] [L.Structure M₂] [L.Structure M₂']
    (h₁ : M₁ ≅[L] M₁') (h₂ : M₂ ≅[L] M₂') : (M₁ × M₂) ≅[L] (M₁' × M₂') := by
  rw [Language.elementarilyEquivalent_iff]; intro φ; rw [realize_prod_sentence φ M₁ M₂,
    realize_prod_sentence φ M₁' M₂']
  induction (prodDecomp φ) with
  | left ψ => simp [(Language.elementarilyEquivalent_iff.mp h₁) ψ]
  | right ψ => simp [(Language.elementarilyEquivalent_iff.mp h₂) ψ]
  | top => simp | bot => simp | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂] | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Connection between `M₁ × M₂` and `BoundedFormula.fefermanVaught` via `Equiv.prodEquivPiBool`. -/
theorem fefermanVaught_prod_determining_via_piBool {L : Language.{u, v}} (φ : L.Sentence) :
    ∃ (m : ℕ) (θ : Fin m → L.Sentence) (P : (Fin m → Set Bool) → Prop),
      ∀ {M₁ M₂ : Type w} [L.Structure M₁] [L.Structure M₂],
        (M₁ × M₂) ⊨ φ ↔ P fun j ↦ {b : Bool | (bif b then M₁ else M₂) ⊨ θ j} := by
  obtain ⟨m, θ, P, hP⟩ := BoundedFormula.fefermanVaught.{u, v, 0, 0, w} φ Bool
  refine ⟨m, θ, P, fun {M₁ M₂} _ _ ↦ ?_⟩
  rw [StrongHomClass.realize_sentence (Equiv.prodEquivPiBool (L := L) (M := M₁) (N := M₂)) φ]
  simpa only [Sentence.Realize, Formula.Realize, Unique.eq_default] using
    hP (fun b ↦ bif b then M₁ else M₂) default default

/-- Concrete product separation and non-vacuity witnesses in `Language.ring`. -/
theorem fefermanVaught_prod_separation_witnesses :
    let _ := FirstOrder.Ring.compatibleRingOfRing (ZMod 2)
    let _ : Language.ring.Structure PUnit.{1} := Language.Inhabited.trivialStructure Language.ring
    Nontrivial (ZMod 2) ∧ ((ZMod 2 × PUnit.{1}) ⊨ ringZeroOrOneSentence) ∧
      ¬ ((ZMod 2 × ZMod 2) ⊨ ringZeroOrOneSentence) ∧ ∃ B : ProdBoolSentence Language.ring,
        ProdBoolSentence.Eval (ZMod 2) PUnit.{1} B ∧
          ¬ ProdBoolSentence.Eval (ZMod 2) (ZMod 2) B := by
  intro _ _; obtain ⟨B, hB⟩ := fefermanVaught_finiteProduct_foDecomposition ringZeroOrOneSentence
  have hZP : (ZMod 2 × PUnit.{1}) ⊨ ringZeroOrOneSentence := by
    rw [ringZeroOrOneSentence_def, Sentence.realize_alls]; intro xs
    simp only [BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, Term.realize_prod,
      Term.realize_var, Function.comp_apply, Sum.elim_inr, FirstOrder.Ring.realize_zero,
      FirstOrder.Ring.realize_one]
    match h : (xs 0).1 with
    | 0 => exact .inl (Prod.ext h (Subsingleton.elim _ _))
    | 1 => exact .inr (Prod.ext h (Subsingleton.elim _ _))
  exact ⟨inferInstance, hZP, not_prod_zmod2_realize_ringZeroOrOneSentence, B,
    (hB (M₁ := ZMod 2) (M₂ := PUnit.{1})).mp hZP,
    fun h ↦ not_prod_zmod2_realize_ringZeroOrOneSentence ((hB (M₁ := ZMod 2) (M₂ := ZMod 2)).mpr h)⟩
end FefermanVaught
end Logic.LindstromFaginJankov
