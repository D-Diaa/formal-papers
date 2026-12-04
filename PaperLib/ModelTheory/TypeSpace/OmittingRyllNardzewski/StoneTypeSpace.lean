module

public import PaperLib.ModelTheory.Semantics.Lindenbaum.Basic
public import PaperLib.ModelTheory.Semantics.Lindenbaum.StoneDuality
public import PaperLib.ModelTheory.TypeSpace.OmittingRyllNardzewski.AtomicPrime
public import Mathlib.ModelTheory.Order
public import Mathlib.Topology.Sets.Closeds

import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.TFAE
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.ModelTheory.Equivalence
import Mathlib.ModelTheory.Satisfiability
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Separation
import TauCeti.ModelTheory.LanguageMap
import TauCeti.ModelTheory.Semantics

/-!
# Stone Type Spaces, Lindenbaum–Stone Duality, and Ryll–Nardzewski

Building on the Stone-space isolation, omitting types, and atomic/prime model theory in
`PaperLib.ModelTheory.TypeSpace.OmittingRyllNardzewski.AtomicPrime`, this module provides a
universe-polymorphic formalization of parameter-set type spaces, Lindenbaum–Stone duality,
oligomorphic automorphism groups, and the Engeler–Ryll-Nardzewski–Svenonius theorem under standard
Lean axioms.

## Main definitions

- `PaperLib.ModelTheory.TypesNIPSimple.CompleteTypeSpaceOver`,
  `PaperLib.ModelTheory.TypesNIPSimple.typeOfOver`,
  `PaperLib.ModelTheory.TypesNIPSimple.restrictCompleteTypeOver`: Stone spaces of complete
  $n$-types over parameter sets $A \subseteq M$ and natural restriction maps for $A \subseteq B$.
- `PaperLib.ModelTheory.TypesNIPSimple.tupleAutOrbitSetoid`,
  `PaperLib.ModelTheory.TypesNIPSimple.IsOligomorphic`: automorphism-orbit equivalence on finite
  tuples and oligomorphic structures.

## Main results

- `PaperLib.ModelTheory.TypesNIPSimple.continuous_restrictCompleteTypeOver`,
  `PaperLib.ModelTheory.TypesNIPSimple.surjective_restrictCompleteTypeOver`: continuity,
  surjectivity, and functoriality of parameter-set type restriction.
- `PaperLib.ModelTheory.TypesNIPSimple.isClopen_iff_exists_sentence_completeTypeSpace`,
  `PaperLib.ModelTheory.TypesNIPSimple.isAtom_lindenbaum_iff`,
  `PaperLib.ModelTheory.TypesNIPSimple.isAtomic_lindenbaum_iff_dense_isIsolatedType`,
  `PaperLib.ModelTheory.TypesNIPSimple.finite_lindenbaum_iff_finite_completeTypeSpace`: Stone
  topology, Lindenbaum–Stone atom duality, and finiteness equivalences.
- `PaperLib.ModelTheory.TypesNIPSimple.IsIsolatedType.exists_realization_over`,
  `PaperLib.ModelTheory.TypesNIPSimple.IsIsolatedType.exists_realization_over_model`: realization
  of isolated types over parameter sets.
- `PaperLib.ModelTheory.TypesNIPSimple.ryllNardzewski_tfae`,
  `PaperLib.ModelTheory.TypesNIPSimple.ryllNardzewski_omegaCategorical_iff_finiteTypes`,
  `PaperLib.ModelTheory.TypesNIPSimple.ryllNardzewski_completeTheory_iff_isOligomorphic`: the
  Engeler–Ryll-Nardzewski–Svenonius theorem, illustrated on $(\mathbb{Q}, \le)$ and
  $(\mathbb{Z}, \le)$.

## References

- P. J. Cameron, *Oligomorphic Permutation Groups*, Cambridge University Press (1990),
  `doi:10.1017/cbo9780511549809`.
- E. Engeler, *Äquivalenzklassen von $n$-Tupeln*, Z. Math. Logik Grundlagen Math. 5 (1959),
  `doi:10.1002/malq.19590051411`.
- W. Hodges, *Model Theory*, Cambridge University Press (1993), `doi:10.1017/cbo9780511551574`.
- D. Marker, *Model Theory: An Introduction*, Springer (2002), `doi:10.1007/b98860`.
- C. Ryll-Nardzewski, *On the categoricity in power $\le \aleph_0$*, Bull. Acad. Polon. Sci.
  Sér. Sci. Math. Astronom. Phys. 7 (1959), Zbl 0117.01101.
- M. H. Stone, *The theory of representations for Boolean algebras*, Trans. Amer. Math. Soc. 40
  (1936), `doi:10.1090/s0002-9947-1936-1501865-8`.
- K. Tent and M. Ziegler, *A Course in Model Theory*, Cambridge University Press (2012),
  `doi:10.1017/cbo9781139015417`.
-/

public section

open Cardinal FirstOrder FirstOrder.Language Set TopologicalSpace

namespace PaperLib.ModelTheory.TypesNIPSimple

universe u v w w'

/-! ### 1. Parameter-Set Type Spaces and Restriction Maps -/

section TypeSpaces

variable {L : Language.{u, v}}

/-- The Stone space $S_n(A)$ of complete $n$-types over a parameter set $A \subseteq M$ in an
$L$-structure $M$, defined as the complete `Fin n`-types of `L[[A]].completeTheory M`. -/
abbrev CompleteTypeSpaceOver (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (A : Set M) (n : ℕ) : Type (max u v w) :=
  (L[[A]].completeTheory M).CompleteType (Fin n)

/-- The complete $n$-type $\mathrm{tp}_M(a / A) \in S_n(A)$ realized by a tuple $a : \mathrm{Fin}\,n
\to M$ over a parameter set $A \subseteq M$. -/
def typeOfOver (L : Language.{u, v}) (M : Type w) [L.Structure M] [Nonempty M]
    (A : Set M) {n : ℕ} (a : Fin n → M) : CompleteTypeSpaceOver L M A n :=
  (L[[A]].completeTheory M).typeOf a

/-- Definitional unfolding of `typeOfOver`. -/
theorem typeOfOver_def (L : Language.{u, v}) (M : Type w) [L.Structure M] [Nonempty M]
    (A : Set M) {n : ℕ} (a : Fin n → M) :
    typeOfOver L M A a = (L[[A]].completeTheory M).typeOf a := by
  simp only [typeOfOver]

/-- Membership in `typeOfOver L M A a` is realization in the expanded structure `(M, A, a)`. -/
@[simp]
theorem mem_typeOfOver_iff {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set M) {n : ℕ} (a : Fin n → M) (σ : (L[[A]])[[Fin n]].Sentence) :
    σ ∈ typeOfOver L M A a ↔ (Formula.equivSentence.symm σ).Realize a :=
  Theory.CompleteType.mem_typeOf

/-- The natural language map `(L[[A]])[[Fin n]] →ᴸ (L[[B]])[[Fin n]]` induced by an inclusion
`A ⊆ B` of parameter sets in `M`. -/
private def paramLHom {M : Type w} {A B : Set M} (hAB : A ⊆ B) (n : ℕ) :
    (L[[A]])[[Fin n]] →ᴸ (L[[B]])[[Fin n]] :=
  (L.lhomWithConstantsMap (Set.inclusion hAB)).addConstants (Fin n)

private lemma paramLHom_comp_lhomWithConstants {M : Type w} {A B : Set M} (hAB : A ⊆ B) (n : ℕ) :
    (paramLHom (L := L) hAB n).comp (L[[A]].lhomWithConstants (Fin n)) =
      (L[[B]].lhomWithConstants (Fin n)).comp (L.lhomWithConstantsMap (Set.inclusion hAB)) := by
  ext <;> rfl

private lemma onSentence_comp {L₁ L₂ L₃ : Language} (φ : L₂ →ᴸ L₃) (ψ : L₁ →ᴸ L₂)
    (σ : L₁.Sentence) :
    (φ.comp ψ).onSentence σ = φ.onSentence (ψ.onSentence σ) := by
  change (φ.comp ψ).onBoundedFormula σ = φ.onBoundedFormula (ψ.onBoundedFormula σ)
  rw [LHom.comp_onBoundedFormula]
  rfl

private lemma onSentence_not {L₁ L₂ : Language} (φ : L₁ →ᴸ L₂) (σ : L₁.Sentence) :
    φ.onSentence (∼σ) = ∼(φ.onSentence σ) := rfl

/-- Restriction of a complete $n$-type over $B$ to a subset of parameters $A \subseteq B$, pulling
back sentences along the natural inclusion $(L[[A]])[[\mathrm{Fin}\,n]] \to_L
(L[[B]])[[\mathrm{Fin}\,n]]$. -/
def restrictCompleteTypeOver {M : Type w} [L.Structure M] {A B : Set M} (hAB : A ⊆ B) {n : ℕ}
    (p : CompleteTypeSpaceOver L M B n) : CompleteTypeSpaceOver L M A n where
  toTheory := (paramLHom (L := L) hAB n).onSentence ⁻¹' p.toTheory
  subset' := by
    rintro σ ⟨τ, hτ, rfl⟩
    change (paramLHom (L := L) hAB n).onSentence
        ((L[[A]].lhomWithConstants (Fin n)).onSentence τ) ∈ p
    rw [← onSentence_comp, paramLHom_comp_lhomWithConstants, onSentence_comp]
    refine p.subset ⟨(L.lhomWithConstantsMap (Set.inclusion hAB)).onSentence τ, ?_, rfl⟩
    rw [mem_completeTheory] at hτ ⊢
    exact (LHom.realize_onSentence M (L.lhomWithConstantsMap (Set.inclusion hAB)) τ).mpr hτ
  isMaximal' := by
    constructor
    · obtain ⟨N⟩ := p.isMaximal.1
      let _ : ((L[[A]])[[Fin n]]).Structure N := (paramLHom (L := L) hAB n).reduct N
      have hN : N ⊨ ((paramLHom (L := L) hAB n).onSentence ⁻¹' p.toTheory) := by
        rw [Theory.model_iff]
        intro σ hσ
        have hrel : N ⊨ (paramLHom (L := L) hAB n).onSentence σ :=
          Theory.realize_sentence_of_mem p.toTheory hσ
        exact (LHom.realize_onSentence N (paramLHom (L := L) hAB n) σ).mp hrel
      exact Theory.Model.isSatisfiable N
    · intro σ
      rcases p.isMaximal.2 ((paramLHom (L := L) hAB n).onSentence σ) with h | h
      · exact Or.inl h
      · exact Or.inr (by change (paramLHom (L := L) hAB n).onSentence (∼σ) ∈ p; exact h)

/-- Membership in `restrictCompleteTypeOver hAB p` is membership of the translated sentence in
`p`. -/
@[simp]
theorem mem_restrictCompleteTypeOver_iff {M : Type w} [L.Structure M] {A B : Set M}
    (hAB : A ⊆ B) {n : ℕ} (p : CompleteTypeSpaceOver L M B n)
    (σ : (L[[A]])[[Fin n]].Sentence) :
    σ ∈ restrictCompleteTypeOver hAB p ↔
      ((L.lhomWithConstantsMap (Set.inclusion hAB)).addConstants (Fin n)).onSentence σ ∈ p :=
  Iff.rfl

/-- Restricting the realized type `typeOfOver L M B a` along `A ⊆ B` yields `typeOfOver L M A a`. -/
theorem restrictCompleteTypeOver_typeOfOver {M : Type w} [L.Structure M] [Nonempty M]
    {A B : Set M} (hAB : A ⊆ B) {n : ℕ} (a : Fin n → M) :
    restrictCompleteTypeOver hAB (typeOfOver L M B a) = typeOfOver L M A a := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_restrictCompleteTypeOver_iff, typeOfOver_def, typeOfOver_def]
  let _ : (constantsOn (Fin n)).Structure M := constantsOn.structure a
  have hB :
      ((L.lhomWithConstantsMap (Set.inclusion hAB)).addConstants (Fin n)).onSentence σ ∈
        (L[[B]].completeTheory M).typeOf a ↔
        M ⊨ ((L.lhomWithConstantsMap (Set.inclusion hAB)).addConstants (Fin n)).onSentence σ := by
    rw [Theory.CompleteType.mem_typeOf]
    exact Formula.realize_equivSentence_symm (L := L[[B]]) (M := M) (v := a) _
  have hA :
      σ ∈ (L[[A]].completeTheory M).typeOf a ↔ M ⊨ σ := by
    rw [Theory.CompleteType.mem_typeOf]
    exact Formula.realize_equivSentence_symm (L := L[[A]]) (M := M) (v := a) _
  rw [hB, hA]
  exact LHom.realize_onSentence M
    ((L.lhomWithConstantsMap (Set.inclusion hAB)).addConstants (Fin n)) σ

/-- Restriction along the reflexive inclusion `A ⊆ A` is the identity. -/
theorem restrictCompleteTypeOver_refl {M : Type w} [L.Structure M] (A : Set M) {n : ℕ}
    (p : CompleteTypeSpaceOver L M A n) :
    restrictCompleteTypeOver (Set.Subset.refl A) p = p := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_restrictCompleteTypeOver_iff]
  have hid : ((L.lhomWithConstantsMap (Set.inclusion (Set.Subset.refl A))).addConstants (Fin n)) =
      LHom.id ((L[[A]])[[Fin n]]) := by
    ext k s
    · rcases s with (f | a) | j
      · rfl
      · rcases k with _ | k
        · rfl
        · exact a.elim
      · rcases k with _ | k
        · rfl
        · exact j.elim
    · rcases s with (r | r) | r
      · rfl
      · exact r.elim
      · exact r.elim
  rw [hid]
  simp [LHom.onSentence, LHom.onFormula]

/-- Restriction of complete types over parameter sets is functorial under inclusions
`A ⊆ B ⊆ C`. -/
theorem restrictCompleteTypeOver_comp {M : Type w} [L.Structure M] {A B C : Set M}
    (hAB : A ⊆ B) (hBC : B ⊆ C) {n : ℕ} (p : CompleteTypeSpaceOver L M C n) :
    restrictCompleteTypeOver hAB (restrictCompleteTypeOver hBC p) =
      restrictCompleteTypeOver (hAB.trans hBC) p := by
  refine SetLike.ext fun σ ↦ ?_
  simp only [mem_restrictCompleteTypeOver_iff]
  have hcomp :
      ((L.lhomWithConstantsMap (Set.inclusion hBC)).addConstants (Fin n)).comp
        ((L.lhomWithConstantsMap (Set.inclusion hAB)).addConstants (Fin n)) =
      (L.lhomWithConstantsMap (Set.inclusion (hAB.trans hBC))).addConstants (Fin n) := by
    ext k s
    · rcases s with (f | a) | j
      · rfl
      · rcases k with _ | k
        · rfl
        · exact a.elim
      · rcases k with _ | k
        · rfl
        · exact j.elim
    · rcases s with (r | r) | r
      · rfl
      · exact r.elim
      · exact r.elim
  rw [← onSentence_comp, hcomp]

/-- The parameter-restriction map $S_n(B) \to S_n(A)$ for $A \subseteq B$ is continuous for the
Stone topologies. -/
theorem continuous_restrictCompleteTypeOver {M : Type w} [L.Structure M] {A B : Set M}
    (hAB : A ⊆ B) {n : ℕ} :
    Continuous (restrictCompleteTypeOver (L := L) (M := M) (n := n) hAB) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨σ, rfl⟩
  have hpre :
      restrictCompleteTypeOver (L := L) (M := M) (n := n) hAB ⁻¹'
          (L[[A]].completeTheory M).typesWith σ =
        (L[[B]].completeTheory M).typesWith
          (((L.lhomWithConstantsMap (Set.inclusion hAB)).addConstants (Fin n)).onSentence σ) := by
    ext p
    simp [Theory.CompleteType.mem_typesWith_iff, mem_restrictCompleteTypeOver_iff]
  rw [hpre]
  exact _root_.CompleteType.isOpen_typesWith _

private lemma realize_foldr_inf_iff {L' : Language.{u, v}} {M' : Type*} [L'.Structure M']
    (l : List L'.Sentence) :
    M' ⊨ l.foldr (· ⊓ ·) ⊤ ↔ ∀ σ ∈ l, M' ⊨ σ := by
  induction l with
  | nil =>
    simp [Sentence.Realize]
  | cons σ l ih =>
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    rw [← ih]
    exact BoundedFormula.realize_inf

private lemma realize_finSentenceToBounded_iff_models {L' : Language.{u, v}} {n : ℕ}
    (N : Type*) [S : L'[[Fin n]].Structure N] (σ : L'[[Fin n]].Sentence) :
    (let _ : L'.Structure N := (L'.lhomWithConstants (Fin n)).reduct N
     (finSentenceToBounded σ).Realize Empty.elim (fun i : Fin n ↦ (L'.con i : N))) ↔
      N ⊨ σ := by
  let _ : L'.Structure N := (L'.lhomWithConstants (Fin n)).reduct N
  let cN : Fin n → N := fun i ↦ (L'.con i : N)
  have h := realize_finSentenceToBounded (L := L') (M := N) σ cN
  dsimp only at h
  have hstruct : @withConstantsStructure L' N ((L'.lhomWithConstants (Fin n)).reduct N)
      (Fin n) (constantsOn.structure cN) = S := @withConstantsStructure_reduct_eq L' (Fin n) N S
  exact h.trans (by rw [hstruct])

/-- The parameter-restriction map $S_n(B) \to S_n(A)$ for $A \subseteq B$ is surjective on every
nonempty $L$-structure $M$. -/
theorem surjective_restrictCompleteTypeOver {M : Type w} [L.Structure M] [Nonempty M]
    {A B : Set M} (hAB : A ⊆ B) {n : ℕ} :
    Function.Surjective (restrictCompleteTypeOver (L := L) (M := M) (n := n) hAB) := by
  intro q
  let ψ : (L[[A]])[[Fin n]] →ᴸ (L[[B]])[[Fin n]] :=
    (L.lhomWithConstantsMap (Set.inclusion hAB)).addConstants (Fin n)
  let TB : ((L[[B]])[[Fin n]]).Theory :=
    (L[[B]].lhomWithConstants (Fin n)).onTheory (L[[B]].completeTheory M)
  let S : ((L[[B]])[[Fin n]]).Theory := TB ∪ ψ.onTheory q.toTheory
  have hS_sat : S.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro F hFS
    classical
    let Fq : Finset ((L[[A]])[[Fin n]].Sentence) :=
      F.biUnion fun τ ↦
        if h : ∃ σ ∈ q.toTheory, ψ.onSentence σ = τ then {h.choose} else ∅
    have hFq_sub : ∀ σ ∈ Fq, σ ∈ q.toTheory := by
      intro σ hσ
      rw [Finset.mem_biUnion] at hσ
      rcases hσ with ⟨τ, _, hτ⟩
      split_ifs at hτ with hex
      · rw [Finset.mem_singleton] at hτ
        exact hτ ▸ hex.choose_spec.1
      · exact False.elim (Finset.notMem_empty _ hτ)
    let conj : (L[[A]])[[Fin n]].Sentence := Fq.toList.foldr (· ⊓ ·) ⊤
    let conjBF : L[[A]].BoundedFormula Empty n := finSentenceToBounded conj
    have hconj_mem : conj ∈ q.toTheory := by
      rcases q.isMaximal.2 conj with h | h
      · exact h
      · exfalso
        obtain ⟨N⟩ := q.isMaximal.1
        have h1 : N ⊨ conj := by
          rw [realize_foldr_inf_iff]
          intro σ hσ
          exact Theory.realize_sentence_of_mem q.toTheory (hFq_sub σ (Finset.mem_toList.mp hσ))
        have h2 : N ⊨ ∼conj := Theory.realize_sentence_of_mem q.toTheory h
        exact Formula.realize_not.mp h2 h1
    have hconj_exs : M ⊨ conjBF.exs := by
      by_contra hnot
      have hnot_mem : ∼conjBF.exs ∈ L[[A]].completeTheory M :=
        mem_completeTheory.mpr (Formula.realize_not.mpr hnot)
      obtain ⟨N⟩ := q.isMaximal.1
      let _ : L[[A]].Structure N := (L[[A]].lhomWithConstants (Fin n)).reduct N
      have hN_T : N ⊨ L[[A]].completeTheory M := by
        rw [Theory.model_iff]
        intro σ hσ
        have h1 : N ⊨ (L[[A]].lhomWithConstants (Fin n)).onSentence σ :=
          Theory.realize_sentence_of_mem q.toTheory (q.subset ⟨σ, hσ, rfl⟩)
        exact (LHom.realize_onSentence N (L[[A]].lhomWithConstants (Fin n)) σ).mp h1
      have hN_not : ¬ N ⊨ conjBF.exs :=
        Formula.realize_not.mp (Theory.realize_sentence_of_mem _ hnot_mem)
      have hN_conj : N ⊨ conj := Theory.realize_sentence_of_mem q.toTheory hconj_mem
      have hN_bf : conjBF.Realize Empty.elim (fun i : Fin n ↦ (L[[A]].con i : N)) :=
        (realize_finSentenceToBounded_iff_models (L' := L[[A]]) N conj).mpr hN_conj
      apply hN_not
      rw [Sentence.Realize, Subsingleton.elim (default : Empty → N) Empty.elim,
        BoundedFormula.realize_exs]
      exact ⟨fun i ↦ (L[[A]].con i : N), hN_bf⟩
    rw [Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
      BoundedFormula.realize_exs] at hconj_exs
    obtain ⟨a, ha⟩ := hconj_exs
    let _ : (constantsOn (Fin n)).Structure M := constantsOn.structure a
    have hM_conj : M ⊨ conj :=
      (realize_finSentenceToBounded (L := L[[A]]) (M := M) conj a).mp ha
    have hM_F : M ⊨ (F : ((L[[B]])[[Fin n]]).Theory) := by
      rw [Theory.model_iff]
      intro τ hτ
      rcases hFS hτ with hTB | hq
      · rcases hTB with ⟨σ, hσ, rfl⟩
        exact (LHom.realize_onSentence M (L[[B]].lhomWithConstants (Fin n)) σ).mpr
          (mem_completeTheory.mp hσ)
      · rcases hq with ⟨σ₀, hσ₀, rfl⟩
        have hex : ∃ σ ∈ q.toTheory, ψ.onSentence σ = ψ.onSentence σ₀ := ⟨σ₀, hσ₀, rfl⟩
        have hmem_Fq : hex.choose ∈ Fq := by
          rw [Finset.mem_biUnion]
          refine ⟨ψ.onSentence σ₀, hτ, ?_⟩
          split_ifs
          exact Finset.mem_singleton_self _
        have hM_choose : M ⊨ hex.choose :=
          (realize_foldr_inf_iff Fq.toList).mp hM_conj hex.choose (Finset.mem_toList.mpr hmem_Fq)
        rw [← hex.choose_spec.2]
        have _ : ψ.IsExpansionOn M := LHom.sumMap_isExpansionOn _ _ M
        exact (LHom.realize_onSentence M ψ hex.choose).mpr hM_choose
    exact Theory.Model.isSatisfiable M
  obtain ⟨N⟩ := hS_sat
  let P : ((L[[B]])[[Fin n]]).Theory := ((L[[B]])[[Fin n]]).completeTheory N
  have hSP : S ⊆ P := fun σ hσ ↦
    mem_completeTheory.mpr (Theory.realize_sentence_of_mem S hσ)
  have hPmax : P.IsMaximal := completeTheory.isMaximal ((L[[B]])[[Fin n]]) N
  refine ⟨⟨P, (Set.subset_union_left.trans hSP), hPmax⟩, ?_⟩
  refine SetLike.ext fun σ ↦ ?_
  constructor
  · intro hσ
    by_contra hnot
    have hnot_mem : ∼σ ∈ q := by
      rcases q.isMaximal.2 σ with h | h
      · exact False.elim (hnot h)
      · exact h
    have h1 : ψ.onSentence σ ∈ P := hσ
    have h2 : ∼(ψ.onSentence σ) ∈ P := by
      have : ψ.onSentence (∼σ) ∈ P := hSP (Or.inr ⟨∼σ, hnot_mem, rfl⟩)
      rwa [onSentence_not] at this
    exact Formula.realize_not.mp (mem_completeTheory.mp h2) (mem_completeTheory.mp h1)
  · intro hσ
    exact hSP (Or.inr ⟨σ, hσ, rfl⟩)

end TypeSpaces

/-! ### 2. Stone-Space Topology and Lindenbaum–Stone Duality -/

section StoneTopology

variable {L : Language.{u, v}}

/-- The Stone space `CompleteTypeSpace T α` is compact. -/
theorem isCompact_univ_completeTypeSpace (T : L.Theory) (α : Type w) :
    IsCompact (Set.univ : Set (CompleteTypeSpace T α)) :=
  (Theory.CompleteType.instCompactSpace (T := T) (α := α)).isCompact_univ

/-- The Stone space `CompleteTypeSpace T α` is Hausdorff ($T_2$). -/
theorem t2Space_completeTypeSpace (T : L.Theory) (α : Type w) :
    T2Space (CompleteTypeSpace T α) :=
  inferInstance

/-- The Stone space `CompleteTypeSpace T α` is totally disconnected. -/
theorem totallyDisconnectedSpace_completeTypeSpace (T : L.Theory) (α : Type w) :
    TotallyDisconnectedSpace (CompleteTypeSpace T α) :=
  inferInstance

/-- The Stone space `CompleteTypeSpace T α` is a Baire space. -/
theorem baireSpace_completeTypeSpace (T : L.Theory) (α : Type w) :
    BaireSpace (CompleteTypeSpace T α) :=
  Theory.CompleteType.instBaireSpace

/-- A subset of `CompleteTypeSpace T α` is clopen iff it is a basic cylinder `T.typesWith σ` for
some sentence `σ : L[[α]].Sentence`. -/
theorem isClopen_iff_exists_sentence_completeTypeSpace {T : L.Theory} {α : Type w}
    {U : Set (CompleteTypeSpace T α)} :
    IsClopen U ↔ ∃ σ : L[[α]].Sentence, U = T.typesWith σ :=
  Theory.CompleteType.isClopen_iff_exists_sentence

/-- A subset of `CompleteTypeSpace T α` is clopen iff it is of the form
`T.typesWith (Formula.equivSentence φ)` for some formula `φ : L.Formula α`. -/
theorem isClopen_iff_exists_formula_completeTypeSpace {T : L.Theory} {α : Type w}
    {U : Set (CompleteTypeSpace T α)} :
    IsClopen U ↔ ∃ φ : L.Formula α, U = T.typesWith (Formula.equivSentence φ) :=
  Theory.CompleteType.isClopen_iff_exists_formula

/-- The singleton `{p}` of an isolated complete type `p : CompleteTypeSpace T α` is clopen in
`CompleteTypeSpace T α`. -/
theorem isClopen_singleton_of_isIsolatedType {T : L.Theory} {α : Type w}
    {p : CompleteTypeSpace T α} (hp : IsIsolatedType p) :
    IsClopen ({p} : Set (CompleteTypeSpace T α)) :=
  ⟨isClosed_singleton, isIsolatedType_iff_isOpen_singleton.mp hp⟩

private lemma exists_sentence_mem_not_mem_of_ne {T : L.Theory} {α : Type w}
    {p q : CompleteTypeSpace T α} (hne : p ≠ q) :
    ∃ σ : L[[α]].Sentence, σ ∈ p ∧ σ ∉ q := by
  by_contra hall
  push Not at hall
  apply hne
  refine SetLike.ext fun σ ↦ ⟨hall σ, fun hqσ ↦ ?_⟩
  by_contra hpσ
  exact (q.not_mem_iff σ).mp (hall (∼σ) ((p.not_mem_iff σ).mpr hpσ)) hqσ

/-- An element `U : Clopens (CompleteTypeSpace T α)` is an atom iff `U` is a singleton `{p}` for
an isolated complete type `p`. -/
theorem isAtom_clopens_iff {T : L.Theory} {α : Type w}
    {U : Clopens (CompleteTypeSpace T α)} :
    IsAtom U ↔
      ∃ p : CompleteTypeSpace T α, IsIsolatedType p ∧
        (U : Set (CompleteTypeSpace T α)) = {p} := by
  rw [SetLike.isAtom_iff]
  constructor
  · rintro ⟨hne, hmin⟩
    have hUne : (U : Set (CompleteTypeSpace T α)).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun hU ↦ hne (Clopens.ext hU)
    obtain ⟨p, hpU⟩ := hUne
    have hUeq : (U : Set (CompleteTypeSpace T α)) = {p} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨hpU, fun q hqU ↦ ?_⟩
      by_contra hqp
      obtain ⟨σ, hqσ, hpσ⟩ := exists_sentence_mem_not_mem_of_ne hqp
      let V : Clopens (CompleteTypeSpace T α) :=
        U ⊓ ⟨T.typesWith σ, _root_.CompleteType.isClopen_typesWith σ⟩
      have hVle : V ≤ U := inf_le_left
      have hpV : p ∉ V := fun hpV ↦ hpσ ((Theory.CompleteType.mem_typesWith_iff σ p).mp hpV.2)
      have hqV : q ∈ V := ⟨hqU, (Theory.CompleteType.mem_typesWith_iff σ q).mpr hqσ⟩
      have hVbot := hmin V p hVle hpV hpU
      have hqbot : q ∈ (⊥ : Clopens (CompleteTypeSpace T α)) := hVbot ▸ hqV
      change q ∈ ((⊥ : Clopens (CompleteTypeSpace T α)) : Set (CompleteTypeSpace T α)) at hqbot
      rw [Clopens.coe_bot] at hqbot
      exact hqbot
    exact ⟨p, isIsolatedType_iff_isOpen_singleton.mpr (hUeq ▸ U.isClopen.isOpen), hUeq⟩
  · rintro ⟨p, _, hUeq⟩
    refine ⟨fun hbot ↦ ?_, fun V q hVU hqV hqU ↦ ?_⟩
    · have hp : p ∈ (⊥ : Clopens (CompleteTypeSpace T α)) := by
        have hpU : p ∈ U := show p ∈ (U : Set (CompleteTypeSpace T α)) from hUeq ▸ rfl
        exact hbot ▸ hpU
      change p ∈ ((⊥ : Clopens (CompleteTypeSpace T α)) : Set (CompleteTypeSpace T α)) at hp
      rw [Clopens.coe_bot] at hp
      exact hp
    · have hqp : q = p := Set.mem_singleton_iff.mp (hUeq ▸ hqU)
      refine Clopens.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hxV ↦ ?_)
      have hxU : x ∈ (U : Set (CompleteTypeSpace T α)) := hVU hxV
      have hxp : x = p := Set.mem_singleton_iff.mp (hUeq ▸ hxU)
      exact hqV (hqp ▸ hxp ▸ hxV)

/-- An element `a : T.Lindenbaum α` is an atom iff its Stone-dual clopen set
`Theory.Lindenbaum.clopensOrderIso T α a` is a singleton `{p}` for an isolated complete type
`p`. -/
theorem isAtom_lindenbaum_iff {T : L.Theory} {α : Type w} {a : T.Lindenbaum α} :
    IsAtom a ↔
      ∃ p : CompleteTypeSpace T α, IsIsolatedType p ∧
        (Theory.Lindenbaum.clopensOrderIso T α a : Set (CompleteTypeSpace T α)) = {p} := by
  rw [← (Theory.Lindenbaum.clopensOrderIso T α).isAtom_iff]
  exact isAtom_clopens_iff

/-- A formula class `Theory.BoundedLindenbaum.mk (T := T) φ` is an atom of `T.Lindenbaum α` iff
`T.typesWith (Formula.equivSentence φ)` is a singleton `{p}`. -/
theorem isAtom_lindenbaum_mk_iff {T : L.Theory} {α : Type w} {φ : L.Formula α} :
    IsAtom (Theory.BoundedLindenbaum.mk (T := T) φ) ↔
      ∃ p : CompleteTypeSpace T α, T.typesWith (Formula.equivSentence φ) = {p} := by
  rw [isAtom_lindenbaum_iff, Theory.Lindenbaum.coe_clopensOrderIso_mk]
  exact ⟨fun ⟨p, _, h⟩ ↦ ⟨p, h⟩,
    fun ⟨p, h⟩ ↦ ⟨p, isIsolatedType_iff.mpr ⟨Formula.equivSentence φ, h⟩, h⟩⟩

/-- A complete type `p : CompleteTypeSpace T α` is isolated iff `{p}` is the Stone-dual clopen
set of an atom in `T.Lindenbaum α`. -/
theorem isIsolatedType_iff_exists_isAtom_lindenbaum {T : L.Theory} {α : Type w}
    {p : CompleteTypeSpace T α} :
    IsIsolatedType p ↔
      ∃ a : T.Lindenbaum α, IsAtom a ∧
        (Theory.Lindenbaum.clopensOrderIso T α a : Set (CompleteTypeSpace T α)) = {p} := by
  constructor
  · intro hp
    obtain ⟨σ, hσ⟩ := isIsolatedType_iff.mp hp
    let φ : L.Formula α := Formula.equivSentence.symm σ
    have htypes : T.typesWith (Formula.equivSentence φ) = {p} := by
      simpa [φ] using hσ
    refine ⟨Theory.BoundedLindenbaum.mk φ, isAtom_lindenbaum_mk_iff.mpr ⟨p, htypes⟩, ?_⟩
    rw [Theory.Lindenbaum.coe_clopensOrderIso_mk]
    exact htypes
  · rintro ⟨_, ha, h⟩
    obtain ⟨q, hq, h'⟩ := isAtom_lindenbaum_iff.mp ha
    obtain rfl : p = q := Set.singleton_eq_singleton_iff.mp (h.symm.trans h')
    exact hq

/-- The Lindenbaum–Tarski Boolean algebra `T.Lindenbaum α` is atomic iff isolated types are dense
in `CompleteTypeSpace T α`. -/
theorem isAtomic_lindenbaum_iff_dense_isIsolatedType (T : L.Theory) (α : Type w) :
    IsAtomic (T.Lindenbaum α) ↔ Dense {p : CompleteTypeSpace T α | IsIsolatedType p} := by
  rw [(Theory.Lindenbaum.clopensOrderIso T α).isAtomic_iff]
  constructor
  · intro ⟨hAt⟩
    refine dense_iff_inter_open.mpr fun W hWo ⟨q, hqW⟩ ↦ ?_
    have hbas := _root_.CompleteType.isTopologicalBasis_range_typesWith (T := T) (α := α)
    obtain ⟨_, ⟨σ, rfl⟩, hqσ, hsub⟩ := hbas.exists_subset_of_mem_open hqW hWo
    let U : Clopens (CompleteTypeSpace T α) :=
      ⟨T.typesWith σ, _root_.CompleteType.isClopen_typesWith σ⟩
    have hUbot : U ≠ ⊥ := fun hbot ↦ by
      have hq : q ∈ (⊥ : Clopens (CompleteTypeSpace T α)) :=
        hbot ▸ (show q ∈ U from hqσ)
      change q ∈ ((⊥ : Clopens (CompleteTypeSpace T α)) : Set (CompleteTypeSpace T α)) at hq
      rw [Clopens.coe_bot] at hq
      exact hq
    obtain ⟨V, hV_atom, hVU⟩ := (hAt U).resolve_left hUbot
    obtain ⟨p, hp_iso, hVeq⟩ := isAtom_clopens_iff.mp hV_atom
    have hpV : p ∈ (V : Set (CompleteTypeSpace T α)) :=
      show p ∈ (V : Set (CompleteTypeSpace T α)) from hVeq ▸ Set.mem_singleton p
    have hpU : p ∈ (U : Set (CompleteTypeSpace T α)) := hVU hpV
    exact ⟨p, hsub hpU, hp_iso⟩
  · intro hd
    refine ⟨fun U ↦ ?_⟩
    by_cases hUbot : U = ⊥
    · exact Or.inl hUbot
    · refine Or.inr ?_
      have hUne : (U : Set (CompleteTypeSpace T α)).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr fun hU ↦ hUbot (Clopens.ext hU)
      obtain ⟨p, hpU, hp_iso⟩ := hd.inter_open_nonempty U U.isClopen.isOpen hUne
      let V : Clopens (CompleteTypeSpace T α) :=
        ⟨{p}, isClopen_singleton_of_isIsolatedType hp_iso⟩
      refine ⟨V, isAtom_clopens_iff.mpr ⟨p, hp_iso, rfl⟩, fun x hx ↦ ?_⟩
      exact (Set.mem_singleton_iff.mp hx) ▸ hpU

/-- Finiteness of the formula Lindenbaum–Tarski algebra `T.Lindenbaum α` is equivalent to
finiteness of the Stone space `CompleteTypeSpace T α`. -/
theorem finite_lindenbaum_iff_finite_completeTypeSpace (T : L.Theory) (α : Type w) :
    Finite (T.Lindenbaum α) ↔ Finite (CompleteTypeSpace T α) := by
  constructor
  · intro hfin
    have hcl : Finite (Clopens (CompleteTypeSpace T α)) :=
      Finite.of_equiv _ (Theory.Lindenbaum.clopensOrderIso T α).toEquiv
    have hinj : Function.Injective (fun p : CompleteTypeSpace T α ↦
        {U : Clopens (CompleteTypeSpace T α) | p ∈ U}) := by
      intro p q hpq
      by_contra hne
      rw [SetLike.ext_iff] at hne
      push Not at hne
      obtain ⟨σ, hσ⟩ := hne
      let φ : L.Formula α := Formula.equivSentence.symm σ
      let U : Clopens (CompleteTypeSpace T α) :=
        Theory.Lindenbaum.clopensOrderIso T α (Theory.BoundedLindenbaum.mk φ)
      have hmem : p ∈ U ↔ q ∈ U := Set.ext_iff.mp hpq U
      rw [Theory.Lindenbaum.mem_clopensOrderIso_mk,
        Theory.Lindenbaum.mem_clopensOrderIso_mk,
        Formula.equivSentence.apply_symm_apply] at hmem
      exact hσ.elim (fun ⟨hp, hq⟩ ↦ hq (hmem.mp hp)) (fun ⟨hp, hq⟩ ↦ hp (hmem.mpr hq))
    exact Finite.of_injective _ hinj
  · intro hfin
    have hset : Finite (Set (CompleteTypeSpace T α)) := inferInstance
    have hcl : Finite (Clopens (CompleteTypeSpace T α)) :=
      Finite.of_injective
        (fun U : Clopens (CompleteTypeSpace T α) ↦ (U : Set (CompleteTypeSpace T α)))
        (fun _ _ h ↦ Clopens.ext h)
    exact Finite.of_equiv _ (Theory.Lindenbaum.clopensOrderIso T α).symm.toEquiv

end StoneTopology

/-! ### 3. Isolated Type Realization over Parameter Sets -/

section IsolatedOverParameters

variable {L : Language.{u, v}}

/-- Every isolated complete $n$-type over a parameter set $A \subseteq M$ is realized in $M$
itself. -/
theorem IsIsolatedType.exists_realization_over {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set M) {n : ℕ} {p : CompleteTypeSpaceOver L M A n} (hp : IsIsolatedType p) :
    ∃ b : Fin n → M, typeOfOver L M A b = p :=
  hp.exists_realization (completeTheory.isComplete (L[[A]]) M) M

/-- Every isolated complete $n$-type over a parameter set $A \subseteq M$ is realized in every
nonempty model of `L[[A]].completeTheory M`. -/
theorem IsIsolatedType.exists_realization_over_model {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set M) {n : ℕ} {p : CompleteTypeSpaceOver L M A n} (hp : IsIsolatedType p)
    (N : Type w') [L[[A]].Structure N] [Nonempty N] [N ⊨ L[[A]].completeTheory M] :
    ∃ b : Fin n → N, (L[[A]].completeTheory M).typeOf b = p :=
  hp.exists_realization (completeTheory.isComplete (L[[A]]) M) N

end IsolatedOverParameters

/-! ### 4. Oligomorphy and the Engeler–Ryll-Nardzewski–Svenonius Theorem -/

section RyllNardzewski

variable {L : Language.{u, v}}

/-- The $\mathrm{Aut}_L(M)$-orbit equivalence relation on $n$-tuples `Fin n → M`. -/
def tupleAutOrbitSetoid (L : Language.{u, v}) (M : Type w) [L.Structure M] (n : ℕ) :
    Setoid (Fin n → M) where
  r a b := ∃ σ : M ≃[L] M, σ ∘ a = b
  iseqv :=
    ⟨fun _ ↦ ⟨Language.Equiv.refl L M, rfl⟩,
     fun ⟨σ, h⟩ ↦ ⟨σ.symm, funext fun i ↦ by
       rw [Function.comp_apply, ← h, Function.comp_apply]; exact σ.symm_apply_apply _⟩,
     fun ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ ↦ ⟨σ₂.comp σ₁, funext fun i ↦ by
       simp only [Function.comp_apply, Language.Equiv.comp_apply, ← h₂, ← h₁]⟩⟩

/-- Definitional unfolding of the relation of `tupleAutOrbitSetoid`. -/
theorem tupleAutOrbitSetoid_def (L : Language.{u, v}) (M : Type w) [L.Structure M] (n : ℕ)
    (a b : Fin n → M) :
    (tupleAutOrbitSetoid L M n).r a b = (∃ σ : M ≃[L] M, σ ∘ a = b) :=
  propext Iff.rfl

/-- Characterization of the orbit relation in `tupleAutOrbitSetoid`. -/
theorem tupleAutOrbitSetoid_rel_iff {M : Type w} [L.Structure M] {n : ℕ} {a b : Fin n → M} :
    (tupleAutOrbitSetoid L M n).r a b ↔ ∃ σ : M ≃[L] M, σ ∘ a = b :=
  Iff.rfl

/-- An $L$-structure $M$ is oligomorphic if $\mathrm{Aut}_L(M)$ has finitely many orbits on
$n$-tuples `Fin n → M` for every $n \in \mathbb{N}$. -/
def IsOligomorphic (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ n : ℕ, Finite (Quotient (tupleAutOrbitSetoid L M n))

/-- Definitional unfolding of `IsOligomorphic`. -/
theorem isOligomorphic_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsOligomorphic L M = (∀ n : ℕ, Finite (Quotient (tupleAutOrbitSetoid L M n))) :=
  propext Iff.rfl

/-- Characterization of `IsOligomorphic`. -/
theorem isOligomorphic_iff {M : Type w} [L.Structure M] :
    IsOligomorphic L M ↔ ∀ n : ℕ, Finite (Quotient (tupleAutOrbitSetoid L M n)) :=
  Iff.rfl

private def tupleAutOrbitEquiv {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) (n : ℕ) :
    Quotient (tupleAutOrbitSetoid L M n) ≃ Quotient (tupleAutOrbitSetoid L N n) where
  toFun := Quotient.map' (fun a ↦ e ∘ a) fun _ _ ⟨σ, h⟩ ↦ ⟨(e.comp σ).comp e.symm, funext fun i ↦ by
    simpa [Language.Equiv.comp_apply] using congrArg e (congrFun h i)⟩
  invFun := Quotient.map' (fun b ↦ e.symm ∘ b) fun _ _ ⟨σ, h⟩ ↦ ⟨(e.symm.comp σ).comp e,
    funext fun i ↦ by simpa [Language.Equiv.comp_apply] using congrArg e.symm (congrFun h i)⟩
  left_inv := Quotient.ind fun _ ↦ congrArg (Quotient.mk _) (funext fun _ ↦ e.symm_apply_apply _)
  right_inv := Quotient.ind fun _ ↦ congrArg (Quotient.mk _) (funext fun _ ↦ e.apply_symm_apply _)

/-- Oligomorphy is invariant under $L$-isomorphisms. -/
theorem isOligomorphic_iff_of_equiv {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) : IsOligomorphic L M ↔ IsOligomorphic L N :=
  ⟨fun h n ↦ @Finite.of_equiv _ _ (h n) (tupleAutOrbitEquiv e n),
   fun h n ↦ @Finite.of_equiv _ _ (h n) (tupleAutOrbitEquiv e n).symm⟩

private lemma elementarilyEquivalent_of_isComplete {T : L.Theory} (hT : T.IsComplete)
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
    [M ⊨ T] [N ⊨ T] : M ≅[L] N :=
  elementarilyEquivalent_iff.mpr fun φ ↦ (hT.2 φ).elim
    (fun hφ ↦ ⟨fun _ ↦ hφ.realize_sentence N, fun _ ↦ hφ.realize_sentence M⟩)
    (fun hφ ↦ ⟨fun h ↦ False.elim (Formula.realize_not.mp (hφ.realize_sentence M) h),
      fun h ↦ False.elim (Formula.realize_not.mp (hφ.realize_sentence N) h)⟩)

private lemma typeOf_comp_equiv {T : L.Theory} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T]
    (e : M ≃[L] N) {n : ℕ} (a : Fin n → M) : T.typeOf (e ∘ a) = T.typeOf a := SetLike.ext fun σ ↦ by
  rw [← mem_boundedToFinSentence_finSentenceToBounded_iff (T.typeOf (e ∘ a)),
    ← mem_boundedToFinSentence_finSentenceToBounded_iff (T.typeOf a),
    mem_typeOf_boundedToFinSentence, mem_typeOf_boundedToFinSentence]
  have h := StrongHomClass.realize_boundedFormula e (finSentenceToBounded σ)
    (v := Empty.elim) (xs := a)
  rwa [Subsingleton.elim (e ∘ Empty.elim) Empty.elim] at h

private lemma finite_completeTypeSpace_of_finite_range_typeOf {T : L.Theory} (hT : T.IsComplete)
    (M : Type w') [L.Structure M] [Nonempty M] [M ⊨ T] {n : ℕ}
    (hfin : (Set.range (fun a : Fin n → M ↦ T.typeOf a)).Finite) :
    Finite (CompleteTypeSpace T (Fin n)) := by
  have hdense : Dense (Set.range (fun a : Fin n → M ↦ T.typeOf a)) :=
    dense_iff_inter_open.mpr fun U hU ⟨p, hpU⟩ ↦ by
      obtain ⟨_, ⟨φ, rfl⟩, hpV, hVU⟩ := (_root_.CompleteType.isTopologicalBasis_range_typesWith
        (T := T) (α := Fin n)).exists_subset_of_mem_open hpU hU
      let ψ := finSentenceToBounded φ
      have hsat : (insert ψ.exs T).IsSatisfiable := (typesWith_boundedToFinSentence_nonempty_iff
        ψ).mp ((typesWith_boundedToFinSentence_finSentenceToBounded φ).symm ▸ ⟨p, hpV⟩)
      have hMex : M ⊨ ψ.exs := (hT.2 ψ.exs).elim (fun h ↦ h.realize_sentence M) fun hnot ↦ by
        obtain ⟨P⟩ := hsat; have hP := Theory.model_insert_iff.mp P.is_model
        have _ : P ⊨ T := hP.2
        exact False.elim (Formula.realize_not.mp (hnot.realize_sentence P) hP.1)
      rw [Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
        BoundedFormula.realize_exs] at hMex
      obtain ⟨a, ha⟩ := hMex
      have hmem : φ ∈ T.typeOf a := (mem_boundedToFinSentence_finSentenceToBounded_iff
        _ φ).mp ((mem_typeOf_boundedToFinSentence ψ a).mpr ha)
      exact ⟨T.typeOf a, hVU hmem, a, rfl⟩
  exact Set.finite_univ_iff.mp ((hfin.isClosed.closure_eq.symm.trans hdense.closure_eq) ▸ hfin)

private noncomputable def bfTupleChain {M : Type w'} [L.Structure M]
    (hM : IsAtomicModel L M) (enumM : ℕ → M) {n : ℕ} (a b : Fin n → M)
    (hab : ∀ φ : L.BoundedFormula Empty n, φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b) :
    ∀ k : ℕ, {p : (Fin (n + k) → M) × (Fin (n + k) → M) //
      ∀ φ : L.BoundedFormula Empty (n + k), φ.Realize Empty.elim p.1 ↔ φ.Realize Empty.elim p.2}
  | 0 => ⟨(a, b), hab⟩
  | k + 1 =>
    let prev := bfTupleChain hM enumM a b hab k
    let hrefl : M ≅[L] M := elementarilyEquivalent_iff.mpr fun _ ↦ Iff.rfl
    if k % 2 = 0 then
      let h := hM.exists_snoc_realize_iff hrefl prev.2 (enumM (k / 2))
      ⟨(Fin.snoc prev.1.1 (enumM (k / 2)), Fin.snoc prev.1.2 h.choose), h.choose_spec⟩
    else
      let h := hM.exists_snoc_realize_iff hrefl (fun φ ↦ (prev.2 φ).symm) (enumM (k / 2))
      ⟨(Fin.snoc prev.1.1 h.choose, Fin.snoc prev.1.2 (enumM (k / 2))),
        fun φ ↦ (h.choose_spec φ).symm⟩

private lemma bfTupleChain_castLE {M : Type w'} [L.Structure M]
    (hM : IsAtomicModel L M) (enumM : ℕ → M) {n : ℕ} (a b : Fin n → M)
    (hab : ∀ φ : L.BoundedFormula Empty n, φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b)
    {j : ℕ} : ∀ {k : ℕ} (h : j ≤ k),
      ((bfTupleChain hM enumM a b hab k).1.1 ∘ Fin.castLE (Nat.add_le_add_left h n) =
        (bfTupleChain hM enumM a b hab j).1.1) ∧
      ((bfTupleChain hM enumM a b hab k).1.2 ∘ Fin.castLE (Nat.add_le_add_left h n) =
        (bfTupleChain hM enumM a b hab j).1.2)
  | 0, h => by obtain rfl : j = 0 := Nat.eq_zero_of_le_zero h; exact ⟨rfl, rfl⟩
  | k + 1, h => by
    rcases Nat.of_le_succ h with hle | rfl
    · obtain ⟨ih1, ih2⟩ := bfTupleChain_castLE hM enumM a b hab hle
      refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
      · change (bfTupleChain hM enumM a b hab (k + 1)).1.1
          (Fin.castLE (Nat.add_le_add_left hle n) i).castSucc = _
        dsimp only [bfTupleChain]; split_ifs <;>
          simp only [Fin.snoc_castSucc] <;> exact congrFun ih1 i
      · change (bfTupleChain hM enumM a b hab (k + 1)).1.2
          (Fin.castLE (Nat.add_le_add_left hle n) i).castSucc = _
        dsimp only [bfTupleChain]; split_ifs <;>
          simp only [Fin.snoc_castSucc] <;> exact congrFun ih2 i
    · exact ⟨rfl, rfl⟩

private lemma exists_equiv_comp_eq_of_isAtomicModel {M : Type w'} [L.Structure M]
    [Countable M] [Nonempty M] (hM : IsAtomicModel L M) {n : ℕ} {a b : Fin n → M}
    (hab : ∀ φ : L.BoundedFormula Empty n, φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b) :
    ∃ σ : M ≃[L] M, σ ∘ a = b := by
  obtain ⟨enumM, henumM⟩ := exists_surjective_nat M
  let ch := bfTupleChain hM enumM a b hab
  let seqA : ℕ → M := fun i ↦ (ch (i + 1)).1.1 ⟨i, by omega⟩
  let seqB : ℕ → M := fun i ↦ (ch (i + 1)).1.2 ⟨i, by omega⟩
  have hcoord : ∀ (P : ∀ k, Fin (n + k) → M),
      (∀ {j k} (h : j ≤ k), P k ∘ Fin.castLE (Nat.add_le_add_left h n) = P j) →
      ∀ {k} (i : Fin (n + k)), P k i = P (i.1 + 1) ⟨i.1, by omega⟩ := fun P hcoh k i ↦ by
    by_cases hle : i.1 + 1 ≤ k
    · exact (congrArg (P k) (Fin.ext rfl : i = Fin.castLE (Nat.add_le_add_left hle n)
        ⟨i.1, by omega⟩)).trans (congrFun (hcoh hle) ⟨i.1, by omega⟩)
    · exact (congrFun (hcoh (by omega)) i).symm.trans (congrArg (P (i.1 + 1)) (Fin.ext rfl))
  have hatA : ∀ {k} (i : Fin (n + k)), (ch k).1.1 i = seqA i.1 :=
    hcoord (fun k ↦ (ch k).1.1) fun h ↦ (bfTupleChain_castLE hM enumM a b hab h).1
  have hatB : ∀ {k} (i : Fin (n + k)), (ch k).1.2 i = seqB i.1 :=
    hcoord (fun k ↦ (ch k).1.2) fun h ↦ (bfTupleChain_castLE hM enumM a b hab h).2
  have hsurjA : Function.Surjective seqA := fun x ↦ by
    obtain ⟨j, rfl⟩ := henumM x; let i : Fin (n + (2 * j + 1)) := Fin.last (n + 2 * j)
    have h1 : (2 * j) % 2 = 0 ∧ (2 * j) / 2 = j := by omega
    exact ⟨i.1, (hatA i).symm.trans (by simp [ch, bfTupleChain, h1.1, h1.2, i])⟩
  have hsurjB : Function.Surjective seqB := fun y ↦ by
    obtain ⟨j, rfl⟩ := henumM y; let i : Fin (n + (2 * j + 2)) := Fin.last (n + (2 * j + 1))
    have hdiv : (2 * j + 1) / 2 = j := by omega
    exact ⟨i.1, (hatB i).symm.trans (by simp [ch, bfTupleChain, hdiv, i])⟩
  have heq_iff : ∀ i j, seqA i = seqA j ↔ seqB i = seqB j := fun i j ↦ by
    let ii : Fin (n + (max i j + 1)) := ⟨i, by omega⟩
    let ij : Fin (n + (max i j + 1)) := ⟨j, by omega⟩
    simpa [hatA, hatB, ii, ij] using
      (ch (max i j + 1)).2 ((Term.var (Sum.inr ii)).bdEqual (Term.var (Sum.inr ij)))
  let toFun : M → M := fun x ↦ seqB (Classical.choose (hsurjA x))
  let invFun : M → M := fun y ↦ seqA (Classical.choose (hsurjB y))
  have htoFun : ∀ i, toFun (seqA i) = seqB i :=
    fun i ↦ (heq_iff _ _).mp (Classical.choose_spec (hsurjA (seqA i)))
  have hinvFun : ∀ i, invFun (seqB i) = seqA i :=
    fun i ↦ (heq_iff _ _).mpr (Classical.choose_spec (hsurjB (seqB i)))
  have hsup : ∀ {r} (g : Fin r → ℕ) (j : Fin r), g j ≤ (Finset.univ.image g).sup id :=
    fun g j ↦ Finset.le_sup (f := id) (Finset.mem_image_of_mem g (Finset.mem_univ j))
  refine ⟨{
    toFun := toFun, invFun := invFun
    left_inv := fun x ↦ by obtain ⟨i, rfl⟩ := hsurjA x; rw [htoFun, hinvFun]
    right_inv := fun y ↦ by obtain ⟨i, rfl⟩ := hsurjB y; rw [hinvFun, htoFun]
    map_fun' := fun {r} f x ↦ ?_
    map_rel' := fun {r} R x ↦ ?_ }, funext fun i ↦ by
      have ha : a i = seqA i.1 := hatA (k := 0) i; have hb : b i = seqB i.1 := hatB (k := 0) i
      change toFun (a i) = b i; rw [ha, hb, htoFun]⟩
  · let g : Fin r → ℕ := fun j ↦ Classical.choose (hsurjA (x j))
    let k0 := Classical.choose (hsurjA (Structure.funMap f x))
    let m := max k0 ((Finset.univ.image g).sup id) + 1
    let idx : Fin r → Fin (n + m) := fun j ↦ ⟨g j, by have := hsup g j; omega⟩
    let grF : L.BoundedFormula Empty (n + m) :=
      (Term.var (Sum.inr ⟨k0, by omega⟩)).bdEqual (Term.func f fun j ↦ Term.var (Sum.inr (idx j)))
    have hA : grF.Realize Empty.elim (ch m).1.1 := by
      simp only [grF, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
        Term.realize_func, hatA, idx]
      have hx : (fun j ↦ seqA (g j)) = x := funext fun j ↦ Classical.choose_spec (hsurjA (x j))
      exact hx ▸ Classical.choose_spec (hsurjA (Structure.funMap f x))
    have hB := ((ch m).2 grF).mp hA
    simp only [grF, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
      Term.realize_func, hatB, idx] at hB
    exact hB
  · let g : Fin r → ℕ := fun j ↦ Classical.choose (hsurjA (x j))
    let m := (Finset.univ.image g).sup id + 1
    let idx : Fin r → Fin (n + m) := fun j ↦ ⟨g j, by have := hsup g j; omega⟩
    let relF : L.BoundedFormula Empty (n + m) :=
      Relations.boundedFormula R fun j ↦ Term.var (Sum.inr (idx j))
    have hiff := ((ch m).2 relF).symm
    simp only [relF, BoundedFormula.realize_rel, Term.realize_var, Sum.elim_inr,
      hatA, hatB, idx] at hiff
    have hx : (fun j ↦ seqA (g j)) = x := funext fun j ↦ Classical.choose_spec (hsurjA (x j))
    rwa [hx] at hiff

private lemma finite_completeTypeSpace_of_isOligomorphic {T : L.Theory} (hT : T.IsComplete)
    (M : Type w') [L.Structure M] [Nonempty M] [M ⊨ T] (hM : IsOligomorphic L M) (n : ℕ) :
    Finite (CompleteTypeSpace T (Fin n)) := by
  let qmap : Quotient (tupleAutOrbitSetoid L M n) → CompleteTypeSpace T (Fin n) :=
    Quotient.lift (fun a : Fin n → M ↦ T.typeOf a) fun _ _ ⟨σ, hσ⟩ ↦ by rw [← hσ, typeOf_comp_equiv]
  have hrange : Set.range (fun a : Fin n → M ↦ T.typeOf a) = Set.range qmap :=
    Set.ext fun _ ↦ ⟨fun ⟨a, h⟩ ↦ ⟨Quotient.mk _ a, h⟩,
      fun ⟨q, h⟩ ↦ Quotient.inductionOn q (fun a ha ↦ ⟨a, ha⟩) h⟩
  have _ : Finite (Quotient (tupleAutOrbitSetoid L M n)) := hM n
  exact finite_completeTypeSpace_of_finite_range_typeOf hT M (hrange ▸ Set.finite_range qmap)

/-- **Engeler–Ryll-Nardzewski–Svenonius Five-Way Equivalence**: over a countable language, for a
complete $L$-theory $T$, the following five conditions are equivalent:
1. $T$ is $\aleph_0$-categorical (in universe `w`);
2. `CompleteTypeSpace T (Fin n)` is finite for every $n \in \mathbb{N}$;
3. every complete $n$-type in `CompleteTypeSpace T (Fin n)` is isolated for every
   $n \in \mathbb{N}$;
4. the Lindenbaum–Tarski Boolean algebra `T.Lindenbaum (Fin n)` is finite for every
   $n \in \mathbb{N}$;
5. every countable nonempty model `M : Type w'` of `T` is oligomorphic. -/
theorem ryllNardzewski_tfae
    [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    {T : L.Theory} (hT : T.IsComplete) :
    List.TFAE [
      (ℵ₀ : Cardinal.{w}).Categorical T,
      ∀ n : ℕ, Finite (CompleteTypeSpace T (Fin n)),
      ∀ (n : ℕ) (p : CompleteTypeSpace T (Fin n)), IsIsolatedType p,
      ∀ n : ℕ, Finite (T.Lindenbaum (Fin n)),
      ∀ (M : Type w') [L.Structure M] [Countable M] [Nonempty M] [M ⊨ T],
        IsOligomorphic L M] := by
  tfae_have 2 ↔ 3 :=
    forall_congr' fun n ↦ finite_completeTypeSpace_iff_forall_isIsolatedType T (Fin n)
  tfae_have 2 ↔ 4 := forall_congr' fun n ↦
    (finite_lindenbaum_iff_finite_completeTypeSpace T (Fin n)).symm
  tfae_have 3 → 1 := fun hiso M N hM hN ↦ by
    have _ : Countable M := Cardinal.mk_le_aleph0_iff.mp hM.le
    have _ : Countable N := Cardinal.mk_le_aleph0_iff.mp hN.le
    have hMat : IsAtomicModel L M :=
      (isAtomicModel_iff_typeOf_isIsolated hT).mpr fun n a ↦ hiso n (T.typeOf a)
    have hNat : IsAtomicModel L N :=
      (isAtomicModel_iff_typeOf_isIsolated hT).mpr fun n a ↦ hiso n (T.typeOf a)
    exact hMat.nonempty_equiv hNat (elementarilyEquivalent_of_isComplete hT)
  tfae_have 1 → 3 := fun hcat n p ↦ by
    by_contra hnp
    have hinf : ∀ (N : Type w) [L.Structure N] [Nonempty N] [N ⊨ T], Infinite N := fun N _ _ _ ↦ by
      by_contra hfin; rw [not_infinite_iff_finite] at hfin
      exact hnp ((finite_completeTypeSpace_iff_forall_isIsolatedType T (Fin n)).mp
        (finite_completeTypeSpace_of_finite_range_typeOf hT N (Set.finite_range _)) p)
    obtain ⟨M₁, _, hM₁c, _, _, homit⟩ := henkinOmittingTypes_countable.{u, v, w} hT.1
      (ι := Unit) (n := fun _ ↦ n) (fun _ ↦ p) (fun _ ↦ hnp)
    have _ : Countable (Σ l, L[[Fin n]].Functions l) :=
      (Equiv.countable_iff (sigmaFunctionsWithConstantsEquiv (Fin n))).mpr inferInstance
    have hrel : (Σ l, L[[Fin n]].Relations l) ≃ (Σ l, L.Relations l) :=
      { toFun := fun ⟨l, r⟩ ↦ ⟨l, Sum.elim id Empty.elim r⟩, invFun := fun ⟨l, r⟩ ↦ ⟨l, Sum.inl r⟩
        left_inv := fun ⟨_, r⟩ ↦ match r with | Sum.inl _ => rfl | Sum.inr r => r.elim
        right_inv := fun _ ↦ rfl }
    have _ : Countable (Σ l, L[[Fin n]].Relations l) := (Equiv.countable_iff hrel).mpr inferInstance
    obtain ⟨M₂, _, hM₂c, _, _, _⟩ := henkinOmittingTypes_countable.{max u 0, v, w} p.isMaximal.1
      (ι := Empty) (n := Empty.elim) (fun i ↦ Empty.elim i) (fun i ↦ Empty.elim i)
    let _ : L.Structure M₂ := (L.lhomWithConstants (Fin n)).reduct M₂
    have hM₂T : M₂ ⊨ T := (Theory.model_iff T).mpr fun σ hσ ↦
      (LHom.realize_onSentence M₂ (L.lhomWithConstants (Fin n)) σ).mp
        (Theory.realize_sentence_of_mem p.toTheory (p.subset ⟨σ, hσ, rfl⟩))
    have hcard₁ : #M₁ = (ℵ₀ : Cardinal.{w}) := le_antisymm
      (Cardinal.mk_le_aleph0_iff.mpr hM₁c) (Cardinal.aleph0_le_mk_iff.mpr (hinf M₁))
    have hcard₂ : #M₂ = (ℵ₀ : Cardinal.{w}) := le_antisymm
      (Cardinal.mk_le_aleph0_iff.mpr hM₂c) (Cardinal.aleph0_le_mk_iff.mpr (hinf M₂))
    obtain ⟨e⟩ := hcat (Theory.ModelType.of T M₁) (Theory.ModelType.of T M₂) hcard₁ hcard₂
    let e' : M₁ ≃[L] M₂ := e
    let c : Fin n → M₂ := fun i ↦ (L.con i : M₂)
    have htype_c : T.typeOf c = p := SetLike.ext fun σ ↦ by
      rw [← mem_boundedToFinSentence_finSentenceToBounded_iff, mem_typeOf_boundedToFinSentence]
      refine ⟨fun hbf ↦ (p.isMaximal.2 σ).elim id fun hnot ↦ False.elim (Formula.realize_not.mp
          (Theory.realize_sentence_of_mem p.toTheory hnot)
          ((realize_finSentenceToBounded_iff_models (L' := L) M₂ σ).mp hbf)),
        fun hmem ↦ (realize_finSentenceToBounded_iff_models (L' := L) M₂ σ).mpr
          (Theory.realize_sentence_of_mem p.toTheory hmem)⟩
    exact homit () (e'.symm ∘ c) (by rw [typeOf_comp_equiv, htype_c])
  tfae_have 2 → 5 := fun hfin M _ _ _ _ n ↦ by
    have hMat : IsAtomicModel L M := (isAtomicModel_iff_typeOf_isIsolated hT).mpr fun k a ↦
      (finite_completeTypeSpace_iff_forall_isIsolatedType T (Fin k)).mp (hfin k) (T.typeOf a)
    let qmap : Quotient (tupleAutOrbitSetoid L M n) → CompleteTypeSpace T (Fin n) :=
      Quotient.lift (fun a : Fin n → M ↦ T.typeOf a) fun _ _ ⟨σ, hσ⟩ ↦ by
        rw [← hσ, typeOf_comp_equiv]
    have _ : Finite (CompleteTypeSpace T (Fin n)) := hfin n
    refine Finite.of_injective qmap fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun a b hab ↦
      Quotient.sound (exists_equiv_comp_eq_of_isAtomicModel hMat fun φ ↦ ?_)
    change T.typeOf a = T.typeOf b at hab
    rw [← mem_typeOf_boundedToFinSentence (T := T), ← mem_typeOf_boundedToFinSentence (T := T), hab]
  tfae_have 5 → 2 := fun holig n ↦ by
    obtain ⟨M, _, _, _, _, _⟩ := henkinOmittingTypes_countable.{u, v, w'} hT.1
      (ι := Empty) (n := Empty.elim) (fun i ↦ Empty.elim i) (fun i ↦ Empty.elim i)
    exact finite_completeTypeSpace_of_isOligomorphic hT M (holig M) n
  tfae_finish

/-- **Engeler–Ryll-Nardzewski–Svenonius Theorem**: over a countable language, a complete theory `T`
is $\aleph_0$-categorical iff `CompleteTypeSpace T (Fin n)` is finite for every `n : ℕ`. -/
theorem ryllNardzewski_omegaCategorical_iff_finiteTypes
    [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    {T : L.Theory} (hT : T.IsComplete) :
    (ℵ₀ : Cardinal.{w}).Categorical T ↔ ∀ n : ℕ, Finite (CompleteTypeSpace T (Fin n)) :=
  (ryllNardzewski_tfae.{u, v, w, w} hT).out 1 2

/-- **Structure-Level Ryll–Nardzewski Theorem**: over a countable language, for any countable
nonempty $L$-structure `M`, its complete theory `L.completeTheory M` is $\aleph_0$-categorical iff
`M` is oligomorphic. -/
theorem ryllNardzewski_completeTheory_iff_isOligomorphic
    [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    (M : Type w') [L.Structure M] [Countable M] [Nonempty M] :
    (ℵ₀ : Cardinal.{w}).Categorical (L.completeTheory M) ↔ IsOligomorphic L M := by
  have hT := completeTheory.isComplete L M
  refine ⟨fun hcat ↦ ?_, fun holig ↦
    (ryllNardzewski_omegaCategorical_iff_finiteTypes.{u, v, w} hT).mpr
      (finite_completeTypeSpace_of_isOligomorphic hT M holig)⟩
  have h5 : ∀ (N : Type w') [L.Structure N] [Countable N] [Nonempty N]
      [N ⊨ L.completeTheory M], IsOligomorphic L N :=
    ((ryllNardzewski_tfae.{u, v, w, w'} hT).out 1 5).mp hcat
  exact h5 M

end RyllNardzewski

/-! ### 5. Concrete Non-Degenerate Positive and Negative Witnesses -/

section Witnesses

attribute [local instance] Language.orderStructure

/-- Positive witness: `Language.order.completeTheory ℚ` is $\aleph_0$-categorical in every universe
`w`. -/
theorem categorical_aleph0_completeTheory_order_rat :
    (ℵ₀ : Cardinal.{w}).Categorical (Language.order.completeTheory ℚ) := fun M N hM hN ↦ by
  have _ : Language.order.OrderedStructure ℚ := ⟨fun _ ↦ Iff.rfl⟩
  have hsub : Language.order.dlo ⊆ Language.order.completeTheory ℚ := fun _ hφ ↦
    mem_completeTheory.mpr (Theory.realize_sentence_of_mem Language.order.dlo hφ)
  have _ : M ⊨ Language.order.dlo := Theory.Model.mono M.is_model hsub
  have _ : N ⊨ Language.order.dlo := Theory.Model.mono N.is_model hsub
  exact FirstOrder.Language.aleph0_categorical_dlo.{w}
    (Theory.ModelType.of Language.order.dlo M) (Theory.ModelType.of Language.order.dlo N) hM hN

/-- Positive witness: $(\mathbb{Q}, \le)$ is oligomorphic in `Language.order`. -/
theorem isOligomorphic_order_rat : IsOligomorphic Language.order ℚ :=
  (ryllNardzewski_completeTheory_iff_isOligomorphic.{0, 0, 0, 0} ℚ).mp
    categorical_aleph0_completeTheory_order_rat.{0}

/-- Positive witness: every Stone space `CompleteTypeSpace (Language.order.completeTheory ℚ)
(Fin n)` is finite. -/
theorem finite_completeTypeSpace_order_rat (n : ℕ) :
    Finite (CompleteTypeSpace (Language.order.completeTheory ℚ) (Fin n)) :=
  (ryllNardzewski_omegaCategorical_iff_finiteTypes.{0, 0, 0}
    (completeTheory.isComplete Language.order ℚ)).mp
    categorical_aleph0_completeTheory_order_rat.{0} n

/-- Negative witness: $(\mathbb{Z}, \le)$ is not oligomorphic in `Language.order`. -/
theorem not_isOligomorphic_order_int : ¬ IsOligomorphic Language.order ℤ := fun h ↦ by
  have hinj : Function.Injective
      (fun k : ℕ ↦ Quotient.mk (tupleAutOrbitSetoid Language.order ℤ 2) ![(0 : ℤ), (k : ℤ)]) := by
    intro k₁ k₂ hq; obtain ⟨σ, hσ⟩ := Quotient.exact hq
    have hle : ∀ x y : ℤ, σ x ≤ σ y ↔ x ≤ y := fun x y ↦
      StrongHomClass.map_rel σ Language.orderRel.le ![x, y]
    have hsucc : ∀ x : ℤ, σ (x + 1) = σ x + 1 := fun x ↦ by
      have hlt : σ x < σ (x + 1) := by rw [lt_iff_le_not_ge, hle, hle]; omega
      have hy : σ (σ.symm (σ x + 1)) = σ x + 1 := σ.apply_symm_apply _
      have hxy : x < σ.symm (σ x + 1) := by rw [lt_iff_le_not_ge, ← hle x, ← hle _ x, hy]; omega
      have hle2 : σ (x + 1) ≤ σ x + 1 := hy ▸ (hle (x + 1) _).mpr (by omega)
      omega
    have hadd : ∀ (k : ℕ) (x : ℤ), σ (x + k) = σ x + k := fun k ↦ Nat.rec
      (fun x ↦ by simp) (fun k ih x ↦ by rw [Nat.cast_succ, ← add_assoc, hsucc, ih, add_assoc]) k
    have h1' : σ (k₁ : ℤ) = (k₁ : ℤ) := by
      have h0 : σ 0 = 0 := congrFun hσ 0
      simpa [h0] using hadd k₁ 0
    exact Nat.cast_injective (h1'.symm.trans (congrFun hσ 1))
  exact not_finite_iff_infinite.mpr (Infinite.of_injective _ hinj) (h 2)

/-- Negative witness: `Language.order.completeTheory ℤ` is not $\aleph_0$-categorical. -/
theorem not_categorical_aleph0_completeTheory_order_int :
    ¬ (ℵ₀ : Cardinal.{0}).Categorical (Language.order.completeTheory ℤ) := fun hcat ↦
  not_isOligomorphic_order_int
    ((ryllNardzewski_completeTheory_iff_isOligomorphic.{0, 0, 0, 0} ℤ).mp hcat)

end Witnesses

end PaperLib.ModelTheory.TypesNIPSimple
