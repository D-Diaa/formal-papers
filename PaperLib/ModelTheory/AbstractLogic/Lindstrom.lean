module

public import PaperLib.ModelTheory.AbstractLogic.ChainCoding
public import PaperLib.ModelTheory.AbstractLogic.Compactness
public import PaperLib.ModelTheory.AbstractLogic.Regular.Examples

import TauCeti.ModelTheory.Scott.Isomorphism

/-!
# Bounded-Rank Separation and Lindström's Characterization Theorems

This module establishes bounded-rank separation and Lindström's characterization theorems for
finitary first-order logic $\mathscr{L}_{\omega\omega}$ and infinitary logics
$\mathscr{L}_{\iota\omega}$ / $\mathscr{L}_{\omega_1\omega}$ over single-sorted signatures
(`FirstOrder.Language`) and structures:

1. **Bounded-Rank Separation and Sharpness of Regularity
   (`\label{lem:al-bounded-rank-separation}`)**:
   - Over any finite signature `L` (`[Finite (Σ l, L.Functions l)]` and
     `[Finite (Σ l, L.Relations l)]`), every sentence `φ` of a countably compact regular Karp logic
     admits a uniform finite unnested quantifier-rank bound `k : ℕ` across all nonempty
     `L`-structures (`exists_bfEquiv_graphExpanded_bound`,
     `exists_unnestedBoundedRankEquiv_bound`,
     `exists_not_realize_and_not_realize_of_unnestedBoundedRankEquiv`) and is equivalent across
     all `L`-structures (including empty carriers when `L` is relational) to a finitary sentence
     `ψ : L.Sentence` (`exists_firstOrder_sentence_of_finite_signature`).
   - Sharpness of regularity: the four-sentence finite-even-cardinality logic
     `AbstractLogic.evenFinite` is Boolean-closed, compact, and satisfies the Karp property, yet
     fails `firstOrder.ExpressivelyLe evenFinite` and admits no finite unnested rank bound over
     `pemptyLanguage` (`evenFinite_sharpness_summary`).
2. **Lindström's First Theorem and Maximality of $\mathscr{L}_{\omega\omega}$
   (`\label{thm:al-lindstrom-first}`)**:
   - Strict expressive extension (`AbstractLogic.ExpressivelyLt`) and its irreflexivity,
     asymmetry, transitivity, and canonical strict inclusions (`expressivelyLt_firstOrder_omega1`,
     `expressivelyLt_firstOrder_cardLogic`).
   - For any regular abstract logic with finite occurrence, countable compactness plus either
     `HasCountableDLS` or `HasKarpProperty` is equivalent to expressive equivalence (and
     reducibility) to `AbstractLogic.firstOrder` across completely arbitrary universes
     (`lindstrom_first_countable_tfae`), extending to the five-way characterization including full
     compactness at carrier universes `max u v w` (`lindstrom_first_tfae`).
   - Maximality of `AbstractLogic.firstOrder`: no regular logic with finite occurrence strictly
     extending `firstOrder` can satisfy both countable compactness (or compactness) and
     `HasCountableDLS` or `HasKarpProperty`
     (`not_isCountablyCompact_and_hasCountableDLS_of_expressivelyLt`,
     `not_isCountablyCompact_and_hasKarpProperty_of_expressivelyLt`,
     `not_isCompact_and_hasCountableDLS_of_expressivelyLt`).
3. **Karp–Lindström Characterizations of Infinitary Reducibility
   (`\label{thm:al-karp-lindstrom-infinitary}`)**:
   - Universal infinitary subsumption of Karp logics: potential isomorphism of `L`-structures is
     equivalent to agreement in every Karp abstract logic, to agreement in
     `AbstractLogic.infinitary ι` for every `ι : Type w`, and to `TauCeti.InfEquivW`
     (`karp_lindstrom_potentialIso_tfae`, `potentialIso_iff_forall_hasKarpProperty_equiv`,
     `potentialIso_iff_forall_infinitary_equiv`, `equiv_of_infEquivW`).
   - Countable-model characterization of $\mathscr{L}_{\omega_1\omega}$: canonical Scott sentences
     in `AbstractLogic.omega1` (`exists_omega1_scott_sentence`), three-way collapse of
     `ℒ`-equivalence, `omega1`-equivalence, and `L`-isomorphism on countable structures over any
     signature when `omega1.ExpressivelyLe ℒ` (`countable_equiv_omega1_tfae`), and global
     $\mathscr{L}_{\omega_1\omega}$-definability across all structures (including uncountable and
     empty carriers) for sentences with countably many countable models up to isomorphism
     (`HasCountablyManyCountableModels`, `exists_omega1_sentence_of_countable_models`,
     `exists_omega1_sentence_of_hasCountablyManyCountableModels`), together with `[Nontrivial]`
     positive and negative witnesses.

## Main declarations

- `FirstOrder.Language.AbstractLogic.exists_bfEquiv_graphExpanded_bound`,
  `FirstOrder.Language.AbstractLogic.exists_unnestedBoundedRankEquiv_bound`,
  `AbstractLogic.exists_not_realize_and_not_realize_of_unnestedBoundedRankEquiv`,
  `FirstOrder.Language.AbstractLogic.exists_firstOrder_sentence_of_finite_signature`
- `FirstOrder.Language.AbstractLogic.instIsBooleanClosedEvenFinite`,
  `FirstOrder.Language.AbstractLogic.instIsCompactEvenFinite`,
  `FirstOrder.Language.AbstractLogic.instIsCountablyCompactEvenFinite`,
  `FirstOrder.Language.AbstractLogic.instHasKarpPropertyEvenFinite`,
  `FirstOrder.Language.AbstractLogic.evenFinite_sharpness_summary`
- `FirstOrder.Language.AbstractLogic.ExpressivelyLt`,
  `AbstractLogic.expressivelyLe_firstOrder_of_isCountablyCompact_of_hasKarpProperty`,
  `FirstOrder.Language.AbstractLogic.lindstrom_first_countable_tfae`,
  `FirstOrder.Language.AbstractLogic.lindstrom_first_tfae`,
  `FirstOrder.Language.AbstractLogic.not_isCountablyCompact_and_hasCountableDLS_of_expressivelyLt`,
  `FirstOrder.Language.AbstractLogic.not_isCountablyCompact_and_hasKarpProperty_of_expressivelyLt`,
  `FirstOrder.Language.AbstractLogic.not_isCompact_and_hasCountableDLS_of_expressivelyLt`
- `FirstOrder.Language.AbstractLogic.equiv_of_infEquivW`,
  `FirstOrder.Language.AbstractLogic.karp_lindstrom_potentialIso_tfae`,
  `FirstOrder.Language.AbstractLogic.potentialIso_iff_forall_hasKarpProperty_equiv`,
  `FirstOrder.Language.AbstractLogic.potentialIso_iff_forall_infinitary_equiv`
- `FirstOrder.Language.AbstractLogic.exists_omega1_scott_sentence`,
  `FirstOrder.Language.AbstractLogic.countable_equiv_omega1_tfae`,
  `FirstOrder.Language.AbstractLogic.HasCountablyManyCountableModels`,
  `FirstOrder.Language.AbstractLogic.exists_omega1_sentence_of_countable_models`,
  `FirstOrder.Language.AbstractLogic.exists_omega1_sentence_of_hasCountablyManyCountableModels`
-/

@[expose] public section

open Cardinal FirstOrder

namespace FirstOrder.Language

universe u v w s s₁ s₂ s₃ uι

namespace AbstractLogic

/-! ### 1. Bounded-Rank Separation and Sharpness of Regularity -/

section BoundedRankSeparation

variable {ℒ : AbstractLogic.{u, v, w, s}} [ℒ.IsRegular] [ℒ.IsCountablyCompact]
  [ℒ.HasKarpProperty] {L : Language.{u, v}} [Finite (Σ l, L.Functions l)]
  [Finite (Σ l, L.Relations l)]

/-- **Uniform Finite Back-and-Forth Rank Bound**: over any finite signature `L`, every sentence `φ`
of a countably compact regular abstract logic satisfying `HasKarpProperty` admits a uniform finite
depth `k : ℕ` such that nonempty `L`-structures whose relational graph expansions are depth-`k`
back-and-forth equivalent at the empty tuple agree on `φ`. -/
theorem exists_bfEquiv_graphExpanded_bound (φ : ℒ.Sentence L) :
    ∃ k : ℕ, ∀ (M N : Type w) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N],
      TauCeti.BFEquiv (L := L.graphLanguage) (k : Ordinal.{0}) 0
        (Fin.elim0 : Fin 0 → L.GraphExpanded M) (Fin.elim0 : Fin 0 → L.GraphExpanded N) →
      (ℒ.Realize M φ ↔ ℒ.Realize N φ) := by
  classical
  have hdir : ∃ k : ℕ, ∀ (M N : Type w) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N],
      TauCeti.BFEquiv (L := L.graphLanguage) (k : Ordinal.{0}) 0
        (Fin.elim0 : Fin 0 → L.GraphExpanded M) (Fin.elim0 : Fin 0 → L.GraphExpanded N) →
      ℒ.Realize M φ → ℒ.Realize N φ := by
    by_contra h
    push Not at h
    choose Mk Nk SMk SNk hneM hneN hbfk hMk hnNk using h
    obtain ⟨nφ, hnφ⟩ := IsNegationClosed.exists_neg (ℒ := ℒ) φ
    obtain ⟨φL, hφL⟩ :=
      HasRelativization.exists_relativize_along (ℒ := ℒ) (efInlL L) (efLeftPred L) φ
    obtain ⟨nφR, hnφR⟩ :=
      HasRelativization.exists_relativize_along (ℒ := ℒ) (efInrL L) (efRightPred L) nφ
    choose τ hτ using fun θ : (efChainLanguage L).Sentence ↦
      (IsRegular.firstOrder_le (ℒ := ℒ)) θ
    let Tbf : ℒ.Theory (efChainLanguage L) :=
      {φL, nφR} ∪ τ '' efBaseTheory L ∪ τ '' Set.range (efStepSentence L)
    have hcnt : Tbf.Countable :=
      (((Set.countable_singleton nφR).insert φL).union (countable_efBaseTheory.image τ)).union
        ((Set.countable_range (efStepSentence L)).image τ)
    have hfsat : ℒ.IsFinitelySatisfiable Tbf := by
      rw [ℒ.isFinitelySatisfiable_iff_finset]
      intro T₀ hT₀
      let idx : ℒ.Sentence (efChainLanguage L) → ℕ := fun χ ↦
        if hχ : ∃ m : ℕ, τ (efStepSentence L m) = χ then hχ.choose + 1 else 0
      let K : ℕ := T₀.sup idx
      let _ : L.Structure (Mk K) := SMk K
      let _ : L.Structure (Nk K) := SNk K
      have _ : Nonempty (Mk K) := hneM K
      have _ : Nonempty (Nk K) := hneN K
      obtain ⟨W, instW, hWBase, hWne, hWSteps, ⟨eM⟩, ⟨eN⟩⟩ :=
        exists_efChainLanguage_model_of_bfEquiv (hbfk K)
      let _ : (efChainLanguage L).Structure W := instW
      refine ⟨W, instW, hWne, fun χ hχ ↦ ?_⟩
      rcases hT₀ hχ with ((rfl | hnr) | ⟨θ, hθ, rfl⟩) | ⟨_, ⟨m, rfl⟩, rfl⟩
      · rw [hφL W (efLeftSub hWBase) (coe_efLeftSub hWBase)]
        exact (ℒ.realize_iff_of_equiv eM φ).mp (hMk K)
      · obtain rfl : χ = nφR := Set.mem_singleton_iff.mp hnr
        rw [hnφR W (efRightSub hWBase) (coe_efRightSub hWBase),
          @hnφ (efRightSub hWBase) _]
        exact fun hN' ↦ hnNk K ((ℒ.realize_iff_of_equiv eN φ).mpr hN')
      · exact (hτ θ W).mp ((Theory.model_iff (efBaseTheory L)).mp hWBase θ hθ)
      · have hex : ∃ m' : ℕ, τ (efStepSentence L m') = τ (efStepSentence L m) := ⟨m, rfl⟩
        have hidx : idx (τ (efStepSentence L m)) ≤ K := Finset.le_sup (f := idx) hχ
        have hidx_eq : idx (τ (efStepSentence L m)) = hex.choose + 1 := by
          dsimp only [idx]; rw [dite_eq_left hex]
        rw [hidx_eq] at hidx
        rw [← hex.choose_spec]
        exact (hτ (efStepSentence L hex.choose) W).mp
          (hWSteps hex.choose (Nat.lt_of_succ_le hidx))
    obtain ⟨W, instW, _, hWMod⟩ :=
      IsCountablyCompact.isSatisfiable_of_countable_of_isFinitelySatisfiable hcnt hfsat
    let _ : (efChainLanguage L).Structure W := instW
    have hBase : W ⊨ efBaseTheory L := (Theory.model_iff (efBaseTheory L)).mpr fun θ hθ ↦
      (hτ θ W).mpr (hWMod (τ θ) (Or.inl (Or.inr ⟨θ, hθ, rfl⟩)))
    have hSteps : ∀ m : ℕ, W ⊨ efStepSentence L m := fun m ↦
      (hτ (efStepSentence L m) W).mpr
        (hWMod (τ (efStepSentence L m)) (Or.inr ⟨efStepSentence L m, ⟨m, rfl⟩, rfl⟩))
    have hPot := potentialIso_efLeftSub_efRightSub hBase hSteps
    let _ : L.Structure (efLeftSub hBase) :=
      @Substructure.inducedStructure L W ((efInlL L).reduct W) (efLeftSub hBase)
    let _ : L.Structure (efRightSub hBase) :=
      @Substructure.inducedStructure L W ((efInrL L).reduct W) (efRightSub hBase)
    have heqv : ℒ.Equiv (L := L) (efLeftSub hBase) (efRightSub hBase) :=
      HasKarpProperty.equiv_of_potentialIso hPot
    have hLreal : ℒ.Realize (efLeftSub hBase) φ :=
      (hφL W (efLeftSub hBase) (coe_efLeftSub hBase)).mp
        (hWMod φL (Or.inl (Or.inl (Or.inl rfl))))
    have hRnot : ¬ ℒ.Realize (efRightSub hBase) φ :=
      (hnφ (efRightSub hBase)).mp ((hnφR W (efRightSub hBase) (coe_efRightSub hBase)).mp
        (hWMod nφR (Or.inl (Or.inl (Or.inr (Set.mem_singleton _))))))
    exact hRnot ((heqv φ).mp hLreal)
  obtain ⟨k, hk⟩ := hdir
  exact ⟨k, fun M N _ _ _ _ hbf ↦ ⟨hk M N hbf, hk N M hbf.symm⟩⟩

/-- **Uniform Finite Unnested Rank Bound**: over any finite signature `L`, every sentence `φ` of a
countably compact regular abstract logic satisfying `HasKarpProperty` admits a uniform finite
unnested quantifier rank `k : ℕ` such that nonempty `L`-structures agreeing on unnested `L`-formulas
of quantifier rank at most `k` satisfy `φ` identically. -/
theorem exists_unnestedBoundedRankEquiv_bound (φ : ℒ.Sentence L) :
    ∃ k : ℕ, ∀ (M N : Type w) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N],
      L.UnnestedBoundedRankEquiv k (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) →
      (ℒ.Realize M φ ↔ ℒ.Realize N φ) := by
  obtain ⟨k, hk⟩ := exists_bfEquiv_graphExpanded_bound (ℒ := ℒ) φ
  refine ⟨k, fun M N _ _ _ _ hun ↦ hk M N ?_⟩
  simpa only [Subsingleton.elim (L.toGraphExpanded ∘ (Fin.elim0 : Fin 0 → M)) Fin.elim0,
    Subsingleton.elim (L.toGraphExpanded ∘ (Fin.elim0 : Fin 0 → N)) Fin.elim0] using
    (bfEquiv_graphExpanded_natCast_iff_unnestedBoundedRankEquiv.{u, v, w, w, 0}
      (k := k) (a := (Fin.elim0 : Fin 0 → M)) (b := (Fin.elim0 : Fin 0 → N))).mpr hun

/-- Separation-refutation formulation of `exists_unnestedBoundedRankEquiv_bound`: there exists
`k : ℕ` such that no two nonempty `L`-structures simultaneously separate `φ` and satisfy
`L.UnnestedBoundedRankEquiv k Fin.elim0 Fin.elim0`. -/
theorem exists_not_realize_and_not_realize_of_unnestedBoundedRankEquiv (φ : ℒ.Sentence L) :
    ∃ k : ℕ, ∀ (M N : Type w) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N],
      ¬ (ℒ.Realize M φ ∧ ¬ ℒ.Realize N φ ∧
          L.UnnestedBoundedRankEquiv k (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)) := by
  obtain ⟨k, hk⟩ := exists_unnestedBoundedRankEquiv_bound (ℒ := ℒ) φ
  exact ⟨k, fun M N _ _ _ _ ⟨hM, hnN, hun⟩ ↦ hnN ((hk M N hun).mp hM)⟩

/-- **First-Order Definability over Finite Signatures**: over any finite signature `L`, every
sentence `φ` of a countably compact regular abstract logic satisfying `HasKarpProperty` is
equivalent across all `L`-structures in `Type w` (including empty carriers when `L` is relational)
to a finitary first-order sentence `ψ : L.Sentence`. -/
theorem exists_firstOrder_sentence_of_finite_signature (φ : ℒ.Sentence L) :
    ∃ ψ : L.Sentence, ∀ (M : Type w) [L.Structure M], ℒ.Realize M φ ↔ M ⊨ ψ := by
  obtain ⟨k, hk⟩ := exists_bfEquiv_graphExpanded_bound (ℒ := ℒ) φ
  exact exists_sentence_of_bfEquiv_invariant φ k fun M N _ _ _ _ hbf ↦ (hk M N hbf).mp

end BoundedRankSeparation

section EvenFiniteSharpness

/-- `AbstractLogic.evenFinite` is negation-closed. -/
instance instIsNegationClosedEvenFinite :
    (AbstractLogic.evenFinite.{u, v, w}).IsNegationClosed where
  exists_neg := evenFinite_neg

/-- `AbstractLogic.evenFinite` is binary-conjunction-closed. -/
instance instIsConjunctionClosedEvenFinite :
    (AbstractLogic.evenFinite.{u, v, w}).IsConjunctionClosed where
  exists_conj := evenFinite_conj

/-- `AbstractLogic.evenFinite` has a universally realized sentence over every signature. -/
instance instHasTopSentenceEvenFinite :
    (AbstractLogic.evenFinite.{u, v, w}).HasTopSentence where
  exists_top := evenFinite_top

/-- `AbstractLogic.evenFinite` is Boolean-closed. -/
instance instIsBooleanClosedEvenFinite :
    (AbstractLogic.evenFinite.{u, v, w}).IsBooleanClosed where

/-- `AbstractLogic.evenFinite` is fully compact across all signatures and theories. -/
instance instIsCompactEvenFinite :
    (AbstractLogic.evenFinite.{u, v, w}).IsCompact where
  isSatisfiable_of_isFinitelySatisfiable := evenFinite_isSatisfiable_of_isFinitelySatisfiable

/-- `AbstractLogic.evenFinite` is countably compact. -/
instance instIsCountablyCompactEvenFinite :
    (AbstractLogic.evenFinite.{u, v, w}).IsCountablyCompact := inferInstance

/-- `AbstractLogic.evenFinite` satisfies the Karp back-and-forth property across all signatures. -/
instance instHasKarpPropertyEvenFinite :
    (AbstractLogic.evenFinite.{u, v, w}).HasKarpProperty where
  equiv_of_potentialIso := evenFinite_equiv_of_potentialIso

/-- **Sharpness of Regularity in Bounded-Rank Separation**: `AbstractLogic.evenFinite` is
Boolean-closed, compact, and satisfies `HasKarpProperty`, yet fails
`firstOrder.ExpressivelyLe evenFinite` and admits no finite unnested rank bound `k : ℕ` on
`[Nontrivial]` pure sets over `pemptyLanguage`. -/
theorem evenFinite_sharpness_summary :
    (AbstractLogic.evenFinite.{u, v, w}).IsBooleanClosed ∧
    (AbstractLogic.evenFinite.{u, v, w}).IsCompact ∧
    (AbstractLogic.evenFinite.{u, v, w}).HasKarpProperty ∧
    ¬ (AbstractLogic.firstOrder.{u, v, w}).ExpressivelyLe AbstractLogic.evenFinite.{u, v, w} ∧
    ∀ k : ℕ, ∃ (M N : Type w) (SM : pemptyLanguage.{u, v}.Structure M)
      (SN : pemptyLanguage.{u, v}.Structure N),
      Nontrivial M ∧ Nontrivial N ∧
        @UnnestedBoundedRankEquiv pemptyLanguage.{u, v} M N SM SN k 0 Fin.elim0 Fin.elim0 ∧
        @AbstractLogic.Realize AbstractLogic.evenFinite.{u, v, w}
          pemptyLanguage.{u, v} M SM .evenFin ∧
        ¬ @AbstractLogic.Realize AbstractLogic.evenFinite.{u, v, w}
          pemptyLanguage.{u, v} N SN .evenFin := by
  refine ⟨inferInstance, inferInstance, inferInstance,
    not_expressivelyLe_firstOrder_evenFinite, fun k ↦ ?_⟩
  obtain ⟨M, N, SM, SN, hntM, hntN, hbf, hM, hnN⟩ :=
    exists_nontrivial_bfEquiv_evenFinite.{u, v, w} k
  let _ : pemptyLanguage.{u, v}.Structure M := SM
  let _ : pemptyLanguage.{u, v}.Structure N := SN
  refine ⟨M, N, SM, SN, hntM, hntN, ?_, hM, hnN⟩
  exact (bfEquiv_graphExpanded_natCast_iff_unnestedBoundedRankEquiv.{u, v, w, w, 0}
    (L := pemptyLanguage.{u, v}) (k := k)
    (a := (Fin.elim0 : Fin 0 → M)) (b := (Fin.elim0 : Fin 0 → N))).mp
    (by simpa only [Subsingleton.elim
          (pemptyLanguage.{u, v}.toGraphExpanded ∘ (Fin.elim0 : Fin 0 → M)) Fin.elim0,
        Subsingleton.elim
          (pemptyLanguage.{u, v}.toGraphExpanded ∘ (Fin.elim0 : Fin 0 → N)) Fin.elim0] using hbf)

end EvenFiniteSharpness

/-! ### 2. Lindström's First Theorem and Maximality of First-Order Logic -/

section LindstromFirst

/-- Strict expressive extension `ℒ₁ <_expr ℒ₂`: `ℒ₁` reduces to `ℒ₂` while `ℒ₂` does not reduce to
`ℒ₁`. -/
def ExpressivelyLt (ℒ₁ : AbstractLogic.{u, v, w, s₁})
    (ℒ₂ : AbstractLogic.{u, v, w, s₂}) : Prop :=
  ℒ₁.ExpressivelyLe ℒ₂ ∧ ¬ ℒ₂.ExpressivelyLe ℒ₁

/-- Definitional unfolding of `AbstractLogic.ExpressivelyLt`. -/
theorem expressivelyLt_def (ℒ₁ : AbstractLogic.{u, v, w, s₁})
    (ℒ₂ : AbstractLogic.{u, v, w, s₂}) :
    ℒ₁.ExpressivelyLt ℒ₂ = (ℒ₁.ExpressivelyLe ℒ₂ ∧ ¬ ℒ₂.ExpressivelyLe ℒ₁) := rfl

/-- Characterization of `AbstractLogic.ExpressivelyLt` as asymmetric expressive reducibility. -/
@[simp, grind =] theorem expressivelyLt_iff {ℒ₁ : AbstractLogic.{u, v, w, s₁}}
    {ℒ₂ : AbstractLogic.{u, v, w, s₂}} :
    ℒ₁.ExpressivelyLt ℒ₂ ↔ ℒ₁.ExpressivelyLe ℒ₂ ∧ ¬ ℒ₂.ExpressivelyLe ℒ₁ := Iff.rfl

/-- Strict expressive extension implies weak expressive reducibility. -/
theorem ExpressivelyLt.le {ℒ₁ : AbstractLogic.{u, v, w, s₁}}
    {ℒ₂ : AbstractLogic.{u, v, w, s₂}} (h : ℒ₁.ExpressivelyLt ℒ₂) : ℒ₁.ExpressivelyLe ℒ₂ := h.1

/-- Strict expressive extension excludes reverse expressive reducibility. -/
theorem ExpressivelyLt.not_le {ℒ₁ : AbstractLogic.{u, v, w, s₁}}
    {ℒ₂ : AbstractLogic.{u, v, w, s₂}} (h : ℒ₁.ExpressivelyLt ℒ₂) : ¬ ℒ₂.ExpressivelyLe ℒ₁ := h.2

/-- Strict expressive extension excludes expressive equivalence. -/
theorem ExpressivelyLt.not_expressivelyEquiv {ℒ₁ : AbstractLogic.{u, v, w, s₁}}
    {ℒ₂ : AbstractLogic.{u, v, w, s₂}} (h : ℒ₁.ExpressivelyLt ℒ₂) :
    ¬ ℒ₁.ExpressivelyEquiv ℒ₂ := fun heq ↦ h.2 heq.2

/-- Strict expressive extension is irreflexive. -/
theorem not_expressivelyLt_self (ℒ : AbstractLogic.{u, v, w, s}) :
    ¬ ℒ.ExpressivelyLt ℒ := fun h ↦ h.2 (ExpressivelyLe.refl ℒ)

/-- Strict expressive extension is transitive on the right across `ExpressivelyLe`. -/
theorem ExpressivelyLt.trans_le {ℒ₁ : AbstractLogic.{u, v, w, s₁}}
    {ℒ₂ : AbstractLogic.{u, v, w, s₂}} {ℒ₃ : AbstractLogic.{u, v, w, s₃}}
    (h₁₂ : ℒ₁.ExpressivelyLt ℒ₂) (h₂₃ : ℒ₂.ExpressivelyLe ℒ₃) : ℒ₁.ExpressivelyLt ℒ₃ :=
  ⟨ExpressivelyLe.trans h₁₂.1 h₂₃, fun h₃₁ ↦ h₁₂.2 (ExpressivelyLe.trans h₂₃ h₃₁)⟩

/-- Strict expressive extension is transitive on the left across `ExpressivelyLe`. -/
theorem ExpressivelyLe.trans_lt {ℒ₁ : AbstractLogic.{u, v, w, s₁}}
    {ℒ₂ : AbstractLogic.{u, v, w, s₂}} {ℒ₃ : AbstractLogic.{u, v, w, s₃}}
    (h₁₂ : ℒ₁.ExpressivelyLe ℒ₂) (h₂₃ : ℒ₂.ExpressivelyLt ℒ₃) : ℒ₁.ExpressivelyLt ℒ₃ :=
  ⟨ExpressivelyLe.trans h₁₂ h₂₃.1, fun h₃₁ ↦ h₂₃.2 (ExpressivelyLe.trans h₃₁ h₁₂)⟩

/-- Strict expressive extension is transitive across independent sentence universes. -/
@[trans] theorem ExpressivelyLt.trans {ℒ₁ : AbstractLogic.{u, v, w, s₁}}
    {ℒ₂ : AbstractLogic.{u, v, w, s₂}} {ℒ₃ : AbstractLogic.{u, v, w, s₃}}
    (h₁₂ : ℒ₁.ExpressivelyLt ℒ₂) (h₂₃ : ℒ₂.ExpressivelyLt ℒ₃) : ℒ₁.ExpressivelyLt ℒ₃ :=
  h₁₂.trans_le h₂₃.1

/-- Countably infinitary logic `AbstractLogic.omega1` strictly extends
`AbstractLogic.firstOrder`. -/
theorem expressivelyLt_firstOrder_omega1 :
    (AbstractLogic.firstOrder.{u, v, w}).ExpressivelyLt AbstractLogic.omega1.{u, v, w} :=
  ⟨expressivelyLe_firstOrder_omega1, not_expressivelyLe_omega1_firstOrder⟩

/-- For every `κ > ℵ₀`, `AbstractLogic.cardLogic κ` strictly extends `AbstractLogic.firstOrder`. -/
theorem expressivelyLt_firstOrder_cardLogic {κ : Cardinal.{w}} (hκ : ℵ₀ < κ) :
    (AbstractLogic.firstOrder.{u, v, w}).ExpressivelyLt (AbstractLogic.cardLogic.{u, v, w} κ) :=
  ⟨expressivelyLe_firstOrder_cardLogic κ, not_expressivelyLe_cardLogic_firstOrder hκ⟩

/-- **Core Reduction of Lindström's First Theorem**: every regular abstract logic satisfying finite
occurrence, countable compactness, and the Karp property is expressively reducible to finitary
first-order logic across all signatures and structure universes. -/
theorem expressivelyLe_firstOrder_of_isCountablyCompact_of_hasKarpProperty
    {ℒ : AbstractLogic.{u, v, w, s}} [ℒ.IsRegular] [ℒ.HasFiniteOccurrence]
    [ℒ.IsCountablyCompact] [ℒ.HasKarpProperty] :
    ℒ.ExpressivelyLe AbstractLogic.firstOrder.{u, v, w} := by
  intro L φ
  obtain ⟨F, R, hF, hR, φ₀, hφ₀⟩ := HasFiniteOccurrence.exists_finite_sublang (ℒ := ℒ) φ
  have : Finite F := hF.to_subtype
  have : Finite R := hR.to_subtype
  obtain ⟨ψ₀, hψ₀⟩ :=
    exists_firstOrder_sentence_of_finite_signature (ℒ := ℒ) (L := symbSublang F R) φ₀
  refine ⟨(symbSublangIncl F R).onSentence ψ₀, fun M _ ↦ ?_⟩
  let _ : (symbSublang F R).Structure M := (symbSublangIncl F R).reduct M
  have : (symbSublangIncl F R).IsExpansionOn M := (symbSublangIncl F R).isExpansionOn_reduct M
  rw [hφ₀ M, hψ₀ M, firstOrder_realize, LHom.realize_onSentence]

/-- **Lindström's First Theorem (Universe-Unrestricted Countable Form)**: for any regular abstract
logic `ℒ` with finite occurrence in completely arbitrary universes `{u, v, w, s}`, expressive
equivalence to `firstOrder`, expressive reducibility to `firstOrder`, countable compactness with
`HasCountableDLS`, and countable compactness with `HasKarpProperty` are equivalent. -/
theorem lindstrom_first_countable_tfae (ℒ : AbstractLogic.{u, v, w, s})
    [ℒ.IsRegular] [ℒ.HasFiniteOccurrence] :
    List.TFAE
      [ℒ.ExpressivelyEquiv AbstractLogic.firstOrder.{u, v, w},
       ℒ.ExpressivelyLe AbstractLogic.firstOrder.{u, v, w},
       ℒ.IsCountablyCompact ∧ ℒ.HasCountableDLS,
       ℒ.IsCountablyCompact ∧ ℒ.HasKarpProperty] := by
  tfae_have 1 → 2 := fun h ↦ h.1
  tfae_have 2 → 1 := fun h ↦ ⟨h, IsRegular.firstOrder_le (ℒ := ℒ)⟩
  tfae_have 1 → 3 := fun h ↦
    ⟨h.isCountablyCompact_iff.mpr inferInstance, h.hasCountableDLS_iff.mpr inferInstance⟩
  tfae_have 3 → 4 := fun ⟨hcc, hdls⟩ ↦
    let _ := hdls
    ⟨hcc, hasKarpProperty_of_isRegular_of_hasFiniteOccurrence_of_hasCountableDLS (ℒ := ℒ)⟩
  tfae_have 4 → 2 := fun ⟨hcc, hkarp⟩ ↦
    let _ := hcc; let _ := hkarp
    expressivelyLe_firstOrder_of_isCountablyCompact_of_hasKarpProperty (ℒ := ℒ)
  tfae_finish

/-- Characterization of expressive equivalence to `AbstractLogic.firstOrder` by countable
compactness and `HasCountableDLS`. -/
theorem expressivelyEquiv_firstOrder_iff_isCountablyCompact_and_hasCountableDLS
    {ℒ : AbstractLogic.{u, v, w, s}} [ℒ.IsRegular] [ℒ.HasFiniteOccurrence] :
    ℒ.ExpressivelyEquiv AbstractLogic.firstOrder.{u, v, w} ↔
      ℒ.IsCountablyCompact ∧ ℒ.HasCountableDLS :=
  (lindstrom_first_countable_tfae ℒ).out 1 3

/-- Characterization of expressive equivalence to `AbstractLogic.firstOrder` by countable
compactness and `HasKarpProperty`. -/
theorem expressivelyEquiv_firstOrder_iff_isCountablyCompact_and_hasKarpProperty
    {ℒ : AbstractLogic.{u, v, w, s}} [ℒ.IsRegular] [ℒ.HasFiniteOccurrence] :
    ℒ.ExpressivelyEquiv AbstractLogic.firstOrder.{u, v, w} ↔
      ℒ.IsCountablyCompact ∧ ℒ.HasKarpProperty :=
  (lindstrom_first_countable_tfae ℒ).out 1 4

/-- **Lindström's First Theorem**: for any regular abstract logic `ℒ` with finite occurrence on
carrier universe `max u v w` (including single-universe `AbstractLogic.{u, u, u, s}`), the five
conditions `ℒ ≡_expr firstOrder`, `ℒ ≤_expr firstOrder`, `IsCompact ∧ HasCountableDLS`,
`IsCountablyCompact ∧ HasCountableDLS`, and `IsCountablyCompact ∧ HasKarpProperty` are
equivalent. -/
theorem lindstrom_first_tfae (ℒ : AbstractLogic.{u, v, max u v w, s})
    [ℒ.IsRegular] [ℒ.HasFiniteOccurrence] :
    List.TFAE
      [ℒ.ExpressivelyEquiv AbstractLogic.firstOrder.{u, v, max u v w},
       ℒ.ExpressivelyLe AbstractLogic.firstOrder.{u, v, max u v w},
       ℒ.IsCompact ∧ ℒ.HasCountableDLS,
       ℒ.IsCountablyCompact ∧ ℒ.HasCountableDLS,
       ℒ.IsCountablyCompact ∧ ℒ.HasKarpProperty] := by
  have hc := lindstrom_first_countable_tfae ℒ
  tfae_have 1 ↔ 2 := hc.out 1 2
  tfae_have 1 → 3 := fun h ↦
    ⟨h.isCompact_iff.mpr inferInstance, h.hasCountableDLS_iff.mpr inferInstance⟩
  tfae_have 3 → 4 := fun ⟨hcmp, hdls⟩ ↦
    let _ := hcmp; ⟨inferInstance, hdls⟩
  tfae_have 4 → 5 := (hc.out 3 4).mp
  tfae_have 5 → 2 := (hc.out 4 2).mp
  tfae_finish

/-- Characterization of expressive equivalence to `AbstractLogic.firstOrder` on `Type (max u v w)`
by full compactness and `HasCountableDLS`. -/
theorem expressivelyEquiv_firstOrder_iff_isCompact_and_hasCountableDLS
    {ℒ : AbstractLogic.{u, v, max u v w, s}} [ℒ.IsRegular] [ℒ.HasFiniteOccurrence] :
    ℒ.ExpressivelyEquiv AbstractLogic.firstOrder.{u, v, max u v w} ↔
      ℒ.IsCompact ∧ ℒ.HasCountableDLS :=
  (lindstrom_first_tfae ℒ).out 1 3

/-- **Maximality of $\mathscr{L}_{\omega\omega}$ ($\mathrm{DLS}_{\aleph_0}$ Form)**: no regular
abstract logic with finite occurrence strictly extending `AbstractLogic.firstOrder` can satisfy both
`IsCountablyCompact` and `HasCountableDLS`. -/
theorem not_isCountablyCompact_and_hasCountableDLS_of_expressivelyLt
    {ℒ : AbstractLogic.{u, v, w, s}} [ℒ.IsRegular] [ℒ.HasFiniteOccurrence]
    (hlt : (AbstractLogic.firstOrder.{u, v, w}).ExpressivelyLt ℒ) :
    ¬ (ℒ.IsCountablyCompact ∧ ℒ.HasCountableDLS) :=
  fun h ↦ hlt.2 (expressivelyEquiv_firstOrder_iff_isCountablyCompact_and_hasCountableDLS.mpr h).1

/-- **Maximality of $\mathscr{L}_{\omega\omega}$ (Karp Form)**: no regular abstract logic with
finite occurrence strictly extending `AbstractLogic.firstOrder` can satisfy both
`IsCountablyCompact` and `HasKarpProperty`. -/
theorem not_isCountablyCompact_and_hasKarpProperty_of_expressivelyLt
    {ℒ : AbstractLogic.{u, v, w, s}} [ℒ.IsRegular] [ℒ.HasFiniteOccurrence]
    (hlt : (AbstractLogic.firstOrder.{u, v, w}).ExpressivelyLt ℒ) :
    ¬ (ℒ.IsCountablyCompact ∧ ℒ.HasKarpProperty) :=
  fun h ↦ hlt.2 (expressivelyEquiv_firstOrder_iff_isCountablyCompact_and_hasKarpProperty.mpr h).1

/-- **Maximality of $\mathscr{L}_{\omega\omega}$ (Full Compactness Form)**: no regular abstract
logic with finite occurrence strictly extending `AbstractLogic.firstOrder` can satisfy both
`IsCompact` and `HasCountableDLS`. -/
theorem not_isCompact_and_hasCountableDLS_of_expressivelyLt
    {ℒ : AbstractLogic.{u, v, w, s}} [ℒ.IsRegular] [ℒ.HasFiniteOccurrence]
    (hlt : (AbstractLogic.firstOrder.{u, v, w}).ExpressivelyLt ℒ) :
    ¬ (ℒ.IsCompact ∧ ℒ.HasCountableDLS) :=
  fun ⟨hcmp, hdls⟩ ↦
    let _ := hcmp
    not_isCountablyCompact_and_hasCountableDLS_of_expressivelyLt hlt ⟨inferInstance, hdls⟩

end LindstromFirst

/-! ### 3. Karp–Lindström Characterizations of Infinitary Reducibility -/

section KarpLindstromInfinitary

/-- For any abstract logic `ℒ` satisfying `HasKarpProperty` (in any sentence universe `s`) and any
signature `L`, full infinitary equivalence `TauCeti.InfEquivW M N` implies `ℒ.Equiv M N`. -/
theorem equiv_of_infEquivW {ℒ : AbstractLogic.{u, v, w, s}} [ℒ.HasKarpProperty]
    {L : Language.{u, v}} {M N : Type w} [L.Structure M] [L.Structure N]
    (h : TauCeti.InfEquivW (L := L) M N) : ℒ.Equiv (L := L) M N :=
  HasKarpProperty.equiv_of_potentialIso (potentialIso_iff_infEquivW.mpr h)

/-- **Universal Infinitary Subsumption of Karp Logics**: over any signature `L`, potential
isomorphism of `L`-structures `M, N : Type w` is equivalent to agreement in every Karp abstract
logic, to agreement in `AbstractLogic.infinitary ι` for every branching carrier `ι : Type w`, and
to `TauCeti.InfEquivW M N`. -/
theorem karp_lindstrom_potentialIso_tfae {L : Language.{u, v}} (M N : Type w)
    [L.Structure M] [L.Structure N] :
    List.TFAE
      [TauCeti.PotentialIso (L := L) M N,
       ∀ (ℒ : AbstractLogic.{u, v, w, max u v w}), ℒ.HasKarpProperty → ℒ.Equiv (L := L) M N,
       ∀ (ι : Type w), (AbstractLogic.infinitary.{u, v, w, w} ι).Equiv (L := L) M N,
       TauCeti.InfEquivW (L := L) M N] := by
  tfae_have 1 → 2 := fun h ℒ hK ↦
    let _ := hK; HasKarpProperty.equiv_of_potentialIso (ℒ := ℒ) h
  tfae_have 2 → 3 := fun h ι ↦ h (AbstractLogic.infinitary.{u, v, w, w} ι) inferInstance
  tfae_have 3 → 4 := fun h ↦ TauCeti.infEquivW_iff.mpr fun κ ↦
    (infinitary_equiv_iff_infEquivAt κ M N).mp (h κ)
  tfae_have 4 → 1 := potentialIso_iff_infEquivW.mpr
  tfae_finish

/-- Two `L`-structures `M, N : Type w` are potentially isomorphic if and only if they satisfy the
same sentences in every Karp abstract logic. -/
theorem potentialIso_iff_forall_hasKarpProperty_equiv {L : Language.{u, v}} (M N : Type w)
    [L.Structure M] [L.Structure N] :
    TauCeti.PotentialIso (L := L) M N ↔
      ∀ (ℒ : AbstractLogic.{u, v, w, max u v w}), ℒ.HasKarpProperty → ℒ.Equiv (L := L) M N :=
  (karp_lindstrom_potentialIso_tfae M N).out 1 2

/-- Two `L`-structures `M, N : Type w` are potentially isomorphic if and only if they are
`(AbstractLogic.infinitary ι)`-equivalent for every branching index set `ι : Type w`. -/
theorem potentialIso_iff_forall_infinitary_equiv {L : Language.{u, v}} (M N : Type w)
    [L.Structure M] [L.Structure N] :
    TauCeti.PotentialIso (L := L) M N ↔
      ∀ (ι : Type w), (AbstractLogic.infinitary.{u, v, w, w} ι).Equiv (L := L) M N :=
  (karp_lindstrom_potentialIso_tfae M N).out 1 3

/-- Over any countable signature `L`, every countable `L`-structure `M : Type w` admits a Scott
sentence in `AbstractLogic.omega1` characterizing `M` up to `L`-isomorphism among all countable
`L`-structures in `Type w`. -/
theorem exists_omega1_scott_sentence {L : Language.{u, v}}
    [Countable (Σ k, L.Functions k)] [Countable (Σ k, L.Relations k)]
    (M : Type w) [L.Structure M] [Countable M] :
    ∃ σ : (AbstractLogic.omega1.{u, v, w}).Sentence L,
      (AbstractLogic.omega1.{u, v, w}).Realize M σ ∧
      ∀ (N : Type w) [L.Structure N] [Countable N],
        ((AbstractLogic.omega1.{u, v, w}).Realize N σ ↔ Nonempty (M ≃[L] N)) := by
  obtain ⟨σ, hM, hN⟩ := TauCeti.scott_isomorphism.{u, v, w, w} (L := L) M
  exact ⟨σ, (omega1_realize M σ).mpr hM, fun N _ _ ↦ (omega1_realize N σ).trans (hN N)⟩

/-- **Countable-Structure Collapse Above $\mathscr{L}_{\omega_1\omega}$**: for any abstract logic
`ℒ` satisfying `omega1.ExpressivelyLe ℒ` and any signature `L` (of arbitrary cardinality),
`ℒ`-equivalence, `omega1`-equivalence, and `L`-isomorphism coincide on countable `L`-structures
`M, N : Type w`. -/
theorem countable_equiv_omega1_tfae {ℒ : AbstractLogic.{u, v, w, s}}
    (hω : (AbstractLogic.omega1.{u, v, w}).ExpressivelyLe ℒ) {L : Language.{u, v}}
    (M N : Type w) [L.Structure M] [L.Structure N] [Countable M] [Countable N] :
    List.TFAE
      [ℒ.Equiv (L := L) M N,
       (AbstractLogic.omega1.{u, v, w}).Equiv (L := L) M N,
       Nonempty (M ≃[L] N)] := by
  tfae_have 3 → 1 := fun ⟨e⟩ ↦ ℒ.realize_iff_of_equiv e
  tfae_have 1 → 2 := hω.equiv_of_equiv
  tfae_have 2 → 3 := fun h ↦
    countable_infEquivAt_nat_iff_nonempty_equiv.mp ((omega1_equiv_iff_infEquivAt M N).mp h)
  tfae_finish

/-- On countable `L`-structures over any signature `L`, `ℒ.Equiv M N` coincides with
`(AbstractLogic.omega1).Equiv M N` whenever `omega1.ExpressivelyLe ℒ`. -/
theorem countable_equiv_iff_omega1_equiv {ℒ : AbstractLogic.{u, v, w, s}}
    (hω : (AbstractLogic.omega1.{u, v, w}).ExpressivelyLe ℒ) {L : Language.{u, v}}
    {M N : Type w} [L.Structure M] [L.Structure N] [Countable M] [Countable N] :
    ℒ.Equiv (L := L) M N ↔ (AbstractLogic.omega1.{u, v, w}).Equiv (L := L) M N :=
  (countable_equiv_omega1_tfae hω M N).out 1 2

/-- On countable `L`-structures over any signature `L`, `ℒ.Equiv M N` coincides with
`Nonempty (M ≃[L] N)` whenever `omega1.ExpressivelyLe ℒ`. -/
theorem countable_equiv_iff_nonempty_equiv {ℒ : AbstractLogic.{u, v, w, s}}
    (hω : (AbstractLogic.omega1.{u, v, w}).ExpressivelyLe ℒ) {L : Language.{u, v}}
    {M N : Type w} [L.Structure M] [L.Structure N] [Countable M] [Countable N] :
    ℒ.Equiv (L := L) M N ↔ Nonempty (M ≃[L] N) :=
  (countable_equiv_omega1_tfae hω M N).out 1 3

/-- A sentence `φ : ℒ.Sentence L` has only countably many `L`-isomorphism classes of countable
models in `Type w` when there exists a countable family of countable models of `φ` in `Type w`
representing every countable model of `φ` in `Type w` up to `L`-isomorphism. -/
def HasCountablyManyCountableModels (ℒ : AbstractLogic.{u, v, w, s}) {L : Language.{u, v}}
    (φ : ℒ.Sentence L) : Prop :=
  ∃ (ι : Type w) (_ : Countable ι) (Mrep : ι → Type w) (Srep : ∀ i, L.Structure (Mrep i)),
    (∀ i, Countable (Mrep i) ∧ @AbstractLogic.Realize ℒ L (Mrep i) (Srep i) φ) ∧
    ∀ (M : Type w) [L.Structure M] [Countable M],
      ℒ.Realize M φ → ∃ i : ι, Nonempty (@Language.Equiv L M (Mrep i) _ (Srep i))

/-- Definitional unfolding of `AbstractLogic.HasCountablyManyCountableModels`. -/
theorem hasCountablyManyCountableModels_def (ℒ : AbstractLogic.{u, v, w, s})
    {L : Language.{u, v}} (φ : ℒ.Sentence L) :
    ℒ.HasCountablyManyCountableModels φ =
      ∃ (ι : Type w) (_ : Countable ι) (Mrep : ι → Type w) (Srep : ∀ i, L.Structure (Mrep i)),
        (∀ i, Countable (Mrep i) ∧ @AbstractLogic.Realize ℒ L (Mrep i) (Srep i) φ) ∧
        ∀ (M : Type w) [L.Structure M] [Countable M],
          ℒ.Realize M φ → ∃ i : ι, Nonempty (@Language.Equiv L M (Mrep i) _ (Srep i)) := rfl

/-- Characterization of `AbstractLogic.HasCountablyManyCountableModels` via a countable family of
countable model representatives. -/
@[simp, grind =] theorem hasCountablyManyCountableModels_iff {ℒ : AbstractLogic.{u, v, w, s}}
    {L : Language.{u, v}} {φ : ℒ.Sentence L} :
    ℒ.HasCountablyManyCountableModels φ ↔
      ∃ (ι : Type w) (_ : Countable ι) (Mrep : ι → Type w) (Srep : ∀ i, L.Structure (Mrep i)),
        (∀ i, Countable (Mrep i) ∧ @AbstractLogic.Realize ℒ L (Mrep i) (Srep i) φ) ∧
        ∀ (M : Type w) [L.Structure M] [Countable M],
          ℒ.Realize M φ → ∃ i : ι, Nonempty (@Language.Equiv L M (Mrep i) _ (Srep i)) :=
  Iff.rfl

/-- Any countable index family `{ι : Type*} [Countable ι]` of countable models exhausting all
countable models of `φ` in `Type w` witnesses `ℒ.HasCountablyManyCountableModels φ`. -/
theorem hasCountablyManyCountableModels_of_family {ℒ : AbstractLogic.{u, v, w, s}}
    {L : Language.{u, v}} (φ : ℒ.Sentence L) {ι : Type*} [Countable ι]
    (Mrep : ι → Type w) (Srep : ∀ i, L.Structure (Mrep i))
    (hrep_cnt : ∀ i, Countable (Mrep i))
    (hrep_mod : ∀ i, @AbstractLogic.Realize ℒ L (Mrep i) (Srep i) φ)
    (hrep_exhaust : ∀ (M : Type w) [L.Structure M] [Countable M],
      ℒ.Realize M φ → ∃ i : ι, Nonempty (@Language.Equiv L M (Mrep i) _ (Srep i))) :
    ℒ.HasCountablyManyCountableModels φ := by
  classical
  by_cases hι : Nonempty ι
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    refine ⟨ULift.{w} ℕ, inferInstance, fun k ↦ Mrep (e k.down), fun k ↦ Srep (e k.down),
      fun k ↦ ⟨hrep_cnt (e k.down), hrep_mod (e k.down)⟩, fun M _ _ hM ↦ ?_⟩
    obtain ⟨i, hi⟩ := hrep_exhaust M hM
    obtain ⟨k, rfl⟩ := he i
    exact ⟨ULift.up k, hi⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    refine ⟨PEmpty.{w + 1}, inferInstance, fun i ↦ PEmpty.elim i, fun i ↦ PEmpty.elim i,
      fun i ↦ PEmpty.elim i, fun M _ _ hM ↦ ?_⟩
    obtain ⟨i, -⟩ := hrep_exhaust M hM
    exact isEmptyElim i

/-- **Countable-Spectrum $\mathscr{L}_{\omega_1\omega}$ Definability Theorem**: if `ℒ` extends
`AbstractLogic.omega1`, is negation-closed and conjunction-closed, and satisfies `HasCountableDLS`,
then over any countable signature `L`, any sentence `φ : ℒ.Sentence L` whose countable models in
`Type w` fall into countably many `L`-isomorphism classes is equivalent across *all* `L`-structures
in `Type w` (including uncountable and empty carriers) to an $\mathscr{L}_{\omega_1\omega}$-sentence
`ψ : L.Sentenceω`. -/
theorem exists_omega1_sentence_of_countable_models {ℒ : AbstractLogic.{u, v, w, s}}
    (hω : (AbstractLogic.omega1.{u, v, w}).ExpressivelyLe ℒ)
    [ℒ.IsNegationClosed] [ℒ.IsConjunctionClosed] [ℒ.HasCountableDLS]
    {L : Language.{u, v}} [Countable (Σ k, L.Functions k)] [Countable (Σ k, L.Relations k)]
    (φ : ℒ.Sentence L) {ι : Type*} [Countable ι]
    (Mrep : ι → Type w) (Srep : ∀ i, L.Structure (Mrep i))
    (hrep_cnt : ∀ i, Countable (Mrep i))
    (hrep_mod : ∀ i, @AbstractLogic.Realize ℒ L (Mrep i) (Srep i) φ)
    (hrep_exhaust : ∀ (M : Type w) [L.Structure M] [Countable M],
      ℒ.Realize M φ → ∃ i : ι, Nonempty (@Language.Equiv L M (Mrep i) _ (Srep i))) :
    ∃ ψ : L.Sentenceω, ∀ (M : Type w) [L.Structure M],
      ℒ.Realize M φ ↔ SentenceInf.Realize ψ M := by
  classical
  have hcnt_step : ∃ ψ : L.Sentenceω, ∀ (M : Type w) [L.Structure M] [Countable M],
      ℒ.Realize M φ ↔ SentenceInf.Realize ψ M := by
    by_cases hι : Nonempty ι
    · obtain ⟨e, he⟩ := exists_surjective_nat ι
      have hscott : ∀ k : ℕ, ∃ σ : L.Sentenceω,
          @SentenceInf.Realize L ℕ σ (Mrep (e k)) (Srep (e k)) ∧
          ∀ (N : Type w) [L.Structure N] [Countable N],
            SentenceInf.Realize σ N ↔
              Nonempty (@Language.Equiv L (Mrep (e k)) N (Srep (e k)) _) := fun k ↦ by
        let _ : L.Structure (Mrep (e k)) := Srep (e k)
        have _ : Countable (Mrep (e k)) := hrep_cnt (e k)
        exact TauCeti.scott_isomorphism.{u, v, w, w} (L := L) (Mrep (e k))
      choose σ _ hσ_iff using hscott
      refine ⟨BoundedFormulaInf.iSup σ, fun M _ _ ↦ ?_⟩
      rw [SentenceInf.realize_iSup]
      constructor
      · intro hM
        obtain ⟨i, ⟨eMi⟩⟩ := hrep_exhaust M hM
        obtain ⟨k, rfl⟩ := he i
        let _ : L.Structure (Mrep (e k)) := Srep (e k)
        exact ⟨k, (hσ_iff k M).mpr ⟨eMi.symm⟩⟩
      · rintro ⟨k, hk⟩
        let _ : L.Structure (Mrep (e k)) := Srep (e k)
        obtain ⟨eMk⟩ := (hσ_iff k M).mp hk
        exact (ℒ.realize_iff_of_equiv eMk φ).mp (hrep_mod (e k))
    · have : IsEmpty ι := not_nonempty_iff.mp hι
      refine ⟨⊥, fun M _ _ ↦ ⟨fun hM ↦ ?_, fun hbot ↦ ?_⟩⟩
      · obtain ⟨i, -⟩ := hrep_exhaust M hM
        exact isEmptyElim i
      · rw [SentenceInf.realize_def, FormulaInf.realize_def] at hbot
        exact False.elim hbot
  obtain ⟨ψ, hψ_cnt⟩ := hcnt_step
  refine ⟨ψ, fun M _ ↦ ?_⟩
  by_cases hne : Nonempty M
  · obtain ⟨ψ', hψ'⟩ := hω ψ
    obtain ⟨nφ, hnφ⟩ := IsNegationClosed.exists_neg (ℒ := ℒ) φ
    obtain ⟨nψ', hnψ'⟩ := IsNegationClosed.exists_neg (ℒ := ℒ) ψ'
    obtain ⟨δ₁, hδ₁⟩ := IsConjunctionClosed.exists_conj (ℒ := ℒ) φ nψ'
    obtain ⟨δ₂, hδ₂⟩ := IsConjunctionClosed.exists_conj (ℒ := ℒ) nφ ψ'
    have hψ'M (Q : Type w) [L.Structure Q] : ℒ.Realize Q ψ' ↔ SentenceInf.Realize ψ Q :=
      (hψ' Q).symm.trans (omega1_realize Q ψ)
    constructor
    · intro hMφ
      by_contra hnotψ
      have hMδ₁ : ℒ.Realize M δ₁ :=
        (hδ₁ M).mpr ⟨hMφ, (hnψ' M).mpr fun h ↦ hnotψ ((hψ'M M).mp h)⟩
      have hsat : ℒ.IsSatisfiable ({δ₁} : ℒ.Theory L) :=
        ⟨M, inferInstance, hne, (ℒ.modelsTheory_singleton M δ₁).mpr hMδ₁⟩
      obtain ⟨M₀, S₀, _, _, hM₀⟩ := HasCountableDLS.exists_countable_model δ₁ hsat
      let _ : L.Structure M₀ := S₀
      obtain ⟨h₀φ, h₀nψ'⟩ := (hδ₁ M₀).mp hM₀
      exact ((hnψ' M₀).mp h₀nψ') ((hψ'M M₀).mpr ((hψ_cnt M₀).mp h₀φ))
    · intro hMψ
      by_contra hnotφ
      have hMδ₂ : ℒ.Realize M δ₂ :=
        (hδ₂ M).mpr ⟨(hnφ M).mpr hnotφ, (hψ'M M).mpr hMψ⟩
      have hsat : ℒ.IsSatisfiable ({δ₂} : ℒ.Theory L) :=
        ⟨M, inferInstance, hne, (ℒ.modelsTheory_singleton M δ₂).mpr hMδ₂⟩
      obtain ⟨M₀, S₀, _, _, hM₀⟩ := HasCountableDLS.exists_countable_model δ₂ hsat
      let _ : L.Structure M₀ := S₀
      obtain ⟨h₀nφ, h₀ψ'⟩ := (hδ₂ M₀).mp hM₀
      exact ((hnφ M₀).mp h₀nφ) ((hψ_cnt M₀).mpr ((hψ'M M₀).mp h₀ψ'))
  · have : IsEmpty M := not_nonempty_iff.mp hne
    exact hψ_cnt M

/-- Packaged form of `exists_omega1_sentence_of_countable_models` under
`ℒ.HasCountablyManyCountableModels φ`. -/
theorem exists_omega1_sentence_of_hasCountablyManyCountableModels
    {ℒ : AbstractLogic.{u, v, w, s}}
    (hω : (AbstractLogic.omega1.{u, v, w}).ExpressivelyLe ℒ)
    [ℒ.IsNegationClosed] [ℒ.IsConjunctionClosed] [ℒ.HasCountableDLS]
    {L : Language.{u, v}} [Countable (Σ k, L.Functions k)] [Countable (Σ k, L.Relations k)]
    {φ : ℒ.Sentence L} (hcnt : ℒ.HasCountablyManyCountableModels φ) :
    ∃ ψ : (AbstractLogic.omega1.{u, v, w}).Sentence L,
      ∀ (M : Type w) [L.Structure M],
        ℒ.Realize M φ ↔ (AbstractLogic.omega1.{u, v, w}).Realize M ψ := by
  obtain ⟨ι, _, Mrep, Srep, hrep, hexh⟩ := hcnt
  obtain ⟨ψ, hψ⟩ := exists_omega1_sentence_of_countable_models hω φ Mrep Srep
    (fun i ↦ (hrep i).1) (fun i ↦ (hrep i).2) hexh
  exact ⟨ψ, fun M _ ↦ (hψ M).trans (omega1_realize M ψ).symm⟩

/-! ### 4. Non-Vacuity and Non-Tautology Witnesses on Nontrivial Carriers -/

/-- Positive witness for `HasCountablyManyCountableModels`: for every `n : ℕ`,
`cardLeSentence pemptyLanguage n` in `AbstractLogic.firstOrder` has only `n + 1` countable models up
to isomorphism (including `[Nontrivial]` models `ULift (Fin n)` for `n ≥ 2`). -/
theorem hasCountablyManyCountableModels_firstOrder_cardLeSentence (n : ℕ) :
    (AbstractLogic.firstOrder.{u, v, w}).HasCountablyManyCountableModels
      (cardLeSentence pemptyLanguage.{u, v} n) := by
  refine hasCountablyManyCountableModels_of_family (ℒ := AbstractLogic.firstOrder.{u, v, w})
    (cardLeSentence pemptyLanguage.{u, v} n)
    (ι := Fin (n + 1)) (fun k ↦ ULift.{w} (Fin k.1))
    (fun k ↦ pemptyStructure (ULift.{w} (Fin k.1)))
    (fun _ ↦ inferInstance)
    (fun k ↦ ?_)
    (fun M _ _ hM ↦ ?_)
  · let _ : pemptyLanguage.{u, v}.Structure (ULift.{w} (Fin k.1)) :=
      pemptyStructure (ULift.{w} (Fin k.1))
    rw [firstOrder_realize, realize_cardLeSentence_iff_card_le]
    have hc : #(ULift.{w} (Fin k.1)) = (k.1 : Cardinal.{w}) := by simp
    rw [hc]
    exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)
  · rw [firstOrder_realize, realize_cardLeSentence_iff_card_le] at hM
    have hfin : Finite M := Cardinal.lt_aleph0_iff_finite.mp
      (hM.trans_lt Cardinal.natCast_lt_aleph0)
    have := Fintype.ofFinite M
    have hcard : Fintype.card M ≤ n := by
      have hc : #M = (Fintype.card M : Cardinal.{w}) := Cardinal.mk_fintype M
      rw [hc, Nat.cast_le] at hM
      exact hM
    let e0 : M ≃ ULift.{w} (Fin (Fintype.card M)) :=
      (Fintype.equivFin M).trans Equiv.ulift.symm
    let _ : pemptyLanguage.{u, v}.Structure (ULift.{w} (Fin (Fintype.card M))) :=
      pemptyStructure (ULift.{w} (Fin (Fintype.card M)))
    exact ⟨⟨Fintype.card M, Nat.lt_succ_of_le hcard⟩,
      ⟨{ toEquiv := e0
         map_fun' := fun f ↦ PEmpty.elim f
         map_rel' := fun R ↦ PEmpty.elim R }⟩⟩

private def SubsetCarrier.{w'} (_ : ℕ → Bool) : Type w' := ULift.{w'} Bool

private instance instCountableSubsetCarrier (p : ℕ → Bool) : Countable (SubsetCarrier.{w} p) :=
  inferInstanceAs (Countable (ULift.{w} Bool))

private instance instNatUnarySubsetCarrier (p : ℕ → Bool) :
    natUnaryLanguage.{u, v}.Structure (SubsetCarrier.{w} p) :=
  natUnaryStructure (SubsetCarrier.{w} p) fun k ↦ if p k then Set.univ else ∅

private lemma subsetCarrier_relMap (p : ℕ → Bool) (k : ℕ)
    (x : Fin 1 → SubsetCarrier.{w} p) :
    Structure.RelMap (L := natUnaryLanguage.{u, v}) (natUnarySymbol.{u, v} k) x ↔
      p k = true := by
  change x 0 ∈ (if p k then (Set.univ : Set (SubsetCarrier.{w} p)) else ∅) ↔ p k = true
  cases p k <;> simp

private lemma nonemp_equiv_of_idx_eq {L : Language.{u, v}} {ι : Type w}
    {Mrep : ι → Type w} {Srep : ∀ i, L.Structure (Mrep i)}
    {A B : Type w} [L.Structure A] [L.Structure B] {i₁ i₂ : ι} (hi : i₁ = i₂)
    (h₁ : Nonempty (@Language.Equiv L A (Mrep i₁) _ (Srep i₁)))
    (h₂ : Nonempty (@Language.Equiv L B (Mrep i₂) _ (Srep i₂))) :
    Nonempty (A ≃[L] B) := by
  subst hi
  let _ : L.Structure (Mrep i₁) := Srep i₁
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  exact ⟨e₂.symm.comp e₁⟩

/-- Negative `[Nontrivial]` witness for `HasCountablyManyCountableModels`: over the countable
signature `natUnaryLanguage`, `(⊤ : natUnaryLanguage.Sentence)` has continuum-many non-isomorphic
`2`-element (`ULift Bool`) models and therefore fails `HasCountablyManyCountableModels`. -/
theorem not_hasCountablyManyCountableModels_firstOrder_top_natUnaryLanguage :
    ¬ (AbstractLogic.firstOrder.{u, v, w}).HasCountablyManyCountableModels
      (⊤ : natUnaryLanguage.{u, v}.Sentence) := by
  classical
  rintro ⟨ι, _, Mrep, Srep, _, hexh⟩
  have hneS : ∀ p : ℕ → Bool, ∃ i : ι,
      Nonempty (@Language.Equiv natUnaryLanguage.{u, v} (SubsetCarrier.{w} p) (Mrep i)
        _ (Srep i)) := fun p ↦
    hexh (SubsetCarrier.{w} p) ((firstOrder_realize _ _).mpr (Sentence.realize_top _))
  choose f hf using hneS
  have hinj : Function.Injective f := by
    intro p₁ p₂ hfeq
    funext k
    obtain ⟨e⟩ := nonemp_equiv_of_idx_eq hfeq (hf p₁) (hf p₂)
    let x₀ : SubsetCarrier.{w} p₁ := ULift.up false
    have hrel := e.map_rel (natUnarySymbol.{u, v} k) ![x₀]
    rw [subsetCarrier_relMap, subsetCarrier_relMap] at hrel
    exact Bool.eq_iff_iff.mpr hrel.symm
  have hsetInj : Function.Injective (fun S : Set ℕ ↦ f (fun k ↦ decide (k ∈ S))) := by
    intro S₁ S₂ hS
    have hp := hinj hS
    ext k
    have hk := congr_fun hp k
    simpa only [decide_eq_decide] using hk
  have : Countable (Set ℕ) := hsetInj.countable
  have hle : #(Set ℕ) ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have hgt : ℵ₀ < #(Set ℕ) := by
    rw [Cardinal.mk_set, Cardinal.mk_nat]
    exact Cardinal.cantor ℵ₀
  exact hgt.not_ge hle

end KarpLindstromInfinitary

end AbstractLogic

end FirstOrder.Language
