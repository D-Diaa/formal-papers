module

public import PaperLib.ModelTheory.AbstractLogic.Regular.Defs
public import PaperLib.ModelTheory.BackAndForth.EhrenfeuchtFraisse
public import PaperLib.ModelTheory.FiniteModelTheory.Gaifman

import PaperLib.ModelTheory.AbstractLogic.Defs
import PaperLib.ModelTheory.BackAndForth.QuantifierRank
import PaperLib.ModelTheory.Semantics.Locality
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.ModelTheory.Complexity
import Mathlib.ModelTheory.Graph
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Substructures
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE
import TauCeti.ModelTheory.BackAndForth.AtomicType
import TauCeti.ModelTheory.BackAndForth.Equivalence
import TauCeti.ModelTheory.BackAndForth.Game.Finite

/-!
# Ehrenfeucht-Fraisse Games, Lindstrom Rank Characterization, and Gaifman-Hanf Locality

Finite-round Ehrenfeucht-Fraisse pebble games, Hintikka characteristic rank formulas, the
Lindstrom-Ehrenfeucht-Fraisse characterization of first-order logic over relational signatures,
Hanf's sphere-locality theorem for bounded-degree structures, and finite non-definability
witnesses under standard Lean axioms. Source fragment:
(`\label{sec:efl_overview}`).
-/

public section

open _root_.FirstOrder _root_.FirstOrder.Language PaperLib.FirstOrder.Language

namespace PaperLib.Logic.ReedyTriposLindstrom

/-! ### 1. k-Round Ehrenfeucht-Fraisse Pebble Games and Hintikka Characteristic Formulas -/

section EhrenfeuchtFraisse

universe u v w w' w''

private lemma sentence_realize_iff_elim0 {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (φ : L.Sentence) : M ⊨ φ ↔ BoundedFormula.Realize φ Empty.elim (Fin.elim0 : Fin 0 → M) := by
  simp only [Sentence.Realize, Formula.Realize]
  rw [Subsingleton.elim (default : Empty → M) Empty.elim,
    Subsingleton.elim (default : Fin 0 → M) Fin.elim0]

/-- Existence of a winning `k`-round Duplicator strategy in the EF game from `a` to `b`. -/
@[expose] def EhrenfeuchtFraisseWin (L : Language.{u, v}) [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (k : ℕ) {n : ℕ} (a : Fin n → M) (b : Fin n → N) : Prop :=
  Nonempty (TauCeti.EFStrategy L k a b)

/-- Definitional unfolding of `EhrenfeuchtFraisseWin`. -/
theorem ehrenfeuchtFraisseWin_def (L : Language.{u, v}) [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (k : ℕ) {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    EhrenfeuchtFraisseWin L k a b = Nonempty (TauCeti.EFStrategy L k a b) := rfl

private lemma win_iff_bfEquiv {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {k n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    EhrenfeuchtFraisseWin L k a b ↔ TauCeti.BFEquiv (L := L) (k : Ordinal.{0}) n a b :=
  TauCeti.EFStrategy.nonempty_iff_bfEquiv.{u, v, w, w', 0}

/-- Zero-round Ehrenfeucht-Fraisse win coincides with atomic-type agreement. -/
@[simp, grind =] theorem ehrenfeuchtFraisseWin_zero_iff (L : Language.{u, v}) [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    EhrenfeuchtFraisseWin L 0 a b ↔ TauCeti.SameAtomicType (L := L) a b := by
  rw [win_iff_bfEquiv, Nat.cast_zero, TauCeti.BFEquiv.zero]

/-- Successor-round EF win holds iff Duplicator wins `k` rounds and matches all Spoiler moves. -/
theorem ehrenfeuchtFraisseWin_succ_iff (L : Language.{u, v}) [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (k : ℕ) {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    EhrenfeuchtFraisseWin L (k + 1) a b ↔ EhrenfeuchtFraisseWin L k a b ∧
      (∀ x : M, ∃ y : N, EhrenfeuchtFraisseWin L k (Fin.snoc a x) (Fin.snoc b y)) ∧
      (∀ y : N, ∃ x : M, EhrenfeuchtFraisseWin L k (Fin.snoc a x) (Fin.snoc b y)) := by
  simp only [win_iff_bfEquiv, Nat.cast_add, Nat.cast_one, TauCeti.BFEquiv.add_one]

/-- Every `n`-tuple wins the `k`-round Ehrenfeucht-Fraisse game against itself. -/
@[refl] theorem ehrenfeuchtFraisseWin_refl (L : Language.{u, v}) [L.IsRelational]
    {M : Type w} [L.Structure M] (k : ℕ) {n : ℕ} (a : Fin n → M) :
    EhrenfeuchtFraisseWin L k a a := win_iff_bfEquiv.mpr (TauCeti.BFEquiv.refl _ a)

/-- Symmetry of `EhrenfeuchtFraisseWin`. -/
@[symm] theorem ehrenfeuchtFraisseWin_symm {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {k n : ℕ} {a : Fin n → M} {b : Fin n → N} (h : EhrenfeuchtFraisseWin L k a b) :
    EhrenfeuchtFraisseWin L k b a := win_iff_bfEquiv.mpr (win_iff_bfEquiv.mp h).symm

/-- Transitivity of `EhrenfeuchtFraisseWin` across arbitrary structure universes. -/
@[trans] theorem ehrenfeuchtFraisseWin_trans {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} {P : Type w''} [L.Structure M] [L.Structure N] [L.Structure P]
    {k n : ℕ} {a : Fin n → M} {b : Fin n → N} {c : Fin n → P}
    (hab : EhrenfeuchtFraisseWin L k a b) (hbc : EhrenfeuchtFraisseWin L k b c) :
    EhrenfeuchtFraisseWin L k a c :=
  win_iff_bfEquiv.mpr ((win_iff_bfEquiv.mp hab).trans (win_iff_bfEquiv.mp hbc))

/-- Monotonicity of `EhrenfeuchtFraisseWin` under decreasing round budgets. -/
theorem ehrenfeuchtFraisseWin_mono {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) {a : Fin n → M} {b : Fin n → N}
    (h : EhrenfeuchtFraisseWin L k₂ a b) : EhrenfeuchtFraisseWin L k₁ a b :=
  win_iff_bfEquiv.mpr ((win_iff_bfEquiv.mp h).mono (Nat.cast_le.mpr hk))

/-- Precomposition of tuples preserves `EhrenfeuchtFraisseWin`. -/
theorem ehrenfeuchtFraisseWin_comp {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {k n m : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : EhrenfeuchtFraisseWin L k a b) (g : Fin m → Fin n) :
    EhrenfeuchtFraisseWin L k (a ∘ g) (b ∘ g) :=
  win_iff_bfEquiv.mpr ((win_iff_bfEquiv.mp h).comp g)

/-- When `M` is nonempty, the successor-round EF characterization needs only forth and back. -/
theorem ehrenfeuchtFraisseWin_succ_iff_of_nonempty (L : Language.{u, v}) [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] [Nonempty M]
    (k : ℕ) {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    EhrenfeuchtFraisseWin L (k + 1) a b ↔
      (∀ x : M, ∃ y : N, EhrenfeuchtFraisseWin L k (Fin.snoc a x) (Fin.snoc b y)) ∧
      (∀ y : N, ∃ x : M, EhrenfeuchtFraisseWin L k (Fin.snoc a x) (Fin.snoc b y)) := by
  rw [ehrenfeuchtFraisseWin_succ_iff]; refine ⟨fun h ↦ h.2, fun ⟨hf, hb⟩ ↦ ⟨?_, hf, hb⟩⟩
  obtain ⟨x₀⟩ := ‹Nonempty M›; obtain ⟨y₀, hy₀⟩ := hf x₀
  simpa [Function.comp_def] using ehrenfeuchtFraisseWin_comp hy₀ Fin.castSucc

/-- Any `L`-isomorphism `e : M ≃[L] N` induces a winning `k`-round strategy from `a` to `e ∘ a`. -/
theorem ehrenfeuchtFraisseWin_of_equiv {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) (k : ℕ) {n : ℕ} (a : Fin n → M) :
    EhrenfeuchtFraisseWin L k a (e ∘ a) :=
  win_iff_bfEquiv.mpr (Equiv.bfEquiv e (k : Ordinal.{0}) a)

/-- The depth-`k` Hintikka characteristic formula of `a` over finite relational signature `L`. -/
@[expose] noncomputable def hintikkaRankFormula (L : Language.{u, v}) [L.IsRelational]
    [Finite (Σ l, L.Relations l)] {M : Type w} [L.Structure M]
    (k : ℕ) {n : ℕ} (a : Fin n → M) : L.BoundedFormula Empty n := L.hintikkaFormula k a

/-- Definitional unfolding of `hintikkaRankFormula`. -/
theorem hintikkaRankFormula_def (L : Language.{u, v}) [L.IsRelational]
    [Finite (Σ l, L.Relations l)] {M : Type w} [L.Structure M]
    (k : ℕ) {n : ℕ} (a : Fin n → M) : hintikkaRankFormula L k a = L.hintikkaFormula k a := rfl

/-- The depth-`k` Hintikka characteristic formula has quantifier rank at most `k`. -/
theorem quantifierRank_hintikkaRankFormula_le (L : Language.{u, v}) [L.IsRelational]
    [Finite (Σ l, L.Relations l)] {M : Type w} [L.Structure M]
    (k : ℕ) {n : ℕ} (a : Fin n → M) : (hintikkaRankFormula L k a).quantifierRank ≤ k :=
  L.quantifierRank_hintikkaFormula_le k a

/-- A tuple `b` realizes `hintikkaRankFormula L k a` iff Duplicator wins the `k`-round EF game. -/
theorem realize_hintikkaRankFormula_iff (L : Language.{u, v}) [L.IsRelational]
    [Finite (Σ l, L.Relations l)] {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (k : ℕ) {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    (hintikkaRankFormula L k a).Realize Empty.elim b ↔ EhrenfeuchtFraisseWin L k a b := by
  rw [hintikkaRankFormula_def, realize_hintikkaFormula_iff_bfEquiv.{u, v, w, w', 0},
    ← win_iff_bfEquiv]

/-- **Four-Way Fraisse-Ehrenfeucht Theorem** over a finite relational signature `L`. -/
theorem ehrenfeuchtFraisse_finiteVocab_tfae (L : Language.{u, v}) [L.IsRelational]
    [Finite (Σ l, L.Relations l)] {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (k : ℕ) {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    List.TFAE [EhrenfeuchtFraisseWin L k a b, L.BoundedRankEquiv k a b,
      L.hintikkaCode k a = L.hintikkaCode k b,
      (hintikkaRankFormula L k a).Realize Empty.elim b] := by
  have ht := ehrenfeucht_fraisse_tfae.{u, v, w, w', 0} (L := L) k a b
  tfae_have 1 ↔ 2 := by rw [ehrenfeuchtFraisseWin_def]; exact ht.out 2 3
  tfae_have 1 ↔ 3 := by rw [win_iff_bfEquiv, hintikkaCode_eq_iff_bfEquiv.{u, v, w, w', 0}]
  tfae_have 1 ↔ 4 := (realize_hintikkaRankFormula_iff L k a b).symm
  tfae_finish

/-- **Fraisse-Ehrenfeucht Theorem** over a finite relational signature `L`. -/
theorem ehrenfeuchtFraisse_finiteVocab_rankEquiv_iff (L : Language.{u, v}) [L.IsRelational]
    [Finite (Σ l, L.Relations l)] {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (k : ℕ) {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    EhrenfeuchtFraisseWin L k a b ↔ L.BoundedRankEquiv k a b :=
  (ehrenfeuchtFraisse_finiteVocab_tfae L k a b).out 1 2

end EhrenfeuchtFraisse

/-! ### 2. Lindstrom-Ehrenfeucht-Fraisse Characterization over Relational Signatures -/

section LindstromEF

universe u v w s s₁ s₂

/-- Expressive reducibility `ℒ₁ ≤_expr^rel ℒ₂` restricted to relational signatures. -/
@[expose] def RelationallyExpressivelyLe (ℒ₁ : AbstractLogic.{u, v, w, s₁})
    (ℒ₂ : AbstractLogic.{u, v, w, s₂}) : Prop :=
  ∀ {L : Language.{u, v}} [L.IsRelational] (φ : ℒ₁.Sentence L),
    ∃ ψ : ℒ₂.Sentence L, ∀ (M : Type w) [L.Structure M], ℒ₁.Realize M φ ↔ ℒ₂.Realize M ψ

/-- Definitional unfolding of `RelationallyExpressivelyLe`. -/
theorem relationallyExpressivelyLe_def (ℒ₁ : AbstractLogic.{u, v, w, s₁})
    (ℒ₂ : AbstractLogic.{u, v, w, s₂}) :
    RelationallyExpressivelyLe ℒ₁ ℒ₂ =
      ∀ {L : Language.{u, v}} [L.IsRelational] (φ : ℒ₁.Sentence L), ∃ ψ : ℒ₂.Sentence L,
        ∀ (M : Type w) [L.Structure M], ℒ₁.Realize M φ ↔ ℒ₂.Realize M ψ := rfl

/-- Global expressive reducibility implies relational expressive reducibility. -/
theorem RelationallyExpressivelyLe.of_expressivelyLe {ℒ₁ : AbstractLogic.{u, v, w, s₁}}
    {ℒ₂ : AbstractLogic.{u, v, w, s₂}} (h : ℒ₁.ExpressivelyLe ℒ₂) :
    RelationallyExpressivelyLe ℒ₁ ℒ₂ := fun {_} _ φ ↦ h φ

/-- Mutual expressive equivalence `ℒ₁ ≡_expr^rel ℒ₂` restricted to relational signatures. -/
@[expose] def RelationallyExpressivelyEquiv (ℒ₁ : AbstractLogic.{u, v, w, s₁})
    (ℒ₂ : AbstractLogic.{u, v, w, s₂}) : Prop :=
  RelationallyExpressivelyLe ℒ₁ ℒ₂ ∧ RelationallyExpressivelyLe ℒ₂ ℒ₁

/-- Definitional unfolding of `RelationallyExpressivelyEquiv`. -/
theorem relationallyExpressivelyEquiv_def (ℒ₁ : AbstractLogic.{u, v, w, s₁})
    (ℒ₂ : AbstractLogic.{u, v, w, s₂}) :
    RelationallyExpressivelyEquiv ℒ₁ ℒ₂ =
      (RelationallyExpressivelyLe ℒ₁ ℒ₂ ∧ RelationallyExpressivelyLe ℒ₂ ℒ₁) := rfl

/-- Property that every `ℒ`-sentence over a finite relational signature has an EF round bound. -/
@[expose] def HasFiniteEFRankBound (ℒ : AbstractLogic.{u, v, w, s}) : Prop :=
  ∀ {L : Language.{u, v}} [L.IsRelational] [Finite (Σ l, L.Relations l)] (φ : ℒ.Sentence L),
    ∃ k : ℕ, ∀ (M N : Type w) [L.Structure M] [L.Structure N],
      EhrenfeuchtFraisseWin L k (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) →
        (ℒ.Realize M φ ↔ ℒ.Realize N φ)

/-- Definitional unfolding of `HasFiniteEFRankBound`. -/
theorem hasFiniteEFRankBound_def (ℒ : AbstractLogic.{u, v, w, s}) :
    HasFiniteEFRankBound ℒ =
      ∀ {L : Language.{u, v}} [L.IsRelational] [Finite (Σ l, L.Relations l)] (φ : ℒ.Sentence L),
        ∃ k : ℕ, ∀ (M N : Type w) [L.Structure M] [L.Structure N],
          EhrenfeuchtFraisseWin L k (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) →
            (ℒ.Realize M φ ↔ ℒ.Realize N φ) := rfl

/-- **EF-Boundedness Characterization of First-Order Definability** over finite relational `L`. -/
theorem efBounded_firstOrder_definable_iff {L : Language.{u, v}} [L.IsRelational]
    [Finite (Σ l, L.Relations l)] (K : ∀ (M : Type w) [L.Structure M], Prop) :
    (AbstractLogic.firstOrder.{u, v, w}).IsElementaryClass K ↔
      ∃ k : ℕ, ∀ (M N : Type w) [L.Structure M] [L.Structure N],
        EhrenfeuchtFraisseWin L k (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) →
          (K M → K N) := by
  classical
  constructor
  · rintro ⟨ψ, hψ⟩; let ψ' : L.Sentence := ψ
    refine ⟨ψ'.quantifierRank, fun M N _ _ hef hM ↦ (hψ N).mpr ((AbstractLogic.firstOrder_realize
      N ψ').mpr ((sentence_realize_iff_elim0 ψ').mpr
        (((ehrenfeuchtFraisse_finiteVocab_rankEquiv_iff L ψ'.quantifierRank
          (Fin.elim0 : Fin 0 → M) Fin.elim0).mp hef ψ' le_rfl).mp
        ((sentence_realize_iff_elim0 ψ').mp ((AbstractLogic.firstOrder_realize M ψ').mp
          ((hψ M).mp hM))))))⟩
  · rintro ⟨k, hk⟩
    let C : Set (L.HintikkaCode k 0) := {c | ∃ (Q : Type w) (instQ : L.Structure Q),
      @hintikkaCode L _ Q instQ k 0 Fin.elim0 = c ∧ @K Q instQ}
    have : Finite C := Set.toFinite C
    refine ⟨BoundedFormula.iSup fun c : C ↦ c.1.toFormula, fun M instM ↦ ?_⟩
    rw [AbstractLogic.firstOrder_realize, sentence_realize_iff_elim0, BoundedFormula.realize_iSup]
    exact ⟨fun hM ↦ ⟨⟨L.hintikkaCode k (Fin.elim0 : Fin 0 → M), M, instM, rfl, hM⟩,
      (realize_hintikkaRankFormula_iff L k _ _).mpr (ehrenfeuchtFraisseWin_refl L k Fin.elim0)⟩,
      fun ⟨⟨_, Q, instQ, rfl, hQ⟩, hc⟩ ↦ @hk Q M instQ instM
        ((@realize_hintikkaRankFormula_iff L _ _ Q M instQ instM k 0 _ _).mp hc) hQ⟩

/-- Any abstract logic reducible to `AbstractLogic.firstOrder` admits finite EF round bounds. -/
theorem hasFiniteEFRankBound_of_expressivelyLe_firstOrder
    {ℒ : AbstractLogic.{u, v, w, s}} (h : ℒ.ExpressivelyLe AbstractLogic.firstOrder.{u, v, w}) :
    HasFiniteEFRankBound ℒ := fun {_} _ _ φ ↦ by
  obtain ⟨ψ, hψ⟩ := h φ
  obtain ⟨k, hk⟩ := (efBounded_firstOrder_definable_iff (fun M _ ↦ ℒ.Realize M φ)).mp
    ⟨ψ, fun M _ ↦ hψ M⟩
  exact ⟨k, fun M N _ _ hef ↦ ⟨hk M N hef, hk N M (ehrenfeuchtFraisseWin_symm hef)⟩⟩

/-- **Lindstrom-Ehrenfeucht-Fraisse Characterization** for finite-occurrence regular logics. -/
theorem lindstrom_ehrenfeuchtFraisse_characterization
    (ℒ : AbstractLogic.{u, v, w, s}) [ℒ.IsRegular] [ℒ.HasFiniteOccurrence] :
    List.TFAE [RelationallyExpressivelyEquiv ℒ AbstractLogic.firstOrder.{u, v, w},
      RelationallyExpressivelyLe ℒ AbstractLogic.firstOrder.{u, v, w},
      HasFiniteEFRankBound ℒ] := by
  tfae_have 1 → 2 := fun h ↦ h.1
  tfae_have 2 → 1 := fun h ↦
    ⟨h, RelationallyExpressivelyLe.of_expressivelyLe AbstractLogic.IsRegular.firstOrder_le⟩
  tfae_have 2 → 3 := fun hle _ _ _ φ ↦ by
    obtain ⟨ψ, hψ⟩ := hle φ
    obtain ⟨k, hk⟩ := (efBounded_firstOrder_definable_iff (fun M _ ↦ ℒ.Realize M φ)).mp
      ⟨ψ, fun M _ ↦ hψ M⟩
    exact ⟨k, fun M N _ _ hef ↦ ⟨hk M N hef, hk N M (ehrenfeuchtFraisseWin_symm hef)⟩⟩
  tfae_have 3 → 2 := fun hef L hL φ ↦ by
    obtain ⟨F, R, hF, hR, φ₀, hφ₀⟩ := AbstractLogic.HasFiniteOccurrence.exists_finite_sublang φ
    have : Finite F := hF.to_subtype; have : Finite R := hR.to_subtype
    let _ : (symbSublang F R).IsRelational := fun n ↦ ⟨fun f ↦ (hL n).false f.1⟩
    obtain ⟨k, hk⟩ := hef φ₀
    obtain ⟨ψ₀, hψ₀⟩ := (efBounded_firstOrder_definable_iff (L := symbSublang F R)
      (fun M _ ↦ ℒ.Realize M φ₀)).mpr ⟨k, fun M N _ _ hwin ↦ (hk M N hwin).mp⟩
    let ψ₀' : (symbSublang F R).Sentence := ψ₀
    refine ⟨(symbSublangIncl F R).onSentence ψ₀', fun M _ ↦ ?_⟩
    let _ : (symbSublang F R).Structure M := (symbSublangIncl F R).reduct M
    have : (symbSublangIncl F R).IsExpansionOn M := (symbSublangIncl F R).isExpansionOn_reduct M
    rw [hφ₀ M, AbstractLogic.firstOrder_realize, LHom.realize_onSentence,
      ← AbstractLogic.firstOrder_realize]
    exact @hψ₀ M ((symbSublangIncl F R).reduct M)
  tfae_finish

/-- Equivalence form of `lindstrom_ehrenfeuchtFraisse_characterization`. -/
theorem lindstrom_ehrenfeuchtFraisse_iff
    (ℒ : AbstractLogic.{u, v, w, s}) [ℒ.IsRegular] [ℒ.HasFiniteOccurrence] :
    RelationallyExpressivelyEquiv ℒ AbstractLogic.firstOrder.{u, v, w} ↔
      HasFiniteEFRankBound ℒ := (lindstrom_ehrenfeuchtFraisse_characterization ℒ).out 1 3

end LindstromEF

/-! ### 3. Hanf's Sphere-Locality Theorem for Bounded-Degree Structures -/

section HanfLocality

universe u v w w' w''

/-- The Hanf locality radius `r(k)` satisfying `r(0) = 0` and `r(k + 1) = 3 * r(k) + 1`. -/
@[expose] def hanfRadius : ℕ → ℕ | 0 => 0 | k + 1 => 3 * hanfRadius k + 1

/-- Base case `hanfRadius 0 = 0`. -/
@[simp, grind =] theorem hanfRadius_zero : hanfRadius 0 = 0 := rfl

/-- Inductive step `hanfRadius (k + 1) = 3 * hanfRadius k + 1`. -/
@[simp, grind =] theorem hanfRadius_succ (k : ℕ) : hanfRadius (k + 1) = 3 * hanfRadius k + 1 := rfl

/-- `hanfRadius` is monotone. -/
theorem hanfRadius_mono : Monotone hanfRadius := fun _ _ hab ↦ by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (by rw [hanfRadius_succ]; omega)

/-- Upper bound `(d + 1) ^ r` on the cardinality of a radius-`r` Gaifman ball in degree `≤ d`. -/
@[expose] def hanfBallBound (d r : ℕ) : ℕ := (d + 1) ^ r

/-- Definitional unfolding of `hanfBallBound`. -/
theorem hanfBallBound_def (d r : ℕ) : hanfBallBound d r = (d + 1) ^ r := rfl

/-- `hanfBallBound d r` is monotone in `r`. -/
theorem hanfBallBound_mono (d : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    hanfBallBound d r₁ ≤ hanfBallBound d r₂ := Nat.pow_le_pow_right (Nat.succ_pos d) h

/-- Hanf threshold `k * (d + 1) ^ hanfRadius k + 1` for `k`-round EF equivalence. -/
@[expose] def hanfThreshold (k d : ℕ) : ℕ := k * hanfBallBound d (hanfRadius k) + 1

/-- Definitional unfolding of `hanfThreshold`. -/
theorem hanfThreshold_def (k d : ℕ) :
    hanfThreshold k d = k * hanfBallBound d (hanfRadius k) + 1 := rfl

/-- Uniform cardinality bound on Gaifman balls in structures of Gaifman degree at most `d`. -/
theorem encard_gaifmanBall_le (L : Language.{u, v}) {M : Type w} [L.Structure M]
    {d : ℕ} (hd : ∀ x : M, {y : M | (gaifmanGraph L M).Adj x y}.encard ≤ d)
    (u : M) (r : ℕ) : (gaifmanBall L M u r).encard ≤ hanfBallBound d r := by
  classical
  let _ : (gaifmanGraph L M).LocallyFinite := fun v ↦ (Set.finite_of_encard_le_coe (hd v)).fintype
  have hdeg : ∀ v : M, (gaifmanGraph L M).degree v ≤ d := fun v ↦ by
    have hle := (Set.encard_le_coe_iff_finite_ncard_le.mp (hd v)).2
    rwa [show (gaifmanGraph L M).degree v = {y : M | (gaifmanGraph L M).Adj v y}.ncard from by
      rw [SimpleGraph.degree, ← Set.ncard_coe_finset]; congr 1; ext y; simp]
  rw [gaifmanBall_def, ← ((gaifmanGraph L M).finite_metricBall u r).cast_ncard_eq,
    hanfBallBound_def]
  exact Nat.cast_le.mpr ((gaifmanGraph L M).ncard_metricBall_le hdeg u r)

/-- Pointed isomorphism between the closed Gaifman `R`-ball substructures around `x` in `M`
and `y` in `N`, preserving the distinguished center `x ↦ y`. -/
structure PointedBallIso (L : Language.{u, v}) [L.IsRelational]
    (M : Type w) (N : Type w') [L.Structure M] [L.Structure N]
    (x : M) (y : N) (R : ℕ) : Type (max w w') where
  /-- Underlying `L`-isomorphism of closed Gaifman `R`-ball substructures. -/
  toEquiv : gaifmanBallSubstructure L M ![x] R ≃[L] gaifmanBallSubstructure L N ![y] R
  /-- The isomorphism carries the center `x` to the center `y`. -/
  map_center : (toEquiv ⟨x, apply_mem_gaifmanBallSubstructure L M ![x] R 0⟩).1 = y

/-- Extensionality for `PointedBallIso`. -/
@[ext] theorem PointedBallIso.ext {L : Language.{u, v}} [L.IsRelational] {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {x : M} {y : N} {R : ℕ}
    {e₁ e₂ : PointedBallIso L M N x y R} (h : e₁.toEquiv = e₂.toEquiv) : e₁ = e₂ := by
  cases e₁; cases e₂; cases h; rfl

private lemma subIso_symm_apply {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {A : L.Substructure M}
    {B : L.Substructure N} (e : A ≃[L] B) {x : M} (hx : x ∈ A) {y : N} (hy : y ∈ B)
    (h : (e ⟨x, hx⟩).1 = y) : (e.symm ⟨y, hy⟩).1 = x := by
  rw [show (⟨y, hy⟩ : B) = e ⟨x, hx⟩ from Subtype.ext h.symm, e.symm_apply_apply]

/-- Reflexivity of `PointedBallIso`. -/
def PointedBallIso.refl (L : Language.{u, v}) [L.IsRelational]
    (M : Type w) [L.Structure M] (x : M) (R : ℕ) : PointedBallIso L M M x x R :=
  ⟨_root_.FirstOrder.Language.Equiv.refl L (gaifmanBallSubstructure L M ![x] R), rfl⟩

/-- Symmetry of `PointedBallIso`. -/
def PointedBallIso.symm {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {x : M} {y : N} {R : ℕ} (e : PointedBallIso L M N x y R) : PointedBallIso L N M y x R :=
  ⟨e.toEquiv.symm, subIso_symm_apply e.toEquiv _ _ e.map_center⟩

/-- Transitivity of `PointedBallIso`. -/
def PointedBallIso.trans {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} {P : Type w''} [L.Structure M] [L.Structure N] [L.Structure P]
    {x : M} {y : N} {z : P} {R : ℕ}
    (e₁ : PointedBallIso L M N x y R) (e₂ : PointedBallIso L N P y z R) :
    PointedBallIso L M P x z R :=
  ⟨e₂.toEquiv.comp e₁.toEquiv, by
    change (e₂.toEquiv (e₁.toEquiv ⟨x, apply_mem_gaifmanBallSubstructure L M ![x] R 0⟩)).1 = z
    rw [show e₁.toEquiv ⟨x, _⟩ = ⟨y, apply_mem_gaifmanBallSubstructure L N ![y] R 0⟩ from
      Subtype.ext e₁.map_center]; exact e₂.map_center⟩

section
variable {L : Language.{u, v}} [L.IsRelational] {M : Type w} {N : Type w'}
  [L.Structure M] [L.Structure N]
private lemma mem_ballSub_single {x z : M} {r : ℕ} (hz : z ∈ gaifmanBall L M x r) :
    z ∈ gaifmanBallSubstructure L M ![x] r :=
  mem_gaifmanBallSubstructure_iff.mpr ⟨0, by simpa using mem_gaifmanBall_iff.mp hz⟩

private lemma mem_ball_of_ballSub_single {x z : M} {r : ℕ}
    (hz : z ∈ gaifmanBallSubstructure L M ![x] r) : z ∈ gaifmanBall L M x r := by
  obtain ⟨j, hj⟩ := mem_gaifmanBallSubstructure_iff.mp hz; fin_cases j; exact hj

private lemma mem_gaifmanBall_of_substructure_iso {n : ℕ} {a : Fin n → M} {b : Fin n → N} {R r : ℕ}
    (e : gaifmanBallSubstructure L M a R ≃[L] gaifmanBallSubstructure L N b R)
    {u z : M} (i₀ : Fin n) (hu : (gaifmanGraph L M).edist (a i₀) u + r ≤ R)
    (hz : z ∈ gaifmanBall L M u r) :
    z ∈ gaifmanBallSubstructure L M a R ∧
      (e ⟨z, mem_gaifmanBallSubstructure_iff.mpr ⟨i₀,
        (SimpleGraph.edist_triangle.trans (add_le_add le_rfl hz)).trans hu⟩⟩).1 ∈
        gaifmanBall L N (e ⟨u, mem_gaifmanBallSubstructure_iff.mpr
          ⟨i₀, le_trans le_self_add hu⟩⟩).1 r := by
  have hzR := mem_gaifmanBallSubstructure_iff.mpr
    ⟨i₀, (SimpleGraph.edist_triangle.trans (add_le_add le_rfl hz)).trans hu⟩
  have huR := mem_gaifmanBallSubstructure_iff.mpr ⟨i₀, le_trans le_self_add hu⟩
  refine ⟨hzR, mem_gaifmanBall_iff.mpr ((edist_le_edist_inducedSubstructure _ _).trans
    ((PaperLib.FirstOrder.Language.Equiv.edist_gaifmanGraph_eq e ⟨u, huR⟩ ⟨z, hzR⟩).symm ▸ ?_))⟩
  rw [edist_gaifmanBallSubstructure_eq a R ⟨u, huR⟩ ⟨z, hzR⟩
    ⟨i₀, (add_le_add le_rfl hz).trans hu⟩]; exact hz

private lemma edist_map_le_of_substructure_iso {n : ℕ} {a : Fin n → M} {b : Fin n → N} {R : ℕ}
    (e : gaifmanBallSubstructure L M a R ≃[L] gaifmanBallSubstructure L N b R)
    (he : ∀ i : Fin n, (e ⟨a i, apply_mem_gaifmanBallSubstructure L M a R i⟩).1 = b i)
    {u : M} (i₀ : Fin n) (huR : (gaifmanGraph L M).edist (a i₀) u ≤ R) :
    (gaifmanGraph L N).edist (b i₀)
        (e ⟨u, mem_gaifmanBallSubstructure_iff.mpr ⟨i₀, huR⟩⟩).1 ≤
      (gaifmanGraph L M).edist (a i₀) u := by
  have h1 := edist_le_edist_inducedSubstructure
    (S := gaifmanTupleBall L N b R)
    ⟨b i₀, apply_mem_gaifmanBallSubstructure L N b R i₀⟩
    (e ⟨u, mem_gaifmanBallSubstructure_iff.mpr ⟨i₀, huR⟩⟩)
  change (gaifmanGraph L N).edist (b i₀) (e ⟨u, _⟩).1 ≤
    (gaifmanGraph L (gaifmanBallSubstructure L N b R)).edist
      ⟨b i₀, apply_mem_gaifmanBallSubstructure L N b R i₀⟩ (e ⟨u, _⟩) at h1
  rwa [show (⟨b i₀, apply_mem_gaifmanBallSubstructure L N b R i₀⟩ :
      gaifmanBallSubstructure L N b R) = e ⟨a i₀, _⟩ from Subtype.ext (he i₀).symm,
    PaperLib.FirstOrder.Language.Equiv.edist_gaifmanGraph_eq,
    edist_gaifmanBallSubstructure_center_eq a R i₀ _ huR] at h1

private def subIsoOfMaps {A : L.Substructure M} {B : L.Substructure N} (toFun : A → N)
    (invFun : B → M) (hfwd : ∀ z : A, toFun z ∈ B) (hbwd : ∀ w : B, invFun w ∈ A)
    (hleft : ∀ z : A, invFun ⟨toFun z, hfwd z⟩ = z.1)
    (hright : ∀ w : B, toFun ⟨invFun w, hbwd w⟩ = w.1)
    (hrel : ∀ {m : ℕ} (R : L.Relations m) (xs : Fin m → A),
      Structure.RelMap R (fun k ↦ toFun (xs k)) ↔ Structure.RelMap R (fun k ↦ (xs k).1)) :
    A ≃[L] B where
  toFun z := ⟨toFun z, hfwd z⟩; invFun w := ⟨invFun w, hbwd w⟩
  left_inv z := Subtype.ext (hleft z); right_inv w := Subtype.ext (hright w)
  map_fun' f _ := isEmptyElim f; map_rel' {_} R xs := hrel R xs

private def restrictSubIso {A A' : L.Substructure M} {B B' : L.Substructure N}
    (hA : A ≤ A') (hB : B ≤ B') (e : A' ≃[L] B')
    (hfwd : ∀ z (hz : z ∈ A), (e ⟨z, hA hz⟩).1 ∈ B)
    (hbwd : ∀ w (hw : w ∈ B), (e.symm ⟨w, hB hw⟩).1 ∈ A) : A ≃[L] B :=
  subIsoOfMaps (fun z ↦ (e ⟨z.1, hA z.2⟩).1) (fun w ↦ (e.symm ⟨w.1, hB w.2⟩).1)
    (fun z ↦ hfwd z.1 z.2) (fun w ↦ hbwd w.1 w.2)
    (fun z ↦ congrArg Subtype.val (e.symm_apply_apply ⟨z.1, hA z.2⟩))
    (fun w ↦ congrArg Subtype.val (e.apply_symm_apply ⟨w.1, hB w.2⟩))
    (fun R xs ↦ e.map_rel R fun k ↦ ⟨(xs k).1, hA (xs k).2⟩)

private def pointedBallIsoOfBallIso {n : ℕ} {a : Fin n → M} {b : Fin n → N} {R r : ℕ}
    (e : gaifmanBallSubstructure L M a R ≃[L] gaifmanBallSubstructure L N b R)
    (he : ∀ i : Fin n, (e ⟨a i, apply_mem_gaifmanBallSubstructure L M a R i⟩).1 = b i)
    {u : M} (i₀ : Fin n) (hu : (gaifmanGraph L M).edist (a i₀) u + r ≤ R) :
    PointedBallIso L M N u (e ⟨u, mem_gaifmanBallSubstructure_iff.mpr
      ⟨i₀, le_trans le_self_add hu⟩⟩).1 r :=
  let huR := mem_gaifmanBallSubstructure_iff.mpr ⟨i₀, le_trans le_self_add hu⟩
  have hv : (gaifmanGraph L N).edist (b i₀) (e ⟨u, huR⟩).1 + r ≤ R :=
    (add_le_add (edist_map_le_of_substructure_iso e he i₀ (le_trans le_self_add hu)) le_rfl).trans
      hu
  ⟨restrictSubIso
    (fun _ hz ↦ (mem_gaifmanBall_of_substructure_iso e i₀ hu (mem_ball_of_ballSub_single hz)).1)
    (fun _ hw ↦ (mem_gaifmanBall_of_substructure_iso e.symm i₀ hv
      (mem_ball_of_ballSub_single hw)).1) e
    (fun _ hz ↦ mem_ballSub_single
      (mem_gaifmanBall_of_substructure_iso e i₀ hu (mem_ball_of_ballSub_single hz)).2)
    (fun _ hw ↦ mem_ballSub_single (by
      have hm :=
        (mem_gaifmanBall_of_substructure_iso e.symm i₀ hv (mem_ball_of_ballSub_single hw)).2
      rwa [subIso_symm_apply e huR _ rfl] at hm)), rfl⟩
end

/-- Restricting a pointed ball isomorphism from radius `R` to any radius `r ≤ R`. -/
def PointedBallIso.restrict {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {x : M} {y : N} {R r : ℕ} (hr : r ≤ R) (e : PointedBallIso L M N x y R) :
    PointedBallIso L M N x y r :=
  e.map_center ▸ pointedBallIsoOfBallIso e.toEquiv (fun i ↦ by fin_cases i; exact e.map_center)
    0 (by simp [hr] : (gaifmanGraph L M).edist (![x] 0) x + r ≤ R)

/-- Hanf `(R, m)`-equivalence between relational `L`-structures `M` and `N`: every pointed
`R`-ball isomorphism type occurs equally often in `M` and `N` up to threshold `m`. -/
@[expose] def HanfEquiv (L : Language.{u, v}) [L.IsRelational]
    (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] (R m : ℕ) : Prop :=
  (∀ x : M, min ({u : M | Nonempty (PointedBallIso L M M x u R)}.encard) (m : ℕ∞) =
      min ({v : N | Nonempty (PointedBallIso L M N x v R)}.encard) (m : ℕ∞)) ∧
  (∀ y : N, min ({u : M | Nonempty (PointedBallIso L N M y u R)}.encard) (m : ℕ∞) =
      min ({v : N | Nonempty (PointedBallIso L N N y v R)}.encard) (m : ℕ∞))

/-- Definitional unfolding of `HanfEquiv`. -/
theorem hanfEquiv_def (L : Language.{u, v}) [L.IsRelational]
    (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] (R m : ℕ) :
    HanfEquiv L M N R m =
      ((∀ x : M, min ({u : M | Nonempty (PointedBallIso L M M x u R)}.encard) (m : ℕ∞) =
          min ({v : N | Nonempty (PointedBallIso L M N x v R)}.encard) (m : ℕ∞)) ∧
      (∀ y : N, min ({u : M | Nonempty (PointedBallIso L N M y u R)}.encard) (m : ℕ∞) =
          min ({v : N | Nonempty (PointedBallIso L N N y v R)}.encard) (m : ℕ∞))) := rfl

/-- Symmetry of `HanfEquiv`. -/
@[symm]
theorem hanfEquiv_symm {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {R m : ℕ}
    (h : HanfEquiv L M N R m) : HanfEquiv L N M R m := ⟨fun y ↦ (h.2 y).symm, fun x ↦ (h.1 x).symm⟩

/-- Monotonicity of `HanfEquiv` under lowering the counting threshold. -/
theorem hanfEquiv_mono_threshold {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {R m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) (h : HanfEquiv L M N R m₂) : HanfEquiv L M N R m₁ :=
  have step a b (hab : min a (m₂ : ℕ∞) = min b (m₂ : ℕ∞)) : min a (m₁ : ℕ∞) = min b (m₁ : ℕ∞) := by
    rw [← min_eq_right (Nat.cast_le.mpr hm : (m₁ : ℕ∞) ≤ m₂), ← min_assoc, hab, min_assoc]
  ⟨fun x ↦ step _ _ (h.1 x), fun y ↦ step _ _ (h.2 y)⟩

section
variable {L : Language.{u, v}} [L.IsRelational]
private def ballEquivSum (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] (R : ℕ) :
    M ⊕ N → M ⊕ N → Prop
  | .inl x₁, .inl x₂ => Nonempty (PointedBallIso L M M x₁ x₂ R)
  | .inl x₁, .inr y₂ => Nonempty (PointedBallIso L M N x₁ y₂ R)
  | .inr y₁, .inl x₂ => Nonempty (PointedBallIso L N M y₁ x₂ R)
  | .inr y₁, .inr y₂ => Nonempty (PointedBallIso L N N y₁ y₂ R)

private def ballSetoid (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] (R : ℕ) :
    Setoid (M ⊕ N) where
  r := ballEquivSum (L := L) M N R
  iseqv := ⟨fun z ↦ by cases z <;> exact ⟨.refl L _ _ R⟩,
    fun h ↦ by cases ‹M ⊕ N› <;> cases ‹M ⊕ N› <;> exact h.map PointedBallIso.symm,
    fun h₁ h₂ ↦ by
      cases ‹M ⊕ N› <;> cases ‹M ⊕ N› <;> cases ‹M ⊕ N› <;> exact ⟨h₁.some.trans h₂.some⟩⟩

private lemma ballEquivSum_mono {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {R r : ℕ} (hr : r ≤ R) {z₁ z₂ : M ⊕ N} (h : ballEquivSum (L := L) M N R z₁ z₂) :
    ballEquivSum (L := L) M N r z₁ z₂ := by cases z₁ <;> cases z₂ <;> exact h.map (.restrict hr)
end
private lemma min_add_min_enat (a b m : ℕ∞) : min (a + b) m = min (min a m + min b m) m := by
  rcases le_total a m with ha | ha <;> rcases le_total b m with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]
  · simp [min_eq_right hb, le_trans hb le_add_self]
  all_goals simp [min_eq_right ha, le_trans ha le_self_add]

private lemma encard_biUnion_ge_of_subset {Q X : Type*} {U : Q → Set X} {S : Set Q} {F : Finset Q}
    (hdisj : Pairwise (Function.onFun Disjoint U)) (hFS : ↑F ⊆ S) (hU : ∀ q ∈ F, (U q).Nonempty) :
    (F.card : ℕ∞) ≤ (⋃ q ∈ S, U q).encard := by
  classical
  choose f hf using fun q : F ↦ hU q.1 q.2
  rw [show (F.card : ℕ∞) = (Set.univ : Set F).encard from (by
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_coe])]
  exact Set.encard_le_encard_of_injOn (fun q _ ↦ Set.mem_biUnion (hFS q.2) (hf q))
    fun q₁ _ q₂ _ h ↦ by_contra fun hne ↦
      Set.disjoint_left.mp (hdisj (Subtype.coe_ne_coe.mpr hne)) (hf q₁) (h ▸ hf q₂)

private lemma min_biUnion_eq_of_min_eq {Q : Type*} {M : Type w} {N : Type w'}
    (A : Q → Set M) (B : Q → Set N) (S : Set Q) (m : ℕ)
    (hdisjA : Pairwise (Function.onFun Disjoint A)) (hdisjB : Pairwise (Function.onFun Disjoint B))
    (hmin : ∀ q : Q, min (A q).encard (m : ℕ∞) = min (B q).encard (m : ℕ∞)) :
    min (⋃ q ∈ S, A q).encard (m : ℕ∞) = min (⋃ q ∈ S, B q).encard (m : ℕ∞) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
  have hne (q : Q) : (A q).Nonempty ↔ (B q).Nonempty := by
    have hpos : (0 : ℕ∞) < m := Nat.cast_pos.mpr hm
    have hA : (A q).Nonempty ↔ 0 < min (A q).encard (m : ℕ∞) := by
      rw [lt_min_iff, Set.encard_pos, iff_self_and]; exact fun _ ↦ hpos
    have hB : (B q).Nonempty ↔ 0 < min (B q).encard (m : ℕ∞) := by
      rw [lt_min_iff, Set.encard_pos, iff_self_and]; exact fun _ ↦ hpos
    rw [hA, hB, hmin q]
  let S_A : Set Q := {q ∈ S | (A q).Nonempty}; by_cases hinf : S_A.Infinite
  · obtain ⟨F, hFS, hFcard⟩ := hinf.exists_subset_card_eq m
    have hleA := encard_biUnion_ge_of_subset hdisjA (fun q hq ↦ (hFS hq).1) fun q hq ↦ (hFS hq).2
    have hleB := encard_biUnion_ge_of_subset hdisjB (fun q hq ↦ (hFS hq).1)
      fun q hq ↦ (hne q).mp (hFS hq).2
    rw [hFcard] at hleA hleB; rw [min_eq_right hleA, min_eq_right hleB]
  · rw [Set.not_infinite] at hinf; let F : Finset Q := hinf.toFinset
    have eqFA : (⋃ q ∈ S, A q) = ⋃ q ∈ F, A q := by
      ext u; simp only [Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨q, hq, hu⟩ ↦ ⟨q, hinf.mem_toFinset.mpr ⟨hq, ⟨u, hu⟩⟩, hu⟩,
        fun ⟨q, hq, hu⟩ ↦ ⟨q, (hinf.mem_toFinset.mp hq).1, hu⟩⟩
    have eqFB : (⋃ q ∈ S, B q) = ⋃ q ∈ F, B q := by
      ext v; simp only [Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨q, hq, hv⟩ ↦ ⟨q, hinf.mem_toFinset.mpr ⟨hq, (hne q).mpr ⟨v, hv⟩⟩, hv⟩,
        fun ⟨q, hq, hv⟩ ↦ ⟨q, (hinf.mem_toFinset.mp hq).1, hv⟩⟩
    rw [eqFA, eqFB]; induction F using Finset.induction_on with
    | empty => simp
    | @insert q F' hqF' ih =>
      have unA : (⋃ p ∈ insert q F', A p) = A q ∪ ⋃ p ∈ F', A p := by ext; simp
      have unB : (⋃ p ∈ insert q F', B p) = B q ∪ ⋃ p ∈ F', B p := by ext; simp
      have hdA : Disjoint (A q) (⋃ p ∈ F', A p) :=
        Set.disjoint_iUnion₂_right.mpr fun _ hp ↦ hdisjA fun e ↦ hqF' (e ▸ hp)
      have hdB : Disjoint (B q) (⋃ p ∈ F', B p) :=
        Set.disjoint_iUnion₂_right.mpr fun _ hp ↦ hdisjB fun e ↦ hqF' (e ▸ hp)
      rw [unA, unB, Set.encard_union_eq hdA, Set.encard_union_eq hdB,
        min_add_min_enat, min_add_min_enat (B q).encard, hmin q, ih]

/-- Monotonicity of `HanfEquiv` under shrinking the ball radius `r ≤ R` with the same
counting threshold `m`. -/
theorem hanfEquiv_mono_radius {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {R r m : ℕ}
    (hr : r ≤ R) (h : HanfEquiv L M N R m) : HanfEquiv L M N r m := by
  let S := ballSetoid (L := L) M N R; let Q := Quotient S
  let A : Q → Set M := fun q ↦ {u | Quotient.mk S (.inl u) = q}
  let B : Q → Set N := fun q ↦ {v | Quotient.mk S (.inr v) = q}
  have symIff {a b : M ⊕ N} :
      Quotient.mk S a = Quotient.mk S b ↔ ballEquivSum (L := L) M N R b a := by
    rw [Quotient.eq (r := S)]; exact ⟨fun h ↦ S.iseqv.symm h, fun h ↦ S.iseqv.symm h⟩
  have hminQ q : min (A q).encard (m : ℕ∞) = min (B q).encard (m : ℕ∞) :=
    Quotient.inductionOn q fun z ↦ by
      cases z with
      | inl x =>
        rw [show A (Quotient.mk S (.inl x)) =
            {u | Nonempty (PointedBallIso L M M x u R)} from Set.ext fun _ ↦ symIff,
          show B (Quotient.mk S (.inl x)) =
            {v | Nonempty (PointedBallIso L M N x v R)} from Set.ext fun _ ↦ symIff]; exact h.1 x
      | inr y =>
        rw [show A (Quotient.mk S (.inr y)) =
            {u | Nonempty (PointedBallIso L N M y u R)} from Set.ext fun _ ↦ symIff,
          show B (Quotient.mk S (.inr y)) =
            {v | Nonempty (PointedBallIso L N N y v R)} from Set.ext fun _ ↦ symIff]; exact h.2 y
  have hcount (z₀ : M ⊕ N) : min ({u : M | ballEquivSum (L := L) M N r z₀ (.inl u)}.encard)
      (m : ℕ∞) = min ({v : N | ballEquivSum (L := L) M N r z₀ (.inr v)}.encard) (m : ℕ∞) := by
    let SQ : Set Q := {q | Quotient.lift (fun z ↦ ballEquivSum (L := L) M N r z₀ z) (fun _ _ h₁₂ ↦
      propext ⟨fun hz₁ ↦ (ballSetoid (L := L) M N r).iseqv.trans hz₁ (ballEquivSum_mono hr h₁₂),
        fun hz₂ ↦ (ballSetoid (L := L) M N r).iseqv.trans hz₂
          ((ballSetoid (L := L) M N r).iseqv.symm (ballEquivSum_mono hr h₁₂))⟩) q}
    rw [show {u : M | ballEquivSum (L := L) M N r z₀ (.inl u)} = ⋃ q ∈ SQ, A q from by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, SQ, A]
        exact ⟨fun hu ↦ ⟨Quotient.mk S (.inl u), hu, rfl⟩, fun ⟨_, hq, hqu⟩ ↦ by rwa [← hqu] at hq⟩,
      show {v : N | ballEquivSum (L := L) M N r z₀ (.inr v)} = ⋃ q ∈ SQ, B q from by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, SQ, B]
        exact ⟨fun hv ↦ ⟨Quotient.mk S (.inr v), hv, rfl⟩, fun ⟨_, hq, hqv⟩ ↦ by rwa [← hqv] at hq⟩]
    exact min_biUnion_eq_of_min_eq A B SQ m
      (fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂))
      (fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)) hminQ
  exact ⟨fun x ↦ hcount (.inl x), fun y ↦ hcount (.inr y)⟩

private abbrev GB (L : Language.{u, v}) [L.IsRelational] (M : Type w) [L.Structure M]
    {n : ℕ} (a : Fin n → M) (r : ℕ) : L.Substructure M := gaifmanBallSubstructure L M a r

private abbrev TB (L : Language.{u, v}) (M : Type w) [L.Structure M]
    {n : ℕ} (a : Fin n → M) (r : ℕ) : Set M := gaifmanTupleBall L M a r

private lemma apGB {L : Language.{u, v}} [L.IsRelational] {M : Type w} [L.Structure M]
    {n : ℕ} (a : Fin n → M) (r : ℕ) (i : Fin n) : a i ∈ GB L M a r :=
  apply_mem_gaifmanBallSubstructure L M a r i
section
variable {L : Language.{u, v}} [L.IsRelational] {M : Type w} {N : Type w'}
  [L.Structure M] [L.Structure N]
omit [L.IsRelational] in private lemma encard_gaifmanTupleBall_le {d : ℕ}
    (hd : ∀ x : M, {y : M | (gaifmanGraph L M).Adj x y}.encard ≤ d) {n : ℕ}
    (a : Fin n → M) (r : ℕ) : (TB L M a r).encard ≤ (n * hanfBallBound d r : ℕ) := by
  rw [TB, gaifmanTupleBall_def]
  exact (Set.encard_iUnion_le_of_fintype _).trans ((Finset.sum_le_sum fun i _ ↦
    encard_gaifmanBall_le L hd (a i) r).trans_eq (by simp [Finset.sum_const, Nat.cast_mul]))

omit [L.IsRelational] in private lemma not_adj_of_far_ball {n r : ℕ} {a : Fin n → M} {x : M}
    (hx : x ∉ TB L M a (2 * r + 1)) {u v : M}
    (hu : u ∈ TB L M a r) (hv : v ∈ gaifmanBall L M x r) :
    u ≠ v ∧ ¬ (gaifmanGraph L M).Adj u v := by
  obtain ⟨i, hi⟩ := mem_gaifmanTupleBall_iff.mp hu
  have hxv : (gaifmanGraph L M).edist v x ≤ r :=
    SimpleGraph.edist_comm.symm ▸ mem_gaifmanBall_iff.mp hv
  refine ⟨?_, fun hadj ↦ hx (mem_gaifmanTupleBall_iff.mpr ⟨i, SimpleGraph.edist_triangle.trans
    ((add_le_add hi (SimpleGraph.edist_triangle.trans (add_le_add
      (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le hxv))).trans_eq
      (by norm_cast; omega : (r : ℕ∞) + (1 + r) = ((2 * r + 1 : ℕ) : ℕ∞)))⟩)⟩
  rintro rfl; exact hx (mem_gaifmanTupleBall_iff.mpr ⟨i, SimpleGraph.edist_triangle.trans
    ((add_le_add hi hxv).trans (by rw [← Nat.cast_add]; exact Nat.cast_le.mpr (by omega)))⟩)

private lemma mem_snoc_ball_split {n r : ℕ} {a : Fin n → M} {x z : M}
    (hz : z ∈ GB L M (Fin.snoc a x) r) : z ∈ TB L M a r ∨ z ∈ gaifmanBall L M x r := by
  obtain ⟨j, hj⟩ := mem_gaifmanBallSubstructure_iff.mp hz
  exact Fin.lastCases (fun h ↦ Or.inr (mem_gaifmanBall_iff.mpr (by simpa using h)))
    (fun j' h ↦ Or.inl (mem_gaifmanTupleBall_iff.mpr ⟨j', by simpa using h⟩)) j hj

private lemma mem_snoc_left {n r : ℕ} {a : Fin n → M} {x z : M}
    (hz : z ∈ TB L M a r) : z ∈ GB L M (Fin.snoc a x) r :=
  let ⟨j, hj⟩ := mem_gaifmanTupleBall_iff.mp hz
  mem_gaifmanBallSubstructure_iff.mpr ⟨Fin.castSucc j, by simpa using hj⟩

private lemma mem_snoc_right {n r : ℕ} {a : Fin n → M} {x z : M}
    (hz : z ∈ gaifmanBall L M x r) : z ∈ GB L M (Fin.snoc a x) r :=
  mem_gaifmanBallSubstructure_iff.mpr ⟨Fin.last n, by simpa using mem_gaifmanBall_iff.mp hz⟩

private lemma tuple_split_of_far_ball {n r : ℕ} {a : Fin n → M} {x : M}
    (hx : x ∉ TB L M a (2 * r + 1)) {m : ℕ} (R : L.Relations m)
    (ts : Fin m → GB L M (Fin.snoc a x) r) (hrel : Structure.RelMap R (fun k ↦ (ts k).1)) :
    (∀ k : Fin m, (ts k).1 ∈ TB L M a r) ∨ (∀ k : Fin m, (ts k).1 ∈ gaifmanBall L M x r) := by
  by_contra hnot; push Not at hnot; obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := hnot
  obtain ⟨_, hnadj⟩ := not_adj_of_far_ball hx ((mem_snoc_ball_split (ts k₂).2).resolve_right hk₂)
    ((mem_snoc_ball_split (ts k₁).2).resolve_left hk₁)
  exact hnadj ⟨fun h ↦ by
      rw [← h] at hk₁; exact hk₁ ((mem_snoc_ball_split (ts k₂).2).resolve_right hk₂),
    m, R, fun k ↦ (ts k).1, hrel, ⟨k₂, rfl⟩, ⟨k₁, rfl⟩⟩

omit [L.IsRelational] in private lemma relMap_fin0_iff_of_equiv {A : L.Substructure M}
    {B : L.Substructure N} (e : A ≃[L] B) (R : L.Relations 0) :
    Structure.RelMap R (Fin.elim0 : Fin 0 → M) ↔ Structure.RelMap R (Fin.elim0 : Fin 0 → N) := by
  have he0 := e.map_rel R (Fin.elim0 : Fin 0 → A)
  change Structure.RelMap R (fun k ↦ (e (Fin.elim0 k)).1) ↔
    Structure.RelMap R (fun k ↦ ((Fin.elim0 : Fin 0 → A) k).1) at he0
  rwa [Subsingleton.elim (fun k ↦ ((Fin.elim0 : Fin 0 → A) k).1) Fin.elim0,
    Subsingleton.elim (fun k ↦ (e _).1) Fin.elim0, iff_comm] at he0
section
variable {n r : ℕ} {a : Fin n → M} {b : Fin n → N} {x : M} {y : N}
private noncomputable def glueHalf (er : GB L M a r ≃[L] GB L N b r)
    (g : PointedBallIso L M N x y r) (z : GB L M (Fin.snoc a x) r) : N :=
  @dite N (z.1 ∈ TB L M a r) (Classical.propDecidable _) (fun hz ↦ (er ⟨z.1, hz⟩).1)
    (fun hz ↦ (g.toEquiv ⟨z.1, mem_ballSub_single ((mem_snoc_ball_split z.2).resolve_left hz)⟩).1)

private lemma glueHalf_left (er : GB L M a r ≃[L] GB L N b r) (g : PointedBallIso L M N x y r)
    {z : GB L M (Fin.snoc a x) r} (hz : z.1 ∈ TB L M a r) :
    glueHalf er g z = (er ⟨z.1, hz⟩).1 := dite_eq_left hz

private lemma glueHalf_right (hx : x ∉ TB L M a (2 * r + 1)) (er : GB L M a r ≃[L] GB L N b r)
    (g : PointedBallIso L M N x y r) {z : GB L M (Fin.snoc a x) r}
    (hz : z.1 ∈ gaifmanBall L M x r) :
    glueHalf er g z = (g.toEquiv ⟨z.1, mem_ballSub_single hz⟩).1 :=
  dite_eq_right fun ha ↦ (not_adj_of_far_ball hx ha hz).1 rfl

private lemma glueHalf_mem (hx : x ∉ TB L M a (2 * r + 1)) (er : GB L M a r ≃[L] GB L N b r)
    (g : PointedBallIso L M N x y r) (z : GB L M (Fin.snoc a x) r) :
    glueHalf er g z ∈ GB L N (Fin.snoc b y) r :=
  (mem_snoc_ball_split z.2).elim (fun hz ↦ glueHalf_left er g hz ▸ mem_snoc_left (er ⟨z.1, hz⟩).2)
    fun hz ↦ glueHalf_right hx er g hz ▸
      mem_snoc_right (mem_ball_of_ballSub_single (g.toEquiv ⟨z.1, mem_ballSub_single hz⟩).2)

private lemma glueHalf_cancel (hx : x ∉ TB L M a (2 * r + 1)) (hy : y ∉ TB L N b (2 * r + 1))
    (er : GB L M a r ≃[L] GB L N b r) (g : PointedBallIso L M N x y r)
    (z : GB L M (Fin.snoc a x) r) :
    glueHalf er.symm g.symm ⟨glueHalf er g z, glueHalf_mem hx er g z⟩ = z.1 := by
  rcases mem_snoc_ball_split z.2 with hz | hz
  · have hm : glueHalf er g z ∈ TB L N b r := glueHalf_left er g hz ▸ (er ⟨z.1, hz⟩).2
    exact (glueHalf_left er.symm g.symm (z := ⟨glueHalf er g z, glueHalf_mem hx er g z⟩) hm).trans
      (subIso_symm_apply er hz hm (glueHalf_left er g hz).symm)
  · have hm := glueHalf_right hx er g hz ▸
      mem_ball_of_ballSub_single (g.toEquiv ⟨z.1, mem_ballSub_single hz⟩).2
    exact (glueHalf_right hy er.symm g.symm (z := ⟨glueHalf er g z, glueHalf_mem hx er g z⟩)
      hm).trans (subIso_symm_apply g.toEquiv (mem_ballSub_single hz) (mem_ballSub_single hm)
        (glueHalf_right hx er g hz).symm)

private noncomputable def glueDisjointBallIso (hx : x ∉ TB L M a (2 * r + 1))
    (hy : y ∉ TB L N b (2 * r + 1)) (er : GB L M a r ≃[L] GB L N b r)
    (her : ∀ i : Fin n, (er ⟨a i, apGB a r i⟩).1 = b i) (g : PointedBallIso L M N x y r) :
    {h : GB L M (Fin.snoc a x) r ≃[L] GB L N (Fin.snoc b y) r //
      ∀ i : Fin (n + 1), (h ⟨(Fin.snoc a x : Fin (n + 1) → M) i,
          apGB (Fin.snoc a x) r i⟩).1 = (Fin.snoc b y : Fin (n + 1) → N) i} := by
  let toFun := glueHalf er g; let invFun := glueHalf er.symm g.symm
  have hfwd := glueHalf_mem hx er g; have hleft := glueHalf_cancel hx hy er g
  refine ⟨subIsoOfMaps toFun invFun hfwd (glueHalf_mem hy er.symm g.symm) hleft
    (glueHalf_cancel hy hx er.symm g.symm) (fun {m} R ts ↦ ?_), fun i ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | _
    · rw [Subsingleton.elim (fun k ↦ (ts k).1) Fin.elim0,
        Subsingleton.elim (fun k ↦ toFun (ts k)) Fin.elim0]
      exact (relMap_fin0_iff_of_equiv g.toEquiv R).symm
    · have hmapA (hA : ∀ k, (ts k).1 ∈ TB L M a r) :
          (fun k ↦ (er ⟨(ts k).1, hA k⟩).1) = fun k ↦ toFun (ts k) :=
        funext fun k ↦ (glueHalf_left er g (hA k)).symm
      have hmapX (hX : ∀ k, (ts k).1 ∈ gaifmanBall L M x r) :
          (fun k ↦ (g.toEquiv ⟨(ts k).1, mem_ballSub_single (hX k)⟩).1) =
            fun k ↦ toFun (ts k) := funext fun k ↦ (glueHalf_right hx er g (hX k)).symm
      refine ⟨fun hrelN ↦ ?_, fun hrelM ↦ ?_⟩
      · let ws : Fin m → GB L N (Fin.snoc b y) r := fun k ↦ ⟨toFun (ts k), hfwd _⟩
        rcases tuple_split_of_far_ball hy R ws hrelN with hB | hY
        · have hA k : (ts k).1 ∈ TB L M a r := by
            rw [← hleft (ts k), glueHalf_left er.symm g.symm (hB k)]
            exact (er.symm ⟨(ws k).1, hB k⟩).2
          rw [← hmapA hA] at hrelN; exact (er.map_rel R fun k ↦ ⟨(ts k).1, hA k⟩).mp hrelN
        · have hX k : (ts k).1 ∈ gaifmanBall L M x r := by
            rw [← hleft (ts k), glueHalf_right hy er.symm g.symm (hY k)]
            exact mem_ball_of_ballSub_single
              (g.toEquiv.symm ⟨(ws k).1, mem_ballSub_single (hY k)⟩).2
          rw [← hmapX hX] at hrelN
          exact (g.toEquiv.map_rel R fun k ↦ ⟨(ts k).1, mem_ballSub_single (hX k)⟩).mp hrelN
      · rcases tuple_split_of_far_ball hx R ts hrelM with hA | hX
        · rw [← hmapA hA]; exact (er.map_rel R fun k ↦ ⟨(ts k).1, hA k⟩).mpr hrelM
        · rw [← hmapX hX]
          exact (g.toEquiv.map_rel R fun k ↦ ⟨(ts k).1, mem_ballSub_single (hX k)⟩).mpr hrelM
  · refine Fin.lastCases (by
      have hc : (⟨(Fin.snoc a x : Fin (n + 1) → M) (Fin.last n),
          apGB (Fin.snoc a x) r (Fin.last n)⟩ : GB L M (Fin.snoc a x) r) =
          ⟨x, mem_snoc_right (self_mem_gaifmanBall L M x r)⟩ := Subtype.ext (by simp)
      change glueHalf er g _ = _; rw [hc, glueHalf_right hx er g (self_mem_gaifmanBall L M x r)]
      exact g.map_center.trans (by simp)) (fun i' ↦ by
      have ha : (⟨(Fin.snoc a x : Fin (n + 1) → M) i'.castSucc,
          apGB (Fin.snoc a x) r i'.castSucc⟩ : GB L M (Fin.snoc a x) r) =
          ⟨a i', mem_snoc_left (apply_mem_gaifmanTupleBall L M a r i')⟩ := Subtype.ext (by simp)
      change glueHalf er g _ = _
      rw [ha, glueHalf_left er g (apply_mem_gaifmanTupleBall L M a r i')]
      exact (her i').trans (by simp)) i
end
private def restrictBallIso {n R r : ℕ} (hr : r ≤ R) {a : Fin n → M} {b : Fin n → N}
    (e : GB L M a R ≃[L] GB L N b R) (he : ∀ i : Fin n, (e ⟨a i, apGB a R i⟩).1 = b i) :
    {er : GB L M a r ≃[L] GB L N b r // ∀ i : Fin n, (er ⟨a i, apGB a r i⟩).1 = b i} :=
  have hr' : (r : ℕ∞) ≤ R := Nat.cast_le.mpr hr
  ⟨restrictSubIso (gaifmanBallSubstructure_mono a hr) (gaifmanBallSubstructure_mono b hr) e
    (fun _ hz ↦ let ⟨i, hi⟩ := mem_gaifmanBallSubstructure_iff.mp hz
      mem_gaifmanBallSubstructure_iff.mpr ⟨i, by
        have hm := (mem_gaifmanBall_of_substructure_iso e i (by simpa)
          (mem_gaifmanBall_iff.mpr hi)).2
        rw [show (⟨a i, _⟩ : GB L M a R) = ⟨a i, apGB a R i⟩ from rfl, he i] at hm
        exact mem_gaifmanBall_iff.mp hm⟩)
    (fun _ hw ↦ let ⟨i, hi⟩ := mem_gaifmanBallSubstructure_iff.mp hw
      mem_gaifmanBallSubstructure_iff.mpr ⟨i, by
        have hm := (mem_gaifmanBall_of_substructure_iso e.symm i (by simpa)
          (mem_gaifmanBall_iff.mpr hi)).2
        rw [subIso_symm_apply e (apGB a R i) _ (he i)] at hm
        exact mem_gaifmanBall_iff.mp hm⟩), he⟩
section
variable {n r : ℕ} {a : Fin n → M} {b : Fin n → N}
private lemma nearBall_mem_fwd (e : GB L M a (3 * r + 1) ≃[L] GB L N b (3 * r + 1))
    (he : ∀ i : Fin n, (e ⟨a i, apGB a (3 * r + 1) i⟩).1 = b i) {x : M} {y : N} {i₀ : Fin n}
    (hxu : (gaifmanGraph L M).edist (a i₀) x + r ≤ (3 * r + 1 : ℕ))
    (hy : (e ⟨x, mem_gaifmanBallSubstructure_iff.mpr ⟨i₀, le_trans le_self_add hxu⟩⟩).1 = y)
    {z : M} (hz : z ∈ GB L M (Fin.snoc a x) r) :
    ∃ hzR : z ∈ GB L M a (3 * r + 1), (e ⟨z, hzR⟩).1 ∈ GB L N (Fin.snoc b y) r := by
  rcases mem_snoc_ball_split hz with hzA | hzX
  · obtain ⟨j', hj'⟩ := mem_gaifmanTupleBall_iff.mp hzA
    exact ⟨gaifmanTupleBall_mono a (by omega) hzA, mem_snoc_left (mem_gaifmanTupleBall_iff.mpr
      ⟨j', he j' ▸ mem_gaifmanBall_iff.mp (mem_gaifmanBall_of_substructure_iso e j'
        (by simp; norm_cast; omega) (mem_gaifmanBall_iff.mpr hj')).2⟩)⟩
  · have hm := mem_gaifmanBall_of_substructure_iso e i₀ hxu hzX
    exact ⟨hm.1, mem_snoc_right (hy ▸ hm.2)⟩

private noncomputable def nearBallIso (e : GB L M a (3 * r + 1) ≃[L] GB L N b (3 * r + 1))
    (he : ∀ i : Fin n, (e ⟨a i, apGB a (3 * r + 1) i⟩).1 = b i)
    {x : M} (hx : x ∈ TB L M a (2 * r + 1)) :
    let hxR := gaifmanTupleBall_mono a (by omega : 2 * r + 1 ≤ 3 * r + 1) hx
    let y : N := (e ⟨x, hxR⟩).1
    {h : GB L M (Fin.snoc a x) r ≃[L] GB L N (Fin.snoc b y) r //
      ∀ i : Fin (n + 1), (h ⟨(Fin.snoc a x : Fin (n + 1) → M) i,
          apGB (Fin.snoc a x) r i⟩).1 = (Fin.snoc b y : Fin (n + 1) → N) i} := by
  intro hxR y; let i₀ := Classical.choose (mem_gaifmanTupleBall_iff.mp hx)
  have hxu : (gaifmanGraph L M).edist (a i₀) x + r ≤ (3 * r + 1 : ℕ) :=
    (add_le_add (Classical.choose_spec (mem_gaifmanTupleBall_iff.mp hx)) le_rfl).trans_eq
      (by norm_cast; omega)
  have hyu : (gaifmanGraph L N).edist (b i₀) y + r ≤ (3 * r + 1 : ℕ) :=
    (add_le_add (edist_map_le_of_substructure_iso e he i₀ (le_trans le_self_add hxu))
      le_rfl).trans hxu
  have he_symm i := subIso_symm_apply e (apGB a (3 * r + 1) i) (apGB b (3 * r + 1) i) (he i)
  have hx_eq := congrArg Subtype.val (e.symm_apply_apply ⟨x, hxR⟩)
  refine ⟨restrictSubIso (fun _ hz ↦ (nearBall_mem_fwd e he hxu rfl hz).1)
    (fun _ hw ↦ (nearBall_mem_fwd e.symm he_symm hyu hx_eq hw).1) e
    (fun _ hz ↦ (nearBall_mem_fwd e he hxu rfl hz).2)
    (fun _ hw ↦ (nearBall_mem_fwd e.symm he_symm hyu hx_eq hw).2), fun i ↦ Fin.lastCases
      ((congrArg (fun u ↦ (e u).1)
        (Subtype.ext (by simp) : (⟨_, _⟩ : GB L M a (3 * r + 1)) = ⟨x, hxR⟩)).trans (by simp; rfl))
      (fun i' ↦ (congrArg (fun u ↦ (e u).1) (Subtype.ext (by simp) :
          (⟨_, _⟩ : GB L M a (3 * r + 1)) = ⟨a i', apGB a (3 * r + 1) i'⟩)).trans
        ((he i').trans (by simp))) i⟩

private lemma hanf_far_map (e : GB L M a (3 * r + 1) ≃[L] GB L N b (3 * r + 1))
    (he : ∀ i : Fin n, (e ⟨a i, apGB a (3 * r + 1) i⟩).1 = b i) {P : Type*} [L.Structure P]
    {x₀ : P} {u : M} (huB : u ∈ TB L M a (2 * r + 1)) (g : PointedBallIso L P M x₀ u r) :
    let huR := gaifmanTupleBall_mono a (by omega : 2 * r + 1 ≤ 3 * r + 1) huB
    (e ⟨u, huR⟩).1 ∈ TB L N b (2 * r + 1) ∧
      Nonempty (PointedBallIso L P N x₀ (e ⟨u, huR⟩).1 r) := by
  intro huR; obtain ⟨i₀, hi₀⟩ := mem_gaifmanTupleBall_iff.mp huB
  have hle_R : (gaifmanGraph L M).edist (a i₀) u + r ≤ (3 * r + 1 : ℕ) :=
    (add_le_add hi₀ le_rfl).trans_eq (by norm_cast; omega)
  exact ⟨mem_gaifmanTupleBall_iff.mpr ⟨i₀, (edist_map_le_of_substructure_iso e he i₀
    (le_trans hi₀ (Nat.cast_le.mpr (by omega)))).trans hi₀⟩,
    ⟨g.trans (pointedBallIsoOfBallIso e he i₀ hle_R)⟩⟩
end
private lemma hanf_far_choice {k d n j : ℕ} (hnj : n + (j + 1) ≤ k)
    (hdM : ∀ u : M, {v : M | (gaifmanGraph L M).Adj u v}.encard ≤ d)
    (hH : HanfEquiv L M N (hanfRadius k) (hanfThreshold k d)) {a : Fin n → M} {b : Fin n → N}
    (e : GB L M a (hanfRadius (j + 1)) ≃[L] GB L N b (hanfRadius (j + 1)))
    (he : ∀ i : Fin n, (e ⟨a i, apGB a (hanfRadius (j + 1)) i⟩).1 = b i)
    {x : M} (hx : x ∉ TB L M a (2 * hanfRadius j + 1)) :
    ∃ y : N, y ∉ TB L N b (2 * hanfRadius j + 1) ∧
      Nonempty (PointedBallIso L M N x y (hanfRadius j)) := by
  classical
  let r := hanfRadius j
  have hr_le : 2 * r + 1 ≤ hanfRadius (j + 1) := by rw [hanfRadius_succ]; omega
  let B_M := TB L M a (2 * r + 1); let B_N := TB L N b (2 * r + 1)
  let S_M : Set M := {u | Nonempty (PointedBallIso L M M x u r)}
  let S_N : Set N := {v | Nonempty (PointedBallIso L M N x v r)}
  have hcard_inter : (S_M ∩ B_M).encard = (S_N ∩ B_N).encard := by
    rw [Set.inter_comm S_M B_M, Set.inter_comm S_N B_N]
    exact Set.encard_congr
      { toFun := fun u ↦ ⟨(e ⟨u.1, gaifmanTupleBall_mono a hr_le u.2.1⟩).1,
          hanf_far_map e he u.2.1 u.2.2.some⟩
        invFun := fun v ↦ ⟨(e.symm ⟨v.1, gaifmanTupleBall_mono b hr_le v.2.1⟩).1,
          hanf_far_map e.symm (fun i ↦ subIso_symm_apply e _ _ (he i)) v.2.1 v.2.2.some⟩
        left_inv := fun u ↦ Subtype.ext (subIso_symm_apply e
          (gaifmanTupleBall_mono a hr_le u.2.1) _ rfl)
        right_inv := fun v ↦ Subtype.ext (subIso_symm_apply e.symm
          (gaifmanTupleBall_mono b hr_le v.2.1) _ rfl) }
  have hBM_le := encard_gaifmanTupleBall_le hdM a (2 * r + 1)
  have hmul_lt : n * hanfBallBound d (2 * r + 1) + 1 ≤ hanfThreshold k d := by
    have hb1 := hanfBallBound_mono d (hr_le.trans (hanfRadius_mono (by omega : j + 1 ≤ k)))
    have h1B : 1 ≤ hanfBallBound d (hanfRadius k) := by
      rw [hanfBallBound_def]; exact Nat.one_le_pow _ _ (Nat.succ_pos d)
    rw [hanfThreshold_def]; refine (add_le_add (Nat.mul_le_mul_left n hb1) h1B).trans ?_
    rw [← Nat.succ_mul]; exact (Nat.mul_le_mul_right _ (by omega : n + 1 ≤ k)).trans (Nat.le_succ _)
  have hSN_ge : (S_N ∩ B_N).encard + 1 ≤ S_N.encard := (show (S_N ∩ B_N).encard + 1 ≤ min
      S_M.encard (hanfThreshold k d : ℕ∞) from hcard_inter ▸ le_min ((add_le_add le_rfl
        (Order.one_le_iff_ne_zero.mpr ((Set.encard_ne_zero (s := S_M \ B_M)).mpr
          ⟨x, ⟨PointedBallIso.refl L M x r⟩, hx⟩))).trans_eq
        (by rw [add_comm, Set.encard_sdiff_add_encard_inter])) ((add_le_add
        ((Set.encard_le_encard Set.inter_subset_right).trans hBM_le) le_rfl).trans
        (by simpa only [Nat.cast_add, Nat.cast_one] using Nat.cast_le.mpr hmul_lt))).trans
      (((hanfEquiv_mono_radius (hanfRadius_mono (by omega : j ≤ k)) hH).1 x).trans_le
        (min_le_left _ _))
  by_contra hnone; push Not at hnone
  have hdiff0 : (S_N \ B_N).encard = 0 := by
    rw [Set.encard_eq_zero, Set.sdiff_eq_empty]
    exact fun v ⟨g⟩ ↦ by_contra fun hvB ↦ (hnone v hvB).false g
  obtain ⟨c₀, hc₀⟩ := ENat.ne_top_iff_exists.mp (lt_of_le_of_lt (hcard_inter ▸
    (Set.encard_le_encard Set.inter_subset_right).trans hBM_le) (WithTop.coe_lt_top _)).ne
  rw [show S_N.encard = (S_N ∩ B_N).encard by
    rw [← Set.encard_sdiff_add_encard_inter S_N B_N, hdiff0, zero_add], ← hc₀] at hSN_ge
  exact absurd hSN_ge (by norm_cast; omega)

private lemma hanf_step_forth {k d n j : ℕ} (hnj : n + (j + 1) ≤ k)
    (hdM : ∀ u : M, {v : M | (gaifmanGraph L M).Adj u v}.encard ≤ d)
    (hH : HanfEquiv L M N (hanfRadius k) (hanfThreshold k d)) {a : Fin n → M} {b : Fin n → N}
    (e : GB L M a (hanfRadius (j + 1)) ≃[L] GB L N b (hanfRadius (j + 1)))
    (he : ∀ i : Fin n, (e ⟨a i, apGB a (hanfRadius (j + 1)) i⟩).1 = b i) (x : M) :
    ∃ (y : N) (e' : GB L M (Fin.snoc a x) (hanfRadius j) ≃[L]
        GB L N (Fin.snoc b y) (hanfRadius j)),
      ∀ i : Fin (n + 1), (e' ⟨(Fin.snoc a x : Fin (n + 1) → M) i,
          apGB (Fin.snoc a x) (hanfRadius j) i⟩).1 = (Fin.snoc b y : Fin (n + 1) → N) i := by
  by_cases hx : x ∈ TB L M a (2 * hanfRadius j + 1)
  · exact ⟨_, (nearBallIso e he hx).1, (nearBallIso e he hx).2⟩
  · obtain ⟨y, hy, ⟨g⟩⟩ := hanf_far_choice hnj hdM hH e he hx
    obtain ⟨er, her⟩ := restrictBallIso (hanfRadius_mono (Nat.le_succ j)) e he
    obtain ⟨e', he'⟩ := glueDisjointBallIso hx hy er her g; exact ⟨y, e', he'⟩

private lemma hanf_invariant_efWin {k d : ℕ}
    (hdM : ∀ u : M, {v : M | (gaifmanGraph L M).Adj u v}.encard ≤ d)
    (hdN : ∀ v : N, {u : N | (gaifmanGraph L N).Adj v u}.encard ≤ d)
    (hH : HanfEquiv L M N (hanfRadius k) (hanfThreshold k d)) :
    ∀ (j n : ℕ), n + j ≤ k → ∀ (a : Fin n → M) (b : Fin n → N),
      (∃ e : GB L M a (hanfRadius j) ≃[L] GB L N b (hanfRadius j),
        ∀ i : Fin n, (e ⟨a i, apGB a (hanfRadius j) i⟩).1 = b i) →
      EhrenfeuchtFraisseWin L j a b := by
  intro j; induction j with
  | zero =>
    intro n _ a b ⟨e, he⟩; rw [ehrenfeuchtFraisseWin_zero_iff, TauCeti.sameAtomicType_iff]
    refine ⟨fun i j ↦ ⟨fun hij ↦ (he i).symm.trans ((congrArg (fun z ↦ (e z).1)
        (Subtype.ext hij : (⟨a i, _⟩ : GB L M a 0) = ⟨a j, _⟩)).trans (he j)),
      fun hij ↦ congrArg Subtype.val (e.injective (Subtype.ext
        ((he i).trans (hij.trans (he j).symm)) : e ⟨a i, _⟩ = e ⟨a j, _⟩))⟩, fun {m} R f ↦ ?_⟩
    have hrel := (e.map_rel R (fun k ↦ ⟨a (f k), apGB a 0 (f k)⟩)).symm
    change Structure.RelMap R (fun k ↦ a (f k)) ↔
      Structure.RelMap R (fun k ↦ (e ⟨a (f k), apGB a 0 (f k)⟩).1) at hrel
    rwa [show (fun k ↦ (e ⟨a (f k), _⟩).1) = b ∘ f from funext fun k ↦ he (f k)] at hrel
  | succ j ih =>
    intro n hnj a b ⟨e, he⟩; rw [ehrenfeuchtFraisseWin_succ_iff]
    refine ⟨ih n (by omega) a b ⟨(restrictBallIso (hanfRadius_mono (Nat.le_succ j)) e he).1,
      (restrictBallIso (hanfRadius_mono (Nat.le_succ j)) e he).2⟩, fun x ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨y, e', he'⟩ := hanf_step_forth hnj hdM hH e he x
      exact ⟨y, ih (n + 1) (by omega) (Fin.snoc a x) (Fin.snoc b y) ⟨e', he'⟩⟩
    · obtain ⟨x, e', he'⟩ := hanf_step_forth hnj hdN (hanfEquiv_symm hH) e.symm
        (fun i ↦ subIso_symm_apply e _ _ (he i)) y
      exact ⟨x, ih (n + 1) (by omega) (Fin.snoc a x) (Fin.snoc b y)
        ⟨e'.symm, fun i ↦ subIso_symm_apply e' _ _ (he' i)⟩⟩
end
private theorem hanfThreshold_boundedDegree_efEquivalence_aux (L : Language.{u, v})
    [L.IsRelational] {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {k d : ℕ}
    (hdM : ∀ u : M, {v : M | (gaifmanGraph L M).Adj u v}.encard ≤ d)
    (hdN : ∀ v : N, {u : N | (gaifmanGraph L N).Adj v u}.encard ≤ d)
    (hH : HanfEquiv L M N (hanfRadius k) (hanfThreshold k d)) (hrel0 : ∀ R : L.Relations 0,
      Structure.RelMap R (Fin.elim0 : Fin 0 → M) ↔ Structure.RelMap R (Fin.elim0 : Fin 0 → N)) :
    EhrenfeuchtFraisseWin L k (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) :=
  have hM0 (z : GB L M (Fin.elim0 : Fin 0 → M) (hanfRadius k)) : False :=
    Fin.elim0 (mem_gaifmanBallSubstructure_iff.mp z.2).choose
  have hN0 (w : GB L N (Fin.elim0 : Fin 0 → N) (hanfRadius k)) : False :=
    Fin.elim0 (mem_gaifmanBallSubstructure_iff.mp w.2).choose
  hanf_invariant_efWin hdM hdN hH k 0 (zero_add k).le Fin.elim0 Fin.elim0
    ⟨{ toFun := fun z ↦ (hM0 z).elim, invFun := fun w ↦ (hN0 w).elim
       left_inv := fun z ↦ (hM0 z).elim, right_inv := fun w ↦ (hN0 w).elim
       map_fun' := fun f _ ↦ isEmptyElim f, map_rel' := fun {m} R xs ↦ match m with
         | 0 => by
           change Structure.RelMap R (fun p ↦ ((hM0 (xs p)).elim :
               GB L N Fin.elim0 (hanfRadius k)).1) ↔ Structure.RelMap R (fun p ↦ (xs p).1)
           have hL : (fun p ↦ ((hM0 (xs p)).elim :
               GB L N Fin.elim0 (hanfRadius k)).1) = Fin.elim0 := Subsingleton.elim _ _
           rw [hL, Subsingleton.elim (fun p ↦ (xs p).1) Fin.elim0]; exact (hrel0 R).symm
         | _ + 1 => (hM0 (xs 0)).elim }, fun i ↦ i.elim0⟩

/-- **Hanf's Sphere-Locality Theorem (EF Game Form)**: if relational structures `M` (nonempty)
and `N` have Gaifman degree at most `d` and satisfy `HanfEquiv` at radius `hanfRadius k` and
threshold `hanfThreshold k d`, then Duplicator wins the `k`-round Ehrenfeucht-Fraisse game on
`M` and `N`. -/
theorem hanfThreshold_boundedDegree_efEquivalence (L : Language.{u, v}) [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] [Nonempty M] {k d : ℕ}
    (hdM : ∀ u : M, {v : M | (gaifmanGraph L M).Adj u v}.encard ≤ d)
    (hdN : ∀ v : N, {u : N | (gaifmanGraph L N).Adj v u}.encard ≤ d)
    (hH : HanfEquiv L M N (hanfRadius k) (hanfThreshold k d)) :
    EhrenfeuchtFraisseWin L k (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hx₀ : (1 : ℕ∞) ≤ min ({u : M | Nonempty (PointedBallIso L M M x₀ u (hanfRadius k))}.encard)
      (hanfThreshold k d : ℕ∞) :=
    le_min (Order.one_le_iff_ne_zero.mpr (Set.encard_ne_zero.mpr ⟨x₀, ⟨.refl L M x₀ _⟩⟩))
      (by rw [hanfThreshold_def]; exact Nat.cast_le.mpr (Nat.le_add_left 1 _))
  rw [hH.1 x₀] at hx₀
  obtain ⟨y₀, ⟨g⟩⟩ :=
    Set.encard_ne_zero.mp (Order.one_le_iff_ne_zero.mp (hx₀.trans (min_le_left _ _)))
  exact hanfThreshold_boundedDegree_efEquivalence_aux L hdM hdN hH
    (fun R ↦ relMap_fin0_iff_of_equiv g.toEquiv R)

/-- Variant of `hanfThreshold_boundedDegree_efEquivalence` for signatures without `0`-ary
relation symbols, removing the `[Nonempty M]` requirement. -/
theorem hanfThreshold_boundedDegree_efEquivalence_of_isEmpty_zero (L : Language.{u, v})
    [L.IsRelational] [IsEmpty (L.Relations 0)] {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k d : ℕ}
    (hdM : ∀ u : M, {v : M | (gaifmanGraph L M).Adj u v}.encard ≤ d)
    (hdN : ∀ v : N, {u : N | (gaifmanGraph L N).Adj v u}.encard ≤ d)
    (hH : HanfEquiv L M N (hanfRadius k) (hanfThreshold k d)) :
    EhrenfeuchtFraisseWin L k (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) :=
  hanfThreshold_boundedDegree_efEquivalence_aux L hdM hdN hH isEmptyElim

/-- **Hanf's Sphere-Locality Theorem (Bounded-Rank Equivalence Form)**: over a finite relational
signature, if `M` (nonempty) and `N` have Gaifman degree at most `d` and satisfy `HanfEquiv` at
radius `hanfRadius k` and threshold `hanfThreshold k d`, then `M` and `N` satisfy the same
first-order sentences of quantifier rank at most `k`. -/
theorem hanfThreshold_boundedDegree_boundedRankEquiv (L : Language.{u, v}) [L.IsRelational]
    [Finite (Σ l, L.Relations l)] {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    [Nonempty M] {k d : ℕ}
    (hdM : ∀ u : M, {v : M | (gaifmanGraph L M).Adj u v}.encard ≤ d)
    (hdN : ∀ v : N, {u : N | (gaifmanGraph L N).Adj v u}.encard ≤ d)
    (hH : HanfEquiv L M N (hanfRadius k) (hanfThreshold k d)) :
    L.BoundedRankEquiv k (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) :=
  (ehrenfeuchtFraisse_finiteVocab_rankEquiv_iff L k _ _).mp
    (hanfThreshold_boundedDegree_efEquivalence L hdM hdN hH)

end HanfLocality

/-! ### 4. First-Order Non-Definability and Locality Separation Witnesses -/

section NonDefinability

private theorem finite_graph_relations : Finite (Σ l, Language.graph.Relations l) :=
  Finite.of_injective (fun _ ↦ ()) fun ⟨_, .adj⟩ ⟨_, .adj⟩ _ ↦ rfl

private lemma graph_relMap_adj_iff {V : Type*} (G : SimpleGraph V) (R : Language.graph.Relations 2)
    (xs : Fin 2 → V) :
    @Structure.RelMap Language.graph V G.structure 2 R xs ↔ G.Adj (xs 0) (xs 1) := by cases R; rfl

private def graphIsoToLang {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    @_root_.FirstOrder.Language.Equiv Language.graph V W G.structure H.structure :=
  let _ := G.structure; let _ := H.structure
  ⟨e.toEquiv, fun f _ ↦ isEmptyElim f, fun {_} R _ ↦ by cases R; exact e.map_rel_iff⟩

private lemma min_encard_eq_of_forall {α : Type*} (p : α → Prop) {t : ℕ∞}
    (hp : ∀ x, p x) (ht : t ≤ (Set.univ : Set α).encard) : min {x | p x}.encard t = t := by
  rw [Set.eq_univ_iff_forall.mpr hp, min_eq_right ht]

/-- Even cardinality is not first-order definable over finite empty-signature structures. -/
theorem not_fo_definable_even_cardinality :
    ¬ ∃ φ : Language.empty.Sentence,
      ∀ (M : Type) [Fintype M] [Language.empty.Structure M], M ⊨ φ ↔ Even (Fintype.card M) := by
  rintro ⟨φ, hφ⟩; let k := φ.quantifierRank
  let M := Fin (2 * (k + 1)); let N := Fin (2 * (k + 1) + 1)
  let _ : Language.empty.Structure M := ⟨fun f _ ↦ isEmptyElim f, fun R _ ↦ isEmptyElim R⟩
  let _ : Language.empty.Structure N := ⟨fun f _ ↦ isEmptyElim f, fun R _ ↦ isEmptyElim R⟩
  have hbr : Language.empty.BoundedRankEquiv k (Fin.elim0 : Fin 0 → M)
      (Fin.elim0 : Fin 0 → N) := by
    rw [Language.boundedRankEquiv_empty_elim0_iff, ENat.card_eq_coe_fintype_card,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin, Fintype.card_fin,
      min_eq_right (Nat.cast_le.mpr (by omega)), min_eq_right (Nat.cast_le.mpr (by omega))]
  exact (by rw [Fintype.card_fin]; exact Nat.not_even_iff_odd.mpr ⟨k + 1, rfl⟩ :
    ¬ Even (Fintype.card N)) ((hφ N).mp ((sentence_realize_iff_elim0 φ).mpr
      ((hbr φ le_rfl).mp ((sentence_realize_iff_elim0 φ).mp ((hφ M).mpr
        (by rw [Fintype.card_fin]; exact ⟨k + 1, two_mul _⟩))))))

private lemma bot_ball_eq_center {V : Type*} (c z : V) (R : ℕ)
    (hz : z ∈ @gaifmanBallSubstructure Language.graph V
      (⊥ : SimpleGraph V).structure _ 1 ![c] R) : z = c := by
  let _ := (⊥ : SimpleGraph V).structure
  obtain ⟨i, hi⟩ := mem_gaifmanBallSubstructure_iff.mp hz; fin_cases i
  rw [gaifmanGraph_graph_eq] at hi
  change (⊥ : SimpleGraph V).edist c z ≤ R at hi; by_contra hne
  have hnr : ¬ (⊥ : SimpleGraph V).Reachable c z :=
    fun ⟨p⟩ ↦ by cases p with | nil => exact hne rfl | cons h _ => exact h
  exact absurd (SimpleGraph.edist_eq_top_of_not_reachable hnr ▸ hi)
    (not_le_of_gt (WithTop.coe_lt_top R))

private def bot_pointedBallIso {V₁ V₂ : Type*} (x : V₁) (y : V₂) (R : ℕ) :
    @PointedBallIso Language.graph _ V₁ V₂ (⊥ : SimpleGraph V₁).structure
      (⊥ : SimpleGraph V₂).structure x y R :=
  let _ := (⊥ : SimpleGraph V₁).structure; let _ := (⊥ : SimpleGraph V₂).structure
  ⟨subIsoOfMaps (fun _ ↦ y) (fun _ ↦ x)
    (fun _ ↦ apply_mem_gaifmanBallSubstructure Language.graph _ ![y] R 0)
    (fun _ ↦ apply_mem_gaifmanBallSubstructure Language.graph _ ![x] R 0)
    (fun z ↦ (bot_ball_eq_center x z.1 R z.2).symm)
    (fun w ↦ (bot_ball_eq_center y w.1 R w.2).symm)
    fun {_} R' _ ↦ by cases R'; simp [Structure.RelMap], rfl⟩

/-- Even cardinality is not first-order definable over finite simple graphs. -/
theorem not_fo_definable_even_cardinality_graph :
    ¬ ∃ φ : Language.graph.Sentence,
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        @Sentence.Realize Language.graph V G.structure φ ↔ Even (Fintype.card V) := by
  rintro ⟨φ, hφ⟩; let k := φ.quantifierRank
  let V₁ := Fin (2 * (k + 1)); let V₂ := Fin (2 * (k + 1) + 1)
  have _ : Nonempty V₁ := ⟨⟨0, by omega⟩⟩
  let _ := (⊥ : SimpleGraph V₁).structure; let _ := (⊥ : SimpleGraph V₂).structure
  have _ : Finite (Σ l, Language.graph.Relations l) := finite_graph_relations
  have hdeg {V : Type} (v : V) : {u : V | (@gaifmanGraph Language.graph V
      (⊥ : SimpleGraph V).structure).Adj v u}.encard ≤ (0 : ℕ) := by
    rw [gaifmanGraph_graph_eq, show {u | (⊥ : SimpleGraph _).Adj v u} = ∅ from by
      ext; simp, Set.encard_empty]; exact zero_le
  have ht {n} (hn : 2 * (k + 1) ≤ n) :
      (hanfThreshold k 0 : ℕ∞) ≤ (Set.univ : Set (Fin n)).encard := by
    rw [hanfThreshold_def, hanfBallBound_def, Set.encard_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, Nat.zero_add, one_pow, mul_one]; exact Nat.cast_le.mpr (by omega)
  have hH : HanfEquiv Language.graph V₁ V₂ (hanfRadius k) (hanfThreshold k 0) :=
    ⟨fun x ↦ by
      rw [min_encard_eq_of_forall _ (fun u ↦ ⟨bot_pointedBallIso x u _⟩) (ht (by omega)),
        min_encard_eq_of_forall _ (fun v ↦ ⟨bot_pointedBallIso x v _⟩) (ht (by omega))],
     fun y ↦ by
      rw [min_encard_eq_of_forall _ (fun u ↦ ⟨bot_pointedBallIso y u _⟩) (ht (by omega)),
        min_encard_eq_of_forall _ (fun v ↦ ⟨bot_pointedBallIso y v _⟩) (ht (by omega))]⟩
  have hbr := hanfThreshold_boundedDegree_boundedRankEquiv Language.graph hdeg hdeg hH
  exact (by rw [Fintype.card_fin]; exact Nat.not_even_iff_odd.mpr ⟨k + 1, rfl⟩ :
    ¬ Even (Fintype.card V₂)) ((hφ V₂ ⊥).mp ((sentence_realize_iff_elim0 φ).mpr
      ((hbr φ le_rfl).mp ((sentence_realize_iff_elim0 φ).mp ((hφ V₁ ⊥).mpr
        (by rw [Fintype.card_fin]; exact ⟨k + 1, two_mul _⟩))))))

/-- Disjoint union of two finite cycle graphs `C_{m₁}` and `C_{m₂}` on `Fin m₁ ⊕ Fin m₂`. -/
@[expose] def disjointCycleGraph (m₁ m₂ : ℕ) : SimpleGraph (Fin m₁ ⊕ Fin m₂) :=
  SimpleGraph.cycleGraph m₁ ⊕g SimpleGraph.cycleGraph m₂

/-- Definitional unfolding of `disjointCycleGraph`. -/
theorem disjointCycleGraph_def (m₁ m₂ : ℕ) :
    disjointCycleGraph m₁ m₂ = SimpleGraph.cycleGraph m₁ ⊕g SimpleGraph.cycleGraph m₂ := rfl

private lemma cycleGraph_deg_le_two (m : ℕ) (v : Fin m) :
    {w : Fin m | (@gaifmanGraph Language.graph (Fin m)
      (SimpleGraph.cycleGraph m).structure).Adj v w}.encard ≤ 2 := by
  rw [gaifmanGraph_graph_eq]; match m with
  | 0 => exact Fin.elim0 v
  | 1 => rw [show {w : Fin 1 | (SimpleGraph.cycleGraph 1).Adj v w} = ∅ from by
      ext w; simpa using fun h ↦ h.ne (Subsingleton.elim v w), Set.encard_empty]; exact zero_le
  | n + 2 =>
    change ((SimpleGraph.cycleGraph (n + 2)).neighborSet v).encard ≤ 2
    rw [SimpleGraph.cycleGraph_neighborSet]
    exact (Set.encard_insert_le _ _).trans_eq (by rw [Set.encard_singleton, one_add_one_eq_two])

private lemma disjointCycleGraph_deg_le_two (m₁ m₂ : ℕ) (z : Fin m₁ ⊕ Fin m₂) :
    {w : Fin m₁ ⊕ Fin m₂ | (@gaifmanGraph Language.graph (Fin m₁ ⊕ Fin m₂)
      (disjointCycleGraph m₁ m₂).structure).Adj z w}.encard ≤ 2 := by
  rw [gaifmanGraph_graph_eq]; cases z with
  | inl v =>
    have h1 := cycleGraph_deg_le_two m₁ v; rw [gaifmanGraph_graph_eq] at h1
    change ((disjointCycleGraph m₁ m₂).neighborSet (.inl v)).encard ≤ 2
    rw [disjointCycleGraph_def, SimpleGraph.neighborSet_sum_inl]
    exact (Set.encard_image_le _ _).trans h1
  | inr w =>
    have h1 := cycleGraph_deg_le_two m₂ w; rw [gaifmanGraph_graph_eq] at h1
    change ((disjointCycleGraph m₁ m₂).neighborSet (.inr w)).encard ≤ 2
    rw [disjointCycleGraph_def, SimpleGraph.neighborSet_sum_inr]
    exact (Set.encard_image_le _ _).trans h1

private def cycleEmb (k r : ℕ) (hk : 2 * r ≤ k) (i : Fin (2 * r + 1)) : Fin (k + 2) :=
  ⟨i.1, by omega⟩ - ⟨r, by omega⟩

private def cycleIdx (k r : ℕ) (hk : 2 * r ≤ k) (z : Fin (k + 2)) : Fin (2 * r + 1) :=
  if h : (z + ⟨r, by omega⟩).1 < 2 * r + 1 then ⟨_, h⟩ else ⟨0, by omega⟩

private lemma cycleIdx_emb {k r : ℕ} (hk : 2 * r ≤ k) (i : Fin (2 * r + 1)) :
    cycleIdx k r hk (cycleEmb k r hk i) = i :=
  have heq : (cycleEmb k r hk i + ⟨r, by omega⟩).1 = i.1 := by dsimp [cycleEmb]; rw [sub_add_cancel]
  Fin.ext (by dsimp [cycleIdx]; rw [dite_eq_left (heq ▸ i.2)]; exact heq)

private lemma cycleGraph_zero_ball_char {k r : ℕ} (hk : 2 * r ≤ k) :
    cycleEmb k r hk ⟨r, by omega⟩ = 0 ∧
      (∀ i j : Fin (2 * r + 1), (SimpleGraph.cycleGraph (k + 2)).Adj
        (cycleEmb k r hk i) (cycleEmb k r hk j) ↔ i.1 = j.1 + 1 ∨ j.1 = i.1 + 1) ∧
      (∀ u : Fin (k + 2),
        (SimpleGraph.cycleGraph (k + 2)).edist 0 u ≤ r ↔ ∃ i, u = cycleEmb k r hk i) := by
  let φ := cycleEmb k r hk; have hCen : φ ⟨r, by omega⟩ = 0 := sub_self _
  have hsub (p q : Fin (2 * r + 1)) : φ p - φ q = 1 ↔ p.1 = q.1 + 1 := by
    rw [show φ p - φ q = (⟨p.1, by omega⟩ : Fin (k + 2)) - ⟨q.1, by omega⟩ from
      sub_sub_sub_cancel_right _ _ _, sub_eq_iff_eq_add, Fin.ext_iff]
    simp only [Fin.val_add, Fin.val_one]; rw [Nat.mod_eq_of_lt (by omega : 1 + q.1 < k + 2)]; omega
  have hAdj (i j : Fin (2 * r + 1)) : (SimpleGraph.cycleGraph (k + 2)).Adj (φ i) (φ j) ↔
      i.1 = j.1 + 1 ∨ j.1 = i.1 + 1 := by rw [SimpleGraph.cycleGraph_adj, hsub i j, hsub j i]
  have hmem (t : ℕ) (ht : t ≤ r) :
      (SimpleGraph.cycleGraph (k + 2)).edist 0 (φ ⟨r + t, by omega⟩) ≤ t ∧
      (SimpleGraph.cycleGraph (k + 2)).edist 0 (φ ⟨r - t, by omega⟩) ≤ t := by
    induction t with
    | zero => simp [hCen]
    | succ t ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have step {u v : Fin (k + 2)} (hu : (SimpleGraph.cycleGraph (k + 2)).edist 0 u ≤ t)
          (hadj : (SimpleGraph.cycleGraph (k + 2)).Adj u v) :
          (SimpleGraph.cycleGraph (k + 2)).edist 0 v ≤ ((t + 1 : ℕ) : ℕ∞) :=
        SimpleGraph.edist_triangle.trans ((add_le_add hu
          (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le).trans_eq (by norm_cast))
      exact ⟨step ih1
          ((hAdj ⟨r + t, by omega⟩ ⟨r + (t + 1), by omega⟩).mpr (Or.inr (by simp; omega))),
        step ih2 ((hAdj ⟨r - t, by omega⟩ ⟨r - (t + 1), by omega⟩).mpr (Or.inl (by simp; omega)))⟩
  have hwalk : ∀ {w z : Fin (k + 2)} (q : (SimpleGraph.cycleGraph (k + 2)).Walk w z), z = 0 →
      q.length ≤ r → ∃ i : Fin (2 * r + 1), w = φ i ∧ r ≤ i.1 + q.length ∧ i.1 ≤ r + q.length := by
    intro w z q hz hq; induction q with
    | nil => subst hz; exact ⟨⟨r, by omega⟩, hCen.symm, by simp⟩
    | @cons w v _ hadj q' ih =>
      simp only [SimpleGraph.Walk.length_cons] at hq ⊢; obtain ⟨i', hv, h1, h2⟩ := ih hz (by omega)
      have hadj' : w ∈ (SimpleGraph.cycleGraph (k + 2)).neighborSet v := hadj.symm
      rw [SimpleGraph.cycleGraph_neighborSet] at hadj'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hadj'
      rcases hadj' with rfl | rfl
      · have hs1 : (⟨i'.1 - 1, by omega⟩ : Fin (k + 2)) + 1 = ⟨i'.1, by omega⟩ := Fin.ext (by
          rw [Fin.val_add, Fin.val_one]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        refine ⟨⟨i'.1 - 1, by omega⟩, (congrArg (· -
          1) hv).trans ?_, by dsimp; omega, by dsimp; omega⟩
        dsimp only [φ, cycleEmb]; rw [← hs1, add_sub_right_comm, add_sub_cancel_right]
      · have ha1 : (⟨i'.1, by omega⟩ : Fin (k + 2)) + 1 = ⟨i'.1 + 1, by omega⟩ :=
          Fin.ext (by rw [Fin.val_add, Fin.val_one]; dsimp; rw [Nat.mod_eq_of_lt (by omega)])
        refine ⟨⟨i'.1 + 1, by omega⟩, (congrArg (· +
          1) hv).trans ?_, by dsimp; omega, by dsimp; omega⟩
        dsimp only [φ, cycleEmb]; rw [← ha1, sub_add_eq_add_sub]
  refine ⟨hCen, hAdj, fun u ↦ ⟨fun hu ↦ ?_, ?_⟩⟩
  · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_of_lt (lt_of_le_of_lt hu (WithTop.coe_lt_top _)))
    obtain ⟨i, hi, _⟩ := hwalk p.reverse rfl (by simpa [← hp] using hu); exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩; by_cases hir : r ≤ i.1
    · rw [show i = ⟨r + (i.1 - r), by omega⟩ from Fin.ext (by simp; omega)]
      exact (hmem (i.1 - r) (by omega)).1.trans (Nat.cast_le.mpr (by omega))
    · rw [show i = ⟨r - (r - i.1), by omega⟩ from Fin.ext (by simp; omega)]
      exact (hmem (r - i.1) (by omega)).2.trans (Nat.cast_le.mpr (by omega))

private def cycleGraph_zero_pointedBallIso {k₁ k₂ r : ℕ} (hk₁ : 2 * r ≤ k₁) (hk₂ : 2 * r ≤ k₂) :
    @PointedBallIso Language.graph _ (Fin (k₁ + 2)) (Fin (k₂ + 2))
      (SimpleGraph.cycleGraph (k₁ + 2)).structure
      (SimpleGraph.cycleGraph (k₂ + 2)).structure 0 0 r :=
  let _ := (SimpleGraph.cycleGraph (k₁ + 2)).structure
  let _ := (SimpleGraph.cycleGraph (k₂ + 2)).structure
  let ⟨hCen₁, hAdj₁, hBall₁⟩ := cycleGraph_zero_ball_char hk₁
  let ⟨hCen₂, hAdj₂, hBall₂⟩ := cycleGraph_zero_ball_char hk₂
  have hex {k} (hk : 2 * r ≤ k)
      (hB : ∀ u : Fin (k + 2),
        (SimpleGraph.cycleGraph (k + 2)).edist 0 u ≤ r ↔ ∃ i, u = cycleEmb k r hk i)
      z (hz : z ∈ @gaifmanBallSubstructure Language.graph (Fin (k + 2))
        (SimpleGraph.cycleGraph (k + 2)).structure _ 1 ![0] r) : ∃ i, z = cycleEmb k r hk i := by
    let _ := (SimpleGraph.cycleGraph (k + 2)).structure
    exact (hB z).mp (by simpa [gaifmanGraph_graph_eq] using
      mem_gaifmanBall_iff.mp (mem_ball_of_ballSub_single hz))
  have ofEmb {k} (hk : 2 * r ≤ k)
      (hB : ∀ u : Fin (k + 2),
        (SimpleGraph.cycleGraph (k + 2)).edist 0 u ≤ r ↔ ∃ i, u = cycleEmb k r hk i)
      (i : Fin (2 * r + 1)) : cycleEmb k r hk i ∈ @gaifmanBallSubstructure Language.graph
        (Fin (k + 2)) (SimpleGraph.cycleGraph (k + 2)).structure _ 1 ![0] r := by
    let _ := (SimpleGraph.cycleGraph (k + 2)).structure
    exact mem_ballSub_single (mem_gaifmanBall_iff.mpr
      (by rw [gaifmanGraph_graph_eq]; exact (hB _).mpr ⟨_, rfl⟩))
  ⟨subIsoOfMaps (fun z ↦ cycleEmb k₂ r hk₂ (cycleIdx k₁ r hk₁ z.1))
    (fun w ↦ cycleEmb k₁ r hk₁ (cycleIdx k₂ r hk₂ w.1))
    (fun _ ↦ ofEmb hk₂ hBall₂ _) (fun _ ↦ ofEmb hk₁ hBall₁ _)
    (fun z ↦ by obtain ⟨i, hi⟩ := hex hk₁ hBall₁ z.1 z.2; rw [hi, cycleIdx_emb, cycleIdx_emb])
    (fun w ↦ by obtain ⟨j, hj⟩ := hex hk₂ hBall₂ w.1 w.2; rw [hj, cycleIdx_emb, cycleIdx_emb])
    fun {_} R xs ↦ by
      cases R; obtain ⟨i, hi⟩ := hex hk₁ hBall₁ (xs 0).1 (xs 0).2
      obtain ⟨j, hj⟩ := hex hk₁ hBall₁ (xs 1).1 (xs 1).2
      change (SimpleGraph.cycleGraph (k₂ + 2)).Adj _ _ ↔ (SimpleGraph.cycleGraph (k₁ + 2)).Adj _ _
      dsimp only; rw [hi, hj, cycleIdx_emb, cycleIdx_emb, hAdj₂, hAdj₁],
    by change cycleEmb k₂ r hk₂ (cycleIdx k₁ r hk₁ 0) = 0; rw [← hCen₁, cycleIdx_emb, hCen₂]⟩

private def pointIsoOfLangEquiv (L : Language) [L.IsRelational] {M N : Type*}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) (x : M) (r : ℕ) :
    PointedBallIso L M N x (e x) r :=
  ⟨(show e ∘ ![x] = ![e x] from funext fun i ↦ by fin_cases i; rfl) ▸
      PaperLib.FirstOrder.Language.Equiv.gaifmanBallSubstructureIso e ![x] r, by
    have h1 : ∀ {b : Fin 1 → N} (hb : e ∘ ![x] = b), b 0 = e x → ((hb ▸
        PaperLib.FirstOrder.Language.Equiv.gaifmanBallSubstructureIso e ![x] r)
        ⟨x, apply_mem_gaifmanBallSubstructure L M ![x] r 0⟩).1 = b 0 := by
      rintro b rfl _
      exact PaperLib.FirstOrder.Language.Equiv.gaifmanBallSubstructureIso_apply e ![x] r _
    exact h1 (funext fun i ↦ by fin_cases i; rfl) rfl⟩

private def cycleGraph_rot_pointedBallIso {k : ℕ} (r : ℕ) (v : Fin (k + 2)) :
    @PointedBallIso Language.graph _ (Fin (k + 2)) (Fin (k + 2))
      (SimpleGraph.cycleGraph (k + 2)).structure
      (SimpleGraph.cycleGraph (k + 2)).structure 0 v r :=
  let _ := (SimpleGraph.cycleGraph (k + 2)).structure
  let gIso : SimpleGraph.cycleGraph (k + 2) ≃g SimpleGraph.cycleGraph (k + 2) :=
    ⟨_root_.Equiv.addRight v, by simp [SimpleGraph.cycleGraph_adj]⟩
  (zero_add v : graphIsoToLang gIso 0 = v) ▸
    pointIsoOfLangEquiv Language.graph (graphIsoToLang gIso) 0 r

private lemma sum_inl_edist {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    ∀ {x₀ z : V ⊕ W} (p : (G ⊕g H).Walk x₀ z) {v : V}, x₀ = .inl v →
      ∃ u : V, z = .inl u ∧ G.edist v u ≤ p.length := by
  intro x₀ z p; induction p with
  | nil => rintro v rfl; exact ⟨v, rfl, by simp⟩
  | @cons _ y _ hadj q ih =>
    rintro v rfl; cases y with
    | inr _ => exact (SimpleGraph.not_adj_sum_inl_inr _ _ hadj).elim
    | inl _ =>
      obtain ⟨u, rfl, hq⟩ := ih rfl
      exact ⟨u, rfl, SimpleGraph.edist_triangle.trans ((add_le_add
        (SimpleGraph.edist_eq_one_iff_adj.mpr (SimpleGraph.sum_adj_inl.mp hadj)).le hq).trans
        (by simp; norm_cast; omega))⟩

private noncomputable def sum_inl_pointedBallIso {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (r : ℕ) :
    @PointedBallIso Language.graph _ V (V ⊕ W) G.structure (G ⊕g H).structure v (.inl v) r := by
  let _ := G.structure; let _ := (G ⊕g H).structure
  have hmem : ∀ z ∈ gaifmanBallSubstructure Language.graph (V ⊕ W) ![.inl v] r,
      ∃ u : V, z = .inl u ∧ u ∈ gaifmanBallSubstructure Language.graph V ![v] r := fun z hz ↦ by
    have hj := mem_gaifmanBall_iff.mp (mem_ball_of_ballSub_single hz)
    rw [gaifmanGraph_graph_eq] at hj
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_of_lt (lt_of_le_of_lt hj (WithTop.coe_lt_top _)))
    obtain ⟨u, rfl, hu⟩ := sum_inl_edist G H p rfl
    exact ⟨u, rfl, mem_ballSub_single (mem_gaifmanBall_iff.mpr
      (by rw [gaifmanGraph_graph_eq]; exact hu.trans (hp ▸ hj)))⟩
  let invFun (z : gaifmanBallSubstructure Language.graph (V ⊕ W) ![.inl v] r) : V :=
    Classical.choose (hmem z.1 z.2)
  have hinv_eq (z : gaifmanBallSubstructure Language.graph (V ⊕ W) ![.inl v] r) :
      z.1 = .inl (invFun z) := (Classical.choose_spec (hmem z.1 z.2)).1
  exact ⟨subIsoOfMaps (fun u ↦ .inl u.1) invFun (fun u ↦ mem_ballSub_single
      (mem_gaifmanBall_iff.mpr (by
        have hj := mem_gaifmanBall_iff.mp (mem_ball_of_ballSub_single u.2)
        rw [gaifmanGraph_graph_eq] at hj ⊢
        exact ((SimpleGraph.Embedding.sumInl (G := G) (H := H)).toHom.edist_le v u.1).trans hj)))
    (fun z ↦ (Classical.choose_spec (hmem z.1 z.2)).2)
    (fun u ↦ Sum.inl.inj (hinv_eq _).symm) (fun z ↦ (hinv_eq z).symm) fun {_} R _ ↦ by
      cases R; change (G ⊕g H).Adj (.inl _) (.inl _) ↔
        G.Adj _ _; exact SimpleGraph.sum_adj_inl, rfl⟩

private noncomputable def sum_inr_pointedBallIso {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) (w : W) (r : ℕ) :
    @PointedBallIso Language.graph _ W (V ⊕ W) H.structure (G ⊕g H).structure w (.inr w) r :=
  let _ := H.structure; let _ := (G ⊕g H).structure; let _ := (H ⊕g G).structure
  (sum_inl_pointedBallIso H G w r).trans (pointIsoOfLangEquiv Language.graph
    (graphIsoToLang (SimpleGraph.Iso.sumComm (G := H) (H := G))) (.inl w) r)

private lemma hanfEquiv_cycle_vs_disjoint {m₁ m₂ n r t : ℕ}
    (hm₁ : 2 * r + 2 ≤ m₁) (hm₂ : 2 * r + 2 ≤ m₂) (hn : 2 * r + 2 ≤ n)
    (htm : t ≤ m₁ + m₂) (htn : t ≤ n) :
    @HanfEquiv Language.graph _ (Fin m₁ ⊕ Fin m₂) (Fin n)
      (disjointCycleGraph m₁ m₂).structure (SimpleGraph.cycleGraph n).structure r t := by
  obtain ⟨k₁, rfl⟩ : ∃ k₁, m₁ = k₁ + 2 := ⟨m₁ - 2, by omega⟩
  obtain ⟨k₂, rfl⟩ : ∃ k₂, m₂ = k₂ + 2 := ⟨m₂ - 2, by omega⟩
  obtain ⟨k₃, rfl⟩ : ∃ k₃, n = k₃ + 2 := ⟨n - 2, by omega⟩
  let _ := (disjointCycleGraph (k₁ + 2) (k₂ + 2)).structure
  let _ := (SimpleGraph.cycleGraph (k₃ + 2)).structure
  let _ := (SimpleGraph.cycleGraph (k₁ + 2)).structure
  let _ := (SimpleGraph.cycleGraph (k₂ + 2)).structure
  have hAll (z : Fin (k₁ + 2) ⊕ Fin (k₂ + 2)) (w : Fin (k₃ + 2)) :
      Nonempty (PointedBallIso Language.graph _ _ z w r) := by
    have p2 := cycleGraph_rot_pointedBallIso r w; cases z with
    | inl v => exact ⟨(sum_inl_pointedBallIso _ _ v r).symm.trans ((cycleGraph_rot_pointedBallIso
        r v).symm.trans ((cycleGraph_zero_pointedBallIso (by omega) (by omega)).trans p2))⟩
    | inr u => exact ⟨(sum_inr_pointedBallIso _ _ u r).symm.trans ((cycleGraph_rot_pointedBallIso
        r u).symm.trans ((cycleGraph_zero_pointedBallIso (by omega) (by omega)).trans p2))⟩
  have htM : (t : ℕ∞) ≤ (Set.univ : Set (Fin (k₁ + 2) ⊕ Fin (k₂ + 2))).encard := by
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]; exact Nat.cast_le.mpr htm
  have htN : (t : ℕ∞) ≤ (Set.univ : Set (Fin (k₃ + 2))).encard := by
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact Nat.cast_le.mpr htn
  exact ⟨fun x ↦ by
      rw [min_encard_eq_of_forall _ (fun u ↦ ⟨(hAll x 0).some.trans (hAll u 0).some.symm⟩) htM,
        min_encard_eq_of_forall _ (fun v ↦ hAll x v) htN],
    fun y ↦ by
      rw [min_encard_eq_of_forall _ (fun u ↦ ⟨(hAll u y).some.symm⟩) htM,
        min_encard_eq_of_forall _ (fun v ↦ ⟨(hAll (.inl 0) y).some.symm.trans
          (hAll (.inl 0) v).some⟩) htN]⟩

/-- Graph connectivity is not first-order definable over finite simple graphs. -/
theorem not_fo_definable_graph_connected :
    ¬ ∃ φ : Language.graph.Sentence,
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        @Sentence.Realize Language.graph V G.structure φ ↔ G.Connected := by
  rintro ⟨φ, hφ⟩; let k := φ.quantifierRank; let s := 2 * hanfRadius k + 2 + hanfThreshold k 2
  let M := Fin s ⊕ Fin s; let N := Fin (2 * s); have _ : Nonempty M := ⟨.inl ⟨0, by omega⟩⟩
  have _ : Finite (Σ l, Language.graph.Relations l) := finite_graph_relations
  let _ := (disjointCycleGraph s s).structure; let _ := (SimpleGraph.cycleGraph (2 * s)).structure
  have hH := hanfEquiv_cycle_vs_disjoint (m₁ := s) (m₂ := s) (n := 2 * s) (r := hanfRadius k)
    (t := hanfThreshold k 2) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hbr := hanfThreshold_boundedDegree_boundedRankEquiv Language.graph
    (disjointCycleGraph_deg_le_two s s) (cycleGraph_deg_le_two (2 * s)) hH
  have hConn : (SimpleGraph.cycleGraph (2 * s)).Connected := by
    rw [show 2 * s = (2 * s - 1) + 1 from by omega]; exact SimpleGraph.connected_cycleGraph_add_one
  have _ : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  exact SimpleGraph.not_connected_sum ((hφ M (disjointCycleGraph s s)).mp
    ((sentence_realize_iff_elim0 φ).mpr ((hbr φ le_rfl).mpr
      ((sentence_realize_iff_elim0 φ).mp ((hφ N (SimpleGraph.cycleGraph (2 * s))).mpr hConn)))))

private def fourCycleSentence : Language.graph.Sentence :=
  let x : Fin 4 → Language.graph.Term (Empty ⊕ Fin 4) := fun i ↦ Term.var (.inr i)
  (∼(x 0 =' x 2) ⊓ ∼(x 1 =' x 3) ⊓ Language.adj.boundedFormula₂ (x 0) (x 1) ⊓
    Language.adj.boundedFormula₂ (x 1) (x 2) ⊓ Language.adj.boundedFormula₂ (x 2) (x 3) ⊓
    Language.adj.boundedFormula₂ (x 3) (x 0)).exs

private lemma quantifierRank_fourCycleSentence : fourCycleSentence.quantifierRank = 4 := by
  simp [fourCycleSentence, BoundedFormula.quantifierRank_exs, BoundedFormula.quantifierRank_inf,
    BoundedFormula.quantifierRank_not, Relations.boundedFormula₂]

private lemma cycleGraph_eight_no_fourCycle :
    ¬ @Sentence.Realize Language.graph (Fin 8) (SimpleGraph.cycleGraph 8).structure
      fourCycleSentence := by
  let _ := (SimpleGraph.cycleGraph 8).structure
  dsimp only [fourCycleSentence]; rw [Sentence.Realize, BoundedFormula.realize_exs]
  rintro ⟨xs, hxs⟩
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inr,
    graph_relMap_adj_iff, Matrix.cons_val_zero, Matrix.cons_val_one] at hxs
  rcases hxs with ⟨⟨⟨⟨⟨h02, h13⟩, ha01⟩, ha12⟩, ha23⟩, ha30⟩
  have sh {u v : Fin 8} (h : (SimpleGraph.cycleGraph 8).Adj u v) :
      (SimpleGraph.cycleGraph 8).Adj (u - xs 0) (v - xs 0) := by
    simpa only [SimpleGraph.cycleGraph_adj, sub_sub_sub_cancel_right] using h
  have hdec : ∀ a b c : Fin 8, ¬ (0 ≠ b ∧ a ≠ c ∧ (SimpleGraph.cycleGraph 8).Adj 0 a ∧
      (SimpleGraph.cycleGraph 8).Adj a b ∧ (SimpleGraph.cycleGraph 8).Adj b c ∧
      (SimpleGraph.cycleGraph 8).Adj c 0) := by decide
  exact hdec (xs 1 - xs 0) (xs 2 - xs 0) (xs 3 - xs 0)
    ⟨fun h ↦ h02 (sub_eq_zero.mp h.symm).symm, fun h ↦ h13 (sub_left_injective h),
      by simpa only [sub_self] using sh ha01, sh ha12, sh ha23,
      by simpa only [sub_self] using sh ha30⟩

/-- Explicit nontrivial witness of Hanf sphere-locality versus higher-round distinguishability:
the connected `8`-cycle and the disjoint union of two `4`-cycles are `2`-regular, satisfy
`HanfEquiv` at radius `1` and threshold `hanfThreshold 1 2`, hence agree on `1`-round
Ehrenfeucht-Fraisse games, yet fail to agree on `4`-round Ehrenfeucht-Fraisse games. -/
theorem exists_nontrivial_ef_hanf_locality :
    ∃ (M N : Type) (_ : Fintype M) (_ : Fintype N) (_ : Nontrivial M) (_ : Nontrivial N)
      (instM : Language.graph.Structure M) (instN : Language.graph.Structure N),
      (∀ u : M, {v : M | (@gaifmanGraph Language.graph M instM).Adj u v}.encard ≤ 2) ∧
      (∀ u : N, {v : N | (@gaifmanGraph Language.graph N instN).Adj u v}.encard ≤ 2) ∧
      @HanfEquiv Language.graph _ M N instM instN (hanfRadius 1) (hanfThreshold 1 2) ∧
      @EhrenfeuchtFraisseWin Language.graph _ M N instM instN 1 0 Fin.elim0 Fin.elim0 ∧
      ¬ @EhrenfeuchtFraisseWin Language.graph _ M N instM instN 4 0 Fin.elim0 Fin.elim0 := by
  let M := Fin 4 ⊕ Fin 4; let N := Fin 8
  let instM := (disjointCycleGraph 4 4).structure
  let instN := (SimpleGraph.cycleGraph 8).structure
  have hH : @HanfEquiv Language.graph _ M N instM instN (hanfRadius 1) (hanfThreshold 1 2) :=
    hanfEquiv_cycle_vs_disjoint (m₁ := 4) (m₂ := 4) (n := 8) (r := hanfRadius 1)
      (t := hanfThreshold 1 2) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hef1 : @EhrenfeuchtFraisseWin Language.graph _ M N instM instN 1 0 Fin.elim0 Fin.elim0 :=
    @hanfThreshold_boundedDegree_efEquivalence Language.graph _ M N instM instN ⟨.inl 0⟩ 1 2
      (disjointCycleGraph_deg_le_two 4 4) (cycleGraph_deg_le_two 8) hH
  have hM_sat : @Sentence.Realize Language.graph M instM fourCycleSentence := by
    let _ := instM; dsimp only [fourCycleSentence]
    rw [Sentence.Realize, BoundedFormula.realize_exs]; refine ⟨fun i ↦ .inl i, ?_⟩
    simp only [BoundedFormula.realize_inf, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inr,
      graph_relMap_adj_iff, Matrix.cons_val_zero, Matrix.cons_val_one, disjointCycleGraph_def,
      SimpleGraph.sum_adj_inl, SimpleGraph.cycleGraph_adj]; decide
  have hne4 :
      ¬ @EhrenfeuchtFraisseWin Language.graph _ M N instM instN 4 0 Fin.elim0 Fin.elim0 := by
    intro hef4; have _ : Finite (Σ l, Language.graph.Relations l) := finite_graph_relations
    have hbr := (@ehrenfeuchtFraisse_finiteVocab_rankEquiv_iff Language.graph _ _ M N instM instN 4
      0 Fin.elim0 Fin.elim0).mp hef4
    exact cycleGraph_eight_no_fourCycle ((sentence_realize_iff_elim0 fourCycleSentence).mpr
      ((hbr fourCycleSentence (by rw [quantifierRank_fourCycleSentence])).mp
        ((sentence_realize_iff_elim0 fourCycleSentence).mp hM_sat)))
  exact ⟨M, N, inferInstance, inferInstance, ⟨⟨.inl 0, .inr 0, by decide⟩⟩, ⟨⟨0, 1, by decide⟩⟩,
    instM, instN, disjointCycleGraph_deg_le_two 4 4, cycleGraph_deg_le_two 8, hH, hef1, hne4⟩

end NonDefinability

end PaperLib.Logic.ReedyTriposLindstrom
