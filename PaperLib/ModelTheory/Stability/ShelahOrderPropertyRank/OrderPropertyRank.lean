module

public import PaperLib.ModelTheory.Classification.Nip
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.ENat.Lattice

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Order
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shelah Stability, Order Property, Local 2-Rank, and Definable Types

This module develops local stability theory for partitioned first-order formulas
`φ : L.Formula (α ⊕ β)` over a structure `M` under standard Lean axioms, building directly on
`FirstOrder.Language.Formula.HasLocalTwoRankAtLeast`, `FirstOrder.Language.Formula.HasIPIn`, and
`FirstOrder.Language.Formula.IsStableIn`. It connects finite `k`-ladders, the order property,
strict order chains (`HasStrictOrderProperty`), the independence property (`HasIPIn`), Boolean
closure via finite two-color Ramsey theory (`Nat.ramseyTwo`, `Finset.exists_monochromatic_subset`),
Shelah's local `2`-rank `R(X, φ, 2)`, Sauer–Shelah type-counting bounds, uniform majority-vote and
minimal-rank definability of `φ`-types, and positive and negative instantiation witnesses.

## Main declarations

* `FirstOrder.Language.Formula.HasKLadder`, `FirstOrder.Language.Formula.HasOrderProperty`,
  `FirstOrder.Language.Formula.IsFinitelyStable`,
  `FirstOrder.Language.Formula.IsFinitelyStable.isStableIn`,
  `FirstOrder.Language.Formula.ladderIndex`,
  `FirstOrder.Language.Formula.ladderIndex_finite_iff_isFinitelyStable`: `k`-ladders, the order
  property, finite formula stability, and ladder index.
* `FirstOrder.Language.Formula.HasStrictOrderProperty`,
  `FirstOrder.Language.Formula.HasStrictOrderProperty.hasOrderProperty`,
  `FirstOrder.Language.Formula.HasIPIn.hasOrderProperty`,
  `FirstOrder.Language.Formula.IsFinitelyStable.isNIPIn`: strict order and independence properties
  implying the order property.
* `Nat.ramseyTwo`, `Finset.exists_monochromatic_subset`,
  `FirstOrder.Language.Formula.isFinitelyStable_not`,
  `FirstOrder.Language.Formula.isFinitelyStable_sup`,
  `FirstOrder.Language.Formula.isFinitelyStable_inf`,
  `FirstOrder.Language.Formula.isFinitelyStable_imp`: finite Ramsey theory and Boolean closure of
  finitely stable formulas.
* `FirstOrder.Language.Formula.shelahTwoRank`,
  `FirstOrder.Language.Formula.shelahTwoRank_binaryTree_bound`,
  `FirstOrder.Language.Formula.isFinitelyStable_iff_shelahTwoRank_lt_top`: Shelah `2`-rank directly
  over `FirstOrder.Language.Formula.HasLocalTwoRankAtLeast`.
* `FirstOrder.Language.Formula.realizedPhiTypes`,
  `FirstOrder.Language.Formula.card_realizedPhiTypes_le_sum_choose`,
  `FirstOrder.Language.Formula.card_realizedPhiTypes_le_pow`,
  `FirstOrder.Language.Formula.card_realizedPhiTypes_le_exp_pow`: Sauer–Shelah bounds.
* `FirstOrder.Language.Formula.phiType_definable_by_majorityVote`,
  `FirstOrder.Language.Formula.phiType_definable_by_minRank`: uniform definability of finitely
  satisfiable `φ`-types.
* Positive witnesses on equivalence relations and abelian groups, and negative witnesses on
  `(ℤ, ≤)` and `(ℕ, bit)` in `FirstOrder.Language`.
-/

public section

universe u v u₁ u₂ w

/-! ### Section 1: Partitioned Formulas, `k`-Ladders, Order Property, SOP, and IP -/

namespace FirstOrder.Language.Formula

section OrderProperty

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- A partitioned formula `φ : L.Formula (α ⊕ β)` has a `k`-ladder in `M` if there exist tuples
`a : Fin k → α → M` and `b : Fin k → β → M` such that `M ⊨ φ(a i, b j) ↔ i ≤ j`. -/
def HasKLadder (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] (k : ℕ) : Prop :=
  ∃ (a : Fin k → α → M) (b : Fin k → β → M),
    ∀ i j : Fin k, φ.Realize (Sum.elim (a i) (b j)) ↔ i ≤ j

/-- Definitional equality for `HasKLadder`. -/
theorem hasKLadder_def (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] (k : ℕ) :
    φ.HasKLadder M k = ∃ (a : Fin k → α → M) (b : Fin k → β → M),
      ∀ i j : Fin k, φ.Realize (Sum.elim (a i) (b j)) ↔ i ≤ j := by rfl

/-- Unfolding characterization of `HasKLadder`. -/
@[simp, grind =] theorem hasKLadder_iff {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {k : ℕ} : φ.HasKLadder M k ↔ ∃ (a : Fin k → α → M) (b : Fin k → β → M),
      ∀ i j : Fin k, φ.Realize (Sum.elim (a i) (b j)) ↔ i ≤ j := Iff.rfl

/-- Every partitioned formula trivially has a `0`-ladder. -/
theorem hasKLadder_zero (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] :
    φ.HasKLadder M 0 := ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i⟩

/-- Existence of a `k`-ladder is downward monotone in `k`. -/
theorem HasKLadder.mono {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : φ.HasKLadder M k₂) : φ.HasKLadder M k₁ :=
  let ⟨a, b, hab⟩ := h
  ⟨fun i ↦ a (Fin.castLE hk i), fun j ↦ b (Fin.castLE hk j),
    fun i j ↦ (hab (Fin.castLE hk i) (Fin.castLE hk j)).trans (Fin.castLE_le_castLE_iff hk)⟩

/-- A partitioned formula `φ` has the order property in `M` if it admits `k`-ladders for every
finite length `k : ℕ`. -/
def HasOrderProperty (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ∀ k : ℕ, φ.HasKLadder M k

/-- Definitional equality for `HasOrderProperty`. -/
theorem hasOrderProperty_def (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] :
    φ.HasOrderProperty M = ∀ k : ℕ, φ.HasKLadder M k := by rfl

/-- Unfolding characterization of `HasOrderProperty`. -/
@[simp, grind =] theorem hasOrderProperty_iff {φ : L.Formula (α ⊕ β)} {M : Type w}
    [L.Structure M] : φ.HasOrderProperty M ↔ ∀ k : ℕ, φ.HasKLadder M k := Iff.rfl

/-- A partitioned formula `φ` is finitely stable in `M` if it does not have the order property
in `M`. -/
def IsFinitelyStable (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ¬ φ.HasOrderProperty M

/-- Definitional equality for `IsFinitelyStable`. -/
theorem isFinitelyStable_def (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] :
    φ.IsFinitelyStable M = ¬ φ.HasOrderProperty M := by rfl

/-- A formula is finitely stable in `M` if and only if some finite ladder length `k` fails to
occur. -/
theorem isFinitelyStable_iff {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M] :
    φ.IsFinitelyStable M ↔ ∃ k : ℕ, ¬ φ.HasKLadder M k := by
  rw [isFinitelyStable_def, hasOrderProperty_def]; push Not; rfl

/-- The ladder index of `φ` in `M`: the supremum in `ℕ∞` of all finite lengths `k` such that
`φ.HasKLadder M k` holds. -/
noncomputable def ladderIndex (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : ℕ∞ :=
  ⨆ (k : ℕ) (_ : φ.HasKLadder M k), (k : ℕ∞)

/-- Definitional equality for `ladderIndex`. -/
theorem ladderIndex_def (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] :
    φ.ladderIndex M = ⨆ (k : ℕ) (_ : φ.HasKLadder M k), (k : ℕ∞) := by rfl

/-- Every realized `k`-ladder gives a lower bound `k ≤ φ.ladderIndex M`. -/
theorem le_ladderIndex_of_hasKLadder {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {k : ℕ} (h : φ.HasKLadder M k) : (k : ℕ∞) ≤ φ.ladderIndex M := by
  rw [ladderIndex_def]; exact le_iSup₂_of_le k h le_rfl

/-- Absence of a `k`-ladder forces the ladder index to lie strictly below `k`. -/
theorem ladderIndex_lt_of_not_hasKLadder {φ : L.Formula (α ⊕ β)} {M : Type w}
    [L.Structure M] {k : ℕ} (hk : ¬ φ.HasKLadder M k) : φ.ladderIndex M < k := by
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun h ↦ hk (h ▸ hasKLadder_zero φ M)
  have hle : φ.ladderIndex M ≤ ((k - 1 : ℕ) : ℕ∞) := by
    rw [ladderIndex_def]
    exact iSup₂_le fun m hm ↦ Nat.cast_le.mpr
      (Nat.le_pred_of_lt (not_le.mp fun hge ↦ hk (hm.mono hge)))
  exact lt_of_le_of_lt hle (Nat.cast_lt.mpr (by omega))

/-- Every natural number bounded by `φ.ladderIndex M` is realized as a ladder length. -/
theorem hasKLadder_of_le_ladderIndex {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {k : ℕ} (hk : (k : ℕ∞) ≤ φ.ladderIndex M) : φ.HasKLadder M k :=
  by_contra fun hnot ↦ not_lt_of_ge hk (ladderIndex_lt_of_not_hasKLadder hnot)

/-- The ladder index of `φ` in `M` is finite if and only if `φ` is finitely stable in `M`. -/
theorem ladderIndex_finite_iff_isFinitelyStable (φ : L.Formula (α ⊕ β)) (M : Type w)
    [L.Structure M] : φ.ladderIndex M < ⊤ ↔ φ.IsFinitelyStable M := by
  rw [isFinitelyStable_iff]
  refine ⟨fun hlt ↦ ?_, fun ⟨k, hk⟩ ↦ lt_of_lt_of_le (ladderIndex_lt_of_not_hasKLadder hk) le_top⟩
  lift φ.ladderIndex M to ℕ using ne_top_of_lt hlt with n hn
  refine ⟨n + 1, fun hs ↦ ?_⟩
  have hle := le_ladderIndex_of_hasKLadder hs
  rw [← hn] at hle; exact absurd (Nat.cast_le.mp hle) (by omega)

/-- Exact characterization of a finite ladder index `φ.ladderIndex M = n`. -/
theorem ladderIndex_eq_nat_iff {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {n : ℕ} : φ.ladderIndex M = n ↔ φ.HasKLadder M n ∧ ¬ φ.HasKLadder M (n + 1) := by
  refine ⟨fun h ↦ ⟨hasKLadder_of_le_ladderIndex h.ge, fun hs ↦ ?_⟩, fun ⟨hn, hs⟩ ↦ ?_⟩
  · have hle := le_ladderIndex_of_hasKLadder hs
    rw [h] at hle; exact absurd (Nat.cast_le.mp hle) (by omega)
  · refine le_antisymm ?_ (le_ladderIndex_of_hasKLadder hn)
    rw [ladderIndex_def]
    exact iSup₂_le fun m hm ↦ Nat.cast_le.mpr (not_lt.mp fun hgt ↦ hs (hm.mono hgt))

/-- Characterization of infinite ladder index by the order property. -/
theorem ladderIndex_eq_top_iff {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M] :
    φ.ladderIndex M = ⊤ ↔ φ.HasOrderProperty M := by
  rw [← not_iff_not, ← ne_eq, ← lt_top_iff_ne_top]
  exact ladderIndex_finite_iff_isFinitelyStable φ M

/-- Semantic equivalence preserves `k`-ladders. -/
theorem hasKLadder_congr {φ ψ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M] {k : ℕ}
    (h : ∀ v : α ⊕ β → M, φ.Realize v ↔ ψ.Realize v) : φ.HasKLadder M k ↔ ψ.HasKLadder M k :=
  ⟨fun ⟨a, b, hab⟩ ↦ ⟨a, b, fun i j ↦ (h _).symm.trans (hab i j)⟩,
   fun ⟨a, b, hab⟩ ↦ ⟨a, b, fun i j ↦ (h _).trans (hab i j)⟩⟩

/-- Semantic equivalence preserves finite formula stability. -/
theorem isFinitelyStable_congr {φ ψ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (h : ∀ v : α ⊕ β → M, φ.Realize v ↔ ψ.Realize v) :
    φ.IsFinitelyStable M ↔ ψ.IsFinitelyStable M := by
  simp only [isFinitelyStable_def, hasOrderProperty_def, hasKLadder_congr h]

/-- Bidirectional bridge: a `(k + 1)`-ladder yields the strict `<`-order configuration of length
`k` from `FirstOrder.Language.Formula.HasOrderPropertyAt`. -/
theorem hasOrderPropertyAt_of_hasKLadder_succ {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {k : ℕ} (h : φ.HasKLadder M (k + 1)) : φ.HasOrderPropertyAt M k := by
  rcases h with ⟨a, b, hab⟩; rw [hasOrderPropertyAt_iff]
  exact ⟨fun i ↦ a i.succ, fun j ↦ b j.castSucc, fun i j ↦
    (hab i.succ j.castSucc).trans (by change i.val + 1 ≤ j.val ↔ i.val < j.val; omega)⟩

/-- Bidirectional bridge: a strict `<`-order configuration of length `k + 1` yields a `k`-ladder. -/
theorem hasKLadder_of_hasOrderPropertyAt_succ {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {k : ℕ} (h : φ.HasOrderPropertyAt M (k + 1)) : φ.HasKLadder M k := by
  rw [hasOrderPropertyAt_iff] at h; rcases h with ⟨a, b, hab⟩
  exact ⟨fun i ↦ a i.castSucc, fun j ↦ b j.succ, fun i j ↦
    (hab i.castSucc j.succ).trans (by change i.val < j.val + 1 ↔ i.val ≤ j.val; omega)⟩

/-- `HasOrderProperty` is equivalent to realizing `HasOrderPropertyAt` at all `k`. -/
theorem hasOrderProperty_iff_forall_hasOrderPropertyAt {φ : L.Formula (α ⊕ β)}
    {M : Type w} [L.Structure M] :
    φ.HasOrderProperty M ↔ ∀ k : ℕ, φ.HasOrderPropertyAt M k :=
  ⟨fun h k ↦ hasOrderPropertyAt_of_hasKLadder_succ (h (k + 1)),
   fun h k ↦ hasKLadder_of_hasOrderPropertyAt_succ (h (k + 1))⟩

/-- Every finitely stable formula is stable in the sense of `FirstOrder.Language.Formula.IsStableIn`
(i.e. admits no infinite strict `<`-order configuration in `M`). -/
theorem IsFinitelyStable.isStableIn {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (h : φ.IsFinitelyStable M) : φ.IsStableIn M := by
  rcases isFinitelyStable_iff.mp h with ⟨k, hk⟩
  exact isStableIn_of_not_hasOrderPropertyAt (k := k + 1)
    fun hop ↦ hk (hasKLadder_of_hasOrderPropertyAt_succ hop)

private theorem realize_relabel_swap {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (a : α → M) (b : β → M) :
    (φ.relabel Sum.swap).Realize (Sum.elim b a) ↔ φ.Realize (Sum.elim a b) := by
  rw [realize_relabel, show Sum.elim b a ∘ Sum.swap = Sum.elim a b from
    funext fun x ↦ by cases x <;> rfl]

/-- Swapping object and parameter variables preserves `k`-ladders. -/
theorem hasKLadder_relabel_swap_iff {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {k : ℕ} : (φ.relabel Sum.swap).HasKLadder M k ↔ φ.HasKLadder M k :=
  ⟨fun ⟨b, a, hba⟩ ↦ ⟨fun i ↦ a i.rev, fun j ↦ b j.rev,
      fun i j ↦ (realize_relabel_swap _ _).symm.trans ((hba j.rev i.rev).trans Fin.rev_le_rev)⟩,
   fun ⟨a, b, hab⟩ ↦ ⟨fun i ↦ b i.rev, fun j ↦ a j.rev,
      fun i j ↦ (realize_relabel_swap _ _).trans ((hab j.rev i.rev).trans Fin.rev_le_rev)⟩⟩

/-- Swapping object and parameter variables preserves finite formula stability. -/
theorem isFinitelyStable_relabel_swap_iff {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M] :
    (φ.relabel Sum.swap).IsFinitelyStable M ↔ φ.IsFinitelyStable M := by
  simp only [isFinitelyStable_def, hasOrderProperty_def, hasKLadder_relabel_swap_iff]

/-- A formula `φ` admits a strict order chain of length `k` in `M` if there is a parameter tuple
`b : Fin k → β → M` whose definable `φ`-fibers are strictly increasing under set inclusion. -/
def HasStrictOrderChain (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] (k : ℕ) : Prop :=
  ∃ b : Fin k → β → M, StrictMono (fun i ↦ {a : α → M | φ.Realize (Sum.elim a (b i))})

/-- Definitional equality for `HasStrictOrderChain`. -/
theorem hasStrictOrderChain_def (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] (k : ℕ) :
    φ.HasStrictOrderChain M k =
      ∃ b : Fin k → β → M, StrictMono (fun i ↦ {a : α → M | φ.Realize (Sum.elim a (b i))}) := by
  rfl

/-- Unfolding characterization of `HasStrictOrderChain`. -/
@[simp, grind =]
theorem hasStrictOrderChain_iff {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M] {k : ℕ} :
    φ.HasStrictOrderChain M k ↔ ∃ b : Fin k → β → M,
      StrictMono (fun i ↦ {a : α → M | φ.Realize (Sum.elim a (b i))}) := Iff.rfl

/-- A formula `φ` has the strict order property in `M` if it admits strict order chains of every
finite length `k`. -/
def HasStrictOrderProperty (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ∀ k : ℕ, φ.HasStrictOrderChain M k

/-- Definitional equality for `HasStrictOrderProperty`. -/
theorem hasStrictOrderProperty_def (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] :
    φ.HasStrictOrderProperty M = ∀ k : ℕ, φ.HasStrictOrderChain M k := by rfl

/-- Unfolding characterization of `HasStrictOrderProperty`. -/
@[simp, grind =]
theorem hasStrictOrderProperty_iff {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M] :
    φ.HasStrictOrderProperty M ↔ ∀ k : ℕ, φ.HasStrictOrderChain M k := Iff.rfl

/-- A strict order chain of length `k + 1` yields a `k`-ladder. -/
theorem hasKLadder_of_hasStrictOrderChain_succ {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {k : ℕ} (h : φ.HasStrictOrderChain M (k + 1)) : φ.HasKLadder M k := by
  rcases h with ⟨b, hb⟩
  choose a ha₁ ha₂ using fun i : Fin k ↦
    Set.exists_of_ssubset (hb (Fin.castSucc_lt_succ (i := i)))
  refine ⟨a, fun j ↦ b j.succ, fun i j ↦ ⟨fun hr ↦ not_lt.mp fun hlt ↦
    ha₂ i (hb.monotone (show j.succ ≤ i.castSucc from hlt) hr),
    fun hij ↦ hb.monotone (Fin.succ_le_succ_iff.mpr hij) (ha₁ i)⟩⟩

/-- The strict order property implies the order property. -/
theorem HasStrictOrderProperty.hasOrderProperty {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (h : φ.HasStrictOrderProperty M) : φ.HasOrderProperty M :=
  fun k ↦ hasKLadder_of_hasStrictOrderChain_succ (h (k + 1))

/-- Indexed-tuple characterization of `FirstOrder.Language.Formula.HasIPIn`. -/
theorem hasIPIn_iff_forall_fin_shattered {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M] :
    φ.HasIPIn M ↔ ∀ d : ℕ, ∃ a : Fin d → α → M, ∀ S : Set (Fin d), ∃ b : β → M,
      ∀ i : Fin d, φ.Realize (Sum.elim (a i) b) ↔ i ∈ S := by
  classical
  rw [hasIPIn_iff]
  constructor
  · intro h d; rcases hasShatteredSetOfCard_iff.mp (h d) with ⟨S, hScard, hShat⟩
    let e : Fin d ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
    refine ⟨fun i ↦ (e i).val, fun T ↦ ?_⟩
    let U : Set (α → M) := {x | ∃ i ∈ T, (e i).val = x}
    have hUsub : U ⊆ (S : Set (α → M)) := by rintro x ⟨i, _, rfl⟩; exact (e i).property
    rcases shatters_iff.mp hShat U hUsub with ⟨b, hb⟩
    refine ⟨b, fun i ↦ ?_⟩
    have hmem : (e i).val ∈ (S : Set (α → M)) ∩ φ.fiber M b ↔ (e i).val ∈ U := by rw [hb]
    refine ⟨fun hreal ↦ ?_, fun hiT ↦ (hmem.mpr ⟨i, hiT, rfl⟩).2⟩
    rcases hmem.mp ⟨(e i).property, hreal⟩ with ⟨j, hjT, hjEq⟩
    rwa [← e.injective (Subtype.ext hjEq)]
  · intro h d; rw [hasShatteredSetOfCard_iff]; rcases h d with ⟨a, ha⟩
    have hinj : Function.Injective a := fun i j hij ↦ by
      rcases ha {i} with ⟨b, hb⟩; have hi := (hb i).mpr rfl
      rw [hij] at hi; exact ((hb j).mp hi).symm
    refine ⟨Finset.univ.image a, by rw [Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin], shatters_iff.mpr fun U hU ↦ ?_⟩
    rcases ha {i : Fin d | a i ∈ U} with ⟨b, hb⟩
    refine ⟨b, Set.ext fun x ↦ ⟨fun ⟨hxS, hxf⟩ ↦ ?_, fun hxU ↦ ?_⟩⟩
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp hxS) with ⟨i, _, rfl⟩; exact (hb i).mp hxf
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp (hU hxU)) with ⟨i, _, rfl⟩
      exact ⟨hU hxU, (hb i).mpr hxU⟩

/-- Every formula with the independence property (`HasIPIn`) has the order property. -/
theorem HasIPIn.hasOrderProperty {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (h : φ.HasIPIn M) : φ.HasOrderProperty M := fun k ↦
  hasKLadder_of_hasOrderPropertyAt_succ (h (k + 1)).hasOrderPropertyAt

/-- Every finitely stable formula fails the independence property (`¬ φ.HasIPIn M`). -/
theorem IsFinitelyStable.not_hasIPIn {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (h : φ.IsFinitelyStable M) : ¬ φ.HasIPIn M := fun hip ↦ h hip.hasOrderProperty

/-- Every finitely stable formula is NIP (`FirstOrder.Language.Formula.IsNIPIn`). -/
theorem IsFinitelyStable.isNIPIn {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (h : φ.IsFinitelyStable M) : φ.IsNIPIn M :=
  isNIPIn_iff_not_hasIPIn.mpr h.not_hasIPIn

end OrderProperty

end FirstOrder.Language.Formula

/-! ### Section 2: Boolean Closure of Finitely Stable Formulas via Finite Ramsey Theory -/

namespace Nat

/-- Explicit Erdős–Szekeres upper bound `Nat.ramseyTwo p q` for the two-color finite Ramsey number
`R(p, q)`. -/
def ramseyTwo : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | 1, _ => 1
  | _, 1 => 1
  | p + 2, q + 2 => ramseyTwo (p + 1) (q + 2) + ramseyTwo (p + 2) (q + 1)

/-- Definitional equality for `Nat.ramseyTwo`. -/
theorem ramseyTwo_def (p q : ℕ) :
    ramseyTwo p q =
      match p, q with
      | 0, _ => 0
      | _, 0 => 0
      | 1, _ => 1
      | _, 1 => 1
      | p' + 2, q' + 2 => ramseyTwo (p' + 1) (q' + 2) + ramseyTwo (p' + 2) (q' + 1) := by
  rcases p with _ | _ | p <;> rcases q with _ | _ | q <;> simp [ramseyTwo]

private theorem ramseyTwo_pos : ∀ {p q : ℕ}, 1 ≤ p → 1 ≤ q → 1 ≤ ramseyTwo p q
  | 0, _, hp, _ => by omega
  | _, 0, _, hq => by omega
  | 1, _ + 1, _, _ => by simp [ramseyTwo]
  | _ + 2, 1, _, _ => by simp [ramseyTwo]
  | p + 2, q + 2, _, _ => by
    rw [ramseyTwo]; exact le_add_of_le_left (ramseyTwo_pos (by omega) (by omega))

end Nat

namespace Finset

private theorem ramsey_singleton {γ : Type*} [LinearOrder γ] (c : γ → γ → Bool) (col : Bool)
    {s : Finset γ} (hs : 0 < s.card) :
    ∃ t ⊆ s, t.card = 1 ∧ ∀ x ∈ t, ∀ y ∈ t, x < y → c x y = col := by
  rcases card_pos.mp hs with ⟨x, hx⟩
  refine ⟨{x}, singleton_subset_iff.mpr hx, card_singleton x, fun u hu v hv huv ↦ ?_⟩
  simp only [mem_singleton] at hu hv; subst hu hv; exact (lt_irrefl _ huv).elim

private theorem ramsey_insert {γ : Type*} [LinearOrder γ] (c : γ → γ → Bool) (col : Bool)
    {s t : Finset γ} {m : γ} {n : ℕ} (hm : m ∈ s) (hmMin : ∀ x ∈ s, m ≤ x)
    (htSub : t ⊆ (s.erase m).filter fun y ↦ c m y = col) (htCard : t.card = n)
    (htMono : ∀ x ∈ t, ∀ y ∈ t, x < y → c x y = col) :
    ∃ t' ⊆ s, t'.card = n + 1 ∧ ∀ x ∈ t', ∀ y ∈ t', x < y → c x y = col := by
  have hmnot : m ∉ t := fun hmt ↦ notMem_erase m s (filter_subset _ _ (htSub hmt))
  refine ⟨insert m t, fun x hx ↦ (mem_insert.mp hx).elim (fun h ↦ h ▸ hm)
      fun hxt ↦ erase_subset m s (filter_subset _ _ (htSub hxt)),
    by rw [card_insert_of_notMem hmnot, htCard], fun x hx y hy hxy ↦ ?_⟩
  rcases mem_insert.mp hx with hxm | hxt <;> rcases mem_insert.mp hy with hym | hyt
  · subst hxm hym; exact (lt_irrefl _ hxy).elim
  · subst hxm; exact (mem_filter.mp (htSub hyt)).2
  · exact (not_lt_of_ge (hmMin x (erase_subset m s
      (filter_subset _ _ (htSub hxt)))) (hym ▸ hxy)).elim
  · exact htMono x hxt y hyt hxy

/-- Finite two-color Ramsey's theorem on linearly ordered finite sets: any `2`-coloring of ordered
pairs from a finset `s` of cardinality at least `Nat.ramseyTwo p q` contains either a
`true`-homogeneous subset of size `p` or a `false`-homogeneous subset of size `q`. -/
theorem exists_monochromatic_subset {γ : Type*} [LinearOrder γ]
    (c : γ → γ → Bool) : ∀ p q : ℕ, ∀ s : Finset γ, Nat.ramseyTwo p q ≤ s.card →
      (∃ t ⊆ s, t.card = p ∧ ∀ x ∈ t, ∀ y ∈ t, x < y → c x y = true) ∨
      (∃ t ⊆ s, t.card = q ∧ ∀ x ∈ t, ∀ y ∈ t, x < y → c x y = false)
  | 0, _, _, _ => Or.inl ⟨∅, empty_subset _, rfl, fun _ h ↦ by simp at h⟩
  | _, 0, _, _ => Or.inr ⟨∅, empty_subset _, rfl, fun _ h ↦ by simp at h⟩
  | 1, q + 1, s, hs => Or.inl (ramsey_singleton c true (by
      have h1 : Nat.ramseyTwo 1 (q + 1) = 1 := by simp [Nat.ramseyTwo]
      omega))
  | p + 2, 1, s, hs => Or.inr (ramsey_singleton c false (by
      have h1 : Nat.ramseyTwo (p + 2) 1 = 1 := by simp [Nat.ramseyTwo]
      omega))
  | p + 2, q + 2, s, hs => by
    classical
    have hr1 : 1 ≤ Nat.ramseyTwo (p + 1) (q + 2) := Nat.ramseyTwo_pos (by omega) (by omega)
    have hr2 : 1 ≤ Nat.ramseyTwo (p + 2) (q + 1) := Nat.ramseyTwo_pos (by omega) (by omega)
    have hsne : s.Nonempty := card_pos.mp (by rw [Nat.ramseyTwo] at hs; omega)
    let m := s.min' hsne
    have hm : m ∈ s := min'_mem s hsne
    let s' := s.erase m
    let sT := s'.filter (fun y ↦ c m y = true)
    let sF := s'.filter (fun y ↦ c m y = false)
    have hpart : sT.card + sF.card = s'.card := by
      have hc := card_filter_add_card_filter_not (s := s') (p := fun y ↦ c m y = true)
      rwa [show s'.filter (fun y ↦ ¬ c m y = true) = sF from (by ext y; simp [sF])] at hc
    have hs'card : s'.card + 1 = s.card := card_erase_add_one hm
    rw [Nat.ramseyTwo] at hs
    have hsub {col : Bool} {t : Finset γ} (ht : t ⊆ s'.filter fun y ↦ c m y = col) : t ⊆ s :=
      ht.trans ((filter_subset _ s').trans (erase_subset m s))
    by_cases hT : Nat.ramseyTwo (p + 1) (q + 2) ≤ sT.card
    · rcases exists_monochromatic_subset c (p + 1) (q + 2) sT hT with
        ⟨t, htS, htC, htM⟩ | ⟨t, htS, htC, htM⟩
      · exact Or.inl (ramsey_insert c true hm (min'_le s) htS htC htM)
      · exact Or.inr ⟨t, hsub htS, htC, htM⟩
    · rcases exists_monochromatic_subset c (p + 2) (q + 1) sF (by omega) with
        ⟨t, htS, htC, htM⟩ | ⟨t, htS, htC, htM⟩
      · exact Or.inl ⟨t, hsub htS, htC, htM⟩
      · exact Or.inr (ramsey_insert c false hm (min'_le s) htS htC htM)
termination_by p q _ _ => p + q

end Finset

namespace FirstOrder.Language.Formula

section BooleanClosure

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- A `(k + 1)`-ladder for `φ` yields a `k`-ladder for `∼φ` via reversed shifted indices. -/
theorem hasKLadder_not_of_succ {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M] {k : ℕ}
    (h : φ.HasKLadder M (k + 1)) : HasKLadder (∼φ) M k := by
  rcases h with ⟨a, b, hab⟩
  refine ⟨fun i ↦ a i.castSucc.rev, fun j ↦ b j.succ.rev, fun i j ↦ ?_⟩
  rw [realize_not, hab i.castSucc.rev j.succ.rev]
  have h1 : i.castSucc.rev.val = k - i.val := by simp [Fin.val_rev]
  have h2 : j.succ.rev.val = k - (j.val + 1) := by simp [Fin.val_rev]
  change ¬ (i.castSucc.rev.val ≤ j.succ.rev.val) ↔ i.val ≤ j.val; rw [h1, h2]; omega

/-- Finite stability is preserved under negation. -/
theorem isFinitelyStable_not {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (h : φ.IsFinitelyStable M) : IsFinitelyStable (∼φ) M := by
  rw [isFinitelyStable_iff] at h ⊢; rcases h with ⟨k, hk⟩
  exact ⟨k + 1, fun hnot ↦ hk ((hasKLadder_congr (φ := ∼∼φ) (ψ := φ)
    fun _ ↦ by simp).mp (hasKLadder_not_of_succ hnot))⟩

/-- Finite stability of `∼φ` is equivalent to finite stability of `φ`. -/
theorem isFinitelyStable_not_iff {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M] :
    IsFinitelyStable (∼φ) M ↔ φ.IsFinitelyStable M :=
  ⟨fun h ↦ (isFinitelyStable_congr (φ := ∼∼φ) (ψ := φ) fun _ ↦ by simp).mp (isFinitelyStable_not h),
   isFinitelyStable_not⟩

private theorem hasKLadder_of_evenOdd {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {N k : ℕ} {a : Fin N → α → M} {b : Fin N → β → M} {t : Finset (Fin N)} (htC : t.card = 2 * k)
    (h1 : ∀ r s : Fin k, φ.Realize (Sum.elim (a (t.orderEmbOfFin htC ⟨2 * r.val, by omega⟩))
      (b (t.orderEmbOfFin htC ⟨2 * s.val + 1, by omega⟩))) →
      t.orderEmbOfFin htC ⟨2 * r.val, by omega⟩ ≤ t.orderEmbOfFin htC ⟨2 * s.val + 1, by omega⟩)
    (h2 : ∀ r s : Fin k, r ≤ s → φ.Realize (Sum.elim
      (a (t.orderEmbOfFin htC ⟨2 * r.val, by omega⟩))
      (b (t.orderEmbOfFin htC ⟨2 * s.val + 1, by omega⟩)))) : φ.HasKLadder M k :=
  let f := t.orderEmbOfFin htC
  ⟨fun r ↦ a (f ⟨2 * r.val, by omega⟩), fun s ↦ b (f ⟨2 * s.val + 1, by omega⟩), fun r s ↦
    ⟨fun hφ ↦ by have hle := f.le_iff_le.mp (h1 r s hφ); change 2 * r.val ≤ 2 * s.val + 1 at hle
                 change r.val ≤ s.val; omega, h2 r s⟩⟩

/-- Quantitative Ramsey extraction for disjunctive ladders: a `Nat.ramseyTwo (2 * k₁) (2 * k₂)`-
ladder for `φ ⊔ ψ` yields either a `k₁`-ladder for `φ` or a `k₂`-ladder for `ψ`. -/
theorem hasKLadder_sup_ramsey {φ ψ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {k₁ k₂ : ℕ} (h : (φ ⊔ ψ).HasKLadder M (Nat.ramseyTwo (2 * k₁) (2 * k₂))) :
    φ.HasKLadder M k₁ ∨ ψ.HasKLadder M k₂ := by
  classical
  set N := Nat.ramseyTwo (2 * k₁) (2 * k₂)
  rcases h with ⟨a, b, hab⟩
  let c : Fin N → Fin N → Bool := fun i j ↦ decide (φ.Realize (Sum.elim (a i) (b j)))
  rcases Finset.exists_monochromatic_subset c (2 * k₁) (2 * k₂) Finset.univ (by simp [N]) with
    ⟨t, _, htC, htM⟩ | ⟨t, _, htC, htM⟩
  · refine Or.inl (hasKLadder_of_evenOdd htC
      (fun r s hφ ↦ (hab _ _).mp (realize_sup.mpr (Or.inl hφ))) fun r s hrs ↦ ?_)
    have hflt := (t.orderEmbOfFin htC).strictMono (show (⟨2 * r.val, by omega⟩ : Fin (2 * k₁)) <
      ⟨2 * s.val + 1, by omega⟩ from by change 2 * r.val < 2 * s.val + 1; omega)
    exact of_decide_eq_true (htM _ (t.orderEmbOfFin_mem htC _) _ (t.orderEmbOfFin_mem htC _) hflt)
  · refine Or.inr (hasKLadder_of_evenOdd htC
      (fun r s hψ ↦ (hab _ _).mp (realize_sup.mpr (Or.inr hψ))) fun r s hrs ↦ ?_)
    have hflt := (t.orderEmbOfFin htC).strictMono (show (⟨2 * r.val, by omega⟩ : Fin (2 * k₂)) <
      ⟨2 * s.val + 1, by omega⟩ from by change 2 * r.val < 2 * s.val + 1; omega)
    have hnotφ : ¬ φ.Realize _ := of_decide_eq_false
      (htM _ (t.orderEmbOfFin_mem htC _) _ (t.orderEmbOfFin_mem htC _) hflt)
    exact (realize_sup.mp ((hab _ _).mpr hflt.le)).resolve_left hnotφ

/-- Finite stability is closed under disjunction `φ ⊔ ψ`. -/
theorem isFinitelyStable_sup {φ ψ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (hφ : φ.IsFinitelyStable M) (hψ : ψ.IsFinitelyStable M) : (φ ⊔ ψ).IsFinitelyStable M := by
  rw [isFinitelyStable_iff] at hφ hψ ⊢
  rcases hφ with ⟨k₁, hk₁⟩; rcases hψ with ⟨k₂, hk₂⟩
  exact ⟨Nat.ramseyTwo (2 * k₁) (2 * k₂), fun hs ↦ (hasKLadder_sup_ramsey hs).elim hk₁ hk₂⟩

/-- Finite stability is closed under conjunction `φ ⊓ ψ`. -/
theorem isFinitelyStable_inf {φ ψ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (hφ : φ.IsFinitelyStable M) (hψ : ψ.IsFinitelyStable M) : (φ ⊓ ψ).IsFinitelyStable M :=
  (isFinitelyStable_congr (φ := ∼(∼φ ⊔ ∼ψ)) (ψ := φ ⊓ ψ) fun _ ↦ by
    simp only [realize_not, realize_sup, realize_inf]; tauto).mp
    (isFinitelyStable_not (isFinitelyStable_sup (isFinitelyStable_not hφ)
      (isFinitelyStable_not hψ)))

/-- Finite stability is closed under implication `φ.imp ψ`. -/
theorem isFinitelyStable_imp {φ ψ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (hφ : φ.IsFinitelyStable M) (hψ : ψ.IsFinitelyStable M) : (φ.imp ψ).IsFinitelyStable M :=
  (isFinitelyStable_congr (φ := ∼φ ⊔ ψ) (ψ := φ.imp ψ) fun _ ↦ by
    simp only [realize_sup, realize_not, realize_imp]; tauto).mp
    (isFinitelyStable_sup (isFinitelyStable_not hφ) hψ)

end BooleanClosure

/-! ### Section 3: Local Shelah `2`-Rank `R(X, φ, 2)` and Binary Tree Bounds -/

section ShelahTwoRank

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- The empty set never has nonnegative local `2`-rank. -/
theorem not_hasLocalTwoRankAtLeast_empty (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M]
    (h : ℕ) : ¬ φ.HasLocalTwoRankAtLeast M ∅ h :=
  fun hr ↦ Set.not_nonempty_empty ((hasLocalTwoRankAtLeast_zero φ M ∅).mp (hr.mono (Nat.zero_le h)))

/-- Subadditivity of `HasLocalTwoRankAtLeast` under binary unions: if `R(X ∪ Y, φ, 2) ≥ m + n`,
then either `R(X, φ, 2) ≥ m` or `R(Y, φ, 2) ≥ n`. -/
theorem HasLocalTwoRankAtLeast.union {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {X Y : Set (α → M)} : ∀ m n : ℕ,
      φ.HasLocalTwoRankAtLeast M (X ∪ Y) (m + n) →
      φ.HasLocalTwoRankAtLeast M X m ∨ φ.HasLocalTwoRankAtLeast M Y n
  | 0, _, hr => by
    by_cases hX : X.Nonempty
    · exact Or.inl ((hasLocalTwoRankAtLeast_zero φ M X).mpr hX)
    · right; rwa [Set.not_nonempty_iff_eq_empty.mp hX, Set.empty_union, Nat.zero_add] at hr
  | m + 1, 0, hr => by
    by_cases hY : Y.Nonempty
    · exact Or.inr ((hasLocalTwoRankAtLeast_zero φ M Y).mpr hY)
    · left; rwa [Set.not_nonempty_iff_eq_empty.mp hY, Set.union_empty, Nat.add_zero] at hr
  | m + 1, n + 1, hr => by
    rcases (hasLocalTwoRankAtLeast_succ φ M (X ∪ Y) (m + 1 + n)).mp
        (Nat.add_assoc (m + 1) n 1 ▸ hr) with ⟨b, hpos, hneg⟩
    rw [Set.union_inter_distrib_right] at hpos hneg
    rcases HasLocalTwoRankAtLeast.union (m + 1) n hpos with hXp | hYp
    · exact Or.inl (hXp.mono_set Set.inter_subset_left)
    · rcases HasLocalTwoRankAtLeast.union (m + 1) n hneg with hXn | hYn
      · exact Or.inl (hXn.mono_set Set.inter_subset_left)
      · exact Or.inr ((hasLocalTwoRankAtLeast_succ φ M Y n).mpr ⟨b, hYp, hYn⟩)
termination_by m n => m + n

/-- Local Shelah `2`-rank `R(X, φ, 2)` valued in `WithBot ℕ∞`: `⊥` on `∅`, finite `n` when the
maximum splitting tree height is `n`, and `⊤` when arbitrarily tall binary `φ`-trees exist. -/
noncomputable def shelahTwoRank (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M]
    (X : Set (α → M)) : WithBot ℕ∞ :=
  ⨆ (h : ℕ) (_ : φ.HasLocalTwoRankAtLeast M X h), ((h : ℕ∞) : WithBot ℕ∞)

/-- Definitional equality for `shelahTwoRank`. -/
theorem shelahTwoRank_def (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M]
    (X : Set (α → M)) : φ.shelahTwoRank M X =
      ⨆ (h : ℕ) (_ : φ.HasLocalTwoRankAtLeast M X h), ((h : ℕ∞) : WithBot ℕ∞) := by rfl

/-- Subset monotonicity of `shelahTwoRank`. -/
theorem shelahTwoRank_mono_set {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {X Y : Set (α → M)} (hXY : X ⊆ Y) : φ.shelahTwoRank M X ≤ φ.shelahTwoRank M Y := by
  rw [shelahTwoRank_def, shelahTwoRank_def]
  exact iSup₂_le fun h hr ↦ le_iSup₂_of_le h (hr.mono_set hXY) le_rfl

/-- Lower bound characterization for `shelahTwoRank`. -/
theorem natCast_le_shelahTwoRank_iff {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {X : Set (α → M)} {h : ℕ} :
    ((h : ℕ∞) : WithBot ℕ∞) ≤ φ.shelahTwoRank M X ↔ φ.HasLocalTwoRankAtLeast M X h := by
  refine ⟨fun hle ↦ by_contra fun hnot ↦ not_lt_of_ge hle ?_, fun hr ↦ ?_⟩
  · cases h with
    | zero =>
      have hempty : X = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp (mt (hasLocalTwoRankAtLeast_zero φ M X).mpr hnot)
      subst hempty
      have hbot : φ.shelahTwoRank M ∅ = ⊥ := by
        rw [shelahTwoRank_def, eq_bot_iff]
        exact iSup₂_le fun n hn ↦ (not_hasLocalTwoRankAtLeast_empty φ M n hn).elim
      rw [hbot]; exact WithBot.bot_lt_coe _
    | succ h' =>
      have hle' : φ.shelahTwoRank M X ≤ ((h' : ℕ∞) : WithBot ℕ∞) := by
        rw [shelahTwoRank_def]
        exact iSup₂_le fun m hm ↦ WithBot.coe_le_coe.mpr
          (Nat.cast_le.mpr (not_lt.mp fun hgt ↦ hnot (hm.mono hgt)))
      exact lt_of_le_of_lt hle' (WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self h')))
  · rw [shelahTwoRank_def]; exact le_iSup₂_of_le h hr le_rfl

/-- `φ.shelahTwoRank M X = ⊥` if and only if `X` is empty. -/
theorem shelahTwoRank_eq_bot_iff_empty {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {X : Set (α → M)} : φ.shelahTwoRank M X = ⊥ ↔ X = ∅ := by
  refine ⟨fun hbot ↦ by_contra fun hne ↦ ?_, ?_⟩
  · have h0 : ((0 : ℕ∞) : WithBot ℕ∞) ≤ φ.shelahTwoRank M X :=
      natCast_le_shelahTwoRank_iff.mpr
        ((hasLocalTwoRankAtLeast_zero φ M X).mpr (Set.nonempty_iff_ne_empty.mpr hne))
    rw [hbot] at h0; exact not_lt_of_ge h0 (WithBot.bot_lt_coe 0)
  · rintro rfl; rw [shelahTwoRank_def, eq_bot_iff]
    exact iSup₂_le fun h hr ↦ (not_hasLocalTwoRankAtLeast_empty φ M h hr).elim

/-- `φ.shelahTwoRank M X < ⊤` if and only if `φ.HasLocalTwoRankAtLeast M X h` fails for some
`h : ℕ`. -/
theorem shelahTwoRank_lt_top_iff {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {X : Set (α → M)} : φ.shelahTwoRank M X < ⊤ ↔ ∃ h : ℕ, ¬ φ.HasLocalTwoRankAtLeast M X h := by
  refine ⟨fun hlt ↦ ?_, fun ⟨h, hnot⟩ ↦
    lt_of_lt_of_le (not_le.mp fun hge ↦ hnot (natCast_le_shelahTwoRank_iff.mp hge)) le_top⟩
  cases he : φ.shelahTwoRank M X with
  | bot =>
    exact ⟨0, fun h0 ↦ not_lt_of_ge (he ▸ natCast_le_shelahTwoRank_iff.mpr h0)
      (WithBot.bot_lt_coe 0)⟩
  | coe e =>
    have het : e ≠ ⊤ := fun htop ↦ by rw [he, htop] at hlt; exact lt_irrefl _ hlt
    lift e to ℕ using het with n
    refine ⟨n + 1, fun hsucc ↦ ?_⟩
    have hle := natCast_le_shelahTwoRank_iff.mpr hsucc
    rw [he] at hle; exact absurd (Nat.cast_le.mp (WithBot.coe_le_coe.mp hle)) (by omega)

/-- Lower bound for the `2`-rank of a union. -/
theorem max_shelahTwoRank_le_union {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (X Y : Set (α → M)) :
    max (φ.shelahTwoRank M X) (φ.shelahTwoRank M Y) ≤ φ.shelahTwoRank M (X ∪ Y) :=
  max_le (shelahTwoRank_mono_set Set.subset_union_left)
    (shelahTwoRank_mono_set Set.subset_union_right)

/-- Finiteness of local `2`-rank is preserved under binary unions. -/
theorem shelahTwoRank_union_lt_top_iff {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {X Y : Set (α → M)} :
    φ.shelahTwoRank M (X ∪ Y) < ⊤ ↔ φ.shelahTwoRank M X < ⊤ ∧ φ.shelahTwoRank M Y < ⊤ := by
  refine ⟨fun h ↦ ⟨lt_of_le_of_lt (shelahTwoRank_mono_set Set.subset_union_left) h,
    lt_of_le_of_lt (shelahTwoRank_mono_set Set.subset_union_right) h⟩, fun ⟨hX, hY⟩ ↦ ?_⟩
  rw [shelahTwoRank_lt_top_iff] at hX hY ⊢
  rcases hX with ⟨m, hm⟩; rcases hY with ⟨n, hn⟩
  exact ⟨m + n, fun hU ↦ (HasLocalTwoRankAtLeast.union m n hU).elim hm hn⟩

private theorem hasLocalTwoRankAtLeast_of_ladder_in {φ : L.Formula (α ⊕ β)} {M : Type w}
    [L.Structure M] :
    ∀ h : ℕ, ∀ X : Set (α → M),
      (∃ (a : Fin (2 ^ h) → α → M) (b : Fin (2 ^ h) → β → M),
        (∀ i, a i ∈ X) ∧ ∀ i j, φ.Realize (Sum.elim (a i) (b j)) ↔ i ≤ j) →
      φ.HasLocalTwoRankAtLeast M X h
  | 0, _, ⟨a, _, haX, _⟩ => (hasLocalTwoRankAtLeast_zero φ M _).mpr ⟨a ⟨0, by norm_num⟩, haX _⟩
  | h + 1, _, ⟨a, b, haX, hab⟩ => by
    have hpow : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    let mid : Fin (2 ^ (h + 1)) := ⟨2 ^ h - 1, by rw [pow_succ']; omega⟩
    refine (hasLocalTwoRankAtLeast_succ φ M _ h).mpr
      ⟨b mid, hasLocalTwoRankAtLeast_of_ladder_in h _
        ⟨fun i ↦ a ⟨i.val, by rw [pow_succ']; omega⟩,
          fun j ↦ b ⟨j.val, by rw [pow_succ']; omega⟩,
          fun i ↦ ⟨haX _, (hab _ mid).mpr (by change i.val ≤ 2 ^ h - 1; omega)⟩,
          fun i j ↦ by rw [hab]; rfl⟩,
        hasLocalTwoRankAtLeast_of_ladder_in h _
          ⟨fun i ↦ a ⟨2 ^ h + i.val, by rw [pow_succ']; omega⟩,
            fun j ↦ b ⟨2 ^ h + j.val, by rw [pow_succ']; omega⟩,
            fun i ↦ ⟨haX _, fun hr ↦ ?_⟩,
            fun i j ↦ by rw [hab]; change 2 ^ h + i.val ≤ 2 ^ h + j.val ↔ i.val ≤ j.val; omega⟩⟩
    have hle := (hab _ mid).mp hr; change 2 ^ h + i.val ≤ 2 ^ h - 1 at hle; omega

/-- A `2 ^ h`-ladder witnesses local Shelah `2`-rank at least `h` on `Set.univ`. -/
theorem hasLocalTwoRankAtLeast_of_hasKLadder_two_pow {φ : L.Formula (α ⊕ β)} {M : Type w}
    [L.Structure M] {h : ℕ} (hl : φ.HasKLadder M (2 ^ h)) :
    φ.HasLocalTwoRankAtLeast M Set.univ h :=
  let ⟨a, b, hab⟩ := hl
  hasLocalTwoRankAtLeast_of_ladder_in h Set.univ ⟨a, b, fun _ ↦ trivial, hab⟩

/-- A binary `φ`-tree of height `hodgesShelahHeight (k + 1) (k + 2)` yields a `k`-ladder. -/
theorem hasKLadder_of_hasLocalTwoRankAtLeast {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {k : ℕ} (hr : φ.HasLocalTwoRankAtLeast M Set.univ (hodgesShelahHeight (k + 1) (k + 2))) :
    φ.HasKLadder M k :=
  hasKLadder_of_hasOrderPropertyAt_succ
    ((hasBinaryPhiTree_iff.mpr
      (hasLocalTwoRankAtLeast_iff_hasBinaryPhiTreeIn.mp hr)).hasOrderPropertyAt (by omega))

/-- **Shelah `2`-Rank Binary Tree Bound**: quantitative two-sided comparison between `k`-ladders
and local Shelah `2`-rank on `Set.univ`. -/
theorem shelahTwoRank_binaryTree_bound (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] :
    (∀ h : ℕ, φ.HasKLadder M (2 ^ h) → φ.HasLocalTwoRankAtLeast M Set.univ h) ∧
    (∀ k : ℕ, φ.HasLocalTwoRankAtLeast M Set.univ (hodgesShelahHeight (k + 1) (k + 2)) →
      φ.HasKLadder M k) :=
  ⟨fun _ ↦ hasLocalTwoRankAtLeast_of_hasKLadder_two_pow,
   fun _ ↦ hasKLadder_of_hasLocalTwoRankAtLeast⟩

/-- Fundamental characterization of finite stability by bounded local Shelah `2`-rank. -/
theorem isFinitelyStable_iff_exists_not_hasLocalTwoRankAtLeast (φ : L.Formula (α ⊕ β)) (M : Type w)
    [L.Structure M] : φ.IsFinitelyStable M ↔ ∃ h : ℕ, ¬ φ.HasLocalTwoRankAtLeast M Set.univ h := by
  rw [isFinitelyStable_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨hodgesShelahHeight (k + 1) (k + 2),
      fun hr ↦ hk (hasKLadder_of_hasLocalTwoRankAtLeast hr)⟩,
    fun ⟨h, hh⟩ ↦ ⟨2 ^ h, fun hl ↦ hh (hasLocalTwoRankAtLeast_of_hasKLadder_two_pow hl)⟩⟩

/-- Finite stability of `φ` in `M` is equivalent to finiteness of `φ.shelahTwoRank M Set.univ`. -/
theorem isFinitelyStable_iff_shelahTwoRank_lt_top (φ : L.Formula (α ⊕ β)) (M : Type w)
    [L.Structure M] : φ.IsFinitelyStable M ↔ φ.shelahTwoRank M Set.univ < ⊤ :=
  (isFinitelyStable_iff_exists_not_hasLocalTwoRankAtLeast φ M).trans shelahTwoRank_lt_top_iff.symm

end ShelahTwoRank

/-! ### Section 4: Sauer–Shelah Counting Stability and Uniform Definability of `φ`-Types -/

section CountingAndDefinability

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- The finite family of distinct `φ`-types `{b ∈ B | M ⊨ φ(a, b)}` realized over a finite
parameter set `B : Finset (β → M)`. -/
noncomputable def realizedPhiTypes (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M]
    (B : Finset (β → M)) : Finset (Finset (β → M)) := by
  classical
  exact B.powerset.filter fun S ↦ ∃ a : α → M, ∀ b ∈ B, b ∈ S ↔ φ.Realize (Sum.elim a b)

/-- Definitional characterization of membership in `realizedPhiTypes`. -/
@[simp, grind =]
theorem mem_realizedPhiTypes_iff {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {B S : Finset (β → M)} :
    S ∈ φ.realizedPhiTypes M B ↔
      S ⊆ B ∧ ∃ a : α → M, ∀ b ∈ B, b ∈ S ↔ φ.Realize (Sum.elim a b) := by
  classical
  simp [realizedPhiTypes]

private theorem hasLocalTwoRankAtLeast_of_shatters_finset {φ : L.Formula (α ⊕ β)} {M : Type w}
    [L.Structure M] :
    ∀ n : ℕ, ∀ (X : Set (α → M)) (s : Finset (β → M)), s.card = n →
      (∀ t ⊆ s, ∃ a ∈ X, ∀ b ∈ s, φ.Realize (Sum.elim a b) ↔ b ∈ t) →
      φ.HasLocalTwoRankAtLeast M X n
  | 0, _, s, _, hshat =>
    let ⟨a, haX, _⟩ := hshat ∅ (Finset.empty_subset s)
    (hasLocalTwoRankAtLeast_zero φ M _).mpr ⟨a, haX⟩
  | n + 1, _, s, hcard, hshat => by
    classical
    rcases Finset.card_pos.mp (by omega : 0 < s.card) with ⟨b₀, hb₀⟩
    let s' := s.erase b₀
    have hs'card : s'.card = n := by rw [Finset.card_erase_of_mem hb₀, hcard]; simp
    refine (hasLocalTwoRankAtLeast_succ φ M _ n).mpr
      ⟨b₀, hasLocalTwoRankAtLeast_of_shatters_finset n _ s' hs'card fun t ht ↦ ?_,
        hasLocalTwoRankAtLeast_of_shatters_finset n _ s' hs'card fun t ht ↦ ?_⟩
    · rcases hshat (insert b₀ t) (Finset.insert_subset hb₀ (ht.trans (Finset.erase_subset b₀ s)))
        with ⟨a, haX, ha⟩
      refine ⟨a, ⟨haX, (ha b₀ hb₀).mpr (Finset.mem_insert_self b₀ t)⟩, fun b hb ↦ ?_⟩
      rw [ha b (Finset.erase_subset b₀ s hb), Finset.mem_insert,
        or_iff_right (Finset.ne_of_mem_erase hb)]
    · rcases hshat t (ht.trans (Finset.erase_subset b₀ s)) with ⟨a, haX, ha⟩
      have hb₀not : b₀ ∉ t := fun hmem ↦ Finset.notMem_erase b₀ s (ht hmem)
      exact ⟨a, ⟨haX, fun hreal ↦ hb₀not ((ha b₀ hb₀).mp hreal)⟩,
        fun b hb ↦ ha b (Finset.erase_subset b₀ s hb)⟩

/-- **Sauer–Shelah / Littlestone Counting Bound**: if `R(Set.univ, φ, 2) ≤ d`, then the number of
distinct `φ`-types realized over any finite parameter set `B` is at most
`∑_{k ≤ d} choose(|B|, k)`. -/
theorem card_realizedPhiTypes_le_sum_choose {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {d : ℕ} (hd : ¬ φ.HasLocalTwoRankAtLeast M Set.univ (d + 1)) (B : Finset (β → M)) :
    (φ.realizedPhiTypes M B).card ≤ ∑ k ∈ Finset.Iic d, B.card.choose k := by
  classical
  let proj : Finset (β → M) → Finset B := fun S ↦ B.attach.filter (fun b ↦ b.val ∈ S)
  let 𝒜 : Finset (Finset B) := (φ.realizedPhiTypes M B).image proj
  have hinj : Set.InjOn proj (φ.realizedPhiTypes M B : Set (Finset (β → M))) := by
    intro S₁ hS₁ S₂ hS₂ hEq; ext b
    by_cases hb : b ∈ B
    · simpa [proj] using Finset.ext_iff.mp hEq ⟨b, hb⟩
    · exact ⟨fun h ↦ (hb ((mem_realizedPhiTypes_iff.mp hS₁).1 h)).elim,
        fun h ↦ (hb ((mem_realizedPhiTypes_iff.mp hS₂).1 h)).elim⟩
  have hvc : 𝒜.vcDim ≤ d := by
    change 𝒜.shatterer.sup Finset.card ≤ d
    refine Finset.sup_le fun s hs ↦ ?_
    have hshat : 𝒜.Shatters s := Finset.mem_shatterer.mp hs
    let sB : Finset (β → M) := s.map ⟨Subtype.val, Subtype.val_injective⟩
    have hrank : φ.HasLocalTwoRankAtLeast M Set.univ s.card := by
      refine hasLocalTwoRankAtLeast_of_shatters_finset s.card Set.univ sB
        (Finset.card_map _) fun t ht ↦ ?_
      let t' : Finset B := s.filter (fun x ↦ x.val ∈ t)
      have ht'sub : t' ⊆ s := Finset.filter_subset _ s
      rcases hshat.subset_iff.mp ht'sub with ⟨u, hu𝒜, huinter⟩
      rcases Finset.mem_image.mp hu𝒜 with ⟨S, hS, rfl⟩
      rcases (mem_realizedPhiTypes_iff.mp hS).2 with ⟨a, ha⟩
      refine ⟨a, trivial, fun b hb ↦ ?_⟩
      rcases Finset.mem_map.mp hb with ⟨x, hxs, rfl⟩
      have hxinter : x ∈ s ∩ proj S ↔ x ∈ t' := by rw [huinter]
      have hxb : x.val ∈ S ↔ x.val ∈ t := by simpa [proj, t', hxs] using hxinter
      simpa [Function.Embedding.coeFn_mk, ← ha x.val x.property] using hxb
    exact not_lt.mp fun hgt ↦ hd (hrank.mono hgt)
  calc
    (φ.realizedPhiTypes M B).card = 𝒜.card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ 𝒜.shatterer.card := Finset.card_le_card_shatterer 𝒜
    _ ≤ ∑ k ∈ Finset.Iic 𝒜.vcDim, (Fintype.card B).choose k := Finset.card_shatterer_le_sum_vcDim
    _ = ∑ k ∈ Finset.Iic 𝒜.vcDim, B.card.choose k := by simp
    _ ≤ ∑ k ∈ Finset.Iic d, B.card.choose k :=
      Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hvc)

private theorem sum_choose_le_succ_pow (n : ℕ) :
    ∀ d : ℕ, ∑ k ∈ Finset.Iic d, n.choose k ≤ (n + 1) ^ d
  | 0 => by rw [← Nat.range_succ_eq_Iic]; simp
  | d + 1 => by
    rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Nat.range_succ_eq_Iic]
    have h1 : n.choose (d + 1) ≤ n ^ (d + 1) := by
      have hm : n.choose (d + 1) * (d + 1).factorial = n.descFactorial (d + 1) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      exact ((Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)).trans hm.le).trans
        (Nat.descFactorial_le_pow n (d + 1))
    rw [pow_succ'] at h1
    have hch : n.choose (d + 1) ≤ n * (n + 1) ^ d :=
      h1.trans (Nat.mul_le_mul_left n (Nat.pow_le_pow_left (Nat.le_succ n) d))
    calc (∑ k ∈ Finset.Iic d, n.choose k) + n.choose (d + 1)
        ≤ (n + 1) ^ d + n * (n + 1) ^ d := Nat.add_le_add (sum_choose_le_succ_pow n d) hch
      _ = (n + 1) ^ (d + 1) := by ring

/-- Clean polynomial Sauer–Shelah bound: `|(φ.realizedPhiTypes M B)| ≤ (|B| + 1)^d`. -/
theorem card_realizedPhiTypes_le_pow {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {d : ℕ} (hd : ¬ φ.HasLocalTwoRankAtLeast M Set.univ (d + 1)) (B : Finset (β → M)) :
    (φ.realizedPhiTypes M B).card ≤ (B.card + 1) ^ d :=
  (card_realizedPhiTypes_le_sum_choose hd B).trans (sum_choose_le_succ_pow B.card d)

/-- Real exponential Sauer–Shelah bound: for `1 ≤ B.card`,
`|(φ.realizedPhiTypes M B)| ≤ (e * |B|)^d`. -/
theorem card_realizedPhiTypes_le_exp_pow {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {d : ℕ} (hd : ¬ φ.HasLocalTwoRankAtLeast M Set.univ (d + 1)) {B : Finset (β → M)}
    (hB : 1 ≤ B.card) :
    ((φ.realizedPhiTypes M B).card : ℝ) ≤ (Real.exp 1 * (B.card : ℝ)) ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · simpa using (Nat.cast_le (α := ℝ)).mpr (by simpa using card_realizedPhiTypes_le_pow hd B)
  · have hsum : ((φ.realizedPhiTypes M B).card : ℝ) ≤
        ∑ k ∈ Finset.Iic d, (B.card.choose k : ℝ) := by
      exact_mod_cast card_realizedPhiTypes_le_sum_choose hd B
    have hBn : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB
    have hterm : ∀ k ∈ Finset.Iic d,
        (B.card.choose k : ℝ) ≤ (B.card : ℝ) ^ d * ((1 : ℝ) ^ k / (k.factorial : ℝ)) := by
      intro k hk
      have hch : (B.card.choose k : ℝ) ≤ (B.card : ℝ) ^ k / (k.factorial : ℝ) := by
        simpa using Nat.choose_le_pow_div (α := ℝ) k B.card
      have hpow : (B.card : ℝ) ^ k ≤ (B.card : ℝ) ^ d :=
        pow_le_pow_right₀ hBn (Finset.mem_Iic.mp hk)
      calc (B.card.choose k : ℝ) ≤ (B.card : ℝ) ^ k / (k.factorial : ℝ) := hch
        _ ≤ (B.card : ℝ) ^ d / (k.factorial : ℝ) := by gcongr
        _ = (B.card : ℝ) ^ d * ((1 : ℝ) ^ k / (k.factorial : ℝ)) := by ring
    have hexp_sum : ∑ k ∈ Finset.Iic d, ((1 : ℝ) ^ k / (k.factorial : ℝ)) ≤ Real.exp 1 := by
      rw [← Nat.range_succ_eq_Iic]; exact Real.sum_le_exp_of_nonneg (by positivity) (d + 1)
    have hexp_le : Real.exp 1 ≤ (Real.exp 1) ^ d := by
      simpa using pow_le_pow_right₀ (Real.one_le_exp (by norm_num)) hdpos
    calc ((φ.realizedPhiTypes M B).card : ℝ) ≤ ∑ k ∈ Finset.Iic d, (B.card.choose k : ℝ) := hsum
      _ ≤ ∑ k ∈ Finset.Iic d, (B.card : ℝ) ^ d * ((1 : ℝ) ^ k / (k.factorial : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (B.card : ℝ) ^ d * ∑ k ∈ Finset.Iic d, ((1 : ℝ) ^ k / (k.factorial : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (B.card : ℝ) ^ d * Real.exp 1 := by gcongr
      _ ≤ (B.card : ℝ) ^ d * (Real.exp 1) ^ d := by gcongr
      _ = (Real.exp 1 * (B.card : ℝ)) ^ d := by rw [mul_pow, mul_comm]

private theorem exists_finset_hasLocalTwoRankAtLeast {φ : L.Formula (α ⊕ β)} {M : Type w}
    [L.Structure M] : ∀ r : ℕ, ∀ X : Set (α → M), φ.HasLocalTwoRankAtLeast M X r →
      ∃ F : Finset (α → M), (F : Set (α → M)) ⊆ X ∧
        φ.HasLocalTwoRankAtLeast M (F : Set (α → M)) r
  | 0, _, hr =>
    let ⟨a, ha⟩ := (hasLocalTwoRankAtLeast_zero φ M _).mp hr
    ⟨{a}, by simpa using ha,
      (hasLocalTwoRankAtLeast_zero φ M _).mpr ⟨a, Finset.mem_coe.mpr (by simp)⟩⟩
  | r + 1, _, hr => by
    classical
    rcases (hasLocalTwoRankAtLeast_succ φ M _ r).mp hr with ⟨b, hpos, hneg⟩
    rcases exists_finset_hasLocalTwoRankAtLeast r _ hpos with ⟨F₁, hF₁sub, hF₁r⟩
    rcases exists_finset_hasLocalTwoRankAtLeast r _ hneg with ⟨F₂, hF₂sub, hF₂r⟩
    refine ⟨F₁ ∪ F₂, ?_, (hasLocalTwoRankAtLeast_succ φ M _ r).mpr ⟨b, ?_, ?_⟩⟩
    · rw [Finset.coe_union]; exact Set.union_subset
        (hF₁sub.trans Set.inter_subset_left) (hF₂sub.trans Set.inter_subset_left)
    · exact hF₁r.mono_set fun _ ha ↦ ⟨Finset.mem_coe.mpr (Finset.mem_union_left F₂ ha),
        (hF₁sub ha).2⟩
    · exact hF₂r.mono_set fun _ ha ↦ ⟨Finset.mem_coe.mpr (Finset.mem_union_right F₁ ha),
        (hF₂sub ha).2⟩

private def majSet (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M]
    (B : Set (β → M)) (P : (β → M) → Prop) (pol : Bool) {t : ℕ} (a : Fin t → α → M)
    (S : Finset (Fin t)) : Set (β → M) :=
  {b ∈ B | (P b ↔ pol = true) ∧ ∀ i ∈ S, φ.Realize (Sum.elim (a i) b) ↔ pol = false}

private theorem exists_majorityVote_seq {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {B : Set (β → M)} {d : ℕ} (hd : ¬ (φ.relabel Sum.swap).HasLocalTwoRankAtLeast M B (d + 1))
    {P : (β → M) → Prop}
    (hP : ∀ F : Finset (β → M), (F : Set (β → M)) ⊆ B →
      ∃ a : α → M, ∀ b ∈ F, φ.Realize (Sum.elim a b) ↔ P b) :
    ∀ t : ℕ, ∃ a : Fin t → α → M, ∀ (pol : Bool) (S : Finset (Fin t)), S.card ≤ d + 1 →
      ¬ (φ.relabel Sum.swap).HasLocalTwoRankAtLeast M (majSet φ M B P pol a S) (d + 1 - S.card)
  | 0 => ⟨Fin.elim0, fun _ S _ ↦ by
      have hS : S = ∅ := Finset.eq_empty_of_isEmpty S; subst hS
      exact fun h ↦ hd (h.mono_set fun _ hb ↦ by dsimp only [majSet] at hb; exact hb.1)⟩
  | t + 1 => by
    classical
    rcases exists_majorityVote_seq hd hP t with ⟨a, ha⟩
    let pick (pol : Bool) (S : Finset (Fin t)) : Finset (β → M) :=
      if h : S.card ≤ d ∧
          (φ.relabel Sum.swap).HasLocalTwoRankAtLeast M (majSet φ M B P pol a S) (d - S.card) then
        (exists_finset_hasLocalTwoRankAtLeast (d - S.card) _ h.2).choose
      else ∅
    let Fall : Finset (β → M) := Finset.univ.biUnion fun p : Bool × Finset (Fin t) ↦ pick p.1 p.2
    have hFallSub : (Fall : Set (β → M)) ⊆ B := by
      intro b hb; rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hb) with ⟨⟨pol, S⟩, _, hS⟩
      simp only [pick] at hS; split_ifs at hS with hcond
      · exact ((exists_finset_hasLocalTwoRankAtLeast (d - S.card) _ hcond.2).choose_spec.1 hS).1
      · simp at hS
    rcases hP Fall hFallSub with ⟨aNew, haNew⟩
    let a' : Fin (t + 1) → α → M := Fin.snoc a aNew
    refine ⟨a', fun pol S' hS'card ↦ ?_⟩
    by_cases hlast : Fin.last t ∈ S'
    · let S : Finset (Fin t) := (S'.erase (Fin.last t)).preimage Fin.castSucc
        (Fin.castSucc_injective t).injOn
      have himg : S.image Fin.castSucc = S'.erase (Fin.last t) := by
        ext x; simp only [S, Finset.mem_image, Finset.mem_preimage, Finset.mem_erase]
        refine ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun ⟨hne, hx⟩ ↦
          ⟨x.castPred hne, ⟨hne, by simpa [Fin.castSucc_castPred x hne] using hx⟩,
            Fin.castSucc_castPred x hne⟩⟩
      have hScard : S.card + 1 = S'.card := by
        rw [← Finset.card_image_of_injective S (Fin.castSucc_injective t), himg,
          Finset.card_erase_add_one hlast]
      have hSd : S.card ≤ d := by omega
      have hSetEq : majSet φ M B P pol a' S' = majSet φ M B P pol a S ∩
          {b | (φ.relabel Sum.swap).Realize (Sum.elim b aNew) ↔ pol = false} := by
        ext b; simp only [majSet, Set.mem_inter_iff, Set.mem_ofPred_eq, realize_relabel_swap]
        refine ⟨fun ⟨hbB, hPb, hall⟩ ↦ ⟨⟨hbB, hPb, fun i hi ↦ ?_⟩, ?_⟩,
          fun ⟨⟨hbB, hPb, hall⟩, hnew⟩ ↦ ⟨hbB, hPb, fun j hj ↦ ?_⟩⟩
        · simpa [a', Fin.snoc_castSucc] using
            hall i.castSucc (Finset.mem_erase.mp (Finset.mem_preimage.mp hi)).2
        · simpa [a', Fin.snoc_last] using hall (Fin.last t) hlast
        · by_cases hjeq : j = Fin.last t
          · subst hjeq; simpa [a', Fin.snoc_last] using hnew
          · have hmem : j.castPred hjeq ∈ S := by
              rw [Finset.mem_preimage, Fin.castSucc_castPred]; exact Finset.mem_erase.mpr ⟨hjeq, hj⟩
            have h1 := hall (j.castPred hjeq) hmem
            dsimp only [a']; rwa [← Fin.castSucc_castPred j hjeq, Fin.snoc_castSucc]
      rw [show d + 1 - S'.card = d - S.card by omega, hSetEq]; intro hBranch
      have hcond : S.card ≤ d ∧
          (φ.relabel Sum.swap).HasLocalTwoRankAtLeast M (majSet φ M B P pol a S) (d - S.card) :=
        ⟨hSd, hBranch.mono_set Set.inter_subset_left⟩
      have hFspec := (exists_finset_hasLocalTwoRankAtLeast (d - S.card) _ hcond.2).choose_spec
      set F := (exists_finset_hasLocalTwoRankAtLeast (d - S.card) _ hcond.2).choose
      have hFsub : (F : Set (β → M)) ⊆ majSet φ M B P pol a S ∩
          {b | (φ.relabel Sum.swap).Realize (Sum.elim b aNew) ↔ pol = true} := by
        intro b hb; have hbY := hFspec.1 hb
        have hpick : b ∈ pick pol S := by simp only [pick, hcond]; exact hb
        refine ⟨hbY, ?_⟩; simp only [Set.mem_ofPred_eq, realize_relabel_swap]
        exact (haNew b (Finset.mem_biUnion.mpr ⟨(pol, S), Finset.mem_univ _, hpick⟩)).trans hbY.2.1
      have hOther := hFspec.2.mono_set hFsub
      have hStep : (φ.relabel Sum.swap).HasLocalTwoRankAtLeast M (majSet φ M B P pol a S)
          (d + 1 - S.card) := by
        rw [show d + 1 - S.card = (d - S.card) + 1 by omega, hasLocalTwoRankAtLeast_succ]
        cases pol
        · exact ⟨aNew,
            hBranch.mono_set (Set.inter_subset_inter_right _ fun _ hb ↦ by simpa using hb),
            hOther.mono_set (Set.inter_subset_inter_right _ fun _ hb ↦ by simpa using hb)⟩
        · exact ⟨aNew,
            hOther.mono_set (Set.inter_subset_inter_right _ fun _ hb ↦ by simpa using hb),
            hBranch.mono_set (Set.inter_subset_inter_right _ fun _ hb ↦ by simpa using hb)⟩
      exact ha pol S (by omega) hStep
    · let S : Finset (Fin t) := S'.preimage Fin.castSucc (Fin.castSucc_injective t).injOn
      have himg : S.image Fin.castSucc = S' := by
        ext x; simp only [S, Finset.mem_image, Finset.mem_preimage]
        refine ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hx ↦ ?_⟩
        have hne : x ≠ Fin.last t := fun h ↦ hlast (h ▸ hx)
        exact ⟨x.castPred hne, by simpa [Fin.castSucc_castPred x hne] using hx,
          Fin.castSucc_castPred x hne⟩
      have hScard : S.card = S'.card := by
        rw [← Finset.card_image_of_injective S (Fin.castSucc_injective t), himg]
      have hSetEq : majSet φ M B P pol a' S' = majSet φ M B P pol a S := by
        ext b; simp only [majSet, Set.mem_ofPred_eq]
        refine ⟨fun ⟨hbB, hPb, hall⟩ ↦ ⟨hbB, hPb, fun i hi ↦ ?_⟩,
          fun ⟨hbB, hPb, hall⟩ ↦ ⟨hbB, hPb, fun j hj ↦ ?_⟩⟩
        · simpa [a', Fin.snoc_castSucc] using hall i.castSucc (Finset.mem_preimage.mp hi)
        · have hne : j ≠ Fin.last t := fun h ↦ hlast (h ▸ hj)
          have hmem : j.castPred hne ∈ S := by
            rw [Finset.mem_preimage, Fin.castSucc_castPred]; exact hj
          have h1 := hall (j.castPred hne) hmem
          dsimp only [a']; rwa [← Fin.castSucc_castPred j hne, Fin.snoc_castSucc]
      rw [← hScard, hSetEq]; exact ha pol S (hScard ▸ hS'card)

/-- **Uniform Majority-Vote Definability of `φ`-Types**: if the swapped formula
`φ* = φ.relabel Sum.swap` has Shelah `2`-rank at most `d` on `B`, then every finitely satisfiable
`φ`-type `P` over `B` is uniformly defined on `B` by a strict majority vote of `2 * d + 1`
object tuples `a : Fin (2 * d + 1) → α → M`. -/
theorem phiType_definable_by_majorityVote {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {B : Set (β → M)} {d : ℕ} (hd : ¬ (φ.relabel Sum.swap).HasLocalTwoRankAtLeast M B (d + 1))
    {P : (β → M) → Prop}
    (hP : ∀ F : Finset (β → M), (F : Set (β → M)) ⊆ B →
      ∃ a : α → M, ∀ b ∈ F, φ.Realize (Sum.elim a b) ↔ P b) :
    ∃ a : Fin (2 * d + 1) → α → M, ∀ b ∈ B,
      P b ↔ d + 1 ≤ (Finset.univ.filter fun i : Fin (2 * d + 1) ↦
        @decide (φ.Realize (Sum.elim (a i) b)) (Classical.propDecidable _)).card := by
  classical
  rcases exists_majorityVote_seq hd hP (2 * d + 1) with ⟨a, ha⟩
  refine ⟨a, fun b hbB ↦ ?_⟩
  let Spos := Finset.univ.filter fun i : Fin (2 * d + 1) ↦
    @decide (φ.Realize (Sum.elim (a i) b)) (Classical.propDecidable _)
  let Sneg := Finset.univ.filter fun i : Fin (2 * d + 1) ↦
    !(@decide (φ.Realize (Sum.elim (a i) b)) (Classical.propDecidable _))
  have hsum : Spos.card + Sneg.card = 2 * d + 1 := by
    have hcard := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * d + 1))))
      (p := fun i ↦ @decide (φ.Realize (Sum.elim (a i) b)) (Classical.propDecidable _) = true)
    have hSnegEq : Sneg = Finset.univ.filter (fun i ↦
        ¬ (@decide (φ.Realize (Sum.elim (a i) b)) (Classical.propDecidable _) = true)) := by
      ext i; simp [Sneg]
    simpa [Spos, hSnegEq] using hcard
  constructor
  · intro hPb; by_contra hlt
    have hge : d + 1 ≤ Sneg.card := by dsimp only [Spos] at hsum; omega
    rcases Finset.exists_subset_card_eq hge with ⟨S₀, hS₀sub, hS₀card⟩
    have hbmem : b ∈ majSet φ M B P true a S₀ := ⟨hbB, by simp [hPb], fun i hi ↦ by
      have hn := (Finset.mem_filter.mp (hS₀sub hi)).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hn; simp [hn]⟩
    have h0 := ha true S₀ (le_of_eq hS₀card)
    rw [hS₀card, Nat.sub_self, hasLocalTwoRankAtLeast_zero] at h0; exact h0 ⟨b, hbmem⟩
  · intro hge; by_contra hnotPb
    rcases Finset.exists_subset_card_eq hge with ⟨S₀, hS₀sub, hS₀card⟩
    have hbmem : b ∈ majSet φ M B P false a S₀ := ⟨hbB, by simp [hnotPb], fun i hi ↦ by
      have hp := (Finset.mem_filter.mp (hS₀sub hi)).2
      simp only [decide_eq_true_eq] at hp; simp [hp]⟩
    have h0 := ha false S₀ (le_of_eq hS₀card)
    rw [hS₀card, Nat.sub_self, hasLocalTwoRankAtLeast_zero] at h0; exact h0 ⟨b, hbmem⟩

/-- **Minimal-Rank (SOA) Definability of `φ`-Types**: if `R(Set.univ, φ, 2) ≤ d`, then for any
finitely satisfiable `φ`-type `P` over `B` there exist a finite subset `F₀ ⊆ B` and a minimal
rank `r ≤ d` such that `P b` holds if and only if intersecting the `F₀`-realizers with
`φ(·, b)` preserves rank `r`. -/
theorem phiType_definable_by_minRank {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {B : Set (β → M)} {d : ℕ} (hd : ¬ φ.HasLocalTwoRankAtLeast M Set.univ (d + 1))
    {P : (β → M) → Prop}
    (hP : ∀ F : Finset (β → M), (F : Set (β → M)) ⊆ B →
      ∃ a : α → M, ∀ b ∈ F, φ.Realize (Sum.elim a b) ↔ P b) :
    ∃ (F₀ : Finset (β → M)) (r : ℕ), (F₀ : Set (β → M)) ⊆ B ∧ r ≤ d ∧
      ∀ b ∈ B, P b ↔ φ.HasLocalTwoRankAtLeast M
        ({a : α → M | ∀ c ∈ F₀, φ.Realize (Sum.elim a c) ↔ P c} ∩
          {a : α → M | φ.Realize (Sum.elim a b)}) r := by
  classical
  let X : Finset (β → M) → Set (α → M) := fun F ↦
    {a : α → M | ∀ c ∈ F, φ.Realize (Sum.elim a c) ↔ P c}
  have hex : ∃ r : ℕ, ∃ F : Finset (β → M),
      (F : Set (β → M)) ⊆ B ∧ ¬ φ.HasLocalTwoRankAtLeast M (X F) (r + 1) :=
    ⟨d, ∅, by simp, fun h ↦ hd (h.mono_set (Set.subset_univ _))⟩
  let r := Nat.find hex
  rcases Nat.find_spec hex with ⟨F₀, hF₀sub, hF₀not⟩
  have hr_le : r ≤ d := Nat.find_min' hex ⟨∅, by simp, fun h ↦ hd (h.mono_set (Set.subset_univ _))⟩
  have hX_ge : ∀ F : Finset (β → M), (F : Set (β → M)) ⊆ B →
    φ.HasLocalTwoRankAtLeast M (X F) r := by
    intro F hFsub; cases hr0 : r with
    | zero =>
      rcases hP F hFsub with ⟨a, ha⟩
      exact (hasLocalTwoRankAtLeast_zero φ M _).mpr ⟨a, ha⟩
    | succ r' => by_contra hnot; exact Nat.find_min hex (by omega) ⟨F, hFsub, hnot⟩
  refine ⟨F₀, r, hF₀sub, hr_le, fun b hbB ↦ ?_⟩
  have hinsSub : ((insert b F₀ : Finset (β → M)) : Set (β → M)) ⊆ B := by
    rw [Finset.coe_insert]; exact Set.insert_subset hbB hF₀sub
  constructor
  · intro hPb
    have hEq : X (insert b F₀) = X F₀ ∩ {a : α → M | φ.Realize (Sum.elim a b)} := by
      ext a; simp only [X, Set.mem_ofPred_eq, Finset.mem_insert, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨fun c hc ↦ h c (Or.inr hc), (h b (Or.inl rfl)).mpr hPb⟩,
        fun ⟨h1, h2⟩ c hc ↦ hc.elim (fun hcb ↦ hcb ▸ ⟨fun _ ↦ hPb, fun _ ↦ h2⟩) (h1 c)⟩
    rw [← hEq]; exact hX_ge (insert b F₀) hinsSub
  · intro hpos; by_contra hnotPb
    have hEq : X (insert b F₀) = X F₀ ∩ {a : α → M | ¬ φ.Realize (Sum.elim a b)} := by
      ext a; simp only [X, Set.mem_ofPred_eq, Finset.mem_insert, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨fun c hc ↦ h c (Or.inr hc), fun hr ↦ hnotPb ((h b (Or.inl rfl)).mp hr)⟩,
        fun ⟨h1, h2⟩ c hc ↦
          hc.elim (fun hcb ↦ hcb ▸ ⟨fun hr ↦ (h2 hr).elim, fun hp ↦ (hnotPb hp).elim⟩) (h1 c)⟩
    exact hF₀not ((hasLocalTwoRankAtLeast_succ φ M _ r).mpr
      ⟨b, hpos, hEq ▸ hX_ge (insert b F₀) hinsSub⟩)

end CountingAndDefinability

end FirstOrder.Language.Formula

/-! ### Section 5: Positive and Negative Instantiation and Sharpness Witnesses -/

namespace FirstOrder.Language

section Witnesses

/-- Binary relation symbol for a single binary relation language. -/
inductive BinaryRelSymb : ℕ → Type
  | rel : BinaryRelSymb 2

/-- First-order language with a single binary relation symbol. -/
@[expose] def binaryRelLanguage : Language.{0, 0} :=
  ⟨fun _ ↦ Empty, BinaryRelSymb⟩

/-- Structure on `M` interpreting `BinaryRelSymb.rel` as a given binary relation `E`. -/
@[expose, instance_reducible] def binaryRelStructure {M : Type w} (E : M → M → Prop) :
    binaryRelLanguage.Structure M where
  funMap f := Empty.elim f
  RelMap
    | .rel, v => E (v 0) (v 1)

/-- The atomic partitioned formula `E(x, y)` in `binaryRelLanguage`. -/
@[expose] def binaryRelFormula : binaryRelLanguage.Formula (Unit ⊕ Unit) :=
  Relations.boundedFormula₂ BinaryRelSymb.rel
    (Term.var (Sum.inl (Sum.inl ()))) (Term.var (Sum.inl (Sum.inr ())))

/-- Semantic evaluation of `binaryRelFormula`. -/
theorem realize_binaryRelFormula {M : Type w} (E : M → M → Prop) (v : Unit ⊕ Unit → M) :
    @Formula.Realize binaryRelLanguage M (binaryRelStructure E) (Unit ⊕ Unit)
      binaryRelFormula v ↔ E (v (Sum.inl ())) (v (Sum.inr ())) := by
  let _ : binaryRelLanguage.Structure M := binaryRelStructure E; rfl

/-- No equivalence relation admits a `2`-ladder. -/
theorem not_hasKLadder_two_of_equivalence {M : Type w} {E : M → M → Prop} (hE : Equivalence E) :
    ¬ @Formula.HasKLadder binaryRelLanguage Unit Unit binaryRelFormula M
        (binaryRelStructure E) 2 := by
  let _ : binaryRelLanguage.Structure M := binaryRelStructure E
  rintro ⟨a, b, hab⟩
  have h00 := (realize_binaryRelFormula E _).mp ((hab 0 0).mpr (by decide))
  have h01 := (realize_binaryRelFormula E _).mp ((hab 0 1).mpr (by decide))
  have h11 := (realize_binaryRelFormula E _).mp ((hab 1 1).mpr (by decide))
  exact absurd ((hab 1 0).mp ((realize_binaryRelFormula E _).mpr
    (hE.trans (hE.trans h11 (hE.symm h01)) h00))) (by decide)

/-- Every equivalence relation is finitely stable as a partitioned binary formula. -/
theorem isFinitelyStable_of_equivalence {M : Type w} {E : M → M → Prop} (hE : Equivalence E) :
    @Formula.IsFinitelyStable binaryRelLanguage Unit Unit binaryRelFormula M
      (binaryRelStructure E) := by
  let _ : binaryRelLanguage.Structure M := binaryRelStructure E
  exact Formula.isFinitelyStable_iff.mpr ⟨2, not_hasKLadder_two_of_equivalence hE⟩

/-- Every equivalence relation has ladder index at most `1`. -/
theorem ladderIndex_le_one_of_equivalence {M : Type w} {E : M → M → Prop} (hE : Equivalence E) :
    @Formula.ladderIndex binaryRelLanguage Unit Unit binaryRelFormula M
      (binaryRelStructure E) ≤ 1 := by
  let _ : binaryRelLanguage.Structure M := binaryRelStructure E
  exact Order.le_of_lt_succ
    (Formula.ladderIndex_lt_of_not_hasKLadder (not_hasKLadder_two_of_equivalence hE))

/-- Every equivalence relation has local Shelah `2`-rank at most `1`. -/
theorem shelahTwoRank_le_one_of_equivalence {M : Type w} {E : M → M → Prop} (hE : Equivalence E) :
    @Formula.shelahTwoRank binaryRelLanguage Unit Unit binaryRelFormula M
      (binaryRelStructure E) Set.univ ≤ ((1 : ℕ∞) : WithBot ℕ∞) := by
  let _ : binaryRelLanguage.Structure M := binaryRelStructure E
  have hnot2 : ¬ binaryRelFormula.HasLocalTwoRankAtLeast M Set.univ 2 := by
    rw [Formula.hasLocalTwoRankAtLeast_succ]
    rintro ⟨b₀, hpos, _⟩
    rw [Formula.hasLocalTwoRankAtLeast_succ] at hpos
    rcases hpos with ⟨b₁, h1, h2⟩
    rw [Formula.hasLocalTwoRankAtLeast_zero] at h1 h2
    rcases h1 with ⟨a₁, ⟨_, h10⟩, h11⟩
    rcases h2 with ⟨a₂, ⟨_, h20⟩, h21⟩
    rw [Set.mem_ofPred_eq, realize_binaryRelFormula] at h10 h11 h20 h21
    exact h21 (hE.trans (hE.trans h20 (hE.symm h10)) h11)
  rw [Formula.shelahTwoRank_def]
  exact iSup₂_le fun h hr ↦
    WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (not_lt.mp fun hgt ↦ hnot2 (hr.mono hgt)))

/-- Infinite positive witness: congruence modulo `2` on `ℤ` is finitely stable with exact ladder
index `1` and exact Shelah `2`-rank `1`. -/
theorem modTwo_int_equivalence_witness :
    let E : ℤ → ℤ → Prop := fun x y ↦ x % 2 = y % 2
    @Formula.IsFinitelyStable binaryRelLanguage Unit Unit binaryRelFormula ℤ
      (binaryRelStructure E) ∧
    @Formula.ladderIndex binaryRelLanguage Unit Unit binaryRelFormula ℤ
      (binaryRelStructure E) = 1 ∧
    @Formula.shelahTwoRank binaryRelLanguage Unit Unit binaryRelFormula ℤ
      (binaryRelStructure E) Set.univ = ((1 : ℕ∞) : WithBot ℕ∞) := by
  intro E; let _ : binaryRelLanguage.Structure ℤ := binaryRelStructure E
  have hE : Equivalence E := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
  refine ⟨isFinitelyStable_of_equivalence hE,
    le_antisymm (ladderIndex_le_one_of_equivalence hE)
    (Formula.le_ladderIndex_of_hasKLadder ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun i j ↦ ?_⟩),
    le_antisymm (shelahTwoRank_le_one_of_equivalence hE)
      (Formula.natCast_le_shelahTwoRank_iff.mpr ?_)⟩
  · rw [realize_binaryRelFormula]; simp [E, Fin.eq_zero i, Fin.eq_zero j]
  · rw [show (1 : ℕ) = 0 + 1 from rfl, Formula.hasLocalTwoRankAtLeast_succ]
    refine ⟨fun _ ↦ 0,
      (Formula.hasLocalTwoRankAtLeast_zero _ _ _).mpr ⟨fun _ ↦ 0, trivial, ?_⟩,
      (Formula.hasLocalTwoRankAtLeast_zero _ _ _).mpr ⟨fun _ ↦ 1, trivial, ?_⟩⟩
    · rw [Set.mem_ofPred_eq, realize_binaryRelFormula]; decide
    · rw [Set.mem_ofPred_eq, realize_binaryRelFormula]; decide

/-- Function symbols for an additive abelian group with a distinguished subgroup predicate. -/
inductive AddGroupFuncSymb : ℕ → Type
  | zero : AddGroupFuncSymb 0
  | add : AddGroupFuncSymb 2
  | neg : AddGroupFuncSymb 1

/-- Relation symbols for a distinguished subgroup predicate. -/
inductive AddGroupRelSymb : ℕ → Type
  | memSubgroup : AddGroupRelSymb 1

/-- First-order language of an additive group expanded by a unary subgroup predicate. -/
@[expose] def addGroupCosetLanguage : Language.{0, 0} := ⟨AddGroupFuncSymb, AddGroupRelSymb⟩

/-- Canonical `addGroupCosetLanguage`-structure on an `AddCommGroup G` with subgroup `H`. -/
@[expose, instance_reducible] def addGroupCosetStructure (G : Type w) [AddCommGroup G]
    (H : AddSubgroup G) : addGroupCosetLanguage.Structure G where
  funMap
    | .zero, _ => 0
    | .add, v => v 0 + v 1
    | .neg, v => -(v 0)
  RelMap
    | .memSubgroup, v => v 0 ∈ H

/-- The partitioned group-addition equation formula `x + y = z` (`α = Unit`, `β = Unit ⊕ Unit`). -/
@[expose] def addGroupEqFormula : addGroupCosetLanguage.Formula (Unit ⊕ (Unit ⊕ Unit)) :=
  (Functions.apply₂ AddGroupFuncSymb.add
    (Term.var (Sum.inl ())) (Term.var (Sum.inr (Sum.inl ())))).equal
    (Term.var (Sum.inr (Sum.inr ())))

/-- The partitioned coset-membership formula `x - y ∈ H` in `addGroupCosetLanguage`. -/
@[expose] def addGroupCosetFormula : addGroupCosetLanguage.Formula (Unit ⊕ (Unit ⊕ Unit)) :=
  Relations.boundedFormula₁ AddGroupRelSymb.memSubgroup
    (Functions.apply₂ AddGroupFuncSymb.add (Term.var (Sum.inl (Sum.inl ())))
      (Functions.apply₁ AddGroupFuncSymb.neg (Term.var (Sum.inl (Sum.inr (Sum.inl ()))))))

/-- Semantic evaluation of `addGroupEqFormula`. -/
theorem realize_addGroupEqFormula {G : Type w} [AddCommGroup G] (H : AddSubgroup G)
    (v : Unit ⊕ (Unit ⊕ Unit) → G) :
    @Formula.Realize addGroupCosetLanguage G (addGroupCosetStructure G H) _
      addGroupEqFormula v ↔
      v (Sum.inl ()) + v (Sum.inr (Sum.inl ())) = v (Sum.inr (Sum.inr ())) := by
  let _ : addGroupCosetLanguage.Structure G := addGroupCosetStructure G H; rfl

/-- Semantic evaluation of `addGroupCosetFormula`. -/
theorem realize_addGroupCosetFormula {G : Type w} [AddCommGroup G] (H : AddSubgroup G)
    (v : Unit ⊕ (Unit ⊕ Unit) → G) :
    @Formula.Realize addGroupCosetLanguage G (addGroupCosetStructure G H) _
      addGroupCosetFormula v ↔ v (Sum.inl ()) - v (Sum.inr (Sum.inl ())) ∈ H := by
  let _ : addGroupCosetLanguage.Structure G := addGroupCosetStructure G H
  rw [sub_eq_add_neg]; rfl

/-- In any abelian group `G`, the addition equation `x + y = z` admits no `2`-ladder and is
therefore finitely stable. -/
theorem not_hasKLadder_two_addGroupEqFormula (G : Type w) [AddCommGroup G] (H : AddSubgroup G) :
    ¬ @Formula.HasKLadder addGroupCosetLanguage Unit (Unit ⊕ Unit) addGroupEqFormula G
      (addGroupCosetStructure G H) 2 := by
  let _ : addGroupCosetLanguage.Structure G := addGroupCosetStructure G H
  rintro ⟨a, b, hab⟩
  have h00 : a 0 () + b 0 (Sum.inl ()) = b 0 (Sum.inr ()) :=
    (realize_addGroupEqFormula H _).mp ((hab 0 0).mpr (by decide))
  have h01 : a 0 () + b 1 (Sum.inl ()) = b 1 (Sum.inr ()) :=
    (realize_addGroupEqFormula H _).mp ((hab 0 1).mpr (by decide))
  have h11 : a 1 () + b 1 (Sum.inl ()) = b 1 (Sum.inr ()) :=
    (realize_addGroupEqFormula H _).mp ((hab 1 1).mpr (by decide))
  have haeq : a 1 () = a 0 () := add_right_cancel (h11.trans h01.symm)
  have h10 : a 1 () + b 0 (Sum.inl ()) = b 0 (Sum.inr ()) := haeq ▸ h00
  exact absurd ((hab 1 0).mp ((realize_addGroupEqFormula H _).mpr h10)) (by decide)

/-- The addition formula `x + y = z` is finitely stable in every abelian group. -/
theorem isFinitelyStable_addGroupEqFormula (G : Type w) [AddCommGroup G] (H : AddSubgroup G) :
    @Formula.IsFinitelyStable addGroupCosetLanguage Unit (Unit ⊕ Unit) addGroupEqFormula G
      (addGroupCosetStructure G H) := by
  let _ : addGroupCosetLanguage.Structure G := addGroupCosetStructure G H
  exact Formula.isFinitelyStable_iff.mpr ⟨2, not_hasKLadder_two_addGroupEqFormula G H⟩

/-- In any abelian group `G` with subgroup `H`, the coset formula `x - y ∈ H` admits no
`2`-ladder. -/
theorem not_hasKLadder_two_addGroupCosetFormula (G : Type w) [AddCommGroup G]
    (H : AddSubgroup G) :
    ¬ @Formula.HasKLadder addGroupCosetLanguage Unit (Unit ⊕ Unit) addGroupCosetFormula G
      (addGroupCosetStructure G H) 2 := by
  let _ : addGroupCosetLanguage.Structure G := addGroupCosetStructure G H
  rintro ⟨a, b, hab⟩
  have h00 := (realize_addGroupCosetFormula H _).mp ((hab 0 0).mpr (by decide))
  have h01 := (realize_addGroupCosetFormula H _).mp ((hab 0 1).mpr (by decide))
  have h11 := (realize_addGroupCosetFormula H _).mp ((hab 1 1).mpr (by decide))
  have h10 : a 1 () - b 0 (Sum.inl ()) ∈ H := by
    rw [show a 1 () - b 0 (Sum.inl ()) = (a 1 () - b 1 (Sum.inl ())) -
        (a 0 () - b 1 (Sum.inl ())) + (a 0 () - b 0 (Sum.inl ())) by abel]
    exact H.add_mem (H.sub_mem h11 h01) h00
  exact absurd ((hab 1 0).mp ((realize_addGroupCosetFormula H _).mpr h10)) (by decide)

/-- The coset formula `x - y ∈ H` is finitely stable in every abelian group. -/
theorem isFinitelyStable_addGroupCosetFormula (G : Type w) [AddCommGroup G] (H : AddSubgroup G) :
    @Formula.IsFinitelyStable addGroupCosetLanguage Unit (Unit ⊕ Unit) addGroupCosetFormula G
      (addGroupCosetStructure G H) := by
  let _ : addGroupCosetLanguage.Structure G := addGroupCosetStructure G H
  exact Formula.isFinitelyStable_iff.mpr ⟨2, not_hasKLadder_two_addGroupCosetFormula G H⟩

/-- Disjunctive and Boolean combinations of addition and coset formulas are finitely stable in
every abelian group. -/
theorem isFinitelyStable_addGroup_bool_comb (G : Type w) [AddCommGroup G] (H : AddSubgroup G) :
    @Formula.IsFinitelyStable addGroupCosetLanguage Unit (Unit ⊕ Unit)
      (addGroupEqFormula ⊔ addGroupCosetFormula) G (addGroupCosetStructure G H) ∧
    @Formula.IsFinitelyStable addGroupCosetLanguage Unit (Unit ⊕ Unit)
      (addGroupEqFormula ⊓ ∼addGroupCosetFormula) G (addGroupCosetStructure G H) := by
  let _ : addGroupCosetLanguage.Structure G := addGroupCosetStructure G H
  exact ⟨Formula.isFinitelyStable_sup (isFinitelyStable_addGroupEqFormula G H)
      (isFinitelyStable_addGroupCosetFormula G H),
    Formula.isFinitelyStable_inf (isFinitelyStable_addGroupEqFormula G H)
      (Formula.isFinitelyStable_not (isFinitelyStable_addGroupCosetFormula G H))⟩

/-- Negative sharpness witness: `≤` on `ℤ` has `HasStrictOrderProperty`, the order property,
infinite ladder index, and infinite Shelah `2`-rank. -/
theorem leFormula_int_unstable_witness :
    @Formula.HasStrictOrderProperty Language.order Unit Unit leFormula ℤ
      (Language.orderStructure ℤ) ∧
    @Formula.HasOrderProperty Language.order Unit Unit leFormula ℤ (Language.orderStructure ℤ) ∧
    ¬ @Formula.IsFinitelyStable Language.order Unit Unit leFormula ℤ (Language.orderStructure ℤ) ∧
    @Formula.ladderIndex Language.order Unit Unit leFormula ℤ (Language.orderStructure ℤ) = ⊤ ∧
    @Formula.shelahTwoRank Language.order Unit Unit leFormula ℤ
      (Language.orderStructure ℤ) Set.univ = ⊤ := by
  let _ : Language.order.Structure ℤ := Language.orderStructure ℤ
  have hsop : leFormula.HasStrictOrderProperty ℤ := fun k ↦
    ⟨fun i _ ↦ (i.val : ℤ), fun i j hij ↦ Set.ssubset_iff_subset_ne.mpr ⟨fun a ha ↦ by
      rw [Set.mem_ofPred_eq, realize_leFormula_int] at ha ⊢
      exact le_trans ha (Int.ofNat_le.mpr hij.le), fun heq ↦ by
      dsimp only at heq
      have hmem : (fun _ : Unit ↦ (j.val : ℤ)) ∈
          {a : Unit → ℤ | leFormula.Realize (Sum.elim a fun _ ↦ (j.val : ℤ))} := by
        rw [Set.mem_ofPred_eq, realize_leFormula_int]; simp
      rw [← heq, Set.mem_ofPred_eq, realize_leFormula_int] at hmem
      simp only [Sum.elim_inl, Sum.elim_inr] at hmem
      exact not_lt_of_ge (Int.ofNat_le.mp hmem) hij⟩⟩
  have hop := hsop.hasOrderProperty
  have hnotst : ¬ leFormula.IsFinitelyStable ℤ := fun h ↦ h hop
  exact ⟨hsop, hop, hnotst, Formula.ladderIndex_eq_top_iff.mpr hop,
    by_contra fun hne ↦ hnotst ((Formula.isFinitelyStable_iff_shelahTwoRank_lt_top leFormula ℤ).mpr
      (lt_top_iff_ne_top.mpr hne))⟩

/-- Negative sharpness witness: the binary bit predicate on `ℕ` has `HasIPIn`, the order property,
and is not finitely stable. -/
theorem bitFormula_nat_ip_witness :
    @Formula.HasIPIn bitLanguage Unit Unit bitFormula ℕ natBitStructure ∧
    @Formula.HasOrderProperty bitLanguage Unit Unit bitFormula ℕ natBitStructure ∧
    ¬ @Formula.IsFinitelyStable bitLanguage Unit Unit bitFormula ℕ natBitStructure := by
  let _ : bitLanguage.Structure ℕ := natBitStructure
  have hip : bitFormula.HasIPIn ℕ := hasIPIn_bitFormula_nat
  exact ⟨hip, hip.hasOrderProperty, fun h ↦ h hip.hasOrderProperty⟩

end Witnesses

end FirstOrder.Language
