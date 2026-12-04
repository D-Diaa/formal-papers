module

public import PaperLib.SetTheory.FineStructureDeterminacy.Wadge
public import PaperLib.Topology.Separation.NormalMap

import PaperLib.SetTheory.FineStructureDeterminacy.BorelDeterminacy
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.Tactic.Tauto
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Separation.GDelta
import TauCeti.Topology.Instances.CantorSpace

/-!
# Wadge Games, Semi-Linear Ordering, Martin–Monk Well-Foundedness, and Davis Determinacy

This module develops the game-theoretic foundations of the Lipschitz and Wadge hierarchies on
sequence spaces `ℕ → A` over discrete alphabets `A`, bridging directly to
`Descriptive.lipschitzPayoff`, `Descriptive.wellFoundedOn_lipschitzStrictLT`, and
`Descriptive.borel_determinacy` (all proved under standard Lean axioms).

## Main declarations

- `SetTheory.WadgeMeasurablePcfGen.lipschitzGame`,
  `SetTheory.WadgeMeasurablePcfGen.lipschitzReduction_iff_playerTwoWins`,
  `SetTheory.WadgeMeasurablePcfGen.playerOneWins_lipschitzGame_iff`:
  Lipschitz comparison game and complete strategy characterizations for both players.
- `SetTheory.WadgeMeasurablePcfGen.wadgeEmitSet`, `SetTheory.WadgeMeasurablePcfGen.wadgeGame`,
  `SetTheory.WadgeMeasurablePcfGen.wadgeReduction_iff_playerTwoWins`,
  `SetTheory.WadgeMeasurablePcfGen.exists_contractive_of_playerOneWins_wadgeGame`:
  the Wadge game with finite passing (`Option A`), equivalence between continuous reductions and
  Player II winning strategies, and contractive reductions from Player I winning strategies.
- `SetTheory.WadgeMeasurablePcfGen.wadgeLemma_determined_semiLinearOrder`,
  `SetTheory.WadgeMeasurablePcfGen.martinMonk_wellFoundedOn_lipschitzStrictLT`,
  `SetTheory.WadgeMeasurablePcfGen.martinMonk_wellFoundedOn_wadgeStrictLT`:
  Wadge's semi-linear ordering lemma from Lipschitz or Wadge game determinacy, and Martin–Monk
  well-foundedness for both `<_L` and `<_W`.
- `SetTheory.WadgeMeasurablePcfGen.wadgeJoin`,
  `SetTheory.WadgeMeasurablePcfGen.wadgeReducible_wadgeJoin_iff`,
  `SetTheory.WadgeMeasurablePcfGen.isLipschitzSelfDual_wadgeJoin_self_compl`,
  `SetTheory.WadgeMeasurablePcfGen.wadgeStrictLT_wadgeJoin_self_compl`,
  `SetTheory.WadgeMeasurablePcfGen.wadgeReducible_wadgeJoin_self_compl_of_wadgeStrictLT`:
  self-dual vs. non-self-dual structure, universal join property, and immediate self-dual
  successor alternation above non-self-dual pairs.
- `SetTheory.WadgeMeasurablePcfGen.isFσ_of_isOpen_countable`,
  `SetTheory.WadgeMeasurablePcfGen.isGδ_of_isClosed_countable`,
  `SetTheory.WadgeMeasurablePcfGen.isDeltaZeroTwo_of_isOpenBooleanComb`,
  `SetTheory.WadgeMeasurablePcfGen.borel_determinacy_of_countable`,
  `SetTheory.WadgeMeasurablePcfGen.davis_sigmaZeroTwo_fsigma_determinacy`,
  `SetTheory.WadgeMeasurablePcfGen.davis_piZeroTwo_gdelta_determinacy`,
  `SetTheory.WadgeMeasurablePcfGen.davis_deltaZeroTwo_determinacy`,
  `SetTheory.WadgeMeasurablePcfGen.isDetermined_wadgeGame_of_borel`,
  `SetTheory.WadgeMeasurablePcfGen.borel_wadgeSemiLinearOrder`,
  `SetTheory.WadgeMeasurablePcfGen.wellFoundedOn_wadgeStrictLT_borel`:
  open/closed/Boolean-combination bridges to `Δ^0_2` and unconditional `Σ^0_2`, `Π^0_2`, `Δ^0_2`,
  and Borel determinacy, Wadge semi-linearity, and Martin–Monk well-foundedness over countable
  discrete alphabets (including `ℕ → ℕ` and `ℕ → Bool`).
- Concrete non-vacuity and sharpness witnesses separating `wadgeGame` from `lipschitzGame`,
  exhibiting clopen self-dual sets, non-self-dual open/closed sets, and non-open non-closed
  `F_σ`/`G_δ` determined payoffs on `ℕ → Bool` and `ℕ → ℕ`.
-/

public section

open Filter Function PiNat Set TopologicalSpace Topology

namespace SetTheory.WadgeMeasurablePcfGen

/-! ### Private auxiliary lemmas -/

private lemma nat_count_congr {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {n : ℕ}
    (h : ∀ k < n, p k ↔ q k) : Nat.count p n = Nat.count q n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.count_succ, Nat.count_succ, ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)]
    by_cases hp : p k
    · simp [hp, (h k (Nat.lt_succ_self k)).mp hp]
    · simp [hp, mt (h k (Nat.lt_succ_self k)).mpr hp]

private lemma nth_eq_of_forall_le_iff {p q : ℕ → Prop}
    (hp : {k : ℕ | p k}.Infinite) {n : ℕ} (hagree : ∀ k ≤ Nat.nth p n, p k ↔ q k) :
    Nat.nth q n = Nat.nth p n := by
  classical
  have hcount_eq : Nat.count q (Nat.nth p n) = n := by
    rw [nat_count_congr fun k hk ↦ (hagree k (Nat.le_of_lt hk)).symm,
      Nat.count_nth_of_infinite hp n]
  have hnth := Nat.nth_count ((hagree _ le_rfl).mp (Nat.nth_mem_of_infinite hp n))
  rwa [hcount_eq] at hnth

private lemma strictMono_eq_nth {p : ℕ → Prop} {e : ℕ → ℕ} (he : StrictMono e)
    (hrange : ∀ k : ℕ, p k ↔ k ∈ range e) (n : ℕ) : e n = Nat.nth p n := by
  classical
  have hcard : Nat.count p (e n) = n := by
    rw [Nat.count_eq_card_filter_range]
    have hfin : (Finset.range (e n)).filter p = (Finset.range n).image e := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hrange]
      exact ⟨by rintro ⟨hk, i, rfl⟩; exact ⟨i, he.lt_iff_lt.mp hk, rfl⟩,
        by rintro ⟨i, hi, rfl⟩; exact ⟨he hi, i, rfl⟩⟩
    rw [hfin, Finset.card_image_of_injective _ he.injective, Finset.card_range]
  have hnth := Nat.nth_count ((hrange (e n)).mpr ⟨n, rfl⟩)
  rw [hcard] at hnth; exact hnth.symm

private lemma infinite_of_strictMono_range {p : ℕ → Prop} {e : ℕ → ℕ} (he : StrictMono e)
    (hrange : ∀ k : ℕ, p k ↔ k ∈ range e) : {k : ℕ | p k}.Infinite := by
  rw [show {k : ℕ | p k} = range e from Set.ext hrange]
  exact Set.infinite_range_of_injective he.injective

private lemma wordCylinder_antitone {A : Type*} {x : ℕ → A} {m n : ℕ} (hmn : m ≤ n) :
    wordCylinder (Descriptive.seqPrefix x n) ⊆ wordCylinder (Descriptive.seqPrefix x m) :=
  (Descriptive.seqPrefix_prefix_of_le x hmn).wordCylinder_subset

private lemma mem_wordCylinder_seqPrefix_of_lt {A : Type*} {x y : ℕ → A} {N : ℕ}
    (h : ∀ i < N, y i = x i) : y ∈ wordCylinder (Descriptive.seqPrefix x N) := by
  rw [Descriptive.mem_wordCylinder_iff_seqPrefix_eq, Descriptive.length_seqPrefix]
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  rw [Descriptive.getElem_seqPrefix, Descriptive.getElem_seqPrefix]
  exact h i (by simpa using hi₁)

private lemma isOpen_eq_biUnion_wordCylinder {A : Type*} [TopologicalSpace A]
    {U : Set (ℕ → A)} (hU : IsOpen U) :
    U = ⋃ u ∈ {w : List A | wordCylinder w ⊆ U}, wordCylinder u := by
  ext y; simp only [mem_iUnion, mem_ofPred_eq]
  exact ⟨fun hy ↦ let ⟨N, hN⟩ := Descriptive.exists_wordCylinder_seqPrefix_subset hU hy
    ⟨Descriptive.seqPrefix y N, hN, Descriptive.self_mem_wordCylinder_seqPrefix y N⟩,
    fun ⟨_, hu, hyu⟩ ↦ hu hyu⟩

private lemma isOpen_emit_count_eq {A : Type*} [TopologicalSpace (Option A)]
    [DiscreteTopology (Option A)] (k n : ℕ) (a : A) :
    IsOpen {z : ℕ → Option A |
      z (2 * k + 1) = some a ∧ Nat.count (fun i ↦ (z (2 * i + 1)).isSome) k = n} := by
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  refine ⟨wordCylinder (Descriptive.seqPrefix z (2 * k + 2)), ?_,
    isOpen_wordCylinder _, Descriptive.self_mem_wordCylinder_seqPrefix z _⟩
  intro w hw
  rw [Descriptive.mem_wordCylinder_iff_seqPrefix_eq, Descriptive.length_seqPrefix] at hw
  have hcoord : ∀ j < 2 * k + 2, w j = z j := fun j hj ↦ by
    simpa [Descriptive.getElem_seqPrefix, hj] using congrArg (fun l ↦ l[j]?) hw
  exact ⟨by rw [hcoord (2 * k + 1) (by omega), hz.1],
    by rw [nat_count_congr (fun i hi ↦ by rw [hcoord (2 * i + 1) (by omega)]), hz.2]⟩

private lemma isOpen_eval_pred {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (m : ℕ) (p : A → Prop) : IsOpen {x : ℕ → A | p (x m)} :=
  (isOpen_discrete {a : A | p a}).preimage (continuous_apply m)

private lemma isClosed_eval_pred {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (m : ℕ) (p : A → Prop) : IsClosed {x : ℕ → A | p (x m)} :=
  (isClosed_discrete {a : A | p a}).preimage (continuous_apply m)

private lemma isOpen_isSome_at {A : Type*} [TopologicalSpace (Option A)]
    [DiscreteTopology (Option A)] (m : ℕ) : IsOpen {z : ℕ → Option A | (z m).isSome} :=
  isOpen_eval_pred m (fun o : Option A ↦ o.isSome)

private lemma isOpen_range_at {A : Type*} (e : A → ℕ) (m : ℕ) :
    IsOpen {y : ℕ → ℕ | y m ∈ range e} := isOpen_eval_pred m (· ∈ range e)

private lemma isClosed_range_at {A : Type*} (e : A → ℕ) (m : ℕ) :
    IsClosed {y : ℕ → ℕ | y m ∈ range e} := isClosed_eval_pred m (· ∈ range e)

private lemma isOpen_compl_range_at {A : Type*} (e : A → ℕ) (m : ℕ) :
    IsOpen {y : ℕ → ℕ | y m ∉ range e} := isOpen_eval_pred m (· ∉ range e)

private lemma continuous_shift {A : Type*} [TopologicalSpace A] :
    Continuous (fun x : ℕ → A ↦ fun n : ℕ ↦ x (n + 1)) :=
  continuous_pi fun n ↦ continuous_apply (n + 1)

private lemma isContractiveMap_prependSingleton {A : Type*} (a : A) :
    Descriptive.IsContractiveMap (prependWord [a]) := by
  rw [Descriptive.isContractiveMap_iff_forall_apply_congr]
  intro x y n hxy
  cases n with
  | zero => rw [prependWord_apply_of_lt (by simp), prependWord_apply_of_lt (by simp)]
  | succ k =>
    have hxk : x k = y k := by
      simpa [Descriptive.getElem_seqPrefix, Nat.lt_succ_self k] using congrArg (fun l ↦ l[k]?) hxy
    rw [prependWord_apply_of_le (by simp), prependWord_apply_of_le (by simp)]; simpa using hxk

private lemma isCausalMap_swapHead {A : Type*} (p : A → Prop) [DecidablePred p] (a₀ a₁ : A) :
    Descriptive.IsCausalMap (fun x : ℕ → A ↦ fun n ↦
      match n with | 0 => if p (x 0) then a₁ else a₀ | k + 1 => x (k + 1)) := by
  rw [Descriptive.isCausalMap_iff_forall_apply_congr]
  intro x y n hxy
  have hxn : x n = y n := by
    simpa [Descriptive.getElem_seqPrefix, Nat.lt_succ_self n] using congrArg (fun l ↦ l[n]?) hxy
  cases n <;> simp [hxn]

private lemma measurableSet_liftPayoffInjective {A : Type*} [TopologicalSpace A]
    [MeasurableSpace (ℕ → A)] [BorelSpace (ℕ → A)]
    {e : A → ℕ} (he : Injective e) {X : Set (ℕ → A)} (hX : MeasurableSet X) :
    MeasurableSet (Descriptive.liftPayoffInjective e X) := by
  have hsplit : Descriptive.liftPayoffInjective e X =
      (⋃ k : ℕ, (⋂ m : Fin (2 * k + 1), {y : ℕ → ℕ | y m.1 ∈ range e}) ∩
        {y : ℕ → ℕ | y (2 * k + 1) ∉ range e}) ∪ {y : ℕ → ℕ | ∃ x ∈ X, e ∘ x = y} := by
    ext y
    simp only [Descriptive.mem_liftPayoffInjective_iff, mem_union, mem_iUnion, mem_inter_iff,
      mem_iInter, mem_ofPred_eq]
    exact ⟨fun | .inl ⟨k, h1, h2⟩ => .inl ⟨k, fun m ↦ h1 m.1 m.2, h2⟩ | .inr h2 => .inr h2,
      fun | .inl ⟨k, h1, h2⟩ => .inl ⟨k, fun m hm ↦ h1 ⟨m, hm⟩, h2⟩ | .inr h2 => .inr h2⟩
  rw [hsplit]
  refine MeasurableSet.union (MeasurableSet.iUnion fun k ↦
    (MeasurableSet.iInter fun m : Fin (2 * k + 1) ↦ (isOpen_range_at e m.1).measurableSet).inter
      (isOpen_compl_range_at e (2 * k + 1)).measurableSet) ?_
  rcases isEmpty_or_nonempty A with hE | hNE
  · have hempty : {y : ℕ → ℕ | ∃ x ∈ X, e ∘ x = y} = ∅ := by
      ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
      exact fun x ↦ isEmptyElim (x 0)
    rw [hempty]; exact MeasurableSet.empty
  · classical
    obtain ⟨d⟩ := hNE
    let eInv : ℕ → A := fun m ↦ if h : ∃ a : A, e a = m then h.choose else d
    have heInv (a : A) : eInv (e a) = a := by
      have hex : ∃ b : A, e b = e a := ⟨a, rfl⟩
      simp only [eInv, hex, ↓reduceDIte]; exact he hex.choose_spec
    let h : (ℕ → ℕ) → (ℕ → A) := fun y n ↦ eInv (y n)
    have hh_cont : Continuous h := continuous_pi fun n ↦
      (continuous_of_discreteTopology (f := eInv)).comp (continuous_apply n)
    have hset : {y : ℕ → ℕ | ∃ x ∈ X, e ∘ x = y} =
        (⋂ n : ℕ, {y : ℕ → ℕ | y n ∈ range e}) ∩ h ⁻¹' X := by
      ext y; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
      refine ⟨fun ⟨x, hxX, hxy⟩ ↦ ?_, fun ⟨hyR, hyX⟩ ↦ ⟨h y, hyX, funext fun n ↦ ?_⟩⟩
      · subst hxy
        exact ⟨fun n ↦ ⟨x n, rfl⟩, by rwa [show h (e ∘ x) = x from funext fun n ↦ heInv (x n)]⟩
      · rcases hyR n with ⟨a, ha⟩; change e (eInv (y n)) = y n; rw [← ha, heInv]
    rw [hset]
    exact (MeasurableSet.iInter fun n ↦ (isClosed_range_at e n).measurableSet).inter
      (hh_cont.measurable hX)

/-! ### Section 1: The Lipschitz Comparison Game -/

section LipschitzGame

variable {A : Type*}

/-- The **Lipschitz comparison game** `G_L(X, Y)` for `X, Y ⊆ (ℕ → A)` represented by its
Player I winning payoff set `{z : ℕ → A | evenSubseq z ∈ X ↔ oddSubseq z ∉ Y}` (coinciding with
`Descriptive.lipschitzPayoff X Y`). Player II wins a play `z` iff
`evenSubseq z ∈ X ↔ oddSubseq z ∈ Y`. -/
def lipschitzGame (X Y : Set (ℕ → A)) : Set (ℕ → A) :=
  Descriptive.lipschitzPayoff X Y

theorem lipschitzGame_def (X Y : Set (ℕ → A)) :
    lipschitzGame X Y = Descriptive.lipschitzPayoff X Y := by rfl

@[simp, grind =] theorem mem_lipschitzGame_iff {X Y : Set (ℕ → A)} {z : ℕ → A} :
    z ∈ lipschitzGame X Y ↔ (Descriptive.evenSubseq z ∈ X ↔ Descriptive.oddSubseq z ∉ Y) := by
  rfl

theorem not_mem_lipschitzGame_iff {X Y : Set (ℕ → A)} {z : ℕ → A} :
    z ∉ lipschitzGame X Y ↔ (Descriptive.evenSubseq z ∈ X ↔ Descriptive.oddSubseq z ∈ Y) := by
  simp only [mem_lipschitzGame_iff]; tauto

theorem lipschitzGame_eq_symmDiff (X Y : Set (ℕ → A)) :
    lipschitzGame X Y =
      symmDiff (Descriptive.evenSubseq ⁻¹' X) (Descriptive.oddSubseq ⁻¹' Y) :=
  Descriptive.lipschitzPayoff_eq_symmDiff X Y

@[simp, grind =] theorem lipschitzGame_compl_compl (X Y : Set (ℕ → A)) :
    lipschitzGame Xᶜ Yᶜ = lipschitzGame X Y := by
  ext z; simp only [mem_lipschitzGame_iff, mem_compl_iff]; tauto

/-- **Lipschitz Reduction–Game Equivalence**: `X` is Lipschitz reducible to `Y` if and only if
Player II has a winning strategy in `lipschitzGame X Y`. -/
theorem lipschitzReduction_iff_playerTwoWins {X Y : Set (ℕ → A)} :
    Descriptive.LipschitzReducible X Y ↔
      ∃ τ : Descriptive.PlayerTwoStrategy A, Descriptive.IsWinningTwo (lipschitzGame X Y) τ :=
  Descriptive.exists_isWinningTwo_lipschitzPayoff_iff.symm

/-- A winning strategy for Player I in `lipschitzGame X Y` yields a contractive map reducing `Yᶜ`
to `X`. -/
theorem exists_contractive_of_playerOneWins_lipschitzGame {X Y : Set (ℕ → A)}
    (h : ∃ σ : Descriptive.PlayerOneStrategy A, Descriptive.IsWinningOne (lipschitzGame X Y) σ) :
    ∃ g : (ℕ → A) → (ℕ → A), Descriptive.IsContractiveMap g ∧ g ⁻¹' X = Yᶜ :=
  Descriptive.exists_contractive_of_isWinningOne_lipschitzPayoff h

/-- A winning strategy for Player I in `lipschitzGame X Y` yields a Lipschitz reduction of `Y` to
`Xᶜ`. -/
theorem lipschitzReducible_compl_of_playerOneWins_lipschitzGame {X Y : Set (ℕ → A)}
    (h : ∃ σ : Descriptive.PlayerOneStrategy A, Descriptive.IsWinningOne (lipschitzGame X Y) σ) :
    Descriptive.LipschitzReducible Y Xᶜ := by
  obtain ⟨g, hg, hpre⟩ := exists_contractive_of_playerOneWins_lipschitzGame h
  exact ⟨g, hg.isCausalMap, by rw [preimage_compl, hpre, compl_compl]⟩

/-- Over a nonempty alphabet `A`, Player I has a winning strategy in `lipschitzGame X Y` if and
only if there is a contractive map `g` satisfying `g ⁻¹' X = Yᶜ`. -/
theorem playerOneWins_lipschitzGame_iff [Nonempty A] {X Y : Set (ℕ → A)} :
    (∃ σ : Descriptive.PlayerOneStrategy A, Descriptive.IsWinningOne (lipschitzGame X Y) σ) ↔
      ∃ g : (ℕ → A) → (ℕ → A), Descriptive.IsContractiveMap g ∧ g ⁻¹' X = Yᶜ :=
  Descriptive.exists_isWinningOne_lipschitzPayoff_iff

end LipschitzGame

/-! ### Section 2: The Wadge Game with Passing (`Option A`) -/

section WadgeGame

variable {A : Type*}

/-- Set of odd-turn indices at which Player II emits a non-pass move (`some _`) in a play
`z : ℕ → Option A`. -/
def wadgeEmitSet (z : ℕ → Option A) : Set ℕ :=
  {k : ℕ | (z (2 * k + 1)).isSome}

theorem wadgeEmitSet_def (z : ℕ → Option A) :
    wadgeEmitSet z = {k : ℕ | (z (2 * k + 1)).isSome} := by rfl

@[simp, grind =] theorem mem_wadgeEmitSet_iff {z : ℕ → Option A} {k : ℕ} :
    k ∈ wadgeEmitSet z ↔ (z (2 * k + 1)).isSome := by rfl

/-- The **Wadge game** `G_W(X, Y)` for `X, Y ⊆ (ℕ → A)` encoded on the move alphabet `Option A`,
where Player I must play non-pass moves `some (x k)` at every even turn while Player II may pass
(`none`) finitely many times at odd turns. Represented by its Player I winning payoff set: Player
II wins a play `z` (`z ∉ wadgeGame X Y`) iff whenever Player I plays a valid sequence `x`, Player
II emits infinitely many `some (y n)` moves (enumerated in order by a strictly monotone map `e`)
satisfying `x ∈ X ↔ y ∈ Y`. -/
def wadgeGame (X Y : Set (ℕ → A)) : Set (ℕ → Option A) :=
  {z : ℕ → Option A |
    ∃ x : ℕ → A, (∀ k : ℕ, z (2 * k) = some (x k)) ∧
      ∀ (e : ℕ → ℕ) (y : ℕ → A), StrictMono e →
        (∀ k : ℕ, (z (2 * k + 1)).isSome ↔ k ∈ range e) →
        (∀ n : ℕ, z (2 * e n + 1) = some (y n)) → (x ∈ X ↔ y ∉ Y)}

theorem wadgeGame_def (X Y : Set (ℕ → A)) :
    wadgeGame X Y =
      {z : ℕ → Option A |
        ∃ x : ℕ → A, (∀ k : ℕ, z (2 * k) = some (x k)) ∧
          ∀ (e : ℕ → ℕ) (y : ℕ → A), StrictMono e →
            (∀ k : ℕ, (z (2 * k + 1)).isSome ↔ k ∈ range e) →
            (∀ n : ℕ, z (2 * e n + 1) = some (y n)) → (x ∈ X ↔ y ∉ Y)} := by rfl

@[simp, grind =] theorem mem_wadgeGame_iff {X Y : Set (ℕ → A)} {z : ℕ → Option A} :
    z ∈ wadgeGame X Y ↔
      ∃ x : ℕ → A, (∀ k : ℕ, z (2 * k) = some (x k)) ∧
        ∀ (e : ℕ → ℕ) (y : ℕ → A), StrictMono e →
          (∀ k : ℕ, (z (2 * k + 1)).isSome ↔ k ∈ range e) →
          (∀ n : ℕ, z (2 * e n + 1) = some (y n)) → (x ∈ X ↔ y ∉ Y) := by rfl

theorem not_mem_wadgeGame_iff {X Y : Set (ℕ → A)} {z : ℕ → Option A} :
    z ∉ wadgeGame X Y ↔
      ∀ x : ℕ → A, (∀ k : ℕ, z (2 * k) = some (x k)) →
        ∃ (e : ℕ → ℕ) (y : ℕ → A), StrictMono e ∧
          (∀ k : ℕ, (z (2 * k + 1)).isSome ↔ k ∈ range e) ∧
          (∀ n : ℕ, z (2 * e n + 1) = some (y n)) ∧ (x ∈ X ↔ y ∈ Y) := by
  simp only [mem_wadgeGame_iff, not_exists, not_and, not_forall, exists_prop]
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦
    exists_congr fun e ↦ exists_congr fun y ↦ by tauto

@[simp, grind =] theorem wadgeGame_compl_compl (X Y : Set (ℕ → A)) :
    wadgeGame Xᶜ Yᶜ = wadgeGame X Y := by
  ext z; simp only [mem_wadgeGame_iff, mem_compl_iff]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦
    forall_congr' fun e ↦ forall_congr' fun y ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ by tauto

private theorem wadgeReducible_of_playerTwoWins [TopologicalSpace A] [DiscreteTopology A]
    {X Y : Set (ℕ → A)}
    (hτ : ∃ τ : Descriptive.PlayerTwoStrategy (Option A),
      Descriptive.IsWinningTwo (wadgeGame X Y) τ) :
    Descriptive.WadgeReducible X Y := by
  rcases hτ with ⟨τ, hτ⟩
  have hex (x : ℕ → A) :
      ∃ (e : ℕ → ℕ) (y : ℕ → A), StrictMono e ∧
        (∀ k : ℕ, (Descriptive.playAgainstTwo τ (fun i ↦ some (x i)) (2 * k + 1)).isSome ↔
          k ∈ range e) ∧
        (∀ n : ℕ, Descriptive.playAgainstTwo τ (fun i ↦ some (x i)) (2 * e n + 1) = some (y n)) ∧
        (x ∈ X ↔ y ∈ Y) :=
    not_mem_wadgeGame_iff.mp
      (Descriptive.isWinningTwo_iff_forall_playAgainstTwo.mp hτ (fun i ↦ some (x i))) x
      fun k ↦ Descriptive.playAgainstTwo_two_mul τ _ k
  choose e f he hrange hval hiff using hex
  refine ⟨f, continuous_pi fun n ↦ continuous_iff_continuousAt.mpr fun x ↦ ?_,
    Set.ext fun x ↦ (hiff x).symm⟩
  let z := Descriptive.playAgainstTwo τ (fun i ↦ some (x i))
  let K := e x n
  have hinf_x : {k : ℕ | (z (2 * k + 1)).isSome}.Infinite :=
    infinite_of_strictMono_range (he x) (hrange x)
  have hK_eq : K = Nat.nth (fun k ↦ (z (2 * k + 1)).isSome) n :=
    strictMono_eq_nth (he x) (hrange x) n
  have h_eq : ∀ᶠ x' : ℕ → A in 𝓝 x, f x' n = f x n := by
    filter_upwards [(isOpen_wordCylinder _).mem_nhds
      (Descriptive.self_mem_wordCylinder_seqPrefix x (K + 1))] with x' hx'
    rw [Descriptive.mem_wordCylinder_iff_seqPrefix_eq, Descriptive.length_seqPrefix] at hx'
    let z' := Descriptive.playAgainstTwo τ (fun i ↦ some (x' i))
    have hz_eq : ∀ k ≤ K, z' (2 * k + 1) = z (2 * k + 1) := fun k hk ↦
      Descriptive.playAgainstTwo_two_mul_add_one_congr τ fun i hi ↦ by
        have hx'i : x' i = x i := by
          simpa [Descriptive.getElem_seqPrefix, Nat.lt_succ_of_le (le_trans hi hk)] using
            congrArg (fun l ↦ l[i]?) hx'
        rw [hx'i]
    have he_eq : e x' n = K := by
      rw [strictMono_eq_nth (he x') (hrange x') n, hK_eq]
      exact nth_eq_of_forall_le_iff hinf_x fun k hk ↦ by
        change (z (2 * k + 1)).isSome = true ↔ (z' (2 * k + 1)).isSome = true
        rw [hz_eq k (hK_eq ▸ hk)]
    have hval' : z' (2 * K + 1) = some (f x' n) := by rw [← he_eq]; exact hval x' n
    have hval0 : z (2 * K + 1) = some (f x n) := hval x n
    exact Option.some.inj (by rw [← hval', hz_eq K le_rfl, hval0])
  exact tendsto_const_nhds.congr' (h_eq.mono fun _ hy ↦ hy.symm)

private theorem playerTwoWins_of_wadgeReducible [TopologicalSpace A] [DiscreteTopology A]
    {X Y : Set (ℕ → A)} (h : Descriptive.WadgeReducible X Y) :
    ∃ τ : Descriptive.PlayerTwoStrategy (Option A),
      Descriptive.IsWinningTwo (wadgeGame X Y) τ := by
  classical
  rcases isEmpty_or_nonempty A with hE | hNE
  · refine ⟨fun _ ↦ none, Descriptive.isWinningTwo_iff.mpr fun _ _ hmem ↦ ?_⟩
    rcases mem_wadgeGame_iff.mp hmem with ⟨x, _, _⟩; exact isEmptyElim (x 0)
  · obtain ⟨d⟩ := hNE
    rcases h with ⟨f, hf_cont, rfl⟩
    let τ : Descriptive.PlayerTwoStrategy (Option A) := fun s ↦
      let k := s.1.length / 2
      if heven : ∀ i : Fin (k + 1),
          ∃ hlt : 2 * i.1 < s.1.length, (s.1[2 * i.1]'hlt).isSome then
        let u : List A := List.ofFn fun i : Fin (k + 1) ↦
          (s.1[2 * i.1]'(heven i).1).get (heven i).2
        let m : ℕ := Nat.count
          (fun i ↦ if hi : 2 * i + 1 < s.1.length then (s.1[2 * i + 1]'hi).isSome else false) k
        let x_u : ℕ → A := prependWord u (fun _ ↦ d)
        if ∀ x' ∈ wordCylinder u, f x' m = f x_u m then some (f x_u m) else none
      else none
    refine ⟨τ, Descriptive.isWinningTwo_iff.mpr fun z hz ↦ not_mem_wadgeGame_iff.mpr fun x hx ↦ ?_⟩
    have hstep (k : ℕ) :
        let u := Descriptive.seqPrefix x (k + 1)
        let m := Nat.count (fun i ↦ (z (2 * i + 1)).isSome) k
        let x_u := prependWord u (fun _ ↦ d)
        z (2 * k + 1) =
          if ∀ x' ∈ wordCylinder u, f x' m = f x_u m then some (f x_u m) else none := by
      rw [Descriptive.followsTwo_iff.mp hz k]; dsimp only [τ]
      have hlen : (Descriptive.seqPrefix z (2 * k + 1)).length = 2 * k + 1 :=
        Descriptive.length_seqPrefix z (2 * k + 1)
      have hdiv : (Descriptive.seqPrefix z (2 * k + 1)).length / 2 = k := by rw [hlen]; omega
      have heven : ∀ i : Fin ((Descriptive.seqPrefix z (2 * k + 1)).length / 2 + 1),
          ∃ hlt : 2 * i.1 < (Descriptive.seqPrefix z (2 * k + 1)).length,
            ((Descriptive.seqPrefix z (2 * k + 1))[2 * i.1]'hlt).isSome := fun i ↦
        ⟨by omega, by rw [Descriptive.getElem_seqPrefix, hx i.1]; simp⟩
      rw [dite_eq_left_of_eq_true (eq_true heven)]
      have hu_eq :
          (List.ofFn fun i : Fin ((Descriptive.seqPrefix z (2 * k + 1)).length / 2 + 1) ↦
            ((Descriptive.seqPrefix z (2 * k + 1))[2 * i.1]'(heven i).1).get (heven i).2) =
          Descriptive.seqPrefix x (k + 1) := by
        refine List.ext_getElem (by simp; omega) fun i _ _ ↦ Option.some.inj ?_
        rw [List.getElem_ofFn, Option.some_get, Descriptive.getElem_seqPrefix,
          Descriptive.getElem_seqPrefix, hx i]
      have hm_eq :
          Nat.count (fun i ↦
            if hi : 2 * i + 1 < (Descriptive.seqPrefix z (2 * k + 1)).length then
              ((Descriptive.seqPrefix z (2 * k + 1))[2 * i + 1]'hi).isSome
            else false) ((Descriptive.seqPrefix z (2 * k + 1)).length / 2) =
          Nat.count (fun i ↦ (z (2 * i + 1)).isSome) k := by
        rw [hdiv]; refine nat_count_congr fun i hi ↦ ?_
        have hlt : 2 * i + 1 < (Descriptive.seqPrefix z (2 * k + 1)).length := by omega
        simp only [hlt, ↓reduceDIte, Descriptive.getElem_seqPrefix]
      simp only [hu_eq, hm_eq]
    have hinf : (wadgeEmitSet z).Infinite := by
      by_contra hnotinf
      obtain ⟨K₀, hK₀⟩ := (Set.not_infinite.mp hnotinf).bddAbove
      let m := Nat.count (fun i ↦ (z (2 * i + 1)).isSome) (K₀ + 1)
      have hcount_const : ∀ k ≥ K₀ + 1, Nat.count (fun i ↦ (z (2 * i + 1)).isSome) k = m := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => rfl
        | succ j hj ih =>
          rw [Nat.count_succ, ih]
          have hnot : ¬ (z (2 * j + 1)).isSome := fun hs ↦ by
            have := hK₀ (show j ∈ wadgeEmitSet z from hs); omega
          simp [hnot]
      have hopen : IsOpen {x' : ℕ → A | f x' m = f x m} :=
        (isOpen_discrete {f x m}).preimage ((continuous_apply m).comp hf_cont)
      obtain ⟨N, hN⟩ := Descriptive.exists_wordCylinder_seqPrefix_subset hopen rfl
      let k := max (K₀ + 1) N
      have hcyl : wordCylinder (Descriptive.seqPrefix x (k + 1)) ⊆
          {x' : ℕ → A | f x' m = f x m} :=
        Subset.trans (wordCylinder_antitone (le_trans (le_max_right _ _) (Nat.le_succ k))) hN
      have hcond : ∀ x' ∈ wordCylinder (Descriptive.seqPrefix x (k + 1)),
          f x' (Nat.count (fun i ↦ (z (2 * i + 1)).isSome) k) =
            f (prependWord (Descriptive.seqPrefix x (k + 1)) (fun _ ↦ d))
              (Nat.count (fun i ↦ (z (2 * i + 1)).isSome) k) := fun x' hx' ↦ by
        rw [hcount_const k (le_max_left _ _)]
        exact (hcyl hx').trans (hcyl (prependWord_mem_wordCylinder _ _)).symm
      have hzk := hstep k; dsimp only at hzk
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hzk
      have := hK₀ (show k ∈ wadgeEmitSet z by simp [mem_wadgeEmitSet_iff, hzk]); omega
    let e : ℕ → ℕ := Nat.nth (fun i ↦ (z (2 * i + 1)).isSome)
    refine ⟨e, f x, Nat.nth_strictMono hinf,
      fun k ↦ (Set.ext_iff.mp (Nat.range_nth_of_infinite hinf) k).symm, fun n ↦ ?_, Iff.rfl⟩
    let k := e n
    have hkm : Nat.count (fun i ↦ (z (2 * i + 1)).isSome) k = n := Nat.count_nth_of_infinite hinf n
    have hksome : (z (2 * k + 1)).isSome := Nat.nth_mem_of_infinite hinf n
    have hzk := hstep k; dsimp only at hzk
    by_cases hcond : ∀ x' ∈ wordCylinder (Descriptive.seqPrefix x (k + 1)),
        f x' (Nat.count (fun i ↦ (z (2 * i + 1)).isSome) k) =
          f (prependWord (Descriptive.seqPrefix x (k + 1)) (fun _ ↦ d))
            (Nat.count (fun i ↦ (z (2 * i + 1)).isSome) k)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hzk
      have hself := hcond x (Descriptive.self_mem_wordCylinder_seqPrefix x (k + 1))
      rw [hkm] at hself hzk; rw [hzk, hself]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)] at hzk; simp [hzk] at hksome

/-- **Wadge Reduction–Game Equivalence**: over every discrete alphabet `A`, `X` is Wadge
reducible to `Y` if and only if Player II has a winning strategy in `wadgeGame X Y`. -/
theorem wadgeReduction_iff_playerTwoWins [TopologicalSpace A] [DiscreteTopology A]
    {X Y : Set (ℕ → A)} :
    Descriptive.WadgeReducible X Y ↔
      ∃ τ : Descriptive.PlayerTwoStrategy (Option A),
        Descriptive.IsWinningTwo (wadgeGame X Y) τ :=
  ⟨playerTwoWins_of_wadgeReducible, wadgeReducible_of_playerTwoWins⟩

/-- A winning strategy for Player I in `wadgeGame X Y` induces a contractive map
`g : (ℕ → A) → (ℕ → A)` satisfying `g ⁻¹' X = Yᶜ` (obtained by playing without passes). -/
theorem exists_contractive_of_playerOneWins_wadgeGame {X Y : Set (ℕ → A)}
    (h : ∃ σ : Descriptive.PlayerOneStrategy (Option A),
      Descriptive.IsWinningOne (wadgeGame X Y) σ) :
    ∃ g : (ℕ → A) → (ℕ → A), Descriptive.IsContractiveMap g ∧ g ⁻¹' X = Yᶜ := by
  rcases h with ⟨σ, hσ⟩
  choose g hg_eq hg_pay using fun y : ℕ → A ↦ mem_wadgeGame_iff.mp
    (Descriptive.isWinningOne_iff_forall_playAgainstOne.mp hσ (fun k ↦ some (y k)))
  have hg_con : Descriptive.IsContractiveMap g := by
    rw [Descriptive.isContractiveMap_iff_forall_apply_congr]
    intro y₁ y₂ k hy
    have hplay := Descriptive.playAgainstOne_two_mul_congr σ (k := k)
      (b₁ := fun i ↦ some (y₁ i)) (b₂ := fun i ↦ some (y₂ i)) fun i hi ↦ by
        rw [show y₁ i = y₂ i by
          simpa [Descriptive.getElem_seqPrefix, hi] using congrArg (fun l ↦ l[i]?) hy]
    exact Option.some.inj (by rw [← hg_eq y₁ k, ← hg_eq y₂ k, hplay])
  exact ⟨g, hg_con, Set.ext fun y ↦ hg_pay y id y strictMono_id
    (fun k ↦ by simp [Descriptive.playAgainstOne_two_mul_add_one])
    (fun n ↦ Descriptive.playAgainstOne_two_mul_add_one σ (fun k ↦ some (y k)) n)⟩

/-- A winning strategy for Player I in `wadgeGame X Y` yields a Lipschitz reduction of `Y` to
`Xᶜ`. -/
theorem lipschitzReducible_compl_of_playerOneWins_wadgeGame {X Y : Set (ℕ → A)}
    (h : ∃ σ : Descriptive.PlayerOneStrategy (Option A),
      Descriptive.IsWinningOne (wadgeGame X Y) σ) :
    Descriptive.LipschitzReducible Y Xᶜ := by
  obtain ⟨g, hg, hpre⟩ := exists_contractive_of_playerOneWins_wadgeGame h
  exact ⟨g, hg.isCausalMap, by rw [preimage_compl, hpre, compl_compl]⟩

/-- Over a discrete alphabet `A`, a winning strategy for Player I in `wadgeGame X Y` yields a
Wadge reduction of `Y` to `Xᶜ`. -/
theorem wadgeReducible_compl_of_playerOneWins_wadgeGame [TopologicalSpace A] [DiscreteTopology A]
    {X Y : Set (ℕ → A)}
    (h : ∃ σ : Descriptive.PlayerOneStrategy (Option A),
      Descriptive.IsWinningOne (wadgeGame X Y) σ) :
    Descriptive.WadgeReducible Y Xᶜ :=
  (lipschitzReducible_compl_of_playerOneWins_wadgeGame h).wadgeReducible

end WadgeGame

/-! ### Section 3: Wadge's Semi-Linear Ordering Lemma and Martin–Monk Well-Foundedness -/

section WadgeLemmaAndMartinMonk

variable {A : Type*}

/-- **Wadge's Lemma (Lipschitz game form)**: if `lipschitzGame X Y` is determined, then
`X ≤_L Y` or `Y ≤_L Xᶜ`. -/
theorem wadgeLemma_of_lipschitzGame {X Y : Set (ℕ → A)}
    (h : Descriptive.IsDetermined (lipschitzGame X Y)) :
    Descriptive.LipschitzReducible X Y ∨ Descriptive.LipschitzReducible Y Xᶜ :=
  Descriptive.IsDetermined.lipschitzReducible_or_compl h

/-- **Wadge's Lemma (Wadge game form)**: over a discrete alphabet `A`, if `wadgeGame X Y` is
determined, then `X ≤_W Y` or `Y ≤_L Xᶜ`. -/
theorem wadgeLemma_of_wadgeGame [TopologicalSpace A] [DiscreteTopology A] {X Y : Set (ℕ → A)}
    (h : Descriptive.IsDetermined (wadgeGame X Y)) :
    Descriptive.WadgeReducible X Y ∨ Descriptive.LipschitzReducible Y Xᶜ := by
  rcases Descriptive.isDetermined_iff.mp h with h1 | h2
  · exact Or.inr (lipschitzReducible_compl_of_playerOneWins_wadgeGame h1)
  · exact Or.inl (wadgeReduction_iff_playerTwoWins.mpr h2)

/-- **Wadge's Semi-Linear Ordering Lemma**: over a discrete alphabet `A`, determinacy of either
`lipschitzGame X Y` or `wadgeGame X Y` implies `WadgeReducible X Y ∨ LipschitzReducible Y Xᶜ`. -/
theorem wadgeLemma_determined_semiLinearOrder [TopologicalSpace A] [DiscreteTopology A]
    {X Y : Set (ℕ → A)}
    (h : Descriptive.IsDetermined (lipschitzGame X Y) ∨
      Descriptive.IsDetermined (wadgeGame X Y)) :
    Descriptive.WadgeReducible X Y ∨ Descriptive.LipschitzReducible Y Xᶜ :=
  h.elim
    (fun hL ↦ (wadgeLemma_of_lipschitzGame hL).imp Descriptive.LipschitzReducible.wadgeReducible id)
    wadgeLemma_of_wadgeGame

/-- Semi-linearity of the Wadge preorder from determinacy of `lipschitzGame X Y` or
`wadgeGame X Y`. -/
theorem wadgeSemiLinear_of_determined [TopologicalSpace A] [DiscreteTopology A]
    {X Y : Set (ℕ → A)}
    (h : Descriptive.IsDetermined (lipschitzGame X Y) ∨
      Descriptive.IsDetermined (wadgeGame X Y)) :
    Descriptive.WadgeReducible X Y ∨ Descriptive.WadgeReducible Y Xᶜ :=
  (wadgeLemma_determined_semiLinearOrder h).imp id Descriptive.LipschitzReducible.wadgeReducible

/-- Under determinacy of `lipschitzGame Yᶜ X`, strict Wadge reducibility `X <_W Y` upgrades to
strict Lipschitz reducibility `X <_L Y`. -/
theorem lipschitzStrictLT_of_wadgeStrictLT_of_determined [TopologicalSpace A] [DiscreteTopology A]
    {X Y : Set (ℕ → A)} (hdet : Descriptive.IsDetermined (lipschitzGame Yᶜ X))
    (h : Descriptive.WadgeStrictLT X Y) :
    Descriptive.LipschitzStrictLT X Y := by
  refine ⟨?_, fun hYX ↦ h.2 hYX.wadgeReducible⟩
  rcases wadgeLemma_of_lipschitzGame hdet with h1 | h2
  · exact (h.not_wadgeReducible_compl h1.wadgeReducible).elim
  · rwa [compl_compl] at h2

/-- **Martin–Monk Well-Foundedness for `<_L`**: `LipschitzStrictLT` is well-founded on any
pointclass `Γ` whose Lipschitz comparison games `lipschitzGame U V` and `lipschitzGame Uᶜ V` are
determined and whose continuous Cantor pullbacks have the property of Baire. -/
theorem martinMonk_wellFoundedOn_lipschitzStrictLT [TopologicalSpace A]
    {Γ : Set (Set (ℕ → A))}
    (hdet : ∀ U ∈ Γ, ∀ V ∈ Γ,
      Descriptive.IsDetermined (lipschitzGame U V) ∧
        Descriptive.IsDetermined (lipschitzGame Uᶜ V))
    (hbaire : ∀ U ∈ Γ, ∀ Φ : (ℕ → Bool) → (ℕ → A),
      Continuous Φ → BaireMeasurableSet (Φ ⁻¹' U)) :
    Γ.WellFoundedOn Descriptive.LipschitzStrictLT :=
  Descriptive.wellFoundedOn_lipschitzStrictLT hdet hbaire

/-- **Martin–Monk Well-Foundedness for `<_W`**: over a discrete alphabet `A`, `WadgeStrictLT` is
well-founded on any pointclass `Γ` whose Lipschitz comparison games `lipschitzGame U V` and
`lipschitzGame Uᶜ V` are determined and whose continuous Cantor pullbacks have the property of
Baire. -/
theorem martinMonk_wellFoundedOn_wadgeStrictLT [TopologicalSpace A] [DiscreteTopology A]
    {Γ : Set (Set (ℕ → A))}
    (hdet : ∀ U ∈ Γ, ∀ V ∈ Γ,
      Descriptive.IsDetermined (lipschitzGame U V) ∧
        Descriptive.IsDetermined (lipschitzGame Uᶜ V))
    (hbaire : ∀ U ∈ Γ, ∀ Φ : (ℕ → Bool) → (ℕ → A),
      Continuous Φ → BaireMeasurableSet (Φ ⁻¹' U)) :
    Γ.WellFoundedOn Descriptive.WadgeStrictLT := by
  rw [Set.wellFoundedOn_iff_no_descending_seq]; intro f hfΓ
  have hwf := Set.wellFoundedOn_iff_no_descending_seq.mp
    (martinMonk_wellFoundedOn_lipschitzStrictLT hdet hbaire)
  have hstep (k : ℕ) : Descriptive.LipschitzStrictLT (f (k + 1)) (f k) :=
    lipschitzStrictLT_of_wadgeStrictLT_of_determined
      (hdet (f k) (hfΓ k) (f (k + 1)) (hfΓ (k + 1))).2 (f.map_rel_iff.mpr (Nat.lt_succ_self k))
  have hgt : ∀ {m n : ℕ}, n < m → Descriptive.LipschitzStrictLT (f m) (f n) := by
    intro m n hnm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hnm; clear hnm
    induction d with
    | zero => simpa using hstep n
    | succ d ih =>
      have hs := hstep (n + d + 1)
      have h1 : Descriptive.LipschitzStrictLT (f (n + (d + 1) + 1)) (f n) :=
        ⟨hs.1.trans ih.1, fun hrev ↦ ih.2 (hrev.trans hs.1)⟩
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1
  refine hwf ⟨f.toEmbedding, fun {m n} ↦ ⟨fun hmn ↦ ?_, hgt⟩⟩ hfΓ
  rcases lt_trichotomy n m with hlt | rfl | hlt
  · exact hlt
  · exact (hmn.2 hmn.1).elim
  · exact ((hgt hlt).2 hmn.1).elim

end WadgeLemmaAndMartinMonk

/-! ### Section 4: Self-Dual vs. Non-Self-Dual Structure and the Wadge Join -/

section SelfDualAndWadgeJoin

variable {A : Type*}

/-- Binary **Wadge join** `wadgeJoin p X Y` partitioned by a first-coordinate predicate
`p : A → Prop`: sequences with `p (x 0)` test their tail in `X`, and sequences with `¬ p (x 0)`
test their tail in `Y`. -/
def wadgeJoin (p : A → Prop) (X Y : Set (ℕ → A)) : Set (ℕ → A) :=
  {x : ℕ → A |
    (p (x 0) ∧ (fun n ↦ x (n + 1)) ∈ X) ∨ (¬ p (x 0) ∧ (fun n ↦ x (n + 1)) ∈ Y)}

theorem wadgeJoin_def (p : A → Prop) (X Y : Set (ℕ → A)) :
    wadgeJoin p X Y =
      {x : ℕ → A |
        (p (x 0) ∧ (fun n ↦ x (n + 1)) ∈ X) ∨ (¬ p (x 0) ∧ (fun n ↦ x (n + 1)) ∈ Y)} := by rfl

@[simp, grind =] theorem mem_wadgeJoin_iff {p : A → Prop} {X Y : Set (ℕ → A)} {x : ℕ → A} :
    x ∈ wadgeJoin p X Y ↔
      (p (x 0) ∧ (fun n ↦ x (n + 1)) ∈ X) ∨ (¬ p (x 0) ∧ (fun n ↦ x (n + 1)) ∈ Y) := by rfl

@[simp, grind =] theorem wadgeJoin_compl (p : A → Prop) (X Y : Set (ℕ → A)) :
    (wadgeJoin p X Y)ᶜ = wadgeJoin p Xᶜ Yᶜ := by
  ext x; simp only [mem_compl_iff, mem_wadgeJoin_iff]; by_cases hp : p (x 0) <;> simp [hp]

theorem isLipschitzSelfDual_compl_iff {X : Set (ℕ → A)} :
    Descriptive.IsLipschitzSelfDual Xᶜ ↔ Descriptive.IsLipschitzSelfDual X := by
  rw [Descriptive.isLipschitzSelfDual_iff, Descriptive.isLipschitzSelfDual_iff, compl_compl,
    ← Descriptive.lipschitzReducible_compl_iff, compl_compl]

theorem isWadgeSelfDual_compl_iff [TopologicalSpace A] {X : Set (ℕ → A)} :
    Descriptive.IsWadgeSelfDual Xᶜ ↔ Descriptive.IsWadgeSelfDual X := by
  rw [Descriptive.isWadgeSelfDual_iff, Descriptive.isWadgeSelfDual_iff, compl_compl,
    ← Descriptive.wadgeReducible_compl_iff, compl_compl]

/-- A non-self-dual set `X` is Wadge-incomparable with its complement `Xᶜ`. -/
theorem incomparable_compl_of_not_isWadgeSelfDual [TopologicalSpace A] {X : Set (ℕ → A)}
    (h : ¬ Descriptive.IsWadgeSelfDual X) :
    ¬ Descriptive.WadgeReducible X Xᶜ ∧ ¬ Descriptive.WadgeReducible Xᶜ X :=
  ⟨h, fun hXcX ↦ h (by
    rwa [Descriptive.isWadgeSelfDual_iff, ← Descriptive.wadgeReducible_compl_iff, compl_compl])⟩

/-- Left Lipschitz embedding `X ≤_L wadgeJoin p X Y` whenever `p a₀` holds. -/
theorem lipschitzReducible_left_wadgeJoin {p : A → Prop} {a₀ : A} (ha₀ : p a₀)
    (X Y : Set (ℕ → A)) :
    Descriptive.LipschitzReducible X (wadgeJoin p X Y) := by
  refine ⟨prependWord [a₀], (isContractiveMap_prependSingleton a₀).isCausalMap, Set.ext fun x ↦ ?_⟩
  have h0 : prependWord [a₀] x 0 = a₀ := prependWord_apply_of_lt (by simp)
  have htail : (fun n ↦ prependWord [a₀] x (n + 1)) = x := funext fun n ↦ by
    simpa [Nat.add_comm] using prependWord_apply_length_add [a₀] x n
  simp [mem_preimage, mem_wadgeJoin_iff, h0, htail, ha₀]

/-- Right Lipschitz embedding `Y ≤_L wadgeJoin p X Y` whenever `¬ p a₁` holds. -/
theorem lipschitzReducible_right_wadgeJoin {p : A → Prop} {a₁ : A} (ha₁ : ¬ p a₁)
    (X Y : Set (ℕ → A)) :
    Descriptive.LipschitzReducible Y (wadgeJoin p X Y) := by
  refine ⟨prependWord [a₁], (isContractiveMap_prependSingleton a₁).isCausalMap, Set.ext fun x ↦ ?_⟩
  have h0 : prependWord [a₁] x 0 = a₁ := prependWord_apply_of_lt (by simp)
  have htail : (fun n ↦ prependWord [a₁] x (n + 1)) = x := funext fun n ↦ by
    simpa [Nat.add_comm] using prependWord_apply_length_add [a₁] x n
  simp [mem_preimage, mem_wadgeJoin_iff, h0, htail, ha₁]

/-- **Universal property of the Wadge join**: over a discrete alphabet `A` with witnesses `p a₀`
and `¬ p a₁`, `wadgeJoin p X Y` is the exact least upper bound of `{X, Y}` in the Wadge
preorder. -/
theorem wadgeReducible_wadgeJoin_iff [TopologicalSpace A] [DiscreteTopology A]
    {p : A → Prop} {a₀ a₁ : A} (ha₀ : p a₀) (ha₁ : ¬ p a₁) {X Y Z : Set (ℕ → A)} :
    Descriptive.WadgeReducible (wadgeJoin p X Y) Z ↔
      Descriptive.WadgeReducible X Z ∧ Descriptive.WadgeReducible Y Z := by
  classical
  refine ⟨fun h ↦ ⟨(lipschitzReducible_left_wadgeJoin ha₀ X Y).wadgeReducible.trans h,
      (lipschitzReducible_right_wadgeJoin ha₁ X Y).wadgeReducible.trans h⟩, ?_⟩
  rintro ⟨⟨f, hf, hfpre⟩, ⟨g, hg, hgpre⟩⟩
  have hclopen : IsClopen {x : ℕ → A | p (x 0)} := ⟨isClosed_eval_pred 0 p, isOpen_eval_pred 0 p⟩
  refine ⟨fun x ↦ if p (x 0) then f (fun n ↦ x (n + 1)) else g (fun n ↦ x (n + 1)),
    Continuous.if (fun x hx ↦ (hclopen.frontier_eq ▸ hx).elim)
      (hf.comp continuous_shift) (hg.comp continuous_shift), Set.ext fun x ↦ ?_⟩
  by_cases hp : p (x 0)
  · simpa [hp, mem_preimage, mem_wadgeJoin_iff] using Set.ext_iff.mp hfpre (fun n ↦ x (n + 1))
  · simpa [hp, mem_preimage, mem_wadgeJoin_iff] using Set.ext_iff.mp hgpre (fun n ↦ x (n + 1))

/-- For any set `X`, the symmetric join `wadgeJoin p X Xᶜ` is Lipschitz self-dual whenever `p`
splits `A` nontrivially. -/
theorem isLipschitzSelfDual_wadgeJoin_self_compl {p : A → Prop} {a₀ a₁ : A}
    (ha₀ : p a₀) (ha₁ : ¬ p a₁) (X : Set (ℕ → A)) :
    Descriptive.IsLipschitzSelfDual (wadgeJoin p X Xᶜ) := by
  classical
  refine ⟨fun x n ↦ match n with | 0 => if p (x 0) then a₁ else a₀ | k + 1 => x (k + 1),
    isCausalMap_swapHead p a₀ a₁, ?_⟩
  ext x; simp only [mem_preimage, wadgeJoin_compl, compl_compl, mem_wadgeJoin_iff]
  by_cases hp : p (x 0) <;> simp [hp, ha₀, ha₁]

/-- Over a discrete alphabet `A`, `wadgeJoin p X Xᶜ` is Wadge self-dual whenever `p` splits `A`
nontrivially. -/
theorem isWadgeSelfDual_wadgeJoin_self_compl [TopologicalSpace A] [DiscreteTopology A]
    {p : A → Prop} {a₀ a₁ : A} (ha₀ : p a₀) (ha₁ : ¬ p a₁) (X : Set (ℕ → A)) :
    Descriptive.IsWadgeSelfDual (wadgeJoin p X Xᶜ) :=
  (isLipschitzSelfDual_wadgeJoin_self_compl ha₀ ha₁ X).wadgeReducible

/-- **Strict Lipschitz ascent of the self-dual join**: if `X` is Lipschitz non-self-dual, then
`wadgeJoin p X Xᶜ` lies strictly above both `X` and `Xᶜ` in `<_L`. -/
theorem lipschitzStrictLT_wadgeJoin_self_compl {p : A → Prop} {a₀ a₁ : A}
    (ha₀ : p a₀) (ha₁ : ¬ p a₁) {X : Set (ℕ → A)} (h : ¬ Descriptive.IsLipschitzSelfDual X) :
    Descriptive.LipschitzStrictLT X (wadgeJoin p X Xᶜ) ∧
      Descriptive.LipschitzStrictLT Xᶜ (wadgeJoin p X Xᶜ) := by
  have hL := lipschitzReducible_left_wadgeJoin ha₀ X Xᶜ
  have hR := lipschitzReducible_right_wadgeJoin ha₁ X Xᶜ
  refine ⟨⟨hL, fun hrev ↦ h ?_⟩, ⟨hR, fun hrev ↦ h (hL.trans hrev)⟩⟩
  have hXcX := hR.trans hrev
  rwa [Descriptive.isLipschitzSelfDual_iff, ← Descriptive.lipschitzReducible_compl_iff, compl_compl]

/-- **Strict Wadge ascent of the self-dual join**: over a discrete alphabet `A`, if `X` is Wadge
non-self-dual, then `wadgeJoin p X Xᶜ` lies strictly above both `X` and `Xᶜ` in `<_W`. -/
theorem wadgeStrictLT_wadgeJoin_self_compl [TopologicalSpace A] [DiscreteTopology A]
    {p : A → Prop} {a₀ a₁ : A} (ha₀ : p a₀) (ha₁ : ¬ p a₁) {X : Set (ℕ → A)}
    (h : ¬ Descriptive.IsWadgeSelfDual X) :
    Descriptive.WadgeStrictLT X (wadgeJoin p X Xᶜ) ∧
      Descriptive.WadgeStrictLT Xᶜ (wadgeJoin p X Xᶜ) := by
  have hL := (lipschitzReducible_left_wadgeJoin ha₀ X Xᶜ).wadgeReducible
  have hR := (lipschitzReducible_right_wadgeJoin ha₁ X Xᶜ).wadgeReducible
  refine ⟨⟨hL, fun hrev ↦ h ?_⟩, ⟨hR, fun hrev ↦ h (hL.trans hrev)⟩⟩
  have hXcX := hR.trans hrev
  rwa [Descriptive.isWadgeSelfDual_iff, ← Descriptive.wadgeReducible_compl_iff, compl_compl]

/-- **Self-dual immediate successor alternation**: if `X <_W Y` and `lipschitzGame Y X` (or
`wadgeGame Y X`) is determined, then `wadgeJoin p X Xᶜ ≤_W Y`. Thus `wadgeJoin p X Xᶜ` is the
unique minimal Wadge degree strictly above the non-self-dual pair `{X, Xᶜ}`. -/
theorem wadgeReducible_wadgeJoin_self_compl_of_wadgeStrictLT [TopologicalSpace A]
    [DiscreteTopology A] {p : A → Prop} {a₀ a₁ : A} (ha₀ : p a₀) (ha₁ : ¬ p a₁)
    {X Y : Set (ℕ → A)} (hXY : Descriptive.WadgeStrictLT X Y)
    (hdet : Descriptive.IsDetermined (lipschitzGame Y X) ∨
      Descriptive.IsDetermined (wadgeGame Y X)) :
    Descriptive.WadgeReducible (wadgeJoin p X Xᶜ) Y := by
  rw [wadgeReducible_wadgeJoin_iff ha₀ ha₁]
  refine ⟨hXY.1, ?_⟩
  rw [← lipschitzGame_compl_compl Y X, ← wadgeGame_compl_compl Y X] at hdet
  rcases wadgeSemiLinear_of_determined hdet with hYcXc | hXcY
  · exact (hXY.2 (Descriptive.wadgeReducible_compl_iff.mp hYcXc)).elim
  · rwa [compl_compl] at hXcY

/-- Cantor-space (`ℕ → Bool`) specialization of strict self-dual join ascent. -/
theorem wadgeStrictLT_wadgeJoin_bool {X : Set (ℕ → Bool)} (h : ¬ Descriptive.IsWadgeSelfDual X) :
    Descriptive.IsWadgeSelfDual (wadgeJoin (· = false) X Xᶜ) ∧
      Descriptive.WadgeStrictLT X (wadgeJoin (· = false) X Xᶜ) ∧
      Descriptive.WadgeStrictLT Xᶜ (wadgeJoin (· = false) X Xᶜ) :=
  ⟨isWadgeSelfDual_wadgeJoin_self_compl (p := (· = false)) (a₀ := false) (a₁ := true)
      rfl (by decide) X,
    wadgeStrictLT_wadgeJoin_self_compl (p := (· = false)) (a₀ := false) (a₁ := true)
      rfl (by decide) h⟩

/-- Baire-space (`ℕ → ℕ`) specialization of strict self-dual join ascent. -/
theorem wadgeStrictLT_wadgeJoin_nat {X : Set (ℕ → ℕ)} (h : ¬ Descriptive.IsWadgeSelfDual X) :
    Descriptive.IsWadgeSelfDual (wadgeJoin (· = 0) X Xᶜ) ∧
      Descriptive.WadgeStrictLT X (wadgeJoin (· = 0) X Xᶜ) ∧
      Descriptive.WadgeStrictLT Xᶜ (wadgeJoin (· = 0) X Xᶜ) :=
  ⟨isWadgeSelfDual_wadgeJoin_self_compl (p := (· = 0)) (a₀ := 0) (a₁ := 1) rfl (by decide) X,
    wadgeStrictLT_wadgeJoin_self_compl (p := (· = 0)) (a₀ := 0) (a₁ := 1) rfl (by decide) h⟩

end SelfDualAndWadgeJoin

/-! ### Section 5: Davis's `Σ^0_2`/`Π^0_2`/`Δ^0_2` Determinacy and Borel Wadge Hierarchy -/

section DavisAndBorelDeterminacy

/-- Every `F_σ` (`Σ^0_2`) set in a Borel space is Borel measurable. -/
theorem measurableSet_of_isFσ {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {s : Set X} (hs : PaperLib.TopologicalSpace.IsFσ s) : MeasurableSet s := by
  obtain ⟨F, hF, rfl⟩ := PaperLib.TopologicalSpace.isFσ_iff_eq_iUnion_nat.mp hs
  exact MeasurableSet.iUnion fun n ↦ (hF n).measurableSet

/-- Every `G_δ` (`Π^0_2`) set in a Borel space is Borel measurable. -/
theorem measurableSet_of_isGδ {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {s : Set X} (hs : IsGδ s) : MeasurableSet s :=
  (measurableSet_of_isFσ (PaperLib.TopologicalSpace.isFσ_compl_iff.mpr hs)).of_compl

/-- Every open subset of `ℕ → A` over a countable discrete alphabet `A` is `F_σ` (`Σ^0_2`). -/
theorem isFσ_of_isOpen_countable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Countable A] {U : Set (ℕ → A)} (hU : IsOpen U) : PaperLib.TopologicalSpace.IsFσ U := by
  rw [isOpen_eq_biUnion_wordCylinder hU]
  exact PaperLib.TopologicalSpace.IsFσ.biUnion_of_isClosed (Set.to_countable _)
    fun u _ ↦ isClosed_wordCylinder u

/-- Every closed subset of `ℕ → A` over a countable discrete alphabet `A` is `G_δ` (`Π^0_2`). -/
theorem isGδ_of_isClosed_countable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Countable A] {F : Set (ℕ → A)} (hF : IsClosed F) : IsGδ F :=
  PaperLib.TopologicalSpace.isFσ_compl_iff.mp (isFσ_of_isOpen_countable hF.isOpen_compl)

/-- Every finite Boolean combination of open sets in `ℕ → A` over a countable discrete alphabet
`A` is `Δ^0_2` (simultaneously `F_σ` and `G_δ`). -/
theorem isDeltaZeroTwo_of_isOpenBooleanComb {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Countable A] {S : Set (ℕ → A)} (hS : Descriptive.IsOpenBooleanComb S) :
    PaperLib.TopologicalSpace.IsFσ S ∧ IsGδ S := by
  induction hS with
  | isOpen hU => exact ⟨isFσ_of_isOpen_countable hU, hU.isGδ⟩
  | empty => exact ⟨PaperLib.TopologicalSpace.IsFσ.empty, isOpen_empty.isGδ⟩
  | compl _ ih =>
    exact ⟨PaperLib.TopologicalSpace.isFσ_compl_iff.mpr ih.2,
      PaperLib.TopologicalSpace.isGδ_compl_iff.mpr ih.1⟩
  | inter _ _ ih₁ ih₂ => exact ⟨ih₁.1.inter ih₂.1, ih₁.2.inter ih₂.2⟩
  | union _ _ ih₁ ih₂ => exact ⟨ih₁.1.union ih₂.1, ih₁.2.union ih₂.2⟩

/-- **Borel Determinacy on Countable Spaces**: for every countable topological space `A`,
every Borel measurable subset of `ℕ → A` is determined under standard Lean axioms. -/
theorem borel_determinacy_of_countable {A : Type*} [TopologicalSpace A]
    [Countable A] [MeasurableSpace (ℕ → A)] [BorelSpace (ℕ → A)] {X : Set (ℕ → A)}
    (hX : MeasurableSet X) : Descriptive.IsDetermined X := by
  obtain ⟨e, he⟩ := exists_injective_nat A
  exact Descriptive.IsDetermined.of_liftPayoffInjective he
    (Descriptive.borel_determinacy (measurableSet_liftPayoffInjective he hX))

/-- **Borel Determinacy on Cantor Space** `ℕ → Bool` under standard Lean axioms. -/
theorem borel_determinacy_cantor {X : Set (ℕ → Bool)} (hX : MeasurableSet X) :
    Descriptive.IsDetermined X := borel_determinacy_of_countable hX

/-- **Morton Davis's `Σ^0_2` (`F_σ`) Determinacy Theorem** (Davis 1964): every `F_σ` (`Σ^0_2`)
subset of `ℕ → A` over a countable topological space `A` (including Baire space `ℕ → ℕ` and
Cantor space `ℕ → Bool`) is determined under standard Lean axioms. -/
theorem davis_sigmaZeroTwo_fsigma_determinacy {A : Type*} [TopologicalSpace A]
    [Countable A] {X : Set (ℕ → A)} (hX : PaperLib.TopologicalSpace.IsFσ X) :
    Descriptive.IsDetermined X := by
  let _ : MeasurableSpace (ℕ → A) := borel (ℕ → A); have _ : BorelSpace (ℕ → A) := ⟨rfl⟩
  exact borel_determinacy_of_countable (measurableSet_of_isFσ hX)

/-- **Morton Davis's `Π^0_2` (`G_δ`) Determinacy Theorem**: every `G_δ` (`Π^0_2`) subset of
`ℕ → A` over a countable topological space `A` is determined under standard Lean axioms. -/
theorem davis_piZeroTwo_gdelta_determinacy {A : Type*} [TopologicalSpace A]
    [Countable A] {X : Set (ℕ → A)} (hX : IsGδ X) :
    Descriptive.IsDetermined X := by
  let _ : MeasurableSpace (ℕ → A) := borel (ℕ → A); have _ : BorelSpace (ℕ → A) := ⟨rfl⟩
  exact borel_determinacy_of_countable (measurableSet_of_isGδ hX)

/-- **`Δ^0_2` Determinacy**: every simultaneously `F_σ` and `G_δ` subset of `ℕ → A` over a
countable topological space `A` is determined under standard Lean axioms. -/
theorem davis_deltaZeroTwo_determinacy {A : Type*} [TopologicalSpace A]
    [Countable A] {X : Set (ℕ → A)}
    (hX : PaperLib.TopologicalSpace.IsFσ X ∧ IsGδ X) : Descriptive.IsDetermined X :=
  davis_sigmaZeroTwo_fsigma_determinacy hX.1

/-- Whenever `X, Y ⊆ (ℕ → A)` are Borel measurable, the Lipschitz comparison game
`lipschitzGame X Y` is Borel measurable. -/
theorem measurableSet_lipschitzGame {A : Type*} [TopologicalSpace A]
    [MeasurableSpace (ℕ → A)] [BorelSpace (ℕ → A)] {X Y : Set (ℕ → A)}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) : MeasurableSet (lipschitzGame X Y) := by
  rw [lipschitzGame_eq_symmDiff]
  exact (Descriptive.continuous_evenSubseq.measurable hX).symmDiff
    (Descriptive.continuous_oddSubseq.measurable hY)

/-- Whenever `X, Y ⊆ (ℕ → A)` are Borel measurable over a countable topological space `A`, the
Wadge game `wadgeGame X Y ⊆ (ℕ → Option A)` is Borel measurable for the discrete topology on
`Option A`. -/
theorem measurableSet_wadgeGame (A : Type*) [TopologicalSpace A]
    [Countable A] [MeasurableSpace (ℕ → A)] [BorelSpace (ℕ → A)]
    [TopologicalSpace (Option A)] [DiscreteTopology (Option A)]
    [MeasurableSpace (ℕ → Option A)] [BorelSpace (ℕ → Option A)]
    {X Y : Set (ℕ → A)} (hX : MeasurableSet X) (hY : MeasurableSet Y) :
    MeasurableSet (wadgeGame X Y) := by
  classical
  rcases isEmpty_or_nonempty A with hE | hNE
  · have hempty : wadgeGame X Y = ∅ := by
      ext z; simp only [mem_wadgeGame_iff, mem_empty_iff_false, iff_false, not_exists]
      exact fun x ↦ isEmptyElim (x 0)
    rw [hempty]; exact MeasurableSet.empty
  · obtain ⟨d⟩ := hNE
    let V : Set (ℕ → Option A) := {z | ∀ k : ℕ, (z (2 * k)).isSome}
    let G : Set (ℕ → Option A) := {z | (wadgeEmitSet z).Infinite}
    have hV_meas : MeasurableSet V := by
      rw [show V = ⋂ k : ℕ, {z : ℕ → Option A | (z (2 * k)).isSome} by ext z; simp [V]]
      exact MeasurableSet.iInter fun k ↦ (isOpen_isSome_at (2 * k)).measurableSet
    have hG_meas : MeasurableSet G := by
      have hG_eq : G = ⋂ N : ℕ, ⋃ k : ℕ, {z : ℕ → Option A | N ≤ k ∧ (z (2 * k + 1)).isSome} := by
        ext z; simp only [G, mem_ofPred_eq, mem_iInter, mem_iUnion]
        refine ⟨fun hinf N ↦ let ⟨k, hk, hgt⟩ := hinf.exists_gt N; ⟨k, le_of_lt hgt, hk⟩,
          fun hall ↦ Set.infinite_iff_exists_gt.mpr fun N ↦
            let ⟨k, hkN, hks⟩ := hall (N + 1); ⟨k, hks, by omega⟩⟩
      rw [hG_eq]
      refine MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun k ↦ ?_
      by_cases hk : N ≤ k
      · simpa [hk] using (isOpen_isSome_at (2 * k + 1)).measurableSet
      · simp [hk]
    let f₁ : (ℕ → Option A) → (ℕ → A) := fun z k ↦ (z (2 * k)).getD d
    have hf₁_meas : Measurable f₁ := (continuous_pi fun k ↦
      (continuous_of_discreteTopology (f := fun o : Option A ↦ o.getD d)).comp
        (continuous_apply (2 * k))).measurable
    let f₂ : (ℕ → Option A) → (ℕ → A) := fun z n ↦
      if h : (wadgeEmitSet z).Infinite then
        (z (2 * Nat.nth (fun k ↦ (z (2 * k + 1)).isSome) n + 1)).get (Nat.nth_mem_of_infinite h n)
      else d
    have hf₂_coord (n : ℕ) (a : A) : MeasurableSet {z : ℕ → Option A | f₂ z n = a} := by
      have hsplit : {z : ℕ → Option A | f₂ z n = a} =
          (G ∩ ⋃ k : ℕ, {z : ℕ → Option A |
            z (2 * k + 1) = some a ∧ Nat.count (fun i ↦ (z (2 * i + 1)).isSome) k = n}) ∪
          (Gᶜ ∩ {z : ℕ → Option A | d = a}) := by
        ext z; simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_iUnion, mem_compl_iff]
        by_cases hzG : z ∈ G
        · have hzinf : (wadgeEmitSet z).Infinite := hzG
          simp only [f₂, hzinf, ↓reduceDIte, hzG, true_and, not_true_eq_false, false_and, or_false]
          refine ⟨fun hval ↦ ⟨Nat.nth (fun i ↦ (z (2 * i + 1)).isSome) n,
            by rw [← hval, Option.some_get], Nat.count_nth_of_infinite hzinf n⟩,
            fun ⟨k, hzk, hcnt⟩ ↦ ?_⟩
          have hks : (z (2 * k + 1)).isSome := by simp [hzk]
          have hnth : Nat.nth (fun i ↦ (z (2 * i + 1)).isSome) n = k := by
            have := Nat.nth_count (p := fun i ↦ (z (2 * i + 1)).isSome) hks; rwa [hcnt] at this
          exact Option.some.inj (by rw [Option.some_get, hnth, hzk])
        · have hzninf : ¬ (wadgeEmitSet z).Infinite := hzG; simp [f₂, hzninf, hzG]
      rw [hsplit]
      refine MeasurableSet.union
        (hG_meas.inter (MeasurableSet.iUnion fun k ↦ (isOpen_emit_count_eq k n a).measurableSet)) ?_
      by_cases hda : d = a
      · simpa [hda] using hG_meas.compl
      · simp [hda]
    have hf₂_meas : Measurable f₂ := by
      rw [BorelSpace.measurable_eq (α := ℕ → A)]
      refine measurable_generateFrom fun U hU ↦ ?_
      rw [isOpen_eq_biUnion_wordCylinder hU, preimage_iUnion₂]
      refine MeasurableSet.biUnion (Set.to_countable _) fun u _ ↦ ?_
      have hcyl_eq : f₂ ⁻¹' wordCylinder u =
          ⋂ i : Fin u.length, {z : ℕ → Option A | f₂ z i.1 = u[i.1]} := by
        ext z; simp only [mem_preimage, Descriptive.mem_wordCylinder_iff_seqPrefix_eq,
          Descriptive.seqPrefix_eq_iff, mem_iInter, mem_ofPred_eq]
        exact ⟨fun h i ↦ h i.1 i.2, fun h i hi ↦ h ⟨i, hi⟩⟩
      rw [hcyl_eq]; exact MeasurableSet.iInter fun i ↦ hf₂_coord i.1 u[i.1]
    have hgame_eq : wadgeGame X Y = (V \ G) ∪ (V ∩ G ∩ symmDiff (f₁ ⁻¹' X) (f₂ ⁻¹' Y)) := by
      ext z
      simp only [mem_wadgeGame_iff, mem_union, Set.mem_sdiff, mem_inter_iff, mem_symmDiff,
        mem_preimage, V, G, mem_ofPred_eq]
      by_cases h1 : ∀ k : ℕ, (z (2 * k)).isSome
      · have hx1 (k : ℕ) : z (2 * k) = some (f₁ z k) := by
          have hk := h1 k
          cases hzk : z (2 * k) with
          | none => simp [hzk] at hk
          | some a => simp [f₁, hzk]
        by_cases h2 : (wadgeEmitSet z).Infinite
        · simp only [h1, h2, implies_true, not_true_eq_false, and_false, false_or, true_and]
          constructor
          · rintro ⟨x, hx, hpay⟩
            have hxf1 : x = f₁ z := funext fun k ↦ Option.some.inj (by rw [← hx k, hx1 k])
            have hiff := hpay (Nat.nth (fun k ↦ (z (2 * k + 1)).isSome)) (f₂ z)
              (Nat.nth_strictMono h2)
              (fun k ↦ (Set.ext_iff.mp (Nat.range_nth_of_infinite h2) k).symm)
              (fun n ↦ by simp only [f₂, h2, ↓reduceDIte, Option.some_get])
            rw [hxf1] at hiff; tauto
          · intro hsymm
            refine ⟨f₁ z, hx1, fun e y he hrg hval ↦ ?_⟩
            have hyf2 : y = f₂ z := funext fun n ↦ by
              have hval' := hval n; rw [strictMono_eq_nth he hrg n] at hval'
              simp only [f₂, h2, ↓reduceDIte]
              exact Option.some.inj (by rw [← hval', Option.some_get])
            rw [hyf2]; tauto
        · simp only [h1, h2, implies_true, not_false_eq_true, and_self, true_or, iff_true]
          exact ⟨f₁ z, hx1, fun e _ he hrg _ ↦ (h2 (infinite_of_strictMono_range he hrg)).elim⟩
      · simp only [h1, false_and, or_self, iff_false, not_exists, not_and]
        exact fun x hx _ ↦ h1 fun k ↦ by rw [hx k]; simp
    rw [hgame_eq]
    exact (hV_meas.diff hG_meas).union
      ((hV_meas.inter hG_meas).inter ((hf₁_meas hX).symmDiff (hf₂_meas hY)))

/-- Unconditional determinacy of `lipschitzGame X Y` for Borel sets `X, Y ⊆ (ℕ → A)` over any
countable topological space `A`. -/
theorem isDetermined_lipschitzGame_of_borel {A : Type*} [TopologicalSpace A]
    [Countable A] [MeasurableSpace (ℕ → A)] [BorelSpace (ℕ → A)]
    {X Y : Set (ℕ → A)} (hX : MeasurableSet X) (hY : MeasurableSet Y) :
    Descriptive.IsDetermined (lipschitzGame X Y) :=
  borel_determinacy_of_countable (measurableSet_lipschitzGame hX hY)

/-- Unconditional determinacy of `wadgeGame X Y` for Borel sets `X, Y ⊆ (ℕ → A)` over any
countable topological space `A`. -/
theorem isDetermined_wadgeGame_of_borel {A : Type*} [TopologicalSpace A]
    [Countable A] [MeasurableSpace (ℕ → A)] [BorelSpace (ℕ → A)]
    {X Y : Set (ℕ → A)} (hX : MeasurableSet X) (hY : MeasurableSet Y) :
    Descriptive.IsDetermined (wadgeGame X Y) := by
  let _ : TopologicalSpace (Option A) := ⊥; have _ : DiscreteTopology (Option A) := ⟨rfl⟩
  let _ : MeasurableSpace (ℕ → Option A) := borel (ℕ → Option A)
  have _ : BorelSpace (ℕ → Option A) := ⟨rfl⟩
  exact borel_determinacy_of_countable (measurableSet_wadgeGame A hX hY)

/-- Unconditional determinacy of `lipschitzGame X Y` and `wadgeGame X Y` for `F_σ` (`Σ^0_2`) sets
over any countable topological space `A`. -/
theorem isDetermined_games_of_isFσ {A : Type*} [TopologicalSpace A]
    [Countable A] {X Y : Set (ℕ → A)}
    (hX : PaperLib.TopologicalSpace.IsFσ X) (hY : PaperLib.TopologicalSpace.IsFσ Y) :
    Descriptive.IsDetermined (lipschitzGame X Y) ∧ Descriptive.IsDetermined (wadgeGame X Y) := by
  let _ : MeasurableSpace (ℕ → A) := borel (ℕ → A); have _ : BorelSpace (ℕ → A) := ⟨rfl⟩
  exact ⟨isDetermined_lipschitzGame_of_borel (measurableSet_of_isFσ hX) (measurableSet_of_isFσ hY),
    isDetermined_wadgeGame_of_borel (measurableSet_of_isFσ hX) (measurableSet_of_isFσ hY)⟩

/-- Unconditional determinacy of `lipschitzGame X Y` and `wadgeGame X Y` for `G_δ` (`Π^0_2`) sets
over any countable topological space `A`. -/
theorem isDetermined_games_of_isGδ {A : Type*} [TopologicalSpace A]
    [Countable A] {X Y : Set (ℕ → A)} (hX : IsGδ X) (hY : IsGδ Y) :
    Descriptive.IsDetermined (lipschitzGame X Y) ∧ Descriptive.IsDetermined (wadgeGame X Y) := by
  let _ : MeasurableSpace (ℕ → A) := borel (ℕ → A); have _ : BorelSpace (ℕ → A) := ⟨rfl⟩
  exact ⟨isDetermined_lipschitzGame_of_borel (measurableSet_of_isGδ hX) (measurableSet_of_isGδ hY),
    isDetermined_wadgeGame_of_borel (measurableSet_of_isGδ hX) (measurableSet_of_isGδ hY)⟩

/-- **Unconditional Borel Wadge Semi-Linear Ordering** over any countable discrete alphabet `A`
(including `ℕ → ℕ` and `ℕ → Bool`). -/
theorem borel_wadgeSemiLinearOrder {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Countable A] [MeasurableSpace (ℕ → A)] [BorelSpace (ℕ → A)]
    {X Y : Set (ℕ → A)} (hX : MeasurableSet X) (hY : MeasurableSet Y) :
    Descriptive.WadgeReducible X Y ∨ Descriptive.LipschitzReducible Y Xᶜ :=
  wadgeLemma_determined_semiLinearOrder (Or.inl (isDetermined_lipschitzGame_of_borel hX hY))

/-- **Unconditional `Σ^0_2` (`F_σ`) Wadge Semi-Linear Ordering** over any countable discrete
alphabet `A`. -/
theorem isFσ_wadgeSemiLinearOrder {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Countable A] {X Y : Set (ℕ → A)}
    (hX : PaperLib.TopologicalSpace.IsFσ X) (hY : PaperLib.TopologicalSpace.IsFσ Y) :
    Descriptive.WadgeReducible X Y ∨ Descriptive.LipschitzReducible Y Xᶜ :=
  wadgeLemma_determined_semiLinearOrder (Or.inl (isDetermined_games_of_isFσ hX hY).1)

/-- **Unconditional `Π^0_2` (`G_δ`) Wadge Semi-Linear Ordering** over any countable discrete
alphabet `A`. -/
theorem isGδ_wadgeSemiLinearOrder {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Countable A] {X Y : Set (ℕ → A)} (hX : IsGδ X) (hY : IsGδ Y) :
    Descriptive.WadgeReducible X Y ∨ Descriptive.LipschitzReducible Y Xᶜ :=
  wadgeLemma_determined_semiLinearOrder (Or.inl (isDetermined_games_of_isGδ hX hY).1)

/-- **Unconditional `Δ^0_2` Wadge Semi-Linear Ordering** over any countable discrete alphabet
`A`. -/
theorem deltaZeroTwo_wadgeSemiLinearOrder {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Countable A] {X Y : Set (ℕ → A)}
    (hX : PaperLib.TopologicalSpace.IsFσ X ∧ IsGδ X)
    (hY : PaperLib.TopologicalSpace.IsFσ Y ∧ IsGδ Y) :
    Descriptive.WadgeReducible X Y ∨ Descriptive.LipschitzReducible Y Xᶜ :=
  isFσ_wadgeSemiLinearOrder hX.1 hY.1

/-- **Unconditional Martin–Monk Well-Foundedness of `<_L` on Borel Sets** over any countable
topological space `A`. -/
theorem wellFoundedOn_lipschitzStrictLT_borel {A : Type*} [TopologicalSpace A]
    [Countable A] [MeasurableSpace (ℕ → A)] [BorelSpace (ℕ → A)] :
    {U : Set (ℕ → A) | MeasurableSet U}.WellFoundedOn Descriptive.LipschitzStrictLT :=
  martinMonk_wellFoundedOn_lipschitzStrictLT
    (fun _ hU _ hV ↦ ⟨isDetermined_lipschitzGame_of_borel hU hV,
      isDetermined_lipschitzGame_of_borel hU.compl hV⟩)
    (fun _ hU _ hΦ ↦ (hΦ.measurable hU).baireMeasurableSet)

/-- **Unconditional Martin–Monk Well-Foundedness of `<_W` on Borel Sets** over any countable
discrete alphabet `A`. -/
theorem wellFoundedOn_wadgeStrictLT_borel {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Countable A] [MeasurableSpace (ℕ → A)] [BorelSpace (ℕ → A)] :
    {U : Set (ℕ → A) | MeasurableSet U}.WellFoundedOn Descriptive.WadgeStrictLT :=
  martinMonk_wellFoundedOn_wadgeStrictLT
    (fun _ hU _ hV ↦ ⟨isDetermined_lipschitzGame_of_borel hU hV,
      isDetermined_lipschitzGame_of_borel hU.compl hV⟩)
    (fun _ hU _ hΦ ↦ (hΦ.measurable hU).baireMeasurableSet)

/-- **Unconditional Martin–Monk Well-Foundedness of `<_W` on `Σ^0_2` (`F_σ`) Sets** over any
countable discrete alphabet `A`. -/
theorem wellFoundedOn_wadgeStrictLT_isFσ {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Countable A] :
    {U : Set (ℕ → A) | PaperLib.TopologicalSpace.IsFσ U}.WellFoundedOn
      Descriptive.WadgeStrictLT := by
  let _ : MeasurableSpace (ℕ → A) := borel (ℕ → A); have _ : BorelSpace (ℕ → A) := ⟨rfl⟩
  exact wellFoundedOn_wadgeStrictLT_borel.subset fun _ hU ↦ measurableSet_of_isFσ hU

/-- **Unconditional Martin–Monk Well-Foundedness of `<_W` on `Π^0_2` (`G_δ`) Sets** over any
countable discrete alphabet `A`. -/
theorem wellFoundedOn_wadgeStrictLT_isGδ {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Countable A] :
    {U : Set (ℕ → A) | IsGδ U}.WellFoundedOn Descriptive.WadgeStrictLT := by
  let _ : MeasurableSpace (ℕ → A) := borel (ℕ → A); have _ : BorelSpace (ℕ → A) := ⟨rfl⟩
  exact wellFoundedOn_wadgeStrictLT_borel.subset fun _ hU ↦ measurableSet_of_isGδ hU

/-- **Unconditional Martin–Monk Well-Foundedness of `<_W` on `Δ^0_2` Sets** over any countable
discrete alphabet `A`. -/
theorem wellFoundedOn_wadgeStrictLT_deltaZeroTwo {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Countable A] :
    {U : Set (ℕ → A) | PaperLib.TopologicalSpace.IsFσ U ∧ IsGδ U}.WellFoundedOn
      Descriptive.WadgeStrictLT :=
  wellFoundedOn_wadgeStrictLT_isFσ.subset fun _ hU ↦ hU.1

/-- Baire-space (`ℕ → ℕ`) instantiation of Borel Wadge semi-linearity. -/
theorem borel_wadgeSemiLinearOrder_baire {X Y : Set (ℕ → ℕ)}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) :
    Descriptive.WadgeReducible X Y ∨ Descriptive.LipschitzReducible Y Xᶜ :=
  borel_wadgeSemiLinearOrder hX hY

/-- Cantor-space (`ℕ → Bool`) instantiation of Borel Wadge semi-linearity. -/
theorem borel_wadgeSemiLinearOrder_cantor {X Y : Set (ℕ → Bool)}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) :
    Descriptive.WadgeReducible X Y ∨ Descriptive.LipschitzReducible Y Xᶜ :=
  borel_wadgeSemiLinearOrder hX hY

end DavisAndBorelDeterminacy

/-! ### Section 6: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private theorem open_nonSelfDual_witness_of_ne {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] {a₀ a₁ : A} (hne : a₁ ≠ a₀) :
    let U : Set (ℕ → A) := {x | ∃ n, x n ≠ a₀}
    IsOpen U ∧ ¬ IsClosed U ∧ ¬ Descriptive.IsWadgeSelfDual U := by
  classical
  intro U
  have hopen : IsOpen U := by
    rw [show U = ⋃ n : ℕ, {x : ℕ → A | x n ≠ a₀} by ext x; simp [U]]
    exact isOpen_iUnion fun n ↦ isOpen_eval_pred n (· ≠ a₀)
  have hnotclosed : ¬ IsClosed U := fun hcl ↦ by
    obtain ⟨N, hN⟩ := Descriptive.exists_wordCylinder_seqPrefix_subset hcl.isOpen_compl
      (show (fun _ : ℕ ↦ a₀) ∈ Uᶜ by simp [U])
    exact hN (mem_wordCylinder_seqPrefix_of_lt (y := fun n ↦ if n = N then a₁ else a₀)
      fun i hi ↦ by simp [Nat.ne_of_lt hi]) ⟨N, by simp [hne]⟩
  exact ⟨hopen, hnotclosed, fun ⟨f, hf, hpre⟩ ↦
    hnotclosed (hpre ▸ hopen.isClosed_compl.preimage hf)⟩

private theorem eventuallyEq_isFσ_witness_of_ne {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Countable A] {a₀ a₁ : A} (hne : a₁ ≠ a₀) :
    let E : Set (ℕ → A) := {x | ∃ N : ℕ, ∀ n ≥ N, x n = a₀}
    PaperLib.TopologicalSpace.IsFσ E ∧ E.Nonempty ∧ E ≠ Set.univ ∧
      ¬ IsOpen E ∧ ¬ IsClosed E ∧ Descriptive.IsDetermined E := by
  classical
  intro E
  have hFσ : PaperLib.TopologicalSpace.IsFσ E := by
    rw [PaperLib.TopologicalSpace.isFσ_iff_eq_iUnion_nat]
    refine ⟨fun N ↦ {x : ℕ → A | ∀ n ≥ N, x n = a₀}, fun N ↦ ?_, by ext x; simp [E]⟩
    dsimp only
    rw [show {x : ℕ → A | ∀ n ≥ N, x n = a₀} =
      ⋂ n : {n : ℕ // N ≤ n}, {x : ℕ → A | x n.1 = a₀} by ext x; simp]
    exact isClosed_iInter fun n ↦ isClosed_eval_pred n.1 (· = a₀)
  have hne_univ : E ≠ Set.univ := fun huniv ↦ by
    rcases (show (fun _ : ℕ ↦ a₁) ∈ E by rw [huniv]; trivial) with ⟨N, hN⟩
    exact hne (hN N le_rfl)
  have hnotopen : ¬ IsOpen E := fun hopen ↦ by
    obtain ⟨N, hN⟩ := Descriptive.exists_wordCylinder_seqPrefix_subset hopen
      (show (fun _ : ℕ ↦ a₀) ∈ E from ⟨0, fun _ _ ↦ rfl⟩)
    rcases hN (mem_wordCylinder_seqPrefix_of_lt (y := fun n ↦ if n < N then a₀ else a₁)
      fun i hi ↦ by simp [hi]) with ⟨M, hM⟩
    have hge : ¬ max M N < N := by omega
    have := hM (max M N) (le_max_left _ _); simp [hge, hne] at this
  have hnotclosed : ¬ IsClosed E := fun hcl ↦ by
    obtain ⟨N, hN⟩ := Descriptive.exists_wordCylinder_seqPrefix_subset hcl.isOpen_compl
      (show (fun _ : ℕ ↦ a₁) ∈ Eᶜ from fun ⟨N, hN⟩ ↦ hne (hN N le_rfl))
    exact hN (mem_wordCylinder_seqPrefix_of_lt (y := fun n ↦ if n < N then a₁ else a₀)
      fun i hi ↦ by simp [hi]) ⟨N, fun n hn ↦ by simp [show ¬ n < N by omega]⟩
  exact ⟨hFσ, ⟨fun _ ↦ a₀, 0, fun _ _ ↦ rfl⟩, hne_univ, hnotopen, hnotclosed,
    davis_sigmaZeroTwo_fsigma_determinacy hFσ⟩

/-- Clopen self-dual witness on Cantor space `ℕ → Bool`. -/
theorem clopenSelfDual_witness_bool :
    IsClopen {x : ℕ → Bool | x 0 = true} ∧
      Descriptive.IsLipschitzSelfDual {x : ℕ → Bool | x 0 = true} ∧
      Descriptive.IsWadgeSelfDual {x : ℕ → Bool | x 0 = true} :=
  ⟨⟨isClosed_eval_pred 0 (· = true), isOpen_eval_pred 0 (· = true)⟩,
    Descriptive.isLipschitzSelfDual_eval_zero_bool,
    Descriptive.isLipschitzSelfDual_eval_zero_bool.wadgeReducible⟩

/-- Clopen self-dual witness on Baire space `ℕ → ℕ`. -/
theorem clopenSelfDual_witness_nat :
    IsClopen {x : ℕ → ℕ | x 0 = 0} ∧
      Descriptive.IsLipschitzSelfDual {x : ℕ → ℕ | x 0 = 0} ∧
      Descriptive.IsWadgeSelfDual {x : ℕ → ℕ | x 0 = 0} := by
  have hL : Descriptive.IsLipschitzSelfDual {x : ℕ → ℕ | x 0 = 0} :=
    ⟨fun x n ↦ match n with | 0 => if x 0 = 0 then 1 else 0 | k + 1 => x (k + 1),
      isCausalMap_swapHead (· = 0) 0 1, by ext x; by_cases hx : x 0 = 0 <;> simp [hx]⟩
  exact ⟨⟨isClosed_eval_pred 0 (· = 0), isOpen_eval_pred 0 (· = 0)⟩, hL, hL.wadgeReducible⟩

/-- `∅` and `Set.univ` are non-self-dual on both `ℕ → Bool` and `ℕ → ℕ`. -/
theorem not_isWadgeSelfDual_empty_and_univ :
    ¬ Descriptive.IsWadgeSelfDual (∅ : Set (ℕ → Bool)) ∧
      ¬ Descriptive.IsWadgeSelfDual (Set.univ : Set (ℕ → Bool)) ∧
      ¬ Descriptive.IsWadgeSelfDual (∅ : Set (ℕ → ℕ)) ∧
      ¬ Descriptive.IsWadgeSelfDual (Set.univ : Set (ℕ → ℕ)) := by
  have hempty_nat : ¬ Descriptive.IsWadgeSelfDual (∅ : Set (ℕ → ℕ)) := fun ⟨f, _, hpre⟩ ↦ by
    have := Set.ext_iff.mp hpre (fun _ ↦ 0); simp at this
  exact ⟨Descriptive.not_isWadgeSelfDual_empty_bool,
    by rw [← compl_empty,
      isWadgeSelfDual_compl_iff]; exact Descriptive.not_isWadgeSelfDual_empty_bool,
    hempty_nat, by rw [← compl_empty, isWadgeSelfDual_compl_iff]; exact hempty_nat⟩

/-- Open non-closed non-self-dual witness on Cantor space `ℕ → Bool`:
`U = {x : ℕ → Bool | ∃ n, x n = true}`. -/
theorem open_nonSelfDual_witness_bool :
    IsOpen {x : ℕ → Bool | ∃ n, x n = true} ∧
      ¬ IsClosed {x : ℕ → Bool | ∃ n, x n = true} ∧
      ¬ Descriptive.IsWadgeSelfDual {x : ℕ → Bool | ∃ n, x n = true} := by
  rw [show {x : ℕ → Bool | ∃ n, x n = true} = {x : ℕ → Bool | ∃ n, x n ≠ false} by ext x; simp]
  exact open_nonSelfDual_witness_of_ne (a₀ := false) (a₁ := true) (by decide)

/-- Closed non-open non-self-dual witness on Cantor space `ℕ → Bool`:
`F = {x : ℕ → Bool | ∀ n, x n = false}`. -/
theorem closed_nonSelfDual_witness_bool :
    IsClosed {x : ℕ → Bool | ∀ n, x n = false} ∧
      ¬ IsOpen {x : ℕ → Bool | ∀ n, x n = false} ∧
      ¬ Descriptive.IsWadgeSelfDual {x : ℕ → Bool | ∀ n, x n = false} := by
  rw [show {x : ℕ → Bool | ∀ n, x n = false} = {x : ℕ → Bool | ∃ n, x n = true}ᶜ by ext x; simp]
  obtain ⟨hopen, hnotclosed, hnsd⟩ := open_nonSelfDual_witness_bool
  exact ⟨hopen.isClosed_compl, fun h ↦ hnotclosed (isOpen_compl_iff.mp h),
    by rwa [isWadgeSelfDual_compl_iff]⟩

/-- Open non-closed non-self-dual witness on Baire space `ℕ → ℕ`:
`U = {x : ℕ → ℕ | ∃ n, x n ≠ 0}`. -/
theorem open_nonSelfDual_witness_nat :
    IsOpen {x : ℕ → ℕ | ∃ n, x n ≠ 0} ∧
      ¬ IsClosed {x : ℕ → ℕ | ∃ n, x n ≠ 0} ∧
      ¬ Descriptive.IsWadgeSelfDual {x : ℕ → ℕ | ∃ n, x n ≠ 0} :=
  open_nonSelfDual_witness_of_ne (a₀ := 0) (a₁ := 1) (by decide)

/-- Genuine `Σ^0_2` (`IsFσ`, neither open nor closed) determined witness on Cantor space
`ℕ → Bool`: the set of eventually-`false` sequences. -/
theorem eventuallyFalse_isFσ_witness_bool :
    let E : Set (ℕ → Bool) := {x | ∃ N : ℕ, ∀ n ≥ N, x n = false}
    PaperLib.TopologicalSpace.IsFσ E ∧ E.Nonempty ∧ E ≠ Set.univ ∧
      ¬ IsOpen E ∧ ¬ IsClosed E ∧ Descriptive.IsDetermined E :=
  eventuallyEq_isFσ_witness_of_ne (a₀ := false) (a₁ := true) (by decide)

/-- Genuine `Π^0_2` (`IsGδ`, neither open nor closed) determined witness on Cantor space
`ℕ → Bool`: the set of sequences taking `true` infinitely often. -/
theorem infinitelyOftenTrue_isGδ_witness_bool :
    let G : Set (ℕ → Bool) := {x | ∀ N : ℕ, ∃ n ≥ N, x n = true}
    IsGδ G ∧ G.Nonempty ∧ G ≠ Set.univ ∧
      ¬ IsOpen G ∧ ¬ IsClosed G ∧ Descriptive.IsDetermined G := by
  intro G
  have hG_eq : G = {x : ℕ → Bool | ∃ N : ℕ, ∀ n ≥ N, x n = false}ᶜ := by
    ext x; simp only [G, mem_ofPred_eq, mem_compl_iff, not_exists, not_forall, Bool.eq_false_iff]
    refine forall_congr' fun N ↦ exists_congr fun n ↦ ?_; cases x n <;> simp
  obtain ⟨hFσ, _, _, hnotopen, hnotclosed, _⟩ := eventuallyFalse_isFσ_witness_bool
  have hGδ : IsGδ G := by
    rw [hG_eq, ← PaperLib.TopologicalSpace.isFσ_compl_iff, compl_compl]; exact hFσ
  refine ⟨hGδ, ⟨fun _ ↦ true, fun N ↦ ⟨N, le_rfl, rfl⟩⟩, fun huniv ↦ ?_,
    fun ho ↦ hnotclosed (isOpen_compl_iff.mp (hG_eq ▸ ho)),
    fun hc ↦ hnotopen (by
      rw [← compl_compl {x : ℕ →
        Bool | ∃ N, ∀ n ≥ N, x n = false}, ← hG_eq]; exact hc.isOpen_compl),
    davis_piZeroTwo_gdelta_determinacy hGδ⟩
  rcases (show (fun _ : ℕ ↦ false) ∈ G by rw [huniv]; trivial) 0 with ⟨_, _, hn⟩; simp at hn

/-- Genuine `Σ^0_2` (`IsFσ`, neither open nor closed) determined witness on Baire space `ℕ → ℕ`:
the set of eventually-zero sequences. -/
theorem eventuallyZero_isFσ_witness_nat :
    let E : Set (ℕ → ℕ) := {x | ∃ N : ℕ, ∀ n ≥ N, x n = 0}
    PaperLib.TopologicalSpace.IsFσ E ∧ E.Nonempty ∧ E ≠ Set.univ ∧
      ¬ IsOpen E ∧ ¬ IsClosed E ∧ Descriptive.IsDetermined E :=
  eventuallyEq_isFσ_witness_of_ne (a₀ := 0) (a₁ := 1) (by decide)

/-- **Sharpness separation between `wadgeGame` and `lipschitzGame`**: for
`X = {x : ℕ → Bool | x 1 = true}` and `Y = {x : ℕ → Bool | x 0 = true}`, Player II wins
`wadgeGame X Y` (by passing once), whereas Player II has no winning strategy in
`lipschitzGame X Y` and Player I wins `lipschitzGame X Y`. -/
theorem wadgeGame_strictly_stronger_than_lipschitzGame_bool :
    let X : Set (ℕ → Bool) := {x | x 1 = true}
    let Y : Set (ℕ → Bool) := {x | x 0 = true}
    (∃ τ : Descriptive.PlayerTwoStrategy (Option Bool),
        Descriptive.IsWinningTwo (wadgeGame X Y) τ) ∧
      (¬ ∃ τ : Descriptive.PlayerTwoStrategy Bool,
        Descriptive.IsWinningTwo (lipschitzGame X Y) τ) ∧
      (∃ σ : Descriptive.PlayerOneStrategy Bool,
        Descriptive.IsWinningOne (lipschitzGame X Y) σ) := by
  intro X Y
  have hW : Descriptive.WadgeReducible X Y := ⟨fun x n ↦ x (n + 1), continuous_shift, rfl⟩
  have hnotL : ¬ Descriptive.LipschitzReducible X Y := fun ⟨g, hg, hpre⟩ ↦ by
    let x₀ : ℕ → Bool := fun _ ↦ false; let x₁ : ℕ → Bool := fun n ↦ decide (n = 1)
    have hg0 : g x₀ 0 = g x₁ 0 := hg.apply_congr (by simp [Descriptive.seqPrefix_one, x₀, x₁])
    have h0 := Set.ext_iff.mp hpre x₀; have h1 := Set.ext_iff.mp hpre x₁
    simp only [mem_preimage, X, Y, mem_ofPred_eq, x₀, x₁, decide_true, Bool.false_eq_true,
      iff_false, iff_true] at h0 h1
    rw [← hg0] at h1; exact h0 h1
  have hX : IsClopen X := ⟨isClosed_eval_pred 1 (· = true), isOpen_eval_pred 1 (· = true)⟩
  have hY : IsClopen Y := ⟨isClosed_eval_pred 0 (· = true), isOpen_eval_pred 0 (· = true)⟩
  have hdet := hX.isOpenBooleanComb.isDetermined_lipschitzPayoff hY.isOpenBooleanComb
  exact ⟨wadgeReduction_iff_playerTwoWins.mp hW,
    fun h2 ↦ hnotL (lipschitzReduction_iff_playerTwoWins.mpr h2),
    (Descriptive.isDetermined_iff.mp hdet).elim id
      fun h2 ↦ (hnotL (lipschitzReduction_iff_playerTwoWins.mpr h2)).elim⟩

/-- Non-vacuity witness for Player I winning in `wadgeGame`: Player I has a winning strategy in
`wadgeGame Set.univ ∅` on `ℕ → Bool`. -/
theorem wadgeGame_playerOne_wins_witness_bool :
    ∃ σ : Descriptive.PlayerOneStrategy (Option Bool),
      Descriptive.IsWinningOne (wadgeGame (Set.univ : Set (ℕ → Bool)) ∅) σ :=
  ⟨fun _ ↦ some false, Descriptive.isWinningOne_iff.mpr fun _ hz ↦
    ⟨fun _ ↦ false, fun k ↦ Descriptive.followsOne_iff.mp hz k, fun _ _ _ _ _ ↦ by simp⟩⟩

end Witnesses

end SetTheory.WadgeMeasurablePcfGen
