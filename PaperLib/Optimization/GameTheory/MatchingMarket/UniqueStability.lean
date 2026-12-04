module

public import PaperLib.Optimization.GameTheory.MatchingMarket.Optimality
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Embedding.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.WellFounded
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Unique Stability, Utility-Induced Markets, and Embedding Bridges

Develops real-utility preference constructors (`Preference.ofRealScore`), utility-induced
acceptable complete marriage markets (`QuotaMarket.ofPlayerMeans`, `QuotaMarket.ofMeanMatrices`),
an embedding bridge for player-saturated stable matchings (`finsetOfEmbedding`,
`QuotaMarket.exists_embedding_of_isStable`), the Gale–Shapley characterization of unique
stability (`QuotaMarket.hasUniqueStableMatching_iff_galeShapley_eq`), Rural Hospitals
invariance of unmatched receivers (`QuotaMarket.unmatchedArms_eq_of_isStable`), probable
blocking receiver sets and the canonical three-way partition of off-diagonal matched pairs
(`armPreferringSet`, `probableBlockingArms`, `twoSidedB1Set`, `twoSidedB2Set`, `twoSidedB3Set`),
and classic sufficient conditions for unique stability (`QuotaMarket.HasSequentialPreference`,
`QuotaMarket.IsSerialDictatorshipM`, `QuotaMarket.IsSerialDictatorshipW`), together with
concrete `2 × 2` and `2 × 3` witnesses.

## Main declarations

- `PaperLib.MatchingMarket.Preference.ofRealScore`,
  `PaperLib.MatchingMarket.Preference.isStrict_ofRealScore_iff`: real-utility preference ordering
  with `none` strictly below every `some b`.
- `PaperLib.MatchingMarket.QuotaMarket.IsAcceptableComplete`,
  `PaperLib.MatchingMarket.QuotaMarket.ofPlayerMeans`,
  `PaperLib.MatchingMarket.QuotaMarket.ofMeanMatrices`: acceptable complete marriage markets and
  utility-induced market constructors.
- `PaperLib.MatchingMarket.finsetOfEmbedding`,
  `PaperLib.MatchingMarket.QuotaMarket.card_partnersM_eq_one_of_isStable`,
  `PaperLib.MatchingMarket.QuotaMarket.isStable_finsetOfEmbedding_iff`,
  `PaperLib.MatchingMarket.QuotaMarket.exists_embedding_of_isStable`: embedding representation of
  stable matchings when `|M| ≤ |W|`.
- `PaperLib.MatchingMarket.QuotaMarket.HasUniqueStableMatching`,
  `PaperLib.MatchingMarket.QuotaMarket.hasUniqueStableMatching_iff_galeShapley_eq`,
  `PaperLib.MatchingMarket.QuotaMarket.isStable_iff_eq_galeShapley`,
  `PaperLib.MatchingMarket.unmatchedArms`,
  `PaperLib.MatchingMarket.QuotaMarket.unmatchedArms_eq_of_isStable`: uniqueness criterion via
  proposer- and receiver-proposing Gale–Shapley coincidence and invariance of unmatched receivers.
- `PaperLib.MatchingMarket.armPreferringSet`, `PaperLib.MatchingMarket.probableBlockingArms`,
  `PaperLib.MatchingMarket.QuotaMarket.prefM_lt_of_mem_probableBlockingArms`,
  `PaperLib.MatchingMarket.twoSidedB1Set`, `PaperLib.MatchingMarket.twoSidedB2Set`,
  `PaperLib.MatchingMarket.twoSidedB3Set`,
  `PaperLib.MatchingMarket.QuotaMarket.twoSided_partition_of_isStable`: probable blocking receiver
  sets and three-way partition of off-diagonal matched pairs.
- `PaperLib.MatchingMarket.QuotaMarket.HasSequentialPreference`,
  `PaperLib.MatchingMarket.QuotaMarket.hasUniqueStableMatching_of_hasSequentialPreference`,
  `PaperLib.MatchingMarket.QuotaMarket.IsSerialDictatorshipM`,
  `PaperLib.MatchingMarket.QuotaMarket.IsSerialDictatorshipW`,
  `PaperLib.MatchingMarket.QuotaMarket.hasUniqueStableMatching_of_isSerialDictatorshipM`,
  `PaperLib.MatchingMarket.QuotaMarket.hasUniqueStableMatching_of_isSerialDictatorshipW`:
  sequential-preference and serial-dictatorship sufficient conditions for unique stability.
- `PaperLib.MatchingMarket.uniqueWitness2x2`, `PaperLib.MatchingMarket.uniqueWitness2x3`,
  `PaperLib.MatchingMarket.nonUniqueWitness2x2`: concrete uniqueness and non-uniqueness witnesses.
-/

public section

namespace PaperLib.MatchingMarket

section RealScore

namespace Preference

variable {β : Type*}

/-- Construct a preference relation on `Option β` from a real-valued utility function `u : β → ℝ`,
placing `none` strictly below every `some b` and ordering `some b₁` against `some b₂` by
`u b₁ ≤ u b₂`. -/
@[expose] def ofRealScore (u : β → ℝ) : Preference β where
  rel := { x |
    match x.1, x.2 with
    | none, _ => True
    | some _, none => False
    | some b₁, some b₂ => u b₁ ≤ u b₂ }
  refl a := Set.mem_ofPred_eq.mpr <| by
    cases a with
    | none => trivial
    | some _ => exact le_rfl
  trans {a b c} hab hbc := Set.mem_ofPred_eq.mpr <| by
    have hab' := Set.mem_ofPred_eq.mp hab
    have hbc' := Set.mem_ofPred_eq.mp hbc
    cases a with
    | none => trivial
    | some a' =>
      cases b with
      | none => exact False.elim hab'
      | some b' =>
        cases c with
        | none => exact False.elim hbc'
        | some c' => exact _root_.le_trans hab' hbc'
  total a b := by
    cases a with
    | none => exact Or.inl (Set.mem_ofPred_eq.mpr trivial)
    | some a' =>
      cases b with
      | none => exact Or.inr (Set.mem_ofPred_eq.mpr trivial)
      | some b' =>
        exact (_root_.le_total (u a') (u b')).imp Set.mem_ofPred_eq.mpr Set.mem_ofPred_eq.mpr

/-- Definitional characterization of weak preference for `Preference.ofRealScore`. -/
theorem ofRealScore_le_def (u : β → ℝ) (a b : Option β) :
    (ofRealScore u).le a b ↔
      match a, b with
      | none, _ => True
      | some _, none => False
      | some b₁, some b₂ => u b₁ ≤ u b₂ :=
  Set.mem_ofPred_eq.to_iff

/-- Every option is weakly preferred to `none` under `Preference.ofRealScore`. -/
@[simp] theorem ofRealScore_none_le (u : β → ℝ) (a : Option β) :
    (ofRealScore u).le none a :=
  (ofRealScore_le_def u none a).mpr trivial

/-- Under `Preference.ofRealScore`, `none` is weakly preferred to `a` iff `a = none`. -/
@[simp, grind =] theorem ofRealScore_le_none (u : β → ℝ) (a : Option β) :
    (ofRealScore u).le a none ↔ a = none := by
  cases a <;> simp [ofRealScore_le_def]

/-- Weak preference between matched options under `Preference.ofRealScore`. -/
@[simp, grind =] theorem ofRealScore_le_some (u : β → ℝ) (b₁ b₂ : β) :
    (ofRealScore u).le (some b₁) (some b₂) ↔ u b₁ ≤ u b₂ :=
  ofRealScore_le_def u (some b₁) (some b₂)

/-- Strict preference between matched options under `Preference.ofRealScore`. -/
@[simp, grind =] theorem ofRealScore_lt_some (u : β → ℝ) (b₁ b₂ : β) :
    (ofRealScore u).lt (some b₁) (some b₂) ↔ u b₁ < u b₂ := by
  rw [lt_def, ofRealScore_le_some, ofRealScore_le_some, lt_iff_le_not_ge]

/-- Every `some b` is strictly preferred to `none` under `Preference.ofRealScore`. -/
@[simp] theorem ofRealScore_none_lt_some (u : β → ℝ) (b : β) :
    (ofRealScore u).lt none (some b) := by
  simp [lt_def]

/-- Every partner `b : β` is acceptable under `Preference.ofRealScore`. -/
@[simp] theorem ofRealScore_acceptable (u : β → ℝ) (b : β) :
    (ofRealScore u).Acceptable b :=
  ofRealScore_none_lt_some u b

/-- `Preference.ofRealScore u` is strict if and only if `u` is injective. -/
@[simp] theorem isStrict_ofRealScore_iff (u : β → ℝ) :
    (ofRealScore u).IsStrict ↔ Function.Injective u := by
  constructor
  · intro hstrict b₁ b₂ heq
    have h := hstrict (a := some b₁) (b := some b₂)
      ((ofRealScore_le_some u b₁ b₂).mpr heq.le)
      ((ofRealScore_le_some u b₂ b₁).mpr heq.symm.le)
    exact Option.some.inj h
  · intro hinj a b hab hba
    cases a with
    | none =>
      exact ((ofRealScore_le_none u b).mp hba).symm
    | some b₁ =>
      cases b with
      | none => exact False.elim ((ofRealScore_le_none u (some b₁)).mp hab |> Option.some_ne_none _)
      | some b₂ =>
        exact congrArg some (hinj (le_antisymm hab hba))

end Preference

end RealScore

section UtilityMarkets

namespace QuotaMarket

variable {M W : Type*}

/-- A quota market is acceptable-complete if every proposer finds every receiver acceptable and
every receiver finds every proposer acceptable. -/
def IsAcceptableComplete (mkt : QuotaMarket M W) : Prop :=
  (∀ m w, (mkt.prefM m).Acceptable w) ∧ (∀ w m, (mkt.prefW w).Acceptable m)

/-- Definitional unfolding of `QuotaMarket.IsAcceptableComplete`. -/
theorem isAcceptableComplete_def (mkt : QuotaMarket M W) :
    mkt.IsAcceptableComplete ↔
      (∀ m w, (mkt.prefM m).Acceptable w) ∧ (∀ w m, (mkt.prefW w).Acceptable m) :=
  Iff.rfl

/-- Acceptability-completeness is invariant under swapping sides. -/
@[simp] theorem isAcceptableComplete_swap_iff (mkt : QuotaMarket M W) :
    mkt.swap.IsAcceptableComplete ↔ mkt.IsAcceptableComplete := by
  simp [isAcceptableComplete_def, and_comm]

/-- One-to-one marriage market whose proposer preferences are induced by a real reward matrix
`μ : M → W → ℝ` and whose receiver preferences are given by `prefW`. -/
def ofPlayerMeans (μ : M → W → ℝ) (prefW : W → Preference M) : QuotaMarket M W where
  prefM m := Preference.ofRealScore (μ m)
  prefW := prefW
  quotaM _ := 1
  quotaW _ := 1

/-- Definitional unfolding of `QuotaMarket.ofPlayerMeans`. -/
theorem ofPlayerMeans_def (μ : M → W → ℝ) (prefW : W → Preference M) :
    ofPlayerMeans μ prefW =
      ⟨fun m ↦ Preference.ofRealScore (μ m), prefW, fun _ ↦ 1, fun _ ↦ 1⟩ := by
  rfl

/-- Proposer preferences in `ofPlayerMeans`. -/
@[simp, grind =] theorem ofPlayerMeans_prefM (μ : M → W → ℝ) (prefW : W → Preference M) (m : M) :
    (ofPlayerMeans μ prefW).prefM m = Preference.ofRealScore (μ m) := by
  rfl

/-- Receiver preferences in `ofPlayerMeans`. -/
@[simp, grind =] theorem ofPlayerMeans_prefW (μ : M → W → ℝ) (prefW : W → Preference M) (w : W) :
    (ofPlayerMeans μ prefW).prefW w = prefW w := by
  rfl

/-- Proposer quotas in `ofPlayerMeans`. -/
@[simp, grind =] theorem ofPlayerMeans_quotaM (μ : M → W → ℝ) (prefW : W → Preference M) (m : M) :
    (ofPlayerMeans μ prefW).quotaM m = 1 := by
  rfl

/-- Receiver quotas in `ofPlayerMeans`. -/
@[simp, grind =] theorem ofPlayerMeans_quotaW (μ : M → W → ℝ) (prefW : W → Preference M) (w : W) :
    (ofPlayerMeans μ prefW).quotaW w = 1 := by
  rfl

/-- Every `ofPlayerMeans` market is a marriage market. -/
@[simp] theorem isMarriage_ofPlayerMeans (μ : M → W → ℝ) (prefW : W → Preference M) :
    (ofPlayerMeans μ prefW).IsMarriage :=
  ⟨fun _ ↦ by rfl, fun _ ↦ by rfl⟩

/-- Strictness of `ofPlayerMeans` holds iff each proposer's utility row is injective and every
receiver preference is strict. -/
theorem isStrict_ofPlayerMeans_iff (μ : M → W → ℝ) (prefW : W → Preference M) :
    (ofPlayerMeans μ prefW).IsStrict ↔
      (∀ m, Function.Injective (μ m)) ∧ (∀ w, (prefW w).IsStrict) := by
  simp [isStrict_def]

/-- Two-sided utility-induced marriage market whose proposer preferences come from `μ` and whose
receiver preferences come from the columns of `η`. -/
def ofMeanMatrices (μ η : M → W → ℝ) : QuotaMarket M W :=
  ofPlayerMeans μ (fun w ↦ Preference.ofRealScore (fun m ↦ η m w))

/-- Definitional unfolding of `QuotaMarket.ofMeanMatrices`. -/
theorem ofMeanMatrices_def (μ η : M → W → ℝ) :
    ofMeanMatrices μ η = ofPlayerMeans μ (fun w ↦ Preference.ofRealScore (fun m ↦ η m w)) := by
  rfl

/-- Proposer preferences in `ofMeanMatrices`. -/
@[simp, grind =] theorem ofMeanMatrices_prefM (μ η : M → W → ℝ) (m : M) :
    (ofMeanMatrices μ η).prefM m = Preference.ofRealScore (μ m) := by
  rfl

/-- Receiver preferences in `ofMeanMatrices`. -/
@[simp, grind =] theorem ofMeanMatrices_prefW (μ η : M → W → ℝ) (w : W) :
    (ofMeanMatrices μ η).prefW w = Preference.ofRealScore (fun m ↦ η m w) := by
  rfl

/-- Proposer quotas in `ofMeanMatrices`. -/
@[simp, grind =] theorem ofMeanMatrices_quotaM (μ η : M → W → ℝ) (m : M) :
    (ofMeanMatrices μ η).quotaM m = 1 := by
  rfl

/-- Receiver quotas in `ofMeanMatrices`. -/
@[simp, grind =] theorem ofMeanMatrices_quotaW (μ η : M → W → ℝ) (w : W) :
    (ofMeanMatrices μ η).quotaW w = 1 := by
  rfl

/-- Every `ofMeanMatrices` market is a marriage market. -/
@[simp] theorem isMarriage_ofMeanMatrices (μ η : M → W → ℝ) :
    (ofMeanMatrices μ η).IsMarriage :=
  isMarriage_ofPlayerMeans μ _

/-- Every `ofMeanMatrices` market is acceptable-complete. -/
@[simp] theorem isAcceptableComplete_ofMeanMatrices (μ η : M → W → ℝ) :
    (ofMeanMatrices μ η).IsAcceptableComplete :=
  ⟨fun m w ↦ Preference.ofRealScore_acceptable (μ m) w,
   fun w m ↦ Preference.ofRealScore_acceptable (fun i ↦ η i w) m⟩

/-- Strictness of `ofMeanMatrices` holds iff every row of `μ` and every column of `η` is
injective. -/
theorem isStrict_ofMeanMatrices_iff (μ η : M → W → ℝ) :
    (ofMeanMatrices μ η).IsStrict ↔
      (∀ m, Function.Injective (μ m)) ∧ (∀ w, Function.Injective (fun m ↦ η m w)) := by
  simp [isStrict_def]

end QuotaMarket

end UtilityMarkets

section EmbeddingBridge

variable {M W : Type*}

/-- Convert an injective assignment `f : M ↪ W` into the matching finset `{(m, f m) | m ∈ M}`. -/
def finsetOfEmbedding [Fintype M] (f : M ↪ W) : Finset (M × W) :=
  Finset.univ.map ⟨fun m ↦ (m, f m), fun _ _ h ↦ (Prod.mk.inj h).1⟩

/-- Definitional unfolding of `finsetOfEmbedding`. -/
theorem finsetOfEmbedding_def [Fintype M] (f : M ↪ W) :
    finsetOfEmbedding f = Finset.univ.map ⟨fun m ↦ (m, f m), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
  rfl

/-- Membership in `finsetOfEmbedding f`. -/
@[simp, grind =] theorem mem_finsetOfEmbedding [Fintype M] (f : M ↪ W) (m : M) (w : W) :
    (m, w) ∈ finsetOfEmbedding f ↔ f m = w := by
  rw [finsetOfEmbedding_def, Finset.mem_map]
  constructor
  · rintro ⟨a, _, h⟩
    have h1 : a = m := (Prod.mk.inj h).1
    have h2 : f a = w := (Prod.mk.inj h).2
    exact h1 ▸ h2
  · intro h
    exact ⟨m, Finset.mem_univ m, Prod.ext rfl h⟩

/-- Cardinality of `finsetOfEmbedding f`. -/
@[simp, grind =] theorem card_finsetOfEmbedding [Fintype M] (f : M ↪ W) :
    (finsetOfEmbedding f).card = Fintype.card M := by
  simp [finsetOfEmbedding_def]

/-- `finsetOfEmbedding` is injective on embeddings `M ↪ W`. -/
theorem finsetOfEmbedding_injective [Fintype M] :
    Function.Injective (finsetOfEmbedding (M := M) (W := W)) := by
  intro f g h
  ext m
  have hm : (m, f m) ∈ finsetOfEmbedding g := h ▸ (mem_finsetOfEmbedding f m (f m)).mpr rfl
  exact ((mem_finsetOfEmbedding g m (f m)).mp hm).symm

/-- Proposer partner set of `finsetOfEmbedding f`. -/
@[simp, grind =] theorem partnersM_finsetOfEmbedding [Fintype M] [DecidableEq M] [DecidableEq W]
    (f : M ↪ W) (m : M) :
    partnersM (finsetOfEmbedding f) m = {f m} := by
  ext w
  simp [eq_comm]

/-- Receiver partner set of `finsetOfEmbedding f`. -/
theorem partnersW_finsetOfEmbedding [Fintype M] [DecidableEq M] [DecidableEq W]
    (f : M ↪ W) (w : W) :
    partnersW (finsetOfEmbedding f) w = Finset.univ.filter (fun m ↦ f m = w) := by
  ext m
  simp

/-- Receiver partner set of `finsetOfEmbedding f` at a matched receiver `f m`. -/
@[simp] theorem partnersW_finsetOfEmbedding_apply [Fintype M] [DecidableEq M] [DecidableEq W]
    (f : M ↪ W) (m : M) :
    partnersW (finsetOfEmbedding f) (f m) = {m} := by
  ext m'
  simp [f.injective.eq_iff]

/-- Receiver partner set of `finsetOfEmbedding f` at an unmatched receiver. -/
theorem partnersW_finsetOfEmbedding_of_not_mem_range [Fintype M] [DecidableEq M] [DecidableEq W]
    (f : M ↪ W) {w : W} (hw : w ∉ Set.range f) :
    partnersW (finsetOfEmbedding f) w = ∅ := by
  ext m
  simp only [mem_partnersW, mem_finsetOfEmbedding, Finset.notMem_empty, iff_false]
  intro hfm
  exact hw ⟨m, hfm⟩

namespace QuotaMarket

/-- Every embedding matching `finsetOfEmbedding f` is feasible in any marriage market. -/
theorem isFeasible_finsetOfEmbedding [Fintype M] [DecidableEq M] [DecidableEq W]
    {mkt : QuotaMarket M W} (hmkt : mkt.IsMarriage) (f : M ↪ W) :
    mkt.IsFeasible (finsetOfEmbedding f) := by
  rw [isFeasible_def]
  refine ⟨fun m ↦ ?_, fun w ↦ ?_⟩
  · simp [hmkt.1 m]
  · rw [hmkt.2 w]
    refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
    rw [mem_partnersW, mem_finsetOfEmbedding] at hm₁ hm₂
    exact f.injective (hm₁.trans hm₂.symm)

/-- In an acceptable-complete finite marriage market with `|M| ≤ |W|`, every proposer is matched
to exactly one receiver in any feasible stable matching. -/
theorem card_partnersM_eq_one_of_isStable [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    {mkt : QuotaMarket M W} (hmkt : mkt.IsMarriage) (hacc : mkt.IsAcceptableComplete)
    (hcard : Fintype.card M ≤ Fintype.card W) {μ : Finset (M × W)}
    (hfeas : mkt.IsFeasible μ) (hstab : mkt.IsStable μ) (m : M) :
    (partnersM μ m).card = 1 := by
  have hle : (partnersM μ m).card ≤ 1 := hmkt.1 m ▸ hfeas.1 m
  by_contra hne
  have hzero : (partnersM μ m).card = 0 := by omega
  have hsumM : μ.card < Fintype.card M := by
    rw [← sum_card_partnersM_eq μ]
    calc
      ∑ m' : M, (partnersM μ m').card < ∑ _m' : M, 1 :=
        Finset.sum_lt_sum (fun m' _ ↦ hmkt.1 m' ▸ hfeas.1 m')
          ⟨m, Finset.mem_univ m, by omega⟩
      _ = Fintype.card M := by simp
  have hsumW : ∑ w : W, (partnersW μ w).card < ∑ _w : W, 1 := by
    rw [sum_card_partnersW_eq μ]
    simpa using lt_of_lt_of_le hsumM hcard
  have hexW : ∃ w : W, (partnersW μ w).card < 1 := by
    by_contra hall
    push Not at hall
    have hge : ∑ _w : W, 1 ≤ ∑ w : W, (partnersW μ w).card :=
      Finset.sum_le_sum fun w _ ↦ hall w
    omega
  obtain ⟨w, hwlt⟩ := hexW
  have hnotmem : (m, w) ∉ μ := by
    intro hmw
    have : w ∈ partnersM μ m := (mem_partnersM μ m w).mpr hmw
    have hpos : 0 < (partnersM μ m).card := Finset.card_pos.mpr ⟨w, this⟩
    omega
  have hbp : mkt.IsBlockingPair μ m w := by
    refine ⟨hnotmem, ?_, ?_⟩
    · exact ⟨none, (mkt.mem_filledM_none μ m).mpr (by rw [hmkt.1 m]; omega), hacc.1 m w⟩
    · exact ⟨none, (mkt.mem_filledW_none μ w).mpr (by rw [hmkt.2 w]; omega), hacc.2 w m⟩
  exact hstab.not_isBlockingPair m w hbp

private lemma filledM_finsetOfEmbedding [Fintype M] [DecidableEq M] [DecidableEq W]
    {mkt : QuotaMarket M W} (hmkt : mkt.IsMarriage) (f : M ↪ W) (i : M) :
    mkt.filledM (finsetOfEmbedding f) i = {some (f i)} := by
  simp [filledM_def, hmkt.1 i]

private lemma filledW_finsetOfEmbedding_of_eq [Fintype M] [DecidableEq M] [DecidableEq W]
    {mkt : QuotaMarket M W} (hmkt : mkt.IsMarriage) (f : M ↪ W) {j : M} {w : W} (h : f j = w) :
    mkt.filledW (finsetOfEmbedding f) w = {some j} := by
  subst h
  simp [filledW_def, hmkt.2 (f j)]

private lemma filledW_finsetOfEmbedding_of_not_mem_range [Fintype M] [DecidableEq M] [DecidableEq W]
    {mkt : QuotaMarket M W} (hmkt : mkt.IsMarriage) (f : M ↪ W) {w : W} (hw : w ∉ Set.range f) :
    mkt.filledW (finsetOfEmbedding f) w = {none} := by
  simp [filledW_def, partnersW_finsetOfEmbedding_of_not_mem_range f hw, hmkt.2 w]

/-- Stability characterization for an embedding matching `finsetOfEmbedding f` in an
acceptable-complete marriage market. -/
theorem isStable_finsetOfEmbedding_iff [Fintype M] [DecidableEq M] [DecidableEq W]
    {mkt : QuotaMarket M W} (hmkt : mkt.IsMarriage) (hacc : mkt.IsAcceptableComplete)
    (f : M ↪ W) :
    mkt.IsStable (finsetOfEmbedding f) ↔
      ∀ (i : M) (w : W), w ≠ f i →
        (mkt.prefM i).lt (some (f i)) (some w) →
        ∃ j : M, f j = w ∧ (mkt.prefW w).le (some i) (some j) := by
  constructor
  · intro hstab i w hne hprefM
    by_cases hmem : w ∈ Set.range f
    · obtain ⟨j, hj⟩ := hmem
      refine ⟨j, hj, ?_⟩
      rw [← Preference.not_lt_iff_le]
      intro hprefW
      apply hstab.not_isBlockingPair i w
      refine ⟨?_, ?_, ?_⟩
      · simpa using hne.symm
      · rw [filledM_finsetOfEmbedding hmkt f i, Preference.prefersOverSet_def]
        exact ⟨some (f i), by simp, hprefM⟩
      · rw [filledW_finsetOfEmbedding_of_eq hmkt f hj, Preference.prefersOverSet_def]
        exact ⟨some j, by simp, hprefW⟩
    · exfalso
      apply hstab.not_isBlockingPair i w
      refine ⟨?_, ?_, ?_⟩
      · simpa using hne.symm
      · rw [filledM_finsetOfEmbedding hmkt f i, Preference.prefersOverSet_def]
        exact ⟨some (f i), by simp, hprefM⟩
      · rw [filledW_finsetOfEmbedding_of_not_mem_range hmkt f hmem, Preference.prefersOverSet_def]
        exact ⟨none, by simp, hacc.2 w i⟩
  · intro hcond
    refine ⟨isFeasible_finsetOfEmbedding hmkt f,
      ⟨fun i h ↦ ?_, fun w h ↦ ?_⟩, fun i w hbp ↦ ?_⟩
    · rw [filledM_finsetOfEmbedding hmkt f i, Preference.prefersOverSet_def] at h
      obtain ⟨τ, hτ, hlt⟩ := h
      rw [Multiset.mem_singleton] at hτ
      subst hτ
      exact (mkt.prefM i).lt_asymm (hacc.1 i (f i)) hlt
    · by_cases hmem : w ∈ Set.range f
      · obtain ⟨j, hj⟩ := hmem
        rw [filledW_finsetOfEmbedding_of_eq hmkt f hj, Preference.prefersOverSet_def] at h
        obtain ⟨τ, hτ, hlt⟩ := h
        rw [Multiset.mem_singleton] at hτ
        subst hτ
        exact (mkt.prefW w).lt_asymm (hacc.2 w j) hlt
      · rw [filledW_finsetOfEmbedding_of_not_mem_range hmkt f hmem,
          Preference.prefersOverSet_def] at h
        obtain ⟨τ, hτ, hlt⟩ := h
        rw [Multiset.mem_singleton] at hτ
        subst hτ
        exact (mkt.prefW w).lt_irrefl none hlt
    · obtain ⟨hnotmem, hM, hW⟩ := hbp
      have hne : w ≠ f i := fun h ↦ hnotmem ((mem_finsetOfEmbedding f i w).mpr h.symm)
      rw [filledM_finsetOfEmbedding hmkt f i, Preference.prefersOverSet_def] at hM
      obtain ⟨τ, hτ, hltM⟩ := hM
      rw [Multiset.mem_singleton] at hτ
      subst hτ
      obtain ⟨j, hj, hleW⟩ := hcond i w hne hltM
      rw [filledW_finsetOfEmbedding_of_eq hmkt f hj, Preference.prefersOverSet_def] at hW
      obtain ⟨σ, hσ, hltW⟩ := hW
      rw [Multiset.mem_singleton] at hσ
      subst hσ
      exact ((Preference.not_lt_iff_le _ _ _).mpr hleW) hltW

/-- Every feasible stable matching in an acceptable-complete finite marriage market with
`|M| ≤ |W|` is represented by a unique embedding `f : M ↪ W`. -/
theorem exists_embedding_of_isStable [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    {mkt : QuotaMarket M W} (hmkt : mkt.IsMarriage) (hacc : mkt.IsAcceptableComplete)
    (hcard : Fintype.card M ≤ Fintype.card W) {μ : Finset (M × W)}
    (hfeas : mkt.IsFeasible μ) (hstab : mkt.IsStable μ) :
    ∃! f : M ↪ W, μ = finsetOfEmbedding f := by
  classical
  have hne : ∀ m : M, (partnersM μ m).Nonempty := fun m ↦
    Finset.card_pos.mp
      (by rw [card_partnersM_eq_one_of_isStable hmkt hacc hcard hfeas hstab m]; omega)
  let g : M → W := fun m ↦ (hne m).choose
  have hgmem : ∀ m : M, (m, g m) ∈ μ := fun m ↦
    (mem_partnersM μ m (g m)).mp (hne m).choose_spec
  have hginj : Function.Injective g := by
    intro m₁ m₂ heq
    have hm₁ : m₁ ∈ partnersW μ (g m₁) := (mem_partnersW μ (g m₁) m₁).mpr (hgmem m₁)
    have hm₂ : m₂ ∈ partnersW μ (g m₁) := (mem_partnersW μ (g m₁) m₂).mpr (heq ▸ hgmem m₂)
    exact Finset.card_le_one.mp (hmkt.2 (g m₁) ▸ hfeas.2 (g m₁)) m₁ hm₁ m₂ hm₂
  let f : M ↪ W := ⟨g, hginj⟩
  have hμ : μ = finsetOfEmbedding f := by
    ext ⟨m, w⟩
    simp only [mem_finsetOfEmbedding]
    constructor
    · intro hmw
      have hw : w ∈ partnersM μ m := (mem_partnersM μ m w).mpr hmw
      have hfm : f m ∈ partnersM μ m := (mem_partnersM μ m (f m)).mpr (hgmem m)
      exact Finset.card_le_one.mp (hmkt.1 m ▸ hfeas.1 m) (f m) hfm w hw
    · intro hfm
      exact hfm ▸ hgmem m
  exact ⟨f, hμ, fun f' hf' ↦ finsetOfEmbedding_injective (hf'.symm.trans hμ)⟩

end QuotaMarket

end EmbeddingBridge

section UniqueStability

variable {M W : Type*}

/-- The finset of receivers left unmatched by an embedding `f : M ↪ W`. -/
def unmatchedArms [Fintype M] [Fintype W] [DecidableEq W] (f : M ↪ W) : Finset W :=
  Finset.univ \ Finset.univ.image f

/-- Definitional unfolding of `unmatchedArms`. -/
theorem unmatchedArms_def [Fintype M] [Fintype W] [DecidableEq W] (f : M ↪ W) :
    unmatchedArms f = Finset.univ \ Finset.univ.image f := by
  rfl

/-- Membership in `unmatchedArms f`. -/
@[simp, grind =] theorem mem_unmatchedArms [Fintype M] [Fintype W] [DecidableEq W]
    (f : M ↪ W) (w : W) :
    w ∈ unmatchedArms f ↔ ∀ m : M, f m ≠ w := by
  simp [unmatchedArms_def]

/-- Characterization of `unmatchedArms f` via `Set.range f`. -/
theorem mem_unmatchedArms_iff_not_mem_range [Fintype M] [Fintype W] [DecidableEq W]
    (f : M ↪ W) (w : W) :
    w ∈ unmatchedArms f ↔ w ∉ Set.range f := by
  simp [Set.mem_range]

/-- Cardinality of `unmatchedArms f`. -/
@[simp] theorem card_unmatchedArms [Fintype M] [Fintype W] [DecidableEq W] (f : M ↪ W) :
    (unmatchedArms f).card = Fintype.card W - Fintype.card M := by
  rw [unmatchedArms_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_image_of_injective _ f.injective, Finset.card_univ]

namespace QuotaMarket

/-- A quota market has a unique stable matching if there exists a unique feasible stable
matching. -/
def HasUniqueStableMatching (mkt : QuotaMarket M W) [DecidableEq M] [DecidableEq W] : Prop :=
  ∃! μ : Finset (M × W), mkt.IsFeasible μ ∧ mkt.IsStable μ

/-- Definitional unfolding of `QuotaMarket.HasUniqueStableMatching`. -/
theorem hasUniqueStableMatching_def (mkt : QuotaMarket M W) [DecidableEq M] [DecidableEq W] :
    mkt.HasUniqueStableMatching ↔ ∃! μ : Finset (M × W), mkt.IsFeasible μ ∧ mkt.IsStable μ :=
  Iff.rfl

/-- Equivalent existence-and-uniqueness formulation of `QuotaMarket.HasUniqueStableMatching`. -/
theorem hasUniqueStableMatching_iff_forall_eq (mkt : QuotaMarket M W)
    [DecidableEq M] [DecidableEq W] :
    mkt.HasUniqueStableMatching ↔
      (∃ μ, mkt.IsFeasible μ ∧ mkt.IsStable μ) ∧
        ∀ μ₁ μ₂, mkt.IsFeasible μ₁ → mkt.IsStable μ₁ →
          mkt.IsFeasible μ₂ → mkt.IsStable μ₂ → μ₁ = μ₂ := by
  rw [hasUniqueStableMatching_def]
  constructor
  · rintro ⟨μ, hμ, huniq⟩
    exact ⟨⟨μ, hμ⟩, fun μ₁ μ₂ hf₁ hs₁ hf₂ hs₂ ↦
      (huniq μ₁ ⟨hf₁, hs₁⟩).trans (huniq μ₂ ⟨hf₂, hs₂⟩).symm⟩
  · rintro ⟨⟨μ, hμ⟩, hall⟩
    exact ⟨μ, hμ, fun μ' hμ' ↦ hall μ' μ hμ'.1 hμ'.2 hμ.1 hμ.2⟩

/-- Uniqueness of the stable matching is invariant under swapping sides. -/
@[simp] theorem hasUniqueStableMatching_swap_iff (mkt : QuotaMarket M W)
    [DecidableEq M] [DecidableEq W] :
    mkt.swap.HasUniqueStableMatching ↔ mkt.HasUniqueStableMatching := by
  rw [hasUniqueStableMatching_def, hasUniqueStableMatching_def]
  constructor
  · rintro ⟨ν, ⟨hfeas, hstab⟩, huniq⟩
    refine ⟨ν.image Prod.swap, ?_, ?_⟩
    · dsimp only
      rw [← mkt.isFeasible_swap_iff, ← mkt.isStable_swap_iff]
      simpa [Finset.image_image] using And.intro hfeas hstab
    · intro μ ⟨hfeasμ, hstabμ⟩
      have hμ' : μ.image Prod.swap = ν :=
        huniq (μ.image Prod.swap)
          ⟨(mkt.isFeasible_swap_iff μ).mpr hfeasμ, (mkt.isStable_swap_iff μ).mpr hstabμ⟩
      calc
        μ = (μ.image Prod.swap).image Prod.swap := by simp [Finset.image_image]
        _ = ν.image Prod.swap := by rw [hμ']
  · rintro ⟨μ, ⟨hfeas, hstab⟩, huniq⟩
    refine ⟨μ.image Prod.swap, ⟨(mkt.isFeasible_swap_iff μ).mpr hfeas,
      (mkt.isStable_swap_iff μ).mpr hstab⟩, ?_⟩
    intro ν ⟨hfeasν, hstabν⟩
    have hν' : ν.image Prod.swap = μ := by
      refine huniq (ν.image Prod.swap) ⟨?_, ?_⟩
      · rw [← mkt.isFeasible_swap_iff]
        simpa [Finset.image_image] using hfeasν
      · rw [← mkt.isStable_swap_iff]
        simpa [Finset.image_image] using hstabν
    calc
      ν = (ν.image Prod.swap).image Prod.swap := by simp [Finset.image_image]
      _ = μ.image Prod.swap := by rw [hν']

/-- A finite strict quota market has a unique stable matching if and only if the
proposer-proposing and receiver-proposing Gale–Shapley matchings coincide. -/
theorem hasUniqueStableMatching_iff_galeShapley_eq {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W] (hstrict : mkt.IsStrict) :
    mkt.HasUniqueStableMatching ↔ galeShapley mkt = polyGSWomanProposing mkt := by
  constructor
  · rintro ⟨μ, _, huniq⟩
    have h1 := huniq (galeShapley mkt) ⟨galeShapley_isFeasible mkt, galeShapley_isStable mkt⟩
    have h2 := huniq (polyGSWomanProposing mkt)
      ⟨polyGSWomanProposing_isFeasible mkt, polyGSWomanProposing_isStable mkt⟩
    exact h1.trans h2.symm
  · intro heq
    refine ⟨galeShapley mkt, ⟨galeShapley_isFeasible mkt, galeShapley_isStable mkt⟩, ?_⟩
    intro μ ⟨hfeas, hstab⟩
    have hdom1 : mkt.ManDominates (galeShapley mkt) μ :=
      galeShapley_manOptimal hstrict hfeas hstab
    have hdom2 : mkt.ManDominates μ (galeShapley mkt) := by
      rw [heq]
      exact manPessimal_polyGSWomanProposing hstrict hfeas hstab
    exact ManDominates.antisymm hstrict hfeas (galeShapley_isFeasible mkt) hdom2 hdom1

/-- When a finite quota market has a unique stable matching, a matching is feasible and stable
if and only if it equals `galeShapley mkt`. -/
theorem isStable_iff_eq_galeShapley {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (huniq : mkt.HasUniqueStableMatching) (μ : Finset (M × W)) :
    (mkt.IsFeasible μ ∧ mkt.IsStable μ) ↔ μ = galeShapley mkt := by
  constructor
  · intro hμ
    obtain ⟨ν, _, h⟩ := huniq
    exact (h μ hμ).trans (h (galeShapley mkt)
      ⟨galeShapley_isFeasible mkt, galeShapley_isStable mkt⟩).symm
  · rintro rfl
    exact ⟨galeShapley_isFeasible mkt, galeShapley_isStable mkt⟩

/-- Rural Hospitals invariance for embeddings: in a finite strict marriage market, every stable
embedding leaves the exact same finset of receivers unmatched. -/
theorem unmatchedArms_eq_of_isStable [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    {mkt : QuotaMarket M W} (hmkt : mkt.IsMarriage) (hstrict : mkt.IsStrict)
    {f₁ f₂ : M ↪ W} (h₁ : mkt.IsStable (finsetOfEmbedding f₁))
    (h₂ : mkt.IsStable (finsetOfEmbedding f₂)) :
    unmatchedArms f₁ = unmatchedArms f₂ := by
  have hmem_iff : ∀ (f : M ↪ W) (w : W),
      w ∈ unmatchedArms f ↔ (partnersW (finsetOfEmbedding f) w).card = 0 := by
    intro f w
    rw [mem_unmatchedArms, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    simp
  ext w
  rw [hmem_iff f₁ w, hmem_iff f₂ w]
  have hc1 := card_partnersW_eq_of_isStable_of_isStrict hstrict
    (isFeasible_finsetOfEmbedding hmkt f₁) h₁ w
  have hc2 := card_partnersW_eq_of_isStable_of_isStrict hstrict
    (isFeasible_finsetOfEmbedding hmkt f₂) h₂ w
  rw [hc1, hc2]

end QuotaMarket

end UniqueStability

section ProbableBlockingAndPartition

variable {M W : Type*}

/-- The finset of receivers matched under `f` to some proposer `j ≠ i` that strictly prefer `i`
to their assigned partner `j`. -/
noncomputable def armPreferringSet [Fintype M] [DecidableEq W]
    (mkt : QuotaMarket M W) (f : M ↪ W) (i : M) : Finset W := by
  classical
  exact (Finset.univ.filter (fun j : M ↦
    j ≠ i ∧ (mkt.prefW (f j)).lt (some j) (some i))).image f

/-- Definitional unfolding of `armPreferringSet`. -/
theorem armPreferringSet_def [Fintype M] [DecidableEq W]
    (mkt : QuotaMarket M W) (f : M ↪ W) (i : M) :
    armPreferringSet mkt f i =
      (by
        classical
        exact (Finset.univ.filter (fun j : M ↦
          j ≠ i ∧ (mkt.prefW (f j)).lt (some j) (some i))).image f) := by
  rfl

/-- Membership in `armPreferringSet mkt f i`. -/
@[simp, grind =] theorem mem_armPreferringSet [Fintype M] [DecidableEq W]
    (mkt : QuotaMarket M W) (f : M ↪ W) (i : M) (w : W) :
    w ∈ armPreferringSet mkt f i ↔
      ∃ j : M, j ≠ i ∧ f j = w ∧ (mkt.prefW w).lt (some j) (some i) := by
  classical
  simp only [armPreferringSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, ⟨hne, hlt⟩, rfl⟩
    exact ⟨j, hne, rfl, hlt⟩
  · rintro ⟨j, hne, rfl, hlt⟩
    exact ⟨j, ⟨hne, hlt⟩, rfl⟩

/-- Membership of a matched receiver `f j` in `armPreferringSet mkt f i`. -/
theorem mem_armPreferringSet_apply [Fintype M] [DecidableEq W]
    (mkt : QuotaMarket M W) (f : M ↪ W) (i j : M) :
    f j ∈ armPreferringSet mkt f i ↔ j ≠ i ∧ (mkt.prefW (f j)).lt (some j) (some i) := by
  rw [mem_armPreferringSet]
  constructor
  · rintro ⟨j', hne, hfj, hlt⟩
    have hj : j' = j := f.injective hfj
    subst hj
    exact ⟨hne, hlt⟩
  · rintro ⟨hne, hlt⟩
    exact ⟨j, hne, rfl, hlt⟩

/-- `armPreferringSet mkt f i` and `unmatchedArms f` are disjoint. -/
theorem disjoint_armPreferringSet_unmatchedArms [Fintype M] [Fintype W] [DecidableEq W]
    (mkt : QuotaMarket M W) (f : M ↪ W) (i : M) :
    Disjoint (armPreferringSet mkt f i) (unmatchedArms f) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  obtain ⟨j, _, hj, _⟩ := (mem_armPreferringSet mkt f i w).mp hw1
  exact (mem_unmatchedArms f w).mp hw2 j hj

/-- The finset of probable blocking receivers for proposer `i` under `f`: receivers matched to
another proposer that strictly prefer `i`, together with all unmatched receivers. -/
noncomputable def probableBlockingArms [Fintype M] [Fintype W] [DecidableEq W]
    (mkt : QuotaMarket M W) (f : M ↪ W) (i : M) : Finset W :=
  armPreferringSet mkt f i ∪ unmatchedArms f

/-- Definitional unfolding of `probableBlockingArms`. -/
theorem probableBlockingArms_def [Fintype M] [Fintype W] [DecidableEq W]
    (mkt : QuotaMarket M W) (f : M ↪ W) (i : M) :
    probableBlockingArms mkt f i = armPreferringSet mkt f i ∪ unmatchedArms f := by
  rfl

/-- Membership in `probableBlockingArms mkt f i`. -/
@[simp, grind =] theorem mem_probableBlockingArms [Fintype M] [Fintype W] [DecidableEq W]
    (mkt : QuotaMarket M W) (f : M ↪ W) (i : M) (w : W) :
    w ∈ probableBlockingArms mkt f i ↔
      (∃ j : M, j ≠ i ∧ f j = w ∧ (mkt.prefW w).lt (some j) (some i)) ∨
        (∀ m : M, f m ≠ w) := by
  simp [probableBlockingArms_def]

/-- In a strict acceptable-complete marriage market with stable embedding `f`, proposer `i`
strictly prefers her assigned partner `f i` to every receiver in `probableBlockingArms mkt f i`. -/
theorem QuotaMarket.prefM_lt_of_mem_probableBlockingArms [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W] {mkt : QuotaMarket M W} (hmkt : mkt.IsMarriage)
    (hstrict : mkt.IsStrict) (hacc : mkt.IsAcceptableComplete) {f : M ↪ W}
    (hstab : mkt.IsStable (finsetOfEmbedding f)) {i : M} {w : W}
    (hw : w ∈ probableBlockingArms mkt f i) :
    (mkt.prefM i).lt (some w) (some (f i)) := by
  have hne : w ≠ f i := by
    rcases (mem_probableBlockingArms mkt f i w).mp hw with ⟨j, hji, rfl, _⟩ | hunm
    · exact fun h ↦ hji (f.injective h)
    · exact fun h ↦ hunm i h.symm
  have hnotlt : ¬ (mkt.prefM i).lt (some (f i)) (some w) := by
    intro hlt
    obtain ⟨j, hj, hle⟩ := (isStable_finsetOfEmbedding_iff hmkt hacc f).mp hstab i w hne hlt
    rcases (mem_probableBlockingArms mkt f i w).mp hw with ⟨j', _, hj', hltW⟩ | hunm
    · have hjj' : j' = j := f.injective (hj'.trans hj.symm)
      subst hjj'
      exact ((Preference.not_lt_iff_le _ _ _).mpr hle) hltW
    · exact hunm j hj
  have hle : (mkt.prefM i).le (some w) (some (f i)) :=
    (Preference.not_lt_iff_le _ _ _).mp hnotlt
  exact (hstrict.1 i).lt_iff_le_and_ne.mpr ⟨hle, by simpa using hne⟩

/-- Off-diagonal matched pairs `(i, f j)` (`j ≠ i`) where proposer `i` strictly prefers `f i` to
`f j` while receiver `f j` strictly prefers `i` to `j`. -/
noncomputable def twoSidedB1Set [Fintype M] [DecidableEq M] [DecidableEq W]
    (mkt : QuotaMarket M W) (f : M ↪ W) : Finset (M × W) := by
  classical
  exact ((Finset.univ : Finset (M × M)).filter (fun p ↦
    p.1 ≠ p.2 ∧ (mkt.prefM p.1).lt (some (f p.2)) (some (f p.1)) ∧
      (mkt.prefW (f p.2)).lt (some p.2) (some p.1))).image (fun p ↦ (p.1, f p.2))

/-- Off-diagonal matched pairs `(i, f j)` (`j ≠ i`) where proposer `i` strictly prefers `f j` to
`f i` while receiver `f j` strictly prefers `j` to `i`. -/
noncomputable def twoSidedB2Set [Fintype M] [DecidableEq M] [DecidableEq W]
    (mkt : QuotaMarket M W) (f : M ↪ W) : Finset (M × W) := by
  classical
  exact ((Finset.univ : Finset (M × M)).filter (fun p ↦
    p.1 ≠ p.2 ∧ (mkt.prefM p.1).lt (some (f p.1)) (some (f p.2)) ∧
      (mkt.prefW (f p.2)).lt (some p.1) (some p.2))).image (fun p ↦ (p.1, f p.2))

/-- Off-diagonal matched pairs `(i, f j)` (`j ≠ i`) where both `i` and `f j` strictly prefer their
assigned partners `f i` and `j` over each other. -/
noncomputable def twoSidedB3Set [Fintype M] [DecidableEq M] [DecidableEq W]
    (mkt : QuotaMarket M W) (f : M ↪ W) : Finset (M × W) := by
  classical
  exact ((Finset.univ : Finset (M × M)).filter (fun p ↦
    p.1 ≠ p.2 ∧ (mkt.prefM p.1).lt (some (f p.2)) (some (f p.1)) ∧
      (mkt.prefW (f p.2)).lt (some p.1) (some p.2))).image (fun p ↦ (p.1, f p.2))

/-- Definitional unfolding of `twoSidedB1Set`. -/
theorem twoSidedB1Set_def [Fintype M] [DecidableEq M] [DecidableEq W]
    (mkt : QuotaMarket M W) (f : M ↪ W) :
    twoSidedB1Set mkt f =
      (by
        classical
        exact ((Finset.univ : Finset (M × M)).filter (fun p ↦
          p.1 ≠ p.2 ∧ (mkt.prefM p.1).lt (some (f p.2)) (some (f p.1)) ∧
            (mkt.prefW (f p.2)).lt (some p.2) (some p.1))).image (fun p ↦ (p.1, f p.2))) := by
  rfl

/-- Definitional unfolding of `twoSidedB2Set`. -/
theorem twoSidedB2Set_def [Fintype M] [DecidableEq M] [DecidableEq W]
    (mkt : QuotaMarket M W) (f : M ↪ W) :
    twoSidedB2Set mkt f =
      (by
        classical
        exact ((Finset.univ : Finset (M × M)).filter (fun p ↦
          p.1 ≠ p.2 ∧ (mkt.prefM p.1).lt (some (f p.1)) (some (f p.2)) ∧
            (mkt.prefW (f p.2)).lt (some p.1) (some p.2))).image (fun p ↦ (p.1, f p.2))) := by
  rfl

/-- Definitional unfolding of `twoSidedB3Set`. -/
theorem twoSidedB3Set_def [Fintype M] [DecidableEq M] [DecidableEq W]
    (mkt : QuotaMarket M W) (f : M ↪ W) :
    twoSidedB3Set mkt f =
      (by
        classical
        exact ((Finset.univ : Finset (M × M)).filter (fun p ↦
          p.1 ≠ p.2 ∧ (mkt.prefM p.1).lt (some (f p.2)) (some (f p.1)) ∧
            (mkt.prefW (f p.2)).lt (some p.1) (some p.2))).image (fun p ↦ (p.1, f p.2))) := by
  rfl

/-- Membership in `twoSidedB1Set mkt f`. -/
@[simp, grind =] theorem mem_twoSidedB1Set [Fintype M] [DecidableEq M] [DecidableEq W]
    (mkt : QuotaMarket M W) (f : M ↪ W) (i : M) (w : W) :
    (i, w) ∈ twoSidedB1Set mkt f ↔
      ∃ j : M, i ≠ j ∧ f j = w ∧
        (mkt.prefM i).lt (some w) (some (f i)) ∧ (mkt.prefW w).lt (some j) (some i) := by
  classical
  simp only [twoSidedB1Set, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨i', j⟩, ⟨hne, hM, hW⟩, rfl, rfl⟩
    exact ⟨j, hne, rfl, hM, hW⟩
  · rintro ⟨j, hne, rfl, hM, hW⟩
    exact ⟨(i, j), ⟨hne, hM, hW⟩, rfl, rfl⟩

/-- Membership in `twoSidedB2Set mkt f`. -/
@[simp, grind =] theorem mem_twoSidedB2Set [Fintype M] [DecidableEq M] [DecidableEq W]
    (mkt : QuotaMarket M W) (f : M ↪ W) (i : M) (w : W) :
    (i, w) ∈ twoSidedB2Set mkt f ↔
      ∃ j : M, i ≠ j ∧ f j = w ∧
        (mkt.prefM i).lt (some (f i)) (some w) ∧ (mkt.prefW w).lt (some i) (some j) := by
  classical
  simp only [twoSidedB2Set, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨i', j⟩, ⟨hne, hM, hW⟩, rfl, rfl⟩
    exact ⟨j, hne, rfl, hM, hW⟩
  · rintro ⟨j, hne, rfl, hM, hW⟩
    exact ⟨(i, j), ⟨hne, hM, hW⟩, rfl, rfl⟩

/-- Membership in `twoSidedB3Set mkt f`. -/
@[simp, grind =] theorem mem_twoSidedB3Set [Fintype M] [DecidableEq M] [DecidableEq W]
    (mkt : QuotaMarket M W) (f : M ↪ W) (i : M) (w : W) :
    (i, w) ∈ twoSidedB3Set mkt f ↔
      ∃ j : M, i ≠ j ∧ f j = w ∧
        (mkt.prefM i).lt (some w) (some (f i)) ∧ (mkt.prefW w).lt (some i) (some j) := by
  classical
  simp only [twoSidedB3Set, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨i', j⟩, ⟨hne, hM, hW⟩, rfl, rfl⟩
    exact ⟨j, hne, rfl, hM, hW⟩
  · rintro ⟨j, hne, rfl, hM, hW⟩
    exact ⟨(i, j), ⟨hne, hM, hW⟩, rfl, rfl⟩

/-- `twoSidedB1Set` and `twoSidedB2Set` are disjoint. -/
theorem disjoint_twoSidedB1Set_twoSidedB2Set [Fintype M] [DecidableEq M] [DecidableEq W]
    (mkt : QuotaMarket M W) (f : M ↪ W) :
    Disjoint (twoSidedB1Set mkt f) (twoSidedB2Set mkt f) := by
  rw [Finset.disjoint_left]
  rintro ⟨i, w⟩ h1 h2
  obtain ⟨_, _, _, hM1, _⟩ := (mem_twoSidedB1Set mkt f i w).mp h1
  obtain ⟨_, _, _, hM2, _⟩ := (mem_twoSidedB2Set mkt f i w).mp h2
  exact (mkt.prefM i).lt_asymm hM1 hM2

/-- `twoSidedB1Set` and `twoSidedB3Set` are disjoint. -/
theorem disjoint_twoSidedB1Set_twoSidedB3Set [Fintype M] [DecidableEq M] [DecidableEq W]
    (mkt : QuotaMarket M W) (f : M ↪ W) :
    Disjoint (twoSidedB1Set mkt f) (twoSidedB3Set mkt f) := by
  rw [Finset.disjoint_left]
  rintro ⟨i, w⟩ h1 h3
  obtain ⟨j₁, _, hj₁, _, hW1⟩ := (mem_twoSidedB1Set mkt f i w).mp h1
  obtain ⟨j₃, _, hj₃, _, hW3⟩ := (mem_twoSidedB3Set mkt f i w).mp h3
  have hjj : j₁ = j₃ := f.injective (hj₁.trans hj₃.symm)
  subst hjj
  exact (mkt.prefW w).lt_asymm hW1 hW3

/-- `twoSidedB2Set` and `twoSidedB3Set` are disjoint. -/
theorem disjoint_twoSidedB2Set_twoSidedB3Set [Fintype M] [DecidableEq M] [DecidableEq W]
    (mkt : QuotaMarket M W) (f : M ↪ W) :
    Disjoint (twoSidedB2Set mkt f) (twoSidedB3Set mkt f) := by
  rw [Finset.disjoint_left]
  rintro ⟨i, w⟩ h2 h3
  obtain ⟨_, _, _, hM2, _⟩ := (mem_twoSidedB2Set mkt f i w).mp h2
  obtain ⟨_, _, _, hM3, _⟩ := (mem_twoSidedB3Set mkt f i w).mp h3
  exact (mkt.prefM i).lt_asymm hM2 hM3

/-- Under strict acceptable-complete stability of `f`, the three sets `twoSidedB1Set`,
`twoSidedB2Set`, and `twoSidedB3Set` are pairwise disjoint and cover every off-diagonal matched
pair `(i, f j)` (`i ≠ j`). -/
theorem QuotaMarket.twoSided_partition_of_isStable [Fintype M] [DecidableEq M] [DecidableEq W]
    {mkt : QuotaMarket M W} (hmkt : mkt.IsMarriage) (hstrict : mkt.IsStrict)
    (hacc : mkt.IsAcceptableComplete) {f : M ↪ W}
    (hstab : mkt.IsStable (finsetOfEmbedding f)) :
    Disjoint (twoSidedB1Set mkt f) (twoSidedB2Set mkt f) ∧
    Disjoint (twoSidedB1Set mkt f) (twoSidedB3Set mkt f) ∧
    Disjoint (twoSidedB2Set mkt f) (twoSidedB3Set mkt f) ∧
    ∀ (i j : M), i ≠ j →
      (i, f j) ∈ twoSidedB1Set mkt f ∨
      (i, f j) ∈ twoSidedB2Set mkt f ∨
      (i, f j) ∈ twoSidedB3Set mkt f := by
  refine ⟨disjoint_twoSidedB1Set_twoSidedB2Set mkt f,
    disjoint_twoSidedB1Set_twoSidedB3Set mkt f,
    disjoint_twoSidedB2Set_twoSidedB3Set mkt f, fun i j hij ↦ ?_⟩
  have hfj : f j ≠ f i := fun h ↦ hij (f.injective h).symm
  have hM : (mkt.prefM i).lt (some (f j)) (some (f i)) ∨
      (mkt.prefM i).lt (some (f i)) (some (f j)) := by
    rcases (mkt.prefM i).total (some (f j)) (some (f i)) with h | h
    · exact Or.inl ((hstrict.1 i).lt_iff_le_and_ne.mpr ⟨h, by simpa using hfj⟩)
    · exact Or.inr ((hstrict.1 i).lt_iff_le_and_ne.mpr ⟨h, by simpa using hfj.symm⟩)
  have hW : (mkt.prefW (f j)).lt (some j) (some i) ∨
      (mkt.prefW (f j)).lt (some i) (some j) := by
    rcases (mkt.prefW (f j)).total (some j) (some i) with h | h
    · exact Or.inl ((hstrict.2 (f j)).lt_iff_le_and_ne.mpr ⟨h, by simpa using hij.symm⟩)
    · exact Or.inr ((hstrict.2 (f j)).lt_iff_le_and_ne.mpr ⟨h, by simpa using hij⟩)
  rcases hM with hM1 | hM2 <;> rcases hW with hW1 | hW2
  · exact Or.inl ((mem_twoSidedB1Set mkt f i (f j)).mpr ⟨j, hij, rfl, hM1, hW1⟩)
  · exact Or.inr (Or.inr ((mem_twoSidedB3Set mkt f i (f j)).mpr ⟨j, hij, rfl, hM1, hW2⟩))
  · exfalso
    obtain ⟨j', hj', hle⟩ :=
      (isStable_finsetOfEmbedding_iff hmkt hacc f).mp hstab i (f j) hfj hM2
    have hjj : j' = j := f.injective hj'
    subst hjj
    exact ((Preference.not_lt_iff_le _ _ _).mpr hle) hW1
  · exact Or.inr (Or.inl ((mem_twoSidedB2Set mkt f i (f j)).mpr ⟨j, hij, rfl, hM2, hW2⟩))

end ProbableBlockingAndPartition

section SufficientConditions

namespace QuotaMarket

variable {M W : Type*}

/-- All proposers share the exact same preference relation over receivers. -/
def IsSerialDictatorshipM (mkt : QuotaMarket M W) : Prop :=
  ∀ m₁ m₂ : M, mkt.prefM m₁ = mkt.prefM m₂

/-- Definitional unfolding of `QuotaMarket.IsSerialDictatorshipM`. -/
theorem isSerialDictatorshipM_def (mkt : QuotaMarket M W) :
    mkt.IsSerialDictatorshipM ↔ ∀ m₁ m₂ : M, mkt.prefM m₁ = mkt.prefM m₂ :=
  Iff.rfl

/-- All receivers share the exact same preference relation over proposers. -/
def IsSerialDictatorshipW (mkt : QuotaMarket M W) : Prop :=
  ∀ w₁ w₂ : W, mkt.prefW w₁ = mkt.prefW w₂

/-- Definitional unfolding of `QuotaMarket.IsSerialDictatorshipW`. -/
theorem isSerialDictatorshipW_def (mkt : QuotaMarket M W) :
    mkt.IsSerialDictatorshipW ↔ ∀ w₁ w₂ : W, mkt.prefW w₁ = mkt.prefW w₂ :=
  Iff.rfl

/-- Swapping sides interchanges `IsSerialDictatorshipM` and `IsSerialDictatorshipW`. -/
@[simp] theorem isSerialDictatorshipM_swap_iff (mkt : QuotaMarket M W) :
    mkt.swap.IsSerialDictatorshipM ↔ mkt.IsSerialDictatorshipW := by
  simp [isSerialDictatorshipM_def, isSerialDictatorshipW_def]

/-- Swapping sides interchanges `IsSerialDictatorshipW` and `IsSerialDictatorshipM`. -/
@[simp] theorem isSerialDictatorshipW_swap_iff (mkt : QuotaMarket M W) :
    mkt.swap.IsSerialDictatorshipW ↔ mkt.IsSerialDictatorshipM := by
  simp [isSerialDictatorshipM_def, isSerialDictatorshipW_def]

/-- The sequential-preference condition (also known as the nested-dominance / Ee–Clark
condition): there exist enumerations `eM : Fin |M| ≃ M` and `eW : Fin |W| ≃ W` with `|M| ≤ |W|`
such that each `eM i` strictly prefers `eW i` over every later receiver `eW j` (`j > i`), and
each `eW i` strictly prefers `eM i` over every later proposer `eM j` (`j > i`). -/
def HasSequentialPreference (mkt : QuotaMarket M W) [Fintype M] [Fintype W] : Prop :=
  ∃ (hcard : Fintype.card M ≤ Fintype.card W)
    (eM : Fin (Fintype.card M) ≃ M) (eW : Fin (Fintype.card W) ≃ W),
    (∀ (i : Fin (Fintype.card M)) (j : Fin (Fintype.card W)), i.val < j.val →
      (mkt.prefM (eM i)).lt (some (eW j)) (some (eW ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩))) ∧
    (∀ (i j : Fin (Fintype.card M)), i.val < j.val →
      (mkt.prefW (eW ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩)).lt (some (eM j)) (some (eM i)))

/-- Definitional unfolding of `QuotaMarket.HasSequentialPreference`. -/
theorem hasSequentialPreference_def (mkt : QuotaMarket M W) [Fintype M] [Fintype W] :
    mkt.HasSequentialPreference ↔
      ∃ (hcard : Fintype.card M ≤ Fintype.card W)
        (eM : Fin (Fintype.card M) ≃ M) (eW : Fin (Fintype.card W) ≃ W),
        (∀ (i : Fin (Fintype.card M)) (j : Fin (Fintype.card W)), i.val < j.val →
          (mkt.prefM (eM i)).lt (some (eW j))
            (some (eW ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩))) ∧
        (∀ (i j : Fin (Fintype.card M)), i.val < j.val →
          (mkt.prefW (eW ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩)).lt
            (some (eM j)) (some (eM i))) :=
  Iff.rfl

private lemma mem_of_hasSequentialPreference [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W] {mkt : QuotaMarket M W}
    (hmkt : mkt.IsMarriage) (hacc : mkt.IsAcceptableComplete)
    (hcard : Fintype.card M ≤ Fintype.card W)
    (eM : Fin (Fintype.card M) ≃ M) (eW : Fin (Fintype.card W) ≃ W)
    (hprefM : ∀ (i : Fin (Fintype.card M)) (j : Fin (Fintype.card W)), i.val < j.val →
      (mkt.prefM (eM i)).lt (some (eW j)) (some (eW ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩)))
    (hprefW : ∀ (i j : Fin (Fintype.card M)), i.val < j.val →
      (mkt.prefW (eW ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩)).lt (some (eM j)) (some (eM i)))
    {μ : Finset (M × W)} (hfeas : mkt.IsFeasible μ) (hstab : mkt.IsStable μ) :
    ∀ k : ℕ, (hk : k < Fintype.card M) →
      (eM ⟨k, hk⟩, eW ⟨k, lt_of_lt_of_le hk hcard⟩) ∈ μ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    let i : Fin (Fintype.card M) := ⟨k, hk⟩
    let wi : W := eW ⟨k, lt_of_lt_of_le hk hcard⟩
    by_contra hnotmem
    have hM : (mkt.prefM (eM i)).PrefersOverSet (some wi) (mkt.filledM μ (eM i)) := by
      by_cases hemp : (partnersM μ (eM i)).card = 0
      · exact ⟨none, (mkt.mem_filledM_none μ (eM i)).mpr (by rw [hmkt.1 (eM i)]; omega),
          hacc.1 (eM i) wi⟩
      · obtain ⟨w', hw'⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hemp)
        have hmw' : (eM i, w') ∈ μ := (mem_partnersM μ (eM i) w').mp hw'
        let j : Fin (Fintype.card W) := eW.symm w'
        have hw'eq : eW j = w' := eW.apply_symm_apply w'
        have hij : k < j.val := by
          rcases lt_trichotomy j.val k with hlt | heq | hgt
          · exfalso
            have ht : (eM ⟨j.val, lt_trans hlt hk⟩,
                eW ⟨j.val, lt_of_lt_of_le (lt_trans hlt hk) hcard⟩) ∈ μ :=
              ih j.val hlt (lt_trans hlt hk)
            have hweq : eW ⟨j.val, lt_of_lt_of_le (lt_trans hlt hk) hcard⟩ = w' := by
              simpa [Fin.ext_iff] using hw'eq
            rw [hweq] at ht
            have hm1 : eM ⟨j.val, lt_trans hlt hk⟩ ∈ partnersW μ w' :=
              (mem_partnersW μ w' _).mpr ht
            have hm2 : eM i ∈ partnersW μ w' := (mem_partnersW μ w' _).mpr hmw'
            have hmeq := Finset.card_le_one.mp (hmkt.2 w' ▸ hfeas.2 w') _ hm1 _ hm2
            have hfin := eM.injective hmeq
            have : j.val = k := congrArg Fin.val hfin
            omega
          · exfalso
            have hweq : w' = wi := by
              rw [← hw'eq]
              exact congrArg eW (Fin.ext heq)
            rw [hweq] at hmw'
            exact hnotmem hmw'
          · exact hgt
        refine ⟨some w', (mkt.mem_filledM_some μ (eM i) w').mpr hmw', ?_⟩
        rw [← hw'eq]
        exact hprefM i j hij
    have hW : (mkt.prefW wi).PrefersOverSet (some (eM i)) (mkt.filledW μ wi) := by
      by_cases hemp : (partnersW μ wi).card = 0
      · exact ⟨none, (mkt.mem_filledW_none μ wi).mpr (by rw [hmkt.2 wi]; omega),
          hacc.2 wi (eM i)⟩
      · obtain ⟨m', hm'⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hemp)
        have hwm' : (m', wi) ∈ μ := (mem_partnersW μ wi m').mp hm'
        let j : Fin (Fintype.card M) := eM.symm m'
        have hm'eq : eM j = m' := eM.apply_symm_apply m'
        have hij : k < j.val := by
          rcases lt_trichotomy j.val k with hlt | heq | hgt
          · exfalso
            have ht : (eM ⟨j.val, lt_trans hlt hk⟩,
                eW ⟨j.val, lt_of_lt_of_le (lt_trans hlt hk) hcard⟩) ∈ μ :=
              ih j.val hlt (lt_trans hlt hk)
            have hmeq' : eM ⟨j.val, lt_trans hlt hk⟩ = m' := by
              simpa [Fin.ext_iff] using hm'eq
            rw [hmeq'] at ht
            have hw1 : eW ⟨j.val, lt_of_lt_of_le (lt_trans hlt hk) hcard⟩ ∈ partnersM μ m' :=
              (mem_partnersM μ m' _).mpr ht
            have hw2 : wi ∈ partnersM μ m' := (mem_partnersM μ m' _).mpr hwm'
            have hweq := Finset.card_le_one.mp (hmkt.1 m' ▸ hfeas.1 m') _ hw1 _ hw2
            have hfin := eW.injective hweq
            have : j.val = k := congrArg Fin.val hfin
            omega
          · exfalso
            have hmeq : m' = eM i := by
              rw [← hm'eq]
              exact congrArg eM (Fin.ext heq)
            rw [hmeq] at hwm'
            exact hnotmem hwm'
          · exact hgt
        refine ⟨some m', (mkt.mem_filledW_some μ wi m').mpr hwm', ?_⟩
        rw [← hm'eq]
        exact hprefW i j hij
    exact hstab.not_isBlockingPair (eM i) wi ⟨hnotmem, hM, hW⟩

/-- Every acceptable-complete finite marriage market satisfying the sequential-preference
condition admits a unique stable matching. -/
theorem hasUniqueStableMatching_of_hasSequentialPreference [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W] {mkt : QuotaMarket M W}
    (hmkt : mkt.IsMarriage) (hacc : mkt.IsAcceptableComplete)
    (hseq : mkt.HasSequentialPreference) :
    mkt.HasUniqueStableMatching := by
  obtain ⟨hcard, eM, eW, hprefM, hprefW⟩ := hseq
  let f : M ↪ W :=
    ⟨fun m ↦ eW ⟨(eM.symm m).val, lt_of_lt_of_le (eM.symm m).isLt hcard⟩, fun m₁ m₂ h ↦ by
      have hval : (eM.symm m₁).val = (eM.symm m₂).val := Fin.mk.inj (eW.injective h)
      exact eM.symm.injective (Fin.ext hval)⟩
  have heq_all : ∀ μ : Finset (M × W), mkt.IsFeasible μ → mkt.IsStable μ →
      μ = finsetOfEmbedding f := by
    intro μ hfeas hstab
    have hmem_f : ∀ m : M, (m, f m) ∈ μ := by
      intro m
      have h := mem_of_hasSequentialPreference hmkt hacc hcard eM eW hprefM hprefW hfeas hstab
        (eM.symm m).val (eM.symm m).isLt
      have hm : eM ⟨(eM.symm m).val, (eM.symm m).isLt⟩ = m := by simp [Fin.eta]
      rw [hm] at h
      exact h
    ext ⟨m, w⟩
    simp only [mem_finsetOfEmbedding]
    constructor
    · intro hmw
      have hw : w ∈ partnersM μ m := (mem_partnersM μ m w).mpr hmw
      have hfm : f m ∈ partnersM μ m := (mem_partnersM μ m (f m)).mpr (hmem_f m)
      exact Finset.card_le_one.mp (hmkt.1 m ▸ hfeas.1 m) (f m) hfm w hw
    · intro hfm
      exact hfm ▸ hmem_f m
  rw [hasUniqueStableMatching_iff_forall_eq]
  exact ⟨exists_isFeasible_isStable mkt, fun μ₁ μ₂ hf₁ hs₁ hf₂ hs₂ ↦
    (heq_all μ₁ hf₁ hs₁).trans (heq_all μ₂ hf₂ hs₂).symm⟩

private lemma prefersOverSet_of_serialDictatorshipM [DecidableEq M] [DecidableEq W]
    {mkt : QuotaMarket M W} (hmkt : mkt.IsMarriage) (hstrict : mkt.IsStrict)
    (pM : Preference W) (hpM : ∀ m, mkt.prefM m = pM)
    {μ₁ μ₂ : Finset (M × W)} (hfeas₁ : mkt.IsFeasible μ₁) (hstab₁ : mkt.IsStable μ₁)
    {w : W} (ih : ∀ w' : W, pM.lt (some w) (some w') → partnersW μ₁ w' = partnersW μ₂ w')
    {m : M} (hm₁ : m ∈ partnersW μ₁ w) (hm₂ : m ∉ partnersW μ₂ w) :
    (mkt.prefM m).PrefersOverSet (some w) (mkt.filledM μ₂ m) := by
  have hacc : (mkt.prefM m).Acceptable w :=
    (hstab₁.acceptable_of_mem hstrict ((mem_partnersW μ₁ w m).mp hm₁)).1
  by_cases hemp : (partnersM μ₂ m).card = 0
  · exact ⟨none, (mkt.mem_filledM_none μ₂ m).mpr (by rw [hmkt.1 m]; omega), hacc⟩
  · obtain ⟨w', hw'⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hemp)
    have hmw' : (m, w') ∈ μ₂ := (mem_partnersM μ₂ m w').mp hw'
    have hne : w' ≠ w := fun h ↦ hm₂ ((mem_partnersW μ₂ w m).mpr (h ▸ hmw'))
    have hnotlt : ¬ pM.lt (some w) (some w') := by
      intro hlt
      have hm1' : m ∈ partnersW μ₁ w' := (ih w' hlt).symm ▸ (mem_partnersW μ₂ w' m).mpr hmw'
      have hw1 : w ∈ partnersM μ₁ m := (mem_partnersM μ₁ m w).mpr ((mem_partnersW μ₁ w m).mp hm₁)
      have hw1' : w' ∈ partnersM μ₁ m :=
        (mem_partnersM μ₁ m w').mpr ((mem_partnersW μ₁ w' m).mp hm1')
      exact hne (Finset.card_le_one.mp (hmkt.1 m ▸ hfeas₁.1 m) w' hw1' w hw1)
    have hle : pM.le (some w') (some w) := (Preference.not_lt_iff_le _ _ _).mp hnotlt
    have hlt : (mkt.prefM m).lt (some w') (some w) := by
      rw [hpM m]
      exact (hpM m ▸ hstrict.1 m).lt_iff_le_and_ne.mpr ⟨hle, by simpa using hne⟩
    exact ⟨some w', (mkt.mem_filledM_some μ₂ m w').mpr hmw', hlt⟩

/-- Every finite strict marriage market where all proposers share the same preference relation
admits a unique stable matching (for arbitrary cardinalities of `M` and `W`). -/
theorem hasUniqueStableMatching_of_isSerialDictatorshipM [Finite M] [Finite W]
    [DecidableEq M] [DecidableEq W] {mkt : QuotaMarket M W}
    (hmkt : mkt.IsMarriage) (hstrict : mkt.IsStrict)
    (hsd : mkt.IsSerialDictatorshipM) :
    mkt.HasUniqueStableMatching := by
  have : Fintype M := Fintype.ofFinite M
  have : Fintype W := Fintype.ofFinite W
  rw [hasUniqueStableMatching_iff_forall_eq]
  refine ⟨exists_isFeasible_isStable mkt, fun μ₁ μ₂ hfeas₁ hstab₁ hfeas₂ hstab₂ ↦ ?_⟩
  by_cases hM : IsEmpty M
  · ext ⟨m, _⟩
    exact hM.elim m
  · obtain ⟨m₀⟩ := not_isEmpty_iff.mp hM
    let pM : Preference W := mkt.prefM m₀
    have hpM : ∀ m : M, mkt.prefM m = pM := fun m ↦ hsd m m₀
    let R : W → W → Prop := fun w' w ↦ pM.lt (some w) (some w')
    have : IsTrans W R := ⟨fun _ _ _ h1 h2 ↦ pM.lt_trans h2 h1⟩
    have : Std.Irrefl R := ⟨fun w h ↦ pM.lt_irrefl (some w) h⟩
    have hwf : WellFounded R := Finite.wellFounded_of_trans_of_irrefl R
    have hpart : ∀ w : W, partnersW μ₁ w = partnersW μ₂ w := by
      intro w
      induction w using hwf.induction with
      | h w ih =>
        have hsub : ∀ {ν₁ ν₂ : Finset (M × W)},
            mkt.IsFeasible ν₁ → mkt.IsStable ν₁ →
            mkt.IsFeasible ν₂ → mkt.IsStable ν₂ →
            (∀ w' : W, R w' w → partnersW ν₁ w' = partnersW ν₂ w') →
            partnersW ν₁ w ⊆ partnersW ν₂ w := by
          intro ν₁ ν₂ hf₁ hs₁ hf₂ hs₂ ih' m₁ hm₁
          by_contra hm₁_not
          have hprefM₁ : (mkt.prefM m₁).PrefersOverSet (some w) (mkt.filledM ν₂ m₁) :=
            prefersOverSet_of_serialDictatorshipM hmkt hstrict pM hpM hf₁ hs₁ ih' hm₁ hm₁_not
          have hnotW : ¬ (mkt.prefW w).PrefersOverSet (some m₁) (mkt.filledW ν₂ w) := by
            intro hW
            exact hs₂.not_isBlockingPair m₁ w
              ⟨fun h ↦ hm₁_not ((mem_partnersW ν₂ w m₁).mpr h), hprefM₁, hW⟩
          have haccW₁ : (mkt.prefW w).Acceptable m₁ :=
            (hs₁.acceptable_of_mem hstrict ((mem_partnersW ν₁ w m₁).mp hm₁)).2
          have hneW₂ : (partnersW ν₂ w).card ≠ 0 := by
            intro hzero
            exact hnotW ⟨none, (mkt.mem_filledW_none ν₂ w).mpr (by rw [hmkt.2 w]; omega), haccW₁⟩
          obtain ⟨m₂, hm₂⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hneW₂)
          have hm₁₂ : m₁ ≠ m₂ := fun h ↦ hm₁_not (h ▸ hm₂)
          have hltW : (mkt.prefW w).lt (some m₁) (some m₂) := by
            have hnotlt : ¬ (mkt.prefW w).lt (some m₂) (some m₁) := fun hlt ↦
              hnotW ⟨some m₂, (mkt.mem_filledW_some ν₂ w m₂).mpr
                ((mem_partnersW ν₂ w m₂).mp hm₂), hlt⟩
            have hle := (Preference.not_lt_iff_le _ _ _).mp hnotlt
            exact (hstrict.2 w).lt_iff_le_and_ne.mpr ⟨hle, by simpa using hm₁₂⟩
          have hm₂_not : m₂ ∉ partnersW ν₁ w := fun hm₂' ↦
            hm₁₂ (Finset.card_le_one.mp (hmkt.2 w ▸ hf₁.2 w) m₁ hm₁ m₂ hm₂')
          have hprefM₂ : (mkt.prefM m₂).PrefersOverSet (some w) (mkt.filledM ν₁ m₂) :=
            prefersOverSet_of_serialDictatorshipM hmkt hstrict pM hpM hf₂ hs₂
              (fun w' hw' ↦ (ih' w' hw').symm) hm₂ hm₂_not
          have hprefW₂ : (mkt.prefW w).PrefersOverSet (some m₂) (mkt.filledW ν₁ w) :=
            ⟨some m₁, (mkt.mem_filledW_some ν₁ w m₁).mpr ((mem_partnersW ν₁ w m₁).mp hm₁), hltW⟩
          exact hs₁.not_isBlockingPair m₂ w
            ⟨fun h ↦ hm₂_not ((mem_partnersW ν₁ w m₂).mpr h), hprefM₂, hprefW₂⟩
        exact Finset.Subset.antisymm
          (hsub hfeas₁ hstab₁ hfeas₂ hstab₂ ih)
          (hsub hfeas₂ hstab₂ hfeas₁ hstab₁ fun w' hw' ↦ (ih w' hw').symm)
    ext ⟨m, w⟩
    rw [← mem_partnersW μ₁ w m, ← mem_partnersW μ₂ w m, hpart w]

/-- Every finite strict marriage market where all receivers share the same preference relation
admits a unique stable matching (for arbitrary cardinalities of `M` and `W`). -/
theorem hasUniqueStableMatching_of_isSerialDictatorshipW [Finite M] [Finite W]
    [DecidableEq M] [DecidableEq W] {mkt : QuotaMarket M W}
    (hmkt : mkt.IsMarriage) (hstrict : mkt.IsStrict)
    (hsd : mkt.IsSerialDictatorshipW) :
    mkt.HasUniqueStableMatching := by
  rw [← hasUniqueStableMatching_swap_iff]
  exact hasUniqueStableMatching_of_isSerialDictatorshipM
    (isMarriage_swap_iff mkt |>.mpr hmkt)
    (isStrict_swap_iff mkt |>.mpr hstrict)
    ((isSerialDictatorshipM_swap_iff mkt).mpr hsd)

end QuotaMarket

end SufficientConditions

section Witnesses

/-- Concrete `2 × 2` strict acceptable-complete marriage market with aligned preferences
(`0 ≻ 1` on both sides), admitting a unique stable matching. -/
def uniqueWitness2x2 : QuotaMarket (Fin 2) (Fin 2) :=
  QuotaMarket.ofMeanMatrices (fun _ j ↦ -(j : ℝ)) (fun i _ ↦ -(i : ℝ))

/-- Definitional unfolding of `uniqueWitness2x2`. -/
theorem uniqueWitness2x2_def :
    uniqueWitness2x2 =
      QuotaMarket.ofMeanMatrices (fun (_ : Fin 2) (j : Fin 2) ↦ -(j : ℝ))
        (fun (i : Fin 2) (_ : Fin 2) ↦ -(i : ℝ)) := by
  rfl

/-- `uniqueWitness2x2` is a strict acceptable-complete marriage market satisfying both sequential
preferences and unique stability. -/
theorem uniqueWitness2x2_properties :
    uniqueWitness2x2.IsMarriage ∧
    uniqueWitness2x2.IsAcceptableComplete ∧
    uniqueWitness2x2.IsStrict ∧
    uniqueWitness2x2.HasSequentialPreference ∧
    uniqueWitness2x2.HasUniqueStableMatching := by
  have hm : uniqueWitness2x2.IsMarriage := QuotaMarket.isMarriage_ofMeanMatrices _ _
  have hacc : uniqueWitness2x2.IsAcceptableComplete :=
    QuotaMarket.isAcceptableComplete_ofMeanMatrices _ _
  have hstrict : uniqueWitness2x2.IsStrict := by
    rw [uniqueWitness2x2_def, QuotaMarket.isStrict_ofMeanMatrices_iff]
    refine ⟨fun _ a b h ↦ ?_, fun _ a b h ↦ ?_⟩
    · have : (a : ℝ) = (b : ℝ) := neg_inj.mp h
      exact Fin.ext (Nat.cast_injective this)
    · have : (a : ℝ) = (b : ℝ) := neg_inj.mp h
      exact Fin.ext (Nat.cast_injective this)
  have hseq : uniqueWitness2x2.HasSequentialPreference := by
    let e2 : Fin (Fintype.card (Fin 2)) ≃ Fin 2 :=
      ⟨fun i ↦ ⟨i.val, by simpa using i.isLt⟩,
       fun i ↦ ⟨i.val, by simp⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    refine ⟨le_rfl, e2, e2, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · simp only [uniqueWitness2x2_def, QuotaMarket.ofMeanMatrices_prefM,
        Preference.ofRealScore_lt_some, neg_lt_neg_iff]
      exact Nat.cast_lt.mpr hij
    · simp only [uniqueWitness2x2_def, QuotaMarket.ofMeanMatrices_prefW,
        Preference.ofRealScore_lt_some, neg_lt_neg_iff]
      exact Nat.cast_lt.mpr hij
  exact ⟨hm, hacc, hstrict, hseq,
    QuotaMarket.hasUniqueStableMatching_of_hasSequentialPreference hm hacc hseq⟩

/-- Concrete `2 × 3` unbalanced strict acceptable-complete marriage market admitting a unique
stable matching (leaving receiver `2` unmatched). -/
def uniqueWitness2x3 : QuotaMarket (Fin 2) (Fin 3) :=
  QuotaMarket.ofMeanMatrices (fun _ j ↦ -(j : ℝ)) (fun i _ ↦ -(i : ℝ))

/-- Definitional unfolding of `uniqueWitness2x3`. -/
theorem uniqueWitness2x3_def :
    uniqueWitness2x3 =
      QuotaMarket.ofMeanMatrices (fun (_ : Fin 2) (j : Fin 3) ↦ -(j : ℝ))
        (fun (i : Fin 2) (_ : Fin 3) ↦ -(i : ℝ)) := by
  rfl

/-- `uniqueWitness2x3` is a strict acceptable-complete marriage market with sequential
preferences and a unique stable matching. -/
theorem uniqueWitness2x3_properties :
    uniqueWitness2x3.IsMarriage ∧
    uniqueWitness2x3.IsAcceptableComplete ∧
    uniqueWitness2x3.IsStrict ∧
    uniqueWitness2x3.HasSequentialPreference ∧
    uniqueWitness2x3.HasUniqueStableMatching := by
  have hm : uniqueWitness2x3.IsMarriage := QuotaMarket.isMarriage_ofMeanMatrices _ _
  have hacc : uniqueWitness2x3.IsAcceptableComplete :=
    QuotaMarket.isAcceptableComplete_ofMeanMatrices _ _
  have hstrict : uniqueWitness2x3.IsStrict := by
    rw [uniqueWitness2x3_def, QuotaMarket.isStrict_ofMeanMatrices_iff]
    refine ⟨fun _ a b h ↦ ?_, fun _ a b h ↦ ?_⟩
    · have : (a : ℝ) = (b : ℝ) := neg_inj.mp h
      exact Fin.ext (Nat.cast_injective this)
    · have : (a : ℝ) = (b : ℝ) := neg_inj.mp h
      exact Fin.ext (Nat.cast_injective this)
  have hseq : uniqueWitness2x3.HasSequentialPreference := by
    let e2 : Fin (Fintype.card (Fin 2)) ≃ Fin 2 :=
      ⟨fun i ↦ ⟨i.val, by simpa using i.isLt⟩,
       fun i ↦ ⟨i.val, by simp⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    let e3 : Fin (Fintype.card (Fin 3)) ≃ Fin 3 :=
      ⟨fun i ↦ ⟨i.val, by simpa using i.isLt⟩,
       fun i ↦ ⟨i.val, by simp⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    refine ⟨by decide, e2, e3, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · simp only [uniqueWitness2x3_def, QuotaMarket.ofMeanMatrices_prefM,
        Preference.ofRealScore_lt_some, neg_lt_neg_iff]
      exact Nat.cast_lt.mpr hij
    · simp only [uniqueWitness2x3_def, QuotaMarket.ofMeanMatrices_prefW,
        Preference.ofRealScore_lt_some, neg_lt_neg_iff]
      exact Nat.cast_lt.mpr hij
  exact ⟨hm, hacc, hstrict, hseq,
    QuotaMarket.hasUniqueStableMatching_of_hasSequentialPreference hm hacc hseq⟩

/-- Concrete `2 × 2` strict acceptable-complete marriage market with opposite cyclic preferences,
admitting two distinct stable matchings. -/
def nonUniqueWitness2x2 : QuotaMarket (Fin 2) (Fin 2) :=
  QuotaMarket.ofMeanMatrices
    (fun i j ↦ if i = j then (2 : ℝ) else 1)
    (fun i j ↦ if i = j then (1 : ℝ) else 2)

/-- Definitional unfolding of `nonUniqueWitness2x2`. -/
theorem nonUniqueWitness2x2_def :
    nonUniqueWitness2x2 =
      QuotaMarket.ofMeanMatrices
        (fun i j ↦ if i = j then (2 : ℝ) else 1)
        (fun i j ↦ if i = j then (1 : ℝ) else 2) := by
  rfl

/-- `nonUniqueWitness2x2` is a strict acceptable-complete marriage market that does not have a
unique stable matching. -/
theorem nonUniqueWitness2x2_properties :
    nonUniqueWitness2x2.IsMarriage ∧
    nonUniqueWitness2x2.IsAcceptableComplete ∧
    nonUniqueWitness2x2.IsStrict ∧
    ¬ nonUniqueWitness2x2.HasUniqueStableMatching := by
  have hm : nonUniqueWitness2x2.IsMarriage := QuotaMarket.isMarriage_ofMeanMatrices _ _
  have hacc : nonUniqueWitness2x2.IsAcceptableComplete :=
    QuotaMarket.isAcceptableComplete_ofMeanMatrices _ _
  have hstrict : nonUniqueWitness2x2.IsStrict := by
    rw [nonUniqueWitness2x2_def, QuotaMarket.isStrict_ofMeanMatrices_iff]
    refine ⟨fun i a b h ↦ ?_, fun j a b h ↦ ?_⟩
    · fin_cases i <;> fin_cases a <;> fin_cases b <;> simp at h ⊢
    · fin_cases j <;> fin_cases a <;> fin_cases b <;> simp at h ⊢
  have hnotuniq : ¬ nonUniqueWitness2x2.HasUniqueStableMatching := by
    let f₁ : Fin 2 ↪ Fin 2 := Function.Embedding.refl (Fin 2)
    let f₂ : Fin 2 ↪ Fin 2 := (Equiv.swap (0 : Fin 2) 1).toEmbedding
    have hstab₁ : nonUniqueWitness2x2.IsStable (finsetOfEmbedding f₁) := by
      rw [QuotaMarket.isStable_finsetOfEmbedding_iff hm hacc f₁]
      intro i w hne hlt
      exfalso
      simp only [nonUniqueWitness2x2_def, QuotaMarket.ofMeanMatrices_prefM,
        Preference.ofRealScore_lt_some, f₁, Function.Embedding.refl_apply, ↓reduceIte] at hlt
      split_ifs at hlt with heq
      · exact hne heq.symm
      · norm_num at hlt
    have hstab₂ : nonUniqueWitness2x2.IsStable (finsetOfEmbedding f₂) := by
      rw [QuotaMarket.isStable_finsetOfEmbedding_iff hm hacc f₂]
      intro i w hne _
      refine ⟨(Equiv.swap (0 : Fin 2) 1) w, ?_, ?_⟩
      · simp [f₂]
      · simp only [nonUniqueWitness2x2_def, QuotaMarket.ofMeanMatrices_prefW,
          Preference.ofRealScore_le_some]
        fin_cases i <;> fin_cases w <;> simp [f₂] at hne ⊢
    have hne_f : finsetOfEmbedding f₁ ≠ finsetOfEmbedding f₂ := by
      intro heq
      have h0 : ((0 : Fin 2), (0 : Fin 2)) ∈ finsetOfEmbedding f₂ :=
        heq ▸ (mem_finsetOfEmbedding f₁ 0 0).mpr rfl
      have h0' : f₂ 0 = 0 := (mem_finsetOfEmbedding f₂ 0 0).mp h0
      simp [f₂] at h0'
    intro huniq
    rw [QuotaMarket.hasUniqueStableMatching_iff_forall_eq] at huniq
    exact hne_f (huniq.2 (finsetOfEmbedding f₁) (finsetOfEmbedding f₂)
      (QuotaMarket.isFeasible_finsetOfEmbedding hm f₁) hstab₁
      (QuotaMarket.isFeasible_finsetOfEmbedding hm f₂) hstab₂)
  exact ⟨hm, hacc, hstrict, hnotuniq⟩

end Witnesses

end PaperLib.MatchingMarket
