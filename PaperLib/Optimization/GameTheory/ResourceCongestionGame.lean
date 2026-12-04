module

public import PaperLib.Combinatorics.Matroid.BasisExchange
public import PaperLib.Optimization.GameTheory.CongestionGame
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.NNReal.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases

/-!
# Resource Congestion Games, Strategy Families, and Rosenthal's Potential Theorem

This module develops classical, weighted, and player-specific resource-subset congestion games
over arbitrary player types `N` and resource types `E`, bridging their cost-minimization pure Nash
equilibria to strategic-form, approximate-cost, and potential games
(`GameTheory.IsNashEquilibriumOn`, `GameTheory.IsApproxCostNashEquilibriumOn`,
`GameTheory.IsCostBestResponseOn`, `GameTheory.IsExactPotentialOn`) and establishing Rosenthal's
exact potential theorem together with the canonical non-matroid weighted counterexample. Unlike
`GameTheory.WeightedCongestionGame` (in `PaperLib.Optimization.GameTheory.CongestionGame`,
which uses `Finset E` strategies and scales player cost by `w_u`), `WeightedResourceCongestionGame`
uses `Set E` strategies matching `Matroid.IsBase`, nonnegative weights `N → ℝ≥0`, monotone
resource costs `E → ℝ≥0 → ℝ≥0`, and direct unweighted resource-sum player costs:

- **Congestion primitives and strategy families**: resource user sets (`playersUsing`), integer
  congestion loads (`congestionLoad`), additive player-subset weights (`totalPlayerWeight`),
  singleton strategy families (`IsSingletonStrategyFamily`), and matroid base strategy families
  (`IsMatroidStrategyFamily`), including the embedding of finite singleton families into rank-one
  matroid families (`IsSingletonStrategyFamily.isMatroidStrategyFamily`).
- **Classical, weighted, and player-specific resource congestion game carriers**:
  `CongestionGame`, `WeightedResourceCongestionGame`, and `PlayerSpecificCongestionGame`, with
  pure Nash equilibrium predicates bridged directly to `GameTheory.IsNashEquilibriumOn`,
  `GameTheory.IsApproxCostNashEquilibriumOn`, and `GameTheory.IsCostBestResponseOn`.
- **Rosenthal's potential theorem and weighted counterexample**: Rosenthal's exact potential
  (`CongestionGame.rosenthalPotential`), exact Monderer–Shapley potentiality of negated costs
  (`CongestionGame.isExactPotentialOn_neg_cost_rosenthalPotential`), unconditional pure Nash
  equilibrium existence on finite domains (`CongestionGame.exists_isPureNashEquilibrium`), and the
  canonical two-player four-resource weighted congestion game with non-matroid strategies admitting
  no pure Nash equilibrium
  (`exists_weightedResourceCongestionGame_not_exists_isPureNashEquilibrium`).

## Main declarations

- `GameTheory.playersUsing`, `GameTheory.congestionLoad`, `GameTheory.totalPlayerWeight`:
  resource user sets, congestion counts, and subset player weights.
- `GameTheory.IsSingletonStrategyFamily`, `GameTheory.IsMatroidStrategyFamily`,
  `GameTheory.IsSingletonStrategyFamily.isMatroidStrategyFamily`: singleton and matroid base
  strategy-space predicates.
- `GameTheory.CongestionGame`, `GameTheory.CongestionGame.cost`,
  `GameTheory.CongestionGame.IsPureNashEquilibrium`,
  `GameTheory.CongestionGame.rosenthalPotential`,
  `GameTheory.CongestionGame.isExactPotentialOn_neg_cost_rosenthalPotential`,
  `GameTheory.CongestionGame.exists_isPureNashEquilibrium`: classical congestion games and
  Rosenthal's potential theorem.
- `GameTheory.WeightedResourceCongestionGame`, `GameTheory.WeightedResourceCongestionGame.cost`,
  `GameTheory.WeightedResourceCongestionGame.IsPureNashEquilibrium`,
  `GameTheory.exists_weightedResourceCongestionGame_not_exists_isPureNashEquilibrium`: weighted
  resource congestion games and non-existence witness outside matroid strategy spaces.
- `GameTheory.PlayerSpecificCongestionGame`, `GameTheory.PlayerSpecificCongestionGame.cost`,
  `GameTheory.PlayerSpecificCongestionGame.IsPureNashEquilibrium`: player-specific congestion
  games.
-/

public section

namespace GameTheory

open scoped NNReal

/-! ### Congestion Load Primitives and Strategy Families -/

section Primitives

variable {N E : Type*}

/-- Set of players choosing resource `e` under strategy profile `S`. -/
def playersUsing (S : N → Set E) (e : E) : Set N :=
  {i : N | e ∈ S i}

/-- Definitional equality for `playersUsing`. -/
theorem playersUsing_def (S : N → Set E) (e : E) :
    playersUsing S e = {i : N | e ∈ S i} := by
  rfl

@[simp, grind =]
theorem mem_playersUsing_iff {S : N → Set E} {e : E} {i : N} :
    i ∈ playersUsing S e ↔ e ∈ S i := by
  rfl

/-- Number of players choosing resource `e` under strategy profile `S`. -/
noncomputable def congestionLoad (S : N → Set E) (e : E) : ℕ :=
  (playersUsing S e).ncard

/-- Definitional equality for `congestionLoad`. -/
theorem congestionLoad_def (S : N → Set E) (e : E) :
    congestionLoad S e = (playersUsing S e).ncard := by
  rfl

/-- Total weight of a subset `X` of players with nonnegative weights `w : N → ℝ≥0`. -/
noncomputable def totalPlayerWeight (w : N → ℝ≥0) (X : Set N) : ℝ≥0 :=
  ∑ᶠ i ∈ X, w i

/-- Definitional equality for `totalPlayerWeight`. -/
theorem totalPlayerWeight_def (w : N → ℝ≥0) (X : Set N) :
    totalPlayerWeight w X = ∑ᶠ i ∈ X, w i := by
  rfl

/-- Update formula for `playersUsing` when player `i` switches to a strategy containing `e`. -/
theorem playersUsing_update_of_mem [DecidableEq N] {S : N → Set E} {i : N} {B : Set E} {e : E}
    (he : e ∈ B) :
    playersUsing (Function.update S i B) e = insert i (playersUsing S e) := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp [he]
  · simp [hji]

/-- Update formula for `playersUsing` when player `i` switches to a strategy avoiding `e`. -/
theorem playersUsing_update_of_notMem [DecidableEq N] {S : N → Set E} {i : N} {B : Set E} {e : E}
    (he : e ∉ B) :
    playersUsing (Function.update S i B) e = playersUsing S e \ {i} := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp [he]
  · simp [hji]

/-- Resources whose membership in player `i`'s strategy does not change keep the same user set. -/
theorem playersUsing_update_ne [DecidableEq N] {S : N → Set E} {i : N} {B : Set E} {e : E}
    (hiff : e ∈ B ↔ e ∈ S i) :
    playersUsing (Function.update S i B) e = playersUsing S e := by
  ext j
  by_cases hji : j = i
  · subst hji
    simpa using hiff
  · simp [hji]

/-- Leaving resource `e` (`e ∈ S i`, `e ∉ B`) decreases `congestionLoad` by `1` on finite player
sets. -/
theorem congestionLoad_update_of_mem_of_notMem [Finite N] [DecidableEq N] {S : N → Set E} {i : N}
    {B : Set E} {e : E} (hmem : e ∈ S i) (hnot : e ∉ B) :
    congestionLoad (Function.update S i B) e + 1 = congestionLoad S e := by
  rw [congestionLoad_def, congestionLoad_def, playersUsing_update_of_notMem hnot]
  exact Set.ncard_sdiff_singleton_add_one hmem (Set.toFinite _)

/-- Joining resource `e` (`e ∉ S i`, `e ∈ B`) increases `congestionLoad` by `1` on finite player
sets. -/
theorem congestionLoad_update_of_notMem_of_mem [Finite N] [DecidableEq N] {S : N → Set E} {i : N}
    {B : Set E} {e : E} (hnot : e ∉ S i) (hmem : e ∈ B) :
    congestionLoad (Function.update S i B) e = congestionLoad S e + 1 := by
  rw [congestionLoad_def, congestionLoad_def, playersUsing_update_of_mem hmem]
  exact Set.ncard_insert_of_notMem hnot (Set.toFinite _)

/-- Keeping resource `e` (`e ∈ S i`, `e ∈ B`) leaves `congestionLoad` unchanged. -/
theorem congestionLoad_update_of_mem_of_mem [DecidableEq N] {S : N → Set E} {i : N}
    {B : Set E} {e : E} (hS : e ∈ S i) (hB : e ∈ B) :
    congestionLoad (Function.update S i B) e = congestionLoad S e := by
  rw [congestionLoad_def, congestionLoad_def,
    playersUsing_update_ne ⟨fun _ ↦ hS, fun _ ↦ hB⟩]

/-- Avoiding resource `e` before and after (`e ∉ S i`, `e ∉ B`) leaves `congestionLoad`
unchanged. -/
theorem congestionLoad_update_of_notMem_of_notMem [DecidableEq N] {S : N → Set E} {i : N}
    {B : Set E} {e : E} (hS : e ∉ S i) (hB : e ∉ B) :
    congestionLoad (Function.update S i B) e = congestionLoad S e := by
  rw [congestionLoad_def, congestionLoad_def,
    playersUsing_update_ne ⟨fun h ↦ (hB h).elim, fun h ↦ (hS h).elim⟩]

/-- Subset monotonicity of `totalPlayerWeight` on finite player sets. -/
theorem totalPlayerWeight_mono [Finite N] (w : N → ℝ≥0) :
    Monotone (totalPlayerWeight w) := by
  intro X Y hXY
  classical
  rw [totalPlayerWeight_def, totalPlayerWeight_def,
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite X),
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite Y)]
  refine Finset.sum_le_sum_of_subset fun i hi ↦ ?_
  exact (Set.Finite.mem_toFinset _).mpr (hXY ((Set.Finite.mem_toFinset _).mp hi))

/-- A strategy family `S : N → Set (Set E)` is a singleton strategy family if every player's
strategy space is nonempty and consists exclusively of one-element resource sets. -/
def IsSingletonStrategyFamily (S : N → Set (Set E)) : Prop :=
  (∀ i, (S i).Nonempty) ∧ ∀ i, ∀ B ∈ S i, B.ncard = 1

/-- Definitional equality for `IsSingletonStrategyFamily`. -/
theorem isSingletonStrategyFamily_def (S : N → Set (Set E)) :
    IsSingletonStrategyFamily S = ((∀ i, (S i).Nonempty) ∧ ∀ i, ∀ B ∈ S i, B.ncard = 1) := by
  rfl

/-- Characterization of `IsSingletonStrategyFamily`. -/
theorem isSingletonStrategyFamily_iff {S : N → Set (Set E)} :
    IsSingletonStrategyFamily S ↔ (∀ i, (S i).Nonempty) ∧ ∀ i, ∀ B ∈ S i, B.ncard = 1 := by
  rfl

/-- A strategy family `S : N → Set (Set E)` is a matroid strategy family if each player's strategy
space is the base family of a matroid on `E`. -/
def IsMatroidStrategyFamily (S : N → Set (Set E)) : Prop :=
  ∃ M : N → Matroid E, ∀ i, S i = {B | (M i).IsBase B}

/-- Definitional equality for `IsMatroidStrategyFamily`. -/
theorem isMatroidStrategyFamily_def (S : N → Set (Set E)) :
    IsMatroidStrategyFamily S = (∃ M : N → Matroid E, ∀ i, S i = {B | (M i).IsBase B}) := by
  rfl

/-- Characterization of `IsMatroidStrategyFamily`. -/
theorem isMatroidStrategyFamily_iff {S : N → Set (Set E)} :
    IsMatroidStrategyFamily S ↔ ∃ M : N → Matroid E, ∀ i, S i = {B | (M i).IsBase B} := by
  rfl

/-- Every matroid strategy family assigns a nonempty strategy space to each player. -/
theorem IsMatroidStrategyFamily.strategies_nonempty {S : N → Set (Set E)}
    (hmat : IsMatroidStrategyFamily S) (i : N) :
    (S i).Nonempty := by
  obtain ⟨M, hM⟩ := hmat
  obtain ⟨⟨B, hB⟩⟩ := (inferInstance : Nonempty {B // (M i).IsBase B})
  exact ⟨B, by rw [hM i]; exact hB⟩

/-- Every singleton strategy family on a finite resource set is a matroid strategy family (each
player's strategy space is the base family of a rank-one matroid). -/
theorem IsSingletonStrategyFamily.isMatroidStrategyFamily [Finite E] {S : N → Set (Set E)}
    (hsing : IsSingletonStrategyFamily S) :
    IsMatroidStrategyFamily S := by
  have hexch : ∀ i, Matroid.ExchangeProperty (· ∈ S i) := by
    intro i B₁ B₂ hB₁ hB₂ e he
    obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp (hsing.2 i B₁ hB₁)
    obtain ⟨b, rfl⟩ := Set.ncard_eq_one.mp (hsing.2 i B₂ hB₂)
    have hea : e = a := Set.mem_singleton_iff.mp he.1
    subst hea
    have hba : b ∈ ({b} : Set E) \ {e} :=
      ⟨Set.mem_singleton b, fun h ↦ he.2 (by simpa using h.symm)⟩
    refine ⟨b, hba, ?_⟩
    simpa [Set.sdiff_self] using hB₂
  refine ⟨fun i ↦ Matroid.ofIsBaseOfFinite (Set.toFinite Set.univ) (· ∈ S i)
    (hsing.1 i) (hexch i) (fun B _ ↦ Set.subset_univ B), fun i ↦ ?_⟩
  ext B
  have hEq := congr_fun (Matroid.ofIsBaseOfFinite_isBase (Set.toFinite Set.univ) (· ∈ S i)
    (hsing.1 i) (hexch i) (fun B _ ↦ Set.subset_univ B)) B
  exact Iff.of_eq hEq.symm

end Primitives

/-! ### Classical, Weighted, and Player-Specific Congestion Game Structures -/

/-- A classical Rosenthal congestion game over players `N` and resources `E`: each player `i`
chooses a resource subset `S_i ∈ strategies i`, and each resource `e` imposes cost
`resourceCost e (congestionLoad S e)` on every player using `e`. -/
@[ext]
structure CongestionGame (N E : Type*) where
  /-- Feasible resource-subset strategies available to each player. -/
  strategies : N → Set (Set E)
  /-- Every player possesses at least one feasible strategy. -/
  strategies_nonempty : ∀ i, (strategies i).Nonempty
  /-- Nonnegative congestion cost function `c_e : ℕ → ℝ≥0` of each resource `e`. -/
  resourceCost : E → ℕ → ℝ≥0

/-- Cost imposed on player `i` in a classical congestion game `G` under strategy profile `S`. -/
noncomputable def CongestionGame.cost {N E : Type*} (G : CongestionGame N E) (i : N)
    (S : N → Set E) : ℝ :=
  ∑ᶠ e ∈ S i, (G.resourceCost e (congestionLoad S e) : ℝ)

/-- Definitional equality for `CongestionGame.cost`. -/
theorem CongestionGame.cost_def {N E : Type*} (G : CongestionGame N E) (i : N) (S : N → Set E) :
    G.cost i S = ∑ᶠ e ∈ S i, (G.resourceCost e (congestionLoad S e) : ℝ) := by
  rfl

/-- Pure Nash equilibrium in a classical congestion game `G`, defined as a constrained Nash
equilibrium of `OrderDual`-valued costs via `GameTheory.IsNashEquilibriumOn`. -/
def CongestionGame.IsPureNashEquilibrium {N E : Type*} [DecidableEq N] (G : CongestionGame N E)
    (S : N → Set E) : Prop :=
  IsNashEquilibriumOn G.strategies (fun i x ↦ OrderDual.toDual (G.cost i x)) S

/-- Definitional equality for `CongestionGame.IsPureNashEquilibrium`. -/
theorem CongestionGame.isPureNashEquilibrium_def {N E : Type*} [DecidableEq N]
    (G : CongestionGame N E) (S : N → Set E) :
    G.IsPureNashEquilibrium S =
      IsNashEquilibriumOn G.strategies (fun i x ↦ OrderDual.toDual (G.cost i x)) S := by
  rfl

/-- Characterization of pure Nash equilibria in a classical congestion game. -/
theorem CongestionGame.isPureNashEquilibrium_iff {N E : Type*} [DecidableEq N]
    {G : CongestionGame N E} {S : N → Set E} :
    G.IsPureNashEquilibrium S ↔
      (∀ i, S i ∈ G.strategies i) ∧
        ∀ i, ∀ B ∈ G.strategies i, G.cost i S ≤ G.cost i (Function.update S i B) :=
  isNashEquilibriumOn_iff

/-- Equivalence between pure Nash equilibria of `G` and constrained Nash equilibria of negated
costs `-G.cost`. -/
theorem CongestionGame.isPureNashEquilibrium_iff_isNashEquilibriumOn_neg {N E : Type*}
    [DecidableEq N] {G : CongestionGame N E} {S : N → Set E} :
    G.IsPureNashEquilibrium S ↔
      IsNashEquilibriumOn G.strategies (fun i x ↦ -G.cost i x) S := by
  simp only [CongestionGame.isPureNashEquilibrium_iff, isNashEquilibriumOn_iff, neg_le_neg_iff]

/-- Equivalence between pure Nash equilibria of `G` and $1$-approximate cost pure Nash equilibria
for `G.cost` on `G.strategies`. -/
theorem CongestionGame.isPureNashEquilibrium_iff_isApproxCost_one {N E : Type*} [DecidableEq N]
    {G : CongestionGame N E} {S : N → Set E} :
    G.IsPureNashEquilibrium S ↔ IsApproxCostNashEquilibriumOn G.strategies G.cost 1 S := by
  simp only [isPureNashEquilibrium_iff, isApproxCostNashEquilibriumOn_iff, one_mul]

/-- Equivalence between pure Nash equilibria of `G` and every player playing a cost-minimizing
best response on `G.strategies`. -/
theorem CongestionGame.isPureNashEquilibrium_iff_isCostBestResponse {N E : Type*} [DecidableEq N]
    {G : CongestionGame N E} {S : N → Set E} :
    G.IsPureNashEquilibrium S ↔ ∀ i, IsCostBestResponseOn G.strategies G.cost i S (S i) := by
  rw [isPureNashEquilibrium_iff_isApproxCost_one,
    isApproxCostNashEquilibriumOn_one_iff_forall_isCostBestResponseOn]

/-- Rosenthal's potential function `Φ(S) = ∑_{e ∈ E} ∑_{k=1}^{n_e(S)} c_e(k)`. -/
noncomputable def CongestionGame.rosenthalPotential {N E : Type*} (G : CongestionGame N E)
    (S : N → Set E) : ℝ :=
  ∑ᶠ e : E, ∑ k ∈ Finset.Icc 1 (congestionLoad S e), (G.resourceCost e k : ℝ)

/-- Definitional equality for `CongestionGame.rosenthalPotential`. -/
theorem CongestionGame.rosenthalPotential_def {N E : Type*} (G : CongestionGame N E)
    (S : N → Set E) :
    G.rosenthalPotential S =
      ∑ᶠ e : E, ∑ k ∈ Finset.Icc 1 (congestionLoad S e), (G.resourceCost e k : ℝ) := by
  rfl

/-- A weighted resource congestion game over players `N` and resources `E`: each player `i`
chooses a resource subset `S_i ⊆ E` and has nonnegative weight `weight i`, and each resource `e` has
a monotonically nondecreasing cost function `resourceCost e : ℝ≥0 → ℝ≥0` evaluated at the total
weight of players using `e` (without multiplying player cost by `weight i`). -/
@[ext]
structure WeightedResourceCongestionGame (N E : Type*) where
  /-- Feasible resource-subset strategies available to each player. -/
  strategies : N → Set (Set E)
  /-- Every player possesses at least one feasible strategy. -/
  strategies_nonempty : ∀ i, (strategies i).Nonempty
  /-- Nonnegative weight `w_i ∈ ℝ≥0` of each player `i`. -/
  weight : N → ℝ≥0
  /-- Resource cost function `c_e : ℝ≥0 → ℝ≥0` of each resource `e`. -/
  resourceCost : E → ℝ≥0 → ℝ≥0
  /-- Each resource cost function is monotonically nondecreasing. -/
  resourceCost_mono : ∀ e, Monotone (resourceCost e)

/-- Cost imposed on player `i` in a weighted resource congestion game `G` under profile `S`. -/
noncomputable def WeightedResourceCongestionGame.cost {N E : Type*}
    (G : WeightedResourceCongestionGame N E) (i : N) (S : N → Set E) : ℝ :=
  ∑ᶠ e ∈ S i, (G.resourceCost e (totalPlayerWeight G.weight (playersUsing S e)) : ℝ)

/-- Definitional equality for `WeightedResourceCongestionGame.cost`. -/
theorem WeightedResourceCongestionGame.cost_def {N E : Type*}
    (G : WeightedResourceCongestionGame N E) (i : N) (S : N → Set E) :
    G.cost i S =
      ∑ᶠ e ∈ S i, (G.resourceCost e (totalPlayerWeight G.weight (playersUsing S e)) : ℝ) := by
  rfl

/-- Pure Nash equilibrium in a weighted resource congestion game `G`. -/
def WeightedResourceCongestionGame.IsPureNashEquilibrium {N E : Type*} [DecidableEq N]
    (G : WeightedResourceCongestionGame N E) (S : N → Set E) : Prop :=
  IsNashEquilibriumOn G.strategies (fun i x ↦ OrderDual.toDual (G.cost i x)) S

/-- Definitional equality for `WeightedResourceCongestionGame.IsPureNashEquilibrium`. -/
theorem WeightedResourceCongestionGame.isPureNashEquilibrium_def {N E : Type*} [DecidableEq N]
    (G : WeightedResourceCongestionGame N E) (S : N → Set E) :
    G.IsPureNashEquilibrium S =
      IsNashEquilibriumOn G.strategies (fun i x ↦ OrderDual.toDual (G.cost i x)) S := by
  rfl

/-- Characterization of pure Nash equilibria in a weighted resource congestion game. -/
theorem WeightedResourceCongestionGame.isPureNashEquilibrium_iff {N E : Type*} [DecidableEq N]
    {G : WeightedResourceCongestionGame N E} {S : N → Set E} :
    G.IsPureNashEquilibrium S ↔
      (∀ i, S i ∈ G.strategies i) ∧
        ∀ i, ∀ B ∈ G.strategies i, G.cost i S ≤ G.cost i (Function.update S i B) :=
  isNashEquilibriumOn_iff

/-- Equivalence between pure Nash equilibria of `G : WeightedResourceCongestionGame N E` and
$1$-approximate cost pure Nash equilibria for `G.cost` on `G.strategies`. -/
theorem WeightedResourceCongestionGame.isPureNashEquilibrium_iff_isApproxCost_one {N E : Type*}
    [DecidableEq N] {G : WeightedResourceCongestionGame N E} {S : N → Set E} :
    G.IsPureNashEquilibrium S ↔ IsApproxCostNashEquilibriumOn G.strategies G.cost 1 S := by
  simp only [isPureNashEquilibrium_iff, isApproxCostNashEquilibriumOn_iff, one_mul]

/-- A player-specific congestion game over players `N` and resources `E`: each pair `(i, e)` has a
monotonically nondecreasing cost function `resourceCost i e : ℕ → ℝ≥0` of the unweighted congestion
load `congestionLoad S e`. -/
@[ext]
structure PlayerSpecificCongestionGame (N E : Type*) where
  /-- Feasible resource-subset strategies available to each player. -/
  strategies : N → Set (Set E)
  /-- Every player possesses at least one feasible strategy. -/
  strategies_nonempty : ∀ i, (strategies i).Nonempty
  /-- Player-specific resource cost function `c_{i,e} : ℕ → ℝ≥0`. -/
  resourceCost : N → E → ℕ → ℝ≥0
  /-- Every player-specific resource cost function is monotonically nondecreasing. -/
  resourceCost_mono : ∀ i e, Monotone (resourceCost i e)

/-- Cost imposed on player `i` in a player-specific congestion game `G` under profile `S`. -/
noncomputable def PlayerSpecificCongestionGame.cost {N E : Type*}
    (G : PlayerSpecificCongestionGame N E) (i : N) (S : N → Set E) : ℝ :=
  ∑ᶠ e ∈ S i, (G.resourceCost i e (congestionLoad S e) : ℝ)

/-- Definitional equality for `PlayerSpecificCongestionGame.cost`. -/
theorem PlayerSpecificCongestionGame.cost_def {N E : Type*}
    (G : PlayerSpecificCongestionGame N E) (i : N) (S : N → Set E) :
    G.cost i S = ∑ᶠ e ∈ S i, (G.resourceCost i e (congestionLoad S e) : ℝ) := by
  rfl

/-- Pure Nash equilibrium in a player-specific congestion game `G`. -/
def PlayerSpecificCongestionGame.IsPureNashEquilibrium {N E : Type*} [DecidableEq N]
    (G : PlayerSpecificCongestionGame N E) (S : N → Set E) : Prop :=
  IsNashEquilibriumOn G.strategies (fun i x ↦ OrderDual.toDual (G.cost i x)) S

/-- Definitional equality for `PlayerSpecificCongestionGame.IsPureNashEquilibrium`. -/
theorem PlayerSpecificCongestionGame.isPureNashEquilibrium_def {N E : Type*} [DecidableEq N]
    (G : PlayerSpecificCongestionGame N E) (S : N → Set E) :
    G.IsPureNashEquilibrium S =
      IsNashEquilibriumOn G.strategies (fun i x ↦ OrderDual.toDual (G.cost i x)) S := by
  rfl

/-- Characterization of pure Nash equilibria in a player-specific congestion game. -/
theorem PlayerSpecificCongestionGame.isPureNashEquilibrium_iff {N E : Type*} [DecidableEq N]
    {G : PlayerSpecificCongestionGame N E} {S : N → Set E} :
    G.IsPureNashEquilibrium S ↔
      (∀ i, S i ∈ G.strategies i) ∧
        ∀ i, ∀ B ∈ G.strategies i, G.cost i S ≤ G.cost i (Function.update S i B) :=
  isNashEquilibriumOn_iff

/-- Equivalence between pure Nash equilibria of `G : PlayerSpecificCongestionGame N E` and
$1$-approximate cost pure Nash equilibria for `G.cost` on `G.strategies`. -/
theorem PlayerSpecificCongestionGame.isPureNashEquilibrium_iff_isApproxCost_one {N E : Type*}
    [DecidableEq N] {G : PlayerSpecificCongestionGame N E} {S : N → Set E} :
    G.IsPureNashEquilibrium S ↔ IsApproxCostNashEquilibriumOn G.strategies G.cost 1 S := by
  simp only [isPureNashEquilibrium_iff, isApproxCostNashEquilibriumOn_iff, one_mul]

/-! ### Rosenthal's Exact Potential Theorem for Classical Congestion Games -/

section Rosenthal

variable {N E : Type*}

private lemma sum_Icc_succ_sub (f : ℕ → ℝ) (k : ℕ) :
    (∑ m ∈ Finset.Icc 1 (k + 1), f m) - (∑ m ∈ Finset.Icc 1 k, f m) = f (k + 1) := by
  have h : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [h, Finset.sum_insert (by simp)]
  ring

private lemma finsum_mem_eq_sum_indicator [Fintype E] (B : Set E) (f : E → ℝ) :
    (∑ᶠ e ∈ B, f e) = ∑ e : E, Set.indicator B f e := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite B)]
  have hsub : (Set.toFinite B).toFinset ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    exact (Set.indicator_of_mem ((Set.Finite.mem_toFinset _).mp he) f).symm
  · intro e _ he
    have heB : e ∉ B := fun h ↦ he ((Set.Finite.mem_toFinset _).mpr h)
    exact Set.indicator_of_notMem heB f

/-- On finite player and resource sets, the negated Rosenthal potential `-G.rosenthalPotential` is
an exact Monderer–Shapley potential for the negated costs `-G.cost` on `G.strategies`. -/
theorem CongestionGame.isExactPotentialOn_neg_cost_rosenthalPotential [Finite N] [Finite E]
    [DecidableEq N] (G : CongestionGame N E) :
    IsExactPotentialOn G.strategies (fun i S ↦ -G.cost i S) (fun S ↦ -G.rosenthalPotential S) := by
  classical
  cases nonempty_fintype E
  rw [isExactPotentialOn_iff]
  intro S _ i B _
  suffices h : G.cost i (Function.update S i B) - G.cost i S =
      G.rosenthalPotential (Function.update S i B) - G.rosenthalPotential S by linarith
  rw [CongestionGame.cost_def, CongestionGame.cost_def, Function.update_self,
    finsum_mem_eq_sum_indicator, finsum_mem_eq_sum_indicator,
    CongestionGame.rosenthalPotential_def, CongestionGame.rosenthalPotential_def,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hB : e ∈ B <;> by_cases hS : e ∈ S i
  · have hload := congestionLoad_update_of_mem_of_mem (S := S) (i := i) hS hB
    simp [hB, hS, hload]
  · have hload := congestionLoad_update_of_notMem_of_mem (S := S) (i := i) hS hB
    rw [Set.indicator_of_mem hB, Set.indicator_of_notMem hS, sub_zero, hload]
    exact (sum_Icc_succ_sub (fun k ↦ (G.resourceCost e k : ℝ)) (congestionLoad S e)).symm
  · have hload := congestionLoad_update_of_mem_of_notMem (S := S) (i := i) hS hB
    rw [Set.indicator_of_notMem hB, Set.indicator_of_mem hS, zero_sub]
    have hstep := sum_Icc_succ_sub (fun k ↦ (G.resourceCost e k : ℝ))
      (congestionLoad (Function.update S i B) e)
    rw [hload] at hstep
    linarith
  · have hload := congestionLoad_update_of_notMem_of_notMem (S := S) (i := i) hS hB
    simp [hB, hS, hload]

/-- Rosenthal's theorem: every classical congestion game on finite player and resource sets
possesses a pure Nash equilibrium. -/
theorem CongestionGame.exists_isPureNashEquilibrium [Finite N] [Finite E] [DecidableEq N]
    (G : CongestionGame N E) :
    ∃ S, G.IsPureNashEquilibrium S := by
  classical
  have hne : (Set.pi Set.univ G.strategies).Nonempty :=
    ⟨fun i ↦ (G.strategies_nonempty i).some, fun i _ ↦ (G.strategies_nonempty i).some_mem⟩
  let Ω := (Set.toFinite (Set.pi Set.univ G.strategies)).toFinset
  have hΩ : Ω.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, (Set.Finite.mem_toFinset _).mpr hx⟩
  obtain ⟨S, hSΩ, hSmin⟩ := Ω.exists_min_image G.rosenthalPotential hΩ
  have hSmem : S ∈ Set.pi Set.univ G.strategies := (Set.Finite.mem_toFinset _).mp hSΩ
  refine ⟨S, G.isPureNashEquilibrium_iff_isNashEquilibriumOn_neg.mpr ?_⟩
  refine G.isExactPotentialOn_neg_cost_rosenthalPotential.isNashEquilibriumOn_of_isMaxOn hSmem ?_
  intro x hx
  have hxΩ : x ∈ Ω := (Set.Finite.mem_toFinset _).mpr hx
  exact neg_le_neg (hSmin x hxΩ)

end Rosenthal

/-! ### Concrete Examples and Non-Matroid Weighted Counterexample -/

section CounterexampleAndWitnesses

/-- Concrete two-player classical congestion game possessing a pure Nash equilibrium. -/
theorem exists_nontrivial_congestionGame_isPureNashEquilibrium :
    ∃ (G : CongestionGame (Fin 2) (Fin 2)) (S : Fin 2 → Set (Fin 2)),
      G.IsPureNashEquilibrium S := by
  let G : CongestionGame (Fin 2) (Fin 2) :=
    { strategies := fun _ ↦ {{0}, {1}}
      strategies_nonempty := fun _ ↦ ⟨{0}, by simp⟩
      resourceCost := fun _ k ↦ (k : ℝ≥0) }
  obtain ⟨S, hS⟩ := G.exists_isPureNashEquilibrium
  exact ⟨G, S, hS⟩

/-- Ackermann–Röglin–Vöcking non-matroid counterexample: there exists a finite two-player weighted
resource congestion game on four resources with monotonically nondecreasing resource costs (where
one player's strategy family `{{0, 3}, {1, 2}}` violates the matroid exchange axiom) that possesses
no pure Nash equilibrium. -/
theorem exists_weightedResourceCongestionGame_not_exists_isPureNashEquilibrium :
    ∃ G : WeightedResourceCongestionGame (Fin 2) (Fin 4),
      ¬ ∃ S, G.IsPureNashEquilibrium S := by
  let S₀ : Set (Set (Fin 4)) := {{1}, {2}}
  let S₁ : Set (Set (Fin 4)) := {{0, 3}, {1, 2}}
  let c : Fin 4 → ℝ≥0 → ℝ≥0
    | 0, _ => 9
    | 1, x => if x ≤ 1 then 1 else 10
    | 2, x => 3 * x
    | 3, _ => 8
  have hc : ∀ e : Fin 4, Monotone (c e) := by
    intro e x y hxy
    fin_cases e
    · exact le_rfl
    · simp only [c]
      by_cases h1 : x ≤ 1 <;> by_cases h2 : y ≤ 1 <;> simp only [h1, h2, ↓reduceIte]
      · exact le_rfl
      · norm_num
      · exact absurd (le_trans hxy h2) h1
      · exact le_rfl
    · simp only [c]
      exact mul_le_mul_of_nonneg_left hxy (by norm_num)
    · exact le_rfl
  let G : WeightedResourceCongestionGame (Fin 2) (Fin 4) :=
    { strategies := ![S₀, S₁]
      strategies_nonempty := fun i ↦ by fin_cases i <;> exact ⟨_, Or.inl rfl⟩
      weight := ![1, 2]
      resourceCost := c
      resourceCost_mono := hc }
  refine ⟨G, ?_⟩
  rintro ⟨S, hS⟩
  classical
  rw [WeightedResourceCongestionGame.isPureNashEquilibrium_iff] at hS
  obtain ⟨hmem, hopt⟩ := hS
  have h0 : S 0 = {1} ∨ S 0 = {2} := by simpa [G, S₀] using hmem 0
  have h1 : S 1 = {0, 3} ∨ S 1 = {1, 2} := by simpa [G, S₁] using hmem 1
  have hcost_eval : ∀ (A B : Set (Fin 4)) (i : Fin 2),
      G.cost i ![A, B] = ∑ e : Fin 4,
        Set.indicator (![A, B] i)
          (fun e ↦ (c e ((if e ∈ A then 1 else 0) + (if e ∈ B then 2 else 0)) : ℝ)) e := by
    intro A B i
    rw [WeightedResourceCongestionGame.cost_def, finsum_mem_eq_sum_indicator]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases he : e ∈ (![A, B] i)
    · rw [Set.indicator_of_mem he, Set.indicator_of_mem he]
      dsimp only [G]
      congr 1
      congr 1
      rw [totalPlayerWeight_def, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
      have hsum :
          ∑ j ∈ (Set.toFinite (playersUsing ![A, B] e)).toFinset, (![1, 2] : Fin 2 → ℝ≥0) j =
            ∑ j : Fin 2,
              if j ∈ playersUsing ![A, B] e then (![1, 2] : Fin 2 → ℝ≥0) j else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp
      rw [hsum, Fin.sum_univ_two]
      by_cases hA : e ∈ A <;> by_cases hB : e ∈ B <;> simp [playersUsing, hA, hB]
    · rw [Set.indicator_of_notMem he, Set.indicator_of_notMem he]
  have hS_eq : S = ![S 0, S 1] := by
    ext i
    fin_cases i <;> rfl
  rcases h0 with hS0 | hS0 <;> rcases h1 with hS1 | hS1
  · have hdev := hopt 1 {1, 2} (by simp [G, S₁])
    have hupd : Function.update S 1 ({1, 2} : Set (Fin 4)) = ![{1}, {1, 2}] := by
      ext j; fin_cases j <;> simp [hS0]
    rw [hupd, hS_eq, hS0, hS1, hcost_eval, hcost_eval,
      Fin.sum_univ_four, Fin.sum_univ_four] at hdev
    norm_num [c] at hdev
  · have hdev := hopt 0 {2} (by simp [G, S₀])
    have hupd : Function.update S 0 ({2} : Set (Fin 4)) = ![{2}, {1, 2}] := by
      ext j; fin_cases j <;> simp [hS1]
    rw [hupd, hS_eq, hS0, hS1, hcost_eval, hcost_eval,
      Fin.sum_univ_four, Fin.sum_univ_four] at hdev
    norm_num [c] at hdev
  · have hdev := hopt 0 {1} (by simp [G, S₀])
    have hupd : Function.update S 0 ({1} : Set (Fin 4)) = ![{1}, {0, 3}] := by
      ext j; fin_cases j <;> simp [hS1]
    rw [hupd, hS_eq, hS0, hS1, hcost_eval, hcost_eval,
      Fin.sum_univ_four, Fin.sum_univ_four] at hdev
    norm_num [c] at hdev
  · have hdev := hopt 1 {0, 3} (by simp [G, S₁])
    have hupd : Function.update S 1 ({0, 3} : Set (Fin 4)) = ![{2}, {0, 3}] := by
      ext j; fin_cases j <;> simp [hS0]
    rw [hupd, hS_eq, hS0, hS1, hcost_eval, hcost_eval,
      Fin.sum_univ_four, Fin.sum_univ_four] at hdev
    norm_num [c] at hdev

end CounterexampleAndWitnesses

end GameTheory
