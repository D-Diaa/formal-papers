module

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Crypto.Primitives.PRF.MultiKey
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Sources
public import CslibFrontier.Languages.Probabilistic.Sharing
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Probability.Uniform
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

/-!
# General `(n, t)` Replicated / CNF Secret Sharing, Local Multiplication, and PRSS/PRZS

This module formalizes Ito–Saito–Nishizeki (1987) CNF / replicated secret sharing over arbitrary
monotone access structures `A : AccessStructure Party`, its `(n, t)` threshold specialization
with zero-communication local multiplication for `2 * t < n`, and Cramer–Damgård–Ishai (2005)
non-interactive Pseudorandom Secret Sharing (PRSS) and Pseudorandom Zero-Sharing (PRZS) reduced
to finite PRF security (`Cslib.Crypto.PRF.advantage`).

## Main definitions

* `maxUnqual`, `maxUnqualNotMem`, `visibleShares`, `hiddenShares`: maximal unqualified coalitions
  `T` of `A` and their party/coalition visibility partitions.
* `ReplicatedKey`, `ReplicatedShare`, `replicatedAllShares`, `replicatedShareOfAdditive`,
  `replicatedShare`, `replicatedReconstruct`, `replicatedAccessScheme`,
  `replicatedUniformAccessScheme`: the CNF / replicated secret-sharing construction over any
  additive commutative group `G`, complementing the DNF construction in
  `CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Generic`.
* `rssMulOwner`, `rssLocalMulShare`: canonical zero-communication local multiplication of two
  `(n, t)` replicated sharings over a commutative ring `R` when `2 * t < n`.
* `prssShare`, `prssSecret`, `prssRealExperiment`, `prssIdealExperiment`, `prssAdvantage`,
  `prssReduction`: non-interactive PRSS over general monotone access structures.
* `przsShare`, `przsThresholdWeights`, `zeroSumSubgroup`, `przsRealExperiment`,
  `przsIdealExperiment`, `przsAdvantage`, `przsReduction`: non-interactive PRZS over any additive
  group `G` with zero-sum weights supported outside each `T ∈ maxUnqual A`.

## Main results

* `exists_maxUnqual_superset`, `exists_not_mem_of_authorized`, `maxUnqual_nonempty`,
  `authorized_iff_forall_maxUnqual`, `mem_maxUnqual_iff_dual_isMinimalAuthorized`:
  combinatorial characterization of maximal unqualified sets and duality with minimal authorized
  sets of `A.dual`.
* `replicatedReconstruct_share`: exact deterministic reconstruction for every authorized coalition.
* `replicatedUniform_visibleSharesDist_eq`, `replicatedUniform_viewDist_eq`,
  `replicatedUniform_singleParty_viewDist_eq`: exact unqualified perfect privacy and uniform
  visible-share distribution under uniform pads.
* `replicated_shareSize_eq`, `replicated_shareAlphabet_card`: exact total and per-party share
  counts.
* `maxUnqual_threshold_eq_powersetCard`, `maxUnqual_threshold_card`,
  `replicated_threshold_partyShare_card`, `hiddenShares_threshold_card`: threshold `(n, t)`
  specialization yielding `Nat.choose n t` total shares, `Nat.choose (n - 1) t` shares per party,
  and `Nat.choose (n - B.card) (t - B.card)` hidden sets for `|B| ≤ t`.
* `rss_local_mul_of_two_mul_lt`, `rss_local_mul_replicatedShare`: exact zero-communication `(n, n)`
  additive sharing of `x * y` when `2 * t < n`.
* `prss_advantage_le`, `prss_threshold_advantage_le_single`: multi-key hybrid reduction of PRSS
  security to `Cslib.Crypto.PRF.advantage` in `|(hiddenShares A B)|` hops (`1` hop when `|B| = t`).
* `przs_sum_eq_zero`, `przs_advantage_le`, `przs_threshold_advantage_le_single`,
  `przsThreshold_ideal_eq_uniformZeroSum`: exact zero-sum identity, `|(hiddenShares A B)|`-hop
  hybrid PRF reduction (`1` hop when `|B| = t`), and exact uniformity over `zeroSumSubgroup B G`
  when `n = t + 2` and `|B| = t`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* M. Ito, A. Saito, and T. Nishizeki, *Secret Sharing Scheme Realizing General Access Structure*,
  Proceedings of IEEE Global Telecommunications Conference (GLOBECOM '87), 1987, pp. 99–102;
  journal version *Multiple assignment scheme for sharing secret*, Journal of Cryptology 6(1),
  1993, pp. 15–20, doi:10.1007/BF02620229.
* R. Cramer, I. Damgård, and Y. Ishai, *Share Conversion, Pseudorandom Secret-Sharing and
  Applications to Secure Computation*, Theory of Cryptography Conference (TCC '05),
  LNCS 3378, 2005, pp. 342–362, doi:10.1007/978-3-540-30576-7_19.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.SecretSharing

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF
open scoped NNReal

/-! ## Section 1: Maximal Unqualified Sets -/

section MaximalUnqualified

variable {Party : Type*} [Fintype Party] [DecidableEq Party]

/-- The finite set of maximal unqualified coalitions of a monotone access structure `A`:
sets `T` that are unauthorized while every strict superset `insert i T` (`i ∉ T`) is authorized. -/
@[expose] def maxUnqual (A : AccessStructure Party) [DecidablePred A.authorized] :
    Finset (Finset Party) :=
  Finset.univ.filter fun T => ¬ A.authorized T ∧ ∀ i : Party, i ∉ T → A.authorized (insert i T)

/-- Membership in `maxUnqual A` expressed via single-party insertion. -/
theorem mem_maxUnqual_iff_insert (A : AccessStructure Party) [DecidablePred A.authorized]
    (T : Finset Party) :
    T ∈ maxUnqual A ↔ ¬ A.authorized T ∧ ∀ i : Party, i ∉ T → A.authorized (insert i T) := by
  simp [maxUnqual]

/-- Membership in `maxUnqual A`: `T` is unauthorized and every proper superset of `T` is
authorized. -/
@[simp]
theorem mem_maxUnqual (A : AccessStructure Party) [DecidablePred A.authorized]
    (T : Finset Party) :
    T ∈ maxUnqual A ↔ ¬ A.authorized T ∧ ∀ T' : Finset Party, T ⊂ T' → A.authorized T' := by
  rw [mem_maxUnqual_iff_insert]
  constructor
  · rintro ⟨hT, hins⟩
    refine ⟨hT, fun T' hss => ?_⟩
    obtain ⟨i, hiT', hiT⟩ := Finset.exists_of_ssubset hss
    exact A.mono (Finset.insert_subset hiT' hss.subset) (hins i hiT)
  · rintro ⟨hT, hsup⟩
    exact ⟨hT, fun i hi => hsup (insert i T) (Finset.ssubset_insert hi)⟩

/-- `maxUnqual A` forms an antichain under inclusion. -/
theorem maxUnqual_eq_of_subset (A : AccessStructure Party) [DecidablePred A.authorized]
    {T₁ T₂ : Finset Party} (h₁ : T₁ ∈ maxUnqual A) (h₂ : T₂ ∈ maxUnqual A) (hsub : T₁ ⊆ T₂) :
    T₁ = T₂ := by
  by_contra hne
  exact ((mem_maxUnqual A T₂).mp h₂).1
    (((mem_maxUnqual A T₁).mp h₁).2 T₂ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩))

/-- Every unauthorized coalition `B` is contained in some maximal unqualified coalition
`T ∈ maxUnqual A`. -/
theorem exists_maxUnqual_superset (A : AccessStructure Party) [DecidablePred A.authorized]
    {B : Finset Party} (hB : ¬ A.authorized B) :
    ∃ T ∈ maxUnqual A, B ⊆ T := by
  let S : Finset (Finset Party) := Finset.univ.filter fun T => B ⊆ T ∧ ¬ A.authorized T
  have hS : S.Nonempty := ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ B, Finset.Subset.rfl, hB⟩⟩
  obtain ⟨T, hTS, hmax⟩ := Finset.exists_max_image S Finset.card hS
  obtain ⟨_, hBT, hTunauth⟩ := Finset.mem_filter.mp hTS
  refine ⟨T, (mem_maxUnqual A T).mpr ⟨hTunauth, fun T' hTT' => ?_⟩, hBT⟩
  by_contra hT'unauth
  have hT'S : T' ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ T', hBT.trans hTT'.subset, hT'unauth⟩
  exact not_lt_of_ge (hmax T' hT'S) (Finset.card_lt_card hTT')

/-- Every authorized coalition `S` contains at least one party outside every maximal unqualified
coalition `T ∈ maxUnqual A`. -/
theorem exists_not_mem_of_authorized (A : AccessStructure Party) [DecidablePred A.authorized]
    {S : Finset Party} (hS : A.authorized S) :
    ∀ T ∈ maxUnqual A, ∃ i ∈ S, i ∉ T := by
  intro T hT
  by_contra! hsub
  exact ((mem_maxUnqual A T).mp hT).1 (A.mono hsub hS)

/-- If the empty coalition is unauthorized, then `maxUnqual A` is nonempty. -/
theorem maxUnqual_nonempty (A : AccessStructure Party) [DecidablePred A.authorized]
    (hempty : ¬ A.authorized ∅) :
    (maxUnqual A).Nonempty := by
  obtain ⟨T, hT, _⟩ := exists_maxUnqual_superset A hempty
  exact ⟨T, hT⟩

/-- CNF characterization of authorization: `S` is authorized if and only if it is not contained
in any maximal unqualified coalition `T ∈ maxUnqual A`. -/
theorem authorized_iff_forall_maxUnqual (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) :
    A.authorized S ↔ ∀ T ∈ maxUnqual A, ∃ i ∈ S, i ∉ T := by
  constructor
  · exact exists_not_mem_of_authorized A
  · intro h
    by_contra hS
    obtain ⟨T, hT, hST⟩ := exists_maxUnqual_superset A hS
    obtain ⟨i, hiS, hiT⟩ := h T hT
    exact hiT (hST hiS)

/-- Duality correspondence: `T` is a maximal unqualified set of `A` if and only if its complement
`Finset.univ \ T` is a minimal authorized set of `A.dual`. -/
theorem mem_maxUnqual_iff_dual_isMinimalAuthorized (A : AccessStructure Party)
    [DecidablePred A.authorized] (T : Finset Party) :
    T ∈ maxUnqual A ↔ A.dual.IsMinimalAuthorized (Finset.univ \ T) := by
  rw [mem_maxUnqual, AccessStructure.IsMinimalAuthorized, AccessStructure.dual_authorized_iff,
    Finset.sdiff_sdiff_eq_self (Finset.subset_univ T)]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro hsup U hU hUauth
    rw [AccessStructure.dual_authorized_iff] at hUauth
    have hss : T ⊂ Finset.univ \ U := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hxT => Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ x, fun hxU => (Finset.mem_sdiff.mp (hU.subset hxU)).2 hxT⟩, fun heq => ?_⟩
      apply hU.ne
      have hcomp : Finset.univ \ T = U := by
        rw [heq, Finset.sdiff_sdiff_eq_self (Finset.subset_univ U)]
      exact hcomp.symm
    exact hUauth (hsup (Finset.univ \ U) hss)
  · intro hmin T' hT'
    have hss : Finset.univ \ T' ⊂ Finset.univ \ T := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl hT'.subset, fun heq => ?_⟩
      apply hT'.ne
      have h1 := congrArg (fun X => Finset.univ \ X) heq
      simpa only [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using h1.symm
    have hnot := hmin (Finset.univ \ T') hss
    rw [AccessStructure.dual_authorized_iff,
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ T')] at hnot
    exact not_not.mp hnot

/-- Maximal unqualified coalitions not containing party `i`: the index set of additive shares
held by party `i` in CNF / replicated secret sharing. -/
@[expose] def maxUnqualNotMem (A : AccessStructure Party) [DecidablePred A.authorized]
    (i : Party) : Finset (Finset Party) :=
  (maxUnqual A).filter (i ∉ ·)

@[simp]
theorem mem_maxUnqualNotMem (A : AccessStructure Party) [DecidablePred A.authorized]
    (i : Party) (T : Finset Party) :
    T ∈ maxUnqualNotMem A i ↔ T ∈ maxUnqual A ∧ i ∉ T := by simp [maxUnqualNotMem]

/-- Maximal unqualified sets visible to coalition `B` (`¬ B ⊆ T`). -/
@[expose] def visibleShares (A : AccessStructure Party) [DecidablePred A.authorized]
    (B : Finset Party) : Finset (Finset Party) := (maxUnqual A).filter fun T => ¬ B ⊆ T

@[simp]
theorem mem_visibleShares (A : AccessStructure Party) [DecidablePred A.authorized]
    (B T : Finset Party) : T ∈ visibleShares A B ↔ T ∈ maxUnqual A ∧ ¬ B ⊆ T := by
  simp [visibleShares]

/-- A maximal unqualified set `T` is visible to `B` iff some party `i ∈ B` satisfies `i ∉ T`. -/
theorem mem_visibleShares_iff_exists (A : AccessStructure Party) [DecidablePred A.authorized]
    (B T : Finset Party) : T ∈ visibleShares A B ↔ T ∈ maxUnqual A ∧ ∃ i ∈ B, i ∉ T := by
  simp [visibleShares, Finset.not_subset]

/-- Maximal unqualified sets hidden from coalition `B` (`B ⊆ T`). -/
@[expose] def hiddenShares (A : AccessStructure Party) [DecidablePred A.authorized]
    (B : Finset Party) : Finset (Finset Party) := (maxUnqual A).filter (B ⊆ ·)

@[simp]
theorem mem_hiddenShares (A : AccessStructure Party) [DecidablePred A.authorized]
    (B T : Finset Party) : T ∈ hiddenShares A B ↔ T ∈ maxUnqual A ∧ B ⊆ T := by simp [hiddenShares]

/-- Every unauthorized coalition `B` has at least one hidden maximal unqualified set. -/
theorem hiddenShares_nonempty (A : AccessStructure Party) [DecidablePred A.authorized]
    {B : Finset Party} (hB : ¬ A.authorized B) : (hiddenShares A B).Nonempty :=
  let ⟨T, hT, hBT⟩ := exists_maxUnqual_superset A hB
  ⟨T, (mem_hiddenShares A B T).mpr ⟨hT, hBT⟩⟩

/-- `visibleShares A B` and `hiddenShares A B` are disjoint. -/
theorem disjoint_visibleShares_hiddenShares (A : AccessStructure Party)
    [DecidablePred A.authorized] (B : Finset Party) :
    Disjoint (visibleShares A B) (hiddenShares A B) :=
  Finset.disjoint_left.mpr fun T hv hh =>
    ((mem_visibleShares A B T).mp hv).2 ((mem_hiddenShares A B T).mp hh).2

/-- `visibleShares A B` and `hiddenShares A B` partition `maxUnqual A`. -/
theorem visibleShares_union_hiddenShares (A : AccessStructure Party)
    [DecidablePred A.authorized] (B : Finset Party) :
    visibleShares A B ∪ hiddenShares A B = maxUnqual A := by
  ext T; simp only [Finset.mem_union, mem_visibleShares, mem_hiddenShares]; tauto

end MaximalUnqualified

/-! ## Section 2: CNF / Replicated Secret Sharing (Ito–Saito–Nishizeki 1987) -/

section ReplicatedScheme

variable {Party : Type*} [Fintype Party] [DecidableEq Party]

/-- Key (randomness) space for CNF / replicated secret sharing over `A` and group `G`:
`(maxUnqual A).card - 1` free additive pads in `G`. -/
abbrev ReplicatedKey (A : AccessStructure Party) [DecidablePred A.authorized] (G : Type*) :
    Type _ :=
  Fin ((maxUnqual A).card - 1) → G

/-- Share type for party `i` in CNF / replicated secret sharing: one group element per maximal
unqualified set `T ∈ maxUnqual A` with `i ∉ T`. -/
abbrev ReplicatedShare (A : AccessStructure Party) [DecidablePred A.authorized]
    (G : Type*) (i : Party) : Type _ :=
  (T : maxUnqualNotMem A i) → G

/-- Assign replicated party shares from an explicit additive sharing `shares : maxUnqual A → G`:
party `i` receives `shares T` for every `T ∈ maxUnqual A` with `i ∉ T`. -/
@[expose] def replicatedShareOfAdditive (A : AccessStructure Party) [DecidablePred A.authorized]
    {G : Type*} (shares : maxUnqual A → G) (i : Party) : ReplicatedShare A G i :=
  fun T => shares ⟨T.1, ((mem_maxUnqualNotMem A i T.1).mp T.2).1⟩

/-- The full vector of additive shares `r_T : G` (`T ∈ maxUnqual A`) generated from randomness
`r : ReplicatedKey A G` and `secret : G`, summing to `secret`. -/
@[expose] noncomputable def replicatedAllShares (A : AccessStructure Party)
    [DecidablePred A.authorized] {G : Type*} [AddCommGroup G]
    (r : ReplicatedKey A G) (secret : G) (T : maxUnqual A) : G :=
  Cslib.ProbComp.completeShares (maxUnqual A).card secret r ((maxUnqual A).equivFin T)

/-- The additive shares `replicatedAllShares A r secret` sum to `secret` whenever
`¬ A.authorized ∅`. -/
theorem sum_replicatedAllShares (A : AccessStructure Party) [DecidablePred A.authorized]
    {G : Type*} [AddCommGroup G] (hempty : ¬ A.authorized ∅)
    (r : ReplicatedKey A G) (secret : G) :
    ∑ T : maxUnqual A, replicatedAllShares A r secret T = secret := by
  have hne : (maxUnqual A).Nonempty := maxUnqual_nonempty A hempty
  have : NeZero (maxUnqual A).card := ⟨(Finset.card_pos.mpr hne).ne'⟩
  simp only [replicatedAllShares]
  rw [Equiv.sum_comp (maxUnqual A).equivFin
    (Cslib.ProbComp.completeShares (maxUnqual A).card secret r),
    Cslib.ProbComp.sum_completeShares]

/-- `replicatedAllShares` is additively homomorphic in `(r, secret)`. -/
theorem replicatedAllShares_add (A : AccessStructure Party) [DecidablePred A.authorized]
    {G : Type*} [AddCommGroup G] (r₁ r₂ : ReplicatedKey A G) (secret₁ secret₂ : G)
    (T : maxUnqual A) :
    replicatedAllShares A (r₁ + r₂) (secret₁ + secret₂) T =
      replicatedAllShares A r₁ secret₁ T + replicatedAllShares A r₂ secret₂ T := by
  simp only [replicatedAllShares]
  exact congrFun (Cslib.ProbComp.completeShares_add (maxUnqual A).card secret₁ secret₂ r₁ r₂) _

/-- CNF / replicated sharing map: split `secret` additively across `maxUnqual A` and give party `i`
all shares `r_T` with `i ∉ T`. -/
@[expose] noncomputable def replicatedShare (A : AccessStructure Party)
    [DecidablePred A.authorized] {G : Type*} [AddCommGroup G]
    (r : ReplicatedKey A G) (secret : G) (i : Party) : ReplicatedShare A G i :=
  replicatedShareOfAdditive A (replicatedAllShares A r secret) i

/-- `replicatedShare` is additively homomorphic in `(r, secret)`. -/
theorem replicatedShare_add (A : AccessStructure Party) [DecidablePred A.authorized]
    {G : Type*} [AddCommGroup G] (r₁ r₂ : ReplicatedKey A G) (secret₁ secret₂ : G) (i : Party) :
    replicatedShare A (r₁ + r₂) (secret₁ + secret₂) i =
      replicatedShare A r₁ secret₁ i + replicatedShare A r₂ secret₂ i := by
  ext T
  exact replicatedAllShares_add A r₁ r₂ secret₁ secret₂ _

/-- Reconstruction map for CNF / replicated secret sharing: for an authorized coalition `s`, each
`T ∈ maxUnqual A` misses at least one party `i ∈ s`, so `s` collects `r_T` from a canonical holder
and sums over `T ∈ maxUnqual A`; unauthorized coalitions return `0`. -/
@[expose] noncomputable def replicatedReconstruct (A : AccessStructure Party)
    [DecidablePred A.authorized] {G : Type*} [AddCommGroup G]
    (s : Finset Party) (v : (i : s) → ReplicatedShare A G i.1) : G :=
  if hs : A.authorized s then
    ∑ T : maxUnqual A,
      let hex := exists_not_mem_of_authorized A hs T.1 T.2
      let i : Party := Classical.choose hex
      have hi : i ∈ s ∧ i ∉ T.1 := Classical.choose_spec hex
      v ⟨i, hi.1⟩ ⟨T.1, (mem_maxUnqualNotMem A i T.1).mpr ⟨T.2, hi.2⟩⟩
  else
    0

/-- Reconstruction from any explicit additive sharing `shares : maxUnqual A → G` recovers
`∑ T, shares T` for every authorized coalition `s`. -/
theorem replicatedReconstruct_ofAdditive (A : AccessStructure Party) [DecidablePred A.authorized]
    {G : Type*} [AddCommGroup G] (shares : maxUnqual A → G) {s : Finset Party}
    (hs : A.authorized s) :
    replicatedReconstruct A s (fun i => replicatedShareOfAdditive A shares i.1) =
      ∑ T : maxUnqual A, shares T := by
  simp [replicatedReconstruct, replicatedShareOfAdditive, hs]

/-- **Exact authorized reconstruction**: for every key `r`, secret `secret`, and authorized
coalition `s`, `replicatedReconstruct` recovers `secret` exactly. -/
theorem replicatedReconstruct_share (A : AccessStructure Party) [DecidablePred A.authorized]
    {G : Type*} [AddCommGroup G] (hempty : ¬ A.authorized ∅)
    (r : ReplicatedKey A G) (secret : G) {s : Finset Party} (hs : A.authorized s) :
    replicatedReconstruct A s (fun i => replicatedShare A r secret i.1) = secret := by
  simp only [replicatedShare]
  rw [replicatedReconstruct_ofAdditive A _ hs]
  exact sum_replicatedAllShares A hempty r secret

/-- Deterministic replication map from the distinct shares visible to coalition `B` to `B`'s full
party-indexed view `(i : B) → ReplicatedShare A G i.1`. -/
@[expose] def replicateView (A : AccessStructure Party) [DecidablePred A.authorized]
    {G : Type*} (B : Finset Party) (vis : (T : visibleShares A B) → G) :
    (i : B) → ReplicatedShare A G i.1 :=
  fun i T =>
    have hT := (mem_maxUnqualNotMem A i.1 T.1).mp T.2
    vis ⟨T.1, (mem_visibleShares_iff_exists A B T.1).mpr ⟨hT.1, i.1, i.2, hT.2⟩⟩

/-- Every coalition's view in `replicatedShare` factors through `replicateView` applied to its
visible shares. -/
theorem replicatedShare_view_eq_replicateView (A : AccessStructure Party)
    [DecidablePred A.authorized] {G : Type*} [AddCommGroup G]
    (r : ReplicatedKey A G) (secret : G) (B : Finset Party) :
    (fun i : B => replicatedShare A r secret i.1) =
      replicateView A B (fun T : visibleShares A B =>
        replicatedAllShares A r secret ⟨T.1, ((mem_visibleShares A B T.1).mp T.2).1⟩) :=
  rfl

/-- Key-shift lemma for replicated secret sharing: for any unauthorized coalition `B`, any two
secrets `m₀, m₁`, and any desired shift `c` on the visible shares of `B`, there is a key offset `δ`
shifting the visible shares of `(r, m₀)` by `c` into those of `(r + δ, m₁)`, using a hidden
maximal unqualified set `T* ⊇ B` as a one-time pad. -/
private theorem exists_replicatedKey_shift (A : AccessStructure Party)
    [DecidablePred A.authorized] {G : Type*} [AddCommGroup G]
    {B : Finset Party} (hB : ¬ A.authorized B)
    (m₀ m₁ : G) (c : (T : visibleShares A B) → G) :
    ∃ δ : ReplicatedKey A G, ∀ r : ReplicatedKey A G,
      (fun T : visibleShares A B =>
        replicatedAllShares A (r + δ) m₁ ⟨T.1, ((mem_visibleShares A B T.1).mp T.2).1⟩) =
        (fun T : visibleShares A B =>
          replicatedAllShares A r m₀ ⟨T.1, ((mem_visibleShares A B T.1).mp T.2).1⟩) + c := by
  classical
  obtain ⟨Tstar, hTstar, hBTstar⟩ := exists_maxUnqual_superset A hB
  have hne : (maxUnqual A).Nonempty := ⟨Tstar, hTstar⟩
  have : NeZero (maxUnqual A).card := ⟨(Finset.card_pos.mpr hne).ne'⟩
  let e : maxUnqual A ≃ Fin (maxUnqual A).card := (maxUnqual A).equivFin
  let kstar : Fin (maxUnqual A).card := e ⟨Tstar, hTstar⟩
  let base (k : Fin (maxUnqual A).card) : G :=
    let T : maxUnqual A := e.symm k
    if h : T.1 ∈ visibleShares A B then c ⟨T.1, h⟩ else 0
  let target : Fin (maxUnqual A).card → G :=
    Function.update base kstar (m₁ - m₀ - ∑ k ∈ Finset.univ.erase kstar, base k)
  let δ : ReplicatedKey A G := Cslib.ProbComp.initOfShares (maxUnqual A).card target
  refine ⟨δ, fun r => ?_⟩
  ext ⟨T, hTvis⟩
  have hTmem : T ∈ maxUnqual A := ((mem_visibleShares A B T).mp hTvis).1
  have hTne : T ≠ Tstar := fun h => ((mem_visibleShares A B T).mp hTvis).2 (h ▸ hBTstar)
  have hm₁ : m₁ = m₀ + (m₁ - m₀) := (add_sub_cancel m₀ m₁).symm
  simp only [Pi.add_apply]
  conv_lhs => rw [hm₁, replicatedAllShares_add]
  congr 1
  have hsum : ∑ k : Fin (maxUnqual A).card, target k = m₁ - m₀ := by
    simp only [target]
    rw [Finset.sum_update_of_mem (Finset.mem_univ kstar), Finset.sdiff_singleton_eq_erase,
      sub_add_cancel]
  have hcomp : Cslib.ProbComp.completeShares (maxUnqual A).card (m₁ - m₀) δ = target :=
    Cslib.ProbComp.completeShares_initOfShares (maxUnqual A).card hsum
  change Cslib.ProbComp.completeShares (maxUnqual A).card (m₁ - m₀) δ (e ⟨T, hTmem⟩) = c ⟨T, hTvis⟩
  rw [hcomp]
  have hkne : e ⟨T, hTmem⟩ ≠ kstar := fun h => hTne (congrArg Subtype.val (e.injective h))
  simp only [target, Function.update_of_ne hkne, base, Equiv.symm_apply_apply, hTvis, ↓reduceDIte]

private theorem replicatedView_eq_of_not_authorized (A : AccessStructure Party)
    [DecidablePred A.authorized] {G : Type*} [AddCommGroup G]
    {P : PMF (ReplicatedKey A G)}
    (hP : P ∈ SourceClass.translationInvariant (ReplicatedKey A G))
    {B : Finset Party} (hB : ¬ A.authorized B) (m₀ m₁ : G) :
    AccessStructure.viewDistOf P (replicatedShare A) B m₀ =
      AccessStructure.viewDistOf P (replicatedShare A) B m₁ := by
  obtain ⟨δ, hδ⟩ := exists_replicatedKey_shift A hB m₀ m₁ 0
  refine AccessStructure.viewDistOf_eq_of_map_add_eq (hP δ) fun r => ?_
  rw [replicatedShare_view_eq_replicateView, replicatedShare_view_eq_replicateView]
  exact congrArg (replicateView A B) ((hδ r).trans (add_zero _)).symm

/-- **CNF / Replicated Secret Sharing (`replicatedAccessScheme`)** (Ito–Saito–Nishizeki 1987):
implements any monotone access structure `A` with `¬ A.authorized ∅` over any additive commutative
group `G` and translation-invariant key distributions. Use `replicatedUniformAccessScheme` for
finite groups. -/
@[expose] noncomputable def replicatedAccessScheme (A : AccessStructure Party)
    [DecidablePred A.authorized] (G : Type*) [AddCommGroup G] (hempty : ¬ A.authorized ∅) :
    AccessScheme G (ReplicatedKey A G) Party (ReplicatedShare A G) where
  access := A
  sources := SourceClass.translationInvariant (ReplicatedKey A G)
  share := replicatedShare A
  reconstruct := replicatedReconstruct A
  correct r secret _ hs := by exact replicatedReconstruct_share A hempty r secret hs
  view_indist _ hP _ hB := by exact replicatedView_eq_of_not_authorized A hP hB

@[simp]
theorem replicatedAccessScheme_access (A : AccessStructure Party) [DecidablePred A.authorized]
    (G : Type*) [AddCommGroup G] (hempty : ¬ A.authorized ∅) :
    (replicatedAccessScheme A G hempty).access = A :=
  rfl

/-- Canonical finite-group instance of CNF / replicated secret sharing with uniform additive
pads. -/
@[expose] noncomputable def replicatedUniformAccessScheme (A : AccessStructure Party)
    [DecidablePred A.authorized] (G : Type*) [AddCommGroup G] [Fintype G]
    (hempty : ¬ A.authorized ∅) :
    AccessScheme G (ReplicatedKey A G) Party (ReplicatedShare A G) :=
  (replicatedAccessScheme A G hempty).monoSources
    (Set.singleton_subset_iff.mpr
      (SourceClass.uniformOfFintype_mem_translationInvariant (ReplicatedKey A G)))

@[simp]
theorem replicatedUniformAccessScheme_access (A : AccessStructure Party)
    [DecidablePred A.authorized] (G : Type*) [AddCommGroup G] [Fintype G]
    (hempty : ¬ A.authorized ∅) :
    (replicatedUniformAccessScheme A G hempty).access = A :=
  rfl

/-- Under uniform pads, the distinct additive shares visible to any unauthorized coalition `B` are
jointly uniformly distributed on `(T : visibleShares A B) → G`, independently of `secret`. -/
theorem replicatedUniform_visibleSharesDist_eq (A : AccessStructure Party)
    [DecidablePred A.authorized] (G : Type*) [AddCommGroup G] [Fintype G]
    {B : Finset Party} (hB : ¬ A.authorized B) (secret : G) :
    (uniformOfFintype (ReplicatedKey A G)).map (fun r (T : visibleShares A B) =>
        replicatedAllShares A r secret ⟨T.1, ((mem_visibleShares A B T.1).mp T.2).1⟩) =
      uniformOfFintype ((T : visibleShares A B) → G) := by
  apply Cslib.Probability.PMF.uniformOfFintype_map_of_shift
  intro c
  obtain ⟨δ, hδ⟩ := exists_replicatedKey_shift A hB secret secret c
  exact ⟨Equiv.addRight δ, hδ⟩

/-- **Exact unqualified perfect privacy**: under uniform pads, the view distribution of any
unauthorized coalition `B` is the pushforward along `replicateView A B` of the uniform distribution
on `B`'s visible shares, and hence is independent of `secret`. -/
theorem replicatedUniform_viewDist_eq (A : AccessStructure Party)
    [DecidablePred A.authorized] (G : Type*) [AddCommGroup G] [Fintype G]
    (hempty : ¬ A.authorized ∅) {B : Finset Party} (hB : ¬ A.authorized B) (secret : G) :
    (replicatedUniformAccessScheme A G hempty).viewDist
        (uniformOfFintype (ReplicatedKey A G)) B secret =
      (uniformOfFintype ((T : visibleShares A B) → G)).map (replicateView A B) := by
  rw [← replicatedUniform_visibleSharesDist_eq A G hB secret, PMF.map_comp]
  rfl

/-- For any single unauthorized party `i`, its share distribution is literally uniform on
`ReplicatedShare A G i` and independent of `secret`. -/
theorem replicatedUniform_singleParty_viewDist_eq (A : AccessStructure Party)
    [DecidablePred A.authorized] (G : Type*) [AddCommGroup G] [Fintype G]
    (i : Party) (hi : ¬ A.authorized {i}) (secret : G) :
    (uniformOfFintype (ReplicatedKey A G)).map (fun r => replicatedShare A r secret i) =
      uniformOfFintype (ReplicatedShare A G i) := by
  have heq : visibleShares A {i} = maxUnqualNotMem A i := by
    ext T
    simp [mem_visibleShares, mem_maxUnqualNotMem]
  let eIdx : visibleShares A {i} ≃ maxUnqualNotMem A i :=
    Equiv.subtypeEquivRight fun T => by simp [heq]
  let e : ((T : visibleShares A {i}) → G) ≃ ReplicatedShare A G i :=
    Equiv.piCongrLeft' (fun _ => G) eIdx
  have hcomp : (fun r => replicatedShare A r secret i) =
      e ∘ (fun r (T : visibleShares A {i}) =>
        replicatedAllShares A r secret ⟨T.1, ((mem_visibleShares A {i} T.1).mp T.2).1⟩) := by
    ext r ⟨T, hT⟩
    rfl
  rw [hcomp, ← PMF.map_comp, replicatedUniform_visibleSharesDist_eq A G hi secret]
  exact uniformOfFintype_map_equiv e

/-- **Share size identity**: CNF / replicated secret sharing creates exactly `(maxUnqual A).card`
additive shares in total, and each party `i` holds `((maxUnqual A).filter (i ∉ ·)).card` shares. -/
theorem replicated_shareSize_eq (A : AccessStructure Party) [DecidablePred A.authorized] :
    Fintype.card (maxUnqual A) = (maxUnqual A).card ∧
      ∀ i : Party, Fintype.card (maxUnqualNotMem A i) = ((maxUnqual A).filter (i ∉ ·)).card :=
  ⟨Fintype.card_coe (maxUnqual A), fun i => Fintype.card_coe (maxUnqualNotMem A i)⟩

/-- Cardinality of party `i`'s share alphabet: `|G|^{|{T ∈ maxUnqual A | i ∉ T}|}`. -/
theorem replicated_shareAlphabet_card (A : AccessStructure Party) [DecidablePred A.authorized]
    (G : Type*) [Fintype G] (i : Party) :
    Fintype.card (ReplicatedShare A G i) =
      (Fintype.card G) ^ ((maxUnqual A).filter (i ∉ ·)).card := by
  rw [Fintype.card_fun, Fintype.card_coe, maxUnqualNotMem]

end ReplicatedScheme

/-! ## Section 3: Threshold `(n, t)` Specialization and Local Multiplication -/

section ThresholdReplicated

/-- The empty coalition is never authorized in the `(t + 1)`-threshold access structure. -/
theorem threshold_not_authorized_empty (Party : Type*) (t : ℕ) :
    ¬ (AccessStructure.threshold Party (t + 1)).authorized ∅ := by
  simp

/-- For `t ≤ n`, the maximal unqualified coalitions of the `(t + 1)`-threshold access structure on
`Fin n` are precisely all `t`-element subsets of `Fin n`. -/
theorem maxUnqual_threshold_eq_powersetCard {n t : ℕ} (ht : t ≤ n) :
    maxUnqual (AccessStructure.threshold (Fin n) (t + 1)) =
      Finset.powersetCard t (Finset.univ : Finset (Fin n)) := by
  ext T
  rw [mem_maxUnqual_iff_insert, Finset.mem_powersetCard]
  simp only [AccessStructure.threshold_authorized_iff, Finset.subset_univ, true_and, not_le]
  constructor
  · rintro ⟨hlt, hins⟩
    by_contra hne
    have hlt' : T.card < t := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hne
    have hlt_univ : T.card < (Finset.univ : Finset (Fin n)).card := by
      simpa using lt_of_lt_of_le hlt' ht
    obtain ⟨i, _, hiT⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    have hcard := hins i hiT
    rw [Finset.card_insert_of_notMem hiT] at hcard
    omega
  · intro hcard
    refine ⟨by omega, fun i hi => ?_⟩
    rw [Finset.card_insert_of_notMem hi, hcard]

/-- Total number of additive shares in `(n, t)` threshold replicated secret sharing is
`Nat.choose n t`. -/
theorem maxUnqual_threshold_card {n t : ℕ} (ht : t ≤ n) :
    (maxUnqual (AccessStructure.threshold (Fin n) (t + 1))).card = Nat.choose n t := by
  rw [maxUnqual_threshold_eq_powersetCard ht, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Each party in `(n, t)` threshold replicated secret sharing holds exactly `Nat.choose (n - 1) t`
additive shares. -/
theorem replicated_threshold_partyShare_card {n t : ℕ} (ht : t < n) (i : Fin n) :
    ((maxUnqual (AccessStructure.threshold (Fin n) (t + 1))).filter (i ∉ ·)).card =
      Nat.choose (n - 1) t := by
  have hfilt :
      (maxUnqual (AccessStructure.threshold (Fin n) (t + 1))).filter (i ∉ ·) =
        Finset.powersetCard t ((Finset.univ : Finset (Fin n)).erase i) := by
    rw [maxUnqual_threshold_eq_powersetCard (le_of_lt ht)]
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.subset_erase]
    tauto
  rw [hfilt, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

/-- For `(n, t)` threshold sharing and any coalition `B` with `|B| ≤ t`, the number of hidden
maximal unqualified sets containing `B` is `Nat.choose (n - B.card) (t - B.card)`. -/
theorem hiddenShares_threshold_card {n t : ℕ} (ht : t ≤ n) {B : Finset (Fin n)}
    (hB : B.card ≤ t) :
    (hiddenShares (AccessStructure.threshold (Fin n) (t + 1)) B).card =
      Nat.choose (n - B.card) (t - B.card) := by
  rw [hiddenShares, maxUnqual_threshold_eq_powersetCard ht]
  have hbij :
      ((Finset.powersetCard t (Finset.univ : Finset (Fin n))).filter (B ⊆ ·)).card =
        (Finset.powersetCard (t - B.card) ((Finset.univ : Finset (Fin n)) \ B)).card := by
    refine Finset.card_bij (fun T _ => T \ B) ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT ⊢
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ T) Finset.Subset.rfl, ?_⟩
      rw [Finset.card_sdiff_of_subset hT.2, hT.1]
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : B ⊆ T₁ := (Finset.mem_filter.mp hT₁).2
      have h2 : B ⊆ T₂ := (Finset.mem_filter.mp hT₂).2
      rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
    · intro E hE
      simp only [Finset.mem_powersetCard] at hE
      have hdisj : Disjoint B E :=
        Finset.disjoint_left.mpr fun x hxB hxE => (Finset.mem_sdiff.mp (hE.1 hxE)).2 hxB
      refine ⟨B ∪ E, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.subset_union_left, and_true]
        rw [Finset.card_union_of_disjoint hdisj, hE.2]
        omega
      · rw [Finset.union_sdiff_cancel_left hdisj]
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ B),
    Finset.card_univ, Fintype.card_fin]

/-- When `|B| = t` in `(n, t)` threshold sharing, `B` itself is the unique hidden maximal
unqualified set, so `(hiddenShares A B).card = 1`. -/
theorem hiddenShares_threshold_card_eq_one {n t : ℕ} (ht : t ≤ n) {B : Finset (Fin n)}
    (hB : B.card = t) :
    (hiddenShares (AccessStructure.threshold (Fin n) (t + 1)) B).card = 1 := by
  rw [hiddenShares_threshold_card ht (le_of_eq hB), hB, Nat.sub_self, Nat.choose_zero_right]

/-! ### Zero-Communication Local Multiplication (`2 * t < n`) -/

/-- When `2 * t < n`, any pair of `t`-subsets `T₁, T₂` leaves at least one party outside
`T₁ ∪ T₂`. -/
theorem rssMulOwner_sdiff_nonempty {n t : ℕ} (h2t : 2 * t < n)
    (T₁ T₂ : maxUnqual (AccessStructure.threshold (Fin n) (t + 1))) :
    ((Finset.univ : Finset (Fin n)) \ (T₁.1 ∪ T₂.1)).Nonempty := by
  rcases T₁ with ⟨T₁, hT₁⟩
  rcases T₂ with ⟨T₂, hT₂⟩
  have ht : t ≤ n := by omega
  rw [maxUnqual_threshold_eq_powersetCard ht, Finset.mem_powersetCard] at hT₁ hT₂
  have hlt : (T₁ ∪ T₂).card < (Finset.univ : Finset (Fin n)).card := by
    have hu := Finset.card_union_le T₁ T₂
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  exact not_le_of_gt hlt (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp))

/-- Canonical party outside `T₁ ∪ T₂` that holds both `x_{T₁}` and `y_{T₂}` when `2 * t < n`. -/
@[expose] def rssMulOwner {n t : ℕ} (h2t : 2 * t < n)
    (T₁ T₂ : maxUnqual (AccessStructure.threshold (Fin n) (t + 1))) : Fin n :=
  ((Finset.univ : Finset (Fin n)) \ (T₁.1 ∪ T₂.1)).min' (rssMulOwner_sdiff_nonempty h2t T₁ T₂)

/-- The canonical multiplication owner `rssMulOwner h2t T₁ T₂` does not belong to `T₁`. -/
theorem rssMulOwner_not_mem_left {n t : ℕ} (h2t : 2 * t < n)
    (T₁ T₂ : maxUnqual (AccessStructure.threshold (Fin n) (t + 1))) :
    rssMulOwner h2t T₁ T₂ ∉ T₁.1 := by
  have hmem := Finset.min'_mem _ (rssMulOwner_sdiff_nonempty h2t T₁ T₂)
  exact fun h => (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_left T₂.1 h)

/-- The canonical multiplication owner `rssMulOwner h2t T₁ T₂` does not belong to `T₂`. -/
theorem rssMulOwner_not_mem_right {n t : ℕ} (h2t : 2 * t < n)
    (T₁ T₂ : maxUnqual (AccessStructure.threshold (Fin n) (t + 1))) :
    rssMulOwner h2t T₁ T₂ ∉ T₂.1 := by
  have hmem := Finset.min'_mem _ (rssMulOwner_sdiff_nonempty h2t T₁ T₂)
  exact fun h => (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_right T₁.1 h)

/-- Local zero-communication multiplication share computed by party `i : Fin n` solely from its own
replicated shares `vx, vy` of two secrets over a commutative ring `R`. -/
@[expose] def rssLocalMulShare {n t : ℕ} (h2t : 2 * t < n) {R : Type*} [CommRing R]
    (i : Fin n)
    (vx vy : ReplicatedShare (AccessStructure.threshold (Fin n) (t + 1)) R i) : R :=
  ∑ p : maxUnqual (AccessStructure.threshold (Fin n) (t + 1)) ×
      maxUnqual (AccessStructure.threshold (Fin n) (t + 1)),
    if h : rssMulOwner h2t p.1 p.2 = i then
      vx ⟨p.1.1, (mem_maxUnqualNotMem _ i p.1.1).mpr
          ⟨p.1.2, h ▸ rssMulOwner_not_mem_left h2t p.1 p.2⟩⟩ *
        vy ⟨p.2.1, (mem_maxUnqualNotMem _ i p.2.1).mpr
          ⟨p.2.2, h ▸ rssMulOwner_not_mem_right h2t p.1 p.2⟩⟩
    else 0

/-- **Zero-communication local multiplication (`2 * t < n`)**: summing the local product shares
`rssLocalMulShare` across all `n` parties yields an exact `(n, n)` additive sharing of the product
`(∑ T, x T) * (∑ T, y T)`. -/
theorem rss_local_mul_of_two_mul_lt {n t : ℕ} (h2t : 2 * t < n) {R : Type*} [CommRing R]
    (x y : maxUnqual (AccessStructure.threshold (Fin n) (t + 1)) → R) :
    ∑ i : Fin n,
        rssLocalMulShare h2t i
          (replicatedShareOfAdditive _ x i) (replicatedShareOfAdditive _ y i) =
      (∑ T : maxUnqual (AccessStructure.threshold (Fin n) (t + 1)), x T) *
        (∑ T : maxUnqual (AccessStructure.threshold (Fin n) (t + 1)), y T) := by
  simp only [rssLocalMulShare, replicatedShareOfAdditive, dite_eq_ite, Subtype.eta]
  rw [Finset.sum_comm]
  have hinner :
      ∀ p : maxUnqual (AccessStructure.threshold (Fin n) (t + 1)) ×
          maxUnqual (AccessStructure.threshold (Fin n) (t + 1)),
        (∑ i : Fin n, if rssMulOwner h2t p.1 p.2 = i then x p.1 * y p.2 else 0) =
          x p.1 * y p.2 := fun p => by
    rw [Finset.sum_eq_single (rssMulOwner h2t p.1 p.2)]
    · simp
    · intro i _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hinner]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Corollary of `rss_local_mul_of_two_mul_lt` directly for `replicatedShare`: the local product
shares of `replicatedShare _ rx sx` and `replicatedShare _ ry sy` sum to `sx * sy`. -/
theorem rss_local_mul_replicatedShare {n t : ℕ} (h2t : 2 * t < n) {R : Type*} [CommRing R]
    (rx ry : ReplicatedKey (AccessStructure.threshold (Fin n) (t + 1)) R) (sx sy : R) :
    ∑ i : Fin n,
        rssLocalMulShare h2t i (replicatedShare _ rx sx i) (replicatedShare _ ry sy i) =
      sx * sy := by
  simp only [replicatedShare]
  rw [rss_local_mul_of_two_mul_lt h2t,
    sum_replicatedAllShares _ (threshold_not_authorized_empty (Fin n) t) rx sx,
    sum_replicatedAllShares _ (threshold_not_authorized_empty (Fin n) t) ry sy]

end ThresholdReplicated

/-! ## Section 4: Non-Interactive PRSS and PRZS (Cramer–Damgård–Ishai 2005) -/

section PRSSAndPRZS

open Cslib Cslib.Crypto

/-! ### Generic Key-Partition & Multi-Key PRF Aggregation Framework -/

section MultiKeyFramework

variable {Party Key Id R Out : Type} [Fintype Party] [DecidableEq Party]

/-- Restrict a full key assignment on `maxUnqual A` to the keys visible to coalition `B`. -/
@[expose] def restrictVisibleKeys (A : AccessStructure Party) [DecidablePred A.authorized]
    (B : Finset Party) (keys : maxUnqual A → Key) : visibleShares A B → Key :=
  fun T => keys ⟨T.1, ((mem_visibleShares A B T.1).mp T.2).1⟩

private noncomputable def combineKeys (A : AccessStructure Party) [DecidablePred A.authorized]
    (B : Finset Party) (keysVis : visibleShares A B → Key)
    (keysHid : Fin (hiddenShares A B).card → Key) : maxUnqual A → Key :=
  fun T =>
    if h : B ⊆ T.1 then
      keysHid ((hiddenShares A B).equivFin ⟨T.1, (mem_hiddenShares A B T.1).mpr ⟨T.2, h⟩⟩)
    else
      keysVis ⟨T.1, (mem_visibleShares A B T.1).mpr ⟨T.2, h⟩⟩

private theorem restrictVisibleKeys_combineKeys (A : AccessStructure Party)
    [DecidablePred A.authorized] (B : Finset Party)
    (keysVis : visibleShares A B → Key) (keysHid : Fin (hiddenShares A B).card → Key) :
    restrictVisibleKeys A B (combineKeys A B keysVis keysHid) = keysVis := by
  ext ⟨T, hT⟩
  have hnot : ¬ B ⊆ T := ((mem_visibleShares A B T).mp hT).2
  simp [restrictVisibleKeys, combineKeys, hnot]

private theorem combineKeys_hidden (A : AccessStructure Party) [DecidablePred A.authorized]
    (B : Finset Party) (keysVis : visibleShares A B → Key)
    (keysHid : Fin (hiddenShares A B).card → Key) (j : Fin (hiddenShares A B).card) :
    combineKeys A B keysVis keysHid
        ⟨((hiddenShares A B).equivFin.symm j).1,
          ((mem_hiddenShares A B _).mp ((hiddenShares A B).equivFin.symm j).2).1⟩ =
      keysHid j := by
  set T := (hiddenShares A B).equivFin.symm j
  have hsub : B ⊆ T.1 := ((mem_hiddenShares A B T.1).mp T.2).2
  simp only [combineKeys, hsub, ↓reduceDIte]
  have hT : (⟨T.1, (mem_hiddenShares A B T.1).mpr
      ⟨((mem_hiddenShares A B T.1).mp T.2).1, hsub⟩⟩ : hiddenShares A B) = T := rfl
  rw [hT, Equiv.apply_symm_apply]

private noncomputable def keysSplitEquiv (A : AccessStructure Party) [DecidablePred A.authorized]
    (B : Finset Party) :
    ((Fin (hiddenShares A B).card → Key) × (visibleShares A B → Key)) ≃
      (maxUnqual A → Key) where
  toFun p := combineKeys A B p.2 p.1
  invFun keys :=
    (fun j =>
      let T := (hiddenShares A B).equivFin.symm j
      keys ⟨T.1, ((mem_hiddenShares A B T.1).mp T.2).1⟩,
     restrictVisibleKeys A B keys)
  left_inv p := by
    rcases p with ⟨keysHid, keysVis⟩
    refine Prod.ext ?_ (restrictVisibleKeys_combineKeys A B keysVis keysHid)
    ext j
    exact combineKeys_hidden A B keysVis keysHid j
  right_inv keys := by
    ext T
    by_cases h : B ⊆ T.1
    · simp only [combineKeys, h, ↓reduceDIte, Equiv.symm_apply_apply]
    · simp [combineKeys, restrictVisibleKeys, h]

private theorem uniformOfFintype_keys_eq_bind (A : AccessStructure Party)
    [DecidablePred A.authorized] [Fintype Key] [Nonempty Key] (B : Finset Party) {β : Type*}
    (f : (maxUnqual A → Key) → PMF β) :
    (uniformOfFintype (maxUnqual A → Key)).bind f =
      (uniformOfFintype (Fin (hiddenShares A B).card → Key)).bind fun keysHid =>
        (uniformOfFintype (visibleShares A B → Key)).bind fun keysVis =>
          f (combineKeys A B keysVis keysHid) := by
  rw [← uniformOfFintype_map_equiv (keysSplitEquiv A B), PMF.bind_map,
    ← uniformOfFintype_prod, PMF.bind_bind]
  congr 1 with keysHid : 1
  rw [PMF.bind_map]
  rfl

private noncomputable def maxUnqualPartitionEquiv (A : AccessStructure Party)
    [DecidablePred A.authorized] (B : Finset Party) :
    maxUnqual A ≃ visibleShares A B ⊕ hiddenShares A B where
  toFun T :=
    if h : B ⊆ T.1 then Sum.inr ⟨T.1, (mem_hiddenShares A B T.1).mpr ⟨T.2, h⟩⟩
    else Sum.inl ⟨T.1, (mem_visibleShares A B T.1).mpr ⟨T.2, h⟩⟩
  invFun
    | Sum.inl T => ⟨T.1, ((mem_visibleShares A B T.1).mp T.2).1⟩
    | Sum.inr T => ⟨T.1, ((mem_hiddenShares A B T.1).mp T.2).1⟩
  left_inv T := by by_cases h : B ⊆ T.1 <;> simp [h]
  right_inv x := by
    rcases x with ⟨T, hT⟩ | ⟨T, hT⟩
    · simp [((mem_visibleShares A B T).mp hT).2]
    · simp [((mem_hiddenShares A B T).mp hT).2]

private theorem sum_maxUnqual_eq_vis_add_hid (A : AccessStructure Party)
    [DecidablePred A.authorized] [AddCommMonoid Out] (B : Finset Party)
    (f : maxUnqual A → Out) :
    (∑ T : maxUnqual A, f T) =
      (∑ T : visibleShares A B, f ⟨T.1, ((mem_visibleShares A B T.1).mp T.2).1⟩) +
        (∑ j : Fin (hiddenShares A B).card,
          let T := (hiddenShares A B).equivFin.symm j
          f ⟨T.1, ((mem_hiddenShares A B T.1).mp T.2).1⟩) := by
  rw [← Equiv.sum_comp (maxUnqualPartitionEquiv A B).symm f, Fintype.sum_sum_type]
  congr 1
  rw [← Equiv.sum_comp (hiddenShares A B).equivFin.symm]
  rfl

private def queryMapSumAux {m : ℕ} {D Q M : Type} [AddCommMonoid M]
    (g : Fin m → Q → M) (x : D) :
    (k : ℕ) → k ≤ m → ProbOracleComp (fun _ : Fin m × D => Q) M
  | 0, _ => pure 0
  | k + 1, hk => do
    let acc ← queryMapSumAux g x k (Nat.le_of_succ_le hk)
    let r ← ProbOracleComp.query (⟨k, hk⟩, x)
    pure (acc + g ⟨k, hk⟩ r)

private def queryMapSum {m : ℕ} {D Q M : Type} [AddCommMonoid M]
    (g : Fin m → Q → M) (x : D) : ProbOracleComp (fun _ : Fin m × D => Q) M :=
  queryMapSumAux g x m le_rfl

private theorem run_queryMapSumAux {m : ℕ} {D Q M : Type} [AddCommMonoid M]
    (g : Fin m → Q → M) (x : D) (O : Fin m × D → Q) (k : ℕ) (hk : k ≤ m) :
    (queryMapSumAux g x k hk).run (fun q => pure (O q)) =
      pure (∑ j ∈ Finset.range k,
        if hj : j < m then g ⟨j, hj⟩ (O (⟨j, hj⟩, x)) else 0) := by
  induction k with
  | zero => simp [queryMapSumAux]
  | succ k ih =>
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    have hklt : k < m := hk
    simp only [queryMapSumAux, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, ih hk', pure_bind, Finset.sum_range_succ, hklt, ↓reduceDIte]

private theorem run_queryMapSum {m : ℕ} {D Q M : Type} [AddCommMonoid M]
    (g : Fin m → Q → M) (x : D) (O : Fin m × D → Q) :
    (queryMapSum g x).run (fun q => pure (O q)) =
      pure (∑ j : Fin m, g j (O (j, x))) := by
  rw [queryMapSum, run_queryMapSumAux]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

private noncomputable def aggToMultiKeyAdv (A : AccessStructure Party)
    [DecidablePred A.authorized] [Fintype Key] [Nonempty Key] [AddCommMonoid Out]
    (B : Finset Party) (contrib : maxUnqual A → R → Out) (F : Key → Id → R)
    (Adv : (visibleShares A B → Key) → ProbOracleComp (fun _ : Id => Out) Bool) :
    ProbOracleComp (fun _ : Fin (hiddenShares A B).card × Id => R) Bool := do
  let keysVis ← ProbOracleComp.sample (ProbComp.uniform (visibleShares A B → Key))
  ProbOracleComp.simulate (fun a : Id => do
    let hidSum ← queryMapSum
      (fun (j : Fin (hiddenShares A B).card) (r : R) =>
        let T := (hiddenShares A B).equivFin.symm j
        contrib ⟨T.1, ((mem_hiddenShares A B T.1).mp T.2).1⟩ r) a
    pure ((∑ T : visibleShares A B,
      contrib ⟨T.1, ((mem_visibleShares A B T.1).mp T.2).1⟩ (F (keysVis T) a)) + hidSum))
    (Adv keysVis)

private theorem eval_aggReal_eq_multiKey (A : AccessStructure Party)
    [DecidablePred A.authorized] [Fintype Key] [Nonempty Key] [AddCommMonoid Out]
    (B : Finset Party) (contrib : maxUnqual A → R → Out) (F : Key → Id → R)
    (Adv : (visibleShares A B → Key) → ProbOracleComp (fun _ : Id => Out) Bool) :
    ProbComp.eval (do
        let keys ← ProbComp.uniform (maxUnqual A → Key)
        (Adv (restrictVisibleKeys A B keys)).run fun a =>
          pure (∑ T : maxUnqual A, contrib T (F (keys T) a))) =
      ProbComp.eval (PRF.multiKeyRealExperiment F (aggToMultiKeyAdv A B contrib F Adv)) := by
  simp only [PRF.multiKeyRealExperiment, aggToMultiKeyAdv,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_simulate,
    ProbOracleComp.run_pure, run_queryMapSum, pure_bind, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  rw [uniformOfFintype_keys_eq_bind A B]
  congr 1 with keysHid : 1
  congr 1 with keysVis : 1
  rw [restrictVisibleKeys_combineKeys]
  congr 2
  funext a
  congr 1
  rw [sum_maxUnqual_eq_vis_add_hid A B]
  congr 1
  · refine Finset.sum_congr rfl fun T _ => ?_
    have hnot : ¬ B ⊆ T.1 := ((mem_visibleShares A B T.1).mp T.2).2
    simp [combineKeys, hnot]
  · refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [combineKeys_hidden A B keysVis keysHid j]

private theorem eval_aggIdeal_eq_multiKey (A : AccessStructure Party)
    [DecidablePred A.authorized] [Fintype Key] [Nonempty Key]
    [Fintype Id] [DecidableEq Id] [Fintype R] [Nonempty R] [AddCommMonoid Out]
    (B : Finset Party) (contrib : maxUnqual A → R → Out) (F : Key → Id → R)
    (Adv : (visibleShares A B → Key) → ProbOracleComp (fun _ : Id => Out) Bool) :
    ProbComp.eval (PRF.multiKeyIdealExperiment (aggToMultiKeyAdv A B contrib F Adv)) =
      (uniformOfFintype (visibleShares A B → Key)).bind fun keysVis =>
        (uniformOfFintype (Fin (hiddenShares A B).card → Id → R)).bind fun tables =>
          ProbComp.eval ((Adv keysVis).run fun a => pure
            ((∑ T : visibleShares A B,
                contrib ⟨T.1, ((mem_visibleShares A B T.1).mp T.2).1⟩ (F (keysVis T) a)) +
              (∑ j : Fin (hiddenShares A B).card,
                let T := (hiddenShares A B).equivFin.symm j
                contrib ⟨T.1, ((mem_hiddenShares A B T.1).mp T.2).1⟩ (tables j a)))) := by
  simp only [PRF.multiKeyIdealExperiment, aggToMultiKeyAdv,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_simulate,
    ProbOracleComp.run_pure, run_queryMapSum, pure_bind, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  rw [PMF.bind_comm]

end MultiKeyFramework

/-! ### Part 4A: Non-Interactive PRSS (CDI '05) -/

section PRSS

variable {Party Key Id G : Type} [Fintype Party] [DecidableEq Party]

/-- Non-interactive PRSS share of party `i` for identifier `a`: party `i` evaluates its PRF keys
`keys T` for all `T ∈ maxUnqualNotMem A i`. -/
@[expose] def prssShare (A : AccessStructure Party) [DecidablePred A.authorized]
    (F : Key → Id → G) (keys : maxUnqual A → Key) (a : Id) (i : Party) :
    ReplicatedShare A G i :=
  fun T => F (keys ⟨T.1, ((mem_maxUnqualNotMem A i T.1).mp T.2).1⟩) a

/-- The secret implicitly defined by non-interactive PRSS at identifier `a`: the sum of all
maximal-unqualified PRF outputs `∑ T, F (keys T) a`. -/
@[expose] def prssSecret (A : AccessStructure Party) [DecidablePred A.authorized]
    [AddCommGroup G] (F : Key → Id → G) (keys : maxUnqual A → Key) (a : Id) : G :=
  ∑ T : maxUnqual A, F (keys T) a

/-- Any authorized coalition `s` reconstructs `prssSecret A F keys a` from `prssShare` without
interaction. -/
theorem prssReconstruct_share (A : AccessStructure Party) [DecidablePred A.authorized]
    [AddCommGroup G] (F : Key → Id → G) (keys : maxUnqual A → Key) (a : Id)
    {s : Finset Party} (hs : A.authorized s) :
    replicatedReconstruct A s (fun i => prssShare A F keys a i.1) =
      prssSecret A F keys a :=
  replicatedReconstruct_ofAdditive A (fun T => F (keys T) a) hs

/-- Adaptive PRSS distinguisher corrupting coalition `B`: given `B`'s corrupted PRF keys, it
queries identifiers `a : Id` to receive group elements `G` and outputs a bit. -/
abbrev PRSSAdversary (A : AccessStructure Party) [DecidablePred A.authorized]
    (B : Finset Party) (Key Id G : Type) :=
  (visibleShares A B → Key) → ProbOracleComp (fun _ : Id => G) Bool

/-- Real PRSS experiment against coalition `B`: sample all keys uniformly, give `B` its visible
keys, and answer each query `a : Id` with the PRSS secret `prssSecret A F keys a`. -/
@[expose] noncomputable def prssRealExperiment (A : AccessStructure Party)
    [DecidablePred A.authorized] [Fintype Key] [Nonempty Key] [AddCommGroup G]
    (B : Finset Party) (F : Key → Id → G) (Adv : PRSSAdversary A B Key Id G) : ProbComp Bool := do
  let keys ← ProbComp.uniform (maxUnqual A → Key)
  (Adv (restrictVisibleKeys A B keys)).run fun a => pure (prssSecret A F keys a)

/-- Ideal PRSS experiment against coalition `B`: sample `B`'s visible keys and an independent
uniform random function `sIdeal : Id → G`, answering each query `a : Id` with `sIdeal a`. -/
@[expose] noncomputable def prssIdealExperiment (A : AccessStructure Party)
    [DecidablePred A.authorized] [Fintype Key] [Nonempty Key]
    [Fintype Id] [DecidableEq Id] [Fintype G] [Nonempty G] (B : Finset Party)
    (Adv : PRSSAdversary A B Key Id G) : ProbComp Bool := do
  let keysVis ← ProbComp.uniform (visibleShares A B → Key)
  let sIdeal ← ProbComp.uniform (Id → G)
  (Adv keysVis).run fun a => pure (sIdeal a)

/-- Distinguishing advantage of `Adv` between real PRSS and an ideal independent uniform secret
function. -/
noncomputable abbrev prssAdvantage (A : AccessStructure Party) [DecidablePred A.authorized]
    [Fintype Key] [Nonempty Key] [Fintype Id] [DecidableEq Id] [AddCommGroup G] [Fintype G]
    (B : Finset Party) (F : Key → Id → G) (Adv : PRSSAdversary A B Key Id G) : ℝ≥0 :=
  Game.advantage (ProbComp.eval (prssRealExperiment A B F Adv))
    (ProbComp.eval (prssIdealExperiment A B Adv))

/-- Single-key PRF hybrid reduction `j` for PRSS against coalition `B`. -/
noncomputable def prssReduction (A : AccessStructure Party) [DecidablePred A.authorized]
    [Fintype Key] [Nonempty Key] [DecidableEq Id] [AddCommGroup G] [Fintype G]
    (B : Finset Party) (F : Key → Id → G) (j : ℕ) (Adv : PRSSAdversary A B Key Id G) :
    PRF.Adversary Id G :=
  PRF.multiKeyReduction F j (aggToMultiKeyAdv A B (fun _ r => r) F Adv)

private theorem uniformOfFintype_map_sum_tables {m : ℕ} (hm : 0 < m)
    [Fintype Id] [DecidableEq Id] [AddCommGroup G] [Fintype G] (shift : Id → G) :
    (uniformOfFintype (Fin m → Id → G)).map
        (fun tables a => shift a + ∑ j : Fin m, tables j a) =
      uniformOfFintype (Id → G) := by
  let sumHom : (Fin m → Id → G) →+ (Id → G) :=
    { toFun := fun tables a => ∑ j : Fin m, tables j a
      map_zero' := by ext a; simp
      map_add' := fun u v => by ext a; simp [Finset.sum_add_distrib] }
  have hsurj : Function.Surjective sumHom := fun g => by
    refine ⟨fun j => if j = ⟨0, hm⟩ then g else 0, ?_⟩
    ext a
    change (∑ j : Fin m, (if j = ⟨0, hm⟩ then g else 0) a) = g a
    rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
    · simp
    · intro j _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 := uniformOfFintype_map_addHom sumHom hsurj
  have h2 := uniformOfFintype_map_add_left shift
  rw [← h2, ← h1, PMF.map_comp]
  rfl

/-- **PRSS Security Theorem (CDI '05)**: against any unauthorized coalition `B`, the advantage of
distinguishing non-interactive PRSS from an ideal independent uniform secret function is bounded by
the sum of `|(hiddenShares A B)|` single-key PRF advantages. -/
theorem prss_advantage_le (A : AccessStructure Party) [DecidablePred A.authorized]
    [Fintype Key] [Nonempty Key] [Fintype Id] [DecidableEq Id] [AddCommGroup G] [Fintype G]
    {B : Finset Party} (hB : ¬ A.authorized B) (F : Key → Id → G)
    (Adv : PRSSAdversary A B Key Id G) :
    prssAdvantage A B F Adv ≤
      ∑ j ∈ Finset.range (hiddenShares A B).card,
        PRF.advantage F (prssReduction A B F j Adv) := by
  have hm : 0 < (hiddenShares A B).card := Finset.card_pos.mpr (hiddenShares_nonempty A hB)
  have hreal : ProbComp.eval (prssRealExperiment A B F Adv) =
      ProbComp.eval (PRF.multiKeyRealExperiment F (aggToMultiKeyAdv A B (fun _ r => r) F Adv)) :=
    eval_aggReal_eq_multiKey A B (fun _ r => r) F Adv
  have hideal : ProbComp.eval (prssIdealExperiment A B Adv) =
      ProbComp.eval (PRF.multiKeyIdealExperiment (aggToMultiKeyAdv A B (fun _ r => r) F Adv)) := by
    rw [eval_aggIdeal_eq_multiKey]
    simp only [prssIdealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
    congr 1 with keysVis : 1
    let shift : Id → G := fun a => ∑ T : visibleShares A B, F (keysVis T) a
    rw [← uniformOfFintype_map_sum_tables hm shift, PMF.bind_map]
    rfl
  rw [prssAdvantage, hreal, hideal]
  exact PRF.multiKeyAdvantage_le_sum F (aggToMultiKeyAdv A B (fun _ r => r) F Adv)

/-- **Single-hop threshold PRSS bound**: for `(n, t)` threshold sharing and a maximally corrupted
coalition `|B| = t` (`t < n`), PRSS security reduces to a **single** PRF advantage (`1` hop). -/
theorem prss_threshold_advantage_le_single {n t : ℕ} (ht : t < n)
    [Fintype Key] [Nonempty Key] [Fintype Id] [DecidableEq Id] [AddCommGroup G] [Fintype G]
    {B : Finset (Fin n)} (hcard : B.card = t) (F : Key → Id → G)
    (Adv : PRSSAdversary (AccessStructure.threshold (Fin n) (t + 1)) B Key Id G) :
    prssAdvantage (AccessStructure.threshold (Fin n) (t + 1)) B F Adv ≤
      PRF.advantage F (prssReduction (AccessStructure.threshold (Fin n) (t + 1)) B F 0 Adv) := by
  have hB : ¬ (AccessStructure.threshold (Fin n) (t + 1)).authorized B := by simp [hcard]
  have h1 := prss_advantage_le (AccessStructure.threshold (Fin n) (t + 1)) hB F Adv
  rw [hiddenShares_threshold_card_eq_one (le_of_lt ht) hcard] at h1
  simpa using h1

end PRSS

/-! ### Part 4B: Non-Interactive PRZS (CDI '05) -/

section PRZS

variable {Party Key Id G : Type} [Fintype Party] [DecidableEq Party]

/-- The additive subgroup of zero-sum share vectors supported outside coalition `B`:
`{ v : Party → G | (∀ i ∈ B, v i = 0) ∧ ∑ i, v i = 0 }`. -/
@[expose] def zeroSumSubgroup (B : Finset Party) (G : Type) [AddCommGroup G] :
    AddSubgroup (Party → G) where
  carrier := { v | (∀ i ∈ B, v i = 0) ∧ ∑ i : Party, v i = 0 }
  add_mem' {u v} hu hv :=
    ⟨fun i hi => by simp [hu.1 i hi, hv.1 i hi], by simp [Finset.sum_add_distrib, hu.2, hv.2]⟩
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  neg_mem' {u} hu := ⟨fun i hi => by simp [hu.1 i hi], by simp [hu.2]⟩

instance [AddCommGroup G] [DecidableEq G] (B : Finset Party) :
    DecidablePred (· ∈ zeroSumSubgroup B G) := fun v =>
  inferInstanceAs (Decidable ((∀ i ∈ B, v i = 0) ∧ ∑ i : Party, v i = 0))

/-- Non-interactive PRZS share of party `i` for identifier `a`: given integer weights
`c : maxUnqual A → Party → ℤ` supported outside each `T` (`∀ i ∈ T, c T i = 0`) and summing to `0`
(`∑ i, c T i = 0`), party `i` locally computes `∑_{T : i ∉ T} c T i • F (keys T) a`. -/
@[expose] def przsShare (A : AccessStructure Party) [DecidablePred A.authorized]
    [AddCommGroup G] (c : maxUnqual A → Party → ℤ) (F : Key → Id → G)
    (keys : maxUnqual A → Key) (a : Id) (i : Party) : G :=
  ∑ T : maxUnqualNotMem A i,
    c ⟨T.1, ((mem_maxUnqualNotMem A i T.1).mp T.2).1⟩ i •
      F (keys ⟨T.1, ((mem_maxUnqualNotMem A i T.1).mp T.2).1⟩) a

private theorem przsShare_eq_sum_maxUnqual (A : AccessStructure Party)
    [DecidablePred A.authorized] [AddCommGroup G] (c : maxUnqual A → Party → ℤ)
    (hc_supp : ∀ (T : maxUnqual A) (i : Party), i ∈ T.1 → c T i = 0)
    (F : Key → Id → G) (keys : maxUnqual A → Key) (a : Id) (i : Party) :
    przsShare A c F keys a i = ∑ T : maxUnqual A, c T i • F (keys T) a := by
  rw [przsShare]
  symm
  rw [← Finset.sum_subset (s₁ := (Finset.univ : Finset (maxUnqual A)).filter fun T => i ∉ T.1)
      (Finset.subset_univ _)]
  · refine Finset.sum_bij
        (fun T hT => ⟨T.1, (mem_maxUnqualNotMem A i T.1).mpr ⟨T.2, (Finset.mem_filter.mp hT).2⟩⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
        (fun T _ => ⟨⟨T.1, ((mem_maxUnqualNotMem A i T.1).mp T.2).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_maxUnqualNotMem A i T.1).mp T.2).2⟩,
          rfl⟩)
        (fun _ _ => rfl)
  · intro T _ hnot
    simp [hc_supp T i (by simpa using hnot)]

/-- **Exact zero-sum property of PRZS**: whenever `c T` is supported outside `T` and sums to `0`
across all parties, the local PRZS shares sum to `0` for every identifier `a`. -/
theorem przs_sum_eq_zero (A : AccessStructure Party) [DecidablePred A.authorized]
    [AddCommGroup G] (c : maxUnqual A → Party → ℤ)
    (hc_supp : ∀ (T : maxUnqual A) (i : Party), i ∈ T.1 → c T i = 0)
    (hc_sum : ∀ T : maxUnqual A, ∑ i : Party, c T i = 0)
    (F : Key → Id → G) (keys : maxUnqual A → Key) (a : Id) :
    ∑ i : Party, przsShare A c F keys a i = 0 := by
  simp_rw [przsShare_eq_sum_maxUnqual A c hc_supp]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun T _ => ?_
  rw [← Finset.sum_smul, hc_sum T, zero_smul]

/-- For `(n, t)` threshold sharing with `t + 2 ≤ n`, every maximal unqualified set leaves at least
two parties outside `T`. -/
theorem threshold_compl_card_ge_two {n t : ℕ} (ht : t + 2 ≤ n)
    (T : maxUnqual (AccessStructure.threshold (Fin n) (t + 1))) :
    2 ≤ ((Finset.univ : Finset (Fin n)) \ T.1).card := by
  rcases T with ⟨T, hT⟩
  rw [maxUnqual_threshold_eq_powersetCard (by omega), Finset.mem_powersetCard] at hT
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin, hT.2]
  omega

/-- Smallest party outside `T` in `(n, t)` threshold PRZS (`t + 2 ≤ n`). -/
@[expose] def przsThresholdP1 {n t : ℕ} (ht : t + 2 ≤ n)
    (T : maxUnqual (AccessStructure.threshold (Fin n) (t + 1))) : Fin n :=
  ((Finset.univ : Finset (Fin n)) \ T.1).min'
    (Finset.card_pos.mp (by have := threshold_compl_card_ge_two ht T; omega))

/-- Second smallest party outside `T` in `(n, t)` threshold PRZS (`t + 2 ≤ n`). -/
@[expose] def przsThresholdP2 {n t : ℕ} (ht : t + 2 ≤ n)
    (T : maxUnqual (AccessStructure.threshold (Fin n) (t + 1))) : Fin n :=
  (((Finset.univ : Finset (Fin n)) \ T.1).erase (przsThresholdP1 ht T)).min' (by
    have h2 := threshold_compl_card_ge_two ht T
    have hp1 : przsThresholdP1 ht T ∈ (Finset.univ : Finset (Fin n)) \ T.1 := Finset.min'_mem _ _
    rw [← Finset.card_pos, Finset.card_erase_of_mem hp1]
    omega)

theorem przsThresholdP1_not_mem {n t : ℕ} (ht : t + 2 ≤ n)
    (T : maxUnqual (AccessStructure.threshold (Fin n) (t + 1))) :
    przsThresholdP1 ht T ∉ T.1 :=
  (Finset.mem_sdiff.mp (Finset.min'_mem _ _)).2

theorem przsThresholdP2_not_mem {n t : ℕ} (ht : t + 2 ≤ n)
    (T : maxUnqual (AccessStructure.threshold (Fin n) (t + 1))) :
    przsThresholdP2 ht T ∉ T.1 :=
  (Finset.mem_sdiff.mp (Finset.erase_subset _ _ (Finset.min'_mem _ _))).2

theorem przsThresholdP2_ne_P1 {n t : ℕ} (ht : t + 2 ≤ n)
    (T : maxUnqual (AccessStructure.threshold (Fin n) (t + 1))) :
    przsThresholdP2 ht T ≠ przsThresholdP1 ht T :=
  (Finset.mem_erase.mp (Finset.min'_mem _ _)).1

/-- Canonical nonzero integer weights for `(n, t)` threshold PRZS when `t + 2 ≤ n`: assigns `+1`
and `-1` to the two smallest parties outside `T`, and `0` everywhere else. -/
@[expose] def przsThresholdWeights {n t : ℕ} (ht : t + 2 ≤ n)
    (T : maxUnqual (AccessStructure.threshold (Fin n) (t + 1))) (i : Fin n) : ℤ :=
  if i = przsThresholdP1 ht T then 1 else if i = przsThresholdP2 ht T then -1 else 0

/-- `przsThresholdWeights` vanishes on `T`. -/
theorem przsThresholdWeights_eq_zero_of_mem {n t : ℕ} (ht : t + 2 ≤ n)
    (T : maxUnqual (AccessStructure.threshold (Fin n) (t + 1))) {i : Fin n} (hi : i ∈ T.1) :
    przsThresholdWeights ht T i = 0 := by
  have h1 : i ≠ przsThresholdP1 ht T := fun h => przsThresholdP1_not_mem ht T (h ▸ hi)
  have h2 : i ≠ przsThresholdP2 ht T := fun h => przsThresholdP2_not_mem ht T (h ▸ hi)
  simp [przsThresholdWeights, h1, h2]

/-- `przsThresholdWeights` sums to `0` across all `n` parties. -/
theorem przsThresholdWeights_sum_eq_zero {n t : ℕ} (ht : t + 2 ≤ n)
    (T : maxUnqual (AccessStructure.threshold (Fin n) (t + 1))) :
    ∑ i : Fin n, przsThresholdWeights ht T i = 0 := by
  have hne : przsThresholdP2 ht T ≠ przsThresholdP1 ht T := przsThresholdP2_ne_P1 ht T
  have hsplit : ∀ i : Fin n, przsThresholdWeights ht T i =
      (if i = przsThresholdP1 ht T then (1 : ℤ) else 0) +
        (if i = przsThresholdP2 ht T then (-1 : ℤ) else 0) := fun i => by
    unfold przsThresholdWeights
    by_cases h1 : i = przsThresholdP1 ht T
    · subst h1; simp [hne.symm]
    · by_cases h2 : i = przsThresholdP2 ht T
      · subst h2; simp [hne]
      · simp [h1, h2]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp

/-- Adaptive PRZS distinguisher corrupting coalition `B`: given `B`'s corrupted keys, it queries
identifiers `a : Id` to receive the full vector of party shares `Party → G` and outputs a bit. -/
abbrev PRZSAdversary (A : AccessStructure Party) [DecidablePred A.authorized]
    (B : Finset Party) (Key Id G : Type) :=
  (visibleShares A B → Key) → ProbOracleComp (fun _ : Id => Party → G) Bool

/-- Real PRZS experiment: sample all keys uniformly, give `B` its visible keys, and answer each
query `a : Id` with `fun i => przsShare A c F keys a i`. -/
@[expose] noncomputable def przsRealExperiment (A : AccessStructure Party)
    [DecidablePred A.authorized] [Fintype Key] [Nonempty Key] [AddCommGroup G]
    (B : Finset Party) (c : maxUnqual A → Party → ℤ) (F : Key → Id → G)
    (Adv : PRZSAdversary A B Key Id G) : ProbComp Bool := do
  let keys ← ProbComp.uniform (maxUnqual A → Key)
  (Adv (restrictVisibleKeys A B keys)).run fun a => pure (fun i => przsShare A c F keys a i)

/-- Ideal PRZS experiment: sample `B`'s visible keys and independent uniform random functions
`tables : Fin |(hiddenShares A B)| → Id → G` for the hidden sets. Every queried share vector sums
to `0` (`przsIdeal_sum_eq_zero`) and matches `B`'s visible shares on `B`. -/
@[expose] noncomputable def przsIdealExperiment (A : AccessStructure Party)
    [DecidablePred A.authorized] [Fintype Key] [Nonempty Key]
    [Fintype Id] [DecidableEq Id] [AddCommGroup G] [Fintype G] (B : Finset Party)
    (c : maxUnqual A → Party → ℤ) (F : Key → Id → G)
    (Adv : PRZSAdversary A B Key Id G) : ProbComp Bool := do
  let keysVis ← ProbComp.uniform (visibleShares A B → Key)
  let tables ← ProbComp.uniform (Fin (hiddenShares A B).card → Id → G)
  (Adv keysVis).run fun a => pure fun i =>
    (∑ T : visibleShares A B,
      c ⟨T.1, ((mem_visibleShares A B T.1).mp T.2).1⟩ i • F (keysVis T) a) +
    (∑ j : Fin (hiddenShares A B).card,
      let T := (hiddenShares A B).equivFin.symm j
      c ⟨T.1, ((mem_hiddenShares A B T.1).mp T.2).1⟩ i • tables j a)

/-- Distinguishing advantage between real and ideal PRZS. -/
noncomputable abbrev przsAdvantage (A : AccessStructure Party) [DecidablePred A.authorized]
    [Fintype Key] [Nonempty Key] [Fintype Id] [DecidableEq Id] [AddCommGroup G] [Fintype G]
    (B : Finset Party) (c : maxUnqual A → Party → ℤ) (F : Key → Id → G)
    (Adv : PRZSAdversary A B Key Id G) : ℝ≥0 :=
  Game.advantage (ProbComp.eval (przsRealExperiment A B c F Adv))
    (ProbComp.eval (przsIdealExperiment A B c F Adv))

/-- Single-key PRF hybrid reduction `j` for PRZS against coalition `B`. -/
noncomputable def przsReduction (A : AccessStructure Party) [DecidablePred A.authorized]
    [Fintype Key] [Nonempty Key] [DecidableEq Id] [AddCommGroup G] [Fintype G]
    (B : Finset Party) (c : maxUnqual A → Party → ℤ) (F : Key → Id → G) (j : ℕ)
    (Adv : PRZSAdversary A B Key Id G) : PRF.Adversary Id G :=
  PRF.multiKeyReduction F j (aggToMultiKeyAdv A B (fun T r i => c T i • r) F Adv)

/-- Every oracle reply produced by `przsIdealExperiment` sums to `0` across all parties. -/
theorem przsIdeal_sum_eq_zero (A : AccessStructure Party) [DecidablePred A.authorized]
    [AddCommGroup G] (B : Finset Party) (c : maxUnqual A → Party → ℤ)
    (hc_sum : ∀ T : maxUnqual A, ∑ i : Party, c T i = 0)
    (F : Key → Id → G) (keysVis : visibleShares A B → Key)
    (tables : Fin (hiddenShares A B).card → Id → G) (a : Id) :
    ∑ i : Party,
      ((∑ T : visibleShares A B,
          c ⟨T.1, ((mem_visibleShares A B T.1).mp T.2).1⟩ i • F (keysVis T) a) +
        (∑ j : Fin (hiddenShares A B).card,
          let T := (hiddenShares A B).equivFin.symm j
          c ⟨T.1, ((mem_hiddenShares A B T.1).mp T.2).1⟩ i • tables j a)) = 0 := by
  rw [Finset.sum_add_distrib]
  have h1 : (∑ i : Party, ∑ T : visibleShares A B,
      c ⟨T.1, ((mem_visibleShares A B T.1).mp T.2).1⟩ i • F (keysVis T) a) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun T _ => by rw [← Finset.sum_smul, hc_sum _, zero_smul]
  have h2 : (∑ i : Party, ∑ j : Fin (hiddenShares A B).card,
      let T := (hiddenShares A B).equivFin.symm j
      c ⟨T.1, ((mem_hiddenShares A B T.1).mp T.2).1⟩ i • tables j a) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by rw [← Finset.sum_smul, hc_sum _, zero_smul]
  rw [h1, h2, add_zero]

/-- **PRZS Security Theorem (CDI '05)**: distinguishing real PRZS from ideal zero-sharing reduces in
`|(hiddenShares A B)|` hops to single-key PRF security (`Cslib.Crypto.PRF.advantage`). -/
theorem przs_advantage_le (A : AccessStructure Party) [DecidablePred A.authorized]
    [Fintype Key] [Nonempty Key] [Fintype Id] [DecidableEq Id] [AddCommGroup G] [Fintype G]
    (B : Finset Party) (c : maxUnqual A → Party → ℤ)
    (hc_supp : ∀ (T : maxUnqual A) (i : Party), i ∈ T.1 → c T i = 0)
    (F : Key → Id → G) (Adv : PRZSAdversary A B Key Id G) :
    przsAdvantage A B c F Adv ≤
      ∑ j ∈ Finset.range (hiddenShares A B).card,
        PRF.advantage F (przsReduction A B c F j Adv) := by
  let contrib : maxUnqual A → G → (Party → G) := fun T r i => c T i • r
  have hprog : przsRealExperiment A B c F Adv = (do
      let keys ← ProbComp.uniform (maxUnqual A → Key)
      (Adv (restrictVisibleKeys A B keys)).run fun a =>
        pure (∑ T : maxUnqual A, contrib T (F (keys T) a))) := by
    simp only [przsRealExperiment]
    congr 1; funext keys; congr 1; funext a; congr 1; funext i
    rw [przsShare_eq_sum_maxUnqual A c hc_supp, Finset.sum_apply]
  have hreal : ProbComp.eval (przsRealExperiment A B c F Adv) =
      ProbComp.eval (PRF.multiKeyRealExperiment F (aggToMultiKeyAdv A B contrib F Adv)) := by
    rw [hprog, eval_aggReal_eq_multiKey A B contrib F Adv]
  have hideal : ProbComp.eval (przsIdealExperiment A B c F Adv) =
      ProbComp.eval (PRF.multiKeyIdealExperiment (aggToMultiKeyAdv A B contrib F Adv)) := by
    rw [eval_aggIdeal_eq_multiKey]
    simp only [przsIdealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
    congr 1 with keysVis : 1; congr 1 with tables : 1
    congr 2; funext a; congr 1; funext i
    simp only [Pi.add_apply, Finset.sum_apply, contrib]
  rw [przsAdvantage, hreal, hideal]
  exact PRF.multiKeyAdvantage_le_sum F (aggToMultiKeyAdv A B contrib F Adv)

/-- **Single-hop threshold PRZS bound**: for `(n, t)` threshold sharing with `t + 2 ≤ n` and a
maximally corrupted coalition `|B| = t`, PRZS reduces to a **single** PRF advantage (`1` hop). -/
theorem przs_threshold_advantage_le_single {n t : ℕ} (ht : t + 2 ≤ n)
    [Fintype Key] [Nonempty Key] [Fintype Id] [DecidableEq Id] [AddCommGroup G] [Fintype G]
    {B : Finset (Fin n)} (hcard : B.card = t) (F : Key → Id → G)
    (Adv : PRZSAdversary (AccessStructure.threshold (Fin n) (t + 1)) B Key Id G) :
    przsAdvantage (AccessStructure.threshold (Fin n) (t + 1)) B (przsThresholdWeights ht) F Adv ≤
      PRF.advantage F
        (przsReduction (AccessStructure.threshold (Fin n) (t + 1)) B
          (przsThresholdWeights ht) F 0 Adv) := by
  have h1 := przs_advantage_le (AccessStructure.threshold (Fin n) (t + 1)) B
    (przsThresholdWeights ht) (fun T _ hi => przsThresholdWeights_eq_zero_of_mem ht T hi) F Adv
  rw [hiddenShares_threshold_card_eq_one (by omega) hcard] at h1
  simpa using h1

/-- Membership helper: any `t`-subset of `Fin (t + 2)` lies in `maxUnqual`. -/
theorem mem_maxUnqual_threshold_add_two {t : ℕ} {B : Finset (Fin (t + 2))}
    (hcard : B.card = t) :
    B ∈ maxUnqual (AccessStructure.threshold (Fin (t + 2)) (t + 1)) := by
  rw [maxUnqual_threshold_eq_powersetCard (by omega), Finset.mem_powersetCard]
  exact ⟨Finset.subset_univ B, hcard⟩

/-- Exact uniformity of the ideal hidden zero-sharing when `n = t + 2` and `|B| = t` (including
`(n = 3, t = 1)`): the single hidden share `r : G` pushed through `przsThresholdWeights` is
uniformly distributed on the entire subgroup `zeroSumSubgroup B G` of zero-sum completions outside
`B`. -/
theorem przsThreshold_ideal_eq_uniformZeroSum {t : ℕ} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {B : Finset (Fin (t + 2))} (hcard : B.card = t) :
    let T : maxUnqual (AccessStructure.threshold (Fin (t + 2)) (t + 1)) :=
      ⟨B, mem_maxUnqual_threshold_add_two hcard⟩
    (uniformOfFintype G).map (fun r =>
        (⟨fun i => przsThresholdWeights (n := t + 2) (t := t) le_rfl T i • r,
          ⟨fun i hi => by
              dsimp only
              rw [przsThresholdWeights_eq_zero_of_mem le_rfl T hi, zero_smul],
            by rw [← Finset.sum_smul, przsThresholdWeights_sum_eq_zero le_rfl T,
              zero_smul]⟩⟩ : zeroSumSubgroup B G)) =
      uniformOfFintype (zeroSumSubgroup B G) := by
  intro T
  let p₁ : Fin (t + 2) := przsThresholdP1 le_rfl T
  let p₂ : Fin (t + 2) := przsThresholdP2 le_rfl T
  have hp₁B : p₁ ∉ B := przsThresholdP1_not_mem le_rfl T
  have hp₂B : p₂ ∉ B := przsThresholdP2_not_mem le_rfl T
  have hne : p₂ ≠ p₁ := przsThresholdP2_ne_P1 le_rfl T
  have hcompl : (Finset.univ : Finset (Fin (t + 2))) \ B = {p₁, p₂} := by
    have hsub : {p₁, p₂} ⊆ (Finset.univ : Finset (Fin (t + 2))) \ B := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp₁B⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp₂B⟩
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [Finset.card_pair hne.symm, Finset.card_sdiff_of_subset (Finset.subset_univ B),
      Finset.card_univ, Fintype.card_fin, hcard]
    omega
  let φ : G →+ zeroSumSubgroup B G :=
    { toFun := fun r =>
        ⟨fun i => przsThresholdWeights le_rfl T i • r,
          ⟨fun i hi => by
            dsimp only; rw [przsThresholdWeights_eq_zero_of_mem le_rfl T hi, zero_smul],
            by rw [← Finset.sum_smul, przsThresholdWeights_sum_eq_zero le_rfl T, zero_smul]⟩⟩
      map_zero' := by ext i; simp
      map_add' := fun r₁ r₂ => by ext i; simp [smul_add] }
  refine uniformOfFintype_map_addHom φ fun ⟨v, hvB, hvSum⟩ => ⟨v p₁, Subtype.ext ?_⟩
  ext i
  by_cases hiB : i ∈ B
  · change przsThresholdWeights le_rfl T i • v p₁ = v i
    rw [przsThresholdWeights_eq_zero_of_mem le_rfl T hiB, zero_smul, hvB i hiB]
  · have hiC : i ∈ ({p₁, p₂} : Finset (Fin (t + 2))) :=
      hcompl ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiB⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiC
    rcases hiC with rfl | rfl
    · change przsThresholdWeights le_rfl T p₁ • v p₁ = v p₁; simp [przsThresholdWeights, p₁]
    · change przsThresholdWeights le_rfl T p₂ • v p₁ = v p₂
      have hsumC : ∑ x ∈ (Finset.univ : Finset (Fin (t + 2))) \ B, v x = 0 := by
        rw [Finset.sum_subset (Finset.subset_univ _)]
        · exact hvSum
        · intro x _ hx; exact hvB x (by simpa using hx)
      rw [hcompl, Finset.sum_pair hne.symm] at hsumC
      have hneg : - v p₁ = v p₂ := (eq_neg_of_add_eq_zero_right hsumC).symm
      simp [przsThresholdWeights, p₁, p₂, hne, hneg]

end PRZS

end PRSSAndPRZS

/-! ## Section 5: Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- The `(3, 1)` threshold access structure (any 2 of 3 parties reconstruct, any 1 learns
nothing). -/
abbrev witness31Access : AccessStructure (Fin 3) := AccessStructure.threshold (Fin 3) 2

/-- Non-vacuity witness for `(n = 3, t = 1)` over `ZMod 7`: verifies `C(3, 1) = 3` total shares,
`C(2, 1) = 2` shares per party (`|Share| = 49`), authorized reconstruction on `{0, 1}`,
unauthorized privacy on `{0}`, exact zero-communication local multiplication `5 * 4 = 6 (mod 7)`
with `2 * 1 < 3`, and single-hop PRSS/PRZS hidden-set count `1`. -/
theorem witness_threshold_3_1_zmod7 :
    let S := replicatedUniformAccessScheme witness31Access (ZMod 7) (by decide)
    (maxUnqual witness31Access).card = 3 ∧
      (∀ i : Fin 3, ((maxUnqual witness31Access).filter (i ∉ ·)).card = 2) ∧
      (∀ i : Fin 3, Fintype.card (ReplicatedShare witness31Access (ZMod 7) i) = 49) ∧
      (hiddenShares witness31Access ({0} : Finset (Fin 3))).card = 1 ∧
      (∃ (x y : maxUnqual witness31Access → ZMod 7),
        (∑ T : maxUnqual witness31Access, x T) = 5 ∧
        (∑ T : maxUnqual witness31Access, y T) = 4 ∧
        replicatedReconstruct witness31Access ({0, 1} : Finset (Fin 3))
          (fun i => replicatedShareOfAdditive witness31Access x i.1) = 5 ∧
        (∑ i : Fin 3, rssLocalMulShare (n := 3) (t := 1) (by decide) i
          (replicatedShareOfAdditive witness31Access x i)
          (replicatedShareOfAdditive witness31Access y i)) = (6 : ZMod 7)) ∧
      (∀ s₀ s₁ : ZMod 7,
        S.viewDist (uniformOfFintype _) {0} s₀ = S.viewDist (uniformOfFintype _) {0} s₁) := by
  intro S
  have hcard : (maxUnqual witness31Access).card = 3 := by
    simpa [witness31Access] using maxUnqual_threshold_card (n := 3) (t := 1) (by decide)
  have hparty : ∀ i : Fin 3, ((maxUnqual witness31Access).filter (i ∉ ·)).card = 2 := fun i => by
    simpa [witness31Access] using
      replicated_threshold_partyShare_card (n := 3) (t := 1) (by decide) i
  have halph : ∀ i : Fin 3, Fintype.card (ReplicatedShare witness31Access (ZMod 7) i) = 49 :=
    fun i => by rw [replicated_shareAlphabet_card, hparty i, ZMod.card]; rfl
  have hhid : (hiddenShares witness31Access ({0} : Finset (Fin 3))).card = 1 := by
    simpa [witness31Access] using
      hiddenShares_threshold_card_eq_one (n := 3) (t := 1) (by decide) (B := {0}) (by decide)
  let x : maxUnqual witness31Access → ZMod 7 := fun T =>
    if T.1 = {0} then 1 else if T.1 = {1} then 2 else 2
  let y : maxUnqual witness31Access → ZMod 7 := fun T =>
    if T.1 = {0} then 3 else if T.1 = {1} then 1 else 0
  have hmu : maxUnqual witness31Access = {{0}, {1}, {2}} := by decide
  have hsumx : ∑ T : maxUnqual witness31Access, x T = 5 := by
    rw [Finset.sum_coe_sort _
      (fun T => if T = {0} then (1 : ZMod 7) else if T = {1} then 2 else 2), hmu]; decide
  have hsumy : ∑ T : maxUnqual witness31Access, y T = 4 := by
    rw [Finset.sum_coe_sort _
      (fun T => if T = {0} then (3 : ZMod 7) else if T = {1} then 1 else 0), hmu]; decide
  refine ⟨hcard, hparty, halph, hhid, ⟨x, y, hsumx, hsumy, ?_, ?_⟩, fun s₀ s₁ => ?_⟩
  · rw [replicatedReconstruct_ofAdditive witness31Access x (by decide), hsumx]
  · rw [rss_local_mul_of_two_mul_lt (n := 3) (t := 1) (by decide) x y, hsumx, hsumy]; decide
  · exact S.viewDist_eq_of_not_authorized (Set.mem_singleton _)
      (show ¬ witness31Access.authorized {0} by decide) s₀ s₁

/-- Minimal authorized generating sets `{{0, 1}, {0, 2}, {1, 2, 3}}` for a 4-party non-threshold
monotone access structure (`P₀` with either `P₁` or `P₂`, or `{P₁, P₂, P₃}` together). -/
@[expose] def witnessNonThreshGenerators : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {1, 2, 3}}

/-- Non-threshold 4-party monotone access structure generated by `{{0, 1}, {0, 2}, {1, 2, 3}}`. -/
@[expose] def witnessNonThreshAccess : AccessStructure (Fin 4) :=
  AccessStructure.ofSets (witnessNonThreshGenerators : Set (Finset (Fin 4)))

instance : DecidablePred witnessNonThreshAccess.authorized := fun s =>
  decidable_of_iff (∃ b ∈ witnessNonThreshGenerators, b ⊆ s) (by simp [witnessNonThreshAccess])

/-- `witnessNonThreshAccess` is genuinely non-threshold: `{0, 1}` of size `2` is authorized while
`{0, 3}` of size `2` is not. -/
theorem witnessNonThreshAccess_ne_threshold (k : ℕ) :
    witnessNonThreshAccess ≠ AccessStructure.threshold (Fin 4) k := by
  intro h
  have h01 : witnessNonThreshAccess.authorized ({0, 1} : Finset (Fin 4)) := by decide
  have h03 : ¬ witnessNonThreshAccess.authorized ({0, 3} : Finset (Fin 4)) := by decide
  rw [h, AccessStructure.threshold_authorized_iff] at h01 h03
  have hc1 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  have hc3 : ({0, 3} : Finset (Fin 4)).card = 2 := by decide
  omega

/-- Non-vacuity witness for the non-threshold 4-party monotone access structure over `ZMod 7`:
verifies exact maximal unqualified sets `{{0, 3}, {1, 2}, {1, 3}, {2, 3}}` (`4` total shares),
heterogeneous per-party share counts `(3, 2, 2, 1)`, authorized reconstruction on `{0, 1}` and
`{1, 2, 3}`, and exact perfect privacy on unauthorized coalitions `{0, 3}` and `{1, 2}`. -/
theorem witness_nonThreshold_4party_zmod7 :
    let S := replicatedUniformAccessScheme witnessNonThreshAccess (ZMod 7) (by decide)
    (∀ k : ℕ, witnessNonThreshAccess ≠ AccessStructure.threshold (Fin 4) k) ∧
      maxUnqual witnessNonThreshAccess = {{0, 3}, {1, 2}, {1, 3}, {2, 3}} ∧
      (maxUnqual witnessNonThreshAccess).card = 4 ∧
      ((maxUnqual witnessNonThreshAccess).filter ((0 : Fin 4) ∉ ·)).card = 3 ∧
      ((maxUnqual witnessNonThreshAccess).filter ((1 : Fin 4) ∉ ·)).card = 2 ∧
      ((maxUnqual witnessNonThreshAccess).filter ((2 : Fin 4) ∉ ·)).card = 2 ∧
      ((maxUnqual witnessNonThreshAccess).filter ((3 : Fin 4) ∉ ·)).card = 1 ∧
      (∀ (r : ReplicatedKey witnessNonThreshAccess (ZMod 7)) (s : ZMod 7),
        S.reconstruct {0, 1} (S.view {0, 1} r s) = s ∧
        S.reconstruct {1, 2, 3} (S.view {1, 2, 3} r s) = s) ∧
      (∀ s₀ s₁ : ZMod 7,
        S.viewDist (uniformOfFintype _) {0, 3} s₀ = S.viewDist (uniformOfFintype _) {0, 3} s₁ ∧
        S.viewDist (uniformOfFintype _) {1, 2} s₀ = S.viewDist (uniformOfFintype _) {1, 2} s₁) := by
  intro S
  refine ⟨witnessNonThreshAccess_ne_threshold, by decide, by decide, by decide, by decide,
    by decide, by decide, fun r s => ?_, fun s₀ s₁ => ?_⟩
  · exact ⟨S.reconstruct_view_eq_secret r s
        (show witnessNonThreshAccess.authorized {0, 1} by decide),
      S.reconstruct_view_eq_secret r s
        (show witnessNonThreshAccess.authorized {1, 2, 3} by decide)⟩
  · exact ⟨S.viewDist_eq_of_not_authorized (Set.mem_singleton _)
        (show ¬ witnessNonThreshAccess.authorized {0, 3} by decide) s₀ s₁,
      S.viewDist_eq_of_not_authorized (Set.mem_singleton _)
        (show ¬ witnessNonThreshAccess.authorized {1, 2} by decide) s₀ s₁⟩

end Witnesses

end PaperLib.InformationTheory.Cryptography.SecretSharing
