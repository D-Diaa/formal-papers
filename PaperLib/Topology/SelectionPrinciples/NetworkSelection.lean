module

public import PaperLib.Topology.Cardinal.Defs
public import PaperLib.Topology.Compactness.CountableNetwork
public import PaperLib.Topology.SelectionPrinciples.ContinuumCardinals
public import PaperLib.Topology.SelectionPrinciples.Games
public import TauCeti.Topology.Baire.Perfect

import Mathlib.Topology.Instances.Rat

/-!
# Network Selection Principles ($\mathrm{S}_1(\mathrm{Nw})$ and $\mathrm{S}_{\mathrm{fin}}$)

Topological selection principles on the family $\mathrm{Nw}(X)$ of countable topological networks
of a topological space $X$, introduced by Bonanzinga and Giacopello (*Atti Accad. Peloritana
Pericolanti* 101(2), A11 (2023)):

- `Topology.countableNetworks`: the collection $\mathrm{Nw}(X)$ of all countable topological
  networks on $X$, nonempty if and only if $nw(X) \le \aleph_0$.
- `Topology.IsMNwSelective`: M-nw-selective spaces ($\mathrm{S}_{\mathrm{fin}}(\mathrm{Nw}(X),
  \mathrm{Nw}(X))$).
- `Topology.IsRNwSelective`: R-nw-selective spaces ($\mathrm{S}_1(\mathrm{Nw}(X),
  \mathrm{Nw}(X))$).
- `Topology.BgzRNwSelectiveCardBound`, `Topology.BgzMNwSelectiveCardBound`: explicit `Prop`
  statements of the two cardinality bounds for Hausdorff R-nw-selective and M-nw-selective spaces
  formulated in the preprint of Bonanzinga, Giacopello, and Zdomskyy (*On some selection principles
  with networks*).
- Sufficient conditions from countability and second-countability
  (`Topology.isRNwSelective_of_countable_of_secondCountable`,
  `Topology.isMNwSelective_of_countable_of_secondCountable`) and concrete witnesses on $\mathbb{Q}$.

## Main declarations

- `Topology.countableNetworks`, `Topology.countableNetworks_def`,
  `Topology.mem_countableNetworks_iff`,
  `Topology.nonempty_countableNetworks_iff_networkWeight_le_aleph0`
- `Topology.IsMNwSelective`, `Topology.isMNwSelective_def`, `Topology.isMNwSelective_iff`
- `Topology.IsRNwSelective`, `Topology.isRNwSelective_def`, `Topology.isRNwSelective_iff`,
  `Topology.IsRNwSelective.isMNwSelective`
- `Topology.BgzRNwSelectiveCardBound`, `Topology.bgzRNwSelectiveCardBound_def`,
  `Topology.bgzRNwSelectiveCardBound_iff`
- `Topology.BgzMNwSelectiveCardBound`, `Topology.bgzMNwSelectiveCardBound_def`,
  `Topology.bgzMNwSelectiveCardBound_iff`
- `Topology.isRNwSelective_of_countable_of_secondCountable`,
  `Topology.isMNwSelective_of_countable_of_secondCountable`,
  `Topology.isRNwSelective_rat`, `Topology.isMNwSelective_rat`
-/

@[expose] public section

open Set
open scoped Cardinal

namespace Topology

section NetworkSelectionDefs

variable (X : Type*) [TopologicalSpace X]

/-- The family $\mathrm{Nw}(X)$ of all countable topological networks for a topological space $X$.
-/
def countableNetworks : Set (Set (Set X)) :=
  {𝒩 : Set (Set X) | 𝒩.Countable ∧ TopologicalSpace.IsTopologicalNetwork 𝒩}

theorem countableNetworks_def :
    countableNetworks X =
      {𝒩 : Set (Set X) | 𝒩.Countable ∧ TopologicalSpace.IsTopologicalNetwork 𝒩} :=
  rfl

variable {X} in
@[simp, grind =]
theorem mem_countableNetworks_iff {𝒩 : Set (Set X)} :
    𝒩 ∈ countableNetworks X ↔ 𝒩.Countable ∧ TopologicalSpace.IsTopologicalNetwork 𝒩 :=
  Iff.rfl

/-- `Topology.countableNetworks X` is nonempty if and only if $X$ has countable network weight
$nw(X) \le \aleph_0$. -/
theorem nonempty_countableNetworks_iff_networkWeight_le_aleph0 :
    (countableNetworks X).Nonempty ↔ TopologicalSpace.networkWeight X ≤ Cardinal.aleph0 := by
  simp only [Set.Nonempty, mem_countableNetworks_iff,
    TopologicalSpace.networkWeight_le_aleph0_iff]

/-- **M-nw-selective space** (Bonanzinga--Giacopello, 2023): $X$ satisfies
$\mathrm{S}_{\mathrm{fin}}(\mathrm{Nw}(X), \mathrm{Nw}(X))$, i.e., for every sequence
$(\mathcal{N}_n)_{n \in \mathbb{N}}$ of countable networks for $X$, there exist finite subsets
$\mathcal{F}_n \subseteq \mathcal{N}_n$ whose union $\bigcup_{n \in \mathbb{N}} \mathcal{F}_n$ is
a network for $X$. -/
def IsMNwSelective : Prop :=
  HasFinSelection (countableNetworks X) {𝒩 : Set (Set X) |
    TopologicalSpace.IsTopologicalNetwork 𝒩}

theorem isMNwSelective_def :
    IsMNwSelective X =
      HasFinSelection (countableNetworks X) {𝒩 : Set (Set X) |
        TopologicalSpace.IsTopologicalNetwork 𝒩} :=
  rfl

variable {X} in
@[simp, grind =]
theorem isMNwSelective_iff :
    IsMNwSelective X ↔
      ∀ 𝒩 : ℕ → Set (Set X), (∀ n, 𝒩 n ∈ countableNetworks X) →
        ∃ ℱ : ℕ → Set (Set X), (∀ n, ℱ n ⊆ 𝒩 n ∧ (ℱ n).Finite) ∧
          TopologicalSpace.IsTopologicalNetwork (⋃ n, ℱ n) :=
  hasFinSelection_iff

/-- **R-nw-selective space** (Bonanzinga--Giacopello, 2023): $X$ satisfies
$\mathrm{S}_1(\mathrm{Nw}(X), \mathrm{Nw}(X))$, i.e., for every sequence
$(\mathcal{N}_n)_{n \in \mathbb{N}}$ of countable networks for $X$, there exist elements
$F_n \in \mathcal{N}_n$ such that $\{F_n : n \in \mathbb{N}\}$ is a network for $X$. -/
def IsRNwSelective : Prop :=
  HasSingleSelection (countableNetworks X) {𝒩 : Set (Set X) |
    TopologicalSpace.IsTopologicalNetwork 𝒩}

theorem isRNwSelective_def :
    IsRNwSelective X =
      HasSingleSelection (countableNetworks X) {𝒩 : Set (Set X) |
        TopologicalSpace.IsTopologicalNetwork 𝒩} :=
  rfl

variable {X} in
@[simp, grind =]
theorem isRNwSelective_iff :
    IsRNwSelective X ↔
      ∀ 𝒩 : ℕ → Set (Set X), (∀ n, 𝒩 n ∈ countableNetworks X) →
        ∃ F : ℕ → Set X, (∀ n, F n ∈ 𝒩 n) ∧
          TopologicalSpace.IsTopologicalNetwork (Set.range F) :=
  hasSingleSelection_iff

variable {X} in
/-- Every R-nw-selective space is M-nw-selective. -/
theorem IsRNwSelective.isMNwSelective (h : IsRNwSelective X) : IsMNwSelective X :=
  h.hasFinSelection

end NetworkSelectionDefs

section BgzPreprintHypotheses

/-- **Cited preprint bound (Bonanzinga--Giacopello--Zdomskyy, *On some selection principles with
networks*, preprint)**: every Hausdorff R-nw-selective space $X$ without isolated points satisfying
$nw(X) \le \aleph_0$ and $w(X) < \mathrm{cov}(\mathcal{M})$ has cardinality
$|X| < \mathrm{cov}(\mathcal{M})$. -/
def BgzRNwSelectiveCardBound.{u} : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [PerfectSpace X],
    TopologicalSpace.networkWeight X ≤ Cardinal.aleph0 →
    TopologicalSpace.topologicalWeight X < Cardinal.lift.{u} Cardinal.covMeager →
    IsRNwSelective X →
    #X < Cardinal.lift.{u} Cardinal.covMeager

theorem bgzRNwSelectiveCardBound_def.{u} :
    BgzRNwSelectiveCardBound.{u} =
      (∀ (X : Type u) [TopologicalSpace X] [T2Space X] [PerfectSpace X],
        TopologicalSpace.networkWeight X ≤ Cardinal.aleph0 →
        TopologicalSpace.topologicalWeight X < Cardinal.lift.{u} Cardinal.covMeager →
        IsRNwSelective X →
        #X < Cardinal.lift.{u} Cardinal.covMeager) :=
  rfl

@[simp, grind =]
theorem bgzRNwSelectiveCardBound_iff.{u} :
    BgzRNwSelectiveCardBound.{u} ↔
      ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [PerfectSpace X],
        TopologicalSpace.networkWeight X ≤ Cardinal.aleph0 →
        TopologicalSpace.topologicalWeight X < Cardinal.lift.{u} Cardinal.covMeager →
        IsRNwSelective X →
        #X < Cardinal.lift.{u} Cardinal.covMeager :=
  Iff.rfl

/-- **Cited preprint bound (Bonanzinga--Giacopello--Zdomskyy, *On some selection principles with
networks*, preprint)**: every Hausdorff M-nw-selective space $X$ satisfying $nw(X) \le \aleph_0$
and $w(X) < \mathfrak{d}$ has cardinality $|X| < \mathfrak{d}$. -/
def BgzMNwSelectiveCardBound.{u} : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X],
    TopologicalSpace.networkWeight X ≤ Cardinal.aleph0 →
    TopologicalSpace.topologicalWeight X < Cardinal.lift.{u} Cardinal.dominatingNumber →
    IsMNwSelective X →
    #X < Cardinal.lift.{u} Cardinal.dominatingNumber

theorem bgzMNwSelectiveCardBound_def.{u} :
    BgzMNwSelectiveCardBound.{u} =
      (∀ (X : Type u) [TopologicalSpace X] [T2Space X],
        TopologicalSpace.networkWeight X ≤ Cardinal.aleph0 →
        TopologicalSpace.topologicalWeight X < Cardinal.lift.{u} Cardinal.dominatingNumber →
        IsMNwSelective X →
        #X < Cardinal.lift.{u} Cardinal.dominatingNumber) :=
  rfl

@[simp, grind =]
theorem bgzMNwSelectiveCardBound_iff.{u} :
    BgzMNwSelectiveCardBound.{u} ↔
      ∀ (X : Type u) [TopologicalSpace X] [T2Space X],
        TopologicalSpace.networkWeight X ≤ Cardinal.aleph0 →
        TopologicalSpace.topologicalWeight X < Cardinal.lift.{u} Cardinal.dominatingNumber →
        IsMNwSelective X →
        #X < Cardinal.lift.{u} Cardinal.dominatingNumber :=
  Iff.rfl

end BgzPreprintHypotheses

section BasicProperties

/-- Every nonempty countable second-countable topological space is R-nw-selective. -/
theorem isRNwSelective_of_countable_of_secondCountable {X : Type*} [TopologicalSpace X]
    [Nonempty X] [Countable X] [SecondCountableTopology X] : IsRNwSelective X := by
  classical
  rw [isRNwSelective_iff]
  intro 𝒩 h𝒩
  obtain ⟨ℬ, hℬcnt, _, hℬbasis⟩ := TopologicalSpace.exists_countable_basis X
  have : Countable ℬ := hℬcnt.to_subtype
  let Pair := {p : X × ℬ // p.1 ∈ p.2.1}
  have : Nonempty Pair := by
    let x₀ : X := Classical.arbitrary X
    obtain ⟨B, hB, hxB, _⟩ := hℬbasis.exists_subset_of_mem_open (mem_univ x₀) isOpen_univ
    exact ⟨⟨(x₀, ⟨B, hB⟩), hxB⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat Pair
  have hex : ∀ n : ℕ, ∃ N ∈ 𝒩 n, (e n).1.1 ∈ N ∧ N ⊆ (e n).1.2.1 := fun n ↦
    (h𝒩 n).2.exists_mem_subset (hℬbasis.isOpen (e n).1.2.2) (e n).2
  choose F hFmem hFx hFB using hex
  refine ⟨F, hFmem, TopologicalSpace.isTopologicalNetwork_iff.mpr fun W hWo x hxW ↦ ?_⟩
  obtain ⟨B, hB, hxB, hBW⟩ := hℬbasis.exists_subset_of_mem_open hxW hWo
  obtain ⟨n, hn⟩ := he ⟨(x, ⟨B, hB⟩), hxB⟩
  refine ⟨F n, ⟨n, rfl⟩, ?_, ?_⟩
  · have h1 := hFx n; rw [hn] at h1; exact h1
  · have h2 := hFB n; rw [hn] at h2; exact h2.trans hBW

/-- Every nonempty countable second-countable topological space is M-nw-selective. -/
theorem isMNwSelective_of_countable_of_secondCountable {X : Type*} [TopologicalSpace X]
    [Nonempty X] [Countable X] [SecondCountableTopology X] : IsMNwSelective X :=
  isRNwSelective_of_countable_of_secondCountable.isMNwSelective

/-- Concrete witness: the rational numbers $\mathbb{Q}$ are R-nw-selective. -/
theorem isRNwSelective_rat : IsRNwSelective ℚ :=
  isRNwSelective_of_countable_of_secondCountable

/-- Concrete witness: the rational numbers $\mathbb{Q}$ are M-nw-selective. -/
theorem isMNwSelective_rat : IsMNwSelective ℚ :=
  isMNwSelective_of_countable_of_secondCountable

end BasicProperties

end Topology
end
