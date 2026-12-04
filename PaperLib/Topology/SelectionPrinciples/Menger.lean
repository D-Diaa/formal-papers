module

public import PaperLib.Topology.SelectionPrinciples.Basic
public import PaperLib.Topology.SelectionPrinciples.GammaSets
public import PaperLib.Topology.SelectionPrinciples.StarSelection
public import Mathlib.Topology.Compactness.Lindelof

import PaperLib.Topology.Compactness.SelectionGames.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Menger Spaces and the Selection Hierarchy

Further theory of Menger topological spaces (`Topology.IsMengerSpace` from
`PaperLib.Topology.SelectionPrinciples.StarSelection`), developing explicit and
`Finset`-indexed characterizations, selection-principle equivalences (`HasFinSelection` and
`HasUnionFinSelection` on unrestricted and proper open covers), covering-hierarchy implications,
structural stability, and separating witnesses:

- `Topology.isMengerSpace_iff_explicit`, `Topology.isMengerSpace_iff_finset`, and equivalences with
  `HasFinSelection` and `HasUnionFinSelection` on both unrestricted open covers and
  `properOpenCovers`, alongside the corresponding `HasSingleSelection` equivalences for
  `Topology.IsRothbergerSpace`.
- Covering hierarchy: `HasGammaProperty.isMengerSpace`, `IsMengerSpace.of_compactSpace`,
  `IsMengerSpace.of_sigmaCompactSpace`, `IsMengerSpace.toLindelofSpace`, `IsMengerSpace.of_isEmpty`,
  and `IsMengerSpace.of_countable`.
- Structural stability: continuous surjective images, homeomorphism invariance, closed embeddings
  and closed subspaces, quotients, disjoint sums, and countable topological sigma types.
- Separating witnesses: `Empty` (Menger but not Rothberger), `[0, 1]` and `ℝ` (compact and
  $\sigma$-compact Menger spaces that are not Rothberger), $\mathbb{N}^{\mathbb{N}}$ (Lindelöf but
  not Menger), and countable Rothberger-Menger spaces $\mathbb{N}$ and $\mathbb{Q}$.

## Main declarations

- `Topology.isMengerSpace_iff_explicit`, `Topology.isMengerSpace_iff_finset`,
  `Topology.isMengerSpace_iff_hasFinSelection`,
  `Topology.isMengerSpace_iff_hasFinSelection_properOpenCovers`,
  `Topology.isMengerSpace_iff_hasUnionFinSelection`,
  `Topology.isMengerSpace_iff_hasUnionFinSelection_properOpenCovers`,
  `Topology.isRothbergerSpace_iff_hasSingleSelection`,
  `Topology.isRothbergerSpace_iff_hasSingleSelection_properOpenCovers`.
- `Topology.HasGammaProperty.isMengerSpace`, `Topology.IsMengerSpace.of_compactSpace`,
  `Topology.IsMengerSpace.of_sigmaCompactSpace`, `Topology.IsMengerSpace.toLindelofSpace`,
  `Topology.IsMengerSpace.of_isEmpty`, `Topology.IsMengerSpace.of_countable`.
- `Topology.IsMengerSpace.of_continuous_surjective`,
  `Topology.IsRothbergerSpace.of_continuous_surjective`, `Topology.Homeomorph.isMengerSpace_iff`,
  `Topology.Homeomorph.isRothbergerSpace_iff`, `Topology.IsClosedEmbedding.isMengerSpace`,
  `Topology.IsMengerSpace.of_isClosed`, `Topology.IsClosedEmbedding.isRothbergerSpace`,
  `Topology.IsRothbergerSpace.of_isClosed`, `Topology.IsMengerSpace.sum`,
  `Topology.IsMengerSpace.sigma`, `Topology.IsMengerSpace.quot`,
  `Topology.IsMengerSpace.quotient`.
- `Topology.isMengerSpace_empty`, `Topology.isMengerSpace_nat`, `Topology.isMengerSpace_rat`,
  `Topology.isMengerSpace_Icc_zero_one`, `Topology.not_isRothbergerSpace_Icc_zero_one`,
  `Topology.isMengerSpace_real`, `Topology.not_isRothbergerSpace_real`,
  `Topology.lindelofSpace_baire`, `Topology.not_isMengerSpace_baire`,
  `Topology.exists_nontrivial_menger_separations`.

## Formalization notes

None.
-/

public section

open Filter Set

namespace Topology

/-! ### Explicit and selection-principle characterizations of Menger spaces -/

section MengerDefinition

/-- `IsMengerSpace X` holds if and only if $S_{\mathrm{fin}}$ holds on unrestricted open covers
of $X$. -/
theorem isMengerSpace_iff_hasFinSelection {X : Type*} [TopologicalSpace X] :
    IsMengerSpace X ↔
      HasFinSelection (unrestrictedCoversIn {U : Set X | IsOpen U})
        (unrestrictedCoversIn {U : Set X | IsOpen U}) := by
  rw [isMengerSpace_iff, openCovers_def]

/-- Explicit open-cover characterization of `Topology.IsMengerSpace`: for every sequence
$\langle \mathcal{U}_n \rangle_{n \in \mathbb{N}}$ of open covers of $X$ there exist finite
subfamilies $\mathcal{F}_n \subseteq \mathcal{U}_n$ such that
$\bigcup_{n \in \mathbb{N}} \bigcup \mathcal{F}_n = X$. -/
theorem isMengerSpace_iff_explicit {X : Type*} [TopologicalSpace X] :
    IsMengerSpace X ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ 𝒰 n = Set.univ) →
        ∃ ℱ : ℕ → Set (Set X),
          (∀ n, ℱ n ⊆ 𝒰 n ∧ (ℱ n).Finite) ∧ ⋃ n, ⋃₀ ℱ n = Set.univ := by
  rw [isMengerSpace_iff_hasFinSelection, hasFinSelection_iff]
  constructor
  · intro h 𝒰 h𝒰
    have h𝒰' : ∀ n, 𝒰 n ∈ unrestrictedCoversIn {U : Set X | IsOpen U} := fun n ↦
      mem_unrestrictedCoversIn_iff.mpr ⟨(h𝒰 n).1, isUnrestrictedCover_iff.mpr (h𝒰 n).2⟩
    obtain ⟨ℱ, hℱ, hcov⟩ := h 𝒰 h𝒰'
    refine ⟨ℱ, hℱ, ?_⟩
    rw [← Set.sUnion_iUnion]
    exact isUnrestrictedCover_iff.mp (mem_unrestrictedCoversIn_iff.mp hcov).2
  · intro h 𝒰 h𝒰
    have h𝒰' : ∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ 𝒰 n = Set.univ := fun n ↦
      ⟨fun U hU ↦ (mem_unrestrictedCoversIn_iff.mp (h𝒰 n)).1 hU,
        isUnrestrictedCover_iff.mp (mem_unrestrictedCoversIn_iff.mp (h𝒰 n)).2⟩
    obtain ⟨ℱ, hℱ, hcov⟩ := h 𝒰 h𝒰'
    refine ⟨ℱ, hℱ, mem_unrestrictedCoversIn_iff.mpr ⟨?_, ?_⟩⟩
    · intro U hU
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hU
      exact (h𝒰' n).1 U ((hℱ n).1 hn)
    · rw [isUnrestrictedCover_iff, Set.sUnion_iUnion]
      exact hcov

/-- `Finset`-valued characterization of `Topology.IsMengerSpace`. -/
theorem isMengerSpace_iff_finset {X : Type*} [TopologicalSpace X] :
    IsMengerSpace X ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ 𝒰 n = Set.univ) →
        ∃ ℱ : ℕ → Finset (Set X),
          (∀ n, (ℱ n : Set (Set X)) ⊆ 𝒰 n) ∧ ⋃ n, ⋃₀ (ℱ n : Set (Set X)) = Set.univ := by
  classical
  constructor
  · intro h 𝒰 h𝒰
    obtain ⟨ℱ, hℱ, hcov⟩ := isMengerSpace_iff_explicit.mp h 𝒰 h𝒰
    refine ⟨fun n ↦ (hℱ n).2.toFinset, fun n U hU ↦ ?_, ?_⟩
    · exact (hℱ n).1 ((hℱ n).2.mem_toFinset.mp (Finset.mem_coe.mp hU))
    · simpa only [Set.Finite.coe_toFinset] using hcov
  · intro h
    rw [isMengerSpace_iff_explicit]
    intro 𝒰 h𝒰
    obtain ⟨ℱ, hℱ, hcov⟩ := h 𝒰 h𝒰
    exact ⟨fun n ↦ (ℱ n : Set (Set X)), fun n ↦ ⟨hℱ n, (ℱ n).finite_toSet⟩, hcov⟩

/-- `IsMengerSpace X` holds if and only if $S_{\mathrm{fin}}(\mathcal{O}(X), \mathcal{O}(X))$
holds on proper open covers of $X$. -/
theorem isMengerSpace_iff_hasFinSelection_properOpenCovers {X : Type*} [TopologicalSpace X] :
    IsMengerSpace X ↔ HasFinSelection (properOpenCovers X) (properOpenCovers X) :=
  isMengerSpace_iff_hasFinSelection.trans
    PaperLib.Topology.hasFinSelection_properOpenCovers_iff_unrestricted.symm

/-- `IsMengerSpace X` holds if and only if $U_{\mathrm{fin}}$ holds on unrestricted open covers
of $X$. -/
theorem isMengerSpace_iff_hasUnionFinSelection {X : Type*} [TopologicalSpace X] :
    IsMengerSpace X ↔
      HasUnionFinSelection (unrestrictedCoversIn {U : Set X | IsOpen U})
        (unrestrictedCoversIn {U : Set X | IsOpen U}) := by
  rw [hasUnionFinSelection_iff]
  constructor
  · intro h 𝒰 h𝒰
    obtain ⟨ℱ, hℱ, hcov⟩ := (hasFinSelection_iff.mp (isMengerSpace_iff_hasFinSelection.mp h)) 𝒰 h𝒰
    refine ⟨ℱ, hℱ, Or.inl (mem_unrestrictedCoversIn_iff.mpr ⟨?_, ?_⟩)⟩
    · rintro _ ⟨n, rfl⟩
      exact isOpen_sUnion fun U hU ↦ (mem_unrestrictedCoversIn_iff.mp (h𝒰 n)).1 ((hℱ n).1 hU)
    · rw [isUnrestrictedCover_iff, Set.sUnion_range, ← Set.sUnion_iUnion]
      exact isUnrestrictedCover_iff.mp (mem_unrestrictedCoversIn_iff.mp hcov).2
  · intro h
    rw [isMengerSpace_iff_explicit]
    intro 𝒰 h𝒰
    have h𝒰' : ∀ n, 𝒰 n ∈ unrestrictedCoversIn {U : Set X | IsOpen U} := fun n ↦
      mem_unrestrictedCoversIn_iff.mpr ⟨(h𝒰 n).1, isUnrestrictedCover_iff.mpr (h𝒰 n).2⟩
    obtain ⟨ℱ, hℱ, hres⟩ := h 𝒰 h𝒰'
    refine ⟨ℱ, hℱ, ?_⟩
    rcases hres with hrng | ⟨n, hn⟩
    · simpa [Set.sUnion_range] using
        isUnrestrictedCover_iff.mp (mem_unrestrictedCoversIn_iff.mp hrng).2
    · exact Set.eq_univ_of_univ_subset (hn.symm.subset.trans (Set.subset_iUnion (fun n ↦ ⋃₀ ℱ n) n))

/-- `IsMengerSpace X` holds if and only if $U_{\mathrm{fin}}(\mathcal{O}(X), \mathcal{O}(X))$
holds on proper open covers of $X$. -/
theorem isMengerSpace_iff_hasUnionFinSelection_properOpenCovers {X : Type*} [TopologicalSpace X] :
    IsMengerSpace X ↔ HasUnionFinSelection (properOpenCovers X) (properOpenCovers X) := by
  classical
  rw [hasUnionFinSelection_iff]
  constructor
  · intro h 𝒰 h𝒰
    have h𝒰' : ∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ 𝒰 n = Set.univ := fun n ↦
      ⟨(mem_properOpenCovers_iff.mp (h𝒰 n)).1,
        (isProperCover_iff.mp (mem_properOpenCovers_iff.mp (h𝒰 n)).2).1⟩
    obtain ⟨ℱ, hℱ, hcov⟩ := isMengerSpace_iff_explicit.mp h 𝒰 h𝒰'
    refine ⟨ℱ, hℱ, ?_⟩
    by_cases hex : ∃ n, ⋃₀ ℱ n = Set.univ
    · exact Or.inr hex
    · push Not at hex
      refine Or.inl (mem_properOpenCovers_iff.mpr ⟨?_, isProperCover_iff.mpr ⟨?_, ?_⟩⟩)
      · rintro _ ⟨n, rfl⟩
        exact isOpen_sUnion fun U hU ↦ (h𝒰' n).1 U ((hℱ n).1 hU)
      · simpa only [Set.sUnion_range] using hcov
      · rintro ⟨n, hn⟩
        exact hex n hn
  · intro h
    rw [isMengerSpace_iff_explicit]
    intro 𝒰 h𝒰
    by_cases hex : ∃ n, Set.univ ∈ 𝒰 n
    · obtain ⟨n₀, hn₀⟩ := hex
      refine ⟨fun n ↦ if n = n₀ then {Set.univ} else ∅, fun n ↦ ?_, ?_⟩
      · dsimp only
        split_ifs with hn
        · exact ⟨Set.singleton_subset_iff.mpr (hn ▸ hn₀), Set.finite_singleton _⟩
        · exact ⟨Set.empty_subset _, Set.finite_empty⟩
      · refine Set.eq_univ_of_univ_subset
          (le_trans ?_ (Set.subset_iUnion (fun n ↦ ⋃₀ (if n = n₀ then {Set.univ} else ∅)) n₀))
        simp
    · push Not at hex
      have h𝒰' : ∀ n, 𝒰 n ∈ properOpenCovers X := fun n ↦
        mem_properOpenCovers_iff.mpr ⟨(h𝒰 n).1, isProperCover_iff.mpr ⟨(h𝒰 n).2, hex n⟩⟩
      obtain ⟨ℱ, hℱ, hres⟩ := h 𝒰 h𝒰'
      refine ⟨ℱ, hℱ, ?_⟩
      rcases hres with hrng | ⟨n, hn⟩
      · simpa [Set.sUnion_range] using
          (isProperCover_iff.mp (mem_properOpenCovers_iff.mp hrng).2).1
      · refine Set.eq_univ_of_univ_subset
          (hn.symm.subset.trans (Set.subset_iUnion (fun n ↦ ⋃₀ ℱ n) n))

/-- `IsRothbergerSpace X` holds if and only if $S_1$ holds on unrestricted open covers of $X$. -/
theorem isRothbergerSpace_iff_hasSingleSelection {X : Type*} [TopologicalSpace X] :
    IsRothbergerSpace X ↔
      HasSingleSelection (unrestrictedCoversIn {U : Set X | IsOpen U})
        (unrestrictedCoversIn {U : Set X | IsOpen U}) := by
  rw [isRothbergerSpace_iff, hasSingleSelection_iff]
  constructor
  · intro h 𝒰 h𝒰
    have h𝒰' : ∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ 𝒰 n = Set.univ := fun n ↦
      ⟨fun U hU ↦ (mem_unrestrictedCoversIn_iff.mp (h𝒰 n)).1 hU,
        isUnrestrictedCover_iff.mp (mem_unrestrictedCoversIn_iff.mp (h𝒰 n)).2⟩
    obtain ⟨U, hU, hcov⟩ := h 𝒰 h𝒰'
    refine ⟨U, hU, mem_unrestrictedCoversIn_iff.mpr ⟨?_, ?_⟩⟩
    · rintro _ ⟨n, rfl⟩
      exact (h𝒰' n).1 (U n) (hU n)
    · rw [isUnrestrictedCover_iff, Set.sUnion_range]
      exact hcov
  · intro h 𝒰 h𝒰
    have h𝒰' : ∀ n, 𝒰 n ∈ unrestrictedCoversIn {U : Set X | IsOpen U} := fun n ↦
      mem_unrestrictedCoversIn_iff.mpr ⟨(h𝒰 n).1, isUnrestrictedCover_iff.mpr (h𝒰 n).2⟩
    obtain ⟨U, hU, hcov⟩ := h 𝒰 h𝒰'
    refine ⟨U, hU, ?_⟩
    rw [← Set.sUnion_range]
    exact isUnrestrictedCover_iff.mp (mem_unrestrictedCoversIn_iff.mp hcov).2

/-- On a nonempty topological space $X$, `IsRothbergerSpace X` holds if and only if
$S_1(\mathcal{O}(X), \mathcal{O}(X))$ holds on proper open covers of $X$. -/
theorem isRothbergerSpace_iff_hasSingleSelection_properOpenCovers {X : Type*}
    [TopologicalSpace X] [Nonempty X] :
    IsRothbergerSpace X ↔ HasSingleSelection (properOpenCovers X) (properOpenCovers X) :=
  isRothbergerSpace_iff_hasSingleSelection.trans
    PaperLib.Topology.hasSingleSelection_properOpenCovers_iff_unrestricted.symm

end MengerDefinition

/-! ### Covering hierarchy: Rothberger, compact, $\sigma$-compact, countable, and Lindelöf -/

section MengerHierarchy

/-- Every nonempty $T_1$ topological space with property $(\gamma)$ is a Menger space. -/
theorem HasGammaProperty.isMengerSpace {X : Type*} [TopologicalSpace X] [T1Space X] [Nonempty X]
    (hγ : HasGammaProperty X) : IsMengerSpace X :=
  hγ.isRothbergerSpace.isMengerSpace

/-- Every compact topological space is a Menger space. -/
theorem IsMengerSpace.of_compactSpace {X : Type*} [TopologicalSpace X] [CompactSpace X] :
    IsMengerSpace X := by
  classical
  rw [isMengerSpace_iff_explicit]
  intro 𝒰 h𝒰
  obtain ⟨ℱ₀, hℱ₀_sub, hℱ₀_fin, hℱ₀_cov⟩ := isCompact_univ.elim_finite_subcover_image
    (b := 𝒰 0) (c := fun U ↦ U) (h𝒰 0).1
    (fun x _ ↦ by simpa using Set.mem_sUnion.mp ((h𝒰 0).2.symm ▸ Set.mem_univ x))
  refine ⟨fun n ↦ if n = 0 then ℱ₀ else ∅, fun n ↦ ?_, ?_⟩
  · cases n with
    | zero => exact ⟨hℱ₀_sub, hℱ₀_fin⟩
    | succ n => exact ⟨Set.empty_subset _, Set.finite_empty⟩
  · refine Set.eq_univ_of_univ_subset (hℱ₀_cov.trans (Set.iUnion₂_subset fun U hU ↦ ?_))
    have h₀ : ℱ₀ = (if (0 : ℕ) = 0 then ℱ₀ else ∅) := rfl
    exact (Set.subset_sUnion_of_mem hU).trans
      (h₀ ▸ Set.subset_iUnion (fun m ↦ ⋃₀ (if m = 0 then ℱ₀ else ∅)) 0)

/-- Every $\sigma$-compact topological space is a Menger space. -/
theorem IsMengerSpace.of_sigmaCompactSpace {X : Type*} [TopologicalSpace X] [SigmaCompactSpace X] :
    IsMengerSpace X := by
  rw [isMengerSpace_iff_explicit]
  intro 𝒰 h𝒰
  choose ℱ hℱ_sub hℱ_fin hℱ_cov using fun n ↦
    (isCompact_compactCovering X n).elim_finite_subcover_image (b := 𝒰 n) (c := fun U ↦ U)
      (h𝒰 n).1 (fun x _ ↦ by simpa using Set.mem_sUnion.mp ((h𝒰 n).2.symm ▸ Set.mem_univ x))
  refine ⟨ℱ, fun n ↦ ⟨hℱ_sub n, hℱ_fin n⟩, Set.eq_univ_of_univ_subset ?_⟩
  rw [← iUnion_compactCovering X]
  refine Set.iUnion_subset fun n ↦ (hℱ_cov n).trans (Set.iUnion₂_subset fun U hU ↦ ?_)
  exact (Set.subset_sUnion_of_mem hU).trans (Set.subset_iUnion (fun m ↦ ⋃₀ ℱ m) n)

/-- Every Menger space is a Lindelöf space. -/
theorem IsMengerSpace.toLindelofSpace {X : Type*} [TopologicalSpace X] (h : IsMengerSpace X) :
    LindelofSpace X := by
  refine isLindelof_univ_iff.mp (isLindelof_of_countable_subcover fun U hUo hsU ↦ ?_)
  let 𝒰 : Set (Set X) := Set.range U
  have h𝒰 : (∀ V ∈ 𝒰, IsOpen V) ∧ ⋃₀ 𝒰 = Set.univ := by
    refine ⟨?_, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact hUo i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsU (Set.mem_univ x))
      exact Set.mem_sUnion.mpr ⟨U i, ⟨i, rfl⟩, hi⟩
  obtain ⟨ℱ, hℱ, hcov⟩ := isMengerSpace_iff_explicit.mp h (fun _ ↦ 𝒰) (fun _ ↦ h𝒰)
  let 𝒱 : Set (Set X) := ⋃ n, ℱ n
  have h𝒱_cnt : 𝒱.Countable := Set.countable_iUnion fun n ↦ (hℱ n).2.countable
  have : Countable 𝒱 := h𝒱_cnt.to_subtype
  have h𝒱_sub : 𝒱 ⊆ 𝒰 := Set.iUnion_subset fun n ↦ (hℱ n).1
  choose idx hidx using fun V : 𝒱 ↦ h𝒱_sub V.2
  refine ⟨Set.range idx, Set.countable_range idx, fun x _ ↦ ?_⟩
  have hx : x ∈ ⋃ n, ⋃₀ ℱ n := hcov.symm ▸ Set.mem_univ x
  obtain ⟨n, V, hVn, hxV⟩ := by simpa only [Set.mem_iUnion, Set.mem_sUnion] using hx
  have hV𝒱 : V ∈ 𝒱 := Set.mem_iUnion.mpr ⟨n, hVn⟩
  exact Set.mem_iUnion₂.mpr ⟨idx ⟨V, hV𝒱⟩, ⟨⟨V, hV𝒱⟩, rfl⟩, (hidx ⟨V, hV𝒱⟩).symm ▸ hxV⟩

/-- Every empty topological space is a Menger space. -/
theorem IsMengerSpace.of_isEmpty {X : Type*} [TopologicalSpace X] [IsEmpty X] : IsMengerSpace X :=
  IsMengerSpace.of_compactSpace

/-- Every countable topological space is a Menger space. -/
theorem IsMengerSpace.of_countable {X : Type*} [TopologicalSpace X] [Countable X] :
    IsMengerSpace X := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact IsMengerSpace.of_isEmpty
  · exact IsRothbergerSpace.of_countable.isMengerSpace

end MengerHierarchy

/-! ### Stability under continuous surjections, homeomorphisms, closed subspaces, and sums -/

section MengerStability

/-- A continuous surjective image of a Menger space is a Menger space. -/
theorem IsMengerSpace.of_continuous_surjective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : IsMengerSpace X) {f : X → Y} (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) : IsMengerSpace Y := by
  classical
  rw [isMengerSpace_iff_explicit]
  intro 𝒱 h𝒱
  let 𝒰 : ℕ → Set (Set X) := fun n ↦ (fun V ↦ f ⁻¹' V) '' 𝒱 n
  have h𝒰 : ∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ 𝒰 n = Set.univ := fun n ↦ by
    refine ⟨?_, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · rintro _ ⟨V, hV, rfl⟩
      exact ((h𝒱 n).1 V hV).preimage hf_cont
    · obtain ⟨V, hV, hfxV⟩ := Set.mem_sUnion.mp ((h𝒱 n).2.symm ▸ Set.mem_univ (f x))
      exact Set.mem_sUnion.mpr ⟨f ⁻¹' V, ⟨V, hV, rfl⟩, hfxV⟩
  obtain ⟨𝒢, h𝒢, hcov⟩ := isMengerSpace_iff_explicit.mp hX 𝒰 h𝒰
  let pick : ℕ → Set X → Set Y := fun n U ↦
    if h : ∃ V ∈ 𝒱 n, f ⁻¹' V = U then h.choose else Set.univ
  let ℱ : ℕ → Set (Set Y) := fun n ↦ pick n '' 𝒢 n
  refine ⟨ℱ, fun n ↦ ⟨?_, (h𝒢 n).2.image _⟩, Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  · rintro _ ⟨U, hU, rfl⟩
    have hU𝒰 : U ∈ 𝒰 n := (h𝒢 n).1 hU
    dsimp only [pick]
    split_ifs with h
    · exact h.choose_spec.1
    · exact absurd hU𝒰 h
  · obtain ⟨x, rfl⟩ := hf_surj y
    have hx : x ∈ ⋃ n, ⋃₀ 𝒢 n := hcov.symm ▸ Set.mem_univ x
    obtain ⟨n, U, hUn, hxU⟩ := by simpa only [Set.mem_iUnion, Set.mem_sUnion] using hx
    have hU𝒰 : U ∈ 𝒰 n := (h𝒢 n).1 hUn
    refine Set.mem_iUnion.mpr ⟨n, Set.mem_sUnion.mpr ⟨pick n U, ⟨U, hUn, rfl⟩, ?_⟩⟩
    dsimp only [pick]
    split_ifs with h
    · change x ∈ f ⁻¹' h.choose
      rwa [h.choose_spec.2]
    · exact absurd hU𝒰 h

/-- A continuous surjective image of a Rothberger space is a Rothberger space. -/
theorem IsRothbergerSpace.of_continuous_surjective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : IsRothbergerSpace X) {f : X → Y} (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) : IsRothbergerSpace Y := by
  rw [isRothbergerSpace_iff]
  intro 𝒱 h𝒱
  let 𝒰 : ℕ → Set (Set X) := fun n ↦ (fun V ↦ f ⁻¹' V) '' 𝒱 n
  have h𝒰 : ∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ 𝒰 n = Set.univ := fun n ↦ by
    refine ⟨?_, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · rintro _ ⟨V, hV, rfl⟩
      exact ((h𝒱 n).1 V hV).preimage hf_cont
    · obtain ⟨V, hV, hfxV⟩ := Set.mem_sUnion.mp ((h𝒱 n).2.symm ▸ Set.mem_univ (f x))
      exact Set.mem_sUnion.mpr ⟨f ⁻¹' V, ⟨V, hV, rfl⟩, hfxV⟩
  obtain ⟨U, hU_mem, hU_cov⟩ := isRothbergerSpace_iff.mp hX 𝒰 h𝒰
  choose V hV_mem hV_eq using hU_mem
  refine ⟨V, hV_mem, Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf_surj y
  obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (hU_cov.symm ▸ Set.mem_univ x)
  have hxpre : x ∈ f ⁻¹' V n := by simpa only [← hV_eq n] using hxn
  exact Set.mem_iUnion.mpr ⟨n, hxpre⟩

/-- Homeomorphic spaces simultaneously satisfy or fail `Topology.IsMengerSpace`. -/
theorem Homeomorph.isMengerSpace_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : IsMengerSpace X ↔ IsMengerSpace Y :=
  ⟨fun h ↦ h.of_continuous_surjective e.continuous e.surjective,
    fun h ↦ h.of_continuous_surjective e.symm.continuous e.symm.surjective⟩

/-- Homeomorphic spaces simultaneously satisfy or fail `Topology.IsRothbergerSpace`. -/
theorem Homeomorph.isRothbergerSpace_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : IsRothbergerSpace X ↔ IsRothbergerSpace Y :=
  ⟨fun h ↦ h.of_continuous_surjective e.continuous e.surjective,
    fun h ↦ h.of_continuous_surjective e.symm.continuous e.symm.surjective⟩

/-- Every closed embedding into a Menger space has a Menger domain. -/
theorem IsClosedEmbedding.isMengerSpace {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsClosedEmbedding f) (hY : IsMengerSpace Y) : IsMengerSpace X := by
  classical
  rw [isMengerSpace_iff_explicit]
  intro 𝒰 h𝒰
  let 𝒲 : ℕ → Set (Set Y) := fun n ↦
    {V : Set Y | IsOpen V ∧ ∃ U ∈ 𝒰 n, f ⁻¹' V = U} ∪ {(Set.range f)ᶜ}
  have h𝒲 : ∀ n, (∀ V ∈ 𝒲 n, IsOpen V) ∧ ⋃₀ 𝒲 n = Set.univ := fun n ↦ by
    refine ⟨?_, Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
    · rintro V (⟨hV, _⟩ | rfl)
      · exact hV
      · exact hf.isClosed_range.isOpen_compl
    · by_cases hy : y ∈ Set.range f
      · obtain ⟨x, rfl⟩ := hy
        obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp ((h𝒰 n).2.symm ▸ Set.mem_univ x)
        obtain ⟨V, hV_open, hVU⟩ := hf.isInducing.isOpen_iff.mp ((h𝒰 n).1 U hU)
        exact Set.mem_sUnion.mpr ⟨V, Or.inl ⟨hV_open, U, hU, hVU⟩,
          show x ∈ f ⁻¹' V from hVU.symm ▸ hxU⟩
      · exact Set.mem_sUnion.mpr ⟨(Set.range f)ᶜ, Or.inr rfl, hy⟩
  obtain ⟨𝒢, h𝒢, hcov⟩ := isMengerSpace_iff_explicit.mp hY 𝒲 h𝒲
  let ℱ : ℕ → Set (Set X) := fun n ↦ {U ∈ 𝒰 n | ∃ V ∈ 𝒢 n, f ⁻¹' V = U}
  refine ⟨ℱ, fun n ↦ ⟨fun U hU ↦ hU.1, ((h𝒢 n).2.image (fun V ↦ f ⁻¹' V)).subset ?_⟩,
    Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  · rintro U ⟨_, V, hV, rfl⟩
    exact ⟨V, hV, rfl⟩
  · have hfx : f x ∈ ⋃ n, ⋃₀ 𝒢 n := hcov.symm ▸ Set.mem_univ (f x)
    obtain ⟨n, V, hVn, hfxV⟩ := by simpa only [Set.mem_iUnion, Set.mem_sUnion] using hfx
    rcases (h𝒢 n).1 hVn with ⟨_, U, hU, rfl⟩ | rfl
    · exact Set.mem_iUnion.mpr ⟨n, Set.mem_sUnion.mpr ⟨f ⁻¹' V, ⟨hU, V, hVn, rfl⟩, hfxV⟩⟩
    · exact (hfxV ⟨x, rfl⟩).elim

/-- Every closed subspace of a Menger space is a Menger space. -/
theorem IsMengerSpace.of_isClosed {X : Type*} [TopologicalSpace X] (hX : IsMengerSpace X)
    {s : Set X} (hs : IsClosed s) : IsMengerSpace s :=
  hs.isClosedEmbedding_subtypeVal.isMengerSpace hX

/-- Every nonempty closed embedding into a Rothberger space has a Rothberger domain. -/
theorem IsClosedEmbedding.isRothbergerSpace {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] {f : X → Y} (hf : IsClosedEmbedding f) (hY : IsRothbergerSpace Y) :
    IsRothbergerSpace X := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rw [isRothbergerSpace_iff]
  intro 𝒰 h𝒰
  let 𝒲 : ℕ → Set (Set Y) := fun n ↦
    {V : Set Y | IsOpen V ∧ ∃ U ∈ 𝒰 n, f ⁻¹' V = U} ∪ {(Set.range f)ᶜ}
  have h𝒲 : ∀ n, (∀ V ∈ 𝒲 n, IsOpen V) ∧ ⋃₀ 𝒲 n = Set.univ := fun n ↦ by
    refine ⟨?_, Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
    · rintro V (⟨hV, _⟩ | rfl)
      · exact hV
      · exact hf.isClosed_range.isOpen_compl
    · by_cases hy : y ∈ Set.range f
      · obtain ⟨x, rfl⟩ := hy
        obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp ((h𝒰 n).2.symm ▸ Set.mem_univ x)
        obtain ⟨V, hV_open, hVU⟩ := hf.isInducing.isOpen_iff.mp ((h𝒰 n).1 U hU)
        exact Set.mem_sUnion.mpr ⟨V, Or.inl ⟨hV_open, U, hU, hVU⟩,
          show x ∈ f ⁻¹' V from hVU.symm ▸ hxU⟩
      · exact Set.mem_sUnion.mpr ⟨(Set.range f)ᶜ, Or.inr rfl, hy⟩
  obtain ⟨V, hV_mem, hV_cov⟩ := isRothbergerSpace_iff.mp hY 𝒲 h𝒲
  have hfallback : ∀ n, ∃ U ∈ 𝒰 n, x₀ ∈ U := fun n ↦
    Set.mem_sUnion.mp ((h𝒰 n).2.symm ▸ Set.mem_univ x₀)
  choose U₀ hU₀ _ using hfallback
  let pick : ℕ → Set X := fun n ↦
    if h : ∃ U ∈ 𝒰 n, f ⁻¹' V n = U then h.choose else U₀ n
  refine ⟨pick, fun n ↦ ?_, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  · dsimp only [pick]
    split_ifs with h
    · exact h.choose_spec.1
    · exact hU₀ n
  · obtain ⟨n, hfxn⟩ := Set.mem_iUnion.mp (hV_cov.symm ▸ Set.mem_univ (f x))
    rcases hV_mem n with ⟨_, U, hU, hEq⟩ | hEq
    · have hex : ∃ U ∈ 𝒰 n, f ⁻¹' V n = U := ⟨U, hU, hEq⟩
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      simp only [pick, hex, ↓reduceDIte]
      have hx_mem : x ∈ f ⁻¹' V n := hfxn
      rwa [← hex.choose_spec.2]
    · rw [hEq] at hfxn
      exact (hfxn ⟨x, rfl⟩).elim

/-- Every nonempty closed subspace of a Rothberger space is a Rothberger space. -/
theorem IsRothbergerSpace.of_isClosed {X : Type*} [TopologicalSpace X] (hX : IsRothbergerSpace X)
    {s : Set X} (hs : IsClosed s) (hne : s.Nonempty) : IsRothbergerSpace s :=
  let _ : Nonempty s := hne.to_subtype
  hs.isClosedEmbedding_subtypeVal.isRothbergerSpace hX

/-- The disjoint union of two Menger spaces is a Menger space. -/
theorem IsMengerSpace.sum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsMengerSpace X) (hY : IsMengerSpace Y) : IsMengerSpace (X ⊕ Y) := by
  classical
  rw [isMengerSpace_iff_explicit]
  intro 𝒰 h𝒰
  let 𝒰₁ : ℕ → Set (Set X) := fun n ↦ (fun U ↦ Sum.inl ⁻¹' U) '' 𝒰 (2 * n)
  let 𝒰₂ : ℕ → Set (Set Y) := fun n ↦ (fun U ↦ Sum.inr ⁻¹' U) '' 𝒰 (2 * n + 1)
  have h𝒰₁ : ∀ n, (∀ W ∈ 𝒰₁ n, IsOpen W) ∧ ⋃₀ 𝒰₁ n = Set.univ := fun n ↦ by
    refine ⟨?_, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · rintro _ ⟨U, hU, rfl⟩
      exact ((h𝒰 (2 * n)).1 U hU).preimage continuous_inl
    · obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp ((h𝒰 (2 * n)).2.symm ▸ Set.mem_univ (Sum.inl x))
      exact Set.mem_sUnion.mpr ⟨Sum.inl ⁻¹' U, ⟨U, hU, rfl⟩, hxU⟩
  have h𝒰₂ : ∀ n, (∀ W ∈ 𝒰₂ n, IsOpen W) ∧ ⋃₀ 𝒰₂ n = Set.univ := fun n ↦ by
    refine ⟨?_, Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
    · rintro _ ⟨U, hU, rfl⟩
      exact ((h𝒰 (2 * n + 1)).1 U hU).preimage continuous_inr
    · obtain ⟨U, hU, hyU⟩ := Set.mem_sUnion.mp ((h𝒰 (2 * n + 1)).2.symm ▸ Set.mem_univ (Sum.inr y))
      exact Set.mem_sUnion.mpr ⟨Sum.inr ⁻¹' U, ⟨U, hU, rfl⟩, hyU⟩
  obtain ⟨𝒢₁, h𝒢₁, hcov₁⟩ := isMengerSpace_iff_explicit.mp hX 𝒰₁ h𝒰₁
  obtain ⟨𝒢₂, h𝒢₂, hcov₂⟩ := isMengerSpace_iff_explicit.mp hY 𝒰₂ h𝒰₂
  let pick₁ : ℕ → Set X → Set (X ⊕ Y) := fun n W ↦
    if h : ∃ U ∈ 𝒰 (2 * n), Sum.inl ⁻¹' U = W then h.choose else Set.univ
  let pick₂ : ℕ → Set Y → Set (X ⊕ Y) := fun n W ↦
    if h : ∃ U ∈ 𝒰 (2 * n + 1), Sum.inr ⁻¹' U = W then h.choose else Set.univ
  let ℱ : ℕ → Set (Set (X ⊕ Y)) := fun k ↦
    if k % 2 = 0 then pick₁ (k / 2) '' 𝒢₁ (k / 2) else pick₂ (k / 2) '' 𝒢₂ (k / 2)
  refine ⟨ℱ, fun k ↦ ?_, Set.eq_univ_iff_forall.mpr fun z ↦ ?_⟩
  · dsimp only [ℱ]
    split_ifs with hk
    · have hk_eq : 2 * (k / 2) = k := by omega
      refine ⟨?_, (h𝒢₁ (k / 2)).2.image _⟩
      rintro _ ⟨W, hW, rfl⟩
      have hW𝒰 : W ∈ 𝒰₁ (k / 2) := (h𝒢₁ (k / 2)).1 hW
      dsimp only [pick₁]
      split_ifs with h
      · rw [congrArg 𝒰 hk_eq.symm]; exact h.choose_spec.1
      · exact absurd hW𝒰 h
    · have hk_eq : 2 * (k / 2) + 1 = k := by omega
      refine ⟨?_, (h𝒢₂ (k / 2)).2.image _⟩
      rintro _ ⟨W, hW, rfl⟩
      have hW𝒰 : W ∈ 𝒰₂ (k / 2) := (h𝒢₂ (k / 2)).1 hW
      dsimp only [pick₂]
      split_ifs with h
      · rw [congrArg 𝒰 hk_eq.symm]; exact h.choose_spec.1
      · exact absurd hW𝒰 h
  · rcases z with x | y
    · have hx : x ∈ ⋃ n, ⋃₀ 𝒢₁ n := hcov₁.symm ▸ Set.mem_univ x
      obtain ⟨n, W, hWn, hxW⟩ := by simpa only [Set.mem_iUnion, Set.mem_sUnion] using hx
      have hW𝒰 : W ∈ 𝒰₁ n := (h𝒢₁ n).1 hWn
      refine Set.mem_iUnion.mpr ⟨2 * n, Set.mem_sUnion.mpr ⟨pick₁ n W, ?_, ?_⟩⟩
      · dsimp only [ℱ]
        simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2)]
        exact ⟨W, hWn, rfl⟩
      · dsimp only [pick₁]
        split_ifs with h
        · change x ∈ Sum.inl ⁻¹' h.choose
          rwa [h.choose_spec.2]
        · exact absurd hW𝒰 h
    · have hy : y ∈ ⋃ n, ⋃₀ 𝒢₂ n := hcov₂.symm ▸ Set.mem_univ y
      obtain ⟨n, W, hWn, hyW⟩ := by simpa only [Set.mem_iUnion, Set.mem_sUnion] using hy
      have hW𝒰 : W ∈ 𝒰₂ n := (h𝒢₂ n).1 hWn
      refine Set.mem_iUnion.mpr ⟨2 * n + 1, Set.mem_sUnion.mpr ⟨pick₂ n W, ?_, ?_⟩⟩
      · dsimp only [ℱ]
        have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * n + 1) / 2 = n := by omega
        simp only [hmod, ↓reduceIte, hdiv]
        exact ⟨W, hWn, rfl⟩
      · dsimp only [pick₂]
        split_ifs with h
        · change y ∈ Sum.inr ⁻¹' h.choose
          rwa [h.choose_spec.2]
        · exact absurd hW𝒰 h

/-- A countable disjoint union (sigma type) of Menger spaces is a Menger space. -/
theorem IsMengerSpace.sigma {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] (hX : ∀ i, IsMengerSpace (X i)) : IsMengerSpace (Σ i, X i) := by
  classical
  obtain ⟨c, hc_inj⟩ := Countable.exists_injective_nat ι
  rw [isMengerSpace_iff_explicit]
  intro 𝒰 h𝒰
  let 𝒰i : ∀ i, ℕ → Set (Set (X i)) := fun i m ↦
    (fun U ↦ Sigma.mk i ⁻¹' U) '' 𝒰 (Nat.pair (c i) m)
  have h𝒰i : ∀ i m, (∀ W ∈ 𝒰i i m, IsOpen W) ∧ ⋃₀ 𝒰i i m = Set.univ := fun i m ↦ by
    refine ⟨?_, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · rintro _ ⟨U, hU, rfl⟩
      exact ((h𝒰 (Nat.pair (c i) m)).1 U hU).preimage continuous_sigmaMk
    · obtain ⟨U, hU, hxU⟩ :=
        Set.mem_sUnion.mp ((h𝒰 (Nat.pair (c i) m)).2.symm ▸ Set.mem_univ (Sigma.mk i x))
      exact Set.mem_sUnion.mpr ⟨Sigma.mk i ⁻¹' U, ⟨U, hU, rfl⟩, hxU⟩
  choose 𝒢 h𝒢 hcov using fun i ↦ isMengerSpace_iff_explicit.mp (hX i) (𝒰i i) (h𝒰i i)
  let pick : ∀ i m, Set (X i) → Set (Σ j, X j) := fun i m W ↦
    if h : ∃ U ∈ 𝒰 (Nat.pair (c i) m), Sigma.mk i ⁻¹' U = W then h.choose else Set.univ
  let ℱ : ℕ → Set (Set (Σ j, X j)) := fun k ↦
    if h : ∃ i : ι, c i = (Nat.unpair k).1 then
      pick h.choose (Nat.unpair k).2 '' 𝒢 h.choose (Nat.unpair k).2
    else ∅
  refine ⟨ℱ, fun k ↦ ?_, Set.eq_univ_iff_forall.mpr fun ⟨i, x⟩ ↦ ?_⟩
  · dsimp only [ℱ]
    split_ifs with h
    · have hk_eq : Nat.pair (c h.choose) (Nat.unpair k).2 = k := by
        rw [h.choose_spec, Nat.pair_unpair]
      refine ⟨?_, (h𝒢 h.choose _).2.image _⟩
      rintro _ ⟨W, hW, rfl⟩
      have hW𝒰 : W ∈ 𝒰i h.choose (Nat.unpair k).2 := (h𝒢 h.choose _).1 hW
      dsimp only [pick]
      split_ifs with h1
      · rw [congrArg 𝒰 hk_eq.symm]
        exact h1.choose_spec.1
      · exact absurd hW𝒰 h1
    · exact ⟨Set.empty_subset _, Set.finite_empty⟩
  · have hx : x ∈ ⋃ m, ⋃₀ 𝒢 i m := (hcov i).symm ▸ Set.mem_univ x
    obtain ⟨m, W, hWm, hxW⟩ := by simpa only [Set.mem_iUnion, Set.mem_sUnion] using hx
    have hW𝒰 : W ∈ 𝒰i i m := (h𝒢 i m).1 hWm
    let k := Nat.pair (c i) m
    have hk_unpair : Nat.unpair k = (c i, m) := Nat.unpair_pair (c i) m
    have hex : ∃ j : ι, c j = (Nat.unpair k).1 := ⟨i, by rw [hk_unpair]⟩
    have hj_eq : hex.choose = i := hc_inj (by rw [hex.choose_spec, hk_unpair])
    have himg : ∀ (j : ι) (hj : j = i) (n : ℕ) (hn : n = m),
        pick j n '' 𝒢 j n = pick i m '' 𝒢 i m := by
      rintro j rfl n rfl; rfl
    refine Set.mem_iUnion.mpr ⟨k, Set.mem_sUnion.mpr ⟨pick i m W, ?_, ?_⟩⟩
    · dsimp only [ℱ]
      simp only [hex, ↓reduceDIte]
      rw [himg hex.choose hj_eq (Nat.unpair k).2 (by rw [hk_unpair])]
      exact ⟨W, hWm, rfl⟩
    · dsimp only [pick]
      split_ifs with h1
      · change x ∈ Sigma.mk i ⁻¹' h1.choose
        rwa [h1.choose_spec.2]
      · exact absurd hW𝒰 h1

/-- Every quotient (`Quot`) of a Menger space is a Menger space. -/
theorem IsMengerSpace.quot {X : Type*} [TopologicalSpace X] (hX : IsMengerSpace X)
    {r : X → X → Prop} : IsMengerSpace (Quot r) :=
  hX.of_continuous_surjective continuous_quot_mk Quot.mk_surjective

/-- Every quotient (`Quotient`) of a Menger space is a Menger space. -/
theorem IsMengerSpace.quotient {X : Type*} [TopologicalSpace X] (hX : IsMengerSpace X)
    {s : Setoid X} : IsMengerSpace (Quotient s) :=
  hX.of_continuous_surjective continuous_quotient_mk' Quotient.mk'_surjective

end MengerStability

/-! ### Separating witnesses -/

section MengerWitnesses

/-- The empty type is a Menger space (separating Menger from Rothberger via
`Topology.not_isRothbergerSpace_empty`). -/
theorem isMengerSpace_empty : IsMengerSpace Empty := IsMengerSpace.of_isEmpty

/-- The discrete countable space `ℕ` is a Menger space. -/
theorem isMengerSpace_nat : IsMengerSpace ℕ := IsMengerSpace.of_countable

/-- The rational numbers `ℚ` form a Menger space. -/
theorem isMengerSpace_rat : IsMengerSpace ℚ := IsMengerSpace.of_countable

/-- The compact interval `[0, 1]` is a Menger space. -/
theorem isMengerSpace_Icc_zero_one : IsMengerSpace (Set.Icc (0 : ℝ) 1) :=
  IsMengerSpace.of_compactSpace

/-- The compact interval `[0, 1]` is not a Rothberger space. -/
theorem not_isRothbergerSpace_Icc_zero_one : ¬ IsRothbergerSpace (Set.Icc (0 : ℝ) 1) := by
  intro h
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  have h0 := h.isStrongMeasureZeroReal.isAbsoluteMeasureZero μ ⟨by simp [μ]⟩ inferInstance
  simp [μ] at h0

/-- The real line `ℝ` is a ($\sigma$-compact, non-compact) Menger space. -/
theorem isMengerSpace_real : IsMengerSpace ℝ := IsMengerSpace.of_sigmaCompactSpace

/-- The real line `ℝ` is not a Rothberger space. -/
theorem not_isRothbergerSpace_real : ¬ IsRothbergerSpace ℝ := fun h ↦
  not_isRothbergerSpace_univ_real ((Homeomorph.isRothbergerSpace_iff (Homeomorph.Set.univ ℝ)).mpr h)

/-- The Baire space `ℕ → ℕ` is a Lindelöf space. -/
theorem lindelofSpace_baire : LindelofSpace (ℕ → ℕ) := inferInstance

/-- The Baire space `ℕ → ℕ` is not a Menger space (separating Lindelöf from Menger). -/
theorem not_isMengerSpace_baire : ¬ IsMengerSpace (ℕ → ℕ) := by
  classical
  intro h
  let cyl : ℕ → ℕ → Set (ℕ → ℕ) := fun n k ↦ {f : ℕ → ℕ | f n = k}
  let 𝒰 : ℕ → Set (Set (ℕ → ℕ)) := fun n ↦ Set.range (cyl n)
  have h𝒰 : ∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ 𝒰 n = Set.univ := fun n ↦ by
    refine ⟨?_, Set.eq_univ_iff_forall.mpr fun f ↦ ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact IsOpen.preimage (continuous_apply n : Continuous fun f : ℕ → ℕ ↦ f n)
        (isOpen_discrete {k})
    · exact Set.mem_sUnion.mpr ⟨cyl n (f n), ⟨f n, rfl⟩, rfl⟩
  obtain ⟨ℱ, hℱ_fin, hℱ_cov⟩ := isMengerSpace_iff_finset.mp h 𝒰 h𝒰
  have hcyl_inj : ∀ n, Function.Injective (cyl n) := fun n k₁ k₂ hEq ↦ by
    have hmem : (fun _ : ℕ ↦ k₁) ∈ cyl n k₂ := hEq ▸ rfl
    exact hmem
  let bad : ℕ → Finset ℕ := fun n ↦
    (ℱ n).preimage (cyl n) (fun k₁ _ k₂ _ hEq ↦ hcyl_inj n hEq)
  let g : ℕ → ℕ := fun n ↦ (bad n).sup id + 1
  have hg_mem : g ∈ ⋃ n, ⋃₀ (ℱ n : Set (Set (ℕ → ℕ))) := hℱ_cov.symm ▸ Set.mem_univ g
  obtain ⟨n, U, hUn, hgU⟩ := by simpa only [Set.mem_iUnion, Set.mem_sUnion] using hg_mem
  obtain ⟨k, rfl⟩ := hℱ_fin n hUn
  have hk_bad : k ∈ bad n := Finset.mem_preimage.mpr (Finset.mem_coe.mp hUn)
  have hle : k ≤ (bad n).sup id := Finset.le_sup (f := id) hk_bad
  have hgk : g n = k := hgU
  dsimp only [g] at hgk
  omega

/-- Combined `[Nontrivial]` separation witnesses for `IsMengerSpace`, `IsRothbergerSpace`, and
`LindelofSpace`. -/
theorem exists_nontrivial_menger_separations :
    (IsMengerSpace Empty ∧ ¬ IsRothbergerSpace Empty) ∧
    (Nontrivial (Set.Icc (0 : ℝ) 1) ∧ IsMengerSpace (Set.Icc (0 : ℝ) 1) ∧
      ¬ IsRothbergerSpace (Set.Icc (0 : ℝ) 1)) ∧
    (Nontrivial ℝ ∧ IsMengerSpace ℝ ∧ ¬ IsRothbergerSpace ℝ) ∧
    (Nontrivial (ℕ → ℕ) ∧ LindelofSpace (ℕ → ℕ) ∧ ¬ IsMengerSpace (ℕ → ℕ)) :=
  ⟨⟨isMengerSpace_empty, not_isRothbergerSpace_empty⟩,
    ⟨⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩,
        fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩,
      isMengerSpace_Icc_zero_one, not_isRothbergerSpace_Icc_zero_one⟩,
    ⟨inferInstance, isMengerSpace_real, not_isRothbergerSpace_real⟩,
    ⟨inferInstance, lindelofSpace_baire, not_isMengerSpace_baire⟩⟩

end MengerWitnesses

end Topology

end
