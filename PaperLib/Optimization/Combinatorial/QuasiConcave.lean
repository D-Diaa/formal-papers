module

public import PaperLib.Optimization.Combinatorial.Submodular

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-!
# Quasi-Concave Set Functions, Monotone Linkage Functions, and $\pi$-Clusters

This module develops the combinatorial optimization foundations of quasi-concave set functions
and monotone linkage functions on finite ground sets (Mullat 1976; Kempner, Mirkin, and Muchnik
1997; Kempner and Muchnik 2008):

* **Proper nonempty subset families and quasi-concave set functions**:
  `Optimization.properNonemptySubsets` ($\mathcal{P}^{-\mathbf{X}}$),
  `Optimization.IsQuasiConcaveSetFnOn` ($F(\mathbf{S} \cap \mathbf{T}) \ge \min\{F(\mathbf{S}),
  F(\mathbf{T})\}$), intersection closure of maximizers
  (`Optimization.IsQuasiConcaveSetFnOn.inter_isMaxOn`), and pairwise disjointness of distinct
  inclusion-minimal maximizers
  (`Optimization.IsQuasiConcaveSetFnOn.disjoint_of_ne_isMinimalMaximizer`).
* **Monotone linkage functions and induced quasi-concave set functions**:
  `Optimization.IsMonotoneLinkageOn` ($\pi(x, \mathbf{T}) \le \pi(x, \mathbf{S})$ for
  $\mathbf{S} \subseteq \mathbf{T}$ and $x \in \mathbf{X} \setminus \mathbf{T}$),
  `Optimization.inducedSetFn` ($M_\pi(\mathbf{T}) = \min_{x \in \mathbf{X} \setminus \mathbf{T}}
  \pi(x, \mathbf{T})$), Kempner--Mirkin--Muchnik Assertion 1 showing that $M_\pi$ is quasi-concave
  on $\mathcal{P}^{-\mathbf{X}}$ (`Optimization.IsMonotoneLinkageOn.isQuasiConcaveSetFnOn`), and the
  discrete marginal-return bridge from submodular functions
  (`TauCeti.IsSubmodular.isMonotoneLinkageOn_marginalReturn`).
* **Greedy $\pi$-series, $\pi$-clusters, and Kempner--Mirkin--Muchnik Theorem 7.1**:
  `Optimization.piSeriesPrefix`, `Optimization.IsPiSeries`, unconditional existence of a
  $\pi$-series starting at any element (`Optimization.exists_isPiSeries_starting_at`),
  `Optimization.IsPiCluster`, `Optimization.IsMinimalPiCluster`, prefix domination
  (`Optimization.IsPiSeries.inducedSetFn_le_prefix`), and the theorem that every inclusion-minimal
  maximizer of $M_\pi$ over $\mathcal{P}^{-\mathbf{X}}$ coincides with the minimal $\pi$-cluster
  of every $\pi$-series starting at any of its elements
  (`Optimization.IsPiSeries.isMinimalPiCluster_of_isMinimalMaximizer`).

## Main declarations

* `Optimization.properNonemptySubsets`, `Optimization.mem_properNonemptySubsets_iff`,
  `Optimization.nonempty_properNonemptySubsets_iff`: proper nonempty subsets
  $\mathcal{P}^{-\mathbf{X}}$ of a finite set $\mathbf{X}$.
* `Optimization.IsQuasiConcaveSetFnOn`, `Optimization.IsQuasiConcaveSetFnOn.inter_isMaxOn`,
  `Optimization.IsQuasiConcaveSetFnOn.disjoint_of_ne_isMinimalMaximizer`: quasi-concave set
  functions and maximizer intersection uncrossing.
* `Optimization.IsMonotoneLinkageOn`, `Optimization.inducedSetFn`,
  `Optimization.IsMonotoneLinkageOn.isQuasiConcaveSetFnOn`: monotone linkage functions and their
  induced quasi-concave set functions.
* `TauCeti.IsSubmodular.isMonotoneLinkageOn_marginalReturn`,
  `Optimization.IsQuasiConcaveSetFnOn.submodular_add_ge_union_add_min`: bridge between submodular
  set functions and monotone linkage functions.
* `Optimization.piSeriesPrefix`, `Optimization.IsPiSeries`,
  `Optimization.exists_isPiSeries_starting_at`, `Optimization.IsPiCluster`,
  `Optimization.IsMinimalPiCluster`, `Optimization.IsPiSeries.inducedSetFn_le_prefix`,
  `Optimization.IsPiSeries.isMinimalPiCluster_of_isMinimalMaximizer`: greedy $\pi$-series,
  $\pi$-clusters, and Kempner--Mirkin--Muchnik Theorem 7.1.
-/

public section

namespace Optimization

/-! ### Proper nonempty subsets $\mathcal{P}^{-\mathbf{X}}$ -/

section ProperNonemptySubsets
variable {α : Type*}

/-- The collection $\mathcal{P}^{-\mathbf{X}} = 2^{\mathbf{X}} \setminus \{\emptyset, \mathbf{X}\}$
of proper nonempty subsets of a finite set `X`. -/
@[expose] def properNonemptySubsets (X : Finset α) : Set (Finset α) :=
  {S | S ⊂ X ∧ S.Nonempty}

/-- Definitional formula for `Optimization.properNonemptySubsets`. -/
theorem properNonemptySubsets_def (X : Finset α) :
    properNonemptySubsets X = {S | S ⊂ X ∧ S.Nonempty} := rfl

@[simp, grind =]
theorem mem_properNonemptySubsets_iff {X S : Finset α} :
    S ∈ properNonemptySubsets X ↔ S ⊂ X ∧ S.Nonempty := Iff.rfl

/-- If `S ∈ properNonemptySubsets X`, then `X \ S` is nonempty. -/
theorem sdiff_nonempty_of_mem_properNonemptySubsets [DecidableEq α] {X S : Finset α}
    (hS : S ∈ properNonemptySubsets X) : (X \ S).Nonempty :=
  Finset.sdiff_nonempty.mpr (not_le_of_gt hS.1)

/-- The intersection of two proper nonempty subsets of `X` lies in `properNonemptySubsets X`
whenever it is nonempty. -/
theorem inter_mem_properNonemptySubsets [DecidableEq α] {X S T : Finset α}
    (hS : S ∈ properNonemptySubsets X) (hST : (S ∩ T).Nonempty) :
    S ∩ T ∈ properNonemptySubsets X :=
  ⟨lt_of_le_of_lt Finset.inter_subset_left hS.1, hST⟩

/-- A singleton `{x}` lies in `properNonemptySubsets X` whenever `x ∈ X` and `2 ≤ X.card`. -/
theorem singleton_mem_properNonemptySubsets {X : Finset α} {x : α} (hx : x ∈ X)
    (hcard : 2 ≤ X.card) : {x} ∈ properNonemptySubsets X := by
  refine ⟨⟨Finset.singleton_subset_iff.mpr hx, ?_⟩, Finset.singleton_nonempty x⟩
  intro hsub
  have h1 : X.card ≤ 1 := by
    simpa using Finset.card_le_card hsub
  omega

/-- `properNonemptySubsets X` is nonempty if and only if `2 ≤ X.card`. -/
theorem nonempty_properNonemptySubsets_iff {X : Finset α} :
    (properNonemptySubsets X).Nonempty ↔ 2 ≤ X.card := by
  classical
  constructor
  · rintro ⟨S, hS_ssub, hS_ne⟩
    have hlt : S.card < X.card := Finset.card_lt_card hS_ssub
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
    omega
  · intro hcard
    have hne : X.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨x, hx⟩
    exact ⟨{x}, singleton_mem_properNonemptySubsets hx hcard⟩

end ProperNonemptySubsets

/-! ### Quasi-concave set functions and maximizer intersection -/

section QuasiConcaveSetFn
variable {α K : Type*} [DecidableEq α] [LinearOrder K]

/-- A set function `F : Finset α → K` is *quasi-concave* on a set family `ℱ` (Mullat 1976) if
`min (F S) (F T) ≤ F (S ∩ T)` whenever `S, T ∈ ℱ` satisfy `S ∩ T ∈ ℱ`. -/
@[expose] def IsQuasiConcaveSetFnOn (ℱ : Set (Finset α)) (F : Finset α → K) : Prop :=
  ∀ ⦃S T : Finset α⦄, S ∈ ℱ → T ∈ ℱ → S ∩ T ∈ ℱ → min (F S) (F T) ≤ F (S ∩ T)

/-- Definitional formula for `Optimization.IsQuasiConcaveSetFnOn`. -/
theorem isQuasiConcaveSetFnOn_def (ℱ : Set (Finset α)) (F : Finset α → K) :
    IsQuasiConcaveSetFnOn ℱ F =
      ∀ ⦃S T : Finset α⦄, S ∈ ℱ → T ∈ ℱ → S ∩ T ∈ ℱ → min (F S) (F T) ≤ F (S ∩ T) := rfl

theorem isQuasiConcaveSetFnOn_iff {ℱ : Set (Finset α)} {F : Finset α → K} :
    IsQuasiConcaveSetFnOn ℱ F ↔
      ∀ ⦃S T : Finset α⦄, S ∈ ℱ → T ∈ ℱ → S ∩ T ∈ ℱ → min (F S) (F T) ≤ F (S ∩ T) := Iff.rfl

theorem IsQuasiConcaveSetFnOn.apply {ℱ : Set (Finset α)} {F : Finset α → K}
    (hF : IsQuasiConcaveSetFnOn ℱ F) {S T : Finset α} (hS : S ∈ ℱ) (hT : T ∈ ℱ)
    (hST : S ∩ T ∈ ℱ) : min (F S) (F T) ≤ F (S ∩ T) :=
  hF hS hT hST

/-- Quasi-concavity restricts to any subfamily. -/
theorem IsQuasiConcaveSetFnOn.mono {ℱ 𝒢 : Set (Finset α)} {F : Finset α → K}
    (hF : IsQuasiConcaveSetFnOn ℱ F) (h𝒢ℱ : 𝒢 ⊆ ℱ) : IsQuasiConcaveSetFnOn 𝒢 F :=
  fun _ _ hS hT hST ↦ hF (h𝒢ℱ hS) (h𝒢ℱ hT) (h𝒢ℱ hST)

/-- **Kempner--Mirkin--Muchnik Intersection Proposition**: if `S₁, S₂ ∈ ℱ` are maximizers of a
quasi-concave set function `F` on `ℱ` and `S₁ ∩ S₂ ∈ ℱ`, then `S₁ ∩ S₂` is also a maximizer of
`F` on `ℱ`. -/
theorem IsQuasiConcaveSetFnOn.inter_isMaxOn {ℱ : Set (Finset α)} {F : Finset α → K}
    (hF : IsQuasiConcaveSetFnOn ℱ F) {S₁ S₂ : Finset α} (hS₁ : S₁ ∈ ℱ) (hS₂ : S₂ ∈ ℱ)
    (hinter : S₁ ∩ S₂ ∈ ℱ) (hmax₁ : IsMaxOn F ℱ S₁) (hmax₂ : IsMaxOn F ℱ S₂) :
    IsMaxOn F ℱ (S₁ ∩ S₂) := by
  intro U hU
  exact le_trans (le_min (hmax₁ hU) (hmax₂ hU)) (hF hS₁ hS₂ hinter)

/-- Distinct inclusion-minimal maximizers of a quasi-concave set function on
`properNonemptySubsets X` are pairwise disjoint. -/
theorem IsQuasiConcaveSetFnOn.disjoint_of_ne_isMinimalMaximizer {X : Finset α} {F : Finset α → K}
    (hF : IsQuasiConcaveSetFnOn (properNonemptySubsets X) F) {S₁ S₂ : Finset α}
    (hmin₁ : Minimal
      (fun S ↦ S ∈ properNonemptySubsets X ∧ IsMaxOn F (properNonemptySubsets X) S) S₁)
    (hmin₂ : Minimal
      (fun S ↦ S ∈ properNonemptySubsets X ∧ IsMaxOn F (properNonemptySubsets X) S) S₂)
    (hne : S₁ ≠ S₂) : Disjoint S₁ S₂ := by
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hinter_ne
  have hinter_nonempty : (S₁ ∩ S₂).Nonempty := Finset.nonempty_iff_ne_empty.mpr hinter_ne
  have hinter_mem : S₁ ∩ S₂ ∈ properNonemptySubsets X :=
    inter_mem_properNonemptySubsets hmin₁.prop.1 hinter_nonempty
  have hinter_max : IsMaxOn F (properNonemptySubsets X) (S₁ ∩ S₂) :=
    hF.inter_isMaxOn hmin₁.prop.1 hmin₂.prop.1 hinter_mem hmin₁.prop.2 hmin₂.prop.2
  have hsub₁ : S₁ ⊆ S₁ ∩ S₂ :=
    hmin₁.le_of_le ⟨hinter_mem, hinter_max⟩ Finset.inter_subset_left
  have hsub₂ : S₂ ⊆ S₁ ∩ S₂ :=
    hmin₂.le_of_le ⟨hinter_mem, hinter_max⟩ Finset.inter_subset_right
  have heq₁ : S₁ ∩ S₂ = S₁ := Finset.Subset.antisymm Finset.inter_subset_left hsub₁
  have heq₂ : S₁ ∩ S₂ = S₂ := Finset.Subset.antisymm Finset.inter_subset_right hsub₂
  exact hne (heq₁.symm.trans heq₂)

end QuasiConcaveSetFn

/-! ### Monotone linkage functions and induced quasi-concave set functions -/

section MonotoneLinkage
variable {α K : Type*} [DecidableEq α]

/-- A function `π : α → Finset α → K` is a *monotone linkage function* (Mullat 1976) on `(X, ℱ)`
if `π x T ≤ π x S` whenever `S, T ∈ ℱ`, `S ⊆ T`, and `x ∈ X \ T`. -/
@[expose] def IsMonotoneLinkageOn [LE K] (X : Finset α) (ℱ : Set (Finset α))
    (π : α → Finset α → K) : Prop :=
  ∀ ⦃S T : Finset α⦄, S ∈ ℱ → T ∈ ℱ → S ⊆ T → ∀ ⦃x : α⦄, x ∈ X \ T → π x T ≤ π x S

/-- Definitional formula for `Optimization.IsMonotoneLinkageOn`. -/
theorem isMonotoneLinkageOn_def [LE K] (X : Finset α) (ℱ : Set (Finset α))
    (π : α → Finset α → K) :
    IsMonotoneLinkageOn X ℱ π =
      ∀ ⦃S T : Finset α⦄, S ∈ ℱ → T ∈ ℱ → S ⊆ T → ∀ ⦃x : α⦄, x ∈ X \ T → π x T ≤ π x S := rfl

theorem isMonotoneLinkageOn_iff [LE K] {X : Finset α} {ℱ : Set (Finset α)}
    {π : α → Finset α → K} :
    IsMonotoneLinkageOn X ℱ π ↔
      ∀ ⦃S T : Finset α⦄, S ∈ ℱ → T ∈ ℱ → S ⊆ T → ∀ ⦃x : α⦄, x ∈ X \ T → π x T ≤ π x S := Iff.rfl

theorem IsMonotoneLinkageOn.apply [LE K] {X : Finset α} {ℱ : Set (Finset α)}
    {π : α → Finset α → K} (hπ : IsMonotoneLinkageOn X ℱ π) {S T : Finset α}
    (hS : S ∈ ℱ) (hT : T ∈ ℱ) (hST : S ⊆ T) {x : α} (hx : x ∈ X \ T) : π x T ≤ π x S :=
  hπ hS hT hST hx

/-- Monotone linkage restricts to any subfamily. -/
theorem IsMonotoneLinkageOn.mono [LE K] {X : Finset α} {ℱ 𝒢 : Set (Finset α)}
    {π : α → Finset α → K} (hπ : IsMonotoneLinkageOn X ℱ π) (h𝒢ℱ : 𝒢 ⊆ ℱ) :
    IsMonotoneLinkageOn X 𝒢 π :=
  fun _ _ hS hT hST _ hx ↦ hπ (h𝒢ℱ hS) (h𝒢ℱ hT) hST hx

/-- The set function
$M_\pi(\mathbf{T}) = \min_{x \in \mathbf{X} \setminus \mathbf{T}} \pi(x, \mathbf{T})$
induced by a linkage function `π` on a finite ground set `X` (defaulting to `0` when
`X \ T` is empty). -/
@[expose] def inducedSetFn [Zero K] [LinearOrder K] (X : Finset α) (π : α → Finset α → K)
    (T : Finset α) : K :=
  if h : (X \ T).Nonempty then (X \ T).inf' h (fun x ↦ π x T) else 0

/-- Definitional formula for `Optimization.inducedSetFn`. -/
theorem inducedSetFn_def [Zero K] [LinearOrder K] (X : Finset α) (π : α → Finset α → K)
    (T : Finset α) :
    inducedSetFn X π T =
      if h : (X \ T).Nonempty then (X \ T).inf' h (fun x ↦ π x T) else 0 := rfl

theorem inducedSetFn_of_nonempty_sdiff [Zero K] [LinearOrder K] {X T : Finset α}
    (π : α → Finset α → K) (hT : (X \ T).Nonempty) :
    inducedSetFn X π T = (X \ T).inf' hT (fun x ↦ π x T) := by
  simp [inducedSetFn_def, hT]

theorem inducedSetFn_of_ssubset [Zero K] [LinearOrder K] {X T : Finset α}
    (π : α → Finset α → K) (hT : T ⊂ X) :
    inducedSetFn X π T =
      (X \ T).inf' (Finset.sdiff_nonempty.mpr (not_le_of_gt hT)) (fun x ↦ π x T) :=
  inducedSetFn_of_nonempty_sdiff π (Finset.sdiff_nonempty.mpr (not_le_of_gt hT))

theorem inducedSetFn_of_mem_properNonemptySubsets [Zero K] [LinearOrder K] {X T : Finset α}
    (π : α → Finset α → K) (hT : T ∈ properNonemptySubsets X) :
    inducedSetFn X π T =
      (X \ T).inf' (sdiff_nonempty_of_mem_properNonemptySubsets hT) (fun x ↦ π x T) :=
  inducedSetFn_of_nonempty_sdiff π (sdiff_nonempty_of_mem_properNonemptySubsets hT)

theorem inducedSetFn_le_of_mem_sdiff [Zero K] [LinearOrder K] {X T : Finset α}
    (π : α → Finset α → K) {x : α} (hx : x ∈ X \ T) :
    inducedSetFn X π T ≤ π x T := by
  have hne : (X \ T).Nonempty := ⟨x, hx⟩
  rw [inducedSetFn_of_nonempty_sdiff π hne]
  exact Finset.inf'_le _ hx

theorem exists_mem_sdiff_inducedSetFn_eq [Zero K] [LinearOrder K] {X T : Finset α}
    (π : α → Finset α → K) (hT : (X \ T).Nonempty) :
    ∃ x ∈ X \ T, inducedSetFn X π T = π x T := by
  rw [inducedSetFn_of_nonempty_sdiff π hT]
  rcases Finset.exists_mem_eq_inf' hT (fun x ↦ π x T) with ⟨x, hx, hEq⟩
  exact ⟨x, hx, hEq⟩

/-- **Kempner--Mirkin--Muchnik Assertion 1**: if `π` is a monotone linkage function on `(X, ℱ)`
and every `U ∈ ℱ` satisfies `U ⊂ X` (for instance `ℱ = properNonemptySubsets X`), then the
induced set function `inducedSetFn X π` is quasi-concave on `ℱ`. -/
theorem IsMonotoneLinkageOn.isQuasiConcaveSetFnOn [Zero K] [LinearOrder K] {X : Finset α}
    {ℱ : Set (Finset α)} {π : α → Finset α → K} (hπ : IsMonotoneLinkageOn X ℱ π)
    (hproper : ∀ ⦃U : Finset α⦄, U ∈ ℱ → U ⊂ X) :
    IsQuasiConcaveSetFnOn ℱ (inducedSetFn X π) := by
  intro S T hS hT hST
  have hne : (X \ (S ∩ T)).Nonempty := Finset.sdiff_nonempty.mpr (not_le_of_gt (hproper hST))
  rcases exists_mem_sdiff_inducedSetFn_eq π hne with ⟨x, hx, hEq⟩
  rw [Finset.mem_sdiff, Finset.mem_inter, not_and_or] at hx
  rcases hx with ⟨hxX, hxS | hxT⟩
  · have hx_sdiff : x ∈ X \ S := Finset.mem_sdiff.mpr ⟨hxX, hxS⟩
    have h1 : inducedSetFn X π (S ∩ T) = π x (S ∩ T) := hEq
    have h2 : π x S ≤ π x (S ∩ T) := hπ hST hS Finset.inter_subset_left hx_sdiff
    have h3 : inducedSetFn X π S ≤ π x S := inducedSetFn_le_of_mem_sdiff π hx_sdiff
    exact le_trans (min_le_left _ _) (h1 ▸ le_trans h3 h2)
  · have hx_sdiff : x ∈ X \ T := Finset.mem_sdiff.mpr ⟨hxX, hxT⟩
    have h1 : inducedSetFn X π (S ∩ T) = π x (S ∩ T) := hEq
    have h2 : π x T ≤ π x (S ∩ T) := hπ hST hT Finset.inter_subset_right hx_sdiff
    have h3 : inducedSetFn X π T ≤ π x T := inducedSetFn_le_of_mem_sdiff π hx_sdiff
    exact le_trans (min_le_right _ _) (h1 ▸ le_trans h3 h2)

end MonotoneLinkage

/-! ### Connection with submodular set functions -/

section SubmodularBridge
variable {α K : Type*} [DecidableEq α]

/-- The discrete marginal return $\pi(e, \mathbf{S}) = f(\mathbf{S} \cup \{e\}) - f(\mathbf{S})$
of any submodular set function $f$ is a monotone linkage function on every set system. -/
theorem _root_.TauCeti.IsSubmodular.isMonotoneLinkageOn_marginalReturn
    [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K] {f : Finset α → K}
    (hf : TauCeti.IsSubmodular f) (X : Finset α) (ℱ : Set (Finset α)) :
    IsMonotoneLinkageOn X ℱ (fun e S ↦ marginalReturn f e S) := by
  intro S T _ _ hST x hx
  exact hf.marginalReturn_le_of_subset hST (Finset.mem_sdiff.mp hx).2

/-- Any set function that is both submodular and quasi-concave on `ℱ` satisfies
`f (S ∪ T) + min (f S) (f T) ≤ f S + f T` whenever `S, T, S ∩ T ∈ ℱ`. -/
theorem IsQuasiConcaveSetFnOn.submodular_add_ge_union_add_min
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K] {ℱ : Set (Finset α)}
    {f : Finset α → K} (hf_sub : TauCeti.IsSubmodular f) (hf_qc : IsQuasiConcaveSetFnOn ℱ f)
    {S T : Finset α} (hS : S ∈ ℱ) (hT : T ∈ ℱ) (hST : S ∩ T ∈ ℱ) :
    f (S ∪ T) + min (f S) (f T) ≤ f S + f T :=
  le_trans (add_le_add_right (hf_qc hS hT hST) _) (hf_sub.apply S T)

end SubmodularBridge

/-! ### Greedy $\pi$-series, $\pi$-clusters, and Kempner--Mirkin--Muchnik Theorem 7.1 -/

section PiSeries
variable {α K : Type*} [DecidableEq α]

/-- The $k$-element prefix `{s 0, ..., s (k - 1)}` of a sequence `s : ℕ → α`. -/
@[expose] def piSeriesPrefix (s : ℕ → α) (k : ℕ) : Finset α :=
  (Finset.range k).image s

/-- Definitional formula for `Optimization.piSeriesPrefix`. -/
theorem piSeriesPrefix_def (s : ℕ → α) (k : ℕ) :
    piSeriesPrefix s k = (Finset.range k).image s := rfl

@[simp, grind =]
theorem piSeriesPrefix_zero (s : ℕ → α) : piSeriesPrefix s 0 = ∅ := by
  simp [piSeriesPrefix_def]

@[simp, grind =]
theorem piSeriesPrefix_succ (s : ℕ → α) (k : ℕ) :
    piSeriesPrefix s (k + 1) = insert (s k) (piSeriesPrefix s k) := by
  simp [piSeriesPrefix_def, Finset.range_add_one]

/-- A sequence `s : ℕ → α` is a *$\pi$-series* of length `n` on a finite ground set `X`
(Kempner, Mirkin, and Muchnik 1997) if `s` enumerates `X` without repetition on `0 .. n - 1` and,
at each step `1 ≤ k < n`, `s k` minimizes `x ↦ π x (piSeriesPrefix s k)` over
`X \ piSeriesPrefix s k`. -/
@[expose] def IsPiSeries [Zero K] [LinearOrder K] (X : Finset α) (π : α → Finset α → K)
    (n : ℕ) (s : ℕ → α) : Prop :=
  n = X.card ∧
    Set.InjOn s ↑(Finset.range n) ∧
    (Finset.range n).image s = X ∧
    ∀ k, 1 ≤ k → k < n → π (s k) (piSeriesPrefix s k) = inducedSetFn X π (piSeriesPrefix s k)

/-- Definitional formula for `Optimization.IsPiSeries`. -/
theorem isPiSeries_def [Zero K] [LinearOrder K] (X : Finset α) (π : α → Finset α → K)
    (n : ℕ) (s : ℕ → α) :
    IsPiSeries X π n s =
      (n = X.card ∧
        Set.InjOn s ↑(Finset.range n) ∧
        (Finset.range n).image s = X ∧
        ∀ k, 1 ≤ k → k < n →
          π (s k) (piSeriesPrefix s k) = inducedSetFn X π (piSeriesPrefix s k)) := rfl

section PiSeriesProperties
variable [Zero K] [LinearOrder K]

theorem IsPiSeries.card_prefix {X : Finset α} {π : α → Finset α → K} {n : ℕ} {s : ℕ → α}
    (hs : IsPiSeries X π n s) {k : ℕ} (hk : k ≤ n) :
    (piSeriesPrefix s k).card = k := by
  rw [piSeriesPrefix_def, Finset.card_image_of_injOn, Finset.card_range]
  exact hs.2.1.mono (Finset.coe_subset.mpr (Finset.range_mono hk))

theorem IsPiSeries.prefix_subset {X : Finset α} {π : α → Finset α → K} {n : ℕ} {s : ℕ → α}
    (hs : IsPiSeries X π n s) {k : ℕ} (hk : k ≤ n) :
    piSeriesPrefix s k ⊆ X := by
  rw [← hs.2.2.1, piSeriesPrefix_def]
  exact Finset.image_subset_image (Finset.range_mono hk)

theorem IsPiSeries.prefix_mem_properNonemptySubsets {X : Finset α} {π : α → Finset α → K}
    {n : ℕ} {s : ℕ → α} (hs : IsPiSeries X π n s) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    piSeriesPrefix s k ∈ properNonemptySubsets X := by
  refine ⟨?_, ?_⟩
  · rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hs.prefix_subset (le_of_lt hkn), ?_⟩
    intro heq
    have hc := congr_arg Finset.card heq
    rw [hs.card_prefix (le_of_lt hkn), ← hs.1] at hc
    omega
  · rw [← Finset.card_pos, hs.card_prefix (le_of_lt hkn)]
    omega

theorem IsPiSeries.inducedSetFn_prefix {X : Finset α} {π : α → Finset α → K} {n : ℕ} {s : ℕ → α}
    (hs : IsPiSeries X π n s) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    inducedSetFn X π (piSeriesPrefix s k) = π (s k) (piSeriesPrefix s k) :=
  (hs.2.2.2 k hk1 hkn).symm

/-- Constructive existence of a greedy $\pi$-series starting from any given element `x₀ ∈ X`. -/
theorem exists_isPiSeries_starting_at {X : Finset α} (π : α → Finset α → K)
    {x₀ : α} (hx₀ : x₀ ∈ X) :
    ∃ s : ℕ → α, IsPiSeries X π X.card s ∧ s 0 = x₀ := by
  have hbuild : ∀ m : ℕ, m ≤ X.card →
      ∃ s : ℕ → α,
        s 0 = x₀ ∧
        Set.InjOn s ↑(Finset.range m) ∧
        (Finset.range m).image s ⊆ X ∧
        ∀ k, 1 ≤ k → k < m →
          π (s k) (piSeriesPrefix s k) = inducedSetFn X π (piSeriesPrefix s k) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ ↦ x₀, rfl, ?_, ?_, ?_⟩
      · simp
      · simp
      · intro k hk1 hk0
        omega
    | succ m ih =>
      intro hm
      rcases m with _ | m'
      · refine ⟨fun _ ↦ x₀, rfl, ?_, ?_, ?_⟩
        · intro a ha b hb _
          simp only [Finset.coe_range, Set.mem_Iio] at ha hb
          omega
        · simp [hx₀]
        · intro k hk1 hk2
          omega
      · rcases ih (Nat.le_of_succ_le hm) with ⟨s, hs0, hinj, hsub, hmin⟩
        have hcard_pref : ((Finset.range (m' + 1)).image s).card = m' + 1 := by
          rw [Finset.card_image_of_injOn hinj, Finset.card_range]
        have hsdiff_ne : (X \ (Finset.range (m' + 1)).image s).Nonempty := by
          rw [Finset.sdiff_nonempty]
          intro hXsub
          have hc := Finset.card_le_card hXsub
          rw [hcard_pref] at hc
          omega
        rcases exists_mem_sdiff_inducedSetFn_eq π hsdiff_ne with ⟨y, hy_sdiff, hy_eq⟩
        rcases Finset.mem_sdiff.mp hy_sdiff with ⟨hyX, hy_not_img⟩
        let s' : ℕ → α := fun i ↦ if i = m' + 1 then y else s i
        have hpref_eq : ∀ k, k ≤ m' + 1 → piSeriesPrefix s' k = piSeriesPrefix s k := by
          intro k hk
          ext z
          simp only [piSeriesPrefix_def, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨i, hik, rfl⟩
            have hne : i ≠ m' + 1 := by omega
            exact ⟨i, hik, by simp [s', hne]⟩
          · rintro ⟨i, hik, rfl⟩
            have hne : i ≠ m' + 1 := by omega
            exact ⟨i, hik, by simp [s', hne]⟩
        refine ⟨s', ?_, ?_, ?_, ?_⟩
        · simp [s', hs0]
        · intro a ha b hb hab
          simp only [Finset.coe_range, Set.mem_Iio] at ha hb
          by_cases ha_top : a = m' + 1 <;> by_cases hb_top : b = m' + 1
          · exact ha_top.trans hb_top.symm
          · exfalso
            simp only [s', ha_top, hb_top, ↓reduceIte] at hab
            exact hy_not_img (Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr (by omega), hab.symm⟩)
          · exfalso
            simp only [s', ha_top, hb_top, ↓reduceIte] at hab
            exact hy_not_img (Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by omega), hab⟩)
          · simp only [s', ha_top, hb_top, ↓reduceIte] at hab
            exact hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) hab
        · intro z hz
          rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
          rw [Finset.mem_range] at hi
          by_cases hi_top : i = m' + 1
          · simp [s', hi_top, hyX]
          · simp only [s', hi_top, ↓reduceIte]
            exact hsub (Finset.mem_image_of_mem s (Finset.mem_range.mpr (by omega)))
        · intro k hk1 hk_lt
          rw [hpref_eq k (by omega)]
          by_cases hk_top : k = m' + 1
          · subst hk_top
            simp only [s', ↓reduceIte]
            exact hy_eq.symm
          · simp only [s', hk_top, ↓reduceIte]
            exact hmin k hk1 (by omega)
  rcases hbuild X.card le_rfl with ⟨s, hs0, hinj, hsub, hmin⟩
  have himg_eq : (Finset.range X.card).image s = X := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  exact ⟨s, ⟨rfl, hinj, himg_eq, hmin⟩, hs0⟩

/-- A subset `S ∈ properNonemptySubsets X` is a *$\pi$-cluster* if there exists a $\pi$-series `s`
such that `S` is a starting prefix `piSeriesPrefix s k` (`1 ≤ k < X.card`) maximizing
`inducedSetFn X π` over all starting prefixes of `s`. -/
@[expose] def IsPiCluster (X : Finset α) (π : α → Finset α → K) (S : Finset α) : Prop :=
  S ∈ properNonemptySubsets X ∧
    ∃ s : ℕ → α, IsPiSeries X π X.card s ∧
      ∃ k : ℕ, 1 ≤ k ∧ k < X.card ∧ S = piSeriesPrefix s k ∧
        ∀ j : ℕ, 1 ≤ j → j < X.card → inducedSetFn X π (piSeriesPrefix s j) ≤ inducedSetFn X π S

/-- Definitional formula for `Optimization.IsPiCluster`. -/
theorem isPiCluster_def (X : Finset α) (π : α → Finset α → K) (S : Finset α) :
    IsPiCluster X π S =
      (S ∈ properNonemptySubsets X ∧
        ∃ s : ℕ → α, IsPiSeries X π X.card s ∧
          ∃ k : ℕ, 1 ≤ k ∧ k < X.card ∧ S = piSeriesPrefix s k ∧
            ∀ j : ℕ, 1 ≤ j → j < X.card →
              inducedSetFn X π (piSeriesPrefix s j) ≤ inducedSetFn X π S) := rfl

/-- A subset `S ∈ properNonemptySubsets X` is a *minimal $\pi$-cluster* if it is the shortest
maximizing starting prefix of some $\pi$-series `s`. -/
@[expose] def IsMinimalPiCluster (X : Finset α) (π : α → Finset α → K) (S : Finset α) : Prop :=
  S ∈ properNonemptySubsets X ∧
    ∃ s : ℕ → α, IsPiSeries X π X.card s ∧
      ∃ k : ℕ, 1 ≤ k ∧ k < X.card ∧ S = piSeriesPrefix s k ∧
        (∀ j : ℕ, 1 ≤ j → j < X.card →
          inducedSetFn X π (piSeriesPrefix s j) ≤ inducedSetFn X π S) ∧
        (∀ j : ℕ, 1 ≤ j → j < k →
          inducedSetFn X π (piSeriesPrefix s j) < inducedSetFn X π S)

/-- Definitional formula for `Optimization.IsMinimalPiCluster`. -/
theorem isMinimalPiCluster_def (X : Finset α) (π : α → Finset α → K) (S : Finset α) :
    IsMinimalPiCluster X π S =
      (S ∈ properNonemptySubsets X ∧
        ∃ s : ℕ → α, IsPiSeries X π X.card s ∧
          ∃ k : ℕ, 1 ≤ k ∧ k < X.card ∧ S = piSeriesPrefix s k ∧
            (∀ j : ℕ, 1 ≤ j → j < X.card →
              inducedSetFn X π (piSeriesPrefix s j) ≤ inducedSetFn X π S) ∧
            (∀ j : ℕ, 1 ≤ j → j < k →
              inducedSetFn X π (piSeriesPrefix s j) < inducedSetFn X π S)) := rfl

theorem IsMinimalPiCluster.isPiCluster {X : Finset α} {π : α → Finset α → K} {S : Finset α}
    (hS : IsMinimalPiCluster X π S) : IsPiCluster X π S := by
  rcases hS with ⟨hS_mem, s, hs, k, hk1, hk_lt, hSeq, hmax, _⟩
  exact ⟨hS_mem, s, hs, k, hk1, hk_lt, hSeq, hmax⟩

/-- **Kempner--Mirkin--Muchnik Theorem 7.1 (Prefix Dominance)**: for a monotone linkage function
`π` on `properNonemptySubsets X`, if `s` is a $\pi$-series, `S ∈ properNonemptySubsets X` contains
`s 0`, and `k` is the smallest index `< X.card` with `s k ∉ S`, then `1 ≤ k < X.card`,
`piSeriesPrefix s k ⊆ S`, and `inducedSetFn X π S ≤ inducedSetFn X π (piSeriesPrefix s k)`. -/
theorem IsPiSeries.inducedSetFn_le_prefix {X : Finset α} {π : α → Finset α → K}
    (hπ : IsMonotoneLinkageOn X (properNonemptySubsets X) π) {s : ℕ → α}
    (hs : IsPiSeries X π X.card s) {S : Finset α} (hS : S ∈ properNonemptySubsets X)
    (hs0 : s 0 ∈ S) {k : ℕ} (hk_lt : k < X.card) (hk_notMem : s k ∉ S)
    (hk_first : ∀ j < k, s j ∈ S) :
    1 ≤ k ∧ piSeriesPrefix s k ∈ properNonemptySubsets X ∧ piSeriesPrefix s k ⊆ S ∧
      inducedSetFn X π S ≤ inducedSetFn X π (piSeriesPrefix s k) := by
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    exact hk_notMem (hk_eq ▸ hs0)
  have hpref_mem : piSeriesPrefix s k ∈ properNonemptySubsets X :=
    hs.prefix_mem_properNonemptySubsets hk1 hk_lt
  have hpref_sub : piSeriesPrefix s k ⊆ S := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
    exact hk_first j (Finset.mem_range.mp hj)
  have hsk_X : s k ∈ X := by
    rw [← hs.2.2.1]
    exact Finset.mem_image_of_mem s (Finset.mem_range.mpr hk_lt)
  have hsk_sdiff : s k ∈ X \ S := Finset.mem_sdiff.mpr ⟨hsk_X, hk_notMem⟩
  have h1 : inducedSetFn X π S ≤ π (s k) S := inducedSetFn_le_of_mem_sdiff π hsk_sdiff
  have h2 : π (s k) S ≤ π (s k) (piSeriesPrefix s k) :=
    hπ hpref_mem hS hpref_sub hsk_sdiff
  have h3 : π (s k) (piSeriesPrefix s k) = inducedSetFn X π (piSeriesPrefix s k) :=
    hs.2.2.2 k hk1 hk_lt
  exact ⟨hk1, hpref_mem, hpref_sub, h3 ▸ le_trans h1 h2⟩

/-- Every inclusion-minimal maximizer `S` of `inducedSetFn X π` over `properNonemptySubsets X`
equals `piSeriesPrefix s S.card` for *every* $\pi$-series `s` starting at any element of `S`. -/
theorem IsPiSeries.eq_prefix_of_isMinimalMaximizer {X : Finset α} {π : α → Finset α → K}
    (hπ : IsMonotoneLinkageOn X (properNonemptySubsets X) π) {s : ℕ → α}
    (hs : IsPiSeries X π X.card s) {S : Finset α}
    (hmin : Minimal (fun U ↦ U ∈ properNonemptySubsets X ∧
      IsMaxOn (inducedSetFn X π) (properNonemptySubsets X) U) S)
    (hs0 : s 0 ∈ S) :
    S = piSeriesPrefix s S.card := by
  have hex_out : ∃ k < X.card, s k ∉ S := by
    by_contra hall
    push Not at hall
    have hXsub : X ⊆ S := by
      intro x hx
      rw [← hs.2.2.1] at hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      exact hall k (Finset.mem_range.mp hk)
    exact not_le_of_gt hmin.prop.1.1 hXsub
  let k := Nat.find hex_out
  have hk_spec : k < X.card ∧ s k ∉ S := Nat.find_spec hex_out
  have hk_first : ∀ j < k, s j ∈ S := by
    intro j hj
    by_contra hj_notMem
    exact Nat.find_min hex_out hj ⟨lt_trans hj hk_spec.1, hj_notMem⟩
  rcases hs.inducedSetFn_le_prefix hπ hmin.prop.1 hs0 hk_spec.1 hk_spec.2 hk_first with
    ⟨_, hpref_mem, hpref_sub, hle⟩
  have hpref_max : IsMaxOn (inducedSetFn X π) (properNonemptySubsets X) (piSeriesPrefix s k) :=
    fun U hU ↦ le_trans (hmin.prop.2 hU) hle
  have hS_sub : S ⊆ piSeriesPrefix s k := hmin.le_of_le ⟨hpref_mem, hpref_max⟩ hpref_sub
  have hSeq : S = piSeriesPrefix s k := Finset.Subset.antisymm hS_sub hpref_sub
  have hk_eq : k = S.card := by
    have hc := congr_arg Finset.card hSeq
    rw [hs.card_prefix (le_of_lt hk_spec.1)] at hc
    exact hc.symm
  exact hk_eq ▸ hSeq

/-- Every inclusion-minimal maximizer of `inducedSetFn X π` over `properNonemptySubsets X` is a
minimal $\pi$-cluster of every $\pi$-series starting at any element of `S`. -/
theorem IsPiSeries.isMinimalPiCluster_of_isMinimalMaximizer {X : Finset α} {π : α → Finset α → K}
    (hπ : IsMonotoneLinkageOn X (properNonemptySubsets X) π) {s : ℕ → α}
    (hs : IsPiSeries X π X.card s) {S : Finset α}
    (hmin : Minimal (fun U ↦ U ∈ properNonemptySubsets X ∧
      IsMaxOn (inducedSetFn X π) (properNonemptySubsets X) U) S)
    (hs0 : s 0 ∈ S) :
    IsMinimalPiCluster X π S := by
  have hSeq := hs.eq_prefix_of_isMinimalMaximizer hπ hmin hs0
  have hk1 : 1 ≤ S.card := Finset.card_pos.mpr hmin.prop.1.2
  have hk_lt : S.card < X.card := Finset.card_lt_card hmin.prop.1.1
  refine ⟨hmin.prop.1, s, hs, S.card, hk1, hk_lt, hSeq, ?_, ?_⟩
  · intro j hj1 hj_lt
    exact hmin.prop.2 (hs.prefix_mem_properNonemptySubsets hj1 hj_lt)
  · intro j hj1 hj_lt
    by_contra hnotlt
    have hge : inducedSetFn X π S ≤ inducedSetFn X π (piSeriesPrefix s j) :=
      not_lt.mp hnotlt
    have hj_mem : piSeriesPrefix s j ∈ properNonemptySubsets X :=
      hs.prefix_mem_properNonemptySubsets hj1 (lt_trans hj_lt hk_lt)
    have hj_max : IsMaxOn (inducedSetFn X π) (properNonemptySubsets X) (piSeriesPrefix s j) :=
      fun U hU ↦ le_trans (hmin.prop.2 hU) hge
    have hj_sub : piSeriesPrefix s j ⊆ S := by
      rw [hSeq, piSeriesPrefix_def, piSeriesPrefix_def]
      exact Finset.image_subset_image (Finset.range_mono (le_of_lt hj_lt))
    have hS_sub : S ⊆ piSeriesPrefix s j := hmin.le_of_le ⟨hj_mem, hj_max⟩ hj_sub
    have hc := congr_arg Finset.card (Finset.Subset.antisymm hS_sub hj_sub)
    rw [hs.card_prefix (le_of_lt (lt_trans hj_lt hk_lt))] at hc
    omega

end PiSeriesProperties

end PiSeries

end Optimization
