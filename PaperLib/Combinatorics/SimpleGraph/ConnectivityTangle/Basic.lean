/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Basic.Real.Basic
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Connectivity Functions and Set-System Tangles

This module develops abstract connectivity functions on ground sets `Set U` (extending
`TauCeti.IsSymmSubmodular`) and tangles of connectivity functions in the large-side orientation
convention (Grohe, Robertson–Seymour), together with truncation, incomparability, and concrete
positive, negative, and incomparability witnesses.

## Main declarations

* `PaperLib.IsConnectivityFn`, `PaperLib.isConnectivityFn_def`, `PaperLib.isConnectivityFn_iff`:
  symmetric, normalized (`κ ∅ = 0`, `κ Set.univ = 0`), submodular set functions `κ : Set U → K`.
* `PaperLib.IsConnectivityFn.isSymmSubmodular`,
  `PaperLib.isConnectivityFn_of_isSymmSubmodular_of_map_empty`, `PaperLib.IsConnectivityFn.nonneg`,
  `PaperLib.IsConnectivityFn.add`, `PaperLib.IsConnectivityFn.smul`,
  `PaperLib.IsConnectivityFn.posimodular`, `PaperLib.IsConnectivityFn.comp_image`:
  basic closure, nonnegativity, posimodularity, and equivalence transfer.
* `PaperLib.IsConnectivityTangle`, `PaperLib.isConnectivityTangle_def`,
  `PaperLib.isConnectivityTangle_iff`: `κ`-tangles of order `k` in the large-side convention
  (T.0–T.3).
* `PaperLib.IsConnectivityTangle.empty_notMem`, `PaperLib.IsConnectivityTangle.compl_notMem`,
  `PaperLib.IsConnectivityTangle.mem_xor_compl_mem_of_lt`,
  `PaperLib.IsConnectivityTangle.univ_mem_of_pos`, `PaperLib.IsConnectivityTangle.univ_mem_iff`,
  `PaperLib.IsConnectivityTangle.nontrivial_of_pos`,
  `PaperLib.IsConnectivityTangle.superset_mem`, `PaperLib.IsConnectivityTangle.inter_mem`,
  `PaperLib.connectivityTangleTrunc`, `PaperLib.IsConnectivityTangle.trunc`:
  structural properties and truncation of tangles.
* `PaperLib.AreIncomparableTangles`, `PaperLib.areIncomparableTangles_def`,
  `PaperLib.areIncomparableTangles_iff`, `PaperLib.AreIncomparableTangles.symm`,
  `PaperLib.not_areIncomparableTangles_self`,
  `PaperLib.areIncomparableTangles_iff_exists_ssubset`,
  `PaperLib.subset_of_le_of_not_areIncomparableTangles`,
  `PaperLib.subset_or_subset_of_not_areIncomparableTangles`,
  `PaperLib.not_areIncomparableTangles_iff_subset_or_subset`:
  incomparability and the comparability dichotomy.
* `PaperLib.discreteConnFn`, `PaperLib.isConnectivityFn_discreteConnFn`,
  `PaperLib.isConnectivityTangle_singleton_univ_discreteConnFn`,
  `PaperLib.pairIndicatorConn`, `PaperLib.twoEdgeConnFinFour`, `PaperLib.tangleLeftFinFour`,
  `PaperLib.tangleRightFinFour`, `PaperLib.areIncomparableTangles_tangleLeftFinFour_right`,
  `PaperLib.not_exists_isConnectivityTangle_zero_fin_three`:
  positive, boundary, negative, and incomparability witnesses.

## References

* R. Diestel, *Graph Theory*, Springer, 2025, doi:10.1007/978-3-662-70107-2.
* N. Robertson and P. D. Seymour, *Graph minors. X. Obstructions to tree-decomposition*,
  J. Combin. Theory Ser. B 52 (1991), no. 2, 153–190, doi:10.1016/0095-8956(91)90061-n.
* B. A. Reed, *Tree Width and Tangles: A New Connectivity Measure and Some Applications*,
  in Surveys in Combinatorics, 1997, Cambridge Univ. Press, 87–162,
  doi:10.1017/cbo9780511662119.006.
-/

public section

namespace PaperLib

open TauCeti (IsSubmodular IsSymmSubmodular isSubmodular_def)

/-! ### 1. Connectivity functions on ground sets -/

section ConnectivityFn

variable {U V K : Type*}

/-- A connectivity function `κ : Set U → K` is a symmetric, normalized (`κ ∅ = 0` and
`κ Set.univ = 0`), submodular set function on the ground set `U`. -/
def IsConnectivityFn [Add K] [Zero K] [LE K] (κ : Set U → K) : Prop :=
  (∀ S : Set U, κ Sᶜ = κ S) ∧ κ ∅ = 0 ∧ κ Set.univ = 0 ∧ IsSubmodular κ

/-- Definitional unfolding of `PaperLib.IsConnectivityFn`. -/
theorem isConnectivityFn_def [Add K] [Zero K] [LE K] (κ : Set U → K) :
    IsConnectivityFn κ ↔
      (∀ S : Set U, κ Sᶜ = κ S) ∧ κ ∅ = 0 ∧ κ Set.univ = 0 ∧ IsSubmodular κ :=
  Iff.rfl

/-- Characterization of `PaperLib.IsConnectivityFn`. -/
@[grind =]
theorem isConnectivityFn_iff [Add K] [Zero K] [LE K] (κ : Set U → K) :
    IsConnectivityFn κ ↔
      (∀ S : Set U, κ Sᶜ = κ S) ∧ κ ∅ = 0 ∧ κ Set.univ = 0 ∧ IsSubmodular κ :=
  Iff.rfl

namespace IsConnectivityFn

/-- A connectivity function takes equal values on a subset and its complement. -/
theorem symm [Add K] [Zero K] [LE K] {κ : Set U → K} (hκ : IsConnectivityFn κ) (S : Set U) :
    κ Sᶜ = κ S :=
  hκ.1 S

/-- A connectivity function vanishes on the empty set. -/
theorem map_empty [Add K] [Zero K] [LE K] {κ : Set U → K} (hκ : IsConnectivityFn κ) :
    κ ∅ = 0 :=
  hκ.2.1

/-- A connectivity function vanishes on the full ground set. -/
theorem map_univ [Add K] [Zero K] [LE K] {κ : Set U → K} (hκ : IsConnectivityFn κ) :
    κ Set.univ = 0 :=
  hκ.2.2.1

/-- A connectivity function is submodular. -/
theorem submodular [Add K] [Zero K] [LE K] {κ : Set U → K} (hκ : IsConnectivityFn κ) :
    IsSubmodular κ :=
  hκ.2.2.2

/-- Every connectivity function is symmetric submodular in the sense of
`TauCeti.IsSymmSubmodular`. -/
theorem isSymmSubmodular [Add K] [Zero K] [LE K] {κ : Set U → K} (hκ : IsConnectivityFn κ) :
    IsSymmSubmodular κ :=
  ⟨hκ.symm, hκ.submodular⟩

/-- Every connectivity function satisfies the posimodular inequality
`κ (S \ T) + κ (T \ S) ≤ κ S + κ T`. -/
theorem posimodular [AddCommSemigroup K] [Zero K] [LE K] {κ : Set U → K}
    (hκ : IsConnectivityFn κ) (S T : Set U) : κ (S \ T) + κ (T \ S) ≤ κ S + κ T :=
  hκ.isSymmSubmodular.sdiff_add_sdiff_le S T

/-- Every connectivity function over an ordered commutative additive monoid is nonnegative on all
subsets, since `0 = κ Set.univ + κ ∅ ≤ κ S + κ Sᶜ = κ S + κ S`. -/
theorem nonneg [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    {κ : Set U → K} (hκ : IsConnectivityFn κ) (S : Set U) : 0 ≤ κ S := by
  have hsub : κ (S ∪ Sᶜ) + κ (S ∩ Sᶜ) ≤ κ S + κ Sᶜ := hκ.submodular.apply S Sᶜ
  rw [Set.union_compl_self, Set.inter_compl_self, hκ.map_univ, hκ.map_empty,
    hκ.symm S, add_zero] at hsub
  by_contra! hlt
  have hle : κ S + κ S ≤ κ S + 0 := add_le_add_right hlt.le (κ S)
  rw [add_zero] at hle
  exact (hsub.trans hle).not_gt hlt

/-- Pointwise sums of connectivity functions are connectivity functions. -/
theorem add [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K]
    {κ μ : Set U → K} (hκ : IsConnectivityFn κ) (hμ : IsConnectivityFn μ) :
    IsConnectivityFn (fun S ↦ κ S + μ S) := by
  refine ⟨fun S ↦ ?_, ?_, ?_, hκ.submodular.add hμ.submodular⟩
  · dsimp only
    rw [hκ.symm, hμ.symm]
  · simp [hκ.map_empty, hμ.map_empty]
  · simp [hκ.map_univ, hμ.map_univ]

/-- Nonnegative scalar multiples of connectivity functions are connectivity functions. -/
theorem smul {R : Type*} [Zero R] [Preorder R] [AddCommMonoid K] [Preorder K]
    [DistribSMul R K] [PosSMulMono R K] {c : R} (hc : 0 ≤ c)
    {κ : Set U → K} (hκ : IsConnectivityFn κ) :
    IsConnectivityFn (fun S ↦ c • κ S) := by
  refine ⟨fun S ↦ ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [hκ.symm]
  · simp [hκ.map_empty]
  · simp [hκ.map_univ]
  · rw [isSubmodular_def]
    intro S T
    rw [← smul_add, ← smul_add]
    exact smul_le_smul_of_nonneg_left (hκ.submodular.apply S T) hc

/-- Precomposing a connectivity function with the image map of an equivalence yields a connectivity
function on the domain type. -/
theorem comp_image [Add K] [Zero K] [LE K] (e : V ≃ U)
    {κ : Set U → K} (hκ : IsConnectivityFn κ) :
    IsConnectivityFn (fun S : Set V ↦ κ (e '' S)) := by
  refine ⟨fun S ↦ ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [Set.image_compl_eq e.bijective, hκ.symm]
  · simp [hκ.map_empty]
  · simp [Set.image_univ, e.surjective.range_eq, hκ.map_univ]
  · rw [isSubmodular_def]
    intro S T
    rw [Set.image_union, Set.image_inter e.injective]
    exact hκ.submodular.apply (e '' S) (e '' T)

end IsConnectivityFn

/-- A symmetric submodular set function that vanishes on `∅` is a connectivity function. -/
theorem isConnectivityFn_of_isSymmSubmodular_of_map_empty [Add K] [Zero K] [LE K]
    {κ : Set U → K} (hκ : IsSymmSubmodular κ) (hempty : κ ∅ = 0) :
    IsConnectivityFn κ :=
  ⟨hκ.symm, hempty, by rw [← Set.compl_empty, hκ.symm, hempty], hκ.submodular⟩

end ConnectivityFn

/-! ### 2. Set-system tangles and incomparability -/

section Tangle

variable {U V K : Type*}

/-- A `κ`-tangle of order `k` in the large-side orientation convention: a family `𝒯 ⊆ Set (Set U)`
such that `0 ≤ k` and (T.0) every `S ∈ 𝒯` has `κ S < k`; (T.1) every `S` with `κ S < k` satisfies
`S ∈ 𝒯 ∨ Sᶜ ∈ 𝒯`; (T.2) any three sets in `𝒯` have nonempty intersection; and (T.3) no singleton
belongs to `𝒯`. -/
def IsConnectivityTangle [Preorder K] [Zero K]
    (κ : Set U → K) (k : K) (𝒯 : Set (Set U)) : Prop :=
  0 ≤ k ∧
    (∀ ⦃S : Set U⦄, S ∈ 𝒯 → κ S < k) ∧
    (∀ S : Set U, κ S < k → S ∈ 𝒯 ∨ Sᶜ ∈ 𝒯) ∧
    (∀ ⦃S₁ S₂ S₃ : Set U⦄, S₁ ∈ 𝒯 → S₂ ∈ 𝒯 → S₃ ∈ 𝒯 → (S₁ ∩ S₂ ∩ S₃).Nonempty) ∧
    (∀ x : U, ({x} : Set U) ∉ 𝒯)

/-- Definitional unfolding of `PaperLib.IsConnectivityTangle`. -/
theorem isConnectivityTangle_def [Preorder K] [Zero K]
    (κ : Set U → K) (k : K) (𝒯 : Set (Set U)) :
    IsConnectivityTangle κ k 𝒯 ↔
      0 ≤ k ∧
        (∀ ⦃S : Set U⦄, S ∈ 𝒯 → κ S < k) ∧
        (∀ S : Set U, κ S < k → S ∈ 𝒯 ∨ Sᶜ ∈ 𝒯) ∧
        (∀ ⦃S₁ S₂ S₃ : Set U⦄, S₁ ∈ 𝒯 → S₂ ∈ 𝒯 → S₃ ∈ 𝒯 → (S₁ ∩ S₂ ∩ S₃).Nonempty) ∧
        (∀ x : U, ({x} : Set U) ∉ 𝒯) := by
  unfold IsConnectivityTangle
  exact Iff.rfl

/-- Characterization of `PaperLib.IsConnectivityTangle`. -/
@[grind =]
theorem isConnectivityTangle_iff [Preorder K] [Zero K]
    (κ : Set U → K) (k : K) (𝒯 : Set (Set U)) :
    IsConnectivityTangle κ k 𝒯 ↔
      0 ≤ k ∧
        (∀ ⦃S : Set U⦄, S ∈ 𝒯 → κ S < k) ∧
        (∀ S : Set U, κ S < k → S ∈ 𝒯 ∨ Sᶜ ∈ 𝒯) ∧
        (∀ ⦃S₁ S₂ S₃ : Set U⦄, S₁ ∈ 𝒯 → S₂ ∈ 𝒯 → S₃ ∈ 𝒯 → (S₁ ∩ S₂ ∩ S₃).Nonempty) ∧
        (∀ x : U, ({x} : Set U) ∉ 𝒯) := by
  unfold IsConnectivityTangle
  exact Iff.rfl

/-- The truncation of a tangle `𝒯` to order `k'`: all members of `𝒯` of `κ`-value strictly less
than `k'`. -/
def connectivityTangleTrunc [LT K] (κ : Set U → K) (k' : K) (𝒯 : Set (Set U)) :
    Set (Set U) :=
  {S ∈ 𝒯 | κ S < k'}

/-- Definitional unfolding of `PaperLib.connectivityTangleTrunc`. -/
theorem connectivityTangleTrunc_def [LT K] (κ : Set U → K) (k' : K) (𝒯 : Set (Set U)) :
    connectivityTangleTrunc κ k' 𝒯 = {S ∈ 𝒯 | κ S < k'} := by
  unfold connectivityTangleTrunc
  rfl

/-- Membership characterization for `PaperLib.connectivityTangleTrunc`. -/
@[grind =]
theorem mem_connectivityTangleTrunc_iff [LT K] {κ : Set U → K} {k' : K} {𝒯 : Set (Set U)}
    {S : Set U} : S ∈ connectivityTangleTrunc κ k' 𝒯 ↔ S ∈ 𝒯 ∧ κ S < k' := by
  unfold connectivityTangleTrunc
  exact Iff.rfl

/-- Two tangles `𝒯₁` and `𝒯₂` on `U` are incomparable if some separation `S` has `S ∈ 𝒯₁` and
`Sᶜ ∈ 𝒯₂`. -/
def AreIncomparableTangles (𝒯₁ 𝒯₂ : Set (Set U)) : Prop :=
  ∃ S : Set U, S ∈ 𝒯₁ ∧ Sᶜ ∈ 𝒯₂

/-- Definitional unfolding of `PaperLib.AreIncomparableTangles`. -/
theorem areIncomparableTangles_def (𝒯₁ 𝒯₂ : Set (Set U)) :
    AreIncomparableTangles 𝒯₁ 𝒯₂ ↔ ∃ S : Set U, S ∈ 𝒯₁ ∧ Sᶜ ∈ 𝒯₂ := by
  unfold AreIncomparableTangles
  exact Iff.rfl

/-- Characterization of `PaperLib.AreIncomparableTangles`. -/
@[grind =]
theorem areIncomparableTangles_iff (𝒯₁ 𝒯₂ : Set (Set U)) :
    AreIncomparableTangles 𝒯₁ 𝒯₂ ↔ ∃ S : Set U, S ∈ 𝒯₁ ∧ Sᶜ ∈ 𝒯₂ := by
  unfold AreIncomparableTangles
  exact Iff.rfl

namespace IsConnectivityTangle

section Core
variable [Preorder K] [Zero K] {κ : Set U → K} {k : K} {𝒯 : Set (Set U)}

/-- The order of any tangle is nonnegative. -/
theorem nonneg (h𝒯 : IsConnectivityTangle κ k 𝒯) : 0 ≤ k :=
  h𝒯.1

/-- Every member of a `κ`-tangle of order `k` has `κ`-value strictly below `k` (axiom T.0). -/
theorem lt_order (h𝒯 : IsConnectivityTangle κ k 𝒯) {S : Set U} (hS : S ∈ 𝒯) : κ S < k :=
  h𝒯.2.1 hS

/-- Every set of `κ`-value strictly below `k` or its complement lies in `𝒯` (axiom T.1). -/
theorem mem_or_compl_mem (h𝒯 : IsConnectivityTangle κ k 𝒯) {S : Set U} (hS : κ S < k) :
    S ∈ 𝒯 ∨ Sᶜ ∈ 𝒯 :=
  h𝒯.2.2.1 S hS

/-- Any three sets in a tangle have nonempty common intersection (axiom T.2). -/
theorem inter_nonempty (h𝒯 : IsConnectivityTangle κ k 𝒯) {S₁ S₂ S₃ : Set U}
    (h₁ : S₁ ∈ 𝒯) (h₂ : S₂ ∈ 𝒯) (h₃ : S₃ ∈ 𝒯) : (S₁ ∩ S₂ ∩ S₃).Nonempty :=
  h𝒯.2.2.2.1 h₁ h₂ h₃

/-- No singleton lies in a tangle (axiom T.3). -/
theorem singleton_notMem (h𝒯 : IsConnectivityTangle κ k 𝒯) (x : U) : ({x} : Set U) ∉ 𝒯 :=
  h𝒯.2.2.2.2 x

/-- The empty set never belongs to a tangle. -/
theorem empty_notMem (h𝒯 : IsConnectivityTangle κ k 𝒯) : (∅ : Set U) ∉ 𝒯 := by
  intro h
  obtain ⟨x, hx⟩ := h𝒯.inter_nonempty h h h
  simp at hx

/-- A tangle never contains both a set and its complement. -/
theorem compl_notMem (h𝒯 : IsConnectivityTangle κ k 𝒯) {S : Set U} (hS : S ∈ 𝒯) : Sᶜ ∉ 𝒯 := by
  intro hSc
  obtain ⟨x, hx⟩ := h𝒯.inter_nonempty hS hSc hS
  exact hx.1.2 hx.1.1

/-- On any separation with `κ S < k`, a tangle contains `S` if and only if it does not contain
`Sᶜ`. -/
theorem compl_mem_iff_notMem_of_lt (h𝒯 : IsConnectivityTangle κ k 𝒯) {S : Set U}
    (hS : κ S < k) : Sᶜ ∈ 𝒯 ↔ S ∉ 𝒯 := by
  constructor
  · intro hSc hmem
    exact h𝒯.compl_notMem hmem hSc
  · intro hnmem
    exact (h𝒯.mem_or_compl_mem hS).resolve_left hnmem

/-- Exclusive orientation of every separation with `κ S < k`: either `S ∈ 𝒯` or `Sᶜ ∈ 𝒯`,
never both. -/
theorem mem_xor_compl_mem_of_lt (h𝒯 : IsConnectivityTangle κ k 𝒯) {S : Set U}
    (hS : κ S < k) : Xor (S ∈ 𝒯) (Sᶜ ∈ 𝒯) := by
  rcases h𝒯.mem_or_compl_mem hS with h | hc
  · exact Or.inl ⟨h, h𝒯.compl_notMem h⟩
  · exact Or.inr ⟨hc, fun h ↦ h𝒯.compl_notMem h hc⟩

/-- Tangles are upward closed among sets of `κ`-value strictly less than `k`. -/
theorem superset_mem (h𝒯 : IsConnectivityTangle κ k 𝒯) {S T : Set U}
    (hS : S ∈ 𝒯) (hST : S ⊆ T) (hT : κ T < k) : T ∈ 𝒯 := by
  rcases h𝒯.mem_or_compl_mem hT with h | hTc
  · exact h
  · exfalso
    obtain ⟨x, hx⟩ := h𝒯.inter_nonempty hS hTc hS
    exact hx.1.2 (hST hx.1.1)

/-- Tangles are closed under pairwise intersection whenever the intersection has `κ`-value
strictly less than `k`. -/
theorem inter_mem (h𝒯 : IsConnectivityTangle κ k 𝒯) {S T : Set U}
    (hS : S ∈ 𝒯) (hT : T ∈ 𝒯) (hST : κ (S ∩ T) < k) : S ∩ T ∈ 𝒯 := by
  rcases h𝒯.mem_or_compl_mem hST with h | hSTc
  · exact h
  · exfalso
    obtain ⟨x, hx⟩ := h𝒯.inter_nonempty hS hT hSTc
    exact hx.2 hx.1

/-- If `κ Set.univ = 0` and `0 < k`, then every `κ`-tangle of order `k` contains `Set.univ`. -/
theorem univ_mem_of_pos (h𝒯 : IsConnectivityTangle κ k 𝒯) (huniv : κ Set.univ = 0)
    (hk : 0 < k) : Set.univ ∈ 𝒯 := by
  have hlt : κ (Set.univ : Set U) < k := by rwa [huniv]
  rcases h𝒯.mem_or_compl_mem hlt with h | hc
  · exact h
  · rw [Set.compl_univ] at hc
    exact (h𝒯.empty_notMem hc).elim

/-- Assuming `κ Set.univ = 0`, `Set.univ` belongs to a `κ`-tangle of order `k` if and only if
`0 < k`. -/
theorem univ_mem_iff (h𝒯 : IsConnectivityTangle κ k 𝒯) (huniv : κ Set.univ = 0) :
    Set.univ ∈ 𝒯 ↔ 0 < k := by
  refine ⟨fun h ↦ ?_, h𝒯.univ_mem_of_pos huniv⟩
  have hlt := h𝒯.lt_order h
  rwa [huniv] at hlt

/-- If `κ Set.univ = 0` and a `κ`-tangle of strictly positive order exists, then the ground set
`U` has at least two distinct elements. -/
theorem nontrivial_of_pos (h𝒯 : IsConnectivityTangle κ k 𝒯) (huniv : κ Set.univ = 0)
    (hk : 0 < k) : Nontrivial U := by
  have huniv_mem : (Set.univ : Set U) ∈ 𝒯 := h𝒯.univ_mem_of_pos huniv hk
  have hne : Nonempty U := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    rw [Set.univ_eq_empty_iff.mpr hempty] at huniv_mem
    exact h𝒯.empty_notMem huniv_mem
  obtain ⟨x⟩ := hne
  refine nontrivial_iff.mpr ?_
  by_contra hnot
  push Not at hnot
  have hsing : (Set.univ : Set U) = {x} := Set.ext fun y ↦ by simp [hnot y x]
  rw [hsing] at huniv_mem
  exact h𝒯.singleton_notMem x huniv_mem

/-- Truncating a `κ`-tangle of order `k` for a connectivity function `κ` to any order `k'` with
`0 ≤ k' ≤ k` produces a `κ`-tangle of order `k'`. -/
theorem trunc [Add K] (hκ : IsConnectivityFn κ) (h𝒯 : IsConnectivityTangle κ k 𝒯)
    {k' : K} (hk' : 0 ≤ k') (hk'k : k' ≤ k) :
    IsConnectivityTangle κ k' (connectivityTangleTrunc κ k' 𝒯) := by
  refine ⟨hk', fun S hS ↦ hS.2, fun S hS ↦ ?_, ?_, fun x hx ↦ h𝒯.singleton_notMem x hx.1⟩
  · have hSk : κ S < k := hS.trans_le hk'k
    rcases h𝒯.mem_or_compl_mem hSk with hmem | hcmem
    · exact Or.inl ⟨hmem, hS⟩
    · exact Or.inr ⟨hcmem, by rwa [hκ.symm]⟩
  · intro S₁ S₂ S₃ h₁ h₂ h₃
    exact h𝒯.inter_nonempty h₁.1 h₂.1 h₃.1

/-- Transporting a tangle along a ground-set equivalence `e : V ≃ U` yields a tangle of the same
order for the pulled-back function. -/
theorem comp_image (e : V ≃ U) (h𝒯 : IsConnectivityTangle κ k 𝒯) :
    IsConnectivityTangle (fun S : Set V ↦ κ (e '' S)) k {S : Set V | e '' S ∈ 𝒯} := by
  refine ⟨h𝒯.nonneg, fun S hS ↦ h𝒯.lt_order hS, fun S hS ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · rcases h𝒯.mem_or_compl_mem hS with h | hc
    · exact Or.inl h
    · exact Or.inr (by simpa [Set.image_compl_eq e.bijective] using hc)
  · intro S₁ S₂ S₃ h₁ h₂ h₃
    obtain ⟨u, hu⟩ := h𝒯.inter_nonempty h₁ h₂ h₃
    refine ⟨e.symm u, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · obtain ⟨a, ha, rfl⟩ := hu.1.1
      simpa using ha
    · obtain ⟨a, ha, rfl⟩ := hu.1.2
      simpa using ha
    · obtain ⟨a, ha, rfl⟩ := hu.2
      simpa using ha
  · simp only [Set.mem_ofPred_eq, Set.image_singleton] at hx
    exact h𝒯.singleton_notMem (e x) hx

end Core

end IsConnectivityTangle

namespace AreIncomparableTangles

/-- Incomparability of tangles is symmetric. -/
theorem symm {𝒯₁ 𝒯₂ : Set (Set U)} (h : AreIncomparableTangles 𝒯₁ 𝒯₂) :
    AreIncomparableTangles 𝒯₂ 𝒯₁ := by
  obtain ⟨S, h₁, h₂⟩ := h
  exact ⟨Sᶜ, h₂, by simpa using h₁⟩

end AreIncomparableTangles

/-- No tangle is incomparable with itself. -/
theorem not_areIncomparableTangles_self [Preorder K] [Zero K] {κ : Set U → K} {k : K}
    {𝒯 : Set (Set U)} (h𝒯 : IsConnectivityTangle κ k 𝒯) :
    ¬ AreIncomparableTangles 𝒯 𝒯 := by
  rintro ⟨S, h₁, h₂⟩
  exact h𝒯.compl_notMem h₁ h₂

/-- Incomparability is equivalent to the existence of a proper subset `S ⊂ Set.univ` with
`S ∈ 𝒯₁` and `Sᶜ ∈ 𝒯₂`, because `∅ ∉ 𝒯₂`. -/
theorem areIncomparableTangles_iff_exists_ssubset [Preorder K] [Zero K] {κ : Set U → K} {k₂ : K}
    {𝒯₁ 𝒯₂ : Set (Set U)} (h𝒯₂ : IsConnectivityTangle κ k₂ 𝒯₂) :
    AreIncomparableTangles 𝒯₁ 𝒯₂ ↔ ∃ S : Set U, S ⊂ Set.univ ∧ S ∈ 𝒯₁ ∧ Sᶜ ∈ 𝒯₂ := by
  constructor
  · rintro ⟨S, h₁, h₂⟩
    refine ⟨S, Set.ssubset_univ_iff.mpr ?_, h₁, h₂⟩
    rintro rfl
    rw [Set.compl_univ] at h₂
    exact h𝒯₂.empty_notMem h₂
  · rintro ⟨S, -, h₁, h₂⟩
    exact ⟨S, h₁, h₂⟩

/-- If `𝒯₁` (of order `k₁`) and `𝒯₂` (of order `k₂`) are `κ`-tangles with `k₁ ≤ k₂` that are not
incomparable, then `𝒯₁ ⊆ 𝒯₂`. -/
theorem subset_of_le_of_not_areIncomparableTangles [Preorder K] [Zero K]
    {κ : Set U → K} {k₁ k₂ : K} {𝒯₁ 𝒯₂ : Set (Set U)}
    (h𝒯₁ : IsConnectivityTangle κ k₁ 𝒯₁) (h𝒯₂ : IsConnectivityTangle κ k₂ 𝒯₂)
    (hk : k₁ ≤ k₂) (hnot : ¬ AreIncomparableTangles 𝒯₁ 𝒯₂) : 𝒯₁ ⊆ 𝒯₂ := by
  intro S hS
  have hlt : κ S < k₂ := (h𝒯₁.lt_order hS).trans_le hk
  rcases h𝒯₂.mem_or_compl_mem hlt with h | hc
  · exact h
  · exact (hnot ⟨S, hS, hc⟩).elim

/-- Any sub-tangle `𝒯₁ ⊆ 𝒯₂` of order `k₁` equals the truncation of `𝒯₂` to `k₁`. -/
theorem eq_connectivityTangleTrunc_of_subset [Preorder K] [Zero K]
    {κ : Set U → K} {k₁ k₂ : K} {𝒯₁ 𝒯₂ : Set (Set U)}
    (h𝒯₁ : IsConnectivityTangle κ k₁ 𝒯₁) (h𝒯₂ : IsConnectivityTangle κ k₂ 𝒯₂)
    (hsub : 𝒯₁ ⊆ 𝒯₂) : 𝒯₁ = connectivityTangleTrunc κ k₁ 𝒯₂ := by
  ext S
  rw [mem_connectivityTangleTrunc_iff]
  refine ⟨fun hS ↦ ⟨hsub hS, h𝒯₁.lt_order hS⟩, fun ⟨hS₂, hlt⟩ ↦ ?_⟩
  rcases h𝒯₁.mem_or_compl_mem hlt with h | hc
  · exact h
  · exact (h𝒯₂.compl_notMem hS₂ (hsub hc)).elim

/-- Dichotomy for tangles over a linear order: if two `κ`-tangles are not incomparable, then one
is contained in the other. -/
theorem subset_or_subset_of_not_areIncomparableTangles [LinearOrder K] [Zero K]
    {κ : Set U → K} {k₁ k₂ : K} {𝒯₁ 𝒯₂ : Set (Set U)}
    (h𝒯₁ : IsConnectivityTangle κ k₁ 𝒯₁) (h𝒯₂ : IsConnectivityTangle κ k₂ 𝒯₂)
    (hnot : ¬ AreIncomparableTangles 𝒯₁ 𝒯₂) : 𝒯₁ ⊆ 𝒯₂ ∨ 𝒯₂ ⊆ 𝒯₁ := by
  rcases le_total k₁ k₂ with hk | hk
  · exact Or.inl (subset_of_le_of_not_areIncomparableTangles h𝒯₁ h𝒯₂ hk hnot)
  · exact Or.inr
      (subset_of_le_of_not_areIncomparableTangles h𝒯₂ h𝒯₁ hk (fun h ↦ hnot h.symm))

/-- Two `κ`-tangles over a linear order fail to be incomparable if and only if one is a subset of
the other. -/
theorem not_areIncomparableTangles_iff_subset_or_subset [LinearOrder K] [Zero K]
    {κ : Set U → K} {k₁ k₂ : K} {𝒯₁ 𝒯₂ : Set (Set U)}
    (h𝒯₁ : IsConnectivityTangle κ k₁ 𝒯₁) (h𝒯₂ : IsConnectivityTangle κ k₂ 𝒯₂) :
    ¬ AreIncomparableTangles 𝒯₁ 𝒯₂ ↔ 𝒯₁ ⊆ 𝒯₂ ∨ 𝒯₂ ⊆ 𝒯₁ := by
  refine ⟨subset_or_subset_of_not_areIncomparableTangles h𝒯₁ h𝒯₂, fun h hinc ↦ ?_⟩
  obtain ⟨S, h₁, h₂⟩ := hinc
  rcases h with hsub | hsub
  · exact h𝒯₂.compl_notMem (hsub h₁) h₂
  · exact h𝒯₁.compl_notMem h₁ (hsub h₂)

end Tangle

/-! ### 3. Positive, boundary, negative, and incomparability witnesses -/

section Witnesses

/-- The trivial `{∅, Set.univ}`-indicator connectivity function assigning `0` to `∅` and
`Set.univ`, and `1` to every proper nonempty subset. -/
noncomputable def discreteConnFn (U : Type*) : Set U → ℝ := fun S ↦ by
  classical exact if S = ∅ ∨ S = Set.univ then 0 else 1

/-- Definitional expansion of `PaperLib.discreteConnFn`. -/
theorem discreteConnFn_def (U : Type*) (S : Set U) [Decidable (S = ∅ ∨ S = Set.univ)] :
    discreteConnFn U S = if S = ∅ ∨ S = Set.univ then 0 else 1 := by
  classical
  dsimp only [discreteConnFn]
  split_ifs <;> simp

/-- `PaperLib.discreteConnFn U` is a connectivity function on any ground type `U`. -/
theorem isConnectivityFn_discreteConnFn (U : Type*) : IsConnectivityFn (discreteConnFn U) := by
  classical
  refine ⟨fun S ↦ ?_, ?_, ?_, ?_⟩
  · simp [discreteConnFn_def, Set.compl_empty_iff, Set.compl_univ_iff, or_comm]
  · simp [discreteConnFn_def]
  · simp [discreteConnFn_def]
  · rw [isSubmodular_def]
    intro S T
    simp only [discreteConnFn_def]
    by_cases hS : S = ∅ ∨ S = Set.univ
    · rcases hS with rfl | rfl <;> simp
    · by_cases hT : T = ∅ ∨ T = Set.univ
      · rcases hT with rfl | rfl <;> simp
      · split_ifs <;> norm_num

/-- On any nontrivial ground type `U`, `{Set.univ}` is a tangle of order `1` for
`PaperLib.discreteConnFn U`. -/
theorem isConnectivityTangle_singleton_univ_discreteConnFn (U : Type*) [Nontrivial U] :
    IsConnectivityTangle (discreteConnFn U) 1 {Set.univ} := by
  classical
  refine ⟨by norm_num, fun S hS ↦ ?_, fun S hS ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · rw [Set.mem_singleton_iff.mp hS, discreteConnFn_def]
    simp
  · rw [discreteConnFn_def] at hS
    split_ifs at hS with h
    · rcases h with rfl | rfl
      · exact Or.inr (by simp)
      · exact Or.inl (by simp)
    · norm_num at hS
  · intro S₁ S₂ S₃ h₁ h₂ h₃
    rw [Set.mem_singleton_iff] at h₁ h₂ h₃
    subst h₁ h₂ h₃
    simp
  · rw [Set.mem_singleton_iff] at hx
    obtain ⟨y, hy⟩ := exists_ne x
    have hy_mem : y ∈ ({x} : Set U) := hx ▸ Set.mem_univ y
    exact hy (Set.mem_singleton_iff.mp hy_mem)

/-- The indicator connectivity function of a single pair `(a, b)`: `1` when `S` separates `a` and
`b`, and `0` otherwise. -/
noncomputable def pairIndicatorConn {U : Type*} (a b : U) : Set U → ℝ := fun S ↦ by
  classical exact if (a ∈ S ↔ b ∈ S) then 0 else 1

/-- Definitional expansion of `PaperLib.pairIndicatorConn`. -/
theorem pairIndicatorConn_def {U : Type*} (a b : U) (S : Set U) [Decidable (a ∈ S ↔ b ∈ S)] :
    pairIndicatorConn a b S = if (a ∈ S ↔ b ∈ S) then 0 else 1 := by
  classical
  dsimp only [pairIndicatorConn]
  split_ifs <;> simp

/-- `PaperLib.pairIndicatorConn a b` is a connectivity function on any ground type `U`. -/
theorem isConnectivityFn_pairIndicatorConn {U : Type*} (a b : U) :
    IsConnectivityFn (pairIndicatorConn a b) := by
  classical
  refine ⟨fun S ↦ ?_, ?_, ?_, ?_⟩
  · simp only [pairIndicatorConn_def, Set.mem_compl_iff]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb]
  · simp [pairIndicatorConn_def]
  · simp [pairIndicatorConn_def]
  · rw [isSubmodular_def]
    intro S T
    simp only [pairIndicatorConn_def]
    by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S <;>
      by_cases haT : a ∈ T <;> by_cases hbT : b ∈ T <;>
      simp [haS, hbS, haT, hbT]

/-- A concrete connectivity function on `Fin 4` equal to the sum of two disjoint pair cuts
`{0, 1}` and `{2, 3}`. -/
noncomputable def twoEdgeConnFinFour : Set (Fin 4) → ℝ :=
  fun S ↦ pairIndicatorConn 0 1 S + pairIndicatorConn 2 3 S

/-- `PaperLib.twoEdgeConnFinFour` is a connectivity function on `Fin 4`. -/
theorem isConnectivityFn_twoEdgeConnFinFour : IsConnectivityFn twoEdgeConnFinFour :=
  (isConnectivityFn_pairIndicatorConn (0 : Fin 4) 1).add
    (isConnectivityFn_pairIndicatorConn (2 : Fin 4) 3)

/-- The tangle `{Set.univ, {0, 1}}` on `Fin 4` of order `1` for `twoEdgeConnFinFour`. -/
def tangleLeftFinFour : Set (Set (Fin 4)) := {Set.univ, {0, 1}}

/-- The tangle `{Set.univ, {2, 3}}` on `Fin 4` of order `1` for `twoEdgeConnFinFour`. -/
def tangleRightFinFour : Set (Set (Fin 4)) := {Set.univ, {2, 3}}

private theorem twoEdgeConnFinFour_lt_one_iff (S : Set (Fin 4)) :
    twoEdgeConnFinFour S < 1 ↔
      S = ∅ ∨ S = Set.univ ∨ S = {0, 1} ∨ S = {2, 3} := by
  classical
  simp only [twoEdgeConnFinFour, pairIndicatorConn_def]
  constructor
  · intro hlt
    have h01 : (0 : Fin 4) ∈ S ↔ (1 : Fin 4) ∈ S := by
      by_contra h
      simp only [h, ↓reduceIte] at hlt
      split_ifs at hlt <;> norm_num at hlt
    have h23 : (2 : Fin 4) ∈ S ↔ (3 : Fin 4) ∈ S := by
      by_contra h
      simp only [h, ↓reduceIte] at hlt
      split_ifs at hlt <;> norm_num at hlt
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h2 : (2 : Fin 4) ∈ S
    · right; left; ext x; fin_cases x <;> simp [h0, h01.mp h0, h2, h23.mp h2]
    · right; right; left; ext x; fin_cases x <;> simp [h0, h01.mp h0, h2, mt h23.mpr h2]
    · right; right; right; ext x; fin_cases x <;> simp [h0, mt h01.mpr h0, h2, h23.mp h2]
    · left; ext x; fin_cases x <;> simp [h0, mt h01.mpr h0, h2, mt h23.mpr h2]
  · rintro (rfl | rfl | rfl | rfl)
    · simp
    · simp
    · split_ifs <;> norm_num at *
    · split_ifs <;> norm_num at *

private lemma mem_tangleLeftFinFour_iff {S : Set (Fin 4)} :
    S ∈ tangleLeftFinFour ↔ S = Set.univ ∨ S = {0, 1} := Iff.rfl

private lemma mem_tangleRightFinFour_iff {S : Set (Fin 4)} :
    S ∈ tangleRightFinFour ↔ S = Set.univ ∨ S = {2, 3} := Iff.rfl

/-- `PaperLib.tangleLeftFinFour` is a `twoEdgeConnFinFour`-tangle of order `1`. -/
theorem isConnectivityTangle_tangleLeftFinFour :
    IsConnectivityTangle twoEdgeConnFinFour 1 tangleLeftFinFour := by
  refine ⟨by norm_num, fun S hS ↦ ?_, fun S hS ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · rw [twoEdgeConnFinFour_lt_one_iff]
    rcases mem_tangleLeftFinFour_iff.mp hS with rfl | rfl <;> simp
  · rw [twoEdgeConnFinFour_lt_one_iff] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact Or.inr (by simp [mem_tangleLeftFinFour_iff])
    · exact Or.inl (by simp [mem_tangleLeftFinFour_iff])
    · exact Or.inl (by simp [mem_tangleLeftFinFour_iff])
    · refine Or.inr (mem_tangleLeftFinFour_iff.mpr (Or.inr ?_))
      ext x
      fin_cases x <;> simp
  · intro S₁ S₂ S₃ h₁ h₂ h₃
    refine ⟨0, ?_⟩
    have hmem : ∀ S ∈ tangleLeftFinFour, (0 : Fin 4) ∈ S := by
      rintro S (rfl | rfl) <;> simp
    exact ⟨⟨hmem S₁ h₁, hmem S₂ h₂⟩, hmem S₃ h₃⟩
  · rcases mem_tangleLeftFinFour_iff.mp hx with h | h
    · have h0 : (0 : Fin 4) ∈ ({x} : Set (Fin 4)) := h ▸ Set.mem_univ 0
      have h1 : (1 : Fin 4) ∈ ({x} : Set (Fin 4)) := h ▸ Set.mem_univ 1
      simp only [Set.mem_singleton_iff] at h0 h1
      exact absurd (h0.trans h1.symm) (by decide)
    · have h0 : (0 : Fin 4) ∈ ({x} : Set (Fin 4)) := h ▸ by simp
      have h1 : (1 : Fin 4) ∈ ({x} : Set (Fin 4)) := h ▸ by simp
      simp only [Set.mem_singleton_iff] at h0 h1
      exact absurd (h0.trans h1.symm) (by decide)

/-- `PaperLib.tangleRightFinFour` is a `twoEdgeConnFinFour`-tangle of order `1`. -/
theorem isConnectivityTangle_tangleRightFinFour :
    IsConnectivityTangle twoEdgeConnFinFour 1 tangleRightFinFour := by
  refine ⟨by norm_num, fun S hS ↦ ?_, fun S hS ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · rw [twoEdgeConnFinFour_lt_one_iff]
    rcases mem_tangleRightFinFour_iff.mp hS with rfl | rfl <;> simp
  · rw [twoEdgeConnFinFour_lt_one_iff] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact Or.inr (by simp [mem_tangleRightFinFour_iff])
    · exact Or.inl (by simp [mem_tangleRightFinFour_iff])
    · refine Or.inr (mem_tangleRightFinFour_iff.mpr (Or.inr ?_))
      ext x
      fin_cases x <;> simp
    · exact Or.inl (by simp [mem_tangleRightFinFour_iff])
  · intro S₁ S₂ S₃ h₁ h₂ h₃
    refine ⟨2, ?_⟩
    have hmem : ∀ S ∈ tangleRightFinFour, (2 : Fin 4) ∈ S := by
      rintro S (rfl | rfl) <;> simp
    exact ⟨⟨hmem S₁ h₁, hmem S₂ h₂⟩, hmem S₃ h₃⟩
  · rcases mem_tangleRightFinFour_iff.mp hx with h | h
    · have h2 : (2 : Fin 4) ∈ ({x} : Set (Fin 4)) := h ▸ Set.mem_univ 2
      have h3 : (3 : Fin 4) ∈ ({x} : Set (Fin 4)) := h ▸ Set.mem_univ 3
      simp only [Set.mem_singleton_iff] at h2 h3
      exact absurd (h2.trans h3.symm) (by decide)
    · have h2 : (2 : Fin 4) ∈ ({x} : Set (Fin 4)) := h ▸ by simp
      have h3 : (3 : Fin 4) ∈ ({x} : Set (Fin 4)) := h ▸ by simp
      simp only [Set.mem_singleton_iff] at h2 h3
      exact absurd (h2.trans h3.symm) (by decide)

/-- `tangleLeftFinFour` and `tangleRightFinFour` are incomparable `twoEdgeConnFinFour`-tangles
of order `1`. -/
theorem areIncomparableTangles_tangleLeftFinFour_right :
    AreIncomparableTangles tangleLeftFinFour tangleRightFinFour := by
  refine ⟨{0, 1}, mem_tangleLeftFinFour_iff.mpr (Or.inr rfl), ?_⟩
  refine mem_tangleRightFinFour_iff.mpr (Or.inr ?_)
  ext x
  fin_cases x <;> simp

/-- Boundary witness: for any connectivity function taking nonnegative values, the empty family
is a tangle of order `0` even on `Unit`. -/
theorem isConnectivityTangle_empty_zero {U K : Type*} [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] {κ : Set U → K} (hκ : IsConnectivityFn κ) :
    IsConnectivityTangle κ 0 ∅ :=
  ⟨le_rfl, fun _ h ↦ h.elim, fun S hS ↦ absurd (hκ.nonneg S) hS.not_ge,
    fun _ _ _ h ↦ h.elim, fun _ h ↦ h⟩

/-- Negative witness: on `Fin 3`, the identically zero connectivity function admits no tangle of
order `1`. -/
theorem not_exists_isConnectivityTangle_zero_fin_three :
    ¬ ∃ 𝒯 : Set (Set (Fin 3)), IsConnectivityTangle (fun _ : Set (Fin 3) ↦ (0 : ℝ)) 1 𝒯 := by
  rintro ⟨𝒯, h𝒯⟩
  have h12 : ({0}ᶜ : Set (Fin 3)) ∈ 𝒯 :=
    (h𝒯.mem_or_compl_mem (S := {0}) (by norm_num)).resolve_left (h𝒯.singleton_notMem 0)
  have h02 : ({1}ᶜ : Set (Fin 3)) ∈ 𝒯 :=
    (h𝒯.mem_or_compl_mem (S := {1}) (by norm_num)).resolve_left (h𝒯.singleton_notMem 1)
  have h01 : ({2}ᶜ : Set (Fin 3)) ∈ 𝒯 :=
    (h𝒯.mem_or_compl_mem (S := {2}) (by norm_num)).resolve_left (h𝒯.singleton_notMem 2)
  obtain ⟨x, hx⟩ := h𝒯.inter_nonempty h12 h02 h01
  fin_cases x <;> simp at hx

end Witnesses

end PaperLib
