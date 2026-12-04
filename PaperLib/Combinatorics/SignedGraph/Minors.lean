/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.ConnectedMatching.Basic
public import PaperLib.Combinatorics.GraphMinor.OddHadwiger
public import PaperLib.Combinatorics.SignedGraph.Simple

import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Signed Graph Minors, Odd Clique Minors, and the Odd Hadwiger Number

This module develops signed graph minors for the canonical simple signed graph carrier
`SimpleGraph.SignedGraph V` (`PaperLib.Combinatorics.SignedGraph.Simple`), establishes their
preorder calculus, switching invariance, and isomorphism invariance, proves the exact equivalence
between `SimpleGraph.IsOddMinor H G` and signed minor containment `H.toAllNeg.IsMinor G.toAllNeg`,
and develops the odd Hadwiger number `SimpleGraph.oddHadwigerNumber` alongside
`SimpleGraph.OddHadwigerConjecture` and `PaperLib.SimpleGraph.hadwigerNumber`:

1. **Positive spanning subgraph and subset switching** (`SimpleGraph.SignedGraph.posGraph`,
   `SimpleGraph.SignedGraph.switchSet`, `SimpleGraph.SignedGraph.switchBy_eq_switchSet`,
   `SimpleGraph.SignedGraph.posGraph_switchSet_toAllNeg`):
   `S.posGraph` retains edges of sign `1` in `S.ground`; `S.switchSet U` switches `S` by the
   indicator potential `-1` on `U` and `1` outside `U`, identifying
   `(G.toAllNeg.switchSet U).posGraph` with `G.between U Uᶜ` (and `G.cutSubgraph c` for
   `U = {v | c v = true}`).
2. **Signed graph minors** (`SimpleGraph.SignedGraph.IsDirectMinorModel`,
   `SimpleGraph.SignedGraph.IsMinor`, `SimpleGraph.SignedGraph.IsMinor.refl`,
   `SimpleGraph.SignedGraph.IsMinor.trans`,
   `SimpleGraph.SignedGraph.IsSwitchingEquiv.isMinor_congr`,
   `SimpleGraph.SignedGraph.SignedIso.isMinor_congr`,
   `SimpleGraph.SignedGraph.IsSwitchingIso.isMinor_congr`,
   `SimpleGraph.SignedGraph.IsMinor.isMinor_ground`):
   a signed graph `H` is a signed minor of `G` when a potential switching of `G` admits a direct
   signed minor model of `H` (Bags nonempty, pairwise disjoint, connected in `posGraph`, with
   matching-sign inter-bag edges).
3. **Odd minors and the odd Hadwiger number** (`SimpleGraph.isMinor_iff_isMinor_toAllPos`,
   `SimpleGraph.isOddMinorModel_iff_isDirectMinorModel_toAllNeg`,
   `SimpleGraph.isOddMinor_iff_isMinor_toAllNeg`,
   `SimpleGraph.hasOddCliqueMinor_iff_isMinor_toAllNeg`,
   `SimpleGraph.oddHadwigerNumber`, `SimpleGraph.oddHadwigerNumber_le_hadwigerNumber`,
   `SimpleGraph.oddHadwigerConjecture_iff_le_oddHadwigerNumber`,
   `SimpleGraph.IsBipartite.oddHadwigerNumber_le_two_and_chromaticNumber_le`,
   `SimpleGraph.oddHadwigerNumber_lt_hadwigerNumber_cycleGraph_four`):
   connects `SimpleGraph.IsOddMinor` and `SimpleGraph.HasOddCliqueMinor` with signed minors of
   `toAllNeg`, defines `SimpleGraph.oddHadwigerNumber` parallel to
   `PaperLib.SimpleGraph.hadwigerNumber`, establishes `χ(G) ≤ h_o(G) ≤ h(G)` on bipartite graphs,
   and separates `h_o(C_4) = 2 < 3 = h(C_4)`.

## Main declarations

* `SimpleGraph.SignedGraph.posGraph`, `SimpleGraph.SignedGraph.switchSet`,
  `SimpleGraph.SignedGraph.switchBy_eq_switchSet`,
  `SimpleGraph.SignedGraph.isSwitchingEquiv_switchSet`.
* `SimpleGraph.SignedGraph.IsDirectMinorModel`, `SimpleGraph.SignedGraph.IsMinor`,
  `SimpleGraph.SignedGraph.isMinor_iff_exists_switchSet`,
  `SimpleGraph.SignedGraph.isMinor_iff_exists_isSwitchingEquiv`,
  `SimpleGraph.SignedGraph.IsMinor.refl`, `SimpleGraph.SignedGraph.IsMinor.trans`,
  `SimpleGraph.SignedGraph.IsSwitchingEquiv.isMinor_congr`,
  `SimpleGraph.SignedGraph.SignedIso.toAllNeg`,
  `SimpleGraph.SignedGraph.SignedIso.isMinor_congr`,
  `SimpleGraph.SignedGraph.IsSwitchingIso.isMinor_congr`,
  `SimpleGraph.SignedGraph.IsMinor.isMinor_ground`.
* `SimpleGraph.isMinor_iff_isMinor_toAllPos`,
  `SimpleGraph.isOddMinorModel_iff_isDirectMinorModel_toAllNeg`,
  `SimpleGraph.isOddMinor_iff_isMinor_toAllNeg`,
  `SimpleGraph.hasOddCliqueMinor_iff_isMinor_toAllNeg`,
  `SimpleGraph.hasOddCliqueMinor_iff_exists_switchSet`.
* `SimpleGraph.oddHadwigerNumber`, `SimpleGraph.le_oddHadwigerNumber_iff`,
  `SimpleGraph.oddHadwigerNumber_le_hadwigerNumber`,
  `SimpleGraph.chromaticNumber_toNat_le_oddHadwigerNumber_iff`,
  `SimpleGraph.oddHadwigerConjecture_iff_le_oddHadwigerNumber`,
  `SimpleGraph.oddHadwigerConjecture_iff_minorFree`,
  `SimpleGraph.IsBipartite.oddHadwigerNumber_le_two_and_chromaticNumber_le`,
  `SimpleGraph.oddHadwigerNumber_bot_of_isEmpty`,
  `SimpleGraph.oddHadwigerNumber_bot_of_nonempty`,
  `SimpleGraph.oddHadwigerNumber_top`,
  `SimpleGraph.oddHadwigerNumber_lt_hadwigerNumber_cycleGraph_four`.
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph (hadwigerNumber)

namespace SignedGraph

/-! ### 1. Positive Spanning Subgraph and Subset Switching -/

section PosAndSwitchSet

variable {V : Type*}

/-- The positive spanning subgraph of a signed simple graph `S`, consisting of all edges of
`S.ground` whose sign is `1`. -/
@[expose]
def posGraph (S : SignedGraph V) : SimpleGraph V where
  Adj u v := ∃ h : S.ground.Adj u v, S.edgeSign h = 1
  symm := ⟨fun _ _ ⟨h, hs⟩ ↦ ⟨h.symm, (S.edgeSign_symm h).trans hs⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h.ne rfl⟩

theorem posGraph_def (S : SignedGraph V) :
    S.posGraph =
      { Adj := fun u v ↦ ∃ h : S.ground.Adj u v, S.edgeSign h = 1
        symm := ⟨fun _ _ ⟨h, hs⟩ ↦ ⟨h.symm, (S.edgeSign_symm h).trans hs⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ h.ne rfl⟩ } := rfl

@[simp, grind =]
theorem posGraph_adj (S : SignedGraph V) {u v : V} :
    S.posGraph.Adj u v ↔ ∃ h : S.ground.Adj u v, S.edgeSign h = 1 := Iff.rfl

/-- The positive spanning subgraph `S.posGraph` is a spanning subgraph of `S.ground`. -/
theorem posGraph_le (S : SignedGraph V) : S.posGraph ≤ S.ground := fun _ _ ⟨h, _⟩ ↦ h

@[simp]
theorem posGraph_toAllPos (G : SimpleGraph V) : G.toAllPos.posGraph = G := by
  ext u v; simp

@[simp]
theorem posGraph_toAllNeg (G : SimpleGraph V) : G.toAllNeg.posGraph = ⊥ := by
  ext u v; simp

/-- Switch a signed simple graph `S` on a vertex subset `U : Set V`, using the vertex potential
`-1` on `U` and `1` outside `U`. -/
@[expose]
noncomputable def switchSet (S : SignedGraph V) (U : Set V) : SignedGraph V :=
  S.switchBy fun v ↦ by classical exact if v ∈ U then -1 else 1

theorem switchSet_def (S : SignedGraph V) (U : Set V) :
    S.switchSet U = S.switchBy fun v ↦ by classical exact if v ∈ U then -1 else 1 := rfl

@[simp]
theorem ground_switchSet (S : SignedGraph V) (U : Set V) : (S.switchSet U).ground = S.ground :=
  rfl

private theorem edgeSign_switchSet_aux (S : SignedGraph V) (U : Set V) {u v : V}
    (h : S.ground.Adj u v) :
    (S.switchSet U).edgeSign h =
      (by classical exact if u ∈ U then (-1 : ℤˣ) else 1) * S.edgeSign h *
        (by classical exact if v ∈ U then (-1 : ℤˣ) else 1) :=
  S.edgeSign_switchBy _ h

/-- Switching on `U` preserves edge signs when both endpoints belong to `U`. -/
theorem edgeSign_switchSet_of_mem_mem (S : SignedGraph V) {U : Set V} {u v : V}
    (hu : u ∈ U) (hv : v ∈ U) (h : S.ground.Adj u v) :
    (S.switchSet U).edgeSign h = S.edgeSign h := by
  classical rw [edgeSign_switchSet_aux]; simp [hu, hv]

/-- Switching on `U` preserves edge signs when neither endpoint belongs to `U`. -/
theorem edgeSign_switchSet_of_notMem_notMem (S : SignedGraph V) {U : Set V} {u v : V}
    (hu : u ∉ U) (hv : v ∉ U) (h : S.ground.Adj u v) :
    (S.switchSet U).edgeSign h = S.edgeSign h := by
  classical rw [edgeSign_switchSet_aux]; simp [hu, hv]

/-- Switching on `U` negates edge signs on edges crossing between `U` and `Uᶜ`. -/
theorem edgeSign_switchSet_of_mem_notMem (S : SignedGraph V) {U : Set V} {u v : V}
    (hu : u ∈ U) (hv : v ∉ U) (h : S.ground.Adj u v) :
    (S.switchSet U).edgeSign h = -S.edgeSign h := by
  classical rw [edgeSign_switchSet_aux]; simp [hu, hv]

/-- Switching on `U` negates edge signs on edges crossing from `Uᶜ` to `U`. -/
theorem edgeSign_switchSet_of_notMem_mem (S : SignedGraph V) {U : Set V} {u v : V}
    (hu : u ∉ U) (hv : v ∈ U) (h : S.ground.Adj u v) :
    (S.switchSet U).edgeSign h = -S.edgeSign h := by
  classical rw [edgeSign_switchSet_aux]; simp [hu, hv]

/-- Switching on `U` preserves the edge sign of `u ~ v` whenever `u ∈ U ↔ v ∈ U`. -/
theorem edgeSign_switchSet_of_iff (S : SignedGraph V) {U : Set V} {u v : V}
    (huv : u ∈ U ↔ v ∈ U) (h : S.ground.Adj u v) :
    (S.switchSet U).edgeSign h = S.edgeSign h := by
  classical rw [edgeSign_switchSet_aux]
  by_cases hu : u ∈ U
  · simp [hu, huv.mp hu]
  · simp [hu, mt huv.mpr hu]

/-- Switching on `U` negates the edge sign of `u ~ v` whenever `u` and `v` lie on opposite sides
of `U`. -/
theorem edgeSign_switchSet_of_not_iff (S : SignedGraph V) {U : Set V} {u v : V}
    (huv : ¬ (u ∈ U ↔ v ∈ U)) (h : S.ground.Adj u v) :
    (S.switchSet U).edgeSign h = -S.edgeSign h := by
  classical rw [edgeSign_switchSet_aux]
  by_cases hu : u ∈ U
  · have hv : v ∉ U := fun hv ↦ huv ⟨fun _ ↦ hv, fun _ ↦ hu⟩
    simp [hu, hv]
  · have hv : v ∈ U :=
      Classical.byContradiction fun hv ↦ huv ⟨fun h' ↦ absurd h' hu, fun h' ↦ absurd h' hv⟩
    simp [hu, hv]

/-- Every potential switching `S.switchBy η` coincides with subset switching on `{v | η v = -1}`. -/
theorem switchBy_eq_switchSet (S : SignedGraph V) (η : V → ℤˣ) :
    S.switchBy η = S.switchSet {v : V | η v = -1} := by
  refine ext_edgeSign rfl fun u v h₁ h₂ ↦ ?_
  have h₀ : S.ground.Adj u v := h₁
  have hne : ∀ {a : ℤˣ}, a ≠ -1 → a = 1 := fun {a} ha ↦ (Int.units_eq_one_or a).resolve_right ha
  have lhs_eq : (S.switchBy η).edgeSign h₁ = η u * S.edgeSign h₀ * η v :=
    S.edgeSign_switchBy η h₀
  change _ = (S.switchSet {v : V | η v = -1}).edgeSign h₀
  by_cases hu : η u = -1 <;> by_cases hv : η v = -1
  · rw [lhs_eq, hu, hv, edgeSign_switchSet_of_mem_mem S hu hv h₀]; simp
  · rw [lhs_eq, hu, hne hv, edgeSign_switchSet_of_mem_notMem S hu hv h₀]; simp
  · rw [lhs_eq, hne hu, hv, edgeSign_switchSet_of_notMem_mem S hu hv h₀]; simp
  · rw [lhs_eq, hne hu, hne hv, edgeSign_switchSet_of_notMem_notMem S hu hv h₀]; simp

/-- On a finite vertex type, `S.switchSet U` is switching-equivalent to `S`. -/
theorem isSwitchingEquiv_switchSet [Finite V] (S : SignedGraph V) (U : Set V) :
    S.IsSwitchingEquiv (S.switchSet U) :=
  S.isSwitchingEquiv_of_switchBy _

/-- In `(G.toAllNeg.switchSet U).posGraph`, vertices `u` and `v` are adjacent if and only if they
are adjacent in `G` and lie on opposite sides of `U`. -/
theorem posGraph_switchSet_toAllNeg (G : SimpleGraph V) (U : Set V) :
    (G.toAllNeg.switchSet U).posGraph = G.between U Uᶜ := by
  ext u v
  simp only [posGraph_adj, ground_switchSet, ground_toAllNeg, between_adj, Set.mem_compl_iff]
  constructor
  · rintro ⟨h, hsign⟩
    have h' : G.toAllNeg.ground.Adj u v := h
    have hsign' : (G.toAllNeg.switchSet U).edgeSign h' = 1 := hsign
    refine ⟨h, ?_⟩
    by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
    · rw [edgeSign_switchSet_of_mem_mem G.toAllNeg hu hv h',
        show G.toAllNeg.edgeSign h' = -1 from edgeSign_toAllNeg G h] at hsign'
      exact absurd (congrArg Units.val hsign') (by decide)
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · rw [edgeSign_switchSet_of_notMem_notMem G.toAllNeg hu hv h',
        show G.toAllNeg.edgeSign h' = -1 from edgeSign_toAllNeg G h] at hsign'
      exact absurd (congrArg Units.val hsign') (by decide)
  · rintro ⟨h, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · refine ⟨h, ?_⟩
      change (G.toAllNeg.switchSet U).edgeSign (show G.toAllNeg.ground.Adj u v from h) = 1
      rw [edgeSign_switchSet_of_mem_notMem G.toAllNeg hu hv _, edgeSign_toAllNeg G h, neg_neg]
    · refine ⟨h, ?_⟩
      change (G.toAllNeg.switchSet U).edgeSign (show G.toAllNeg.ground.Adj u v from h) = 1
      rw [edgeSign_switchSet_of_notMem_mem G.toAllNeg hu hv _, edgeSign_toAllNeg G h, neg_neg]

end PosAndSwitchSet

/-! ### 2. Direct Signed Minor Models and Signed Graph Minors -/

section Minors

variable {Z W W' V V' : Type*}

/-- A family of vertex subsets `B : W → Set V` is a *direct signed minor model* of `H` in `G` if
each bag `B x` is nonempty and induces a connected subgraph of `G.posGraph`, distinct vertices
have disjoint bags, and every edge `hH : H.ground.Adj x y` is witnessed by an edge
`hG : G.ground.Adj u v` (`u ∈ B x`, `v ∈ B y`) with `G.edgeSign hG = H.edgeSign hH`. -/
@[expose]
def IsDirectMinorModel (H : SignedGraph W) (G : SignedGraph V) (B : W → Set V) : Prop :=
  (∀ x, (B x).Nonempty) ∧ (∀ x, (G.posGraph.induce (B x)).Connected) ∧
    Pairwise (fun x y ↦ Disjoint (B x) (B y)) ∧
    ∀ ⦃x y : W⦄ (hH : H.ground.Adj x y),
      ∃ u ∈ B x, ∃ v ∈ B y, ∃ hG : G.ground.Adj u v, G.edgeSign hG = H.edgeSign hH

theorem isDirectMinorModel_def (H : SignedGraph W) (G : SignedGraph V) (B : W → Set V) :
    H.IsDirectMinorModel G B = ((∀ x, (B x).Nonempty) ∧
      (∀ x, (G.posGraph.induce (B x)).Connected) ∧ Pairwise (fun x y ↦ Disjoint (B x) (B y)) ∧
      ∀ ⦃x y : W⦄ (hH : H.ground.Adj x y),
        ∃ u ∈ B x, ∃ v ∈ B y, ∃ hG : G.ground.Adj u v, G.edgeSign hG = H.edgeSign hH) := rfl

@[grind =]
theorem isDirectMinorModel_iff (H : SignedGraph W) (G : SignedGraph V) (B : W → Set V) :
    H.IsDirectMinorModel G B ↔ (∀ x, (B x).Nonempty) ∧
      (∀ x, (G.posGraph.induce (B x)).Connected) ∧ Pairwise (fun x y ↦ Disjoint (B x) (B y)) ∧
      ∀ ⦃x y : W⦄ (hH : H.ground.Adj x y),
        ∃ u ∈ B x, ∃ v ∈ B y, ∃ hG : G.ground.Adj u v, G.edgeSign hG = H.edgeSign hH := Iff.rfl

/-- Every bag in a direct signed minor model is nonempty. -/
theorem IsDirectMinorModel.nonempty {H : SignedGraph W} {G : SignedGraph V} {B : W → Set V}
    (h : H.IsDirectMinorModel G B) (x : W) : (B x).Nonempty := h.1 x

/-- Every bag in a direct signed minor model induces a connected subgraph of `G.posGraph`. -/
theorem IsDirectMinorModel.connected_posGraph {H : SignedGraph W} {G : SignedGraph V}
    {B : W → Set V} (h : H.IsDirectMinorModel G B) (x : W) :
    (G.posGraph.induce (B x)).Connected := h.2.1 x

/-- Distinct pattern vertices have disjoint bags in a direct signed minor model. -/
theorem IsDirectMinorModel.disjoint {H : SignedGraph W} {G : SignedGraph V} {B : W → Set V}
    (h : H.IsDirectMinorModel G B) {x y : W} (hne : x ≠ y) : Disjoint (B x) (B y) :=
  h.2.2.1 hne

/-- Every edge of `H.ground` is witnessed between the corresponding bags by an edge of `G.ground`
of matching `edgeSign`. -/
theorem IsDirectMinorModel.exists_adj_and_edgeSign_eq {H : SignedGraph W} {G : SignedGraph V}
    {B : W → Set V} (h : H.IsDirectMinorModel G B) {x y : W} (hH : H.ground.Adj x y) :
    ∃ u ∈ B x, ∃ v ∈ B y, ∃ hG : G.ground.Adj u v, G.edgeSign hG = H.edgeSign hH :=
  h.2.2.2 hH

/-- A signed simple graph `H` is a *signed minor* of `G` if there exist a vertex potential
`η : V → ℤˣ` and a direct signed minor model of `H` in `G.switchBy η`. On finite graphs this
coincides with switching equivalence `IsSwitchingEquiv` via finite vertex resignings. -/
@[expose]
def IsMinor (H : SignedGraph W) (G : SignedGraph V) : Prop :=
  ∃ (η : V → ℤˣ) (B : W → Set V), H.IsDirectMinorModel (G.switchBy η) B

theorem isMinor_def (H : SignedGraph W) (G : SignedGraph V) :
    H.IsMinor G = ∃ (η : V → ℤˣ) (B : W → Set V), H.IsDirectMinorModel (G.switchBy η) B := rfl

@[simp, grind =]
theorem isMinor_iff (H : SignedGraph W) (G : SignedGraph V) :
    H.IsMinor G ↔ ∃ (η : V → ℤˣ) (B : W → Set V), H.IsDirectMinorModel (G.switchBy η) B :=
  Iff.rfl

/-- Subset-switching characterization of signed minors: `H.IsMinor G` holds if and only if there
exist a switching subset `U : Set V` and a direct signed minor model of `H` in `G.switchSet U`. -/
theorem isMinor_iff_exists_switchSet (H : SignedGraph W) (G : SignedGraph V) :
    H.IsMinor G ↔ ∃ (U : Set V) (B : W → Set V), H.IsDirectMinorModel (G.switchSet U) B := by
  refine ⟨fun ⟨η, B, hB⟩ ↦ ⟨{v | η v = -1}, B, G.switchBy_eq_switchSet η ▸ hB⟩,
    fun ⟨U, B, hB⟩ ↦ ⟨_, B, hB⟩⟩

/-- On a finite host vertex type `V`, `H.IsMinor G` holds if and only if there exist `G'`
switching-equivalent to `G` and a direct signed minor model of `H` in `G'`. -/
theorem isMinor_iff_exists_isSwitchingEquiv [Finite V] (H : SignedGraph W) (G : SignedGraph V) :
    H.IsMinor G ↔
      ∃ G' : SignedGraph V, G.IsSwitchingEquiv G' ∧ ∃ B : W → Set V, H.IsDirectMinorModel G' B :=
  ⟨fun ⟨η, B, hB⟩ ↦ ⟨G.switchBy η, G.isSwitchingEquiv_of_switchBy η, B, hB⟩,
   fun ⟨_, hsw, B, hB⟩ ↦ let ⟨η, heq⟩ := hsw.exists_switchBy; ⟨η, B, heq ▸ hB⟩⟩

end Minors

section Calculus

variable {Z W W' V V' : Type*}

/-- An injective vertex map preserving ground adjacency and edge signs induces a direct signed
minor model via singleton bags. -/
theorem IsDirectMinorModel.of_injective {H : SignedGraph W} {G : SignedGraph V} {f : W → V}
    (hf : Function.Injective f) (hadj : ∀ ⦃x y : W⦄, H.ground.Adj x y → G.ground.Adj (f x) (f y))
    (hsign : ∀ ⦃x y : W⦄ (hH : H.ground.Adj x y), G.edgeSign (hadj hH) = H.edgeSign hH) :
    H.IsDirectMinorModel G (fun x ↦ {f x}) :=
  ⟨fun x ↦ Set.singleton_nonempty (f x),
   fun x ↦ { preconnected := SimpleGraph.Preconnected.of_subsingleton
             nonempty := ⟨⟨f x, Set.mem_singleton (f x)⟩⟩ },
   fun _ _ hne ↦ Set.disjoint_singleton.mpr (hf.ne hne),
   fun _ _ hH ↦ ⟨f _, Set.mem_singleton _, f _, Set.mem_singleton _, hadj hH, hsign hH⟩⟩

/-- Reflexivity of signed minors: every signed simple graph is a signed minor of itself. -/
@[refl]
theorem IsMinor.refl (G : SignedGraph V) : G.IsMinor G :=
  ⟨1, fun v ↦ {v}, G.switchBy_one.symm ▸
    IsDirectMinorModel.of_injective Function.injective_id (fun _ _ h ↦ h) (fun _ _ _ ↦ rfl)⟩

/-- Switching the pattern signed graph on `S : Set W` lifts along `B` to switching the host on
`⋃ x ∈ S, B x`. -/
theorem IsDirectMinorModel.switchSet {H : SignedGraph W} {G : SignedGraph V} {B : W → Set V}
    (hB : H.IsDirectMinorModel G B) (S : Set W) :
    (H.switchSet S).IsDirectMinorModel (G.switchSet (⋃ x ∈ S, B x)) B := by
  let U : Set V := ⋃ x ∈ S, B x
  have hmem : ∀ {x : W} {u : V}, u ∈ B x → (u ∈ U ↔ x ∈ S) := fun {x u} hu ↦
    ⟨fun huU ↦ by
      rcases Set.mem_iUnion₂.mp huU with ⟨y, hyS, huBy⟩
      exact Classical.byCases (fun hxy : x = y ↦ hxy ▸ hyS)
        (fun hxy ↦ False.elim (Set.disjoint_left.mp (hB.disjoint hxy) hu huBy)),
     fun hxS ↦ Set.mem_biUnion hxS hu⟩
  refine ⟨hB.nonempty, fun x ↦ ?_, fun _ _ hne ↦ hB.disjoint hne, fun x y hH ↦ ?_⟩
  · have hind : (G.switchSet U).posGraph.induce (B x) = G.posGraph.induce (B x) := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [SimpleGraph.induce_adj, posGraph_adj, ground_switchSet]
      refine exists_congr fun hG ↦ ?_
      by_cases hxS : x ∈ S
      · rw [edgeSign_switchSet_of_mem_mem _ ((hmem hu).mpr hxS) ((hmem hv).mpr hxS) hG]
      · rw [edgeSign_switchSet_of_notMem_notMem _ (mt (hmem hu).mp hxS)
          (mt (hmem hv).mp hxS) hG]
    exact hind ▸ hB.connected_posGraph x
  · obtain ⟨u, hu, v, hv, hG, hsign⟩ :=
      hB.exists_adj_and_edgeSign_eq (show H.ground.Adj x y from hH)
    refine ⟨u, hu, v, hv, hG, ?_⟩
    have hH₀ : H.ground.Adj x y := hH
    change (G.switchSet U).edgeSign hG = (H.switchSet S).edgeSign hH₀
    by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
    · rw [edgeSign_switchSet_of_mem_mem G ((hmem hu).mpr hxS) ((hmem hv).mpr hyS) hG,
        edgeSign_switchSet_of_mem_mem H hxS hyS hH₀, hsign]
    · rw [edgeSign_switchSet_of_mem_notMem G ((hmem hu).mpr hxS) (mt (hmem hv).mp hyS) hG,
        edgeSign_switchSet_of_mem_notMem H hxS hyS hH₀, hsign]
    · rw [edgeSign_switchSet_of_notMem_mem G (mt (hmem hu).mp hxS) ((hmem hv).mpr hyS) hG,
        edgeSign_switchSet_of_notMem_mem H hxS hyS hH₀, hsign]
    · rw [edgeSign_switchSet_of_notMem_notMem G (mt (hmem hu).mp hxS) (mt (hmem hv).mp hyS) hG,
        edgeSign_switchSet_of_notMem_notMem H hxS hyS hH₀, hsign]

/-- Potential switching on the pattern signed graph lifts along `B` to potential switching on the
host signed graph. -/
theorem IsDirectMinorModel.switchBy {H : SignedGraph W} {G : SignedGraph V} {B : W → Set V}
    (hB : H.IsDirectMinorModel G B) (η : W → ℤˣ) :
    ∃ η' : V → ℤˣ, (H.switchBy η).IsDirectMinorModel (G.switchBy η') B := by
  rw [H.switchBy_eq_switchSet η]
  exact ⟨_, hB.switchSet {x | η x = -1}⟩

private theorem isMinor_switchBy_left_imp {H : SignedGraph W} {G : SignedGraph V} (η : W → ℤˣ)
    (h : H.IsMinor G) : (H.switchBy η).IsMinor G := by
  rcases h with ⟨ηG, B, hB⟩
  obtain ⟨η', hB'⟩ := hB.switchBy η
  rw [G.switchBy_switchBy] at hB'
  exact ⟨ηG * η', B, hB'⟩

/-- Potential switching on the pattern side preserves signed minors. -/
theorem isMinor_switchBy_left (H : SignedGraph W) (G : SignedGraph V) (η : W → ℤˣ) :
    (H.switchBy η).IsMinor G ↔ H.IsMinor G :=
  ⟨fun h ↦ by
    have h' := isMinor_switchBy_left_imp η h
    rwa [switchBy_self_eq] at h',
   isMinor_switchBy_left_imp η⟩

/-- Potential switching on the host side preserves signed minors. -/
theorem isMinor_switchBy_right (H : SignedGraph W) (G : SignedGraph V) (η : V → ℤˣ) :
    H.IsMinor (G.switchBy η) ↔ H.IsMinor G := by
  refine ⟨fun ⟨η', B, hB⟩ ↦ ?_, fun ⟨η', B, hB⟩ ↦ ?_⟩
  · rw [G.switchBy_switchBy] at hB; exact ⟨η * η', B, hB⟩
  · refine ⟨η * η', B, ?_⟩
    rw [G.switchBy_switchBy, show η * (η * η') = η' from by
      ext x; rw [Pi.mul_apply, Pi.mul_apply, ← mul_assoc, Int.units_mul_self, one_mul]]
    exact hB

/-- Switching invariance of signed minors in the pattern (left) argument. -/
theorem IsSwitchingEquiv.isMinor_congr_left {H₁ H₂ : SignedGraph W} {G : SignedGraph V}
    (hH : H₁.IsSwitchingEquiv H₂) : H₁.IsMinor G ↔ H₂.IsMinor G := by
  obtain ⟨η, rfl⟩ := hH.exists_switchBy
  exact (isMinor_switchBy_left H₁ G η).symm

/-- Switching invariance of signed minors in the host (right) argument. -/
theorem IsSwitchingEquiv.isMinor_congr_right {H : SignedGraph W} {G₁ G₂ : SignedGraph V}
    (hG : G₁.IsSwitchingEquiv G₂) : H.IsMinor G₁ ↔ H.IsMinor G₂ := by
  obtain ⟨η, rfl⟩ := hG.exists_switchBy
  exact (isMinor_switchBy_right H G₁ η).symm

/-- Two-sided switching invariance of signed minors. -/
theorem IsSwitchingEquiv.isMinor_congr {H₁ H₂ : SignedGraph W} {G₁ G₂ : SignedGraph V}
    (hH : H₁.IsSwitchingEquiv H₂) (hG : G₁.IsSwitchingEquiv G₂) :
    H₁.IsMinor G₁ ↔ H₂.IsMinor G₂ :=
  hH.isMinor_congr_left.trans hG.isMinor_congr_right

/-- Every direct signed minor model `B` of `H` in `G` models `H.posGraph` in `G.posGraph`. -/
theorem IsDirectMinorModel.isMinorModel_posGraph {H : SignedGraph W} {G : SignedGraph V}
    {B : W → Set V} (hB : H.IsDirectMinorModel G B) :
    SimpleGraph.IsMinorModel H.posGraph G.posGraph B :=
  ⟨hB.nonempty, hB.connected_posGraph, fun _ _ hne ↦ hB.disjoint hne, fun _ _ ⟨hH, hsH⟩ ↦
    let ⟨u, hu, v, hv, hG, hsG⟩ := hB.exists_adj_and_edgeSign_eq hH
    ⟨u, hu, v, hv, hG, hsG.trans hsH⟩⟩

/-- Composition of direct signed minor models via composite bags `z ↦ ⋃ x ∈ A z, B x`. -/
theorem IsDirectMinorModel.comp {F : SignedGraph Z} {H : SignedGraph W} {G : SignedGraph V}
    {A : Z → Set W} {B : W → Set V} (hA : F.IsDirectMinorModel H A)
    (hB : H.IsDirectMinorModel G B) : F.IsDirectMinorModel G (fun z ↦ ⋃ x ∈ A z, B x) := by
  have hpos := hA.isMinorModel_posGraph.comp hB.isMinorModel_posGraph
  refine ⟨hpos.nonempty, hpos.connected, fun _ _ hne ↦ hpos.disjoint hne, fun _ _ hF ↦ ?_⟩
  obtain ⟨x, hx, y, hy, hH, hsH⟩ := hA.exists_adj_and_edgeSign_eq hF
  obtain ⟨u, hu, v, hv, hG, hsG⟩ := hB.exists_adj_and_edgeSign_eq hH
  exact ⟨u, Set.mem_biUnion hx hu, v, Set.mem_biUnion hy hv, hG, hsG.trans hsH⟩

/-- Transitivity of signed minors. -/
@[trans]
theorem IsMinor.trans {F : SignedGraph Z} {H : SignedGraph W} {G : SignedGraph V}
    (hFH : F.IsMinor H) (hHG : H.IsMinor G) : F.IsMinor G := by
  rcases hFH with ⟨ηH, A, hA⟩
  rcases (isMinor_switchBy_left H G ηH).mpr hHG with ⟨ηG, B, hB⟩
  exact ⟨ηG, _, hA.comp hB⟩

/-- Lift a simple graph isomorphism `f : G ≃g H` to all-negative signed graphs. -/
@[expose]
def SignedIso.toAllNeg {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    SignedIso G.toAllNeg H.toAllNeg := ⟨f, fun _ ↦ rfl⟩

@[simp]
theorem SignedIso.toAllNeg_apply {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (v : V) :
    SignedIso.toAllNeg f v = f v := rfl

/-- Every signed graph isomorphism exhibits its domain as a signed minor of its codomain. -/
theorem SignedIso.isMinor {H : SignedGraph W} {G : SignedGraph V} (φ : SignedIso H G) :
    H.IsMinor G :=
  ⟨1, fun x ↦ {φ x}, G.switchBy_one.symm ▸ IsDirectMinorModel.of_injective φ.toIso.injective
    (fun _ _ hH ↦ φ.map_adj_iff.mpr hH) (fun _ _ hH ↦ φ.map_edgeSign hH)⟩

/-- Isomorphism invariance of signed minors in the pattern (left) argument. -/
theorem SignedIso.isMinor_congr_left {H₁ : SignedGraph W} {H₂ : SignedGraph W'}
    {G : SignedGraph V} (φ : SignedIso H₁ H₂) : H₁.IsMinor G ↔ H₂.IsMinor G :=
  ⟨φ.symm.isMinor.trans, φ.isMinor.trans⟩

/-- Isomorphism invariance of signed minors in the host (right) argument. -/
theorem SignedIso.isMinor_congr_right {H : SignedGraph W} {G₁ : SignedGraph V}
    {G₂ : SignedGraph V'} (φ : SignedIso G₁ G₂) : H.IsMinor G₁ ↔ H.IsMinor G₂ :=
  ⟨fun h ↦ h.trans φ.isMinor, fun h ↦ h.trans φ.symm.isMinor⟩

/-- Two-sided signed isomorphism invariance of `SimpleGraph.SignedGraph.IsMinor`. -/
theorem SignedIso.isMinor_congr {H₁ : SignedGraph W} {H₂ : SignedGraph W'}
    {G₁ : SignedGraph V} {G₂ : SignedGraph V'} (φH : SignedIso H₁ H₂) (φG : SignedIso G₁ G₂) :
    H₁.IsMinor G₁ ↔ H₂.IsMinor G₂ :=
  φH.isMinor_congr_left.trans φG.isMinor_congr_right

/-- Signed-isomorphism invariance of signed minors. -/
theorem IsSignedIso.isMinor_congr {H₁ : SignedGraph W} {H₂ : SignedGraph W'}
    {G₁ : SignedGraph V} {G₂ : SignedGraph V'} (hH : H₁.IsSignedIso H₂) (hG : G₁.IsSignedIso G₂) :
    H₁.IsMinor G₁ ↔ H₂.IsMinor G₂ :=
  let ⟨φH⟩ := hH; let ⟨φG⟩ := hG; φH.isMinor_congr φG

/-- Switching-isomorphism invariance of signed minors. -/
theorem IsSwitchingIso.isMinor_congr {H₁ : SignedGraph W} {H₂ : SignedGraph W'}
    {G₁ : SignedGraph V} {G₂ : SignedGraph V'}
    (hH : H₁.IsSwitchingIso H₂) (hG : G₁.IsSwitchingIso G₂) : H₁.IsMinor G₁ ↔ H₂.IsMinor G₂ := by
  obtain ⟨TH, ⟨φH⟩, hswH⟩ := hH
  obtain ⟨TG, ⟨φG⟩, hswG⟩ := hG
  exact (φH.isMinor_congr φG).trans (hswH.isMinor_congr hswG)

/-- Projection of a direct signed minor model to an ordinary minor model on ground graphs. -/
theorem IsDirectMinorModel.isMinorModel {H : SignedGraph W} {G : SignedGraph V} {B : W → Set V}
    (hB : H.IsDirectMinorModel G B) : SimpleGraph.IsMinorModel H.ground G.ground B :=
  ⟨hB.nonempty, fun x ↦ (hB.connected_posGraph x).mono fun _ _ huv ↦ G.posGraph_le huv,
   fun _ _ hne ↦ hB.disjoint hne, fun _ _ hH ↦
     let ⟨u, hu, v, hv, hG, _⟩ := hB.exists_adj_and_edgeSign_eq hH; ⟨u, hu, v, hv, hG⟩⟩

/-- Projection to ordinary minors: `H.IsMinor G → SimpleGraph.IsMinor H.ground G.ground`. -/
theorem IsMinor.isMinor_ground {H : SignedGraph W} {G : SignedGraph V} (h : H.IsMinor G) :
    SimpleGraph.IsMinor H.ground G.ground := by
  rcases h with ⟨η, B, hB⟩
  exact ⟨B, hB.isMinorModel⟩

end Calculus

end SignedGraph

/-! ### 3. Equivalence with Odd Minors and the Odd Hadwiger Number -/

section OddMinorEquivalence

variable {W V : Type*}

/-- Every ordinary minor model of `H` in `G` is directly a signed minor model of `H.toAllPos` in
`G.toAllPos`. -/
theorem IsMinorModel.isDirectMinorModel_toAllPos {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (hB : IsMinorModel H G B) : H.toAllPos.IsDirectMinorModel G.toAllPos B :=
  ⟨hB.nonempty, fun x ↦ by simpa using hB.connected x, fun _ _ hne ↦ hB.disjoint hne,
   fun _ _ hadj ↦ let ⟨u, hu, v, hv, hadjG⟩ := hB.exists_adj hadj; ⟨u, hu, v, hv, hadjG, rfl⟩⟩

/-- `H` is an ordinary minor of `G` if and only if `H.toAllPos` is a signed minor of
`G.toAllPos`. -/
theorem isMinor_iff_isMinor_toAllPos {H : SimpleGraph W} {G : SimpleGraph V} :
    IsMinor H G ↔ H.toAllPos.IsMinor G.toAllPos :=
  ⟨fun ⟨B, hB⟩ ↦ ⟨1, B, G.toAllPos.switchBy_one.symm ▸ hB.isDirectMinorModel_toAllPos⟩,
   fun h ↦ h.isMinor_ground⟩

/-- Model-level equivalence between `SimpleGraph.IsOddMinorModel` and direct signed minor models of
`H.toAllNeg` inside `G.toAllNeg.switchSet {v | c v = true}`. -/
theorem isOddMinorModel_iff_isDirectMinorModel_toAllNeg (H : SimpleGraph W) (G : SimpleGraph V)
    (B : W → Set V) (c : V → Bool) :
    IsOddMinorModel H G B c ↔
      H.toAllNeg.IsDirectMinorModel (G.toAllNeg.switchSet {v : V | c v = true}) B := by
  have hpos : (G.toAllNeg.switchSet {v : V | c v = true}).posGraph = G.cutSubgraph c := by
    rw [SignedGraph.posGraph_switchSet_toAllNeg]
    ext x y
    simp only [between_adj, Set.mem_compl_iff, Set.mem_ofPred_eq, cutSubgraph_adj_iff]
    refine and_congr_right fun _ ↦ ?_
    cases c x <;> cases c y <;> simp
  rw [isOddMinorModel_iff, SignedGraph.isDirectMinorModel_iff, hpos]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun x y ↦ ?_
  constructor
  · intro h hH
    obtain ⟨u, hu, v, hv, hG, hcu⟩ := h hH
    refine ⟨u, hu, v, hv, hG, ?_⟩
    have hG₀ : G.toAllNeg.ground.Adj u v := hG
    change (G.toAllNeg.switchSet {v : V | c v = true}).edgeSign hG₀ =
      H.toAllNeg.edgeSign (show H.toAllNeg.ground.Adj x y from hH)
    by_cases hc : c u = true
    · rw [SignedGraph.edgeSign_switchSet_of_mem_mem G.toAllNeg hc (hcu.symm.trans hc) hG₀]
      rfl
    · have hc' : u ∉ {w : V | c w = true} := hc
      have hcv' : v ∉ {w : V | c w = true} := fun hv ↦ hc (hcu.trans hv)
      rw [SignedGraph.edgeSign_switchSet_of_notMem_notMem G.toAllNeg hc' hcv' hG₀]
      rfl
  · intro h hH
    obtain ⟨u, hu, v, hv, hG, hsign⟩ := h hH
    refine ⟨u, hu, v, hv, hG, ?_⟩
    have hG₀ : G.toAllNeg.ground.Adj u v := hG
    have hH₀ : H.Adj x y := hH
    have hsign' : (G.toAllNeg.switchSet {v : V | c v = true}).edgeSign hG₀ =
        H.toAllNeg.edgeSign hH₀ := hsign
    by_cases hcu : c u = true <;> by_cases hcv : c v = true
    · exact hcu.trans hcv.symm
    · rw [SignedGraph.edgeSign_switchSet_of_mem_notMem G.toAllNeg hcu hcv hG₀,
        show G.toAllNeg.edgeSign hG₀ = -1 from SignedGraph.edgeSign_toAllNeg G hG,
        neg_neg, SignedGraph.edgeSign_toAllNeg H hH₀] at hsign'
      exact absurd (congrArg Units.val hsign') (by decide)
    · rw [SignedGraph.edgeSign_switchSet_of_notMem_mem G.toAllNeg hcu hcv hG₀,
        show G.toAllNeg.edgeSign hG₀ = -1 from SignedGraph.edgeSign_toAllNeg G hG,
        neg_neg, SignedGraph.edgeSign_toAllNeg H hH₀] at hsign'
      exact absurd (congrArg Units.val hsign') (by decide)
    · cases h1 : c u <;> cases h2 : c v <;> simp_all

/-- Exact equivalence between `SimpleGraph.IsOddMinor H G` and signed minor containment
`H.toAllNeg.IsMinor G.toAllNeg`. -/
theorem isOddMinor_iff_isMinor_toAllNeg (H : SimpleGraph W) (G : SimpleGraph V) :
    IsOddMinor H G ↔ H.toAllNeg.IsMinor G.toAllNeg := by
  rw [isOddMinor_iff, SignedGraph.isMinor_iff_exists_switchSet]
  constructor
  · rintro ⟨B, c, hc⟩
    exact ⟨{v : V | c v = true}, B, (isOddMinorModel_iff_isDirectMinorModel_toAllNeg H G B c).mp hc⟩
  · rintro ⟨U, B, hB⟩
    classical
    let c : V → Bool := fun v ↦ decide (v ∈ U)
    have hU : {v : V | c v = true} = U := by ext v; simp [c]
    exact ⟨B, c, (isOddMinorModel_iff_isDirectMinorModel_toAllNeg H G B c).mpr (hU ▸ hB)⟩

/-- Signed-minor characterization of odd $K_t$-minors. -/
theorem hasOddCliqueMinor_iff_isMinor_toAllNeg (G : SimpleGraph V) (t : ℕ) :
    G.HasOddCliqueMinor t ↔ (completeGraph (Fin t)).toAllNeg.IsMinor G.toAllNeg := by
  rw [hasOddCliqueMinor_iff, isOddMinor_iff_isMinor_toAllNeg]

/-- Subset-switching cut characterization of `SimpleGraph.HasOddCliqueMinor G t`. -/
theorem hasOddCliqueMinor_iff_exists_switchSet (G : SimpleGraph V) (t : ℕ) :
    G.HasOddCliqueMinor t ↔ ∃ (U : Set V) (B : Fin t → Set V),
      (∀ i, (B i).Nonempty) ∧ (∀ i, ((G.between U Uᶜ).induce (B i)).Connected) ∧
      Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧ ∀ ⦃i j : Fin t⦄, i ≠ j →
        ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v ∧ ((u ∈ U ∧ v ∈ U) ∨ (u ∉ U ∧ v ∉ U)) := by
  rw [hasOddCliqueMinor_iff_isMinor_toAllNeg, SignedGraph.isMinor_iff_exists_switchSet]
  refine exists_congr fun U ↦ exists_congr fun B ↦ ?_
  rw [SignedGraph.isDirectMinorModel_iff, SignedGraph.posGraph_switchSet_toAllNeg]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun i j ↦ ?_
  constructor
  · intro h hij
    obtain ⟨u, hu, v, hv, hG, hsign⟩ := h hij
    refine ⟨u, hu, v, hv, hG, ?_⟩
    have hG₀ : G.toAllNeg.ground.Adj u v := hG
    have hij₀ : (completeGraph (Fin t)).Adj i j := hij
    have hsign' : (G.toAllNeg.switchSet U).edgeSign hG₀ =
        (completeGraph (Fin t)).toAllNeg.edgeSign hij₀ := hsign
    by_cases huU : u ∈ U <;> by_cases hvU : v ∈ U
    · exact Or.inl ⟨huU, hvU⟩
    · rw [SignedGraph.edgeSign_switchSet_of_mem_notMem G.toAllNeg huU hvU hG₀,
        show G.toAllNeg.edgeSign hG₀ = -1 from SignedGraph.edgeSign_toAllNeg G hG,
        neg_neg, SignedGraph.edgeSign_toAllNeg _ hij₀] at hsign'
      exact absurd (congrArg Units.val hsign') (by decide)
    · rw [SignedGraph.edgeSign_switchSet_of_notMem_mem G.toAllNeg huU hvU hG₀,
        show G.toAllNeg.edgeSign hG₀ = -1 from SignedGraph.edgeSign_toAllNeg G hG,
        neg_neg, SignedGraph.edgeSign_toAllNeg _ hij₀] at hsign'
      exact absurd (congrArg Units.val hsign') (by decide)
    · exact Or.inr ⟨huU, hvU⟩
  · intro h hij
    obtain ⟨u, hu, v, hv, hG, ⟨huU, hvU⟩ | ⟨huU, hvU⟩⟩ := h hij
    · refine ⟨u, hu, v, hv, hG, ?_⟩
      change (G.toAllNeg.switchSet U).edgeSign (show G.toAllNeg.ground.Adj u v from hG) = _
      rw [SignedGraph.edgeSign_switchSet_of_mem_mem G.toAllNeg huU hvU _]
      exact SignedGraph.edgeSign_toAllNeg G hG ▸ rfl
    · refine ⟨u, hu, v, hv, hG, ?_⟩
      change (G.toAllNeg.switchSet U).edgeSign (show G.toAllNeg.ground.Adj u v from hG) = _
      rw [SignedGraph.edgeSign_switchSet_of_notMem_notMem G.toAllNeg huU hvU _]
      exact SignedGraph.edgeSign_toAllNeg G hG ▸ rfl

end OddMinorEquivalence

section OddHadwigerNumber

variable {V W : Type*}

/-- The *odd Hadwiger number* $h_o(G) = \sup \{t \in \mathbb{N} : (K_t, -) \text{ is a minor of }
(G, -)\}$ of a simple graph `G` (defaulting to `0` if unbounded). -/
@[expose]
noncomputable def oddHadwigerNumber (G : SimpleGraph V) : ℕ :=
  sSup {t : ℕ | G.HasOddCliqueMinor t}

theorem oddHadwigerNumber_def (G : SimpleGraph V) :
    G.oddHadwigerNumber = sSup {t : ℕ | G.HasOddCliqueMinor t} := rfl

/-- Signed-minor characterization of `SimpleGraph.oddHadwigerNumber`. -/
theorem oddHadwigerNumber_eq_sSup_isMinor_toAllNeg (G : SimpleGraph V) :
    G.oddHadwigerNumber = sSup {t : ℕ | (completeGraph (Fin t)).toAllNeg.IsMinor G.toAllNeg} := by
  simp only [oddHadwigerNumber_def, hasOddCliqueMinor_iff_isMinor_toAllNeg]

/-- Isomorphic simple graphs have equal odd Hadwiger numbers. -/
theorem Iso.oddHadwigerNumber_eq {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    G₁.oddHadwigerNumber = G₂.oddHadwigerNumber := by
  simp only [oddHadwigerNumber_def, hasOddCliqueMinor_iff]
  congr 1; ext t; exact e.isOddMinor_congr_right

/-- On a finite vertex type, `{t : ℕ | G.HasOddCliqueMinor t}` is bounded above. -/
theorem bddAbove_hasOddCliqueMinor [Finite V] (G : SimpleGraph V) :
    BddAbove {t : ℕ | G.HasOddCliqueMinor t} := by
  cases nonempty_fintype V; exact ⟨Fintype.card V, fun _ ht ↦ ht.le_card⟩

/-- Every finite graph attains its odd Hadwiger number as a realized odd clique minor order. -/
theorem hasOddCliqueMinor_oddHadwigerNumber [Finite V] (G : SimpleGraph V) :
    G.HasOddCliqueMinor G.oddHadwigerNumber :=
  Nat.sSup_mem ⟨0, G.hasOddCliqueMinor_zero⟩ G.bddAbove_hasOddCliqueMinor

/-- On a finite vertex type, `t ≤ G.oddHadwigerNumber` if and only if `G` contains an odd
$K_t$-minor. -/
@[simp]
theorem le_oddHadwigerNumber_iff [Finite V] {G : SimpleGraph V} {t : ℕ} :
    t ≤ G.oddHadwigerNumber ↔ G.HasOddCliqueMinor t :=
  ⟨fun h ↦ G.hasOddCliqueMinor_oddHadwigerNumber.mono h, le_csSup G.bddAbove_hasOddCliqueMinor⟩

/-- Every odd $K_t$-minor of a finite graph witnesses `t ≤ G.oddHadwigerNumber`. -/
theorem HasOddCliqueMinor.le_oddHadwigerNumber [Finite V] {G : SimpleGraph V} {t : ℕ}
    (h : G.HasOddCliqueMinor t) : t ≤ G.oddHadwigerNumber :=
  le_oddHadwigerNumber_iff.mpr h

/-- On any finite graph, the odd Hadwiger number never exceeds the Hadwiger number:
$h_o(G) \le h(G)$. -/
theorem oddHadwigerNumber_le_hadwigerNumber [Finite V] (G : SimpleGraph V) :
    G.oddHadwigerNumber ≤ hadwigerNumber G :=
  PaperLib.SimpleGraph.HasCliqueMinor.le_hadwigerNumber
    G.hasOddCliqueMinor_oddHadwigerNumber.hasCliqueMinor

/-- On a finite vertex type `V`, `G.oddHadwigerNumber ≤ Nat.card V`. -/
theorem oddHadwigerNumber_le_natCard [Finite V] (G : SimpleGraph V) :
    G.oddHadwigerNumber ≤ Nat.card V :=
  G.oddHadwigerNumber_le_hadwigerNumber.trans (PaperLib.SimpleGraph.hadwigerNumber_le_natCard G)

/-- On a finite vertex type `V`, `G.oddHadwigerNumber ≤ Fintype.card V`. -/
theorem oddHadwigerNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.oddHadwigerNumber ≤ Fintype.card V :=
  G.oddHadwigerNumber_le_hadwigerNumber.trans (PaperLib.SimpleGraph.hadwigerNumber_le_card G)

/-- Monotonicity of `SimpleGraph.oddHadwigerNumber` under the subgraph order on finite graphs. -/
theorem oddHadwigerNumber_mono [Finite V] {G H : SimpleGraph V} (hle : G ≤ H) :
    G.oddHadwigerNumber ≤ H.oddHadwigerNumber := by
  have hG : (completeGraph (Fin G.oddHadwigerNumber)).toAllNeg.IsMinor G.toAllNeg :=
    (hasOddCliqueMinor_iff_isMinor_toAllNeg G G.oddHadwigerNumber).mp
      G.hasOddCliqueMinor_oddHadwigerNumber
  have hGH : G.toAllNeg.IsMinor H.toAllNeg :=
    (isOddMinor_iff_isMinor_toAllNeg G H).mp (IsOddMinor.of_le hle)
  exact ((hasOddCliqueMinor_iff_isMinor_toAllNeg H G.oddHadwigerNumber).mpr
    (hG.trans hGH)).le_oddHadwigerNumber

/-- On a finite vertex type, `{t : ℕ | G.HasOddCliqueMinor t} = Set.Iic G.oddHadwigerNumber`. -/
theorem setOf_hasOddCliqueMinor_eq_Iic [Finite V] (G : SimpleGraph V) :
    {t : ℕ | G.HasOddCliqueMinor t} = Set.Iic G.oddHadwigerNumber :=
  Set.ext fun _ ↦ le_oddHadwigerNumber_iff.symm

private lemma chromaticNumber_eq_coe_toNat_of_finite [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber = (G.chromaticNumber.toNat : ℕ∞) := by
  cases nonempty_fintype V
  exact (ENat.natCast_toNat <|
    ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card V)) G.chromaticNumber_le_card).symm

/-- On a finite graph, `G.chromaticNumber ≤ (G.oddHadwigerNumber : ℕ∞)` is equivalent to
`G.chromaticNumber.toNat ≤ G.oddHadwigerNumber`. -/
theorem chromaticNumber_le_oddHadwigerNumber_iff_toNat_le [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber ≤ (G.oddHadwigerNumber : ℕ∞) ↔
      G.chromaticNumber.toNat ≤ G.oddHadwigerNumber := by
  conv_lhs => rw [chromaticNumber_eq_coe_toNat_of_finite G]
  exact Nat.cast_le

/-- Formulation equivalence on a finite graph: `G.chromaticNumber.toNat ≤ G.oddHadwigerNumber` holds
if and only if for every `t ≥ 1`, excluding an odd $K_t$-minor implies `(t - 1)`-colorability. -/
theorem chromaticNumber_toNat_le_oddHadwigerNumber_iff [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber.toNat ≤ G.oddHadwigerNumber ↔
      ∀ t : ℕ, 1 ≤ t → ¬ G.HasOddCliqueMinor t → G.Colorable (t - 1) := by
  rw [← chromaticNumber_le_oddHadwigerNumber_iff_toNat_le]
  refine ⟨fun hle t _ hnot ↦ ?_, fun hall ↦ ?_⟩
  · have hlt : G.oddHadwigerNumber < t := not_le.mp (mt le_oddHadwigerNumber_iff.mp hnot)
    exact chromaticNumber_le_iff_colorable.mp (hle.trans (Nat.cast_le.mpr (by omega)))
  · have hnot : ¬ G.HasOddCliqueMinor (G.oddHadwigerNumber + 1) := by
      rw [← le_oddHadwigerNumber_iff]; omega
    exact (show G.Colorable G.oddHadwigerNumber by
      simpa using hall (G.oddHadwigerNumber + 1) (by omega) hnot).chromaticNumber_le

/-- Equivalence between `SimpleGraph.OddHadwigerConjecture` and
`G.chromaticNumber.toNat ≤ G.oddHadwigerNumber` over `Fintype`. -/
theorem oddHadwigerConjecture_iff_le_oddHadwigerNumber.{u} :
    OddHadwigerConjecture ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.chromaticNumber.toNat ≤ G.oddHadwigerNumber := by
  rw [oddHadwigerConjecture_iff.{u}]
  refine forall₃_congr fun _ _ G ↦ ?_
  rw [le_oddHadwigerNumber_iff]

/-- Universe-polymorphic elimination of `SimpleGraph.OddHadwigerConjecture` as
`G.chromaticNumber.toNat ≤ G.oddHadwigerNumber`. -/
theorem OddHadwigerConjecture.chromaticNumber_toNat_le_oddHadwigerNumber.{u}
    (h : OddHadwigerConjecture) {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber.toNat ≤ G.oddHadwigerNumber :=
  le_oddHadwigerNumber_iff.mpr (h.hasOddCliqueMinor G)

/-- Minor-free coloring characterization of `SimpleGraph.OddHadwigerConjecture`. -/
theorem oddHadwigerConjecture_iff_minorFree.{u} :
    OddHadwigerConjecture ↔
      ∀ (V : Type u) [Fintype V] (t : ℕ), 1 ≤ t → ∀ G : SimpleGraph V,
        ¬ G.HasOddCliqueMinor t → G.Colorable (t - 1) := by
  rw [oddHadwigerConjecture_iff_le_oddHadwigerNumber.{u}]
  constructor
  · intro h V _ t ht G hnot
    exact (chromaticNumber_toNat_le_oddHadwigerNumber_iff G).mp (h V G) t ht hnot
  · intro h V _ G
    exact (chromaticNumber_toNat_le_oddHadwigerNumber_iff G).mpr fun t ht ↦ h V t ht G

/-- Any finite graph satisfying `χ(G) ≤ h_o(G)` also satisfies `χ(G) ≤ h(G)`. -/
theorem chromaticNumber_le_hadwigerNumber_of_le_oddHadwigerNumber [Finite V] {G : SimpleGraph V}
    (h : G.chromaticNumber.toNat ≤ G.oddHadwigerNumber) :
    G.chromaticNumber.toNat ≤ hadwigerNumber G :=
  h.trans G.oddHadwigerNumber_le_hadwigerNumber

/-- Equivalence between `HadwigerConjecture` and
`G.chromaticNumber.toNat ≤ PaperLib.SimpleGraph.hadwigerNumber G`. -/
theorem hadwigerConjecture_iff_le_hadwigerNumber :
    HadwigerConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.chromaticNumber.toNat ≤ hadwigerNumber G := by
  simp only [hadwigerConjecture_iff_fin, PaperLib.SimpleGraph.hasCliqueMinor_iff_le_hadwigerNumber]

/-- At fixed `t`, odd-`K_t`-minor-free `(t - 1)`-colorability implies ordinary-`K_t`-minor-free
`(t - 1)`-colorability. -/
theorem not_hasCliqueMinor_imp_colorable_of_odd {t : ℕ}
    (h : ∀ G : SimpleGraph V, ¬ G.HasOddCliqueMinor t → G.Colorable (t - 1))
    (G : SimpleGraph V) (hG : ¬ G.HasCliqueMinor t) : G.Colorable (t - 1) :=
  h G (mt HasOddCliqueMinor.hasCliqueMinor hG)

/-- Every finite bipartite graph `G` satisfies `G.oddHadwigerNumber ≤ 2`. -/
theorem IsBipartite.oddHadwigerNumber_le_two [Finite V] {G : SimpleGraph V} (h : G.IsBipartite) :
    G.oddHadwigerNumber ≤ 2 :=
  Classical.byContradiction fun _ ↦ h.not_hasOddCliqueMinor_three
    (le_oddHadwigerNumber_iff.mp (by omega : 3 ≤ G.oddHadwigerNumber))

/-- Every finite bipartite graph satisfies `G.chromaticNumber.toNat ≤ G.oddHadwigerNumber`. -/
theorem IsBipartite.chromaticNumber_toNat_le_oddHadwigerNumber [Finite V] {G : SimpleGraph V}
    (h : G.IsBipartite) : G.chromaticNumber.toNat ≤ G.oddHadwigerNumber := by
  rw [chromaticNumber_toNat_le_oddHadwigerNumber_iff]
  intro t ht hnot
  rcases eq_or_lt_of_le ht with rfl | ht2
  · rw [hasOddCliqueMinor_one_iff, not_nonempty_iff] at hnot
    exact Colorable.of_isEmpty 0
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt ht2) with rfl | _
    · rw [hasOddCliqueMinor_two_iff] at hnot
      rw [colorable_one_iff]
      ext u v
      exact ⟨fun hadj ↦ False.elim (hnot ⟨u, v, hadj⟩), False.elim⟩
    · exact h.mono (by omega)

/-- Combined finite bipartite bound: `G.oddHadwigerNumber ≤ 2` and `χ(G) ≤ h_o(G)`. -/
theorem IsBipartite.oddHadwigerNumber_le_two_and_chromaticNumber_le [Finite V]
    {G : SimpleGraph V} (h : G.IsBipartite) :
    G.oddHadwigerNumber ≤ 2 ∧ G.chromaticNumber.toNat ≤ G.oddHadwigerNumber :=
  ⟨h.oddHadwigerNumber_le_two, h.chromaticNumber_toNat_le_oddHadwigerNumber⟩

end OddHadwigerNumber

/-! ### 4. Concrete Witnesses and `C_4` Separation -/

section Witnesses

variable {V : Type*}

/-- The empty graph on an empty vertex type has odd Hadwiger number `0`. -/
@[simp]
theorem oddHadwigerNumber_bot_of_isEmpty [IsEmpty V] :
    (⊥ : SimpleGraph V).oddHadwigerNumber = 0 := by
  have h0 : (⊥ : SimpleGraph V).oddHadwigerNumber ≤ 0 := by
    simpa [Nat.card_of_isEmpty] using (⊥ : SimpleGraph V).oddHadwigerNumber_le_natCard
  omega

/-- Every edgeless finite graph on a nonempty vertex type has odd Hadwiger number `1`. -/
@[simp]
theorem oddHadwigerNumber_bot_of_nonempty [Finite V] [Nonempty V] :
    (⊥ : SimpleGraph V).oddHadwigerNumber = 1 := by
  refine le_antisymm ?_ (le_oddHadwigerNumber_iff.mpr ((hasOddCliqueMinor_one_iff _).mpr ‹_›))
  exact Classical.byContradiction fun hgt ↦
    let ⟨_, _, hadj⟩ := (hasOddCliqueMinor_two_iff _).mp
      (le_oddHadwigerNumber_iff.mp (by omega : 2 ≤ (⊥ : SimpleGraph V).oddHadwigerNumber))
    hadj

/-- The complete graph on a finite vertex type `V` has odd Hadwiger number `Fintype.card V`. -/
@[simp]
theorem oddHadwigerNumber_top [Fintype V] :
    (⊤ : SimpleGraph V).oddHadwigerNumber = Fintype.card V := by
  refine le_antisymm (⊤ : SimpleGraph V).oddHadwigerNumber_le_card ?_
  rw [le_oddHadwigerNumber_iff, hasOddCliqueMinor_iff]
  exact IsOddMinor.of_injective_of_adj (Fintype.equivFin V).symm.injective
    fun _ _ hne ↦ (Fintype.equivFin V).symm.injective.ne hne

/-- The `4`-cycle `cycleGraph 4` has odd Hadwiger number `2`. -/
theorem oddHadwigerNumber_cycleGraph_four : (cycleGraph 4).oddHadwigerNumber = 2 := by
  refine le_antisymm ?_ ?_
  · exact Classical.byContradiction fun hgt ↦
      hasCliqueMinor_three_and_not_hasOddCliqueMinor_three_cycleGraph_four.2
        (le_oddHadwigerNumber_iff.mp (by omega : 3 ≤ (cycleGraph 4).oddHadwigerNumber))
  · refine le_oddHadwigerNumber_iff.mpr ((hasOddCliqueMinor_two_iff _).mpr ⟨0, 1, ?_⟩)
    rw [cycleGraph_adj]; decide

/-- The `4`-cycle `cycleGraph 4` does not contain `K_4` as an ordinary minor. -/
private lemma not_hasCliqueMinor_four_cycleGraph_four_aux : ¬ (cycleGraph 4).HasCliqueMinor 4 := by
  rintro ⟨B, hB⟩
  let f : Fin 4 → Fin 4 := fun i ↦ (hB.nonempty i).some
  have hf_mem : ∀ i, f i ∈ B i := fun i ↦ (hB.nonempty i).some_mem
  have hf_inj : Function.Injective f := fun i j hij ↦ Classical.byContradiction fun hne ↦
    Set.disjoint_left.mp (hB.disjoint hne) (hf_mem i) (hij ▸ hf_mem j)
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  have hB_eq : ∀ (i : Fin 4) {x : Fin 4}, x ∈ B i → x = f i := fun i {x} hx ↦ by
    obtain ⟨j, rfl⟩ := hf_surj x
    exact Classical.byCases (fun hij : i = j ↦ hij ▸ rfl) fun hij ↦
      False.elim (Set.disjoint_left.mp (hB.disjoint hij) hx (hf_mem j))
  obtain ⟨i, hi⟩ := hf_surj 0; obtain ⟨j, hj⟩ := hf_surj 2
  have hij : i ≠ j := fun h ↦ absurd (hi.symm.trans (h ▸ hj)) (by decide)
  obtain ⟨u, hu, v, hv, hadj⟩ := hB.exists_adj hij
  rw [hB_eq i hu, hB_eq j hv, hi, hj, cycleGraph_adj] at hadj; exact absurd hadj (by decide)

/-- The `4`-cycle `cycleGraph 4` has Hadwiger number `3`. -/
theorem hadwigerNumber_cycleGraph_four : hadwigerNumber (cycleGraph 4) = 3 :=
  le_antisymm (Classical.byContradiction fun _ ↦
      not_hasCliqueMinor_four_cycleGraph_four_aux
        (PaperLib.SimpleGraph.hasCliqueMinor_iff_le_hadwigerNumber.mpr (by omega)))
    (PaperLib.SimpleGraph.HasCliqueMinor.le_hadwigerNumber
      hasCliqueMinor_three_and_not_hasOddCliqueMinor_three_cycleGraph_four.1)

/-- Strict separation witness on `C_4`: `h_o(C_4) < h(C_4)`. -/
theorem oddHadwigerNumber_lt_hadwigerNumber_cycleGraph_four :
    (cycleGraph 4).oddHadwigerNumber < hadwigerNumber (cycleGraph 4) := by
  rw [oddHadwigerNumber_cycleGraph_four, hadwigerNumber_cycleGraph_four]; decide

end Witnesses

end SimpleGraph
