/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.TotalMutualVisibility.IndepVisibility

import PaperLib.Combinatorics.SimpleGraph.EquidistantDimension

/-!
# Mutual Visibility and Independent Mutual Visibility in Corona Graphs

This module develops shortest-path finite distance identities, cut-vertex separation, and exact
formulas for the mutual-visibility number $\mu(G \circ H)$ and independent mutual-visibility number
$\mu_{\mathrm{i}}(G \circ H)$ in Frucht--Harary corona graphs `SimpleGraph.corona G H`, proved
under standard Lean axioms:

1. **Corona finite distance identities**:
   building on the extended corona distance formulas from
   `PaperLib.Combinatorics.SimpleGraph.EquidistantDimension`, establishes `ℕ`-valued distances
   in `G.corona H` between base vertices (`dist_corona_inl_inl`), reachable base and fiber vertices
   (`dist_corona_inr_inl`, `dist_corona_inl_inr`), and reachable fiber vertices in distinct fibers
   (`dist_corona_inr_inr_of_ne`).
2. **Fiber mutual-visibility and cut-vertex separation**:
   - In any connected graph `G`, the full fiber union `Set.range Sum.inr` is a mutual-visibility
     set of `G.corona H` (`PaperLib.SimpleGraph.isMutualVisibilitySet_corona_range_inr`).
   - Any mutual-visibility set of `G.corona H` containing a base vertex `.inl v` and at least one
     vertex outside `{v}` (in the base projection) must be disjoint from the fiber `{v} × W`
     (`PaperLib.SimpleGraph.IsMutualVisibilitySet.not_mem_corona_inr_of_mem_inl`).
3. **Exact corona mutual-visibility and independent mutual-visibility formulas**:
   - For finite `[Nontrivial V]` and `[Nonempty W]`,
     `mutualVisibilityNumber (G.corona H) ≤ Nat.card V * Nat.card W`
     (`PaperLib.SimpleGraph.mutualVisibilityNumber_corona_le`), with equality whenever `G` is
     connected (`PaperLib.SimpleGraph.Connected.mutualVisibilityNumber_corona`). Both `[Nonempty W]`
     and `[Nontrivial V]` are essential: for `W = Empty`, `G.corona H ≃g G`; for `|V| = 1`,
     `(pathGraph 1).corona (⊤ : SimpleGraph (Fin 2)) = ⊤` has $\mu = 3 > 1 \cdot 2$ and
     `(pathGraph 1).corona (⊥ : SimpleGraph (Fin 1)) ≃g K_2` has $\mu = 2 > 1 \cdot 1$.
   - For `H = (⊥ : SimpleGraph W)` (and specifically `H = (⊥ : SimpleGraph (Fin k))` with
     `1 ≤ k`), `Set.range Sum.inr` is independent, giving
     `indepMutualVisibilityNumber (G.corona (⊥ : SimpleGraph (Fin k))) = k * Nat.card V` and
     equality with `mutualVisibilityNumber (G.corona (⊥ : SimpleGraph (Fin k)))`.
4. **Concrete non-vacuity and sharpness witnesses**:
   exact evaluations on `(pathGraph 3).corona (⊥ : SimpleGraph (Fin 2))`,
   `(cycleGraph 4).corona (pathGraph 3)`, and `(cycleGraph 4).corona (⊥ : SimpleGraph (Fin 2))`,
   plus sharpness witnesses showing that `[Nontrivial V]`, `[Nonempty W]`, and `G.Connected`
   cannot be omitted from the corona formula.

## Main declarations

- **Corona finite metric identities**: `PaperLib.SimpleGraph.dist_corona_inl_inl`,
  `PaperLib.SimpleGraph.dist_corona_inr_inl`, `PaperLib.SimpleGraph.dist_corona_inl_inr`,
  `PaperLib.SimpleGraph.dist_corona_inr_inr_of_ne`.
- **Visibility & cut-vertex separation**:
  `PaperLib.SimpleGraph.isMutualVisibilitySet_corona_range_inr`,
  `PaperLib.SimpleGraph.IsMutualVisibilitySet.not_mem_corona_inr_of_mem_inl`,
  `PaperLib.SimpleGraph.isIndepSet_corona_bot_range_inr`.
- **Exact formulas**: `PaperLib.SimpleGraph.mutualVisibilityNumber_corona_le`,
  `PaperLib.SimpleGraph.Connected.mutualVisibilityNumber_corona`,
  `PaperLib.SimpleGraph.Connected.indepMutualVisibilityNumber_corona_bot_of_nonempty`,
  `PaperLib.SimpleGraph.Connected.indepMutualVisibilityNumber_corona_bot`,
  `PaperLib.SimpleGraph.Connected.indepMutualVisibilityNumber_eq_mutualVisibilityNumber_corona_bot`,
  `PaperLib.SimpleGraph.Iso.mutualVisibilityNumber_corona_eq`,
  `PaperLib.SimpleGraph.Iso.indepMutualVisibilityNumber_corona_eq`.
- **Concrete witnesses**:
  `PaperLib.SimpleGraph.mutualVisibilityNumber_corona_pathGraph_three_bot_two`,
  `PaperLib.SimpleGraph.indepMutualVisibilityNumber_corona_pathGraph_three_bot_two`,
  `PaperLib.SimpleGraph.mutualVisibilityNumber_corona_cycleGraph_four_pathGraph_three`,
  `PaperLib.SimpleGraph.indepMutualVisibilityNumber_corona_cycleGraph_four_bot_two`,
  `PaperLib.SimpleGraph.mutualVisibilityNumber_corona_pathGraph_one_top_two_ne`,
  `PaperLib.SimpleGraph.mutualVisibilityNumber_corona_pathGraph_one_bot_one_ne`,
  `PaperLib.SimpleGraph.mutualVisibilityNumber_corona_pathGraph_two_empty_ne`,
  `PaperLib.SimpleGraph.mutualVisibilityNumber_corona_bot_two_bot_two_ne`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Finite Distances in Corona Graphs -/

section CoronaMetric

variable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)

/-- Base-to-base `ℕ`-valued distance in `G.corona H` equals `G.dist u v`. -/
@[simp, grind =] theorem dist_corona_inl_inl (u v : V) :
    (G.corona H).dist (.inl u) (.inl v) = G.dist u v := by
  simp only [SimpleGraph.dist, edist_corona_inl_inl]

/-- Fiber-to-base `ℕ`-valued distance in `G.corona H` for reachable vertices equals
`G.dist u v + 1`. -/
theorem dist_corona_inr_inl {G : SimpleGraph V} (H : SimpleGraph W) {u v : V} (w : W)
    (h : G.Reachable u v) : (G.corona H).dist (.inr (u, w)) (.inl v) = G.dist u v + 1 := by
  simp only [SimpleGraph.dist, edist_corona_inr_inl,
    ENat.toNat_add (edist_ne_top_iff_reachable.mpr h) ENat.one_ne_top, ENat.toNat_one]

/-- Base-to-fiber `ℕ`-valued distance in `G.corona H` for reachable vertices equals
`G.dist u v + 1`. -/
theorem dist_corona_inl_inr {G : SimpleGraph V} (H : SimpleGraph W) {u v : V} (w : W)
    (h : G.Reachable u v) : (G.corona H).dist (.inl u) (.inr (v, w)) = G.dist u v + 1 := by
  rw [dist_comm, dist_corona_inr_inl H w h.symm, dist_comm]

/-- `ℕ`-valued distance between reachable vertices in distinct fibers of `G.corona H` equals
`G.dist u v + 2`. -/
theorem dist_corona_inr_inr_of_ne {G : SimpleGraph V} (H : SimpleGraph W) {u v : V}
    (h : G.Reachable u v) (huv : u ≠ v) (w₁ w₂ : W) :
    (G.corona H).dist (.inr (u, w₁)) (.inr (v, w₂)) = G.dist u v + 2 := by
  simp only [SimpleGraph.dist, edist_corona_inr_inr_of_ne G H huv w₁ w₂]
  rw [ENat.toNat_add (edist_ne_top_iff_reachable.mpr h) (by simp)]
  rfl

end CoronaMetric

/-! ### 2. Fiber Mutual Visibility and Cut-Vertex Separation -/

section FiberAndCutSeparation

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma mem_internalVertices_of_mem_support_ne {U : Type*} {K : SimpleGraph U} :
    ∀ {u v x : U} {p : K.Walk u v}, x ∈ p.support → x ≠ u → x ≠ v → x ∈ p.internalVertices
  | _, _, _, .nil, hx, hxu, _ => by
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact (hxu hx).elim
  | _, _, _, .cons _ .nil, hx, hxu, hxv => by
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl
    · exact (hxu rfl).elim
    · exact (hxv rfl).elim
  | _, _, x, .cons (v := m) h₁ (.cons h₂ r), hx, hxu, hxv => by
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx_tail
    · exact (hxu rfl).elim
    · have htail_eq : (Walk.cons h₁ (Walk.cons h₂ r)).internalVertices =
          m :: (Walk.cons h₂ r).internalVertices := by
        simp only [Walk.internalVertices_def, Walk.support_cons, List.tail_cons]
        exact List.dropLast_cons_of_ne_nil (Walk.support_ne_nil r)
      rw [htail_eq, List.mem_cons]
      by_cases hxm : x = m
      · exact Or.inl hxm
      · exact Or.inr (mem_internalVertices_of_mem_support_ne hx_tail hxm hxv)

/-- In the corona `G.corona H` of any connected graph `G`, the union `Set.range Sum.inr` of all
fiber vertices is a mutual-visibility set. -/
theorem isMutualVisibilitySet_corona_range_inr (hG : G.Connected) :
    (G.corona H).IsMutualVisibilitySet (Set.range Sum.inr) := by
  rintro _ _ ⟨⟨u, w₁⟩, rfl⟩ ⟨⟨v, w₂⟩, rfl⟩
  by_cases huv : u = v
  · subst huv
    by_cases hw : w₁ = w₂
    · subst hw; exact (G.corona H).isMutualVisible_self _ _
    · by_cases hadj : H.Adj w₁ w₂
      · exact (show (G.corona H).Adj (.inr (u, w₁)) (.inr (u, w₂)) from ⟨rfl, hadj⟩).isMutualVisible
          _
      · have hne : (Sum.inr (u, w₁) : V ⊕ (V × W)) ≠ .inr (u, w₂) := fun h ↦
          hw (Prod.mk.inj (Sum.inr.inj h)).2
        have hnadj : ¬ (G.corona H).Adj (.inr (u, w₁)) (.inr (u, w₂)) := by
          simp [hadj]
        have hed : (G.corona H).edist (.inr (u, w₁)) (.inr (u, w₂)) = 2 :=
          edist_eq_two_iff.mpr ⟨hne, hnadj, ⟨.inl u, by simp [mem_commonNeighbors]⟩⟩
        refine ⟨Walk.cons (v := .inl u)
            (show (G.corona H).Adj (.inr (u, w₁)) (.inl u) from rfl)
            (Walk.cons (show (G.corona H).Adj (.inl u) (.inr (u, w₂)) from rfl) Walk.nil),
          by simp [hed], ?_⟩
        simp
  · obtain ⟨p, hplen⟩ := hG.exists_walk_length_eq_edist u v
    let f : G →g G.corona H := ⟨Sum.inl, fun h ↦ corona_adj_inl_inl.mpr h⟩
    let p' : (G.corona H).Walk (.inl u) (.inl v) := p.map f
    let q : (G.corona H).Walk (.inr (u, w₁)) (.inr (v, w₂)) :=
      Walk.cons (show (G.corona H).Adj (.inr (u, w₁)) (.inl u) from rfl)
        (p'.concat (show (G.corona H).Adj (.inl v) (.inr (v, w₂)) from rfl))
    refine ⟨q, ?_, fun z hz hmem ↦ ?_⟩
    · dsimp only [q, p']
      rw [Walk.length_cons, Walk.length_concat, Walk.length_map,
        edist_corona_inr_inr_of_ne G H huv w₁ w₂, ← hplen]
      norm_cast
    · have hint : q.internalVertices = p'.support := by
        dsimp only [q]
        rw [Walk.internalVertices_def, Walk.support_cons, Walk.support_concat, List.tail_cons,
          List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
      rw [hint] at hz
      dsimp only [p'] at hz
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨a, _, rfl⟩ := hz
      obtain ⟨p'', hp''⟩ := hmem
      exact Sum.inl_ne_inr hp''.symm

private lemma corona_walk_mem_inl_of_ne_proj {v : V} :
    ∀ {x y : V ⊕ (V × W)} (p : (G.corona H).Walk x y),
      Sum.elim id Prod.fst x = v → x ≠ .inl v → Sum.elim id Prod.fst y ≠ v →
      Sum.inl v ∈ p.support := by
  intro x y p hx hxne hy
  induction p with
  | nil => exact absurd hx hy
  | @cons a b _ h p' ih =>
    rcases a with u | ⟨u, w⟩
    · exact absurd (congrArg Sum.inl hx) hxne
    · obtain rfl : u = v := hx
      rcases b with u' | ⟨u', w'⟩
      · obtain rfl : u = u' := h
        exact List.mem_cons_of_mem _ p'.start_mem_support
      · obtain ⟨rfl, _⟩ : u = u' ∧ H.Adj w w' := h
        exact List.mem_cons_of_mem _ (ih rfl Sum.inr_ne_inl hy)

/-- Cut-vertex separation in `G.corona H`: if a mutual-visibility set `X` contains a base vertex
`.inl v` and at least one vertex `y` whose base projection differs from `v`, then `X` contains no
fiber vertex `.inr (v, w)` attached to `v`. -/
theorem IsMutualVisibilitySet.not_mem_corona_inr_of_mem_inl {X : Set (V ⊕ (V × W))}
    (hX : (G.corona H).IsMutualVisibilitySet X) {v : V} (hv : Sum.inl v ∈ X)
    (hy : ∃ y ∈ X, Sum.elim id Prod.fst y ≠ v) (w : W) :
    Sum.inr (v, w) ∉ X := by
  intro hwX
  obtain ⟨y, hyX, hyproj⟩ := hy
  obtain ⟨p, _, hint⟩ := hX hwX hyX
  have hmem : Sum.inl v ∈ p.support :=
    corona_walk_mem_inl_of_ne_proj p rfl Sum.inr_ne_inl hyproj
  have hne_end : Sum.inl v ≠ y := fun h ↦ hyproj (by rw [← h]; rfl)
  exact hint (Sum.inl v)
    (mem_internalVertices_of_mem_support_ne hmem Sum.inl_ne_inr hne_end) hv

/-- In `G.corona (⊥ : SimpleGraph W)`, the union `Set.range Sum.inr` of all fiber vertices is an
independent set. -/
theorem isIndepSet_corona_bot_range_inr (G : SimpleGraph V) (W : Type*) :
    (G.corona (⊥ : SimpleGraph W)).IsIndepSet (Set.range Sum.inr) := by
  rintro _ ⟨⟨u, w₁⟩, rfl⟩ _ ⟨⟨v, w₂⟩, rfl⟩ _ hadj
  exact hadj.2

end FiberAndCutSeparation

/-! ### 3. Exact Corona Mutual-Visibility and Independent Mutual-Visibility Formulas -/

section CoronaFormulas

variable {V V' W W' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
  {H : SimpleGraph W} {H' : SimpleGraph W'}

private lemma nat_sSup_le {S : Set ℕ} {k : ℕ} (h : ∀ n ∈ S, n ≤ k) : sSup S ≤ k := by
  by_cases hne : S.Nonempty
  · exact csSup_le hne h
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

/-- Upper bound for the corona mutual-visibility number without connectivity assumptions: when
`V` is finite nontrivial and `W` is finite nonempty,
`mutualVisibilityNumber (G.corona H) ≤ Nat.card V * Nat.card W`. -/
theorem mutualVisibilityNumber_corona_le [Finite V] [Finite W] [Nontrivial V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    mutualVisibilityNumber (G.corona H) ≤ Nat.card V * Nat.card W := by
  rw [mutualVisibilityNumber_def]
  refine nat_sSup_le ?_
  rintro n ⟨S, rfl, hS⟩
  rw [← Set.ncard_coe_finset]
  let X : Set (V ⊕ (V × W)) := S
  have hW_pos : 1 ≤ Nat.card W := Nat.card_pos
  have hV_two : 2 ≤ Nat.card V := Finite.one_lt_card
  by_cases hex : ∃ v : V, Sum.inl v ∈ X ∧ ∀ y ∈ X, Sum.elim id Prod.fst y = v
  · obtain ⟨v, _, hproj⟩ := hex
    let F : Set (V ⊕ (V × W)) := Sum.inr '' (({v} : Set V) ×ˢ (Set.univ : Set W))
    have hsub : X ⊆ insert (Sum.inl v) F := by
      intro y hy
      rcases y with u | ⟨u, w⟩
      · obtain rfl : u = v := hproj (.inl u) hy
        exact Set.mem_insert _ _
      · obtain rfl : u = v := hproj (.inr (u, w)) hy
        exact Set.mem_insert_of_mem _ ⟨(u, w), ⟨rfl, trivial⟩, rfl⟩
    have hF_card : F.ncard = Nat.card W := by
      dsimp only [F]
      rw [Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_prod, Set.ncard_singleton,
        one_mul, Set.ncard_univ]
    calc X.ncard
        ≤ (insert (Sum.inl v) F).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ F.ncard + 1 := Set.ncard_insert_le _ _
      _ = Nat.card W + 1 := by rw [hF_card]
      _ ≤ 2 * Nat.card W := by omega
      _ ≤ Nat.card V * Nat.card W := Nat.mul_le_mul_right (Nat.card W) hV_two
  · push Not at hex
    let B : Set V := {v : V | Sum.inl v ∈ X}
    let A : Set (V ⊕ (V × W)) := Sum.inl '' B
    let C : Set (V ⊕ (V × W)) := Sum.inr '' (Bᶜ ×ˢ (Set.univ : Set W))
    have hsub : X ⊆ A ∪ C := by
      intro y hy
      rcases y with v | ⟨v, w⟩
      · exact Or.inl ⟨v, hy, rfl⟩
      · right
        refine ⟨(v, w), ⟨fun hvB ↦ ?_, trivial⟩, rfl⟩
        exact IsMutualVisibilitySet.not_mem_corona_inr_of_mem_inl hS hvB (hex v hvB) w hy
    have hdisj : Disjoint A C := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, _, rfl⟩ ⟨_, _, heq⟩
      exact Sum.inl_ne_inr heq.symm
    have hA_card : A.ncard = B.ncard := Set.ncard_image_of_injective _ Sum.inl_injective
    have hC_card : C.ncard = Bᶜ.ncard * Nat.card W := by
      dsimp only [C]
      rw [Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_prod, Set.ncard_univ]
    have hB_le : B.ncard ≤ B.ncard * Nat.card W := Nat.le_mul_of_pos_right _ hW_pos
    have hsum : B.ncard + Bᶜ.ncard = Nat.card V := by
      simpa using Set.ncard_add_ncard_compl B (Set.toFinite B)
    calc X.ncard
        ≤ (A ∪ C).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = A.ncard + C.ncard := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
      _ = B.ncard + Bᶜ.ncard * Nat.card W := by rw [hA_card, hC_card]
      _ ≤ B.ncard * Nat.card W + Bᶜ.ncard * Nat.card W := Nat.add_le_add_right hB_le _
      _ = (B.ncard + Bᶜ.ncard) * Nat.card W := by rw [Nat.add_mul]
      _ = Nat.card V * Nat.card W := by rw [hsum]

/-- **Exact mutual-visibility number of a corona graph.** If `G` is finite, connected, and
nontrivial, and `H` is any graph on a finite nonempty vertex type `W`, then
`mutualVisibilityNumber (G.corona H) = Nat.card V * Nat.card W`. -/
theorem Connected.mutualVisibilityNumber_corona [Finite V] [Finite W] [Nontrivial V] [Nonempty W]
    (hG : G.Connected) : mutualVisibilityNumber (G.corona H) = Nat.card V * Nat.card W := by
  refine le_antisymm (mutualVisibilityNumber_corona_le G H) ?_
  have hle := IsMutualVisibilitySet.ncard_le_mutualVisibilityNumber
    (isMutualVisibilitySet_corona_range_inr (H := H) hG)
  rwa [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective,
    Set.ncard_univ, Nat.card_prod] at hle

/-- For any finite, connected, nontrivial graph `G` and any finite nonempty type `W`,
`indepMutualVisibilityNumber (G.corona (⊥ : SimpleGraph W)) = Nat.card V * Nat.card W`. -/
theorem Connected.indepMutualVisibilityNumber_corona_bot_of_nonempty [Finite V] [Finite W]
    [Nontrivial V] [Nonempty W] (hG : G.Connected) :
    indepMutualVisibilityNumber (G.corona (⊥ : SimpleGraph W)) = Nat.card V * Nat.card W := by
  refine le_antisymm ?_ ?_
  · calc indepMutualVisibilityNumber (G.corona (⊥ : SimpleGraph W))
        ≤ mutualVisibilityNumber (G.corona (⊥ : SimpleGraph W)) :=
          indepMutualVisibilityNumber_le_mutualVisibilityNumber (G.corona (⊥ : SimpleGraph W))
      _ = Nat.card V * Nat.card W := Connected.mutualVisibilityNumber_corona hG
  · have hle := ncard_le_indepMutualVisibilityNumber
      (isIndepSet_corona_bot_range_inr G W)
      (isMutualVisibilitySet_corona_range_inr (H := (⊥ : SimpleGraph W)) hG)
    rwa [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective,
      Set.ncard_univ, Nat.card_prod] at hle

/-- For any finite, connected, nontrivial graph `G` and `1 ≤ k`,
`indepMutualVisibilityNumber (G.corona (⊥ : SimpleGraph (Fin k))) = k * Nat.card V`. -/
theorem Connected.indepMutualVisibilityNumber_corona_bot [Finite V] [Nontrivial V] {k : ℕ}
    (hk : 1 ≤ k) (hG : G.Connected) :
    indepMutualVisibilityNumber (G.corona (⊥ : SimpleGraph (Fin k))) = k * Nat.card V := by
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [Connected.indepMutualVisibilityNumber_corona_bot_of_nonempty hG, Nat.card_fin, Nat.mul_comm]

/-- For any finite, connected, nontrivial graph `G` and `1 ≤ k`,
`G.corona (⊥ : SimpleGraph (Fin k))` satisfies
`indepMutualVisibilityNumber = mutualVisibilityNumber`. -/
theorem Connected.indepMutualVisibilityNumber_eq_mutualVisibilityNumber_corona_bot [Finite V]
    [Nontrivial V] {k : ℕ} (hk : 1 ≤ k) (hG : G.Connected) :
    indepMutualVisibilityNumber (G.corona (⊥ : SimpleGraph (Fin k))) =
      mutualVisibilityNumber (G.corona (⊥ : SimpleGraph (Fin k))) := by
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [Connected.indepMutualVisibilityNumber_corona_bot_of_nonempty hG,
    Connected.mutualVisibilityNumber_corona hG]

/-- Graph isomorphisms in both factors preserve `mutualVisibilityNumber (G.corona H)`. -/
theorem Iso.mutualVisibilityNumber_corona_eq (e₁ : G ≃g G') (e₂ : H ≃g H') :
    mutualVisibilityNumber (G.corona H) = mutualVisibilityNumber (G'.corona H') :=
  Iso.mutualVisibilityNumber_eq (Iso.coronaCongr e₁ e₂)

/-- Graph isomorphisms in both factors preserve `indepMutualVisibilityNumber (G.corona H)`. -/
theorem Iso.indepMutualVisibilityNumber_corona_eq (e₁ : G ≃g G') (e₂ : H ≃g H') :
    indepMutualVisibilityNumber (G.corona H) = indepMutualVisibilityNumber (G'.corona H') :=
  Iso.indepMutualVisibilityNumber_eq (Iso.coronaCongr e₁ e₂)

end CoronaFormulas

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section ConcreteWitnesses

/-- Positive corona witness:
`mutualVisibilityNumber ((pathGraph 3).corona (⊥ : SimpleGraph (Fin 2))) = 6`. -/
theorem mutualVisibilityNumber_corona_pathGraph_three_bot_two :
    mutualVisibilityNumber ((pathGraph 3).corona (⊥ : SimpleGraph (Fin 2))) = 6 := by
  have hconn : (pathGraph 3).Connected := connected_pathGraph_add_one 2
  rw [Connected.mutualVisibilityNumber_corona hconn, Nat.card_fin, Nat.card_fin]

/-- Positive corona witness:
`indepMutualVisibilityNumber ((pathGraph 3).corona (⊥ : SimpleGraph (Fin 2))) = 6`. -/
theorem indepMutualVisibilityNumber_corona_pathGraph_three_bot_two :
    indepMutualVisibilityNumber ((pathGraph 3).corona (⊥ : SimpleGraph (Fin 2))) = 6 := by
  have hconn : (pathGraph 3).Connected := connected_pathGraph_add_one 2
  rw [Connected.indepMutualVisibilityNumber_corona_bot (by decide) hconn, Nat.card_fin]

/-- Non-tree, non-edgeless corona witness:
`mutualVisibilityNumber ((cycleGraph 4).corona (pathGraph 3)) = 12`. -/
theorem mutualVisibilityNumber_corona_cycleGraph_four_pathGraph_three :
    mutualVisibilityNumber ((cycleGraph 4).corona (pathGraph 3)) = 12 := by
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one
  rw [Connected.mutualVisibilityNumber_corona hconn, Nat.card_fin, Nat.card_fin]

/-- Non-tree corona witness for $\mu_{\mathrm{i}}$:
`indepMutualVisibilityNumber ((cycleGraph 4).corona (⊥ : SimpleGraph (Fin 2))) = 8`. -/
theorem indepMutualVisibilityNumber_corona_cycleGraph_four_bot_two :
    indepMutualVisibilityNumber ((cycleGraph 4).corona (⊥ : SimpleGraph (Fin 2))) = 8 := by
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one
  rw [Connected.indepMutualVisibilityNumber_corona_bot (by decide) hconn, Nat.card_fin]

/-- `[Nontrivial V]` sharpness witness: `(pathGraph 1).corona (⊤ : SimpleGraph (Fin 2))` is
complete (`K_3`), with `mutualVisibilityNumber = 3 ≠ 1 * 2`. -/
theorem mutualVisibilityNumber_corona_pathGraph_one_top_two_ne :
    mutualVisibilityNumber ((pathGraph 1).corona (⊤ : SimpleGraph (Fin 2))) = 3 ∧
      mutualVisibilityNumber ((pathGraph 1).corona (⊤ : SimpleGraph (Fin 2))) ≠
        Nat.card (Fin 1) * Nat.card (Fin 2) := by
  have htop : (pathGraph 1).corona (⊤ : SimpleGraph (Fin 2)) = ⊤ := by
    ext x y
    rcases x with u | ⟨u, i⟩ <;> rcases y with v | ⟨v, j⟩
    · have : u = v := Subsingleton.elim u v
      subst this; simp
    · simp [Subsingleton.elim u v]
    · simp [Subsingleton.elim u v]
    · simp [Subsingleton.elim u v]
  have hmv :
      mutualVisibilityNumber ((pathGraph 1).corona (⊤ : SimpleGraph (Fin 2))) = 3 := by
    rw [htop]
    refine le_antisymm ?_ ?_
    · simpa [Nat.card_sum, Nat.card_prod] using
        mutualVisibilityNumber_le_card (⊤ : SimpleGraph (Fin 1 ⊕ (Fin 1 × Fin 2)))
    · have hle := PaperLib.SimpleGraph.IsMutualVisibilitySet.ncard_le_mutualVisibilityNumber
        (isMutualVisibilitySet_top (V := Fin 1 ⊕ (Fin 1 × Fin 2)) Set.univ)
      simpa [Set.ncard_univ, Nat.card_sum, Nat.card_prod] using hle
  refine ⟨hmv, ?_⟩
  rw [hmv, Nat.card_fin, Nat.card_fin]
  decide

/-- `[Nontrivial V]` sharpness witness with `H = ⊥`:
`(pathGraph 1).corona (⊥ : SimpleGraph (Fin 1))` is isomorphic to `pathGraph 2 = K_2`, with
`mutualVisibilityNumber = 2 ≠ 1 * 1`. -/
theorem mutualVisibilityNumber_corona_pathGraph_one_bot_one_ne :
    mutualVisibilityNumber ((pathGraph 1).corona (⊥ : SimpleGraph (Fin 1))) = 2 ∧
      mutualVisibilityNumber ((pathGraph 1).corona (⊥ : SimpleGraph (Fin 1))) ≠
        Nat.card (Fin 1) * Nat.card (Fin 1) := by
  have hiso : (pathGraph 1).corona (⊥ : SimpleGraph (Fin 1)) ≃g (⊤ : SimpleGraph (Fin 2)) :=
    pathGraphOneCoronaBotFinOneIso.trans (by rw [pathGraph_two_eq_top])
  have hmv :
      mutualVisibilityNumber ((pathGraph 1).corona (⊥ : SimpleGraph (Fin 1))) = 2 := by
    rw [PaperLib.SimpleGraph.Iso.mutualVisibilityNumber_eq hiso]
    refine le_antisymm ?_ ?_
    · simpa using mutualVisibilityNumber_le_card (⊤ : SimpleGraph (Fin 2))
    · have hle := PaperLib.SimpleGraph.IsMutualVisibilitySet.ncard_le_mutualVisibilityNumber
        (isMutualVisibilitySet_top (V := Fin 2) Set.univ)
      simpa [Set.ncard_univ] using hle
  refine ⟨hmv, ?_⟩
  rw [hmv, Nat.card_fin]
  decide

/-- `[Nonempty W]` sharpness witness: `(pathGraph 2).corona (⊥ : SimpleGraph Empty)` is isomorphic
to `pathGraph 2 = K_2`, with `mutualVisibilityNumber = 2 ≠ 2 * 0`. -/
theorem mutualVisibilityNumber_corona_pathGraph_two_empty_ne :
    mutualVisibilityNumber ((pathGraph 2).corona (⊥ : SimpleGraph Empty)) = 2 ∧
      mutualVisibilityNumber ((pathGraph 2).corona (⊥ : SimpleGraph Empty)) ≠
        Nat.card (Fin 2) * Nat.card Empty := by
  let e : (pathGraph 2).corona (⊥ : SimpleGraph Empty) ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toFun := fun | .inl i => i | .inr p => p.2.elim
      invFun := Sum.inl
      left_inv := fun | .inl _ => rfl | .inr p => p.2.elim
      right_inv := fun _ => rfl
      map_rel_iff' := by
        intro x y
        rcases x with i | p
        · rcases y with j | q
          · simp [pathGraph_two_eq_top]
          · exact q.2.elim
        · exact p.2.elim }
  have hmv : mutualVisibilityNumber ((pathGraph 2).corona (⊥ : SimpleGraph Empty)) = 2 := by
    rw [PaperLib.SimpleGraph.Iso.mutualVisibilityNumber_eq e]
    refine le_antisymm ?_ ?_
    · simpa using mutualVisibilityNumber_le_card (⊤ : SimpleGraph (Fin 2))
    · have hle := PaperLib.SimpleGraph.IsMutualVisibilitySet.ncard_le_mutualVisibilityNumber
        (isMutualVisibilitySet_top (V := Fin 2) Set.univ)
      simpa [Set.ncard_univ] using hle
  refine ⟨hmv, ?_⟩
  simp [hmv]

/-- `G.Connected` sharpness witness: `(⊥ : SimpleGraph (Fin 2)).corona (⊥ : SimpleGraph (Fin 2))`
is disconnected (`K_{1,2} ⊔ K_{1,2}`), with `mutualVisibilityNumber = 2 ≠ 2 * 2`. -/
theorem mutualVisibilityNumber_corona_bot_two_bot_two_ne :
    mutualVisibilityNumber ((⊥ : SimpleGraph (Fin 2)).corona (⊥ : SimpleGraph (Fin 2))) = 2 ∧
      mutualVisibilityNumber ((⊥ : SimpleGraph (Fin 2)).corona (⊥ : SimpleGraph (Fin 2))) ≠
        Nat.card (Fin 2) * Nat.card (Fin 2) := by
  let G := (⊥ : SimpleGraph (Fin 2)).corona (⊥ : SimpleGraph (Fin 2))
  have hwalk_fst : ∀ {x y : Fin 2 ⊕ (Fin 2 × Fin 2)},
      G.Walk x y → Sum.elim id Prod.fst x = Sum.elim id Prod.fst y := by
    intro x y p
    induction p with
    | nil => rfl
    | @cons a b _ hab _ ih =>
      have hab' : Sum.elim id Prod.fst a = Sum.elim id Prod.fst b := by
        rcases a with u | ⟨u, i⟩ <;> rcases b with v | ⟨v, j⟩
        · exact False.elim hab
        · exact hab
        · exact hab
        · exact False.elim hab.2
      exact hab'.trans ih
  have hle : mutualVisibilityNumber G ≤ 2 := by
    rw [mutualVisibilityNumber_def]
    refine nat_sSup_le ?_
    rintro n ⟨S, rfl, hS⟩
    by_contra! hgt
    have hnot : ∀ a b : Fin 2 ⊕ (Fin 2 × Fin 2), a ∈ S → b ∈ S →
        Sum.elim id Prod.fst a = Sum.elim id Prod.fst b := fun a b ha hb ↦ by
      obtain ⟨p, _, _⟩ := hS ha hb
      exact hwalk_fst p
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let u₀ := Sum.elim id Prod.fst a₀
    let T : Set (Fin 2 ⊕ (Fin 2 × Fin 2)) :=
      {Sum.inl u₀, Sum.inr (u₀, (0 : Fin 2)), Sum.inr (u₀, (1 : Fin 2))}
    have hsub : (S : Set (Fin 2 ⊕ (Fin 2 × Fin 2))) ⊆ T := by
      intro x hx
      have hproj : Sum.elim id Prod.fst x = u₀ := hnot x a₀ hx ha₀
      rcases x with u | ⟨u, i⟩
      · obtain rfl : u = u₀ := hproj; simp [T]
      · obtain rfl : u = u₀ := hproj; fin_cases i <;> simp [T]
    have hT_le3 : T.ncard ≤ 3 :=
      (Set.ncard_insert_le _ _).trans
        (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans (by simp)) 1)
    have hcard_le3 : S.card ≤ 3 := by
      rw [← Set.ncard_coe_finset]
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hT_le3
    have heq3 : S.card = 3 := by omega
    have heq_set : (S : Set (Fin 2 ⊕ (Fin 2 × Fin 2))) = T :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_coe_finset, heq3]; exact hT_le3)
    have h0 : Sum.inr (u₀, (0 : Fin 2)) ∈ (S : Set (Fin 2 ⊕ (Fin 2 × Fin 2))) := by
      rw [heq_set]; simp [T]
    have h1 : Sum.inr (u₀, (1 : Fin 2)) ∈ (S : Set (Fin 2 ⊕ (Fin 2 × Fin 2))) := by
      rw [heq_set]; simp [T]
    have hinl : Sum.inl u₀ ∈ (S : Set (Fin 2 ⊕ (Fin 2 × Fin 2))) := by
      rw [heq_set]; simp [T]
    obtain ⟨p, hlen, hint⟩ := hS h0 h1
    have hed : G.edist (.inr (u₀, 0)) (.inr (u₀, 1)) = 2 :=
      edist_eq_two_iff.mpr ⟨by simp, by simp [G],
        ⟨.inl u₀, by simp [G, mem_commonNeighbors]⟩⟩
    obtain ⟨hlist, hmem⟩ := Walk.internalVertices_length_two (Nat.cast_injective (hlen.trans hed))
    rw [mem_commonNeighbors] at hmem
    have hmid : p.getVert 1 = Sum.inl u₀ := by
      rcases h : p.getVert 1 with v | ⟨v, j⟩
      · have hmv : (G.Adj (.inr (u₀, 0)) (.inl v)) := h ▸ hmem.1
        have heq : u₀ = v := hmv
        rw [heq]
      · have hmv : G.Adj (.inr (u₀, 0)) (.inr (v, j)) := h ▸ hmem.1
        exact False.elim hmv.2
    exact hint (p.getVert 1) (hlist ▸ List.mem_singleton_self _) (hmid ▸ hinl)
  have hge : 2 ≤ mutualVisibilityNumber G := by
    have hmv : G.IsMutualVisibilitySet ({Sum.inr (0, 0), Sum.inr (0, 1)} : Set _) := by
      rintro x y hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact G.isMutualVisible_self _ _
      · have hed : G.edist (.inr (0, 0)) (.inr (0, 1)) = 2 :=
          edist_eq_two_iff.mpr ⟨by decide, by simp [G],
            ⟨.inl 0, by simp [G, mem_commonNeighbors]⟩⟩
        exact ⟨Walk.cons (v := .inl 0) (by simp [G]) (Walk.cons (by simp [G]) Walk.nil),
          by simp [hed], by simp⟩
      · have hed : G.edist (.inr (0, 1)) (.inr (0, 0)) = 2 :=
          edist_eq_two_iff.mpr ⟨by decide, by simp [G],
            ⟨.inl 0, by simp [G, mem_commonNeighbors]⟩⟩
        exact ⟨Walk.cons (v := .inl 0) (by simp [G]) (Walk.cons (by simp [G]) Walk.nil),
          by simp [hed], by simp⟩
      · exact G.isMutualVisible_self _ _
    have hcard := PaperLib.SimpleGraph.IsMutualVisibilitySet.ncard_le_mutualVisibilityNumber hmv
    rwa [Set.ncard_pair (by decide)] at hcard
  have hmv : mutualVisibilityNumber G = 2 := le_antisymm hle hge
  refine ⟨hmv, ?_⟩
  rw [hmv, Nat.card_fin]
  decide

end ConcreteWitnesses

end PaperLib.SimpleGraph
