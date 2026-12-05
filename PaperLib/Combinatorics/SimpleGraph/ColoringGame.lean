module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Bodlaender–Brams Graph Coloring Game and Game Chromatic Numbers

Reusable foundations for the Bodlaender–Brams $k$-coloring game on `G : SimpleGraph V`
(`namespace PaperLib.SimpleGraph`): proper partial colorings, legal moves, inductive winning
predicates (`AliceWinsColoringGame`, `AliceWinsColoringGameBobStart`), extended-natural game
chromatic numbers (`gameChromaticNumber`, `bobStartGameChromaticNumber`, without false monotonicity
in $k$), the blocked-vertex obstruction, chromatic lower bound, maximum-degree upper bound,
strategy-invariant principles, isomorphism invariance, exact evaluations, and separation witnesses
on $K_{2,2}$.

## Main declarations

- Partial colorings & moves: `PaperLib.SimpleGraph.IsProperPartialColoring`,
  `PaperLib.SimpleGraph.IsProperPartialColoring.update_of_isLegalColorMove`,
  `PaperLib.SimpleGraph.IsLegalColorMove`,
  `PaperLib.SimpleGraph.exists_isLegalColorMove_of_card_lt`,
  `PaperLib.SimpleGraph.exists_isLegalColorMove_of_degree_lt`
- Game & chromatic numbers: `PaperLib.SimpleGraph.ColoringGameWin`,
  `PaperLib.SimpleGraph.coloringGameWin_true_iff`,
  `PaperLib.SimpleGraph.coloringGameWin_false_iff`, `PaperLib.SimpleGraph.AliceWinsColoringGame`,
  `PaperLib.SimpleGraph.AliceWinsColoringGameBobStart`, `PaperLib.SimpleGraph.gameChromaticNumber`,
  `PaperLib.SimpleGraph.bobStartGameChromaticNumber`,
  `PaperLib.SimpleGraph.gameChromaticNumber_le_of_aliceWins`,
  `PaperLib.SimpleGraph.le_gameChromaticNumber_iff`,
  `PaperLib.SimpleGraph.gameChromaticNumber_eq_of_aliceWins_of_forall_lt`,
  `PaperLib.SimpleGraph.bobStartGameChromaticNumber_le_of_aliceWins`,
  `PaperLib.SimpleGraph.le_bobStartGameChromaticNumber_iff`,
  `PaperLib.SimpleGraph.bobStartGameChromaticNumber_eq_of_aliceWins_of_forall_lt`
- Obstructions, bounds & invariants: `PaperLib.SimpleGraph.not_coloringGameWin_of_blocked`,
  `PaperLib.SimpleGraph.ColoringGameWin.colorable_of_isProperPartialColoring`,
  `PaperLib.SimpleGraph.AliceWinsColoringGame.colorable`,
  `PaperLib.SimpleGraph.AliceWinsColoringGameBobStart.colorable`,
  `PaperLib.SimpleGraph.chromaticNumber_le_gameChromaticNumber`,
  `PaperLib.SimpleGraph.chromaticNumber_le_bobStartGameChromaticNumber`,
  `PaperLib.SimpleGraph.coloringGameWin_of_forall_degree_lt`,
  `PaperLib.SimpleGraph.gameChromaticNumber_le_maxDegree_add_one`,
  `PaperLib.SimpleGraph.bobStartGameChromaticNumber_le_maxDegree_add_one`,
  `PaperLib.SimpleGraph.coloringGameWin_false_of_invariant`,
  `PaperLib.SimpleGraph.aliceWinsColoringGameBobStart_of_invariant`,
  `PaperLib.SimpleGraph.aliceWinsColoringGame_of_invariant`
- Isomorphisms, evaluations & witnesses: `PaperLib.SimpleGraph.Iso.coloringGameWin_iff`,
  `PaperLib.SimpleGraph.Iso.gameChromaticNumber_eq`,
  `PaperLib.SimpleGraph.Iso.bobStartGameChromaticNumber_eq`,
  `PaperLib.SimpleGraph.gameChromaticNumber_eq_zero_of_isEmpty`,
  `PaperLib.SimpleGraph.bobStartGameChromaticNumber_eq_zero_of_isEmpty`,
  `PaperLib.SimpleGraph.gameChromaticNumber_bot_of_nonempty`,
  `PaperLib.SimpleGraph.bobStartGameChromaticNumber_bot_of_nonempty`,
  `PaperLib.SimpleGraph.gameChromaticNumber_top`,
  `PaperLib.SimpleGraph.bobStartGameChromaticNumber_top`,
  `PaperLib.SimpleGraph.gameChromaticNumber_completeBipartiteGraph_two_two`,
  `PaperLib.SimpleGraph.bobStartGameChromaticNumber_completeBipartiteGraph_two_two`,
  `PaperLib.SimpleGraph.exists_chromaticNumber_lt_gameChromaticNumber`,
  `PaperLib.SimpleGraph.exists_bobStartGameChromaticNumber_lt_gameChromaticNumber`
-/

public section

open scoped Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Proper Partial Colorings and Legal Color Moves -/

section PartialColorings

variable {V : Type*} {k : ℕ}

/-- A partial $k$-coloring `c : V → Option (Fin k)` of `G` is **proper** if no two adjacent
vertices receive the same color. -/
@[expose]
def IsProperPartialColoring (G : SimpleGraph V) (c : V → Option (Fin k)) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → ∀ a : Fin k, c u = some a → c v ≠ some a

lemma isProperPartialColoring_def (G : SimpleGraph V) (c : V → Option (Fin k)) :
    IsProperPartialColoring G c =
      ∀ ⦃u v : V⦄, G.Adj u v → ∀ a : Fin k, c u = some a → c v ≠ some a := rfl

@[grind =]
lemma isProperPartialColoring_iff (G : SimpleGraph V) (c : V → Option (Fin k)) :
    IsProperPartialColoring G c ↔
      ∀ ⦃u v : V⦄, G.Adj u v → ∀ a : Fin k, c u = some a → c v ≠ some a := Iff.rfl

lemma isProperPartialColoring_empty (G : SimpleGraph V) {k : ℕ} :
    IsProperPartialColoring G (fun _ : V ↦ (none : Option (Fin k))) := by
  simp [isProperPartialColoring_iff]

lemma IsProperPartialColoring.symm {G : SimpleGraph V} {c : V → Option (Fin k)}
    (hc : IsProperPartialColoring G c) ⦃u v : V⦄ (huv : G.Adj u v) (a : Fin k)
    (hv : c v = some a) : c u ≠ some a := hc huv.symm a hv

lemma IsProperPartialColoring.mono_graph {G H : SimpleGraph V} {c : V → Option (Fin k)}
    (hc : IsProperPartialColoring G c) (hHG : H ≤ G) : IsProperPartialColoring H c :=
  fun _ _ hadj ↦ hc (hHG hadj)

/-- A full proper partial $k$-coloring promotes to a bundled `G.Coloring (Fin k)`. -/
def IsProperPartialColoring.toColoring {G : SimpleGraph V} {c : V → Option (Fin k)}
    (hc : IsProperPartialColoring G c) (hfull : ∀ v : V, (c v).isSome) : G.Coloring (Fin k) :=
  Coloring.mk (fun v ↦ (c v).get (hfull v)) fun {u v} huv heq ↦ by
    have hu : c u = some ((c u).get (hfull u)) := (Option.some_get (hfull u)).symm
    have hv : c v = some ((c u).get (hfull u)) := by
      rw [heq]; exact (Option.some_get (hfull v)).symm
    exact hc huv _ hu hv

lemma Coloring.isProperPartialColoring {G : SimpleGraph V} (C : G.Coloring (Fin k)) :
    IsProperPartialColoring G (fun v ↦ some (C v)) := fun _ _ huv a hu hv ↦ by
  simp only [Option.some.injEq] at hu hv; exact C.valid huv (hu.trans hv.symm)

/-- `(v, a)` is a **legal color move** at `c` in `G` if `c v = none` and no neighbor of `v` has
color `a`. -/
@[expose]
def IsLegalColorMove (G : SimpleGraph V) (c : V → Option (Fin k)) (v : V) (a : Fin k) : Prop :=
  c v = none ∧ ∀ u : V, G.Adj v u → c u ≠ some a

lemma isLegalColorMove_def (G : SimpleGraph V) (c : V → Option (Fin k)) (v : V) (a : Fin k) :
    IsLegalColorMove G c v a = (c v = none ∧ ∀ u : V, G.Adj v u → c u ≠ some a) := rfl

@[grind =]
lemma isLegalColorMove_iff (G : SimpleGraph V) (c : V → Option (Fin k)) (v : V) (a : Fin k) :
    IsLegalColorMove G c v a ↔ c v = none ∧ ∀ u : V, G.Adj v u → c u ≠ some a := Iff.rfl

lemma IsLegalColorMove.eq_none {G : SimpleGraph V} {c : V → Option (Fin k)} {v : V} {a : Fin k}
    (h : IsLegalColorMove G c v a) : c v = none := h.1

lemma IsLegalColorMove.adj_ne {G : SimpleGraph V} {c : V → Option (Fin k)} {v : V} {a : Fin k}
    (h : IsLegalColorMove G c v a) {u : V} (hvu : G.Adj v u) : c u ≠ some a := h.2 u hvu

lemma isLegalColorMove_empty (G : SimpleGraph V) (v : V) (a : Fin k) :
    IsLegalColorMove G (fun _ : V ↦ (none : Option (Fin k))) v a := by
  simp [isLegalColorMove_iff]

/-- Updating a proper partial coloring along a legal color move preserves properness. -/
lemma IsProperPartialColoring.update_of_isLegalColorMove [DecidableEq V]
    {G : SimpleGraph V} {c : V → Option (Fin k)} (hc : IsProperPartialColoring G c)
    {v : V} {a : Fin k} (hmove : IsLegalColorMove G c v a) :
    IsProperPartialColoring G (Function.update c v (some a)) := by
  intro x y hxy b hx hy
  by_cases hxv : x = v
  · subst hxv; simp only [Function.update_self, Option.some.injEq] at hx
    rw [Function.update_of_ne hxy.ne.symm] at hy; exact hmove.adj_ne hxy (hx ▸ hy)
  · rw [Function.update_of_ne hxv] at hx
    by_cases hyv : y = v
    · subst hyv; simp only [Function.update_self, Option.some.injEq] at hy
      exact hmove.adj_ne hxy.symm (hy ▸ hx)
    · rw [Function.update_of_ne hyv] at hy; exact hc hxy b hx hy

/-- The number of distinct colors appearing on neighbors of `v` is at most `G.degree v`. -/
lemma card_biUnion_toFinset_le_degree (G : SimpleGraph V) (c : V → Option (Fin k)) (v : V)
    [Fintype (G.neighborSet v)] :
    ((G.neighborFinset v).biUnion fun u ↦ (c u).toFinset).card ≤ G.degree v := by
  classical
  let used := (G.neighborFinset v).biUnion fun u ↦ (c u).toFinset
  have hpick : ∀ a ∈ used, ∃ u ∈ G.neighborFinset v, c u = some a := fun a ha ↦ by
    obtain ⟨u, hu, hua⟩ := Finset.mem_biUnion.mp ha; exact ⟨u, hu, by simpa using hua⟩
  let f : Fin k → V := fun a ↦ if ha : a ∈ used then (hpick a ha).choose else v
  rw [← G.card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn f (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_)
  · simp only [f]; split_ifs with h
    · exact Finset.mem_coe.mpr (hpick a h).choose_spec.1
    · exact absurd (Finset.mem_coe.mp ha) h
  · have hf : ∀ a ∈ (used : Set (Fin k)), c (f a) = some a := fun a ha ↦ by
      simp only [f]; split_ifs with h
      · exact (hpick a h).choose_spec.2
      · exact absurd (Finset.mem_coe.mp ha) h
    have h₁ := hf a₁ ha₁; have h₂ := hf a₂ ha₂; rw [heq] at h₁
    exact Option.some.inj (h₁.symm.trans h₂)

lemma exists_isLegalColorMove_of_exists_adj_ne {G : SimpleGraph V} {c : V → Option (Fin k)}
    {v : V} (hv : c v = none) (ha : ∃ a : Fin k, ∀ u : V, G.Adj v u → c u ≠ some a) :
    ∃ a : Fin k, IsLegalColorMove G c v a :=
  let ⟨a, h⟩ := ha; ⟨a, hv, h⟩

/-- If `c v = none` and fewer than `k` colors appear in `G.neighborFinset v`, `v` has a legal
color move. -/
lemma exists_isLegalColorMove_of_card_lt (G : SimpleGraph V) {c : V → Option (Fin k)}
    {v : V} [Fintype (G.neighborSet v)] (hv : c v = none)
    (hcard : ((G.neighborFinset v).biUnion fun u ↦ (c u).toFinset).card < k) :
    ∃ a : Fin k, IsLegalColorMove G c v a := by
  let used : Finset (Fin k) := (G.neighborFinset v).biUnion fun u ↦ (c u).toFinset
  have hne : (Finset.univ \ used).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    simp only [Finset.card_univ, Fintype.card_fin] at hle; exact (Nat.not_le_of_lt hcard) hle
  obtain ⟨a, ha⟩ := hne
  refine ⟨a, hv, fun u hvu hu ↦ (Finset.mem_sdiff.mp ha).2 ?_⟩
  exact Finset.mem_biUnion.mpr ⟨u, (G.mem_neighborFinset v u).mpr hvu, by simp [hu]⟩

/-- If `c v = none` and `G.degree v < k`, then `v` admits a legal color move in `Fin k`. -/
lemma exists_isLegalColorMove_of_degree_lt (G : SimpleGraph V) {c : V → Option (Fin k)}
    {v : V} [Fintype (G.neighborSet v)] (hv : c v = none) (hdeg : G.degree v < k) :
    ∃ a : Fin k, IsLegalColorMove G c v a :=
  exists_isLegalColorMove_of_card_lt G hv ((card_biUnion_toFinset_le_degree G c v).trans_lt hdeg)

end PartialColorings

/-! ### 2. Coloring Game Winning Predicates and Game Chromatic Numbers -/

section GameDefinitions

variable {V : Type*}

/-- Alice has a winning strategy in the $k$-coloring game on `G` from partial coloring `c` and
turn `turn` (`true` for Alice, `false` for Bob). In `bobStep`, Bob must have at least one legal
move so that a deadlocked uncolored board is a win for Bob. -/
inductive ColoringGameWin (G : SimpleGraph V) [DecidableEq V] (k : ℕ) :
    Bool → (V → Option (Fin k)) → Prop where
  | done {turn : Bool} {c : V → Option (Fin k)} (hfull : ∀ v, (c v).isSome) :
      ColoringGameWin G k turn c
  | aliceStep {c : V → Option (Fin k)} (v : V) (a : Fin k)
      (hmove : IsLegalColorMove G c v a)
      (hnext : ColoringGameWin G k false (Function.update c v (some a))) :
      ColoringGameWin G k true c
  | bobStep {c : V → Option (Fin k)}
      (hlegal : ∃ v a, IsLegalColorMove G c v a)
      (hnext : ∀ v a, IsLegalColorMove G c v a →
        ColoringGameWin G k true (Function.update c v (some a))) :
      ColoringGameWin G k false c

lemma coloringGameWin_true_iff [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (c : V → Option (Fin k)) :
    ColoringGameWin G k true c ↔ (∀ v, (c v).isSome) ∨ ∃ v a, IsLegalColorMove G c v a ∧
        ColoringGameWin G k false (Function.update c v (some a)) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases h with
    | done hf => exact Or.inl hf
    | aliceStep v a hm hn => exact Or.inr ⟨v, a, hm, hn⟩
  · rintro (hf | ⟨v, a, hm, hn⟩)
    exacts [ColoringGameWin.done hf, ColoringGameWin.aliceStep v a hm hn]

lemma coloringGameWin_false_iff [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (c : V → Option (Fin k)) :
    ColoringGameWin G k false c ↔ (∀ v, (c v).isSome) ∨ ((∃ v a, IsLegalColorMove G c v a) ∧
        ∀ v a, IsLegalColorMove G c v a →
          ColoringGameWin G k true (Function.update c v (some a))) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases h with
    | done hf => exact Or.inl hf
    | bobStep hl hn => exact Or.inr ⟨hl, hn⟩
  · rintro (hf | ⟨hl, hn⟩)
    exacts [ColoringGameWin.done hf, ColoringGameWin.bobStep hl hn]

/-- Alice wins the Alice-starts $k$-coloring game on `G` from the empty board. -/
def AliceWinsColoringGame (G : SimpleGraph V) (k : ℕ) : Prop :=
  by classical exact ColoringGameWin G k true (fun _ ↦ none)

/-- Alice wins the Bob-starts $k$-coloring game on `G` from the empty board. -/
def AliceWinsColoringGameBobStart (G : SimpleGraph V) (k : ℕ) : Prop :=
  by classical exact ColoringGameWin G k false (fun _ ↦ none)

lemma aliceWinsColoringGame_def [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    AliceWinsColoringGame G k = ColoringGameWin G k true (fun _ ↦ none) := by
  simp only [AliceWinsColoringGame]; congr 1

lemma aliceWinsColoringGame_iff [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    AliceWinsColoringGame G k ↔ ColoringGameWin G k true (fun _ ↦ none) :=
  (aliceWinsColoringGame_def G k).to_iff

lemma aliceWinsColoringGameBobStart_def [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    AliceWinsColoringGameBobStart G k = ColoringGameWin G k false (fun _ ↦ none) := by
  simp only [AliceWinsColoringGameBobStart]; congr 1

lemma aliceWinsColoringGameBobStart_iff [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    AliceWinsColoringGameBobStart G k ↔ ColoringGameWin G k false (fun _ ↦ none) :=
  (aliceWinsColoringGameBobStart_def G k).to_iff

/-- The **game chromatic number** $\chi_{\mathrm{g}}(G) \in \mathbb{N}_\infty$. -/
@[expose]
noncomputable def gameChromaticNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ k ∈ Set.ofPred (AliceWinsColoringGame G), (k : ℕ∞)

lemma gameChromaticNumber_def (G : SimpleGraph V) :
    gameChromaticNumber G = ⨅ k ∈ Set.ofPred (AliceWinsColoringGame G), (k : ℕ∞) := rfl

/-- The **Bob-start game chromatic number** $\chi_{\mathrm{g,Bob}}(G) \in \mathbb{N}_\infty$. -/
@[expose]
noncomputable def bobStartGameChromaticNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ k ∈ Set.ofPred (AliceWinsColoringGameBobStart G), (k : ℕ∞)

lemma bobStartGameChromaticNumber_def (G : SimpleGraph V) :
    bobStartGameChromaticNumber G =
      ⨅ k ∈ Set.ofPred (AliceWinsColoringGameBobStart G), (k : ℕ∞) := rfl

private lemma enat_biInf_eq_of_mem_of_forall_lt {P : ℕ → Prop} {k : ℕ} (hk : P k)
    (hlt : ∀ m : ℕ, m < k → ¬ P m) : (⨅ m ∈ Set.ofPred P, (m : ℕ∞)) = k :=
  le_antisymm (iInf₂_le k hk) <| by
    simp only [Set.mem_ofPred_eq, le_iInf_iff, Nat.cast_le]
    exact fun m hm ↦ not_lt.mp fun hmlt ↦ hlt m hmlt hm

private lemma mem_of_enat_biInf_eq {P : ℕ → Prop} {k : ℕ}
    (h : (⨅ m ∈ Set.ofPred P, (m : ℕ∞)) = k) : P k := by
  have hne : (⨅ m ∈ Set.ofPred P, (m : ℕ∞)) ≠ ⊤ := h ▸ ENat.natCast_ne_top k
  have hex : ∃ m : ℕ, P m := by by_contra! hall; exact hne (by simp [hall])
  have hcast : (⨅ m ∈ Set.ofPred P, (m : ℕ∞)) = ((sInf {m : ℕ | P m} : ℕ) : ℕ∞) :=
    (ENat.natCast_sInf hex).symm
  rw [hcast, Nat.cast_inj] at h; exact h ▸ Nat.sInf_mem hex

lemma gameChromaticNumber_le_of_aliceWins {G : SimpleGraph V} {k : ℕ}
    (h : AliceWinsColoringGame G k) : gameChromaticNumber G ≤ k := iInf₂_le k h

lemma le_gameChromaticNumber_iff {G : SimpleGraph V} {n : ℕ∞} :
    n ≤ gameChromaticNumber G ↔ ∀ k : ℕ, AliceWinsColoringGame G k → n ≤ k := by
  simp [gameChromaticNumber_def]

lemma gameChromaticNumber_eq_of_aliceWins_of_forall_lt {G : SimpleGraph V} {k : ℕ}
    (hk : AliceWinsColoringGame G k) (hlt : ∀ m : ℕ, m < k → ¬ AliceWinsColoringGame G m) :
    gameChromaticNumber G = k := enat_biInf_eq_of_mem_of_forall_lt hk hlt

lemma gameChromaticNumber_ne_top_iff_exists (G : SimpleGraph V) :
    gameChromaticNumber G ≠ ⊤ ↔ ∃ k : ℕ, AliceWinsColoringGame G k := by
  simp [gameChromaticNumber_def]

lemma aliceWinsColoringGame_of_gameChromaticNumber_eq {G : SimpleGraph V} {k : ℕ}
    (h : gameChromaticNumber G = k) : AliceWinsColoringGame G k := mem_of_enat_biInf_eq h

lemma bobStartGameChromaticNumber_le_of_aliceWins {G : SimpleGraph V} {k : ℕ}
    (h : AliceWinsColoringGameBobStart G k) : bobStartGameChromaticNumber G ≤ k := iInf₂_le k h

lemma le_bobStartGameChromaticNumber_iff {G : SimpleGraph V} {n : ℕ∞} :
    n ≤ bobStartGameChromaticNumber G ↔ ∀ k : ℕ, AliceWinsColoringGameBobStart G k → n ≤ k := by
  simp [bobStartGameChromaticNumber_def]

lemma bobStartGameChromaticNumber_eq_of_aliceWins_of_forall_lt {G : SimpleGraph V} {k : ℕ}
    (hk : AliceWinsColoringGameBobStart G k)
    (hlt : ∀ m : ℕ, m < k → ¬ AliceWinsColoringGameBobStart G m) :
    bobStartGameChromaticNumber G = k := enat_biInf_eq_of_mem_of_forall_lt hk hlt

lemma bobStartGameChromaticNumber_ne_top_iff_exists (G : SimpleGraph V) :
    bobStartGameChromaticNumber G ≠ ⊤ ↔ ∃ k : ℕ, AliceWinsColoringGameBobStart G k := by
  simp [bobStartGameChromaticNumber_def]

lemma aliceWinsColoringGameBobStart_of_bobStartGameChromaticNumber_eq {G : SimpleGraph V} {k : ℕ}
    (h : bobStartGameChromaticNumber G = k) : AliceWinsColoringGameBobStart G k :=
  mem_of_enat_biInf_eq h

end GameDefinitions

/-! ### 3. Blocked Vertices, Chromatic Lower Bound, and Maximum-Degree Upper Bound -/

section BoundsAndObstructions

variable {V : Type*}

private lemma blocked_update_preserves [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {c : V → Option (Fin k)} {w v : V} {a : Fin k} (hw : c w = none)
    (hblock : ∀ b : Fin k, ∃ u : V, G.Adj w u ∧ c u = some b) (hmove : IsLegalColorMove G c v a) :
    Function.update c v (some a) w = none ∧
      ∀ b : Fin k, ∃ u : V, G.Adj w u ∧ Function.update c v (some a) u = some b := by
  obtain ⟨u₀, hwu₀, hu₀⟩ := hblock a
  have hvw : v ≠ w := fun heq ↦ hmove.adj_ne (heq ▸ hwu₀) hu₀
  refine ⟨by rw [Function.update_of_ne hvw.symm, hw], fun b ↦ ?_⟩
  obtain ⟨u, hwu, hu⟩ := hblock b
  have hvu : v ≠ u := fun heq ↦ by have hnone := hmove.eq_none; simp [heq, hu] at hnone
  exact ⟨u, hwu, by rw [Function.update_of_ne hvu.symm, hu]⟩

/-- **Blocked-vertex criterion**: if `c w = none` and every color `a : Fin k` appears on some
neighbor of `w`, then `¬ ColoringGameWin G k turn c`. -/
theorem not_coloringGameWin_of_blocked [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {turn : Bool} {c : V → Option (Fin k)} {w : V} (hw : c w = none)
    (hblock : ∀ a : Fin k, ∃ u : V, G.Adj w u ∧ c u = some a) :
    ¬ ColoringGameWin G k turn c := by
  intro hwin
  induction hwin generalizing w with
  | @done turn c hfull => have hsome := hfull w; rw [hw] at hsome; simp at hsome
  | @aliceStep c v a hmove _ ih =>
    obtain ⟨hw', hblock'⟩ := blocked_update_preserves hw hblock hmove; exact ih hw' hblock'
  | @bobStep c hlegal _ ih =>
    obtain ⟨v, a, hmove⟩ := hlegal
    obtain ⟨hw', hblock'⟩ := blocked_update_preserves hw hblock hmove
    exact ih v a hmove hw' hblock'

lemma not_aliceWinsColoringGame_zero [Nonempty V] (G : SimpleGraph V) :
    ¬ AliceWinsColoringGame G 0 := by
  classical
  exact (aliceWinsColoringGame_iff G 0).not.mpr
    (not_coloringGameWin_of_blocked (w := Classical.arbitrary V) rfl fun a ↦ Fin.elim0 a)

lemma not_aliceWinsColoringGameBobStart_zero [Nonempty V] (G : SimpleGraph V) :
    ¬ AliceWinsColoringGameBobStart G 0 := by
  classical
  exact (aliceWinsColoringGameBobStart_iff G 0).not.mpr
    (not_coloringGameWin_of_blocked (w := Classical.arbitrary V) rfl fun a ↦ Fin.elim0 a)

/-- If `IsProperPartialColoring G c` and `ColoringGameWin G k turn c`, then `G.Colorable k`. -/
theorem ColoringGameWin.colorable_of_isProperPartialColoring [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {turn : Bool} {c : V → Option (Fin k)}
    (hwin : ColoringGameWin G k turn c) (hc : IsProperPartialColoring G c) :
    G.Colorable k := by
  induction hwin with
  | done hfull => exact ⟨hc.toColoring hfull⟩
  | aliceStep v a hmove _ ih => exact ih (hc.update_of_isLegalColorMove hmove)
  | bobStep hlegal _ ih =>
    obtain ⟨v, a, hmove⟩ := hlegal; exact ih v a hmove (hc.update_of_isLegalColorMove hmove)

/-- If Alice wins the Alice-starts $k$-coloring game on `G`, then `G.Colorable k`. -/
theorem AliceWinsColoringGame.colorable {G : SimpleGraph V} {k : ℕ}
    (h : AliceWinsColoringGame G k) : G.Colorable k := by
  classical
  exact ((aliceWinsColoringGame_iff G k).mp h).colorable_of_isProperPartialColoring
    (isProperPartialColoring_empty G)

/-- If Alice wins the Bob-starts $k$-coloring game on `G`, then `G.Colorable k`. -/
theorem AliceWinsColoringGameBobStart.colorable {G : SimpleGraph V} {k : ℕ}
    (h : AliceWinsColoringGameBobStart G k) : G.Colorable k := by
  classical
  exact ((aliceWinsColoringGameBobStart_iff G k).mp h).colorable_of_isProperPartialColoring
    (isProperPartialColoring_empty G)

/-- Ordinary chromatic number bounds `gameChromaticNumber G` from below. -/
theorem chromaticNumber_le_gameChromaticNumber (G : SimpleGraph V) :
    G.chromaticNumber ≤ gameChromaticNumber G :=
  le_gameChromaticNumber_iff.mpr fun _ hk ↦ hk.colorable.chromaticNumber_le

/-- Ordinary chromatic number bounds `bobStartGameChromaticNumber G` from below. -/
theorem chromaticNumber_le_bobStartGameChromaticNumber (G : SimpleGraph V) :
    G.chromaticNumber ≤ bobStartGameChromaticNumber G :=
  le_bobStartGameChromaticNumber_iff.mpr fun _ hk ↦ hk.colorable.chromaticNumber_le

private lemma card_uncolored_update_lt [Fintype V] [DecidableEq V] {k : ℕ}
    {c : V → Option (Fin k)} {v : V} (hv : c v = none) (a : Fin k) :
    #{u : V | Function.update c v (some a) u = none} < #{u : V | c u = none} := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    by_cases huv : u = v
    · subst huv; simp at hu
    · rwa [Function.update_of_ne huv] at hu
  · have hmem : v ∈ ({u : V | c u = none} : Finset V) := by simp [hv]
    rw [← heq] at hmem; simp at hmem

/-- **Greedy maximum-degree winning theorem**: if `∀ v, G.degree v < k`, then Alice wins from
every partial coloring `c` and either turn. -/
theorem coloringGameWin_of_forall_degree_lt [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hdeg : ∀ v : V, G.degree v < k) (turn : Bool)
    (c : V → Option (Fin k)) : ColoringGameWin G k turn c := by
  suffices h : ∀ n : ℕ, ∀ (t : Bool) (c' : V → Option (Fin k)),
      #{u : V | c' u = none} = n → ColoringGameWin G k t c' from h _ turn c rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t c' hcard; by_cases hfull : ∀ v : V, (c' v).isSome
    · exact ColoringGameWin.done hfull
    · push Not at hfull; obtain ⟨v₀, hv₀⟩ := hfull
      have hv₀_none : c' v₀ = none := Option.not_isSome_iff_eq_none.mp hv₀
      obtain ⟨a₀, hmove₀⟩ := exists_isLegalColorMove_of_degree_lt G hv₀_none (hdeg v₀)
      cases t with
      | true =>
        refine ColoringGameWin.aliceStep v₀ a₀ hmove₀ (ih _ ?_ false _ rfl)
        rw [← hcard]; exact card_uncolored_update_lt hv₀_none a₀
      | false =>
        refine ColoringGameWin.bobStep ⟨v₀, a₀, hmove₀⟩ fun v a hmove ↦ ih _ ?_ true _ rfl
        rw [← hcard]; exact card_uncolored_update_lt hmove.eq_none a

/-- If `∀ v, G.degree v < k`, then `AliceWinsColoringGame G k`. -/
theorem aliceWinsColoringGame_of_forall_degree_lt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hdeg : ∀ v : V, G.degree v < k) :
    AliceWinsColoringGame G k := by
  classical
  exact (aliceWinsColoringGame_iff G k).mpr
    (coloringGameWin_of_forall_degree_lt hdeg true (fun _ ↦ none))

/-- If `∀ v, G.degree v < k`, then `AliceWinsColoringGameBobStart G k`. -/
theorem aliceWinsColoringGameBobStart_of_forall_degree_lt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hdeg : ∀ v : V, G.degree v < k) :
    AliceWinsColoringGameBobStart G k := by
  classical
  exact (aliceWinsColoringGameBobStart_iff G k).mpr
    (coloringGameWin_of_forall_degree_lt hdeg false (fun _ ↦ none))

/-- Maximum-degree upper bound: `gameChromaticNumber G ≤ G.maxDegree + 1`. -/
theorem gameChromaticNumber_le_maxDegree_add_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : gameChromaticNumber G ≤ G.maxDegree + 1 := by
  have hwin := aliceWinsColoringGame_of_forall_degree_lt (G := G) (k := G.maxDegree + 1)
    fun v ↦ Nat.lt_succ_of_le (G.degree_le_maxDegree v)
  simpa [Nat.cast_add, Nat.cast_one] using gameChromaticNumber_le_of_aliceWins hwin

/-- Maximum-degree upper bound: `bobStartGameChromaticNumber G ≤ G.maxDegree + 1`. -/
theorem bobStartGameChromaticNumber_le_maxDegree_add_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : bobStartGameChromaticNumber G ≤ G.maxDegree + 1 := by
  have hwin := aliceWinsColoringGameBobStart_of_forall_degree_lt (G := G) (k := G.maxDegree + 1)
    fun v ↦ Nat.lt_succ_of_le (G.degree_le_maxDegree v)
  simpa [Nat.cast_add, Nat.cast_one] using bobStartGameChromaticNumber_le_of_aliceWins hwin

/-- Every finite graph satisfies `gameChromaticNumber G ≤ Fintype.card V`. -/
theorem gameChromaticNumber_le_card [Fintype V] (G : SimpleGraph V) :
    gameChromaticNumber G ≤ Fintype.card V := by
  classical
  exact gameChromaticNumber_le_of_aliceWins
    (aliceWinsColoringGame_of_forall_degree_lt fun v ↦ G.degree_lt_card_verts v)

/-- Every finite graph satisfies `bobStartGameChromaticNumber G ≤ Fintype.card V`. -/
theorem bobStartGameChromaticNumber_le_card [Fintype V] (G : SimpleGraph V) :
    bobStartGameChromaticNumber G ≤ Fintype.card V := by
  classical
  exact bobStartGameChromaticNumber_le_of_aliceWins
    (aliceWinsColoringGameBobStart_of_forall_degree_lt fun v ↦ G.degree_lt_card_verts v)

end BoundsAndObstructions

/-! ### 4. Strategy-Invariant Principles -/

section StrategyInvariants

variable {V : Type*}

/-- **Bob-turn strategy-invariant principle**: if `Inv c` holds and from any incomplete state
satisfying `Inv`, Bob has a legal move and after any legal Bob move either the board becomes full
or Alice has a legal reply restoring `Inv`, then `ColoringGameWin G k false c`. -/
theorem coloringGameWin_false_of_invariant [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} (Inv : (V → Option (Fin k)) → Prop) {c : V → Option (Fin k)} (hc : Inv c)
    (hstep : ∀ c', Inv c' → (∃ v, c' v = none) →
      (∃ v a, IsLegalColorMove G c' v a) ∧
      ∀ v a, IsLegalColorMove G c' v a →
        (∀ w, (Function.update c' v (some a) w).isSome) ∨
        ∃ v' a', IsLegalColorMove G (Function.update c' v (some a)) v' a' ∧
          Inv (Function.update (Function.update c' v (some a)) v' (some a'))) :
    ColoringGameWin G k false c := by
  cases nonempty_fintype V
  suffices h : ∀ n : ℕ, ∀ c' : V → Option (Fin k), #{u : V | c' u = none} = n → Inv c' →
      ColoringGameWin G k false c' from h _ c rfl hc
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c' hcard hc'; by_cases hfull : ∀ w : V, (c' w).isSome
    · exact ColoringGameWin.done hfull
    · push Not at hfull; obtain ⟨u₀, hu₀⟩ := hfull
      obtain ⟨hlegal, hresp⟩ := hstep c' hc' ⟨u₀, Option.not_isSome_iff_eq_none.mp hu₀⟩
      refine ColoringGameWin.bobStep hlegal fun v a hva ↦ ?_
      rcases hresp v a hva with hfull₁ | ⟨v', a', hmove', hinv'⟩
      · exact ColoringGameWin.done hfull₁
      · refine ColoringGameWin.aliceStep v' a' hmove' (ih _ ?_ _ rfl hinv')
        rw [← hcard]
        exact (card_uncolored_update_lt hmove'.eq_none a').trans
          (card_uncolored_update_lt hva.eq_none a)

/-- **Bob-start strategy-invariant principle**: specialization of
`PaperLib.SimpleGraph.coloringGameWin_false_of_invariant` to `fun _ ↦ none`. -/
theorem aliceWinsColoringGameBobStart_of_invariant [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (Inv : (V → Option (Fin k)) → Prop)
    (hinit : Inv (fun _ ↦ none))
    (hstep : ∀ c, Inv c → (∃ v, c v = none) →
      (∃ v a, IsLegalColorMove G c v a) ∧
      ∀ v a, IsLegalColorMove G c v a →
        (∀ w, (Function.update c v (some a) w).isSome) ∨
        ∃ v' a', IsLegalColorMove G (Function.update c v (some a)) v' a' ∧
          Inv (Function.update (Function.update c v (some a)) v' (some a'))) :
    AliceWinsColoringGameBobStart G k :=
  (aliceWinsColoringGameBobStart_iff G k).mpr (coloringGameWin_false_of_invariant Inv hinit hstep)

/-- **Alice-start strategy-invariant principle**: if either `V` is empty or Alice has an opening
move `(v₀, a₀)` that completes the board or establishes `Inv` satisfying `hstep`, then
`AliceWinsColoringGame G k`. -/
theorem aliceWinsColoringGame_of_invariant [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} (Inv : (V → Option (Fin k)) → Prop)
    (hfirst : IsEmpty V ∨
      ∃ (v₀ : V) (a₀ : Fin k),
        (∀ w, (Function.update (fun _ : V ↦ (none : Option (Fin k))) v₀ (some a₀) w).isSome) ∨
          Inv (Function.update (fun _ : V ↦ (none : Option (Fin k))) v₀ (some a₀)))
    (hstep : ∀ c, Inv c → (∃ v, c v = none) →
      (∃ v a, IsLegalColorMove G c v a) ∧
      ∀ v a, IsLegalColorMove G c v a →
        (∀ w, (Function.update c v (some a) w).isSome) ∨
        ∃ v' a', IsLegalColorMove G (Function.update c v (some a)) v' a' ∧
          Inv (Function.update (Function.update c v (some a)) v' (some a'))) :
    AliceWinsColoringGame G k := by
  rw [aliceWinsColoringGame_iff G k]
  rcases hfirst with hEmpty | ⟨v₀, a₀, hfull | hinv⟩
  · exact ColoringGameWin.done fun v ↦ isEmptyElim v
  · exact ColoringGameWin.aliceStep v₀ a₀ (isLegalColorMove_empty G v₀ a₀)
      (ColoringGameWin.done hfull)
  · exact ColoringGameWin.aliceStep v₀ a₀ (isLegalColorMove_empty G v₀ a₀)
      (coloringGameWin_false_of_invariant Inv hinv hstep)

end StrategyInvariants

/-! ### 5. Graph Isomorphism Invariance -/

section IsoInvariance

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

lemma Iso.isProperPartialColoring_iff (e : G ≃g H) {k : ℕ} (c : W → Option (Fin k)) :
    IsProperPartialColoring G (c ∘ e) ↔ IsProperPartialColoring H c := by
  refine ⟨fun h x y hxy a hx ↦ ?_, fun h u v huv a hu ↦ h (e.map_rel_iff.mpr huv) a hu⟩
  have h' := h (e.symm.map_rel_iff.mpr hxy) a (by simpa using hx); simpa using h'

lemma Iso.isLegalColorMove_iff (e : G ≃g H) {k : ℕ} (c : W → Option (Fin k))
    (v : V) (a : Fin k) :
    IsLegalColorMove G (c ∘ e) v a ↔ IsLegalColorMove H c (e v) a := by
  refine and_congr Iff.rfl ⟨fun h u hvu ↦ ?_, fun h u huv ↦ h (e u) (e.map_rel_iff.mpr huv)⟩
  have h' := h (e.symm u) (e.symm_apply_apply v ▸ e.symm.map_rel_iff.mpr hvu); simpa using h'

private lemma update_comp_symm_eq [DecidableEq V] [DecidableEq W] (e : G ≃g H) {β : Type*}
    (c : V → β) (v : V) (b : β) :
    Function.update (c ∘ e.symm) (e v) b = Function.update c v b ∘ e.symm := by
  ext w; by_cases hw : w = e v
  · subst hw; simp
  · have hsw : e.symm w ≠ v := fun h ↦ hw (e.toEquiv.symm_apply_eq.mp h)
    simp [Function.update_of_ne hw, Function.update_of_ne hsw]

private lemma Iso.coloringGameWin_map [DecidableEq V] [DecidableEq W] (e : G ≃g H) {k : ℕ}
    {turn : Bool} {c : V → Option (Fin k)} (hwin : ColoringGameWin G k turn c) :
    ColoringGameWin H k turn (c ∘ e.symm) := by
  induction hwin with
  | done hfull => exact ColoringGameWin.done fun w ↦ hfull (e.symm w)
  | @aliceStep c v a hmove _ ih =>
    have hc : (c ∘ e.symm) ∘ e = c := funext fun x ↦ by simp
    have hmove' : IsLegalColorMove H (c ∘ e.symm) (e v) a := by
      rw [← Iso.isLegalColorMove_iff e (c ∘ e.symm) v a, hc]; exact hmove
    refine ColoringGameWin.aliceStep (e v) a hmove' ?_
    rw [update_comp_symm_eq e c v (some a)]; exact ih
  | @bobStep c hlegal _ ih =>
    have hc : (c ∘ e.symm) ∘ e = c := funext fun x ↦ by simp
    obtain ⟨v₀, a₀, hmove₀⟩ := hlegal
    have hmove₀' : IsLegalColorMove H (c ∘ e.symm) (e v₀) a₀ := by
      rw [← Iso.isLegalColorMove_iff e (c ∘ e.symm) v₀ a₀, hc]; exact hmove₀
    refine ColoringGameWin.bobStep ⟨e v₀, a₀, hmove₀'⟩ fun w a hmovew ↦ ?_
    have hmove_v : IsLegalColorMove G c (e.symm w) a := by
      have hw := (Iso.isLegalColorMove_iff e (c ∘ e.symm) (e.symm w) a).mpr (by simpa using hmovew)
      rwa [hc] at hw
    have hupd : Function.update (c ∘ e.symm) w (some a) =
        Function.update c (e.symm w) (some a) ∘ e.symm := by
      simpa using update_comp_symm_eq e c (e.symm w) (some a)
    rw [hupd]; exact ih (e.symm w) a hmove_v

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.ColoringGameWin` via pullback
`c ∘ e`. -/
theorem Iso.coloringGameWin_iff [DecidableEq V] [DecidableEq W] (e : G ≃g H) (k : ℕ)
    (turn : Bool) (c : W → Option (Fin k)) :
    ColoringGameWin G k turn (c ∘ e) ↔ ColoringGameWin H k turn c := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := Iso.coloringGameWin_map e h
    have hc : (c ∘ e) ∘ e.symm = c := funext fun w ↦ by simp
    rwa [hc] at h'
  · simpa using Iso.coloringGameWin_map e.symm h

/-- Graph isomorphisms preserve Alice-start winning states. -/
theorem Iso.aliceWinsColoringGame_iff (e : G ≃g H) (k : ℕ) :
    AliceWinsColoringGame G k ↔ AliceWinsColoringGame H k := by
  classical
  rw [PaperLib.SimpleGraph.aliceWinsColoringGame_iff G k,
    PaperLib.SimpleGraph.aliceWinsColoringGame_iff H k]
  exact Iso.coloringGameWin_iff e k true (fun _ ↦ none)

/-- Graph isomorphisms preserve Bob-start winning states. -/
theorem Iso.aliceWinsColoringGameBobStart_iff (e : G ≃g H) (k : ℕ) :
    AliceWinsColoringGameBobStart G k ↔ AliceWinsColoringGameBobStart H k := by
  classical
  rw [PaperLib.SimpleGraph.aliceWinsColoringGameBobStart_iff G k,
    PaperLib.SimpleGraph.aliceWinsColoringGameBobStart_iff H k]
  exact Iso.coloringGameWin_iff e k false (fun _ ↦ none)

/-- Graph isomorphisms preserve `gameChromaticNumber`. -/
theorem Iso.gameChromaticNumber_eq (e : G ≃g H) :
    gameChromaticNumber G = gameChromaticNumber H := by
  simp only [gameChromaticNumber_def, Set.mem_ofPred_eq, Iso.aliceWinsColoringGame_iff e]

/-- Graph isomorphisms preserve `bobStartGameChromaticNumber`. -/
theorem Iso.bobStartGameChromaticNumber_eq (e : G ≃g H) :
    bobStartGameChromaticNumber G = bobStartGameChromaticNumber H := by
  simp only [bobStartGameChromaticNumber_def, Set.mem_ofPred_eq,
    Iso.aliceWinsColoringGameBobStart_iff e]

end IsoInvariance

/-! ### 6. Exact Evaluations and Infinite Graphs -/

section ExactEvaluations

variable {V : Type*}

lemma aliceWinsColoringGame_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    AliceWinsColoringGame G k := by
  classical
  exact (aliceWinsColoringGame_iff G k).mpr (ColoringGameWin.done fun v ↦ isEmptyElim v)

lemma aliceWinsColoringGameBobStart_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    AliceWinsColoringGameBobStart G k := by
  classical
  exact (aliceWinsColoringGameBobStart_iff G k).mpr (ColoringGameWin.done fun v ↦ isEmptyElim v)

/-- On an empty vertex type, `gameChromaticNumber G = 0`. -/
@[simp] theorem gameChromaticNumber_eq_zero_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    gameChromaticNumber G = 0 := nonpos_iff_eq_zero.mp <| by
  simpa using gameChromaticNumber_le_of_aliceWins (aliceWinsColoringGame_of_isEmpty G 0)

/-- On an empty vertex type, `bobStartGameChromaticNumber G = 0`. -/
@[simp] theorem bobStartGameChromaticNumber_eq_zero_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    bobStartGameChromaticNumber G = 0 := nonpos_iff_eq_zero.mp <| by
  simpa using bobStartGameChromaticNumber_le_of_aliceWins
    (aliceWinsColoringGameBobStart_of_isEmpty G 0)

@[simp] theorem gameChromaticNumber_eq_zero_iff (G : SimpleGraph V) :
    gameChromaticNumber G = 0 ↔ IsEmpty V :=
  ⟨fun h ↦ colorable_zero_iff.mp (aliceWinsColoringGame_of_gameChromaticNumber_eq h).colorable,
   fun _ ↦ gameChromaticNumber_eq_zero_of_isEmpty G⟩

@[simp] theorem bobStartGameChromaticNumber_eq_zero_iff (G : SimpleGraph V) :
    bobStartGameChromaticNumber G = 0 ↔ IsEmpty V :=
  ⟨fun h ↦ colorable_zero_iff.mp
    (aliceWinsColoringGameBobStart_of_bobStartGameChromaticNumber_eq h).colorable,
   fun _ ↦ bobStartGameChromaticNumber_eq_zero_of_isEmpty G⟩

/-- On a finite nonempty vertex type, `gameChromaticNumber (⊥ : SimpleGraph V) = 1`. -/
theorem gameChromaticNumber_bot_of_nonempty [Finite V] [Nonempty V] :
    gameChromaticNumber (⊥ : SimpleGraph V) = 1 := by
  cases nonempty_fintype V; refine le_antisymm ?_ ?_
  · simpa using gameChromaticNumber_le_of_aliceWins
      (aliceWinsColoringGame_of_forall_degree_lt (G := (⊥ : SimpleGraph V)) (k := 1) (by simp))
  · simpa [chromaticNumber_bot] using chromaticNumber_le_gameChromaticNumber (⊥ : SimpleGraph V)

/-- On a finite nonempty vertex type, `bobStartGameChromaticNumber (⊥ : SimpleGraph V) = 1`. -/
theorem bobStartGameChromaticNumber_bot_of_nonempty [Finite V] [Nonempty V] :
    bobStartGameChromaticNumber (⊥ : SimpleGraph V) = 1 := by
  cases nonempty_fintype V; refine le_antisymm ?_ ?_
  · simpa using bobStartGameChromaticNumber_le_of_aliceWins
      (aliceWinsColoringGameBobStart_of_forall_degree_lt
        (G := (⊥ : SimpleGraph V)) (k := 1) (by simp))
  · simpa [chromaticNumber_bot] using
      chromaticNumber_le_bobStartGameChromaticNumber (⊥ : SimpleGraph V)

/-- On a finite vertex type, `gameChromaticNumber (⊤ : SimpleGraph V) = Fintype.card V`. -/
@[simp] theorem gameChromaticNumber_top [Fintype V] :
    gameChromaticNumber (⊤ : SimpleGraph V) = Fintype.card V :=
  le_antisymm (gameChromaticNumber_le_card (⊤ : SimpleGraph V)) (by
    simpa [chromaticNumber_top] using chromaticNumber_le_gameChromaticNumber (⊤ : SimpleGraph V))

/-- On a finite vertex type,
`bobStartGameChromaticNumber (⊤ : SimpleGraph V) = Fintype.card V`. -/
@[simp] theorem bobStartGameChromaticNumber_top [Fintype V] :
    bobStartGameChromaticNumber (⊤ : SimpleGraph V) = Fintype.card V :=
  le_antisymm (bobStartGameChromaticNumber_le_card (⊤ : SimpleGraph V)) (by
    simpa [chromaticNumber_top] using
      chromaticNumber_le_bobStartGameChromaticNumber (⊤ : SimpleGraph V))

private lemma finite_support_update_subset {V : Type*} [DecidableEq V] {k : ℕ}
    {c : V → Option (Fin k)} (v : V) (a : Fin k) (hfin : ({w : V | (c w).isSome}).Finite) :
    ({w : V | (Function.update c v (some a) w).isSome}).Finite :=
  (hfin.insert v).subset fun w hw ↦ if hwv : w = v then Or.inl hwv
    else Or.inr (by simpa [Function.update_of_ne hwv] using hw)

private lemma not_coloringGameWin_of_finite_support [DecidableEq V] [Infinite V]
    {G : SimpleGraph V} {k : ℕ} {turn : Bool} {c : V → Option (Fin k)}
    (hfin : ({v : V | (c v).isSome}).Finite) : ¬ ColoringGameWin G k turn c := by
  intro hwin; induction hwin with
  | @done turn c hfull =>
    have huniv : ({v : V | (c v).isSome} : Set V) = Set.univ := Set.eq_univ_of_forall hfull
    rw [huniv] at hfin; exact Set.infinite_univ hfin
  | @aliceStep c v a _ _ ih => exact ih (finite_support_update_subset v a hfin)
  | @bobStep c hlegal _ ih =>
    obtain ⟨v, a, hmove⟩ := hlegal; exact ih v a hmove (finite_support_update_subset v a hfin)

/-- On an infinite vertex type, Alice cannot win the finite-turn coloring game for any `k`. -/
theorem not_aliceWinsColoringGame_of_infinite [Infinite V] (G : SimpleGraph V) (k : ℕ) :
    ¬ AliceWinsColoringGame G k := by
  classical
  rw [aliceWinsColoringGame_iff G k]
  exact not_coloringGameWin_of_finite_support (by simp)

/-- On an infinite vertex type, Alice cannot win the Bob-starts finite-turn coloring game. -/
theorem not_aliceWinsColoringGameBobStart_of_infinite [Infinite V] (G : SimpleGraph V) (k : ℕ) :
    ¬ AliceWinsColoringGameBobStart G k := by
  classical
  rw [aliceWinsColoringGameBobStart_iff G k]
  exact not_coloringGameWin_of_finite_support (by simp)

@[simp] theorem gameChromaticNumber_eq_top_of_infinite [Infinite V] (G : SimpleGraph V) :
    gameChromaticNumber G = ⊤ := by
  simp [gameChromaticNumber_def, not_aliceWinsColoringGame_of_infinite G]

@[simp] theorem bobStartGameChromaticNumber_eq_top_of_infinite [Infinite V] (G : SimpleGraph V) :
    bobStartGameChromaticNumber G = ⊤ := by
  simp [bobStartGameChromaticNumber_def, not_aliceWinsColoringGameBobStart_of_infinite G]

end ExactEvaluations

/-! ### 7. Concrete Separation Witnesses -/

section Witnesses

private def k22Swap :
    completeBipartiteGraph (Fin 2) (Fin 2) ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toEquiv := Equiv.sumComm (Fin 2) (Fin 2)
  map_rel_iff' {u v} := by rcases u with i | j <;> rcases v with i' | j' <;> simp

private lemma k22_not_win_after_inl (i a : Fin 2) :
    ¬ ColoringGameWin (completeBipartiteGraph (Fin 2) (Fin 2)) 2 false
      (Function.update (fun _ ↦ none) (.inl i) (some a)) := by
  rw [coloringGameWin_false_iff]; rintro (hfull | ⟨_, hnext⟩)
  · have := hfull (.inr 0); simp at this
  · have hne : i + 1 ≠ i := by fin_cases i <;> decide
    have hmove : IsLegalColorMove (completeBipartiteGraph (Fin 2) (Fin 2))
        (Function.update (fun _ ↦ none) (.inl i) (some a)) (.inl (i + 1)) (a + 1) :=
      ⟨by simp [Sum.inl_injective.ne hne], fun u hu ↦ by rcases u with i' | j' <;> simp at hu ⊢⟩
    refine not_coloringGameWin_of_blocked (w := .inr 0) (by simp) (fun b ↦ ?_) (hnext _ _ hmove)
    rcases (by fin_cases a <;> fin_cases b <;> decide : b = a ∨ b = a + 1) with rfl | rfl
    · exact ⟨.inl i, by simp, by simp [Sum.inl_injective.ne hne.symm]⟩
    · exact ⟨.inl (i + 1), by simp, by simp⟩

/-- Alice loses the Alice-starts $2$-coloring game on $K_{2,2}$ by the blocked-vertex criterion. -/
theorem not_aliceWinsColoringGame_completeBipartiteGraph_two_two :
    ¬ AliceWinsColoringGame (completeBipartiteGraph (Fin 2) (Fin 2)) 2 := by
  rw [aliceWinsColoringGame_iff, coloringGameWin_true_iff]
  rintro (hfull | ⟨v, a, _, hnext⟩)
  · have := hfull (.inl 0); simp at this
  · rcases v with i | j
    · exact k22_not_win_after_inl i a hnext
    · have h' := (Iso.coloringGameWin_iff k22Swap 2 false
        (Function.update (fun _ ↦ none) (.inr j) (some a))).mpr hnext
      have heq : (Function.update (fun _ : Fin 2 ⊕ Fin 2 ↦ (none : Option (Fin 2)))
          (.inr j) (some a)) ∘ k22Swap = Function.update (fun _ ↦ none) (.inl j) (some a) := by
        ext x; rcases x with i' | j' <;> simp [k22Swap, Function.update_apply]
      rw [heq] at h'; exact k22_not_win_after_inl j a h'

/-- Exact game chromatic number of $K_{2,2}$: `gameChromaticNumber (K_{2,2}) = 3`. -/
theorem gameChromaticNumber_completeBipartiteGraph_two_two :
    gameChromaticNumber (completeBipartiteGraph (Fin 2) (Fin 2)) = 3 := by
  let _ : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj := Classical.decRel _
  have hdeg : ∀ v : Fin 2 ⊕ Fin 2, (completeBipartiteGraph (Fin 2) (Fin 2)).degree v < 3 := by
    intro v; rw [← card_neighborFinset_eq_degree]
    have hle : #((completeBipartiteGraph (Fin 2) (Fin 2)).neighborFinset v) ≤ 2 := by
      rcases v with i | j
      · exact (Finset.card_le_card (t := {.inr 0, .inr 1}) fun x hx ↦ by
          rcases x with i' | j' <;> [simp at hx; fin_cases j' <;> simp]).trans Finset.card_le_two
      · exact (Finset.card_le_card (t := {.inl 0, .inl 1}) fun x hx ↦ by
          rcases x with i' | j' <;> [fin_cases i' <;> simp; simp at hx]).trans Finset.card_le_two
    omega
  have hle : gameChromaticNumber (completeBipartiteGraph (Fin 2) (Fin 2)) ≤ 3 := by
    simpa using gameChromaticNumber_le_of_aliceWins (aliceWinsColoringGame_of_forall_degree_lt hdeg)
  refine le_antisymm hle (le_gameChromaticNumber_iff.mpr fun k hk ↦ ?_)
  have h2 : (2 : ℕ∞) ≤ k := by
    simpa [CompleteBipartiteGraph.chromaticNumber] using hk.colorable.chromaticNumber_le
  rcases Nat.eq_or_lt_of_le (ENat.natCast_le_natCast.mp h2) with rfl | hgt
  · exact False.elim (not_aliceWinsColoringGame_completeBipartiteGraph_two_two hk)
  · exact Nat.cast_le.mpr hgt

private lemma k22_bob_half_win {c : Fin 2 ⊕ Fin 2 → Option (Fin 2)} {a : Fin 2}
    (hL : ∀ i : Fin 2, c (.inl i) = some a) (hR : ∀ j : Fin 2, c (.inr j) = none) :
    ColoringGameWin (completeBipartiteGraph (Fin 2) (Fin 2)) 2 false c := by
  have hne_col : a ≠ a + 1 := by fin_cases a <;> decide
  refine ColoringGameWin.bobStep ⟨.inr 0, a + 1, hR 0, fun u hu ↦ by
      rcases u with i | j <;> [rw [hL i]; simp at hu]
      exact fun h ↦ hne_col (Option.some.inj h)⟩ fun v b hvb ↦ ?_
  rcases v with i | j
  · simp [isLegalColorMove_iff, hL i] at hvb
  · have hb : b = a + 1 := by
      have hadj := hvb.adj_ne (u := .inl 0) (by simp); rw [hL 0] at hadj
      fin_cases a <;> fin_cases b <;> simp_all
    subst hb; have hne : j + 1 ≠ j := by fin_cases j <;> decide
    refine ColoringGameWin.aliceStep (.inr (j + 1)) (a + 1) ⟨by simp [hR], fun u hu ↦ ?_⟩
        (ColoringGameWin.done fun w ↦ ?_)
    · rcases u with i | j' <;> [rw [Function.update_of_ne (by simp), hL i]; simp at hu]
      exact fun h ↦ hne_col (Option.some.inj h)
    · rcases w with i | j'
      · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), hL i]; rfl
      · by_cases hj' : j' = j + 1
        · subst hj'; simp
        · have : j' = j := by fin_cases j <;> fin_cases j' <;> simp_all
          subst this; simp [Sum.inr_injective.ne hne.symm]

/-- Alice wins the Bob-starts $2$-coloring game on $K_{2,2}$ by pairing vertices within each
bipartition part. -/
theorem aliceWinsColoringGameBobStart_completeBipartiteGraph_two_two :
    AliceWinsColoringGameBobStart (completeBipartiteGraph (Fin 2) (Fin 2)) 2 := by
  rw [aliceWinsColoringGameBobStart_iff]
  refine ColoringGameWin.bobStep ⟨.inl 0, 0, isLegalColorMove_empty _ _ _⟩ fun v a _ ↦ ?_
  rcases v with i | j
  · have hne : i + 1 ≠ i := by fin_cases i <;> decide
    refine ColoringGameWin.aliceStep (.inl (i + 1)) a ⟨by simp [Sum.inl_injective.ne hne],
        fun u hu ↦ by rcases u with i' | j' <;> simp at hu ⊢⟩
      (k22_bob_half_win (a := a) (fun i' ↦ ?_) (fun j' ↦ by simp))
    by_cases hi' : i' = i + 1
    · subst hi'; simp
    · have : i' = i := by fin_cases i <;> fin_cases i' <;> simp_all
      subst this; simp [Sum.inl_injective.ne hne.symm]
  · have hne : j + 1 ≠ j := by fin_cases j <;> decide
    refine ColoringGameWin.aliceStep (.inr (j + 1)) a ⟨by simp [Sum.inr_injective.ne hne],
        fun u hu ↦ by rcases u with i' | j' <;> simp at hu ⊢⟩ ?_
    let c := Function.update (Function.update (fun _ : Fin 2 ⊕ Fin 2 ↦ (none : Option (Fin 2)))
      (.inr j) (some a)) (.inr (j + 1)) (some a)
    refine (Iso.coloringGameWin_iff k22Swap 2 false c).mp
      (k22_bob_half_win (a := a) (fun i' ↦ ?_) (fun j' ↦ by simp [c, k22Swap, Equiv.sumComm_apply]))
    simp only [c, k22Swap, Function.comp_apply, RelIso.coe_fn_mk, Equiv.sumComm_apply, Sum.swap_inl]
    by_cases hi' : i' = j + 1
    · subst hi'; simp
    · have : i' = j := by fin_cases j <;> fin_cases i' <;> simp_all
      subst this; simp [Sum.inr_injective.ne hne.symm]

/-- Exact Bob-start game chromatic number of $K_{2,2}$:
`bobStartGameChromaticNumber (K_{2,2}) = 2`. -/
theorem bobStartGameChromaticNumber_completeBipartiteGraph_two_two :
    bobStartGameChromaticNumber (completeBipartiteGraph (Fin 2) (Fin 2)) = 2 :=
  le_antisymm (bobStartGameChromaticNumber_le_of_aliceWins
      aliceWinsColoringGameBobStart_completeBipartiteGraph_two_two)
    (by simpa [CompleteBipartiteGraph.chromaticNumber] using
      chromaticNumber_le_bobStartGameChromaticNumber (completeBipartiteGraph (Fin 2) (Fin 2)))

/-- Strict separation between ordinary chromatic number and game chromatic number. -/
theorem exists_chromaticNumber_lt_gameChromaticNumber :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.chromaticNumber < gameChromaticNumber G :=
  ⟨Fin 2 ⊕ Fin 2, inferInstance, completeBipartiteGraph (Fin 2) (Fin 2), by
    rw [CompleteBipartiteGraph.chromaticNumber, gameChromaticNumber_completeBipartiteGraph_two_two]
    exact ENat.natCast_lt_natCast.mpr (by decide)⟩

/-- Strict separation between Bob-start and Alice-start game chromatic numbers. -/
theorem exists_bobStartGameChromaticNumber_lt_gameChromaticNumber :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      bobStartGameChromaticNumber G < gameChromaticNumber G :=
  ⟨Fin 2 ⊕ Fin 2, inferInstance, completeBipartiteGraph (Fin 2) (Fin 2), by
    rw [bobStartGameChromaticNumber_completeBipartiteGraph_two_two,
      gameChromaticNumber_completeBipartiteGraph_two_two]
    exact ENat.natCast_lt_natCast.mpr (by decide)⟩

end Witnesses

end PaperLib.SimpleGraph
