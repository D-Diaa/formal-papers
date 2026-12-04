/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Optimization.BipartiteAssignment
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Sym.NatCard
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Firefighter Problem, Distance-Restricted Variants, and Bipartite Move Verification

Foundational game-theoretic API for classical, distance-restricted, and distance-path-restricted
firefighting on simple graphs (`SimpleGraph V`), supporting arbitrary (`[Fintype V]` / `ℕ∞`)
parameters, vertex-weighted objectives, finite-horizon stabilization, auxiliary bipartite matching
move verification, weak-composition placement counting, and separating witnesses.

## Main declarations

- **Game state & movement**: `SimpleGraph.MoveMode`, `SimpleGraph.defendSeq`,
  `SimpleGraph.burntSeq`, `SimpleGraph.CanStepMove`, `SimpleGraph.IsFirefighterStrategy`,
  `SimpleGraph.finalBurntSet`, `SimpleGraph.finalSavedSet`, `SimpleGraph.finalSavedCount`,
  `SimpleGraph.savedWeight`.
- **Stabilization & finite horizon**: `SimpleGraph.burntSeq_mono`, `SimpleGraph.defendSeq_mono`,
  `SimpleGraph.disjoint_burntSeq_defendSeq`, `SimpleGraph.burntSeq_eq_of_eq_succ`,
  `SimpleGraph.burntSeq_eq_finalBurntSet_of_card_le`,
  `SimpleGraph.IsFirefighterStrategy.freeze`, `SimpleGraph.exists_isFirefighterStrategy`.
- **Optimization functionals**: `SimpleGraph.maxVerticesSavedMode`,
  `SimpleGraph.maxVerticesSaved`, `SimpleGraph.maxVerticesSavedDist`,
  `SimpleGraph.maxVerticesSavedPath`, `SimpleGraph.weightedMaxSavedMode`,
  `SimpleGraph.weightedMaxSavedPath`,
  `SimpleGraph.exists_isFirefighterStrategy_eq_maxVerticesSavedMode`,
  `SimpleGraph.Iso.maxVerticesSavedMode_eq`.
- **Comparisons & bipartite move check**:
  `SimpleGraph.maxVerticesSavedPath_le_maxVerticesSavedDist`,
  `SimpleGraph.maxVerticesSavedDist_le_maxVerticesSaved`,
  `SimpleGraph.maxVerticesSavedDist_zero_eq_maxVerticesSavedPath_zero`,
  `SimpleGraph.maxVerticesSavedDist_eq_maxVerticesSaved_of_ediam_le`,
  `SimpleGraph.exists_perm_canStepMove_iff_isPerfectMatching`,
  `SimpleGraph.natCard_weakCompositions`, `SimpleGraph.card_weakCompositions`.
- **Nontrivial separating witnesses**: `SimpleGraph.maxVerticesSaved_pathGraph_five_two`,
  `SimpleGraph.maxVerticesSavedPath_pathGraph_five_two`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Move Modes, Fire Spread, and Valid Strategies -/

section CoreDefs

/-- Movement constraint imposed on firefighters at each step after turn `0`. -/
inductive MoveMode : Type
  | unrestricted : MoveMode
  | dist (d : ℕ∞) : MoveMode
  | pathRestricted (d : ℕ∞) : MoveMode
  deriving DecidableEq

variable {V W : Type*}

/-- Cumulative set of defended vertices up through turn `t` under position schedule `pos`. -/
def defendSeq {b : ℕ} (pos : ℕ → Fin b → V) : ℕ → Set V
  | 0 => Set.range (pos 0)
  | t + 1 => defendSeq pos t ∪ Set.range (pos (t + 1))

lemma defendSeq_def {b : ℕ} (pos : ℕ → Fin b → V) (t : ℕ) :
    defendSeq pos t =
      match t with
      | 0 => Set.range (pos 0)
      | k + 1 => defendSeq pos k ∪ Set.range (pos (k + 1)) := by
  cases t <;> rfl

@[simp, grind =]
lemma defendSeq_zero {b : ℕ} (pos : ℕ → Fin b → V) :
    defendSeq pos 0 = Set.range (pos 0) := rfl

@[simp, grind =]
lemma defendSeq_succ {b : ℕ} (pos : ℕ → Fin b → V) (t : ℕ) :
    defendSeq pos (t + 1) = defendSeq pos t ∪ Set.range (pos (t + 1)) := rfl

lemma defendSeq_mono {b : ℕ} (pos : ℕ → Fin b → V) : Monotone (defendSeq pos) := by
  intro s t hst
  induction hst with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans Set.subset_union_left

lemma range_pos_subset_defendSeq {b : ℕ} (pos : ℕ → Fin b → V) {s t : ℕ} (hst : s ≤ t) :
    Set.range (pos s) ⊆ defendSeq pos t := by
  refine Set.Subset.trans ?_ (defendSeq_mono pos hst)
  cases s with
  | zero => exact Set.Subset.rfl
  | succ k => exact Set.subset_union_right

lemma mem_defendSeq_iff {b : ℕ} (pos : ℕ → Fin b → V) {t : ℕ} {v : V} :
    v ∈ defendSeq pos t ↔ ∃ s ≤ t, ∃ i, pos s i = v := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [defendSeq_succ, Set.mem_union, ih, Set.mem_range]
    constructor
    · rintro (⟨s, hs, i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨s, Nat.le_succ_of_le hs, i, rfl⟩
      · exact ⟨t + 1, le_rfl, i, rfl⟩
    · rintro ⟨s, hs, i, rfl⟩
      rcases Nat.lt_or_eq_of_le hs with hlt | rfl
      · exact Or.inl ⟨s, Nat.lt_succ_iff.mp hlt, i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩

/-- Set of vertices burning at turn `t` under initial fire `F` and firefighter positions `pos`. -/
def burntSeq (G : SimpleGraph V) (F : Set V) {b : ℕ} (pos : ℕ → Fin b → V) : ℕ → Set V
  | 0 => F
  | t + 1 =>
    let prev := burntSeq G F pos t
    prev ∪ {v | (∃ u ∈ prev, G.Adj u v) ∧ v ∉ defendSeq pos t}

lemma burntSeq_def (G : SimpleGraph V) (F : Set V) {b : ℕ} (pos : ℕ → Fin b → V) (t : ℕ) :
    burntSeq G F pos t =
      match t with
      | 0 => F
      | k + 1 =>
        let prev := burntSeq G F pos k
        prev ∪ {v | (∃ u ∈ prev, G.Adj u v) ∧ v ∉ defendSeq pos k} := by
  cases t <;> rfl

@[simp, grind =]
lemma burntSeq_zero (G : SimpleGraph V) (F : Set V) {b : ℕ} (pos : ℕ → Fin b → V) :
    burntSeq G F pos 0 = F := rfl

@[simp, grind =]
lemma burntSeq_succ (G : SimpleGraph V) (F : Set V) {b : ℕ} (pos : ℕ → Fin b → V) (t : ℕ) :
    burntSeq G F pos (t + 1) =
      burntSeq G F pos t ∪ {v | (∃ u ∈ burntSeq G F pos t, G.Adj u v) ∧ v ∉ defendSeq pos t} :=
  rfl

lemma burntSeq_mono (G : SimpleGraph V) (F : Set V) {b : ℕ} (pos : ℕ → Fin b → V) :
    Monotone (burntSeq G F pos) := by
  intro s t hst
  induction hst with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans Set.subset_union_left

/-- Predicate specifying whether a single firefighter can move from `u` to `v` in one turn under
`mode` given the current burning set `burnt`. Uses explicit walk existence so `d = ⊤` requires
genuine reachability rather than collapsing disconnected components via `⨅ ∅ = ⊤`. -/
def CanStepMove (G : SimpleGraph V) (burnt : Set V) : MoveMode → V → V → Prop
  | .unrestricted, _, _ => True
  | .dist d, u, v => ∃ w : G.Walk u v, (w.length : ℕ∞) ≤ d
  | .pathRestricted d, u, v =>
    ∃ (hu : u ∉ burnt) (hv : v ∉ burnt),
      ∃ w : (G.induce burntᶜ).Walk ⟨u, hu⟩ ⟨v, hv⟩, (w.length : ℕ∞) ≤ d

lemma canStepMove_def (G : SimpleGraph V) (burnt : Set V) (mode : MoveMode) (u v : V) :
    CanStepMove G burnt mode u v =
      match mode with
      | .unrestricted => True
      | .dist d => ∃ w : G.Walk u v, (w.length : ℕ∞) ≤ d
      | .pathRestricted d =>
        ∃ (hu : u ∉ burnt) (hv : v ∉ burnt),
          ∃ w : (G.induce burntᶜ).Walk ⟨u, hu⟩ ⟨v, hv⟩, (w.length : ℕ∞) ≤ d := by
  cases mode <;> rfl

@[simp, grind =]
lemma canStepMove_unrestricted (G : SimpleGraph V) (burnt : Set V) (u v : V) :
    CanStepMove G burnt .unrestricted u v ↔ True := Iff.rfl

@[simp, grind =]
lemma canStepMove_dist_iff (G : SimpleGraph V) (burnt : Set V) (d : ℕ∞) (u v : V) :
    CanStepMove G burnt (.dist d) u v ↔ G.Reachable u v ∧ G.edist u v ≤ d := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨⟨w⟩, (G.edist_le w).trans hw⟩
  · rintro ⟨hreach, hd⟩
    obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_edist
    exact ⟨w, hw.symm ▸ hd⟩

@[simp, grind =]
lemma canStepMove_pathRestricted_iff (G : SimpleGraph V) (burnt : Set V) (d : ℕ∞) (u v : V) :
    CanStepMove G burnt (.pathRestricted d) u v ↔
      ∃ (hu : u ∉ burnt) (hv : v ∉ burnt),
        (G.induce burntᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ ∧
          (G.induce burntᶜ).edist ⟨u, hu⟩ ⟨v, hv⟩ ≤ d := by
  constructor
  · rintro ⟨hu, hv, w, hw⟩
    exact ⟨hu, hv, ⟨w⟩, ((G.induce burntᶜ).edist_le w).trans hw⟩
  · rintro ⟨hu, hv, hreach, hd⟩
    obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_edist
    exact ⟨hu, hv, w, hw.symm ▸ hd⟩

lemma canStepMove_self {G : SimpleGraph V} {burnt : Set V} {mode : MoveMode} {u : V}
    (hu : u ∉ burnt) : CanStepMove G burnt mode u u := by
  cases mode with
  | unrestricted => trivial
  | dist d => exact ⟨.nil, by simp⟩
  | pathRestricted d => exact ⟨hu, hu, .nil, by simp⟩

lemma canStepMove_zero_iff {G : SimpleGraph V} {burnt : Set V} {d : MoveMode} {u v : V}
    (h0 : d = .dist 0 ∨ d = .pathRestricted 0) (hu : u ∉ burnt) :
    CanStepMove G burnt d u v ↔ u = v := by
  rcases h0 with rfl | rfl
  · constructor
    · rintro ⟨w, hw⟩
      exact w.eq_of_length_eq_zero (Nat.cast_eq_zero.mp (le_antisymm hw zero_le))
    · rintro rfl; exact canStepMove_self hu
  · constructor
    · rintro ⟨_, _, w, hw⟩
      have heq : (⟨u, hu⟩ : ↥burntᶜ) = ⟨v, _⟩ :=
        w.eq_of_length_eq_zero (Nat.cast_eq_zero.mp (le_antisymm hw zero_le))
      exact congrArg Subtype.val heq
    · rintro rfl; exact canStepMove_self hu

lemma CanStepMove.dist_of_pathRestricted {G : SimpleGraph V} {burnt : Set V} {d : ℕ∞} {u v : V}
    (h : CanStepMove G burnt (.pathRestricted d) u v) :
    CanStepMove G burnt (.dist d) u v := by
  rcases h with ⟨hu, hv, w, hw⟩
  let f : G.induce burntᶜ →g G := (Embedding.induce burntᶜ).toHom
  have hu' : f ⟨u, hu⟩ = u := rfl
  have hv' : f ⟨v, hv⟩ = v := rfl
  exact ⟨(w.map f).copy hu' hv',
    by rw [Walk.length_copy, Walk.length_map]; exact hw⟩

lemma CanStepMove.mono {G : SimpleGraph V} {burnt : Set V} {d₁ d₂ : ℕ∞} (hd : d₁ ≤ d₂)
    {u v : V} :
    (CanStepMove G burnt (.dist d₁) u v → CanStepMove G burnt (.dist d₂) u v) ∧
    (CanStepMove G burnt (.pathRestricted d₁) u v → CanStepMove G burnt (.pathRestricted d₂) u v) :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨w, hw.trans hd⟩, fun ⟨hu, hv, w, hw⟩ ↦ ⟨hu, hv, w, hw.trans hd⟩⟩

/-- A position schedule `pos : ℕ → Fin b → V` is a valid `b`-firefighter strategy under initial
fire `F` and movement rule `mode` when turn-`0` placements avoid `F` and each subsequent move
avoids the newly spread fire and respects `CanStepMove`. -/
def IsFirefighterStrategy (G : SimpleGraph V) (F : Set V) (b : ℕ) (mode : MoveMode)
    (pos : ℕ → Fin b → V) : Prop :=
  (∀ i, pos 0 i ∉ F) ∧
    ∀ t i, pos (t + 1) i ∉ burntSeq G F pos (t + 1) ∧
      CanStepMove G (burntSeq G F pos (t + 1)) mode (pos t i) (pos (t + 1) i)

lemma isFirefighterStrategy_def (G : SimpleGraph V) (F : Set V) (b : ℕ) (mode : MoveMode)
    (pos : ℕ → Fin b → V) :
    IsFirefighterStrategy G F b mode pos =
      ((∀ i, pos 0 i ∉ F) ∧
        ∀ t i, pos (t + 1) i ∉ burntSeq G F pos (t + 1) ∧
          CanStepMove G (burntSeq G F pos (t + 1)) mode (pos t i) (pos (t + 1) i)) := rfl

lemma IsFirefighterStrategy.not_mem_burntSeq_self {G : SimpleGraph V} {F : Set V} {b : ℕ}
    {mode : MoveMode} {pos : ℕ → Fin b → V} (h : IsFirefighterStrategy G F b mode pos)
    (t : ℕ) (i : Fin b) : pos t i ∉ burntSeq G F pos t := by
  cases t with
  | zero => exact h.1 i
  | succ t => exact (h.2 t i).1

lemma IsFirefighterStrategy.not_mem_burntSeq {G : SimpleGraph V} {F : Set V} {b : ℕ}
    {mode : MoveMode} {pos : ℕ → Fin b → V} (h : IsFirefighterStrategy G F b mode pos)
    (t k : ℕ) (i : Fin b) : pos k i ∉ burntSeq G F pos t := by
  rcases le_or_gt t k with htk | hkt
  · exact fun ht ↦ h.not_mem_burntSeq_self k i (burntSeq_mono G F pos htk ht)
  · have hadd : ∀ m : ℕ, pos k i ∉ burntSeq G F pos (k + m) := by
      intro m
      induction m with
      | zero => simpa using h.not_mem_burntSeq_self k i
      | succ m ih =>
        rw [show k + (m + 1) = (k + m) + 1 by omega, burntSeq_succ]
        rintro (hk | ⟨_, hnot⟩)
        · exact ih hk
        · exact hnot (range_pos_subset_defendSeq pos (by omega) ⟨i, rfl⟩)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hkt
    rw [show k + m + 1 = k + (m + 1) by omega]
    exact hadd (m + 1)

lemma IsFirefighterStrategy.disjoint_burntSeq_defendSeq {G : SimpleGraph V} {F : Set V} {b : ℕ}
    {mode : MoveMode} {pos : ℕ → Fin b → V} (h : IsFirefighterStrategy G F b mode pos)
    (t s : ℕ) : Disjoint (burntSeq G F pos t) (defendSeq pos s) := by
  rw [Set.disjoint_left]
  intro v hv hdef
  obtain ⟨k, _, i, rfl⟩ := (mem_defendSeq_iff pos).mp hdef
  exact h.not_mem_burntSeq t k i hv

lemma IsFirefighterStrategy.weaken_dist {G : SimpleGraph V} {F : Set V} {b : ℕ} {d : ℕ∞}
    {pos : ℕ → Fin b → V} (h : IsFirefighterStrategy G F b (.pathRestricted d) pos) :
    IsFirefighterStrategy G F b (.dist d) pos :=
  ⟨h.1, fun t i ↦ ⟨(h.2 t i).1, (h.2 t i).2.dist_of_pathRestricted⟩⟩

lemma IsFirefighterStrategy.weaken_unrestricted {G : SimpleGraph V} {F : Set V} {b : ℕ}
    {mode : MoveMode} {pos : ℕ → Fin b → V} (h : IsFirefighterStrategy G F b mode pos) :
    IsFirefighterStrategy G F b .unrestricted pos :=
  ⟨h.1, fun t i ↦ ⟨(h.2 t i).1, trivial⟩⟩

lemma IsFirefighterStrategy.mono_mode_dist {G : SimpleGraph V} {F : Set V} {b : ℕ}
    {d₁ d₂ : ℕ∞} (hd : d₁ ≤ d₂) {pos : ℕ → Fin b → V}
    (h : IsFirefighterStrategy G F b (.dist d₁) pos) :
    IsFirefighterStrategy G F b (.dist d₂) pos :=
  ⟨h.1, fun t i ↦ ⟨(h.2 t i).1, (CanStepMove.mono hd).1 (h.2 t i).2⟩⟩

lemma IsFirefighterStrategy.mono_mode_path {G : SimpleGraph V} {F : Set V} {b : ℕ}
    {d₁ d₂ : ℕ∞} (hd : d₁ ≤ d₂) {pos : ℕ → Fin b → V}
    (h : IsFirefighterStrategy G F b (.pathRestricted d₁) pos) :
    IsFirefighterStrategy G F b (.pathRestricted d₂) pos :=
  ⟨h.1, fun t i ↦ ⟨(h.2 t i).1, (CanStepMove.mono hd).2 (h.2 t i).2⟩⟩

/-- Union of all vertices that ever catch fire under strategy `pos`. -/
def finalBurntSet (G : SimpleGraph V) (F : Set V) {b : ℕ} (pos : ℕ → Fin b → V) : Set V :=
  ⋃ t, burntSeq G F pos t

lemma finalBurntSet_def (G : SimpleGraph V) (F : Set V) {b : ℕ} (pos : ℕ → Fin b → V) :
    finalBurntSet G F pos = ⋃ t, burntSeq G F pos t := rfl

lemma burntSeq_subset_finalBurntSet (G : SimpleGraph V) (F : Set V) {b : ℕ}
    (pos : ℕ → Fin b → V) (t : ℕ) : burntSeq G F pos t ⊆ finalBurntSet G F pos :=
  Set.subset_iUnion _ t

/-- Set of vertices saved at the end of the game under strategy `pos`. -/
def finalSavedSet (G : SimpleGraph V) (F : Set V) {b : ℕ} (pos : ℕ → Fin b → V) : Set V :=
  (finalBurntSet G F pos)ᶜ

lemma finalSavedSet_def (G : SimpleGraph V) (F : Set V) {b : ℕ} (pos : ℕ → Fin b → V) :
    finalSavedSet G F pos = (finalBurntSet G F pos)ᶜ := rfl

lemma IsFirefighterStrategy.defendSeq_subset_finalSavedSet {G : SimpleGraph V} {F : Set V} {b : ℕ}
    {mode : MoveMode} {pos : ℕ → Fin b → V} (h : IsFirefighterStrategy G F b mode pos) (s : ℕ) :
    defendSeq pos s ⊆ finalSavedSet G F pos := by
  intro v hv hburn
  rw [finalBurntSet_def, Set.mem_iUnion] at hburn
  rcases hburn with ⟨t, ht⟩
  exact (h.disjoint_burntSeq_defendSeq t s).notMem_of_mem_left ht hv

/-- Number of saved vertices on a finite vertex type. -/
noncomputable def finalSavedCount (G : SimpleGraph V) (F : Set V) {b : ℕ}
    (pos : ℕ → Fin b → V) : ℕ :=
  (finalSavedSet G F pos).ncard

lemma finalSavedCount_def (G : SimpleGraph V) (F : Set V) {b : ℕ} (pos : ℕ → Fin b → V) :
    finalSavedCount G F pos = (finalSavedSet G F pos).ncard := rfl

lemma finalSavedCount_add_finalBurnt_eq [Finite V] (G : SimpleGraph V) (F : Set V) {b : ℕ}
    (pos : ℕ → Fin b → V) :
    finalSavedCount G F pos + (finalBurntSet G F pos).ncard = Nat.card V := by
  rw [finalSavedCount_def, finalSavedSet_def,
    Set.ncard_compl_add_ncard (finalBurntSet G F pos) (Set.toFinite _)]

lemma finalSavedCount_eq_card_sub [Fintype V] (G : SimpleGraph V) (F : Set V) {b : ℕ}
    (pos : ℕ → Fin b → V) :
    finalSavedCount G F pos = Fintype.card V - (finalBurntSet G F pos).ncard := by
  have h := finalSavedCount_add_finalBurnt_eq G F pos
  rw [Nat.card_eq_fintype_card] at h
  omega

/-- Real-valued total weight of saved vertices under weight function `w : V → ℝ`. -/
noncomputable def savedWeight [Fintype V] (w : V → ℝ) (G : SimpleGraph V) (F : Set V) {b : ℕ}
    (pos : ℕ → Fin b → V) : ℝ := by
  classical exact ∑ v ∈ (finalSavedSet G F pos).toFinset, w v

lemma savedWeight_def [Fintype V] (w : V → ℝ) (G : SimpleGraph V) (F : Set V) {b : ℕ}
    (pos : ℕ → Fin b → V) [DecidablePred (· ∈ finalSavedSet G F pos)] :
    savedWeight w G F pos = ∑ v ∈ Finset.univ.filter (· ∈ finalSavedSet G F pos), w v := by
  classical
  simp only [savedWeight]
  congr 1
  ext v
  simp

@[simp]
lemma savedWeight_one [Fintype V] (G : SimpleGraph V) (F : Set V) {b : ℕ}
    (pos : ℕ → Fin b → V) :
    savedWeight (fun _ ↦ (1 : ℝ)) G F pos = (finalSavedCount G F pos : ℝ) := by
  classical
  simp [savedWeight, finalSavedCount_def, Set.ncard_eq_toFinset_card']

end CoreDefs

/-! ### 2. Stabilization, Finite-Horizon Equivalence, and Non-Vacuity -/

section Stabilization

variable {V : Type*}

private lemma burntSeq_stabilize_step {G : SimpleGraph V} {F : Set V} {b : ℕ}
    {pos : ℕ → Fin b → V} {t : ℕ} (hstab : burntSeq G F pos (t + 1) = burntSeq G F pos t)
    {s : ℕ} (hts : t ≤ s) :
    burntSeq G F pos (s + 1) = burntSeq G F pos t := by
  induction s, hts using Nat.le_induction with
  | base => exact hstab
  | succ s hts ih =>
    apply Set.Subset.antisymm
    · rw [burntSeq_succ, ih]
      rintro v (hv | ⟨hneigh, hndef⟩)
      · exact hv
      · have hndef_t : v ∉ defendSeq pos t :=
          fun hmem ↦ hndef (defendSeq_mono pos (by omega : t ≤ s + 1) hmem)
        have hv1 : v ∈ burntSeq G F pos (t + 1) := by
          rw [burntSeq_succ]
          exact Or.inr ⟨hneigh, hndef_t⟩
        exact hstab ▸ hv1
    · rw [← ih]
      exact Set.subset_union_left

/-- Once the burning set stops growing at turn `t`, it remains equal to `burntSeq t` forever. -/
theorem burntSeq_eq_of_eq_succ {G : SimpleGraph V} {F : Set V} {b : ℕ}
    {pos : ℕ → Fin b → V} {t : ℕ} (hstab : burntSeq G F pos (t + 1) = burntSeq G F pos t)
    {s : ℕ} (hts : t ≤ s) :
    burntSeq G F pos s = burntSeq G F pos t := by
  rcases eq_or_lt_of_le hts with rfl | hlt
  · rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rw [show t + k + 1 = (t + k) + 1 by omega]
    exact burntSeq_stabilize_step hstab (by omega)

theorem finalBurntSet_eq_of_eq_succ {G : SimpleGraph V} {F : Set V} {b : ℕ}
    {pos : ℕ → Fin b → V} {t : ℕ} (hstab : burntSeq G F pos (t + 1) = burntSeq G F pos t) :
    finalBurntSet G F pos = burntSeq G F pos t := by
  apply Set.Subset.antisymm
  · rw [finalBurntSet_def, Set.iUnion_subset_iff]
    intro s
    rcases le_or_gt s t with hst | hts
    · exact burntSeq_mono G F pos hst
    · rw [burntSeq_eq_of_eq_succ hstab hts.le]
  · exact burntSeq_subset_finalBurntSet G F pos t

/-- On a finite vertex set of cardinality `n`, the fire always stabilizes by turn `n`, so
`finalBurntSet G F pos = burntSeq G F pos n`. -/
theorem burntSeq_eq_finalBurntSet_of_card_le [Fintype V] (G : SimpleGraph V) (F : Set V)
    {b : ℕ} (pos : ℕ → Fin b → V) {T : ℕ} (hT : Fintype.card V ≤ T) :
    burntSeq G F pos T = finalBurntSet G F pos := by
  suffices hstab : ∃ t ≤ Fintype.card V, burntSeq G F pos (t + 1) = burntSeq G F pos t by
    rcases hstab with ⟨t, ht, hst⟩
    rw [finalBurntSet_eq_of_eq_succ hst, burntSeq_eq_of_eq_succ hst (ht.trans hT)]
  by_contra hno
  push Not at hno
  have hlt : ∀ t ≤ Fintype.card V,
      (burntSeq G F pos t).ncard < (burntSeq G F pos (t + 1)).ncard := by
    intro t ht
    refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_union_left, ?_⟩)
      (Set.toFinite _)
    exact (hno t ht).symm
  have hbound : ∀ t ≤ Fintype.card V + 1, t ≤ (burntSeq G F pos t).ncard := by
    intro t ht
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih => exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (hlt t (by omega)))
  have hcontra := hbound (Fintype.card V + 1) le_rfl
  have hle : (burntSeq G F pos (Fintype.card V + 1)).ncard ≤ Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using
      Set.ncard_le_ncard (Set.subset_univ (burntSeq G F pos (Fintype.card V + 1)))
        (Set.toFinite _)
  omega

/-- Extend a finite-horizon firefighter schedule defined up to turn `T` by keeping all
firefighters stationary from turn `T` onward. -/
def freezeSchedule {b : ℕ} (T : ℕ) (pos : Fin (T + 1) → Fin b → V) : ℕ → Fin b → V
  | t => if h : t ≤ T then pos ⟨t, Nat.lt_succ_of_le h⟩ else pos ⟨T, Nat.lt_succ_self T⟩

lemma freezeSchedule_def {b : ℕ} (T : ℕ) (pos : Fin (T + 1) → Fin b → V) (t : ℕ) :
    freezeSchedule T pos t =
      if h : t ≤ T then pos ⟨t, Nat.lt_succ_of_le h⟩ else pos ⟨T, Nat.lt_succ_self T⟩ :=
  rfl

lemma freezeSchedule_of_le {b : ℕ} (T : ℕ) (pos : Fin (T + 1) → Fin b → V)
    {t : ℕ} (ht : t ≤ T) :
    freezeSchedule T pos t = pos ⟨t, Nat.lt_succ_of_le ht⟩ := by
  simp [freezeSchedule, ht]

lemma freezeSchedule_of_gt {b : ℕ} (T : ℕ) (pos : Fin (T + 1) → Fin b → V)
    {t : ℕ} (ht : T ≤ t) :
    freezeSchedule T pos t = pos ⟨T, Nat.lt_succ_self T⟩ := by
  by_cases h : t ≤ T
  · have heq : t = T := le_antisymm h ht
    subst heq; simp [freezeSchedule]
  · simp [freezeSchedule, h]

lemma burntSeq_freezeSchedule_eq {G : SimpleGraph V} {F : Set V} {b : ℕ} (T : ℕ)
    (pos₁ pos₂ : ℕ → Fin b → V) (hagree : ∀ t ≤ T, pos₁ t = pos₂ t) :
    ∀ t ≤ T + 1, burntSeq G F pos₁ t = burntSeq G F pos₂ t := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    have hdef : defendSeq pos₁ t = defendSeq pos₂ t := by
      ext v
      simp only [mem_defendSeq_iff]
      constructor <;> rintro ⟨s, hs, i, rfl⟩ <;> exact ⟨s, hs, i, by rw [hagree s (by omega)]⟩
    rw [burntSeq_succ, burntSeq_succ, ih (by omega), hdef]

/-- Freezing a finite-horizon schedule valid for `0 .. T` gives a valid full infinite strategy. -/
theorem isFirefighterStrategy_freeze {G : SimpleGraph V} {F : Set V} {b : ℕ} {mode : MoveMode}
    {T : ℕ} {pos₀ : Fin (T + 1) → Fin b → V}
    (h0 : ∀ i, pos₀ 0 i ∉ F)
    (hstep : ∀ t (ht : t < T) i,
      pos₀ ⟨t + 1, by omega⟩ i ∉ burntSeq G F (freezeSchedule T pos₀) (t + 1) ∧
        CanStepMove G (burntSeq G F (freezeSchedule T pos₀) (t + 1)) mode
          (pos₀ ⟨t, by omega⟩ i) (pos₀ ⟨t + 1, by omega⟩ i)) :
    IsFirefighterStrategy G F b mode (freezeSchedule T pos₀) := by
  refine ⟨fun i ↦ by simpa [freezeSchedule_of_le T pos₀ (Nat.zero_le T)] using h0 i, ?_⟩
  intro t i
  by_cases ht : t < T
  · rw [freezeSchedule_of_le T pos₀ (Nat.succ_le_of_lt ht), freezeSchedule_of_le T pos₀ ht.le]
    exact hstep t ht i
  · have hge : T ≤ t := Nat.le_of_not_lt ht
    have hT : ∀ k ≥ T,
        freezeSchedule T pos₀ k i ∉ burntSeq G F (freezeSchedule T pos₀) k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        rw [freezeSchedule_of_le T pos₀ le_rfl]
        cases T with
        | zero => exact h0 i
        | succ T' => exact (hstep T' (Nat.lt_succ_self T') i).1
      | succ k hk ih =>
        rw [freezeSchedule_of_gt T pos₀ (by omega)]
        rw [freezeSchedule_of_gt T pos₀ hk] at ih
        rintro (hprev | ⟨_, hndef⟩)
        · exact ih hprev
        · refine hndef ?_
          rw [mem_defendSeq_iff]
          exact ⟨T, hk, i, congrArg (· i) (freezeSchedule_of_le T pos₀ le_rfl)⟩
    have hn : freezeSchedule T pos₀ (t + 1) i ∉ burntSeq G F (freezeSchedule T pos₀) (t + 1) :=
      hT (t + 1) (by omega)
    rw [freezeSchedule_of_gt T pos₀ (by omega)] at hn ⊢
    rw [freezeSchedule_of_gt T pos₀ hge]
    exact ⟨hn, canStepMove_self hn⟩

/-- If `b = 0` or some vertex lies outside the initial fire `F`, at least one valid strategy exists
under every `MoveMode`. -/
theorem exists_isFirefighterStrategy (G : SimpleGraph V) (F : Set V) (b : ℕ) (mode : MoveMode)
    (hne : b = 0 ∨ (Fᶜ : Set V).Nonempty) :
    ∃ pos : ℕ → Fin b → V, IsFirefighterStrategy G F b mode pos := by
  rcases hne with rfl | ⟨v₀, hv₀⟩
  · refine ⟨fun _ i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩
  · let pos : ℕ → Fin b → V := fun _ _ ↦ v₀
    refine ⟨pos, fun _ ↦ hv₀, fun t i ↦ ?_⟩
    have hn : v₀ ∉ burntSeq G F pos (t + 1) := by
      induction t with
      | zero =>
        rintro (hF | ⟨_, hndef⟩)
        · exact hv₀ hF
        · exact hndef ⟨i, rfl⟩
      | succ t ih =>
        rintro (hprev | ⟨_, hndef⟩)
        · exact ih hprev
        · exact hndef ((mem_defendSeq_iff pos).mpr ⟨0, Nat.zero_le _, i, rfl⟩)
    exact ⟨hn, canStepMove_self hn⟩

/-- Equivalence between strategies truncated to horizon `T` (with `Fintype.card V ≤ T`) and full
infinite strategies having the same final saved set. -/
theorem exists_isFirefighterStrategy_iff_finite_horizon [Fintype V] (G : SimpleGraph V)
    (F : Set V) (b : ℕ) (mode : MoveMode) {T : ℕ} (hT : Fintype.card V ≤ T) (k : ℕ) :
    (∃ pos : ℕ → Fin b → V,
        IsFirefighterStrategy G F b mode pos ∧ k ≤ finalSavedCount G F pos) ↔
      ∃ pos₀ : Fin (T + 1) → Fin b → V,
        (∀ i, pos₀ 0 i ∉ F) ∧
        (∀ t (ht : t < T) i,
          pos₀ ⟨t + 1, by omega⟩ i ∉ burntSeq G F (freezeSchedule T pos₀) (t + 1) ∧
          CanStepMove G (burntSeq G F (freezeSchedule T pos₀) (t + 1)) mode
            (pos₀ ⟨t, by omega⟩ i) (pos₀ ⟨t + 1, by omega⟩ i)) ∧
        k ≤ Fintype.card V - (burntSeq G F (freezeSchedule T pos₀) T).ncard := by
  constructor
  · rintro ⟨pos, hpos, hk⟩
    let pos₀ : Fin (T + 1) → Fin b → V := fun t ↦ pos t.1
    have hagree : ∀ t ≤ T, freezeSchedule T pos₀ t = pos t := fun t ht ↦ by
      simp [freezeSchedule_of_le T pos₀ ht, pos₀]
    have hburn : ∀ t ≤ T + 1,
        burntSeq G F (freezeSchedule T pos₀) t = burntSeq G F pos t :=
      burntSeq_freezeSchedule_eq T (freezeSchedule T pos₀) pos hagree
    refine ⟨pos₀, fun i ↦ hpos.1 i, fun t ht i ↦ ?_, ?_⟩
    · rw [hburn (t + 1) (by omega)]
      exact hpos.2 t i
    · rw [hburn T (by omega), burntSeq_eq_finalBurntSet_of_card_le G F pos hT,
        ← finalSavedCount_eq_card_sub]
      exact hk
  · rintro ⟨pos₀, h0, hstep, hk⟩
    refine ⟨freezeSchedule T pos₀, isFirefighterStrategy_freeze h0 hstep, ?_⟩
    rwa [finalSavedCount_eq_card_sub, ← burntSeq_eq_finalBurntSet_of_card_le G F _ hT]

end Stabilization

/-! ### 3. Maximum Vertices Saved (`MVS`, `DRMVS`, `DPRMVS`) and Mode Comparisons -/

section Optimization

variable {V W : Type*}

/-- Maximum number of vertices saved over all valid strategies for `(G, F, b, mode)`. Returns `0`
when no valid strategy exists (i.e., `b ≥ 1` and `F = Set.univ`). -/
noncomputable def maxVerticesSavedMode (G : SimpleGraph V) (F : Set V) (b : ℕ)
    (mode : MoveMode) : ℕ :=
  sSup {k | ∃ pos : ℕ → Fin b → V,
    IsFirefighterStrategy G F b mode pos ∧ finalSavedCount G F pos = k}

lemma maxVerticesSavedMode_def (G : SimpleGraph V) (F : Set V) (b : ℕ) (mode : MoveMode) :
    maxVerticesSavedMode G F b mode =
      sSup {k | ∃ pos : ℕ → Fin b → V,
        IsFirefighterStrategy G F b mode pos ∧ finalSavedCount G F pos = k} := rfl

/-- Classical `MVS(G, F; b)`: unrestricted firefighter movement. -/
noncomputable abbrev maxVerticesSaved (G : SimpleGraph V) (F : Set V) (b : ℕ) : ℕ :=
  maxVerticesSavedMode G F b .unrestricted

/-- Distance-restricted `DRMVS(G, F; b, d)`. -/
noncomputable abbrev maxVerticesSavedDist (G : SimpleGraph V) (F : Set V) (b : ℕ)
    (d : ℕ∞) : ℕ :=
  maxVerticesSavedMode G F b (.dist d)

/-- Distance-path-restricted `DPRMVS(G, F; b, d)`. -/
noncomputable abbrev maxVerticesSavedPath (G : SimpleGraph V) (F : Set V) (b : ℕ)
    (d : ℕ∞) : ℕ :=
  maxVerticesSavedMode G F b (.pathRestricted d)

/-- Maximum weighted vertices saved over all valid strategies for `(w, G, F, b, mode)`. -/
noncomputable def weightedMaxSavedMode [Fintype V] (w : V → ℝ) (G : SimpleGraph V) (F : Set V)
    (b : ℕ) (mode : MoveMode) : ℝ :=
  sSup {r | ∃ pos : ℕ → Fin b → V,
    IsFirefighterStrategy G F b mode pos ∧ savedWeight w G F pos = r}

lemma weightedMaxSavedMode_def [Fintype V] (w : V → ℝ) (G : SimpleGraph V) (F : Set V)
    (b : ℕ) (mode : MoveMode) :
    weightedMaxSavedMode w G F b mode =
      sSup {r | ∃ pos : ℕ → Fin b → V,
        IsFirefighterStrategy G F b mode pos ∧ savedWeight w G F pos = r} := rfl

/-- Weighted distance-path-restricted objective (`Weighted-DPR-$b$-FF`). -/
noncomputable abbrev weightedMaxSavedPath [Fintype V] (w : V → ℝ) (G : SimpleGraph V)
    (F : Set V) (b : ℕ) (d : ℕ∞) : ℝ :=
  weightedMaxSavedMode w G F b (.pathRestricted d)

private lemma finalSavedCount_le_card [Finite V] (G : SimpleGraph V) (F : Set V) {b : ℕ}
    (pos : ℕ → Fin b → V) : finalSavedCount G F pos ≤ Nat.card V := by
  rw [finalSavedCount_def, ← Set.ncard_univ V]
  exact Set.ncard_le_ncard (Set.subset_univ (finalSavedSet G F pos))
    (Set.finite_univ : (Set.univ : Set V).Finite)

private lemma bddAbove_savedCount [Finite V] (G : SimpleGraph V) (F : Set V) (b : ℕ)
    (mode : MoveMode) :
    BddAbove {k | ∃ pos : ℕ → Fin b → V,
      IsFirefighterStrategy G F b mode pos ∧ finalSavedCount G F pos = k} := by
  refine ⟨Nat.card V, ?_⟩
  rintro k ⟨pos, _, rfl⟩
  exact finalSavedCount_le_card G F pos

theorem maxVerticesSavedMode_le_card [Fintype V] (G : SimpleGraph V) (F : Set V) (b : ℕ)
    (mode : MoveMode) : maxVerticesSavedMode G F b mode ≤ Fintype.card V := by
  refine csSup_le' ?_
  rintro k ⟨pos, _, rfl⟩
  simpa [Nat.card_eq_fintype_card] using finalSavedCount_le_card G F pos

theorem maxVerticesSavedMode_eq_zero_of_univ (G : SimpleGraph V) {b : ℕ} (hb : 0 < b)
    (mode : MoveMode) : maxVerticesSavedMode G Set.univ b mode = 0 := by
  have hempty : {k | ∃ pos : ℕ → Fin b → V,
      IsFirefighterStrategy G Set.univ b mode pos ∧ finalSavedCount G Set.univ pos = k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro pos hpos _
    exact hpos.1 ⟨0, hb⟩ (Set.mem_univ _)
  rw [maxVerticesSavedMode_def, hempty]
  simp

theorem exists_isFirefighterStrategy_eq_maxVerticesSavedMode [Finite V] (G : SimpleGraph V)
    (F : Set V) (b : ℕ) (mode : MoveMode) (hne : b = 0 ∨ (Fᶜ : Set V).Nonempty) :
    ∃ pos : ℕ → Fin b → V, IsFirefighterStrategy G F b mode pos ∧
      finalSavedCount G F pos = maxVerticesSavedMode G F b mode := by
  let S := {k | ∃ pos : ℕ → Fin b → V,
    IsFirefighterStrategy G F b mode pos ∧ finalSavedCount G F pos = k}
  obtain ⟨pos₀, hpos₀⟩ := exists_isFirefighterStrategy G F b mode hne
  have hSne : S.Nonempty := ⟨finalSavedCount G F pos₀, pos₀, hpos₀, rfl⟩
  obtain ⟨pos, hpos, hk⟩ := Nat.sSup_mem hSne (bddAbove_savedCount G F b mode)
  exact ⟨pos, hpos, hk⟩

theorem le_maxVerticesSavedMode_iff [Finite V] {G : SimpleGraph V} {F : Set V} {b : ℕ}
    {mode : MoveMode} {k : ℕ} (hk : 0 < k ∨ b = 0 ∨ (Fᶜ : Set V).Nonempty) :
    k ≤ maxVerticesSavedMode G F b mode ↔
      ∃ pos : ℕ → Fin b → V,
        IsFirefighterStrategy G F b mode pos ∧ k ≤ finalSavedCount G F pos := by
  constructor
  · intro hle
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rcases hk with hkpos | hne
      · omega
      · obtain ⟨pos, hpos⟩ := exists_isFirefighterStrategy G F b mode hne
        exact ⟨pos, hpos, Nat.zero_le _⟩
    · by_cases hne : b = 0 ∨ (Fᶜ : Set V).Nonempty
      · obtain ⟨pos, hpos, heq⟩ :=
          exists_isFirefighterStrategy_eq_maxVerticesSavedMode G F b mode hne
        exact ⟨pos, hpos, hle.trans_eq heq.symm⟩
      · push Not at hne
        obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne.1
        have hF : F = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
          by_contra hx; exact (Set.eq_empty_iff_forall_notMem.mp hne.2 x hx).elim
        rw [hF, maxVerticesSavedMode_eq_zero_of_univ G (Nat.succ_pos b') mode] at hle
        omega
  · rintro ⟨pos, hpos, hle⟩
    exact hle.trans (le_csSup (bddAbove_savedCount G F b mode) ⟨pos, hpos, rfl⟩)

theorem maxVerticesSavedMode_le_iff [Finite V] {G : SimpleGraph V} {F : Set V} {b : ℕ}
    {mode : MoveMode} {k : ℕ} :
    maxVerticesSavedMode G F b mode ≤ k ↔
      ∀ pos : ℕ → Fin b → V,
        IsFirefighterStrategy G F b mode pos → finalSavedCount G F pos ≤ k := by
  constructor
  · intro hle pos hpos
    exact (le_csSup (bddAbove_savedCount G F b mode) ⟨pos, hpos, rfl⟩).trans hle
  · intro hall
    refine csSup_le' ?_
    rintro m ⟨pos, hpos, rfl⟩
    exact hall pos hpos

private lemma finite_savedWeight_set [Fintype V] (w : V → ℝ) (G : SimpleGraph V) (F : Set V)
    (b : ℕ) (mode : MoveMode) :
    {r : ℝ | ∃ pos : ℕ → Fin b → V,
      IsFirefighterStrategy G F b mode pos ∧ savedWeight w G F pos = r}.Finite := by
  classical
  refine Set.Finite.subset ((Set.finite_univ : (Set.univ : Set (Finset V)).Finite).image
    fun A : Finset V ↦ ∑ v ∈ A, w v) ?_
  rintro r ⟨pos, _, rfl⟩
  exact ⟨(finalSavedSet G F pos).toFinset, Set.mem_univ _, rfl⟩

theorem exists_isFirefighterStrategy_eq_weightedMaxSavedMode [Fintype V] (w : V → ℝ)
    (G : SimpleGraph V) (F : Set V) (b : ℕ) (mode : MoveMode)
    (hne : b = 0 ∨ (Fᶜ : Set V).Nonempty) :
    ∃ pos : ℕ → Fin b → V, IsFirefighterStrategy G F b mode pos ∧
      savedWeight w G F pos = weightedMaxSavedMode w G F b mode := by
  let S : Set ℝ := {r | ∃ pos : ℕ → Fin b → V,
    IsFirefighterStrategy G F b mode pos ∧ savedWeight w G F pos = r}
  obtain ⟨pos₀, hpos₀⟩ := exists_isFirefighterStrategy G F b mode hne
  have hSne : S.Nonempty := ⟨savedWeight w G F pos₀, pos₀, hpos₀, rfl⟩
  obtain ⟨pos, hpos, hr⟩ := hSne.csSup_mem (finite_savedWeight_set w G F b mode)
  exact ⟨pos, hpos, hr⟩

theorem le_weightedMaxSavedMode_iff [Fintype V] {w : V → ℝ} {G : SimpleGraph V} {F : Set V}
    {b : ℕ} {mode : MoveMode} (hne : b = 0 ∨ (Fᶜ : Set V).Nonempty) (r : ℝ) :
    r ≤ weightedMaxSavedMode w G F b mode ↔
      ∃ pos : ℕ → Fin b → V, IsFirefighterStrategy G F b mode pos ∧ r ≤ savedWeight w G F pos := by
  constructor
  · intro hle
    obtain ⟨pos, hpos, heq⟩ :=
      exists_isFirefighterStrategy_eq_weightedMaxSavedMode w G F b mode hne
    exact ⟨pos, hpos, hle.trans_eq heq.symm⟩
  · rintro ⟨pos, hpos, hle⟩
    exact hle.trans
      (le_csSup (finite_savedWeight_set w G F b mode).bddAbove ⟨pos, hpos, rfl⟩)

theorem weightedMaxSavedMode_one [Fintype V] (G : SimpleGraph V) (F : Set V) (b : ℕ)
    (mode : MoveMode) :
    weightedMaxSavedMode (fun _ ↦ (1 : ℝ)) G F b mode =
      (maxVerticesSavedMode G F b mode : ℝ) := by
  by_cases hne : b = 0 ∨ (Fᶜ : Set V).Nonempty
  · obtain ⟨pos₁, hpos₁, heq₁⟩ :=
      exists_isFirefighterStrategy_eq_weightedMaxSavedMode (fun _ ↦ (1 : ℝ)) G F b mode hne
    obtain ⟨pos₂, hpos₂, heq₂⟩ :=
      exists_isFirefighterStrategy_eq_maxVerticesSavedMode G F b mode hne
    apply le_antisymm
    · rw [← heq₁, savedWeight_one]
      exact_mod_cast (maxVerticesSavedMode_le_iff.mp le_rfl pos₁ hpos₁)
    · rw [← heq₂]
      exact (le_weightedMaxSavedMode_iff hne (finalSavedCount G F pos₂ : ℝ)).mpr
        ⟨pos₂, hpos₂, by simp only [savedWeight_one, le_rfl]⟩
  · push Not at hne
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne.1
    have hF : F = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
      by_contra hx; exact (Set.eq_empty_iff_forall_notMem.mp hne.2 x hx).elim
    have hempty : {r | ∃ pos : ℕ → Fin (b' + 1) → V,
        IsFirefighterStrategy G F (b' + 1) mode pos ∧
          savedWeight (fun _ ↦ (1 : ℝ)) G F pos = r} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro pos hpos _
      rw [hF] at hpos
      exact hpos.1 ⟨0, Nat.succ_pos b'⟩ (Set.mem_univ _)
    rw [weightedMaxSavedMode_def, hempty, Real.sSup_empty, hF,
      maxVerticesSavedMode_eq_zero_of_univ G (Nat.succ_pos b') mode, Nat.cast_zero]

/-- Isomorphism invariance of `maxVerticesSavedMode`. -/
theorem Iso.maxVerticesSavedMode_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (F : Set V) (b : ℕ) (mode : MoveMode) :
    maxVerticesSavedMode H (e '' F) b mode = maxVerticesSavedMode G F b mode := by
  have heq : {k | ∃ pos : ℕ → Fin b → W,
        IsFirefighterStrategy H (e '' F) b mode pos ∧ finalSavedCount H (e '' F) pos = k} =
      {k | ∃ pos : ℕ → Fin b → V,
        IsFirefighterStrategy G F b mode pos ∧ finalSavedCount G F pos = k} := by
    let mapPos (pos : ℕ → Fin b → V) : ℕ → Fin b → W := fun t i ↦ e (pos t i)
    have hdef : ∀ pos t, defendSeq (mapPos pos) t = e '' defendSeq pos t := by
      intro pos t
      ext w
      simp only [mem_defendSeq_iff, Set.mem_image]
      constructor
      · rintro ⟨s, hs, i, rfl⟩; exact ⟨pos s i, ⟨s, hs, i, rfl⟩, rfl⟩
      · rintro ⟨v, ⟨s, hs, i, rfl⟩, rfl⟩; exact ⟨s, hs, i, rfl⟩
    have hburn : ∀ pos t, burntSeq H (e '' F) (mapPos pos) t = e '' burntSeq G F pos t := by
      intro pos t
      induction t with
      | zero => simp [burntSeq_zero]
      | succ t ih =>
        ext w
        simp only [burntSeq_succ, Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, ih, hdef]
        constructor
        · rintro (⟨v, hv, rfl⟩ | ⟨⟨y, ⟨u, hu, rfl⟩, hadj⟩, hndef⟩)
          · exact ⟨v, Or.inl hv, rfl⟩
          · refine ⟨e.symm w, Or.inr ⟨⟨u, hu, ?_⟩, fun hmem ↦ hndef ⟨_, hmem, by simp⟩⟩, by simp⟩
            exact e.map_adj_iff.mp (by simpa using hadj)
        · rintro ⟨v, hv | ⟨⟨u, hu, hadj⟩, hndef⟩, rfl⟩
          · exact Or.inl ⟨v, hv, rfl⟩
          · exact Or.inr ⟨⟨e u, ⟨u, hu, rfl⟩, e.map_adj_iff.mpr hadj⟩,
              fun ⟨y, hy, hyw⟩ ↦ hndef (e.injective hyw ▸ hy)⟩
    have hstrat : ∀ pos,
        IsFirefighterStrategy H (e '' F) b mode (mapPos pos) ↔
          IsFirefighterStrategy G F b mode pos := fun pos ↦ by
      refine ⟨fun hh ↦ ⟨fun i hi ↦ hh.1 i ⟨pos 0 i, hi, rfl⟩, fun t i ↦ ?_⟩,
          fun hg ↦ ⟨fun i ⟨v, hv, hveq⟩ ↦ hg.1 i (e.injective hveq ▸ hv), fun t i ↦ ?_⟩⟩
      · have h2 := hh.2 t i
        rw [hburn] at h2
        refine ⟨fun hmem ↦ h2.1 ⟨pos (t + 1) i, hmem, rfl⟩, ?_⟩
        cases mode with
        | unrestricted => trivial
        | dist d =>
          rcases h2.2 with ⟨w, hw⟩
          refine ⟨(w.map e.symm.toHom).copy (e.symm_apply_apply _) (e.symm_apply_apply _), ?_⟩
          rw [Walk.length_copy, Walk.length_map]
          exact hw
        | pathRestricted d =>
          rcases h2.2 with ⟨hu, hv, w, hw⟩
          have hu' : pos t i ∉ G.burntSeq F pos (t + 1) := fun h ↦ hu ⟨_, h, rfl⟩
          have hv' : pos (t + 1) i ∉ G.burntSeq F pos (t + 1) := fun h ↦ hv ⟨_, h, rfl⟩
          let φ : H.induce (e '' G.burntSeq F pos (t + 1))ᶜ →g
              G.induce (G.burntSeq F pos (t + 1))ᶜ :=
            { toFun := fun z ↦ ⟨e.symm z.1, fun h ↦ z.2 ⟨_, h, by simp⟩⟩
              map_rel' := by
                rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
                exact e.symm.map_adj_iff.mpr hab }
          refine ⟨hu', hv', (w.map φ).copy (Subtype.ext (e.symm_apply_apply _))
            (Subtype.ext (e.symm_apply_apply _)), ?_⟩
          rw [Walk.length_copy, Walk.length_map]
          exact hw
      · have h2 := hg.2 t i
        refine ⟨?_, ?_⟩
        · rw [hburn]; rintro ⟨v, hv, hveq⟩; exact h2.1 (e.injective hveq ▸ hv)
        · cases mode with
          | unrestricted => trivial
          | dist d =>
            rcases h2.2 with ⟨w, hw⟩
            exact ⟨w.map e.toHom, by rw [Walk.length_map]; exact hw⟩
          | pathRestricted d =>
            rcases h2.2 with ⟨hu, hv, w, hw⟩
            rw [hburn]
            have hu' : mapPos pos t i ∉ ⇑e '' G.burntSeq F pos (t + 1) := by
              rintro ⟨v, hv', hveq⟩; exact hu (e.injective hveq ▸ hv')
            have hv' : mapPos pos (t + 1) i ∉ ⇑e '' G.burntSeq F pos (t + 1) := by
              rintro ⟨v, hv', hveq⟩; exact hv (e.injective hveq ▸ hv')
            let φ : G.induce (G.burntSeq F pos (t + 1))ᶜ →g
                H.induce (⇑e '' G.burntSeq F pos (t + 1))ᶜ :=
              { toFun := fun z ↦ ⟨e z.1, by rintro ⟨x, hx, hxe⟩; exact z.2 (e.injective hxe ▸ hx)⟩
                map_rel' := by rintro ⟨a, ha⟩ ⟨b, hb⟩ hab; exact e.map_adj_iff.mpr hab }
            refine ⟨hu', hv', (w.map φ).copy rfl rfl, ?_⟩
            rw [Walk.length_copy, Walk.length_map]
            exact hw
    have hcount : ∀ pos, finalSavedCount H (e '' F) (mapPos pos) = finalSavedCount G F pos := by
      intro pos
      have himg : finalSavedSet H (e '' F) (mapPos pos) = e '' finalSavedSet G F pos := by
        ext w
        simp only [finalSavedSet_def, finalBurntSet_def, Set.mem_compl_iff, Set.mem_iUnion,
          hburn, Set.mem_image]
        constructor
        · intro hw
          exact ⟨e.symm w, fun ⟨t, ht⟩ ↦ hw ⟨t, e.symm w, ht, by simp⟩, by simp⟩
        · rintro ⟨v, hv, rfl⟩ ⟨t, u, hu, hueq⟩
          exact hv ⟨t, e.injective hueq ▸ hu⟩
      rw [finalSavedCount_def, himg, Set.ncard_image_of_injective _ e.injective,
        finalSavedCount_def]
    ext k
    constructor
    · rintro ⟨pos, hpos, rfl⟩
      let pos' : ℕ → Fin b → V := fun t i ↦ e.symm (pos t i)
      have hmp : mapPos pos' = pos := by ext t i; simp [mapPos, pos']
      refine ⟨pos', (hstrat pos').mp (hmp.symm ▸ hpos), ?_⟩
      simpa [hmp] using (hcount pos').symm
    · rintro ⟨pos, hpos, rfl⟩
      exact ⟨mapPos pos, (hstrat pos).mpr hpos, hcount pos⟩
  rw [maxVerticesSavedMode_def, heq, maxVerticesSavedMode_def]

theorem maxVerticesSavedPath_le_maxVerticesSavedDist [Finite V] (G : SimpleGraph V) (F : Set V)
    (b : ℕ) (d : ℕ∞) :
    maxVerticesSavedPath G F b d ≤ maxVerticesSavedDist G F b d := by
  refine maxVerticesSavedMode_le_iff.mpr fun pos hpos ↦ ?_
  exact le_csSup (bddAbove_savedCount G F b (.dist d)) ⟨pos, hpos.weaken_dist, rfl⟩

theorem maxVerticesSavedDist_le_maxVerticesSaved [Finite V] (G : SimpleGraph V) (F : Set V)
    (b : ℕ) (d : ℕ∞) :
    maxVerticesSavedDist G F b d ≤ maxVerticesSaved G F b := by
  refine maxVerticesSavedMode_le_iff.mpr fun pos hpos ↦ ?_
  exact le_csSup (bddAbove_savedCount G F b .unrestricted) ⟨pos, hpos.weaken_unrestricted, rfl⟩

theorem maxVerticesSavedDist_mono [Finite V] (G : SimpleGraph V) (F : Set V) (b : ℕ)
    {d₁ d₂ : ℕ∞} (hd : d₁ ≤ d₂) :
    maxVerticesSavedDist G F b d₁ ≤ maxVerticesSavedDist G F b d₂ := by
  refine maxVerticesSavedMode_le_iff.mpr fun pos hpos ↦ ?_
  exact le_csSup (bddAbove_savedCount G F b (.dist d₂)) ⟨pos, hpos.mono_mode_dist hd, rfl⟩

theorem maxVerticesSavedPath_mono [Finite V] (G : SimpleGraph V) (F : Set V) (b : ℕ)
    {d₁ d₂ : ℕ∞} (hd : d₁ ≤ d₂) :
    maxVerticesSavedPath G F b d₁ ≤ maxVerticesSavedPath G F b d₂ := by
  refine maxVerticesSavedMode_le_iff.mpr fun pos hpos ↦ ?_
  exact le_csSup (bddAbove_savedCount G F b (.pathRestricted d₂)) ⟨pos, hpos.mono_mode_path hd, rfl⟩

/-- When `d = 0`, `DRMVS` and `DPRMVS` coincide (Firebreak regime where firefighters never move
after turn `0`). -/
theorem maxVerticesSavedDist_zero_eq_maxVerticesSavedPath_zero (G : SimpleGraph V) (F : Set V)
    (b : ℕ) :
    maxVerticesSavedDist G F b 0 = maxVerticesSavedPath G F b 0 := by
  have heq : {k | ∃ pos : ℕ → Fin b → V,
        IsFirefighterStrategy G F b (.dist 0) pos ∧ finalSavedCount G F pos = k} =
      {k | ∃ pos : ℕ → Fin b → V,
        IsFirefighterStrategy G F b (.pathRestricted 0) pos ∧ finalSavedCount G F pos = k} := by
    ext k
    constructor <;> rintro ⟨pos, hpos, rfl⟩
    · refine ⟨pos, ⟨hpos.1, fun t i ↦ ⟨(hpos.2 t i).1, ?_⟩⟩, rfl⟩
      have h0 := (canStepMove_zero_iff (d := .dist 0) (Or.inl rfl)
        (hpos.not_mem_burntSeq (t + 1) t i)).mp (hpos.2 t i).2
      rw [← h0]
      exact canStepMove_self (hpos.not_mem_burntSeq (t + 1) t i)
    · exact ⟨pos, hpos.weaken_dist, rfl⟩
  rw [maxVerticesSavedDist, maxVerticesSavedMode_def, heq]
  rfl

/-- When `G` is connected and `G.ediam ≤ d`, `DRMVS(G, F; b, d) = MVS(G, F; b)`. -/
theorem maxVerticesSavedDist_eq_maxVerticesSaved_of_ediam_le (G : SimpleGraph V)
    (hconn : G.Connected) {d : ℕ∞} (hd : G.ediam ≤ d) (F : Set V) (b : ℕ) :
    maxVerticesSavedDist G F b d = maxVerticesSaved G F b := by
  have heq : {k | ∃ pos : ℕ → Fin b → V,
        IsFirefighterStrategy G F b (.dist d) pos ∧ finalSavedCount G F pos = k} =
      {k | ∃ pos : ℕ → Fin b → V,
        IsFirefighterStrategy G F b .unrestricted pos ∧ finalSavedCount G F pos = k} := by
    ext k
    constructor
    · rintro ⟨pos, hpos, rfl⟩; exact ⟨pos, hpos.weaken_unrestricted, rfl⟩
    · rintro ⟨pos, hpos, rfl⟩
      refine ⟨pos, ⟨hpos.1, fun t i ↦ ⟨(hpos.2 t i).1, ?_⟩⟩, rfl⟩
      exact (canStepMove_dist_iff G _ d _ _).mpr ⟨hconn _ _, G.edist_le_ediam.trans hd⟩
  rw [maxVerticesSavedDist, maxVerticesSavedMode_def, heq]
  rfl

/-- On a connected finite graph, setting `d = max G.diam 1` (or `d = G.diam`) makes `DRMVS` agree
with `MVS`. -/
theorem maxVerticesSavedDist_diam_eq_maxVerticesSaved [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) (F : Set V) (b : ℕ) :
    maxVerticesSavedDist G F b G.diam = maxVerticesSaved G F b := by
  have : Nonempty V := hconn.nonempty
  have hfin : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
  exact maxVerticesSavedDist_eq_maxVerticesSaved_of_ediam_le G hconn
    (ENat.natCast_toNat hfin).ge F b

theorem maxVerticesSavedDist_max_diam_one_eq_maxVerticesSaved [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) (F : Set V) (b : ℕ) :
    maxVerticesSavedDist G F b (max G.diam 1) = maxVerticesSaved G F b := by
  have : Nonempty V := hconn.nonempty
  have hfin : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
  have hed : G.ediam ≤ (max G.diam 1 : ℕ) :=
    calc G.ediam = (G.diam : ℕ∞) := (ENat.natCast_toNat hfin).symm
      _ ≤ (max G.diam 1 : ℕ∞) := Nat.cast_le.mpr (le_max_left _ _)
  exact maxVerticesSavedDist_eq_maxVerticesSaved_of_ediam_le G hconn hed F b

end Optimization

/-! ### 4. Auxiliary Bipartite Perfect Matching Move Check & Weak Compositions -/

section BipartiteAndCompositions

variable {V : Type*}

/-- Auxiliary bipartite matching relation on `Fin b × Fin b` verifying whether firefighter positions
`q : Fin b → V` can be obtained from `p : Fin b → V` in one step under `CanStepMove G burnt mode`.
-/
def stepMoveRel (G : SimpleGraph V) (burnt : Set V) (mode : MoveMode)
    {b : ℕ} (p q : Fin b → V) (i j : Fin b) : Prop :=
  CanStepMove G burnt mode (p i) (q j)

lemma stepMoveRel_def (G : SimpleGraph V) (burnt : Set V) (mode : MoveMode)
    {b : ℕ} (p q : Fin b → V) (i j : Fin b) :
    stepMoveRel G burnt mode p q i j = CanStepMove G burnt mode (p i) (q j) := rfl

@[simp, grind =]
lemma stepMoveRel_iff (G : SimpleGraph V) (burnt : Set V) (mode : MoveMode)
    {b : ℕ} (p q : Fin b → V) (i j : Fin b) :
    stepMoveRel G burnt mode p q i j ↔ CanStepMove G burnt mode (p i) (q j) := Iff.rfl

/-- A step move `(p ↦ q)` admits an agent assignment `π : Equiv.Perm (Fin b)` moving firefighter `i`
from `p i` to `q (π i)` if and only if the auxiliary bipartite relation `stepMoveRel` admits a
perfect matching `BipartiteAssignment.IsPerfectMatching`. -/
theorem exists_perm_canStepMove_iff_isPerfectMatching (G : SimpleGraph V) (burnt : Set V)
    (mode : MoveMode) {b : ℕ} (p q : Fin b → V) :
    (∃ π : Equiv.Perm (Fin b), ∀ i : Fin b, CanStepMove G burnt mode (p i) (q (π i))) ↔
      ∃ m : Fin b ≃ Fin b, BipartiteAssignment.IsPerfectMatching (stepMoveRel G burnt mode p q) m :=
  ⟨fun ⟨π, h⟩ ↦ ⟨π, h⟩, fun ⟨m, h⟩ ↦ ⟨m, h⟩⟩

/-- Canonical stars-and-bars equivalence between weak compositions of `B` into `n` nonnegative
parts (`{c : Fin n → ℕ // ∑ i, c i = B}`) and `B`-element multisets `Sym (Fin n) B`. -/
noncomputable def weakCompositionEquivSym (n B : ℕ) :
    {c : Fin n → ℕ // ∑ i : Fin n, c i = B} ≃ Sym (Fin n) B where
  toFun c :=
    ⟨∑ i : Fin n, Multiset.replicate (c.1 i) i, by
      simpa [Multiset.card_sum] using c.2⟩
  invFun s :=
    ⟨fun i ↦ s.1.count i, by
      rw [← Finset.sum_subset (Finset.subset_univ s.1.toFinset)
        fun i _ hi ↦ Multiset.count_eq_zero.mpr (by simpa using hi),
        Multiset.toFinset_sum_count_eq, s.2]⟩
  left_inv c := by
    ext i
    simp [Multiset.count_sum', Multiset.count_replicate]
  right_inv s := by
    ext i
    simp [Multiset.count_sum', Multiset.count_replicate]

@[simp]
lemma weakCompositionEquivSym_apply (n B : ℕ) (c : {c : Fin n → ℕ // ∑ i : Fin n, c i = B}) :
    (weakCompositionEquivSym n B c : Multiset (Fin n)) =
      ∑ i : Fin n, Multiset.replicate (c.1 i) i := rfl

@[simp]
lemma weakCompositionEquivSym_symm_apply (n B : ℕ) (s : Sym (Fin n) B) (i : Fin n) :
    ((weakCompositionEquivSym n B).symm s).1 i = s.1.count i := rfl

/-- Bounded weak-composition equivalence on finite `Fin n → Fin (B + 1)` vectors. -/
noncomputable def weakCompositionFinEquivSym (n B : ℕ) :
    {c : Fin n → Fin (B + 1) // ∑ i : Fin n, (c i).1 = B} ≃ Sym (Fin n) B where
  toFun c := weakCompositionEquivSym n B ⟨fun i ↦ (c.1 i).1, c.2⟩
  invFun s :=
    ⟨fun i ↦ ⟨(weakCompositionEquivSym n B |>.symm s).1 i, by
      have hle : s.1.count i ≤ s.1.card := Multiset.count_le_card i s.1
      rw [s.2] at hle
      exact Nat.lt_succ_of_le hle⟩,
      (weakCompositionEquivSym n B |>.symm s).2⟩
  left_inv c := by
    ext i
    have h := congrArg (fun x ↦ x.1 i) ((weakCompositionEquivSym n B).left_inv
      ⟨fun i ↦ (c.1 i).1, c.2⟩)
    exact h
  right_inv s := (weakCompositionEquivSym n B).right_inv s

@[simp]
lemma weakCompositionFinEquivSym_apply (n B : ℕ)
    (c : {c : Fin n → Fin (B + 1) // ∑ i : Fin n, (c i).1 = B}) :
    (weakCompositionFinEquivSym n B c : Multiset (Fin n)) =
      ∑ i : Fin n, Multiset.replicate (c.1 i).1 i := rfl

@[simp]
lemma weakCompositionFinEquivSym_symm_apply (n B : ℕ) (s : Sym (Fin n) B) (i : Fin n) :
    (((weakCompositionFinEquivSym n B).symm s).1 i : ℕ) = s.1.count i := rfl

/-- Number of weak compositions of `B` into `n` nonnegative parts: `binom(n + B - 1, B)`. -/
theorem natCard_weakCompositions (n B : ℕ) :
    Nat.card {c : Fin n → ℕ // ∑ i : Fin n, c i = B} = (n + B - 1).choose B := by
  rw [Nat.card_congr (weakCompositionEquivSym n B), Sym.natCard_sym_eq_choose,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `Fintype.card` version of the stars-and-bars count on bounded weak compositions. -/
theorem card_weakCompositions (n B : ℕ) :
    Fintype.card {c : Fin n → Fin (B + 1) // ∑ i : Fin n, (c i).1 = B} =
      (n + B - 1).choose B := by
  classical
  have h := Fintype.card_congr (weakCompositionFinEquivSym n B)
  simpa [Sym.card_sym_eq_choose] using h

end BipartiteAndCompositions

/-! ### 5. Concrete Finite-Graph Separating Witnesses -/

section Witnesses

private lemma pathGraph_five_not_mem_walk {S : Set (Fin 5)} (h2 : (⟨2, by omega⟩ : Fin 5) ∈ S)
    {a b : ↥Sᶜ} (w : ((pathGraph 5).induce Sᶜ).Walk a b) :
    (a.1.1 < 2 ↔ b.1.1 < 2) := by
  induction w with
  | nil => exact Iff.rfl
  | @cons u v _ huv _ ih =>
    have hadj : (pathGraph 5).Adj u.1 v.1 := huv
    rw [pathGraph_adj] at hadj
    have hu2 : u.1.1 ≠ 2 := fun h ↦ u.2 (by rw [show u.1 = ⟨2, by omega⟩ from Fin.ext h]; exact h2)
    have hv2 : v.1.1 ≠ 2 := fun h ↦ v.2 (by rw [show v.1 = ⟨2, by omega⟩ from Fin.ext h]; exact h2)
    have hstep : u.1.1 < 2 ↔ v.1.1 < 2 := by omega
    exact hstep.trans ih

/-- On `P_5` with initial fire at the center vertex `2` and `b = 1`, classical `MVS = 3`
(saving `{0, 1, 4}` by defending `1` on turn `0` and jumping to `4` on turn `1`). -/
theorem maxVerticesSaved_pathGraph_five_two :
    maxVerticesSaved (pathGraph 5) {⟨2, by omega⟩} 1 = 3 := by
  let c : Fin 5 := ⟨2, by omega⟩
  change maxVerticesSaved (pathGraph 5) {c} 1 = 3
  apply le_antisymm
  · refine maxVerticesSavedMode_le_iff.mpr fun pos hpos ↦ ?_
    have hc : c ∉ Set.range (pos 0) := fun ⟨i, hi⟩ ↦ hpos.1 i (hi ▸ Set.mem_singleton c)
    have hadj1 : (pathGraph 5).Adj c ⟨1, by omega⟩ := by rw [pathGraph_adj]; simp [c]
    have hadj3 : (pathGraph 5).Adj c ⟨3, by omega⟩ := by rw [pathGraph_adj]; simp [c]
    have h1_or_3 : (⟨1, by omega⟩ : Fin 5) ∈ finalBurntSet (pathGraph 5) {c} pos ∨
        (⟨3, by omega⟩ : Fin 5) ∈ finalBurntSet (pathGraph 5) {c} pos := by
      by_cases h1 : (⟨1, by omega⟩ : Fin 5) = pos 0 0
      · right
        refine burntSeq_subset_finalBurntSet _ _ _ 1 (Or.inr ⟨⟨c, rfl, hadj3⟩, ?_⟩)
        rintro ⟨i, hi⟩
        rw [Fin.eq_zero i] at hi
        exact absurd (h1.trans hi) (by decide)
      · left
        refine burntSeq_subset_finalBurntSet _ _ _ 1 (Or.inr ⟨⟨c, rfl, hadj1⟩, ?_⟩)
        rintro ⟨i, hi⟩
        rw [Fin.eq_zero i] at hi
        exact h1 hi.symm
    have h2sub : ∀ x : Fin 5, x ≠ c → x ∈ finalBurntSet (pathGraph 5) {c} pos →
        2 ≤ (finalBurntSet (pathGraph 5) {c} pos).ncard := by
      intro x hxc hx
      have hsub : ({c, x} : Set (Fin 5)) ⊆ finalBurntSet (pathGraph 5) {c} pos := by
        rintro y (rfl | rfl)
        · exact burntSeq_subset_finalBurntSet _ _ _ 0 rfl
        · exact hx
      have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
      rwa [Set.ncard_pair (Ne.symm hxc)] at hcard
    have hburn2 : 2 ≤ (finalBurntSet (pathGraph 5) {c} pos).ncard := by
      rcases h1_or_3 with h1 | h3
      · exact h2sub ⟨1, by omega⟩ (by simp [c, Fin.ext_iff]) h1
      · exact h2sub ⟨3, by omega⟩ (by simp [c, Fin.ext_iff]) h3
    rw [finalSavedCount_eq_card_sub, Fintype.card_fin]
    omega
  · let pos₀ : Fin 2 → Fin 1 → Fin 5 := fun t _ ↦ if t.1 = 0 then ⟨1, by omega⟩ else ⟨4, by omega⟩
    let pos := freezeSchedule 1 pos₀
    have hp0 : pos 0 0 = ⟨1, by omega⟩ := rfl
    have hp1 : pos 1 0 = ⟨4, by omega⟩ := rfl
    have hpos : IsFirefighterStrategy (pathGraph 5) {c} 1 .unrestricted pos := by
      refine isFirefighterStrategy_freeze (T := 1) (pos₀ := pos₀) ?_ ?_
      · intro i
        rw [Fin.eq_zero i]
        intro hc1
        exact absurd (congrArg Fin.val hc1) (by decide)
      · intro t ht i
        have ht0 : t = 0 := by omega
        subst ht0
        rw [Fin.eq_zero i]
        change (⟨4, by omega⟩ : Fin 5) ∉ burntSeq (pathGraph 5) {c} pos (0 + 1) ∧ True
        refine ⟨?_, trivial⟩
        rintro (h4c | ⟨⟨u, hu, hadj⟩, _⟩)
        · exact absurd h4c (by simp [c, Fin.ext_iff])
        · have hu2 : u = c := hu
          subst hu2
          rw [pathGraph_adj] at hadj
          simp [c] at hadj
    have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩} : Set (Fin 5)) ⊆
        finalSavedSet (pathGraph 5) {c} pos := by
      have hburn_sub : ∀ t, burntSeq (pathGraph 5) {c} pos t ⊆ {c, ⟨3, by omega⟩} := by
        intro t
        induction t with
        | zero => rintro x rfl; left; rfl
        | succ t ih =>
          rintro x (hx | ⟨⟨u, hu, hadj⟩, hndef⟩)
          · exact ih hx
          · rcases ih hu with rfl | rfl <;>
              (rw [pathGraph_adj] at hadj; simp only [c] at hadj)
            · have hx13 : x.1 = 1 ∨ x.1 = 3 := by omega
              rcases hx13 with hx1 | hx3
              · exfalso
                apply hndef
                refine defendSeq_mono pos (Nat.zero_le t) ?_
                exact ⟨0, by rw [hp0]; exact Fin.ext hx1.symm⟩
              · right; exact Fin.ext hx3
            · have hx24 : x.1 = 2 ∨ x.1 = 4 := by omega
              rcases hx24 with hx2 | hx4
              · left; exact Fin.ext hx2
              · exfalso
                apply hndef
                rcases Nat.eq_zero_or_pos t with rfl | htpos
                · exact absurd hu (by simp [burntSeq_zero, c])
                · exact (mem_defendSeq_iff pos).mpr
                    ⟨1, by omega, 0, by rw [hp1]; exact Fin.ext hx4.symm⟩
      intro x hx hburn
      rw [finalBurntSet_def, Set.mem_iUnion] at hburn
      rcases hburn with ⟨t, ht⟩
      have ht' := hburn_sub t ht
      rcases hx with rfl | rfl | rfl <;> rcases ht' with h | h <;>
        exact absurd h (by simp [c, Fin.ext_iff])
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hcard : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩} : Set (Fin 5)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
    rw [hcard] at hle
    exact (le_maxVerticesSavedMode_iff (Or.inl (by omega))).mpr ⟨pos, hpos, hle⟩

/-- On `P_5` with initial fire at the center `2` and `b = 1`, distance-path-restricted
`DPRMVS(P_5, {2}; 1, d) = 2` for every `d : ℕ∞` (even `d = diam P_5` or `d = ⊤`), strictly
separating `DPRMVS` from `MVS = DRMVS(diam) = 3`. -/
theorem maxVerticesSavedPath_pathGraph_five_two (d : ℕ∞) :
    maxVerticesSavedPath (pathGraph 5) {⟨2, by omega⟩} 1 d = 2 := by
  let c : Fin 5 := ⟨2, by omega⟩
  change maxVerticesSavedPath (pathGraph 5) {c} 1 d = 2
  apply le_antisymm
  · refine maxVerticesSavedMode_le_iff.mpr fun pos hpos ↦ ?_
    have hc0 : pos 0 0 ≠ c := fun h ↦ hpos.1 0 (h ▸ rfl)
    have hstay : ∀ t, (pos 0 0).1 < 2 ↔ (pos t 0).1 < 2 := by
      intro t
      induction t with
      | zero => exact Iff.rfl
      | succ t ih =>
        refine ih.trans ?_
        rcases (hpos.2 t 0).2 with ⟨_, _, w, _⟩
        have hc_burn : c ∈ burntSeq (pathGraph 5) {c} pos (t + 1) :=
          burntSeq_mono _ _ _ (Nat.zero_le _) (Set.mem_singleton c)
        exact pathGraph_five_not_mem_walk hc_burn w
    have hburn3 : (pos 0 0).1 < 2 →
        ({c, ⟨3, by omega⟩, ⟨4, by omega⟩} : Set (Fin 5)) ⊆
          finalBurntSet (pathGraph 5) {c} pos := by
      intro hlt
      have hndef3 : (⟨3, by omega⟩ : Fin 5) ∉ defendSeq pos 0 := by
        rintro ⟨i, hi⟩
        rw [Fin.eq_zero i] at hi
        have hval : (pos 0 0).1 = 3 := congrArg Fin.val hi
        omega
      have hb3 : (⟨3, by omega⟩ : Fin 5) ∈ burntSeq (pathGraph 5) {c} pos 1 :=
        Or.inr ⟨⟨c, rfl, by rw [pathGraph_adj]; simp [c]⟩, hndef3⟩
      have hndef4 : (⟨4, by omega⟩ : Fin 5) ∉ defendSeq pos 1 := by
        rw [mem_defendSeq_iff]
        rintro ⟨s, _, i, hi⟩
        have hlt_s := (hstay s).mp hlt
        rw [Fin.eq_zero i] at hi
        have hval : (pos s 0).1 = 4 := congrArg Fin.val hi
        omega
      have hb4 : (⟨4, by omega⟩ : Fin 5) ∈ burntSeq (pathGraph 5) {c} pos 2 :=
        Or.inr ⟨⟨⟨3, by omega⟩, hb3, by rw [pathGraph_adj]; simp⟩, hndef4⟩
      rintro x (rfl | rfl | rfl)
      · exact burntSeq_subset_finalBurntSet _ _ _ 0 rfl
      · exact burntSeq_subset_finalBurntSet _ _ _ 1 hb3
      · exact burntSeq_subset_finalBurntSet _ _ _ 2 hb4
    have hburn1 : 2 < (pos 0 0).1 →
        ({⟨0, by omega⟩, ⟨1, by omega⟩, c} : Set (Fin 5)) ⊆
          finalBurntSet (pathGraph 5) {c} pos := by
      intro hgt
      have hndef1 : (⟨1, by omega⟩ : Fin 5) ∉ defendSeq pos 0 := by
        rintro ⟨i, hi⟩
        rw [Fin.eq_zero i] at hi
        have hval : (pos 0 0).1 = 1 := congrArg Fin.val hi
        omega
      have hb1 : (⟨1, by omega⟩ : Fin 5) ∈ burntSeq (pathGraph 5) {c} pos 1 :=
        Or.inr ⟨⟨c, rfl, by rw [pathGraph_adj]; simp [c]⟩, hndef1⟩
      have hndef0 : (⟨0, by omega⟩ : Fin 5) ∉ defendSeq pos 1 := by
        rw [mem_defendSeq_iff]
        rintro ⟨s, _, i, hi⟩
        have hnlt : ¬ (pos s 0).1 < 2 := fun hs ↦ by
          have := (hstay s).mpr hs
          omega
        rw [Fin.eq_zero i] at hi
        have hval : (pos s 0).1 = 0 := congrArg Fin.val hi
        omega
      have hb0 : (⟨0, by omega⟩ : Fin 5) ∈ burntSeq (pathGraph 5) {c} pos 2 :=
        Or.inr ⟨⟨⟨1, by omega⟩, hb1, by rw [pathGraph_adj]; simp⟩, hndef0⟩
      rintro x (rfl | rfl | rfl)
      · exact burntSeq_subset_finalBurntSet _ _ _ 2 hb0
      · exact burntSeq_subset_finalBurntSet _ _ _ 1 hb1
      · exact burntSeq_subset_finalBurntSet _ _ _ 0 rfl
    have h3 : 3 ≤ (finalBurntSet (pathGraph 5) {c} pos).ncard := by
      rcases Nat.lt_trichotomy (pos 0 0).1 2 with hlt | heq | hgt
      · have hle := Set.ncard_le_ncard (hburn3 hlt) (Set.toFinite _)
        rwa [Set.ncard_insert_of_notMem (by simp [c, Fin.ext_iff]),
          Set.ncard_pair (by simp [Fin.ext_iff])] at hle
      · exact absurd (Fin.ext heq) hc0
      · have hle := Set.ncard_le_ncard (hburn1 hgt) (Set.toFinite _)
        rwa [Set.ncard_insert_of_notMem (by simp [c, Fin.ext_iff]),
          Set.ncard_pair (by simp [c, Fin.ext_iff])] at hle
    rw [finalSavedCount_eq_card_sub, Fintype.card_fin]
    omega
  · let pos : ℕ → Fin 1 → Fin 5 := fun _ _ ↦ ⟨1, by omega⟩
    have hpos : IsFirefighterStrategy (pathGraph 5) {c} 1 (.pathRestricted d) pos := by
      refine ⟨fun i ↦ by simp [pos, c], fun t i ↦ ?_⟩
      have hn : pos (t + 1) i ∉ burntSeq (pathGraph 5) {c} pos (t + 1) := by
        have h0 : pos 0 i ∉ ({c} : Set (Fin 5)) := by simp [pos, c]
        induction t with
        | zero =>
          rintro (hF | ⟨_, hndef⟩)
          · exact h0 hF
          · exact hndef ⟨i, rfl⟩
        | succ t ih =>
          rintro (hprev | ⟨_, hndef⟩)
          · exact ih hprev
          · exact hndef ((mem_defendSeq_iff pos).mpr ⟨0, Nat.zero_le _, i, rfl⟩)
      exact ⟨hn, canStepMove_self hn⟩
    have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Set (Fin 5)) ⊆
        finalSavedSet (pathGraph 5) {c} pos := by
      have hburn_sub : ∀ t,
          burntSeq (pathGraph 5) {c} pos t ⊆ {c, ⟨3, by omega⟩, ⟨4, by omega⟩} := by
        intro t
        induction t with
        | zero => rintro x rfl; left; rfl
        | succ t ih =>
          rintro x (hx | ⟨⟨u, hu, hadj⟩, hndef⟩)
          · exact ih hx
          · have h1def : (⟨1, by omega⟩ : Fin 5) ∈ defendSeq pos t :=
              (mem_defendSeq_iff pos).mpr ⟨0, Nat.zero_le _, 0, rfl⟩
            have hne1 : x ≠ ⟨1, by omega⟩ := fun h ↦ hndef (h ▸ h1def)
            have hxlt : x.1 < 5 := x.isLt
            rcases ih hu with rfl | rfl | rfl <;>
              (rw [pathGraph_adj] at hadj; simp only [c] at hadj)
            · have hx13 : x.1 = 1 ∨ x.1 = 3 := by omega
              rcases hx13 with hx1 | hx3
              · exact absurd (Fin.ext hx1) hne1
              · right; left; exact Fin.ext hx3
            · have hx24 : x.1 = 2 ∨ x.1 = 4 := by omega
              rcases hx24 with hx2 | hx4
              · left; exact Fin.ext hx2
              · right; right; exact Fin.ext hx4
            · have hx3 : x.1 = 3 := by omega
              right; left; exact Fin.ext hx3
      intro x hx hburn
      rw [finalBurntSet_def, Set.mem_iUnion] at hburn
      rcases hburn with ⟨t, ht⟩
      rcases hx with rfl | rfl <;>
        rcases hburn_sub t ht with h | h | h <;> exact absurd h (by simp [c, Fin.ext_iff])
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair (by decide)] at hle
    exact (le_maxVerticesSavedMode_iff (Or.inl (by omega))).mpr ⟨pos, hpos, hle⟩

end Witnesses

end SimpleGraph
