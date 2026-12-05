module

public import PaperLib.Combinatorics.SimpleGraph.OddColoring

import PaperLib.Combinatorics.SimpleGraph.GallaiTree
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Proper Conflict-Free Vertex Colorings and List Colorings

Theory of proper conflict-free (PCF) vertex colorings, proper conflict-free list
colorings, and proper conflict-free $(\mathrm{degree} + k)$-choosability on canonical `SimpleGraph`
carriers.

## Main declarations

- **Core PCF API**: `SimpleGraph.HasUniqueColorAt`, `SimpleGraph.uniqueColorSet`,
  `SimpleGraph.AdmitsUniqueColorAt`, `SimpleGraph.IsProperConflictFreeColoring`,
  `SimpleGraph.IsProperConflictFreeListColoring`, `SimpleGraph.IsProperConflictFreeListColorable`,
  `SimpleGraph.IsProperConflictFreeDegreePlusChoosable`, plus decidability, isomorphism,
  connected-component, monotonicity, degree-$1$/$2$, and neighborhood-locality lemmas.
- **Exact $C_5$ characterization**:
  `SimpleGraph.isProperConflictFreeColoring_cycleGraph_five_iff_injective`,
  `SimpleGraph.not_isProperConflictFreeListColorable_cycleGraph_five_iff`,
  `SimpleGraph.not_isProperConflictFreeDegreePlusChoosable_cycleGraph_five_two`,
  `SimpleGraph.isProperConflictFreeListColorable_of_iso_cycleGraph_five_of_exists_five`.
- **Cycles & $2$-regular graphs**:
  `SimpleGraph.isProperConflictFreeDegreePlusChoosable_cycleGraph_two`,
  `SimpleGraph.isProperConflictFreeDegreePlusChoosable_of_connected_of_isRegularOfDegree_two`.
- **Neighborhood extensions**: `SimpleGraph.exists_extend_coloring_of_isIndepSet`,
  `SimpleGraph.exists_extend_coloring_of_coupled_pair`.
- **Conjecture & witnesses**: `SimpleGraph.ProperConflictFreeDegreePlusTwoConjecture`,
  `SimpleGraph.properConflictFreeDegreePlusTwoConjecture_iff`, and `[Nontrivial]` witnesses.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Core Proper Conflict-Free Definitions and Basic API -/

section ConflictFreeDefs
variable {V W C : Type*}

/-- Color `α` appears exactly once in the open neighborhood of `v` in `G` under `c`. -/
def HasUniqueColorAt (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq C]
    (c : V → C) (v : V) (α : C) : Prop := (G.colorClassNeighbors c v α).card = 1

lemma hasUniqueColorAt_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq C]
    (c : V → C) (v : V) (α : C) :
    G.HasUniqueColorAt c v α = ((G.colorClassNeighbors c v α).card = 1) := rfl

@[simp, grind =] lemma hasUniqueColorAt_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] {c : V → C} {v : V} {α : C} :
    G.HasUniqueColorAt c v α ↔ (G.colorClassNeighbors c v α).card = 1 := Iff.rfl

/-- `G.HasUniqueColorAt c v α` holds if and only if there is a unique neighbor of `v` assigned
color `α`. -/
theorem hasUniqueColorAt_iff_existsUnique {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] {c : V → C} {v : V} {α : C} :
    G.HasUniqueColorAt c v α ↔ ∃! u : V, G.Adj v u ∧ c u = α := by
  rw [hasUniqueColorAt_iff, Finset.card_eq_one]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u,
      mem_colorClassNeighbors_iff.mp (hu ▸ Finset.mem_singleton_self u),
      fun w hw ↦ Finset.mem_singleton.mp (hu ▸ mem_colorClassNeighbors_iff.mpr hw)⟩,
    fun ⟨u, hu, huniq⟩ ↦ ⟨u, ?_⟩⟩
  ext w; simp only [mem_colorClassNeighbors_iff, Finset.mem_singleton]
  exact ⟨huniq w, fun h ↦ h ▸ hu⟩

/-- A uniquely occurring neighbor color occurs an odd number of times. -/
theorem HasUniqueColorAt.hasOddColorAt {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] {c : V → C} {v : V} {α : C} (h : G.HasUniqueColorAt c v α) :
    G.HasOddColorAt c v α := by
  rw [hasOddColorAt_iff, hasUniqueColorAt_iff.mp h]; exact odd_one

/-- The set of colors appearing exactly once in the open neighborhood of `v` under `c`
(commonly denoted $\mathcal{U}_c(v, G)$). -/
def uniqueColorSet (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq C]
    (c : V → C) (v : V) : Set C := {α : C | G.HasUniqueColorAt c v α}

lemma uniqueColorSet_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq C]
    (c : V → C) (v : V) :
    G.uniqueColorSet c v = {α : C | G.HasUniqueColorAt c v α} := rfl

@[simp, grind =] lemma mem_uniqueColorSet_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] {c : V → C} {v : V} {α : C} :
    α ∈ G.uniqueColorSet c v ↔ G.HasUniqueColorAt c v α := Iff.rfl

/-- Vertex `v` satisfies the conflict-free coloring condition under `c`: if `v` is non-isolated,
then some color appears exactly once in its open neighborhood. -/
def AdmitsUniqueColorAt (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq C]
    (c : V → C) (v : V) : Prop := 0 < G.degree v → ∃ α : C, G.HasUniqueColorAt c v α

lemma admitsUniqueColorAt_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq C]
    (c : V → C) (v : V) :
    G.AdmitsUniqueColorAt c v = (0 < G.degree v → ∃ α : C, G.HasUniqueColorAt c v α) := rfl

@[simp, grind =] lemma admitsUniqueColorAt_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] {c : V → C} {v : V} :
    G.AdmitsUniqueColorAt c v ↔
      (0 < G.degree v → ∃ α : C, G.HasUniqueColorAt c v α) := Iff.rfl

lemma admitsUniqueColorAt_iff_nonempty_uniqueColorSet {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq C] {c : V → C} {v : V} :
    G.AdmitsUniqueColorAt c v ↔ (0 < G.degree v → (G.uniqueColorSet c v).Nonempty) := Iff.rfl

lemma HasUniqueColorAt.admitsUniqueColorAt {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] {c : V → C} {v : V} {α : C} (h : G.HasUniqueColorAt c v α) :
    G.AdmitsUniqueColorAt c v := fun _ ↦ ⟨α, h⟩

lemma admitsUniqueColorAt_of_degree_eq_zero {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] (c : V → C) {v : V} (hv : G.degree v = 0) :
    G.AdmitsUniqueColorAt c v := fun hpos ↦ absurd (hv ▸ hpos) (lt_irrefl 0)

/-- Every vertex admitting a unique neighbor color also admits an odd-multiplicity color. -/
theorem AdmitsUniqueColorAt.admitsOddColorAt {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] {c : V → C} {v : V} (h : G.AdmitsUniqueColorAt c v) :
    G.AdmitsOddColorAt c v := fun hv ↦
  let ⟨α, hα⟩ := h hv; ⟨α, hα.hasOddColorAt⟩

/-- Every degree-$1$ vertex satisfies `SimpleGraph.AdmitsUniqueColorAt` under every coloring. -/
theorem admitsUniqueColorAt_of_degree_one {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] (c : V → C) {v : V} (hv : G.degree v = 1) :
    G.AdmitsUniqueColorAt c v := fun _ ↦ by
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (G.card_neighborFinset_eq_degree v ▸ hv)
  refine ⟨c u, ?_⟩
  have hf : G.colorClassNeighbors c v (c u) = {u} := by
    ext x; rw [colorClassNeighbors_def, Finset.mem_filter, hu, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ rfl⟩⟩
  rw [hasUniqueColorAt_iff, hf, Finset.card_singleton]

/-- A degree-$2$ vertex `w` with distinct neighbors `u, v` admits a unique neighbor color under `c`
if and only if `u` and `v` receive distinct colors. -/
theorem admitsUniqueColorAt_of_degree_two_iff_ne {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq C] {c : V → C} {w u v : V} (hd : G.degree w = 2)
    (hu : G.Adj w u) (hv : G.Adj w v) (huv : u ≠ v) :
    G.AdmitsUniqueColorAt c w ↔ c u ≠ c v := by
  classical
  refine ⟨fun hadm ↦
      (admitsOddColorAt_of_degree_two_iff_ne hd hu hv huv).mp hadm.admitsOddColorAt,
    fun hne ↦ HasUniqueColorAt.admitsUniqueColorAt (α := c u) ?_⟩
  have hN : G.neighborFinset w = {u, v} := neighborFinset_eq_pair_of_degree_two hd hu hv huv
  have hf : G.colorClassNeighbors c w (c u) = {u} := by
    ext x
    simp only [colorClassNeighbors_def, hN, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun ⟨hx, hcx⟩ ↦ hx.elim id fun h ↦ absurd (h ▸ hcx).symm hne,
      fun h ↦ ⟨Or.inl h, h ▸ rfl⟩⟩
  rw [hasUniqueColorAt_iff, hf, Finset.card_singleton]

/-- A *proper conflict-free (PCF) coloring* of `G` is a proper vertex coloring in which every
non-isolated vertex admits a color appearing exactly once in its open neighborhood. -/
def IsProperConflictFreeColoring (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] (c : V → C) : Prop :=
  G.IsProperColoring c ∧ ∀ v : V, G.AdmitsUniqueColorAt c v

lemma isProperConflictFreeColoring_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] (c : V → C) :
    G.IsProperConflictFreeColoring c =
      (G.IsProperColoring c ∧ ∀ v : V, G.AdmitsUniqueColorAt c v) := rfl

@[simp, grind =] lemma isProperConflictFreeColoring_iff {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq C] {c : V → C} :
    G.IsProperConflictFreeColoring c ↔
      G.IsProperColoring c ∧ ∀ v : V, G.AdmitsUniqueColorAt c v := Iff.rfl

lemma IsProperConflictFreeColoring.isProperColoring {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq C] {c : V → C} (hc : G.IsProperConflictFreeColoring c) :
    G.IsProperColoring c := hc.1

lemma IsProperConflictFreeColoring.admitsUniqueColorAt {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq C] {c : V → C} (hc : G.IsProperConflictFreeColoring c)
    (v : V) : G.AdmitsUniqueColorAt c v := hc.2 v

/-- Every proper conflict-free coloring is an odd coloring. -/
theorem IsProperConflictFreeColoring.isOddColoring {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq C] {c : V → C} (hc : G.IsProperConflictFreeColoring c) :
    G.IsOddColoring c := ⟨hc.1, fun v ↦ (hc.2 v).admitsOddColorAt⟩

/-- A *proper conflict-free `L`-coloring* of `G` is a proper conflict-free coloring `c` such that
`c v ∈ L v` for every vertex `v`. -/
def IsProperConflictFreeListColoring (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] (L : V → Finset C) (c : V → C) : Prop :=
  (∀ v : V, c v ∈ L v) ∧ G.IsProperConflictFreeColoring c

lemma isProperConflictFreeListColoring_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] (L : V → Finset C) (c : V → C) :
    G.IsProperConflictFreeListColoring L c =
      ((∀ v : V, c v ∈ L v) ∧ G.IsProperConflictFreeColoring c) := rfl

@[simp, grind =] lemma isProperConflictFreeListColoring_iff {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq C] {L : V → Finset C} {c : V → C} :
    G.IsProperConflictFreeListColoring L c ↔
      (∀ v : V, c v ∈ L v) ∧ G.IsProperConflictFreeColoring c := Iff.rfl

lemma IsProperConflictFreeListColoring.mem_list {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq C] {L : V → Finset C} {c : V → C}
    (hc : G.IsProperConflictFreeListColoring L c) (v : V) : c v ∈ L v := hc.1 v

lemma IsProperConflictFreeListColoring.isProperConflictFreeColoring {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq C] {L : V → Finset C} {c : V → C}
    (hc : G.IsProperConflictFreeListColoring L c) : G.IsProperConflictFreeColoring c := hc.2

/-- Enlarging color lists preserves proper conflict-free list colorings. -/
theorem IsProperConflictFreeListColoring.mono_list {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq C] {L₁ L₂ : V → Finset C} {c : V → C}
    (hc : G.IsProperConflictFreeListColoring L₁ c) (hL : ∀ v : V, L₁ v ⊆ L₂ v) :
    G.IsProperConflictFreeListColoring L₂ c := ⟨fun v ↦ hL v (hc.1 v), hc.2⟩

/-- A graph `G` is *proper conflict-free `L`-colorable* if it admits a proper conflict-free
`L`-coloring. -/
def IsProperConflictFreeListColorable (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] (L : V → Finset C) : Prop :=
  ∃ c : V → C, G.IsProperConflictFreeListColoring L c

lemma isProperConflictFreeListColorable_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] (L : V → Finset C) :
    G.IsProperConflictFreeListColorable L =
      ∃ c : V → C, G.IsProperConflictFreeListColoring L c := rfl

@[simp, grind =] lemma isProperConflictFreeListColorable_iff {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq C] {L : V → Finset C} :
    G.IsProperConflictFreeListColorable L ↔
      ∃ c : V → C, G.IsProperConflictFreeListColoring L c := Iff.rfl

/-- Enlarging color lists preserves proper conflict-free list colorability. -/
theorem IsProperConflictFreeListColorable.mono_list {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq C] {L₁ L₂ : V → Finset C}
    (h : G.IsProperConflictFreeListColorable L₁) (hL : ∀ v : V, L₁ v ⊆ L₂ v) :
    G.IsProperConflictFreeListColorable L₂ := let ⟨c, hc⟩ := h; ⟨c, hc.mono_list hL⟩

/-- `SimpleGraph.HasUniqueColorAt` is independent of the `DecidableRel G.Adj` instance. -/
theorem hasUniqueColorAt_congr_decidable (G : SimpleGraph V) [Fintype V] [DecidableEq C]
    (c : V → C) (v : V) (α : C) (d₁ d₂ : DecidableRel G.Adj) :
    @HasUniqueColorAt V C G _ d₁ _ c v α ↔ @HasUniqueColorAt V C G _ d₂ _ c v α := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- `SimpleGraph.uniqueColorSet` is independent of the `DecidableRel G.Adj` instance. -/
theorem uniqueColorSet_congr_decidable (G : SimpleGraph V) [Fintype V] [DecidableEq C]
    (c : V → C) (v : V) (d₁ d₂ : DecidableRel G.Adj) :
    @uniqueColorSet V C G _ d₁ _ c v = @uniqueColorSet V C G _ d₂ _ c v := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- `SimpleGraph.AdmitsUniqueColorAt` is independent of the `DecidableRel G.Adj` instance. -/
theorem admitsUniqueColorAt_congr_decidable (G : SimpleGraph V) [Fintype V] [DecidableEq C]
    (c : V → C) (v : V) (d₁ d₂ : DecidableRel G.Adj) :
    @AdmitsUniqueColorAt V C G _ d₁ _ c v ↔ @AdmitsUniqueColorAt V C G _ d₂ _ c v := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- `SimpleGraph.IsProperConflictFreeColoring` is independent of `DecidableRel G.Adj`. -/
theorem isProperConflictFreeColoring_congr_decidable (G : SimpleGraph V) [Fintype V]
    [DecidableEq C] (c : V → C) (d₁ d₂ : DecidableRel G.Adj) :
    @IsProperConflictFreeColoring V C G _ d₁ _ c ↔
      @IsProperConflictFreeColoring V C G _ d₂ _ c := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- `SimpleGraph.IsProperConflictFreeListColoring` is independent of `DecidableRel G.Adj`. -/
theorem isProperConflictFreeListColoring_congr_decidable (G : SimpleGraph V) [Fintype V]
    [DecidableEq C] (L : V → Finset C) (c : V → C) (d₁ d₂ : DecidableRel G.Adj) :
    @IsProperConflictFreeListColoring V C G _ d₁ _ L c ↔
      @IsProperConflictFreeListColoring V C G _ d₂ _ L c := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- `SimpleGraph.IsProperConflictFreeListColorable` is independent of `DecidableRel G.Adj`. -/
theorem isProperConflictFreeListColorable_congr_decidable (G : SimpleGraph V) [Fintype V]
    [DecidableEq C] (L : V → Finset C) (d₁ d₂ : DecidableRel G.Adj) :
    @IsProperConflictFreeListColorable V C G _ d₁ _ L ↔
      @IsProperConflictFreeListColorable V C G _ d₂ _ L := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- A finite simple graph `G` is *proper conflict-free $(\mathrm{degree} + k)$-choosable* if it
admits a proper conflict-free `L`-coloring for every `L : V → Finset ℕ` satisfying
`|L(v)| ≥ d_G(v) + k` for all `v` (independent of `Fintype` and `DecidableRel` instances). -/
def IsProperConflictFreeDegreePlusChoosable (G : SimpleGraph V) [Finite V] (k : ℕ) : Prop :=
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  ∀ (L : V → Finset ℕ), (∀ v : V, G.degree v + k ≤ (L v).card) →
    G.IsProperConflictFreeListColorable L

lemma isProperConflictFreeDegreePlusChoosable_def (G : SimpleGraph V) [Finite V] (k : ℕ) :
    G.IsProperConflictFreeDegreePlusChoosable k =
      (let _ : Fintype V := Fintype.ofFinite V
        let _ : DecidableRel G.Adj := Classical.decRel G.Adj
        ∀ (L : V → Finset ℕ), (∀ v : V, G.degree v + k ≤ (L v).card) →
          G.IsProperConflictFreeListColorable L) := rfl

private lemma degreePlusChoosable_congr_inst (G : SimpleGraph V) (k : ℕ)
    (f₁ f₂ : Fintype V) (d₁ d₂ : DecidableRel G.Adj) :
    (let _ := f₁; let _ := d₁
      ∀ L : V → Finset ℕ, (∀ v : V, G.degree v + k ≤ (L v).card) →
        G.IsProperConflictFreeListColorable L) ↔
    (let _ := f₂; let _ := d₂
      ∀ L : V → Finset ℕ, (∀ v : V, G.degree v + k ≤ (L v).card) →
        G.IsProperConflictFreeListColorable L) := by
  cases Subsingleton.elim f₁ f₂; cases Subsingleton.elim d₁ d₂; rfl

/-- Characterization of `SimpleGraph.IsProperConflictFreeDegreePlusChoosable` with respect to any
`Fintype V` and `DecidableRel G.Adj` instances. -/
theorem isProperConflictFreeDegreePlusChoosable_iff {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {k : ℕ} :
    G.IsProperConflictFreeDegreePlusChoosable k ↔
      ∀ (L : V → Finset ℕ), (∀ v : V, G.degree v + k ≤ (L v).card) →
        G.IsProperConflictFreeListColorable L := by
  rw [isProperConflictFreeDegreePlusChoosable_def]
  exact degreePlusChoosable_congr_inst G k _ _ _ _

/-- Proper conflict-free $(\mathrm{degree} + k)$-choosability yields a proper conflict-free
`L`-coloring for list assignments over *any* color type `C` with decidable equality. -/
theorem IsProperConflictFreeDegreePlusChoosable.isProperConflictFreeListColorable
    {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] [DecidableEq C] {k : ℕ}
    (hG : G.IsProperConflictFreeDegreePlusChoosable k) {L : V → Finset C}
    (hL : ∀ v : V, G.degree v + k ≤ (L v).card) :
    G.IsProperConflictFreeListColorable L := by
  set U : Finset C := Finset.univ.biUnion L
  let e : U ≃ Fin U.card := U.equivFin
  let emb (v : V) (a : {x // x ∈ L v}) : ℕ :=
    (e ⟨a.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, a.2⟩⟩).val
  let L' : V → Finset ℕ := fun v ↦ (L v).attach.image (emb v)
  have hL'_card : ∀ v : V, (L' v).card = (L v).card := fun v ↦ by
    have hinj : Function.Injective (emb v) := fun a b hab ↦
      Subtype.ext (congrArg (Subtype.val : U → C) (e.injective (Fin.ext hab)))
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  obtain ⟨c', hc'L, hc'prop, hc'uniq⟩ :=
    isProperConflictFreeDegreePlusChoosable_iff.mp hG L' (fun v ↦ (hL'_card v).symm ▸ hL v)
  have hlt : ∀ v : V, c' v < U.card := fun v ↦ by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (hc'L v); exact ha ▸ (e ⟨a.1, _⟩).isLt
  let c : V → C := fun v ↦ (e.symm ⟨c' v, hlt v⟩).1
  have hce : ∀ v w : V, c v = c w ↔ c' v = c' w := fun v w ↦ by
    simp only [c, Subtype.coe_inj, EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]
  refine ⟨c, fun v ↦ ?_, fun u v huv h ↦ hc'prop huv ((hce u v).mp h), fun v hv ↦ ?_⟩
  · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (hc'L v)
    have heq : c v = a.1 := by
      have : (⟨c' v, hlt v⟩ : Fin U.card) = e ⟨a.1, _⟩ := Fin.ext ha.symm
      dsimp only [c]; rw [this, Equiv.symm_apply_apply]
    rw [heq]; exact a.2
  · obtain ⟨α, hα⟩ := hc'uniq v hv
    obtain ⟨u, ⟨hvu, hcu⟩, huniq⟩ := hasUniqueColorAt_iff_existsUnique.mp hα
    exact ⟨c u, hasUniqueColorAt_iff_existsUnique.mpr ⟨u, ⟨hvu, rfl⟩,
      fun w ⟨hvw, hcw⟩ ↦ huniq w ⟨hvw, ((hce w u).mp hcw).trans hcu⟩⟩⟩

/-- Monotonicity of `SimpleGraph.IsProperConflictFreeDegreePlusChoosable` in `k`. -/
theorem IsProperConflictFreeDegreePlusChoosable.mono {G : SimpleGraph V} [Finite V]
    {k₁ k₂ : ℕ} (h : G.IsProperConflictFreeDegreePlusChoosable k₁) (hle : k₁ ≤ k₂) :
    G.IsProperConflictFreeDegreePlusChoosable k₂ := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [isProperConflictFreeDegreePlusChoosable_iff] at h ⊢
  exact fun L hL ↦ h L fun v ↦ le_trans (Nat.add_le_add_left hle _) (hL v)

/-- Every simple graph on an empty vertex type is proper conflict-free
$(\mathrm{degree} + k)$-choosable for every `k : ℕ`. -/
theorem isProperConflictFreeDegreePlusChoosable_of_isEmpty (G : SimpleGraph V) [Finite V]
    [IsEmpty V] (k : ℕ) : G.IsProperConflictFreeDegreePlusChoosable k := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [isProperConflictFreeDegreePlusChoosable_iff]
  exact fun _ _ ↦ ⟨isEmptyElim, fun v ↦ isEmptyElim v, fun u ↦ isEmptyElim u,
    fun v ↦ isEmptyElim v⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsProperConflictFreeColoring`. -/
theorem Iso.isProperConflictFreeColoring_iff {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V]
    [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableEq C] (e : G ≃g H)
    (c : W → C) :
    G.IsProperConflictFreeColoring (c ∘ e) ↔ H.IsProperConflictFreeColoring c := by
  have hcard : ∀ (v : V) (α : C),
      (H.colorClassNeighbors c (e v) α).card = (G.colorClassNeighbors (c ∘ e) v α).card := by
    intro v α
    have hmap : H.colorClassNeighbors c (e v) α =
        (G.colorClassNeighbors (c ∘ e) v α).map e.toEquiv.toEmbedding := by
      ext w
      simp only [mem_colorClassNeighbors_iff, Finset.mem_map, RelIso.coe_fn_toEquiv,
        Function.Embedding.coeFn_mk, Function.comp_apply]
      exact ⟨fun ⟨hadj, hcw⟩ ↦ ⟨e.symm w, ⟨by simpa using e.symm.map_adj_iff.mpr hadj,
          by simpa using hcw⟩, e.apply_symm_apply w⟩,
        fun ⟨u, ⟨hadj, hcu⟩, hw⟩ ↦ hw ▸ ⟨e.map_adj_iff.mpr hadj, hcu⟩⟩
    rw [hmap, Finset.card_map]
  refine ⟨fun hG ↦ ⟨fun u v huv ↦ by simpa using hG.1 (e.symm.map_adj_iff.mpr huv),
      fun w hw ↦ ?_⟩,
    fun hH ↦ ⟨fun _ _ huv ↦ hH.1 (e.map_adj_iff.mpr huv), fun v hv ↦ ?_⟩⟩
  · obtain ⟨α, hα⟩ := hG.2 (e.symm w) (by simpa [e.symm.degree_eq w] using hw)
    exact ⟨α, by rw [hasUniqueColorAt_iff, ← e.apply_symm_apply w, hcard]; exact hα⟩
  · obtain ⟨α, hα⟩ := hH.2 (e v) (by simpa [e.degree_eq v] using hv)
    exact ⟨α, by rwa [hasUniqueColorAt_iff, ← hcard v α]⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsProperConflictFreeListColorable`. -/
theorem Iso.isProperConflictFreeListColorable_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableEq C]
    (e : G ≃g H) (L : W → Finset C) :
    G.IsProperConflictFreeListColorable (L ∘ e) ↔ H.IsProperConflictFreeListColorable L := by
  refine ⟨fun ⟨c, hcL, hc⟩ ↦ ⟨c ∘ e.symm, fun w ↦ by simpa using hcL (e.symm w),
      (e.isProperConflictFreeColoring_iff (c ∘ e.symm)).mp ?_⟩,
    fun ⟨c, hcL, hc⟩ ↦
      ⟨c ∘ e, fun v ↦ hcL (e v), (e.isProperConflictFreeColoring_iff c).mpr hc⟩⟩
  convert hc using 1; ext v; simp

/-- Graph isomorphisms preserve and reflect
`SimpleGraph.IsProperConflictFreeDegreePlusChoosable`. -/
theorem Iso.isProperConflictFreeDegreePlusChoosable_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite V] [Finite W] (e : G ≃g H) (k : ℕ) :
    G.IsProperConflictFreeDegreePlusChoosable k ↔
      H.IsProperConflictFreeDegreePlusChoosable k := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  rw [G.isProperConflictFreeDegreePlusChoosable_iff,
    H.isProperConflictFreeDegreePlusChoosable_iff]
  refine ⟨fun hG L hL ↦ (e.isProperConflictFreeListColorable_iff L).mp
      (hG (L ∘ e) fun v ↦ by simpa [e.degree_eq v] using hL (e v)),
    fun hH L hL ↦ ?_⟩
  have h' := hH (L ∘ e.symm) fun w ↦ by simpa [e.symm.degree_eq w] using hL (e.symm w)
  have h'' := (e.isProperConflictFreeListColorable_iff (L ∘ e.symm)).mpr h'
  convert h'' using 1; ext v; simp

private lemma connectedComponent_induce_degree_and_colorClass {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq C] (comp : G.ConnectedComponent)
    [Fintype {v : V | G.connectedComponentMk v = comp}]
    (col₁ : V → C) (col₂ : {v : V | G.connectedComponentMk v = comp} → C)
    (hagree : ∀ x, col₂ x = col₁ x.1) (x : {v : V | G.connectedComponentMk v = comp}) :
    (G.induce {v : V | G.connectedComponentMk v = comp}).degree x = G.degree x.1 ∧
      ∀ α : C,
        ((G.induce {v : V | G.connectedComponentMk v = comp}).colorClassNeighbors col₂ x α).card
          = (G.colorClassNeighbors col₁ x.1 α).card := by
  have hmapN : G.neighborFinset x.1 =
      ((G.induce {v : V | G.connectedComponentMk v = comp}).neighborFinset x).map
        (Function.Embedding.subtype _) := by
    ext u
    simp only [mem_neighborFinset, Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists]
    exact ⟨fun hadj ↦ ⟨u,
      (ConnectedComponent.sound (Adj.reachable hadj.symm)).trans x.2, hadj, rfl⟩,
      fun ⟨_, _, hadj, hu⟩ ↦ hu ▸ hadj⟩
  refine ⟨by rw [← G.card_neighborFinset_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree, hmapN, Finset.card_map], fun α ↦ ?_⟩
  have hmapC : G.colorClassNeighbors col₁ x.1 α =
      ((G.induce {v : V | G.connectedComponentMk v = comp}).colorClassNeighbors col₂ x α).map
        (Function.Embedding.subtype _) := by
    ext u
    simp only [mem_colorClassNeighbors_iff, Finset.mem_map, Function.Embedding.coe_subtype,
      Subtype.exists]
    exact ⟨fun ⟨hadj, hcu⟩ ↦
      have hu := (ConnectedComponent.sound (Adj.reachable hadj.symm)).trans x.2
      ⟨u, hu, ⟨hadj, (hagree ⟨u, hu⟩).trans hcu⟩, rfl⟩,
      fun ⟨u, hu, ⟨hadj, hcu⟩, hux⟩ ↦
        hux ▸ ⟨hadj, (hagree ⟨u, hu⟩).symm.trans hcu⟩⟩
  rw [hmapC, Finset.card_map]

/-- A finite simple graph is proper conflict-free $(\mathrm{degree} + k)$-choosable if and only if
each of its connected components is proper conflict-free $(\mathrm{degree} + k)$-choosable. -/
theorem isProperConflictFreeDegreePlusChoosable_iff_forall_connectedComponent (G : SimpleGraph V)
    [Finite V] (k : ℕ) :
    G.IsProperConflictFreeDegreePlusChoosable k ↔
      ∀ c : G.ConnectedComponent,
        (G.induce {v : V | G.connectedComponentMk v = c}).IsProperConflictFreeDegreePlusChoosable
          k := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨fun hG comp ↦ ?_, fun hcomps ↦ ?_⟩
  · rw [isProperConflictFreeDegreePlusChoosable_iff]
    intro Lc hLc
    let L : V → Finset ℕ := fun v ↦
      if hv : G.connectedComponentMk v = comp then Lc ⟨v, hv⟩ else Finset.range (G.degree v + k)
    have hL : ∀ v : V, G.degree v + k ≤ (L v).card := fun v ↦ by
      by_cases hv : G.connectedComponentMk v = comp
      · simp only [L, dite_eq_left hv]
        have hcc := (connectedComponent_induce_degree_and_colorClass comp
          (fun _ ↦ (0 : ℕ)) (fun _ ↦ 0) (fun _ ↦ rfl) ⟨v, hv⟩).1
        exact hcc ▸ hLc ⟨v, hv⟩
      · simp [L, dite_eq_right hv]
    obtain ⟨col, hcolL, hcolP, hcolU⟩ :=
      (isProperConflictFreeDegreePlusChoosable_iff.mp hG) L hL
    refine ⟨fun x ↦ col x.1, fun x ↦ ?_, fun _ _ hxy ↦ hcolP hxy, fun x hx ↦ ?_⟩
    · have hx2 : G.connectedComponentMk x.1 = comp := x.2
      have hmem := hcolL x.1; dsimp only [L] at hmem; rwa [dite_eq_left hx2] at hmem
    · have hcc := connectedComponent_induce_degree_and_colorClass comp col (fun y ↦ col y.1)
        (fun _ ↦ rfl) x
      obtain ⟨α, hα⟩ := hcolU x.1 (hcc.1 ▸ hx)
      exact ⟨α, by rwa [hasUniqueColorAt_iff, hcc.2 α]⟩
  · rw [isProperConflictFreeDegreePlusChoosable_iff]
    intro L hL
    have hex : ∀ comp : G.ConnectedComponent,
        ∃ f : {v : V | G.connectedComponentMk v = comp} → ℕ,
          (G.induce {v : V | G.connectedComponentMk v = comp}).IsProperConflictFreeListColoring
            (fun x ↦ L x.1) f := fun comp ↦
      (isProperConflictFreeDegreePlusChoosable_iff.mp (hcomps comp)) (fun x ↦ L x.1) fun x ↦ by
        have hcc := (connectedComponent_induce_degree_and_colorClass comp
          (fun _ ↦ (0 : ℕ)) (fun _ ↦ 0) (fun _ ↦ rfl) x).1
        exact hcc.symm ▸ hL x.1
    choose f hf using hex
    have hcast : ∀ {c₁ c₂ : G.ConnectedComponent} (hc : c₁ = c₂) (v : V)
        (hv : G.connectedComponentMk v = c₁),
        f c₁ ⟨v, hv⟩ = f c₂ ⟨v, hv.trans hc⟩ := by rintro c _ rfl _ _; rfl
    refine ⟨fun v ↦ f (G.connectedComponentMk v) ⟨v, rfl⟩,
      fun v ↦ (hf (G.connectedComponentMk v)).1 ⟨v, rfl⟩,
      fun u v huv ↦ ?_, fun v hv ↦ ?_⟩
    · have hcomp : G.connectedComponentMk v = G.connectedComponentMk u :=
        ConnectedComponent.sound (Adj.reachable huv.symm)
      simpa only [hcast hcomp v rfl] using
        (hf (G.connectedComponentMk u)).2.1 (u := ⟨u, rfl⟩) (v := ⟨v, hcomp⟩) huv
    · set comp := G.connectedComponentMk v
      have hcc := connectedComponent_induce_degree_and_colorClass comp
        (fun w ↦ f (G.connectedComponentMk w) ⟨w, rfl⟩) (f comp)
        (fun ⟨w, hw⟩ ↦ (hcast hw w rfl).symm) ⟨v, rfl⟩
      obtain ⟨α, hα⟩ := (hf comp).2.2 ⟨v, rfl⟩ (hcc.1.symm ▸ hv)
      exact ⟨α, by rwa [hasUniqueColorAt_iff, ← hcc.2 α]⟩

/-- Two colorings agreeing on `G.neighborFinset v` induce the same `colorClassNeighbors` at `v`. -/
theorem colorClassNeighbors_of_eqOn_neighborFinset {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq C] {c₁ c₂ : V → C} {v : V}
    (heq : ∀ u ∈ G.neighborFinset v, c₁ u = c₂ u) (α : C) :
    G.colorClassNeighbors c₁ v α = G.colorClassNeighbors c₂ v α := by
  ext u; simp only [mem_colorClassNeighbors_iff]
  exact and_congr_right fun hadj ↦ by rw [heq u ((G.mem_neighborFinset v u).mpr hadj)]

/-- `HasUniqueColorAt` depends only on the coloring's restriction to `G.neighborFinset v`. -/
theorem hasUniqueColorAt_of_eqOn_neighborFinset {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq C] {c₁ c₂ : V → C} {v : V}
    (heq : ∀ u ∈ G.neighborFinset v, c₁ u = c₂ u) (α : C) :
    G.HasUniqueColorAt c₁ v α ↔ G.HasUniqueColorAt c₂ v α := by
  rw [hasUniqueColorAt_iff, hasUniqueColorAt_iff, colorClassNeighbors_of_eqOn_neighborFinset heq α]

/-- `AdmitsUniqueColorAt` depends only on the coloring's restriction to `G.neighborFinset v`. -/
theorem admitsUniqueColorAt_of_eqOn_neighborFinset {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq C] {c₁ c₂ : V → C} {v : V}
    (heq : ∀ u ∈ G.neighborFinset v, c₁ u = c₂ u) :
    G.AdmitsUniqueColorAt c₁ v ↔ G.AdmitsUniqueColorAt c₂ v := by
  simp only [admitsUniqueColorAt_iff, hasUniqueColorAt_of_eqOn_neighborFinset heq]

/-- Recoloring `w` to `α` preserves `HasUniqueColorAt` at `v` for any `β` distinct from both
`c w` and `α`. -/
theorem hasUniqueColorAt_update_of_ne {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] [DecidableEq C] {c : V → C} {v w : V} {α β : C}
    (hcw : c w ≠ β) (hα : α ≠ β) :
    G.HasUniqueColorAt (Function.update c w α) v β ↔ G.HasUniqueColorAt c v β := by
  rw [hasUniqueColorAt_iff, hasUniqueColorAt_iff, colorClassNeighbors_update_of_ne hcw hα]

/-- If `β` is a unique neighbor color at `v` distinct from `c w` and `α`, then `v` still admits
a unique neighbor color after recoloring `w` to `α`. -/
theorem admitsUniqueColorAt_update_of_ne {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] [DecidableEq C] {c : V → C} {v w : V} {α β : C}
    (h : G.HasUniqueColorAt c v β) (hcw : c w ≠ β) (hα : α ≠ β) :
    G.AdmitsUniqueColorAt (Function.update c w α) v :=
  ((hasUniqueColorAt_update_of_ne hcw hα).mpr h).admitsUniqueColorAt

end ConflictFreeDefs

/-! ### 2. Exact Characterization of the $5$-Cycle $C_5$ -/

section CycleFive
variable {V C : Type*}

/-- A coloring of the $5$-cycle `cycleGraph 5` is proper conflict-free if and only if it is
injective. -/
theorem isProperConflictFreeColoring_cycleGraph_five_iff_injective [DecidableEq C]
    {c : Fin 5 → C} :
    (cycleGraph 5).IsProperConflictFreeColoring c ↔ Function.Injective c := by
  have hdeg : ∀ i : Fin 5, (cycleGraph 5).degree i = 2 := fun i ↦
    cycleGraph_degree_three_le (n := 2) (v := i)
  refine ⟨fun ⟨hprop, huniq⟩ i j hij ↦ by_contra fun hne ↦ ?_, fun hinj ↦ ?_⟩
  · have hsub : ∀ k : Fin 5, c k ≠ c (k + 1) ∧ c k ≠ c (k + 2) := fun k ↦ by
      refine ⟨hprop (TauCeti.cycleGraph_adj_add_one (by omega) k), ?_⟩
      have h1 : (cycleGraph 5).Adj (k + 1) k := (TauCeti.cycleGraph_adj_add_one (by omega) k).symm
      have h2 : (cycleGraph 5).Adj (k + 1) (k + 2) := by
        have hk2 : k + 1 + 1 = k + 2 := by rw [add_assoc]; rfl
        rw [← hk2]; exact TauCeti.cycleGraph_adj_add_one (by omega) (k + 1)
      have hne' : k ≠ k + 2 := by fin_cases k <;> decide
      exact (admitsUniqueColorAt_of_degree_two_iff_ne (hdeg (k + 1)) h1 h2 hne').mp (huniq (k + 1))
    fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false]
    all_goals first
      | exact (hsub _).1 hij | exact (hsub _).1 hij.symm
      | exact (hsub _).2 hij | exact (hsub _).2 hij.symm
  · refine ⟨fun _ _ huv h ↦ huv.ne (hinj h), fun v ↦ ?_⟩
    have h1 : (cycleGraph 5).Adj v (v - 1) := by
      simpa using (TauCeti.cycleGraph_adj_add_one (m := 5) (by omega) (v - 1)).symm
    have h2 : (cycleGraph 5).Adj v (v + 1) := TauCeti.cycleGraph_adj_add_one (by omega) v
    have hne : v - 1 ≠ v + 1 := by fin_cases v <;> decide
    exact (admitsUniqueColorAt_of_degree_two_iff_ne (hdeg v) h1 h2 hne).mpr (hinj.ne hne)

private lemma exists_inj_of_fin_five_lists {L : Fin 5 → Finset C}
    (hL : ∀ i : Fin 5, 4 ≤ (L i).card) (hnot : ¬ ((∀ i j, L i = L j) ∧ (L 0).card = 4)) :
    ∃ c : Fin 5 → C, (∀ i : Fin 5, c i ∈ L i) ∧ Function.Injective c := by
  classical
  have hgreedy : ∀ (e : Fin 5 ≃ Fin 5) (a : C), a ∈ L (e 0) →
      (a ∉ L (e 4) ∨ 5 ≤ (L (e 4)).card) →
      ∃ c : Fin 5 → C, (∀ i, c i ∈ L i) ∧ Function.Injective c := by
    intro e a ha hlast
    obtain ⟨b, hb, hba⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := {a}) (t := L (e 1)) (by have := hL (e 1); simp only [Finset.card_singleton]; omega)
    obtain ⟨c₂, hc₂, hc₂n⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := {a, b}) (t := L (e 2))
      (by have := hL (e 2); have := Finset.card_le_two (a := a) (b := b); omega)
    obtain ⟨d, hd, hdn⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := {a, b, c₂}) (t := L (e 3))
      (by have := hL (e 3); have := Finset.card_le_three (a := a) (b := b) (c := c₂); omega)
    have h4 : ∃ f ∈ L (e 4), f ∉ ({a, b, c₂, d} : Finset C) := by
      rcases hlast with ha4 | hcard5
      · obtain ⟨f, hf, hfn⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := {b, c₂, d}) (t := L (e 4))
          (by have := hL (e 4); have := Finset.card_le_three (a := b) (b := c₂) (c := d); omega)
        refine ⟨f, hf, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hfn ⊢
        exact ⟨fun h ↦ ha4 (h ▸ hf), hfn⟩
      · refine Finset.exists_mem_notMem_of_card_lt_card (s := {a, b, c₂, d}) (t := L (e 4)) ?_
        have hle : ({a, b, c₂, d} : Finset C).card ≤ 4 :=
          le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_three)
        omega
    obtain ⟨f, hf, hfn⟩ := h4
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hba hc₂n hdn hfn
    let val : Fin 5 → C := ![a, b, c₂, d, f]
    have hval_inj : Function.Injective val := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [val]
    refine ⟨val ∘ e.symm, fun i ↦ ?_, hval_inj.comp e.symm.injective⟩
    rw [← e.apply_symm_apply i]; generalize e.symm i = k
    fin_cases k <;> simpa [val]
  by_cases h5 : ∃ i : Fin 5, 5 ≤ (L i).card
  · obtain ⟨i, hi⟩ := h5
    let e : Fin 5 ≃ Fin 5 := Equiv.swap 4 i
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (L (e 0)).card by have := hL (e 0); omega)
    exact hgreedy e a ha (Or.inr (by simpa [e] using hi))
  · push Not at h5
    have heq4 : ∀ i : Fin 5, (L i).card = 4 := fun i ↦
      le_antisymm (Nat.lt_succ_iff.mp (h5 i)) (hL i)
    obtain ⟨i, j, hij⟩ : ∃ i j : Fin 5, L i ≠ L j :=
      by_contra fun hall ↦ by push Not at hall; exact hnot ⟨hall, heq4 0⟩
    have hnot_sub : ¬ L i ⊆ L j := fun hsub ↦
      hij (Finset.eq_of_subset_of_card_le hsub (by rw [heq4 i, heq4 j]))
    obtain ⟨a, hai, haj⟩ := Finset.not_subset.mp hnot_sub
    have hij_ne : i ≠ j := fun h ↦ hij (h ▸ rfl)
    let e₁ : Fin 5 ≃ Fin 5 := Equiv.swap 0 i
    let e : Fin 5 ≃ Fin 5 := (Equiv.swap 4 (e₁.symm j)).trans e₁
    have h0ne : (0 : Fin 5) ≠ e₁.symm j := fun h ↦
      hij_ne (by simpa [e₁] using congrArg e₁ h)
    have he0 : e 0 = i := by
      dsimp only [e]; rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) h0ne]
      simp [e₁]
    have he4 : e 4 = j := by simp [e]
    exact hgreedy e a (he0 ▸ hai) (Or.inl (he4 ▸ haj))

/-- Exact characterization of list assignments of size at least $4$ for which $C_5$ is not proper
conflict-free list-colorable: this happens if and only if all five lists are equal and have
cardinality $4$. -/
theorem not_isProperConflictFreeListColorable_cycleGraph_five_iff [DecidableEq C]
    {L : Fin 5 → Finset C} (hL : ∀ i : Fin 5, 4 ≤ (L i).card) :
    ¬ (cycleGraph 5).IsProperConflictFreeListColorable L ↔
      (∀ i j : Fin 5, L i = L j) ∧ (L 0).card = 4 := by
  refine ⟨fun hnot ↦ by_contra fun hcond ↦ ?_, fun ⟨heq, hcard⟩ ⟨c, hcL, hc⟩ ↦ ?_⟩
  · obtain ⟨c, hcL, hinj⟩ := exists_inj_of_fin_five_lists hL hcond
    exact hnot ⟨c, hcL, isProperConflictFreeColoring_cycleGraph_five_iff_injective.mpr hinj⟩
  · have hinj := isProperConflictFreeColoring_cycleGraph_five_iff_injective.mp hc
    have hsub : Finset.univ.image c ⊆ L 0 := fun α hα ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hα; exact heq i 0 ▸ hcL i
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard] at hle
    omega

/-- The $5$-cycle $C_5$ is not proper conflict-free $(\mathrm{degree} + 2)$-choosable. -/
theorem not_isProperConflictFreeDegreePlusChoosable_cycleGraph_five_two :
    ¬ (cycleGraph 5).IsProperConflictFreeDegreePlusChoosable 2 := by
  intro h
  have hcol := (isProperConflictFreeDegreePlusChoosable_iff.mp h) (fun _ ↦ Finset.range 4)
    fun i ↦ by rw [cycleGraph_degree_three_le (n := 2) (v := i), Finset.card_range]
  exact ((not_isProperConflictFreeListColorable_cycleGraph_five_iff
    (L := fun _ ↦ Finset.range 4) (fun _ ↦ by simp)).mpr ⟨fun _ _ ↦ rfl, by simp⟩) hcol

/-- Any graph isomorphic to $C_5$ admits a proper conflict-free $L$-coloring whenever every list
has size at least $4$ and at least one list has size at least $5$. -/
theorem isProperConflictFreeListColorable_of_iso_cycleGraph_five_of_exists_five
    {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj] [DecidableEq C]
    (e : H ≃g cycleGraph 5) {L : V → Finset C} (h4 : ∀ v : V, 4 ≤ (L v).card)
    (h5 : ∃ v : V, 5 ≤ (L v).card) :
    H.IsProperConflictFreeListColorable L := by
  have hL : ∀ i : Fin 5, 4 ≤ (L (e.symm i)).card := fun i ↦ h4 (e.symm i)
  have hnot : ¬ ((∀ i j : Fin 5, L (e.symm i) = L (e.symm j)) ∧ (L (e.symm 0)).card = 4) := by
    rintro ⟨heq, hcard⟩; obtain ⟨v, hv⟩ := h5
    have hv' : (L (e.symm (e v))).card = 4 := by rw [heq (e v) 0, hcard]
    simp only [RelIso.symm_apply_apply] at hv'; omega
  have hC5 : (cycleGraph 5).IsProperConflictFreeListColorable (L ∘ e.symm) :=
    by_contra fun hn ↦ hnot ((not_isProperConflictFreeListColorable_cycleGraph_five_iff hL).mp hn)
  have hH := (e.isProperConflictFreeListColorable_iff (L ∘ e.symm)).mpr hC5
  convert hH using 1; ext v; simp

end CycleFive

/-! ### 3. Cycle PCF $(\mathrm{degree} + 2)$-Choosability and $2$-Regular Classification -/

section CyclesAndTwoRegular
variable {V C : Type*}

private lemma fin_add_one_val {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := by
  have hi := i.isLt
  have h1 : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]; split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show i.val + 1 = n by omega, Nat.mod_self]

private lemma fin_add_two_val {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (i + 2).val = if i.val + 2 < n then i.val + 2 else i.val + 2 - n := by
  have hi := i.isLt
  have h2 : (2 : Fin n).val = 2 := by change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h2]; split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma fin_sub_one_ne_add_one {m : ℕ} (v : Fin (m + 3)) : v - 1 ≠ v + 1 := fun heq ↦ by
  have h2 : (v - 1) + 2 = v - 1 := by
    rw [show (2 : Fin (m + 3)) = 1 + 1 from rfl, ← add_assoc, sub_add_cancel]; exact heq.symm
  have hval := congrArg Fin.val h2
  rw [fin_add_two_val (by omega)] at hval; have := (v - 1).isLt; split_ifs at hval <;> omega

private lemma isProperConflictFreeColoring_cycleGraph_of_ne_one_two {m : ℕ} [DecidableEq C]
    {c : Fin (m + 3) → C} (h1 : ∀ i : Fin (m + 3), c i ≠ c (i + 1))
    (h2 : ∀ i : Fin (m + 3), c i ≠ c (i + 2)) :
    (cycleGraph (m + 3)).IsProperConflictFreeColoring c := by
  refine ⟨fun u v huv ↦ ?_, fun v ↦ ?_⟩
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with h | h
    · rw [h]; exact h1 u
    · rw [h]; exact (h1 v).symm
  · have hdeg : (cycleGraph (m + 3)).degree v = 2 := cycleGraph_degree_three_le
    have ha1 : (cycleGraph (m + 3)).Adj v (v - 1) := by
      simpa using (TauCeti.cycleGraph_adj_add_one (m := m + 3) (by omega) (v - 1)).symm
    have ha2 : (cycleGraph (m + 3)).Adj v (v + 1) :=
      TauCeti.cycleGraph_adj_add_one (m := m + 3) (by omega) v
    refine (admitsUniqueColorAt_of_degree_two_iff_ne hdeg ha1 ha2 (fin_sub_one_ne_add_one v)).mpr ?_
    have hshift : (v - 1) + 2 = v + 1 := by
      rw [show (2 : Fin (m + 3)) = 1 + 1 from rfl, ← add_assoc, sub_add_cancel]
    exact hshift ▸ h2 (v - 1)

private lemma cycleGraph_four_color_pattern (m : ℕ) :
    ∃ idx : Fin (m + 6) → Fin 4,
      ∀ i : Fin (m + 6), idx i ≠ idx (i + 1) ∧ idx i ≠ idx (i + 2) := by
  let g (k : ℕ) : ℕ :=
    if (m + 6) % 3 = 0 then k % 3
    else if (m + 6) % 3 = 1 then (if k = m + 5 then 3 else k % 3)
    else if k < m + 2 then (if k = m + 1 then 3 else k % 3) else k - (m + 2)
  have hg : ∀ k < m + 6, g k < 4 := fun k hk ↦ by dsimp only [g]; split_ifs <;> omega
  refine ⟨fun i ↦ ⟨g i.val, hg i.val i.isLt⟩, fun i ↦ ?_⟩
  have h1 := fin_add_one_val (by omega) i; have h2 := fin_add_two_val (by omega) i
  have hi := i.isLt
  constructor <;> intro heq <;> replace heq := congrArg Fin.val heq <;> dsimp only [g] at heq
  · rw [h1] at heq; split_ifs at heq <;> omega
  · rw [h2] at heq; split_ifs at heq <;> omega

private lemma cycleGraph_auto_shift_reflect {m : ℕ} (i : Fin (m + 3)) (rev : Bool) :
    ∃ e : cycleGraph (m + 3) ≃g cycleGraph (m + 3),
      e 0 = (if rev then i + 1 else i) ∧ e 1 = (if rev then i else i + 1) := by
  cases rev
  · exact ⟨⟨⟨fun k ↦ i + k, fun k ↦ k - i, fun k ↦ by simp, fun k ↦ by simp⟩,
      fun {a b} ↦ by simp [cycleGraph_adj]⟩, by simp, by simp⟩
  · exact ⟨⟨⟨fun k ↦ (i + 1) - k, fun k ↦ (i + 1) - k, fun k ↦ by simp,
      fun k ↦ by simp⟩, fun {a b} ↦ by simp [cycleGraph_adj, or_comm]⟩, by simp, by simp⟩

private lemma cycleGraph_listColorable_of_diff_zero_one {m : ℕ} {L : Fin (m + 6) → Finset ℕ}
    (hL : ∀ i : Fin (m + 6), 4 ≤ (L i).card) {α : ℕ} (hα0 : α ∈ L 0)
    (hα1 : α ∉ L 1) : (cycleGraph (m + 6)).IsProperConflictFreeListColorable L := by
  let n := m + 6
  let v : ℕ → Fin (m + 6) := fun k ↦ ⟨(n - k % n) % n, Nat.mod_lt _ (by omega)⟩
  have hv0 : v 0 = 0 := Fin.ext (by simp [v, n])
  have hbuild : ∀ r : ℕ, r ≤ m + 5 →
      ∃ f : ℕ → ℕ, f 0 = α ∧ (∀ k < r, f k ∈ L (v k)) ∧
        (∀ k, 1 ≤ k → k < r → f k ≠ f (k - 1)) ∧
        (∀ k, 2 ≤ k → k < r → f k ≠ f (k - 2)) ∧ (m + 4 < r → f (m + 4) ≠ α) := by
    intro r hr; induction r with
    | zero => exact ⟨fun _ ↦ α, rfl, fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
        fun _ _ _ ↦ by omega, fun _ _ _ ↦ by omega, fun _ ↦ by omega⟩
    | succ r ih =>
      obtain ⟨f, hf0, hfL, hf1, hf2, hfn2⟩ := ih (by omega)
      by_cases hr0 : r = 0
      · subst hr0
        exact ⟨f, hf0, fun k hk ↦ by rw [show k = 0 by omega]; simpa [hv0, hf0] using hα0,
          fun _ _ _ ↦ by omega, fun _ _ _ ↦ by omega, fun _ ↦ by omega⟩
      · let forb : Finset ℕ := if r = m + 4 then {f (r - 1), f (r - 2), α}
          else if r = 1 then {f 0} else {f (r - 1), f (r - 2)}
        have hforb_card : forb.card ≤ 3 := by
          dsimp only [forb]; split_ifs
          · exact Finset.card_le_three
          · simp
          · exact le_trans Finset.card_le_two (by decide)
        obtain ⟨col, hcolL, hcolN⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := forb) (t := L (v r)) (by have := hL (v r); omega)
        let f' : ℕ → ℕ := fun k ↦ if k = r then col else f k
        refine ⟨f', by simp [f', Ne.symm hr0, hf0], fun k hk ↦ ?_, fun k h1 hk ↦ ?_,
          fun k h2 hk ↦ ?_, fun hlt ↦ ?_⟩
        · by_cases hkr : k = r
          · subst hkr; simpa [f'] using hcolL
          · simpa [f', hkr] using hfL k (by omega)
        · by_cases hkr : k = r
          · subst hkr; simp only [f', ite_true, ite_eq_right (show k - 1 ≠ k by omega)]
            dsimp only [forb] at hcolN; split_ifs at hcolN with h1' h2'
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcolN; exact hcolN.1
            · subst h2'; simpa using hcolN
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcolN; exact hcolN.1
          · simpa [f', hkr, show k - 1 ≠ r by omega] using hf1 k h1 (by omega)
        · by_cases hkr : k = r
          · subst hkr; simp only [f', ite_true, ite_eq_right (show k - 2 ≠ k by omega)]
            dsimp only [forb] at hcolN; split_ifs at hcolN with h1' h2'
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcolN; exact hcolN.2.1
            · omega
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcolN; exact hcolN.2
          · simpa [f', hkr, show k - 2 ≠ r by omega] using hf2 k h2 (by omega)
        · by_cases hrm : r = m + 4
          · subst hrm; simp only [f', ite_true]; dsimp only [forb] at hcolN
            simp only [ite_true, Finset.mem_insert, Finset.mem_singleton, not_or] at hcolN
            exact hcolN.2.2
          · simpa [f', Ne.symm hrm] using hfn2 (by omega)
  obtain ⟨f, hf0, hfL, hf1, hf2, hfn2⟩ := hbuild (m + 5) le_rfl
  have hcard1 : ({f (m + 4), f (m + 3), f 1} : Finset ℕ).card < (L 1).card := by
    have := hL 1; have := Finset.card_le_three (a := f (m + 4)) (b := f (m + 3)) (c := f 1); omega
  obtain ⟨col1, hcol1L, hcol1N⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard1
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcol1N
  let c : Fin (m + 6) → ℕ :=
    fun i ↦ if i.val = 0 then α else if i.val = 1 then col1 else f (n - i.val)
  have hc0 : ∀ i : Fin (m + 6), i.val = 0 → c i = α := fun i hi ↦ by
    simp only [c, hi, ite_true]
  have hc1 : ∀ i : Fin (m + 6), i.val = 1 → c i = col1 := fun i hi ↦ by
    simp only [c, hi, one_ne_zero, ite_false, ite_true]
  have hc2 : ∀ i : Fin (m + 6), 2 ≤ i.val → c i = f (n - i.val) := fun i hi ↦ by
    simp only [c, ite_eq_right (show i.val ≠ 0 by omega),
      ite_eq_right (show i.val ≠ 1 by omega)]
  have hc_mem : ∀ i : Fin (m + 6), c i ∈ L i := fun i ↦ by
    by_cases hi0 : i.val = 0
    · have : i = 0 := Fin.ext hi0; subst this; simpa [c] using hα0
    · by_cases hi1 : i.val = 1
      · have : i = 1 := Fin.ext hi1; subst this; simpa [c] using hcol1L
      · have hi := i.isLt
        have hv : v (n - i.val) = i := Fin.ext (by
          dsimp only [v]; rw [Nat.mod_eq_of_lt (show n - i.val < n by omega),
            Nat.sub_sub_self (by omega), Nat.mod_eq_of_lt hi])
        rw [hc2 i (by omega)]; simpa [hv] using hfL (n - i.val) (by omega)
  refine ⟨c, hc_mem, isProperConflictFreeColoring_cycleGraph_of_ne_one_two (m := m + 3)
      (fun (i : Fin (m + 6)) ↦ ?_) (fun (i : Fin (m + 6)) ↦ ?_)⟩
  · have h1 := fin_add_one_val (by omega) i; have hi := i.isLt; split_ifs at h1 with hlt
    · by_cases hi0 : i.val = 0
      · rw [hc0 i hi0, hc1 (i + 1) (by omega)]; exact fun h ↦ hα1 (h ▸ hcol1L)
      · by_cases hi1 : i.val = 1
        · rw [hc1 i hi1, hc2 (i + 1) (by omega), show n - (i + 1).val = m + 4 by omega]
          exact hcol1N.1
        · rw [hc2 i (by omega), hc2 (i + 1) (by omega),
            show n - (i + 1).val = n - i.val - 1 by omega]
          exact hf1 (n - i.val) (by omega) (by omega)
    · rw [hc2 i (by omega), hc0 (i + 1) h1, show n - i.val = 1 by omega]
      exact hf0 ▸ hf1 1 le_rfl (by omega)
  · have h2 := fin_add_two_val (by omega) i; have hi := i.isLt; split_ifs at h2 with hlt
    · by_cases hi0 : i.val = 0
      · rw [hc0 i hi0, hc2 (i + 2) (by omega), show n - (i + 2).val = m + 4 by omega]
        exact (hfn2 (by omega)).symm
      · by_cases hi1 : i.val = 1
        · rw [hc1 i hi1, hc2 (i + 2) (by omega), show n - (i + 2).val = m + 3 by omega]
          exact hcol1N.2.1
        · rw [hc2 i (by omega), hc2 (i + 2) (by omega),
            show n - (i + 2).val = n - i.val - 2 by omega]
          exact hf2 (n - i.val) (by omega) (by omega)
    · by_cases hi2 : i.val = m + 4
      · rw [hc2 i (by omega), hc0 (i + 2) (by omega), show n - i.val = 2 by omega]
        exact hf0 ▸ hf2 2 le_rfl (by omega)
      · rw [hc2 i (by omega), hc1 (i + 2) (by omega), show n - i.val = 1 by omega]
        exact Ne.symm hcol1N.2.2

/-- Every cycle graph `cycleGraph n` with `n ≠ 5` is proper conflict-free
$(\mathrm{degree} + 2)$-choosable. -/
theorem isProperConflictFreeDegreePlusChoosable_cycleGraph_two {n : ℕ} (hn : n ≠ 5) :
    (cycleGraph n).IsProperConflictFreeDegreePlusChoosable 2 := by
  rw [isProperConflictFreeDegreePlusChoosable_iff]
  intro L hL
  match n with
  | 0 => exact ⟨isEmptyElim, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | 1 =>
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (L 0).card by have := hL 0; omega)
    refine ⟨fun _ ↦ a, fun i ↦ by fin_cases i; exact ha,
      fun u v huv ↦ absurd huv cycleGraph_one_adj, fun v hv ↦ ?_⟩
    fin_cases v; exact absurd hv (by decide)
  | 2 =>
    have hdeg : ∀ i : Fin 2, (cycleGraph 2).degree i = 1 := fun i ↦ by fin_cases i <;> decide
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (L 0).card by have := hL 0; omega)
    obtain ⟨b, hb, hba⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a}) (t := L 1)
      (by have := hL 1; simp only [Finset.card_singleton]; omega)
    have hba' : b ≠ a := by simpa using hba
    refine ⟨![a, b], fun i ↦ by fin_cases i <;> simpa,
      fun u v huv ↦ by
        fin_cases u <;> fin_cases v <;> simp_all [cycleGraph_two_eq_top, hba'.symm],
      fun v ↦ admitsUniqueColorAt_of_degree_one _ (hdeg v)⟩
  | 3 =>
    have hL4 : ∀ i : Fin 3, 4 ≤ (L i).card := fun i ↦ by
      have := hL i; rw [cycleGraph_degree_three_le (n := 0)] at this; omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (L 0).card by have := hL4 0; omega)
    obtain ⟨b, hb, hba⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a}) (t := L 1)
      (by have := hL4 1; simp only [Finset.card_singleton]; omega)
    obtain ⟨c, hc, hcab⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b}) (t := L 2)
      (by have := hL4 2; have := Finset.card_le_two (a := a) (b := b); omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hba hcab
    refine ⟨![a, b, c], fun i ↦ by fin_cases i <;> simpa,
      isProperConflictFreeColoring_cycleGraph_of_ne_one_two (m := 0)
        (fun i ↦ by fin_cases i <;> simp [hcab.1, Ne.symm hba, Ne.symm hcab.2])
        (fun i ↦ by fin_cases i <;> simp [hba, hcab.2, Ne.symm hcab.1])⟩
  | 4 =>
    have hL4 : ∀ i : Fin 4, 4 ≤ (L i).card := fun i ↦ by
      have := hL i; rw [cycleGraph_degree_three_le (n := 1)] at this; omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (L 0).card by have := hL4 0; omega)
    obtain ⟨b, hb, hba⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a}) (t := L 1)
      (by have := hL4 1; simp only [Finset.card_singleton]; omega)
    obtain ⟨c, hc, hcab⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b}) (t := L 2)
      (by have := hL4 2; have := Finset.card_le_two (a := a) (b := b); omega)
    obtain ⟨d, hd, hdabc⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b, c}) (t := L 3)
      (by have := hL4 3; have := Finset.card_le_three (a := a) (b := b) (c := c); omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hba hcab hdabc
    refine ⟨![a, b, c, d], fun i ↦ by fin_cases i <;> simpa,
      isProperConflictFreeColoring_cycleGraph_of_ne_one_two (m := 1)
        (fun i ↦ by
          fin_cases i <;> simp [hdabc.1, Ne.symm hba, Ne.symm hcab.2, Ne.symm hdabc.2.2])
        (fun i ↦ by
          fin_cases i <;> simp [hcab.1, hdabc.2.1, Ne.symm hcab.1, Ne.symm hdabc.2.1])⟩
  | 5 => exact absurd rfl hn
  | m + 6 =>
    have hL4 : ∀ i : Fin (m + 6), 4 ≤ (L i).card := fun i ↦ by
      have := hL i; rw [cycleGraph_degree_three_le (n := m + 3)] at this; omega
    by_cases hall : ∀ i : Fin (m + 6), L i = L (i + 1)
    · have hconst : ∀ i : Fin (m + 6), L i = L 0 := fun i ↦ by
        rcases i with ⟨k, hk⟩
        induction k with
        | zero => rfl
        | succ k ih =>
          have hstep : (⟨k, by omega⟩ + 1 : Fin (m + 6)) = ⟨k + 1, hk⟩ :=
            Fin.ext (by rw [fin_add_one_val (by omega)]; simp [hk])
          rw [← hstep, ← hall ⟨k, by omega⟩, ih (by omega)]
      let e : Fin (L 0).card ≃ (L 0) := (L 0).equivFin.symm
      let pal : Fin 4 → ℕ := fun r ↦ (e ⟨r.val, lt_of_lt_of_le r.isLt (hL4 0)⟩).1
      have hpal_inj : Function.Injective pal := fun r s hrs ↦
        Fin.ext (congrArg (Fin.val : Fin (L 0).card → ℕ) (e.injective (Subtype.ext hrs)))
      obtain ⟨idx, hidx⟩ := cycleGraph_four_color_pattern m
      refine ⟨pal ∘ idx, fun i ↦ ?_,
        isProperConflictFreeColoring_cycleGraph_of_ne_one_two (m := m + 3)
          (fun i ↦ hpal_inj.ne (hidx i).1) (fun i ↦ hpal_inj.ne (hidx i).2)⟩
      rw [hconst i]
      exact (e ⟨(idx i).val, lt_of_lt_of_le (idx i).isLt (hL4 0)⟩).2
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hdiff : ∃ rev : Bool, ∃ α ∈ L (if rev then i + 1 else i),
          α ∉ L (if rev then i else i + 1) := by
        by_contra h; push Not at h
        exact hi (Finset.Subset.antisymm (h false) (h true))
      obtain ⟨rev, α, hα1, hα2⟩ := hdiff
      obtain ⟨e, he0, he1⟩ := cycleGraph_auto_shift_reflect (m := m + 3) i rev
      exact (e.isProperConflictFreeListColorable_iff L).mp
        (cycleGraph_listColorable_of_diff_zero_one (fun k ↦ hL4 (e k))
          (by simpa [he0] using hα1) (by simpa [he1] using hα2))

/-- Every finite connected $2$-regular simple graph not isomorphic to $C_5$ is proper
conflict-free $(\mathrm{degree} + 2)$-choosable. -/
theorem isProperConflictFreeDegreePlusChoosable_of_connected_of_isRegularOfDegree_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 2)
    (hne : IsEmpty (G ≃g cycleGraph 5)) :
    G.IsProperConflictFreeDegreePlusChoosable 2 := by
  obtain ⟨_, ⟨e⟩⟩ := nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hconn hreg
  have hcard : Fintype.card V ≠ 5 := fun h ↦ hne.false (h ▸ e)
  exact (e.isProperConflictFreeDegreePlusChoosable_iff 2).mpr
    (isProperConflictFreeDegreePlusChoosable_cycleGraph_two hcard)

end CyclesAndTwoRegular

/-! ### 4. Independent-Set and Coupled-Pair Neighborhood Extension Lemmas -/

section NeighborhoodExtension
variable {V C : Type*}

private lemma extend_proper_on_union {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] {X : Finset V} {v : V} {φ ψ : V → C} {S : V → Finset C}
    (hU_ind : G.IsIndepSet ((G.neighborFinset v \ X : Finset V) : Set V))
    (hS_disj : ∀ u ∈ G.neighborFinset v \ X, ∀ w ∈ X, G.Adj u w → φ w ∉ S u)
    (hφ : ∀ a ∈ X, ∀ b ∈ X, G.Adj a b → φ a ≠ φ b)
    (hX : ∀ a ∈ X, ψ a = φ a) (hU : ∀ u ∈ G.neighborFinset v \ X, ψ u ∈ S u) :
    ∀ a ∈ X ∪ G.neighborFinset v, ∀ b ∈ X ∪ G.neighborFinset v,
      G.Adj a b → ψ a ≠ ψ b := by
  intro a ha b hb hab
  by_cases haX : a ∈ X <;> by_cases hbX : b ∈ X
  · rw [hX a haX, hX b hbX]; exact hφ a haX b hbX hab
  · have hbU : b ∈ G.neighborFinset v \ X :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hb).resolve_left hbX, hbX⟩
    rw [hX a haX]; exact fun heq ↦ hS_disj b hbU a haX hab.symm (heq ▸ hU b hbU)
  · have haU : a ∈ G.neighborFinset v \ X :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp ha).resolve_left haX, haX⟩
    rw [hX b hbX]; exact fun heq ↦ hS_disj a haU b hbX hab (heq ▸ hU a haU)
  · have haU : a ∈ G.neighborFinset v \ X :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp ha).resolve_left haX, haX⟩
    have hbU : b ∈ G.neighborFinset v \ X :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hb).resolve_left hbX, hbX⟩
    exact absurd hab (hU_ind haU hbU hab.ne)

private lemma colorClassNeighbors_eq_inter_of_avoid {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] [DecidableEq C] {X : Finset V} {v : V} {φ ψ : V → C}
    {c : C} (hX : ∀ a ∈ X, ψ a = φ a) (hU : ∀ u ∈ G.neighborFinset v \ X, ψ u ≠ c) :
    G.colorClassNeighbors ψ v c = colorClassSubFinset (G.neighborFinset v ∩ X) φ c := by
  ext w
  simp only [mem_colorClassNeighbors_iff, mem_colorClassSubFinset_iff, Finset.mem_inter,
    mem_neighborFinset]
  by_cases hwX : w ∈ X
  · rw [hX w hwX]
    exact ⟨fun h ↦ ⟨⟨h.1, hwX⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  · exact ⟨fun ⟨hadj, hcw⟩ ↦ absurd hcw (hU w (Finset.mem_sdiff.mpr
      ⟨(G.mem_neighborFinset v w).mpr hadj, hwX⟩)), fun ⟨⟨_, h⟩, _⟩ ↦ absurd h hwX⟩

private lemma colorClassNeighbors_eq_singleton_of_unique {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] [DecidableEq C] {X : Finset V} {v z : V} {ψ : V → C}
    {α : C} (hz : z ∈ G.neighborFinset v \ X) (hψz : ψ z = α)
    (hA : ∀ a ∈ G.neighborFinset v ∩ X, ψ a ≠ α)
    (hU : ∀ u ∈ G.neighborFinset v \ X, u ≠ z → ψ u ≠ α) :
    G.colorClassNeighbors ψ v α = {z} := by
  ext w
  simp only [mem_colorClassNeighbors_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hadj, hcw⟩ ↦ by_contra fun hwz ↦ ?_, fun h ↦ h ▸
    ⟨(G.mem_neighborFinset v z).mp (Finset.mem_sdiff.mp hz).1, hψz⟩⟩
  by_cases hwX : w ∈ X
  · exact hA w (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v w).mpr hadj, hwX⟩) hcw
  · exact hU w (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v w).mpr hadj, hwX⟩) hwz hcw

private lemma exists_avoid_choice {U : Finset V} {S : V → Finset C}
    (hS : ∀ u ∈ U, 2 ≤ (S u).card) (γ : C) :
    ∃ g : ∀ u ∈ U, C,
      (∀ u (hu : u ∈ U), g u hu ∈ S u) ∧ (∀ u (hu : u ∈ U), g u hu ≠ γ) := by
  classical
  have hch : ∀ u ∈ U, ∃ β ∈ S u, β ≠ γ := fun u hu ↦ by
    obtain ⟨β, hβS, hβγ⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {γ}) (t := S u)
      (by have := hS u hu; simp only [Finset.card_singleton]; omega)
    exact ⟨β, hβS, by simpa using hβγ⟩
  choose g hgS hgγ using hch; exact ⟨g, hgS, hgγ⟩

private lemma extend_avoid_color {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] [DecidableEq C] {X : Finset V} {v : V} {φ : V → C} {S : V → Finset C}
    {c : C} (hc : (colorClassSubFinset (G.neighborFinset v ∩ X) φ c).card = 1)
    (hU_ind : G.IsIndepSet ((G.neighborFinset v \ X : Finset V) : Set V))
    (hS_card : ∀ u ∈ G.neighborFinset v \ X, 2 ≤ (S u).card)
    (hS_disj : ∀ u ∈ G.neighborFinset v \ X, ∀ w ∈ X, G.Adj u w → φ w ∉ S u)
    (hφ : ∀ a ∈ X, ∀ b ∈ X, G.Adj a b → φ a ≠ φ b) :
    ∃ ψ : V → C, (∀ a ∈ X, ψ a = φ a) ∧
      (∀ u ∈ G.neighborFinset v \ X, ψ u ∈ S u) ∧
      (∀ a ∈ X ∪ G.neighborFinset v, ∀ b ∈ X ∪ G.neighborFinset v,
        G.Adj a b → ψ a ≠ ψ b) ∧
      G.HasUniqueColorAt ψ v c ∧ (∀ u ∈ G.neighborFinset v \ X, ψ u ≠ c) := by
  set U : Finset V := G.neighborFinset v \ X
  obtain ⟨g, hgS, hgc⟩ := exists_avoid_choice hS_card c
  let ψ : V → C := fun w ↦ if hw : w ∈ U then g w hw else φ w
  have hψX : ∀ a ∈ X, ψ a = φ a := fun a ha ↦
    dite_eq_right fun h ↦ (Finset.mem_sdiff.mp h).2 ha
  have hψU : ∀ u ∈ U, ψ u ∈ S u := fun u hu ↦ by
    simp only [ψ, dite_eq_left hu]; exact hgS u hu
  have hψne : ∀ u ∈ U, ψ u ≠ c := fun u hu ↦ by
    simp only [ψ, dite_eq_left hu]; exact hgc u hu
  refine ⟨ψ, hψX, hψU, extend_proper_on_union hU_ind hS_disj hφ hψX hψU, ?_, hψne⟩
  rw [hasUniqueColorAt_iff, colorClassNeighbors_eq_inter_of_avoid hψX hψne, hc]

private lemma extend_unique_at_x {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] [DecidableEq C] {X : Finset V} {v x : V} {φ : V → C} {S : V → Finset C}
    (himg : ((G.neighborFinset v ∩ X).image φ).card ≤ 1)
    (hx : x ∈ G.neighborFinset v \ X)
    (hU_ind : G.IsIndepSet ((G.neighborFinset v \ X : Finset V) : Set V))
    (hS_card : ∀ u ∈ G.neighborFinset v \ X, 2 ≤ (S u).card)
    (hS_disj : ∀ u ∈ G.neighborFinset v \ X, ∀ w ∈ X, G.Adj u w → φ w ∉ S u)
    (hφ : ∀ a ∈ X, ∀ b ∈ X, G.Adj a b → φ a ≠ φ b) :
    ∃ ψ : V → C, (∀ a ∈ X, ψ a = φ a) ∧
      (∀ u ∈ G.neighborFinset v \ X, ψ u ∈ S u) ∧
      (∀ a ∈ X ∪ G.neighborFinset v, ∀ b ∈ X ∪ G.neighborFinset v,
        G.Adj a b → ψ a ≠ ψ b) ∧
      (∃ c : C, G.HasUniqueColorAt ψ v c) ∧
      (∀ u ∈ G.neighborFinset v \ X, u ≠ x → ψ u ≠ ψ x) := by
  set U : Finset V := G.neighborFinset v \ X
  obtain ⟨α, hαS, hαA⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := (G.neighborFinset v ∩ X).image φ) (t := S x) (by have := hS_card x hx; omega)
  obtain ⟨g, hgS, hgα⟩ := exists_avoid_choice hS_card α
  let ψ : V → C := fun w ↦ if w = x then α else if hw : w ∈ U then g w hw else φ w
  have hψX : ∀ a ∈ X, ψ a = φ a := fun a ha ↦ by
    have hax : a ≠ x := fun h ↦ (Finset.mem_sdiff.mp (h ▸ hx)).2 ha
    have haU : a ∉ U := fun h ↦ (Finset.mem_sdiff.mp h).2 ha
    simp [ψ, hax, haU]
  have hψU : ∀ u ∈ U, ψ u ∈ S u := fun u hu ↦ by
    by_cases hux : u = x
    · subst hux; simpa [ψ] using hαS
    · simp only [ψ, ite_eq_right hux, dite_eq_left hu]; exact hgS u hu
  have hcc := colorClassNeighbors_eq_singleton_of_unique (X := X) (v := v) (z := x) (ψ := ψ)
    (α := α) hx (by simp [ψ])
    (fun a ha h ↦ hαA (Finset.mem_image.mpr
      ⟨a, ha, (hψX a (Finset.mem_inter.mp ha).2).symm.trans h⟩))
    (fun u (hu : u ∈ U) hux ↦ by
      simp only [ψ, ite_eq_right hux, dite_eq_left hu]; exact hgα u hu)
  refine ⟨ψ, hψX, hψU, extend_proper_on_union hU_ind hS_disj hφ hψX hψU,
    ⟨α, by rw [hasUniqueColorAt_iff, hcc, Finset.card_singleton]⟩, fun u hu hux ↦ ?_⟩
  simp only [ψ, ite_true, ite_eq_right hux, dite_eq_left hu]; exact hgα u hu

/-- **Independent-set neighborhood extension lemma**: let `X` be a vertex subset with a proper
partial coloring `φ`, `v` a vertex with `|(G.neighborFinset v) ∩ X| ≤ 3`, and
`U = G.neighborFinset v \ X` a nonempty independent set whose vertices each have at least two
admissible colors avoiding the colors of their neighbors in `X`. Then `φ` extends to a proper
coloring `ψ` of `X ∪ G.neighborFinset v` with `ψ u ∈ S u` for `u ∈ U` such that `v` admits a
unique neighbor color. -/
theorem exists_extend_coloring_of_isIndepSet {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] [DecidableEq C] {X : Finset V} {v : V} {φ : V → C} {S : V → Finset C}
    (hA : (G.neighborFinset v ∩ X).card ≤ 3)
    (hU_ne : (G.neighborFinset v \ X).Nonempty)
    (hU_ind : G.IsIndepSet ((G.neighborFinset v \ X : Finset V) : Set V))
    (hS_card : ∀ u ∈ G.neighborFinset v \ X, 2 ≤ (S u).card)
    (hS_disj : ∀ u ∈ G.neighborFinset v \ X, ∀ w ∈ X, G.Adj u w → φ w ∉ S u)
    (hφ : ∀ a ∈ X, ∀ b ∈ X, G.Adj a b → φ a ≠ φ b) :
    ∃ ψ : V → C, (∀ a ∈ X, ψ a = φ a) ∧
      (∀ u ∈ G.neighborFinset v \ X, ψ u ∈ S u) ∧
      (∀ a ∈ X ∪ G.neighborFinset v, ∀ b ∈ X ∪ G.neighborFinset v,
        G.Adj a b → ψ a ≠ ψ b) ∧
      ∃ c : C, G.HasUniqueColorAt ψ v c := by
  set A : Finset V := G.neighborFinset v ∩ X
  by_cases hex : ∃ c : C, (colorClassSubFinset A φ c).card = 1
  · obtain ⟨c, hc⟩ := hex
    obtain ⟨ψ, h1, h2, h3, h4, _⟩ := extend_avoid_color hc hU_ind hS_card hS_disj hφ
    exact ⟨ψ, h1, h2, h3, c, h4⟩
  · push Not at hex
    have himg_le : (A.image φ).card ≤ 1 := by
      by_contra hgt
      obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hgt)
      have hge2 : ∀ c ∈ A.image φ, 2 ≤ (colorClassSubFinset A φ c).card := fun c hc ↦ by
        obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hc
        have hpos : 0 < (colorClassSubFinset A φ (φ a)).card :=
          Finset.card_pos.mpr ⟨a, mem_colorClassSubFinset_iff.mpr ⟨haA, rfl⟩⟩
        have := hex (φ a); omega
      have hdisj : Disjoint (colorClassSubFinset A φ c₁) (colorClassSubFinset A φ c₂) :=
        Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
          hne ((mem_colorClassSubFinset_iff.mp hw₁).2.symm.trans
            (mem_colorClassSubFinset_iff.mp hw₂).2)
      have hle :
          (colorClassSubFinset A φ c₁ ∪ colorClassSubFinset A φ c₂).card ≤ A.card :=
        Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
      rw [Finset.card_union_of_disjoint hdisj] at hle
      have := hge2 c₁ hc₁; have := hge2 c₂ hc₂; omega
    obtain ⟨x, hxU⟩ := hU_ne
    obtain ⟨ψ, h1, h2, h3, h4, _⟩ :=
      extend_unique_at_x himg_le hxU hU_ind hS_card hS_disj hφ
    exact ⟨ψ, h1, h2, h3, h4⟩

/-- **Coupled-pair neighborhood extension lemma**: under the same setup as
`SimpleGraph.exists_extend_coloring_of_isIndepSet` with `|(G.neighborFinset v) ∩ X| ≤ 2` and two
distinct vertices `x, y ∈ G.neighborFinset v \ X`, for any forbidden color `δ` the coloring `φ`
extends to a proper coloring `ψ` of `X ∪ G.neighborFinset v` with `ψ u ∈ S u` for `u` in
`G.neighborFinset v \ X`, a unique neighbor color at `v`, and `¬ (ψ x = δ ∧ ψ y = δ)`. -/
theorem exists_extend_coloring_of_coupled_pair {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] [DecidableEq C] {X : Finset V} {v x y : V} {φ : V → C} {S : V → Finset C}
    (hA : (G.neighborFinset v ∩ X).card ≤ 2)
    (hU_ind : G.IsIndepSet ((G.neighborFinset v \ X : Finset V) : Set V))
    (hx : x ∈ G.neighborFinset v \ X) (hy : y ∈ G.neighborFinset v \ X) (hxy : x ≠ y)
    (hS_card : ∀ u ∈ G.neighborFinset v \ X, 2 ≤ (S u).card)
    (hS_disj : ∀ u ∈ G.neighborFinset v \ X, ∀ w ∈ X, G.Adj u w → φ w ∉ S u)
    (hφ : ∀ a ∈ X, ∀ b ∈ X, G.Adj a b → φ a ≠ φ b) (δ : C) :
    ∃ ψ : V → C, (∀ a ∈ X, ψ a = φ a) ∧
      (∀ u ∈ G.neighborFinset v \ X, ψ u ∈ S u) ∧
      (∀ a ∈ X ∪ G.neighborFinset v, ∀ b ∈ X ∪ G.neighborFinset v,
        G.Adj a b → ψ a ≠ ψ b) ∧
      (∃ c : C, G.HasUniqueColorAt ψ v c) ∧ ¬ (ψ x = δ ∧ ψ y = δ) := by
  set A : Finset V := G.neighborFinset v ∩ X
  set U : Finset V := G.neighborFinset v \ X
  by_cases himg : (A.image φ).card ≤ 1
  · obtain ⟨ψ, h1, h2, h3, h4, h5⟩ :=
      extend_unique_at_x himg hx hU_ind hS_card hS_disj hφ
    exact ⟨ψ, h1, h2, h3, h4, fun ⟨hxδ, hyδ⟩ ↦ h5 y hy hxy.symm (hyδ.trans hxδ.symm)⟩
  · have himg2 : (A.image φ).card = 2 :=
      le_antisymm (le_trans Finset.card_image_le hA) (by omega)
    have hA2 : A.card = 2 := le_antisymm hA (himg2 ▸ Finset.card_image_le)
    obtain ⟨a, b, _, hAeq⟩ := Finset.card_eq_two.mp hA2
    have hφab : φ a ≠ φ b := fun h ↦ by
      have : (A.image φ).card ≤ 1 := by
        rw [hAeq, Finset.image_insert, Finset.image_singleton, h, Finset.insert_eq_of_mem
          (Finset.mem_singleton_self _), Finset.card_singleton]
      omega
    set c := φ a; set e := φ b
    have hpair : ∀ p q : V, A = {p, q} → φ p ≠ φ q →
        (colorClassSubFinset A φ (φ p)).card = 1 := fun p q hEq hne ↦ by
      have hf : colorClassSubFinset A φ (φ p) = {p} := by
        ext w; simp only [mem_colorClassSubFinset_iff, hEq, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hw, hcw⟩ ↦ hw.elim id fun h ↦ absurd (h ▸ hcw).symm hne,
          fun h ↦ ⟨Or.inl h, h ▸ rfl⟩⟩
      rw [hf, Finset.card_singleton]
    have huniqA : ∀ γ : C, γ = c ∨ γ = e → (colorClassSubFinset A φ γ).card = 1 := by
      rintro γ (rfl | rfl)
      · exact hpair a b hAeq hφab
      · exact hpair b a (hAeq.trans (Finset.pair_comm a b)) hφab.symm
    have havoid : ∀ {z : V} (hz : z ∈ U) {α : C}, α ∈ S z → α ≠ c → α ≠ δ →
        (z = x ∨ z = y) →
        ∃ ψ : V → C, (∀ w ∈ X, ψ w = φ w) ∧ (∀ u ∈ U, ψ u ∈ S u) ∧
          (∀ w₁ ∈ X ∪ G.neighborFinset v, ∀ w₂ ∈ X ∪ G.neighborFinset v,
            G.Adj w₁ w₂ → ψ w₁ ≠ ψ w₂) ∧
          (∃ γ : C, G.HasUniqueColorAt ψ v γ) ∧ ¬ (ψ x = δ ∧ ψ y = δ) := by
      intro z hz α hαS hαc hαδ hzx
      obtain ⟨g, hgS, hgc⟩ := exists_avoid_choice hS_card c
      let ψ : V → C := fun w ↦ if w = z then α else if hw : w ∈ U then g w hw else φ w
      have hψX : ∀ w ∈ X, ψ w = φ w := fun w hw ↦ by
        simp [ψ, show w ≠ z from fun h ↦ (Finset.mem_sdiff.mp (h ▸ hz)).2 hw,
          show w ∉ U from fun h ↦ (Finset.mem_sdiff.mp h).2 hw]
      have hψU : ∀ u ∈ U, ψ u ∈ S u := fun u hu ↦ by
        by_cases huz : u = z
        · subst huz; simpa [ψ] using hαS
        · simp only [ψ, ite_eq_right huz, dite_eq_left hu]; exact hgS u hu
      have hcc := colorClassNeighbors_eq_inter_of_avoid hψX (c := c) fun u (hu : u ∈ U) ↦ by
        by_cases huz : u = z
        · simp only [ψ, ite_eq_left huz]; exact hαc
        · simp only [ψ, ite_eq_right huz, dite_eq_left hu]; exact hgc u hu
      refine ⟨ψ, hψX, hψU, extend_proper_on_union hU_ind hS_disj hφ hψX hψU,
        ⟨c, by rw [hasUniqueColorAt_iff, hcc, huniqA c (Or.inl rfl)]⟩, fun ⟨h1, h2⟩ ↦ by
          rcases hzx with rfl | rfl <;> simp only [ψ, ite_true] at h1 h2 <;> exact hαδ ‹_›⟩
    by_cases hδ : δ = c ∨ δ = e
    · obtain ⟨ψ, h1, h2, h3, h4, h5⟩ :=
        extend_avoid_color (huniqA δ hδ) hU_ind hS_card hS_disj hφ
      exact ⟨ψ, h1, h2, h3, ⟨δ, h4⟩, fun ⟨hxδ, _⟩ ↦ h5 x hx hxδ⟩
    · push Not at hδ
      by_cases hx' : ∃ α ∈ S x, α ≠ c ∧ α ≠ δ
      · obtain ⟨α, hαS, hαc, hαδ⟩ := hx'; exact havoid hx hαS hαc hαδ (Or.inl rfl)
      · by_cases hy' : ∃ β ∈ S y, β ≠ c ∧ β ≠ δ
        · obtain ⟨β, hβS, hβc, hβδ⟩ := hy'; exact havoid hy hβS hβc hβδ (Or.inr rfl)
        · push Not at hx' hy'
          have hcx : c ∈ S x := by_contra fun hnc ↦ by
            have hle := Finset.card_le_card (show S x ⊆ {δ} from fun α hα ↦
              Finset.mem_singleton.mpr (hx' α hα (fun h ↦ hnc (h ▸ hα))))
            have := hS_card x hx; simp only [Finset.card_singleton] at hle; omega
          have hδy : δ ∈ S y := by_contra fun hnδ ↦ by
            have hle := Finset.card_le_card (show S y ⊆ {c} from fun β hβ ↦
              Finset.mem_singleton.mpr (by_contra fun hnc ↦ hnδ (hy' β hβ hnc ▸ hβ)))
            have := hS_card y hy; simp only [Finset.card_singleton] at hle; omega
          obtain ⟨g, hgS, hgδ⟩ := exists_avoid_choice hS_card δ
          let ψ : V → C := fun w ↦
            if w = x then c else if w = y then δ else if hw : w ∈ U then g w hw else φ w
          have hψX : ∀ w ∈ X, ψ w = φ w := fun w hw ↦ by
            simp [ψ, show w ≠ x from fun h ↦ (Finset.mem_sdiff.mp (h ▸ hx)).2 hw,
              show w ≠ y from fun h ↦ (Finset.mem_sdiff.mp (h ▸ hy)).2 hw,
              show w ∉ U from fun h ↦ (Finset.mem_sdiff.mp h).2 hw]
          have hψU : ∀ u ∈ U, ψ u ∈ S u := fun u hu ↦ by
            by_cases hux : u = x
            · subst hux; simpa [ψ] using hcx
            · by_cases huy : u = y
              · subst huy; simp only [ψ, ite_eq_right hux, ite_true]; exact hδy
              · simp only [ψ, ite_eq_right hux, ite_eq_right huy, dite_eq_left hu]
                exact hgS u hu
          have hcc := colorClassNeighbors_eq_singleton_of_unique (X := X) (v := v) (z := y)
            (ψ := ψ) (α := δ) hy (by simp [ψ, hxy.symm])
            (fun w (hw : w ∈ A) hcw ↦ by
              rw [hψX w (Finset.mem_inter.mp hw).2] at hcw
              rw [hAeq, Finset.mem_insert, Finset.mem_singleton] at hw
              exact hw.elim (fun h ↦ hδ.1 ((h ▸ hcw).symm))
                (fun h ↦ hδ.2 ((h ▸ hcw).symm)))
            (fun u (hu : u ∈ U) huy ↦ by
              by_cases hux : u = x
              · simp only [ψ, ite_eq_left hux]; exact hδ.1.symm
              · simp only [ψ, ite_eq_right hux, ite_eq_right huy, dite_eq_left hu]
                exact hgδ u hu)
          refine ⟨ψ, hψX, hψU, extend_proper_on_union hU_ind hS_disj hφ hψX hψU,
            ⟨δ, by rw [hasUniqueColorAt_iff, hcc, Finset.card_singleton]⟩,
            fun ⟨h1, _⟩ ↦ ?_⟩
          simp only [ψ, ite_true] at h1; exact hδ.1 h1.symm

end NeighborhoodExtension

/-! ### 5. Kashima–Škrekovski–Xu Conjecture and Concrete `[Nontrivial]` Witnesses -/

section ConjectureAndWitnesses

/-- **Kashima–Škrekovski–Xu Conjecture**: every finite connected simple graph not isomorphic to
the $5$-cycle $C_5$ is proper conflict-free $(\mathrm{degree} + 2)$-choosable.
Formulated canonically on `Fin n` (see `SimpleGraph.properConflictFreeDegreePlusTwoConjecture_iff`
for the universe-polymorphic equivalence over arbitrary finite vertex types). -/
def ProperConflictFreeDegreePlusTwoConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.Connected → IsEmpty (G ≃g cycleGraph 5) → G.IsProperConflictFreeDegreePlusChoosable 2

lemma properConflictFreeDegreePlusTwoConjecture_def :
    ProperConflictFreeDegreePlusTwoConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.Connected → IsEmpty (G ≃g cycleGraph 5) →
          G.IsProperConflictFreeDegreePlusChoosable 2 := rfl

@[simp, grind =] lemma properConflictFreeDegreePlusTwoConjecture_iff_fin :
    ProperConflictFreeDegreePlusTwoConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.Connected → IsEmpty (G ≃g cycleGraph 5) →
          G.IsProperConflictFreeDegreePlusChoosable 2 := Iff.rfl

/-- Universe-polymorphic characterization of
`SimpleGraph.ProperConflictFreeDegreePlusTwoConjecture` over arbitrary finite vertex types. -/
theorem properConflictFreeDegreePlusTwoConjecture_iff.{u} :
    ProperConflictFreeDegreePlusTwoConjecture ↔
      ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
        G.Connected → IsEmpty (G ≃g cycleGraph 5) →
          G.IsProperConflictFreeDegreePlusChoosable 2 := by
  refine ⟨fun h V _ G hconn hne ↦ ?_, fun h n G hconn hne ↦ ?_⟩
  · let _ : Fintype V := Fintype.ofFinite V
    let iso : G.comap (Fintype.equivFin V).symm ≃g G := Iso.comap (Fintype.equivFin V).symm G
    exact (iso.isProperConflictFreeDegreePlusChoosable_iff 2).mp
      (h (Fintype.card V) _ (iso.symm.connected_iff.mp hconn)
        ⟨fun f ↦ hne.false (iso.symm.trans f)⟩)
  · let iso : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
    exact (iso.isProperConflictFreeDegreePlusChoosable_iff 2).mp
      (h (ULift.{u} (Fin n)) _ (iso.symm.connected_iff.mp hconn)
        ⟨fun f ↦ hne.false (iso.symm.trans f)⟩)

/-- Universe-polymorphic elimination of `SimpleGraph.ProperConflictFreeDegreePlusTwoConjecture`. -/
theorem ProperConflictFreeDegreePlusTwoConjecture.isProperConflictFreeDegreePlusChoosable.{u}
    (h : ProperConflictFreeDegreePlusTwoConjecture) {V : Type u} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hne : IsEmpty (G ≃g cycleGraph 5)) :
    G.IsProperConflictFreeDegreePlusChoosable 2 :=
  properConflictFreeDegreePlusTwoConjecture_iff.{u}.mp h V G hconn hne

/-- Positive `[Nontrivial]` witness: `cycleGraph 4` is proper conflict-free
$(\mathrm{degree} + 2)$-choosable. -/
theorem isProperConflictFreeDegreePlusChoosable_cycleGraph_four_two :
    (cycleGraph 4).IsProperConflictFreeDegreePlusChoosable 2 :=
  isProperConflictFreeDegreePlusChoosable_cycleGraph_two (by decide)

/-- Positive `[Nontrivial]` witness: the complete graph $K_3$ on `Fin 3` is proper conflict-free
$(\mathrm{degree} + 2)$-choosable. -/
theorem isProperConflictFreeDegreePlusChoosable_top_fin_three_two :
    (⊤ : SimpleGraph (Fin 3)).IsProperConflictFreeDegreePlusChoosable 2 := by
  rw [← cycleGraph_three_eq_top]
  exact isProperConflictFreeDegreePlusChoosable_cycleGraph_two (by decide)

/-- Positive witness for `SimpleGraph.IsProperConflictFreeColoring` on `Fin 2`. -/
theorem isProperConflictFreeColoring_top_fin_two_id :
    (⊤ : SimpleGraph (Fin 2)).IsProperConflictFreeColoring (id : Fin 2 → Fin 2) := by
  refine ⟨fun _ _ huv h ↦ huv h, fun v ↦ admitsUniqueColorAt_of_degree_one _ ?_⟩
  fin_cases v <;> decide

/-- Negative witness for `SimpleGraph.IsProperConflictFreeColoring` on `Fin 2`. -/
theorem not_isProperConflictFreeColoring_top_fin_two_const :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsProperConflictFreeColoring (fun _ : Fin 2 ↦ (0 : Fin 2)) :=
  fun hc ↦ hc.1 (u := (0 : Fin 2)) (v := 1) (by decide) rfl

end ConjectureAndWitnesses

end SimpleGraph
