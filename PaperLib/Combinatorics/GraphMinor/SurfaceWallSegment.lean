module

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.GraphMinor.OddCyclePacking

/-!
# Elementary Surface-Wall Segments and Cylindrical Closures

This module formalizes elementary $n$-segments (wall, handle, crosscap, and vortex segments),
segment boundaries, cylindrical closures `Combinatorics.Grid.cylindricalClosure`, elementary
extended surface walls `Combinatorics.Grid.elementaryExtendedSurfaceWall`, and structural edge
predicates in cylindrical closures, extending `Combinatorics.Grid.rectGridGraph` and
`SimpleGraph.HasOddCyclePacking`. All proofs use standard Lean axioms only.
-/

public section

namespace Combinatorics.Grid

/-! ### 3. Elementary Segments and Cylindrical Closures -/

section ElementarySegments

/-- Elementary $n$-wall-segment on `Fin n × Fin (8 * n)`: `rectGridGraph n (8 * n)` minus
vertical edges `{(i, j), (i + 1, j)}` with `i % 2 ≠ j % 2`. -/
@[expose] def elementaryWallSegment (n : ℕ) : SimpleGraph (Fin n × Fin (8 * n)) where
  Adj u v := (rectGridGraph n (8 * n)).Adj u v ∧
    (u.2 = v.2 → min (u.1 : ℕ) (v.1 : ℕ) % 2 = (u.2 : ℕ) % 2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hc ↦ by rw [min_comm, hc]; exact h.2 hc.symm⟩⟩
  loopless := ⟨fun u h ↦ (rectGridGraph n (8 * n)).loopless.irrefl u h.1⟩

/-- Definitional unfolding of `Combinatorics.Grid.elementaryWallSegment`. -/
lemma elementaryWallSegment_def (n : ℕ) : elementaryWallSegment n =
    { Adj := fun u v ↦ (rectGridGraph n (8 * n)).Adj u v ∧
        (u.2 = v.2 → min (u.1 : ℕ) (v.1 : ℕ) % 2 = (u.2 : ℕ) % 2)
      symm := (elementaryWallSegment n).symm
      loopless := (elementaryWallSegment n).loopless } := rfl

/-- Adjacency characterization in `Combinatorics.Grid.elementaryWallSegment`. -/
@[simp, grind =] lemma elementaryWallSegment_adj {n : ℕ} {u v : Fin n × Fin (8 * n)} :
    (elementaryWallSegment n).Adj u v ↔ (rectGridGraph n (8 * n)).Adj u v ∧
      (u.2 = v.2 → min (u.1 : ℕ) (v.1 : ℕ) % 2 = (u.2 : ℕ) % 2) := Iff.rfl

/-- `elementaryWallSegment n` is a spanning subgraph of `rectGridGraph n (8 * n)`. -/
theorem elementaryWallSegment_le_rectGridGraph (n : ℕ) :
    elementaryWallSegment n ≤ rectGridGraph n (8 * n) := fun _ _ h ↦ h.1

/-- Every elementary $n$-wall-segment is bipartite. -/
theorem isBipartite_elementaryWallSegment (n : ℕ) : (elementaryWallSegment n).IsBipartite :=
  let ⟨c⟩ := isBipartite_rectGridGraph n (8 * n)
  ⟨c.comp (SimpleGraph.Hom.ofLE (elementaryWallSegment_le_rectGridGraph n))⟩

/-- The $i$-th left boundary vertex `(i, 0)` of an elementary $n$-wall-segment. -/
@[expose] def wallSegmentLeftBoundary (n : ℕ) (i : Fin n) : Fin n × Fin (8 * n) :=
  (i, ⟨0, by have := i.isLt; omega⟩)

/-- Definitional unfolding of `Combinatorics.Grid.wallSegmentLeftBoundary`. -/
lemma wallSegmentLeftBoundary_def (n : ℕ) (i : Fin n) :
    wallSegmentLeftBoundary n i = (i, ⟨0, by have := i.isLt; omega⟩) := rfl

/-- The $i$-th right boundary vertex `(i, 8 * n - 1)` of an elementary $n$-wall-segment. -/
@[expose] def wallSegmentRightBoundary (n : ℕ) (i : Fin n) : Fin n × Fin (8 * n) :=
  (i, ⟨8 * n - 1, by have := i.isLt; omega⟩)

/-- Definitional unfolding of `Combinatorics.Grid.wallSegmentRightBoundary`. -/
lemma wallSegmentRightBoundary_def (n : ℕ) (i : Fin n) :
    wallSegmentRightBoundary n i = (i, ⟨8 * n - 1, by have := i.isLt; omega⟩) := rfl

/-- The $j$-th top boundary vertex `(0, 2 * j + 1)` of an elementary $n$-wall-segment. -/
@[expose] def wallSegmentTopBoundary (n : ℕ) (j : Fin (4 * n)) : Fin n × Fin (8 * n) :=
  (⟨0, by have := j.isLt; omega⟩, ⟨2 * j.1 + 1, by have := j.isLt; omega⟩)

/-- Definitional unfolding of `Combinatorics.Grid.wallSegmentTopBoundary`. -/
lemma wallSegmentTopBoundary_def (n : ℕ) (j : Fin (4 * n)) :
    wallSegmentTopBoundary n j =
      (⟨0, by have := j.isLt; omega⟩, ⟨2 * j.1 + 1, by have := j.isLt; omega⟩) := rfl

/-- Handle attachment edges on row `0`: two interleaving rainbow matchings pairing `(0, 2k + 1)`
with `(0, 6n - 1 - 2k)` and `(0, 2n + 2k + 1)` with `(0, 8n - 1 - 2k)` for `k : Fin n`. -/
@[expose] def HandleSegmentEdge (n : ℕ) (u v : Fin n × Fin (8 * n)) : Prop :=
  u.1.1 = 0 ∧ v.1.1 = 0 ∧ ∃ k : Fin n,
    (u.2.1 = 2 * k.1 + 1 ∧ v.2.1 = 6 * n - 1 - 2 * k.1) ∨
    (v.2.1 = 2 * k.1 + 1 ∧ u.2.1 = 6 * n - 1 - 2 * k.1) ∨
    (u.2.1 = 2 * n + 2 * k.1 + 1 ∧ v.2.1 = 8 * n - 1 - 2 * k.1) ∨
    (v.2.1 = 2 * n + 2 * k.1 + 1 ∧ u.2.1 = 8 * n - 1 - 2 * k.1)

/-- Definitional unfolding of `Combinatorics.Grid.HandleSegmentEdge`. -/
lemma handleSegmentEdge_def (n : ℕ) (u v : Fin n × Fin (8 * n)) :
    HandleSegmentEdge n u v = (u.1.1 = 0 ∧ v.1.1 = 0 ∧ ∃ k : Fin n,
      (u.2.1 = 2 * k.1 + 1 ∧ v.2.1 = 6 * n - 1 - 2 * k.1) ∨
      (v.2.1 = 2 * k.1 + 1 ∧ u.2.1 = 6 * n - 1 - 2 * k.1) ∨
      (u.2.1 = 2 * n + 2 * k.1 + 1 ∧ v.2.1 = 8 * n - 1 - 2 * k.1) ∨
      (v.2.1 = 2 * n + 2 * k.1 + 1 ∧ u.2.1 = 8 * n - 1 - 2 * k.1)) := rfl

/-- Characterization of `Combinatorics.Grid.HandleSegmentEdge`. -/
@[simp, grind =] lemma handleSegmentEdge_iff {n : ℕ} {u v : Fin n × Fin (8 * n)} :
    HandleSegmentEdge n u v ↔ u.1.1 = 0 ∧ v.1.1 = 0 ∧ ∃ k : Fin n,
      (u.2.1 = 2 * k.1 + 1 ∧ v.2.1 = 6 * n - 1 - 2 * k.1) ∨
      (v.2.1 = 2 * k.1 + 1 ∧ u.2.1 = 6 * n - 1 - 2 * k.1) ∨
      (u.2.1 = 2 * n + 2 * k.1 + 1 ∧ v.2.1 = 8 * n - 1 - 2 * k.1) ∨
      (v.2.1 = 2 * n + 2 * k.1 + 1 ∧ u.2.1 = 8 * n - 1 - 2 * k.1) := Iff.rfl

/-- Elementary $n$-handle-segment: `elementaryWallSegment n` plus `HandleSegmentEdge n`. -/
@[expose] def elementaryHandleSegment (n : ℕ) : SimpleGraph (Fin n × Fin (8 * n)) where
  Adj u v := (elementaryWallSegment n).Adj u v ∨ HandleSegmentEdge n u v
  symm := ⟨fun _ _ h ↦ h.elim (fun h' ↦ Or.inl h'.symm) (fun ⟨hu, hv, k, hk⟩ ↦ Or.inr ⟨hv, hu, k,
    by rcases hk with h1 | h2 | h3 | h4
       · exact Or.inr (Or.inl h1)
       · exact Or.inl h2
       · exact Or.inr (Or.inr (Or.inr h3))
       · exact Or.inr (Or.inr (Or.inl h4))⟩)⟩
  loopless := ⟨fun u h ↦ h.elim (fun h' ↦ (elementaryWallSegment n).loopless.irrefl u h')
    (fun ⟨_, _, k, hk⟩ ↦ by
      have := k.isLt; rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)⟩

/-- Definitional unfolding of `Combinatorics.Grid.elementaryHandleSegment`. -/
lemma elementaryHandleSegment_def (n : ℕ) : elementaryHandleSegment n =
    { Adj := fun u v ↦ (elementaryWallSegment n).Adj u v ∨ HandleSegmentEdge n u v
      symm := (elementaryHandleSegment n).symm
      loopless := (elementaryHandleSegment n).loopless } := rfl

/-- Adjacency characterization in `Combinatorics.Grid.elementaryHandleSegment`. -/
@[simp, grind =] lemma elementaryHandleSegment_adj {n : ℕ} {u v : Fin n × Fin (8 * n)} :
    (elementaryHandleSegment n).Adj u v ↔
      (elementaryWallSegment n).Adj u v ∨ HandleSegmentEdge n u v := Iff.rfl

/-- `elementaryWallSegment n` is a spanning subgraph of `elementaryHandleSegment n`. -/
theorem elementaryWallSegment_le_elementaryHandleSegment (n : ℕ) :
    elementaryWallSegment n ≤ elementaryHandleSegment n := fun _ _ h ↦ Or.inl h

/-- Crosscap attachment edges on row `0`: matching `(0, 2k + 1)` with `(0, 4n + 2k + 1)` for
`k : Fin (2 * n)`. -/
@[expose] def CrosscapSegmentEdge (n : ℕ) (u v : Fin n × Fin (8 * n)) : Prop :=
  u.1.1 = 0 ∧ v.1.1 = 0 ∧ ∃ k : Fin (2 * n),
    (u.2.1 = 2 * k.1 + 1 ∧ v.2.1 = 4 * n + 2 * k.1 + 1) ∨
    (v.2.1 = 2 * k.1 + 1 ∧ u.2.1 = 4 * n + 2 * k.1 + 1)

/-- Definitional unfolding of `Combinatorics.Grid.CrosscapSegmentEdge`. -/
lemma crosscapSegmentEdge_def (n : ℕ) (u v : Fin n × Fin (8 * n)) :
    CrosscapSegmentEdge n u v = (u.1.1 = 0 ∧ v.1.1 = 0 ∧ ∃ k : Fin (2 * n),
      (u.2.1 = 2 * k.1 + 1 ∧ v.2.1 = 4 * n + 2 * k.1 + 1) ∨
      (v.2.1 = 2 * k.1 + 1 ∧ u.2.1 = 4 * n + 2 * k.1 + 1)) := rfl

/-- Characterization of `Combinatorics.Grid.CrosscapSegmentEdge`. -/
@[simp, grind =] lemma crosscapSegmentEdge_iff {n : ℕ} {u v : Fin n × Fin (8 * n)} :
    CrosscapSegmentEdge n u v ↔ u.1.1 = 0 ∧ v.1.1 = 0 ∧ ∃ k : Fin (2 * n),
      (u.2.1 = 2 * k.1 + 1 ∧ v.2.1 = 4 * n + 2 * k.1 + 1) ∨
      (v.2.1 = 2 * k.1 + 1 ∧ u.2.1 = 4 * n + 2 * k.1 + 1) := Iff.rfl

/-- Elementary $n$-crosscap-segment: `elementaryWallSegment n` plus `CrosscapSegmentEdge n`. -/
@[expose] def elementaryCrosscapSegment (n : ℕ) : SimpleGraph (Fin n × Fin (8 * n)) where
  Adj u v := (elementaryWallSegment n).Adj u v ∨ CrosscapSegmentEdge n u v
  symm := ⟨fun _ _ h ↦ h.elim (fun h' ↦ Or.inl h'.symm)
    (fun ⟨hu, hv, k, hk⟩ ↦ Or.inr ⟨hv, hu, k, hk.symm⟩)⟩
  loopless := ⟨fun u h ↦ h.elim (fun h' ↦ (elementaryWallSegment n).loopless.irrefl u h')
    (fun ⟨_, _, k, hk⟩ ↦ by have := k.isLt; rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)⟩

/-- Definitional unfolding of `Combinatorics.Grid.elementaryCrosscapSegment`. -/
lemma elementaryCrosscapSegment_def (n : ℕ) : elementaryCrosscapSegment n =
    { Adj := fun u v ↦ (elementaryWallSegment n).Adj u v ∨ CrosscapSegmentEdge n u v
      symm := (elementaryCrosscapSegment n).symm
      loopless := (elementaryCrosscapSegment n).loopless } := rfl

/-- Adjacency characterization in `Combinatorics.Grid.elementaryCrosscapSegment`. -/
@[simp, grind =] lemma elementaryCrosscapSegment_adj {n : ℕ} {u v : Fin n × Fin (8 * n)} :
    (elementaryCrosscapSegment n).Adj u v ↔
      (elementaryWallSegment n).Adj u v ∨ CrosscapSegmentEdge n u v := Iff.rfl

/-- `elementaryWallSegment n` is a spanning subgraph of `elementaryCrosscapSegment n`. -/
theorem elementaryWallSegment_le_elementaryCrosscapSegment (n : ℕ) :
    elementaryWallSegment n ≤ elementaryCrosscapSegment n := fun _ _ h ↦ Or.inl h

private lemma rowZero_coloring_parity {n : ℕ} {G : SimpleGraph (Fin n × Fin (8 * n))}
    (hle : elementaryWallSegment n ≤ G) (c : G.Coloring (Fin 2)) (hn : 1 ≤ n) :
    ∀ (j : ℕ) (hj : j < 8 * n),
      (c (⟨0, hn⟩, ⟨j, hj⟩) = c (⟨0, hn⟩, ⟨0, by omega⟩)) ↔ j % 2 = 0 := by
  intro j; induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hstep : G.Adj (⟨0, hn⟩, ⟨j, by omega⟩) (⟨0, hn⟩, ⟨j + 1, hj⟩) := hle
      ⟨IsRightStep.adj (by simp [isRightStep_iff]), fun heq ↦ by
        have hval := congrArg Fin.val heq; dsimp at hval; omega⟩
    have hne := c.valid hstep; have hprev := ih (by omega)
    have hfin2 : ∀ a b d : Fin 2, a ≠ b → (b = d ↔ a ≠ d) := by decide
    rw [hfin2 _ _ _ hne]
    exact ⟨fun hna ↦ by by_contra hmod; exact hna (hprev.mpr (by omega)),
      fun hmod ha ↦ by have := hprev.mp ha; omega⟩

private lemma not_isBipartite_of_rowZero_odd_chord {n : ℕ}
    {G : SimpleGraph (Fin n × Fin (8 * n))} (hle : elementaryWallSegment n ≤ G) (hn : 1 ≤ n)
    (j₁ j₂ : ℕ) (hj₁ : j₁ < 8 * n) (hj₂ : j₂ < 8 * n) (ho₁ : j₁ % 2 = 1) (ho₂ : j₂ % 2 = 1)
    (hadj : G.Adj (⟨0, hn⟩, ⟨j₁, hj₁⟩) (⟨0, hn⟩, ⟨j₂, hj₂⟩)) : ¬ G.IsBipartite := by
  rintro ⟨c⟩
  have h1 := rowZero_coloring_parity hle c hn j₁ hj₁
  have h2 := rowZero_coloring_parity hle c hn j₂ hj₂
  have hfin2 : ∀ a b d : Fin 2, a ≠ d → b ≠ d → a = b := by decide
  exact c.valid hadj (hfin2 _ _ _ (fun h ↦ by have := h1.mp h; omega)
    (fun h ↦ by have := h2.mp h; omega))

/-- Every elementary $n$-handle-segment with `1 ≤ n` is non-bipartite. -/
theorem not_isBipartite_elementaryHandleSegment {n : ℕ} (hn : 1 ≤ n) :
    ¬ (elementaryHandleSegment n).IsBipartite :=
  not_isBipartite_of_rowZero_odd_chord (elementaryWallSegment_le_elementaryHandleSegment n) hn
    1 (6 * n - 1) (by omega) (by omega) (by omega) (by omega)
    (Or.inr ⟨rfl, rfl, ⟨0, hn⟩, Or.inl ⟨rfl, rfl⟩⟩)

/-- Concrete non-bipartite witness: `elementaryHandleSegment 1` is not bipartite. -/
theorem not_isBipartite_elementaryHandleSegment_one :
    ¬ (elementaryHandleSegment 1).IsBipartite := not_isBipartite_elementaryHandleSegment le_rfl

/-- Every elementary $n$-handle-segment with `1 ≤ n` contains an odd cycle. -/
theorem hasOddCyclePacking_elementaryHandleSegment {n : ℕ} (hn : 1 ≤ n) :
    (elementaryHandleSegment n).HasOddCyclePacking 1 :=
  SimpleGraph.HasOddCyclePacking.one_iff_not_isBipartite.mpr
    (not_isBipartite_elementaryHandleSegment hn)

/-- Every elementary $n$-crosscap-segment with `1 ≤ n` is non-bipartite. -/
theorem not_isBipartite_elementaryCrosscapSegment {n : ℕ} (hn : 1 ≤ n) :
    ¬ (elementaryCrosscapSegment n).IsBipartite :=
  not_isBipartite_of_rowZero_odd_chord (elementaryWallSegment_le_elementaryCrosscapSegment n) hn
    1 (4 * n + 1) (by omega) (by omega) (by omega) (by omega)
    (Or.inr ⟨rfl, rfl, ⟨0, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩)

/-- Concrete non-bipartite witness: `elementaryCrosscapSegment 1` is not bipartite. -/
theorem not_isBipartite_elementaryCrosscapSegment_one :
    ¬ (elementaryCrosscapSegment 1).IsBipartite := not_isBipartite_elementaryCrosscapSegment le_rfl

/-- Every elementary $n$-crosscap-segment with `1 ≤ n` contains an odd cycle. -/
theorem hasOddCyclePacking_elementaryCrosscapSegment {n : ℕ} (hn : 1 ≤ n) :
    (elementaryCrosscapSegment n).HasOddCyclePacking 1 :=
  SimpleGraph.HasOddCyclePacking.one_iff_not_isBipartite.mpr
    (not_isBipartite_elementaryCrosscapSegment hn)

/-- Elementary $n$-vortex-segment on `(Fin n × Fin (8 * n)) ⊕ (Fin n × Fin (8 * n))`: disjoint
union of base wall `W_0` (`Sum.inl`) and vortex annulus wall `W_1` (`Sum.inr`), joined along their
`4 * n` top boundary vertices `(0, 2j + 1)`. -/
@[expose] def elementaryVortexSegment (n : ℕ) :
    SimpleGraph ((Fin n × Fin (8 * n)) ⊕ (Fin n × Fin (8 * n))) where
  Adj x y := match x, y with
    | .inl u, .inl v => (elementaryWallSegment n).Adj u v
    | .inr u, .inr v => (elementaryWallSegment n).Adj u v ∨
        (u.1 = v.1 ∧ ((u.2.1 = 0 ∧ v.2.1 = 8 * n - 1) ∨ (u.2.1 = 8 * n - 1 ∧ v.2.1 = 0)))
    | .inl u, .inr v => u.1.1 = 0 ∧ v.1.1 = 0 ∧ u.2 = v.2 ∧ u.2.1 % 2 = 1
    | .inr u, .inl v => u.1.1 = 0 ∧ v.1.1 = 0 ∧ u.2 = v.2 ∧ u.2.1 % 2 = 1
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> simp only at h ⊢
    · exact h.symm
    · exact ⟨h.2.1, h.1, h.2.2.1.symm, by rw [← h.2.2.1]; exact h.2.2.2⟩
    · exact ⟨h.2.1, h.1, h.2.2.1.symm, by rw [← h.2.2.1]; exact h.2.2.2⟩
    · exact h.elim (fun h' ↦ Or.inl h'.symm) (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm,
        h2.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩)⟩)⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl u => exact (elementaryWallSegment n).loopless.irrefl u h
    | inr u =>
      rcases h with h | ⟨_, h2⟩
      · exact (elementaryWallSegment n).loopless.irrefl u h
      · have := u.1.isLt; rcases h2 with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> omega⟩

/-- Definitional unfolding of `Combinatorics.Grid.elementaryVortexSegment`. -/
lemma elementaryVortexSegment_def (n : ℕ) : elementaryVortexSegment n =
    { Adj := fun x y ↦ match x, y with
        | .inl u, .inl v => (elementaryWallSegment n).Adj u v
        | .inr u, .inr v => (elementaryWallSegment n).Adj u v ∨
            (u.1 = v.1 ∧ ((u.2.1 = 0 ∧ v.2.1 = 8 * n - 1) ∨ (u.2.1 = 8 * n - 1 ∧ v.2.1 = 0)))
        | .inl u, .inr v => u.1.1 = 0 ∧ v.1.1 = 0 ∧ u.2 = v.2 ∧ u.2.1 % 2 = 1
        | .inr u, .inl v => u.1.1 = 0 ∧ v.1.1 = 0 ∧ u.2 = v.2 ∧ u.2.1 % 2 = 1
      symm := (elementaryVortexSegment n).symm
      loopless := (elementaryVortexSegment n).loopless } := rfl

/-- Adjacency in `W_0` of `elementaryVortexSegment n`. -/
@[simp, grind =] lemma elementaryVortexSegment_adj_inl_inl {n : ℕ} {u v : Fin n × Fin (8 * n)} :
    (elementaryVortexSegment n).Adj (.inl u) (.inl v) ↔ (elementaryWallSegment n).Adj u v :=
  Iff.rfl

/-- Adjacency in `W_1` of `elementaryVortexSegment n`. -/
@[simp, grind =] lemma elementaryVortexSegment_adj_inr_inr {n : ℕ} {u v : Fin n × Fin (8 * n)} :
    (elementaryVortexSegment n).Adj (.inr u) (.inr v) ↔ (elementaryWallSegment n).Adj u v ∨
      (u.1 = v.1 ∧ ((u.2.1 = 0 ∧ v.2.1 = 8 * n - 1) ∨ (u.2.1 = 8 * n - 1 ∧ v.2.1 = 0))) := Iff.rfl

/-- Adjacency from `W_0` to `W_1` in `elementaryVortexSegment n`. -/
@[simp, grind =] lemma elementaryVortexSegment_adj_inl_inr {n : ℕ} {u v : Fin n × Fin (8 * n)} :
    (elementaryVortexSegment n).Adj (.inl u) (.inr v) ↔
      u.1.1 = 0 ∧ v.1.1 = 0 ∧ u.2 = v.2 ∧ u.2.1 % 2 = 1 := Iff.rfl

/-- Adjacency from `W_1` to `W_0` in `elementaryVortexSegment n`. -/
@[simp, grind =] lemma elementaryVortexSegment_adj_inr_inl {n : ℕ} {u v : Fin n × Fin (8 * n)} :
    (elementaryVortexSegment n).Adj (.inr u) (.inl v) ↔
      u.1.1 = 0 ∧ v.1.1 = 0 ∧ u.2 = v.2 ∧ u.2.1 % 2 = 1 := Iff.rfl

private def vortexParityCol (n : ℕ) : (Fin n × Fin (8 * n)) ⊕ (Fin n × Fin (8 * n)) → Fin 2
  | .inl u => rectGridParity u
  | .inr u => ⟨((u.1 : ℕ) + (u.2 : ℕ) + 1) % 2, Nat.mod_lt _ (by decide)⟩

private lemma vortexParityCol_ne_of_adj {n : ℕ}
    {x y : (Fin n × Fin (8 * n)) ⊕ (Fin n × Fin (8 * n))}
    (hadj : (elementaryVortexSegment n).Adj x y) : vortexParityCol n x ≠ vortexParityCol n y := by
  cases x with
  | inl u => cases y with
    | inl v => exact rectGridParity_ne_of_adj hadj.1
    | inr v =>
      rcases hadj with ⟨_, _, h2, _⟩; intro heq; have hv := congrArg Fin.val heq
      simp only [vortexParityCol, val_rectGridParity] at hv
      have h2' : (u.2 : ℕ) = v.2 := congrArg Fin.val h2; omega
  | inr u => cases y with
    | inl v =>
      rcases hadj with ⟨_, _, h2, _⟩; intro heq; have hv := congrArg Fin.val heq
      simp only [vortexParityCol, val_rectGridParity] at hv
      have h2' : (u.2 : ℕ) = v.2 := congrArg Fin.val h2; omega
    | inr v =>
      intro heq; have hv := congrArg Fin.val heq; simp only [vortexParityCol] at hv
      rcases hadj with h | ⟨h1, h2⟩
      · have hne := rectGridParity_ne_of_adj h.1
        have hne' : ((u.1 : ℕ) + u.2) % 2 ≠ ((v.1 : ℕ) + v.2) % 2 := fun h' ↦
          hne (Fin.ext (by simpa [val_rectGridParity] using h'))
        omega
      · have h1' : (u.1 : ℕ) = v.1 := congrArg Fin.val h1; have := u.1.isLt
        rcases h2 with ⟨h0, hm⟩ | ⟨hm, h0⟩ <;> omega

/-- Every elementary $n$-vortex-segment is bipartite. -/
theorem isBipartite_elementaryVortexSegment (n : ℕ) : (elementaryVortexSegment n).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (vortexParityCol n) fun hadj ↦ vortexParityCol_ne_of_adj hadj⟩

/-- The four kinds of elementary surface-wall segments. -/
inductive SegmentKind | wall | handle | crosscap | vortex deriving DecidableEq, Repr

/-- Vertex type of an elementary $n$-segment of kind `k`. -/
@[expose] def SegmentVertex (n : ℕ) : SegmentKind → Type
  | .wall => Fin n × Fin (8 * n) | .handle => Fin n × Fin (8 * n)
  | .crosscap => Fin n × Fin (8 * n)
  | .vortex => (Fin n × Fin (8 * n)) ⊕ (Fin n × Fin (8 * n))

/-- Definitional unfolding of `Combinatorics.Grid.SegmentVertex`. -/
lemma segmentVertex_def (n : ℕ) (k : SegmentKind) : SegmentVertex n k = match k with
    | .wall => Fin n × Fin (8 * n) | .handle => Fin n × Fin (8 * n)
    | .crosscap => Fin n × Fin (8 * n)
    | .vortex => (Fin n × Fin (8 * n)) ⊕ (Fin n × Fin (8 * n)) := rfl

/-- Canonical embedding of the base wall `Fin n × Fin (8 * n)` into `SegmentVertex n k`. -/
@[expose] def segmentBaseVertex (n : ℕ) :
    (k : SegmentKind) → Fin n × Fin (8 * n) → SegmentVertex n k
  | .wall, u => u | .handle, u => u | .crosscap, u => u | .vortex, u => Sum.inl u

/-- `segmentBaseVertex n k` is injective for every segment kind `k`. -/
theorem segmentBaseVertex_injective (n : ℕ) (k : SegmentKind) :
    Function.Injective (segmentBaseVertex n k) := by
  cases k <;> intro a b h <;> first | exact h | exact Sum.inl.inj h

/-- Left boundary vertex of segment kind `k` at row `i`. -/
@[expose] def segmentLeftBoundary (n : ℕ) (k : SegmentKind) (i : Fin n) : SegmentVertex n k :=
  segmentBaseVertex n k (wallSegmentLeftBoundary n i)

/-- Definitional unfolding of `Combinatorics.Grid.segmentLeftBoundary`. -/
lemma segmentLeftBoundary_def (n : ℕ) (k : SegmentKind) (i : Fin n) :
    segmentLeftBoundary n k i = segmentBaseVertex n k (wallSegmentLeftBoundary n i) := rfl

/-- Right boundary vertex of segment kind `k` at row `i`. -/
@[expose] def segmentRightBoundary (n : ℕ) (k : SegmentKind) (i : Fin n) : SegmentVertex n k :=
  segmentBaseVertex n k (wallSegmentRightBoundary n i)

/-- Definitional unfolding of `Combinatorics.Grid.segmentRightBoundary`. -/
lemma segmentRightBoundary_def (n : ℕ) (k : SegmentKind) (i : Fin n) :
    segmentRightBoundary n k i = segmentBaseVertex n k (wallSegmentRightBoundary n i) := rfl

/-- The elementary $n$-segment graph of kind `k`. -/
@[expose] def segmentGraph (n : ℕ) : (k : SegmentKind) → SimpleGraph (SegmentVertex n k)
  | .wall => elementaryWallSegment n | .handle => elementaryHandleSegment n
  | .crosscap => elementaryCrosscapSegment n | .vortex => elementaryVortexSegment n

/-- Definitional unfolding of `Combinatorics.Grid.segmentGraph`. -/
lemma segmentGraph_def (n : ℕ) (k : SegmentKind) : segmentGraph n k = match k with
    | .wall => elementaryWallSegment n | .handle => elementaryHandleSegment n
    | .crosscap => elementaryCrosscapSegment n | .vortex => elementaryVortexSegment n := rfl

/-- Base-wall edges always embed into `segmentGraph n k`. -/
theorem segmentGraph_adj_base {n : ℕ} (k : SegmentKind) {u v : Fin n × Fin (8 * n)}
    (h : (elementaryWallSegment n).Adj u v) :
    (segmentGraph n k).Adj (segmentBaseVertex n k u) (segmentBaseVertex n k v) := by
  cases k <;> first | exact h | exact Or.inl h

/-- Vertex type of the cylindrical closure of a list `kinds` of elementary $n$-segments. -/
@[expose] def CylindricalClosureVertex (n : ℕ) (kinds : List SegmentKind) : Type :=
  Σ idx : Fin kinds.length, SegmentVertex n (kinds.get idx)

/-- Definitional unfolding of `Combinatorics.Grid.CylindricalClosureVertex`. -/
lemma cylindricalClosureVertex_def (n : ℕ) (kinds : List SegmentKind) :
    CylindricalClosureVertex n kinds =
      (Σ idx : Fin kinds.length, SegmentVertex n (kinds.get idx)) := rfl

/-- Glue edge predicate joining the right boundary of segment `i` to the left boundary of
segment `(i + 1) % kinds.length`. -/
@[expose] def IsClosureGlueEdge (n : ℕ) (kinds : List SegmentKind)
    (u v : CylindricalClosureVertex n kinds) : Prop :=
  ∃ r : Fin n,
    (v.1.1 = (u.1.1 + 1) % kinds.length ∧ u.2 = segmentRightBoundary n (kinds.get u.1) r ∧
      v.2 = segmentLeftBoundary n (kinds.get v.1) r) ∨
    (u.1.1 = (v.1.1 + 1) % kinds.length ∧ v.2 = segmentRightBoundary n (kinds.get v.1) r ∧
      u.2 = segmentLeftBoundary n (kinds.get u.1) r)

/-- Definitional unfolding of `Combinatorics.Grid.IsClosureGlueEdge`. -/
lemma isClosureGlueEdge_def (n : ℕ) (kinds : List SegmentKind)
    (u v : CylindricalClosureVertex n kinds) :
    IsClosureGlueEdge n kinds u v = (∃ r : Fin n,
      (v.1.1 = (u.1.1 + 1) % kinds.length ∧ u.2 = segmentRightBoundary n (kinds.get u.1) r ∧
        v.2 = segmentLeftBoundary n (kinds.get v.1) r) ∨
      (u.1.1 = (v.1.1 + 1) % kinds.length ∧ v.2 = segmentRightBoundary n (kinds.get v.1) r ∧
        u.2 = segmentLeftBoundary n (kinds.get u.1) r)) := rfl

/-- Unfolding characterization of `Combinatorics.Grid.IsClosureGlueEdge`. -/
@[simp, grind =] lemma isClosureGlueEdge_iff {n : ℕ} {kinds : List SegmentKind}
    {u v : CylindricalClosureVertex n kinds} :
    IsClosureGlueEdge n kinds u v ↔ ∃ r : Fin n,
      (v.1.1 = (u.1.1 + 1) % kinds.length ∧ u.2 = segmentRightBoundary n (kinds.get u.1) r ∧
        v.2 = segmentLeftBoundary n (kinds.get v.1) r) ∨
      (u.1.1 = (v.1.1 + 1) % kinds.length ∧ v.2 = segmentRightBoundary n (kinds.get v.1) r ∧
        u.2 = segmentLeftBoundary n (kinds.get u.1) r) := Iff.rfl

/-- Cylindrical closure of a sequence `kinds` of elementary $n$-segments. -/
@[expose] def cylindricalClosure (n : ℕ) (kinds : List SegmentKind) :
    SimpleGraph (CylindricalClosureVertex n kinds) where
  Adj u v := (∃ h : u.1 = v.1, (segmentGraph n (kinds.get v.1)).Adj (h ▸ u.2) v.2) ∨
    IsClosureGlueEdge n kinds u v
  symm := ⟨fun ⟨i, x⟩ ⟨j, y⟩ h ↦ by
    rcases h with ⟨h1, hadj⟩ | ⟨r, hr⟩
    · cases h1; exact Or.inl ⟨rfl, hadj.symm⟩
    · exact Or.inr ⟨r, hr.symm⟩⟩
  loopless := ⟨fun ⟨i, x⟩ h ↦ by
    rcases h with ⟨_, hadj⟩ | ⟨r, hr⟩
    · exact (segmentGraph n (kinds.get i)).loopless.irrefl x hadj
    · have hne : segmentRightBoundary n (kinds.get i) r ≠
          segmentLeftBoundary n (kinds.get i) r := fun heq ↦ by
        have hcol := congrArg (fun p : Fin n × Fin (8 * n) ↦ p.2.1)
          (segmentBaseVertex_injective n (kinds.get i) heq)
        simp only [wallSegmentRightBoundary, wallSegmentLeftBoundary] at hcol
        have := r.isLt; omega
      rcases hr with ⟨_, hR, hL⟩ | ⟨_, hR, hL⟩ <;> exact hne (hR.symm.trans hL)⟩

/-- Definitional unfolding of `Combinatorics.Grid.cylindricalClosure`. -/
lemma cylindricalClosure_def (n : ℕ) (kinds : List SegmentKind) : cylindricalClosure n kinds =
    { Adj := fun u v ↦ (∃ h : u.1 = v.1, (segmentGraph n (kinds.get v.1)).Adj (h ▸ u.2) v.2) ∨
        IsClosureGlueEdge n kinds u v
      symm := (cylindricalClosure n kinds).symm
      loopless := (cylindricalClosure n kinds).loopless } := rfl

/-- Adjacency characterization in `Combinatorics.Grid.cylindricalClosure`. -/
@[simp, grind =] lemma cylindricalClosure_adj {n : ℕ} {kinds : List SegmentKind}
    {u v : CylindricalClosureVertex n kinds} :
    (cylindricalClosure n kinds).Adj u v ↔
      (∃ h : u.1 = v.1, (segmentGraph n (kinds.get v.1)).Adj (h ▸ u.2) v.2) ∨
      IsClosureGlueEdge n kinds u v := Iff.rfl

/-- Predicate that `kinds` has `1` wall, `h` handles, `c` crosscaps, and `b` vortices. -/
@[expose] def IsSurfaceWallKinds (kinds : List SegmentKind) (h c b : ℕ) : Prop :=
  kinds.count .wall = 1 ∧ kinds.count .handle = h ∧
    kinds.count .crosscap = c ∧ kinds.count .vortex = b

/-- Definitional unfolding of `Combinatorics.Grid.IsSurfaceWallKinds`. -/
lemma isSurfaceWallKinds_def (kinds : List SegmentKind) (h c b : ℕ) :
    IsSurfaceWallKinds kinds h c b = (kinds.count .wall = 1 ∧ kinds.count .handle = h ∧
      kinds.count .crosscap = c ∧ kinds.count .vortex = b) := rfl

/-- Unfolding characterization of `Combinatorics.Grid.IsSurfaceWallKinds`. -/
@[simp, grind =] lemma isSurfaceWallKinds_iff {kinds : List SegmentKind} {h c b : ℕ} :
    IsSurfaceWallKinds kinds h c b ↔ kinds.count .wall = 1 ∧ kinds.count .handle = h ∧
      kinds.count .crosscap = c ∧ kinds.count .vortex = b := Iff.rfl

/-- Canonical segment-kind list of signature `(h, c, b)`. -/
@[expose] def canonicalSurfaceWallKinds (h c b : ℕ) : List SegmentKind :=
  [.wall] ++ List.replicate h .handle ++ List.replicate c .crosscap ++ List.replicate b .vortex

/-- Definitional unfolding of `Combinatorics.Grid.canonicalSurfaceWallKinds`. -/
lemma canonicalSurfaceWallKinds_def (h c b : ℕ) : canonicalSurfaceWallKinds h c b =
    [.wall] ++ List.replicate h .handle ++ List.replicate c .crosscap ++
      List.replicate b .vortex := rfl

/-- `canonicalSurfaceWallKinds h c b` has signature `(h, c, b)`. -/
theorem isSurfaceWallKinds_canonical (h c b : ℕ) :
    IsSurfaceWallKinds (canonicalSurfaceWallKinds h c b) h c b := by
  simp [IsSurfaceWallKinds, canonicalSurfaceWallKinds, List.count_append, List.count_replicate]

/-- Canonical elementary extended $n$-surface-wall of signature `(h, c, b)`. -/
@[expose] def elementaryExtendedSurfaceWall (n h c b : ℕ) :
    SimpleGraph (CylindricalClosureVertex n (canonicalSurfaceWallKinds h c b)) :=
  cylindricalClosure n (canonicalSurfaceWallKinds h c b)

/-- Definitional unfolding of `Combinatorics.Grid.elementaryExtendedSurfaceWall`. -/
lemma elementaryExtendedSurfaceWall_def (n h c b : ℕ) : elementaryExtendedSurfaceWall n h c b =
    cylindricalClosure n (canonicalSurfaceWallKinds h c b) := rfl

/-- Adjacency characterization in `Combinatorics.Grid.elementaryExtendedSurfaceWall`. -/
@[simp, grind =] lemma elementaryExtendedSurfaceWall_adj {n h c b : ℕ}
    {u v : CylindricalClosureVertex n (canonicalSurfaceWallKinds h c b)} :
    (elementaryExtendedSurfaceWall n h c b).Adj u v ↔
      (cylindricalClosure n (canonicalSurfaceWallKinds h c b)).Adj u v := Iff.rfl

private def segParityCol (n : ℕ) : (k : SegmentKind) → SegmentVertex n k → Fin 2
  | .wall, u => rectGridParity u | .handle, u => rectGridParity u
  | .crosscap, u => rectGridParity u | .vortex, x => vortexParityCol n x

private lemma segParityCol_ne_of_adj {n : ℕ} : ∀ (k : SegmentKind),
    (k = .wall ∨ k = .vortex) → ∀ {x y : SegmentVertex n k},
    (segmentGraph n k).Adj x y → segParityCol n k x ≠ segParityCol n k y
  | .wall, _, _, _, h => rectGridParity_ne_of_adj h.1
  | .vortex, _, _, _, h => vortexParityCol_ne_of_adj h
  | .handle, hk, _, _, _ => by cases hk <;> contradiction
  | .crosscap, hk, _, _, _ => by cases hk <;> contradiction

/-- A cylindrical closure of wall and vortex segments is bipartite. -/
theorem isBipartite_cylindricalClosure_wall_vortex (n : ℕ) (kinds : List SegmentKind)
    (hk : ∀ i : Fin kinds.length, kinds.get i = .wall ∨ kinds.get i = .vortex) :
    (cylindricalClosure n kinds).IsBipartite := by
  have hbase : ∀ (k : SegmentKind) (u : Fin n × Fin (8 * n)),
      segParityCol n k (segmentBaseVertex n k u) = rectGridParity u := fun k u ↦ by cases k <;> rfl
  refine ⟨SimpleGraph.Coloring.mk (fun x ↦ segParityCol n (kinds.get x.1) x.2) fun {u v} h ↦ ?_⟩
  rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩
  rcases h with ⟨h1, hadj⟩ | ⟨r, hr⟩
  · cases h1; exact segParityCol_ne_of_adj (kinds.get i) (hk i) hadj
  · rcases hr with ⟨_, hR, hL⟩ | ⟨_, hR, hL⟩ <;>
    · rw [hR, hL, segmentRightBoundary_def, segmentLeftBoundary_def, hbase, hbase]
      intro heq; have hv := congrArg Fin.val heq
      simp only [val_rectGridParity, wallSegmentRightBoundary, wallSegmentLeftBoundary] at hv
      have := r.isLt; omega

/-- Every elementary extended $n$-surface-wall with no handles or crosscaps is bipartite. -/
theorem isBipartite_elementaryExtendedSurfaceWall_zero_handles_crosscaps (n b : ℕ) :
    (elementaryExtendedSurfaceWall n 0 0 b).IsBipartite := by
  apply isBipartite_cylindricalClosure_wall_vortex; intro i
  have hmem : (canonicalSurfaceWallKinds 0 0 b).get i ∈ canonicalSurfaceWallKinds 0 0 b :=
    List.get_mem _ _
  simp only [canonicalSurfaceWallKinds, List.replicate_zero, List.append_nil, List.mem_append,
    List.mem_singleton, List.mem_replicate] at hmem
  exact hmem.elim Or.inl (fun ⟨_, h⟩ ↦ Or.inr h)

/-! ### 3b. Structural Edge Predicates in a Cylindrical Closure -/

/-- Edge predicate for the base wall $W'$ inside `cylindricalClosure n kinds`. -/
@[expose] def IsBaseWallEdge (n : ℕ) (kinds : List SegmentKind)
    (u v : CylindricalClosureVertex n kinds) : Prop :=
  (∃ (idx : Fin kinds.length) (a b : Fin n × Fin (8 * n)),
    u = ⟨idx, segmentBaseVertex n (kinds.get idx) a⟩ ∧
    v = ⟨idx, segmentBaseVertex n (kinds.get idx) b⟩ ∧
    (elementaryWallSegment n).Adj a b) ∨ IsClosureGlueEdge n kinds u v

/-- Definitional unfolding of `Combinatorics.Grid.IsBaseWallEdge`. -/
lemma isBaseWallEdge_def (n : ℕ) (kinds : List SegmentKind)
    (u v : CylindricalClosureVertex n kinds) :
    IsBaseWallEdge n kinds u v = ((∃ (idx : Fin kinds.length) (a b : Fin n × Fin (8 * n)),
      u = ⟨idx, segmentBaseVertex n (kinds.get idx) a⟩ ∧
      v = ⟨idx, segmentBaseVertex n (kinds.get idx) b⟩ ∧
      (elementaryWallSegment n).Adj a b) ∨ IsClosureGlueEdge n kinds u v) := rfl

/-- Edge predicate for internal edges of segment `idx`. -/
@[expose] def IsSegmentEdge (n : ℕ) (kinds : List SegmentKind) (idx : Fin kinds.length)
    (u v : CylindricalClosureVertex n kinds) : Prop :=
  ∃ (x y : SegmentVertex n (kinds.get idx)),
    u = ⟨idx, x⟩ ∧ v = ⟨idx, y⟩ ∧ (segmentGraph n (kinds.get idx)).Adj x y

/-- Definitional unfolding of `Combinatorics.Grid.IsSegmentEdge`. -/
lemma isSegmentEdge_def (n : ℕ) (kinds : List SegmentKind) (idx : Fin kinds.length)
    (u v : CylindricalClosureVertex n kinds) :
    IsSegmentEdge n kinds idx u v = (∃ (x y : SegmentVertex n (kinds.get idx)),
      u = ⟨idx, x⟩ ∧ v = ⟨idx, y⟩ ∧ (segmentGraph n (kinds.get idx)).Adj x y) := rfl

/-- Edge predicate for the base-wall intersection `S_idx ∩ W'` of segment `idx`. -/
@[expose] def IsSegmentBaseEdge (n : ℕ) (kinds : List SegmentKind) (idx : Fin kinds.length)
    (u v : CylindricalClosureVertex n kinds) : Prop :=
  ∃ (a b : Fin n × Fin (8 * n)),
    u = ⟨idx, segmentBaseVertex n (kinds.get idx) a⟩ ∧
    v = ⟨idx, segmentBaseVertex n (kinds.get idx) b⟩ ∧ (elementaryWallSegment n).Adj a b

/-- Definitional unfolding of `Combinatorics.Grid.IsSegmentBaseEdge`. -/
lemma isSegmentBaseEdge_def (n : ℕ) (kinds : List SegmentKind) (idx : Fin kinds.length)
    (u v : CylindricalClosureVertex n kinds) :
    IsSegmentBaseEdge n kinds idx u v = (∃ (a b : Fin n × Fin (8 * n)),
      u = ⟨idx, segmentBaseVertex n (kinds.get idx) a⟩ ∧
      v = ⟨idx, segmentBaseVertex n (kinds.get idx) b⟩ ∧ (elementaryWallSegment n).Adj a b) := rfl

/-- Edge predicate for handle or crosscap attachment edges of segment `idx`. -/
@[expose] def IsSegmentAttachmentEdge (n : ℕ) (kinds : List SegmentKind) (idx : Fin kinds.length)
    (u v : CylindricalClosureVertex n kinds) : Prop :=
  ∃ (a b : Fin n × Fin (8 * n)),
    u = ⟨idx, segmentBaseVertex n (kinds.get idx) a⟩ ∧
    v = ⟨idx, segmentBaseVertex n (kinds.get idx) b⟩ ∧
    ((kinds.get idx = .handle ∧ HandleSegmentEdge n a b) ∨
     (kinds.get idx = .crosscap ∧ CrosscapSegmentEdge n a b))

/-- Definitional unfolding of `Combinatorics.Grid.IsSegmentAttachmentEdge`. -/
lemma isSegmentAttachmentEdge_def (n : ℕ) (kinds : List SegmentKind) (idx : Fin kinds.length)
    (u v : CylindricalClosureVertex n kinds) :
    IsSegmentAttachmentEdge n kinds idx u v = (∃ (a b : Fin n × Fin (8 * n)),
      u = ⟨idx, segmentBaseVertex n (kinds.get idx) a⟩ ∧
      v = ⟨idx, segmentBaseVertex n (kinds.get idx) b⟩ ∧
      ((kinds.get idx = .handle ∧ HandleSegmentEdge n a b) ∨
       (kinds.get idx = .crosscap ∧ CrosscapSegmentEdge n a b))) := rfl

/-- Canonical vertex in the annulus copy `W_1` of a vortex segment `idx`. -/
@[expose] def vortexNestVertex (n : ℕ) (kinds : List SegmentKind) (idx : Fin kinds.length)
    (hk : kinds.get idx = .vortex) (u : Fin n × Fin (8 * n)) : CylindricalClosureVertex n kinds :=
  ⟨idx, hk ▸ (Sum.inr u : SegmentVertex n .vortex)⟩

/-- Definitional unfolding of `Combinatorics.Grid.vortexNestVertex`. -/
lemma vortexNestVertex_def (n : ℕ) (kinds : List SegmentKind) (idx : Fin kinds.length)
    (hk : kinds.get idx = .vortex) (u : Fin n × Fin (8 * n)) :
    vortexNestVertex n kinds idx hk u = ⟨idx, hk ▸ (Sum.inr u : SegmentVertex n .vortex)⟩ := rfl

/-- Horizontal step edge along row `r` of the vortex nest `W_1` in segment `idx`. -/
theorem vortexNestStep_adj (n : ℕ) (kinds : List SegmentKind) (idx : Fin kinds.length)
    (hk : kinds.get idx = .vortex) (r : Fin n) (c : Fin (8 * n)) :
    (cylindricalClosure n kinds).Adj (vortexNestVertex n kinds idx hk (r, c))
      (vortexNestVertex n kinds idx hk
        (r, ⟨(c.1 + 1) % (8 * n), Nat.mod_lt _ (by have := r.isLt; omega)⟩)) := by
  refine Or.inl ⟨rfl, ?_⟩
  change (segmentGraph n (kinds.get idx)).Adj (hk ▸ Sum.inr (r, c))
    (hk ▸ Sum.inr (r, ⟨(c.1 + 1) % (8 * n), _⟩))
  have hr := r.isLt; have hc := c.isLt
  generalize hk' : kinds.get idx = k at hk ⊢; subst hk
  simp only [segmentGraph, elementaryVortexSegment_adj_inr_inr]
  by_cases hlt : c.1 + 1 < 8 * n
  · left
    refine ⟨IsRightStep.adj (by simp [isRightStep_iff, Nat.mod_eq_of_lt hlt]), fun heq ↦ ?_⟩
    have hval := congrArg Fin.val heq; dsimp at hval; rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · right
    exact ⟨trivial, Or.inr ⟨by omega, by rw [show c.1 + 1 = 8 * n by omega, Nat.mod_self]⟩⟩

/-- Horizontal edge predicate on row `r` of the vortex nest `W_1` in segment `idx`. -/
@[expose] def IsVortexNestRowEdge (n : ℕ) (kinds : List SegmentKind) (idx : Fin kinds.length)
    (hk : kinds.get idx = .vortex) (r : Fin n) (u v : CylindricalClosureVertex n kinds) : Prop :=
  ∃ c₁ c₂ : Fin (8 * n), u = vortexNestVertex n kinds idx hk (r, c₁) ∧
    v = vortexNestVertex n kinds idx hk (r, c₂) ∧ (cylindricalClosure n kinds).Adj u v

/-- Definitional unfolding of `Combinatorics.Grid.IsVortexNestRowEdge`. -/
lemma isVortexNestRowEdge_def (n : ℕ) (kinds : List SegmentKind) (idx : Fin kinds.length)
    (hk : kinds.get idx = .vortex) (r : Fin n) (u v : CylindricalClosureVertex n kinds) :
    IsVortexNestRowEdge n kinds idx hk r u v = (∃ c₁ c₂ : Fin (8 * n),
      u = vortexNestVertex n kinds idx hk (r, c₁) ∧ v = vortexNestVertex n kinds idx hk (r, c₂) ∧
      (cylindricalClosure n kinds).Adj u v) := rfl

/-- Horizontal edge predicate on row `r` of the base wall `W_0` in segment `idx`. -/
@[expose] def IsSegmentBaseRowEdge (n : ℕ) (kinds : List SegmentKind) (idx : Fin kinds.length)
    (r : Fin n) (u v : CylindricalClosureVertex n kinds) : Prop :=
  ∃ c₁ c₂ : Fin (8 * n), u = ⟨idx, segmentBaseVertex n (kinds.get idx) (r, c₁)⟩ ∧
    v = ⟨idx, segmentBaseVertex n (kinds.get idx) (r, c₂)⟩ ∧
    (elementaryWallSegment n).Adj (r, c₁) (r, c₂)

/-- Definitional unfolding of `Combinatorics.Grid.IsSegmentBaseRowEdge`. -/
lemma isSegmentBaseRowEdge_def (n : ℕ) (kinds : List SegmentKind) (idx : Fin kinds.length)
    (r : Fin n) (u v : CylindricalClosureVertex n kinds) :
    IsSegmentBaseRowEdge n kinds idx r u v = (∃ c₁ c₂ : Fin (8 * n),
      u = ⟨idx, segmentBaseVertex n (kinds.get idx) (r, c₁)⟩ ∧
      v = ⟨idx, segmentBaseVertex n (kinds.get idx) (r, c₂)⟩ ∧
      (elementaryWallSegment n).Adj (r, c₁) (r, c₂)) := rfl

end ElementarySegments

end Combinatorics.Grid
