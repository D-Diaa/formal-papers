module

public import PaperLib.Combinatorics.Grid.ParityGrid
public import PaperLib.Combinatorics.GraphMinor.OddCyclePacking
public import PaperLib.Combinatorics.GraphMinor.GridForcing.PlanarGridSnap

/-!
# Odd-Cycle Packing Numbers of Parity Grids and Planar Odd Minors

This module proves the exact odd-cycle packing numbers of `Combinatorics.Grid.parityHandle` and
`Combinatorics.Grid.parityVortex`, introduces `Combinatorics.Grid.parityDoubledGrid`, and proves
the Universal Parity Grid Theorem: every finite topologically planar graph is an odd minor of
`Combinatorics.Grid.universalParityGrid k` for some $k \in \mathbb{N}$ (via lifting grid minors
to `parityDoubledGrid R` and embedding `parityDoubledGrid R` into
`universalParityGrid (4 * R * R + 1)`).

## Main declarations

* `Combinatorics.Grid.oddCyclePackingNum_parityHandle`, `oddCyclePackingNum_parityVortex`:
  exact odd-cycle packing numbers equal to $k$.
* `Combinatorics.Grid.parityDoubledGrid` (with `_def`, `_adj`, `_adj_inl_inl`, `_adj_inl_horiz`,
  `_adj_inl_vert`, `_adj_inr_inr`, `not_isBipartite_parityDoubledGrid`): $R \times R$ grid
  with each edge doubled by a parallel length-$2$ path.
* `Combinatorics.Grid.isOddMinor_parityDoubledGrid_of_isMinor_rectGridGraph`,
  `Combinatorics.Grid.isOddMinor_parityDoubledGrid_universalParityGrid`,
  `Combinatorics.Grid.exists_isOddMinor_universalParityGrid_of_isTopologicallyPlanar`,
  `Combinatorics.Grid.exists_isOddMinor_universalParityGrid_completeGraph_fin4`.
-/

public section

namespace Combinatorics.Grid

/-! ### 1. Exact Odd-Cycle Packing Numbers of Parity Handles and Vortices -/

section OddCyclePacking

private lemma walk_lift_or_extra_edge {V : Type*} {G B : SimpleGraph V} :
    ∀ {a b : V} (w : G.Walk a b),
      (∃ w' : B.Walk a b, w'.length = w.length) ∨
        ∃ u v : V, u ∈ w.support ∧ v ∈ w.support ∧ G.Adj u v ∧ ¬ B.Adj u v
  | _, _, .nil => Or.inl ⟨.nil, rfl⟩
  | a, _, .cons (v := x) h p => by
      by_cases hB : B.Adj a x
      · rcases walk_lift_or_extra_edge (B := B) p with ⟨p', hp'⟩ | ⟨u, v, hu, hv, hadj, hnot⟩
        · exact Or.inl ⟨.cons hB p', by simp [hp']⟩
        · exact Or.inr ⟨u, v, List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv, hadj, hnot⟩
      · exact Or.inr ⟨a, x, SimpleGraph.Walk.start_mem_support _,
          List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _), h, hB⟩

private lemma oddCyclePackingNum_le_of_bipartite_hit {V : Type*} {G B : SimpleGraph V} {k : ℕ}
    (hB : B.IsBipartite) (hit : Fin k → V)
    (hcover : ∀ u v : V, G.Adj u v → ¬ B.Adj u v → ∃ i : Fin k, u = hit i ∨ v = hit i) :
    G.oddCyclePackingNum ≤ k := by
  apply SimpleGraph.oddCyclePackingNum_le
  intro m hm; rw [SimpleGraph.hasOddCyclePacking_iff] at hm; rcases hm with ⟨C, hC, hdisj⟩
  have hhit : ∀ j : Fin m, ∃ i : Fin k, hit i ∈ (C j).2.support := fun j ↦ by
    rcases walk_lift_or_extra_edge (B := B) (C j).2 with ⟨w', hw'⟩ | ⟨u, v, hu, hv, hadj, hnot⟩
    · have hev := SimpleGraph.isBipartite_iff_forall_walk_even.mp hB (C j).1 w'
      rw [hw'] at hev; exact absurd (hC j).2 (Nat.not_odd_iff_even.mpr hev)
    · rcases hcover u v hadj hnot with ⟨i, rfl | rfl⟩
      · exact ⟨i, hu⟩
      · exact ⟨i, hv⟩
  choose φ hφ using hhit
  have hinj : Function.Injective φ := fun j₁ j₂ hEq ↦ by
    by_contra hne; exact hdisj hne (hφ j₁) (hEq ▸ hφ j₂)
  simpa using Fintype.card_le_of_injective φ hinj

private lemma isCycle_cons_of_isPath {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) {p : G.Walk v u} (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    (SimpleGraph.Walk.cons h p).IsCycle := by
  rw [SimpleGraph.Walk.cons_isCycle_iff]; refine ⟨hp, ?_⟩
  cases p with
  | nil => simp at hlen
  | @cons _ w _ h₁ q =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]; refine ⟨?_, fun hmem ↦ ?_⟩
    · rw [Sym2.eq_iff]; rintro (⟨huv, _⟩ | ⟨huw, _⟩)
      · exact h.ne huv
      · subst huw; cases q with
        | nil => simp at hlen
        | @cons _ z _ h₂ q' =>
          have hnd := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.2.1 (SimpleGraph.Walk.end_mem_support q')
    · have hnd := hp.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 (SimpleGraph.Walk.snd_mem_support_of_mem_edges _ hmem)

private lemma walk_support_eq_cons {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support = u :: w.support.tail := by cases w <;> rfl

private lemma cyl_step_col_adj {k : ℕ} (hk : 1 ≤ k) (r : Fin k) {a b : ℕ}
    (ha : a < 4 * k) (hb : b < 4 * k) (hab : a + 1 = b) :
    (cylindricalGrid k (4 * k)).Adj (r, ⟨a, ha⟩) (r, ⟨b, hb⟩) := by
  have : NeZero (4 * k) := ⟨by omega⟩
  have h1val : (1 : Fin (4 * k)).val = 1 := by
    change 1 % (4 * k) = 1; exact Nat.mod_eq_of_lt (by omega)
  rw [cylindricalGrid_adj]
  refine Or.inr ⟨?_, rfl⟩
  have h := TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ 4 * k) ⟨a, ha⟩
  have heq : (⟨a, ha⟩ + 1 : Fin (4 * k)) = ⟨b, hb⟩ := by
    ext; rw [Fin.val_add, h1val]; dsimp; rw [hab, Nat.mod_eq_of_lt hb]
  rwa [heq] at h

private lemma cyl_step_row_adj {k : ℕ} {a b : ℕ} (ha : a < k) (hb : b < k) (hab : a + 1 = b)
    (c : Fin (4 * k)) :
    (cylindricalGrid k (4 * k)).Adj (⟨a, ha⟩, c) (⟨b, hb⟩, c) :=
  cylindricalGrid_adj_iff.mpr (Or.inl ⟨Or.inl hab, rfl⟩)

private def cylRadialDown {k : ℕ} (c : Fin (4 * k)) (r : ℕ) :
    ∀ (d : ℕ) (h : r + d < k),
      (cylindricalGrid k (4 * k)).Walk (⟨r + d, h⟩, c) (⟨r, by omega⟩, c)
  | 0, _ => .nil
  | d + 1, h =>
      .cons (cyl_step_row_adj (by omega) h (by omega) c).symm (cylRadialDown c r d (by omega))

private lemma cylRadialDown_length {k : ℕ} (c : Fin (4 * k)) (r : ℕ) :
    ∀ (d : ℕ) (h : r + d < k), (cylRadialDown c r d h).length = d
  | 0, _ => rfl
  | d + 1, h => by simp [cylRadialDown, cylRadialDown_length c r d (by omega)]

private lemma mem_support_cylRadialDown {k : ℕ} (c : Fin (4 * k)) (r : ℕ) :
    ∀ (d : ℕ) (h : r + d < k) (x : Fin k × Fin (4 * k)),
      x ∈ (cylRadialDown c r d h).support → r ≤ x.1.1 ∧ x.1.1 ≤ r + d ∧ x.2 = c
  | 0, _, x, hx => by
      simp only [cylRadialDown, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      subst hx; exact ⟨le_rfl, le_rfl, rfl⟩
  | d + 1, h, x, hx => by
      simp only [cylRadialDown, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨by dsimp; omega, le_rfl, rfl⟩
      · have ih := mem_support_cylRadialDown c r d (by omega) x hx; exact ⟨ih.1, by omega, ih.2.2⟩

private lemma nodup_support_cylRadialDown {k : ℕ} (c : Fin (4 * k)) (r : ℕ) :
    ∀ (d : ℕ) (h : r + d < k), (cylRadialDown c r d h).support.Nodup
  | 0, _ => by simp [cylRadialDown]
  | d + 1, h => by
      simp only [cylRadialDown, SimpleGraph.Walk.support_cons, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, nodup_support_cylRadialDown c r d (by omega)⟩
      have hb := mem_support_cylRadialDown c r d (by omega) _ hmem; dsimp at hb; omega

private def cylHorizDown {k : ℕ} (hk : 1 ≤ k) (r : Fin k) (c : ℕ) :
    ∀ (d : ℕ) (h : c + d < 4 * k),
      (cylindricalGrid k (4 * k)).Walk (r, ⟨c + d, h⟩) (r, ⟨c, by omega⟩)
  | 0, _ => .nil
  | d + 1, h =>
      .cons (cyl_step_col_adj hk r (by omega) h (by omega)).symm (cylHorizDown hk r c d (by omega))

private lemma cylHorizDown_length {k : ℕ} (hk : 1 ≤ k) (r : Fin k) (c : ℕ) :
    ∀ (d : ℕ) (h : c + d < 4 * k), (cylHorizDown hk r c d h).length = d
  | 0, _ => rfl
  | d + 1, h => by simp [cylHorizDown, cylHorizDown_length hk r c d (by omega)]

private lemma mem_support_cylHorizDown {k : ℕ} (hk : 1 ≤ k) (r : Fin k) (c : ℕ) :
    ∀ (d : ℕ) (h : c + d < 4 * k) (x : Fin k × Fin (4 * k)),
      x ∈ (cylHorizDown hk r c d h).support → x.1 = r ∧ c ≤ x.2.1 ∧ x.2.1 ≤ c + d
  | 0, _, x, hx => by
      simp only [cylHorizDown, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      subst hx; exact ⟨rfl, le_rfl, le_rfl⟩
  | d + 1, h, x, hx => by
      simp only [cylHorizDown, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨rfl, by dsimp; omega, le_rfl⟩
      · have ih := mem_support_cylHorizDown hk r c d (by omega) x hx; exact ⟨ih.1, ih.2.1, by omega⟩

private lemma nodup_support_cylHorizDown {k : ℕ} (hk : 1 ≤ k) (r : Fin k) (c : ℕ) :
    ∀ (d : ℕ) (h : c + d < 4 * k), (cylHorizDown hk r c d h).support.Nodup
  | 0, _ => by simp [cylHorizDown]
  | d + 1, h => by
      simp only [cylHorizDown, SimpleGraph.Walk.support_cons, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, nodup_support_cylHorizDown hk r c d (by omega)⟩
      have hb := mem_support_cylHorizDown hk r c d (by omega) _ hmem; dsimp at hb; omega

private lemma parityHandle_hasOddCyclePacking (k : ℕ) :
    (parityHandle k).HasOddCyclePacking k := by
  by_cases hk : k = 0
  · subst hk; exact SimpleGraph.HasOddCyclePacking.zero _
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
  rw [SimpleGraph.hasOddCyclePacking_iff]
  let hom : cylindricalGrid k (4 * k) →g parityHandle k :=
    SimpleGraph.Hom.ofLE (cylindricalGrid_le_parityHandle k)
  let base (i : Fin k) : Fin k × Fin (4 * k) :=
    (⟨k - 1, by omega⟩, ⟨2 * i.1, by have := i.isLt; omega⟩)
  let p1 (i : Fin k) : (cylindricalGrid k (4 * k)).Walk
      (⟨k - 1, by omega⟩, ⟨4 * k - 2 - 2 * i.1, by have := i.isLt; omega⟩)
      (i, ⟨4 * k - 2 - 2 * i.1, by have := i.isLt; omega⟩) :=
    (cylRadialDown ⟨4 * k - 2 - 2 * i.1, by have := i.isLt; omega⟩ i.1 (k - 1 - i.1)
      (by have := i.isLt; omega)).copy
      (Prod.ext (Fin.ext (by have := i.isLt; dsimp; omega)) rfl) (Prod.ext (Fin.ext rfl) rfl)
  let p2 (i : Fin k) : (cylindricalGrid k (4 * k)).Walk
      (i, ⟨4 * k - 2 - 2 * i.1, by have := i.isLt; omega⟩)
      (i, ⟨2 * i.1, by have := i.isLt; omega⟩) :=
    (cylHorizDown hk1 i (2 * i.1) (4 * k - 2 - 4 * i.1) (by have := i.isLt; omega)).copy
      (Prod.ext rfl (Fin.ext (by have := i.isLt; dsimp; omega))) rfl
  let p3 (i : Fin k) : (cylindricalGrid k (4 * k)).Walk
      (i, ⟨2 * i.1, by have := i.isLt; omega⟩) (base i) :=
    (cylRadialDown ⟨2 * i.1, by have := i.isLt; omega⟩ i.1 (k - 1 - i.1)
      (by have := i.isLt; omega)).reverse.copy (Prod.ext (Fin.ext rfl) rfl)
      (Prod.ext (Fin.ext (by have := i.isLt; dsimp [base]; omega)) rfl)
  let cylPath (i : Fin k) := ((p1 i).append (p2 i)).append (p3 i)
  let cyc (i : Fin k) : (parityHandle k).Walk (base i) (base i) :=
    .cons (parityHandle_adj_chord hk1 i) ((cylPath i).map hom)
  have hmem_path : ∀ (i : Fin k) (x : Fin k × Fin (4 * k)), x ∈ (cylPath i).support →
      i.1 ≤ x.1.1 ∧ 2 * i.1 ≤ x.2.1 ∧ x.2.1 ≤ 4 * k - 2 - 2 * i.1 ∧
        (x.1.1 = i.1 ∨ x.2.1 = 2 * i.1 ∨ x.2.1 = 4 * k - 2 - 2 * i.1) := fun i x hx ↦ by
    have hi := i.isLt
    have h123 : x ∈ (cylRadialDown ⟨4 * k - 2 - 2 * i.1, by omega⟩ i.1 (k - 1 - i.1)
          (by omega)).support ∨
        x ∈ (cylHorizDown hk1 i (2 * i.1) (4 * k - 2 - 4 * i.1) (by omega)).support ∨
        x ∈ (cylRadialDown ⟨2 * i.1, by omega⟩ i.1 (k - 1 - i.1) (by omega)).support := by
      simp only [cylPath, p1, p2, p3, SimpleGraph.Walk.mem_support_append_iff,
        SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
      tauto
    rcases h123 with h1 | h2 | h3
    · have hb := mem_support_cylRadialDown _ _ _ _ x h1
      have hc : x.2.1 = 4 * k - 2 - 2 * i.1 := congrArg Fin.val hb.2.2
      exact ⟨hb.1, by omega, by omega, Or.inr (Or.inr hc)⟩
    · have hb := mem_support_cylHorizDown _ _ _ _ _ x h2
      have hr : x.1.1 = i.1 := congrArg Fin.val hb.1
      exact ⟨by omega, hb.2.1, by omega, Or.inl hr⟩
    · have hb := mem_support_cylRadialDown _ _ _ _ x h3
      have hc : x.2.1 = 2 * i.1 := congrArg Fin.val hb.2.2
      exact ⟨hb.1, by omega, by omega, Or.inr (Or.inl hc)⟩
  refine ⟨fun i ↦ ⟨base i, cyc i⟩, ?_, ?_⟩
  · intro i; have hi := i.isLt
    have hnd1 : (p1 i).support.Nodup := by
      simpa [p1] using nodup_support_cylRadialDown
        ⟨4 * k - 2 - 2 * i.1, by omega⟩ i.1 (k - 1 - i.1) (by omega)
    have hnd2 : (p2 i).support.Nodup := by
      simpa [p2] using nodup_support_cylHorizDown hk1 i (2 * i.1) (4 * k - 2 - 4 * i.1) (by omega)
    have hnd3 : (p3 i).support.Nodup := by
      simpa [p3] using List.nodup_reverse.mpr (nodup_support_cylRadialDown
        (⟨2 * i.1, by omega⟩ : Fin (4 * k)) i.1 (k - 1 - i.1) (by omega))
    have hnd12 : ((p1 i).append (p2 i)).support.Nodup := by
      rw [SimpleGraph.Walk.support_append, List.nodup_append]
      refine ⟨hnd1, hnd2.tail, fun x hx1 y hy2 hxy ↦ ?_⟩; subst hxy
      have hb1 := mem_support_cylRadialDown _ _ _ _ x (by simpa [p1] using hx1)
      have hx2_ne : x ≠ (i, ⟨4 * k - 2 - 2 * i.1, by omega⟩) := fun heq ↦ by
        rw [walk_support_eq_cons (p2 i), List.nodup_cons] at hnd2; rw [heq] at hy2; exact hnd2.1 hy2
      have hb2 := mem_support_cylHorizDown _ _ _ _ _ x
        (by simpa [p2] using List.mem_of_mem_tail hy2)
      exact hx2_ne (Prod.ext (Fin.ext (congrArg Fin.val hb2.1))
        (Fin.ext (congrArg Fin.val hb1.2.2)))
    have hnodup_p : (cylPath i).support.Nodup := by
      rw [SimpleGraph.Walk.support_append, List.nodup_append]
      refine ⟨hnd12, hnd3.tail, fun x hx12 y hy3 hxy ↦ ?_⟩; subst hxy
      have hx3_ne : x ≠ (i, ⟨2 * i.1, by omega⟩) := fun heq ↦ by
        rw [walk_support_eq_cons (p3 i), List.nodup_cons] at hnd3; rw [heq] at hy3; exact hnd3.1 hy3
      have hb3 := mem_support_cylRadialDown _ _ _ _ x (by simpa [p3] using List.mem_of_mem_tail hy3)
      rw [SimpleGraph.Walk.mem_support_append_iff] at hx12
      rcases hx12 with hx1 | hx2
      · have hb1 := mem_support_cylRadialDown _ _ _ _ x (by simpa [p1] using hx1)
        have h1 := congrArg Fin.val hb1.2.2; have h3 := congrArg Fin.val hb3.2.2
        dsimp at h1 h3; omega
      · have hb2 := mem_support_cylHorizDown _ _ _ _ _ x (by simpa [p2] using hx2)
        exact hx3_ne (Prod.ext (Fin.ext (congrArg Fin.val hb2.1))
          (Fin.ext (congrArg Fin.val hb3.2.2)))
    have hpath_map : ((cylPath i).map hom).IsPath := by
      rw [SimpleGraph.Walk.isPath_def]; simpa [hom, SimpleGraph.Walk.support_map] using hnodup_p
    have hlen_p : ((cylPath i).map hom).length =
        (k - 1 - i.1) + (4 * k - 2 - 4 * i.1) + (k - 1 - i.1) := by
      simp [cylPath, p1, p2, p3, cylRadialDown_length, cylHorizDown_length]
    refine ⟨isCycle_cons_of_isPath (parityHandle_adj_chord hk1 i) hpath_map (by omega), ?_⟩
    rw [show (cyc i).length = ((cylPath i).map hom).length + 1 from rfl, hlen_p]
    exact ⟨(k - 1 - i.1) + (2 * k - 1 - 2 * i.1), by omega⟩
  · intro i j hij x hxi hxj
    have hsup : ∀ (t : Fin k) (y : Fin k × Fin (4 * k)),
        y ∈ (cyc t).support → y ∈ (cylPath t).support := fun t y hy ↦ by
      simp only [cyc, SimpleGraph.Walk.support_cons, List.mem_cons,
        SimpleGraph.Walk.support_map, hom] at hy
      rcases hy with rfl | hy
      · exact SimpleGraph.Walk.end_mem_support _
      · simpa using hy
    have hbi := hmem_path i x (hsup i x hxi); have hbj := hmem_path j x (hsup j x hxj)
    have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); omega

/-- The odd-cycle packing number of `Combinatorics.Grid.parityHandle` $k$ equals $k$. -/
theorem oddCyclePackingNum_parityHandle (k : ℕ) :
    (parityHandle k).oddCyclePackingNum = k := by
  apply le_antisymm
  · refine oddCyclePackingNum_le_of_bipartite_hit (isBipartite_cylindricalGrid ⟨2 * k, by omega⟩)
      (fun i : Fin k ↦ (⟨k - 1, by have := i.isLt; omega⟩, ⟨2 * i.1, by have := i.isLt; omega⟩)) ?_
    intro u v huv hnot; rw [parityHandle_adj] at huv
    rcases huv with hcyl | ⟨hu1, hv1, i, ⟨hu2, _⟩ | ⟨_, hv2⟩⟩
    · exact absurd hcyl hnot
    · exact ⟨i, Or.inl (Prod.ext (Fin.ext hu1) (Fin.ext hu2))⟩
    · exact ⟨i, Or.inr (Prod.ext (Fin.ext hv1) (Fin.ext hv2))⟩
  · exact SimpleGraph.le_oddCyclePackingNum (parityHandle_hasOddCyclePacking k)

private lemma parityVortex_hasOddCyclePacking (k : ℕ) :
    (parityVortex k).HasOddCyclePacking k := by
  by_cases hk : k = 0
  · subst hk; exact SimpleGraph.HasOddCyclePacking.zero _
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
  rw [SimpleGraph.hasOddCyclePacking_iff]
  let r₀ : Fin k := ⟨k - 1, by omega⟩
  let a (i : Fin k) : Fin k × Fin (4 * k) := (r₀, ⟨4 * i.1, by have := i.isLt; omega⟩)
  let b (i : Fin k) : Fin k × Fin (4 * k) := (r₀, ⟨4 * i.1 + 1, by have := i.isLt; omega⟩)
  let c (i : Fin k) : Fin k × Fin (4 * k) := (r₀, ⟨4 * i.1 + 2, by have := i.isLt; omega⟩)
  have hab (i : Fin k) : (parityVortex k).Adj (a i) (b i) := cylindricalGrid_le_parityVortex k
    (cyl_step_col_adj hk1 r₀ (by have := i.isLt; omega) (by have := i.isLt; omega) rfl)
  have hbc (i : Fin k) : (parityVortex k).Adj (b i) (c i) := cylindricalGrid_le_parityVortex k
    (cyl_step_col_adj hk1 r₀ (by have := i.isLt; omega) (by have := i.isLt; omega) rfl)
  have hca (i : Fin k) : (parityVortex k).Adj (c i) (a i) := (parityVortex_adj_chord hk1 i).symm
  let cyc (i : Fin k) : (parityVortex k).Walk (a i) (a i) :=
    .cons (hab i) (.cons (hbc i) (.cons (hca i) .nil))
  refine ⟨fun i ↦ ⟨a i, cyc i⟩, ?_, ?_⟩
  · intro i
    have hp : (SimpleGraph.Walk.cons (hbc i) (.cons (hca i) .nil)).IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, ⟨id, List.nodup_nil⟩⟩⟩ <;>
        (have := congrArg (fun p : Fin k × Fin (4 * k) ↦ p.2.1) h; simp [a, b, c] at this)
    exact ⟨isCycle_cons_of_isPath (hab i) hp le_rfl, ⟨1, rfl⟩⟩
  · intro i j hij x hxi hxj
    have hbound : ∀ (t : Fin k) (y : Fin k × Fin (4 * k)),
        y ∈ (cyc t).support → 4 * t.1 ≤ y.2.1 ∧ y.2.1 ≤ 4 * t.1 + 2 := fun t y hy ↦ by
      simp only [cyc, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp [a, b, c]
    have hbi := hbound i x hxi; have hbj := hbound j x hxj
    have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); omega

/-- The odd-cycle packing number of `Combinatorics.Grid.parityVortex` $k$ equals $k$. -/
theorem oddCyclePackingNum_parityVortex (k : ℕ) : (parityVortex k).oddCyclePackingNum = k := by
  apply le_antisymm
  · refine oddCyclePackingNum_le_of_bipartite_hit (isBipartite_cylindricalGrid ⟨2 * k, by omega⟩)
      (fun i : Fin k ↦ (⟨k - 1, by have := i.isLt; omega⟩, ⟨4 * i.1, by have := i.isLt; omega⟩)) ?_
    intro u v huv hnot; rw [parityVortex_adj] at huv
    rcases huv with hcyl | ⟨hu1, hv1, i, ⟨hu2, _⟩ | ⟨_, hv2⟩⟩
    · exact absurd hcyl hnot
    · exact ⟨i, Or.inl (Prod.ext (Fin.ext hu1) (Fin.ext hu2))⟩
    · exact ⟨i, Or.inr (Prod.ext (Fin.ext hv1) (Fin.ext hv2))⟩
  · exact SimpleGraph.le_oddCyclePackingNum (parityVortex_hasOddCyclePacking k)

/-- The odd-cycle packing number of `Combinatorics.Grid.parityHandle` $2$ equals $2$. -/
theorem oddCyclePackingNum_parityHandle_two : (parityHandle 2).oddCyclePackingNum = 2 :=
  oddCyclePackingNum_parityHandle 2

/-- The odd-cycle packing number of `Combinatorics.Grid.parityVortex` $2$ equals $2$. -/
theorem oddCyclePackingNum_parityVortex_two : (parityVortex 2).oddCyclePackingNum = 2 :=
  oddCyclePackingNum_parityVortex 2

end OddCyclePacking

/-! ### 2. Parity-Doubled Rectangular Grids and Lifting Grid Minors -/

section ParityDoubledGrid

/-- The parity-doubled $R \times R$ rectangular grid, obtained from
`Combinatorics.Grid.rectGridGraph` $R$ $R$ by adding, alongside each horizontal edge
$\{(r, c), (r, c + 1)\}$ and each vertical edge $\{(r, c), (r + 1, c)\}$, a degree-$2$ midpoint
vertex forming a triangle on that edge. -/
@[expose] def parityDoubledGrid (R : ℕ) :
    SimpleGraph ((Fin R × Fin R) ⊕ ((Fin R × Fin (R - 1)) ⊕ (Fin (R - 1) × Fin R))) where
  Adj
  | .inl u, .inl v => (rectGridGraph R R).Adj u v
  | .inl u, .inr (.inl e) => u.1 = e.1 ∧ (u.2.1 = e.2.1 ∨ u.2.1 = e.2.1 + 1)
  | .inl u, .inr (.inr e) => u.2 = e.2 ∧ (u.1.1 = e.1.1 ∨ u.1.1 = e.1.1 + 1)
  | .inr (.inl e), .inl v => v.1 = e.1 ∧ (v.2.1 = e.2.1 ∨ v.2.1 = e.2.1 + 1)
  | .inr (.inr e), .inl v => v.2 = e.2 ∧ (v.1.1 = e.1.1 ∨ v.1.1 = e.1.1 + 1)
  | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with u | e | e <;> rcases y with v | f | f
    · exact h.symm
    all_goals exact h⟩
  loopless := ⟨fun x h ↦ by
    rcases x with u | e | e
    · exact (rectGridGraph R R).loopless.irrefl u h
    all_goals exact h⟩

/-- Definitional unfolding of `Combinatorics.Grid.parityDoubledGrid`. -/
lemma parityDoubledGrid_def (R : ℕ) :
    parityDoubledGrid R =
      { Adj := fun x y ↦ match x, y with
          | .inl u, .inl v => (rectGridGraph R R).Adj u v
          | .inl u, .inr (.inl e) => u.1 = e.1 ∧ (u.2.1 = e.2.1 ∨ u.2.1 = e.2.1 + 1)
          | .inl u, .inr (.inr e) => u.2 = e.2 ∧ (u.1.1 = e.1.1 ∨ u.1.1 = e.1.1 + 1)
          | .inr (.inl e), .inl v => v.1 = e.1 ∧ (v.2.1 = e.2.1 ∨ v.2.1 = e.2.1 + 1)
          | .inr (.inr e), .inl v => v.2 = e.2 ∧ (v.1.1 = e.1.1 ∨ v.1.1 = e.1.1 + 1)
          | .inr _, .inr _ => False
        symm := ⟨fun x y h ↦ by
          rcases x with u | e | e <;> rcases y with v | f | f
          · exact h.symm
          all_goals exact h⟩
        loopless := ⟨fun x h ↦ by
          rcases x with u | e | e
          · exact (rectGridGraph R R).loopless.irrefl u h
          all_goals exact h⟩ } := rfl

/-- Adjacency characterization between two grid cells in
`Combinatorics.Grid.parityDoubledGrid`. -/
@[simp, grind =]
lemma parityDoubledGrid_adj_inl_inl {R : ℕ} {u v : Fin R × Fin R} :
    (parityDoubledGrid R).Adj (.inl u) (.inl v) ↔ (rectGridGraph R R).Adj u v := Iff.rfl

/-- Adjacency characterization between a grid cell and a horizontal edge midpoint in
`Combinatorics.Grid.parityDoubledGrid`. -/
@[simp, grind =]
lemma parityDoubledGrid_adj_inl_horiz {R : ℕ} {u : Fin R × Fin R} {e : Fin R × Fin (R - 1)} :
    (parityDoubledGrid R).Adj (.inl u) (.inr (.inl e)) ↔
      u.1 = e.1 ∧ (u.2.1 = e.2.1 ∨ u.2.1 = e.2.1 + 1) := Iff.rfl

/-- Adjacency characterization between a grid cell and a vertical edge midpoint in
`Combinatorics.Grid.parityDoubledGrid`. -/
@[simp, grind =]
lemma parityDoubledGrid_adj_inl_vert {R : ℕ} {u : Fin R × Fin R} {e : Fin (R - 1) × Fin R} :
    (parityDoubledGrid R).Adj (.inl u) (.inr (.inr e)) ↔
      u.2 = e.2 ∧ (u.1.1 = e.1.1 ∨ u.1.1 = e.1.1 + 1) := Iff.rfl

/-- No two edge midpoints are directly adjacent in `Combinatorics.Grid.parityDoubledGrid`. -/
@[simp]
lemma parityDoubledGrid_adj_inr_inr {R : ℕ}
    {e f : (Fin R × Fin (R - 1)) ⊕ (Fin (R - 1) × Fin R)} :
    ¬ (parityDoubledGrid R).Adj (.inr e) (.inr f) := by cases e <;> cases f <;> exact id

/-- General pattern characterization of adjacency in `Combinatorics.Grid.parityDoubledGrid`. -/
lemma parityDoubledGrid_adj {R : ℕ}
    {x y : (Fin R × Fin R) ⊕ ((Fin R × Fin (R - 1)) ⊕ (Fin (R - 1) × Fin R))} :
    (parityDoubledGrid R).Adj x y ↔ match x, y with
      | .inl u, .inl v => (rectGridGraph R R).Adj u v
      | .inl u, .inr (.inl e) => u.1 = e.1 ∧ (u.2.1 = e.2.1 ∨ u.2.1 = e.2.1 + 1)
      | .inl u, .inr (.inr e) => u.2 = e.2 ∧ (u.1.1 = e.1.1 ∨ u.1.1 = e.1.1 + 1)
      | .inr (.inl e), .inl v => v.1 = e.1 ∧ (v.2.1 = e.2.1 ∨ v.2.1 = e.2.1 + 1)
      | .inr (.inr e), .inl v => v.2 = e.2 ∧ (v.1.1 = e.1.1 ∨ v.1.1 = e.1.1 + 1)
      | .inr _, .inr _ => False := by rcases x with u | e | e <;> rcases y with v | f | f <;> rfl

/-- For $R \ge 2$, `Combinatorics.Grid.parityDoubledGrid` $R$ contains a triangle and hence is
not bipartite. -/
theorem not_isBipartite_parityDoubledGrid {R : ℕ} (hR : 2 ≤ R) :
    ¬ (parityDoubledGrid R).IsBipartite := by
  intro hbip
  let r0 : Fin R := ⟨0, by omega⟩
  let c1 : Fin R := ⟨1, by omega⟩
  let e0 : Fin (R - 1) := ⟨0, by omega⟩
  let a : (Fin R × Fin R) ⊕ ((Fin R × Fin (R - 1)) ⊕ (Fin (R - 1) × Fin R)) := .inl (r0, r0)
  let b : (Fin R × Fin R) ⊕ ((Fin R × Fin (R - 1)) ⊕ (Fin (R - 1) × Fin R)) := .inl (r0, c1)
  let m : (Fin R × Fin R) ⊕ ((Fin R × Fin (R - 1)) ⊕ (Fin (R - 1) × Fin R)) :=
    .inr (.inl (r0, e0))
  have hab : (parityDoubledGrid R).Adj a b :=
    parityDoubledGrid_adj_inl_inl.mpr (rectGridGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩))
  have hbm : (parityDoubledGrid R).Adj b m :=
    parityDoubledGrid_adj_inl_horiz.mpr ⟨rfl, Or.inr rfl⟩
  have hma : (parityDoubledGrid R).Adj m a :=
    (parityDoubledGrid_adj_inl_horiz.mpr ⟨rfl, Or.inl rfl⟩).symm
  have hev := SimpleGraph.isBipartite_iff_forall_walk_even.mp hbip a
    (.cons hab (.cons hbm (.cons hma .nil)))
  exact (by decide : ¬ Even 3) (by simpa using hev)

/-- `Combinatorics.Grid.parityDoubledGrid` $2$ is not bipartite. -/
theorem not_isBipartite_parityDoubledGrid_two : ¬ (parityDoubledGrid 2).IsBipartite :=
  not_isBipartite_parityDoubledGrid le_rfl

/-- Every ordinary minor of `Combinatorics.Grid.rectGridGraph` $R$ $R$ lifts to an odd minor of
`Combinatorics.Grid.parityDoubledGrid` $R$. -/
theorem isOddMinor_parityDoubledGrid_of_isMinor_rectGridGraph {W : Type*}
    {H : SimpleGraph W} {R : ℕ} (h : SimpleGraph.IsMinor H (rectGridGraph R R)) :
    SimpleGraph.IsOddMinor H (parityDoubledGrid R) := by
  rw [SimpleGraph.isMinor_iff] at h; rcases h with ⟨B, hB⟩
  let col : ((Fin R × Fin R) ⊕ ((Fin R × Fin (R - 1)) ⊕ (Fin (R - 1) × Fin R))) → Bool
    | .inl p => decide ((p.1.1 + p.2.1) % 2 = 0)
    | .inr (.inl e) => decide ((e.1.1 + e.2.1) % 2 = 1)
    | .inr (.inr e) => decide ((e.1.1 + e.2.1) % 2 = 1)
  let B' (u : W) : Set ((Fin R × Fin R) ⊕ ((Fin R × Fin (R - 1)) ⊕ (Fin (R - 1) × Fin R))) :=
    {x | match x with
      | .inl p => p ∈ B u
      | .inr (.inl e) => (e.1, ⟨e.2.1, by have := e.2.isLt; omega⟩) ∈ B u
      | .inr (.inr e) => (⟨e.1.1, by have := e.1.isLt; omega⟩, e.2) ∈ B u}
  rw [SimpleGraph.isOddMinor_iff]; refine ⟨B', col, ?_⟩; rw [SimpleGraph.isOddMinorModel_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u; rcases hB.nonempty u with ⟨p, hp⟩; exact ⟨.inl p, hp⟩
  · intro u; rcases hB.nonempty u with ⟨p₀, hp₀⟩
    have hreach : ∀ (p : Fin R × Fin R) (hp : p ∈ B u),
        (((parityDoubledGrid R).cutSubgraph col).induce (B' u)).Reachable
          ⟨.inl p₀, hp₀⟩ ⟨.inl p, hp⟩ := fun p hp ↦ by
      obtain ⟨w⟩ := (hB.connected u).preconnected ⟨p₀, hp₀⟩ ⟨p, hp⟩
      let f : (rectGridGraph R R).induce (B u) →g
          ((parityDoubledGrid R).cutSubgraph col).induce (B' u) :=
        { toFun := fun q ↦ ⟨.inl q.1, q.2⟩
          map_rel' := fun {q₁ q₂} hadj ↦ by
            rw [SimpleGraph.induce_adj, SimpleGraph.cutSubgraph_adj_iff,
              parityDoubledGrid_adj_inl_inl]
            refine ⟨hadj, fun heq ↦ ?_⟩
            apply rectGridParity_ne_of_adj hadj
            ext; simp only [val_rectGridParity, Function.Embedding.subtype_apply]
            dsimp only [col] at heq; rw [decide_eq_decide] at heq
            by_cases h1 : (q₁.1.1.1 + q₁.1.2.1) % 2 = 0
            · have h2 := heq.mp h1; omega
            · have h2 := mt heq.mpr h1; omega }
      exact ⟨w.map f⟩
    have hbase : ∀ z : B' u,
        (((parityDoubledGrid R).cutSubgraph col).induce (B' u)).Reachable ⟨.inl p₀, hp₀⟩ z := by
      rintro ⟨x, hx⟩; rcases x with p | e | e
      · exact hreach p hx
      · refine (hreach _ hx).trans (SimpleGraph.Adj.reachable ?_)
        rw [SimpleGraph.induce_adj, SimpleGraph.cutSubgraph_adj_iff,
          parityDoubledGrid_adj_inl_horiz]
        exact ⟨⟨rfl, Or.inl rfl⟩, by simp only [col, ne_eq, decide_eq_decide]; omega⟩
      · refine (hreach _ hx).trans (SimpleGraph.Adj.reachable ?_)
        rw [SimpleGraph.induce_adj, SimpleGraph.cutSubgraph_adj_iff, parityDoubledGrid_adj_inl_vert]
        exact ⟨⟨rfl, Or.inl rfl⟩, by simp only [col, ne_eq, decide_eq_decide]; omega⟩
    exact @SimpleGraph.Connected.mk _ _ (fun x y ↦ (hbase x).symm.trans (hbase y)) ⟨⟨.inl p₀, hp₀⟩⟩
  · intro u v hne; rw [Set.disjoint_left]; intro x hxu hxv
    have hd := Set.disjoint_left.mp (hB.disjoint hne); rcases x with p | e | e <;> exact hd hxu hxv
  · intro u v huv; rcases hB.exists_adj huv with ⟨p, hp, q, hq, hpq⟩
    rw [rectGridGraph_adj_iff] at hpq
    rcases hpq with ⟨hr, hstep | hstep⟩ | ⟨hc, hstep | hstep⟩
    · refine ⟨.inr (.inl (p.1, ⟨p.2.1, by have := q.2.isLt; omega⟩)), hp, .inl q, hq,
        (parityDoubledGrid_adj_inl_horiz.mpr ⟨hr.symm, Or.inr hstep.symm⟩).symm, ?_⟩
      dsimp only [col]; rw [decide_eq_decide]; have := congrArg Fin.val hr; omega
    · refine ⟨.inl p, hp, .inr (.inl (q.1, ⟨q.2.1, by have := p.2.isLt; omega⟩)), hq,
        parityDoubledGrid_adj_inl_horiz.mpr ⟨hr, Or.inr hstep.symm⟩, ?_⟩
      dsimp only [col]; rw [decide_eq_decide]; have := congrArg Fin.val hr; omega
    · refine ⟨.inr (.inr (⟨p.1.1, by have := q.1.isLt; omega⟩, p.2)), hp, .inl q, hq,
        (parityDoubledGrid_adj_inl_vert.mpr ⟨hc.symm, Or.inr hstep.symm⟩).symm, ?_⟩
      dsimp only [col]; rw [decide_eq_decide]; have := congrArg Fin.val hc; omega
    · refine ⟨.inl p, hp, .inr (.inr (⟨q.1.1, by have := p.1.isLt; omega⟩, q.2)), hq,
        parityDoubledGrid_adj_inl_vert.mpr ⟨hc, Or.inr hstep.symm⟩, ?_⟩
      dsimp only [col]; rw [decide_eq_decide]; have := congrArg Fin.val hc; omega

end ParityDoubledGrid

/-! ### 3. Embedding Parity-Doubled Grids into Universal Parity Grids -/

section UniversalEmbedding

private def upColor (K : ℕ) : ((Fin (2 * K) × Fin (2 * K + 1)) ⊕ Fin K) → Bool
  | .inl p =>
      if p.2.1 < K then decide ((p.1.1 + p.2.1) % 2 = 0)
      else decide ((p.1.1 + p.2.1) % 2 = 1)
  | .inr _ => decide ((K - 1) % 2 = 0)

private lemma up_cutSubgraph_adj_same_side {K : ℕ} {p q : Fin (2 * K) × Fin (2 * K + 1)}
    (hadj : (rectGridGraph (2 * K) (2 * K + 1)).Adj p q)
    (hside : (p.2.1 < K ∧ q.2.1 < K) ∨ (K ≤ p.2.1 ∧ K ≤ q.2.1)) :
    ((universalParityGrid K).cutSubgraph (upColor K)).Adj (.inl p) (.inl q) := by
  rw [SimpleGraph.cutSubgraph_adj_iff, universalParityGrid_adj_inl_inl]
  refine ⟨⟨hadj, fun ⟨_, _, _, h⟩ ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩, ?_⟩
  have hpar := rectGridParity_ne_of_adj hadj
  dsimp only [upColor]
  split_ifs <;> try omega
  · intro h; apply hpar; ext; simp only [val_rectGridParity]; rw [decide_eq_decide] at h
    by_cases h1 : (p.1.1 + p.2.1) % 2 = 0
    · have h2 := h.mp h1; omega
    · have h2 := mt h.mpr h1; omega
  · intro h; apply hpar; ext; simp only [val_rectGridParity]; rw [decide_eq_decide] at h
    by_cases h1 : (p.1.1 + p.2.1) % 2 = 1
    · have h2 := h.mp h1; omega
    · have h2 := mt h.mpr h1; omega

private def cShape (K cLo cHi seamCol spineCol rTopLo rTopHi rBotLo rBotHi : ℕ) :
    Set ((Fin (2 * K) × Fin (2 * K + 1)) ⊕ Fin K) :=
  {x | match x with
    | .inl p =>
        (p.2.1 = seamCol ∧ rTopLo ≤ p.1.1 ∧ p.1.1 ≤ rTopHi) ∨
        (p.1.1 = rTopLo ∧ cLo ≤ p.2.1 ∧ p.2.1 ≤ cHi) ∨
        (p.2.1 = spineCol ∧ rTopLo ≤ p.1.1 ∧ p.1.1 ≤ rBotHi) ∨
        (p.1.1 = rBotHi ∧ cLo ≤ p.2.1 ∧ p.2.1 ≤ cHi) ∨
        (p.2.1 = seamCol ∧ rBotLo ≤ p.1.1 ∧ p.1.1 ≤ rBotHi)
    | .inr _ => False}

private lemma reach_vert_fin {K : ℕ} {S : Set ((Fin (2 * K) × Fin (2 * K + 1)) ⊕ Fin K)}
    (c : Fin (2 * K + 1)) :
    ∀ (d : ℕ) (r₁ r₂ : Fin (2 * K)),
      r₁.1 + d = r₂.1 →
      (∀ r : Fin (2 * K), r₁.1 ≤ r.1 → r.1 ≤ r₂.1 → (.inl (r, c) : _) ∈ S) →
      ∀ (h₁ : (.inl (r₁, c) : _) ∈ S) (h₂ : (.inl (r₂, c) : _) ∈ S),
      (((universalParityGrid K).cutSubgraph (upColor K)).induce S).Reachable
        ⟨.inl (r₁, c), h₁⟩ ⟨.inl (r₂, c), h₂⟩
  | 0, r₁, r₂, hd, _, h₁, h₂ => by
      have : r₁ = r₂ := Fin.ext (by omega)
      subst this; exact SimpleGraph.Reachable.refl _
  | d + 1, r₁, r₂, hd, hwall, h₁, h₂ => by
      let rMid : Fin (2 * K) := ⟨r₁.1 + d, by have := r₂.isLt; omega⟩
      have hMid : (.inl (rMid, c) : _) ∈ S :=
        hwall rMid (by dsimp [rMid]; omega) (by dsimp [rMid]; omega)
      have ih := reach_vert_fin c d r₁ rMid (by dsimp [rMid])
        (fun r ha hb ↦ hwall r ha (by dsimp [rMid] at hb; omega)) h₁ hMid
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      rw [SimpleGraph.induce_adj]
      refine up_cutSubgraph_adj_same_side ?_ (by dsimp; omega)
      rw [rectGridGraph_adj_iff]
      exact Or.inr ⟨rfl, Or.inl (by dsimp [rMid]; omega)⟩

private lemma reach_horiz_fin {K : ℕ} {S : Set ((Fin (2 * K) × Fin (2 * K + 1)) ⊕ Fin K)}
    (r : Fin (2 * K)) :
    ∀ (d : ℕ) (c₁ c₂ : Fin (2 * K + 1)),
      c₁.1 + d = c₂.1 → (c₂.1 < K ∨ K ≤ c₁.1) →
      (∀ c : Fin (2 * K + 1), c₁.1 ≤ c.1 → c.1 ≤ c₂.1 → (.inl (r, c) : _) ∈ S) →
      ∀ (h₁ : (.inl (r, c₁) : _) ∈ S) (h₂ : (.inl (r, c₂) : _) ∈ S),
      (((universalParityGrid K).cutSubgraph (upColor K)).induce S).Reachable
        ⟨.inl (r, c₁), h₁⟩ ⟨.inl (r, c₂), h₂⟩
  | 0, c₁, c₂, hd, _, _, h₁, h₂ => by
      have : c₁ = c₂ := Fin.ext (by omega)
      subst this; exact SimpleGraph.Reachable.refl _
  | d + 1, c₁, c₂, hd, hside, hwall, h₁, h₂ => by
      let cMid : Fin (2 * K + 1) := ⟨c₁.1 + d, by have := c₂.isLt; omega⟩
      have hMid : (.inl (r, cMid) : _) ∈ S :=
        hwall cMid (by dsimp [cMid]; omega) (by dsimp [cMid]; omega)
      have ih := reach_horiz_fin r d c₁ cMid (by dsimp [cMid]) (by dsimp [cMid]; omega)
        (fun c ha hb ↦ hwall c ha (by dsimp [cMid] at hb; omega)) h₁ hMid
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      rw [SimpleGraph.induce_adj]
      refine up_cutSubgraph_adj_same_side ?_ (by dsimp [cMid]; omega)
      rw [rectGridGraph_adj_iff]
      exact Or.inl ⟨rfl, Or.inl (by dsimp [cMid]; omega)⟩

private lemma connected_cShape {K cLo cHi seamCol spineCol rTopLo rTopHi rBotLo rBotHi : ℕ}
    (hc : cLo ≤ cHi) (hse : cLo ≤ seamCol ∧ seamCol ≤ cHi)
    (hsp : cLo ≤ spineCol ∧ spineCol ≤ cHi)
    (h1 : rTopLo ≤ rTopHi) (h2 : rTopHi ≤ rBotHi) (h3 : rBotLo ≤ rBotHi)
    (h4 : rBotHi < 2 * K) (h5 : cHi < 2 * K + 1) (hside : cHi < K ∨ K ≤ cLo) :
    (((universalParityGrid K).cutSubgraph (upColor K)).induce
      (cShape K cLo cHi seamCol spineCol rTopLo rTopHi rBotLo rBotHi)).Connected := by
  set S := cShape K cLo cHi seamCol spineCol rTopLo rTopHi rBotLo rBotHi
  let rTL : Fin (2 * K) := ⟨rTopLo, by omega⟩; let rBH : Fin (2 * K) := ⟨rBotHi, h4⟩
  let cL : Fin (2 * K + 1) := ⟨cLo, by omega⟩
  let cSe : Fin (2 * K + 1) := ⟨seamCol, by omega⟩
  let cSp : Fin (2 * K + 1) := ⟨spineCol, by omega⟩
  have hTSp : (.inl (rTL, cSp) : _) ∈ S :=
    Or.inr (Or.inr (Or.inl ⟨rfl, le_rfl, by dsimp [rTL]; omega⟩))
  have hTSe : (.inl (rTL, cSe) : _) ∈ S := Or.inl ⟨rfl, le_rfl, h1⟩
  have hBSp : (.inl (rBH, cSp) : _) ∈ S :=
    Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp [rBH]; omega, le_rfl⟩))
  have hBSe : (.inl (rBH, cSe) : _) ∈ S := Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h3, le_rfl⟩)))
  have hTLcL : (.inl (rTL, cL) : _) ∈ S := Or.inr (Or.inl ⟨rfl, le_rfl, hc⟩)
  have hBHcL : (.inl (rBH, cL) : _) ∈ S := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, le_rfl, hc⟩)))
  have hTopArm : ∀ (c : Fin (2 * K + 1)) (_ : cLo ≤ c.1 ∧ c.1 ≤ cHi)
      (hmem : (.inl (rTL, c) : _) ∈ S),
      (((universalParityGrid K).cutSubgraph (upColor K)).induce S).Reachable
        ⟨.inl (rTL, cL), hTLcL⟩ ⟨.inl (rTL, c), hmem⟩ := fun c _ hmem ↦
    reach_horiz_fin rTL (c.1 - cLo) cL c (by dsimp [cL]; omega) (by dsimp [cL]; omega)
      (fun t ht1 ht2 ↦ Or.inr (Or.inl ⟨rfl, by dsimp [cL] at ht1 ⊢; omega, by dsimp; omega⟩))
      hTLcL hmem
  have hBotArm : ∀ (c : Fin (2 * K + 1)) (_ : cLo ≤ c.1 ∧ c.1 ≤ cHi)
      (hmem : (.inl (rBH, c) : _) ∈ S),
      (((universalParityGrid K).cutSubgraph (upColor K)).induce S).Reachable
        ⟨.inl (rBH, cL), hBHcL⟩ ⟨.inl (rBH, c), hmem⟩ := fun c _ hmem ↦
    reach_horiz_fin rBH (c.1 - cLo) cL c (by dsimp [cL]; omega) (by dsimp [cL]; omega)
      (fun t ht1 ht2 ↦ Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp [cL] at ht1 ⊢; omega,
        by dsimp; omega⟩)))) hBHcL hmem
  have hTSp_TSe := (hTopArm cSp hsp hTSp).symm.trans (hTopArm cSe hse hTSe)
  have hTSp_BSp := reach_vert_fin cSp (rBotHi - rTopLo) rTL rBH (by dsimp [rTL, rBH]; omega)
    (fun r ha hb ↦ Or.inr (Or.inr (Or.inl ⟨rfl, ha, hb⟩))) hTSp hBSp
  have hBSp_BSe := (hBotArm cSp hsp hBSp).symm.trans (hBotArm cSe hse hBSe)
  have hbase : ∀ z : S,
      (((universalParityGrid K).cutSubgraph (upColor K)).induce S).Reachable
        ⟨.inl (rTL, cSp), hTSp⟩ z := by
    rintro ⟨⟨r, c⟩ | i, hx⟩
    · have hx' := hx
      rcases hx with ⟨hce, hr1, hr2⟩ | ⟨hre, hc1, hc2⟩ | ⟨hce, hr1, hr2⟩ | ⟨hre, hc1, hc2⟩ |
          ⟨hce, hr1, hr2⟩
      · have hceq : c = cSe := Fin.ext hce; subst hceq
        exact hTSp_TSe.trans (reach_vert_fin cSe (r.1 - rTopLo) rTL r
          (by dsimp [rTL] at hr1 ⊢; omega)
          (fun t ha hb ↦ Or.inl ⟨rfl, by dsimp [rTL] at ha ⊢; omega, by dsimp at hr2 ⊢; omega⟩)
          hTSe hx')
      · have hreq : r = rTL := Fin.ext hre; subst hreq
        exact (hTopArm cSp hsp hTSp).symm.trans (hTopArm c ⟨hc1, hc2⟩ hx')
      · have hceq : c = cSp := Fin.ext hce; subst hceq
        exact reach_vert_fin cSp (r.1 - rTopLo) rTL r (by dsimp [rTL] at hr1 ⊢; omega)
          (fun t ha hb ↦ Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp [rTL] at ha ⊢; omega,
            by dsimp at hr2 ⊢; omega⟩))) hTSp hx'
      · have hreq : r = rBH := Fin.ext hre; subst hreq
        exact hTSp_BSp.trans ((hBotArm cSp hsp hBSp).symm.trans (hBotArm c ⟨hc1, hc2⟩ hx'))
      · have hceq : c = cSe := Fin.ext hce; subst hceq
        have hstep := reach_vert_fin cSe (rBotHi - r.1) r rBH (by dsimp [rBH] at hr2 ⊢; omega)
          (fun t ha hb ↦ Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by dsimp at hr1 ⊢; omega,
            by dsimp [rBH] at hb ⊢; omega⟩)))) hx' hBSe
        exact (hTSp_BSp.trans hBSp_BSe).trans hstep.symm
    · exact hx.elim
  exact @SimpleGraph.Connected.mk _ _ (fun x y ↦ (hbase x).symm.trans (hbase y))
    ⟨⟨.inl (rTL, cSp), hTSp⟩⟩

private def bandBridge (R d s : ℕ) : ℕ := 2 * R * d + if d % 2 = 0 then s else 2 * R - 1 - s

private def edgeBridge (R : ℕ) :
    ((Fin R × Fin (R - 1)) ⊕ (Fin (R - 1) × Fin R)) → Fin (4 * R * R + 1)
  | .inl e => ⟨bandBridge R (e.1.1 + e.2.1) (2 * e.1.1), by
      have h1 := e.1.isLt; have h2 := e.2.isLt
      have hsum : e.1.1 + e.2.1 + 3 ≤ 2 * R := by omega
      have hsub : 2 * R - 1 - 2 * e.1.1 < 2 * R := by omega
      unfold bandBridge; split_ifs <;> nlinarith⟩
  | .inr e => ⟨bandBridge R (e.1.1 + e.2.1) (2 * e.1.1 + 1), by
      have h1 := e.1.isLt; have h2 := e.2.isLt
      have hsum : e.1.1 + e.2.1 + 3 ≤ 2 * R := by omega
      have hsub : 2 * R - 1 - (2 * e.1.1 + 1) < 2 * R := by omega
      unfold bandBridge; split_ifs <;> nlinarith⟩

private lemma edgeBridge_injective (R : ℕ) : Function.Injective (edgeBridge R) := by
  have hbb : ∀ {d₁ d₂ s₁ s₂ : ℕ}, s₁ < 2 * R → s₂ < 2 * R →
      bandBridge R d₁ s₁ = bandBridge R d₂ s₂ → d₁ = d₂ ∧ s₁ = s₂ := by
    intro d₁ d₂ s₁ s₂ hs1 hs2 heq; unfold bandBridge at heq
    set r₁ := if d₁ % 2 = 0 then s₁ else 2 * R - 1 - s₁
    set r₂ := if d₂ % 2 = 0 then s₂ else 2 * R - 1 - s₂
    have hr1 : r₁ < 2 * R := by dsimp [r₁]; split_ifs <;> omega
    have hr2 : r₂ < 2 * R := by dsimp [r₂]; split_ifs <;> omega
    have hRpos : 0 < 2 * R := by omega
    have hd : d₁ = d₂ := by
      have hdiv := congrArg (· / (2 * R)) heq
      rw [Nat.mul_add_div hRpos, Nat.mul_add_div hRpos,
        Nat.div_eq_of_lt hr1, Nat.div_eq_of_lt hr2] at hdiv; omega
    subst hd; have hrem : r₁ = r₂ := by omega
    dsimp [r₁, r₂] at hrem; split_ifs at hrem <;> omega
  intro e₁ e₂ heq; have hval := congrArg Fin.val heq
  rcases e₁ with ⟨r₁, c₁⟩ | ⟨r₁, c₁⟩ <;> rcases e₂ with ⟨r₂, c₂⟩ | ⟨r₂, c₂⟩
  · have h1 := r₁.isLt; have h2 := r₂.isLt
    obtain ⟨hd, hs⟩ := hbb (by omega) (by omega) hval
    exact congrArg Sum.inl (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · have h1 := r₁.isLt; have h2 := r₂.isLt
    obtain ⟨_, hs⟩ := hbb (by omega) (by omega) hval; omega
  · have h1 := r₁.isLt; have h2 := r₂.isLt
    obtain ⟨_, hs⟩ := hbb (by omega) (by omega) hval; omega
  · have h1 := r₁.isLt; have h2 := r₂.isLt
    obtain ⟨hd, hs⟩ := hbb (by omega) (by omega) hval
    exact congrArg Sum.inr (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

private def gridBranch (R : ℕ) (u : Fin R × Fin R) :
    Set ((Fin (2 * (4 * R * R + 1)) × Fin (2 * (4 * R * R + 1) + 1)) ⊕ Fin (4 * R * R + 1)) :=
  if (u.1.1 + u.2.1) % 2 = 0 then
    if u.1.1 + u.2.1 = 0 then
      cShape (4 * R * R + 1) (4 * R * R) (4 * R * R) (4 * R * R) (4 * R * R) 0 1 2 3
    else
      cShape (4 * R * R + 1) (4 * R * R - u.1.1) (4 * R * R) (4 * R * R) (4 * R * R - u.1.1)
        (2 * (2 * R * (u.1.1 + u.2.1) - 1 - 2 * u.1.1))
        (2 * (if u.1.1 = 0 then 2 * R * (u.1.1 + u.2.1) - 1
              else 2 * R * (u.1.1 + u.2.1) - 2 * u.1.1) + 1)
        (2 * (2 * R * (u.1.1 + u.2.1) + 2 * u.1.1))
        (2 * (2 * R * (u.1.1 + u.2.1) + 2 * u.1.1 + 1) + 1)
  else
    cShape (4 * R * R + 1) (4 * R * R + 1) (4 * R * R + 1 + (R - 1 - u.1.1))
      (4 * R * R + 1) (4 * R * R + 1 + (R - 1 - u.1.1))
      (2 * (if u.1.1 = 0 then 2 * R * (u.1.1 + u.2.1) - 2 * R
            else 2 * R * (u.1.1 + u.2.1) - 2 * R + 2 * u.1.1 - 1))
      (2 * (2 * R * (u.1.1 + u.2.1) - 2 * R + 2 * u.1.1) + 1)
      (2 * (2 * R * (u.1.1 + u.2.1) + 2 * (R - 1 - u.1.1)))
      (2 * (2 * R * (u.1.1 + u.2.1) + 2 * (R - 1 - u.1.1) + 1) + 1)

private lemma mem_cShape_bounds {K cLo cHi seamCol spineCol rTopLo rTopHi rBotLo rBotHi : ℕ}
    {p : Fin (2 * K) × Fin (2 * K + 1)}
    (hse : cLo ≤ seamCol ∧ seamCol ≤ cHi) (hsp : cLo ≤ spineCol ∧ spineCol ≤ cHi)
    (h1 : rTopLo ≤ rTopHi) (h2 : rTopHi ≤ rBotHi) (h4 : rTopLo ≤ rBotLo)
    (hp : (.inl p : (Fin (2 * K) × Fin (2 * K + 1)) ⊕ Fin K) ∈
      cShape K cLo cHi seamCol spineCol rTopLo rTopHi rBotLo rBotHi) :
    rTopLo ≤ p.1.1 ∧ p.1.1 ≤ rBotHi ∧ cLo ≤ p.2.1 ∧ p.2.1 ≤ cHi := by
  rcases hp with ⟨hc, hr1, hr2⟩ | ⟨hr, hc1, hc2⟩ | ⟨hc, hr1, hr2⟩ | ⟨hr, hc1, hc2⟩ |
      ⟨hc, hr1, hr2⟩ <;> omega

private lemma gridBranch_side_and_band {R : ℕ} (u : Fin R × Fin R)
    {p : Fin (2 * (4 * R * R + 1)) × Fin (2 * (4 * R * R + 1) + 1)}
    (hp : (.inl p : _) ∈ gridBranch R u) :
    if (u.1.1 + u.2.1) % 2 = 0 then
      p.2.1 < 4 * R * R + 1 ∧
      (if u.1.1 + u.2.1 = 0 then p.1.1 < 2 * (2 * R)
       else 2 * (2 * R * (u.1.1 + u.2.1 - 1)) ≤ p.1.1 ∧
            p.1.1 < 2 * (2 * R * (u.1.1 + u.2.1 + 1)))
    else
      4 * R * R + 1 ≤ p.2.1 ∧
      2 * (2 * R * (u.1.1 + u.2.1 - 1)) ≤ p.1.1 ∧
      p.1.1 < 2 * (2 * R * (u.1.1 + u.2.1 + 1)) := by
  have hr := u.1.isLt; have hc := u.2.isLt; have hR1 : 1 ≤ R := by omega
  dsimp only [gridBranch] at hp
  by_cases hpar : (u.1.1 + u.2.1) % 2 = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpar h)] at hp ⊢
    by_cases hd0 : u.1.1 + u.2.1 = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd0 h)] at hp ⊢
      have hb := mem_cShape_bounds ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
        (by omega) (by omega) (by omega) hp
      exact ⟨by omega, by omega⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd0)] at hp ⊢
      have hd2 : 2 ≤ u.1.1 + u.2.1 := by omega
      have hB0 : 4 * R ≤ 2 * R * (u.1.1 + u.2.1) := by nlinarith
      have hb := mem_cShape_bounds ⟨by omega, le_rfl⟩ ⟨le_rfl, by omega⟩
        (by split_ifs <;> omega) (by split_ifs <;> omega) (by omega) hp
      have hdm : 2 * R * (u.1.1 + u.2.1 - 1) + 2 * R = 2 * R * (u.1.1 + u.2.1) := by
        have : u.1.1 + u.2.1 - 1 + 1 = u.1.1 + u.2.1 := by omega
        nlinarith
      have hdp : 2 * R * (u.1.1 + u.2.1 + 1) = 2 * R * (u.1.1 + u.2.1) + 2 * R := by ring
      exact ⟨by omega, by omega, by omega⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpar)] at hp ⊢
    have hd1 : 1 ≤ u.1.1 + u.2.1 := by omega
    have hB1 : 2 * R ≤ 2 * R * (u.1.1 + u.2.1) := by nlinarith
    have hb := mem_cShape_bounds ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩
      (by split_ifs <;> omega) (by omega) (by split_ifs <;> omega) hp
    have hdm : 2 * R * (u.1.1 + u.2.1 - 1) + 2 * R = 2 * R * (u.1.1 + u.2.1) := by
      have : u.1.1 + u.2.1 - 1 + 1 = u.1.1 + u.2.1 := by omega
      nlinarith
    have hdp : 2 * R * (u.1.1 + u.2.1 + 1) = 2 * R * (u.1.1 + u.2.1) + 2 * R := by ring
    exact ⟨by omega, by split_ifs at hb <;> omega, by omega⟩

private lemma gridBranch_disjoint_same_even {R : ℕ} {a b : Fin R × Fin R}
    {p : Fin (2 * (4 * R * R + 1)) × Fin (2 * (4 * R * R + 1) + 1)}
    (hab : a.1.1 + a.2.1 = b.1.1 + b.2.1) (hpa : (a.1.1 + a.2.1) % 2 = 0) (hlt : a.1.1 < b.1.1)
    (hpa' : (.inl p : _) ∈ gridBranch R a) (hpb' : (.inl p : _) ∈ gridBranch R b) : False := by
  have hra := a.1.isLt; have hca := a.2.isLt; have hrb := b.1.isLt; have hcb := b.2.isLt
  have hd2 : 2 ≤ a.1.1 + a.2.1 := by omega
  have hB0 : 4 * R ≤ 2 * R * (a.1.1 + a.2.1) := by nlinarith
  have hK : R ≤ 4 * R * R + 1 := by nlinarith
  have hpa0 : ¬ a.1.1 + a.2.1 = 0 := by omega
  have hpb0 : ¬ b.1.1 + b.2.1 = 0 := by omega
  have hpb_par : (b.1.1 + b.2.1) % 2 = 0 := by omega
  dsimp only [gridBranch] at hpa' hpb'
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpa h), ite_eq_right_iff.mpr (fun h ↦ absurd h hpa0)]
    at hpa'
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpb_par h), ite_eq_right_iff.mpr (fun h ↦ absurd h hpb0)]
    at hpb'
  rw [← hab] at hpb'
  have hba := mem_cShape_bounds ⟨by omega, le_rfl⟩ ⟨le_rfl, by omega⟩
    (by split_ifs <;> omega) (by split_ifs <;> omega) (by omega) hpa'
  rcases hpb' with ⟨hc, hr1, hr2⟩ | ⟨hr, hc1, hc2⟩ | ⟨hc, hr1, hr2⟩ | ⟨hr, hc1, hc2⟩ |
      ⟨hc, hr1, hr2⟩
  · split_ifs at hr2 <;> omega
  all_goals omega

private lemma gridBranch_disjoint_same_odd {R : ℕ} {a b : Fin R × Fin R}
    {p : Fin (2 * (4 * R * R + 1)) × Fin (2 * (4 * R * R + 1) + 1)}
    (hab : a.1.1 + a.2.1 = b.1.1 + b.2.1) (hpa : (a.1.1 + a.2.1) % 2 ≠ 0) (hlt : b.1.1 < a.1.1)
    (hpa' : (.inl p : _) ∈ gridBranch R a) (hpb' : (.inl p : _) ∈ gridBranch R b) : False := by
  have hra := a.1.isLt; have hca := a.2.isLt; have hrb := b.1.isLt; have hcb := b.2.isLt
  have hB1 : 2 * R ≤ 2 * R * (a.1.1 + a.2.1) := by nlinarith
  have hpb_par : (b.1.1 + b.2.1) % 2 ≠ 0 := by omega
  dsimp only [gridBranch] at hpa' hpb'
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpa)] at hpa'
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpb_par)] at hpb'
  rw [← hab] at hpb'
  have hba := mem_cShape_bounds ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩
    (by split_ifs <;> omega) (by omega) (by split_ifs <;> omega) hpa'
  rcases hpb' with ⟨hc, hr1, hr2⟩ | ⟨hr, hc1, hc2⟩ | ⟨hc, hr1, hr2⟩ | ⟨hr, hc1, hc2⟩ |
      ⟨hc, hr1, hr2⟩
  · split_ifs at hba <;> omega
  · split_ifs at hba hr <;> omega
  all_goals omega

private lemma gridBranch_disjoint {R : ℕ} {u v : Fin R × Fin R} (hne : u ≠ v) :
    Disjoint (gridBranch R u) (gridBranch R v) := by
  rw [Set.disjoint_left]; rintro (p | i) hxu hxv
  · have hbu := gridBranch_side_and_band u hxu; have hbv := gridBranch_side_and_band v hxv
    by_cases hpu : (u.1.1 + u.2.1) % 2 = 0 <;> by_cases hpv : (v.1.1 + v.2.1) % 2 = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpu h)] at hbu
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpv h)] at hbv
      by_cases hd : u.1.1 + u.2.1 = v.1.1 + v.2.1
      · have hne1 : u.1.1 ≠ v.1.1 := fun h ↦ hne (Prod.ext (Fin.ext h) (Fin.ext (by omega)))
        rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · exact gridBranch_disjoint_same_even hd hpu hlt hxu hxv
        · exact gridBranch_disjoint_same_even hd.symm hpv hgt hxv hxu
      · wlog hlt : u.1.1 + u.2.1 < v.1.1 + v.2.1 generalizing u v
        · exact this hne.symm hxv hxu hbv hbu hpv hpu (Ne.symm hd) (by omega)
        have hv0 : v.1.1 + v.2.1 ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv0)] at hbv
        by_cases hu0 : u.1.1 + u.2.1 = 0
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu0 h)] at hbu
          have : 1 ≤ v.1.1 + v.2.1 - 1 := by omega
          nlinarith
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu0)] at hbu
          have : u.1.1 + u.2.1 + 1 ≤ v.1.1 + v.2.1 - 1 := by omega
          nlinarith
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpu h)] at hbu
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpv)] at hbv; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpu)] at hbu
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpv h)] at hbv; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpu)] at hbu
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpv)] at hbv
      by_cases hd : u.1.1 + u.2.1 = v.1.1 + v.2.1
      · have hne1 : u.1.1 ≠ v.1.1 := fun h ↦ hne (Prod.ext (Fin.ext h) (Fin.ext (by omega)))
        rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · exact gridBranch_disjoint_same_odd hd.symm hpv hlt hxv hxu
        · exact gridBranch_disjoint_same_odd hd hpu hgt hxu hxv
      · wlog hlt : u.1.1 + u.2.1 < v.1.1 + v.2.1 generalizing u v
        · exact this hne.symm hxv hxu hbv hbu hpv hpu (Ne.symm hd) (by omega)
        have : u.1.1 + u.2.1 + 1 ≤ v.1.1 + v.2.1 - 1 := by omega
        nlinarith
  · dsimp only [gridBranch] at hxu; split_ifs at hxu <;> exact hxu

private lemma gridBranch_connected {R : ℕ} (u : Fin R × Fin R) :
    (((universalParityGrid (4 * R * R + 1)).cutSubgraph (upColor (4 * R * R + 1))).induce
      (gridBranch R u)).Connected := by
  have hr := u.1.isLt; have hc := u.2.isLt; have hR1 : 1 ≤ R := by omega
  have hK : R ≤ 4 * R * R + 1 := by nlinarith
  dsimp only [gridBranch]
  by_cases hpar : (u.1.1 + u.2.1) % 2 = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpar h)]
    by_cases hd0 : u.1.1 + u.2.1 = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd0 h)]
      exact connected_cShape le_rfl ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
        (by omega) (by omega) (by omega) (by nlinarith) (by omega) (Or.inl (by omega))
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd0)]
      have hd2 : 2 ≤ u.1.1 + u.2.1 := by omega
      have hB0 : 4 * R ≤ 2 * R * (u.1.1 + u.2.1) := by nlinarith
      have hmax : 2 * R * (u.1.1 + u.2.1) + 2 * u.1.1 + 1 < 4 * R * R + 1 := by nlinarith
      exact connected_cShape (by omega) ⟨by omega, le_rfl⟩ ⟨le_rfl, by omega⟩
        (by split_ifs <;> omega) (by split_ifs <;> omega) (by omega)
        (by omega) (by omega) (Or.inl (by omega))
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpar)]
    have hd1 : 1 ≤ u.1.1 + u.2.1 := by omega
    have hd_ub : u.1.1 + u.2.1 + 3 ≤ 2 * R := by omega
    have hB1 : 2 * R ≤ 2 * R * (u.1.1 + u.2.1) := by nlinarith
    have hmax : 2 * R * (u.1.1 + u.2.1) + 2 * (R - 1 - u.1.1) + 1 < 4 * R * R + 1 := by
      have : R - 1 - u.1.1 < R := by omega
      nlinarith
    exact connected_cShape (by omega) ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩
      (by split_ifs <;> omega) (by omega) (by omega)
      (by omega) (by omega) (Or.inr (by omega))

private lemma mem_gridBranch_seam_of_band {R : ℕ} (u : Fin R × Fin R) (d s : ℕ)
    (hslot : (d = u.1.1 + u.2.1 ∧ (s = 2 * u.1.1 ∨ s = 2 * u.1.1 + 1)) ∨
      (d + 1 = u.1.1 + u.2.1 ∧
        ((u.1.1 = 0 ∧ s = 0) ∨ (1 ≤ u.1.1 ∧ (s = 2 * u.1.1 - 1 ∨ s = 2 * u.1.1)))))
    (i : Fin (4 * R * R + 1)) (hi : i.1 = bandBridge R d s) (t : ℕ) (ht : t ≤ 1) :
    (.inl (⟨2 * i.1 + t, by have := i.isLt; omega⟩,
      if (u.1.1 + u.2.1) % 2 = 0 then ⟨4 * R * R, by omega⟩
      else ⟨4 * R * R + 1, by omega⟩) : _) ∈ gridBranch R u := by
  have hr := u.1.isLt; have hc := u.2.isLt; have hR1 : 1 ≤ R := by omega
  dsimp only [gridBranch]
  by_cases hpar : (u.1.1 + u.2.1) % 2 = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpar h), ite_eq_left_iff.mpr (fun h ↦ absurd hpar h)]
    rcases hslot with ⟨hd, hs⟩ | ⟨hd, hs⟩
    · by_cases hd0 : u.1.1 + u.2.1 = 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd0 h)]
        have hu0 : u.1.1 = 0 := by omega
        have hu2 : u.2.1 = 0 := by omega
        have hi' : i.1 = 0 ∨ i.1 = 1 := by
          rw [hi]; unfold bandBridge; simp [hd, hu0, hu2] at hs ⊢; omega
        rcases hi' with h0 | h1
        · exact Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩)))
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd0)]
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ?_, ?_⟩))) <;>
          (dsimp only; rw [hi]; unfold bandBridge;
           rw [hd, ite_eq_left_iff.mpr (fun h ↦ absurd hpar h)]; omega)
    · have hd0 : u.1.1 + u.2.1 ≠ 0 := by omega
      have hdm : 2 * R * d + 2 * R = 2 * R * (u.1.1 + u.2.1) := by
        have : d + 1 = u.1.1 + u.2.1 := hd; nlinarith
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd0)]
      refine Or.inl ⟨rfl, ?_, ?_⟩
      · dsimp only; rw [hi]; unfold bandBridge; rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
        rcases hs with ⟨h0, hs0⟩ | ⟨h1, hs1 | hs2⟩ <;> omega
      · dsimp only; rw [hi]; unfold bandBridge; rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
        rcases hs with ⟨h0, hs0⟩ | ⟨h1, hs1 | hs2⟩ <;> split_ifs <;> omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpar), ite_eq_right_iff.mpr (fun h ↦ absurd h hpar)]
    rcases hslot with ⟨hd, hs⟩ | ⟨hd, hs⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ?_, ?_⟩))) <;>
        (dsimp only; rw [hi]; unfold bandBridge;
         rw [hd, ite_eq_right_iff.mpr (fun h ↦ absurd h hpar)]; omega)
    · have hdm : 2 * R * d + 2 * R = 2 * R * (u.1.1 + u.2.1) := by
        have : d + 1 = u.1.1 + u.2.1 := hd; nlinarith
      have hdm2 : 2 * R * (u.1.1 + u.2.1) - 2 * R = 2 * R * d := by omega
      have hde : d % 2 = 0 := by omega
      refine Or.inl ⟨rfl, ?_, ?_⟩
      · dsimp only; rw [hi]; unfold bandBridge; simp only [hde, ↓reduceIte]
        rcases hs with ⟨h0, hs0⟩ | ⟨h1, hs1 | hs2⟩ <;> split_ifs <;> omega
      · dsimp only; rw [hi]; unfold bandBridge; simp only [hde, ↓reduceIte]
        rcases hs with ⟨h0, hs0⟩ | ⟨h1, hs1 | hs2⟩ <;> omega

private lemma up_seam_odd_adj_mono {K : ℕ} (hK : 1 ≤ K) (i : Fin K) :
    (universalParityGrid K).Adj
      (.inl (⟨2 * i.1 + 1, by have := i.isLt; omega⟩, ⟨K - 1, by omega⟩))
      (.inl (⟨2 * i.1 + 1, by have := i.isLt; omega⟩, ⟨K, by omega⟩)) ∧
    upColor K (.inl (⟨2 * i.1 + 1, by have := i.isLt; omega⟩, ⟨K - 1, by omega⟩)) =
      upColor K (.inl (⟨2 * i.1 + 1, by have := i.isLt; omega⟩, ⟨K, by omega⟩)) := by
  refine ⟨?_, ?_⟩
  · rw [universalParityGrid_adj_inl_inl, rectGridGraph_adj_iff]
    refine ⟨Or.inl ⟨rfl, Or.inl (by dsimp; omega)⟩, fun ⟨_, j, hj, _⟩ ↦ ?_⟩
    change 2 * i.1 + 1 = 2 * j.1 at hj; omega
  · dsimp only [upColor]
    rw [ite_eq_left_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
      decide_eq_decide]; omega

private lemma up_bridge_adj_mono {K : ℕ} (hK : 1 ≤ K) (i : Fin K) :
    ((universalParityGrid K).Adj
      (.inl (⟨2 * i.1, by have := i.isLt; omega⟩, ⟨K - 1, by omega⟩)) (.inr i) ∧
     upColor K (.inl (⟨2 * i.1, by have := i.isLt; omega⟩, ⟨K - 1, by omega⟩)) =
       upColor K (.inr i)) ∧
    ((universalParityGrid K).Adj
      (.inl (⟨2 * i.1, by have := i.isLt; omega⟩, ⟨K, by omega⟩)) (.inr i) ∧
     upColor K (.inl (⟨2 * i.1, by have := i.isLt; omega⟩, ⟨K, by omega⟩)) =
       upColor K (.inr i)) := by
  refine ⟨⟨by simp, ?_⟩, ⟨by simp, ?_⟩⟩
  · dsimp only [upColor]; rw [ite_eq_left_iff.mpr (fun h ↦ by omega), decide_eq_decide]; omega
  · dsimp only [upColor]; rw [ite_eq_right_iff.mpr (fun h ↦ by omega), decide_eq_decide]; omega

/-- Every parity-doubled rectangular grid `Combinatorics.Grid.parityDoubledGrid` $R$ embeds as an
odd minor of `Combinatorics.Grid.universalParityGrid` $(4R^2 + 1)$. -/
theorem isOddMinor_parityDoubledGrid_universalParityGrid (R : ℕ) :
    SimpleGraph.IsOddMinor (parityDoubledGrid R) (universalParityGrid (4 * R * R + 1)) := by
  let K := 4 * R * R + 1
  have hK : 1 ≤ K := by omega
  let B : ((Fin R × Fin R) ⊕ ((Fin R × Fin (R - 1)) ⊕ (Fin (R - 1) × Fin R))) →
      Set ((Fin (2 * K) × Fin (2 * K + 1)) ⊕ Fin K)
    | .inl u => gridBranch R u
    | .inr e => {.inr (edgeBridge R e)}
  rw [SimpleGraph.isOddMinor_iff]
  refine ⟨B, upColor K, ?_⟩
  rw [SimpleGraph.isOddMinorModel_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (u | e)
    · exact (gridBranch_connected u).nonempty.elim fun x ↦ ⟨x.1, x.2⟩
    · exact ⟨.inr (edgeBridge R e), rfl⟩
  · rintro (u | e)
    · exact gridBranch_connected u
    · exact @SimpleGraph.Connected.mk _ _ (fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
        rw [Set.mem_singleton_iff] at hx hy; subst hx; subst hy; exact SimpleGraph.Reachable.refl _)
        ⟨⟨.inr (edgeBridge R e), rfl⟩⟩
  · intro x y hxy
    rcases x with u | e <;> rcases y with v | f
    · exact gridBranch_disjoint (fun h ↦ hxy (congrArg Sum.inl h))
    · rw [Set.disjoint_singleton_right]; dsimp only [B, gridBranch]; split_ifs <;> exact id
    · rw [Set.disjoint_singleton_left]; dsimp only [B, gridBranch]; split_ifs <;> exact id
    · rw [Set.disjoint_singleton]
      exact fun h ↦ hxy (congrArg Sum.inr (edgeBridge_injective R (Sum.inr.inj h)))
  · intro x y hxy
    have hgrid_edge : ∀ (u v : Fin R × Fin R) (d s : ℕ) (i : Fin K), i.1 = bandBridge R d s →
        (d = u.1.1 + u.2.1 ∧ (s = 2 * u.1.1 ∨ s = 2 * u.1.1 + 1)) →
        (d + 1 = v.1.1 + v.2.1 ∧
          ((v.1.1 = 0 ∧ s = 0) ∨ (1 ≤ v.1.1 ∧ (s = 2 * v.1.1 - 1 ∨ s = 2 * v.1.1)))) →
        ∃ a ∈ gridBranch R u, ∃ b ∈ gridBranch R v,
          (universalParityGrid K).Adj a b ∧ upColor K a = upColor K b := by
      intro u v d s i hi hu hv
      have hmu := mem_gridBranch_seam_of_band u d s (Or.inl hu) i hi 1 le_rfl
      have hmv := mem_gridBranch_seam_of_band v d s (Or.inr hv) i hi 1 le_rfl
      have hseam := up_seam_odd_adj_mono hK i
      by_cases hpar : (u.1.1 + u.2.1) % 2 = 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpar h)] at hmu
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega)] at hmv
        exact ⟨_, hmu, _, hmv, hseam.1, hseam.2⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpar)] at hmu
        rw [ite_eq_left_iff.mpr (fun h ↦ by omega)] at hmv
        exact ⟨_, hmu, _, hmv, hseam.1.symm, hseam.2.symm⟩
    have hmid_edge : ∀ (u : Fin R × Fin R) (e : (Fin R × Fin (R - 1)) ⊕ (Fin (R - 1) × Fin R))
        (d s : ℕ), (edgeBridge R e).1 = bandBridge R d s →
        ((d = u.1.1 + u.2.1 ∧ (s = 2 * u.1.1 ∨ s = 2 * u.1.1 + 1)) ∨
          (d + 1 = u.1.1 + u.2.1 ∧
            ((u.1.1 = 0 ∧ s = 0) ∨ (1 ≤ u.1.1 ∧ (s = 2 * u.1.1 - 1 ∨ s = 2 * u.1.1))))) →
        ∃ a ∈ gridBranch R u, ∃ b ∈ ({.inr (edgeBridge R e)} : Set _),
          (universalParityGrid K).Adj a b ∧ upColor K a = upColor K b := by
      intro u e d s hi hslot
      have hmu := mem_gridBranch_seam_of_band u d s hslot (edgeBridge R e) hi 0 (by omega)
      have hbr := up_bridge_adj_mono hK (edgeBridge R e)
      by_cases hpar : (u.1.1 + u.2.1) % 2 = 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpar h)] at hmu
        exact ⟨_, hmu, .inr (edgeBridge R e), rfl, hbr.1.1, hbr.1.2⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpar)] at hmu
        exact ⟨_, hmu, .inr (edgeBridge R e), rfl, hbr.2.1, hbr.2.2⟩
    have hslot_hi : ∀ (a b : ℕ), a = b →
        ((b = 0 ∧ 2 * a = 0) ∨ (1 ≤ b ∧ (2 * a = 2 * b - 1 ∨ 2 * a = 2 * b))) := fun a b hab ↦ by
      by_cases h0 : b = 0
      · exact Or.inl ⟨h0, by omega⟩
      · exact Or.inr ⟨by omega, Or.inr (by omega)⟩
    have hmid_all : ∀ (u : Fin R × Fin R) (f : (Fin R × Fin (R - 1)) ⊕ (Fin (R - 1) × Fin R)),
        (parityDoubledGrid R).Adj (.inl u) (.inr f) →
        ∃ a ∈ gridBranch R u, ∃ b ∈ ({.inr (edgeBridge R f)} : Set _),
          (universalParityGrid K).Adj a b ∧ upColor K a = upColor K b := by
      intro u f huf
      rcases f with f | f
      · rw [parityDoubledGrid_adj_inl_horiz] at huf
        rcases huf with ⟨hr, hc | hc⟩ <;> have hr' := congrArg Fin.val hr
        · exact hmid_edge u (.inl f) (f.1.1 + f.2.1) (2 * f.1.1) rfl
            (Or.inl ⟨by omega, Or.inl (by omega)⟩)
        · exact hmid_edge u (.inl f) (f.1.1 + f.2.1) (2 * f.1.1) rfl
            (Or.inr ⟨by omega, hslot_hi f.1.1 u.1.1 hr'.symm⟩)
      · rw [parityDoubledGrid_adj_inl_vert] at huf
        rcases huf with ⟨hc, hr | hr⟩ <;> have hc' := congrArg Fin.val hc
        · exact hmid_edge u (.inr f) (f.1.1 + f.2.1) (2 * f.1.1 + 1) rfl
            (Or.inl ⟨by omega, Or.inr (by omega)⟩)
        · exact hmid_edge u (.inr f) (f.1.1 + f.2.1) (2 * f.1.1 + 1) rfl
            (Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩)
    rcases x with u | e <;> rcases y with v | f
    · rw [parityDoubledGrid_adj_inl_inl, rectGridGraph_adj_iff] at hxy
      wlog hlt : u.1.1 + u.2.1 < v.1.1 + v.2.1 generalizing u v
      · have hsym : (u.1 = v.1 ∧ (u.2.1 + 1 = v.2.1 ∨ v.2.1 + 1 = u.2.1)) ∨
            (u.2 = v.2 ∧ (u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1)) := hxy
        have hlt' : v.1.1 + v.2.1 < u.1.1 + u.2.1 := by
          rcases hsym with ⟨hr, h | h⟩ | ⟨hc, h | h⟩ <;>
            [have := congrArg Fin.val hr; have := congrArg Fin.val hr;
             have := congrArg Fin.val hc; have := congrArg Fin.val hc] <;> omega
        obtain ⟨b, hb, a, ha, hadj, hcol⟩ := this v u (rectGridGraph_adj_iff.mp
          (rectGridGraph_adj_iff.mpr hxy).symm) hlt'
        exact ⟨a, ha, b, hb, hadj.symm, hcol.symm⟩
      rcases hxy with ⟨hr, hstep | hstep⟩ | ⟨hc, hstep | hstep⟩
      · have hr' := congrArg Fin.val hr
        let e : Fin R × Fin (R - 1) := (u.1, ⟨u.2.1, by have := v.2.isLt; omega⟩)
        exact hgrid_edge u v (u.1.1 + u.2.1) (2 * u.1.1) (edgeBridge R (.inl e)) rfl
          ⟨rfl, Or.inl rfl⟩ ⟨by omega, hslot_hi u.1.1 v.1.1 hr'⟩
      · have := congrArg Fin.val hr; omega
      · have hc' := congrArg Fin.val hc
        let e : Fin (R - 1) × Fin R := (⟨u.1.1, by have := v.1.isLt; omega⟩, u.2)
        exact hgrid_edge u v (u.1.1 + u.2.1) (2 * u.1.1 + 1) (edgeBridge R (.inr e)) rfl
          ⟨rfl, Or.inr rfl⟩ ⟨by omega, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩
      · have := congrArg Fin.val hc; omega
    · exact hmid_all u f hxy
    · obtain ⟨b, hb, a, ha, hadj, hcol⟩ := hmid_all v e hxy.symm
      exact ⟨a, ha, b, hb, hadj.symm, hcol.symm⟩
    · exact (parityDoubledGrid_adj_inr_inr hxy).elim

/-- **Universal Parity Grid Theorem**: every finite topologically planar graph is an odd minor
of `Combinatorics.Grid.universalParityGrid` $k$ for some $k \in \mathbb{N}$. -/
theorem exists_isOddMinor_universalParityGrid_of_isTopologicallyPlanar {W : Type*} [Finite W]
    {H : SimpleGraph W} (hP : H.IsTopologicallyPlanar) :
    ∃ k : ℕ, SimpleGraph.IsOddMinor H (universalParityGrid k) := by
  obtain ⟨R, hR⟩ := hP.exists_isMinor_rectGridGraph
  exact ⟨4 * R * R + 1,
    (isOddMinor_parityDoubledGrid_of_isMinor_rectGridGraph hR).trans
      (isOddMinor_parityDoubledGrid_universalParityGrid R)⟩

/-- Concrete witness: the complete graph $K_4$ is an odd minor of
`Combinatorics.Grid.universalParityGrid` $k$ for some $k \in \mathbb{N}$. -/
theorem exists_isOddMinor_universalParityGrid_completeGraph_fin4 :
    ∃ k : ℕ,
      SimpleGraph.IsOddMinor (SimpleGraph.completeGraph (Fin 4)) (universalParityGrid k) := by
  refine ⟨4 * 3 * 3 + 1, (isOddMinor_parityDoubledGrid_of_isMinor_rectGridGraph ?_).trans
    (isOddMinor_parityDoubledGrid_universalParityGrid 3)⟩
  let B : Fin 4 → Set (Fin 3 × Fin 3)
    | 0 => {(0, 0), (0, 1), (0, 2), (1, 2)}
    | 1 => {(1, 0), (2, 0)}
    | 2 => {(1, 1)}
    | 3 => {(2, 1), (2, 2)}
  have hadj : ∀ (a b c d : Fin 3),
      (a = c ∧ (b.1 + 1 = d.1 ∨ d.1 + 1 = b.1)) ∨ (b = d ∧ (a.1 + 1 = c.1 ∨ c.1 + 1 = a.1)) →
      (rectGridGraph 3 3).Adj (a, b) (c, d) := fun _ _ _ _ h ↦ rectGridGraph_adj_iff.mpr h
  have hpair : ∀ (p q : Fin 3 × Fin 3), (rectGridGraph 3 3).Adj p q →
      ((rectGridGraph 3 3).induce ({p, q} : Set _)).Connected := fun p q hpq ↦ by
    have hb : ∀ z : ({p, q} : Set _),
        ((rectGridGraph 3 3).induce ({p, q} : Set _)).Reachable ⟨p, Or.inl rfl⟩ z := by
      rintro ⟨x, rfl | rfl⟩ <;> [exact .refl _; exact SimpleGraph.Adj.reachable hpq]
    exact @SimpleGraph.Connected.mk _ _ (fun x y ↦ (hb x).symm.trans (hb y)) ⟨⟨p, Or.inl rfl⟩⟩
  rw [SimpleGraph.isMinor_iff]; refine ⟨B, ?_⟩; rw [SimpleGraph.isMinorModel_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u; fin_cases u
    · exact ⟨(0, 0), by simp [B]⟩
    · exact ⟨(1, 0), by simp [B]⟩
    · exact ⟨(1, 1), by simp [B]⟩
    · exact ⟨(2, 1), by simp [B]⟩
  · intro u; fin_cases u
    · have h01 : ((rectGridGraph 3 3).induce (B 0)).Adj ⟨(0, 0), by simp [B]⟩
          ⟨(0, 1), by simp [B]⟩ := hadj 0 0 0 1 (Or.inl ⟨rfl, Or.inl rfl⟩)
      have h12 : ((rectGridGraph 3 3).induce (B 0)).Adj ⟨(0, 1), by simp [B]⟩
          ⟨(0, 2), by simp [B]⟩ := hadj 0 1 0 2 (Or.inl ⟨rfl, Or.inl rfl⟩)
      have h23 : ((rectGridGraph 3 3).induce (B 0)).Adj ⟨(0, 2), by simp [B]⟩
          ⟨(1, 2), by simp [B]⟩ := hadj 0 2 1 2 (Or.inr ⟨rfl, Or.inl rfl⟩)
      have hb : ∀ z : B 0, ((rectGridGraph 3 3).induce (B 0)).Reachable ⟨(0, 0),
        by simp [B]⟩ z := by
        rintro ⟨x, hx⟩; simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact .refl _
        · exact h01.reachable
        · exact h01.reachable.trans h12.reachable
        · exact (h01.reachable.trans h12.reachable).trans h23.reachable
      exact @SimpleGraph.Connected.mk _ _ (fun x y ↦ (hb x).symm.trans (hb y))
        ⟨⟨(0, 0), by simp [B]⟩⟩
    · exact hpair (1, 0) (2, 0) (hadj 1 0 2 0 (Or.inr ⟨rfl, Or.inl rfl⟩))
    · exact @SimpleGraph.Connected.mk _ _ (fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
        simp only [B, Set.mem_singleton_iff] at hx hy; subst hx; subst hy; exact .refl _)
        ⟨⟨(1, 1), by simp [B]⟩⟩
    · exact hpair (2, 1) (2, 2) (hadj 2 1 2 2 (Or.inl ⟨rfl, Or.inl rfl⟩))
  · intro u v hne; rw [Set.disjoint_left]; intro x hxu hxv
    fin_cases u <;> fin_cases v <;> (try exact absurd rfl hne) <;>
      (simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hxu hxv;
       rcases hxu with rfl | rfl | rfl | rfl <;> rcases hxv with h | h | h | h <;> cases h)
  · intro u v huv
    wlog hlt : u < v generalizing u v
    · obtain ⟨y, hy, x, hx, hxy⟩ := this huv.symm (lt_of_le_of_ne (not_lt.mp hlt) huv.symm)
      exact ⟨x, hx, y, hy, hxy.symm⟩
    fin_cases u <;> fin_cases v <;> (try exact absurd hlt (by decide))
    · exact ⟨(0, 0), by simp [B], (1, 0), by simp [B], hadj 0 0 1 0 (Or.inr ⟨rfl, Or.inl rfl⟩)⟩
    · exact ⟨(0, 1), by simp [B], (1, 1), by simp [B], hadj 0 1 1 1 (Or.inr ⟨rfl, Or.inl rfl⟩)⟩
    · exact ⟨(1, 2), by simp [B], (2, 2), by simp [B], hadj 1 2 2 2 (Or.inr ⟨rfl, Or.inl rfl⟩)⟩
    · exact ⟨(1, 0), by simp [B], (1, 1), by simp [B], hadj 1 0 1 1 (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
    · exact ⟨(2, 0), by simp [B], (2, 1), by simp [B], hadj 2 0 2 1 (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
    · exact ⟨(1, 1), by simp [B], (2, 1), by simp [B], hadj 1 1 2 1 (Or.inr ⟨rfl, Or.inl rfl⟩)⟩

end UniversalEmbedding

end Combinatorics.Grid

end
