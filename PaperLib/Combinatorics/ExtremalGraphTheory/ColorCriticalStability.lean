module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph
public import PaperLib.Combinatorics.MinDegreeThreshold.Removal

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosStone
import PaperLib.Combinatorics.ExtremalGraphTheory.TuranStability
import PaperLib.Combinatorics.Regularity.PartiteCounting
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
import Mathlib.Data.Finset.CastCard

/-!
# Color-Critical Graphs and General Erdős–Simonovits Stability

This module develops Simonovits's theory of color-critical graphs (graphs possessing a critical edge
whose deletion strictly reduces the chromatic number) and proves the general Erdős–Simonovits
stability theorem for `H`-free graphs when `χ(H) = r + 1 ≥ 2`.

## Main declarations

- `SimpleGraph.IsColorCritical`, `SimpleGraph.isColorCritical_def`,
  `SimpleGraph.isColorCritical_iff`, `SimpleGraph.Iso.isCriticalEdge_iff`,
  `SimpleGraph.Iso.isColorCritical_iff`, `SimpleGraph.IsColorCritical.chromaticNumber_pos`,
  `SimpleGraph.coloring_eq_of_deleteEdges_singleton`,
  `SimpleGraph.IsColorCritical.exists_adj_deleteEdges_colorable`,
  `SimpleGraph.IsColorCritical.isContained_of_completeMultipartite_add_edge`.
- `SimpleGraph.isColorCritical_top_fin`, `SimpleGraph.isColorCritical_genBookGraph`,
  `SimpleGraph.isColorCritical_cycleGraph_odd`, `SimpleGraph.not_isColorCritical_bot`,
  `SimpleGraph.not_isColorCritical_cycleGraph_four`,
  `SimpleGraph.not_isColorCritical_top_sum_top`.
- `SimpleGraph.erdos_simonovits_stability_of_chromaticNumber`,
  `SimpleGraph.exists_deleteEdges_colorable_of_free_turanNumber`,
  `SimpleGraph.exists_partition_internal_edges_le_of_free`,
  `SimpleGraph.exists_partition_internal_edges_le_of_free_turanNumber`,
  `SimpleGraph.turanGraph_satisfies_erdos_simonovits_stability`.
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Color-Critical Graphs and Complete-Multipartite Plus One Edge Embedding -/

section ColorCritical

variable {V W W' : Type*}

/-- Following Simonovits (1968), a simple graph `H` is **color-critical** if it possesses at least
one critical edge (`SimpleGraph.IsCriticalEdge`), i.e., an edge `e ∈ H.edgeSet` whose deletion
strictly decreases `H.chromaticNumber`. -/
def IsColorCritical (H : SimpleGraph W) : Prop :=
  ∃ e : Sym2 W, H.IsCriticalEdge e

/-- Definitional unfolding of `SimpleGraph.IsColorCritical`. -/
theorem isColorCritical_def (H : SimpleGraph W) :
    H.IsColorCritical = ∃ e : Sym2 W, H.IsCriticalEdge e := rfl

/-- Logical characterization of `SimpleGraph.IsColorCritical`. -/
@[simp, grind =]
theorem isColorCritical_iff {H : SimpleGraph W} :
    H.IsColorCritical ↔ ∃ e : Sym2 W, H.IsCriticalEdge e := Iff.rfl

private def deleteEdgesSingletonIso {H : SimpleGraph W} {H' : SimpleGraph W'}
    (φ : H ≃g H') (e : Sym2 W) :
    H.deleteEdges {e} ≃g H'.deleteEdges {Sym2.map φ e} where
  toFun := φ
  invFun := φ.symm
  left_inv := φ.left_inv
  right_inv := φ.right_inv
  map_rel_iff' := by
    intro a b
    have hmap : s(φ a, φ b) = Sym2.map φ s(a, b) := rfl
    rw [deleteEdges_adj, deleteEdges_adj, Set.mem_singleton_iff, Set.mem_singleton_iff]
    change H'.Adj (φ a) (φ b) ∧ ¬s(φ a, φ b) = Sym2.map φ e ↔ H.Adj a b ∧ ¬s(a, b) = e
    rw [hmap, (Sym2.map.injective φ.injective).eq_iff, φ.map_rel_iff]

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsCriticalEdge`. -/
theorem Iso.isCriticalEdge_iff {H : SimpleGraph W} {H' : SimpleGraph W'}
    (φ : H ≃g H') {e : Sym2 W} :
    H.IsCriticalEdge e ↔ H'.IsCriticalEdge (Sym2.map φ e) := by
  induction e using Sym2.ind with | _ u v =>
  have hiso := deleteEdgesSingletonIso φ s(u, v)
  rw [H.isCriticalEdge_def, H'.isCriticalEdge_def]
  change H.Adj u v ∧ (H.deleteEdges {s(u, v)}).chromaticNumber < H.chromaticNumber ↔
    H'.Adj (φ u) (φ v) ∧
      (H'.deleteEdges {Sym2.map φ s(u, v)}).chromaticNumber < H'.chromaticNumber
  rw [φ.map_rel_iff, chromaticNumber_congr hiso, chromaticNumber_congr φ]

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsColorCritical`. -/
theorem Iso.isColorCritical_iff {H : SimpleGraph W} {H' : SimpleGraph W'} (φ : H ≃g H') :
    H.IsColorCritical ↔ H'.IsColorCritical := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨Sym2.map φ e, (φ.isCriticalEdge_iff).mp he⟩
  · rintro ⟨e', he'⟩
    refine ⟨Sym2.map φ.symm e', ?_⟩
    rw [φ.isCriticalEdge_iff]
    have hcomp : Sym2.map φ (Sym2.map φ.symm e') = e' := by
      induction e' using Sym2.ind with | _ a b =>
      change s(φ (φ.symm a), φ (φ.symm b)) = s(a, b)
      rw [φ.apply_symm_apply, φ.apply_symm_apply]
    rwa [hcomp]

/-- Every color-critical graph has strictly positive chromatic number (`0 < χ(H)`). -/
theorem IsColorCritical.chromaticNumber_pos {H : SimpleGraph W} (hH : H.IsColorCritical) :
    0 < H.chromaticNumber := by
  obtain ⟨e, _, hlt⟩ := hH
  exact lt_of_le_of_lt (by positivity) hlt

/-- If `H` is not `r`-colorable, then any proper `r`-coloring `C` of `H.deleteEdges {s(u, v)}`
assigns the same color to `u` and `v`. -/
theorem coloring_eq_of_deleteEdges_singleton {H : SimpleGraph W} {r : ℕ}
    (hnot : ¬ H.Colorable r) {u v : W}
    (C : (H.deleteEdges ({s(u, v)} : Set (Sym2 W))).Coloring (Fin r)) :
    C u = C v := by
  by_contra hne
  apply hnot
  refine ⟨Coloring.mk C fun {a b} hab ↦ ?_⟩
  by_cases he : s(a, b) = s(u, v)
  · rw [Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact Ne.symm hne
  · exact C.valid (deleteEdges_adj.mpr ⟨hab, Set.mem_singleton_iff.not.mpr he⟩)

/-- If `H` is color-critical with `χ(H) = r + 1`, then there exists an edge `u ~ v` in `H` such that
`H.deleteEdges {s(u, v)}` admits a proper `r`-coloring, and every proper `r`-coloring of
`H.deleteEdges {s(u, v)}` identifies `u` and `v`. -/
theorem IsColorCritical.exists_adj_deleteEdges_colorable {H : SimpleGraph W} {r : ℕ}
    (hH : H.IsColorCritical) (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞)) :
    ∃ u v : W, H.Adj u v ∧
      Nonempty ((H.deleteEdges ({s(u, v)} : Set (Sym2 W))).Coloring (Fin r)) ∧
      ∀ C : (H.deleteEdges ({s(u, v)} : Set (Sym2 W))).Coloring (Fin r), C u = C v := by
  obtain ⟨e, he⟩ := hH
  induction e using Sym2.ind with | _ u v =>
  have hadj : H.Adj u v := he.mem_edgeSet
  have hdel_χ : (H.deleteEdges ({s(u, v)} : Set (Sym2 W))).chromaticNumber = (r : ℕ∞) := by
    simpa using he.chromaticNumber_deleteEdges_eq_sub_one hχ
  have hcol : (H.deleteEdges ({s(u, v)} : Set (Sym2 W))).Colorable r :=
    chromaticNumber_le_iff_colorable.mp hdel_χ.le
  have hnot : ¬ H.Colorable r := by
    intro hc
    have hle : H.chromaticNumber ≤ (r : ℕ∞) := hc.chromaticNumber_le
    rw [hχ] at hle
    norm_cast at hle
    omega
  exact ⟨u, v, hadj, hcol, fun C ↦ coloring_eq_of_deleteEdges_singleton hnot C⟩

/-- **Blowup plus single-edge embedding for color-critical graphs.** Let `H` be a finite
color-critical graph with `χ(H) = r + 1`. If a host graph `G` contains `r` pairwise
disjoint vertex classes `A 0, …, A (r - 1)` each of size at least `|W|` that are completely joined
between distinct classes, and at least one class `A i₀` contains an internal edge of `G`, then `G`
contains a copy of `H` (`H ⊑ G`). -/
theorem IsColorCritical.isContained_of_completeMultipartite_add_edge [Fintype W]
    {H : SimpleGraph W} {r : ℕ} (hH : H.IsColorCritical)
    (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞))
    {G : SimpleGraph V} {A : Fin r → Finset V}
    (hdisj : Pairwise (Disjoint on A))
    (hcard : ∀ i : Fin r, Fintype.card W ≤ #(A i))
    (hcomp : ∀ ⦃i j : Fin r⦄, i ≠ j → ∀ ⦃x : V⦄, x ∈ A i → ∀ ⦃y : V⦄, y ∈ A j → G.Adj x y)
    (hedge : ∃ i₀ : Fin r, ∃ x ∈ A i₀, ∃ y ∈ A i₀, G.Adj x y) :
    H ⊑ G := by
  classical
  obtain ⟨u, v, huv, ⟨C₀⟩, hCeq⟩ := hH.exists_adj_deleteEdges_colorable hχ
  obtain ⟨i₀, x, hx, y, hy, hxy⟩ := hedge
  have huv_ne : u ≠ v := H.ne_of_adj huv
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  let σ : Fin r ≃ Fin r := Equiv.swap (C₀ u) i₀
  let C : (H.deleteEdges ({s(u, v)} : Set (Sym2 W))).Coloring (Fin r) :=
    (H.deleteEdges ({s(u, v)} : Set (Sym2 W))).recolorOfEquiv σ C₀
  have hCu : C u = i₀ := Equiv.swap_apply_left (C₀ u) i₀
  have hCv : C v = i₀ := (hCeq C).symm.trans hCu
  let F₀' : Finset W := ((univ.filter fun w ↦ C w = i₀).erase u).erase v
  let A₀' : Finset V := ((A i₀).erase x).erase y
  have hcard_F₀' : #F₀' ≤ #A₀' := by
    have huF : u ∈ univ.filter (fun w ↦ C w = i₀) := mem_filter.mpr ⟨mem_univ u, hCu⟩
    have hvF : v ∈ univ.filter (fun w ↦ C w = i₀) := mem_filter.mpr ⟨mem_univ v, hCv⟩
    have hv_er : v ∈ (univ.filter (fun w ↦ C w = i₀)).erase u :=
      mem_erase.mpr ⟨huv_ne.symm, hvF⟩
    have hy_er : y ∈ (A i₀).erase x := mem_erase.mpr ⟨hxy_ne.symm, hy⟩
    have hF_le : #(univ.filter fun w ↦ C w = i₀) ≤ Fintype.card W := card_filter_le _ _
    have hA_ge : Fintype.card W ≤ #(A i₀) := hcard i₀
    rw [card_erase_of_mem hv_er, card_erase_of_mem huF,
      card_erase_of_mem hy_er, card_erase_of_mem hx]
    omega
  let g₀ : F₀' ↪ A₀' :=
    (Function.Embedding.nonempty_of_card_le (by simpa using hcard_F₀')).some
  let g : ∀ i : Fin r, (univ : Finset W) ↪ A i := fun i ↦
    (Function.Embedding.nonempty_of_card_le (by simpa using hcard i)).some
  let f : W → V := fun w ↦
    if hw_u : w = u then x
    else if hw_v : w = v then y
    else if hci : C w = i₀ then
      (g₀ ⟨w, mem_erase.mpr ⟨hw_v, mem_erase.mpr ⟨hw_u, mem_filter.mpr ⟨mem_univ w, hci⟩⟩⟩⟩).1
    else
      (g (C w) ⟨w, mem_univ w⟩).1
  have hf_mem : ∀ w : W, f w ∈ A (C w) := by
    intro w
    dsimp only [f]
    split_ifs with hwu hwv hci
    · subst hwu; rwa [hCu]
    · subst hwv; rwa [hCv]
    · have hmem := (g₀ ⟨w, mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hwu,
        mem_filter.mpr ⟨mem_univ w, hci⟩⟩⟩⟩).2
      have hA₀ : (g₀ ⟨w, mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hwu,
        mem_filter.mpr ⟨mem_univ w, hci⟩⟩⟩⟩).1 ∈ A i₀ :=
        mem_of_mem_erase (mem_of_mem_erase hmem)
      exact Set.mem_of_mem_of_subset hA₀ (by rw [hci])
    · exact (g (C w) ⟨w, mem_univ w⟩).2
  have hf_u : f u = x := by simp [f]
  have hf_v : f v = y := by simp [f, huv_ne.symm]
  have hf_g₀ : ∀ (w : W) (hwu : w ≠ u) (hwv : w ≠ v) (hci : C w = i₀),
      f w = (g₀ ⟨w, mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hwu,
        mem_filter.mpr ⟨mem_univ w, hci⟩⟩⟩⟩).1 := by
    intro w hwu hwv hci
    simp [f, hwu, hwv, hci]
  have hf_g : ∀ (w : W) (hci : C w ≠ i₀), f w = (g (C w) ⟨w, mem_univ w⟩).1 := by
    intro w hci
    have hwu : w ≠ u := fun h ↦ hci (h ▸ hCu)
    have hwv : w ≠ v := fun h ↦ hci (h ▸ hCv)
    simp [f, hwu, hwv, hci]
  have hf_inj : Injective f := by
    intro w₁ w₂ hfeq
    have hcw : C w₁ = C w₂ := by
      by_contra hc_ne
      exact Finset.disjoint_left.mp (hdisj hc_ne) (hf_mem w₁) (hfeq ▸ hf_mem w₂)
    by_cases hci : C w₁ = i₀
    · have hci₂ : C w₂ = i₀ := hcw.symm.trans hci
      have hA₀_sub : ∀ z : F₀', (g₀ z).1 ≠ x ∧ (g₀ z).1 ≠ y := fun z ↦ by
        have hz := (g₀ z).2
        exact ⟨(mem_erase.mp (mem_erase.mp hz).2).1, (mem_erase.mp hz).1⟩
      by_cases h1u : w₁ = u
      · rw [h1u, hf_u] at hfeq
        by_cases h2u : w₂ = u
        · exact h1u.trans h2u.symm
        · by_cases h2v : w₂ = v
          · rw [h2v, hf_v] at hfeq; exact (hxy_ne hfeq).elim
          · rw [hf_g₀ w₂ h2u h2v hci₂] at hfeq
            exact ((hA₀_sub _).1 hfeq.symm).elim
      · by_cases h1v : w₁ = v
        · rw [h1v, hf_v] at hfeq
          by_cases h2u : w₂ = u
          · rw [h2u, hf_u] at hfeq; exact (hxy_ne hfeq.symm).elim
          · by_cases h2v : w₂ = v
            · exact h1v.trans h2v.symm
            · rw [hf_g₀ w₂ h2u h2v hci₂] at hfeq
              exact ((hA₀_sub _).2 hfeq.symm).elim
        · rw [hf_g₀ w₁ h1u h1v hci] at hfeq
          by_cases h2u : w₂ = u
          · rw [h2u, hf_u] at hfeq; exact ((hA₀_sub _).1 hfeq).elim
          · by_cases h2v : w₂ = v
            · rw [h2v, hf_v] at hfeq; exact ((hA₀_sub _).2 hfeq).elim
            · rw [hf_g₀ w₂ h2u h2v hci₂] at hfeq
              exact congrArg Subtype.val (g₀.injective (Subtype.ext hfeq))
    · have hci₂ : C w₂ ≠ i₀ := fun h ↦ hci (hcw.trans h)
      rw [hf_g w₁ hci, hf_g w₂ hci₂, ← hcw] at hfeq
      exact congrArg Subtype.val ((g (C w₁)).injective (Subtype.ext hfeq))
  refine ⟨⟨⟨f, fun {w₁ w₂} hadj ↦ ?_⟩, hf_inj⟩⟩
  by_cases he : s(w₁, w₂) = s(u, v)
  · rw [Sym2.eq_iff] at he
    rcases he with ⟨hw₁, hw₂⟩ | ⟨hw₁, hw₂⟩
    · rw [hw₁, hw₂, hf_u, hf_v]
      exact hxy
    · rw [hw₁, hw₂, hf_u, hf_v]
      exact hxy.symm
  · have hdel : (H.deleteEdges ({s(u, v)} : Set (Sym2 W))).Adj w₁ w₂ :=
      deleteEdges_adj.mpr ⟨hadj, Set.mem_singleton_iff.not.mpr he⟩
    exact hcomp (C.valid hdel) (hf_mem w₁) (hf_mem w₂)

end ColorCritical

/-! ### 2. Concrete Color-Critical and Non-Color-Critical Witnesses -/

section Witnesses

/-- Every complete graph `K_{r + 2}` (`⊤ : SimpleGraph (Fin (r + 2))`) is color-critical. -/
theorem isColorCritical_top_fin (r : ℕ) : (⊤ : SimpleGraph (Fin (r + 2))).IsColorCritical := by
  let G : SimpleGraph (Fin (r + 2)) := ⊤
  let e : Sym2 (Fin (r + 2)) := s(⟨0, by omega⟩, ⟨1, by omega⟩)
  refine ⟨e, ?_, ?_⟩
  · simp [e]
  · rw [chromaticNumber_top, Fintype.card_fin]
    let f : Fin (r + 2) → Fin (r + 1) := fun i ↦ if i.1 = 0 then 0 else ⟨i.1 - 1, by omega⟩
    have hcol : (G.deleteEdges {e}).Colorable (r + 1) := by
      refine ⟨Coloring.mk f ?_⟩
      intro u v huv
      obtain ⟨hne, hne_e⟩ := deleteEdges_adj.mp huv
      have huv_ne : u ≠ v := by simpa [G] using hne
      intro hfeq
      dsimp only [f] at hfeq
      split_ifs at hfeq with hu hv hv
      · exact huv_ne (Fin.ext (by omega))
      · have hv1 : v.1 = 1 := by
          have := congrArg Fin.val hfeq
          dsimp at this
          omega
        exact hne_e (Set.mem_singleton_iff.mpr (by
          have hu' : u = ⟨0, by omega⟩ := Fin.ext hu
          have hv' : v = ⟨1, by omega⟩ := Fin.ext hv1
          rw [hu', hv']))
      · have hu1 : u.1 = 1 := by
          have := congrArg Fin.val hfeq
          dsimp at this
          omega
        exact hne_e (Set.mem_singleton_iff.mpr (by
          have hu' : u = ⟨1, by omega⟩ := Fin.ext hu1
          have hv' : v = ⟨0, by omega⟩ := Fin.ext hv
          rw [hu', hv', Sym2.eq_swap]))
      · have := congrArg Fin.val hfeq
        dsimp at this
        exact huv_ne (Fin.ext (by omega))
    exact lt_of_le_of_lt hcol.chromaticNumber_le (by norm_cast; omega)

/-- Every generalized book graph `B_{r, k}` (`2 ≤ r`, `1 ≤ k`) is color-critical. -/
theorem isColorCritical_genBookGraph {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    (genBookGraph r k).IsColorCritical := by
  let e₀ : Sym2 (Fin r ⊕ Fin k) := s(Sum.inl ⟨0, by omega⟩, Sum.inl ⟨1, by omega⟩)
  refine ⟨e₀, ?_, ?_⟩
  · simp [e₀]
  · rw [chromaticNumber_genBookGraph (r := r) (k := k) hk,
      chromaticNumber_genBookGraph_deleteSpineEdge hr hk]
    exact_mod_cast Nat.lt_succ_self r

/-- Every odd cycle `C_{2k + 3}` is color-critical. -/
theorem isColorCritical_cycleGraph_odd (k : ℕ) :
    (cycleGraph (2 * k + 3)).IsColorCritical := by
  let m : ℕ := 2 * k + 3
  have hm3 : 3 ≤ m := by omega
  let e : Sym2 (Fin m) := s(⟨0, by omega⟩, ⟨m - 1, by omega⟩)
  refine ⟨e, ?_, ?_⟩
  · simp only [mem_edgeSet, e, cycleGraph_adj]
    left
    apply sub_eq_of_eq_add'
    apply Fin.ext
    change (0 : ℕ) = ((m - 1) + 1) % m
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  · have hχ : (cycleGraph m).chromaticNumber = 3 :=
      chromaticNumber_cycleGraph_of_odd m (by omega) ⟨k + 1, by omega⟩
    change ((cycleGraph m).deleteEdges {e}).chromaticNumber < (cycleGraph m).chromaticNumber
    rw [hχ]
    let f : Fin m → Fin 2 := fun i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩
    have hcol : ((cycleGraph m).deleteEdges {e}).Colorable 2 := by
      refine ⟨Coloring.mk f ?_⟩
      intro u v huv
      obtain ⟨huv_adj, hne_e⟩ := deleteEdges_adj.mp huv
      rw [cycleGraph_adj] at huv_adj
      intro hfeq
      have hmod : u.1 % 2 = v.1 % 2 := congrArg Fin.val hfeq
      have hdiff : ¬ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) := by
        rintro (h | h) <;> omega
      rcases huv_adj with huv1 | huv1
      · have h_add : v + 1 = u := add_eq_of_eq_sub' huv1.symm
        have hval := congrArg Fin.val h_add
        change (v.1 + 1) % m = u.1 at hval
        by_cases hu0 : u.1 = 0
        · have hv_eq : v.1 = m - 1 := by
            have hvlt : v.1 < m := v.isLt
            by_contra hv_ne
            rw [Nat.mod_eq_of_lt (by omega)] at hval
            omega
          apply hne_e
          rw [Set.mem_singleton_iff, Sym2.eq_iff]
          exact Or.inl ⟨Fin.ext hu0, Fin.ext hv_eq⟩
        · have hsub1 : v.1 + 1 = u.1 := by
            have hvlt : v.1 < m := v.isLt
            have hne_m : v.1 + 1 ≠ m := fun h ↦ by
              rw [h, Nat.mod_self] at hval
              exact hu0 hval.symm
            rw [Nat.mod_eq_of_lt (by omega)] at hval
            exact hval
          exact hdiff (Or.inr hsub1)
      · have h_add : u + 1 = v := add_eq_of_eq_sub' huv1.symm
        have hval := congrArg Fin.val h_add
        change (u.1 + 1) % m = v.1 at hval
        by_cases hv0 : v.1 = 0
        · have hu_eq : u.1 = m - 1 := by
            have hult : u.1 < m := u.isLt
            by_contra hu_ne
            rw [Nat.mod_eq_of_lt (by omega)] at hval
            omega
          apply hne_e
          rw [Set.mem_singleton_iff, Sym2.eq_iff]
          exact Or.inr ⟨Fin.ext hu_eq, Fin.ext hv0⟩
        · have hsub1 : u.1 + 1 = v.1 := by
            have hult : u.1 < m := u.isLt
            have hne_m : u.1 + 1 ≠ m := fun h ↦ by
              rw [h, Nat.mod_self] at hval
              exact hv0 hval.symm
            rw [Nat.mod_eq_of_lt (by omega)] at hval
            exact hval
          exact hdiff (Or.inl hsub1)
    have h2lt3 : (2 : ℕ∞) < 3 := by decide
    exact lt_of_le_of_lt hcol.chromaticNumber_le h2lt3

/-- The edgeless graph `⊥` on any vertex type is not color-critical. -/
theorem not_isColorCritical_bot (V : Type*) : ¬ (⊥ : SimpleGraph V).IsColorCritical := by
  rintro ⟨e, he, _⟩
  simp at he

/-- The `4`-cycle `C₄` is not color-critical (deleting any edge leaves `P₄`, still
`2`-chromatic). -/
theorem not_isColorCritical_cycleGraph_four : ¬ (cycleGraph 4).IsColorCritical := by
  rintro ⟨e, _, hlt⟩
  have hχ : (cycleGraph 4).chromaticNumber = 2 :=
    chromaticNumber_cycleGraph_of_even 4 (by omega) ⟨2, rfl⟩
  rw [hχ] at hlt
  induction e using Sym2.ind with | _ u v =>
  have hsub : ∃ a b : Fin 4, a ≠ b ∧ (cycleGraph 4).Adj a b ∧ s(a, b) ≠ s(u, v) := by
    fin_cases u <;> fin_cases v <;>
      first
      | exact ⟨0, 1, by decide, by decide, by decide⟩
      | exact ⟨1, 2, by decide, by decide, by decide⟩
  obtain ⟨a, b, _, hadj, hne⟩ := hsub
  have hadj' : ((cycleGraph 4).deleteEdges {s(u, v)}).Adj a b :=
    deleteEdges_adj.mpr ⟨hadj, Set.mem_singleton_iff.not.mpr hne⟩
  have h2le : (2 : ℕ∞) ≤ ((cycleGraph 4).deleteEdges {s(u, v)}).chromaticNumber :=
    two_le_chromaticNumber_of_adj hadj'
  exact not_lt_of_ge h2le hlt

/-- The disjoint union `K₃ ⊕g K₃` is not color-critical (it has chromatic number `3` and two
disjoint triangles, so deleting any single edge leaves a triangle). -/
theorem not_isColorCritical_top_sum_top :
    ¬ ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))).IsColorCritical :=
  not_exists_isCriticalEdge_top_sum_top

end Witnesses

/-! ### 3. General Erdős–Simonovits Stability Theorem -/

section ErdosSimonovitsStability

/-- Bridge lemma: edge-density Turán stability for `K_{r + 1}`-free graphs (`2 ≤ r`), derived from
`SimpleGraph.exists_deleteEdges_colorable_of_cliqueFree` and
`SimpleGraph.sub_le_card_edgeFinset_turanGraph_real`. -/
private lemma exists_deleteEdges_colorable_of_cliqueFree_density {r : ℕ} (hr : 2 ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → G.CliqueFree (r + 1) →
      (1 - 1 / (r : ℝ) - δ) * ((Fintype.card V : ℝ) ^ 2 / 2) ≤ (G.edgeFinset.card : ℝ) →
      ∃ E : Finset (Sym2 V), (E : Set (Sym2 V)) ⊆ G.edgeSet ∧
        (E.card : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 ∧
        (G.deleteEdges (E : Set (Sym2 V))).Colorable r := by
  let δ : ℝ := ε / 2
  let N : ℕ := max 1 (max ⌈Real.sqrt ((r : ℝ) / (2 * ε))⌉₊ ⌈Real.sqrt (4 / ε)⌉₊)
  refine ⟨δ, by positivity, N, fun {V} _ G _ hn hcf hedges ↦ ?_⟩
  have hsqrt_r : Real.sqrt ((r : ℝ) / (2 * ε)) ≤ (Fintype.card V : ℝ) := by
    have h1 : Real.sqrt ((r : ℝ) / (2 * ε)) ≤ (⌈Real.sqrt ((r : ℝ) / (2 * ε))⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : (⌈Real.sqrt ((r : ℝ) / (2 * ε))⌉₊ : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast ((le_max_left _ _).trans (le_max_right 1 _)).trans hn
    exact h1.trans h2
  have hsqrt_4 : Real.sqrt (4 / ε) ≤ (Fintype.card V : ℝ) := by
    have h1 : Real.sqrt (4 / ε) ≤ (⌈Real.sqrt (4 / ε)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.sqrt (4 / ε)⌉₊ : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast ((le_max_right _ _).trans (le_max_right 1 _)).trans hn
    exact h1.trans h2
  have hr_surplus : (r : ℝ) / 8 ≤ (ε / 4) * (Fintype.card V : ℝ) ^ 2 := by
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ (r : ℝ) / (2 * ε) by positivity)
    have hle_sq : (r : ℝ) / (2 * ε) ≤ (Fintype.card V : ℝ) ^ 2 := by
      calc (r : ℝ) / (2 * ε) = (Real.sqrt ((r : ℝ) / (2 * ε))) ^ 2 := hsq.symm
        _ ≤ (Fintype.card V : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_r 2
    have hmul := mul_le_mul_of_nonneg_left hle_sq (show (0 : ℝ) ≤ ε / 4 by positivity)
    have hcancel : (ε / 4) * ((r : ℝ) / (2 * ε)) = (r : ℝ) / 8 := by
      field_simp [hε.ne']
      ring
    linarith
  have h1_surplus : (1 : ℝ) ≤ (ε / 4) * (Fintype.card V : ℝ) ^ 2 := by
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 4 / ε by positivity)
    have hle_sq : 4 / ε ≤ (Fintype.card V : ℝ) ^ 2 := by
      calc 4 / ε = (Real.sqrt (4 / ε)) ^ 2 := hsq.symm
        _ ≤ (Fintype.card V : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_4 2
    have hmul := mul_le_mul_of_nonneg_left hle_sq (show (0 : ℝ) ≤ ε / 4 by positivity)
    have hcancel : (ε / 4) * (4 / ε) = 1 := by
      field_simp [hε.ne']
    linarith
  have hturan_up := card_edgeFinset_turanGraph_le_real (Fintype.card V) r (by omega)
  have hdiff_le :
      ((turanGraph (Fintype.card V) r).edgeFinset.card : ℝ) - (G.edgeFinset.card : ℝ) ≤
        (ε / 4) * (Fintype.card V : ℝ) ^ 2 := by
    dsimp [δ] at hedges
    linarith [sq_nonneg (Fintype.card V : ℝ)]
  let k : ℕ := Nat.floor (ε * (Fintype.card V : ℝ) ^ 2)
  have hk_gt : ε * (Fintype.card V : ℝ) ^ 2 - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
  have hk_ge_diff :
      ((turanGraph (Fintype.card V) r).edgeFinset.card : ℝ) - (G.edgeFinset.card : ℝ) ≤
        (k : ℝ) := by
    linarith
  have hk_nat : (turanGraph (Fintype.card V) r).edgeFinset.card - k ≤ G.edgeFinset.card := by
    have hle_sum : ((turanGraph (Fintype.card V) r).edgeFinset.card : ℝ) ≤
        (G.edgeFinset.card : ℝ) + (k : ℝ) := by linarith
    have hle_nat : (turanGraph (Fintype.card V) r).edgeFinset.card ≤ G.edgeFinset.card + k := by
      exact_mod_cast hle_sum
    omega
  obtain ⟨E, hE_sub, hE_card, hcol⟩ :=
    exists_deleteEdges_colorable_of_cliqueFree G r k hcf hk_nat
  refine ⟨E, fun e he ↦ G.mem_edgeFinset.mp (hE_sub (mem_coe.mp he)), ?_, hcol⟩
  have hk_le : (k : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := Nat.floor_le (by positivity)
  have hE_r : (E.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hE_card
  exact hE_r.trans hk_le

/-- Embedding a `k`-colorable finite graph `H` into `completeEquipartiteGraph k t`
for any `|W| ≤ t`. -/
private lemma isContained_completeEquipartiteGraph_of_colorable_le
    {W : Type*} [Fintype W] {H : SimpleGraph W} {k t : ℕ}
    (hc : H.Colorable k) (ht : Fintype.card W ≤ t) :
    H ⊑ completeEquipartiteGraph k t := by
  classical
  obtain ⟨C⟩ := hc
  let idx : W ↪ Fin (Fintype.card W) := (Fintype.equivFin W).toEmbedding
  let f : W → Fin k × Fin t := fun w ↦ (C w, ⟨idx w, (idx w).isLt.trans_le ht⟩)
  have hf_inj : Injective f := fun w₁ w₂ h ↦ by
    have h2 : (⟨(idx w₁ : ℕ), (idx w₁).isLt.trans_le ht⟩ : Fin t) =
        ⟨(idx w₂ : ℕ), (idx w₂).isLt.trans_le ht⟩ := congrArg Prod.snd h
    exact idx.injective (Fin.ext (by simpa using congrArg Fin.val h2))
  refine ⟨⟨⟨f, fun {u v} huv ↦ ?_⟩, hf_inj⟩⟩
  rw [completeEquipartiteGraph_adj]
  exact C.valid huv

/-- Embedding a `2`-colorable finite graph `H` into `K_{|W|, |W|}`. -/
private lemma isContained_completeBipartiteGraph_of_colorable_two
    {W : Type*} [Fintype W] {H : SimpleGraph W} (hc : H.Colorable 2) :
    H ⊑ completeBipartiteGraph (Fin (Fintype.card W)) (Fin (Fintype.card W)) := by
  classical
  obtain ⟨C⟩ := hc
  let idx : W ↪ Fin (Fintype.card W) := (Fintype.equivFin W).toEmbedding
  let f : W → Fin (Fintype.card W) ⊕ Fin (Fintype.card W) :=
    fun w ↦ if C w = 0 then Sum.inl (idx w) else Sum.inr (idx w)
  have hf_inj : Injective f := fun w₁ w₂ h ↦ by
    dsimp only [f] at h
    by_cases h1 : C w₁ = 0 <;> by_cases h2 : C w₂ = 0 <;> simp only [h1, h2, ↓reduceIte] at h
    · exact idx.injective (Sum.inl.inj h)
    · exact False.elim (Sum.inl_ne_inr h)
    · exact False.elim (Sum.inl_ne_inr h.symm)
    · exact idx.injective (Sum.inr.inj h)
  refine ⟨⟨⟨f, fun {u v} huv ↦ ?_⟩, hf_inj⟩⟩
  have hne : C u ≠ C v := C.valid huv
  dsimp only [f]
  split_ifs with hu hv hv
  · exact (hne (hu.trans hv.symm)).elim
  · simp [completeBipartiteGraph_adj]
  · simp [completeBipartiteGraph_adj]
  · have hu1 : C u = 1 := by omega
    have hv1 : C v = 1 := by omega
    exact (hne (hu1.trans hv1.symm)).elim

/-- Case `r = 1` of Erdős–Simonovits stability: an `H`-free graph with `χ(H) = 2` has `o(n²)` edges,
so deleting all edges leaves a `1`-colorable (`⊥`) graph. -/
private lemma erdos_simonovits_stability_case_one
    {W : Type*} [Finite W] {H : SimpleGraph W}
    (hχ : H.chromaticNumber = ((2 : ℕ) : ℕ∞)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → H.Free G →
      (1 - 1 / ((1 : ℕ) : ℝ) - δ) * ((Fintype.card V : ℝ) ^ 2 / 2) ≤ (G.edgeFinset.card : ℝ) →
      ∃ E : Finset (Sym2 V), (E : Set (Sym2 V)) ⊆ G.edgeSet ∧
        (E.card : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 ∧
        (G.deleteEdges (E : Set (Sym2 V))).Colorable 1 := by
  have : Fintype W := Fintype.ofFinite W
  have hcol2 : H.Colorable 2 := chromaticNumber_le_iff_colorable.mp hχ.le
  have hsubK : H ⊑ completeBipartiteGraph (Fin (Fintype.card W)) (Fin (Fintype.card W)) :=
    isContained_completeBipartiteGraph_of_colorable_two hcol2
  obtain ⟨n₀, hn₀⟩ := erdos_stone_completeBipartiteGraph (Fintype.card W) hε
  refine ⟨1, one_pos, n₀, fun {V} _ G _ hn hfree _ ↦ ?_⟩
  have hedge_lt : (G.edgeFinset.card : ℝ) < ε * (Fintype.card V : ℝ) ^ 2 := by
    by_contra hge
    push Not at hge
    exact hfree (hsubK.trans (hn₀ G hn hge))
  refine ⟨G.edgeFinset, fun e he ↦ G.mem_edgeFinset.mp (mem_coe.mp he), hedge_lt.le, ?_⟩
  rw [colorable_one_iff]
  ext u v
  simp only [deleteEdges_adj, coe_edgeFinset, mem_edgeSet, bot_adj]
  tauto

/-- For an `H`-free graph `G` with `H ⊑ K := completeEquipartiteGraph (r + 1) t`, any `(r + 1)`
parts `U : Fin (r + 1) → P.parts` in an `ε_count`-uniform family with pairwise densities `≥ d_min`
must produce an injective copy of `K` once the parts are large enough, giving a contradiction. -/
private lemma reduced_cliqueFree_of_free_equipartite.{u, v}
    {W : Type u} {H : SimpleGraph W}
    {r t : ℕ} (ht_pos : 0 < t) (hHK : H ⊑ completeEquipartiteGraph (r + 1) t)
    {ε_count d_min : ℝ} (hd_min : 0 < d_min)
    {V : Type v} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcount : ∀ (Q : Fin (r + 1) × Fin t → Finset V),
      (∀ u w : Fin (r + 1) × Fin t, (completeEquipartiteGraph (r + 1) t).Adj u w →
        G.IsSparseRegular ε_count 1 (Q u) (Q w)) →
      ((completeEquipartiteGraph (r + 1) t).partiteCopyCount G Q : ℝ) ≥
        (∏ u, (#(Q u) : ℝ)) *
          (∏ e ∈ (completeEquipartiteGraph (r + 1) t).edgeFinset, G.pairEdgeDensity Q e) -
          ((1 / 2 : ℝ) * d_min ^ #(completeEquipartiteGraph (r + 1) t).edgeFinset) *
            ∏ u, (#(Q u) : ℝ))
    (hfree : H.Free G)
    {P : Finpartition (univ : Finset V)} (hP : P.IsEquipartition)
    (hpart_large : 4 * ((r + 1 : ℝ) * (t : ℝ)) ^ 2 /
        d_min ^ #(completeEquipartiteGraph (r + 1) t).edgeFinset ≤
      (Fintype.card V / #P.parts : ℕ)) :
    let R : SimpleGraph P.parts :=
      { Adj := fun U₁ U₂ ↦ U₁ ≠ U₂ ∧ G.IsUniform ε_count U₁.1 U₂.1 ∧
          d_min ≤ G.edgeDensity U₁.1 U₂.1
        symm := ⟨fun _ _ ⟨hne, hunif, hdens⟩ ↦
          ⟨hne.symm, hunif.symm, by rwa [G.edgeDensity_comm]⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
    R.CliqueFree (r + 1) := by
  classical
  intro R
  let K := completeEquipartiteGraph (r + 1) t
  intro C hC
  have hC_card : #C = r + 1 := hC.card_eq
  let eC : Fin (r + 1) ≃ C := (Fintype.equivFinOfCardEq (by simp [hC_card])).symm
  let U : Fin (r + 1) → P.parts := fun i ↦ (eC i).1
  have hU_adj : ∀ {i j : Fin (r + 1)}, i ≠ j → R.Adj (U i) (U j) := fun {i j} hij ↦
    hC.isClique (eC i).2 (eC j).2 fun h ↦ hij (eC.injective (Subtype.ext h))
  let Q : Fin (r + 1) × Fin t → Finset V := fun u ↦ (U u.1).1
  have hregQ : ∀ u w : Fin (r + 1) × Fin t, K.Adj u w →
      G.IsSparseRegular ε_count 1 (Q u) (Q w) := by
    intro u w huw
    have hne : u.1 ≠ w.1 := huw
    exact (hU_adj hne).2.1.isSparseRegular_one
  have hcnt := hcount Q hregQ
  have hprod_dens : d_min ^ #K.edgeFinset ≤ ∏ e ∈ K.edgeFinset, G.pairEdgeDensity Q e := by
    calc d_min ^ #K.edgeFinset
        = ∏ _e ∈ K.edgeFinset, d_min := (prod_const _).symm
      _ ≤ ∏ e ∈ K.edgeFinset, G.pairEdgeDensity Q e := by
          gcongr with e he
          induction e using Sym2.ind with | _ u w =>
          rw [mem_edgeFinset, mem_edgeSet] at he
          have hne : u.1 ≠ w.1 := he
          rw [pairEdgeDensity_mk]
          exact (hU_adj hne).2.2
  have hprod_Q_nonneg : 0 ≤ ∏ u : Fin (r + 1) × Fin t, (#(Q u) : ℝ) :=
    Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hcnt_lower : (1 / 2 : ℝ) * d_min ^ #K.edgeFinset *
      (∏ u : Fin (r + 1) × Fin t, (#(Q u) : ℝ)) ≤ (K.partiteCopyCount G Q : ℝ) := by
    have h1 : (∏ u : Fin (r + 1) × Fin t, (#(Q u) : ℝ)) * d_min ^ #K.edgeFinset ≤
        (∏ u : Fin (r + 1) × Fin t, (#(Q u) : ℝ)) *
          ∏ e ∈ K.edgeFinset, G.pairEdgeDensity Q e :=
      mul_le_mul_of_nonneg_left hprod_dens hprod_Q_nonneg
    linarith
  -- Bound the number of non-injective functions in `Fintype.piFinset Q`.
  let m : ℕ := Fintype.card V / #P.parts
  have hm_le_part : ∀ u : Fin (r + 1) × Fin t, m ≤ #(Q u) := fun u ↦
    hP.average_le_card_part (U u.1).2
  have hm_pos : 0 < m := by
    have ht_pos_r : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
    have hm_real : (0 : ℝ) < (m : ℝ) := by
      have hnum : (0 : ℝ) < 4 * ((r + 1 : ℝ) * (t : ℝ)) ^ 2 / d_min ^ #K.edgeFinset := by
        positivity
      exact hnum.trans_le hpart_large
    exact Nat.cast_pos.mp hm_real
  have hQ_nonempty : ∀ u : Fin (r + 1) × Fin t, 0 < #(Q u) := fun u ↦
    hm_pos.trans_le (hm_le_part u)
  -- A non-injective tuple in `piFinset Q` has `x a = x b` for some `a ≠ b`.
  let bad : Finset (Fin (r + 1) × Fin t → V) :=
    (Finset.univ.offDiag).biUnion fun ab ↦
      (Fintype.piFinset Q).filter fun x ↦ x ab.1 = x ab.2
  have hbad_pair : ∀ (a b : Fin (r + 1) × Fin t), a ≠ b →
      ((Fintype.piFinset Q).filter fun x ↦ x a = x b).card * #(Q b) ≤
        ∏ u : Fin (r + 1) × Fin t, #(Q u) := by
    intro a b hab
    rw [← Fintype.card_piFinset, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun p ↦ Function.update p.1 b p.2) ?_ ?_
    · rintro ⟨x, y⟩ hp
      rw [mem_coe, mem_product, mem_filter, Fintype.mem_piFinset] at hp
      rw [mem_coe, Fintype.mem_piFinset]
      intro u
      by_cases hub : u = b
      · subst hub
        simpa [Function.update_self] using hp.2
      · simpa [Function.update_of_ne hub] using hp.1.1 u
    · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
      rw [mem_coe, mem_product, mem_filter] at hp₁ hp₂
      have hy : y₁ = y₂ := by
        have := congrFun hEq b
        simpa [Function.update_self] using this
      have hx_ne : ∀ u ≠ b, x₁ u = x₂ u := fun u hub ↦ by
        have := congrFun hEq u
        simpa [Function.update_of_ne hub] using this
      have hxb : x₁ b = x₂ b := by
        calc x₁ b = x₁ a := hp₁.1.2.symm
          _ = x₂ a := hx_ne a hab
          _ = x₂ b := hp₂.1.2
      exact Prod.ext (funext fun u ↦ if hub : u = b then hub ▸ hxb else hx_ne u hub) hy
  have hbad_pair_real : ∀ (a b : Fin (r + 1) × Fin t), a ≠ b →
      (#((Fintype.piFinset Q).filter fun x ↦ x a = x b) : ℝ) ≤
        (∏ u : Fin (r + 1) × Fin t, (#(Q u) : ℝ)) / (m : ℝ) := by
    intro a b hab
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hQb_pos_r : (0 : ℝ) < (#(Q b) : ℝ) := Nat.cast_pos.mpr (hQ_nonempty b)
    have hmul : (#((Fintype.piFinset Q).filter fun x ↦ x a = x b) : ℝ) * (#(Q b) : ℝ) ≤
        ∏ u : Fin (r + 1) × Fin t, (#(Q u) : ℝ) := by
      exact_mod_cast hbad_pair a b hab
    have hle1 : (#((Fintype.piFinset Q).filter fun x ↦ x a = x b) : ℝ) ≤
        (∏ u : Fin (r + 1) × Fin t, (#(Q u) : ℝ)) / (#(Q b) : ℝ) :=
      (le_div_iff₀ hQb_pos_r).mpr hmul
    have hm_le_Qb : (m : ℝ) ≤ (#(Q b) : ℝ) := Nat.cast_le.mpr (hm_le_part b)
    exact hle1.trans (div_le_div_of_nonneg_left hprod_Q_nonneg hm_pos_r hm_le_Qb)
  have hbad_card : (#bad : ℝ) ≤
      ((r + 1 : ℝ) * (t : ℝ)) ^ 2 * (∏ u : Fin (r + 1) × Fin t, (#(Q u) : ℝ)) / (m : ℝ) := by
    have hbi : (#bad : ℝ) ≤
        ∑ ab ∈ (Finset.univ : Finset (Fin (r + 1) × Fin t)).offDiag,
          (#((Fintype.piFinset Q).filter fun x ↦ x ab.1 = x ab.2) : ℝ) := by
      exact_mod_cast card_biUnion_le
    have hsum_le :
        ∑ ab ∈ (Finset.univ : Finset (Fin (r + 1) × Fin t)).offDiag,
          (#((Fintype.piFinset Q).filter fun x ↦ x ab.1 = x ab.2) : ℝ) ≤
        ∑ _ab ∈ (Finset.univ : Finset (Fin (r + 1) × Fin t)).offDiag,
          (∏ u : Fin (r + 1) × Fin t, (#(Q u) : ℝ)) / (m : ℝ) :=
      Finset.sum_le_sum fun ab hab ↦ hbad_pair_real ab.1 ab.2 (mem_offDiag.mp hab).2.2
    have hoff_card : (#(Finset.univ : Finset (Fin (r + 1) × Fin t)).offDiag : ℝ) ≤
        ((r + 1 : ℝ) * (t : ℝ)) ^ 2 := by
      have hcard_univ : #(Finset.univ : Finset (Fin (r + 1) × Fin t)) = (r + 1) * t := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have hoff : #(Finset.univ : Finset (Fin (r + 1) × Fin t)).offDiag ≤
          ((r + 1) * t) ^ 2 := by
        rw [offDiag_card, hcard_univ, sq]
        exact Nat.sub_le _ _
      exact_mod_cast hoff
    calc (#bad : ℝ)
        ≤ ∑ _ab ∈ (Finset.univ : Finset (Fin (r + 1) × Fin t)).offDiag,
            (∏ u : Fin (r + 1) × Fin t, (#(Q u) : ℝ)) / (m : ℝ) := hbi.trans hsum_le
      _ = (#(Finset.univ : Finset (Fin (r + 1) × Fin t)).offDiag : ℝ) *
            ((∏ u : Fin (r + 1) × Fin t, (#(Q u) : ℝ)) / (m : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((r + 1 : ℝ) * (t : ℝ)) ^ 2 *
            ((∏ u : Fin (r + 1) × Fin t, (#(Q u) : ℝ)) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hoff_card (div_nonneg hprod_Q_nonneg (Nat.cast_nonneg _))
      _ = ((r + 1 : ℝ) * (t : ℝ)) ^ 2 * (∏ u : Fin (r + 1) × Fin t, (#(Q u) : ℝ)) / (m : ℝ) := by
          ring
  have hbad_lt_cnt : (#bad : ℝ) < (K.partiteCopyCount G Q : ℝ) := by
    have hdpow_pos : (0 : ℝ) < d_min ^ #K.edgeFinset := pow_pos hd_min _
    have hm_ge' : 4 * ((r + 1 : ℝ) * (t : ℝ)) ^ 2 ≤ d_min ^ #K.edgeFinset * (m : ℝ) := by
      have := (div_le_iff₀ hdpow_pos).mp hpart_large
      linarith
    have hprod_Q_pos : 0 < ∏ u : Fin (r + 1) × Fin t, (#(Q u) : ℝ) :=
      Finset.prod_pos fun u _ ↦ Nat.cast_pos.mpr (hQ_nonempty u)
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hfrac : ((r + 1 : ℝ) * (t : ℝ)) ^ 2 / (m : ℝ) ≤ (1 / 4 : ℝ) * d_min ^ #K.edgeFinset := by
      rw [div_le_iff₀ hm_pos_r]
      linarith
    have h1 : (#bad : ℝ) ≤ ((1 / 4 : ℝ) * d_min ^ #K.edgeFinset) *
        ∏ u : Fin (r + 1) × Fin t, (#(Q u) : ℝ) := by
      calc (#bad : ℝ)
          ≤ (((r + 1 : ℝ) * (t : ℝ)) ^ 2 / (m : ℝ)) *
              ∏ u : Fin (r + 1) × Fin t, (#(Q u) : ℝ) := by
            linarith [hbad_card, show ((r + 1 : ℝ) * (t : ℝ)) ^ 2 *
                (∏ u, (#(Q u) : ℝ)) / (m : ℝ) =
              (((r + 1 : ℝ) * (t : ℝ)) ^ 2 / (m : ℝ)) * ∏ u, (#(Q u) : ℝ) by ring]
        _ ≤ ((1 / 4 : ℝ) * d_min ^ #K.edgeFinset) *
              ∏ u : Fin (r + 1) × Fin t, (#(Q u) : ℝ) :=
            mul_le_mul_of_nonneg_right hfrac hprod_Q_nonneg
    have h2 : ((1 / 4 : ℝ) * d_min ^ #K.edgeFinset) * ∏ u, (#(Q u) : ℝ) <
        (1 / 2 : ℝ) * d_min ^ #K.edgeFinset * ∏ u, (#(Q u) : ℝ) := by
      have hcoef : (1 / 4 : ℝ) * d_min ^ #K.edgeFinset < (1 / 2 : ℝ) * d_min ^ #K.edgeFinset := by
        linarith
      exact mul_lt_mul_of_pos_right hcoef hprod_Q_pos
    exact (h1.trans_lt h2).trans_le hcnt_lower
  have hbad_lt_nat : #bad < #(K.partiteCopies G Q) := by
    rw [← partiteCopyCount_def]
    exact_mod_cast hbad_lt_cnt
  have hdiff_ne : (K.partiteCopies G Q \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : K.partiteCopies G Q ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact (card_le_card hsub).not_gt hbad_lt_nat
  obtain ⟨x, hx⟩ := hdiff_ne
  rw [mem_sdiff, mem_partiteCopies] at hx
  have hx_inj : Injective x := by
    intro a b hab_eq
    by_contra hab
    apply hx.2
    refine mem_biUnion.mpr ⟨(a, b), mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hab⟩, ?_⟩
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hx.1.1, hab_eq⟩
  have hKG : K ⊑ G := ⟨⟨⟨x, fun {u w} huw ↦ hx.1.2 u w huw⟩, hx_inj⟩⟩
  exact hfree (hHK.trans hKG)

/-- **General Erdős–Simonovits stability theorem (edge-deletion form).** Let `H` be a finite
graph with `χ(H) = r + 1` (`1 ≤ r`). For every `ε > 0`, there exist `δ > 0` and `N : ℕ` such that
every `H`-free finite simple graph `G` on `n ≥ N` vertices with at least
`(1 - 1 / r - δ) * (n² / 2)` edges can be made `r`-colorable by deleting at most `ε * n²` edges. -/
theorem erdos_simonovits_stability_of_chromaticNumber.{u, v}
    {W : Type u} [Finite W] {H : SimpleGraph W} {r : ℕ} (hr : 1 ≤ r)
    (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {V : Type v} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → H.Free G →
      (1 - 1 / (r : ℝ) - δ) * ((Fintype.card V : ℝ) ^ 2 / 2) ≤ (G.edgeFinset.card : ℝ) →
      ∃ E : Finset (Sym2 V), (E : Set (Sym2 V)) ⊆ G.edgeSet ∧
        (E.card : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 ∧
        (G.deleteEdges (E : Set (Sym2 V))).Colorable r := by
  classical
  have : Fintype W := Fintype.ofFinite W
  rcases Nat.eq_or_lt_of_le hr with rfl | hr2
  · exact erdos_simonovits_stability_case_one hχ hε
  -- Now `2 ≤ r`.
  have hr2' : 2 ≤ r := hr2
  let t : ℕ := max 1 (Fintype.card W)
  have ht_pos : 0 < t := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hcol_r1 : H.Colorable (r + 1) := chromaticNumber_le_iff_colorable.mp hχ.le
  have hHK : H ⊑ completeEquipartiteGraph (r + 1) t :=
    isContained_completeEquipartiteGraph_of_colorable_le hcol_r1 (le_max_right _ _)
  let K := completeEquipartiteGraph (r + 1) t
  -- First obtain `δ_T, N_T` from Turán stability at `r` with deletion budget `ε / 4`.
  obtain ⟨δ_T, hδ_T_pos, N_T, hTuran⟩ :=
    exists_deleteEdges_colorable_of_cliqueFree_density hr2' (show (0 : ℝ) < ε / 4 by positivity)
  -- Choose `d_min` small enough for both edge-loss (`ε`) and reduced-graph density (`δ_T`).
  let d_min : ℝ := min (1 / 2) (min (ε / 16) (δ_T / 16))
  have hd_min_pos : 0 < d_min := by positivity
  have hd_min_le_half : d_min ≤ 1 / 2 := min_le_left _ _
  have hd_min_le_one : d_min ≤ 1 := hd_min_le_half.trans (by norm_num)
  have hd_min_le_eps : d_min ≤ ε / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hd_min_le_delta : d_min ≤ δ_T / 16 := (min_le_right _ _).trans (min_le_right _ _)
  let η_count : ℝ := (1 / 2 : ℝ) * d_min ^ #K.edgeFinset
  have hη_count : 0 < η_count := by positivity
  obtain ⟨ε_count, hε_count_pos, _, hcount⟩ :=
    exists_eps_abs_partiteCopyCount_sub_le.{0, v} K hη_count
  -- Choose `ε_loss := min (4 * d_min) (8 * ε_count)` so `ε_loss / 8 ≤ min (d_min / 2) ε_count`
  -- and `ε_loss / 4 ≤ d_min`.
  let ε_loss : ℝ := min (4 * d_min) (8 * ε_count)
  have hε_loss_pos : 0 < ε_loss := by positivity
  let ε_reg : ℝ := ε_loss / 8
  have hε_reg_pos : 0 < ε_reg := by positivity
  have hε_reg_le_count : ε_reg ≤ ε_count := by
    calc ε_reg = ε_loss / 8 := rfl
      _ ≤ (8 * ε_count) / 8 := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ε_count := by ring
  let l : ℕ := max N_T (max 1 ⌈4 / ε_loss⌉₊)
  let M_max : ℕ := SzemerediRegularity.bound ε_reg l
  have hM_max_pos : 0 < M_max := SzemerediRegularity.bound_pos ε_reg l
  -- Lower bound on part size `n / M_max` needed for injective copy extraction and error terms.
  let C_copy : ℕ := ⌈4 * ((r + 1 : ℝ) * (t : ℝ)) ^ 2 / d_min ^ #K.edgeFinset⌉₊
  let C_n : ℕ := max 1 (max ⌈1 / d_min⌉₊ C_copy)
  let N : ℕ := max l (M_max * C_n)
  let δ : ℝ := δ_T / 4
  refine ⟨δ, by positivity, N, fun {V} _ G _ hn hfree hedges ↦ ?_⟩
  let _ : DecidableEq V := Classical.decEq V
  have hn_l : l ≤ Fintype.card V := (le_max_left _ _).trans hn
  have hn_MC : M_max * C_n ≤ Fintype.card V := (le_max_right _ _).trans hn
  have hV_pos : 0 < Fintype.card V :=
    lt_of_lt_of_le (Nat.mul_pos hM_max_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))) hn_MC
  have : Nonempty V := Fintype.card_pos_iff.mp hV_pos
  obtain ⟨P, hP_eq, hP_ge, hP_le, hP_unif⟩ := szemeredi_regularity G hε_reg_pos hn_l
  let M : ℕ := #P.parts
  have hM_pos : 0 < M := lt_of_lt_of_le
    (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 _).trans (le_max_right _ _))) hP_ge
  have hm_ge_Cn : C_n ≤ Fintype.card V / M := by
    rw [Nat.le_div_iff_mul_le hM_pos]
    calc C_n * M = M * C_n := mul_comm _ _
      _ ≤ M_max * C_n := Nat.mul_le_mul_right _ hP_le
      _ ≤ Fintype.card V := hn_MC
  have hpart_large : 4 * ((r + 1 : ℝ) * (t : ℝ)) ^ 2 / d_min ^ #K.edgeFinset ≤
      ((Fintype.card V / M : ℕ) : ℝ) := by
    have h1 : (C_copy : ℝ) ≤ (C_n : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
    have h2 : (C_n : ℝ) ≤ ((Fintype.card V / M : ℕ) : ℝ) := by exact_mod_cast hm_ge_Cn
    exact (Nat.le_ceil _).trans (h1.trans h2)
  have hcount' : ∀ (Q : Fin (r + 1) × Fin t → Finset V),
      (∀ u w : Fin (r + 1) × Fin t, K.Adj u w →
        G.IsSparseRegular ε_count 1 (Q u) (Q w)) →
      (K.partiteCopyCount G Q : ℝ) ≥
        (∏ u, (#(Q u) : ℝ)) * (∏ e ∈ K.edgeFinset, G.pairEdgeDensity Q e) -
          η_count * ∏ u, (#(Q u) : ℝ) := by
    intro Q hreg
    have habs := hcount G Q hreg
    linarith [(abs_le.mp habs).1]
  -- Cluster graph `R` on `P.parts` using `ε_count`-uniformity and density `≥ d_min`.
  let R : SimpleGraph P.parts :=
    { Adj := fun U₁ U₂ ↦ U₁ ≠ U₂ ∧ G.IsUniform ε_count U₁.1 U₂.1 ∧
        d_min ≤ G.edgeDensity U₁.1 U₂.1
      symm := ⟨fun _ _ ⟨hne, hunif, hdens⟩ ↦
        ⟨hne.symm, hunif.symm, by rwa [G.edgeDensity_comm]⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hR_cf : R.CliqueFree (r + 1) :=
    reduced_cliqueFree_of_free_equipartite ht_pos hHK hd_min_pos G hcount' hfree hP_eq hpart_large
  -- Compare edges of `G` with `G_red := G.regularityReduced P ε_reg d_min`.
  let G_red := G.regularityReduced P ε_reg d_min
  have hGred_le : G_red ≤ G := regularityReduced_le
  have hunred_sub :
      (univ ×ˢ univ : Finset (V × V)).filter (fun (x, y) ↦ G.Adj x y ∧ ¬ G_red.Adj x y) ⊆
        (P.nonUniforms G ε_reg).biUnion (fun (U, W) ↦ U ×ˢ W) ∪ P.parts.biUnion offDiag ∪
          (P.sparsePairs G d_min).biUnion fun (U, W) ↦ G.interedges U W := by
    rintro ⟨x, y⟩ hxy_mem
    rw [mem_filter] at hxy_mem
    obtain ⟨_, h, hnot_red⟩ := hxy_mem
    obtain ⟨U, hU, hx⟩ := P.exists_mem (mem_univ x)
    obtain ⟨W, hW, hy⟩ := P.exists_mem (mem_univ y)
    rw [mem_union, mem_union]
    obtain rfl | hUW := eq_or_ne U W
    · exact Or.inl (Or.inr (mem_biUnion.mpr ⟨U, hU, mem_offDiag.mpr ⟨hx, hy, G.ne_of_adj h⟩⟩))
    by_cases h₂ : G.IsUniform ε_reg U W
    · have hlt_d : G.edgeDensity U W < d_min := by
        by_contra hge_d
        push Not at hge_d
        exact hnot_red ⟨h, U, hU, W, hW, hx, hy, hUW, h₂, hge_d⟩
      exact Or.inr (mem_biUnion.mpr ⟨(U, W),
        (P.mk_mem_sparsePairs G U W d_min).mpr ⟨hU, hW, hUW, hlt_d⟩,
        G.mk_mem_interedges_iff.mpr ⟨hx, hy, h⟩⟩)
    · exact Or.inl (Or.inl (mem_biUnion.mpr ⟨(U, W),
        (P.mk_mem_nonUniforms G).mpr ⟨hU, hW, hUW, h₂⟩, mem_product.mpr ⟨hx, hy⟩⟩))
  have hP_ge_loss : 4 / ε_loss ≤ (M : ℝ) := by
    have h1 : 4 / ε_loss ≤ ⌈4 / ε_loss⌉₊ := Nat.le_ceil _
    have h2 : (⌈4 / ε_loss⌉₊ : ℝ) ≤ (l : ℝ) := by
      exact_mod_cast (le_max_right 1 _).trans (le_max_right N_T _)
    have h3 : (l : ℝ) ≤ (M : ℝ) := by exact_mod_cast hP_ge
    exact h1.trans (h2.trans h3)
  have h1_loss : (#((P.nonUniforms G ε_reg).biUnion fun (U, W) ↦ U ×ˢ W) : ℝ) <
      4 * ε_reg * (Fintype.card V : ℝ) ^ 2 := by
    simpa [card_univ] using hP_eq.sum_nonUniforms_lt univ_nonempty hε_reg_pos hP_unif
  have h2_loss : (#(P.parts.biUnion offDiag) : ℝ) ≤ (ε_loss / 2) * (Fintype.card V : ℝ) ^ 2 := by
    simpa [card_univ] using hP_eq.card_biUnion_offDiag_le hε_loss_pos hP_ge_loss
  have h3_loss : (#((P.sparsePairs G d_min).biUnion fun (U, W) ↦ G.interedges U W) : ℝ) ≤
      4 * d_min * (Fintype.card V : ℝ) ^ 2 := by
    simpa [card_univ] using hP_eq.card_interedges_sparsePairs_le (G := G) hd_min_pos.le
  have hunred : (#((univ ×ˢ univ : Finset (V × V)).filter fun (x, y) ↦
      G.Adj x y ∧ ¬ G_red.Adj x y) : ℝ) ≤
      (4 * ε_reg + ε_loss / 2 + 4 * d_min) * (Fintype.card V : ℝ) ^ 2 := by
    have hcard : #((univ ×ˢ univ : Finset (V × V)).filter fun (x, y) ↦
        G.Adj x y ∧ ¬ G_red.Adj x y) ≤
        #((P.nonUniforms G ε_reg).biUnion fun (U, W) ↦ U ×ˢ W) +
          #(P.parts.biUnion offDiag) +
          #((P.sparsePairs G d_min).biUnion fun (U, W) ↦ G.interedges U W) :=
      (card_le_card hunred_sub).trans
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have hcard_r : (#((univ ×ˢ univ : Finset (V × V)).filter fun (x, y) ↦
        G.Adj x y ∧ ¬ G_red.Adj x y) : ℝ) ≤
        (#((P.nonUniforms G ε_reg).biUnion fun (U, W) ↦ U ×ˢ W) : ℝ) +
          (#(P.parts.biUnion offDiag) : ℝ) +
          (#((P.sparsePairs G d_min).biUnion fun (U, W) ↦ G.interedges U W) : ℝ) := by
      exact_mod_cast hcard
    linarith
  have hε_sum : 4 * ε_reg + ε_loss / 2 + 4 * d_min ≤ 8 * d_min := by
    have hloss_le : ε_loss ≤ 4 * d_min := min_le_left _ _
    have hreg_le : ε_reg ≤ d_min / 2 := by
      calc ε_reg = ε_loss / 8 := rfl
        _ ≤ (4 * d_min) / 8 := div_le_div_of_nonneg_right hloss_le (by positivity)
        _ = d_min / 2 := by ring
    linarith
  have hGred_edge_sub : G_red.edgeFinset ⊆ G.edgeFinset :=
    edgeFinset_subset_edgeFinset.mpr hGred_le
  have hdiff_red : (#G.edgeFinset - #G_red.edgeFinset : ℝ) ≤
      4 * d_min * (Fintype.card V : ℝ) ^ 2 := by
    have h2 : 2 * (#G.edgeFinset - #G_red.edgeFinset : ℝ) =
        (#((univ ×ˢ univ : Finset (V × V)).filter fun (x, y) ↦
          G.Adj x y ∧ ¬ G_red.Adj x y) : ℝ) := by
      rw [univ_product_univ, mul_sub, filter_and_not, cast_card_sdiff]
      · norm_cast
        rw [two_mul_card_edgeFinset, two_mul_card_edgeFinset]
      · intro xy hxy
        rw [mem_filter] at hxy ⊢
        exact ⟨hxy.1, hGred_le hxy.2⟩
    have hbound : 2 * (#G.edgeFinset - #G_red.edgeFinset : ℝ) ≤
        8 * d_min * (Fintype.card V : ℝ) ^ 2 := by
      calc 2 * (#G.edgeFinset - #G_red.edgeFinset : ℝ)
          ≤ (4 * ε_reg + ε_loss / 2 + 4 * d_min) * (Fintype.card V : ℝ) ^ 2 := h2 ▸ hunred
        _ ≤ 8 * d_min * (Fintype.card V : ℝ) ^ 2 := by gcongr
    linarith
  let m : ℕ := Fintype.card V / M
  have hm_pos : 0 < m := by
    have hm1 : 1 ≤ C_n := le_max_left _ _
    exact hm1.trans hm_ge_Cn
  have hm_ge_inv : 1 / d_min ≤ (m : ℝ) := by
    have h1 : 1 / d_min ≤ (⌈1 / d_min⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / d_min⌉₊ : ℝ) ≤ (C_n : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
    have h3 : (C_n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_Cn
    exact h1.trans (h2.trans h3)
  have hm1_le_nM : ((m + 1 : ℕ) : ℝ) ≤ (1 + d_min) * ((Fintype.card V : ℝ) / (M : ℝ)) := by
    have hm_le_div : (m : ℝ) ≤ (Fintype.card V : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hM_pos)]
      exact_mod_cast Nat.div_mul_le_self (Fintype.card V) M
    have h1_le_dm : (1 : ℝ) ≤ d_min * (m : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hm_ge_inv hd_min_pos.le
      have hc : d_min * (1 / d_min) = 1 := by field_simp [hd_min_pos.ne']
      linarith
    have h1_le_ddiv : (1 : ℝ) ≤ d_min * ((Fintype.card V : ℝ) / (M : ℝ)) := by
      calc (1 : ℝ) ≤ d_min * (m : ℝ) := h1_le_dm
        _ ≤ d_min * ((Fintype.card V : ℝ) / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hm_le_div hd_min_pos.le
    push_cast
    linarith
  have hGred_to_R : ∀ {x y : V}, G_red.Adj x y →
      ∃ U₁ U₂ : P.parts, x ∈ U₁.1 ∧ y ∈ U₂.1 ∧ R.Adj U₁ U₂ := by
    rintro x y ⟨_, U, hU, W', hW', hx, hy, hUW, hunif, hdens⟩
    refine ⟨⟨U, hU⟩, ⟨W', hW'⟩, hx, hy, ?_⟩
    exact ⟨fun h ↦ hUW (congrArg Subtype.val h), hunif.mono hε_reg_le_count, hdens⟩
  have hGred_le_R : (#G_red.edgeFinset : ℝ) ≤
      (#R.edgeFinset : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 := by
    have h2 : 2 * #G_red.edgeFinset ≤
        2 * (#R.edgeFinset * (m + 1) ^ 2) := by
      have hL : 2 * #G_red.edgeFinset =
          #((univ ×ˢ univ : Finset (V × V)).filter fun p ↦ G_red.Adj p.1 p.2) := by
        rw [univ_product_univ, ← G_red.two_mul_card_edgeFinset]
      have hR_cnt : 2 * #R.edgeFinset =
          #((univ ×ˢ univ : Finset (P.parts × P.parts)).filter fun q ↦ R.Adj q.1 q.2) := by
        rw [univ_product_univ, ← R.two_mul_card_edgeFinset]
      rw [hL, ← mul_assoc, hR_cnt]
      have hsub : (univ ×ˢ univ : Finset (V × V)).filter (fun p ↦ G_red.Adj p.1 p.2) ⊆
          ((univ ×ˢ univ : Finset (P.parts × P.parts)).filter (fun q ↦ R.Adj q.1 q.2)).biUnion
            fun q ↦ q.1.1 ×ˢ q.2.1 := by
        rintro ⟨x, y⟩ hxy
        rw [mem_filter] at hxy
        obtain ⟨U₁, U₂, hx, hy, hR⟩ := hGred_to_R hxy.2
        exact mem_biUnion.mpr ⟨(U₁, U₂),
          mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hR⟩,
          mem_product.mpr ⟨hx, hy⟩⟩
      calc #((univ ×ˢ univ : Finset (V × V)).filter fun p ↦ G_red.Adj p.1 p.2)
          ≤ #(((univ ×ˢ univ : Finset (P.parts × P.parts)).filter (fun q ↦ R.Adj q.1 q.2)).biUnion
              fun q ↦ q.1.1 ×ˢ q.2.1) := card_le_card hsub
        _ ≤ ∑ q ∈ (univ ×ˢ univ : Finset (P.parts × P.parts)).filter (fun q ↦ R.Adj q.1 q.2),
              #(q.1.1 ×ˢ q.2.1) := card_biUnion_le
        _ ≤ ∑ _q ∈ (univ ×ˢ univ : Finset (P.parts × P.parts)).filter (fun q ↦ R.Adj q.1 q.2),
              (m + 1) ^ 2 := by
            refine sum_le_sum fun q _ ↦ ?_
            rw [card_product, sq]
            exact Nat.mul_le_mul (hP_eq.card_part_le_average_add_one q.1.2)
              (hP_eq.card_part_le_average_add_one q.2.2)
        _ = #((univ ×ˢ univ : Finset (P.parts × P.parts)).filter (fun q ↦ R.Adj q.1 q.2)) *
              (m + 1) ^ 2 := by rw [sum_const, smul_eq_mul]
    have hnat : #G_red.edgeFinset ≤ #R.edgeFinset * (m + 1) ^ 2 :=
      Nat.le_of_mul_le_mul_left h2 (by decide : 0 < 2)
    exact_mod_cast hnat
  -- Deduce lower bound on `#R.edgeFinset` to apply Turán stability `hTuran`.
  have hGred_lower : (1 - 1 / (r : ℝ) - δ - 8 * d_min) * ((Fintype.card V : ℝ) ^ 2 / 2) ≤
      (#G_red.edgeFinset : ℝ) := by
    have hn2_nn : 0 ≤ (Fintype.card V : ℝ) ^ 2 := sq_nonneg _
    linarith
  have h1d_sq : (1 + d_min) ^ 2 ≤ 1 + 3 * d_min := by
    have hd2 : d_min * d_min ≤ 1 * d_min := mul_le_mul_of_nonneg_right hd_min_le_one hd_min_pos.le
    linarith [show (1 + d_min) ^ 2 = 1 + 2 * d_min + d_min * d_min by ring]
  have hM_card : Fintype.card P.parts = M := Fintype.card_coe P.parts
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hn_pos_r : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV_pos
  have hR_dens : (1 - 1 / (r : ℝ) - δ_T) * ((Fintype.card P.parts : ℝ) ^ 2 / 2) ≤
      (#R.edgeFinset : ℝ) := by
    have hm1_sq : ((m + 1 : ℕ) : ℝ) ^ 2 ≤
        (1 + 3 * d_min) * ((Fintype.card V : ℝ) ^ 2 / (M : ℝ) ^ 2) := by
      calc ((m + 1 : ℕ) : ℝ) ^ 2
          ≤ ((1 + d_min) * ((Fintype.card V : ℝ) / (M : ℝ))) ^ 2 := by
            gcongr
        _ = (1 + d_min) ^ 2 * ((Fintype.card V : ℝ) ^ 2 / (M : ℝ) ^ 2) := by ring
        _ ≤ (1 + 3 * d_min) * ((Fintype.card V : ℝ) ^ 2 / (M : ℝ) ^ 2) := by
            gcongr
    have hR_mul : (1 - 1 / (r : ℝ) - δ - 8 * d_min) * ((Fintype.card V : ℝ) ^ 2 / 2) ≤
        (#R.edgeFinset : ℝ) * (1 + 3 * d_min) * ((Fintype.card V : ℝ) ^ 2 / (M : ℝ) ^ 2) := by
      have h1 : (#R.edgeFinset : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 ≤
          (#R.edgeFinset : ℝ) * ((1 + 3 * d_min) * ((Fintype.card V : ℝ) ^ 2 / (M : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hm1_sq (Nat.cast_nonneg _)
      linarith [show (#R.edgeFinset : ℝ) *
          ((1 + 3 * d_min) * ((Fintype.card V : ℝ) ^ 2 / (M : ℝ) ^ 2)) =
        (#R.edgeFinset : ℝ) * (1 + 3 * d_min) * ((Fintype.card V : ℝ) ^ 2 / (M : ℝ) ^ 2) by ring]
    have hcoeff : (1 - 1 / (r : ℝ) - δ_T) * (1 + 3 * d_min) ≤
        1 - 1 / (r : ℝ) - δ - 8 * d_min := by
      have h1r_le : 1 - 1 / (r : ℝ) - δ_T ≤ 1 := by
        have : 0 ≤ 1 / (r : ℝ) := by positivity
        linarith
      have hmul3 : (1 - 1 / (r : ℝ) - δ_T) * (3 * d_min) ≤ 3 * d_min := by
        calc (1 - 1 / (r : ℝ) - δ_T) * (3 * d_min)
            ≤ 1 * (3 * d_min) :=
              mul_le_mul_of_nonneg_right h1r_le (by positivity)
          _ = 3 * d_min := one_mul _
      have hexp : (1 - 1 / (r : ℝ) - δ_T) * (1 + 3 * d_min) =
          (1 - 1 / (r : ℝ) - δ_T) + (1 - 1 / (r : ℝ) - δ_T) * (3 * d_min) := by ring
      have hδ_eq : δ = δ_T / 4 := rfl
      linarith [hd_min_le_delta]
    have hclear : (1 - 1 / (r : ℝ) - δ_T) * (1 + 3 * d_min) * ((Fintype.card V : ℝ) ^ 2 / 2) ≤
        (#R.edgeFinset : ℝ) * (1 + 3 * d_min) * ((Fintype.card V : ℝ) ^ 2 / (M : ℝ) ^ 2) :=
      (mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans hR_mul
    have hdiv_13d : (1 - 1 / (r : ℝ) - δ_T) * ((Fintype.card V : ℝ) ^ 2 / 2) ≤
        (#R.edgeFinset : ℝ) * ((Fintype.card V : ℝ) ^ 2 / (M : ℝ) ^ 2) := by
      have hpos : (0 : ℝ) < 1 + 3 * d_min := by positivity
      have hrearr1 :
          (1 - 1 / (r : ℝ) - δ_T) * (1 + 3 * d_min) * ((Fintype.card V : ℝ) ^ 2 / 2) =
            (1 + 3 * d_min) * ((1 - 1 / (r : ℝ) - δ_T) * ((Fintype.card V : ℝ) ^ 2 / 2)) := by
        ring
      have hrearr2 :
          (#R.edgeFinset : ℝ) * (1 + 3 * d_min) * ((Fintype.card V : ℝ) ^ 2 / (M : ℝ) ^ 2) =
            (1 + 3 * d_min) *
              ((#R.edgeFinset : ℝ) * ((Fintype.card V : ℝ) ^ 2 / (M : ℝ) ^ 2)) := by
        ring
      rw [hrearr1, hrearr2] at hclear
      exact le_of_mul_le_mul_left hclear hpos
    have hdiv_n2 : (1 - 1 / (r : ℝ) - δ_T) * ((M : ℝ) ^ 2 / 2) ≤ (#R.edgeFinset : ℝ) := by
      have hn2_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by positivity
      have hmul : (Fintype.card V : ℝ) ^ 2 * ((1 - 1 / (r : ℝ) - δ_T) * ((M : ℝ) ^ 2 / 2)) ≤
          (Fintype.card V : ℝ) ^ 2 * (#R.edgeFinset : ℝ) := by
        have hM2_ne : (M : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hM_pos_r.ne'
        have hmul_M2 := mul_le_mul_of_nonneg_left hdiv_13d (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ 2)
        have hL : (M : ℝ) ^ 2 * ((1 - 1 / (r : ℝ) - δ_T) * ((Fintype.card V : ℝ) ^ 2 / 2)) =
            (Fintype.card V : ℝ) ^ 2 * ((1 - 1 / (r : ℝ) - δ_T) * ((M : ℝ) ^ 2 / 2)) := by ring
        have hR : (M : ℝ) ^ 2 * ((#R.edgeFinset : ℝ) * ((Fintype.card V : ℝ) ^ 2 / (M : ℝ) ^ 2)) =
            (Fintype.card V : ℝ) ^ 2 * (#R.edgeFinset : ℝ) := by
          field_simp [hM2_ne]
        linarith
      exact le_of_mul_le_mul_left hmul hn2_pos
    simpa [hM_card] using hdiv_n2
  have hN_T_le_R : N_T ≤ Fintype.card P.parts := by
    rw [hM_card]
    exact ((le_max_left _ _).trans hP_ge)
  obtain ⟨E_R, hE_R_sub, hE_R_card, hR_col⟩ := hTuran R hN_T_le_R hR_cf hR_dens
  -- Lift `E_R` and unreduced edges back to `G`.
  let E_lift : Finset (Sym2 V) :=
    G_red.edgeFinset.filter fun e ↦
      ∃ U₁ U₂ : P.parts, s(U₁, U₂) ∈ E_R ∧
        Sym2.lift ⟨fun x y ↦ decide (x ∈ U₁.1 ∧ y ∈ U₂.1 ∨ x ∈ U₂.1 ∧ y ∈ U₁.1),
          fun _ _ ↦ by simp [and_comm, or_comm]⟩ e = true
  let E : Finset (Sym2 V) := (G.edgeFinset \ G_red.edgeFinset) ∪ E_lift
  refine ⟨E, ?_, ?_, ?_⟩
  · intro e he
    have he' : e ∈ E := mem_coe.mp he
    rw [← mem_edgeFinset]
    rcases mem_union.mp he' with he1 | he2
    · exact (mem_sdiff.mp he1).1
    · exact hGred_edge_sub (mem_filter.mp he2).1
  · -- Bound `E.card ≤ (ε / 2) * n² + (ε / 4) * (1 + 3 d_min) * n² ≤ ε * n²`.
    have hE_lift_card : (#E_lift : ℝ) ≤ (#E_R : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have h2 : 2 * #E_lift ≤ 2 * #E_R * (m + 1) ^ 2 := by
        have hL : 2 * #E_lift =
            #((univ ×ˢ univ : Finset (V × V)).filter fun p ↦
              G_red.Adj p.1 p.2 ∧ s(p.1, p.2) ∈ E_lift) := by
          have hmap : ∀ p ∈ (univ ×ˢ univ : Finset (V × V)).filter (fun p ↦
              G_red.Adj p.1 p.2 ∧ s(p.1, p.2) ∈ E_lift), s(p.1, p.2) ∈ E_lift := fun _ hp ↦
            (mem_filter.mp hp).2.2
          rw [card_eq_sum_card_fiberwise hmap]
          have hfib : ∀ e ∈ E_lift,
              #(((univ ×ˢ univ : Finset (V × V)).filter fun p ↦
                G_red.Adj p.1 p.2 ∧ s(p.1, p.2) ∈ E_lift).filter fun p ↦
                  s(p.1, p.2) = e) = 2 := by
            intro e he
            induction e using Sym2.ind with | _ a b =>
            have hadj : G_red.Adj a b := G_red.mem_edgeFinset.mp (mem_filter.mp he).1
            have hset : (((univ ×ˢ univ : Finset (V × V)).filter fun p ↦
                G_red.Adj p.1 p.2 ∧ s(p.1, p.2) ∈ E_lift).filter fun p ↦
                  s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
              ext ⟨x, y⟩
              simp only [mem_filter, mem_product, mem_univ, true_and, Sym2.eq_iff,
                mem_insert, mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ⟨_, h⟩; exact h
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨⟨hadj, he⟩, Or.inl ⟨rfl, rfl⟩⟩
                · exact ⟨⟨hadj.symm, by simpa [Sym2.eq_swap] using he⟩, Or.inr ⟨rfl, rfl⟩⟩
            rw [hset, card_pair]
            intro h
            exact hadj.ne (Prod.ext_iff.mp h).1
          rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]
        have hR_pairs : 2 * #E_R =
            #((univ ×ˢ univ : Finset (P.parts × P.parts)).filter fun q ↦
              q.1 ≠ q.2 ∧ s(q.1, q.2) ∈ E_R) := by
          have hmap : ∀ q ∈ (univ ×ˢ univ : Finset (P.parts × P.parts)).filter (fun q ↦
              q.1 ≠ q.2 ∧ s(q.1, q.2) ∈ E_R), s(q.1, q.2) ∈ E_R := fun _ hq ↦
            (mem_filter.mp hq).2.2
          rw [card_eq_sum_card_fiberwise hmap]
          have hfib : ∀ e ∈ E_R,
              #(((univ ×ˢ univ : Finset (P.parts × P.parts)).filter fun q ↦
                q.1 ≠ q.2 ∧ s(q.1, q.2) ∈ E_R).filter fun q ↦
                  s(q.1, q.2) = e) = 2 := by
            intro e he
            induction e using Sym2.ind with | _ U₁ U₂ =>
            have hR_adj : R.Adj U₁ U₂ := R.mem_edgeSet.mp (hE_R_sub (mem_coe.mpr he))
            have hne : U₁ ≠ U₂ := hR_adj.1
            have hset : (((univ ×ˢ univ : Finset (P.parts × P.parts)).filter fun q ↦
                q.1 ≠ q.2 ∧ s(q.1, q.2) ∈ E_R).filter fun q ↦
                  s(q.1, q.2) = s(U₁, U₂)) = {(U₁, U₂), (U₂, U₁)} := by
              ext ⟨A, B⟩
              simp only [mem_filter, mem_product, mem_univ, true_and, Sym2.eq_iff,
                mem_insert, mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ⟨_, h⟩; exact h
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨⟨hne, he⟩, Or.inl ⟨rfl, rfl⟩⟩
                · exact ⟨⟨hne.symm, by simpa [Sym2.eq_swap] using he⟩, Or.inr ⟨rfl, rfl⟩⟩
            rw [hset, card_pair]
            intro h
            exact hne (Prod.ext_iff.mp h).1
          rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]
        rw [hL, hR_pairs]
        have hsub : ((univ ×ˢ univ : Finset (V × V)).filter fun p ↦
            G_red.Adj p.1 p.2 ∧ s(p.1, p.2) ∈ E_lift) ⊆
            ((univ ×ˢ univ : Finset (P.parts × P.parts)).filter fun q ↦
              q.1 ≠ q.2 ∧ s(q.1, q.2) ∈ E_R).biUnion fun q ↦ q.1.1 ×ˢ q.2.1 := by
          rintro ⟨x, y⟩ hxy
          rw [mem_filter] at hxy
          obtain ⟨-, U₁, U₂, hER_mem, hxy_mem⟩ := mem_filter.mp hxy.2.2
          rw [Sym2.lift_mk, decide_eq_true_eq] at hxy_mem
          have hU_ne : U₁ ≠ U₂ := (R.mem_edgeSet.mp (hE_R_sub (mem_coe.mpr hER_mem))).1
          rcases hxy_mem with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · exact mem_biUnion.mpr ⟨(U₁, U₂),
              mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hU_ne, hER_mem⟩,
              mem_product.mpr ⟨hx, hy⟩⟩
          · exact mem_biUnion.mpr ⟨(U₂, U₁),
              mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hU_ne.symm,
                by simpa [Sym2.eq_swap] using hER_mem⟩,
              mem_product.mpr ⟨hx, hy⟩⟩
        calc #((univ ×ˢ univ : Finset (V × V)).filter fun p ↦
              G_red.Adj p.1 p.2 ∧ s(p.1, p.2) ∈ E_lift)
            ≤ #(((univ ×ˢ univ : Finset (P.parts × P.parts)).filter fun q ↦
                q.1 ≠ q.2 ∧ s(q.1, q.2) ∈ E_R).biUnion fun q ↦ q.1.1 ×ˢ q.2.1) :=
              card_le_card hsub
          _ ≤ ∑ q ∈ (univ ×ˢ univ : Finset (P.parts × P.parts)).filter (fun q ↦
                q.1 ≠ q.2 ∧ s(q.1, q.2) ∈ E_R), #(q.1.1 ×ˢ q.2.1) := card_biUnion_le
          _ ≤ ∑ _q ∈ (univ ×ˢ univ : Finset (P.parts × P.parts)).filter (fun q ↦
                q.1 ≠ q.2 ∧ s(q.1, q.2) ∈ E_R), (m + 1) ^ 2 := by
              refine sum_le_sum fun q _ ↦ ?_
              rw [card_product, sq]
              exact Nat.mul_le_mul (hP_eq.card_part_le_average_add_one q.1.2)
                (hP_eq.card_part_le_average_add_one q.2.2)
          _ = #((univ ×ˢ univ : Finset (P.parts × P.parts)).filter fun q ↦
                q.1 ≠ q.2 ∧ s(q.1, q.2) ∈ E_R) * (m + 1) ^ 2 := by
              rw [sum_const, smul_eq_mul]
      have hnat : #E_lift ≤ #E_R * (m + 1) ^ 2 := by
        have h2' : 2 * #E_lift ≤ 2 * (#E_R * (m + 1) ^ 2) := by
          simpa [mul_assoc] using h2
        exact Nat.le_of_mul_le_mul_left h2' (by decide : 0 < 2)
      exact_mod_cast hnat
    have hE_card_le : (#E : ℝ) ≤ (#G.edgeFinset - #G_red.edgeFinset : ℝ) + (#E_lift : ℝ) := by
      have h1 : E.card ≤ (G.edgeFinset \ G_red.edgeFinset).card + E_lift.card := card_union_le _ _
      rw [card_sdiff_of_subset hGred_edge_sub] at h1
      have h1r : (#E : ℝ) ≤
          ((G.edgeFinset.card - G_red.edgeFinset.card : ℕ) : ℝ) + (#E_lift : ℝ) := by
        exact_mod_cast h1
      have hsub : G_red.edgeFinset.card ≤ G.edgeFinset.card := card_le_card hGred_edge_sub
      rw [Nat.cast_sub hsub] at h1r
      exact h1r
    have hm1_sq : ((m + 1 : ℕ) : ℝ) ^ 2 ≤
        (1 + 3 * d_min) * ((Fintype.card V : ℝ) ^ 2 / (M : ℝ) ^ 2) := by
      calc ((m + 1 : ℕ) : ℝ) ^ 2
          ≤ ((1 + d_min) * ((Fintype.card V : ℝ) / (M : ℝ))) ^ 2 := by gcongr
        _ = (1 + d_min) ^ 2 * ((Fintype.card V : ℝ) ^ 2 / (M : ℝ) ^ 2) := by ring
        _ ≤ (1 + 3 * d_min) * ((Fintype.card V : ℝ) ^ 2 / (M : ℝ) ^ 2) := by gcongr
    have hE_lift_n : (#E_lift : ℝ) ≤ (ε / 4) * (1 + 3 * d_min) * (Fintype.card V : ℝ) ^ 2 := by
      have hM2_ne : (M : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hM_pos_r.ne'
      calc (#E_lift : ℝ)
          ≤ (#E_R : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 := hE_lift_card
        _ ≤ ((ε / 4) * (M : ℝ) ^ 2) *
              ((1 + 3 * d_min) * ((Fintype.card V : ℝ) ^ 2 / (M : ℝ) ^ 2)) := by
            gcongr
            simpa [hM_card] using hE_R_card
        _ = (ε / 4) * (1 + 3 * d_min) * (Fintype.card V : ℝ) ^ 2 := by
            field_simp [hM2_ne]
    have h13d_le3 : 1 + 3 * d_min ≤ 3 := by linarith [hd_min_le_half]
    have h4d_le_eps : 4 * d_min ≤ ε / 4 := by linarith [hd_min_le_eps]
    have hcoef_eps : 4 * d_min + (ε / 4) * (1 + 3 * d_min) ≤ ε := by
      have hmul : (ε / 4) * (1 + 3 * d_min) ≤ (ε / 4) * 3 :=
        mul_le_mul_of_nonneg_left h13d_le3 (by positivity)
      linarith
    have h_eps_parts : 4 * d_min * (Fintype.card V : ℝ) ^ 2 +
        (ε / 4) * (1 + 3 * d_min) * (Fintype.card V : ℝ) ^ 2 ≤
        ε * (Fintype.card V : ℝ) ^ 2 := by
      calc 4 * d_min * (Fintype.card V : ℝ) ^ 2 +
            (ε / 4) * (1 + 3 * d_min) * (Fintype.card V : ℝ) ^ 2
          = (4 * d_min + (ε / 4) * (1 + 3 * d_min)) * (Fintype.card V : ℝ) ^ 2 := by ring
        _ ≤ ε * (Fintype.card V : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef_eps (sq_nonneg _)
    linarith
  · -- Lift proper `r`-coloring `C_R` of `R.deleteEdges E_R` to `G.deleteEdges E`.
    obtain ⟨C_R⟩ := hR_col
    refine ⟨Coloring.mk (fun x ↦ C_R ⟨P.part x, P.part_mem.2 (mem_univ x)⟩) ?_⟩
    intro x y hxy
    rw [deleteEdges_adj, mem_coe] at hxy
    have hG_adj : G.Adj x y := hxy.1
    have hnotE : s(x, y) ∉ E := hxy.2
    have hGred_adj : G_red.Adj x y := by
      by_contra hnot_red
      apply hnotE
      exact mem_union_left _ (mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr hG_adj,
        fun hmem ↦ hnot_red (G_red.mem_edgeFinset.mp hmem)⟩)
    obtain ⟨U₁, U₂, hxU₁, hyU₂, hRU⟩ := hGred_to_R hGred_adj
    have hpart_x : P.part x = U₁.1 := P.disjoint.elim_finset (P.part_mem.2 (mem_univ x)) U₁.2 x
      (P.mem_part (mem_univ x)) hxU₁
    have hpart_y : P.part y = U₂.1 := P.disjoint.elim_finset (P.part_mem.2 (mem_univ y)) U₂.2 y
      (P.mem_part (mem_univ y)) hyU₂
    have hpart_x' : (⟨P.part x, P.part_mem.2 (mem_univ x)⟩ : P.parts) = U₁ := Subtype.ext hpart_x
    have hpart_y' : (⟨P.part y, P.part_mem.2 (mem_univ y)⟩ : P.parts) = U₂ := Subtype.ext hpart_y
    rw [hpart_x', hpart_y']
    refine C_R.valid ?_
    rw [deleteEdges_adj, mem_coe]
    refine ⟨hRU, fun hs ↦ hnotE (mem_union_right _ ?_)⟩
    refine mem_filter.mpr ⟨G_red.mem_edgeFinset.mpr hGred_adj, U₁, U₂, hs, ?_⟩
    simp only [Sym2.lift_mk, decide_eq_true_eq]
    exact Or.inl ⟨hxU₁, hyU₂⟩

/-- **General Erdős–Simonovits stability theorem (Turán-number form).** Let `H` be a finite graph
with `χ(H) = r + 1` (`1 ≤ r`). For every `ε > 0`, there exist `δ > 0` and `N : ℕ` such that every
`H`-free finite simple graph `G` on `n ≥ N` vertices with at least `e(T(n, r)) - δ * n²` edges
can be made `r`-colorable by deleting at most `ε * n²` edges. -/
theorem exists_deleteEdges_colorable_of_free_turanNumber
    {W : Type*} [Finite W] {H : SimpleGraph W} {r : ℕ} (hr : 1 ≤ r)
    (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → H.Free G →
      ((turanGraph (Fintype.card V) r).edgeFinset.card : ℝ) -
          δ * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) →
      ∃ E : Finset (Sym2 V), (E : Set (Sym2 V)) ⊆ G.edgeSet ∧
        (E.card : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 ∧
        (G.deleteEdges (E : Set (Sym2 V))).Colorable r := by
  obtain ⟨δ₀, hδ₀_pos, N₀, hstab⟩ :=
    erdos_simonovits_stability_of_chromaticNumber hr hχ hε
  let δ : ℝ := δ₀ / 4
  let N : ℕ := max N₀ ⌈Real.sqrt ((r : ℝ) / (2 * δ₀))⌉₊
  refine ⟨δ, by positivity, N, fun {V} _ G _ hn hfree hedges ↦ ?_⟩
  have hn₀ : N₀ ≤ Fintype.card V := (le_max_left _ _).trans hn
  have hsqrt_le : Real.sqrt ((r : ℝ) / (2 * δ₀)) ≤ (Fintype.card V : ℝ) := by
    have h1 : Real.sqrt ((r : ℝ) / (2 * δ₀)) ≤
        (⌈Real.sqrt ((r : ℝ) / (2 * δ₀))⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.sqrt ((r : ℝ) / (2 * δ₀))⌉₊ : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (le_max_right N₀ _).trans hn
    exact h1.trans h2
  have hr_surplus : (r : ℝ) / 8 ≤ (δ₀ / 4) * (Fintype.card V : ℝ) ^ 2 := by
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ (r : ℝ) / (2 * δ₀) by positivity)
    have hle_sq : (r : ℝ) / (2 * δ₀) ≤ (Fintype.card V : ℝ) ^ 2 := by
      calc (r : ℝ) / (2 * δ₀) = (Real.sqrt ((r : ℝ) / (2 * δ₀))) ^ 2 := hsq.symm
        _ ≤ (Fintype.card V : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    have hmul := mul_le_mul_of_nonneg_left hle_sq (show (0 : ℝ) ≤ δ₀ / 4 by positivity)
    have hcancel : (δ₀ / 4) * ((r : ℝ) / (2 * δ₀)) = (r : ℝ) / 8 := by
      field_simp [hδ₀_pos.ne']
      ring
    linarith
  have hturan := sub_le_card_edgeFinset_turanGraph_real (Fintype.card V) r hr
  have hdens :
      (1 - 1 / (r : ℝ) - δ₀) * ((Fintype.card V : ℝ) ^ 2 / 2) ≤ (G.edgeFinset.card : ℝ) := by
    have hn2_nn : 0 ≤ (Fintype.card V : ℝ) ^ 2 := sq_nonneg _
    dsimp [δ] at hedges
    linarith
  exact hstab G hn₀ hfree hdens

/-- **General Erdős–Simonovits stability theorem (vertex-partition form).** Let `H` be a finite
graph with `χ(H) = r + 1` (`1 ≤ r`). For every `ε > 0`, there exist `δ > 0` and `N : ℕ` such that
every `H`-free finite simple graph `G` on `n ≥ N` vertices with at least
`(1 - 1 / r - δ) * (n² / 2)` edges admits a vertex `r`-coloring `c : V → Fin r` with at most
`ε * n²` monochromatic edges (equivalently, internal edges inside color classes). -/
theorem exists_partition_internal_edges_le_of_free
    {W : Type*} [Finite W] {H : SimpleGraph W} {r : ℕ} (hr : 1 ≤ r)
    (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → H.Free G →
      (1 - 1 / (r : ℝ) - δ) * ((Fintype.card V : ℝ) ^ 2 / 2) ≤ (G.edgeFinset.card : ℝ) →
      ∃ c : V → Fin r,
        ((G.edgeFinset.filter (fun e ↦ Sym2.lift ⟨fun x y ↦ decide (c x = c y),
          fun _ _ ↦ by simp [eq_comm]⟩ e = true)).card : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  classical
  obtain ⟨δ, hδ_pos, N, hstab⟩ :=
    erdos_simonovits_stability_of_chromaticNumber hr hχ hε
  refine ⟨δ, hδ_pos, N, fun {V} _ G _ hn hfree hedges ↦ ?_⟩
  obtain ⟨E, _, hE_card, ⟨C⟩⟩ := hstab G hn hfree hedges
  refine ⟨C, ?_⟩
  have hsub : G.edgeFinset.filter (fun e ↦ Sym2.lift ⟨fun x y ↦ decide (C x = C y),
      fun _ _ ↦ by simp [eq_comm]⟩ e = true) ⊆ E := by
    intro e he
    rw [mem_filter] at he
    induction e using Sym2.ind with | _ x y =>
    simp only [Sym2.lift_mk, decide_eq_true_eq] at he
    by_contra hnot
    have hadj : (G.deleteEdges (E : Set (Sym2 V))).Adj x y :=
      deleteEdges_adj.mpr ⟨G.mem_edgeFinset.mp he.1, by simpa [mem_coe] using hnot⟩
    exact C.valid hadj he.2
  have hcard_le : (G.edgeFinset.filter (fun e ↦ Sym2.lift ⟨fun x y ↦ decide (C x = C y),
      fun _ _ ↦ by simp [eq_comm]⟩ e = true)).card ≤ E.card := card_le_card hsub
  exact (Nat.cast_le.mpr hcard_le).trans hE_card

/-- **General Erdős–Simonovits stability theorem (vertex-partition form, Turán-number threshold).**
Let `H` be a finite graph with `χ(H) = r + 1` (`1 ≤ r`). For every `ε > 0`, there exist `δ > 0`
and `N : ℕ` such that every `H`-free finite simple graph `G` on `n ≥ N` vertices with at least
`e(T(n, r)) - δ * n²` edges admits a vertex `r`-coloring `c : V → Fin r` with at most `ε * n²`
monochromatic edges. -/
theorem exists_partition_internal_edges_le_of_free_turanNumber
    {W : Type*} [Finite W] {H : SimpleGraph W} {r : ℕ} (hr : 1 ≤ r)
    (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → H.Free G →
      ((turanGraph (Fintype.card V) r).edgeFinset.card : ℝ) -
          δ * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) →
      ∃ c : V → Fin r,
        ((G.edgeFinset.filter (fun e ↦ Sym2.lift ⟨fun x y ↦ decide (c x = c y),
          fun _ _ ↦ by simp [eq_comm]⟩ e = true)).card : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  classical
  obtain ⟨δ, hδ_pos, N, hstab⟩ :=
    exists_deleteEdges_colorable_of_free_turanNumber hr hχ hε
  refine ⟨δ, hδ_pos, N, fun {V} _ G _ hn hfree hedges ↦ ?_⟩
  obtain ⟨E, _, hE_card, ⟨C⟩⟩ := hstab G hn hfree hedges
  refine ⟨C, ?_⟩
  have hsub : G.edgeFinset.filter (fun e ↦ Sym2.lift ⟨fun x y ↦ decide (C x = C y),
      fun _ _ ↦ by simp [eq_comm]⟩ e = true) ⊆ E := by
    intro e he
    rw [mem_filter] at he
    induction e using Sym2.ind with | _ x y =>
    simp only [Sym2.lift_mk, decide_eq_true_eq] at he
    by_contra hnot
    have hadj : (G.deleteEdges (E : Set (Sym2 V))).Adj x y :=
      deleteEdges_adj.mpr ⟨G.mem_edgeFinset.mp he.1, by simpa [mem_coe] using hnot⟩
    exact C.valid hadj he.2
  have hcard_le : (G.edgeFinset.filter (fun e ↦ Sym2.lift ⟨fun x y ↦ decide (C x = C y),
      fun _ _ ↦ by simp [eq_comm]⟩ e = true)).card ≤ E.card := card_le_card hsub
  exact (Nat.cast_le.mpr hcard_le).trans hE_card

/-- **Canonical Turán witness for Erdős–Simonovits stability.** For any graph `H` with
`χ(H) = r + 1` (`1 ≤ r`) and any `n : ℕ`, the Turán graph `turanGraph n r` is `H`-free and
already `r`-colorable (so `E = ∅` witnesses stability for every `0 ≤ ε`). -/
theorem turanGraph_satisfies_erdos_simonovits_stability
    {W : Type*} {H : SimpleGraph W} {r : ℕ} (hr : 1 ≤ r)
    (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞)) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    H.Free (turanGraph n r) ∧
      ∃ E : Finset (Sym2 (Fin n)), (E : Set (Sym2 (Fin n))) ⊆ (turanGraph n r).edgeSet ∧
        (E.card : ℝ) ≤ ε * (n : ℝ) ^ 2 ∧
        ((turanGraph n r).deleteEdges (E : Set (Sym2 (Fin n)))).Colorable r := by
  have hcol_T : (turanGraph n r).Colorable r :=
    ⟨Coloring.mk (fun v : Fin n ↦ ⟨v.1 % r, Nat.mod_lt _ hr⟩) fun {u v} huv ↦ by
      rw [turanGraph_adj] at huv
      intro h
      exact huv (congrArg Fin.val h)⟩
  have hfree : H.Free (turanGraph n r) := by
    rintro ⟨f⟩
    have hcol_H : H.Colorable r := hcol_T.of_hom f.toHom
    have hle : H.chromaticNumber ≤ (r : ℕ∞) := hcol_H.chromaticNumber_le
    rw [hχ] at hle
    norm_cast at hle
    omega
  refine ⟨hfree, ∅, by simp, ?_, ?_⟩
  · simpa using mul_nonneg hε (sq_nonneg (n : ℝ))
  · simpa using hcol_T

end ErdosSimonovitsStability

end SimpleGraph
