module

public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenInteriorSplit
public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenOuterSplit

import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.StructuralDecomposition.KuratowskiSeparators
import PaperLib.Combinatorics.StructuralDecomposition.PlanarLensGluing

/-!
# Thomassen's Convex Drawing Theorem and Kuratowski--Fáry Straight-Line Planarity

Combines the interior and outer-boundary vertex-uncontraction theorems (`ThomassenInteriorSplit`
and `ThomassenOuterSplit`) with contractible-edge induction (`PlanarContraction`), $K_4$ base
drawing (`ConvexDrawingGraph`), and the $2$-separator Möbius-lens gluing obstruction
(`KuratowskiSeparators`, `PlanarLensGluing`) to establish:

* `SimpleGraph.exists_convexDrawing_of_isVertexConnected_three`: every finite $3$-vertex-connected
  Wagner-planar simple graph admits a convex straight-line drawing (`ConvexDrawing`).
* `SimpleGraph.exists_straightLine_planarDrawing_of_isKuratowskiPlanar`: given the (Lean with
  standard axioms) Kuratowski-to-Wagner implication, every finite Kuratowski-planar simple graph
  admits a
  straight-line planar drawing in `ℂ`.
-/

@[expose] public section

namespace SimpleGraph

section ThomassenPlanarity

universe u

/-- **Thomassen's Convex Drawing Theorem** (Thomassen 1980): every finite `3`-vertex-connected
Wagner-planar simple graph admits a strictly convex straight-line planar drawing. -/
theorem exists_convexDrawing_of_isVertexConnected_three {V : Type u} [Finite V]
    {G : SimpleGraph V} (h3 : G.IsVertexConnected 3) (hW : G.IsWagnerPlanar) :
    Nonempty (ConvexDrawing G) := by
  suffices h : ∀ (n : ℕ) {W : Type u} [Finite W] (H : SimpleGraph W),
      Nat.card W = n → H.IsVertexConnected 3 → H.IsWagnerPlanar →
      Nonempty (ConvexDrawing H) from h (Nat.card V) G rfl h3 hW
  intro n
  refine Nat.strongRecOn (motive := fun k ↦ ∀ {W : Type u} [Finite W] (H : SimpleGraph W),
      Nat.card W = k → H.IsVertexConnected 3 → H.IsWagnerPlanar →
      Nonempty (ConvexDrawing H)) n fun n ih ↦ ?_
  intro W _ H hn h3H hWH
  have h4 : 4 ≤ Nat.card W := h3H.add_one_le_natCard
  by_cases h5 : 5 ≤ Nat.card W
  · obtain ⟨x, y, hxy, h3c⟩ := exists_contractible_edge_of_isVertexConnected_three h3H h5
    have hWc : (H.contractEdge s(x, y)).IsWagnerPlanar :=
      ⟨fun h5' ↦ hWH.1 (h5'.trans hxy.isMinor_contractEdge),
       fun h33' ↦ hWH.2 (h33'.trans hxy.isMinor_contractEdge)⟩
    have hlt : Nat.card (Quotient (edgeSetoid s(x, y))) < n := by
      have hcard := hxy.natCard_quotient_edgeSetoid_add_one
      omega
    obtain ⟨D⟩ := ih _ hlt (H.contractEdge s(x, y)) rfl h3c hWc
    by_cases hz : contractProj s(x, y) x ∈ D.outer
    · exact convexDrawing_uncontract_outer h3H hWH.isKuratowskiPlanar hxy h3c D hz
    · exact convexDrawing_uncontract_interior h3H hWH.isKuratowskiPlanar hxy h3c D hz
  · have hn4 : Nat.card W = 4 := by omega
    have hadj_all : ∀ u v : W, u ≠ v → H.Adj u v := by
      intro u v huv
      have hdeg : 3 ≤ (H.neighborSet u).ncard := three_le_degree_of_isVertexConnected_three h3H u
      have hsub : H.neighborSet u ⊆ ({u}ᶜ : Set W) := fun w hw hwu ↦
        hw.ne (Set.mem_singleton_iff.mp hwu).symm
      have hcompl_card : ({u}ᶜ : Set W).ncard = 3 := by
        have hunion := Set.ncard_union_eq (s := ({u}ᶜ : Set W)) (t := ({u} : Set W))
          disjoint_compl_left (Set.toFinite _) (Set.toFinite _)
        rw [Set.compl_union_self, Set.ncard_univ, Set.ncard_singleton, hn4] at hunion
        omega
      have heq : H.neighborSet u = ({u}ᶜ : Set W) :=
        Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
      have hv_mem : v ∈ H.neighborSet u := by
        rw [heq]; exact fun h ↦ huv (Set.mem_singleton_iff.mp h).symm
      exact hv_mem
    let e : W ≃ Fin 4 := (Finite.equivFin W).trans (finCongr hn4)
    let eH : H ≃g completeGraph (Fin 4) :=
      { toEquiv := e
        map_rel_iff' := fun {u v} ↦ by
          simp only [completeGraph_eq_top, top_adj, e.injective.ne_iff]
          exact ⟨fun h ↦ hadj_all u v h, fun h ↦ h.ne⟩ }
    exact ⟨ConvexDrawing.ofIso eH ConvexDrawing.k4Base⟩

/-- **Kuratowski--Wagner--Fáry Straight-Line Planarity Theorem** (under standard Lean axioms):
given the
Kuratowski-to-Wagner implication on `Type u`, every finite Kuratowski-planar simple graph admits a
straight-line planar drawing in `ℂ`. -/
theorem exists_straightLine_planarDrawing_of_isKuratowskiPlanar {V : Type u} [Finite V]
    {G : SimpleGraph V}
    (hKW : ∀ {W : Type u} (H : SimpleGraph W), H.IsKuratowskiPlanar → H.IsWagnerPlanar)
    (hG : G.IsKuratowskiPlanar) :
    ∃ ν : V → ℂ, G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) := by
  suffices h : ∀ (n : ℕ) {W : Type u} [Finite W] (H : SimpleGraph W),
      Nat.card W = n → H.IsKuratowskiPlanar →
      ∃ ν : W → ℂ, H.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) from
    h (Nat.card V) G rfl hG
  intro n
  refine Nat.strongRecOn (motive := fun k ↦ ∀ {W : Type u} [Finite W] (H : SimpleGraph W),
      Nat.card W = k → H.IsKuratowskiPlanar →
      ∃ ν : W → ℂ, H.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    n fun n ih ↦ ?_
  intro W _ H hn hHK
  by_cases h4 : Nat.card W ≤ 4
  · let e : W ≃ Fin (Nat.card W) := Finite.equivFin W
    let f : Copy H (completeGraph (Fin 4)) :=
      { toHom :=
          { toFun := fun v ↦ Fin.castLE h4 (e v)
            map_rel' := fun h ↦ (Fin.castLE_injective h4).ne (e.injective.ne h.ne) }
        injective' := (Fin.castLE_injective h4).comp e.injective }
    exact ⟨ConvexDrawing.k4Base.ν ∘ f, ConvexDrawing.k4Base.planar.comap_copy f⟩
  · have h5 : 5 ≤ Nat.card W := by omega
    obtain ⟨M, hHM, hMK, hmax⟩ := exists_maximal_isKuratowskiPlanar hHK
    have h2 : M.IsVertexConnected 2 :=
      isVertexConnected_two_of_maximal_isKuratowskiPlanar hMK (by omega) hmax
    have h3 : M.IsVertexConnected 3 := by
      by_contra hnot3
      rw [isVertexConnected_iff] at hnot3
      push Not at hnot3
      have hcard_enat : (3 : ENat) + 1 ≤ ENat.card W := by
        rw [ENat.card_eq_coe_natCard]
        exact_mod_cast (show 4 ≤ Nat.card W by omega)
      obtain ⟨s, hs_lt, hdisc⟩ := hnot3 hcard_enat
      have hs_ge2 : (2 : ENat) ≤ s.encard := by
        by_contra hlt2
        push Not at hlt2
        exact hdisc ((isVertexConnected_iff.mp h2).2 hlt2)
      have hs_eq2 : s.encard = 2 := by
        have hfin : s.Finite := Set.toFinite s
        rw [← hfin.cast_ncard_eq] at hs_lt hs_ge2 ⊢
        have h1 : s.ncard < 3 := by exact_mod_cast hs_lt
        have h2' : 2 ≤ s.ncard := by exact_mod_cast hs_ge2
        exact_mod_cast (show s.ncard = 2 by omega)
      obtain ⟨x, y, hxy_ne, rfl⟩ := Set.encard_eq_two.mp hs_eq2
      obtain ⟨hxy_adj, A, B, hAne, hBne, hdisj, hxA, hyA, hxB, hyB, hcov, hnoedge⟩ :=
        adj_of_two_separator_of_maximal_isKuratowskiPlanar hMK (by omega) hmax hxy_ne hdisc
      have hcover_set : A ∪ B ∪ ({x, y} : Set W) = Set.univ := by
        ext v
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        rcases hcov v with h | h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have hSA_lt : Nat.card ↥(A ∪ ({x, y} : Set W)) < n := by
        obtain ⟨b₀, hb₀B⟩ := hBne
        have hsub : A ∪ ({x, y} : Set W) ⊂ Set.univ := by
          refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun heq ↦ ?_⟩
          have hb₀ : b₀ ∈ A ∪ ({x, y} : Set W) := heq.symm ▸ Set.mem_univ b₀
          rcases hb₀ with hbA | rfl | rfl
          · exact Set.disjoint_left.mp hdisj hbA hb₀B
          · exact hxB hb₀B
          · exact hyB hb₀B
        rw [Nat.card_coe_set_eq, ← hn, ← Set.ncard_univ]
        exact Set.ncard_lt_ncard hsub (Set.toFinite _)
      have hSB_lt : Nat.card ↥(B ∪ ({x, y} : Set W)) < n := by
        obtain ⟨a₀, ha₀A⟩ := hAne
        have hsub : B ∪ ({x, y} : Set W) ⊂ Set.univ := by
          refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun heq ↦ ?_⟩
          have ha₀ : a₀ ∈ B ∪ ({x, y} : Set W) := heq.symm ▸ Set.mem_univ a₀
          rcases ha₀ with haB | rfl | rfl
          · exact Set.disjoint_left.mp hdisj ha₀A haB
          · exact hxA ha₀A
          · exact hyA ha₀A
        rw [Nat.card_coe_set_eq, ← hn, ← Set.ncard_univ]
        exact Set.ncard_lt_ncard hsub (Set.toFinite _)
      have h1 := ih _ hSA_lt (M.induce (A ∪ {x, y})) rfl
        (hMK.of_isTopologicalMinor (Copy.induce M _).isTopologicalMinor)
      have h2' := ih _ hSB_lt (M.induce (B ∪ {x, y})) rfl
        (hMK.of_isTopologicalMinor (Copy.induce M _).isTopologicalMinor)
      obtain ⟨a, haA, b, hbB, htop⟩ := exists_isTopologicallyPlanar_sup_edge_of_two_separator
        hxy_adj hAne hBne hdisj hxA hyA hxB hyB hcover_set
        (fun a ha b hb hadj ↦ hnoedge hadj ha hb) h1 h2'
      have hab_ne : a ≠ b := fun h ↦ Set.disjoint_left.mp hdisj haA (h ▸ hbB)
      exact hmax a b hab_ne (fun hadj ↦ hnoedge hadj haA hbB) htop.isKuratowskiPlanar
    obtain ⟨D⟩ := exists_convexDrawing_of_isVertexConnected_three h3 (hKW M hMK)
    exact ⟨D.ν, D.planar.mono hHM⟩

end ThomassenPlanarity

end SimpleGraph
