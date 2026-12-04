module

public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber

import Mathlib.Tactic.Linarith

/-!
# Structure of Finite Simple Graphs with Matching Number at Most One

A finite simple graph $G$ on a nonempty vertex type satisfies $\nu(G) \le 1$ if and only if
$G$ has no two vertex-disjoint edges, which holds precisely when either $E(G)$ forms a triangle
on three vertices (with all remaining vertices isolated) or all edges of $G$ share a common vertex
(a star, possibly empty when $E(G) = \emptyset$).

## Main declarations

- `SimpleGraph.matchingNumber_le_one_iff_triangle_or_star`: characterization of finite simple
  graphs on a nonempty vertex type with `G.matchingNumber ≤ 1` as triangles (plus isolated
  vertices) or stars (including edgeless graphs).
- `SimpleGraph.triangleWithIsolatedFin4`,
  `SimpleGraph.matchingNumber_triangleWithIsolatedFin4`,
  `SimpleGraph.edgeFinset_triangleWithIsolatedFin4`,
  `SimpleGraph.not_star_triangleWithIsolatedFin4`: positive triangle-plus-isolated-vertex witness
  on `Fin 4`.
- `SimpleGraph.starFin4`, `SimpleGraph.matchingNumber_starFin4`,
  `SimpleGraph.star_starFin4`, `SimpleGraph.not_triangle_starFin4`: positive star witness on
  `Fin 4`.
- `SimpleGraph.not_matchingNumber_le_one_pathGraph_four`: negative separation witness showing
  `(pathGraph 4).matchingNumber ≤ 1` fails.
-/

@[expose] public section

open Finset

namespace SimpleGraph

section MatchingOne

private lemma two_le_matchingNumber_of_disjoint_edges {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v x y : V} (huv : G.Adj u v) (hxy : G.Adj x y)
    (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) :
    2 ≤ G.matchingNumber := by
  rw [le_matchingNumber_iff, cliqueUnion_two_isContained_iff]
  let f : Fin 2 → V := fun i ↦ if i = 0 then u else x
  let g : Fin 2 → V := fun i ↦ if i = 0 then v else y
  refine ⟨f, g, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [g]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [f, g, huv.ne, huy, hvx.symm, hxy.ne]
  · intro i
    fin_cases i <;> simp [f, g, huv, hxy]

private lemma not_two_le_matchingNumber_of_triangle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b c : V}
    (hE : G.edgeFinset = {s(a, b), s(a, c), s(b, c)}) :
    ¬ 2 ≤ G.matchingNumber := by
  rw [le_matchingNumber_iff, cliqueUnion_two_isContained_iff]
  rintro ⟨f, g, hf, hg, hfg, hadj⟩
  have hmem0 : s(f 0, g 0) ∈ ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 V)) := by
    rw [← hE, mem_edgeFinset]
    exact hadj 0
  have hmem1 : s(f 1, g 1) ∈ ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 V)) := by
    rw [← hE, mem_edgeFinset]
    exact hadj 1
  have mem_tri : ∀ {p q : V}, s(p, q) ∈ ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 V)) →
      p ∈ ({a, b, c} : Finset V) ∧ q ∈ ({a, b, c} : Finset V) := by
    intro p q hpq
    simp only [mem_insert, mem_singleton, Sym2.eq_iff] at hpq ⊢
    rcases hpq with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩
    · exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
  obtain ⟨hf0, hg0⟩ := mem_tri hmem0
  obtain ⟨hf1, hg1⟩ := mem_tri hmem1
  have hsub : ({f 0, g 0, f 1, g 1} : Finset V) ⊆ {a, b, c} := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : #({f 0, g 0, f 1, g 1} : Finset V) = 4 := by
    have h01f : f 0 ≠ f 1 := fun h ↦ absurd (hf h) (by decide)
    have h01g : g 0 ≠ g 1 := fun h ↦ absurd (hg h) (by decide)
    rw [card_insert_of_notMem (by simp [hfg 0 0, h01f, hfg 0 1]),
      card_insert_of_notMem (by simp [h01g, (hfg 1 0).symm]),
      card_pair (hfg 1 1)]
  have hcard3 : #({a, b, c} : Finset V) ≤ 3 := by
    refine (card_insert_le _ _).trans ?_
    refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
    simp
  have hle := card_le_card hsub
  omega

private lemma not_two_le_matchingNumber_of_star {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (hv : ∀ e ∈ G.edgeFinset, v ∈ e) :
    ¬ 2 ≤ G.matchingNumber := by
  rw [le_matchingNumber_iff, cliqueUnion_two_isContained_iff]
  rintro ⟨f, g, hf, hg, hfg, hadj⟩
  have hv0 : v ∈ s(f 0, g 0) := hv _ (mem_edgeFinset.mpr (hadj 0))
  have hv1 : v ∈ s(f 1, g 1) := hv _ (mem_edgeFinset.mpr (hadj 1))
  rw [Sym2.mem_iff] at hv0 hv1
  rcases hv0 with rfl | rfl <;> rcases hv1 with h | h
  · exact absurd (hf h) (by decide)
  · exact hfg 0 1 h
  · exact hfg 1 0 h.symm
  · exact absurd (hg h) (by decide)

private lemma mem_or_mem_of_matchingNumber_le_one {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.matchingNumber ≤ 1)
    {u v x y : V} (huv : G.Adj u v) (hxy : G.Adj x y) :
    u ∈ s(x, y) ∨ v ∈ s(x, y) := by
  by_contra hnone
  push Not at hnone
  rw [Sym2.mem_iff, Sym2.mem_iff] at hnone
  push Not at hnone
  have h2 := two_le_matchingNumber_of_disjoint_edges huv hxy
    hnone.1.1 hnone.1.2 hnone.2.1 hnone.2.2
  omega

/-- A finite simple graph `G` on a nonempty vertex type has `G.matchingNumber ≤ 1` if and only if
either its edge set forms a triangle on three distinct vertices `a, b, c` (with all other vertices
isolated) or all of its edges are incident to a single vertex `v` (a star, including the edgeless
graph). -/
theorem matchingNumber_le_one_iff_triangle_or_star {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] :
    G.matchingNumber ≤ 1 ↔
      (∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        G.edgeFinset = {s(a, b), s(a, c), s(b, c)}) ∨
      (∃ v : V, ∀ e ∈ G.edgeFinset, v ∈ e) := by
  constructor
  · intro hG
    by_cases hE : G.edgeFinset = ∅
    · exact Or.inr ⟨Classical.arbitrary V, fun e he ↦ by simp [hE] at he⟩
    · obtain ⟨e₀, he₀⟩ := nonempty_iff_ne_empty.mpr hE
      induction e₀ using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := mem_edgeFinset.mp he₀
      have hne_uv : u ≠ v := huv.ne
      by_cases hu_star : ∀ e ∈ G.edgeFinset, u ∈ e
      · exact Or.inr ⟨u, hu_star⟩
      · by_cases hv_star : ∀ e ∈ G.edgeFinset, v ∈ e
        · exact Or.inr ⟨v, hv_star⟩
        · push Not at hu_star hv_star
          obtain ⟨e₁, he₁, hu_not⟩ := hu_star
          obtain ⟨e₂, he₂, hv_not⟩ := hv_star
          induction e₁ using Sym2.ind with | _ x₁ y₁ =>
          induction e₂ using Sym2.ind with | _ x₂ y₂ =>
          have hxy₁ : G.Adj x₁ y₁ := mem_edgeFinset.mp he₁
          have hxy₂ : G.Adj x₂ y₂ := mem_edgeFinset.mp he₂
          have hv_mem₁ : v ∈ s(x₁, y₁) := by
            rcases mem_or_mem_of_matchingNumber_le_one hG huv hxy₁ with h | h
            · exact False.elim (hu_not h)
            · exact h
          have hu_mem₂ : u ∈ s(x₂, y₂) := by
            rcases mem_or_mem_of_matchingNumber_le_one hG huv hxy₂ with h | h
            · exact h
            · exact False.elim (hv_not h)
          have exists_other_adj : ∀ {p q r : V}, G.Adj q r → p ∈ s(q, r) →
              ∃ c : V, c ≠ p ∧ G.Adj p c ∧ s(q, r) = s(p, c) := by
            intro p q r hqr hp
            rw [Sym2.mem_iff] at hp
            rcases hp with rfl | rfl
            · exact ⟨r, hqr.ne.symm, hqr, rfl⟩
            · exact ⟨q, hqr.ne, hqr.symm, Sym2.eq_swap⟩
          obtain ⟨c₁, hvc₁, hvc₁_adj, he₁_eq⟩ := exists_other_adj hxy₁ hv_mem₁
          obtain ⟨c₂, huc₂, huc₂_adj, he₂_eq⟩ := exists_other_adj hxy₂ hu_mem₂
          have huc₁ : u ≠ c₁ := by
            intro hEq
            apply hu_not
            rw [he₁_eq, ← hEq]
            exact Sym2.mem_mk_right _ _
          have hvc₂ : v ≠ c₂ := by
            intro hEq
            apply hv_not
            rw [he₂_eq, ← hEq]
            exact Sym2.mem_mk_right _ _
          have hc₁₂ : c₁ = c₂ := by
            by_contra hne_c
            have h2 := two_le_matchingNumber_of_disjoint_edges hvc₁_adj huc₂_adj
              hne_uv.symm hvc₂ huc₁.symm hne_c
            omega
          subst hc₁₂
          refine Or.inl ⟨u, v, c₁, hne_uv, huc₁, hvc₁.symm, ?_⟩
          ext e
          constructor
          · intro he
            induction e using Sym2.ind with | _ x y =>
            have hxy : G.Adj x y := mem_edgeFinset.mp he
            have m₁ := mem_or_mem_of_matchingNumber_le_one hG huv hxy
            have m₂ := mem_or_mem_of_matchingNumber_le_one hG hvc₁_adj hxy
            have m₃ := mem_or_mem_of_matchingNumber_le_one hG huc₂_adj hxy
            rw [Sym2.mem_iff, Sym2.mem_iff] at m₁ m₂ m₃
            have hx_mem : x ∈ ({u, v, c₁} : Finset V) := by
              by_contra hx_not
              simp only [mem_insert, mem_singleton, not_or] at hx_not
              rcases hx_not with ⟨hxu, hxv, hxc⟩
              have m₁' : u = y ∨ v = y := by
                rcases m₁ with (h | h) | (h | h)
                · exact False.elim (hxu h.symm)
                · exact Or.inl h
                · exact False.elim (hxv h.symm)
                · exact Or.inr h
              have m₂' : v = y ∨ c₁ = y := by
                rcases m₂ with (h | h) | (h | h)
                · exact False.elim (hxv h.symm)
                · exact Or.inl h
                · exact False.elim (hxc h.symm)
                · exact Or.inr h
              have m₃' : u = y ∨ c₁ = y := by
                rcases m₃ with (h | h) | (h | h)
                · exact False.elim (hxu h.symm)
                · exact Or.inl h
                · exact False.elim (hxc h.symm)
                · exact Or.inr h
              rcases m₁' with rfl | rfl
              · rcases m₂' with h | h
                · exact hne_uv h.symm
                · exact huc₁ h.symm
              · rcases m₃' with h | h
                · exact hne_uv h
                · exact hvc₁ h
            have hy_mem : y ∈ ({u, v, c₁} : Finset V) := by
              by_contra hy_not
              simp only [mem_insert, mem_singleton, not_or] at hy_not
              rcases hy_not with ⟨hyu, hyv, hyc⟩
              have m₁' : u = x ∨ v = x := by
                rcases m₁ with (h | h) | (h | h)
                · exact Or.inl h
                · exact False.elim (hyu h.symm)
                · exact Or.inr h
                · exact False.elim (hyv h.symm)
              have m₂' : v = x ∨ c₁ = x := by
                rcases m₂ with (h | h) | (h | h)
                · exact Or.inl h
                · exact False.elim (hyv h.symm)
                · exact Or.inr h
                · exact False.elim (hyc h.symm)
              have m₃' : u = x ∨ c₁ = x := by
                rcases m₃ with (h | h) | (h | h)
                · exact Or.inl h
                · exact False.elim (hyu h.symm)
                · exact Or.inr h
                · exact False.elim (hyc h.symm)
              rcases m₁' with rfl | rfl
              · rcases m₂' with h | h
                · exact hne_uv h.symm
                · exact huc₁ h.symm
              · rcases m₃' with h | h
                · exact hne_uv h
                · exact hvc₁ h
            simp only [mem_insert, mem_singleton] at hx_mem hy_mem ⊢
            rcases hx_mem with rfl | rfl | rfl <;> rcases hy_mem with rfl | rfl | rfl
            · exact False.elim (hxy.ne rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl Sym2.eq_swap
            · exact False.elim (hxy.ne rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl Sym2.eq_swap)
            · exact Or.inr (Or.inr Sym2.eq_swap)
            · exact False.elim (hxy.ne rfl)
          · intro he
            simp only [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl | rfl
            · exact mem_edgeFinset.mpr huv
            · exact mem_edgeFinset.mpr huc₂_adj
            · exact mem_edgeFinset.mpr hvc₁_adj
  · rintro (⟨a, b, c, -, -, -, hE⟩ | ⟨v, hv⟩)
    · by_contra hgt
      have h2 : 2 ≤ G.matchingNumber := by omega
      exact not_two_le_matchingNumber_of_triangle hE h2
    · by_contra hgt
      have h2 : 2 ≤ G.matchingNumber := by omega
      exact not_two_le_matchingNumber_of_star hv h2

end MatchingOne

section Witnesses

/-- A triangle on `{0, 1, 2}` together with an isolated vertex `3` on `Fin 4`. -/
def triangleWithIsolatedFin4 : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ u.val < 3 ∧ v.val < 3
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelTriangleWithIsolatedFin4Adj :
    DecidableRel triangleWithIsolatedFin4.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ u.val < 3 ∧ v.val < 3))

/-- `triangleWithIsolatedFin4` has edge finset `{s(0, 1), s(0, 2), s(1, 2)}`. -/
theorem edgeFinset_triangleWithIsolatedFin4 :
    triangleWithIsolatedFin4.edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by
  decide

/-- `triangleWithIsolatedFin4` has matching number `1`. -/
theorem matchingNumber_triangleWithIsolatedFin4 :
    triangleWithIsolatedFin4.matchingNumber = 1 := by
  refine le_antisymm ?_ ?_
  · exact (matchingNumber_le_one_iff_triangle_or_star triangleWithIsolatedFin4).mpr
      (Or.inl ⟨0, 1, 2, by decide, by decide, by decide, edgeFinset_triangleWithIsolatedFin4⟩)
  · exact matchingNumber_pos_iff.mpr (ne_bot_iff_exists_adj.mpr ⟨0, 1, by decide⟩)

/-- `triangleWithIsolatedFin4` is not a star: no single vertex belongs to all three edges. -/
theorem not_star_triangleWithIsolatedFin4 :
    ¬ ∃ v : Fin 4, ∀ e ∈ triangleWithIsolatedFin4.edgeFinset, v ∈ e := by
  decide

/-- A `4`-vertex star centered at `0` on `Fin 4`. -/
def starFin4 : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ (u = 0 ∨ v = 0)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelStarFin4Adj : DecidableRel starFin4.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (u = 0 ∨ v = 0)))

/-- Every edge of `starFin4` contains the center vertex `0`. -/
theorem star_starFin4 : ∀ e ∈ starFin4.edgeFinset, (0 : Fin 4) ∈ e := by
  decide

/-- `starFin4` has matching number `1`. -/
theorem matchingNumber_starFin4 : starFin4.matchingNumber = 1 := by
  refine le_antisymm ?_ ?_
  · exact (matchingNumber_le_one_iff_triangle_or_star starFin4).mpr
      (Or.inr ⟨0, star_starFin4⟩)
  · exact matchingNumber_pos_iff.mpr (ne_bot_iff_exists_adj.mpr ⟨0, 1, by decide⟩)

/-- `starFin4` is not a triangle. -/
theorem not_triangle_starFin4 :
    ¬ ∃ a b c : Fin 4, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      starFin4.edgeFinset = {s(a, b), s(a, c), s(b, c)} := by
  decide

/-- Negative witness: `pathGraph 4` does not have matching number at most `1`. -/
theorem not_matchingNumber_le_one_pathGraph_four : ¬ (pathGraph 4).matchingNumber ≤ 1 := by
  rw [matchingNumber_pathGraph_four]
  decide

end Witnesses

end SimpleGraph
