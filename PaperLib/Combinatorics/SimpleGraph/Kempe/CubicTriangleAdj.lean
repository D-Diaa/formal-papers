module

public import PaperLib.Combinatorics.SimpleGraph.Kempe.CubicGallaiStar
public import Mathlib.Combinatorics.SimpleGraph.Prod

import PaperLib.Combinatorics.SimpleGraph.Kempe.BlockList

/-!
# Triangle-in-Side Swappability: Adjacent External Neighbors

Helpers and the adjacent-external-neighbor case (Subcase 5a.2) for the triangle-in-side
reduction in the Feghali–Johnson–Paulusma (2017) cubic Kempe-equivalence theorem.

## Main declarations

- **Reusable triangle and coloring helpers**:
  `PaperLib.SimpleGraph.Kempe.third_neighbor_of_cubic`,
  `PaperLib.SimpleGraph.Kempe.listKempeEquiv_of_swap_closed_set`,
  `PaperLib.SimpleGraph.Kempe.isListSwappable_const_three_of_triangle_jump`,
  `PaperLib.SimpleGraph.Kempe.hasListColoring_const_three_induce_compl`,
  `PaperLib.SimpleGraph.Kempe.exists_coloring_ne_pair_induce_compl`.
- **Adjacent external neighbor case**:
  `PaperLib.SimpleGraph.Kempe.isListSwappable_const_three_of_triangle_adj_y'z'`.

## References

- C. Feghali, M. Johnson, and D. Paulusma, "Kempe equivalence of colourings of cubic graphs",
  *European J. Combin.* **59** (2017), 1–10.
-/

public section

open scoped Finset
open SimpleGraph

namespace PaperLib.SimpleGraph.Kempe

variable {V : Type*}

/-! ### 1. Reusable Triangle, Kempe-Swap, and Precoloring Helpers -/

/-- In a `3`-regular graph, any vertex `u` with two distinct neighbors `a, b` has a unique third
neighbor `c` such that `G.neighborFinset u = {a, b, c}`. -/
theorem third_neighbor_of_cubic [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {u a b : V}
    (hua : G.Adj u a) (hub : G.Adj u b) (hab : a ≠ b) :
    ∃ c : V, G.Adj u c ∧ c ≠ a ∧ c ≠ b ∧ G.neighborFinset u = {a, b, c} := by
  have hpos : 0 < (((G.neighborFinset u).erase a).erase b).card := by
    rw [Finset.card_erase_of_mem
        (Finset.mem_erase.mpr ⟨hab.symm, (mem_neighborFinset G _ _).mpr hub⟩),
      Finset.card_erase_of_mem ((mem_neighborFinset G _ _).mpr hua),
      card_neighborFinset_eq_degree, hreg u]
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1
  have huc : G.Adj u c :=
    (mem_neighborFinset G _ _).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
  refine ⟨c, huc, hca, hcb, ?_⟩
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset u := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    exacts [(mem_neighborFinset G _ _).mpr hua, (mem_neighborFinset G _ _).mpr hub,
      (mem_neighborFinset G _ _).mpr huc]
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [card_neighborFinset_eq_degree, hreg u,
    Finset.card_insert_of_notMem (by simp [hab, hca.symm]), Finset.card_pair hcb.symm]

/-- Performing a single `(a, b)`-Kempe swap on a connected set `S` whose vertices all have colors
in `{a, b}` and whose boundary vertices outside `S` all avoid `{a, b}` swaps colors on `S` and
fixes all vertices outside `S`. -/
theorem listKempeEquiv_of_swap_closed_set {G : SimpleGraph V}
    {c : G.Coloring ℕ} (hc : c.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)))
    {a b : ℕ} (ha : a ∈ ({0, 1, 2} : Finset ℕ)) (hb : b ∈ ({0, 1, 2} : Finset ℕ))
    {S : Set V} {u₀ : V} (hu₀ : u₀ ∈ S) (hSconn : (G.induce S).Connected)
    (hScol : ∀ v ∈ S, c v = a ∨ c v = b)
    (hSclosed : ∀ v ∈ S, ∀ w, G.Adj v w → w ∉ S → c w ≠ a ∧ c w ≠ b) :
    ∃ c' : G.Coloring ℕ, c'.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)) ∧
      G.ListKempeEquiv (fun _ ↦ ({0, 1, 2} : Finset ℕ)) c c' ∧
      (∀ v ∈ S, c' v = Equiv.swap a b (c v)) ∧
      (∀ v ∉ S, c' v = c v) := by
  classical
  have hcomp_eq : c.kempeComponent a b u₀ = S := by
    ext v; constructor
    · intro hv
      obtain ⟨_, _, ⟨p⟩⟩ := Coloring.mem_kempeComponent_iff.mp hv
      suffices ∀ {x y : {t : V | c t = a ∨ c t = b}}
          (q : (G.induce {t : V | c t = a ∨ c t = b}).Walk x y), x.1 ∈ S → y.1 ∈ S from
        this p hu₀
      intro x y q; induction q with
      | nil => exact id
      | @cons x m _ hadj _ ih =>
        intro hxS
        have hmS : m.1 ∈ S := by
          by_contra hm
          have hcl := hSclosed x.1 hxS m.1 hadj hm
          exact m.2.elim hcl.1 hcl.2
        exact ih hmS
    · intro hvS
      obtain ⟨p⟩ := hSconn ⟨u₀, hu₀⟩ ⟨v, hvS⟩
      suffices ∀ {x y : S} (q : (G.induce S).Walk x y),
          x.1 ∈ c.kempeComponent a b u₀ → y.1 ∈ c.kempeComponent a b u₀ from
        this p (Coloring.mem_kempeComponent_self_iff.mpr (hScol u₀ hu₀))
      intro x y q; induction q with
      | nil => exact id
      | @cons x m _ hadj _ ih =>
        intro hx
        exact ih (c.kempeComponent_adj_mem hx hadj (hScol m.1 m.2))
  let c' : G.Coloring ℕ := c.kempeSwap a b u₀
  have hc'_in : ∀ v ∈ S, c' v = Equiv.swap a b (c v) := fun v hv ↦ by
    dsimp only [c']
    rw [c.kempeSwap_apply_of_mem_swap (hcomp_eq ▸ hv)]
  have hc'_out : ∀ v ∉ S, c' v = c v := fun v hv ↦ by
    dsimp only [c']
    rw [c.kempeSwap_apply_of_notMem (hcomp_eq ▸ hv)]
  have hc'L : c'.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := fun v ↦ by
    by_cases hv : v ∈ S
    · rw [hc'_in v hv]
      rcases hScol v hv with h | h <;> rw [h]
      · simpa using hb
      · simpa using ha
    · rw [hc'_out v hv]; exact hc v
  exact ⟨c', hc'L, ListKempeEquiv.of_kempeSwap hc hc'L, hc'_in, hc'_out⟩

/-- **One-jump triangle mixing**: given a triangle `{x, y, z}` with external neighbor `x'` of `x`
such that `G - {x', y}` and `G - {x', z}` are connected, producing a single Kempe-equivalent
pair `(c₁, c₂)` of `{0, 1, 2}`-colorings with `c₁ x' = c₁ y` and `c₂ x' = c₂ z` implies `G` is
`{0, 1, 2}`-list swappable. -/
theorem isListSwappable_const_three_of_triangle_jump [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {x y z x' : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hxx' : G.Adj x x') (hx'y : x' ≠ y) (hx'z : x' ≠ z)
    (hnx'y : ¬ G.Adj x' y) (hnx'z : ¬ G.Adj x' z)
    (hc1 : (G.induce ({x', y}ᶜ : Set V)).Connected)
    (hc2 : (G.induce ({x', z}ᶜ : Set V)).Connected)
    {c₁ c₂ : G.Coloring ℕ}
    (hc₁ : c₁.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)))
    (hc₂ : c₂.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)))
    (h1 : c₁ x' = c₁ y) (h2 : c₂ x' = c₂ z)
    (hjump : G.ListKempeEquiv (fun _ ↦ ({0, 1, 2} : Finset ℕ)) c₁ c₂) :
    G.IsListSwappable (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := by
  have hall : ∀ c : G.Coloring ℕ, c.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)) →
      G.ListKempeEquiv (fun _ ↦ ({0, 1, 2} : Finset ℕ)) c c₁ := fun c hc ↦ by
    have hcx := hc x; have hcy := hc y; have hcz := hc z; have hcx' := hc x'
    have h1' := c.valid hxy; have h2' := c.valid hxz
    have h3' := c.valid hyz; have h4' := c.valid hxx'
    have hcase : c x' = c y ∨ c x' = c z := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcx hcy hcz hcx'; omega
    rcases hcase with h | h
    · exact listMixes_eq_of_common_neighbor_const_three hx'y hc1 hxx' hxy hnx'y
        (fun w ↦ (hreg w).le) c ⟨hc, h⟩ c₁ ⟨hc₁, h1⟩
    · exact (listMixes_eq_of_common_neighbor_const_three hx'z hc2 hxx' hxz hnx'z
        (fun w ↦ (hreg w).le) c ⟨hc, h⟩ c₂ ⟨hc₂, h2⟩).trans hjump.symm
  exact isListSwappable_iff.mpr
    ⟨⟨c₁, hc₁⟩, fun d₁ d₂ hd₁ hd₂ ↦ (hall d₁ hd₁).trans (hall d₂ hd₂).symm⟩

private lemma connected_induce_reachable {W : Type*} (H : SimpleGraph W) (v₀ : W) :
    (H.induce {u | H.Reachable v₀ u}).Connected := by
  classical
  let K : Set W := {u | H.Reachable v₀ u}
  have : Nonempty K := ⟨⟨v₀, Reachable.refl _⟩⟩
  exact Connected.mk fun a b ↦ by
    have hto : ∀ u : K, (H.induce K).Reachable ⟨v₀, Reachable.refl _⟩ u := fun u ↦ by
      obtain ⟨p⟩ := u.2; exact ⟨p.induce K fun t ht ↦ ⟨p.takeUntil t ht⟩⟩
    exact (hto a).symm.trans (hto b)

/-- Deleting any nonempty vertex set `X` from a finite connected `3`-regular graph leaves a
`{0, 1, 2}`-list colorable induced subgraph. -/
theorem hasListColoring_const_three_induce_compl [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    {X : Set V} (hXne : X.Nonempty) :
    (G.induce (Xᶜ : Set V)).HasListColoring (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := by
  classical
  let H := G.induce (Xᶜ : Set V)
  refine hasListColoring_of_forall_component fun v₀ ↦ ?_
  let K : Set (Xᶜ : Set V) := {u | H.Reachable v₀ u}
  let HC := H.induce K
  have hHC_conn : HC.Connected := connected_induce_reachable H v₀
  have hdeg_le : ∀ u : K, HC.degree u ≤ 3 := fun u ↦ by
    have hsub : (HC.neighborFinset u).image (fun w ↦ w.1.1) ⊆ G.neighborFinset u.1.1 := by
      intro z hz; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      exact (mem_neighborFinset G _ _).mpr ((mem_neighborFinset HC _ _).mp hw)
    calc HC.degree u = ((HC.neighborFinset u).image (fun w ↦ w.1.1)).card := by
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (Subtype.ext h)),
            card_neighborFinset_eq_degree]
      _ ≤ (G.neighborFinset u.1.1).card := Finset.card_le_card hsub
      _ = 3 := by rw [card_neighborFinset_eq_degree, hreg u.1.1]
  have hex_lt : ∃ u : K, HC.degree u < ({0, 1, 2} : Finset ℕ).card := by
    obtain ⟨x₀, hx₀⟩ := hXne
    obtain ⟨p⟩ := hconn v₀.1 x₀
    have hex_edge : ∃ u : K, ∃ w ∈ X, G.Adj u.1.1 w := by
      suffices ∀ {a b : V} (q : G.Walk a b),
          (∃ u : K, u.1.1 = a) → b ∈ X → ∃ u : K, ∃ w ∈ X, G.Adj u.1.1 w from
        this p ⟨⟨v₀, Reachable.refl _⟩, rfl⟩ hx₀
      intro a b q; induction q with
      | nil => rintro ⟨u, rfl⟩ hb; exact (u.1.2 hb).elim
      | @cons a m _ hadj _ ih =>
        rintro ⟨u, rfl⟩ hb
        by_cases hmX : m ∈ X
        · exact ⟨u, m, hmX, hadj⟩
        · exact ih ⟨⟨⟨m, hmX⟩,
            u.2.trans (Adj.reachable (show H.Adj u.1 ⟨m, hmX⟩ from hadj))⟩, rfl⟩ hb
    obtain ⟨u, w, hwX, huw⟩ := hex_edge
    refine ⟨u, ?_⟩
    have hsub :
        (HC.neighborFinset u).image (fun z ↦ z.1.1) ⊆ (G.neighborFinset u.1.1).erase w := by
      intro z hz; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_erase.mpr ⟨fun h ↦ t.1.2 (h ▸ hwX),
        (mem_neighborFinset G _ _).mpr ((mem_neighborFinset HC _ _).mp ht)⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (Subtype.ext h)),
      card_neighborFinset_eq_degree,
      Finset.card_erase_of_mem ((mem_neighborFinset G _ _).mpr huw),
      card_neighborFinset_eq_degree, hreg u.1.1] at hle
    have hc3 : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
    omega
  exact hasListColoring_of_connected_of_exists_degree_lt hHC_conn
    (isSupervalent_iff.mpr fun u ↦ by
      have hc3 : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
      exact (hdeg_le u).trans hc3.ge)
    hex_lt

/-- In a finite connected `3`-regular diamond-free graph `G`, deleting a set `X` leaves a
`{0, 1, 2}`-coloring of `G - X` giving distinct colors to any two vertices `p ≠ q` outside `X`
that each have at least one neighbor in `X`. -/
theorem exists_coloring_ne_pair_induce_compl [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (hdiam : ∀ u v x y, u ≠ v → G.Adj x y → G.Adj u x → G.Adj u y →
      G.Adj v x → G.Adj v y → False)
    {X : Finset V} {p q : V} (hpX : p ∉ X) (hqX : q ∉ X) (hpq : p ≠ q)
    (hp_adj : ∃ x ∈ X, G.Adj p x) (hq_adj : ∃ x ∈ X, G.Adj q x) :
    ∃ c : (G.induce ((X : Set V)ᶜ)).Coloring ℕ,
      c.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)) ∧
      c ⟨p, hpX⟩ ≠ c ⟨q, hqX⟩ := by
  classical
  by_cases hadjpq : G.Adj p q
  · obtain ⟨x₀, hx₀, _⟩ := hp_adj
    obtain ⟨c, hc⟩ := hasListColoring_const_three_induce_compl hconn hreg ⟨x₀, hx₀⟩
    exact ⟨c, hc,
      c.valid (show (G.induce ((X : Set V)ᶜ)).Adj ⟨p, hpX⟩ ⟨q, hqX⟩ from hadjpq)⟩
  · let X' : Finset V := insert p X
    let H' := G.induce ((X' : Set V)ᶜ)
    let L' : ((X' : Set V)ᶜ : Set V) → Finset ℕ := fun u ↦
      if u.1 = q ∨ G.Adj u.1 p then {1, 2} else {0, 1, 2}
    have hH'_col : H'.HasListColoring L' := by
      refine hasListColoring_of_forall_component fun v₀ ↦ ?_
      let K : Set ((X' : Set V)ᶜ : Set V) := {u | H'.Reachable v₀ u}
      let HC := H'.induce K
      let LC : K → Finset ℕ := fun u ↦ L' u.1
      have hHC_conn : HC.Connected := by
        have : Nonempty K := ⟨⟨v₀, Reachable.refl _⟩⟩
        exact Connected.mk fun a b ↦ by
          have hto : ∀ u : K, HC.Reachable ⟨v₀, Reachable.refl _⟩ u := fun u ↦ by
            obtain ⟨r⟩ := u.2; exact ⟨r.induce K fun t ht ↦ ⟨r.takeUntil t ht⟩⟩
          exact (hto a).symm.trans (hto b)
      have hdeg_le : ∀ u : K, HC.degree u ≤ 3 := fun u ↦ by
        have hsub : (HC.neighborFinset u).image (fun w ↦ w.1.1) ⊆ G.neighborFinset u.1.1 := by
          intro z hz; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
          exact (mem_neighborFinset G _ _).mpr ((mem_neighborFinset HC _ _).mp hw)
        calc HC.degree u = ((HC.neighborFinset u).image (fun w ↦ w.1.1)).card := by
              rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (Subtype.ext h)),
                card_neighborFinset_eq_degree]
          _ ≤ (G.neighborFinset u.1.1).card := Finset.card_le_card hsub
          _ = 3 := by rw [card_neighborFinset_eq_degree, hreg u.1.1]
      have hdeg_le2_of_adj :
          ∀ (u : K) (w : V), w ∈ X' → G.Adj u.1.1 w → HC.degree u ≤ 2 := by
        intro u w hwX' huw
        have hsub : (HC.neighborFinset u).image (fun z ↦ z.1.1) ⊆
            (G.neighborFinset u.1.1).erase w := by
          intro z hz; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
          exact Finset.mem_erase.mpr ⟨fun h ↦ t.1.2 (h ▸ hwX'),
            (mem_neighborFinset G _ _).mpr ((mem_neighborFinset HC _ _).mp ht)⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (Subtype.ext h)),
          card_neighborFinset_eq_degree,
          Finset.card_erase_of_mem ((mem_neighborFinset G _ _).mpr huw),
          card_neighborFinset_eq_degree, hreg u.1.1] at hle
        omega
      have hsup : HC.IsSupervalent LC := isSupervalent_iff.mpr fun u ↦ by
        dsimp only [LC, L']
        by_cases hcond : u.1.1 = q ∨ G.Adj u.1.1 p
        · simp only [hcond, ↓reduceIte]
          have h2 : HC.degree u ≤ 2 := by
            rcases hcond with hq | hp
            · obtain ⟨xq, hxqX, hqadj⟩ := hq_adj
              exact hdeg_le2_of_adj u xq (Finset.mem_insert_of_mem hxqX) (hq ▸ hqadj)
            · exact hdeg_le2_of_adj u p (Finset.mem_insert_self p X) hp
          have hc2 : ({1, 2} : Finset ℕ).card = 2 := by decide
          omega
        · simp only [hcond, ↓reduceIte]
          have hc3 : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
          exact (hdeg_le u).trans hc3.ge
      by_contra hncol
      obtain ⟨hcard_eq, hHC_gt, _⟩ :=
        (not_hasListColoring_iff_of_isSupervalent hHC_conn hsup).mp hncol
      have hdeg_ge : ∀ u : K, 2 ≤ HC.degree u := fun u ↦ by
        rw [← hcard_eq u]; dsimp only [LC, L']; split_ifs <;> decide
      have hex2 : ∃ u : K, HC.degree u = 2 := by
        obtain ⟨r⟩ := hconn v₀.1 p
        have hex_edge : ∃ u : K, ∃ w ∈ X', G.Adj u.1.1 w := by
          suffices ∀ {a b : V} (s : G.Walk a b),
              (∃ u : K, u.1.1 = a) → b ∈ X' → ∃ u : K, ∃ w ∈ X', G.Adj u.1.1 w from
            this r ⟨⟨v₀, Reachable.refl _⟩, rfl⟩ (Finset.mem_insert_self p X)
          intro a b s; induction s with
          | nil => rintro ⟨u, rfl⟩ hb; exact (u.1.2 hb).elim
          | @cons a m _ hadj _ ih =>
            rintro ⟨u, rfl⟩ hb
            by_cases hmX' : m ∈ X'
            · exact ⟨u, m, hmX', hadj⟩
            · exact ih ⟨⟨⟨m, hmX'⟩,
                u.2.trans (Adj.reachable (show H'.Adj u.1 ⟨m, hmX'⟩ from hadj))⟩, rfl⟩ hb
        obtain ⟨u, w, hwX', huw⟩ := hex_edge
        have := hdeg_le2_of_adj u w hwX' huw; have := hdeg_ge u; exact ⟨u, by omega⟩
      let Q : Finset K := Finset.univ.filter fun u : K ↦ HC.degree u = 2
      let T : Finset V := insert q ((G.neighborFinset p) \ X)
      have hQ_sub : Q.image (fun u : K ↦ u.1.1) ⊆ T := by
        intro z hz; obtain ⟨u, huQ, rfl⟩ := Finset.mem_image.mp hz
        have hd2 : HC.degree u = 2 := (Finset.mem_filter.mp huQ).2
        have hlc2 : (LC u).card = 2 := (hcard_eq u).trans hd2
        have hcond : u.1.1 = q ∨ G.Adj u.1.1 p := by
          by_contra hc
          dsimp only [LC, L'] at hlc2; simp only [hc, ↓reduceIte] at hlc2
          exact absurd hlc2 (by decide)
        rcases hcond with hq | hp
        · exact hq ▸ Finset.mem_insert_self q _
        · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
            ⟨(mem_neighborFinset G _ _).mpr hp.symm,
              fun hx ↦ u.1.2 (Finset.mem_insert_of_mem hx)⟩)
      have hNp_le : ((G.neighborFinset p) \ X).card ≤ 2 := by
        obtain ⟨xp, hxpX, hpadj⟩ := hp_adj
        have hsub : (G.neighborFinset p) \ X ⊆ (G.neighborFinset p).erase xp := fun w hw ↦ by
          obtain ⟨hwN, hwX⟩ := Finset.mem_sdiff.mp hw
          exact Finset.mem_erase.mpr ⟨fun h ↦ hwX (h ▸ hxpX), hwN⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem ((mem_neighborFinset G _ _).mpr hpadj),
          card_neighborFinset_eq_degree, hreg p] at hle
        omega
      have hT_le : T.card ≤ 3 := (Finset.card_insert_le _ _).trans (by omega)
      have hQ_le : Q.card ≤ 3 := by
        rw [← Finset.card_image_of_injective Q (fun _ _ h ↦ Subtype.ext (Subtype.ext h))]
        exact (Finset.card_le_card hQ_sub).trans hT_le
      rcases gallaiTree_deg2_dichotomy hHC_gt hdeg_ge hdeg_le hex2 with
        ⟨_, hreg2, _, hge3⟩ |
        ⟨B₁, B₂, c₁, c₂, hdisj, _, _, hc₁, hc₂, _, _, _, hge1, _, hge2, hd1, hd2⟩
      · have hQ_univ : Q = Finset.univ := Finset.filter_true_of_mem fun u _ ↦ hreg2 u
        have hcardK : Fintype.card K = 3 := by
          rw [hQ_univ, Finset.card_univ] at hQ_le; omega
        have hQ_eq3 : Q.card = 3 := by rw [hQ_univ, Finset.card_univ, hcardK]
        have himg_eq : Q.image (fun u : K ↦ u.1.1) = T := by
          refine Finset.eq_of_subset_of_card_le hQ_sub ?_
          rw [Finset.card_image_of_injective Q (fun _ _ h ↦ Subtype.ext (Subtype.ext h)), hQ_eq3]
          exact hT_le
        have hq_not_sdiff : q ∉ (G.neighborFinset p) \ X := fun hm ↦
          hadjpq ((mem_neighborFinset G _ _).mp (Finset.mem_sdiff.mp hm).1)
        have hNp_eq2 : ((G.neighborFinset p) \ X).card = 2 := by
          have hT3 : T.card = 3 := by
            rw [← himg_eq, Finset.card_image_of_injective Q
              (fun _ _ h ↦ Subtype.ext (Subtype.ext h)), hQ_eq3]
          rw [Finset.card_insert_of_notMem hq_not_sdiff] at hT3; omega
        obtain ⟨u₁, hu₁, u₂, hu₂, h12⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < ((G.neighborFinset p) \ X).card)
        have hu₁_in : u₁ ∈ Q.image (fun u : K ↦ u.1.1) :=
          himg_eq.symm ▸ Finset.mem_insert_of_mem hu₁
        have hu₂_in : u₂ ∈ Q.image (fun u : K ↦ u.1.1) :=
          himg_eq.symm ▸ Finset.mem_insert_of_mem hu₂
        have hq_in : q ∈ Q.image (fun u : K ↦ u.1.1) :=
          himg_eq.symm ▸ Finset.mem_insert_self q _
        obtain ⟨k₁, _, hk₁⟩ := Finset.mem_image.mp hu₁_in
        obtain ⟨k₂, _, hk₂⟩ := Finset.mem_image.mp hu₂_in
        obtain ⟨kq, _, hkq⟩ := Finset.mem_image.mp hq_in
        have hall_adj : ∀ a b : K, a ≠ b → HC.Adj a b := fun a b hab ↦ by
          have hsub : HC.neighborFinset a ⊆ Finset.univ.erase a := fun w hw ↦
            Finset.mem_erase.mpr ⟨((mem_neighborFinset HC _ _).mp hw).ne', Finset.mem_univ _⟩
          have hcard : (HC.neighborFinset a).card = (Finset.univ.erase a).card := by
            rw [card_neighborFinset_eq_degree, hreg2 a,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardK]
          have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
          exact (mem_neighborFinset HC _ _).mp
            (heq.symm ▸ Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩)
        have hk12 : k₁ ≠ k₂ := fun h ↦
          h12 (hk₁.symm.trans ((congrArg (fun t : K ↦ t.1.1) h).trans hk₂))
        have hkq1 : kq ≠ k₁ := fun h ↦ hq_not_sdiff
          ((hkq.symm.trans ((congrArg (fun t : K ↦ t.1.1) h).trans hk₁)).symm ▸ hu₁)
        have hkq2 : kq ≠ k₂ := fun h ↦ hq_not_sdiff
          ((hkq.symm.trans ((congrArg (fun t : K ↦ t.1.1) h).trans hk₂)).symm ▸ hu₂)
        exact hdiam p q u₁ u₂ hpq
          (hk₁ ▸ hk₂ ▸ hall_adj k₁ k₂ hk12)
          ((mem_neighborFinset G _ _).mp (Finset.mem_sdiff.mp hu₁).1)
          ((mem_neighborFinset G _ _).mp (Finset.mem_sdiff.mp hu₂).1)
          (hkq ▸ hk₁ ▸ hall_adj kq k₁ hkq1)
          (hkq ▸ hk₂ ▸ hall_adj kq k₂ hkq2)
      · let Q₁ : Finset K := B₁.erase c₁
        let Q₂ : Finset K := B₂.erase c₂
        have hQ1 : Q₁ ⊆ Q := fun u hu ↦ by
          have hm := Finset.mem_erase.mp hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hd1 u hm.2 hm.1).2⟩
        have hQ2 : Q₂ ⊆ Q := fun u hu ↦ by
          have hm := Finset.mem_erase.mp hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hd2 u hm.2 hm.1).2⟩
        have hdQ : Disjoint Q₁ Q₂ := Finset.disjoint_left.mpr fun u h1 h2 ↦
          Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2)
        have hc1 : 2 ≤ Q₁.card := by rw [Finset.card_erase_of_mem hc₁]; omega
        have hc2 : 2 ≤ Q₂.card := by rw [Finset.card_erase_of_mem hc₂]; omega
        have hle := Finset.card_le_card (Finset.union_subset hQ1 hQ2)
        rw [Finset.card_union_of_disjoint hdQ] at hle; omega
    obtain ⟨c', hc'⟩ := hH'_col
    have hmem_X' : ∀ u : ((X : Set V)ᶜ : Set V), u.1 ≠ p → u.1 ∉ X' := fun u hup h ↦ by
      rcases Finset.mem_insert.mp h with rfl | hX
      · exact hup rfl
      · exact u.2 hX
    let c : (G.induce ((X : Set V)ᶜ)).Coloring ℕ := Coloring.mk
      (fun u ↦ if hup : u.1 = p then 0 else c' ⟨u.1, hmem_X' u hup⟩)
      (fun {u v} huv ↦ by
        by_cases hu : u.1 = p <;> by_cases hv : v.1 = p
        · exact (huv.ne (Subtype.ext (hu.trans hv.symm))).elim
        · simp only [hu, hv, ↓reduceDIte]
          have hm := hc' ⟨v.1, hmem_X' v hv⟩
          have hcond : v.1 = q ∨ G.Adj v.1 p := Or.inr (hu ▸ huv.symm)
          dsimp only [L'] at hm; simp only [hcond, ↓reduceIte] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
        · simp only [hu, hv, ↓reduceDIte]
          have hm := hc' ⟨u.1, hmem_X' u hu⟩
          have hcond : u.1 = q ∨ G.Adj u.1 p := Or.inr (hv ▸ huv)
          dsimp only [L'] at hm; simp only [hcond, ↓reduceIte] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
        · simp only [hu, hv, ↓reduceDIte]
          exact c'.valid (show H'.Adj ⟨u.1, hmem_X' u hu⟩ ⟨v.1, hmem_X' v hv⟩ from huv))
    refine ⟨c, fun u ↦ ?_, ?_⟩
    · change (if hup : u.1 = p then 0 else c' ⟨u.1, hmem_X' u hup⟩) ∈ ({0, 1, 2} : Finset ℕ)
      by_cases hu : u.1 = p
      · simp only [hu, ↓reduceDIte]; decide
      · simp only [hu, ↓reduceDIte]
        have hm := hc' ⟨u.1, hmem_X' u hu⟩; dsimp only [L'] at hm
        split_ifs at hm
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; omega
        · exact hm
    · change (if hup : p = p then 0 else c' ⟨p, hmem_X' ⟨p, hpX⟩ hup⟩) ≠
        (if hup : q = p then 0 else c' ⟨q, hmem_X' ⟨q, hqX⟩ hup⟩)
      simp only [↓reduceDIte, hpq.symm]
      have hm := hc' ⟨q, hmem_X' ⟨q, hqX⟩ hpq.symm⟩
      dsimp only [L'] at hm; simp only [true_or, ↓reduceIte] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega

/-! ### 2. Small Color-Selection and List-Coloring Helpers -/

theorem triangle_ext_props {G : SimpleGraph V}
    (hdiam : ∀ u v a b, u ≠ v → G.Adj a b → G.Adj u a → G.Adj u b →
      G.Adj v a → G.Adj v b → False)
    {x y z x' y' z' : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hxx' : G.Adj x x') (hyy' : G.Adj y y') (hzz' : G.Adj z z')
    (hx'y : x' ≠ y) (hx'z : x' ≠ z) (hy'x : y' ≠ x) (hy'z : y' ≠ z)
    (hz'x : z' ≠ x) (hz'y : z' ≠ y) :
    x' ≠ y' ∧ x' ≠ z' ∧ y' ≠ z' ∧
      ¬ G.Adj x' y ∧ ¬ G.Adj x' z ∧ ¬ G.Adj y' x ∧
      ¬ G.Adj y' z ∧ ¬ G.Adj z' x ∧ ¬ G.Adj z' y := by
  refine ⟨fun h ↦ hdiam z x' x y hx'z.symm hxy hxz.symm hyz.symm hxx'.symm (h ▸ hyy'.symm),
    fun h ↦ hdiam y x' x z hx'y.symm hxz hxy.symm hyz hxx'.symm (h ▸ hzz'.symm),
    fun h ↦ hdiam x y' y z hy'x.symm hyz hxy hxz hyy'.symm (h ▸ hzz'.symm),
    fun h ↦ hdiam z x' x y hx'z.symm hxy hxz.symm hyz.symm hxx'.symm h,
    fun h ↦ hdiam y x' x z hx'y.symm hxz hxy.symm hyz hxx'.symm h,
    fun h ↦ hdiam z y' x y hy'z.symm hxy hxz.symm hyz.symm h hyy'.symm,
    fun h ↦ hdiam x y' y z hy'x.symm hyz hxy hxz hyy'.symm h,
    fun h ↦ hdiam y z' x z hz'y.symm hxz hxy.symm hyz h hzz'.symm,
    fun h ↦ hdiam x z' y z hz'x.symm hyz hxy hxz h hzz'.symm⟩

theorem exists_other_two_colors {a : ℕ} (ha : a ∈ ({0, 1, 2} : Finset ℕ)) :
    ∃ p q : ℕ, p ∈ ({0, 1, 2} : Finset ℕ) ∧ q ∈ ({0, 1, 2} : Finset ℕ) ∧
      p ≠ a ∧ q ≠ a ∧ p ≠ q := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩

theorem exists_third_color {a b : ℕ}
    (ha : a ∈ ({0, 1, 2} : Finset ℕ)) (hb : b ∈ ({0, 1, 2} : Finset ℕ)) (hab : a ≠ b) :
    ∃ r : ℕ, r ∈ ({0, 1, 2} : Finset ℕ) ∧ r ≠ a ∧ r ≠ b := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact (hab rfl).elim
  · exact ⟨2, by decide, by decide, by decide⟩
  · exact ⟨1, by decide, by decide, by decide⟩
  · exact ⟨2, by decide, by decide, by decide⟩
  · exact (hab rfl).elim
  · exact ⟨0, by decide, by decide, by decide⟩
  · exact ⟨1, by decide, by decide, by decide⟩
  · exact ⟨0, by decide, by decide, by decide⟩
  · exact (hab rfl).elim

theorem exists_pq_avoiding {a b : ℕ}
    (ha : a ∈ ({0, 1, 2} : Finset ℕ)) (hb : b ∈ ({0, 1, 2} : Finset ℕ)) :
    ∃ p q : ℕ, p ∈ ({0, 1, 2} : Finset ℕ) ∧ q ∈ ({0, 1, 2} : Finset ℕ) ∧
      p ≠ a ∧ p ≠ b ∧ q ≠ a ∧ q ≠ p := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨2, 1, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨2, 0, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 0, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem exists_reachable_degree_lt_three_induce_compl [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    {X : Set V} [Fintype (Xᶜ : Set V)] (hXne : X.Nonempty) (v₀ : (Xᶜ : Set V)) :
    ∃ u : (Xᶜ : Set V), (G.induce (Xᶜ : Set V)).Reachable v₀ u ∧
      (G.induce (Xᶜ : Set V)).degree u < 3 := by
  classical
  let H := G.induce (Xᶜ : Set V)
  obtain ⟨x₀, hx₀⟩ := hXne
  obtain ⟨p⟩ := hconn v₀.1 x₀
  have hex_edge : ∃ u : (Xᶜ : Set V), H.Reachable v₀ u ∧ ∃ w ∈ X, G.Adj u.1 w := by
    suffices ∀ {a b : V} (q : G.Walk a b),
        (∃ u : (Xᶜ : Set V), H.Reachable v₀ u ∧ u.1 = a) → b ∈ X →
        ∃ u : (Xᶜ : Set V), H.Reachable v₀ u ∧ ∃ w ∈ X, G.Adj u.1 w from
      this p ⟨v₀, Reachable.refl _, rfl⟩ hx₀
    intro a b q; induction q with
    | nil => rintro ⟨u, _, rfl⟩ hb; exact (u.2 hb).elim
    | @cons a m _ hadj _ ih =>
      rintro ⟨u, hru, rfl⟩ hb
      by_cases hmX : m ∈ X
      · exact ⟨u, hru, m, hmX, hadj⟩
      · exact ih ⟨⟨m, hmX⟩, hru.trans (Adj.reachable (show H.Adj u ⟨m, hmX⟩ from hadj)), rfl⟩ hb
  obtain ⟨u, hru, w, hwX, huw⟩ := hex_edge
  refine ⟨u, hru, ?_⟩
  have hsub : (H.neighborFinset u).image (fun z ↦ z.1) ⊆ (G.neighborFinset u.1).erase w := by
    intro z hz; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_erase.mpr ⟨fun h ↦ t.2 (h ▸ hwX),
      (mem_neighborFinset G _ _).mpr ((mem_neighborFinset H _ _).mp ht)⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree,
    Finset.card_erase_of_mem ((mem_neighborFinset G _ _).mpr huw),
    card_neighborFinset_eq_degree, hreg u.1] at hle
  dsimp only [H] at hle
  omega

theorem hasListColoring_of_card_size2_le_two {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {L : W → Finset ℕ}
    (hdeg_le : ∀ u, H.degree u ≤ 3) (hsup : ∀ u, H.degree u ≤ (L u).card)
    (hL_ge2 : ∀ u, 2 ≤ (L u).card)
    (hcomp_ex2 : ∀ v₀ : W, ∃ u : W, H.Reachable v₀ u ∧ H.degree u < 3)
    (hcard2 : (Finset.univ.filter fun u : W ↦ (L u).card = 2).card ≤ 2) :
    H.HasListColoring L := by
  classical
  refine hasListColoring_of_forall_component fun v₀ ↦ ?_
  let K : Set W := {u | H.Reachable v₀ u}
  let HC := H.induce K
  let LC : K → Finset ℕ := fun u ↦ L u.1
  have hHC_conn : HC.Connected := connected_induce_reachable H v₀
  have hdeg_eq : ∀ u : K, HC.degree u = H.degree u.1 := fun u ↦ by
    have hbij : (HC.neighborFinset u).image (fun w ↦ w.1) = H.neighborFinset u.1 := by
      ext w; simp only [Finset.mem_image, mem_neighborFinset]
      exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ht,
        fun hw ↦ ⟨⟨w, u.2.trans (Adj.reachable hw)⟩, hw, rfl⟩⟩
    rw [← card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Subtype.val_injective,
      hbij, card_neighborFinset_eq_degree]
  have hHC_sup : HC.IsSupervalent LC :=
    isSupervalent_iff.mpr fun u ↦ by rw [hdeg_eq u]; exact hsup u.1
  by_contra hncol
  obtain ⟨hcard_eq, hHC_gt, _⟩ :=
    (not_hasListColoring_iff_of_isSupervalent hHC_conn hHC_sup).mp hncol
  have hHC_ge : ∀ u : K, 2 ≤ HC.degree u := fun u ↦ by rw [← hcard_eq u]; exact hL_ge2 u.1
  have hHC_le : ∀ u : K, HC.degree u ≤ 3 := fun u ↦ by rw [hdeg_eq u]; exact hdeg_le u.1
  obtain ⟨u₂, hu₂_reach, hu₂_lt⟩ := hcomp_ex2 v₀
  have hex2 : ∃ u : K, HC.degree u = 2 := by
    have h1 := hHC_ge ⟨u₂, hu₂_reach⟩
    have h2 := hdeg_eq ⟨u₂, hu₂_reach⟩
    dsimp only at h2
    exact ⟨⟨u₂, hu₂_reach⟩, by omega⟩
  have h3 := three_le_card_deg2_of_isGallaiTree hHC_gt hHC_ge hHC_le hex2
  have hsub : (Finset.univ.filter fun u : K ↦ HC.degree u = 2).image Subtype.val ⊆
      Finset.univ.filter fun u : W ↦ (L u).card = 2 := by
    intro w hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hcard_eq u).trans (Finset.mem_filter.mp hu).2⟩
  have hle := (Finset.card_le_card hsub).trans hcard2
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle
  omega

theorem hasListColoring_of_size2_unique_diff {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {L : W → Finset ℕ}
    (hdeg_le : ∀ u, H.degree u ≤ 3) (hsup : ∀ u, H.degree u ≤ (L u).card)
    (hL_ge2 : ∀ u, 2 ≤ (L u).card)
    (hcomp_ex2 : ∀ v₀ : W, ∃ u : W, H.Reachable v₀ u ∧ H.degree u < 3)
    (u₀ : W) (A : Finset W) (hA_le : A.card ≤ 3)
    (hsub2 : ∀ u : W, (L u).card = 2 → u = u₀ ∨ u ∈ A)
    (hdiff : ∀ u ∈ A, u ≠ u₀ → L u ≠ L u₀)
    (hnotK3 : ¬ (A.card = 3 ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → H.Adj a b)) :
    H.HasListColoring L := by
  classical
  refine hasListColoring_of_forall_component fun v₀ ↦ ?_
  let K : Set W := {u | H.Reachable v₀ u}
  let HC := H.induce K
  let LC : K → Finset ℕ := fun u ↦ L u.1
  have hHC_conn : HC.Connected := connected_induce_reachable H v₀
  have hdeg_eq : ∀ u : K, HC.degree u = H.degree u.1 := fun u ↦ by
    have hbij : (HC.neighborFinset u).image (fun w ↦ w.1) = H.neighborFinset u.1 := by
      ext w; simp only [Finset.mem_image, mem_neighborFinset]
      exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ht,
        fun hw ↦ ⟨⟨w, u.2.trans (Adj.reachable hw)⟩, hw, rfl⟩⟩
    rw [← card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Subtype.val_injective,
      hbij, card_neighborFinset_eq_degree]
  have hHC_sup : HC.IsSupervalent LC :=
    isSupervalent_iff.mpr fun u ↦ by rw [hdeg_eq u]; exact hsup u.1
  by_contra hncol
  obtain ⟨hcard_eq, hHC_gt, L_B, hdecomp⟩ :=
    (not_hasListColoring_iff_of_isSupervalent hHC_conn hHC_sup).mp hncol
  have hHC_ge : ∀ u : K, 2 ≤ HC.degree u := fun u ↦ by rw [← hcard_eq u]; exact hL_ge2 u.1
  have hHC_le : ∀ u : K, HC.degree u ≤ 3 := fun u ↦ by rw [hdeg_eq u]; exact hdeg_le u.1
  obtain ⟨u₂, hu₂_reach, hu₂_lt⟩ := hcomp_ex2 v₀
  have hex2 : ∃ u : K, HC.degree u = 2 := by
    have h1 := hHC_ge ⟨u₂, hu₂_reach⟩
    have h2 := hdeg_eq ⟨u₂, hu₂_reach⟩
    dsimp only at h2
    exact ⟨⟨u₂, hu₂_reach⟩, by omega⟩
  let Q : Finset K := Finset.univ.filter fun u : K ↦ HC.degree u = 2
  have hQ_sub : Q.image Subtype.val ⊆ insert u₀ A := by
    intro w hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    rcases hsub2 u.1 ((hcard_eq u).trans (Finset.mem_filter.mp hu).2) with h | h
    · exact h ▸ Finset.mem_insert_self u₀ A
    · exact Finset.mem_insert_of_mem h
  have hQ_le4 : Q.card ≤ 4 := by
    rw [← Finset.card_image_of_injective Q Subtype.val_injective]
    exact (Finset.card_le_card hQ_sub).trans ((Finset.card_insert_le _ _).trans (by omega))
  rcases gallaiTree_deg2_dichotomy hHC_gt hHC_ge hHC_le hex2 with
    ⟨hnc, hreg2, hodd, hge3⟩ |
    ⟨B₁, B₂, c₁, c₂, hdisj, hB₁, hB₂, hc₁, hc₂, _, _, _, hge1, _, hge2, hd1, hd2⟩
  · have hQ_univ : Q = Finset.univ := Finset.filter_true_of_mem fun u _ ↦ hreg2 u
    have hcardK : Fintype.card K = 3 := by
      rw [hQ_univ, Finset.card_univ] at hQ_le4; obtain ⟨k, hk⟩ := hodd; omega
    have hall_adj : ∀ a b : K, a ≠ b → HC.Adj a b := fun a b hab ↦ by
      have hsub : HC.neighborFinset a ⊆ Finset.univ.erase a := fun w hw ↦
        Finset.mem_erase.mpr ⟨((mem_neighborFinset HC _ _).mp hw).ne', Finset.mem_univ _⟩
      have hcard : (HC.neighborFinset a).card = (Finset.univ.erase a).card := by
        rw [card_neighborFinset_eq_degree, hreg2 a,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardK]
      have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
      exact (mem_neighborFinset HC _ _).mp
        (heq.symm ▸ Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩)
    by_cases hu₀K : ∃ k₀ : K, k₀.1 = u₀
    · obtain ⟨k₀, hk₀⟩ := hu₀K
      have hpos : 0 < (Finset.univ.erase k₀).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardK]; omega
      obtain ⟨k₁, hk₁⟩ := Finset.card_pos.mp hpos
      have hk10 : k₁ ≠ k₀ := (Finset.mem_erase.mp hk₁).1
      have hk1_ne : k₁.1 ≠ u₀ := fun h ↦ hk10 (Subtype.ext (h.trans hk₀.symm))
      have hk1A : k₁.1 ∈ A := by
        rcases hsub2 k₁.1 ((hcard_eq k₁).trans (hreg2 k₁)) with h | h
        · exact (hk1_ne h).elim
        · exact h
      obtain ⟨B, hB, hpair⟩ := (hall_adj k₀ k₁ hk10.symm).exists_isBlock_superset_pair
      have heq0 := hdecomp.list_eq_of_not_isCutVertex ⟨B, hB⟩ (hpair (Set.mem_insert k₀ _)) (hnc k₀)
      have heq1 := hdecomp.list_eq_of_not_isCutVertex ⟨B, hB⟩
        (hpair (Set.mem_insert_of_mem _ (Set.mem_singleton k₁))) (hnc k₁)
      exact hdiff k₁.1 hk1A hk1_ne (by
        change LC k₁ = L u₀; rw [← hk₀]; exact heq1.trans heq0.symm)
    · push Not at hu₀K
      have hQ_inA : Q.image Subtype.val ⊆ A := fun w hw ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        rcases hsub2 u.1 ((hcard_eq u).trans (Finset.mem_filter.mp hu).2) with h | h
        · exact (hu₀K u h).elim
        · exact h
      have hA_eq : Q.image Subtype.val = A := by
        refine Finset.eq_of_subset_of_card_le hQ_inA ?_
        rw [Finset.card_image_of_injective Q Subtype.val_injective, hQ_univ, Finset.card_univ,
          hcardK]
        exact hA_le
      refine hnotK3 ⟨by
        rw [← hA_eq, Finset.card_image_of_injective Q Subtype.val_injective, hQ_univ,
          Finset.card_univ, hcardK], fun a ha b hb hab ↦ ?_⟩
      obtain ⟨ka, _, rfl⟩ := Finset.mem_image.mp (hA_eq.symm ▸ ha)
      obtain ⟨kb, _, rfl⟩ := Finset.mem_image.mp (hA_eq.symm ▸ hb)
      exact hall_adj ka kb (fun h ↦ hab (congrArg Subtype.val h))
  · let Q₁ : Finset K := B₁.erase c₁
    let Q₂ : Finset K := B₂.erase c₂
    have hQ1 : Q₁ ⊆ Q := fun u hu ↦ by
      have hm := Finset.mem_erase.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hd1 u hm.2 hm.1).2⟩
    have hQ2 : Q₂ ⊆ Q := fun u hu ↦ by
      have hm := Finset.mem_erase.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hd2 u hm.2 hm.1).2⟩
    have hdQ : Disjoint Q₁ Q₂ := Finset.disjoint_left.mpr fun u h1 h2 ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2)
    have hc1 : 2 ≤ Q₁.card := by rw [Finset.card_erase_of_mem hc₁]; omega
    have hc2 : 2 ≤ Q₂.card := by rw [Finset.card_erase_of_mem hc₂]; omega
    have hle := Finset.card_le_card (Finset.union_subset hQ1 hQ2)
    rw [Finset.card_union_of_disjoint hdQ] at hle
    have hQ_eq4 : Q.card = 4 := by omega
    have hQ_union : Q₁ ∪ Q₂ = Q :=
      Finset.eq_of_subset_of_card_le (Finset.union_subset hQ1 hQ2)
        (by rw [Finset.card_union_of_disjoint hdQ]; omega)
    have hu₀_in : u₀ ∈ Q.image Subtype.val := by
      by_contra hnot
      have hsubA : Q.image Subtype.val ⊆ A := fun w hw ↦ by
        rcases Finset.mem_insert.mp (hQ_sub hw) with rfl | hA
        · exact (hnot hw).elim
        · exact hA
      have hleA := Finset.card_le_card hsubA
      rw [Finset.card_image_of_injective Q Subtype.val_injective, hQ_eq4] at hleA
      omega
    obtain ⟨k₀, hk₀Q, hk₀⟩ := Finset.mem_image.mp hu₀_in
    have hcontra_block : ∀ (B : Finset K) (c : K) (hB : HC.IsBlock (B : Set K))
        (hd : ∀ u ∈ B, u ≠ c → ¬ HC.IsCutVertex u ∧ HC.degree u = 2),
        2 ≤ (B.erase c).card → k₀ ∈ B.erase c → False := fun B c hB hd hcard hk₀B ↦ by
      have hpos : 0 < ((B.erase c).erase k₀).card := by
        rw [Finset.card_erase_of_mem hk₀B]; omega
      obtain ⟨k₁, hk₁⟩ := Finset.card_pos.mp hpos
      have hk10 : k₁ ≠ k₀ := (Finset.mem_erase.mp hk₁).1
      have hk1B : k₁ ∈ B.erase c := Finset.mem_of_mem_erase hk₁
      have hm0 := Finset.mem_erase.mp hk₀B
      have hm1 := Finset.mem_erase.mp hk1B
      have hk1_ne : k₁.1 ≠ u₀ := fun h ↦ hk10 (Subtype.ext (h.trans hk₀.symm))
      have hk1A : k₁.1 ∈ A := by
        rcases hsub2 k₁.1 ((hcard_eq k₁).trans (hd k₁ hm1.2 hm1.1).2) with h | h
        · exact (hk1_ne h).elim
        · exact h
      have heq0 := hdecomp.list_eq_of_not_isCutVertex ⟨(B : Set K), hB⟩ hm0.2
        (hd k₀ hm0.2 hm0.1).1
      have heq1 := hdecomp.list_eq_of_not_isCutVertex ⟨(B : Set K), hB⟩ hm1.2
        (hd k₁ hm1.2 hm1.1).1
      exact hdiff k₁.1 hk1A hk1_ne (by
        change LC k₁ = L u₀; rw [← hk₀]; exact heq1.trans heq0.symm)
    rcases Finset.mem_union.mp (hQ_union.symm ▸ hk₀Q) with h1 | h2
    · exact hcontra_block B₁ c₁ hB₁ hd1 hc1 h1
    · exact hcontra_block B₂ c₂ hB₂ hd2 hc2 h2

/-! ### 3. Subcase 5a.2: `G.Adj y' z'` with `¬ G.Adj x' y'` and `¬ G.Adj x' z'` -/

/-- **Triangle-in-side Step 5a.2**: if `{x, y, z}` is a triangle with external neighbors
`x', y', z'` such that `G.Adj y' z'`, `¬ G.Adj x' y'`, `¬ G.Adj x' z'`, and both `G - {x', y}`
and `G - {x', z}` are connected, then `G` is `{0, 1, 2}`-list swappable. -/
theorem isListSwappable_const_three_of_triangle_adj_y'z' [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 3)
    (hdiam : ∀ u v a b, u ≠ v → G.Adj a b → G.Adj u a → G.Adj u b →
      G.Adj v a → G.Adj v b → False)
    {x y z x' y' z' : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hxx' : G.Adj x x') (hyy' : G.Adj y y') (hzz' : G.Adj z z')
    (hx'y : x' ≠ y) (hx'z : x' ≠ z) (hy'x : y' ≠ x) (hy'z : y' ≠ z)
    (hz'x : z' ≠ x) (hz'y : z' ≠ y)
    (hy'z' : G.Adj y' z') (hnx'y' : ¬ G.Adj x' y') (hnx'z' : ¬ G.Adj x' z')
    (hc1 : (G.induce ({x', y}ᶜ : Set V)).Connected)
    (hc2 : (G.induce ({x', z}ᶜ : Set V)).Connected) :
    G.IsListSwappable (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := by
  classical
  obtain ⟨hx'y', hx'z', hy'z'ne, hnx'y, hnx'z, hny'x, hny'z, hnz'x, hnz'y⟩ :=
    triangle_ext_props hdiam hxy hxz hyz hxx' hyy' hzz' hx'y hx'z hy'x hy'z hz'x hz'y
  have hNx : G.neighborFinset x = {y, z, x'} := by
    obtain ⟨w, hxw, hwy, hwz, hN⟩ := third_neighbor_of_cubic hreg hxy hxz hyz.ne
    have hx'm : x' ∈ ({y, z, w} : Finset V) := hN ▸ (mem_neighborFinset G _ _).mpr hxx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'm
    rcases hx'm with h | h | rfl
    · exact (hx'y h).elim
    · exact (hx'z h).elim
    · exact hN
  have hNy : G.neighborFinset y = {x, z, y'} := by
    obtain ⟨w, hyw, hwx, hwz, hN⟩ := third_neighbor_of_cubic hreg hxy.symm hyz hxz.ne
    have hy'm : y' ∈ ({x, z, w} : Finset V) := hN ▸ (mem_neighborFinset G _ _).mpr hyy'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy'm
    rcases hy'm with h | h | rfl
    · exact (hy'x h).elim
    · exact (hy'z h).elim
    · exact hN
  have hNz : G.neighborFinset z = {x, y, z'} := by
    obtain ⟨w, hzw, hwx, hwy, hN⟩ := third_neighbor_of_cubic hreg hxz.symm hyz.symm hxy.ne
    have hz'm : z' ∈ ({x, y, w} : Finset V) := hN ▸ (mem_neighborFinset G _ _).mpr hzz'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz'm
    rcases hz'm with h | h | rfl
    · exact (hz'x h).elim
    · exact (hz'y h).elim
    · exact hN
  obtain ⟨y'', hy'y'', hy''y, hy''z', hNy'⟩ :=
    third_neighbor_of_cubic hreg hyy'.symm hy'z' hz'y.symm
  obtain ⟨z'', hz'z'', hz''z, hz''y', hNz'⟩ :=
    third_neighbor_of_cubic hreg hzz'.symm hy'z'.symm hy'z.symm
  let X : Finset V := {x, y, z, y', z'}
  have hx'X : x' ∉ X := by
    simp [X, hxx'.ne', hx'y, hx'z, hx'y', hx'z']
  have hy''X : y'' ∉ X := by
    simp only [X, Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨fun h ↦ hny'x (h ▸ hy'y''), hy''y, fun h ↦ hny'z (h ▸ hy'y''), hy'y''.ne', hy''z'⟩
  have hz''X : z'' ∉ X := by
    simp only [X, Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨fun h ↦ hnz'x (h ▸ hz'z''), fun h ↦ hnz'y (h ▸ hz'z''), hz''z, hz''y', hz'z''.ne'⟩
  have hx'y'' : x' ≠ y'' := fun h ↦ hnx'y' (h ▸ hy'y''.symm)
  obtain ⟨c₀, hc₀, hne_xy⟩ := exists_coloring_ne_pair_induce_compl hconn hreg hdiam hx'X hy''X
    hx'y'' ⟨x, by simp [X], hxx'.symm⟩ ⟨y', by simp [X], hy'y''.symm⟩
  let a := c₀ ⟨x', hx'X⟩
  let b := c₀ ⟨y'', hy''X⟩
  have ha : a ∈ ({0, 1, 2} : Finset ℕ) := hc₀ ⟨x', hx'X⟩
  have hb : b ∈ ({0, 1, 2} : Finset ℕ) := hc₀ ⟨y'', hy''X⟩
  have hab : a ≠ b := hne_xy
  obtain ⟨r, hr, hra, hrb⟩ := exists_third_color ha hb hab
  let d := c₀ ⟨z'', hz''X⟩
  have hd : d ∈ ({0, 1, 2} : Finset ℕ) := hc₀ ⟨z'', hz''X⟩
  have hd_cases : d = b ∨ d = r ∨ d = a := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hr hd; omega
  -- Helper to extend c₀ to G with prescribed colors on {x, y, z, y', z'}
  have mkCol : ∀ (cx cy cz cy' cz' : ℕ),
      cx ∈ ({0, 1, 2} : Finset ℕ) → cy ∈ ({0, 1, 2} : Finset ℕ) → cz ∈ ({0, 1, 2} : Finset ℕ) →
      cy' ∈ ({0, 1, 2} : Finset ℕ) → cz' ∈ ({0, 1, 2} : Finset ℕ) →
      cx ≠ cy → cx ≠ cz → cy ≠ cz → cx ≠ a → cy ≠ cy' → cz ≠ cz' → cy' ≠ cz' →
      cy' ≠ b → cz' ≠ d →
      ∃ c : G.Coloring ℕ, c.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)) ∧
        c x = cx ∧ c y = cy ∧ c z = cz ∧ c y' = cy' ∧ c z' = cz' ∧
        ∀ (v : V) (hv : v ∉ X), c v = c₀ ⟨v, hv⟩ := by
    intro cx cy cz cy' cz' hcx hcy hcz hcy' hcz' h1 h2 h3 h4 h5 h6 h7 h8 h9
    let f : V → ℕ := fun v ↦
      if hv : v ∈ X then
        if v = x then cx else if v = y then cy else if v = z then cz
        else if v = y' then cy' else cz'
      else c₀ ⟨v, hv⟩
    have hf_x : f x = cx := by dsimp only [f]; simp [X]
    have hf_y : f y = cy := by dsimp only [f]; simp [X, hxy.ne']
    have hf_z : f z = cz := by dsimp only [f]; simp [X, hxz.ne', hyz.ne']
    have hf_y' : f y' = cy' := by dsimp only [f]; simp [X, hy'x, hyy'.ne', hy'z]
    have hf_z' : f z' = cz' := by dsimp only [f]; simp [X, hz'x, hz'y, hzz'.ne', hy'z'ne.symm]
    have hf_out : ∀ (v : V) (hv : v ∉ X), f v = c₀ ⟨v, hv⟩ := fun v hv ↦ by
      dsimp only [f]; simp only [hv, ↓reduceDIte]
    have hval : ∀ {u v : V}, G.Adj u v → f u ≠ f v := by
      intro u v huv
      have hcross : ∀ (s t : V), s ∈ X → t ∉ X → G.Adj s t → f s ≠ f t := by
        intro s t hs ht hst
        rw [hf_out t ht]
        simp only [X, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl
        · have hm : t ∈ ({y, z, x'} : Finset V) := hNx ▸ (mem_neighborFinset G _ _).mpr hst
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact (ht (by simp [X])).elim
          · exact (ht (by simp [X])).elim
          · rw [hf_x]; exact h4
        · have hm : t ∈ ({x, z, y'} : Finset V) := hNy ▸ (mem_neighborFinset G _ _).mpr hst
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> exact (ht (by simp [X])).elim
        · have hm : t ∈ ({x, y, z'} : Finset V) := hNz ▸ (mem_neighborFinset G _ _).mpr hst
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> exact (ht (by simp [X])).elim
        · have hm : t ∈ ({y, z', y''} : Finset V) := hNy' ▸ (mem_neighborFinset G _ _).mpr hst
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact (ht (by simp [X])).elim
          · exact (ht (by simp [X])).elim
          · rw [hf_y']; exact h8
        · have hm : t ∈ ({z, y', z''} : Finset V) := hNz' ▸ (mem_neighborFinset G _ _).mpr hst
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact (ht (by simp [X])).elim
          · exact (ht (by simp [X])).elim
          · rw [hf_z']; exact h9
      by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
      · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl | rfl | rfl <;>
          rcases hv with rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact (huv.ne rfl).elim
          | exact (hny'x huv).elim | exact (hny'x huv.symm).elim
          | exact (hny'z huv).elim | exact (hny'z huv.symm).elim
          | exact (hnz'x huv).elim | exact (hnz'x huv.symm).elim
          | exact (hnz'y huv).elim | exact (hnz'y huv.symm).elim
          | (rw [hf_x, hf_y]; exact h1) | (rw [hf_y, hf_x]; exact h1.symm)
          | (rw [hf_x, hf_z]; exact h2) | (rw [hf_z, hf_x]; exact h2.symm)
          | (rw [hf_y, hf_z]; exact h3) | (rw [hf_z, hf_y]; exact h3.symm)
          | (rw [hf_y, hf_y']; exact h5) | (rw [hf_y', hf_y]; exact h5.symm)
          | (rw [hf_z, hf_z']; exact h6) | (rw [hf_z', hf_z]; exact h6.symm)
          | (rw [hf_y', hf_z']; exact h7) | (rw [hf_z', hf_y']; exact h7.symm)
      · exact hcross u v hu hv huv
      · exact (hcross v u hv hu huv.symm).symm
      · rw [hf_out u hu, hf_out v hv]
        exact c₀.valid (show (G.induce ((X : Set V)ᶜ)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
    refine ⟨Coloring.mk f hval, fun v ↦ ?_, hf_x, hf_y, hf_z, hf_y', hf_z', hf_out⟩
    change f v ∈ ({0, 1, 2} : Finset ℕ)
    by_cases hv : v ∈ X
    · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact hf_x ▸ hcx
      · exact hf_y ▸ hcy
      · exact hf_z ▸ hcz
      · exact hf_y' ▸ hcy'
      · exact hf_z' ▸ hcz'
    · rw [hf_out v hv]; exact hc₀ ⟨v, hv⟩
  -- Connectedness of S₁ = {y, z, y', z'} and S₂ = {y, z, y'}
  have hS1_conn : (G.induce ({y, z, y', z'} : Set V)).Connected := by
    have : Nonempty ({y, z, y', z'} : Set V) := ⟨⟨y, by simp⟩⟩
    refine Connected.mk fun u v ↦ ?_
    have hto : ∀ t : ({y, z, y', z'} : Set V),
        (G.induce ({y, z, y', z'} : Set V)).Reachable ⟨y, by simp⟩ t := fun ⟨t, ht⟩ ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with h | h | h | h
      · subst t; exact Reachable.refl _
      · subst t; exact Adj.reachable hyz
      · subst t; exact Adj.reachable hyy'
      · subst t
        exact (Adj.reachable (show (G.induce ({y, z, y', z'} : Set V)).Adj
          ⟨y, by simp⟩ ⟨z, by simp⟩ from hyz)).trans (Adj.reachable hzz')
    exact (hto u).symm.trans (hto v)
  have hS2_conn : (G.induce ({y, z, y'} : Set V)).Connected := by
    have : Nonempty ({y, z, y'} : Set V) := ⟨⟨y, by simp⟩⟩
    refine Connected.mk fun u v ↦ ?_
    have hto : ∀ t : ({y, z, y'} : Set V),
        (G.induce ({y, z, y'} : Set V)).Reachable ⟨y, by simp⟩ t := fun ⟨t, ht⟩ ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with h | h | h
      · subst t; exact Reachable.refl _
      · subst t; exact Adj.reachable hyz
      · subst t; exact Adj.reachable hyy'
    exact (hto u).symm.trans (hto v)
  rcases hd_cases with hdb | hdr | hda
  · -- d = b: c₁ = (x:b, y:a, z:r, y':r, z':a), swap (a, r) on S₁ = {y, z, y', z'}
    obtain ⟨c₁, hc₁, hx1, hy1, hz1, hy'1, hz'1, hout1⟩ :=
      mkCol b a r r a hb ha hr hr ha hab.symm hrb.symm hra.symm hab.symm hra.symm hra hra
        hrb (hdb ▸ hab)
    obtain ⟨c₂, hc₂, hjump, hin, hout⟩ := listKempeEquiv_of_swap_closed_set hc₁ ha hr
      (S := {y, z, y', z'}) (u₀ := y) (by simp) hS1_conn
      (fun v hv ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> [exact Or.inl hy1; exact Or.inr hz1;
          exact Or.inr hy'1; exact Or.inl hz'1])
      (fun v hv w hvw hw ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        have hcb : c₁ w = b := by
          rcases hv with rfl | rfl | rfl | rfl
          · have hm : w ∈ ({x, z, y'} : Finset V) := hNy ▸ (mem_neighborFinset G _ _).mpr hvw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h
            · rw [h]; exact hx1
            · exact (hw (by simp [h])).elim
            · exact (hw (by simp [h])).elim
          · have hm : w ∈ ({x, y, z'} : Finset V) := hNz ▸ (mem_neighborFinset G _ _).mpr hvw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h
            · rw [h]; exact hx1
            · exact (hw (by simp [h])).elim
            · exact (hw (by simp [h])).elim
          · have hm : w ∈ ({y, z', y''} : Finset V) := hNy' ▸ (mem_neighborFinset G _ _).mpr hvw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h
            · exact (hw (by simp [h])).elim
            · exact (hw (by simp [h])).elim
            · rw [h]; exact hout1 y'' hy''X
          · have hm : w ∈ ({z, y', z''} : Finset V) := hNz' ▸ (mem_neighborFinset G _ _).mpr hvw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h
            · exact (hw (by simp [h])).elim
            · exact (hw (by simp [h])).elim
            · rw [h]; exact (hout1 z'' hz''X).trans hdb
        exact ⟨hcb ▸ hab.symm, hcb ▸ hrb.symm⟩)
    have hx'notS : x' ∉ ({y, z, y', z'} : Set V) := by
      simp [hx'y, hx'z, hx'y', hx'z']
    exact isListSwappable_const_three_of_triangle_jump hreg hxy hxz hyz hxx' hx'y hx'z
      hnx'y hnx'z hc1 hc2 hc₁ hc₂
      ((hout1 x' hx'X).trans hy1.symm)
      ((hout x' hx'notS).trans ((hout1 x' hx'X).trans
        (by rw [hin z (by simp), hz1, Equiv.swap_apply_right])))
      hjump
  · -- d = r: c₂ = (x:b, y:r, z:a, y':a, z':b), swap (a, r) on S₂ = {y, z, y'} → c₁
    obtain ⟨c₂, hc₂, hx2, hy2, hz2, hy'2, hz'2, hout2⟩ :=
      mkCol b r a a b hb hr ha ha hb hrb.symm hab.symm hra hab.symm hra hab hab
        hab (hdr ▸ hrb.symm)
    obtain ⟨c₁, hc₁, hjump, hin, hout⟩ := listKempeEquiv_of_swap_closed_set hc₂ ha hr
      (S := {y, z, y'}) (u₀ := y) (by simp) hS2_conn
      (fun v hv ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl <;> [exact Or.inr hy2; exact Or.inl hz2; exact Or.inl hy'2])
      (fun v hv w hvw hw ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        have hcb : c₂ w = b := by
          rcases hv with rfl | rfl | rfl
          · have hm : w ∈ ({x, z, y'} : Finset V) := hNy ▸ (mem_neighborFinset G _ _).mpr hvw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h
            · rw [h]; exact hx2
            · exact (hw (by simp [h])).elim
            · exact (hw (by simp [h])).elim
          · have hm : w ∈ ({x, y, z'} : Finset V) := hNz ▸ (mem_neighborFinset G _ _).mpr hvw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h
            · rw [h]; exact hx2
            · exact (hw (by simp [h])).elim
            · rw [h]; exact hz'2
          · have hm : w ∈ ({y, z', y''} : Finset V) := hNy' ▸ (mem_neighborFinset G _ _).mpr hvw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h
            · exact (hw (by simp [h])).elim
            · rw [h]; exact hz'2
            · rw [h]; exact hout2 y'' hy''X
        exact ⟨hcb ▸ hab.symm, hcb ▸ hrb.symm⟩)
    have hx'notS : x' ∉ ({y, z, y'} : Set V) := by simp [hx'y, hx'z, hx'y']
    exact isListSwappable_const_three_of_triangle_jump hreg hxy hxz hyz hxx' hx'y hx'z
      hnx'y hnx'z hc1 hc2 hc₁ hc₂
      ((hout x' hx'notS).trans ((hout2 x' hx'X).trans
        (by rw [hin y (by simp), hy2, Equiv.swap_apply_right])))
      ((hout2 x' hx'X).trans hz2.symm)
      hjump.symm
  · -- d = a: c₁ = (x:b, y:a, z:r, y':r, z':b), swap (a, r) on S₂ = {y, z, y'} → c₂
    obtain ⟨c₁, hc₁, hx1, hy1, hz1, hy'1, hz'1, hout1⟩ :=
      mkCol b a r r b hb ha hr hr hb hab.symm hrb.symm hra.symm hab.symm hra.symm hrb hrb
        hrb (hda ▸ hab.symm)
    obtain ⟨c₂, hc₂, hjump, hin, hout⟩ := listKempeEquiv_of_swap_closed_set hc₁ ha hr
      (S := {y, z, y'}) (u₀ := y) (by simp) hS2_conn
      (fun v hv ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl <;> [exact Or.inl hy1; exact Or.inr hz1; exact Or.inr hy'1])
      (fun v hv w hvw hw ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        have hcb : c₁ w = b := by
          rcases hv with rfl | rfl | rfl
          · have hm : w ∈ ({x, z, y'} : Finset V) := hNy ▸ (mem_neighborFinset G _ _).mpr hvw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h
            · rw [h]; exact hx1
            · exact (hw (by simp [h])).elim
            · exact (hw (by simp [h])).elim
          · have hm : w ∈ ({x, y, z'} : Finset V) := hNz ▸ (mem_neighborFinset G _ _).mpr hvw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h
            · rw [h]; exact hx1
            · exact (hw (by simp [h])).elim
            · rw [h]; exact hz'1
          · have hm : w ∈ ({y, z', y''} : Finset V) := hNy' ▸ (mem_neighborFinset G _ _).mpr hvw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h
            · exact (hw (by simp [h])).elim
            · rw [h]; exact hz'1
            · rw [h]; exact hout1 y'' hy''X
        exact ⟨hcb ▸ hab.symm, hcb ▸ hrb.symm⟩)
    have hx'notS : x' ∉ ({y, z, y'} : Set V) := by simp [hx'y, hx'z, hx'y']
    exact isListSwappable_const_three_of_triangle_jump hreg hxy hxz hyz hxx' hx'y hx'z
      hnx'y hnx'z hc1 hc2 hc₁ hc₂
      ((hout1 x' hx'X).trans hy1.symm)
      ((hout x' hx'notS).trans ((hout1 x' hx'X).trans
        (by rw [hin z (by simp), hz1, Equiv.swap_apply_right])))
      hjump

end PaperLib.SimpleGraph.Kempe
