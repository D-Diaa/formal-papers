module

public import PaperLib.Combinatorics.SimpleGraph.Kempe.CubicTrianglePair

import PaperLib.Combinatorics.SimpleGraph.Kempe.BlockList

/-!
# Triangle-in-Side Swappability: Independent External Neighbor Subcases

Helper subcases for Step 5b (independent external neighbors `x', y', z'` of a triangle `{x, y, z}`)
in the Feghali–Johnson–Paulusma (2017) cubic Kempe-equivalence theorem.

## Main declarations

- `PaperLib.SimpleGraph.Kempe.isListSwappable_const_three_of_triangle_indep_x'_in_triangle`
- `PaperLib.SimpleGraph.Kempe.isListSwappable_of_triangle_indep_five_cycle`
- `PaperLib.SimpleGraph.Kempe.isListSwappable_of_triangle_indep_two_triangles`

## References

- C. Feghali, M. Johnson, and D. Paulusma, "Kempe equivalence of colourings of cubic graphs",
  *European J. Combin.* **59** (2017), 1–10.
-/

public section

open scoped Finset
open SimpleGraph

namespace PaperLib.SimpleGraph.Kempe

variable {V W : Type*}

/-! ### 1. Local Structural and Gallai-Component Helpers -/

/-- Deleting a finite vertex set from a `3`-regular graph preserves maximum degree `≤ 3`. -/
theorem degree_induce_compl_le_three [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {Y : Finset V} [Fintype ((Y : Set V)ᶜ : Set V)]
    (u : ((Y : Set V)ᶜ : Set V)) : (G.induce ((Y : Set V)ᶜ : Set V)).degree u ≤ 3 := by
  classical
  let H := G.induce ((Y : Set V)ᶜ : Set V)
  have hsub : (H.neighborFinset u).image Subtype.val ⊆ G.neighborFinset u.1 := by
    intro w hw; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
    exact (mem_neighborFinset G _ _).mpr ((mem_neighborFinset H _ _).mp ht)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree, hreg u.1] at hle
  dsimp only [H] at hle
  exact hle

/-- A vertex outside `Y` with a neighbor in `Y` has degree `≤ 2` in `G - Y`. -/
theorem degree_induce_compl_le_two [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {Y : Finset V} [Fintype ((Y : Set V)ᶜ : Set V)]
    (u : ((Y : Set V)ᶜ : Set V)) {y : V} (hy : y ∈ Y) (huy : G.Adj u.1 y) :
    (G.induce ((Y : Set V)ᶜ : Set V)).degree u ≤ 2 := by
  classical
  let H := G.induce ((Y : Set V)ᶜ : Set V)
  have hsub : (H.neighborFinset u).image Subtype.val ⊆ (G.neighborFinset u.1).erase y := by
    intro w hw; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_erase.mpr ⟨fun h ↦ t.2 (h ▸ hy),
      (mem_neighborFinset G _ _).mpr ((mem_neighborFinset H _ _).mp ht)⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree,
    Finset.card_erase_of_mem ((mem_neighborFinset G _ _).mpr huy),
    card_neighborFinset_eq_degree, hreg u.1] at hle
  dsimp only [H] at hle
  exact hle

/-- Any uncolorable supervalent graph with degree `≤ 3` contains a Gallai-tree component
with exact degree-equals-list-size equality and at least one degree-`2` vertex. -/
theorem exists_uncolorable_gallai_component [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {L : W → Finset ℕ}
    (hdeg_le : ∀ u, H.degree u ≤ 3) (hsup : ∀ u, H.degree u ≤ (L u).card)
    (hL_ge2 : ∀ u, 2 ≤ (L u).card)
    (hcomp_ex2 : ∀ v₀ : W, ∃ u : W, H.Reachable v₀ u ∧ H.degree u < 3)
    (hncol : ¬ H.HasListColoring L) :
    ∃ v₀ : W, ∀ [Fintype {u : W | H.Reachable v₀ u}],
      let K : Set W := {u | H.Reachable v₀ u}
      let HC := H.induce K
      HC.IsGallaiTree ∧
      (∀ u : K, (L u.1).card = HC.degree u) ∧
      (∀ u : K, HC.degree u = H.degree u.1) ∧
      (∀ u : K, 2 ≤ HC.degree u) ∧
      (∀ u : K, HC.degree u ≤ 3) ∧
      (∃ u : K, HC.degree u = 2) := by
  classical
  have hex : ∃ v₀ : W, ¬ (H.induce {u : W | H.Reachable v₀ u}).HasListColoring (fun x ↦ L x.1) := by
    by_contra hall; push Not at hall
    exact hncol (hasListColoring_of_forall_component hall)
  obtain ⟨v₀, hnv₀⟩ := hex
  refine ⟨v₀, ?_⟩
  intro _
  let K : Set W := {u | H.Reachable v₀ u}
  let HC := H.induce K
  let LC : K → Finset ℕ := fun u ↦ L u.1
  have hHC_conn : HC.Connected := by
    have : Nonempty K := ⟨⟨v₀, Reachable.refl _⟩⟩
    exact Connected.mk fun a b ↦ by
      have hto : ∀ u : K, HC.Reachable ⟨v₀, Reachable.refl _⟩ u := fun u ↦ by
        obtain ⟨p⟩ := u.2; exact ⟨p.induce K fun t ht ↦ ⟨p.takeUntil t ht⟩⟩
      exact (hto a).symm.trans (hto b)
  have hdeg_eq : ∀ u : K, HC.degree u = H.degree u.1 := fun u ↦ by
    have hbij : (HC.neighborFinset u).image Subtype.val = H.neighborFinset u.1 := by
      ext w; simp only [Finset.mem_image, mem_neighborFinset]
      exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ht,
        fun hw ↦ ⟨⟨w, u.2.trans (Adj.reachable hw)⟩, hw, rfl⟩⟩
    rw [← card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Subtype.val_injective,
      hbij, card_neighborFinset_eq_degree]
  have hHC_sup : HC.IsSupervalent LC :=
    isSupervalent_iff.mpr fun u ↦ by rw [hdeg_eq u]; exact hsup u.1
  obtain ⟨hcard_eq, hHC_gt, _⟩ :=
    (not_hasListColoring_iff_of_isSupervalent hHC_conn hHC_sup).mp hnv₀
  have hHC_ge : ∀ u : K, 2 ≤ HC.degree u := fun u ↦ by rw [← hcard_eq u]; exact hL_ge2 u.1
  have hHC_le : ∀ u : K, HC.degree u ≤ 3 := fun u ↦ by rw [hdeg_eq u]; exact hdeg_le u.1
  obtain ⟨u₂, hu₂_reach, hu₂_lt⟩ := hcomp_ex2 v₀
  have hex2 : ∃ u : K, HC.degree u = 2 := by
    have h1 := hHC_ge ⟨u₂, hu₂_reach⟩
    have h2 := hdeg_eq ⟨u₂, hu₂_reach⟩
    dsimp only at h2
    exact ⟨⟨u₂, hu₂_reach⟩, by omega⟩
  exact ⟨hHC_gt, hcard_eq, hdeg_eq, hHC_ge, hHC_le, hex2⟩

/-- In a `2`-regular graph on `3` vertices, any two distinct vertices are adjacent. -/
theorem adj_of_two_regular_card_three [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hreg2 : H.IsRegularOfDegree 2) (hcard : Fintype.card W = 3)
    {u v : W} (huv : u ≠ v) : H.Adj u v := by
  classical
  have hsub : H.neighborFinset u ⊆ Finset.univ.erase u := by
    intro w hw
    exact Finset.mem_erase.mpr ⟨((mem_neighborFinset H _ _).mp hw).ne', Finset.mem_univ w⟩
  have heq : H.neighborFinset u = Finset.univ.erase u :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard,
        card_neighborFinset_eq_degree, hreg2 u])
  have hv : v ∈ H.neighborFinset u := by
    rw [heq]; exact Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  exact (mem_neighborFinset H _ _).mp hv

/-- Any `3`-element finset containing `u` equals `{u, a, b}` for two distinct elements
`a, b ≠ u`. -/
theorem exists_two_other_of_card_three [DecidableEq W] {B : Finset W}
    (hcard : B.card = 3) {u : W} (hu : u ∈ B) :
    ∃ a b : W, a ∈ B ∧ b ∈ B ∧ a ≠ u ∧ b ≠ u ∧ a ≠ b ∧ B = {u, a, b} := by
  have h2 : (B.erase u).card = 2 := by rw [Finset.card_erase_of_mem hu, hcard]
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp h2
  have ha : a ∈ B.erase u := heq ▸ by simp
  have hb : b ∈ B.erase u := heq ▸ by simp
  refine ⟨a, b, Finset.mem_of_mem_erase ha, Finset.mem_of_mem_erase hb,
    (Finset.mem_erase.mp ha).1, (Finset.mem_erase.mp hb).1, hab, ?_⟩
  rw [← Finset.insert_erase hu, heq]

/-- In a connected graph of maximum degree `≤ 3`, the cut vertex of a `2`-regular endblock
whose other vertices have degree `2` has degree `3`. -/
theorem degree_eq_three_of_endblock_cutVertex [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hconn : H.Connected) {B₁ B₂ : Finset W} {c₁ c₂ : W}
    (hdisj : Disjoint B₁ B₂) (hc₁ : c₁ ∈ B₁) (hc₂ : c₂ ∈ B₂)
    (hregB₁ : (H.induce (B₁ : Set W)).IsRegularOfDegree 2)
    (hdegB₁ : ∀ u ∈ B₁, u ≠ c₁ → H.degree u = 2)
    (hdeg_le : ∀ u, H.degree u ≤ 3) : H.degree c₁ = 3 := by
  classical
  have hnb_in : ∀ u ∈ B₁, u ≠ c₁ → ∀ w, H.Adj u w → w ∈ B₁ := fun u hu huc w huw ↦ by
    let HB₁ := H.induce (B₁ : Set W)
    have hsub : (HB₁.neighborFinset ⟨u, hu⟩).image Subtype.val ⊆ H.neighborFinset u := by
      intro t ht; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      exact (mem_neighborFinset H _ _).mpr ((mem_neighborFinset HB₁ _ _).mp hs)
    have heq : (HB₁.neighborFinset ⟨u, hu⟩).image Subtype.val = H.neighborFinset u :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree,
          card_neighborFinset_eq_degree, hdegB₁ u hu huc]
        dsimp only [HB₁]
        rw [hregB₁ ⟨u, hu⟩])
    have hw : w ∈ (HB₁.neighborFinset ⟨u, hu⟩).image Subtype.val :=
      heq.symm ▸ (mem_neighborFinset H _ _).mpr huw
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hw
    exact s.2
  have hex_out : ∃ w : W, w ∉ B₁ ∧ H.Adj c₁ w := by
    obtain ⟨p⟩ := hconn c₁ c₂
    have hc₂_out : c₂ ∉ B₁ := Finset.disjoint_right.mp hdisj hc₂
    suffices ∀ {x y : W} (q : H.Walk x y), x ∈ B₁ → y ∉ B₁ → ∃ w, w ∉ B₁ ∧ H.Adj c₁ w from
      this p hc₁ hc₂_out
    intro x y q; induction q with
    | nil => intro hx hy; exact (hy hx).elim
    | @cons x m _ hxm _ ih =>
      intro hx hy
      by_cases hm : m ∈ B₁
      · exact ih hm hy
      · by_cases hxc : x = c₁
        · exact ⟨m, hm, hxc ▸ hxm⟩
        · exact (hm (hnb_in x hx hxc m hxm)).elim
  obtain ⟨w, hw_out, hc₁w⟩ := hex_out
  let HB₁ := H.induce (B₁ : Set W)
  have hsub : insert w ((HB₁.neighborFinset ⟨c₁, hc₁⟩).image Subtype.val) ⊆
      H.neighborFinset c₁ := by
    intro t ht; simp only [Finset.mem_insert, Finset.mem_image] at ht
    rcases ht with rfl | ⟨s, hs, rfl⟩
    · exact (mem_neighborFinset H _ _).mpr hc₁w
    · exact (mem_neighborFinset H _ _).mpr ((mem_neighborFinset HB₁ _ _).mp hs)
  have hw_nmem : w ∉ (HB₁.neighborFinset ⟨c₁, hc₁⟩).image Subtype.val := by
    intro h; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h; exact hw_out s.2
  have hge := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hw_nmem, Finset.card_image_of_injective _ Subtype.val_injective,
    card_neighborFinset_eq_degree, hregB₁ ⟨c₁, hc₁⟩, card_neighborFinset_eq_degree] at hge
  have hle := hdeg_le c₁
  omega

/-! ### 2. Step 5b(i): External Neighbor `x'` Lies in a Triangle -/

/-- **Triangle-in-side Step 5b(i)**: if `{x, y, z}` is a triangle with independent external
neighbors `x', y', z'`, both `G - {x', y}` and `G - {x', z}` are connected, and `x'` lies in a
triangle `{x', a, b}`, then `G` is `{0, 1, 2}`-list swappable. -/
theorem isListSwappable_const_three_of_triangle_indep_x'_in_triangle [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 3)
    (hdiam : ∀ u v a b, u ≠ v → G.Adj a b → G.Adj u a → G.Adj u b →
      G.Adj v a → G.Adj v b → False)
    {x y z x' y' z' a b : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hxx' : G.Adj x x') (hyy' : G.Adj y y') (hzz' : G.Adj z z')
    (hx'y : x' ≠ y) (hx'z : x' ≠ z) (hy'x : y' ≠ x) (hy'z : y' ≠ z)
    (hz'x : z' ≠ x) (hz'y : z' ≠ y)
    (hnx'y' : ¬ G.Adj x' y') (hnx'z' : ¬ G.Adj x' z')
    (hx'a : G.Adj x' a) (hx'b : G.Adj x' b) (hab : G.Adj a b)
    (hc1 : (G.induce ({x', y}ᶜ : Set V)).Connected)
    (hc2 : (G.induce ({x', z}ᶜ : Set V)).Connected) :
    G.IsListSwappable (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := by
  classical
  obtain ⟨hx'y'ne, hx'z'ne, _, hnx'y, hnx'z, hny'x, hny'z, hnz'x, hnz'y⟩ :=
    triangle_ext_props hdiam hxy hxz hyz hxx' hyy' hzz' hx'y hx'z hy'x hy'z hz'x hz'y
  have hNx : G.neighborFinset x = {y, z, x'} := by
    obtain ⟨w, hxw, hwy, hwz, hN⟩ := third_neighbor_of_cubic hreg hxy hxz hyz.ne
    have hm : x' ∈ ({y, z, w} : Finset V) := hN ▸ (mem_neighborFinset G _ _).mpr hxx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | rfl; exacts [(hx'y h).elim, (hx'z h).elim, hN]
  have hNy : G.neighborFinset y = {x, z, y'} := by
    obtain ⟨w, hyw, hwx, hwz, hN⟩ := third_neighbor_of_cubic hreg hxy.symm hyz hxz.ne
    have hm : y' ∈ ({x, z, w} : Finset V) := hN ▸ (mem_neighborFinset G _ _).mpr hyy'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | rfl; exacts [(hy'x h).elim, (hy'z h).elim, hN]
  have hNz : G.neighborFinset z = {x, y, z'} := by
    obtain ⟨w, hzw, hwx, hwy, hN⟩ := third_neighbor_of_cubic hreg hxz.symm hyz.symm hxy.ne
    have hm : z' ∈ ({x, y, w} : Finset V) := hN ▸ (mem_neighborFinset G _ _).mpr hzz'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | rfl; exacts [(hz'x h).elim, (hz'y h).elim, hN]
  have hax : a ≠ x := fun h ↦ by
    have hxb : G.Adj x b := h ▸ hab
    have hm : b ∈ ({y, z, x'} : Finset V) := hNx ▸ (mem_neighborFinset G _ _).mpr hxb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact hnx'y hx'b
    · exact hnx'z hx'b
    · exact hx'b.ne rfl
  have hbx : b ≠ x := fun h ↦ by
    have hxa : G.Adj x a := h ▸ hab.symm
    have hm : a ∈ ({y, z, x'} : Finset V) := hNx ▸ (mem_neighborFinset G _ _).mpr hxa
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact hnx'y hx'a
    · exact hnx'z hx'a
    · exact hx'a.ne rfl
  have hay : a ≠ y := fun h ↦ hnx'y (h ▸ hx'a)
  have haz : a ≠ z := fun h ↦ hnx'z (h ▸ hx'a)
  have hby : b ≠ y := fun h ↦ hnx'y (h ▸ hx'b)
  have hbz : b ≠ z := fun h ↦ hnx'z (h ▸ hx'b)
  have hay' : a ≠ y' := fun h ↦ hnx'y' (h ▸ hx'a)
  have haz' : a ≠ z' := fun h ↦ hnx'z' (h ▸ hx'a)
  have hby' : b ≠ y' := fun h ↦ hnx'y' (h ▸ hx'b)
  have hbz' : b ≠ z' := fun h ↦ hnx'z' (h ▸ hx'b)
  have hNx' : G.neighborFinset x' = {x, a, b} := by
    obtain ⟨w, hxw, hwx, hwa, hN⟩ := third_neighbor_of_cubic hreg hxx'.symm hx'a hax.symm
    have hm : b ∈ ({x, a, w} : Finset V) := hN ▸ (mem_neighborFinset G _ _).mpr hx'b
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | rfl; exacts [(hbx h).elim, (hab.ne' h).elim, hN]
  obtain ⟨a', haa', ha'x', ha'b, hNa⟩ := third_neighbor_of_cubic hreg hx'a.symm hab hx'b.ne
  obtain ⟨b', hbb', hb'x', hb'a, hNb⟩ := third_neighbor_of_cubic hreg hx'b.symm hab.symm hx'a.ne
  have ha'b' : a' ≠ b' := fun h ↦ hdiam x' a' a b ha'x'.symm hab hx'a hx'b haa'.symm (h ▸ hbb'.symm)
  let X : Finset V := {x, y, z, x', a, b}
  have hy'X : y' ∉ X := by
    simp [X, hy'x, hyy'.ne', hy'z, hx'y'ne.symm, hay'.symm, hby'.symm]
  have hz'X : z' ∉ X := by
    simp [X, hz'x, hz'y, hzz'.ne', hx'z'ne.symm, haz'.symm, hbz'.symm]
  have hnax : ¬ G.Adj a x := fun h ↦ by
    have hm : a ∈ ({y, z, x'} : Finset V) := hNx ▸ (mem_neighborFinset G _ _).mpr h.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h; exacts [hay h, haz h, hx'a.ne' h]
  have hnbx : ¬ G.Adj b x := fun h ↦ by
    have hm : b ∈ ({y, z, x'} : Finset V) := hNx ▸ (mem_neighborFinset G _ _).mpr h.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h; exacts [hby h, hbz h, hx'b.ne' h]
  have hnay : ¬ G.Adj a y := fun h ↦ by
    have hm : a ∈ ({x, z, y'} : Finset V) := hNy ▸ (mem_neighborFinset G _ _).mpr h.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h; exacts [hax h, haz h, hay' h]
  have hnby : ¬ G.Adj b y := fun h ↦ by
    have hm : b ∈ ({x, z, y'} : Finset V) := hNy ▸ (mem_neighborFinset G _ _).mpr h.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h; exacts [hbx h, hbz h, hby' h]
  have hnaz : ¬ G.Adj a z := fun h ↦ by
    have hm : a ∈ ({x, y, z'} : Finset V) := hNz ▸ (mem_neighborFinset G _ _).mpr h.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h; exacts [hax h, hay h, haz' h]
  have hnbz : ¬ G.Adj b z := fun h ↦ by
    have hm : b ∈ ({x, y, z'} : Finset V) := hNz ▸ (mem_neighborFinset G _ _).mpr h.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h; exacts [hbx h, hby h, hbz' h]
  have ha'X : a' ∉ X := by
    simp only [X, Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨fun h ↦ hnax (h ▸ haa'), fun h ↦ hnay (h ▸ haa'), fun h ↦ hnaz (h ▸ haa'),
      ha'x', haa'.ne', ha'b⟩
  have hb'X : b' ∉ X := by
    simp only [X, Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨fun h ↦ hnbx (h ▸ hbb'), fun h ↦ hnby (h ▸ hbb'), fun h ↦ hnbz (h ▸ hbb'),
      hb'x', hb'a, hbb'.ne'⟩
  obtain ⟨c₀, hc₀, hgd⟩ := exists_coloring_ne_pair_induce_compl hconn hreg hdiam ha'X hb'X ha'b'
    ⟨a, by simp [X], haa'.symm⟩ ⟨b, by simp [X], hbb'.symm⟩
  let α := c₀ ⟨y', hy'X⟩
  let β := c₀ ⟨z', hz'X⟩
  let γ := c₀ ⟨a', ha'X⟩
  let δ := c₀ ⟨b', hb'X⟩
  -- Reusable 6-vertex coloring extension helper on X = {x, y, z, x', a, b}
  have mkExt : ∀ (cx cy cz cx' ca cb : ℕ),
      cx ∈ ({0, 1, 2} : Finset ℕ) → cy ∈ ({0, 1, 2} : Finset ℕ) → cz ∈ ({0, 1, 2} : Finset ℕ) →
      cx' ∈ ({0, 1, 2} : Finset ℕ) → ca ∈ ({0, 1, 2} : Finset ℕ) → cb ∈ ({0, 1, 2} : Finset ℕ) →
      cx ≠ cy → cx ≠ cz → cy ≠ cz → cx ≠ cx' → cx' ≠ ca → cx' ≠ cb → ca ≠ cb →
      cy ≠ α → cz ≠ β → ca ≠ γ → cb ≠ δ →
      ∃ c₁ : G.Coloring ℕ, c₁.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)) ∧
        c₁ x = cx ∧ c₁ y = cy ∧ c₁ z = cz ∧ c₁ x' = cx' ∧ c₁ a = ca ∧ c₁ b = cb ∧
        (∀ (v : V) (hv : v ∉ X), c₁ v = c₀ ⟨v, hv⟩) := by
    intro cx cy cz cx' ca cb hcx hcy hcz hcx' hca hcb h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    let f : V → ℕ := fun v ↦
      if hv : v ∈ X then
        if v = x then cx else if v = y then cy else if v = z then cz
        else if v = x' then cx' else if v = a then ca else cb
      else c₀ ⟨v, hv⟩
    have hfx : f x = cx := by simp [f, X]
    have hfy : f y = cy := by simp [f, X, hxy.ne']
    have hfz : f z = cz := by simp [f, X, hxz.ne', hyz.ne']
    have hfx' : f x' = cx' := by simp [f, X, hxx'.ne', hx'y, hx'z]
    have hfa : f a = ca := by simp [f, X, hax, hay, haz, hx'a.ne']
    have hfb : f b = cb := by simp [f, X, hbx, hby, hbz, hx'b.ne', hab.ne']
    have hfout : ∀ (v : V) (hv : v ∉ X), f v = c₀ ⟨v, hv⟩ := fun v hv ↦ by
      dsimp only [f]; simp only [hv, ↓reduceDIte]
    have hcross : ∀ (s t : V), s ∈ X → t ∉ X → G.Adj s t → f s ≠ f t := fun s t hs ht hst ↦ by
      rw [hfout t ht]
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · have hm : t ∈ ({y, z, x'} : Finset V) := hNx ▸ (mem_neighborFinset G _ _).mpr hst
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h <;> exact (ht (by simp [X, h])).elim
      · have hm : t ∈ ({x, z, y'} : Finset V) := hNy ▸ (mem_neighborFinset G _ _).mpr hst
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact (ht (by simp [X, h])).elim
        · exact (ht (by simp [X, h])).elim
        · rw [hfy]; subst h; exact h8
      · have hm : t ∈ ({x, y, z'} : Finset V) := hNz ▸ (mem_neighborFinset G _ _).mpr hst
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact (ht (by simp [X, h])).elim
        · exact (ht (by simp [X, h])).elim
        · rw [hfz]; subst h; exact h9
      · have hm : t ∈ ({x, a, b} : Finset V) := hNx' ▸ (mem_neighborFinset G _ _).mpr hst
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h <;> exact (ht (by simp [X, h])).elim
      · have hm : t ∈ ({x', b, a'} : Finset V) := hNa ▸ (mem_neighborFinset G _ _).mpr hst
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact (ht (by simp [X, h])).elim
        · exact (ht (by simp [X, h])).elim
        · rw [hfa]; subst h; exact h10
      · have hm : t ∈ ({x', a, b'} : Finset V) := hNb ▸ (mem_neighborFinset G _ _).mpr hst
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact (ht (by simp [X, h])).elim
        · exact (ht (by simp [X, h])).elim
        · rw [hfb]; subst h; exact h11
    have hval : ∀ {u v : V}, G.Adj u v → f u ≠ f v := fun {u v} huv ↦ by
      by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
      · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact (huv.ne rfl).elim
          | exact (hnx'y huv).elim | exact (hnx'y huv.symm).elim
          | exact (hnx'z huv).elim | exact (hnx'z huv.symm).elim
          | exact (hnax huv).elim | exact (hnax huv.symm).elim
          | exact (hnbx huv).elim | exact (hnbx huv.symm).elim
          | exact (hnay huv).elim | exact (hnay huv.symm).elim
          | exact (hnby huv).elim | exact (hnby huv.symm).elim
          | exact (hnaz huv).elim | exact (hnaz huv.symm).elim
          | exact (hnbz huv).elim | exact (hnbz huv.symm).elim
          | (rw [hfx, hfy]; exact h1) | (rw [hfy, hfx]; exact h1.symm)
          | (rw [hfx, hfz]; exact h2) | (rw [hfz, hfx]; exact h2.symm)
          | (rw [hfy, hfz]; exact h3) | (rw [hfz, hfy]; exact h3.symm)
          | (rw [hfx, hfx']; exact h4) | (rw [hfx', hfx]; exact h4.symm)
          | (rw [hfx', hfa]; exact h5) | (rw [hfa, hfx']; exact h5.symm)
          | (rw [hfx', hfb]; exact h6) | (rw [hfb, hfx']; exact h6.symm)
          | (rw [hfa, hfb]; exact h7) | (rw [hfb, hfa]; exact h7.symm)
      · exact hcross u v hu hv huv
      · exact (hcross v u hv hu huv.symm).symm
      · rw [hfout u hu, hfout v hv]
        exact c₀.valid (show (G.induce ((X : Set V)ᶜ)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
    refine ⟨Coloring.mk f hval, fun v ↦ ?_, hfx, hfy, hfz, hfx', hfa, hfb, hfout⟩
    change f v ∈ ({0, 1, 2} : Finset ℕ)
    by_cases hv : v ∈ X
    · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h | h | h | h | h | h
      · rw [h, hfx]; exact hcx
      · rw [h, hfy]; exact hcy
      · rw [h, hfz]; exact hcz
      · rw [h, hfx']; exact hcx'
      · rw [h, hfa]; exact hca
      · rw [h, hfb]; exact hcb
    · rw [hfout v hv]; exact hc₀ ⟨v, hv⟩
  by_cases hab_col : α = β
  · obtain ⟨p, q, hp, hq, hpa, hqa, hpq⟩ := exists_other_two_colors (hc₀ ⟨y', hy'X⟩)
    have hpair : ∃ ca cb : ℕ, ca ∈ ({0, 1, 2} : Finset ℕ) ∧ cb ∈ ({0, 1, 2} : Finset ℕ) ∧
        p ≠ ca ∧ p ≠ cb ∧ ca ≠ cb ∧ ca ≠ γ ∧ cb ≠ δ := by
      by_cases h1 : q ≠ γ ∧ α ≠ δ
      · exact ⟨q, α, hq, hc₀ ⟨y', hy'X⟩, hpq, hpa, hqa, h1.1, h1.2⟩
      · refine ⟨α, q, hc₀ ⟨y', hy'X⟩, hq, hpa, hpq, hqa.symm, ?_, ?_⟩
        · intro hag
          exact h1 ⟨fun hqg ↦ hqa (hqg.trans hag.symm), fun had ↦ hgd (hag.symm.trans had)⟩
        · intro hqd
          exact h1 ⟨fun hqg ↦ hgd (hqg.symm.trans hqd), fun had ↦ hqa (hqd.trans had.symm)⟩
    obtain ⟨ca, cb, hca, hcb, hpca, hpcb, hcab, hcag, hcbd⟩ := hpair
    obtain ⟨c₁, hc₁, h1x, h1y, h1z, h1x', _, _, h1out⟩ := mkExt α p q p ca cb
      (hc₀ ⟨y', hy'X⟩) hp hq hp hca hcb hpa.symm hqa.symm hpq hpa.symm hpca hpcb hcab
      hpa (hab_col ▸ hqa) hcag hcbd
    have hS_conn : (G.induce ({y, z} : Set V)).Connected := by
      have : Nonempty ({y, z} : Set V) := ⟨⟨y, by simp⟩⟩
      refine Connected.mk fun u v ↦ ?_
      have hto : ∀ t : ({y, z} : Set V),
          (G.induce ({y, z} : Set V)).Reachable ⟨y, by simp⟩ t := fun ⟨t, ht⟩ ↦ by
        rcases ht with rfl | rfl
        · exact Reachable.refl _
        · exact Adj.reachable hyz
      exact (hto u).symm.trans (hto v)
    obtain ⟨c₂, hc₂, hj, hin, hout⟩ := listKempeEquiv_of_swap_closed_set hc₁ hp hq
      (S := {y, z}) (u₀ := y) (by simp) hS_conn
      (fun v hv ↦ by rcases hv with rfl | rfl; exacts [Or.inl h1y, Or.inr h1z])
      (fun v hv w hvw hw ↦ by
        have hca_w : c₁ w = α := by
          rcases hv with rfl | rfl
          · have hm : w ∈ ({x, z, y'} : Finset V) := hNy ▸ (mem_neighborFinset G _ _).mpr hvw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h
            · rw [h]; exact h1x
            · exact (hw (by simp [h])).elim
            · rw [h]; exact h1out y' hy'X
          · have hm : w ∈ ({x, y, z'} : Finset V) := hNz ▸ (mem_neighborFinset G _ _).mpr hvw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h
            · rw [h]; exact h1x
            · exact (hw (by simp [h])).elim
            · rw [h]; exact (h1out z' hz'X).trans hab_col.symm
        exact ⟨hca_w ▸ hpa.symm, hca_w ▸ hqa.symm⟩)
    exact isListSwappable_const_three_of_triangle_jump hreg hxy hxz hyz hxx' hx'y hx'z
      hnx'y hnx'z hc1 hc2 hc₁ hc₂ (h1x'.trans h1y.symm)
      (by rw [hout x' (by simp [hx'y, hx'z]), h1x', hin z (by simp), h1z, Equiv.swap_apply_right])
      hj
  · obtain ⟨q, r, hq, hr, hqg, hrg, hqr⟩ := exists_other_two_colors (hc₀ ⟨a', ha'X⟩)
    have hpair : ∃ cy cz : ℕ, cy ∈ ({0, 1, 2} : Finset ℕ) ∧ cz ∈ ({0, 1, 2} : Finset ℕ) ∧
        cy ≠ γ ∧ cz ≠ γ ∧ cy ≠ cz ∧ cy ≠ α ∧ cz ≠ β := by
      by_cases h1 : q ≠ α ∧ r ≠ β
      · exact ⟨q, r, hq, hr, hqg, hrg, hqr, h1.1, h1.2⟩
      · refine ⟨r, q, hr, hq, hrg, hqg, hqr.symm, ?_, ?_⟩
        · intro hra
          exact h1 ⟨fun hqa ↦ hqr (hqa.trans hra.symm), fun hrb ↦ hab_col (hra.symm.trans hrb)⟩
        · intro hqb
          exact h1 ⟨fun hqa ↦ hab_col (hqa.symm.trans hqb), fun hrb ↦ hqr (hqb.trans hrb.symm)⟩
    obtain ⟨cy, cz, hcy, hcz, hcyg, hczg, hcyz, hcyα, hczβ⟩ := hpair
    obtain ⟨c₁, hc₁, h1x, h1y, h1z, h1x', h1a, h1b, h1out⟩ := mkExt γ cy cz cy cz γ
      (hc₀ ⟨a', ha'X⟩) hcy hcz hcy hcz (hc₀ ⟨a', ha'X⟩)
      hcyg.symm hczg.symm hcyz hcyg.symm hcyz hcyg hczg hcyα hczβ hczg hgd
    have hS_conn : (G.induce ({x', a} : Set V)).Connected := by
      have : Nonempty ({x', a} : Set V) := ⟨⟨x', by simp⟩⟩
      refine Connected.mk fun u v ↦ ?_
      have hto : ∀ t : ({x', a} : Set V),
          (G.induce ({x', a} : Set V)).Reachable ⟨x', by simp⟩ t := fun ⟨t, ht⟩ ↦ by
        rcases ht with rfl | rfl
        · exact Reachable.refl _
        · exact Adj.reachable hx'a
      exact (hto u).symm.trans (hto v)
    obtain ⟨c₂, hc₂, hj, hin, hout⟩ := listKempeEquiv_of_swap_closed_set hc₁ hcy hcz
      (S := {x', a}) (u₀ := x') (by simp) hS_conn
      (fun v hv ↦ by rcases hv with rfl | rfl; exacts [Or.inl h1x', Or.inr h1a])
      (fun v hv w hvw hw ↦ by
        have hcg_w : c₁ w = γ := by
          rcases hv with rfl | rfl
          · have hm : w ∈ ({x, a, b} : Finset V) := hNx' ▸ (mem_neighborFinset G _ _).mpr hvw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h
            · rw [h]; exact h1x
            · exact (hw (by simp [h])).elim
            · rw [h]; exact h1b
          · have hm : w ∈ ({x', b, a'} : Finset V) := hNa ▸ (mem_neighborFinset G _ _).mpr hvw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h
            · exact (hw (by simp [h])).elim
            · rw [h]; exact h1b
            · rw [h]; exact h1out a' ha'X
        exact ⟨hcg_w ▸ hcyg.symm, hcg_w ▸ hczg.symm⟩)
    exact isListSwappable_const_three_of_triangle_jump hreg hxy hxz hyz hxx' hx'y hx'z
      hnx'y hnx'z hc1 hc2 hc₁ hc₂ (h1x'.trans h1y.symm)
      (by rw [hin x' (by simp), h1x', Equiv.swap_apply_left, hout z (by simp [hx'z.symm, haz.symm]),
        h1z]) hj

/-! ### 3. Step 5b Auxiliary Subcases: `5`-Cycle Component and Two-Triangle Endblocks -/

/-- **Step 5b `5`-cycle subcase**: explicit Kempe-jump coloring for the `10`-vertex graph
formed by a triangle `{x, y, z}` with independent external neighbors and a `5`-cycle component. -/
theorem isListSwappable_of_triangle_indep_five_cycle [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 3)
    {x y z x' y' z' u₁ u₂ u₃ u₄ : V}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hxx' : G.Adj x x') (hyy' : G.Adj y y') (hzz' : G.Adj z z')
    (hx'y : x' ≠ y) (hx'z : x' ≠ z)
    (hnx'y : ¬ G.Adj x' y) (hnx'z : ¬ G.Adj x' z)
    (hNx : G.neighborFinset x = {y, z, x'})
    (hNy : G.neighborFinset y = {x, z, y'})
    (hNz : G.neighborFinset z = {x, y, z'})
    (hNx' : G.neighborFinset x' = {x, u₁, u₄})
    (hNu₁ : G.neighborFinset u₁ = {x', u₂, y'} ∨ G.neighborFinset u₁ = {x', u₂, z'})
    (hNu₂ : G.neighborFinset u₂ = {u₁, u₃, y'} ∨ G.neighborFinset u₂ = {u₁, u₃, z'})
    (hNu₃ : G.neighborFinset u₃ = {u₂, u₄, y'} ∨ G.neighborFinset u₃ = {u₂, u₄, z'})
    (hNu₄ : G.neighborFinset u₄ = {x', u₃, y'} ∨ G.neighborFinset u₄ = {x', u₃, z'})
    (hNy'_sub : G.neighborFinset y' ⊆ {y, u₁, u₂, u₃, u₄})
    (hNz'_sub : G.neighborFinset z' ⊆ {z, u₁, u₂, u₃, u₄})
    (hT_disj : ({x, y, z, y', z', x', u₁, u₂, u₃, u₄} : Finset V).card = 10)
    (hy'z'_disj : ∀ w ∈ ({u₁, u₂, u₃, u₄} : Finset V), ¬ (G.Adj y' w ∧ G.Adj z' w))
    (hy'_card : (({u₁, u₂, u₃, u₄} : Finset V).filter (G.Adj y')).card = 2)
    (hc1 : (G.induce ({x', y}ᶜ : Set V)).Connected)
    (hc2 : (G.induce ({x', z}ᶜ : Set V)).Connected) :
    G.IsListSwappable (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := by
  classical
  let T : Finset V := {x, y, z, y', z', x', u₁, u₂, u₃, u₄}
  have hall_T : ∀ v : V, v ∈ T := fun v ↦ by
    obtain ⟨p⟩ := hconn x v
    suffices ∀ {a b : V} (q : G.Walk a b), a ∈ T → b ∈ T from this p (by simp [T])
    intro a b q; induction q with
    | nil => exact id
    | @cons a m _ ham _ ih =>
      intro ha; refine ih ?_
      have hm : m ∈ G.neighborFinset a := (mem_neighborFinset G _ _).mpr ham
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hNx] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> simp [T]
      · rw [hNy] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> simp [T]
      · rw [hNz] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> simp [T]
      · have hm' := hNy'_sub hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
        rcases hm' with rfl | rfl | rfl | rfl | rfl <;> simp [T]
      · have hm' := hNz'_sub hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
        rcases hm' with rfl | rfl | rfl | rfl | rfl <;> simp [T]
      · rw [hNx'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> simp [T]
      · rcases hNu₁ with h | h
        · rw [h] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> simp [T]
        · rw [h] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> simp [T]
      · rcases hNu₂ with h | h
        · rw [h] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> simp [T]
        · rw [h] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> simp [T]
      · rcases hNu₃ with h | h
        · rw [h] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> simp [T]
        · rw [h] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> simp [T]
      · rcases hNu₄ with h | h
        · rw [h] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> simp [T]
        · rw [h] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> simp [T]
  -- Extract pairwise distinctness of all 10 vertices via list nodup
  let L10 : List V := [x, y, z, y', z', x', u₁, u₂, u₃, u₄]
  have hnd : L10.Nodup := by
    have hcard_eq : L10.toFinset.card = L10.length := by
      have : L10.toFinset = T := by simp [L10, T]
      rw [this, hT_disj]; rfl
    have aux : ∀ (l : List V), l.toFinset.card = l.length → l.Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a t ih =>
        intro h; rw [List.toFinset_cons, List.length_cons] at h
        by_cases ha : a ∈ t
        · rw [Finset.insert_eq_of_mem (List.mem_toFinset.mpr ha)] at h
          have hle := List.toFinset_card_le t; omega
        · rw [Finset.card_insert_of_notMem (by simpa using ha)] at h
          exact List.nodup_cons.mpr ⟨ha, ih (by omega)⟩
    exact aux L10 hcard_eq
  dsimp only [L10] at hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, ← ne_eq, not_false_eq_true] at hnd
  obtain ⟨⟨hxy0, hxz0, hxy'0, hxz'0, hxx'0, hxu₁, hxu₂, hxu₃, hxu₄⟩,
    ⟨hyz0, hyy'0, hyz'0, hyx'0, hyu₁, hyu₂, hyu₃, hyu₄⟩,
    ⟨hzy'0, hzz'0, hzx'0, hzu₁, hzu₂, hzu₃, hzu₄⟩,
    ⟨hy'z'0, hy'x'0, hy'u₁, hy'u₂, hy'u₃, hy'u₄⟩,
    ⟨hz'x'0, hz'u₁, hz'u₂, hz'u₃, hz'u₄⟩,
    ⟨hx'u₁, hx'u₂, hx'u₃, hx'u₄⟩,
    ⟨hu₁u₂, hu₁u₃, hu₁u₄⟩, ⟨hu₂u₃, hu₂u₄⟩, hu₃u₄⟩ := hnd
  -- Color helper: given (cu2, cu3, cy', cz') avoiding neighbors, finish via swap on {x'}
  have finish : ∀ (cu₂ cu₃ cy' cz' : ℕ),
      cu₂ ∈ ({1, 2} : Finset ℕ) → cu₃ ∈ ({1, 2} : Finset ℕ) → cu₂ ≠ cu₃ →
      cy' ∈ ({0, 2} : Finset ℕ) → cz' ∈ ({0, 1} : Finset ℕ) →
      (G.Adj y' u₁ → cy' ≠ 0) → (G.Adj y' u₄ → cy' ≠ 0) →
      (G.Adj y' u₂ → cy' ≠ cu₂) → (G.Adj y' u₃ → cy' ≠ cu₃) →
      (G.Adj z' u₁ → cz' ≠ 0) → (G.Adj z' u₄ → cz' ≠ 0) →
      (G.Adj z' u₂ → cz' ≠ cu₂) → (G.Adj z' u₃ → cz' ≠ cu₃) →
      G.IsListSwappable (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := by
    intro cu₂ cu₃ cy' cz' hcu₂ hcu₃ h23 hcy' hcz' hy1 hy4 hy2 hy3 hz1 hz4 hz2 hz3
    let f : V → ℕ := fun v ↦
      if v = x then 0 else if v = y then 1 else if v = z then 2
      else if v = y' then cy' else if v = z' then cz'
      else if v = x' then 1 else if v = u₁ then 0 else if v = u₂ then cu₂
      else if v = u₃ then cu₃ else 0
    have hfx : f x = 0 := by dsimp only [f]; simp only [↓reduceIte]
    have hfy : f y = 1 := by dsimp only [f]; simp only [hxy0.symm, ↓reduceIte]
    have hfz : f z = 2 := by dsimp only [f]; simp only [hxz0.symm, hyz0.symm, ↓reduceIte]
    have hfy' : f y' = cy' := by
      dsimp only [f]; simp only [hxy'0.symm, hyy'0.symm, hzy'0.symm, ↓reduceIte]
    have hfz' : f z' = cz' := by
      dsimp only [f]; simp only [hxz'0.symm, hyz'0.symm, hzz'0.symm, hy'z'0.symm, ↓reduceIte]
    have hfx' : f x' = 1 := by
      dsimp only [f]
      simp only [hxx'0.symm, hyx'0.symm, hzx'0.symm, hy'x'0.symm, hz'x'0.symm, ↓reduceIte]
    have hfu₁ : f u₁ = 0 := by
      dsimp only [f]
      simp only [hxu₁.symm, hyu₁.symm, hzu₁.symm, hy'u₁.symm, hz'u₁.symm, hx'u₁.symm, ↓reduceIte]
    have hfu₂ : f u₂ = cu₂ := by
      dsimp only [f]
      simp only [hxu₂.symm, hyu₂.symm, hzu₂.symm, hy'u₂.symm, hz'u₂.symm, hx'u₂.symm,
        hu₁u₂.symm, ↓reduceIte]
    have hfu₃ : f u₃ = cu₃ := by
      dsimp only [f]
      simp only [hxu₃.symm, hyu₃.symm, hzu₃.symm, hy'u₃.symm, hz'u₃.symm, hx'u₃.symm,
        hu₁u₃.symm, hu₂u₃.symm, ↓reduceIte]
    have hfu₄ : f u₄ = 0 := by
      dsimp only [f]
      simp only [hxu₄.symm, hyu₄.symm, hzu₄.symm, hy'u₄.symm, hz'u₄.symm, hx'u₄.symm,
        hu₁u₄.symm, hu₂u₄.symm, hu₃u₄.symm, ↓reduceIte]
    have hcu₂0 : cu₂ ≠ 0 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hcu₂; omega
    have hcu₃0 : cu₃ ≠ 0 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hcu₃; omega
    have hcy'1 : cy' ≠ 1 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hcy'; omega
    have hcz'2 : cz' ≠ 2 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hcz'; omega
    have hval : ∀ {a b : V}, G.Adj a b → f a ≠ f b := fun {a b} hab ↦ by
      have ha : a ∈ T := hall_T a
      have hm : b ∈ G.neighborFinset a := (mem_neighborFinset G _ _).mpr hab
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hNx] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · rw [hfx, hfy]; decide
        · rw [hfx, hfz]; decide
        · rw [hfx, hfx']; decide
      · rw [hNy] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · rw [hfy, hfx]; decide
        · rw [hfy, hfz]; decide
        · rw [hfy, hfy']; exact hcy'1.symm
      · rw [hNz] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · rw [hfz, hfx]; decide
        · rw [hfz, hfy]; decide
        · rw [hfz, hfz']; exact hcz'2.symm
      · have hm' := hNy'_sub hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
        rcases hm' with rfl | rfl | rfl | rfl | rfl
        · rw [hfy', hfy]; exact hcy'1
        · rw [hfy', hfu₁]; exact hy1 hab
        · rw [hfy', hfu₂]; exact hy2 hab
        · rw [hfy', hfu₃]; exact hy3 hab
        · rw [hfy', hfu₄]; exact hy4 hab
      · have hm' := hNz'_sub hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
        rcases hm' with rfl | rfl | rfl | rfl | rfl
        · rw [hfz', hfz]; exact hcz'2
        · rw [hfz', hfu₁]; exact hz1 hab
        · rw [hfz', hfu₂]; exact hz2 hab
        · rw [hfz', hfu₃]; exact hz3 hab
        · rw [hfz', hfu₄]; exact hz4 hab
      · rw [hNx'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · rw [hfx', hfx]; decide
        · rw [hfx', hfu₁]; decide
        · rw [hfx', hfu₄]; decide
      · rcases hNu₁ with h | h
        · rw [h] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · rw [hfu₁, hfx']; decide
          · rw [hfu₁, hfu₂]; exact hcu₂0.symm
          · rw [hfu₁, hfy']; exact (hy1 hab.symm).symm
        · rw [h] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · rw [hfu₁, hfx']; decide
          · rw [hfu₁, hfu₂]; exact hcu₂0.symm
          · rw [hfu₁, hfz']; exact (hz1 hab.symm).symm
      · rcases hNu₂ with h | h
        · rw [h] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · rw [hfu₂, hfu₁]; exact hcu₂0
          · rw [hfu₂, hfu₃]; exact h23
          · rw [hfu₂, hfy']; exact (hy2 hab.symm).symm
        · rw [h] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · rw [hfu₂, hfu₁]; exact hcu₂0
          · rw [hfu₂, hfu₃]; exact h23
          · rw [hfu₂, hfz']; exact (hz2 hab.symm).symm
      · rcases hNu₃ with h | h
        · rw [h] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · rw [hfu₃, hfu₂]; exact h23.symm
          · rw [hfu₃, hfu₄]; exact hcu₃0
          · rw [hfu₃, hfy']; exact (hy3 hab.symm).symm
        · rw [h] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · rw [hfu₃, hfu₂]; exact h23.symm
          · rw [hfu₃, hfu₄]; exact hcu₃0
          · rw [hfu₃, hfz']; exact (hz3 hab.symm).symm
      · rcases hNu₄ with h | h
        · rw [h] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · rw [hfu₄, hfx']; decide
          · rw [hfu₄, hfu₃]; exact hcu₃0.symm
          · rw [hfu₄, hfy']; exact (hy4 hab.symm).symm
        · rw [h] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · rw [hfu₄, hfx']; decide
          · rw [hfu₄, hfu₃]; exact hcu₃0.symm
          · rw [hfu₄, hfz']; exact (hz4 hab.symm).symm
    let c₁ : G.Coloring ℕ := Coloring.mk f hval
    have hc₁ : c₁.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := fun v ↦ by
      change f v ∈ ({0, 1, 2} : Finset ℕ)
      have hv : v ∈ T := hall_T v
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h | h | h | h | h | h | h | h | h | h
      · rw [h, hfx]; decide
      · rw [h, hfy]; decide
      · rw [h, hfz]; decide
      · rw [h, hfy']; simp only [Finset.mem_insert, Finset.mem_singleton] at hcy' ⊢; omega
      · rw [h, hfz']; simp only [Finset.mem_insert, Finset.mem_singleton] at hcz' ⊢; omega
      · rw [h, hfx']; decide
      · rw [h, hfu₁]; decide
      · rw [h, hfu₂]; simp only [Finset.mem_insert, Finset.mem_singleton] at hcu₂ ⊢; omega
      · rw [h, hfu₃]; simp only [Finset.mem_insert, Finset.mem_singleton] at hcu₃ ⊢; omega
      · rw [h, hfu₄]; decide
    have hsing : (G.induce ({x'} : Set V)).Connected := by
      have : Nonempty ({x'} : Set V) := ⟨⟨x', rfl⟩⟩
      exact Connected.mk fun a b ↦ by
        have : a = b := Subtype.ext (a.2.trans b.2.symm); subst this; exact Reachable.refl _
    obtain ⟨c₂, hc₂, hj, hin, hout⟩ := listKempeEquiv_of_swap_closed_set hc₁
      (by decide : (1 : ℕ) ∈ ({0, 1, 2} : Finset ℕ))
      (by decide : (2 : ℕ) ∈ ({0, 1, 2} : Finset ℕ))
      (S := {x'}) (u₀ := x') rfl hsing
      (fun v hv ↦ Or.inl (by rw [hv]; exact hfx'))
      (fun v hv w hvw _ ↦ by
        have hm : w ∈ ({x, u₁, u₄} : Finset V) :=
          hNx' ▸ (mem_neighborFinset G _ _).mpr (hv ▸ hvw)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        have hc0 : c₁ w = 0 := by
          rcases hm with h | h | h
          · rw [h]; exact hfx
          · rw [h]; exact hfu₁
          · rw [h]; exact hfu₄
        exact ⟨by omega, by omega⟩)
    exact isListSwappable_const_three_of_triangle_jump hreg hxy hxz hyz hxx' hx'y hx'z
      hnx'y hnx'z hc1 hc2 hc₁ hc₂ (hfx'.trans hfy.symm)
      (by rw [hin x' rfl, show c₁ x' = 1 from hfx', Equiv.swap_apply_left, hout z hx'z.symm,
        show c₁ z = 2 from hfz]) hj
  -- Case split on whether y' is adjacent to u₂ and/or u₃
  by_cases hy2 : G.Adj y' u₂ <;> by_cases hy3 : G.Adj y' u₃
  · -- y' adj {u₂, u₃}, so y' not adj {u₁, u₄}; use (1, 2, 0, 1)
    have hny1 : ¬ G.Adj y' u₁ := fun h ↦ by
      have hsub : ({u₁, u₂, u₃} : Finset V) ⊆ ({u₁, u₂, u₃, u₄} : Finset V).filter (G.Adj y') := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> simp [h, hy2, hy3]
      have hnd3 : ({u₁, u₂, u₃} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hu₁u₂, hu₁u₃]), Finset.card_pair hu₂u₃]
      have hle := Finset.card_le_card hsub; rw [hnd3, hy'_card] at hle; omega
    have hny4 : ¬ G.Adj y' u₄ := fun h ↦ by
      have hsub : ({u₂, u₃, u₄} : Finset V) ⊆ ({u₁, u₂, u₃, u₄} : Finset V).filter (G.Adj y') := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> simp [h, hy2, hy3]
      have hnd3 : ({u₂, u₃, u₄} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hu₂u₃, hu₂u₄]), Finset.card_pair hu₃u₄]
      have hle := Finset.card_le_card hsub; rw [hnd3, hy'_card] at hle; omega
    exact finish 1 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun h ↦ (hny1 h).elim) (fun h ↦ (hny4 h).elim) (fun _ ↦ by decide) (fun _ ↦ by decide)
      (fun _ ↦ by decide) (fun _ ↦ by decide)
      (fun h ↦ (hy'z'_disj u₂ (by simp) ⟨hy2, h⟩).elim)
      (fun h ↦ (hy'z'_disj u₃ (by simp) ⟨hy3, h⟩).elim)
  · -- y' adj u₂, ¬ y' adj u₃: use (1, 2, 2, 1)
    exact finish 1 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ ↦ by decide) (fun _ ↦ by decide) (fun _ ↦ by decide) (fun h ↦ (hy3 h).elim)
      (fun _ ↦ by decide) (fun _ ↦ by decide)
      (fun h ↦ (hy'z'_disj u₂ (by simp) ⟨hy2, h⟩).elim) (fun _ ↦ by decide)
  · -- ¬ y' adj u₂, y' adj u₃: use (2, 1, 2, 1)
    exact finish 2 1 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ ↦ by decide) (fun _ ↦ by decide) (fun h ↦ (hy2 h).elim) (fun _ ↦ by decide)
      (fun _ ↦ by decide) (fun _ ↦ by decide) (fun _ ↦ by decide)
      (fun h ↦ (hy'z'_disj u₃ (by simp) ⟨hy3, h⟩).elim)
  · -- ¬ y' adj u₂, ¬ y' adj u₃ (so y' adj {u₁, u₄}): use (1, 2, 2, 0)
    have hnz1 : ¬ G.Adj z' u₁ := fun hz1 ↦ by
      have hsub : (({u₁, u₂, u₃, u₄} : Finset V).filter (G.Adj y')) ⊆ {u₄} := by
        intro w hw; obtain ⟨hm, hadj⟩ := Finset.mem_filter.mp hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with h | h | h | h
        · rw [h] at hadj; exact (hy'z'_disj u₁ (by simp) ⟨hadj, hz1⟩).elim
        · rw [h] at hadj; exact (hy2 hadj).elim
        · rw [h] at hadj; exact (hy3 hadj).elim
        · exact h
      have hle := Finset.card_le_card hsub; rw [hy'_card, Finset.card_singleton] at hle; omega
    have hnz4 : ¬ G.Adj z' u₄ := fun hz4 ↦ by
      have hsub : (({u₁, u₂, u₃, u₄} : Finset V).filter (G.Adj y')) ⊆ {u₁} := by
        intro w hw; obtain ⟨hm, hadj⟩ := Finset.mem_filter.mp hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with h | h | h | h
        · exact h
        · rw [h] at hadj; exact (hy2 hadj).elim
        · rw [h] at hadj; exact (hy3 hadj).elim
        · rw [h] at hadj; exact (hy'z'_disj u₄ (by simp) ⟨hadj, hz4⟩).elim
      have hle := Finset.card_le_card hsub; rw [hy'_card, Finset.card_singleton] at hle; omega
    exact finish 1 2 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ ↦ by decide) (fun _ ↦ by decide) (fun h ↦ (hy2 h).elim) (fun h ↦ (hy3 h).elim)
      (fun h ↦ (hnz1 h).elim) (fun h ↦ (hnz4 h).elim) (fun _ ↦ by decide) (fun _ ↦ by decide)

private lemma isListSwappable_two_triangles_of_hasListColoring [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {x y z x' y' z' a₁ b₁ c₁ a₂ b₂ w₁ : V}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hxx' : G.Adj x x') (hx'y : x' ≠ y) (hx'z : x' ≠ z)
    (hy'x : y' ≠ x) (hy'z : y' ≠ z) (hz'x : z' ≠ x) (hz'y : z' ≠ y)
    (hyy' : G.Adj y y') (hzz' : G.Adj z z') (hy'z'ne : y' ≠ z')
    (hnx'y : ¬ G.Adj x' y) (hnx'z : ¬ G.Adj x' z)
    (hNx : G.neighborFinset x = {y, z, x'}) (hNy : G.neighborFinset y = {x, z, y'})
    (hNz : G.neighborFinset z = {x, y, z'})
    (hNy' : G.neighborFinset y' = {y, a₁, a₂}) (hNz' : G.neighborFinset z' = {z, b₁, b₂})
    (hNa₁ : G.neighborFinset a₁ = {y', b₁, c₁}) (hNb₁ : G.neighborFinset b₁ = {z', a₁, c₁})
    (hNc₁ : G.neighborFinset c₁ = {a₁, b₁, w₁})
    (hc₁a₁ : G.Adj c₁ a₁) (hc₁b₁ : G.Adj c₁ b₁) (ha₁b₁ : G.Adj a₁ b₁)
    (hdisj_X₀ : ∀ u ∈ ({x, y, z, y', z'} : Finset V), ∀ w ∈ ({a₁, b₁, c₁} : Finset V), u ≠ w)
    (hx'X₂ : x' ∉ ({x, y, z, y', z', a₁, b₁, c₁} : Finset V))
    (ha₂X₂ : a₂ ∉ ({x, y, z, y', z', a₁, b₁, c₁} : Finset V))
    (hb₂X₂ : b₂ ∉ ({x, y, z, y', z', a₁, b₁, c₁} : Finset V))
    (hw₁X₂ : w₁ ∉ ({x, y, z, y', z', a₁, b₁, c₁} : Finset V))
    (hc1 : (G.induce ({x', y}ᶜ : Set V)).Connected)
    (hc2 : (G.induce ({x', z}ᶜ : Set V)).Connected)
    (hcol : (G.induce (({x, y, z, y', z', a₁, b₁, c₁} : Finset V) : Set V)ᶜ).HasListColoring
      (fun u ↦ if u.1 ∈ ({x', a₂, b₂, w₁} : Finset V) then {1, 2} else {0, 1, 2})) :
    G.IsListSwappable (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := by
  let X₂ : Finset V := {x, y, z, y', z', a₁, b₁, c₁}
  obtain ⟨cH, hcH⟩ := hcol
  let f : V → ℕ := fun v ↦
    if hv : v ∈ X₂ then
      if v = x then 0 else if v = y then 1 else if v = z then 2
      else if v = y' then 0 else if v = z' then 0
      else if v = a₁ then 1 else if v = b₁ then 2 else 0
    else cH ⟨v, hv⟩
  have hfx : f x = 0 := by simp only [f, show x ∈ X₂ by simp [X₂], ↓reduceDIte, ↓reduceIte]
  have hfy : f y = 1 := by
    simp only [f, show y ∈ X₂ by simp [X₂], ↓reduceDIte, hxy.ne', ↓reduceIte]
  have hfz : f z = 2 := by
    simp only [f, show z ∈ X₂ by simp [X₂], ↓reduceDIte, hxz.ne', hyz.ne', ↓reduceIte]
  have hfy' : f y' = 0 := by
    simp only [f, show y' ∈ X₂ by simp [X₂], ↓reduceDIte, hy'x, hyy'.ne', hy'z, ↓reduceIte]
  have hfz' : f z' = 0 := by
    simp only [f, show z' ∈ X₂ by simp [X₂], ↓reduceDIte, hz'x, hz'y, hzz'.ne', hy'z'ne.symm,
      ↓reduceIte]
  have hfa₁ : f a₁ = 1 := by
    simp only [f, show a₁ ∈ X₂ by simp [X₂], ↓reduceDIte,
      (hdisj_X₀ x (by simp) a₁ (by simp)).symm, (hdisj_X₀ y (by simp) a₁ (by simp)).symm,
      (hdisj_X₀ z (by simp) a₁ (by simp)).symm, (hdisj_X₀ y' (by simp) a₁ (by simp)).symm,
      (hdisj_X₀ z' (by simp) a₁ (by simp)).symm, ↓reduceIte]
  have hfb₁ : f b₁ = 2 := by
    simp only [f, show b₁ ∈ X₂ by simp [X₂], ↓reduceDIte,
      (hdisj_X₀ x (by simp) b₁ (by simp)).symm, (hdisj_X₀ y (by simp) b₁ (by simp)).symm,
      (hdisj_X₀ z (by simp) b₁ (by simp)).symm, (hdisj_X₀ y' (by simp) b₁ (by simp)).symm,
      (hdisj_X₀ z' (by simp) b₁ (by simp)).symm, ha₁b₁.ne', ↓reduceIte]
  have hfc₁ : f c₁ = 0 := by
    simp only [f, show c₁ ∈ X₂ by simp [X₂], ↓reduceDIte,
      (hdisj_X₀ x (by simp) c₁ (by simp)).symm, (hdisj_X₀ y (by simp) c₁ (by simp)).symm,
      (hdisj_X₀ z (by simp) c₁ (by simp)).symm, (hdisj_X₀ y' (by simp) c₁ (by simp)).symm,
      (hdisj_X₀ z' (by simp) c₁ (by simp)).symm, hc₁a₁.ne, hc₁b₁.ne, ↓reduceIte]
  have hfout : ∀ (v : V) (hv : v ∉ X₂), f v = cH ⟨v, hv⟩ := fun v hv ↦ by
    dsimp only [f]; simp only [hv, ↓reduceDIte]
  have hne0_bd : ∀ (t : V) (ht : t ∉ X₂), t ∈ ({x', a₂, b₂, w₁} : Finset V) →
      cH ⟨t, ht⟩ ≠ 0 := fun t ht htm ↦ by
    have hm := hcH ⟨t, ht⟩; simp only [htm, ↓reduceIte] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
  have hval_from_X₂ : ∀ (s t : V), s ∈ X₂ → G.Adj s t → f s ≠ f t := fun s t hs hst ↦ by
    have hm : t ∈ G.neighborFinset s := (mem_neighborFinset G _ _).mpr hst
    simp only [X₂, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hNx] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · rw [h, hfx, hfy]; decide
      · rw [h, hfx, hfz]; decide
      · rw [h, hfx, hfout x' hx'X₂]; exact (hne0_bd x' hx'X₂ (by simp)).symm
    · rw [hNy] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · rw [h, hfy, hfx]; decide
      · rw [h, hfy, hfz]; decide
      · rw [h, hfy, hfy']; decide
    · rw [hNz] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · rw [h, hfz, hfx]; decide
      · rw [h, hfz, hfy]; decide
      · rw [h, hfz, hfz']; decide
    · rw [hNy'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · rw [h, hfy', hfy]; decide
      · rw [h, hfy', hfa₁]; decide
      · rw [h, hfy', hfout a₂ ha₂X₂]; exact (hne0_bd a₂ ha₂X₂ (by simp)).symm
    · rw [hNz'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · rw [h, hfz', hfz]; decide
      · rw [h, hfz', hfb₁]; decide
      · rw [h, hfz', hfout b₂ hb₂X₂]; exact (hne0_bd b₂ hb₂X₂ (by simp)).symm
    · rw [hNa₁] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · rw [h, hfa₁, hfy']; decide
      · rw [h, hfa₁, hfb₁]; decide
      · rw [h, hfa₁, hfc₁]; decide
    · rw [hNb₁] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · rw [h, hfb₁, hfz']; decide
      · rw [h, hfb₁, hfa₁]; decide
      · rw [h, hfb₁, hfc₁]; decide
    · rw [hNc₁] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · rw [h, hfc₁, hfa₁]; decide
      · rw [h, hfc₁, hfb₁]; decide
      · rw [h, hfc₁, hfout w₁ hw₁X₂]; exact (hne0_bd w₁ hw₁X₂ (by simp)).symm
  have hval : ∀ {u v : V}, G.Adj u v → f u ≠ f v := fun {u v} huv ↦ by
    by_cases hu : u ∈ X₂
    · exact hval_from_X₂ u v hu huv
    · by_cases hv : v ∈ X₂
      · exact (hval_from_X₂ v u hv huv.symm).symm
      · rw [hfout u hu, hfout v hv]
        exact cH.valid (show (G.induce (X₂ : Set V)ᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
  obtain ⟨c₁', hc₁'_eq⟩ : ∃ c : G.Coloring ℕ, ∀ v, c v = f v := ⟨Coloring.mk f hval, fun _ ↦ rfl⟩
  have hc₁' : c₁'.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := fun v ↦ by
    dsimp only
    rw [hc₁'_eq v]
    by_cases hv : v ∈ X₂
    · simp only [X₂, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h | h | h | h | h | h | h | h
      · rw [h, hfx]; decide
      · rw [h, hfy]; decide
      · rw [h, hfz]; decide
      · rw [h, hfy']; decide
      · rw [h, hfz']; decide
      · rw [h, hfa₁]; decide
      · rw [h, hfb₁]; decide
      · rw [h, hfc₁]; decide
    · rw [hfout v hv]
      have hm := hcH ⟨v, hv⟩
      dsimp only at hm
      split_ifs at hm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; omega
      · exact hm
  have hS_conn : (G.induce ({y, z} : Set V)).Connected := by
    have : Nonempty ({y, z} : Set V) := ⟨⟨y, by simp⟩⟩
    refine Connected.mk fun u v ↦ ?_
    have hto : ∀ t : ({y, z} : Set V),
        (G.induce ({y, z} : Set V)).Reachable ⟨y, by simp⟩ t := fun ⟨t, ht⟩ ↦ by
      rcases ht with rfl | rfl
      · exact Reachable.refl _
      · exact Adj.reachable hyz
    exact (hto u).symm.trans (hto v)
  obtain ⟨c₂', hc₂', hj, hin, hout⟩ := listKempeEquiv_of_swap_closed_set hc₁'
    (by decide : (1 : ℕ) ∈ ({0, 1, 2} : Finset ℕ))
    (by decide : (2 : ℕ) ∈ ({0, 1, 2} : Finset ℕ))
    (S := {y, z}) (u₀ := y) (by simp) hS_conn
    (fun v hv ↦ by
      rcases hv with h | h
      · rw [h]; exact Or.inl ((hc₁'_eq y).trans hfy)
      · rw [h]; exact Or.inr ((hc₁'_eq z).trans hfz))
    (fun v hv w hvw hw ↦ by
      have hc0 : c₁' w = 0 := by
        rw [hc₁'_eq w]
        rcases hv with rfl | rfl
        · have hm : w ∈ ({x, z, y'} : Finset V) := hNy ▸ (mem_neighborFinset G _ _).mpr hvw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h
          · rw [h]; exact hfx
          · exact (hw (by simp [h])).elim
          · rw [h]; exact hfy'
        · have hm : w ∈ ({x, y, z'} : Finset V) := hNz ▸ (mem_neighborFinset G _ _).mpr hvw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h
          · rw [h]; exact hfx
          · exact (hw (by simp [h])).elim
          · rw [h]; exact hfz'
      exact ⟨by omega, by omega⟩)
  have hcx' : c₁' x' = 1 ∨ c₁' x' = 2 := by
    have hm := hcH ⟨x', hx'X₂⟩
    dsimp only at hm
    simp only [Finset.mem_insert, Finset.mem_singleton, true_or, ↓reduceIte] at hm
    rw [hc₁'_eq x', hfout x' hx'X₂]
    exact hm
  rcases hcx' with h1 | h2
  · exact isListSwappable_const_three_of_triangle_jump hreg hxy hxz hyz hxx' hx'y hx'z
      hnx'y hnx'z hc1 hc2 hc₁' hc₂' (h1.trans ((hc₁'_eq y).trans hfy).symm)
      (by rw [hout x' (by simp [hx'y, hx'z]), h1, hin z (by simp), (hc₁'_eq z).trans hfz,
        Equiv.swap_apply_right]) hj
  · exact isListSwappable_const_three_of_triangle_jump hreg hxy hxz hyz hxx' hx'y hx'z
      hnx'y hnx'z hc1 hc2 hc₂' hc₁'
      (by rw [hout x' (by simp [hx'y, hx'z]), h2, hin y (by simp), (hc₁'_eq y).trans hfy,
        Equiv.swap_apply_left]) (h2.trans ((hc₁'_eq z).trans hfz).symm) hj.symm

private lemma false_of_eleven_vertex_one_cut [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hbr : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u v)
    {x y z x' y' z' a₁ b₁ c₁ a₂ b₂ c₂ : V} (hxx' : G.Adj x x')
    (hNx : G.neighborFinset x = {y, z, x'}) (hNy : G.neighborFinset y = {x, z, y'})
    (hNz : G.neighborFinset z = {x, y, z'})
    (hNy' : G.neighborFinset y' = {y, a₁, a₂}) (hNz' : G.neighborFinset z' = {z, b₁, b₂})
    (hNa₁ : G.neighborFinset a₁ = {y', b₁, c₁}) (hNb₁ : G.neighborFinset b₁ = {z', a₁, c₁})
    (hNc₁ : G.neighborFinset c₁ = {a₁, b₁, c₂})
    (hNa₂ : G.neighborFinset a₂ = {y', b₂, c₂}) (hNb₂ : G.neighborFinset b₂ = {z', a₂, c₂})
    (hNc₂ : G.neighborFinset c₂ = {a₂, b₂, c₁})
    (hx'A : x' ∉ ({x, y, z, y', z', a₁, b₁, c₁, a₂, b₂, c₂} : Finset V)) : False := by
  let A : Finset V := {x, y, z, y', z', a₁, b₁, c₁, a₂, b₂, c₂}
  have hstep : ∀ {u v : V}, (G.deleteEdges {s(x, x')}).Adj u v → u ∈ A → v ∈ A := by
    intro u v huv hu
    have hG : G.Adj u v := huv.1
    have hne_e : s(u, v) ≠ s(x, x') := by simpa using (deleteEdges_adj.mp huv).2
    have hm : v ∈ G.neighborFinset u := (mem_neighborFinset G _ _).mpr hG
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with h | h | h | h | h | h | h | h | h | h | h
    · rw [h, hNx] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h2 | h2 | h2
      · exact h2 ▸ by simp [A]
      · exact h2 ▸ by simp [A]
      · exact (hne_e (by rw [h, h2])).elim
    · rw [h, hNy] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h2 | h2 | h2 <;> exact h2 ▸ by simp [A]
    · rw [h, hNz] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h2 | h2 | h2 <;> exact h2 ▸ by simp [A]
    · rw [h, hNy'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h2 | h2 | h2 <;> exact h2 ▸ by simp [A]
    · rw [h, hNz'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h2 | h2 | h2 <;> exact h2 ▸ by simp [A]
    · rw [h, hNa₁] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h2 | h2 | h2 <;> exact h2 ▸ by simp [A]
    · rw [h, hNb₁] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h2 | h2 | h2 <;> exact h2 ▸ by simp [A]
    · rw [h, hNc₁] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h2 | h2 | h2 <;> exact h2 ▸ by simp [A]
    · rw [h, hNa₂] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h2 | h2 | h2 <;> exact h2 ▸ by simp [A]
    · rw [h, hNb₂] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h2 | h2 | h2 <;> exact h2 ▸ by simp [A]
    · rw [h, hNc₂] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h2 | h2 | h2 <;> exact h2 ▸ by simp [A]
  have hwalk : ∀ {a b : V}, (G.deleteEdges {s(x, x')}).Walk a b → a ∈ A → b ∈ A := by
    intro a b p; induction p with
    | nil => exact id
    | cons hadj _ ih => intro ha; exact ih (hstep hadj ha)
  obtain ⟨p⟩ := hbr x x' hxx'
  exact hx'A (hwalk p (by simp [A]))

/-- **Step 5b two-triangle endblock subcase**: resolves the configuration with two disjoint
triangle endblocks `B₁ = {a₁, b₁, c₁}` and `B₂ = {a₂, b₂, c₂}` attached to `y'` and `z'`. -/
theorem isListSwappable_of_triangle_indep_two_triangles [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 3)
    (hbr : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u v)
    (hdiam : ∀ u v a b, u ≠ v → G.Adj a b → G.Adj u a → G.Adj u b →
      G.Adj v a → G.Adj v b → False)
    {x y z x' y' z' a₁ b₁ c₁ a₂ b₂ c₂ : V}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hxx' : G.Adj x x') (hyy' : G.Adj y y') (hzz' : G.Adj z z')
    (hx'y : x' ≠ y) (hx'z : x' ≠ z) (hy'x : y' ≠ x) (hy'z : y' ≠ z)
    (hz'x : z' ≠ x) (hz'y : z' ≠ y)
    (hnx'y' : ¬ G.Adj x' y') (hnx'z' : ¬ G.Adj x' z') (_hny'z' : ¬ G.Adj y' z')
    (hNx : G.neighborFinset x = {y, z, x'}) (hNy : G.neighborFinset y = {x, z, y'})
    (hNz : G.neighborFinset z = {x, y, z'})
    (hNy' : G.neighborFinset y' = {y, a₁, a₂}) (hNz' : G.neighborFinset z' = {z, b₁, b₂})
    (hNa₁ : G.neighborFinset a₁ = {y', b₁, c₁}) (hNb₁ : G.neighborFinset b₁ = {z', a₁, c₁})
    (hNa₂ : G.neighborFinset a₂ = {y', b₂, c₂}) (hNb₂ : G.neighborFinset b₂ = {z', a₂, c₂})
    (hc₁a₁ : G.Adj c₁ a₁) (hc₁b₁ : G.Adj c₁ b₁) (ha₁b₁ : G.Adj a₁ b₁)
    (hc₂a₂ : G.Adj c₂ a₂) (hc₂b₂ : G.Adj c₂ b₂)
    (hX₀_disj : Disjoint ({x, y, z, y', z'} : Finset V) ({a₁, b₁, c₁, a₂, b₂, c₂} : Finset V))
    (hB_disj : Disjoint ({a₁, b₁, c₁} : Finset V) ({a₂, b₂, c₂} : Finset V))
    (hx'_out : x' ∉ ({a₁, b₁, c₁, a₂, b₂, c₂} : Finset V))
    (hc₁_noX₀ : ∀ w ∈ ({x, y, z, y', z'} : Finset V), ¬ G.Adj c₁ w)
    (hc1 : (G.induce ({x', y}ᶜ : Set V)).Connected)
    (hc2 : (G.induce ({x', z}ᶜ : Set V)).Connected) :
    G.IsListSwappable (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := by
  classical
  obtain ⟨hx'y'ne, hx'z'ne, hy'z'ne, hnx'y, hnx'z, hny'x, hny'z, hnz'x, hnz'y⟩ :=
    triangle_ext_props hdiam hxy hxz hyz hxx' hyy' hzz' hx'y hx'z hy'x hy'z hz'x hz'y
  obtain ⟨w₁, hc₁w₁, hw₁a₁, hw₁b₁, hNc₁⟩ :=
    third_neighbor_of_cubic hreg hc₁a₁ hc₁b₁ ha₁b₁.ne
  let X₂ : Finset V := {x, y, z, y', z', a₁, b₁, c₁}
  have hw₁X₂ : w₁ ∉ X₂ := by
    simp only [X₂, Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨fun h ↦ hc₁_noX₀ x (by simp) (h ▸ hc₁w₁),
      fun h ↦ hc₁_noX₀ y (by simp) (h ▸ hc₁w₁),
      fun h ↦ hc₁_noX₀ z (by simp) (h ▸ hc₁w₁),
      fun h ↦ hc₁_noX₀ y' (by simp) (h ▸ hc₁w₁),
      fun h ↦ hc₁_noX₀ z' (by simp) (h ▸ hc₁w₁),
      hw₁a₁, hw₁b₁, hc₁w₁.ne'⟩
  have hx'X₂ : x' ∉ X₂ := by
    simp only [X₂, Finset.mem_insert, Finset.mem_singleton]; push Not
    refine ⟨hxx'.ne', hx'y, hx'z, hx'y'ne, hx'z'ne, ?_, ?_, ?_⟩
    · intro h; exact hx'_out (by simp [h])
    · intro h; exact hx'_out (by simp [h])
    · intro h; exact hx'_out (by simp [h])
  have ha₂X₂ : a₂ ∉ X₂ := by
    intro h; simp only [X₂, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h | h | h | h
    · exact Finset.disjoint_left.mp hX₀_disj (by simp : x ∈ _) (h ▸ by simp)
    · exact Finset.disjoint_left.mp hX₀_disj (by simp : y ∈ _) (h ▸ by simp)
    · exact Finset.disjoint_left.mp hX₀_disj (by simp : z ∈ _) (h ▸ by simp)
    · exact Finset.disjoint_left.mp hX₀_disj (by simp : y' ∈ _) (h ▸ by simp)
    · exact Finset.disjoint_left.mp hX₀_disj (by simp : z' ∈ _) (h ▸ by simp)
    · exact Finset.disjoint_left.mp hB_disj (by simp : a₁ ∈ _) (h ▸ by simp)
    · exact Finset.disjoint_left.mp hB_disj (by simp : b₁ ∈ _) (h ▸ by simp)
    · exact Finset.disjoint_left.mp hB_disj (by simp : c₁ ∈ _) (h ▸ by simp)
  have hb₂X₂ : b₂ ∉ X₂ := by
    intro h; simp only [X₂, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h | h | h | h
    · exact Finset.disjoint_left.mp hX₀_disj (by simp : x ∈ _) (h ▸ by simp)
    · exact Finset.disjoint_left.mp hX₀_disj (by simp : y ∈ _) (h ▸ by simp)
    · exact Finset.disjoint_left.mp hX₀_disj (by simp : z ∈ _) (h ▸ by simp)
    · exact Finset.disjoint_left.mp hX₀_disj (by simp : y' ∈ _) (h ▸ by simp)
    · exact Finset.disjoint_left.mp hX₀_disj (by simp : z' ∈ _) (h ▸ by simp)
    · exact Finset.disjoint_left.mp hB_disj (by simp : a₁ ∈ _) (h ▸ by simp)
    · exact Finset.disjoint_left.mp hB_disj (by simp : b₁ ∈ _) (h ▸ by simp)
    · exact Finset.disjoint_left.mp hB_disj (by simp : c₁ ∈ _) (h ▸ by simp)
  have ha₁y' : G.Adj y' a₁ := (mem_neighborFinset G _ _).mp (hNy' ▸ by simp)
  have ha₂y' : G.Adj y' a₂ := (mem_neighborFinset G _ _).mp (hNy' ▸ by simp)
  have hb₁z' : G.Adj z' b₁ := (mem_neighborFinset G _ _).mp (hNz' ▸ by simp)
  have hb₂z' : G.Adj z' b₂ := (mem_neighborFinset G _ _).mp (hNz' ▸ by simp)
  let H₂ := G.induce ((X₂ : Set V)ᶜ : Set V)
  let L₂ : ((X₂ : Set V)ᶜ : Set V) → Finset ℕ := fun u ↦
    if u.1 ∈ ({x', a₂, b₂, w₁} : Finset V) then {1, 2} else {0, 1, 2}
  by_cases hcol : H₂.HasListColoring L₂
  · have hdisj_X₀ : ∀ u ∈ ({x, y, z, y', z'} : Finset V), ∀ w ∈ ({a₁, b₁, c₁} : Finset V), u ≠ w :=
      fun u hu w hw heq ↦ Finset.disjoint_left.mp hX₀_disj hu (heq ▸ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> simp)
    exact isListSwappable_two_triangles_of_hasListColoring hreg hxy hxz hyz hxx' hx'y hx'z
      hy'x hy'z hz'x hz'y hyy' hzz' hy'z'ne hnx'y hnx'z hNx hNy hNz hNy' hNz' hNa₁ hNb₁ hNc₁
      hc₁a₁ hc₁b₁ ha₁b₁ hdisj_X₀ hx'X₂ ha₂X₂ hb₂X₂ hw₁X₂ hc1 hc2 hcol
  · -- Uncolorable component M of H₂
    have hsup : ∀ u : ((X₂ : Set V)ᶜ : Set V), H₂.degree u ≤ (L₂ u).card := fun u ↦ by
      dsimp only [L₂]
      by_cases hm : u.1 ∈ ({x', a₂, b₂, w₁} : Finset V)
      · simp only [hm, ↓reduceIte]
        have h2 : H₂.degree u ≤ 2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact degree_induce_compl_le_two hreg (Y := X₂) u (by simp [X₂]) (h ▸ hxx'.symm)
          · exact degree_induce_compl_le_two hreg (Y := X₂) u (by simp [X₂]) (h ▸ ha₂y'.symm)
          · exact degree_induce_compl_le_two hreg (Y := X₂) u (by simp [X₂]) (h ▸ hb₂z'.symm)
          · exact degree_induce_compl_le_two hreg (Y := X₂) u (by simp [X₂]) (h ▸ hc₁w₁.symm)
        exact h2.trans (by decide)
      · simp only [hm, ↓reduceIte]
        exact (degree_induce_compl_le_three hreg (Y := X₂) u).trans (by decide)
    obtain ⟨v₀, hv₀⟩ :=
      exists_uncolorable_gallai_component (H := H₂) (L := L₂)
        (fun u ↦ degree_induce_compl_le_three hreg u) hsup
        (fun u ↦ by dsimp only [L₂]; split_ifs <;> decide)
        (exists_reachable_degree_lt_three_induce_compl hconn hreg ⟨x, by simp [X₂]⟩) hcol
    obtain ⟨hHM_gt, hcard_eq, _, hHM_ge, hHM_le, hex2⟩ := hv₀
    let M : Set ((X₂ : Set V)ᶜ : Set V) := {u | H₂.Reachable v₀ u}
    let HM := H₂.induce M
    let QM : Finset M := Finset.univ.filter fun u : M ↦ HM.degree u = 2
    have hQM_sub : QM.image (fun u : M ↦ u.1.1) ⊆ {x', a₂, b₂, w₁} := by
      intro w hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      have hd := (Finset.mem_filter.mp hu).2
      have hL := (hcard_eq u).trans hd
      dsimp only [L₂] at hL
      by_contra hnot; simp only [hnot, ↓reduceIte] at hL
      exact absurd hL (by decide)
    have hval_inj : Function.Injective (fun u : M ↦ u.1.1) :=
      fun _ _ h ↦ Subtype.ext (Subtype.ext h)
    have hQM_le : QM.card ≤ 4 := by
      have h1 := Finset.card_le_card hQM_sub
      rw [Finset.card_image_of_injective _ hval_inj] at h1
      have h2 : ({x', a₂, b₂, w₁} : Finset V).card ≤ 4 := by
        exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)
      omega
    rcases gallaiTree_deg2_dichotomy hHM_gt hHM_ge hHM_le hex2 with
      ⟨_, hreg2, hodd, hge3⟩ |
      ⟨D₁, D₂, d₁, d₂, hdisjD, _, _, hd₁, hd₂, hregD₁, hregD₂, hodd1, hge1, hodd2, hge2,
        hdegD₁, hdegD₂⟩
    · -- No cut vertices: |M| = 3 (triangle)
      have hQM_univ : QM = Finset.univ := by
        ext u; simp only [QM, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact hreg2 u
      have hM_card : Fintype.card M = 3 := by
        have hle4 : Fintype.card M ≤ 4 := by simpa [hQM_univ] using hQM_le
        dsimp only [M] at hle4 ⊢
        rcases hodd with ⟨k, hk⟩; omega
      by_cases hx'M : ∃ u : M, u.1.1 = x'
      · obtain ⟨u, hu⟩ := hx'M
        obtain ⟨p, q, _, _, hpu, hqu, hpq, _⟩ :=
          exists_two_other_of_card_three (B := Finset.univ) (by simpa using hM_card)
            (Finset.mem_univ u)
        have hup : G.Adj x' p.1.1 := hu ▸ adj_of_two_regular_card_three hreg2 hM_card hpu.symm
        have huq : G.Adj x' q.1.1 := hu ▸ adj_of_two_regular_card_three hreg2 hM_card hqu.symm
        have hpq_adj : G.Adj p.1.1 q.1.1 := adj_of_two_regular_card_three hreg2 hM_card hpq
        exact isListSwappable_const_three_of_triangle_indep_x'_in_triangle hconn hreg hdiam
          hxy hxz hyz hxx' hyy' hzz' hx'y hx'z hy'x hy'z hz'x hz'y hnx'y' hnx'z'
          hup huq hpq_adj hc1 hc2
      · -- M = {a₂, b₂, w₁}, forcing w₁ = c₂ and a 1-edge cut {s(x, x')}!
        push Not at hx'M
        have hsub3 : (Finset.univ : Finset M).image (fun u : M ↦ u.1.1) ⊆ {a₂, b₂, w₁} := by
          intro w hw; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw
          have hm : u.1.1 ∈ ({x', a₂, b₂, w₁} : Finset V) :=
            hQM_sub (Finset.mem_image.mpr ⟨u, hQM_univ ▸ Finset.mem_univ u, rfl⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with h | h | h | h
          · exact (hx'M u h).elim
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        have heq3 : (Finset.univ : Finset M).image (fun u : M ↦ u.1.1) = {a₂, b₂, w₁} :=
          Finset.eq_of_subset_of_card_le hsub3 (by
            rw [Finset.card_image_of_injective _ hval_inj, Finset.card_univ, hM_card]
            exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
              ((Finset.card_insert_le _ _).trans (by simp)) 1))
        have ha₂_in : a₂ ∈ (Finset.univ : Finset M).image (fun u : M ↦ u.1.1) :=
          heq3 ▸ by simp
        have hb₂_in : b₂ ∈ (Finset.univ : Finset M).image (fun u : M ↦ u.1.1) :=
          heq3 ▸ by simp
        have hw₁_in : w₁ ∈ (Finset.univ : Finset M).image (fun u : M ↦ u.1.1) :=
          heq3 ▸ by simp
        obtain ⟨ua, _, hua⟩ := Finset.mem_image.mp ha₂_in
        obtain ⟨ub, _, hub⟩ := Finset.mem_image.mp hb₂_in
        obtain ⟨uw, _, huw⟩ := Finset.mem_image.mp hw₁_in
        have ha₂b₂_ne : a₂ ≠ b₂ := ((mem_neighborFinset G _ _).mp (hNa₂ ▸ by simp)).ne
        have hcard3 : ({a₂, b₂, w₁} : Finset V).card = 3 := by
          rw [← heq3, Finset.card_image_of_injective _ hval_inj, Finset.card_univ, hM_card]
        have ha₂w₁_ne : a₂ ≠ w₁ := fun h ↦ by
          rw [h, Finset.insert_eq_of_mem (by simp : w₁ ∈ ({b₂, w₁} : Finset V))] at hcard3
          have hle2 : ({b₂, w₁} : Finset V).card ≤ 2 := Finset.card_le_two
          omega
        have hb₂w₁_ne : b₂ ≠ w₁ := fun h ↦ by
          rw [h, Finset.insert_eq_of_mem (by simp : w₁ ∈ ({w₁} : Finset V))] at hcard3
          have hle2 : ({a₂, w₁} : Finset V).card ≤ 2 := Finset.card_le_two
          omega
        have ha₂w₁_adj : G.Adj a₂ w₁ := by
          have hne : ua ≠ uw := fun h ↦
            ha₂w₁_ne (hua.symm.trans ((congrArg (fun t : M ↦ t.1.1) h).trans huw))
          exact hua ▸ huw ▸ adj_of_two_regular_card_three hreg2 hM_card hne
        have hw₁_eq_c₂ : w₁ = c₂ := by
          have hm : w₁ ∈ ({y', b₂, c₂} : Finset V) :=
            hNa₂ ▸ (mem_neighborFinset G _ _).mpr ha₂w₁_adj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h
          · exact (hw₁X₂ (h ▸ by simp [X₂])).elim
          · exact (hb₂w₁_ne h.symm).elim
          · exact h
        have hNc₂ : G.neighborFinset c₂ = {a₂, b₂, c₁} := by
          have hc₁c₂ : G.Adj c₂ c₁ := (hw₁_eq_c₂ ▸ hc₁w₁).symm
          have ha₂b₂ : a₂ ≠ b₂ := ha₂b₂_ne
          obtain ⟨w, hcw, hwa, hwb, hN⟩ := third_neighbor_of_cubic hreg hc₂a₂ hc₂b₂ ha₂b₂
          have hm : c₁ ∈ ({a₂, b₂, w} : Finset V) := hN ▸ (mem_neighborFinset G _ _).mpr hc₁c₂
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | rfl
          · exact (Finset.disjoint_left.mp hB_disj (by simp : c₁ ∈ _) (h ▸ by simp)).elim
          · exact (Finset.disjoint_left.mp hB_disj (by simp : c₁ ∈ _) (h ▸ by simp)).elim
          · exact hN
        have hx'A : x' ∉ ({x, y, z, y', z', a₁, b₁, c₁, a₂, b₂, c₂} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
          refine ⟨hxx'.ne', hx'y, hx'z, hx'y'ne, hx'z'ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
          all_goals intro h; exact hx'_out (by simp [h])
        exact (false_of_eleven_vertex_one_cut hbr hxx' hNx hNy hNz hNy' hNz'
          hNa₁ hNb₁ (hw₁_eq_c₂ ▸ hNc₁) hNa₂ hNb₂ hNc₂ hx'A).elim
    · -- Cut vertices in M: |D₁| = |D₂| = 3 and x' ∈ D₁ ∪ D₂!
      let QD₁ := D₁.erase d₁
      let QD₂ := D₂.erase d₂
      have hQD₁_sub : QD₁ ⊆ QM := fun u hu ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hdegD₁ u (Finset.mem_of_mem_erase hu) (Finset.mem_erase.mp hu).1).2⟩
      have hQD₂_sub : QD₂ ⊆ QM := fun u hu ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hdegD₂ u (Finset.mem_of_mem_erase hu) (Finset.mem_erase.mp hu).1).2⟩
      have hQD_disj : Disjoint QD₁ QD₂ :=
        hdisjD.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      have hQD₁_card : QD₁.card = D₁.card - 1 := Finset.card_erase_of_mem hd₁
      have hQD₂_card : QD₂.card = D₂.card - 1 := Finset.card_erase_of_mem hd₂
      have hU_le : (QD₁ ∪ QD₂).card ≤ 4 :=
        (Finset.card_le_card (Finset.union_subset hQD₁_sub hQD₂_sub)).trans hQM_le
      rw [Finset.card_union_of_disjoint hQD_disj] at hU_le
      have hD₁_3 : D₁.card = 3 := by rcases hodd1 with ⟨k1, hk1⟩; rcases hodd2 with ⟨k2, hk2⟩; omega
      have hD₂_3 : D₂.card = 3 := by rcases hodd1 with ⟨k1, hk1⟩; rcases hodd2 with ⟨k2, hk2⟩; omega
      have hU_eq : (QD₁ ∪ QD₂).image (fun u : M ↦ u.1.1) = {x', a₂, b₂, w₁} :=
        Finset.eq_of_subset_of_card_le
          ((Finset.image_subset_image (Finset.union_subset hQD₁_sub hQD₂_sub)).trans hQM_sub)
          (by
            rw [Finset.card_image_of_injective _ hval_inj,
              Finset.card_union_of_disjoint hQD_disj, hQD₁_card, hQD₂_card, hD₁_3, hD₂_3]
            exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
              ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1))
      have hx'_in : x' ∈ (QD₁ ∪ QD₂).image (fun u : M ↦ u.1.1) := hU_eq ▸ by simp
      obtain ⟨ux, hux_mem, hux_val⟩ := Finset.mem_image.mp hx'_in
      rcases Finset.mem_union.mp hux_mem with h1 | h2
      · have huxD₁ : ux ∈ D₁ := Finset.mem_of_mem_erase h1
        obtain ⟨p, q, hpD, hqD, hpu, hqu, hpq, _⟩ := exists_two_other_of_card_three hD₁_3 huxD₁
        have hcardD₁ : Fintype.card (D₁ : Set M) = 3 := by simpa using hD₁_3
        have hup : G.Adj x' p.1.1 := hux_val ▸ adj_of_two_regular_card_three hregD₁ hcardD₁
          (u := ⟨ux, huxD₁⟩) (v := ⟨p, hpD⟩) (fun h ↦ hpu (congrArg Subtype.val h).symm)
        have huq : G.Adj x' q.1.1 := hux_val ▸ adj_of_two_regular_card_three hregD₁ hcardD₁
          (u := ⟨ux, huxD₁⟩) (v := ⟨q, hqD⟩) (fun h ↦ hqu (congrArg Subtype.val h).symm)
        have hpq_adj : G.Adj p.1.1 q.1.1 := adj_of_two_regular_card_three hregD₁ hcardD₁
          (u := ⟨p, hpD⟩) (v := ⟨q, hqD⟩) (fun h ↦ hpq (congrArg Subtype.val h))
        exact isListSwappable_const_three_of_triangle_indep_x'_in_triangle hconn hreg hdiam
          hxy hxz hyz hxx' hyy' hzz' hx'y hx'z hy'x hy'z hz'x hz'y hnx'y' hnx'z'
          hup huq hpq_adj hc1 hc2
      · have huxD₂ : ux ∈ D₂ := Finset.mem_of_mem_erase h2
        obtain ⟨p, q, hpD, hqD, hpu, hqu, hpq, _⟩ := exists_two_other_of_card_three hD₂_3 huxD₂
        have hcardD₂ : Fintype.card (D₂ : Set M) = 3 := by simpa using hD₂_3
        have hup : G.Adj x' p.1.1 := hux_val ▸ adj_of_two_regular_card_three hregD₂ hcardD₂
          (u := ⟨ux, huxD₂⟩) (v := ⟨p, hpD⟩) (fun h ↦ hpu (congrArg Subtype.val h).symm)
        have huq : G.Adj x' q.1.1 := hux_val ▸ adj_of_two_regular_card_three hregD₂ hcardD₂
          (u := ⟨ux, huxD₂⟩) (v := ⟨q, hqD⟩) (fun h ↦ hqu (congrArg Subtype.val h).symm)
        have hpq_adj : G.Adj p.1.1 q.1.1 := adj_of_two_regular_card_three hregD₂ hcardD₂
          (u := ⟨p, hpD⟩) (v := ⟨q, hqD⟩) (fun h ↦ hpq (congrArg Subtype.val h))
        exact isListSwappable_const_three_of_triangle_indep_x'_in_triangle hconn hreg hdiam
          hxy hxz hyz hxx' hyy' hzz' hx'y hx'z hy'x hy'z hz'x hz'y hnx'y' hnx'z'
          hup huq hpq_adj hc1 hc2

end PaperLib.SimpleGraph.Kempe
