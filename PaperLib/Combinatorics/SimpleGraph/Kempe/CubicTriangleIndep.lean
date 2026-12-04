module

public import PaperLib.Combinatorics.SimpleGraph.Kempe.CubicTriangleObstructions

/-!
# Triangle-in-Side Swappability: Independent External Neighbors and Master Dispatch

Proves Step 5b (independent external neighbors `x', y', z'` of a triangle `{x, y, z}`) and the
master triangle-in-side theorem `PaperLib.SimpleGraph.Kempe.isListSwappable_const_three_of_triangle`
for the Feghali–Johnson–Paulusma (2017) cubic Kempe-equivalence theorem.

## Main declarations

- `PaperLib.SimpleGraph.Kempe.isListSwappable_const_three_of_triangle_indep`
- `PaperLib.SimpleGraph.Kempe.isListSwappable_const_three_of_triangle`

## References

- C. Feghali, M. Johnson, and D. Paulusma, "Kempe equivalence of colourings of cubic graphs",
  *European J. Combin.* **59** (2017), 1–10.
-/

public section

open scoped Finset
open SimpleGraph

namespace PaperLib.SimpleGraph.Kempe

variable {V : Type*}

/-! ### 4. Step 5b Main Theorem (`{x', y', z'}` Independent) -/

/-- **Triangle-in-side Step 5b**: if `{x, y, z}` is a triangle with pairwise non-adjacent external
neighbors `x', y', z'` and both `G - {x', y}` and `G - {x', z}` are connected, then `G` is
`{0, 1, 2}`-list swappable. -/
theorem isListSwappable_const_three_of_triangle_indep [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 3)
    (hbr : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u v)
    (hdiam : ∀ u v a b, u ≠ v → G.Adj a b → G.Adj u a → G.Adj u b →
      G.Adj v a → G.Adj v b → False)
    {x y z x' y' z' : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hxx' : G.Adj x x') (hyy' : G.Adj y y') (hzz' : G.Adj z z')
    (hx'y : x' ≠ y) (hx'z : x' ≠ z) (hy'x : y' ≠ x) (hy'z : y' ≠ z)
    (hz'x : z' ≠ x) (hz'y : z' ≠ y)
    (hnx'y' : ¬ G.Adj x' y') (hnx'z' : ¬ G.Adj x' z') (hny'z' : ¬ G.Adj y' z')
    (hc1 : (G.induce ({x', y}ᶜ : Set V)).Connected)
    (hc2 : (G.induce ({x', z}ᶜ : Set V)).Connected) :
    G.IsListSwappable (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := by
  classical
  obtain ⟨hx'y'ne, hx'z'ne, hy'z'ne, hnx'y, hnx'z, hny'x, hny'z, hnz'x, hnz'y⟩ :=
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
  let X₀ : Finset V := {x, y, z, y', z'}
  have hx'X₀ : x' ∉ X₀ := by simp [X₀, hxx'.ne', hx'y, hx'z, hx'y'ne, hx'z'ne]
  let H₀ := G.induce ((X₀ : Set V)ᶜ : Set V)
  let L₀ : ((X₀ : Set V)ᶜ : Set V) → Finset ℕ := fun u ↦
    if u.1 = x' ∨ G.Adj u.1 y' ∨ G.Adj u.1 z' then {1, 2} else {0, 1, 2}
  by_cases hcol : H₀.HasListColoring L₀
  · obtain ⟨cH, hcH⟩ := hcol
    let f : V → ℕ := fun v ↦
      if hv : v ∈ X₀ then
        if v = x then 0 else if v = y then 1 else if v = z then 2 else 0
      else cH ⟨v, hv⟩
    have hfx : f x = 0 := by simp [f, X₀]
    have hfy : f y = 1 := by simp [f, X₀, hxy.ne']
    have hfz : f z = 2 := by simp [f, X₀, hxz.ne', hyz.ne']
    have hfy' : f y' = 0 := by simp [f, X₀, hy'x, hyy'.ne', hy'z]
    have hfz' : f z' = 0 := by simp [f, X₀, hz'x, hz'y, hzz'.ne']
    have hfout : ∀ (v : V) (hv : v ∉ X₀), f v = cH ⟨v, hv⟩ := fun v hv ↦ by
      dsimp only [f]; simp only [hv, ↓reduceDIte]
    have hne0 : ∀ (t : V) (ht : t ∉ X₀), (t = x' ∨ G.Adj t y' ∨ G.Adj t z') → cH ⟨t, ht⟩ ≠ 0 :=
      fun t ht hcond ↦ by
        have hm := hcH ⟨t, ht⟩; dsimp only [L₀] at hm; simp only [hcond, ↓reduceIte] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
    have hval_from_X₀ : ∀ (s t : V), s ∈ X₀ → G.Adj s t → f s ≠ f t := fun s t hs hst ↦ by
      simp only [X₀, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · have hm : t ∈ ({y, z, x'} : Finset V) := hNx ▸ (mem_neighborFinset G _ _).mpr hst
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · rw [h, hfx, hfy]; decide
        · rw [h, hfx, hfz]; decide
        · rw [h, hfx, hfout x' hx'X₀]; exact (hne0 x' hx'X₀ (Or.inl rfl)).symm
      · have hm : t ∈ ({x, z, y'} : Finset V) := hNy ▸ (mem_neighborFinset G _ _).mpr hst
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · rw [hfy, hfx]; decide
        · rw [hfy, hfz]; decide
        · rw [hfy, hfy']; decide
      · have hm : t ∈ ({x, y, z'} : Finset V) := hNz ▸ (mem_neighborFinset G _ _).mpr hst
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · rw [hfz, hfx]; decide
        · rw [hfz, hfy]; decide
        · rw [hfz, hfz']; decide
      · by_cases ht : t ∈ X₀
        · simp only [X₀, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl
          · exact (hny'x hst).elim
          · rw [hfy', hfy]; decide
          · exact (hny'z hst).elim
          · exact (hst.ne rfl).elim
          · exact (hny'z' hst).elim
        · rw [hfy', hfout t ht]; exact (hne0 t ht (Or.inr (Or.inl hst.symm))).symm
      · by_cases ht : t ∈ X₀
        · simp only [X₀, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl
          · exact (hnz'x hst).elim
          · exact (hnz'y hst).elim
          · rw [hfz', hfz]; decide
          · exact (hny'z' hst.symm).elim
          · exact (hst.ne rfl).elim
        · rw [hfz', hfout t ht]; exact (hne0 t ht (Or.inr (Or.inr hst.symm))).symm
    have hval : ∀ {u v : V}, G.Adj u v → f u ≠ f v := fun {u v} huv ↦ by
      by_cases hu : u ∈ X₀
      · exact hval_from_X₀ u v hu huv
      · by_cases hv : v ∈ X₀
        · exact (hval_from_X₀ v u hv huv.symm).symm
        · rw [hfout u hu, hfout v hv]
          exact cH.valid (show H₀.Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
    let c₁ : G.Coloring ℕ := Coloring.mk f hval
    have hc₁ : c₁.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := fun v ↦ by
      change f v ∈ ({0, 1, 2} : Finset ℕ)
      by_cases hv : v ∈ X₀
      · simp only [X₀, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with h | h | h | h | h
        · rw [h, hfx]; decide
        · rw [h, hfy]; decide
        · rw [h, hfz]; decide
        · rw [h, hfy']; decide
        · rw [h, hfz']; decide
      · rw [hfout v hv]; have hm := hcH ⟨v, hv⟩; dsimp only [L₀] at hm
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
    obtain ⟨c₂, hc₂, hj, hin, hout⟩ := listKempeEquiv_of_swap_closed_set hc₁
      (by decide : (1 : ℕ) ∈ ({0, 1, 2} : Finset ℕ))
      (by decide : (2 : ℕ) ∈ ({0, 1, 2} : Finset ℕ))
      (S := {y, z}) (u₀ := y) (by simp) hS_conn
      (fun v hv ↦ by rcases hv with rfl | rfl; exacts [Or.inl hfy, Or.inr hfz])
      (fun v hv w hvw hw ↦ by
        have hc0 : c₁ w = 0 := by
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
    have hcx' : c₁ x' = 1 ∨ c₁ x' = 2 := by
      have hm := hcH ⟨x', hx'X₀⟩; dsimp only [L₀] at hm
      simp only [true_or, ↓reduceIte] at hm
      change f x' = 1 ∨ f x' = 2; rw [hfout x' hx'X₀]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
    rcases hcx' with h1 | h2
    · exact isListSwappable_const_three_of_triangle_jump hreg hxy hxz hyz hxx' hx'y hx'z
        hnx'y hnx'z hc1 hc2 hc₁ hc₂ (h1.trans hfy.symm)
        (by rw [hout x' (by simp [hx'y, hx'z]), h1, hin z (by simp), show c₁ z = 2 from hfz,
          Equiv.swap_apply_right]) hj
    · exact isListSwappable_const_three_of_triangle_jump hreg hxy hxz hyz hxx' hx'y hx'z
        hnx'y hnx'z hc1 hc2 hc₂ hc₁
        (by rw [hout x' (by simp [hx'y, hx'z]), h2, hin y (by simp), show c₁ y = 1 from hfy,
          Equiv.swap_apply_left]) (h2.trans hfz.symm) hj.symm
  · -- Uncolorable component K of H₀
    have hsup : ∀ u : ((X₀ : Set V)ᶜ : Set V), H₀.degree u ≤ (L₀ u).card := fun u ↦ by
      dsimp only [L₀]
      by_cases hm : u.1 = x' ∨ G.Adj u.1 y' ∨ G.Adj u.1 z'
      · simp only [hm, ↓reduceIte]
        have h2 : H₀.degree u ≤ 2 := by
          rcases hm with h | h | h
          · exact degree_induce_compl_le_two hreg (Y := X₀) u (by simp [X₀]) (h ▸ hxx'.symm)
          · exact degree_induce_compl_le_two hreg (Y := X₀) u (by simp [X₀]) h
          · exact degree_induce_compl_le_two hreg (Y := X₀) u (by simp [X₀]) h
        exact h2.trans (by decide)
      · simp only [hm, ↓reduceIte]
        exact (degree_induce_compl_le_three hreg (Y := X₀) u).trans (by decide)
    obtain ⟨v₀, hv₀⟩ :=
      exists_uncolorable_gallai_component (H := H₀) (L := L₀)
        (fun u ↦ degree_induce_compl_le_three hreg u) hsup
        (fun u ↦ by dsimp only [L₀]; split_ifs <;> decide)
        (exists_reachable_degree_lt_three_induce_compl hconn hreg ⟨x, by simp [X₀]⟩) hcol
    obtain ⟨hHC_gt, hcard_eq, hdeg_eq, hHC_ge, hHC_le, hex2⟩ := hv₀
    let K : Set ((X₀ : Set V)ᶜ : Set V) := {u | H₀.Reachable v₀ u}
    let HC := H₀.induce K
    have hHC_conn : HC.Connected := (isGallaiTree_iff.mp hHC_gt).1
    -- Every u ∈ K has ≤ 1 neighbor in X₀, so adj y' and adj z' are mutually exclusive on K
    have hno_two_X₀ : ∀ u : K, ∀ p ∈ X₀, ∀ q ∈ X₀, p ≠ q → G.Adj u.1.1 p → ¬ G.Adj u.1.1 q :=
      fun u p hp q hq hpq hup huq ↦ by
        have hsub : (H₀.neighborFinset u.1).image Subtype.val ⊆
            ((G.neighborFinset u.1.1).erase p).erase q := by
          intro w hw; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
          exact Finset.mem_erase.mpr ⟨fun h ↦ t.2 (h ▸ hq),
            Finset.mem_erase.mpr ⟨fun h ↦ t.2 (h ▸ hp),
              (mem_neighborFinset G _ _).mpr ((mem_neighborFinset H₀ _ _).mp ht)⟩⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm,
            (mem_neighborFinset G _ _).mpr huq⟩),
          Finset.card_erase_of_mem ((mem_neighborFinset G _ _).mpr hup),
          card_neighborFinset_eq_degree, hreg u.1.1] at hle
        have h2 := hHC_ge u; rw [hdeg_eq u] at h2; omega
    let Ny' : Finset V := (G.neighborFinset y').erase y
    let Nz' : Finset V := (G.neighborFinset z').erase z
    have hNy'_card : Ny'.card = 2 := by
      rw [Finset.card_erase_of_mem ((mem_neighborFinset G _ _).mpr hyy'.symm),
        card_neighborFinset_eq_degree, hreg y']
    have hNz'_card : Nz'.card = 2 := by
      rw [Finset.card_erase_of_mem ((mem_neighborFinset G _ _).mpr hzz'.symm),
        card_neighborFinset_eq_degree, hreg z']
    let SQ : Finset V := insert x' (Ny' ∪ Nz')
    have hSQ_le : SQ.card ≤ 5 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (by omega)) 1)
    let Q : Finset K := Finset.univ.filter fun u : K ↦ HC.degree u = 2
    have hQ_sub : Q.image (fun u : K ↦ u.1.1) ⊆ SQ := by
      intro w hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      have hL := (hcard_eq u).trans (Finset.mem_filter.mp hu).2
      dsimp only [L₀] at hL
      have hcond : u.1.1 = x' ∨ G.Adj u.1.1 y' ∨ G.Adj u.1.1 z' := by
        by_contra hnot; simp only [hnot, ↓reduceIte] at hL; exact absurd hL (by decide)
      rcases hcond with h | h | h
      · exact h ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨fun heq ↦ u.1.2 (heq ▸ by simp [X₀]),
            (mem_neighborFinset G _ _).mpr h.symm⟩))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_erase.mpr ⟨fun heq ↦ u.1.2 (heq ▸ by simp [X₀]),
            (mem_neighborFinset G _ _).mpr h.symm⟩))
    have hval_inj : Function.Injective (fun u : K ↦ u.1.1) :=
      fun _ _ h ↦ Subtype.ext (Subtype.ext h)
    have hQ_le : Q.card ≤ 5 := by
      have h := (Finset.card_le_card hQ_sub).trans hSQ_le
      rwa [Finset.card_image_of_injective _ hval_inj] at h
    rcases gallaiTree_deg2_dichotomy hHC_gt hHC_ge hHC_le hex2 with
      ⟨_, hreg2, hodd, hge3⟩ |
      ⟨B₁, B₂, c₁, c₂, hdisjB, _, _, hc₁B, hc₂B, hregB₁, hregB₂, hodd1, hge1, hodd2, hge2,
        hdegB₁, hdegB₂⟩
    · -- Branch A: No cut vertices: 2-regular odd cycle of order 3 or 5
      have hQ_univ : Q = Finset.univ := by
        ext u; simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hreg2 u
      have hK_le5 : Fintype.card K ≤ 5 := by simpa [hQ_univ] using hQ_le
      have h3or5 : Fintype.card K = 3 ∨ Fintype.card K = 5 := by
        dsimp only [K] at hK_le5 ⊢; rcases hodd with ⟨k, hk⟩; omega
      rcases h3or5 with hK3 | hK5
      · -- |K| = 3: triangle, must contain x' (else diamond at y' or z')
        by_cases hx'K : ∃ u : K, u.1.1 = x'
        · obtain ⟨u, hu⟩ := hx'K
          obtain ⟨p, q, _, _, hpu, hqu, hpq, _⟩ :=
            exists_two_other_of_card_three (B := Finset.univ) (by simpa using hK3)
              (Finset.mem_univ u)
          exact isListSwappable_const_three_of_triangle_indep_x'_in_triangle hconn hreg hdiam
            hxy hxz hyz hxx' hyy' hzz' hx'y hx'z hy'x hy'z hz'x hz'y hnx'y' hnx'z'
            (hu ▸ adj_of_two_regular_card_three hreg2 hK3 hpu.symm)
            (hu ▸ adj_of_two_regular_card_three hreg2 hK3 hqu.symm)
            (adj_of_two_regular_card_three hreg2 hK3 hpq) hc1 hc2
        · push Not at hx'K
          have hcondK : ∀ u : K, G.Adj u.1.1 y' ∨ G.Adj u.1.1 z' := fun u ↦ by
            have hL := (hcard_eq u).trans (hreg2 u)
            dsimp only [L₀] at hL
            have hc : u.1.1 = x' ∨ G.Adj u.1.1 y' ∨ G.Adj u.1.1 z' := by
              by_contra hnot; simp only [hnot, ↓reduceIte] at hL; exact absurd hL (by decide)
            exact hc.resolve_left (hx'K u)
          obtain ⟨u, v, w, huv, huw, hvw, _⟩ :
              ∃ u v w : K, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ (Finset.univ : Finset K) = {u, v, w} := by
            have hne : (Finset.univ : Finset K).Nonempty :=
              Finset.card_pos.mp (by rw [Finset.card_univ, hK3]; omega)
            obtain ⟨u, hu⟩ := hne
            obtain ⟨v, w, _, _, hvu, hwu, hvw, heq⟩ :=
              exists_two_other_of_card_three (by simpa using hK3) hu
            exact ⟨u, v, w, hvu.symm, hwu.symm, hvw, heq⟩
          have hadj_all : ∀ a b : K, a ≠ b → G.Adj a.1.1 b.1.1 :=
            fun _ _ hab ↦ adj_of_two_regular_card_three hreg2 hK3 hab
          rcases hcondK u with huy | huz <;> rcases hcondK v with hvy | hvz <;>
            rcases hcondK w with hwy | hwz
          all_goals first
            | exact (hdiam y' w.1.1 u.1.1 v.1.1 (fun h ↦ w.1.2 (h ▸ by simp [X₀]))
                (hadj_all u v huv) huy.symm hvy.symm (hadj_all w u huw.symm)
                (hadj_all w v hvw.symm)).elim
            | exact (hdiam y' v.1.1 u.1.1 w.1.1 (fun h ↦ v.1.2 (h ▸ by simp [X₀]))
                (hadj_all u w huw) huy.symm hwy.symm (hadj_all v u huv.symm)
                (hadj_all v w hvw)).elim
            | exact (hdiam y' u.1.1 v.1.1 w.1.1 (fun h ↦ u.1.2 (h ▸ by simp [X₀]))
                (hadj_all v w hvw) hvy.symm hwy.symm (hadj_all u v huv)
                (hadj_all u w huw)).elim
            | exact (hdiam z' w.1.1 u.1.1 v.1.1 (fun h ↦ w.1.2 (h ▸ by simp [X₀]))
                (hadj_all u v huv) huz.symm hvz.symm (hadj_all w u huw.symm)
                (hadj_all w v hvw.symm)).elim
            | exact (hdiam z' v.1.1 u.1.1 w.1.1 (fun h ↦ v.1.2 (h ▸ by simp [X₀]))
                (hadj_all u w huw) huz.symm hwz.symm (hadj_all v u huv.symm)
                (hadj_all v w hvw)).elim
            | exact (hdiam z' u.1.1 v.1.1 w.1.1 (fun h ↦ u.1.2 (h ▸ by simp [X₀]))
                (hadj_all v w hvw) hvz.symm hwz.symm (hadj_all u v huv)
                (hadj_all u w huw)).elim
      · -- |K| = 5: 5-cycle or triangle on x'!
        have himg_eq : (Finset.univ : Finset K).image (fun u : K ↦ u.1.1) = SQ :=
          Finset.eq_of_subset_of_card_le (hQ_univ ▸ hQ_sub) (by
            rw [Finset.card_image_of_injective _ hval_inj, Finset.card_univ, hK5]; exact hSQ_le)
        have hSQ_card : SQ.card = 5 := by
          rw [← himg_eq, Finset.card_image_of_injective _ hval_inj, Finset.card_univ, hK5]
        have hx'_in : x' ∈ (Finset.univ : Finset K).image (fun u : K ↦ u.1.1) :=
          himg_eq ▸ Finset.mem_insert_self x' (Ny' ∪ Nz')
        obtain ⟨u₀, _, hu₀⟩ := Finset.mem_image.mp hx'_in
        have hdeg0 : (HC.neighborFinset u₀).card = 2 := by
          rw [card_neighborFinset_eq_degree, hreg2 u₀]
        obtain ⟨u₁, u₄, h14, hNu₀⟩ := Finset.card_eq_two.mp hdeg0
        have hu₀1 : HC.Adj u₀ u₁ := (mem_neighborFinset HC _ _).mp (hNu₀ ▸ by simp)
        have hu₀4 : HC.Adj u₀ u₄ := (mem_neighborFinset HC _ _).mp (hNu₀ ▸ by simp)
        by_cases h14_adj : G.Adj u₁.1.1 u₄.1.1
        · exact isListSwappable_const_three_of_triangle_indep_x'_in_triangle hconn hreg hdiam
            hxy hxz hyz hxx' hyy' hzz' hx'y hx'z hy'x hy'z hz'x hz'y hnx'y' hnx'z'
            (hu₀ ▸ hu₀1) (hu₀ ▸ hu₀4) h14_adj hc1 hc2
        · -- 5-cycle u₀ - u₁ - u₂ - u₃ - u₄ - u₀!
          have hex_other : ∀ {a b : K}, HC.Adj a b →
              ∃ c : K, HC.Adj a c ∧ c ≠ b ∧ HC.neighborFinset a = {b, c} := fun {a b} hab ↦ by
            have h1 : ((HC.neighborFinset a).erase b).card = 1 := by
              rw [Finset.card_erase_of_mem ((mem_neighborFinset HC _ _).mpr hab),
                card_neighborFinset_eq_degree, hreg2 a]
            obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
            have hcm : c ∈ (HC.neighborFinset a).erase b := hc ▸ by simp
            exact ⟨c, (mem_neighborFinset HC _ _).mp (Finset.mem_of_mem_erase hcm),
              (Finset.mem_erase.mp hcm).1, by
                rw [← Finset.insert_erase ((mem_neighborFinset HC _ _).mpr hab), hc]⟩
          obtain ⟨u₂, hu₁2, h20, hNu₁C⟩ := hex_other hu₀1.symm
          obtain ⟨u₃, hu₄3, h30, hNu₄C⟩ := hex_other hu₀4.symm
          have h24 : u₂ ≠ u₄ := fun h ↦ h14_adj (h ▸ hu₁2)
          have h31 : u₃ ≠ u₁ := fun h ↦ h14_adj (h ▸ hu₄3.symm)
          have h23 : u₂ ≠ u₃ := fun h ↦ by
            -- If u₂ = u₃, {u₀, u₁, u₂, u₄} is closed in HC, contradicting connected + card 5!
            have hNu₂C : HC.neighborFinset u₂ = {u₁, u₄} := by
              have hsub : ({u₁, u₄} : Finset K) ⊆ HC.neighborFinset u₂ := by
                intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl
                · exact (mem_neighborFinset HC _ _).mpr hu₁2.symm
                · exact (mem_neighborFinset HC _ _).mpr (h ▸ hu₄3.symm)
              exact (Finset.eq_of_subset_of_card_le hsub (by
                rw [card_neighborFinset_eq_degree, hreg2 u₂, Finset.card_pair h14])).symm
            let C4 : Finset K := {u₀, u₁, u₂, u₄}
            have hC4_le : C4.card ≤ 4 :=
              (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                  Finset.card_le_two 1)) 1)
            have hex_out : ∃ w : K, w ∉ C4 := by
              by_contra hall; push Not at hall
              have : (Finset.univ : Finset K) ⊆ C4 := fun w _ ↦ hall w
              have := Finset.card_le_card this; rw [Finset.card_univ, hK5] at this; omega
            obtain ⟨w, hw⟩ := hex_out
            obtain ⟨p⟩ := hHC_conn u₀ w
            have hcl : ∀ {a b : K} (q : HC.Walk a b), a ∈ C4 → b ∈ C4 := fun {a b} q ↦ by
              induction q with
              | nil => exact id
              | @cons a m _ ham _ ih =>
                intro ha; refine ih ?_
                have hm : m ∈ HC.neighborFinset a := (mem_neighborFinset HC _ _).mpr ham
                simp only [C4, Finset.mem_insert, Finset.mem_singleton] at ha
                rcases ha with rfl | rfl | rfl | rfl
                · rw [hNu₀] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with rfl | rfl <;> simp [C4]
                · rw [hNu₁C] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with rfl | rfl <;> simp [C4]
                · rw [hNu₂C] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with rfl | rfl <;> simp [C4]
                · rw [hNu₄C, ← h] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with rfl | rfl <;> simp [C4]
            exact hw (hcl p (by simp [C4]))
          have hK_eq : (Finset.univ : Finset K) = {u₀, u₁, u₂, u₃, u₄} := by
            have h5 : ({u₀, u₁, u₂, u₃, u₄} : Finset K).card = 5 := by
              rw [Finset.card_insert_of_notMem (by simp [hu₀1.ne, h20.symm, h30.symm, hu₀4.ne]),
                Finset.card_insert_of_notMem (by simp [hu₁2.ne, h31.symm, h14]),
                Finset.card_insert_of_notMem (by simp [h23, h24]),
                Finset.card_pair hu₄3.ne']
            exact (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
              (by rw [Finset.card_univ, hK5, h5])).symm
          obtain ⟨w₂, hu₂w, hw₂1, hNu₂C⟩ := hex_other hu₁2.symm
          have hw₂_eq : w₂ = u₃ := by
            have hm : w₂ ∈ ({u₀, u₁, u₂, u₃, u₄} : Finset K) := hK_eq ▸ Finset.mem_univ w₂
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl
            · have hm0 : u₂ ∈ ({u₁, u₄} : Finset K) :=
                hNu₀ ▸ (mem_neighborFinset HC _ _).mpr hu₂w.symm
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm0
              rcases hm0 with h | h; exacts [(hu₁2.ne' h).elim, (h24 h).elim]
            · exact (hw₂1 rfl).elim
            · exact (hu₂w.ne' rfl).elim
            · rfl
            · have hm4 : u₂ ∈ ({u₀, u₃} : Finset K) :=
                hNu₄C ▸ (mem_neighborFinset HC _ _).mpr hu₂w.symm
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm4
              rcases hm4 with h | h; exacts [(h20 h).elim, (h23 h).elim]
          subst w₂
          have hNu₃C : HC.neighborFinset u₃ = {u₂, u₄} := by
            have hsub : ({u₂, u₄} : Finset K) ⊆ HC.neighborFinset u₃ := by
              intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl
              · exact (mem_neighborFinset HC _ _).mpr hu₂w.symm
              · exact (mem_neighborFinset HC _ _).mpr hu₄3.symm
            exact (Finset.eq_of_subset_of_card_le hsub (by
              rw [card_neighborFinset_eq_degree, hreg2 u₃, Finset.card_pair h24])).symm
          -- Lift neighborFinsets in HC to G
          have hlift : ∀ (u a b : K) (e : V), HC.neighborFinset u = {a, b} → G.Adj u.1.1 e →
              e ∈ X₀ → G.neighborFinset u.1.1 = {a.1.1, b.1.1, e} :=
            fun u a b e hNC hue heX ↦ by
              have ha : G.Adj u.1.1 a.1.1 := (mem_neighborFinset HC _ _).mp (hNC ▸ by simp)
              have hb : G.Adj u.1.1 b.1.1 := (mem_neighborFinset HC _ _).mp (hNC ▸ by simp)
              have hab : a.1.1 ≠ b.1.1 := fun h ↦ by
                have h2 : (HC.neighborFinset u).card = 2 := by
                  rw [card_neighborFinset_eq_degree, hreg2 u]
                rw [hNC, hval_inj h, Finset.pair_eq_singleton, Finset.card_singleton] at h2; omega
              obtain ⟨w, huw, hwa, hwb, hNG⟩ := third_neighbor_of_cubic hreg ha hb hab
              have hm : e ∈ ({a.1.1, b.1.1, w} : Finset V) :=
                hNG ▸ (mem_neighborFinset G _ _).mpr hue
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h | h | rfl
              · exact (a.1.2 (h ▸ heX)).elim
              · exact (b.1.2 (h ▸ heX)).elim
              · exact hNG
          have hN_non0 : ∀ (u a b : K), u ≠ u₀ → HC.neighborFinset u = {a, b} →
              G.neighborFinset u.1.1 = {a.1.1, b.1.1, y'} ∨
              G.neighborFinset u.1.1 = {a.1.1, b.1.1, z'} := fun u a b hu0 hNC ↦ by
            have hL := (hcard_eq u).trans (hreg2 u); dsimp only [L₀] at hL
            have hc : u.1.1 = x' ∨ G.Adj u.1.1 y' ∨ G.Adj u.1.1 z' := by
              by_contra hnot; simp only [hnot, ↓reduceIte] at hL; exact absurd hL (by decide)
            rcases hc with h | h | h
            · exact (hu0 (hval_inj (h.trans hu₀.symm))).elim
            · exact Or.inl (hlift u a b y' hNC h (by simp [X₀]))
            · exact Or.inr (hlift u a b z' hNC h (by simp [X₀]))
          have hNx'_G : G.neighborFinset x' = {x, u₁.1.1, u₄.1.1} := by
            have h := hlift u₀ u₁ u₄ x hNu₀ (hu₀ ▸ hxx'.symm) (by simp [X₀])
            rw [hu₀] at h; rw [h, Finset.pair_comm u₄.1.1 x, Finset.insert_comm u₁.1.1 x]
          have hSQ_eq5 : SQ = {x', u₁.1.1, u₂.1.1, u₃.1.1, u₄.1.1} := by
            rw [← himg_eq, hK_eq]; simp [hu₀]
          have hNy'_sub : G.neighborFinset y' ⊆ {y, u₁.1.1, u₂.1.1, u₃.1.1, u₄.1.1} := by
            intro w hw
            by_cases hwy : w = y
            · simp [hwy]
            · have hm : w ∈ SQ := Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_erase.mpr ⟨hwy, hw⟩))
              rw [hSQ_eq5] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
              rcases hm with rfl | h | h | h | h
              · exact (hnx'y' ((mem_neighborFinset G _ _).mp hw).symm).elim
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          have hNz'_sub : G.neighborFinset z' ⊆ {z, u₁.1.1, u₂.1.1, u₃.1.1, u₄.1.1} := by
            intro w hw
            by_cases hwz : w = z
            · simp [hwz]
            · have hm : w ∈ SQ := Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_erase.mpr ⟨hwz, hw⟩))
              rw [hSQ_eq5] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
              rcases hm with rfl | h | h | h | h
              · exact (hnx'z' ((mem_neighborFinset G _ _).mp hw).symm).elim
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          have hT_card : ({x, y, z, y', z', x', u₁.1.1, u₂.1.1, u₃.1.1, u₄.1.1} : Finset V).card =
              10 := by
            have hX₀_card : X₀.card = 5 := by
              rw [Finset.card_insert_of_notMem (by simp [hxy.ne, hxz.ne, hy'x.symm, hz'x.symm]),
                Finset.card_insert_of_notMem (by simp [hyz.ne, hyy'.ne, hz'y.symm]),
                Finset.card_insert_of_notMem (by simp [hy'z.symm, hzz'.ne]),
                Finset.card_pair hy'z'ne]
            have hdisj : Disjoint X₀ SQ := by
              rw [← himg_eq, Finset.disjoint_right]
              intro w hw; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw; exact u.1.2
            have hun : ({x, y, z, y', z', x', u₁.1.1, u₂.1.1, u₃.1.1, u₄.1.1} : Finset V) =
                X₀ ∪ SQ := by
              rw [hSQ_eq5]; simp only [X₀, Finset.insert_union, Finset.singleton_union]
            rw [hun, Finset.card_union_of_disjoint hdisj, hX₀_card, hSQ_card]
          have hy'_filt : (({u₁.1.1, u₂.1.1, u₃.1.1, u₄.1.1} : Finset V).filter (G.Adj y')) =
              Ny' := by
            ext w; simp only [Finset.mem_filter, Ny', Finset.mem_erase, mem_neighborFinset]
            constructor
            · rintro ⟨hm, hadj⟩
              refine ⟨?_, hadj⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl | rfl <;> intro h <;>
                [exact u₁.1.2 (h ▸ by simp [X₀]); exact u₂.1.2 (h ▸ by simp [X₀]);
                 exact u₃.1.2 (h ▸ by simp [X₀]); exact u₄.1.2 (h ▸ by simp [X₀])]
            · rintro ⟨hwy, hadj⟩
              have hm := hNy'_sub ((mem_neighborFinset G _ _).mpr hadj)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              exact ⟨(by
                rcases hm with h | h | h | h | h
                exacts [(hwy h).elim, by simp [h], by simp [h], by simp [h], by simp [h]]), hadj⟩
          exact isListSwappable_of_triangle_indep_five_cycle hconn hreg hxy hxz hyz hxx' hyy' hzz'
            hx'y hx'z hnx'y hnx'z hNx hNy hNz hNx'_G
            (by simpa [hu₀] using hN_non0 u₁ u₀ u₂ hu₀1.ne' hNu₁C)
            (hN_non0 u₂ u₁ u₃ h20 hNu₂C)
            (hN_non0 u₃ u₂ u₄ h30 hNu₃C)
            (by simpa [hu₀] using hN_non0 u₄ u₀ u₃ hu₀4.ne' hNu₄C)
            hNy'_sub hNz'_sub hT_card
            (fun w hw ⟨hyw, hzw⟩ ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl | rfl
              · exact hno_two_X₀ u₁ y' (by simp [X₀]) z' (by simp [X₀]) hy'z'ne hyw.symm hzw.symm
              · exact hno_two_X₀ u₂ y' (by simp [X₀]) z' (by simp [X₀]) hy'z'ne hyw.symm hzw.symm
              · exact hno_two_X₀ u₃ y' (by simp [X₀]) z' (by simp [X₀]) hy'z'ne hyw.symm hzw.symm
              · exact hno_two_X₀ u₄ y' (by simp [X₀]) z' (by simp [X₀]) hy'z'ne hyw.symm hzw.symm)
            (by rw [hy'_filt, hNy'_card]) hc1 hc2
    · -- Branch B: Cut vertices! Two disjoint K₃ endblocks B₁, B₂!
      let Q₁ := B₁.erase c₁
      let Q₂ := B₂.erase c₂
      have hQ₁_sub : Q₁ ⊆ Q := fun u hu ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hdegB₁ u (Finset.mem_of_mem_erase hu) (Finset.mem_erase.mp hu).1).2⟩
      have hQ₂_sub : Q₂ ⊆ Q := fun u hu ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hdegB₂ u (Finset.mem_of_mem_erase hu) (Finset.mem_erase.mp hu).1).2⟩
      have hQ_disj : Disjoint Q₁ Q₂ :=
        hdisjB.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      have hQ₁_card : Q₁.card = B₁.card - 1 := Finset.card_erase_of_mem hc₁B
      have hQ₂_card : Q₂.card = B₂.card - 1 := Finset.card_erase_of_mem hc₂B
      have hU_le : (Q₁ ∪ Q₂).card ≤ 5 :=
        (Finset.card_le_card (Finset.union_subset hQ₁_sub hQ₂_sub)).trans hQ_le
      rw [Finset.card_union_of_disjoint hQ_disj] at hU_le
      have hB₁_3 : B₁.card = 3 := by rcases hodd1 with ⟨k1, hk1⟩; rcases hodd2 with ⟨k2, hk2⟩; omega
      have hB₂_3 : B₂.card = 3 := by rcases hodd1 with ⟨k1, hk1⟩; rcases hodd2 with ⟨k2, hk2⟩; omega
      by_cases hx'B : ∃ u ∈ B₁ ∪ B₂, u.1.1 = x'
      · obtain ⟨ux, hux_mem, hux_val⟩ := hx'B
        rcases Finset.mem_union.mp hux_mem with h1 | h2
        · obtain ⟨p, q, hpB, hqB, hpu, hqu, hpq, _⟩ := exists_two_other_of_card_three hB₁_3 h1
          have hcardB₁ : Fintype.card (B₁ : Set K) = 3 := by simpa using hB₁_3
          exact isListSwappable_const_three_of_triangle_indep_x'_in_triangle hconn hreg hdiam
            hxy hxz hyz hxx' hyy' hzz' hx'y hx'z hy'x hy'z hz'x hz'y hnx'y' hnx'z'
            (hux_val ▸ adj_of_two_regular_card_three hregB₁ hcardB₁
              (u := ⟨ux, h1⟩) (v := ⟨p, hpB⟩) (fun h ↦ hpu (congrArg Subtype.val h).symm))
            (hux_val ▸ adj_of_two_regular_card_three hregB₁ hcardB₁
              (u := ⟨ux, h1⟩) (v := ⟨q, hqB⟩) (fun h ↦ hqu (congrArg Subtype.val h).symm))
            (adj_of_two_regular_card_three hregB₁ hcardB₁
              (u := ⟨p, hpB⟩) (v := ⟨q, hqB⟩) (fun h ↦ hpq (congrArg Subtype.val h)))
            hc1 hc2
        · obtain ⟨p, q, hpB, hqB, hpu, hqu, hpq, _⟩ := exists_two_other_of_card_three hB₂_3 h2
          have hcardB₂ : Fintype.card (B₂ : Set K) = 3 := by simpa using hB₂_3
          exact isListSwappable_const_three_of_triangle_indep_x'_in_triangle hconn hreg hdiam
            hxy hxz hyz hxx' hyy' hzz' hx'y hx'z hy'x hy'z hz'x hz'y hnx'y' hnx'z'
            (hux_val ▸ adj_of_two_regular_card_three hregB₂ hcardB₂
              (u := ⟨ux, h2⟩) (v := ⟨p, hpB⟩) (fun h ↦ hpu (congrArg Subtype.val h).symm))
            (hux_val ▸ adj_of_two_regular_card_three hregB₂ hcardB₂
              (u := ⟨ux, h2⟩) (v := ⟨q, hqB⟩) (fun h ↦ hqu (congrArg Subtype.val h).symm))
            (adj_of_two_regular_card_three hregB₂ hcardB₂
              (u := ⟨p, hpB⟩) (v := ⟨q, hqB⟩) (fun h ↦ hpq (congrArg Subtype.val h)))
            hc1 hc2
      · -- Subcase B2: x' ∉ B₁ ∪ B₂, so each B_i has one neighbor of y' and one of z'!
        push Not at hx'B
        have htri_split : ∀ (B : Finset K) (c : K), B.card = 3 → c ∈ B →
            (HC.induce (B : Set K)).IsRegularOfDegree 2 →
            (∀ u ∈ B, u ≠ c → HC.degree u = 2) →
            (∀ u ∈ B, u.1.1 ≠ x') →
            ∃ a b : K, a ∈ B ∧ b ∈ B ∧ a ≠ c ∧ b ≠ c ∧ a ≠ b ∧ B = {c, a, b} ∧
              G.Adj a.1.1 y' ∧ G.Adj b.1.1 z' ∧
              G.Adj c.1.1 a.1.1 ∧ G.Adj c.1.1 b.1.1 ∧ G.Adj a.1.1 b.1.1 ∧
              G.neighborFinset a.1.1 = {y', b.1.1, c.1.1} ∧
              G.neighborFinset b.1.1 = {z', a.1.1, c.1.1} := by
          intro B c hB3 hcB hregB hdegB hnxB
          obtain ⟨p, q, hpB, hqB, hpc, hqc, hpq, hBeq⟩ := exists_two_other_of_card_three hB3 hcB
          have hcardB : Fintype.card (B : Set K) = 3 := by simpa using hB3
          have hcp : G.Adj c.1.1 p.1.1 := adj_of_two_regular_card_three hregB hcardB
            (u := ⟨c, hcB⟩) (v := ⟨p, hpB⟩) (fun h ↦ hpc (congrArg Subtype.val h).symm)
          have hcq : G.Adj c.1.1 q.1.1 := adj_of_two_regular_card_three hregB hcardB
            (u := ⟨c, hcB⟩) (v := ⟨q, hqB⟩) (fun h ↦ hqc (congrArg Subtype.val h).symm)
          have hpq_adj : G.Adj p.1.1 q.1.1 := adj_of_two_regular_card_three hregB hcardB
            (u := ⟨p, hpB⟩) (v := ⟨q, hqB⟩) (fun h ↦ hpq (congrArg Subtype.val h))
          have hcond : ∀ u ∈ B, u ≠ c → G.Adj u.1.1 y' ∨ G.Adj u.1.1 z' := fun u hu huc ↦ by
            have hL := (hcard_eq u).trans (hdegB u hu huc); dsimp only [L₀] at hL
            have h1 : u.1.1 = x' ∨ G.Adj u.1.1 y' ∨ G.Adj u.1.1 z' := by
              by_contra hnot; simp only [hnot, ↓reduceIte] at hL; exact absurd hL (by decide)
            exact h1.resolve_left (hnxB u hu)
          have mkN : ∀ (a b : K) (e : V), e ∈ X₀ → G.Adj a.1.1 e → G.Adj a.1.1 b.1.1 →
              G.Adj a.1.1 c.1.1 → b ≠ c → G.neighborFinset a.1.1 = {e, b.1.1, c.1.1} :=
            fun a b e heX hae hab hac hbc ↦ by
              obtain ⟨w, haw, hwb, hwc, hN⟩ :=
                third_neighbor_of_cubic hreg hab hac (fun h ↦ hbc (hval_inj h))
              have hm : e ∈ ({b.1.1, c.1.1, w} : Finset V) :=
                hN ▸ (mem_neighborFinset G _ _).mpr hae
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h | h | rfl
              · exact (b.1.2 (h ▸ heX)).elim
              · exact (c.1.2 (h ▸ heX)).elim
              · rw [hN, Finset.pair_comm c.1.1 e, Finset.insert_comm b.1.1 e]
          rcases hcond p hpB hpc with hpy | hpz <;> rcases hcond q hqB hqc with hqy | hqz
          · exact (hdiam y' c.1.1 p.1.1 q.1.1 (fun h ↦ c.1.2 (h ▸ by simp [X₀]))
              hpq_adj hpy.symm hqy.symm hcp hcq).elim
          · exact ⟨p, q, hpB, hqB, hpc, hqc, hpq, hBeq, hpy, hqz, hcp, hcq, hpq_adj,
              mkN p q y' (by simp [X₀]) hpy hpq_adj hcp.symm hqc,
              mkN q p z' (by simp [X₀]) hqz hpq_adj.symm hcq.symm hpc⟩
          · exact ⟨q, p, hqB, hpB, hqc, hpc, hpq.symm, by rw [hBeq, Finset.pair_comm p q],
              hqy, hpz, hcq, hcp, hpq_adj.symm,
              mkN q p y' (by simp [X₀]) hqy hpq_adj.symm hcq.symm hpc,
              mkN p q z' (by simp [X₀]) hpz hpq_adj hcp.symm hqc⟩
          · exact (hdiam z' c.1.1 p.1.1 q.1.1 (fun h ↦ c.1.2 (h ▸ by simp [X₀]))
              hpq_adj hpz.symm hqz.symm hcp hcq).elim
        obtain ⟨a₁, b₁, ha₁B, hb₁B, ha₁c, hb₁c, ha₁b₁, hB₁_eq, ha₁y', hb₁z', hc₁a₁, hc₁b₁,
          ha₁b₁_adj, hNa₁, hNb₁⟩ :=
          htri_split B₁ c₁ hB₁_3 hc₁B hregB₁ (fun u hu huc ↦ (hdegB₁ u hu huc).2)
            (fun u hu ↦ hx'B u (Finset.mem_union_left _ hu))
        obtain ⟨a₂, b₂, ha₂B, hb₂B, ha₂c, hb₂c, ha₂b₂, hB₂_eq, ha₂y', hb₂z', hc₂a₂, hc₂b₂,
          _, hNa₂, hNb₂⟩ :=
          htri_split B₂ c₂ hB₂_3 hc₂B hregB₂ (fun u hu huc ↦ (hdegB₂ u hu huc).2)
            (fun u hu ↦ hx'B u (Finset.mem_union_right _ hu))
        have ha₁a₂_ne : a₁.1.1 ≠ a₂.1.1 := fun h ↦
          Finset.disjoint_left.mp hdisjB ha₁B ((hval_inj h).symm ▸ ha₂B)
        have hb₁b₂_ne : b₁.1.1 ≠ b₂.1.1 := fun h ↦
          Finset.disjoint_left.mp hdisjB hb₁B ((hval_inj h).symm ▸ hb₂B)
        have hNy'_eq : G.neighborFinset y' = {y, a₁.1.1, a₂.1.1} := by
          obtain ⟨w, hyw, hwy, hwa, hN⟩ :=
            third_neighbor_of_cubic hreg hyy'.symm ha₁y'.symm (fun h ↦ a₁.1.2 (h ▸ by simp [X₀]))
          have hm : a₂.1.1 ∈ ({y, a₁.1.1, w} : Finset V) :=
            hN ▸ (mem_neighborFinset G _ _).mpr ha₂y'.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | rfl
          · exact (a₂.1.2 (h ▸ by simp [X₀])).elim
          · exact (ha₁a₂_ne h.symm).elim
          · exact hN
        have hNz'_eq : G.neighborFinset z' = {z, b₁.1.1, b₂.1.1} := by
          obtain ⟨w, hzw, hwz, hwb, hN⟩ :=
            third_neighbor_of_cubic hreg hzz'.symm hb₁z'.symm (fun h ↦ b₁.1.2 (h ▸ by simp [X₀]))
          have hm : b₂.1.1 ∈ ({z, b₁.1.1, w} : Finset V) :=
            hN ▸ (mem_neighborFinset G _ _).mpr hb₂z'.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | rfl
          · exact (b₂.1.2 (h ▸ by simp [X₀])).elim
          · exact (hb₁b₂_ne h.symm).elim
          · exact hN
        have hc₁_deg3 : HC.degree c₁ = 3 :=
          degree_eq_three_of_endblock_cutVertex hHC_conn hdisjB hc₁B hc₂B hregB₁
            (fun u hu huc ↦ (hdegB₁ u hu huc).2) hHC_le
        have hc₁_noX₀ : ∀ w ∈ X₀, ¬ G.Adj c₁.1.1 w := fun w hw hcw ↦ by
          have h2 : H₀.degree c₁.1 ≤ 2 := degree_induce_compl_le_two hreg (Y := X₀) c₁.1 hw hcw
          rw [hdeg_eq c₁] at hc₁_deg3; omega
        have hX₀_disj : Disjoint X₀ {a₁.1.1, b₁.1.1, c₁.1.1, a₂.1.1, b₂.1.1, c₂.1.1} := by
          rw [Finset.disjoint_right]
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
          exacts [a₁.1.2, b₁.1.2, c₁.1.2, a₂.1.2, b₂.1.2, c₂.1.2]
        have hB_disjV : Disjoint ({a₁.1.1, b₁.1.1, c₁.1.1} : Finset V)
            ({a₂.1.1, b₂.1.1, c₂.1.1} : Finset V) := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
          rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h | h | h
          all_goals first
            | exact Finset.disjoint_left.mp hdisjB ha₁B ((hval_inj h).symm ▸ ha₂B)
            | exact Finset.disjoint_left.mp hdisjB ha₁B ((hval_inj h).symm ▸ hb₂B)
            | exact Finset.disjoint_left.mp hdisjB ha₁B ((hval_inj h).symm ▸ hc₂B)
            | exact Finset.disjoint_left.mp hdisjB hb₁B ((hval_inj h).symm ▸ ha₂B)
            | exact Finset.disjoint_left.mp hdisjB hb₁B ((hval_inj h).symm ▸ hb₂B)
            | exact Finset.disjoint_left.mp hdisjB hb₁B ((hval_inj h).symm ▸ hc₂B)
            | exact Finset.disjoint_left.mp hdisjB hc₁B ((hval_inj h).symm ▸ ha₂B)
            | exact Finset.disjoint_left.mp hdisjB hc₁B ((hval_inj h).symm ▸ hb₂B)
            | exact Finset.disjoint_left.mp hdisjB hc₁B ((hval_inj h).symm ▸ hc₂B)
        have hx'_out : x' ∉ ({a₁.1.1, b₁.1.1, c₁.1.1, a₂.1.1, b₂.1.1, c₂.1.1} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
          exact ⟨(hx'B a₁ (Finset.mem_union_left _ ha₁B)).symm,
            (hx'B b₁ (Finset.mem_union_left _ hb₁B)).symm,
            (hx'B c₁ (Finset.mem_union_left _ hc₁B)).symm,
            (hx'B a₂ (Finset.mem_union_right _ ha₂B)).symm,
            (hx'B b₂ (Finset.mem_union_right _ hb₂B)).symm,
            (hx'B c₂ (Finset.mem_union_right _ hc₂B)).symm⟩
        exact isListSwappable_of_triangle_indep_two_triangles hconn hreg hbr hdiam
          hxy hxz hyz hxx' hyy' hzz' hx'y hx'z hy'x hy'z hz'x hz'y hnx'y' hnx'z' hny'z'
          hNx hNy hNz hNy'_eq hNz'_eq hNa₁ hNb₁ hNa₂ hNb₂ hc₁a₁ hc₁b₁ ha₁b₁_adj hc₂a₂ hc₂b₂
          hX₀_disj hB_disjV hx'_out hc₁_noX₀ hc1 hc2

/-! ### 5. Master Triangle-in-Side Swappability Theorem -/

/-- **Master triangle-in-side theorem**: in a finite connected bridgeless diamond-free `3`-regular
graph `G ≇ K_2 □ K_3`, if `{x, y, z}` is a triangle and `x'` is the external neighbor of `x` such
that both `G - {x', y}` and `G - {x', z}` are connected, then `G` is `{0, 1, 2}`-list swappable. -/
theorem isListSwappable_const_three_of_triangle [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (hbr : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u v)
    (hdiam : ∀ u v a b, u ≠ v → G.Adj a b → G.Adj u a → G.Adj u b →
      G.Adj v a → G.Adj v b → False)
    (hprism : IsEmpty (G ≃g ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3)))))
    {x y z x' : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hxx' : G.Adj x x') (hx'y : x' ≠ y) (hx'z : x' ≠ z)
    (hc1 : (G.induce ({x', y}ᶜ : Set V)).Connected)
    (hc2 : (G.induce ({x', z}ᶜ : Set V)).Connected) :
    G.IsListSwappable (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := by
  classical
  obtain ⟨y', hyy', hy'x, hy'z, _⟩ := third_neighbor_of_cubic hreg hxy.symm hyz hxz.ne
  obtain ⟨z', hzz', hz'x, hz'y, _⟩ := third_neighbor_of_cubic hreg hxz.symm hyz.symm hxy.ne
  by_cases hx'y' : G.Adj x' y'
  · exact isListSwappable_const_three_of_triangle_adj_xy' hconn hreg hdiam hprism
      hxy hxz hyz hxx' hyy' hzz' hx'y hx'z hy'x hy'z hz'x hz'y hx'y' hc1 hc2
  · by_cases hx'z' : G.Adj x' z'
    · exact isListSwappable_const_three_of_triangle_adj_xy' hconn hreg hdiam hprism
        hxz hxy hyz.symm hxx' hzz' hyy' hx'z hx'y hz'x hz'y hy'x hy'z hx'z' hc2 hc1
    · by_cases hy'z' : G.Adj y' z'
      · exact isListSwappable_const_three_of_triangle_adj_y'z' hconn hreg hdiam
          hxy hxz hyz hxx' hyy' hzz' hx'y hx'z hy'x hy'z hz'x hz'y hy'z' hx'y' hx'z' hc1 hc2
      · exact isListSwappable_const_three_of_triangle_indep hconn hreg hbr hdiam
          hxy hxz hyz hxx' hyy' hzz' hx'y hx'z hy'x hy'z hz'x hz'y hx'y' hx'z' hy'z' hc1 hc2

end PaperLib.SimpleGraph.Kempe
