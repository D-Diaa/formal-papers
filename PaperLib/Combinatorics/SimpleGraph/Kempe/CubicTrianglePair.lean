module

public import PaperLib.Combinatorics.SimpleGraph.Kempe.CubicTriangleAdj

/-!
# Triangle-in-Side Swappability: Adjacent `x' y'` Case (Step 5a.1)

Proves `PaperLib.SimpleGraph.Kempe.isListSwappable_const_three_of_triangle_adj_xy'`, handling all
five subcases when `{x, y, z}` is a triangle with external neighbors `x', y', z'` and `G.Adj x' y'`
(excluding the `3`-prism `K_2 □ K_3`).

## Main declarations

- `PaperLib.SimpleGraph.Kempe.isListSwappable_const_three_of_triangle_adj_xy'`.

## References

- C. Feghali, M. Johnson, and D. Paulusma, "Kempe equivalence of colourings of cubic graphs",
  *European J. Combin.* **59** (2017), 1–10.
-/

public section

open scoped Finset
open SimpleGraph

namespace PaperLib.SimpleGraph.Kempe

variable {V : Type*}

/-! ### 1. Prism Impossibility Helper (Subcase 5a.1(1)) -/

private lemma false_of_triangle_prism [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hprism : IsEmpty (G ≃g ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3)))))
    {x y z x' y' z' : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hxx' : G.Adj x x') (hyy' : G.Adj y y') (hzz' : G.Adj z z')
    (hx'y' : G.Adj x' y') (hx'z' : G.Adj x' z') (hy'z' : G.Adj y' z')
    (hx'y : x' ≠ y) (hx'z : x' ≠ z) (hy'x : y' ≠ x) (hy'z : y' ≠ z)
    (hz'x : z' ≠ x) (hz'y : z' ≠ y)
    (hNx : G.neighborFinset x = {y, z, x'}) (hNy : G.neighborFinset y = {x, z, y'})
    (hNz : G.neighborFinset z = {x, y, z'})
    (hNx' : G.neighborFinset x' = {x, y', z'}) (hNy' : G.neighborFinset y' = {y, x', z'})
    (hNz' : G.neighborFinset z' = {z, x', y'}) : False := by
  let S : Set V := {x, y, z, x', y', z'}
  have hS_closed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S := by
    intro u hu v huv
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · have hm : v ∈ ({y, z, x'} : Finset V) := hNx ▸ (mem_neighborFinset G _ _).mpr huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> simp
    · have hm : v ∈ ({x, z, y'} : Finset V) := hNy ▸ (mem_neighborFinset G _ _).mpr huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> simp
    · have hm : v ∈ ({x, y, z'} : Finset V) := hNz ▸ (mem_neighborFinset G _ _).mpr huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> simp
    · have hm : v ∈ ({x, y', z'} : Finset V) := hNx' ▸ (mem_neighborFinset G _ _).mpr huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> simp
    · have hm : v ∈ ({y, x', z'} : Finset V) := hNy' ▸ (mem_neighborFinset G _ _).mpr huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> simp
    · have hm : v ∈ ({z, x', y'} : Finset V) := hNz' ▸ (mem_neighborFinset G _ _).mpr huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> simp
  have hall_S : ∀ v : V, v ∈ S := fun v ↦ by
    obtain ⟨p⟩ := hconn x v
    suffices ∀ {a b : V} (q : G.Walk a b), a ∈ S → b ∈ S from this p (by simp [S])
    intro a b q; induction q with
    | nil => exact id
    | cons h _ ih => intro ha; exact ih (hS_closed _ ha _ h)
  let inv : Fin 2 × Fin 3 → V := fun
    | (0, 0) => x | (0, 1) => y | (0, 2) => z
    | (1, 0) => x' | (1, 1) => y' | (1, 2) => z'
  let fwd : V → Fin 2 × Fin 3 := fun v ↦
    if v = x then (0, 0) else if v = y then (0, 1) else if v = z then (0, 2)
    else if v = x' then (1, 0) else if v = y' then (1, 1) else (1, 2)
  have hleft : Function.LeftInverse inv fwd := fun v ↦ by
    have hv := hall_S v
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [fwd, inv]
    · simp [fwd, inv, hxy.ne']
    · simp [fwd, inv, hxz.ne', hyz.ne']
    · simp [fwd, inv, hxx'.ne', hx'y, hx'z]
    · simp [fwd, inv, hy'x, hyy'.ne', hy'z, hx'y'.ne']
    · simp [fwd, inv, hz'x, hz'y, hzz'.ne', hx'z'.ne', hy'z'.ne']
  have hright : Function.RightInverse inv fwd := fun ⟨i, j⟩ ↦ by
    fin_cases i <;> fin_cases j
    · simp [fwd, inv]
    · simp [fwd, inv, hxy.ne']
    · simp [fwd, inv, hxz.ne', hyz.ne']
    · simp [fwd, inv, hxx'.ne', hx'y, hx'z]
    · simp [fwd, inv, hy'x, hyy'.ne', hy'z, hx'y'.ne']
    · simp [fwd, inv, hz'x, hz'y, hzz'.ne', hx'z'.ne', hy'z'.ne']
  have hmap : ∀ a b : Fin 2 × Fin 3,
      G.Adj (inv a) (inv b) ↔ ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))).Adj a b := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    have hadj_iff : ∀ u w : V, G.Adj u w ↔ w ∈ G.neighborFinset u := fun u w ↦
      (mem_neighborFinset G u w).symm
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      simp [inv, hadj_iff, hNx, hNy, hNz, hNx', hNy', hNz',
        hxy.ne, hxy.ne', hxz.ne, hxz.ne', hyz.ne, hyz.ne',
        hxx'.ne, hxx'.ne', hyy'.ne, hyy'.ne', hzz'.ne, hzz'.ne',
        hx'y'.ne, hx'y'.ne', hx'z'.ne, hx'z'.ne', hy'z'.ne, hy'z'.ne',
        hx'y, hx'y.symm, hx'z, hx'z.symm, hy'x, hy'x.symm, hy'z, hy'z.symm,
        hz'x, hz'x.symm, hz'y, hz'y.symm, boxProd_adj]
  exact hprism.false
    { toFun := fwd, invFun := inv, left_inv := hleft, right_inv := hright
      map_rel_iff' := fun {u v} ↦ by
        have h := hmap (fwd u) (fwd v)
        rw [hleft u, hleft v] at h
        exact h.symm }

/-! ### 2. Forced-Vertex Peeling Coloring Helper (Subcase 5a.1(5)) -/

private lemma degree_induce_compl_le_two [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {Y : Finset V} [Fintype ((Y : Set V)ᶜ : Set V)]
    (u : ((Y : Set V)ᶜ : Set V)) {w : V} (hw : w ∈ Y) (huw : G.Adj u.1 w) :
    (G.induce ((Y : Set V)ᶜ : Set V)).degree u ≤ 2 := by
  classical
  let H := G.induce ((Y : Set V)ᶜ : Set V)
  have hsub : (H.neighborFinset u).image (fun z ↦ z.1) ⊆ (G.neighborFinset u.1).erase w := by
    intro z hz; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_erase.mpr ⟨fun h ↦ t.2 (h ▸ hw),
      (mem_neighborFinset G _ _).mpr ((mem_neighborFinset H _ _).mp ht)⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree,
    Finset.card_erase_of_mem ((mem_neighborFinset G _ _).mpr huw),
    card_neighborFinset_eq_degree, hreg u.1] at hle
  dsimp only [H] at hle
  omega

private lemma degree_induce_compl_le_three [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {Y : Finset V} [Fintype ((Y : Set V)ᶜ : Set V)]
    (u : ((Y : Set V)ᶜ : Set V)) :
    (G.induce ((Y : Set V)ᶜ : Set V)).degree u ≤ 3 := by
  classical
  let H := G.induce ((Y : Set V)ᶜ : Set V)
  have hsub : (H.neighborFinset u).image (fun z ↦ z.1) ⊆ G.neighborFinset u.1 := by
    intro z hz; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    exact (mem_neighborFinset G _ _).mpr ((mem_neighborFinset H _ _).mp ht)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree, hreg u.1] at hle
  exact hle

private lemma exists_peeling_coloring_subcase5 [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (hdiam : ∀ u v a b, u ≠ v → G.Adj a b → G.Adj u a → G.Adj u b →
      G.Adj v a → G.Adj v b → False)
    {x y z x' y' z' x'' y'' : V}
    (hzz' : G.Adj z z') (hy'y'' : G.Adj y' y'') (hx'x'' : G.Adj x' x'')
    (hnx'z' : ¬ G.Adj x' z') (hny'z' : ¬ G.Adj y' z')
    (hnz'x : ¬ G.Adj z' x) (hnz'y : ¬ G.Adj z' y) (hzx''_ne : z ≠ x'')
    (hX_ne_z' : z' ∉ ({x, y, z, x', y', x''} : Finset V))
    (hX_ne_y'' : y'' ∉ ({x, y, z, x', y', x''} : Finset V))
    (hWx_out : ∀ w ∈ (G.neighborFinset x'').erase x',
      w ∉ ({x, y, z, x', y', x''} : Finset V)) :
    ∃ cH : (G.induce (({x, y, z, x', y', x''} : Finset V)ᶜ : Set V)).Coloring ℕ,
      cH.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)) ∧
      cH ⟨z', hX_ne_z'⟩ ≠ 2 ∧ cH ⟨y'', hX_ne_y''⟩ ≠ 0 ∧
      ∀ (u : (({x, y, z, x', y', x''} : Finset V)ᶜ : Set V)), G.Adj u.1 x'' → cH u ≠ 0 := by
  classical
  let X : Finset V := {x, y, z, x', y', x''}
  let H := G.induce ((X : Set V)ᶜ : Set V)
  let Wx : Finset V := (G.neighborFinset x'').erase x'
  have hWx_card : Wx.card = 2 := by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset G _ _).mpr hx'x''.symm),
      card_neighborFinset_eq_degree, hreg x'']
  have hz'y'' : z' ≠ y'' := fun h ↦ hny'z' (h ▸ hy'y'')
  have hx_inX : x ∈ X := by simp [X]
  have hz_inX : z ∈ X := by simp [X]
  have hy'_inX : y' ∈ X := by simp [X]
  have hx''_inX : x'' ∈ X := by simp [X]
  by_cases hzx'' : G.Adj z' x''
  · -- Forced-vertex peeling: z' has neighbors z, x'' ∈ X; pre-assign c(z') = 1.
    have hz'Wx : z' ∈ Wx :=
      Finset.mem_erase.mpr ⟨fun h ↦ hX_ne_z' (by simp [h]),
        (mem_neighborFinset G _ _).mpr hzx''.symm⟩
    have hcard_er : (Wx.erase z').card = 1 := by
      rw [Finset.card_erase_of_mem hz'Wx, hWx_card]
    obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hcard_er
    have hw₀_mem : w₀ ∈ Wx.erase z' := hw₀_eq ▸ Finset.mem_singleton_self w₀
    have hw₀z' : w₀ ≠ z' := (Finset.mem_erase.mp hw₀_mem).1
    have hw₀Wx : w₀ ∈ Wx := Finset.mem_of_mem_erase hw₀_mem
    have hw₀X : w₀ ∉ X := hWx_out w₀ hw₀Wx
    have hw₀x'' : G.Adj w₀ x'' :=
      ((mem_neighborFinset G _ _).mp (Finset.mem_of_mem_erase hw₀Wx)).symm
    have hadj_x''_iff : ∀ u : ((X : Set V)ᶜ : Set V), G.Adj u.1 x'' → u.1 = z' ∨ u.1 = w₀ := by
      intro u hu
      have huWx : u.1 ∈ Wx := Finset.mem_erase.mpr
        ⟨fun h ↦ u.2 (h ▸ by simp [X]), (mem_neighborFinset G _ _).mpr hu.symm⟩
      by_cases huz : u.1 = z'
      · exact Or.inl huz
      · right
        have hm : u.1 ∈ Wx.erase z' := Finset.mem_erase.mpr ⟨huz, huWx⟩
        rw [hw₀_eq, Finset.mem_singleton] at hm; exact hm
    obtain ⟨p, hz'p, hpz, hpx'', hNz'⟩ :=
      third_neighbor_of_cubic hreg hzz'.symm hzx'' hzx''_ne
    let X₁ : Finset V := insert z' X
    let H₁ := G.induce ((X₁ : Set V)ᶜ : Set V)
    have hpX₁ : p ∉ X₁ := by
      simp only [X₁, X, Finset.mem_insert, Finset.mem_singleton]; push Not
      exact ⟨hz'p.ne', fun h ↦ hnz'x (h ▸ hz'p), fun h ↦ hnz'y (h ▸ hz'p), hpz,
        fun h ↦ hnx'z' (h ▸ hz'p.symm), fun h ↦ hny'z' (h ▸ hz'p.symm), hpx''⟩
    -- Helper to lift any valid H₁ coloring (avoiding 1 at p, 0 at y'' and w₀) to H with c(z') = 1
    have lift1 : ∀ (c₁ : H₁.Coloring ℕ), c₁.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)) →
        c₁ ⟨p, hpX₁⟩ ≠ 1 →
        (∀ u : ((X₁ : Set V)ᶜ : Set V), (u.1 = y'' ∨ u.1 = w₀) → c₁ u ≠ 0) →
        ∃ cH : H.Coloring ℕ, cH.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)) ∧
          cH ⟨z', hX_ne_z'⟩ ≠ 2 ∧ cH ⟨y'', hX_ne_y''⟩ ≠ 0 ∧
          ∀ u : ((X : Set V)ᶜ : Set V), G.Adj u.1 x'' → cH u ≠ 0 := by
      intro c₁ hc₁ hp1 h0
      have hmem1 : ∀ u : ((X : Set V)ᶜ : Set V), u.1 ≠ z' → u.1 ∉ X₁ := fun u huz h ↦
        (Finset.mem_insert.mp h).elim huz u.2
      let f : ((X : Set V)ᶜ : Set V) → ℕ := fun u ↦ if h : u.1 = z' then 1 else c₁ ⟨u.1, hmem1 u h⟩
      have hval : ∀ {u v : ((X : Set V)ᶜ : Set V)}, H.Adj u v → f u ≠ f v := fun {u v} huv ↦ by
        by_cases hu : u.1 = z' <;> by_cases hv : v.1 = z'
        · exact (huv.ne (Subtype.ext (hu.trans hv.symm))).elim
        · dsimp only [f]; simp only [hu, hv, ↓reduceDIte]
          have hm : v.1 ∈ ({z, x'', p} : Finset V) :=
            hNz' ▸ (mem_neighborFinset G _ _).mpr (hu ▸ huv)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h
          · exact (v.2 (h ▸ hz_inX)).elim
          · exact (v.2 (h ▸ hx''_inX)).elim
          · exact (by convert hp1.symm using 1; exact congrArg c₁ (Subtype.ext h))
        · dsimp only [f]; simp only [hu, hv, ↓reduceDIte]
          have hm : u.1 ∈ ({z, x'', p} : Finset V) :=
            hNz' ▸ (mem_neighborFinset G _ _).mpr (hv ▸ huv.symm)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h
          · exact (u.2 (h ▸ hz_inX)).elim
          · exact (u.2 (h ▸ hx''_inX)).elim
          · exact (by convert hp1 using 1; exact congrArg c₁ (Subtype.ext h))
        · dsimp only [f]; simp only [hu, hv, ↓reduceDIte]
          exact c₁.valid (show H₁.Adj ⟨u.1, hmem1 u hu⟩ ⟨v.1, hmem1 v hv⟩ from huv)
      refine ⟨Coloring.mk f hval, fun u ↦ ?_, ?_, ?_, fun u hu ↦ ?_⟩
      · change f u ∈ ({0, 1, 2} : Finset ℕ); dsimp only [f]
        split_ifs
        · decide
        · exact hc₁ _
      · change f ⟨z', hX_ne_z'⟩ ≠ 2; simp [f]
      · change f ⟨y'', hX_ne_y''⟩ ≠ 0; dsimp only [f]; simp only [hz'y''.symm, ↓reduceDIte]
        exact h0 _ (Or.inl rfl)
      · change f u ≠ 0; dsimp only [f]
        rcases hadj_x''_iff u hu with huz | huw
        · simp [huz]
        · simp only [huw, hw₀z', ↓reduceDIte]; exact h0 _ (Or.inr rfl)
    by_cases hp_mw : p = y'' ∨ p = w₀
    · -- Subbranch 2b: peel p with color 2!
      have hex_nb : ∃ a ∈ X, G.Adj p a := by
        rcases hp_mw with rfl | rfl
        · exact ⟨y', hy'_inX, hy'y''.symm⟩
        · exact ⟨x'', hx''_inX, hw₀x''⟩
      obtain ⟨a_p, ha_pX, hpa⟩ := hex_nb
      have ha_p_ne_z' : a_p ≠ z' := fun h ↦ hX_ne_z' (h ▸ ha_pX)
      obtain ⟨q, hpq, hqz', hqa, hNp⟩ :=
        third_neighbor_of_cubic hreg hz'p.symm hpa ha_p_ne_z'.symm
      let X₂ : Finset V := insert p X₁
      let H₂ := G.induce ((X₂ : Set V)ᶜ : Set V)
      -- Helper to lift any valid H₂ coloring (avoiding 2 at q, 0 at y''/w₀) to H₁ with c₁(p) = 2
      have lift2 : ∀ (c₂ : H₂.Coloring ℕ), c₂.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)) →
          (∀ u : ((X₂ : Set V)ᶜ : Set V), u.1 = q → c₂ u ≠ 2) →
          (∀ u : ((X₂ : Set V)ᶜ : Set V), (u.1 = y'' ∨ u.1 = w₀) → c₂ u ≠ 0) →
          ∃ c₁ : H₁.Coloring ℕ, c₁.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)) ∧
            c₁ ⟨p, hpX₁⟩ ≠ 1 ∧
            ∀ u : ((X₁ : Set V)ᶜ : Set V), (u.1 = y'' ∨ u.1 = w₀) → c₁ u ≠ 0 := by
        intro c₂ hc₂ hq2 h02
        have hmem2 : ∀ u : ((X₁ : Set V)ᶜ : Set V), u.1 ≠ p → u.1 ∉ X₂ := fun u hup h ↦
          (Finset.mem_insert.mp h).elim hup u.2
        let f : ((X₁ : Set V)ᶜ : Set V) → ℕ :=
          fun u ↦ if h : u.1 = p then 2 else c₂ ⟨u.1, hmem2 u h⟩
        have hval : ∀ {u v : ((X₁ : Set V)ᶜ : Set V)}, H₁.Adj u v → f u ≠ f v :=
          fun {u v} huv ↦ by
          by_cases hu : u.1 = p <;> by_cases hv : v.1 = p
          · exact (huv.ne (Subtype.ext (hu.trans hv.symm))).elim
          · dsimp only [f]; simp only [hu, hv, ↓reduceDIte]
            have hm : v.1 ∈ ({z', a_p, q} : Finset V) :=
              hNp ▸ (mem_neighborFinset G _ _).mpr (hu ▸ huv)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h
            · exact (v.2 (h ▸ Finset.mem_insert_self z' X)).elim
            · exact (v.2 (h ▸ Finset.mem_insert_of_mem ha_pX)).elim
            · exact (hq2 ⟨v.1, hmem2 v hv⟩ h).symm
          · dsimp only [f]; simp only [hu, hv, ↓reduceDIte]
            have hm : u.1 ∈ ({z', a_p, q} : Finset V) :=
              hNp ▸ (mem_neighborFinset G _ _).mpr (hv ▸ huv.symm)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h
            · exact (u.2 (h ▸ Finset.mem_insert_self z' X)).elim
            · exact (u.2 (h ▸ Finset.mem_insert_of_mem ha_pX)).elim
            · exact hq2 ⟨u.1, hmem2 u hu⟩ h
          · dsimp only [f]; simp only [hu, hv, ↓reduceDIte]
            exact c₂.valid (show H₂.Adj ⟨u.1, hmem2 u hu⟩ ⟨v.1, hmem2 v hv⟩ from huv)
        refine ⟨Coloring.mk f hval, fun u ↦ ?_, ?_, fun u hu ↦ ?_⟩
        · change f u ∈ ({0, 1, 2} : Finset ℕ); dsimp only [f]
          split_ifs
          · decide
          · exact hc₂ _
        · change f ⟨p, hpX₁⟩ ≠ 1; simp [f]
        · change f u ≠ 0; dsimp only [f]
          by_cases hup : u.1 = p
          · simp [hup]
          · simp only [hup, ↓reduceDIte]; exact h02 _ hu
      by_cases hq_peel : q ∉ X₂ ∧ (q = y'' ∨ q = w₀)
      · -- Subbranch 2b(ii): peel q with color 1!
        obtain ⟨hqX₂, hq_mw⟩ := hq_peel
        have hex_nbq : ∃ a ∈ X, G.Adj q a := by
          rcases hq_mw with rfl | rfl
          · exact ⟨y', hy'_inX, hy'y''.symm⟩
          · exact ⟨x'', hx''_inX, hw₀x''⟩
        obtain ⟨a_q, ha_qX, hqa_q⟩ := hex_nbq
        have ha_q_ne_p : a_q ≠ p := fun h ↦ hpX₁ (Finset.mem_insert_of_mem (h ▸ ha_qX))
        obtain ⟨r, hqr, hrp, hra_q, hNq⟩ :=
          third_neighbor_of_cubic hreg hpq.symm hqa_q ha_q_ne_p.symm
        let X₃ : Finset V := insert q X₂
        let H₃ := G.induce ((X₃ : Set V)ᶜ : Set V)
        let L₃ : ((X₃ : Set V)ᶜ : Set V) → Finset ℕ :=
          fun u ↦ if u.1 = r then {0, 2} else {0, 1, 2}
        have hH₃_col : H₃.HasListColoring L₃ := by
          refine hasListColoring_of_card_size2_le_two
            (fun u ↦ degree_induce_compl_le_three hreg u)
            (fun u ↦ ?_) (fun u ↦ by dsimp only [L₃]; split_ifs <;> decide)
            (exists_reachable_degree_lt_three_induce_compl hconn hreg
              ⟨x, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem hx_inX))⟩)
            ?_
          · dsimp only [L₃]
            by_cases hur : u.1 = r
            · simp only [hur, ↓reduceIte]
              have h2 := degree_induce_compl_le_two hreg (Y := X₃) u
                (Finset.mem_insert_self q X₂) (hur ▸ hqr.symm)
              exact h2.trans (by decide)
            · simp only [hur, ↓reduceIte]
              have h3 := degree_induce_compl_le_three hreg (Y := X₃) u
              exact h3.trans (by decide)
          · have hsub : (Finset.univ.filter fun u : ((X₃ : Set V)ᶜ : Set V) ↦
                (L₃ u).card = 2).image Subtype.val ⊆ {r} := by
              intro w hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
              have hc := (Finset.mem_filter.mp hu).2
              dsimp only [L₃] at hc
              by_cases hur : u.1 = r
              · exact Finset.mem_singleton.mpr hur
              · simp only [hur, ↓reduceIte] at hc; exact absurd hc (by decide)
            have hle := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_singleton]
              at hle
            omega
        obtain ⟨c₃, hc₃⟩ := hH₃_col
        have hmem3 : ∀ u : ((X₂ : Set V)ᶜ : Set V), u.1 ≠ q → u.1 ∉ X₃ := fun u huq h ↦
          (Finset.mem_insert.mp h).elim huq u.2
        let f₂ : ((X₂ : Set V)ᶜ : Set V) → ℕ :=
          fun u ↦ if h : u.1 = q then 1 else c₃ ⟨u.1, hmem3 u h⟩
        have hval₂ : ∀ {u v : ((X₂ : Set V)ᶜ : Set V)}, H₂.Adj u v → f₂ u ≠ f₂ v :=
          fun {u v} huv ↦ by
          by_cases hu : u.1 = q <;> by_cases hv : v.1 = q
          · exact (huv.ne (Subtype.ext (hu.trans hv.symm))).elim
          · dsimp only [f₂]; simp only [hu, hv, ↓reduceDIte]
            have hm : v.1 ∈ ({p, a_q, r} : Finset V) :=
              hNq ▸ (mem_neighborFinset G _ _).mpr (hu ▸ huv)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h
            · exact (v.2 (h ▸ Finset.mem_insert_self p X₁)).elim
            · exact (v.2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha_qX))).elim
            · have hL : L₃ ⟨v.1, hmem3 v hv⟩ = {0, 2} := by dsimp only [L₃]; simp [h]
              have hmr := hL ▸ hc₃ ⟨v.1, hmem3 v hv⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmr; omega
          · dsimp only [f₂]; simp only [hu, hv, ↓reduceDIte]
            have hm : u.1 ∈ ({p, a_q, r} : Finset V) :=
              hNq ▸ (mem_neighborFinset G _ _).mpr (hv ▸ huv.symm)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h
            · exact (u.2 (h ▸ Finset.mem_insert_self p X₁)).elim
            · exact (u.2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha_qX))).elim
            · have hL : L₃ ⟨u.1, hmem3 u hu⟩ = {0, 2} := by dsimp only [L₃]; simp [h]
              have hmr := hL ▸ hc₃ ⟨u.1, hmem3 u hu⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmr; omega
          · dsimp only [f₂]; simp only [hu, hv, ↓reduceDIte]
            exact c₃.valid (show H₃.Adj ⟨u.1, hmem3 u hu⟩ ⟨v.1, hmem3 v hv⟩ from huv)
        have hqp : q ≠ p := fun h ↦ hqX₂ (h ▸ Finset.mem_insert_self p X₁)
        obtain ⟨c₁, hc₁, hp1, h01⟩ := lift2 (Coloring.mk f₂ hval₂)
          (fun u ↦ by
            change f₂ u ∈ ({0, 1, 2} : Finset ℕ); dsimp only [f₂]
            by_cases hu : u.1 = q
            · simp only [hu, ↓reduceDIte]; decide
            · simp only [hu, ↓reduceDIte]
              have hm := hc₃ ⟨u.1, hmem3 u hu⟩; dsimp only [L₃] at hm
              split_ifs at hm
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; omega
              · exact hm)
          (fun u hu ↦ by change f₂ u ≠ 2; simp [f₂, hu])
          (fun u hu ↦ by
            change f₂ u ≠ 0
            have huq : u.1 = q := by
              rcases hp_mw with hpy | hpw <;> rcases hq_mw with hqy | hqw <;> rcases hu with h | h
              · exact (hqp (hqy.trans hpy.symm)).elim
              · exact (hqp (hqy.trans hpy.symm)).elim
              · exact (u.2 ((h.trans hpy.symm) ▸ Finset.mem_insert_self p X₁)).elim
              · exact h.trans hqw.symm
              · exact h.trans hqy.symm
              · exact (u.2 ((h.trans hpw.symm) ▸ Finset.mem_insert_self p X₁)).elim
              · exact (hqp (hqw.trans hpw.symm)).elim
              · exact (hqp (hqw.trans hpw.symm)).elim
            simp [f₂, huq])
        exact lift1 c₁ hc₁ hp1 h01
      · -- Subbranch 2b(i): q ∈ X₂ or q ∉ {y'', w₀}, so H₂ has ≤ 2 vertices of list size 2!
        let L₂ : ((X₂ : Set V)ᶜ : Set V) → Finset ℕ := fun u ↦
          if u.1 = q then {0, 1} else if u.1 = y'' ∨ u.1 = w₀ then {1, 2} else {0, 1, 2}
        have hH₂_col : H₂.HasListColoring L₂ := by
          refine hasListColoring_of_card_size2_le_two
            (fun u ↦ degree_induce_compl_le_three hreg u)
            (fun u ↦ ?_) (fun u ↦ by dsimp only [L₂]; split_ifs <;> decide)
            (exists_reachable_degree_lt_three_induce_compl hconn hreg
              ⟨x, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx_inX)⟩)
            ?_
          · dsimp only [L₂]
            by_cases huq : u.1 = q
            · simp only [huq, ↓reduceIte]
              have h2 := degree_induce_compl_le_two hreg (Y := X₂) u
                (Finset.mem_insert_self p X₁) (huq ▸ hpq.symm)
              exact h2.trans (by decide)
            · simp only [huq, ↓reduceIte]
              by_cases hum : u.1 = y'' ∨ u.1 = w₀
              · simp only [hum, ↓reduceIte]
                have h2 : H₂.degree u ≤ 2 := by
                  rcases hum with hy | hw
                  · exact degree_induce_compl_le_two hreg (Y := X₂) u
                      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy'_inX))
                      (hy ▸ hy'y''.symm)
                  · exact degree_induce_compl_le_two hreg (Y := X₂) u
                      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx''_inX)) (hw ▸ hw₀x'')
                exact h2.trans (by decide)
              · simp only [hum, ↓reduceIte]
                have h3 := degree_induce_compl_le_three hreg (Y := X₂) u
                exact h3.trans (by decide)
          · let m : V := if p = y'' then w₀ else y''
            have hsub : (Finset.univ.filter fun u : ((X₂ : Set V)ᶜ : Set V) ↦
                (L₂ u).card = 2).image Subtype.val ⊆ {q, m} := by
              intro w hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
              have hc := (Finset.mem_filter.mp hu).2; dsimp only [L₂] at hc
              by_cases huq : u.1 = q
              · rw [huq]; exact Finset.mem_insert_self q _
              · simp only [huq, ↓reduceIte] at hc
                by_cases hum : u.1 = y'' ∨ u.1 = w₀
                · refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ?_)
                  have hup : u.1 ≠ p := fun h ↦ u.2 (h ▸ Finset.mem_insert_self p X₁)
                  dsimp only [m]
                  rcases hp_mw with hpy | hpw <;> rcases hum with huy | huw
                  · exact (hup (huy.trans hpy.symm)).elim
                  · simp [hpy, huw]
                  · by_cases hpy' : p = y''
                    · exact (hup (huy.trans hpy'.symm)).elim
                    · simp [hpy', huy]
                  · exact (hup (huw.trans hpw.symm)).elim
                · simp only [hum, ↓reduceIte] at hc; exact absurd hc (by decide)
            have hle := (Finset.card_le_card hsub).trans (Finset.card_le_two)
            rwa [Finset.card_image_of_injective _ Subtype.val_injective] at hle
        obtain ⟨c₂, hc₂⟩ := hH₂_col
        obtain ⟨c₁, hc₁, hp1, h01⟩ := lift2 c₂
          (fun u ↦ by
            have hm := hc₂ u; dsimp only [L₂] at hm
            split_ifs at hm
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; omega
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; omega
            · exact hm)
          (fun u hu ↦ by
            have hm := hc₂ u; dsimp only [L₂] at hm; simp only [hu, ↓reduceIte] at hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega)
          (fun u hu ↦ by
            have hm := hc₂ u; dsimp only [L₂] at hm
            have huq : u.1 ≠ q := fun h ↦ hq_peel ⟨h ▸ u.2, h ▸ hu⟩
            simp only [huq, hu, ↓reduceIte] at hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega)
        exact lift1 c₁ hc₁ hp1 h01
    · -- Subbranch 2a: p ≠ y'' and p ≠ w₀! Apply hasListColoring_of_size2_unique_diff on H₁!
      push Not at hp_mw
      let L₁ : ((X₁ : Set V)ᶜ : Set V) → Finset ℕ := fun u ↦
        if u.1 = p then {0, 2} else if u.1 = y'' ∨ u.1 = w₀ then {1, 2} else {0, 1, 2}
      let A₁ : Finset ((X₁ : Set V)ᶜ : Set V) :=
        Finset.univ.filter fun u ↦ u.1 = y'' ∨ u.1 = w₀
      have hA₁_le : A₁.card ≤ 2 := by
        have hsub : A₁.image Subtype.val ⊆ {y'', w₀} := by
          intro w hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
          rcases (Finset.mem_filter.mp hu).2 with rfl | rfl <;> simp
        have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
        rwa [Finset.card_image_of_injective _ Subtype.val_injective] at hle
      have hH₁_col : H₁.HasListColoring L₁ := by
        refine hasListColoring_of_size2_unique_diff
          (fun u ↦ degree_induce_compl_le_three hreg u)
          (fun u ↦ ?_) (fun u ↦ by dsimp only [L₁]; split_ifs <;> decide)
          (exists_reachable_degree_lt_three_induce_compl hconn hreg
            ⟨x, Finset.mem_insert_of_mem hx_inX⟩)
          ⟨p, hpX₁⟩ A₁ (by omega) ?_ ?_ (by intro ⟨h3, _⟩; omega)
        · dsimp only [L₁]
          by_cases hup : u.1 = p
          · simp only [hup, ↓reduceIte]
            have h2 := degree_induce_compl_le_two hreg (Y := X₁) u
              (Finset.mem_insert_self z' X) (hup ▸ hz'p.symm)
            exact h2.trans (by decide)
          · simp only [hup, ↓reduceIte]
            by_cases hum : u.1 = y'' ∨ u.1 = w₀
            · simp only [hum, ↓reduceIte]
              have h2 : H₁.degree u ≤ 2 := by
                rcases hum with hy | hw
                · exact degree_induce_compl_le_two hreg (Y := X₁) u
                    (Finset.mem_insert_of_mem hy'_inX) (hy ▸ hy'y''.symm)
                · exact degree_induce_compl_le_two hreg (Y := X₁) u
                    (Finset.mem_insert_of_mem hx''_inX) (hw ▸ hw₀x'')
              exact h2.trans (by decide)
            · simp only [hum, ↓reduceIte]
              have h3 := degree_induce_compl_le_three hreg (Y := X₁) u
              exact h3.trans (by decide)
        · intro u h2; dsimp only [L₁] at h2
          by_cases hup : u.1 = p
          · exact Or.inl (Subtype.ext hup)
          · simp only [hup, ↓reduceIte] at h2
            by_cases hum : u.1 = y'' ∨ u.1 = w₀
            · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hum⟩)
            · simp only [hum, ↓reduceIte] at h2; exact absurd h2 (by decide)
        · intro u huA hun
          have hup : u.1 ≠ p := fun h ↦ hun (Subtype.ext h)
          have hum := (Finset.mem_filter.mp huA).2
          dsimp only [L₁]; simp only [hup, hum, ↓reduceIte]; decide
      obtain ⟨c₁, hc₁⟩ := hH₁_col
      exact lift1 c₁
        (fun u ↦ by
          have hm := hc₁ u; dsimp only [L₁] at hm
          split_ifs at hm
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; omega
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; omega
          · exact hm)
        (by
          have hm := hc₁ ⟨p, hpX₁⟩; dsimp only [L₁] at hm; simp only [↓reduceIte] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega)
        (fun u hu ↦ by
          have hm := hc₁ u; dsimp only [L₁] at hm
          have hup : u.1 ≠ p := by
            rcases hu with rfl | rfl <;> [exact hp_mw.1.symm; exact hp_mw.2.symm]
          simp only [hup, hu, ↓reduceIte] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega)
  · -- Branch 1: ¬ G.Adj z' x'', no degree-1 vertex!
    let L : ((X : Set V)ᶜ : Set V) → Finset ℕ := fun u ↦
      if u.1 = z' then {0, 1} else if u.1 = y'' ∨ G.Adj u.1 x'' then {1, 2} else {0, 1, 2}
    let A : Finset ((X : Set V)ᶜ : Set V) :=
      Finset.univ.filter fun u ↦ u.1 = y'' ∨ G.Adj u.1 x''
    have hA_sub : A.image Subtype.val ⊆ insert y'' Wx := by
      intro w hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      rcases (Finset.mem_filter.mp hu).2 with huy | hux''
      · rw [huy]; exact Finset.mem_insert_self y'' Wx
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨fun h ↦ u.2 (h ▸ by simp [X]), (mem_neighborFinset G _ _).mpr hux''.symm⟩)
    have hA_le : A.card ≤ 3 := by
      rw [← Finset.card_image_of_injective A Subtype.val_injective]
      exact (Finset.card_le_card hA_sub).trans ((Finset.card_insert_le _ _).trans (by omega))
    have hH_col : H.HasListColoring L := by
      refine hasListColoring_of_size2_unique_diff
        (fun u ↦ degree_induce_compl_le_three hreg u)
        (fun u ↦ ?_) (fun u ↦ by dsimp only [L]; split_ifs <;> decide)
        (exists_reachable_degree_lt_three_induce_compl hconn hreg ⟨x, hx_inX⟩)
        ⟨z', hX_ne_z'⟩ A hA_le ?_ ?_ ?_
      · dsimp only [L]
        by_cases huz : u.1 = z'
        · simp only [huz, ↓reduceIte]
          have h2 := degree_induce_compl_le_two hreg (Y := X) u hz_inX (huz ▸ hzz'.symm)
          exact h2.trans (by decide)
        · simp only [huz, ↓reduceIte]
          by_cases hum : u.1 = y'' ∨ G.Adj u.1 x''
          · simp only [hum, ↓reduceIte]
            have h2 : H.degree u ≤ 2 := by
              rcases hum with hy | hx
              · exact degree_induce_compl_le_two hreg (Y := X) u hy'_inX (hy ▸ hy'y''.symm)
              · exact degree_induce_compl_le_two hreg (Y := X) u hx''_inX hx
            exact h2.trans (by decide)
          · simp only [hum, ↓reduceIte]
            have h3 := degree_induce_compl_le_three hreg (Y := X) u
            exact h3.trans (by decide)
      · intro u h2; dsimp only [L] at h2
        by_cases huz : u.1 = z'
        · exact Or.inl (Subtype.ext huz)
        · simp only [huz, ↓reduceIte] at h2
          by_cases hum : u.1 = y'' ∨ G.Adj u.1 x''
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hum⟩)
          · simp only [hum, ↓reduceIte] at h2; exact absurd h2 (by decide)
      · intro u huA hun
        have huz : u.1 ≠ z' := fun h ↦ hun (Subtype.ext h)
        have hum := (Finset.mem_filter.mp huA).2
        dsimp only [L]; simp only [huz, hum, ↓reduceIte]; decide
      · rintro ⟨hA3, hK3⟩
        have himg_eq : A.image Subtype.val = insert y'' Wx := by
          refine Finset.eq_of_subset_of_card_le hA_sub ?_
          rw [Finset.card_image_of_injective A Subtype.val_injective, hA3]
          exact (Finset.card_insert_le _ _).trans (by omega)
        obtain ⟨w₁, hw₁, w₂, hw₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < Wx.card)
        have hy''_notWx : y'' ∉ Wx := fun hm ↦ by
          have hcard := Finset.card_insert_of_mem hm
          rw [← himg_eq, Finset.card_image_of_injective A Subtype.val_injective, hA3, hWx_card]
            at hcard
          omega
        obtain ⟨k₁, hk₁A, hk₁⟩ := Finset.mem_image.mp (himg_eq.symm ▸ Finset.mem_insert_of_mem hw₁)
        obtain ⟨k₂, hk₂A, hk₂⟩ := Finset.mem_image.mp (himg_eq.symm ▸ Finset.mem_insert_of_mem hw₂)
        obtain ⟨ky, hkyA, hky⟩ := Finset.mem_image.mp (himg_eq.symm ▸ Finset.mem_insert_self y'' Wx)
        have hx''y'' : x'' ≠ y'' := fun h ↦ hX_ne_y'' (h ▸ hx''_inX)
        have hk12 : k₁ ≠ k₂ := fun h ↦ h12 (hk₁.symm.trans ((congrArg Subtype.val h).trans hk₂))
        have hky1 : ky ≠ k₁ := fun h ↦
          hy''_notWx ((hky.symm.trans ((congrArg Subtype.val h).trans hk₁)).symm ▸ hw₁)
        have hky2 : ky ≠ k₂ := fun h ↦
          hy''_notWx ((hky.symm.trans ((congrArg Subtype.val h).trans hk₂)).symm ▸ hw₂)
        exact hdiam x'' y'' w₁ w₂ hx''y''
          (hk₁ ▸ hk₂ ▸ hK3 k₁ hk₁A k₂ hk₂A hk12)
          ((mem_neighborFinset G _ _).mp (Finset.mem_of_mem_erase hw₁))
          ((mem_neighborFinset G _ _).mp (Finset.mem_of_mem_erase hw₂))
          (hky ▸ hk₁ ▸ hK3 ky hkyA k₁ hk₁A hky1)
          (hky ▸ hk₂ ▸ hK3 ky hkyA k₂ hk₂A hky2)
    obtain ⟨cH, hcH⟩ := hH_col
    refine ⟨cH, fun u ↦ ?_, ?_, ?_, fun u hu ↦ ?_⟩
    · have hm := hcH u; dsimp only [L] at hm
      split_ifs at hm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; omega
      · exact hm
    · have hm := hcH ⟨z', hX_ne_z'⟩; dsimp only [L] at hm; simp only [↓reduceIte] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
    · have hm := hcH ⟨y'', hX_ne_y''⟩; dsimp only [L] at hm
      simp only [hz'y''.symm, true_or, ↓reduceIte] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
    · have hm := hcH u; dsimp only [L] at hm
      have huz : u.1 ≠ z' := fun h ↦ hzx'' (h ▸ hu)
      simp only [huz, hu, or_true, ↓reduceIte] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega

private lemma isListSwappable_triangle_adj_xy'_indep_z' [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 3)
    (hdiam : ∀ u v a b, u ≠ v → G.Adj a b → G.Adj u a → G.Adj u b →
      G.Adj v a → G.Adj v b → False)
    {x y z x' y' z' x'' : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hxx' : G.Adj x x') (hyy' : G.Adj y y') (hzz' : G.Adj z z')
    (hx'y : x' ≠ y) (hx'z : x' ≠ z) (hy'x : y' ≠ x) (hy'z : y' ≠ z)
    (hz'x : z' ≠ x) (hz'y : z' ≠ y)
    (hx'y' : G.Adj x' y') (hx'z' : ¬ G.Adj x' z') (hy'z' : ¬ G.Adj y' z')
    (hx'x'' : G.Adj x' x'') (hx''x : x'' ≠ x) (hx''y' : x'' ≠ y')
    (hNx : G.neighborFinset x = {y, z, x'}) (hNy : G.neighborFinset y = {x, z, y'})
    (hNz : G.neighborFinset z = {x, y, z'}) (hNx' : G.neighborFinset x' = {x, y', x''})
    (hc1 : (G.induce ({x', y}ᶜ : Set V)).Connected)
    (hc2 : (G.induce ({x', z}ᶜ : Set V)).Connected) :
    G.IsListSwappable (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := by
  classical
  obtain ⟨hx'y'ne, hx'z'ne, hy'z'ne, hnx'y, hnx'z, hny'x, hny'z, hnz'x, hnz'y⟩ :=
    triangle_ext_props hdiam hxy hxz hyz hxx' hyy' hzz' hx'y hx'z hy'x hy'z hz'x hz'y
  have hsing_conn : ∀ v : V, (G.induce ({v} : Set V)).Connected := fun v ↦ by
    have : Nonempty ({v} : Set V) := ⟨⟨v, rfl⟩⟩
    exact Connected.mk fun a b ↦ by
      have : a = b := Subtype.ext (a.2.trans b.2.symm)
      subst this; exact Reachable.refl _
  obtain ⟨y'', hy'y'', hy''y, hy''x', hNy'⟩ :=
    third_neighbor_of_cubic hreg hyy'.symm hx'y'.symm hx'y.symm
  let X : Finset V := {x, y, z, x', y', x''}
  have hx''y : x'' ≠ y := fun h ↦ hnx'y (h ▸ hx'x'')
  have hx''z : x'' ≠ z := fun h ↦ hnx'z (h ▸ hx'x'')
  have hx''z' : x'' ≠ z' := fun h ↦ hx'z' (h ▸ hx'x'')
  have hz'X : z' ∉ X := by
    simp [X, hz'x, hz'y, hzz'.ne', hx'z'ne.symm, hy'z'ne.symm, hx''z'.symm]
  by_cases hy'x'' : G.Adj y' x''
  · -- Subcase 5a.1(4): {x', y', x''} is a triangle (y'' = x'')!
    have hNy'_eq : G.neighborFinset y' = {y, x', x''} := by
      have hm : x'' ∈ ({y, x', y''} : Finset V) := hNy' ▸ (mem_neighborFinset G _ _).mpr hy'x''
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact (hx''y h).elim
      · exact (hx'x''.ne' h).elim
      · rw [h]; exact hNy'
    obtain ⟨w, hx''w, hwx', hwy', hNx''⟩ :=
      third_neighbor_of_cubic hreg hx'x''.symm hy'x''.symm hx'y'ne
    have hwX : w ∉ X := by
      simp only [X, Finset.mem_insert, Finset.mem_singleton]; push Not
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, hwx', hwy', hx''w.ne'⟩
      · have hm : x'' ∈ ({y, z, x'} : Finset V) :=
          hNx ▸ (mem_neighborFinset G _ _).mpr (h ▸ hx''w.symm)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact hx''y rfl
        · exact hx''z rfl
        · exact hx'x''.ne' rfl
      · have hm : x'' ∈ ({x, z, y'} : Finset V) :=
          hNy ▸ (mem_neighborFinset G _ _).mpr (h ▸ hx''w.symm)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact hx''x rfl
        · exact hx''z rfl
        · exact hx''y' rfl
      · have hm : x'' ∈ ({x, y, z'} : Finset V) :=
          hNz ▸ (mem_neighborFinset G _ _).mpr (h ▸ hx''w.symm)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact hx''x rfl
        · exact hx''y rfl
        · exact hx''z' rfl
    obtain ⟨c₀, hc₀⟩ := hasListColoring_const_three_induce_compl hconn hreg
      (X := (X : Set V)) ⟨x, by simp [X]⟩
    let a := c₀ ⟨z', hz'X⟩
    let b := c₀ ⟨w, hwX⟩
    obtain ⟨p, q, hp, hq, hpa, hpb, hqa, hqp⟩ :=
      exists_pq_avoiding (hc₀ ⟨z', hz'X⟩) (hc₀ ⟨w, hwX⟩)
    -- c₁ = (x:a, y:q, z:p, x':q, y':a, x'':p), swap (p, q) on {y, z}!
    let f : V → ℕ := fun v ↦
      if hv : v ∈ X then
        if v = x then a else if v = y then q else if v = z then p
        else if v = x' then q else if v = y' then a else p
      else c₀ ⟨v, hv⟩
    have hfx : f x = a := by simp [f, X]
    have hfy : f y = q := by simp [f, X, hxy.ne']
    have hfz : f z = p := by simp [f, X, hxz.ne', hyz.ne']
    have hfx' : f x' = q := by simp [f, X, hxx'.ne', hx'y, hx'z]
    have hfy' : f y' = a := by simp [f, X, hy'x, hyy'.ne', hy'z, hx'y'ne.symm]
    have hfx'' : f x'' = p := by simp [f, X, hx''x, hx''y, hx''z, hx'x''.ne', hx''y']
    have hfout : ∀ (v : V) (hv : v ∉ X), f v = c₀ ⟨v, hv⟩ := fun v hv ↦ by
      dsimp only [f]; simp only [hv, ↓reduceDIte]
    have hval : ∀ {u v : V}, G.Adj u v → f u ≠ f v := by
      intro u v huv
      have hcross : ∀ (s t : V), s ∈ X → t ∉ X → G.Adj s t → f s ≠ f t := by
        intro s t hs ht hst; rw [hfout t ht]
        simp only [X, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
        · have hm : t ∈ ({y, z, x'} : Finset V) := hNx ▸ (mem_neighborFinset G _ _).mpr hst
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> exact (ht (by simp [X])).elim
        · have hm : t ∈ ({x, z, y'} : Finset V) := hNy ▸ (mem_neighborFinset G _ _).mpr hst
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> exact (ht (by simp [X])).elim
        · have hm : t ∈ ({x, y, z'} : Finset V) := hNz ▸ (mem_neighborFinset G _ _).mpr hst
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact (ht (by simp [X])).elim
          · exact (ht (by simp [X])).elim
          · rw [hfz]; exact hpa
        · have hm : t ∈ ({x, y', x''} : Finset V) := hNx' ▸ (mem_neighborFinset G _ _).mpr hst
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> exact (ht (by simp [X])).elim
        · have hm : t ∈ ({y, x', x''} : Finset V) :=
            hNy'_eq ▸ (mem_neighborFinset G _ _).mpr hst
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> exact (ht (by simp [X])).elim
        · have hm : t ∈ ({x', y', w} : Finset V) := hNx'' ▸ (mem_neighborFinset G _ _).mpr hst
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact (ht (by simp [X])).elim
          · exact (ht (by simp [X])).elim
          · rw [hfx'']; exact hpb
      have hnx''x : ¬ G.Adj x'' x := fun h ↦ by
        have hm : x'' ∈ ({y, z, x'} : Finset V) := hNx ▸ (mem_neighborFinset G _ _).mpr h.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> [exact hx''y rfl; exact hx''z rfl; exact hx'x''.ne' rfl]
      have hnx''y : ¬ G.Adj x'' y := fun h ↦ by
        have hm : x'' ∈ ({x, z, y'} : Finset V) := hNy ▸ (mem_neighborFinset G _ _).mpr h.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> [exact hx''x rfl; exact hx''z rfl; exact hx''y' rfl]
      have hnx''z : ¬ G.Adj x'' z := fun h ↦ by
        have hm : x'' ∈ ({x, y, z'} : Finset V) := hNz ▸ (mem_neighborFinset G _ _).mpr h.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> [exact hx''x rfl; exact hx''y rfl; exact hx''z' rfl]
      by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
      · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact (huv.ne rfl).elim
          | exact (hnx'y huv).elim | exact (hnx'y huv.symm).elim
          | exact (hnx'z huv).elim | exact (hnx'z huv.symm).elim
          | exact (hny'x huv).elim | exact (hny'x huv.symm).elim
          | exact (hny'z huv).elim | exact (hny'z huv.symm).elim
          | exact (hnx''x huv).elim | exact (hnx''x huv.symm).elim
          | exact (hnx''y huv).elim | exact (hnx''y huv.symm).elim
          | exact (hnx''z huv).elim | exact (hnx''z huv.symm).elim
          | (rw [hfx, hfy]; exact hqa.symm) | (rw [hfy, hfx]; exact hqa)
          | (rw [hfx, hfz]; exact hpa.symm) | (rw [hfz, hfx]; exact hpa)
          | (rw [hfy, hfz]; exact hqp) | (rw [hfz, hfy]; exact hqp.symm)
          | (rw [hfx, hfx']; exact hqa.symm) | (rw [hfx', hfx]; exact hqa)
          | (rw [hfy, hfy']; exact hqa) | (rw [hfy', hfy]; exact hqa.symm)
          | (rw [hfx', hfy']; exact hqa) | (rw [hfy', hfx']; exact hqa.symm)
          | (rw [hfx', hfx'']; exact hqp) | (rw [hfx'', hfx']; exact hqp.symm)
          | (rw [hfy', hfx'']; exact hpa.symm) | (rw [hfx'', hfy']; exact hpa)
      · exact hcross u v hu hv huv
      · exact (hcross v u hv hu huv.symm).symm
      · rw [hfout u hu, hfout v hv]
        exact c₀.valid (show (G.induce ((X : Set V)ᶜ)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
    let c₁ : G.Coloring ℕ := Coloring.mk f hval
    have hc₁ : c₁.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := fun v ↦ by
      change f v ∈ ({0, 1, 2} : Finset ℕ)
      by_cases hv : v ∈ X
      · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hfx ▸ hc₀ ⟨z', hz'X⟩
        · exact hfy ▸ hq
        · exact hfz ▸ hp
        · exact hfx' ▸ hq
        · exact hfy' ▸ hc₀ ⟨z', hz'X⟩
        · exact hfx'' ▸ hp
      · rw [hfout v hv]; exact hc₀ ⟨v, hv⟩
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
      (fun v hv ↦ by rcases hv with rfl | rfl; exacts [Or.inr hfy, Or.inl hfz])
      (fun v hv w hvw hw ↦ by
        have hca : c₁ w = a := by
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
            · rw [h]; exact hfout z' hz'X
        exact ⟨hca ▸ hpa.symm, hca ▸ hqa.symm⟩)
    exact isListSwappable_const_three_of_triangle_jump hreg hxy hxz hyz hxx' hx'y hx'z
      hnx'y hnx'z hc1 hc2 hc₁ hc₂ (hfx'.trans hfy.symm)
      (by rw [hout x' (by simp [hx'y, hx'z]), show c₁ x' = q from hfx', hin z (by simp),
        show c₁ z = p from hfz, Equiv.swap_apply_left]) hj
  · -- Subcase 5a.1(5): ¬ G.Adj y' x'', use forced-vertex peeling helper!
    have hy''X : y'' ∉ X := by
      simp only [X, Finset.mem_insert, Finset.mem_singleton]; push Not
      exact ⟨fun h ↦ hny'x (h ▸ hy'y''), hy''y, fun h ↦ hny'z (h ▸ hy'y''), hy''x', hy'y''.ne',
        fun h ↦ hy'x'' (h ▸ hy'y'')⟩
    have hnx''x : ¬ G.Adj x'' x := fun h ↦ by
      have hm : x'' ∈ ({y, z, x'} : Finset V) := hNx ▸ (mem_neighborFinset G _ _).mpr h.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> [exact hx''y rfl; exact hx''z rfl; exact hx'x''.ne' rfl]
    have hnx''y : ¬ G.Adj x'' y := fun h ↦ by
      have hm : x'' ∈ ({x, z, y'} : Finset V) := hNy ▸ (mem_neighborFinset G _ _).mpr h.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> [exact hx''x rfl; exact hx''z rfl; exact hx''y' rfl]
    have hnx''z : ¬ G.Adj x'' z := fun h ↦ by
      have hm : x'' ∈ ({x, y, z'} : Finset V) := hNz ▸ (mem_neighborFinset G _ _).mpr h.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> [exact hx''x rfl; exact hx''y rfl; exact hx''z' rfl]
    have hWx_out : ∀ w ∈ (G.neighborFinset x'').erase x', w ∉ X := fun w hw ↦ by
      obtain ⟨hwx', hwx''⟩ := Finset.mem_erase.mp hw
      have hadj := (mem_neighborFinset G _ _).mp hwx''
      simp only [X, Finset.mem_insert, Finset.mem_singleton]; push Not
      exact ⟨fun h ↦ hnx''x (h ▸ hadj), fun h ↦ hnx''y (h ▸ hadj), fun h ↦ hnx''z (h ▸ hadj),
        hwx', fun h ↦ hy'x'' (h ▸ hadj).symm, hadj.ne'⟩
    obtain ⟨cH, hcH, hz'2, hy''0, hx''0⟩ :=
      exists_peeling_coloring_subcase5 hconn hreg hdiam hzz' hy'y'' hx'x'' hx'z' hy'z'
        hnz'x hnz'y hx''z.symm hz'X hy''X hWx_out
    -- c₁ = (x:0, y:1, z:2, x':1, y':0, x'':0), swap (1, 2) on {x'}!
    let f : V → ℕ := fun v ↦
      if hv : v ∈ X then
        if v = x then 0 else if v = y then 1 else if v = z then 2
        else if v = x' then 1 else if v = y' then 0 else 0
      else cH ⟨v, hv⟩
    have hfx : f x = 0 := by simp [f, X]
    have hfy : f y = 1 := by simp [f, X, hxy.ne']
    have hfz : f z = 2 := by simp [f, X, hxz.ne', hyz.ne']
    have hfx' : f x' = 1 := by simp [f, X, hxx'.ne', hx'y, hx'z]
    have hfy' : f y' = 0 := by simp [f, X, hy'x, hyy'.ne', hy'z, hx'y'ne.symm]
    have hfx'' : f x'' = 0 := by simp [f, X, hx''x, hx''y, hx''z, hx'x''.ne', hx''y']
    have hfout : ∀ (v : V) (hv : v ∉ X), f v = cH ⟨v, hv⟩ := fun v hv ↦ by
      dsimp only [f]; simp only [hv, ↓reduceDIte]
    have hval : ∀ {u v : V}, G.Adj u v → f u ≠ f v := by
      intro u v huv
      have hcross : ∀ (s t : V), s ∈ X → t ∉ X → G.Adj s t → f s ≠ f t := by
        intro s t hs ht hst; rw [hfout t ht]
        simp only [X, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
        · have hm : t ∈ ({y, z, x'} : Finset V) := hNx ▸ (mem_neighborFinset G _ _).mpr hst
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> exact (ht (by simp [X])).elim
        · have hm : t ∈ ({x, z, y'} : Finset V) := hNy ▸ (mem_neighborFinset G _ _).mpr hst
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> exact (ht (by simp [X])).elim
        · have hm : t ∈ ({x, y, z'} : Finset V) := hNz ▸ (mem_neighborFinset G _ _).mpr hst
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact (ht (by simp [X])).elim
          · exact (ht (by simp [X])).elim
          · rw [hfz]; exact hz'2.symm
        · have hm : t ∈ ({x, y', x''} : Finset V) := hNx' ▸ (mem_neighborFinset G _ _).mpr hst
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> exact (ht (by simp [X])).elim
        · have hm : t ∈ ({y, x', y''} : Finset V) := hNy' ▸ (mem_neighborFinset G _ _).mpr hst
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact (ht (by simp [X])).elim
          · exact (ht (by simp [X])).elim
          · rw [hfy']; exact hy''0.symm
        · rw [hfx'']; exact (hx''0 ⟨t, ht⟩ hst.symm).symm
      by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
      · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact (huv.ne rfl).elim
          | exact (hnx'y huv).elim | exact (hnx'y huv.symm).elim
          | exact (hnx'z huv).elim | exact (hnx'z huv.symm).elim
          | exact (hny'x huv).elim | exact (hny'x huv.symm).elim
          | exact (hny'z huv).elim | exact (hny'z huv.symm).elim
          | exact (hnx''x huv).elim | exact (hnx''x huv.symm).elim
          | exact (hnx''y huv).elim | exact (hnx''y huv.symm).elim
          | exact (hnx''z huv).elim | exact (hnx''z huv.symm).elim
          | exact (hy'x'' huv).elim | exact (hy'x'' huv.symm).elim
          | (rw [hfx, hfy]; decide)
          | (rw [hfx, hfz]; decide)
          | (rw [hfy, hfz]; decide)
          | (rw [hfx, hfx']; decide)
          | (rw [hfy, hfy']; decide)
          | (rw [hfx', hfy']; decide)
          | (rw [hfx', hfx'']; decide)
      · exact hcross u v hu hv huv
      · exact (hcross v u hv hu huv.symm).symm
      · rw [hfout u hu, hfout v hv]
        exact cH.valid (show (G.induce ((X : Set V)ᶜ)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
    let c₁ : G.Coloring ℕ := Coloring.mk f hval
    have hc₁ : c₁.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := fun v ↦ by
      change f v ∈ ({0, 1, 2} : Finset ℕ)
      by_cases hv : v ∈ X
      · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with h | h | h | h | h | h
        · rw [h, hfx]; decide
        · rw [h, hfy]; decide
        · rw [h, hfz]; decide
        · rw [h, hfx']; decide
        · rw [h, hfy']; decide
        · rw [h, hfx'']; decide
      · rw [hfout v hv]; exact hcH ⟨v, hv⟩
    obtain ⟨c₂, hc₂, hj, hin, hout⟩ := listKempeEquiv_of_swap_closed_set hc₁
      (by decide : (1 : ℕ) ∈ ({0, 1, 2} : Finset ℕ))
      (by decide : (2 : ℕ) ∈ ({0, 1, 2} : Finset ℕ))
      (S := {x'}) (u₀ := x') rfl (hsing_conn x')
      (fun v hv ↦ Or.inl (by rw [hv]; exact hfx'))
      (fun v hv w hvw hw ↦ by
        have hm : w ∈ ({x, y', x''} : Finset V) :=
          hNx' ▸ (mem_neighborFinset G _ _).mpr (hv ▸ hvw)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        have hc0 : c₁ w = 0 := by
          rcases hm with h | h | h
          · rw [h]; exact hfx
          · rw [h]; exact hfy'
          · rw [h]; exact hfx''
        exact ⟨by omega, by omega⟩)
    exact isListSwappable_const_three_of_triangle_jump hreg hxy hxz hyz hxx' hx'y hx'z
      hnx'y hnx'z hc1 hc2 hc₁ hc₂ (hfx'.trans hfy.symm)
      (by rw [hin x' rfl, show c₁ x' = 1 from hfx', Equiv.swap_apply_left, hout z hx'z.symm,
        show c₁ z = 2 from hfz]) hj


/-! ### 3. Main Theorem for Step 5a.1 (`G.Adj x' y'`) -/

/-- **Triangle-in-side Step 5a.1**: if `{x, y, z}` is a triangle with external neighbors
`x', y', z'` such that `G.Adj x' y'`, both `G - {x', y}` and `G - {x', z}` are connected, and
`G` is not isomorphic to the `3`-prism `K_2 □ K_3`, then `G` is `{0, 1, 2}`-list swappable. -/
theorem isListSwappable_const_three_of_triangle_adj_xy' [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 3)
    (hdiam : ∀ u v a b, u ≠ v → G.Adj a b → G.Adj u a → G.Adj u b →
      G.Adj v a → G.Adj v b → False)
    (hprism : IsEmpty (G ≃g ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3)))))
    {x y z x' y' z' : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hxx' : G.Adj x x') (hyy' : G.Adj y y') (hzz' : G.Adj z z')
    (hx'y : x' ≠ y) (hx'z : x' ≠ z) (hy'x : y' ≠ x) (hy'z : y' ≠ z)
    (hz'x : z' ≠ x) (hz'y : z' ≠ y)
    (hx'y' : G.Adj x' y')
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
    rcases hm with h | h | rfl
    · exact (hx'y h).elim
    · exact (hx'z h).elim
    · exact hN
  have hNy : G.neighborFinset y = {x, z, y'} := by
    obtain ⟨w, hyw, hwx, hwz, hN⟩ := third_neighbor_of_cubic hreg hxy.symm hyz hxz.ne
    have hm : y' ∈ ({x, z, w} : Finset V) := hN ▸ (mem_neighborFinset G _ _).mpr hyy'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | rfl
    · exact (hy'x h).elim
    · exact (hy'z h).elim
    · exact hN
  have hNz : G.neighborFinset z = {x, y, z'} := by
    obtain ⟨w, hzw, hwx, hwy, hN⟩ := third_neighbor_of_cubic hreg hxz.symm hyz.symm hxy.ne
    have hm : z' ∈ ({x, y, w} : Finset V) := hN ▸ (mem_neighborFinset G _ _).mpr hzz'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | rfl
    · exact (hz'x h).elim
    · exact (hz'y h).elim
    · exact hN
  -- Connectedness of any singleton set
  have hsing_conn : ∀ v : V, (G.induce ({v} : Set V)).Connected := fun v ↦ by
    have : Nonempty ({v} : Set V) := ⟨⟨v, rfl⟩⟩
    exact Connected.mk fun a b ↦ by
      have : a = b := Subtype.ext (a.2.trans b.2.symm)
      subst this; exact Reachable.refl _
  by_cases hx'z' : G.Adj x' z'
  · have hNx' : G.neighborFinset x' = {x, y', z'} := by
      obtain ⟨w, hxw, hwx, hwy', hN⟩ := third_neighbor_of_cubic hreg hxx'.symm hx'y' hy'x.symm
      have hm : z' ∈ ({x, y', w} : Finset V) := hN ▸ (mem_neighborFinset G _ _).mpr hx'z'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | rfl
      · exact (hz'x h).elim
      · exact (hy'z'ne.symm h).elim
      · exact hN
    by_cases hy'z' : G.Adj y' z'
    · -- Subcase 5a.1(1): G ≃g K_2 □ K_3, contradiction!
      have hNy' : G.neighborFinset y' = {y, x', z'} := by
        obtain ⟨w, hyw, hwy, hwx', hN⟩ :=
          third_neighbor_of_cubic hreg hyy'.symm hx'y'.symm hx'y.symm
        have hm : z' ∈ ({y, x', w} : Finset V) := hN ▸ (mem_neighborFinset G _ _).mpr hy'z'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | rfl
        · exact (hz'y h).elim
        · exact (hx'z'ne.symm h).elim
        · exact hN
      have hNz' : G.neighborFinset z' = {z, x', y'} := by
        obtain ⟨w, hzw, hwz, hwx', hN⟩ :=
          third_neighbor_of_cubic hreg hzz'.symm hx'z'.symm hx'z.symm
        have hm : y' ∈ ({z, x', w} : Finset V) := hN ▸ (mem_neighborFinset G _ _).mpr hy'z'.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | rfl
        · exact (hy'z h).elim
        · exact (hx'y'ne.symm h).elim
        · exact hN
      exact (false_of_triangle_prism hconn hprism hxy hxz hyz hxx' hyy' hzz' hx'y' hx'z' hy'z'
        hx'y hx'z hy'x hy'z hz'x hz'y hNx hNy hNz hNx' hNy' hNz').elim
    · -- Subcase 5a.1(2): G.Adj x' y', G.Adj x' z', ¬ G.Adj y' z'
      obtain ⟨y'', hy'y'', hy''y, hy''x', hNy'⟩ :=
        third_neighbor_of_cubic hreg hyy'.symm hx'y'.symm hx'y.symm
      obtain ⟨z'', hz'z'', hz''z, hz''x', hNz'⟩ :=
        third_neighbor_of_cubic hreg hzz'.symm hx'z'.symm hx'z.symm
      let X : Finset V := {x, y, z, x', y', z'}
      have hy''X : y'' ∉ X := by
        simp only [X, Finset.mem_insert, Finset.mem_singleton]; push Not
        exact ⟨fun h ↦ hny'x (h ▸ hy'y''), hy''y, fun h ↦ hny'z (h ▸ hy'y''), hy''x', hy'y''.ne',
          fun h ↦ hy'z' (h ▸ hy'y'')⟩
      have hz''X : z'' ∉ X := by
        simp only [X, Finset.mem_insert, Finset.mem_singleton]; push Not
        exact ⟨fun h ↦ hnz'x (h ▸ hz'z''), fun h ↦ hnz'y (h ▸ hz'z''), hz''z, hz''x',
          fun h ↦ hy'z' (h ▸ hz'z'').symm, hz'z''.ne'⟩
      obtain ⟨c₀, hc₀⟩ := hasListColoring_const_three_induce_compl hconn hreg
        (X := (X : Set V)) ⟨x, by simp [X]⟩
      let a := c₀ ⟨y'', hy''X⟩
      let b := c₀ ⟨z'', hz''X⟩
      have ha : a ∈ ({0, 1, 2} : Finset ℕ) := hc₀ ⟨y'', hy''X⟩
      have hb : b ∈ ({0, 1, 2} : Finset ℕ) := hc₀ ⟨z'', hz''X⟩
      -- Helper to extend c₀ to X = {x, y, z, x', y', z'}
      have mkCol : ∀ (cx cy cz cx' cy' cz' : ℕ),
          cx ∈ ({0, 1, 2} : Finset ℕ) → cy ∈ ({0, 1, 2} : Finset ℕ) →
          cz ∈ ({0, 1, 2} : Finset ℕ) → cx' ∈ ({0, 1, 2} : Finset ℕ) →
          cy' ∈ ({0, 1, 2} : Finset ℕ) → cz' ∈ ({0, 1, 2} : Finset ℕ) →
          cx ≠ cy → cx ≠ cz → cy ≠ cz → cx ≠ cx' → cy ≠ cy' → cz ≠ cz' →
          cx' ≠ cy' → cx' ≠ cz' → cy' ≠ a → cz' ≠ b →
          ∃ c : G.Coloring ℕ, c.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)) ∧
            c x = cx ∧ c y = cy ∧ c z = cz ∧ c x' = cx' ∧ c y' = cy' ∧ c z' = cz' ∧
            ∀ (v : V) (hv : v ∉ X), c v = c₀ ⟨v, hv⟩ := by
        intro cx cy cz cx' cy' cz' hcx hcy hcz hcx' hcy' hcz' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
        let f : V → ℕ := fun v ↦
          if hv : v ∈ X then
            if v = x then cx else if v = y then cy else if v = z then cz
            else if v = x' then cx' else if v = y' then cy' else cz'
          else c₀ ⟨v, hv⟩
        have hfx : f x = cx := by simp [f, X]
        have hfy : f y = cy := by simp [f, X, hxy.ne']
        have hfz : f z = cz := by simp [f, X, hxz.ne', hyz.ne']
        have hfx' : f x' = cx' := by simp [f, X, hxx'.ne', hx'y, hx'z]
        have hfy' : f y' = cy' := by simp [f, X, hy'x, hyy'.ne', hy'z, hx'y'ne.symm]
        have hfz' : f z' = cz' := by simp [f, X, hz'x, hz'y, hzz'.ne', hx'z'ne.symm, hy'z'ne.symm]
        have hfout : ∀ (v : V) (hv : v ∉ X), f v = c₀ ⟨v, hv⟩ := fun v hv ↦ by
          dsimp only [f]; simp only [hv, ↓reduceDIte]
        have hval : ∀ {u v : V}, G.Adj u v → f u ≠ f v := by
          intro u v huv
          have hcross : ∀ (s t : V), s ∈ X → t ∉ X → G.Adj s t → f s ≠ f t := by
            intro s t hs ht hst; rw [hfout t ht]
            simp only [X, Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
            · have hm : t ∈ ({y, z, x'} : Finset V) := hNx ▸ (mem_neighborFinset G _ _).mpr hst
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl <;> exact (ht (by simp [X])).elim
            · have hm : t ∈ ({x, z, y'} : Finset V) := hNy ▸ (mem_neighborFinset G _ _).mpr hst
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl <;> exact (ht (by simp [X])).elim
            · have hm : t ∈ ({x, y, z'} : Finset V) := hNz ▸ (mem_neighborFinset G _ _).mpr hst
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl <;> exact (ht (by simp [X])).elim
            · have hm : t ∈ ({x, y', z'} : Finset V) := hNx' ▸ (mem_neighborFinset G _ _).mpr hst
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl <;> exact (ht (by simp [X])).elim
            · have hm : t ∈ ({y, x', y''} : Finset V) := hNy' ▸ (mem_neighborFinset G _ _).mpr hst
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl
              · exact (ht (by simp [X])).elim
              · exact (ht (by simp [X])).elim
              · rw [hfy']; exact h9
            · have hm : t ∈ ({z, x', z''} : Finset V) := hNz' ▸ (mem_neighborFinset G _ _).mpr hst
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl
              · exact (ht (by simp [X])).elim
              · exact (ht (by simp [X])).elim
              · rw [hfz']; exact h10
          by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
          · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
              rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            all_goals first
              | exact (huv.ne rfl).elim
              | exact (hnx'y huv).elim | exact (hnx'y huv.symm).elim
              | exact (hnx'z huv).elim | exact (hnx'z huv.symm).elim
              | exact (hny'x huv).elim | exact (hny'x huv.symm).elim
              | exact (hny'z huv).elim | exact (hny'z huv.symm).elim
              | exact (hnz'x huv).elim | exact (hnz'x huv.symm).elim
              | exact (hnz'y huv).elim | exact (hnz'y huv.symm).elim
              | exact (hy'z' huv).elim | exact (hy'z' huv.symm).elim
              | (rw [hfx, hfy]; exact h1) | (rw [hfy, hfx]; exact h1.symm)
              | (rw [hfx, hfz]; exact h2) | (rw [hfz, hfx]; exact h2.symm)
              | (rw [hfy, hfz]; exact h3) | (rw [hfz, hfy]; exact h3.symm)
              | (rw [hfx, hfx']; exact h4) | (rw [hfx', hfx]; exact h4.symm)
              | (rw [hfy, hfy']; exact h5) | (rw [hfy', hfy]; exact h5.symm)
              | (rw [hfz, hfz']; exact h6) | (rw [hfz', hfz]; exact h6.symm)
              | (rw [hfx', hfy']; exact h7) | (rw [hfy', hfx']; exact h7.symm)
              | (rw [hfx', hfz']; exact h8) | (rw [hfz', hfx']; exact h8.symm)
          · exact hcross u v hu hv huv
          · exact (hcross v u hv hu huv.symm).symm
          · rw [hfout u hu, hfout v hv]
            exact c₀.valid (show (G.induce ((X : Set V)ᶜ)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
        refine ⟨Coloring.mk f hval, fun v ↦ ?_, hfx, hfy, hfz, hfx', hfy', hfz', hfout⟩
        change f v ∈ ({0, 1, 2} : Finset ℕ)
        by_cases hv : v ∈ X
        · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hfx ▸ hcx
          · exact hfy ▸ hcy
          · exact hfz ▸ hcz
          · exact hfx' ▸ hcx'
          · exact hfy' ▸ hcy'
          · exact hfz' ▸ hcz'
        · rw [hfout v hv]; exact hc₀ ⟨v, hv⟩
      by_cases hab : a = b
      · obtain ⟨p, q, hp, hq, hpa, hqa, hpq⟩ := exists_other_two_colors ha
        obtain ⟨c₁, hc₁, hx1, hy1, hz1, hx'1, hy'1, hz'1, hout1⟩ :=
          mkCol q a p a p q hq ha hp ha hp hq hqa hpq.symm hpa.symm hqa hpa.symm hpq
            hpa.symm hqa.symm hpa (hab ▸ hqa)
        -- Step 1: swap (p, q) on {y'} (neighbors y, x', y'' all have color a)
        obtain ⟨c₁', hc₁', hj1, hin1, hout1'⟩ := listKempeEquiv_of_swap_closed_set hc₁ hp hq
          (S := {y'}) (u₀ := y') rfl (hsing_conn y')
          (fun v hv ↦ Or.inl (hv ▸ hy'1))
          (fun v hv w hvw hw ↦ by
            have hm : w ∈ ({y, x', y''} : Finset V) :=
              hNy' ▸ (mem_neighborFinset G _ _).mpr (hv ▸ hvw)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            have hca : c₁ w = a := by
              rcases hm with h | h | h
              · rw [h]; exact hy1
              · rw [h]; exact hx'1
              · rw [h]; exact hout1 y'' hy''X
            exact ⟨hca ▸ hpa.symm, hca ▸ hqa.symm⟩)
        -- Step 2: swap (a, p) on {x'} (neighbors x, y', z' all have color q in c₁')
        obtain ⟨c₂, hc₂, hj2, hin2, hout2⟩ := listKempeEquiv_of_swap_closed_set hc₁' ha hp
          (S := {x'}) (u₀ := x') rfl (hsing_conn x')
          (fun v hv ↦ Or.inl (by rw [hv, hout1' x' hx'y'ne, hx'1]))
          (fun v hv w hvw hw ↦ by
            have hm : w ∈ ({x, y', z'} : Finset V) :=
              hNx' ▸ (mem_neighborFinset G _ _).mpr (hv ▸ hvw)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            have hcq : c₁' w = q := by
              rcases hm with h | h | h
              · rw [h, hout1' x hy'x.symm, hx1]
              · rw [h, hin1 y' rfl, hy'1, Equiv.swap_apply_left]
              · rw [h, hout1' z' hy'z'ne.symm, hz'1]
            exact ⟨hcq ▸ hqa, hcq ▸ hpq.symm⟩)
        exact isListSwappable_const_three_of_triangle_jump hreg hxy hxz hyz hxx' hx'y hx'z
          hnx'y hnx'z hc1 hc2 hc₁ hc₂ (hx'1.trans hy1.symm)
          (by rw [hin2 x' rfl, hout1' x' hx'y'ne, hx'1, Equiv.swap_apply_left,
            hout2 z hx'z.symm, hout1' z hy'z.symm, hz1])
          (hj1.trans hj2)
      · obtain ⟨r, hr, hra, hrb⟩ := exists_third_color ha hb hab
        obtain ⟨c₁, hc₁, hx1, hy1, hz1, hx'1, hy'1, hz'1, hout1⟩ :=
          mkCol r a b a r r hr ha hb ha hr hr hra hrb hab hra hra.symm hrb.symm
            hra.symm hra.symm hra hrb
        -- Swap (a, b) on {x'} (neighbors x, y', z' all have color r)
        obtain ⟨c₂, hc₂, hj, hin, hout⟩ := listKempeEquiv_of_swap_closed_set hc₁ ha hb
          (S := {x'}) (u₀ := x') rfl (hsing_conn x')
          (fun v hv ↦ Or.inl (hv ▸ hx'1))
          (fun v hv w hvw hw ↦ by
            have hm : w ∈ ({x, y', z'} : Finset V) :=
              hNx' ▸ (mem_neighborFinset G _ _).mpr (hv ▸ hvw)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            have hcr : c₁ w = r := by
              rcases hm with h | h | h <;> rw [h]
              · exact hx1
              · exact hy'1
              · exact hz'1
            exact ⟨hcr ▸ hra, hcr ▸ hrb⟩)
        exact isListSwappable_const_three_of_triangle_jump hreg hxy hxz hyz hxx' hx'y hx'z
          hnx'y hnx'z hc1 hc2 hc₁ hc₂ (hx'1.trans hy1.symm)
          (by rw [hin x' rfl, hx'1, Equiv.swap_apply_left, hout z hx'z.symm, hz1]) hj
  · -- ¬ G.Adj x' z'
    obtain ⟨x'', hx'x'', hx''x, hx''y', hNx'⟩ :=
      third_neighbor_of_cubic hreg hxx'.symm hx'y' hy'x.symm
    by_cases hy'z' : G.Adj y' z'
    · -- Subcase 5a.1(3): G.Adj x' y', ¬ G.Adj x' z', G.Adj y' z'
      have hNy' : G.neighborFinset y' = {y, x', z'} := by
        obtain ⟨w, hyw, hwy, hwx', hN⟩ :=
          third_neighbor_of_cubic hreg hyy'.symm hx'y'.symm hx'y.symm
        have hm : z' ∈ ({y, x', w} : Finset V) := hN ▸ (mem_neighborFinset G _ _).mpr hy'z'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | rfl
        · exact (hz'y h).elim
        · exact (hx'z'ne.symm h).elim
        · exact hN
      obtain ⟨z'', hz'z'', hz''z, hz''y', hNz'⟩ :=
        third_neighbor_of_cubic hreg hzz'.symm hy'z'.symm hy'z.symm
      let X : Finset V := {x, y, z, x', y', z'}
      have hx''X : x'' ∉ X := by
        simp only [X, Finset.mem_insert, Finset.mem_singleton]; push Not
        exact ⟨hx''x, fun h ↦ hnx'y (h ▸ hx'x''), fun h ↦ hnx'z (h ▸ hx'x''), hx'x''.ne', hx''y',
          fun h ↦ hx'z' (h ▸ hx'x'')⟩
      have hz''X : z'' ∉ X := by
        simp only [X, Finset.mem_insert, Finset.mem_singleton]; push Not
        exact ⟨fun h ↦ hnz'x (h ▸ hz'z''), fun h ↦ hnz'y (h ▸ hz'z''), hz''z,
          fun h ↦ hx'z' (h ▸ hz'z'').symm, hz''y', hz'z''.ne'⟩
      obtain ⟨c₀, hc₀⟩ := hasListColoring_const_three_induce_compl hconn hreg
        (X := (X : Set V)) ⟨x, by simp [X]⟩
      let a := c₀ ⟨x'', hx''X⟩
      let b := c₀ ⟨z'', hz''X⟩
      obtain ⟨p, q, hp, hq, hpa, hpb, hqa, hqp⟩ := exists_pq_avoiding (hc₀ ⟨x'', hx''X⟩)
        (hc₀ ⟨z'', hz''X⟩)
      -- c₁ = (x:a, y:p, z:q, x':p, y':a, z':p), swap (p, q) on {x'}!
      let f : V → ℕ := fun v ↦
        if hv : v ∈ X then
          if v = x then a else if v = y then p else if v = z then q
          else if v = x' then p else if v = y' then a else p
        else c₀ ⟨v, hv⟩
      have hfx : f x = a := by simp [f, X]
      have hfy : f y = p := by simp [f, X, hxy.ne']
      have hfz : f z = q := by simp [f, X, hxz.ne', hyz.ne']
      have hfx' : f x' = p := by simp [f, X, hxx'.ne', hx'y, hx'z]
      have hfy' : f y' = a := by simp [f, X, hy'x, hyy'.ne', hy'z, hx'y'ne.symm]
      have hfz' : f z' = p := by simp [f, X, hz'x, hz'y, hzz'.ne', hx'z'ne.symm, hy'z'ne.symm]
      have hfout : ∀ (v : V) (hv : v ∉ X), f v = c₀ ⟨v, hv⟩ := fun v hv ↦ by
        dsimp only [f]; simp only [hv, ↓reduceDIte]
      have hval : ∀ {u v : V}, G.Adj u v → f u ≠ f v := by
        intro u v huv
        have hcross : ∀ (s t : V), s ∈ X → t ∉ X → G.Adj s t → f s ≠ f t := by
          intro s t hs ht hst; rw [hfout t ht]
          simp only [X, Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
          · have hm : t ∈ ({y, z, x'} : Finset V) := hNx ▸ (mem_neighborFinset G _ _).mpr hst
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> exact (ht (by simp [X])).elim
          · have hm : t ∈ ({x, z, y'} : Finset V) := hNy ▸ (mem_neighborFinset G _ _).mpr hst
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> exact (ht (by simp [X])).elim
          · have hm : t ∈ ({x, y, z'} : Finset V) := hNz ▸ (mem_neighborFinset G _ _).mpr hst
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> exact (ht (by simp [X])).elim
          · have hm : t ∈ ({x, y', x''} : Finset V) := hNx' ▸ (mem_neighborFinset G _ _).mpr hst
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            · exact (ht (by simp [X])).elim
            · exact (ht (by simp [X])).elim
            · rw [hfx']; exact hpa
          · have hm : t ∈ ({y, x', z'} : Finset V) := hNy' ▸ (mem_neighborFinset G _ _).mpr hst
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> exact (ht (by simp [X])).elim
          · have hm : t ∈ ({z, y', z''} : Finset V) := hNz' ▸ (mem_neighborFinset G _ _).mpr hst
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            · exact (ht (by simp [X])).elim
            · exact (ht (by simp [X])).elim
            · rw [hfz']; exact hpb
        by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
        · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first
            | exact (huv.ne rfl).elim
            | exact (hnx'y huv).elim | exact (hnx'y huv.symm).elim
            | exact (hnx'z huv).elim | exact (hnx'z huv.symm).elim
            | exact (hny'x huv).elim | exact (hny'x huv.symm).elim
            | exact (hny'z huv).elim | exact (hny'z huv.symm).elim
            | exact (hnz'x huv).elim | exact (hnz'x huv.symm).elim
            | exact (hnz'y huv).elim | exact (hnz'y huv.symm).elim
            | exact (hx'z' huv).elim | exact (hx'z' huv.symm).elim
            | (rw [hfx, hfy]; exact hpa.symm) | (rw [hfy, hfx]; exact hpa)
            | (rw [hfx, hfz]; exact hqa.symm) | (rw [hfz, hfx]; exact hqa)
            | (rw [hfy, hfz]; exact hqp.symm) | (rw [hfz, hfy]; exact hqp)
            | (rw [hfx, hfx']; exact hpa.symm) | (rw [hfx', hfx]; exact hpa)
            | (rw [hfy, hfy']; exact hpa) | (rw [hfy', hfy]; exact hpa.symm)
            | (rw [hfz, hfz']; exact hqp) | (rw [hfz', hfz]; exact hqp.symm)
            | (rw [hfx', hfy']; exact hpa) | (rw [hfy', hfx']; exact hpa.symm)
            | (rw [hfy', hfz']; exact hpa.symm) | (rw [hfz', hfy']; exact hpa)
        · exact hcross u v hu hv huv
        · exact (hcross v u hv hu huv.symm).symm
        · rw [hfout u hu, hfout v hv]
          exact c₀.valid (show (G.induce ((X : Set V)ᶜ)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
      let c₁ : G.Coloring ℕ := Coloring.mk f hval
      have hc₁ : c₁.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := fun v ↦ by
        change f v ∈ ({0, 1, 2} : Finset ℕ)
        by_cases hv : v ∈ X
        · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hfx ▸ hc₀ ⟨x'', hx''X⟩
          · exact hfy ▸ hp
          · exact hfz ▸ hq
          · exact hfx' ▸ hp
          · exact hfy' ▸ hc₀ ⟨x'', hx''X⟩
          · exact hfz' ▸ hp
        · rw [hfout v hv]; exact hc₀ ⟨v, hv⟩
      obtain ⟨c₂, hc₂, hj, hin, hout⟩ := listKempeEquiv_of_swap_closed_set hc₁ hp hq
        (S := {x'}) (u₀ := x') rfl (hsing_conn x')
        (fun v hv ↦ Or.inl (by rw [hv]; exact hfx'))
        (fun v hv w hvw hw ↦ by
          have hm : w ∈ ({x, y', x''} : Finset V) :=
            hNx' ▸ (mem_neighborFinset G _ _).mpr (hv ▸ hvw)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          have hca : c₁ w = a := by
            rcases hm with h | h | h
            · rw [h]; exact hfx
            · rw [h]; exact hfy'
            · rw [h]; exact hfout x'' hx''X
          exact ⟨hca ▸ hpa.symm, hca ▸ hqa.symm⟩)
      exact isListSwappable_const_three_of_triangle_jump hreg hxy hxz hyz hxx' hx'y hx'z
        hnx'y hnx'z hc1 hc2 hc₁ hc₂ (hfx'.trans hfy.symm)
        (by rw [hin x' rfl, show c₁ x' = p from hfx', Equiv.swap_apply_left, hout z hx'z.symm,
          show c₁ z = q from hfz]) hj
    · -- ¬ G.Adj x' z' ∧ ¬ G.Adj y' z'
      exact isListSwappable_triangle_adj_xy'_indep_z' hconn hreg hdiam hxy hxz hyz hxx' hyy' hzz'
        hx'y hx'z hy'x hy'z hz'x hz'y hx'y' hx'z' hy'z' hx'x'' hx''x hx''y' hNx hNy hNz hNx'
        hc1 hc2

end PaperLib.SimpleGraph.Kempe
