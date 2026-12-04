module

public import PaperLib.Combinatorics.GraphMinor.ThomassenWallRoute

/-!
# Box-Crossing and Two-Block-Jump Wire Swaps

This module proves wire-swap realizability (`BrickWall.HasWireSwap`) from:
1. A clean local box crossing (`BrickWall.wireSwap_of_boxCross`).
2. A two-block exterior jump avoiding the diagonal-wire region
   (`BrickWall.wireSwap_of_twoBlockJump_diag`).
3. A two-block exterior jump through the bottom strip after lifting wires above `Y_base`
   (`BrickWall.wireSwap_of_twoBlockJump_bot`).
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph

universe u

section OpenRayPrefixesAndBoxBoundary

variable {V : Type u} {G : SimpleGraph V}

/-- The finite open ray prefixes strictly preceding `W.octVerts` on wires `0 .. m - 1`. -/
def BrickWall.openRayPrefixes (W : BrickWall G) (m : ℕ) : Set V :=
  ⋃ i : Fin m, (W.ray i.1).1 '' Set.Iio (W.lo i.1 i.1)

lemma BrickWall.openRayPrefixes_finite (W : BrickWall G) (m : ℕ) :
    (W.openRayPrefixes m).Finite :=
  Set.finite_iUnion fun i ↦ (Set.finite_Iio (W.lo i.1 i.1)).image _

lemma BrickWall.disjoint_openRayPrefixes_octVerts (W : BrickWall G) (m : ℕ) :
    Disjoint (W.openRayPrefixes m) W.octVerts := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  simp only [BrickWall.openRayPrefixes, Set.mem_iUnion] at hz1
  obtain ⟨i, t, ht, rfl⟩ := hz1
  rcases hz2 with hR | hV
  · simp only [Set.mem_iUnion] at hR
    obtain ⟨y, s, hs, heq⟩ := hR
    by_cases hy : y = i.1
    · subst hy
      simp only [Set.mem_Ici] at hs
      have := (W.ray i.1).injective heq
      have : t < W.lo i.1 i.1 := ht
      omega
    · exact Set.disjoint_left.mp (W.ray_disjoint hy) ⟨s, heq⟩ ⟨t, rfl⟩
  · simp only [Set.mem_iUnion] at hV
    obtain ⟨x, y, hl, hv⟩ := hV
    exact W.vert_int_disjoint_ray x y hl _ hv.1 hv.2.1 hv.2.2 i.1 ⟨t, rfl⟩

lemma BrickWall.rayPrefixWalk_subset_openRayPrefixes_union_node (W : BrickWall G) {m : ℕ}
    (i : Fin m) :
    {z | z ∈ (W.rayPrefixWalk i.1).support} ⊆ W.openRayPrefixes m ∪ W.node i.1 i.1 := by
  intro z hz
  obtain ⟨t, ht, rfl⟩ := W.support_rayPrefixWalk_subset i.1 z hz
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact Or.inl (Set.mem_iUnion.mpr ⟨i, t, hlt, rfl⟩)
  · exact Or.inr ⟨W.lo i.1 i.1, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩

/-- If every vertex of an octant walk `w` is outside box `B` except possibly a single vertex `p₀`,
then its lifted tube lies inside `BrickWall.boxExt W B ∪ W.node p₀.1 p₀.2`. -/
theorem BrickWall.octWalkTube_subset_boxExt_union_node (W : BrickWall G) (B : BoxSpec)
    {p q : ℕ × ℕ} (hp : p.2 ≤ p.1) (w : octGridGraph.Walk p q) (p₀ : ℕ × ℕ)
    (hout : ∀ a ∈ w.support,
      a = p₀ ∨ a.1 < B.xL ∨ B.xR < a.1 ∨ a.2 < B.yB ∨ B.yT < a.2) :
    W.octWalkTube w ⊆ BrickWall.boxExt W B ∪ W.node p₀.1 p₀.2 := by
  have hhoriz : ∀ c y : ℕ, y ≤ c →
      ((c < B.xL ∨ B.xR < c ∨ y < B.yB ∨ B.yT < y) ∨
       (c + 1 < B.xL ∨ B.xR < c + 1 ∨ y < B.yB ∨ B.yT < y)) →
      W.horizOpen c y ⊆ BrickWall.boxExt W B := by
    intro c y hyc hcond
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    have hlo_y : W.lo y y ≤ t := by
      have h1 := W.lo_le_lo le_rfl hyc
      have h2 := W.lo_le_hi c y
      omega
    have hcond' : y < B.yB ∨ B.yT < y ∨ c + 1 ≤ B.xL ∨ B.xR ≤ c := by omega
    rcases hcond' with h | h | h | h
    · exact W.ray_mem_boxExt B hlo_y (Or.inl h)
    · exact W.ray_mem_boxExt B hlo_y (Or.inr (Or.inl h))
    · have hlo_L := W.lo_le_lo (show y ≤ c + 1 by omega) h
      by_cases hyb : y = B.yB
      · subst hyb
        have hu := (W.uUp_mem_window B.xL B.yB).1
        exact W.ray_mem_boxExt B hlo_y (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (by omega)⟩)))
      · by_cases hyt : y = B.yT
        · subst hyt
          have hd := (W.uDown_mem_window B.xL B.yT).1
          exact W.ray_mem_boxExt B hlo_y
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (by omega)⟩))))
        · by_cases hy1 : y < B.yB
          · exact W.ray_mem_boxExt B hlo_y (Or.inl hy1)
          · by_cases hy2 : B.yT < y
            · exact W.ray_mem_boxExt B hlo_y (Or.inr (Or.inl hy2))
            · exact W.ray_mem_boxExt B hlo_y
                (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, Or.inl (by omega)⟩))))
    · by_cases hyb : y < B.yB
      · exact W.ray_mem_boxExt B hlo_y (Or.inl hyb)
      · by_cases hyt : B.yT < y
        · exact W.ray_mem_boxExt B hlo_y (Or.inr (Or.inl hyt))
        · have hhi_R : W.hi B.xR y ≤ W.hi c y :=
            W.hi_le_hi (by have := B.hwidth; have := B.hoct; omega) h
          by_cases hyb' : y = B.yB
          · subst hyb'
            have hu := (W.uUp_mem_window B.xR B.yB).2
            exact W.ray_mem_boxExt B hlo_y
              (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (by omega)⟩)))
          · by_cases hyt' : y = B.yT
            · subst hyt'
              have hd := (W.uDown_mem_window B.xR B.yT).2
              exact W.ray_mem_boxExt B hlo_y
                (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (by omega)⟩))))
            · exact W.ray_mem_boxExt B hlo_y
                (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, Or.inr (by omega)⟩))))
  rintro z (hN | hE)
  · simp only [Set.mem_iUnion] at hN
    obtain ⟨a, ha, hza⟩ := hN
    rcases hout a ha with rfl | hrest
    · exact Or.inr hza
    · exact Or.inl (W.node_subset_boxExt B (octGridGraph_mem_support_le w hp a ha) hrest hza)
  · simp only [Set.mem_iUnion] at hE
    obtain ⟨e, he, hze⟩ := hE
    obtain ⟨hs1, hs2⟩ := walk_darts_mem_support w e he
    have hne : e.fst ≠ e.snd := e.adj.ne
    have h1 := hout e.fst hs1
    have h2 := hout e.snd hs2
    have h12 : (e.fst.1 < B.xL ∨ B.xR < e.fst.1 ∨ e.fst.2 < B.yB ∨ B.yT < e.fst.2) ∨
        (e.snd.1 < B.xL ∨ B.xR < e.snd.1 ∨ e.snd.2 < B.yB ∨ B.yT < e.snd.2) := by
      rcases h1 with rfl | h1'
      · rcases h2 with h2' | h2'
        · exact (hne h2'.symm).elim
        · exact Or.inr h2'
      · exact Or.inl h1'
    left
    rcases W.edgeOpen_mem_cases hze with
      ⟨hy, hx, hH⟩ | ⟨hy, hx, hH⟩ | ⟨hl, hx, hy, hV⟩ | ⟨hl, hx, hy, hV⟩
    · exact hhoriz e.fst.1 e.fst.2 (octGridGraph_mem_support_le w hp e.fst hs1)
        (by rw [← hy, ← hx] at h12; exact h12) hH
    · exact hhoriz e.snd.1 e.snd.2 (octGridGraph_mem_support_le w hp e.snd hs2)
        (by rw [hy, ← hx] at h12; exact h12.symm) hH
    · have hvcond : e.fst.1 < B.xL ∨ B.xR < e.fst.1 ∨ e.fst.2 < B.yB ∨ B.yT ≤ e.fst.2 := by
        rw [← hx, ← hy] at h12; omega
      exact W.vertInt_mem_boxExt B hl hvcond hV
    · have hvcond : e.snd.1 < B.xL ∨ B.xR < e.snd.1 ∨ e.snd.2 < B.yB ∨ B.yT ≤ e.snd.2 := by
        rw [hx, ← hy] at h12; omega
      exact W.vertInt_mem_boxExt B hl hvcond hV

end OpenRayPrefixesAndBoxBoundary

section BoxCrossSwap

variable {V : Type u} {G : SimpleGraph V}

/-- A clean local box crossing avoiding `Used ∪ W.openRayPrefixes m` realizes an adjacent wire
swap of wires `k` and `k + 1` among `m` wires. -/
theorem BrickWall.wireSwap_of_boxCross (W : BrickWall G)
    {Used : Set V} (hUsed : Disjoint Used W.allVerts)
    {m k : ℕ} (hk : k + 1 < m) {B : BoxSpec}
    (hBw : B.xL + 6 ≤ B.xR) (hBh : B.yB + 6 ≤ B.yT)
    (hB_yB : m + 6 ≤ B.yB) (hB_diag : 2 * m + 10 ≤ B.xL - B.yT)
    (hcross : W.HasBoxCross (Used ∪ W.openRayPrefixes m) B) :
    W.HasWireSwap Used m k hk := by
  obtain ⟨uB, uT, uL, uR, huB, huT, huL, huR, pBT, pLR, hBT_LR, hpBT, hpLR⟩ := hcross
  have hBo := B.hoct
  let Y_high := B.yT + 6
  let X_far := max (B.xR + 6) (Y_high + 2 + 3 * m)
  let X_out := X_far + 4 + m
  have hY : m ≤ Y_high := by omega
  have hXfar : Y_high + 2 + m + 0 + 2 * m ≤ X_far := by dsimp [X_far]; omega
  have hXout : X_far + 4 + m ≤ X_out := le_rfl
  let wk_in : octGridGraph.Walk (k, k) (B.xL + 2, B.yB) :=
    (octHoriz k k (B.xL + 2) le_rfl (by omega)).append
      (octVert (B.xL + 2) k B.yB (by omega) (by omega))
  let wk_out : octGridGraph.Walk (B.xL + 2, B.yT) (X_out, k + 1) :=
    (((octVert (B.xL + 2) B.yT Y_high (by omega) (by omega)).append
      (octHoriz Y_high (B.xL + 2) (X_far + 1) (by omega) (by omega))).append
      (octVert (X_far + 1) Y_high (k + 1) (by omega) (by omega))).append
      (octHoriz (k + 1) (X_far + 1) X_out (by omega) (by omega))
  let wk1_in : octGridGraph.Walk (k + 1, k + 1) (B.xL, B.yB + 1) :=
    ((octHoriz (k + 1) (k + 1) (B.xL - 2) le_rfl (by omega)).append
      (octVert (B.xL - 2) (k + 1) (B.yB + 1) (by omega) (by omega))).append
      (octHoriz (B.yB + 1) (B.xL - 2) B.xL (by omega) (by omega))
  let wk1_out : octGridGraph.Walk (B.xR, B.yB + 1) (X_out, k) :=
    ((octHoriz (B.yB + 1) B.xR (B.xR + 2) (by omega) (by omega)).append
      (octVert (B.xR + 2) (B.yB + 1) k (by omega) (by omega))).append
      (octHoriz k (B.xR + 2) X_out (by omega) (by omega))
  have hwk_in_mem : ∀ a ∈ wk_in.support,
      (a.2 = k ∧ k ≤ a.1 ∧ a.1 ≤ B.xL + 2) ∨
      (a.1 = B.xL + 2 ∧ k ≤ a.2 ∧ a.2 ≤ B.yB) := by
    intro a ha
    rw [Walk.mem_support_append_iff, mem_support_octHoriz, mem_support_octVert] at ha
    rcases ha with h | h <;>
      [exact Or.inl ⟨h.1, by omega, by omega⟩; exact Or.inr ⟨h.1, by omega, by omega⟩]
  have hwk_out_mem : ∀ a ∈ wk_out.support,
      (a.1 = B.xL + 2 ∧ B.yT ≤ a.2 ∧ a.2 ≤ Y_high) ∨
      (a.2 = Y_high ∧ B.xL + 2 ≤ a.1 ∧ a.1 ≤ X_far + 1) ∨
      (a.1 = X_far + 1 ∧ k + 1 ≤ a.2 ∧ a.2 ≤ Y_high) ∨
      (a.2 = k + 1 ∧ X_far + 1 ≤ a.1 ∧ a.1 ≤ X_out) := by
    intro a ha
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff,
      Walk.mem_support_append_iff, mem_support_octVert, mem_support_octHoriz,
      mem_support_octVert, mem_support_octHoriz] at ha
    rcases ha with ((h | h) | h) | h
    · exact Or.inl ⟨h.1, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨h.1, by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.1, by omega, by omega⟩))
  have hwk1_in_mem : ∀ a ∈ wk1_in.support,
      (a.2 = k + 1 ∧ k + 1 ≤ a.1 ∧ a.1 ≤ B.xL - 2) ∨
      (a.1 = B.xL - 2 ∧ k + 1 ≤ a.2 ∧ a.2 ≤ B.yB + 1) ∨
      (a.2 = B.yB + 1 ∧ B.xL - 2 ≤ a.1 ∧ a.1 ≤ B.xL) := by
    intro a ha
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff, mem_support_octHoriz,
      mem_support_octVert, mem_support_octHoriz] at ha
    rcases ha with (h | h) | h
    · exact Or.inl ⟨h.1, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨h.1, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨h.1, by omega, by omega⟩)
  have hwk1_out_mem : ∀ a ∈ wk1_out.support,
      (a.2 = B.yB + 1 ∧ B.xR ≤ a.1 ∧ a.1 ≤ B.xR + 2) ∨
      (a.1 = B.xR + 2 ∧ k ≤ a.2 ∧ a.2 ≤ B.yB + 1) ∨
      (a.2 = k ∧ B.xR + 2 ≤ a.1 ∧ a.1 ≤ X_out) := by
    intro a ha
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff, mem_support_octHoriz,
      mem_support_octVert, mem_support_octHoriz] at ha
    rcases ha with (h | h) | h
    · exact Or.inl ⟨h.1, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨h.1, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨h.1, by omega, by omega⟩)
  have htk_in : W.octWalkTube wk_in ⊆ BrickWall.boxExt W B ∪ BrickWall.boxSide W B 0 :=
    (W.octWalkTube_subset_boxExt_union_node B le_rfl wk_in (B.xL + 2, B.yB) fun a ha ↦ by
      rcases hwk_in_mem a ha with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · by_cases hy : a.2 = B.yB
        · exact Or.inl (Prod.ext h.1 hy)
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))).trans
      (Set.union_subset_union_right _ (W.node_subset_boxSideB B (by omega) (by omega)))
  have htk_out : W.octWalkTube wk_out ⊆ BrickWall.boxExt W B ∪ BrickWall.boxSide W B 2 :=
    (W.octWalkTube_subset_boxExt_union_node B (by omega) wk_out (B.xL + 2, B.yT) fun a ha ↦ by
      rcases hwk_out_mem a ha with h | h | h | h
      · by_cases hy : a.2 = B.yT
        · exact Or.inl (Prod.ext h.1 hy)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inl (by omega)))).trans
      (Set.union_subset_union_right _ (W.node_subset_boxSideT B (by omega) (by omega)))
  have htk1_in : W.octWalkTube wk1_in ⊆ BrickWall.boxExt W B ∪ BrickWall.boxSide W B 3 :=
    (W.octWalkTube_subset_boxExt_union_node B le_rfl wk1_in (B.xL, B.yB + 1) fun a ha ↦ by
      rcases hwk1_in_mem a ha with h | h | h
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inl (by omega))
      · by_cases hx : a.1 = B.xL
        · exact Or.inl (Prod.ext hx h.1)
        · exact Or.inr (Or.inl (by omega))).trans
      (Set.union_subset_union_right _ (W.node_subset_boxSideL B (by omega) (by omega)))
  have htk1_out : W.octWalkTube wk1_out ⊆ BrickWall.boxExt W B ∪ BrickWall.boxSide W B 1 :=
    (W.octWalkTube_subset_boxExt_union_node B (by omega) wk1_out (B.xR, B.yB + 1) fun a ha ↦ by
      rcases hwk1_out_mem a ha with h | h | h
      · by_cases hx : a.1 = B.xR
        · exact Or.inl (Prod.ext hx h.1)
        · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inl (by omega)))).trans
      (Set.union_subset_union_right _ (W.node_subset_boxSideR B (by omega) (by omega)))
  let vB : V := (W.ray B.yB).1 (W.lo (B.xL + 2) B.yB)
  let vT : V := (W.ray B.yT).1 (W.lo (B.xL + 2) B.yT)
  let vL : V := (W.ray (B.yB + 1)).1 (W.lo B.xL (B.yB + 1))
  let vR : V := (W.ray (B.yB + 1)).1 (W.lo B.xR (B.yB + 1))
  have hvB : vB ∈ W.node (B.xL + 2) B.yB := ⟨W.lo _ _, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩
  have hvT : vT ∈ W.node (B.xL + 2) B.yT := ⟨W.lo _ _, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩
  have hvL : vL ∈ W.node B.xL (B.yB + 1) := ⟨W.lo _ _, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩
  have hvR : vR ∈ W.node B.xR (B.yB + 1) := ⟨W.lo _ _, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩
  obtain ⟨Pk1, hPk1⟩ := W.exists_liftOctWalk wk_in
    ⟨W.lo k k, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩ hvB
  obtain ⟨Pk2, hPk2⟩ := W.exists_walk_in_boxSide B 0
    (W.node_subset_boxSideB B (by omega) (by omega) hvB) huB
  obtain ⟨Pk3, hPk3⟩ := W.exists_walk_in_boxSide B 2 huT
    (W.node_subset_boxSideT B (by omega) (by omega) hvT)
  obtain ⟨Pk4, hPk4⟩ := W.exists_liftOctWalk wk_out hvT
    ⟨W.hi X_out (k + 1), ⟨W.lo_le_hi _ _, le_rfl⟩, rfl⟩
  let P_k : G.Walk ((W.ray k).1 0) ((W.ray (k + 1)).1 (W.hi X_out (k + 1))) :=
    (W.rayPrefixWalk k).append (Pk1.append (Pk2.append (pBT.append (Pk3.append Pk4))))
  obtain ⟨Pl1, hPl1⟩ := W.exists_liftOctWalk wk1_in
    ⟨W.lo (k + 1) (k + 1), ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩ hvL
  obtain ⟨Pl2, hPl2⟩ := W.exists_walk_in_boxSide B 3
    (W.node_subset_boxSideL B (by omega) (by omega) hvL) huL
  obtain ⟨Pl3, hPl3⟩ := W.exists_walk_in_boxSide B 1 huR
    (W.node_subset_boxSideR B (by omega) (by omega) hvR)
  obtain ⟨Pl4, hPl4⟩ := W.exists_liftOctWalk wk1_out hvR
    ⟨W.hi X_out k, ⟨W.lo_le_hi _ _, le_rfl⟩, rfl⟩
  let P_k1 : G.Walk ((W.ray (k + 1)).1 0) ((W.ray k).1 (W.hi X_out k)) :=
    (W.rayPrefixWalk (k + 1)).append (Pl1.append (Pl2.append (pLR.append (Pl3.append Pl4))))
  have hPk_mem : ∀ z ∈ P_k.support,
      z ∈ (W.rayPrefixWalk k).support ∨ z ∈ W.octWalkTube wk_in ∨
      z ∈ BrickWall.boxSide W B 0 ∨ z ∈ pBT.support ∨ z ∈ BrickWall.boxSide W B 2 ∨
      z ∈ W.octWalkTube wk_out := by
    intro z hz
    simp only [P_k, Walk.mem_support_append_iff] at hz
    rcases hz with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hPk1 z h))
    · exact Or.inr (Or.inr (Or.inl (hPk2 z h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hPk3 z h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hPk4 z h)))))
  have hPk1_mem : ∀ z ∈ P_k1.support,
      z ∈ (W.rayPrefixWalk (k + 1)).support ∨ z ∈ W.octWalkTube wk1_in ∨
      z ∈ BrickWall.boxSide W B 3 ∨ z ∈ pLR.support ∨ z ∈ BrickWall.boxSide W B 1 ∨
      z ∈ W.octWalkTube wk1_out := by
    intro z hz
    simp only [P_k1, Walk.mem_support_append_iff] at hz
    rcases hz with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hPl1 z h))
    · exact Or.inr (Or.inr (Or.inl (hPl2 z h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hPl3 z h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hPl4 z h)))))
  have hdisj_side := BrickWall.boxSide_pairwise_disjoint W B
  have hside_sub := BrickWall.boxSide_subset_boxCycle W B
  have hdisj_ext_cyc : Disjoint (BrickWall.boxExt W B) (BrickWall.boxCycle W B) :=
    Set.disjoint_left.mpr fun _ hE hC ↦ hE.2 (Or.inr hC)
  have hBT_disj_side : ∀ (s : Fin 4), s ≠ 0 → s ≠ 2 →
      Disjoint {z | z ∈ pBT.support} (BrickWall.boxSide W B s) := by
    intro s hs0 hs2; rw [Set.disjoint_left]; intro z hz hzs
    rcases hpBT z hz with rfl | rfl | ⟨hnotC, _, _⟩
    · exact Set.disjoint_left.mp (hdisj_side hs0.symm) huB hzs
    · exact Set.disjoint_left.mp (hdisj_side hs2.symm) huT hzs
    · exact hnotC (hside_sub s hzs)
  have hLR_disj_side : ∀ (s : Fin 4), s ≠ 3 → s ≠ 1 →
      Disjoint {z | z ∈ pLR.support} (BrickWall.boxSide W B s) := by
    intro s hs3 hs1; rw [Set.disjoint_left]; intro z hz hzs
    rcases hpLR z hz with rfl | rfl | ⟨hnotC, _, _⟩
    · exact Set.disjoint_left.mp (hdisj_side hs3.symm) huL hzs
    · exact Set.disjoint_left.mp (hdisj_side hs1.symm) huR hzs
    · exact hnotC (hside_sub s hzs)
  have hBT_disj_ext : Disjoint {z | z ∈ pBT.support} (BrickWall.boxExt W B) := by
    rw [Set.disjoint_left]; intro z hz hE
    rcases hpBT z hz with rfl | rfl | ⟨_, hnotE, _⟩
    · exact hE.2 (Or.inr (hside_sub 0 huB))
    · exact hE.2 (Or.inr (hside_sub 2 huT))
    · exact hnotE hE
  have hLR_disj_ext : Disjoint {z | z ∈ pLR.support} (BrickWall.boxExt W B) := by
    rw [Set.disjoint_left]; intro z hz hE
    rcases hpLR z hz with rfl | rfl | ⟨_, hnotE, _⟩
    · exact hE.2 (Or.inr (hside_sub 3 huL))
    · exact hE.2 (Or.inr (hside_sub 1 huR))
    · exact hnotE hE
  have hBT_disj_pref : ∀ i : Fin m,
      Disjoint {z | z ∈ pBT.support} {z | z ∈ (W.rayPrefixWalk i.1).support} := by
    intro i; rw [Set.disjoint_left]; intro z hz hp
    have hhi := i.2
    rcases W.rayPrefixWalk_subset_openRayPrefixes_union_node i hp with hop | hnode
    · rcases hpBT z hz with rfl | rfl | ⟨_, _, hnotU⟩
      · exact Set.disjoint_left.mp (W.disjoint_openRayPrefixes_octVerts m) hop
          (BrickWall.boxCycle_subset_octVerts W B (hside_sub 0 huB))
      · exact Set.disjoint_left.mp (W.disjoint_openRayPrefixes_octVerts m) hop
          (BrickWall.boxCycle_subset_octVerts W B (hside_sub 2 huT))
      · exact hnotU (Or.inr hop)
    · exact Set.disjoint_left.mp hBT_disj_ext hz
        (W.node_subset_boxExt B le_rfl (Or.inr (Or.inr (Or.inl (by omega)))) hnode)
  have hLR_disj_pref : ∀ i : Fin m,
      Disjoint {z | z ∈ pLR.support} {z | z ∈ (W.rayPrefixWalk i.1).support} := by
    intro i; rw [Set.disjoint_left]; intro z hz hp
    have hhi := i.2
    rcases W.rayPrefixWalk_subset_openRayPrefixes_union_node i hp with hop | hnode
    · rcases hpLR z hz with rfl | rfl | ⟨_, _, hnotU⟩
      · exact Set.disjoint_left.mp (W.disjoint_openRayPrefixes_octVerts m) hop
          (BrickWall.boxCycle_subset_octVerts W B (hside_sub 3 huL))
      · exact Set.disjoint_left.mp (W.disjoint_openRayPrefixes_octVerts m) hop
          (BrickWall.boxCycle_subset_octVerts W B (hside_sub 1 huR))
      · exact hnotU (Or.inr hop)
    · exact Set.disjoint_left.mp hLR_disj_ext hz
        (W.node_subset_boxExt B le_rfl (Or.inr (Or.inr (Or.inl (by omega)))) hnode)
  have hoct_11 : List.Disjoint wk_in.support wk1_in.support := fun a h1 h2 ↦ by
    rcases hwk_in_mem a h1 with h1 | h1 <;> rcases hwk1_in_mem a h2 with h2 | h2 | h2 <;> omega
  have hoct_12 : List.Disjoint wk_in.support wk1_out.support := fun a h1 h2 ↦ by
    rcases hwk_in_mem a h1 with h1 | h1 <;> rcases hwk1_out_mem a h2 with h2 | h2 | h2 <;> omega
  have hoct_21 : List.Disjoint wk_out.support wk1_in.support := fun a h1 h2 ↦ by
    rcases hwk_out_mem a h1 with h1 | h1 | h1 | h1 <;>
      rcases hwk1_in_mem a h2 with h2 | h2 | h2 <;> omega
  have hoct_22 : List.Disjoint wk_out.support wk1_out.support := fun a h1 h2 ↦ by
    rcases hwk_out_mem a h1 with h1 | h1 | h1 | h1 <;>
      rcases hwk1_out_mem a h2 with h2 | h2 | h2 <;> omega
  have hdisj_tube_side : ∀ {p q : ℕ × ℕ} (hp : p.2 ≤ p.1) (w : octGridGraph.Walk p q)
      {s₁ s₂ : Fin 4}, s₁ ≠ s₂ →
      W.octWalkTube w ⊆ BrickWall.boxExt W B ∪ BrickWall.boxSide W B s₁ →
      Disjoint (W.octWalkTube w) (BrickWall.boxSide W B s₂) := by
    intro p q _ w s₁ s₂ hne hsub
    rw [Set.disjoint_left]; intro z hz hzs
    rcases hsub hz with hE | hS
    · exact hE.2 (Or.inr (hside_sub s₂ hzs))
    · exact Set.disjoint_left.mp (hdisj_side hne) hS hzs
  -- Assemble via `hasWireSwap_of_frame_and_pair`.
  refine W.hasWireSwap_of_frame_and_pair hUsed hk hY hXfar hXout P_k P_k1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- `List.Disjoint P_k.support P_k1.support`
    intro z hzk hzk1
    rcases hPk_mem z hzk with h1 | h1 | h1 | h1 | h1 | h1 <;>
      rcases hPk1_mem z hzk1 with h2 | h2 | h2 | h2 | h2 | h2
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_rayPrefixWalk (by omega)) h1 h2
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_octWalkTube_of_not_mem le_rfl wk1_in
        fun hm ↦ by rcases hwk1_in_mem _ hm with h | h | h <;> omega) h1 h2
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_boxCycle B (by omega)) h1
        (hside_sub 3 h2)
    · exact Set.disjoint_left.mp (hLR_disj_pref ⟨k, by omega⟩) h2 h1
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_boxCycle B (by omega)) h1
        (hside_sub 1 h2)
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_octWalkTube_of_not_mem (by omega)
        wk1_out fun hm ↦ by rcases hwk1_out_mem _ hm with h | h | h <;> omega) h1 h2
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_octWalkTube_of_not_mem le_rfl wk_in
        fun hm ↦ by rcases hwk_in_mem _ hm with h | h <;> omega) h2 h1
    · exact Set.disjoint_left.mp (W.octWalkTube_disjoint le_rfl le_rfl hoct_11) h1 h2
    · exact Set.disjoint_left.mp (hdisj_tube_side le_rfl wk_in (by decide) htk_in) h1 h2
    · rcases htk_in h1 with hE | hS
      · exact Set.disjoint_left.mp hLR_disj_ext h2 hE
      · exact Set.disjoint_left.mp (hLR_disj_side 0 (by decide) (by decide)) h2 hS
    · exact Set.disjoint_left.mp (hdisj_tube_side le_rfl wk_in (by decide) htk_in) h1 h2
    · exact Set.disjoint_left.mp (W.octWalkTube_disjoint le_rfl (by omega) hoct_12) h1 h2
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_boxCycle B (by omega)) h2
        (hside_sub 0 h1)
    · exact Set.disjoint_left.mp (hdisj_tube_side le_rfl wk1_in (by decide) htk1_in) h2 h1
    · exact Set.disjoint_left.mp (hdisj_side (by decide : (0 : Fin 4) ≠ 3)) h1 h2
    · exact Set.disjoint_left.mp (hLR_disj_side 0 (by decide) (by decide)) h2 h1
    · exact Set.disjoint_left.mp (hdisj_side (by decide : (0 : Fin 4) ≠ 1)) h1 h2
    · exact Set.disjoint_left.mp (hdisj_tube_side (by omega) wk1_out (by decide) htk1_out) h2 h1
    · exact Set.disjoint_left.mp (hBT_disj_pref ⟨k + 1, hk⟩) h1 h2
    · rcases htk1_in h2 with hE | hS
      · exact Set.disjoint_left.mp hBT_disj_ext h1 hE
      · exact Set.disjoint_left.mp (hBT_disj_side 3 (by decide) (by decide)) h1 hS
    · exact Set.disjoint_left.mp (hBT_disj_side 3 (by decide) (by decide)) h1 h2
    · exact hBT_LR h1 h2
    · exact Set.disjoint_left.mp (hBT_disj_side 1 (by decide) (by decide)) h1 h2
    · rcases htk1_out h2 with hE | hS
      · exact Set.disjoint_left.mp hBT_disj_ext h1 hE
      · exact Set.disjoint_left.mp (hBT_disj_side 1 (by decide) (by decide)) h1 hS
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_boxCycle B (by omega)) h2
        (hside_sub 2 h1)
    · exact Set.disjoint_left.mp (hdisj_tube_side le_rfl wk1_in (by decide) htk1_in) h2 h1
    · exact Set.disjoint_left.mp (hdisj_side (by decide : (2 : Fin 4) ≠ 3)) h1 h2
    · exact Set.disjoint_left.mp (hLR_disj_side 2 (by decide) (by decide)) h2 h1
    · exact Set.disjoint_left.mp (hdisj_side (by decide : (2 : Fin 4) ≠ 1)) h1 h2
    · exact Set.disjoint_left.mp (hdisj_tube_side (by omega) wk1_out (by decide) htk1_out) h2 h1
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_octWalkTube_of_not_mem (by omega)
        wk_out fun hm ↦ by rcases hwk_out_mem _ hm with h | h | h | h <;> omega) h2 h1
    · exact Set.disjoint_left.mp (W.octWalkTube_disjoint (by omega) le_rfl hoct_21) h1 h2
    · exact Set.disjoint_left.mp (hdisj_tube_side (by omega) wk_out (by decide) htk_out) h1 h2
    · rcases htk_out h1 with hE | hS
      · exact Set.disjoint_left.mp hLR_disj_ext h2 hE
      · exact Set.disjoint_left.mp (hLR_disj_side 2 (by decide) (by decide)) h2 hS
    · exact Set.disjoint_left.mp (hdisj_tube_side (by omega) wk_out (by decide) htk_out) h1 h2
    · exact Set.disjoint_left.mp (W.octWalkTube_disjoint (by omega) (by omega) hoct_22) h1 h2
  · -- `P_k` avoids `Used`
    intro z hz hu
    rcases hPk_mem z hz with h | h | h | h | h | h
    · exact Set.disjoint_left.mp hUsed hu (W.rayPrefixWalk_subset_allVerts k h)
    · exact Set.disjoint_left.mp hUsed hu
        (W.octVerts_subset_allVerts (W.octWalkTube_subset_octVerts le_rfl wk_in h))
    · exact Set.disjoint_left.mp hUsed hu
        (W.octVerts_subset_allVerts (BrickWall.boxCycle_subset_octVerts W B (hside_sub 0 h)))
    · rcases hpBT z h with rfl | rfl | ⟨_, _, hnotU⟩
      · exact Set.disjoint_left.mp hUsed hu
          (W.octVerts_subset_allVerts (BrickWall.boxCycle_subset_octVerts W B (hside_sub 0 huB)))
      · exact Set.disjoint_left.mp hUsed hu
          (W.octVerts_subset_allVerts (BrickWall.boxCycle_subset_octVerts W B (hside_sub 2 huT)))
      · exact hnotU (Or.inl hu)
    · exact Set.disjoint_left.mp hUsed hu
        (W.octVerts_subset_allVerts (BrickWall.boxCycle_subset_octVerts W B (hside_sub 2 h)))
    · exact Set.disjoint_left.mp hUsed hu
        (W.octVerts_subset_allVerts (W.octWalkTube_subset_octVerts (by omega) wk_out h))
  · -- `P_k1` avoids `Used`
    intro z hz hu
    rcases hPk1_mem z hz with h | h | h | h | h | h
    · exact Set.disjoint_left.mp hUsed hu (W.rayPrefixWalk_subset_allVerts (k + 1) h)
    · exact Set.disjoint_left.mp hUsed hu
        (W.octVerts_subset_allVerts (W.octWalkTube_subset_octVerts le_rfl wk1_in h))
    · exact Set.disjoint_left.mp hUsed hu
        (W.octVerts_subset_allVerts (BrickWall.boxCycle_subset_octVerts W B (hside_sub 3 h)))
    · rcases hpLR z h with rfl | rfl | ⟨_, _, hnotU⟩
      · exact Set.disjoint_left.mp hUsed hu
          (W.octVerts_subset_allVerts (BrickWall.boxCycle_subset_octVerts W B (hside_sub 3 huL)))
      · exact Set.disjoint_left.mp hUsed hu
          (W.octVerts_subset_allVerts (BrickWall.boxCycle_subset_octVerts W B (hside_sub 1 huR)))
      · exact hnotU (Or.inl hu)
    · exact Set.disjoint_left.mp hUsed hu
        (W.octVerts_subset_allVerts (BrickWall.boxCycle_subset_octVerts W B (hside_sub 1 h)))
    · exact Set.disjoint_left.mp hUsed hu
        (W.octVerts_subset_allVerts (W.octWalkTube_subset_octVerts (by omega) wk1_out h))
  · -- `P_k` avoids future ray tails past `X_out`
    intro z hz j s hs
    have hj := j.2
    rcases hPk_mem z hz with h | h | h | h | h | h
    · exact W.not_ray_gt_hi_of_mem_rayPrefixWalk (by omega) hs h
    · exact W.not_ray_gt_hi_of_mem_octWalkTube le_rfl wk_in
        (fun a ha ↦ by rcases hwk_in_mem a ha with h' | h' <;> omega) h (by omega) hs
    · exact W.not_ray_gt_hi_of_mem_boxCycle (by omega) (hside_sub 0 h) hs
    · rcases hpBT z h with rfl | rfl | ⟨hnotC, hnotE, _⟩
      · exact W.not_ray_gt_hi_of_mem_boxCycle (by omega) (hside_sub 0 huB) hs
      · exact W.not_ray_gt_hi_of_mem_boxCycle (by omega) (hside_sub 2 huT) hs
      · by_cases hI : z ∈ BrickWall.boxInt W B
        · exact W.not_ray_gt_hi_of_mem_boxInt (by omega) hI hs
        · exact W.not_ray_gt_hi_of_not_octVerts (by omega) hs
            (fun ho ↦ hnotE ⟨ho, fun h' ↦ h'.elim hI hnotC⟩)
    · exact W.not_ray_gt_hi_of_mem_boxCycle (by omega) (hside_sub 2 h) hs
    · exact W.not_ray_gt_hi_of_mem_octWalkTube (by omega) wk_out
        (fun a ha ↦ by rcases hwk_out_mem a ha with h' | h' | h' | h' <;> omega) h (by omega) hs
  · -- `P_k1` avoids future ray tails past `X_out`
    intro z hz j s hs
    have hj := j.2
    rcases hPk1_mem z hz with h | h | h | h | h | h
    · exact W.not_ray_gt_hi_of_mem_rayPrefixWalk (by omega) hs h
    · exact W.not_ray_gt_hi_of_mem_octWalkTube le_rfl wk1_in
        (fun a ha ↦ by rcases hwk1_in_mem a ha with h' | h' | h' <;> omega) h (by omega) hs
    · exact W.not_ray_gt_hi_of_mem_boxCycle (by omega) (hside_sub 3 h) hs
    · rcases hpLR z h with rfl | rfl | ⟨hnotC, hnotE, _⟩
      · exact W.not_ray_gt_hi_of_mem_boxCycle (by omega) (hside_sub 3 huL) hs
      · exact W.not_ray_gt_hi_of_mem_boxCycle (by omega) (hside_sub 1 huR) hs
      · by_cases hI : z ∈ BrickWall.boxInt W B
        · exact W.not_ray_gt_hi_of_mem_boxInt (by omega) hI hs
        · exact W.not_ray_gt_hi_of_not_octVerts (by omega) hs
            (fun ho ↦ hnotE ⟨ho, fun h' ↦ h'.elim hI hnotC⟩)
    · exact W.not_ray_gt_hi_of_mem_boxCycle (by omega) (hside_sub 1 h) hs
    · exact W.not_ray_gt_hi_of_mem_octWalkTube (by omega) wk1_out
        (fun a ha ↦ by rcases hwk1_out_mem a ha with h' | h' | h' <;> omega) h (by omega) hs
  · -- `P_k` avoids all frame wires `i ≠ k, k + 1`
    intro i hi
    have hfr_ext := W.disjoint_octFrameWalk_box (diagOff := 0) (Y_high := Y_high)
      (X_far := X_far) (X_out := X_out) (hk := hk) (hY := hY) (hXfar := hXfar) (hXout := hXout)
      (B := B) (by omega) (by omega) (by omega) (by omega) hi
    rw [Set.disjoint_left]; intro z hz hfr
    have hi2 := i.2
    rcases hPk_mem z hz with h | h | h | h | h | h
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefix_frame (Or.inl rfl) hi) h hfr
    · exact Set.disjoint_left.mp (W.disjoint_cavity_octWalk_frame le_rfl wk_in
        (fun a ha ↦ by
          rcases hwk_in_mem a ha with h' | h'
          · exact ⟨by omega, Or.inl (by omega)⟩
          · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩) hi) h hfr
    · rcases hfr with hf1 | hf2
      · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_boxCycle B (by omega)) hf1
          (hside_sub 0 h)
      · exact (hfr_ext hf2).2 (Or.inr (hside_sub 0 h))
    · rcases hfr with hf1 | hf2
      · exact Set.disjoint_left.mp (hBT_disj_pref i) h hf1
      · exact Set.disjoint_left.mp hBT_disj_ext h (hfr_ext hf2)
    · rcases hfr with hf1 | hf2
      · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_boxCycle B (by omega)) hf1
          (hside_sub 2 h)
      · exact (hfr_ext hf2).2 (Or.inr (hside_sub 2 h))
    · exact Set.disjoint_left.mp (W.disjoint_cavity_octWalk_frame (by omega) wk_out
        (fun a ha ↦ by
          rcases hwk_out_mem a ha with h' | h' | h' | h'
          · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
          · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
          · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
          · exact ⟨by omega, Or.inl (by omega)⟩) hi) h hfr
  · -- `P_k1` avoids all frame wires `i ≠ k, k + 1`
    intro i hi
    have hfr_ext := W.disjoint_octFrameWalk_box (diagOff := 0) (Y_high := Y_high)
      (X_far := X_far) (X_out := X_out) (hk := hk) (hY := hY) (hXfar := hXfar) (hXout := hXout)
      (B := B) (by omega) (by omega) (by omega) (by omega) hi
    rw [Set.disjoint_left]; intro z hz hfr
    have hi2 := i.2
    rcases hPk1_mem z hz with h | h | h | h | h | h
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefix_frame (Or.inr rfl) hi) h hfr
    · exact Set.disjoint_left.mp (W.disjoint_cavity_octWalk_frame le_rfl wk1_in
        (fun a ha ↦ by
          rcases hwk1_in_mem a ha with h' | h' | h'
          · exact ⟨by omega, Or.inl (by omega)⟩
          · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
          · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩) hi) h hfr
    · rcases hfr with hf1 | hf2
      · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_boxCycle B (by omega)) hf1
          (hside_sub 3 h)
      · exact (hfr_ext hf2).2 (Or.inr (hside_sub 3 h))
    · rcases hfr with hf1 | hf2
      · exact Set.disjoint_left.mp (hLR_disj_pref i) h hf1
      · exact Set.disjoint_left.mp hLR_disj_ext h (hfr_ext hf2)
    · rcases hfr with hf1 | hf2
      · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_boxCycle B (by omega)) hf1
          (hside_sub 1 h)
      · exact (hfr_ext hf2).2 (Or.inr (hside_sub 1 h))
    · exact Set.disjoint_left.mp (W.disjoint_cavity_octWalk_frame (by omega) wk1_out
        (fun a ha ↦ by
          rcases hwk1_out_mem a ha with h' | h' | h'
          · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
          · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
          · exact ⟨by omega, Or.inl (by omega)⟩) hi) h hfr

end BoxCrossSwap

section TwoBlockJumpDiag

variable {V : Type u} {G : SimpleGraph V}

/-- A clean two-block jump between `BrickWall.boxInt W B₁` and `BrickWall.boxInt W B₂` avoiding
`Used ∪ openRayPrefixes m`, future ray tails past `X_J`, and all octant walk tubes staying outside
`B₁, B₂` inside `{y ≤ m - 1 ∨ diagOff ≤ x - y}` realizes an adjacent swap of wires `k` and
`k + 1`. -/
theorem BrickWall.wireSwap_of_twoBlockJump_diag (W : BrickWall G)
    {Used : Set V} (hUsed : Disjoint Used W.allVerts)
    {m k diagOff X_J : ℕ} (hk : k + 1 < m) (hXJ : m ≤ X_J)
    {B₁ B₂ : BoxSpec}
    (hB1w : B₁.xL + 6 ≤ B₁.xR) (hB1h : B₁.yB + 6 ≤ B₁.yT)
    (hB2w : B₂.xL + 6 ≤ B₂.xR) (hB2h : B₂.yB + 6 ≤ B₂.yT)
    (hB_sep : B₁.xR + 6 ≤ B₂.xL)
    (hB1_yB : m + 6 ≤ B₁.yB) (hB2_yB : m + 6 ≤ B₂.yB)
    (hB1_diag : diagOff + 2 * m + 10 ≤ B₁.xL - B₁.yT)
    (hB2_diag : diagOff + 2 * m + 10 ≤ B₂.xL - B₂.yT)
    {a₁ a₂ : V} (ha₁ : a₁ ∈ BrickWall.boxInt W B₁) (ha₂ : a₂ ∈ BrickWall.boxInt W B₂)
    (J : G.Walk a₁ a₂)
    (hJ_Used : ∀ z ∈ J.support, z ∉ Used ∪ W.openRayPrefixes m)
    (hJ_tail : ∀ z ∈ J.support, ∀ j : Fin m, ∀ s,
      W.hi X_J j.1 < s → z ≠ (W.ray j.1).1 s)
    (hJ_tube : ∀ {p q : ℕ × ℕ} (_hp : p.2 ≤ p.1) (w : octGridGraph.Walk p q),
      (∀ a ∈ w.support, (a.2 ≤ m - 1 ∨ diagOff ≤ a.1 - a.2) ∧
        (a.1 < B₁.xL ∨ B₁.xR < a.1 ∨ a.2 < B₁.yB ∨ B₁.yT < a.2) ∧
        (a.1 < B₂.xL ∨ B₂.xR < a.1 ∨ a.2 < B₂.yB ∨ B₂.yT < a.2)) →
      Disjoint {z | z ∈ J.support} (W.octWalkTube w)) :
    W.HasWireSwap Used m k hk := by
  have hB1o := B₁.hoct
  have hB2o := B₂.hoct
  let Y_high := max B₁.yT B₂.yT + 6
  let X_far := max (max B₂.xR X_J + 6) (Y_high + 2 + m + diagOff + 2 * m)
  let X_out := X_far + 4 + m
  have hY : m ≤ Y_high := by dsimp [Y_high]; omega
  have hXfar : Y_high + 2 + m + diagOff + 2 * m ≤ X_far := by dsimp [X_far]; omega
  have hXout : X_far + 4 + m ≤ X_out := le_rfl
  let wk_in : octGridGraph.Walk (k, k) (B₁.xL + 2, B₁.yB) :=
    (octHoriz k k (B₁.xL + 2) le_rfl (by omega)).append
      (octVert (B₁.xL + 2) k B₁.yB (by omega) (by omega))
  let wk_out : octGridGraph.Walk (B₂.xL + 2, B₂.yT) (X_out, k + 1) :=
    (((octVert (B₂.xL + 2) B₂.yT Y_high (by omega) (by dsimp [Y_high]; omega)).append
      (octHoriz Y_high (B₂.xL + 2) (X_far + 1)
        (by dsimp [Y_high]; omega) (by dsimp [X_far]; omega))).append
      (octVert (X_far + 1) Y_high (k + 1) (by omega) (by omega))).append
      (octHoriz (k + 1) (X_far + 1) X_out (by omega) (by omega))
  let wk1 : octGridGraph.Walk (k + 1, k + 1) (X_out, k) :=
    ((((octHoriz (k + 1) (k + 1) (B₁.xL - 2) le_rfl (by omega)).append
      (octVert (B₁.xL - 2) (k + 1) (B₁.yT + 2) (by omega) (by omega))).append
      (octHoriz (B₁.yT + 2) (B₁.xL - 2) (B₁.xR + 2) (by omega) (by omega))).append
      (octVert (B₁.xR + 2) (B₁.yT + 2) k (by omega) (by omega))).append
      (octHoriz k (B₁.xR + 2) X_out (by omega) (by dsimp [X_far, X_out]; omega))
  have hwk_in_mem : ∀ a ∈ wk_in.support,
      (a.2 = k ∧ k ≤ a.1 ∧ a.1 ≤ B₁.xL + 2) ∨
      (a.1 = B₁.xL + 2 ∧ k ≤ a.2 ∧ a.2 ≤ B₁.yB) := by
    intro a ha
    rw [Walk.mem_support_append_iff, mem_support_octHoriz, mem_support_octVert] at ha
    rcases ha with h | h <;>
      [exact Or.inl ⟨h.1, by omega, by omega⟩; exact Or.inr ⟨h.1, by omega, by omega⟩]
  have hwk_out_mem : ∀ a ∈ wk_out.support,
      (a.1 = B₂.xL + 2 ∧ B₂.yT ≤ a.2 ∧ a.2 ≤ Y_high) ∨
      (a.2 = Y_high ∧ B₂.xL + 2 ≤ a.1 ∧ a.1 ≤ X_far + 1) ∨
      (a.1 = X_far + 1 ∧ k + 1 ≤ a.2 ∧ a.2 ≤ Y_high) ∨
      (a.2 = k + 1 ∧ X_far + 1 ≤ a.1 ∧ a.1 ≤ X_out) := by
    intro a ha
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff,
      Walk.mem_support_append_iff, mem_support_octVert, mem_support_octHoriz,
      mem_support_octVert, mem_support_octHoriz] at ha
    rcases ha with ((h | h) | h) | h
    · exact Or.inl ⟨h.1, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨h.1, by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.1, by omega, by omega⟩))
  have hwk1_mem : ∀ a ∈ wk1.support,
      (a.2 = k + 1 ∧ k + 1 ≤ a.1 ∧ a.1 ≤ B₁.xL - 2) ∨
      (a.1 = B₁.xL - 2 ∧ k + 1 ≤ a.2 ∧ a.2 ≤ B₁.yT + 2) ∨
      (a.2 = B₁.yT + 2 ∧ B₁.xL - 2 ≤ a.1 ∧ a.1 ≤ B₁.xR + 2) ∨
      (a.1 = B₁.xR + 2 ∧ k ≤ a.2 ∧ a.2 ≤ B₁.yT + 2) ∨
      (a.2 = k ∧ B₁.xR + 2 ≤ a.1 ∧ a.1 ≤ X_out) := by
    intro a ha
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff, Walk.mem_support_append_iff,
      Walk.mem_support_append_iff, mem_support_octHoriz, mem_support_octVert,
      mem_support_octHoriz, mem_support_octVert, mem_support_octHoriz] at ha
    rcases ha with (((h | h) | h) | h) | h
    · exact Or.inl ⟨h.1, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨h.1, by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, by omega, by omega⟩)))
  have hwk1_cond : ∀ a ∈ wk1.support,
      (a.2 ≤ m - 1 ∨ diagOff ≤ a.1 - a.2) ∧
      (a.1 < B₁.xL ∨ B₁.xR < a.1 ∨ a.2 < B₁.yB ∨ B₁.yT < a.2) ∧
      (a.1 < B₂.xL ∨ B₂.xR < a.1 ∨ a.2 < B₂.yB ∨ B₂.yT < a.2) := by
    intro a ha
    rcases hwk1_mem a ha with h | h | h | h | h
    · exact ⟨Or.inl (by omega), Or.inr (Or.inr (Or.inl (by omega))),
        Or.inl (by omega)⟩
    · exact ⟨Or.inr (by omega), Or.inl (by omega), Or.inl (by omega)⟩
    · exact ⟨Or.inr (by omega), Or.inr (Or.inr (Or.inr (by omega))), Or.inl (by omega)⟩
    · exact ⟨Or.inr (by omega), Or.inr (Or.inl (by omega)), Or.inl (by omega)⟩
    · exact ⟨Or.inl (by omega), Or.inr (Or.inr (Or.inl (by omega))),
        Or.inr (Or.inr (Or.inl (by omega)))⟩
  have hwk1_ext1 : W.octWalkTube wk1 ⊆ BrickWall.boxExt W B₁ :=
    W.octWalkTube_subset_boxExt_of_outside B₁ le_rfl wk1 fun a ha ↦ (hwk1_cond a ha).2.1
  have hwk1_ext2 : W.octWalkTube wk1 ⊆ BrickWall.boxExt W B₂ :=
    W.octWalkTube_subset_boxExt_of_outside B₂ le_rfl wk1 fun a ha ↦ (hwk1_cond a ha).2.2
  have hJ_disj_pref : ∀ i : Fin m,
      Disjoint {z | z ∈ J.support} {z | z ∈ (W.rayPrefixWalk i.1).support} := by
    intro i; rw [Set.disjoint_left]; intro z hz hp
    have hi2 := i.2
    rcases W.rayPrefixWalk_subset_openRayPrefixes_union_node i hp with hop | hnode
    · exact hJ_Used z hz (Or.inr hop)
    · have hnil : z ∈ W.octWalkTube (Walk.nil : octGridGraph.Walk (i.1, i.1) (i.1, i.1)) :=
        Or.inl (Set.mem_iUnion.mpr ⟨(i.1, i.1), Set.mem_iUnion.mpr
          ⟨Walk.start_mem_support _, hnode⟩⟩)
      exact Set.disjoint_left.mp (hJ_tube le_rfl Walk.nil fun a ha ↦ by
        rw [Walk.support_nil, List.mem_singleton] at ha; subst ha
        exact ⟨Or.inl (by omega), Or.inr (Or.inr (Or.inl (by omega))),
          Or.inr (Or.inr (Or.inl (by omega)))⟩) hz hnil
  let v1 : V := (W.ray B₁.yB).1 (W.lo (B₁.xL + 2) B₁.yB)
  let v2 : V := (W.ray B₂.yT).1 (W.lo (B₂.xL + 2) B₂.yT)
  have hv1 : v1 ∈ W.node (B₁.xL + 2) B₁.yB :=
    ⟨W.lo _ _, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩
  have hv2 : v2 ∈ W.node (B₂.xL + 2) B₂.yT :=
    ⟨W.lo _ _, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩
  obtain ⟨Pk1, hPk1⟩ := W.exists_liftOctWalk wk_in
    ⟨W.lo k k, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩ hv1
  obtain ⟨u1, hu1, Pe1, hPe1⟩ :=
    W.exists_walk_enter_boxInt_bot B₁ (by omega) (by omega) (by omega) hv1
  obtain ⟨Pi1, hPi1⟩ := W.exists_walk_in_boxInt B₁ (by omega) (by omega) hu1 ha₁
  obtain ⟨u2, hu2, Pe2, hPe2⟩ :=
    W.exists_walk_enter_boxInt_top B₂ (by omega) (by omega) (by omega) hv2
  obtain ⟨Pi2, hPi2⟩ := W.exists_walk_in_boxInt B₂ (by omega) (by omega) ha₂ hu2
  obtain ⟨Pk2, hPk2⟩ := W.exists_liftOctWalk wk_out hv2
    ⟨W.hi X_out (k + 1), ⟨W.lo_le_hi _ _, le_rfl⟩, rfl⟩
  let P_k : G.Walk ((W.ray k).1 0) ((W.ray (k + 1)).1 (W.hi X_out (k + 1))) :=
    (W.rayPrefixWalk k).append
      (Pk1.append (Pe1.append (Pi1.append (J.append (Pi2.append (Pe2.reverse.append Pk2))))))
  obtain ⟨Pl, hPl⟩ := W.exists_liftOctWalk wk1
    ⟨W.lo (k + 1) (k + 1), ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩
    ⟨W.hi X_out k, ⟨W.lo_le_hi _ _, le_rfl⟩, rfl⟩
  let P_k1 : G.Walk ((W.ray (k + 1)).1 0) ((W.ray k).1 (W.hi X_out k)) :=
    (W.rayPrefixWalk (k + 1)).append Pl
  have hPk_mem : ∀ z ∈ P_k.support,
      z ∈ (W.rayPrefixWalk k).support ∨ z ∈ W.octWalkTube wk_in ∨
      z ∈ BrickWall.boxInt W B₁ ∨ z ∈ J.support ∨ z ∈ BrickWall.boxInt W B₂ ∨
      z ∈ W.octWalkTube wk_out := by
    intro z hz
    simp only [P_k, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hPk1 z h))
    · rcases hPe1 z h with hn | hi
      · exact Or.inr (Or.inl (Or.inl (Set.mem_iUnion.mpr
          ⟨(B₁.xL + 2, B₁.yB), Set.mem_iUnion.mpr ⟨Walk.end_mem_support wk_in, hn⟩⟩)))
      · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inl (hPi1 z h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hPi2 z h)))))
    · rcases hPe2 z h with hn | hi
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Set.mem_iUnion.mpr
          ⟨(B₂.xL + 2, B₂.yT), Set.mem_iUnion.mpr
            ⟨Walk.start_mem_support wk_out, hn⟩⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hPk2 z h)))))
  have hPk1_mem : ∀ z ∈ P_k1.support,
      z ∈ (W.rayPrefixWalk (k + 1)).support ∨ z ∈ W.octWalkTube wk1 := by
    intro z hz
    rw [Walk.mem_support_append_iff] at hz
    rcases hz with h | h
    · exact Or.inl h
    · exact Or.inr (hPl z h)
  have hoct_in_1 : List.Disjoint wk_in.support wk1.support := fun a h1 h2 ↦ by
    rcases hwk_in_mem a h1 with h1 | h1 <;>
      rcases hwk1_mem a h2 with h2 | h2 | h2 | h2 | h2 <;> omega
  have hoct_out_1 : List.Disjoint wk_out.support wk1.support := fun a h1 h2 ↦ by
    rcases hwk_out_mem a h1 with h1 | h1 | h1 | h1 <;>
      rcases hwk1_mem a h2 with h2 | h2 | h2 | h2 | h2 <;> dsimp [Y_high, X_far] at * <;> omega
  refine W.hasWireSwap_of_frame_and_pair hUsed hk hY hXfar hXout P_k P_k1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- `List.Disjoint P_k.support P_k1.support`
    intro z hzk hzk1
    rcases hPk_mem z hzk with h1 | h1 | h1 | h1 | h1 | h1 <;>
      rcases hPk1_mem z hzk1 with h2 | h2
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_rayPrefixWalk (by omega)) h1 h2
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_octWalkTube_of_not_mem le_rfl wk1
        fun hm ↦ by rcases hwk1_mem _ hm with h | h | h | h | h <;> omega) h1 h2
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_octWalkTube_of_not_mem le_rfl wk_in
        fun hm ↦ by rcases hwk_in_mem _ hm with h | h <;> omega) h2 h1
    · exact Set.disjoint_left.mp (W.octWalkTube_disjoint le_rfl le_rfl hoct_in_1) h1 h2
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_boxInt B₁ (by omega)) h2 h1
    · exact (hwk1_ext1 h2).2 (Or.inl h1)
    · exact Set.disjoint_left.mp (hJ_disj_pref ⟨k + 1, hk⟩) h1 h2
    · exact Set.disjoint_left.mp (hJ_tube le_rfl wk1 hwk1_cond) h1 h2
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_boxInt B₂ (by omega)) h2 h1
    · exact (hwk1_ext2 h2).2 (Or.inl h1)
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_octWalkTube_of_not_mem (by omega)
        wk_out fun hm ↦ by
          rcases hwk_out_mem _ hm with h | h | h | h <;> dsimp [Y_high, X_far] at * <;> omega)
        h2 h1
    · exact Set.disjoint_left.mp (W.octWalkTube_disjoint (by omega) le_rfl hoct_out_1) h1 h2
  · -- `P_k` avoids `Used`
    intro z hz hu
    rcases hPk_mem z hz with h | h | h | h | h | h
    · exact Set.disjoint_left.mp hUsed hu (W.rayPrefixWalk_subset_allVerts k h)
    · exact Set.disjoint_left.mp hUsed hu
        (W.octVerts_subset_allVerts (W.octWalkTube_subset_octVerts le_rfl wk_in h))
    · exact Set.disjoint_left.mp hUsed hu
        (W.octVerts_subset_allVerts (BrickWall.boxInt_subset_octVerts W B₁ h))
    · exact hJ_Used z h (Or.inl hu)
    · exact Set.disjoint_left.mp hUsed hu
        (W.octVerts_subset_allVerts (BrickWall.boxInt_subset_octVerts W B₂ h))
    · exact Set.disjoint_left.mp hUsed hu
        (W.octVerts_subset_allVerts (W.octWalkTube_subset_octVerts (by omega) wk_out h))
  · -- `P_k1` avoids `Used`
    intro z hz hu
    rcases hPk1_mem z hz with h | h
    · exact Set.disjoint_left.mp hUsed hu (W.rayPrefixWalk_subset_allVerts (k + 1) h)
    · exact Set.disjoint_left.mp hUsed hu
        (W.octVerts_subset_allVerts (W.octWalkTube_subset_octVerts le_rfl wk1 h))
  · -- `P_k` avoids future ray tails past `X_out`
    intro z hz j s hs
    have hj := j.2
    rcases hPk_mem z hz with h | h | h | h | h | h
    · exact W.not_ray_gt_hi_of_mem_rayPrefixWalk (by omega) hs h
    · exact W.not_ray_gt_hi_of_mem_octWalkTube le_rfl wk_in
        (fun a ha ↦ by
          rcases hwk_in_mem a ha with h' | h' <;> dsimp [X_far, X_out] at * <;> omega)
        h (by omega) hs
    · exact W.not_ray_gt_hi_of_mem_boxInt (by dsimp [X_far, X_out]; omega) h hs
    · have hhi : W.hi X_J j.1 ≤ W.hi X_out j.1 :=
        W.hi_le_hi (by omega) (by dsimp [X_far, X_out]; omega)
      exact hJ_tail z h j s (by omega)
    · exact W.not_ray_gt_hi_of_mem_boxInt (by dsimp [X_far, X_out]; omega) h hs
    · exact W.not_ray_gt_hi_of_mem_octWalkTube (by omega) wk_out
        (fun a ha ↦ by rcases hwk_out_mem a ha with h' | h' | h' | h' <;>
          dsimp [X_far, X_out] at * <;> omega) h (by omega) hs
  · -- `P_k1` avoids future ray tails past `X_out`
    intro z hz j s hs
    have hj := j.2
    rcases hPk1_mem z hz with h | h
    · exact W.not_ray_gt_hi_of_mem_rayPrefixWalk (by omega) hs h
    · exact W.not_ray_gt_hi_of_mem_octWalkTube le_rfl wk1
        (fun a ha ↦ by rcases hwk1_mem a ha with h' | h' | h' | h' | h' <;>
          dsimp [X_far, X_out] at * <;> omega) h (by omega) hs
  · -- `P_k` avoids all frame wires `i ≠ k, k + 1`
    intro i hi
    have hfr1 := W.disjoint_octFrameWalk_box (diagOff := diagOff) (Y_high := Y_high)
      (X_far := X_far) (X_out := X_out) (hk := hk) (hY := hY) (hXfar := hXfar) (hXout := hXout)
      (B := B₁) (by omega) (by dsimp [Y_high]; omega) (by dsimp [X_far]; omega) (by omega) hi
    have hfr2 := W.disjoint_octFrameWalk_box (diagOff := diagOff) (Y_high := Y_high)
      (X_far := X_far) (X_out := X_out) (hk := hk) (hY := hY) (hXfar := hXfar) (hXout := hXout)
      (B := B₂) (by omega) (by dsimp [Y_high]; omega) (by dsimp [X_far]; omega) (by omega) hi
    let fw := octFrameWalk m k diagOff Y_high X_far X_out hk hY hXfar hXout i
    have hfw_cond : ∀ a ∈ fw.support,
        (a.2 ≤ m - 1 ∨ diagOff ≤ a.1 - a.2) ∧
        (a.1 < B₁.xL ∨ B₁.xR < a.1 ∨ a.2 < B₁.yB ∨ B₁.yT < a.2) ∧
        (a.1 < B₂.xL ∨ B₂.xR < a.1 ∨ a.2 < B₂.yB ∨ B₂.yT < a.2) := by
      intro a ha
      refine ⟨octFrameWalk_avoid_diagStrip hi a ha, ?_, ?_⟩
      · by_contra hc; push Not at hc
        exact octFrameWalk_disjoint_cavity hi ha
          ⟨by omega, Or.inr ⟨by omega, by dsimp [Y_high]; omega, by dsimp [X_far]; omega⟩⟩
      · by_contra hc; push Not at hc
        exact octFrameWalk_disjoint_cavity hi ha
          ⟨by omega, Or.inr ⟨by omega, by dsimp [Y_high]; omega, by dsimp [X_far]; omega⟩⟩
    rw [Set.disjoint_left]; intro z hz hfr
    have hi2 := i.2
    rcases hPk_mem z hz with h | h | h | h | h | h
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefix_frame (Or.inl rfl) hi) h hfr
    · exact Set.disjoint_left.mp (W.disjoint_cavity_octWalk_frame le_rfl wk_in
        (fun a ha ↦ by rcases hwk_in_mem a ha with h' | h' <;>
          [exact ⟨by omega, Or.inl (by omega)⟩;
           exact ⟨by omega, Or.inr ⟨by omega, by dsimp [Y_high]; omega,
             by dsimp [X_far]; omega⟩⟩]) hi) h hfr
    · rcases hfr with hf1 | hf2
      · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_boxInt B₁ (by omega)) hf1 h
      · exact (hfr1 hf2).2 (Or.inl h)
    · rcases hfr with hf1 | hf2
      · exact Set.disjoint_left.mp (hJ_disj_pref i) h hf1
      · exact Set.disjoint_left.mp (hJ_tube le_rfl fw hfw_cond) h hf2
    · rcases hfr with hf1 | hf2
      · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_boxInt B₂ (by omega)) hf1 h
      · exact (hfr2 hf2).2 (Or.inl h)
    · exact Set.disjoint_left.mp (W.disjoint_cavity_octWalk_frame (by omega) wk_out
        (fun a ha ↦ by
          rcases hwk_out_mem a ha with h' | h' | h' | h'
          · exact ⟨by omega, Or.inr ⟨by dsimp [Y_high] at *; omega, by omega,
              by dsimp [X_far]; omega⟩⟩
          · exact ⟨by omega, Or.inr ⟨by dsimp [Y_high] at *; omega, by omega, by omega⟩⟩
          · exact ⟨by omega, Or.inr ⟨by dsimp [X_far] at *; omega, by omega, by omega⟩⟩
          · exact ⟨by omega, Or.inl (by omega)⟩) hi) h hfr
  · -- `P_k1` avoids all frame wires `i ≠ k, k + 1`
    intro i hi
    rw [Set.disjoint_left]; intro z hz hfr
    rcases hPk1_mem z hz with h | h
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefix_frame (Or.inr rfl) hi) h hfr
    · exact Set.disjoint_left.mp (W.disjoint_cavity_octWalk_frame le_rfl wk1
        (fun a ha ↦ by
          rcases hwk1_mem a ha with h' | h' | h' | h' | h'
          · exact ⟨by omega, Or.inl (by omega)⟩
          · exact ⟨by omega, Or.inr ⟨by omega, by dsimp [Y_high]; omega,
              by dsimp [X_far]; omega⟩⟩
          · exact ⟨by omega, Or.inr ⟨by omega, by dsimp [Y_high]; omega,
              by dsimp [X_far]; omega⟩⟩
          · exact ⟨by omega, Or.inr ⟨by omega, by dsimp [Y_high]; omega,
              by dsimp [X_far]; omega⟩⟩
          · exact ⟨by omega, Or.inl (by omega)⟩) hi) h hfr

end TwoBlockJumpDiag

section TwoBlockJumpBot

variable {V : Type u} {G : SimpleGraph V}

private lemma exists_botSwap_octWalks
    {m k Y_base X_lift X_J : ℕ} (hk : k + 1 < m)
    (hY_base : m + 12 ≤ Y_base) (hX_lift : Y_base + 2 * m + 6 ≤ X_lift) (_hXJ : m ≤ X_J)
    {B₁ B₂ : BoxSpec}
    (hB1w : B₁.xL + 6 ≤ B₁.xR) (hB1h : B₁.yB + 6 ≤ B₁.yT)
    (hB2w : B₂.xL + 6 ≤ B₂.xR) (hB2h : B₂.yB + 6 ≤ B₂.yT)
    (hB_sep : B₁.xR + 6 ≤ B₂.xL)
    (hB1_yB : Y_base + m + 6 ≤ B₁.yB) (hB2_yB : Y_base + m + 6 ≤ B₂.yB)
    (hB1_xL_lift : X_lift + 2 * m + 10 ≤ B₁.xL)
    (hB1_xL_top : max B₁.yT B₂.yT + 2 * m + 16 ≤ B₁.xL) :
    ∃ (X_out : ℕ) (_ : max X_J (max B₁.xR B₂.xR) + 4 ≤ X_out)
      (wk_L : octGridGraph.Walk (k, k) (B₁.xL + 2, B₁.yB))
      (wk_R : octGridGraph.Walk (B₂.xL + 2, B₂.yT) (X_out, k + 1))
      (wOther : ∀ (i : Fin m), i.1 ≠ k →
        octGridGraph.Walk (i.1, i.1) (X_out, (swapFin m k hk i).1)),
      (∀ a ∈ wk_L.support, a.1 ≤ X_out) ∧
      (∀ a ∈ wk_R.support, a.1 ≤ X_out) ∧
      (∀ (i : Fin m) (hi : i.1 ≠ k) a, a ∈ (wOther i hi).support →
        a.1 ≤ X_out ∧ (a.1 ≤ X_lift + 1 ∨ Y_base ≤ a.2 ∨ X_J + 4 ≤ a.1) ∧
        (a.1 < B₁.xL ∨ B₁.xR < a.1 ∨ a.2 < B₁.yB ∨ B₁.yT < a.2) ∧
        (a.1 < B₂.xL ∨ B₂.xR < a.1 ∨ a.2 < B₂.yB ∨ B₂.yT < a.2)) ∧
      (∀ (i j : Fin m) (hi : i.1 ≠ k) (hj : j.1 ≠ k), i ≠ j →
        List.Disjoint (wOther i hi).support (wOther j hj).support) ∧
      (∀ (i : Fin m) (hi : i.1 ≠ k), List.Disjoint wk_L.support (wOther i hi).support) ∧
      (∀ (i : Fin m) (hi : i.1 ≠ k), List.Disjoint wk_R.support (wOther i hi).support) := by
  have hB1o := B₁.hoct
  have hB2o := B₂.hoct
  let Y_high := max B₁.yT B₂.yT + 6
  let X_far := max (B₂.xR + 6) (Y_high + 2 * m + 20)
  let X_mid := max (X_far + 4 + m) (X_J + 6)
  let X_out := X_mid + 4 + m
  have hY1 : B₁.yT + 6 ≤ Y_high := by dsimp [Y_high]; omega
  have hY2 : B₂.yT + 6 ≤ Y_high := by dsimp [Y_high]; omega
  have hY_top : Y_high + 2 * m + 10 ≤ B₁.xL := by dsimp [Y_high]; omega
  have hXfar1 : B₂.xR + 6 ≤ X_far := le_max_left _ _
  have hXfar2 : Y_high + 2 * m + 20 ≤ X_far := le_max_right _ _
  have hXmid1 : X_far + 4 + m ≤ X_mid := le_max_left _ _
  have hXmid2 : X_J + 6 ≤ X_mid := le_max_right _ _
  have hXout : X_out = X_mid + 4 + m := rfl
  let xLift : Fin m → ℕ := fun i ↦ Y_base + m + 2 + (m - 1 - i.1)
  have hxLift_bd : ∀ i : Fin m,
      Y_base + m + 2 ≤ xLift i ∧ xLift i ≤ X_lift - 2 := fun i ↦ by
    have := i.2; dsimp [xLift]; omega
  let wLift : ∀ i : Fin m, octGridGraph.Walk (i.1, i.1) (X_lift + 1, Y_base + i.1) := fun i ↦
    have hi := i.2; have hxl := hxLift_bd i
    ((octHoriz i.1 i.1 (xLift i) le_rfl (by omega)).append
      (octVert (xLift i) i.1 (Y_base + i.1) (by omega) (by omega))).append
      (octHoriz (Y_base + i.1) (xLift i) (X_lift + 1) (by omega) (by omega))
  let xDrop : Fin m → ℕ := fun j ↦ X_mid + 2 + j.1
  have hxDrop_bd : ∀ j : Fin m, X_mid + 2 ≤ xDrop j ∧ xDrop j + 2 ≤ X_out := fun j ↦ by
    have := j.2; dsimp [xDrop]; omega
  let wDrop : ∀ j : Fin m, octGridGraph.Walk (X_mid, Y_base + j.1) (X_out, j.1) := fun j ↦
    have hj := j.2; have hxd := hxDrop_bd j
    ((octHoriz (Y_base + j.1) X_mid (xDrop j) (by omega) (by omega)).append
      (octVert (xDrop j) (Y_base + j.1) j.1 (by omega) (by omega))).append
      (octHoriz j.1 (xDrop j) X_out (by omega) (by omega))
  let xUp : Fin m → ℕ := fun i ↦ max X_lift Y_high + 2 + m + (m - 1 - i.1)
  let yTop : Fin m → ℕ := fun i ↦ Y_high + 2 + (i.1 - (k + 2))
  let xDn : Fin m → ℕ := fun i ↦ X_far + 4 + (i.1 - (k + 2))
  have hxUp_bd : ∀ i : Fin m,
      X_lift + 2 ≤ xUp i ∧ Y_high + m + 2 ≤ xUp i ∧ xUp i ≤ B₁.xL - 4 := fun i ↦ by
    have := i.2; dsimp [xUp]; omega
  have hyTop_bd : ∀ i : Fin m, Y_high + 2 ≤ yTop i ∧ yTop i ≤ Y_high + m := fun i ↦ by
    have := i.2; dsimp [yTop]; omega
  have hxDn_bd : ∀ i : Fin m, X_far + 4 ≤ xDn i ∧ xDn i + 1 ≤ X_mid := fun i ↦ by
    have := i.2; dsimp [xDn]; omega
  let wk1_mid : octGridGraph.Walk (X_lift + 1, Y_base + (k + 1)) (X_mid, Y_base + k) :=
    ((((octHoriz (Y_base + (k + 1)) (X_lift + 1) (B₁.xL - 2) (by omega) (by omega)).append
      (octVert (B₁.xL - 2) (Y_base + (k + 1)) (B₁.yT + 2) (by omega) (by omega))).append
      (octHoriz (B₁.yT + 2) (B₁.xL - 2) (B₁.xR + 2) (by omega) (by omega))).append
      (octVert (B₁.xR + 2) (B₁.yT + 2) (Y_base + k) (by omega) (by omega))).append
      (octHoriz (Y_base + k) (B₁.xR + 2) X_mid (by omega) (by omega))
  let wMid : ∀ (i : Fin m), i.1 ≠ k →
      octGridGraph.Walk (X_lift + 1, Y_base + i.1)
        (X_mid, Y_base + (swapFin m k hk i).1) := fun i hi ↦
    if h1 : i.1 = k + 1 then
      wk1_mid.copy (by rw [h1]) (by
        have hi' : i = ⟨k + 1, hk⟩ := Fin.ext h1
        rw [hi', swapFin_apply_k1])
    else if h2 : i.1 < k then
      have hi2 := i.2
      (octHoriz (Y_base + i.1) (X_lift + 1) X_mid (by omega) (by omega)).copy rfl
        (by rw [swapFin_apply_other m k hk hi h1])
    else
      have hi2 := i.2; have hxu := hxUp_bd i; have hyt := hyTop_bd i; have hxd := hxDn_bd i
      ((((octHoriz (Y_base + i.1) (X_lift + 1) (xUp i) (by omega) (by omega)).append
          (octVert (xUp i) (Y_base + i.1) (yTop i) (by omega) (by omega))).append
          (octHoriz (yTop i) (xUp i) (xDn i) (by omega) (by omega))).append
          (octVert (xDn i) (yTop i) (Y_base + i.1) (by omega) (by omega))).append
          (octHoriz (Y_base + i.1) (xDn i) X_mid (by omega) (by omega)) |>.copy rfl
        (by rw [swapFin_apply_other m k hk hi h1])
  let wOther : ∀ (i : Fin m), i.1 ≠ k →
      octGridGraph.Walk (i.1, i.1) (X_out, (swapFin m k hk i).1) := fun i hi ↦
    ((wLift i).append (wMid i hi)).append (wDrop (swapFin m k hk i))
  let wk_in : octGridGraph.Walk (X_lift + 1, Y_base + k) (B₁.xL + 2, B₁.yB) :=
    (octHoriz (Y_base + k) (X_lift + 1) (B₁.xL + 2) (by omega) (by omega)).append
      (octVert (B₁.xL + 2) (Y_base + k) B₁.yB (by omega) (by omega))
  let wk_out : octGridGraph.Walk (B₂.xL + 2, B₂.yT) (X_mid, Y_base + (k + 1)) :=
    (((octVert (B₂.xL + 2) B₂.yT Y_high (by omega) (by omega)).append
      (octHoriz Y_high (B₂.xL + 2) (X_far + 1) (by omega) (by omega))).append
      (octVert (X_far + 1) Y_high (Y_base + (k + 1)) (by omega) (by omega))).append
      (octHoriz (Y_base + (k + 1)) (X_far + 1) X_mid (by omega) (by omega))
  let wk_L : octGridGraph.Walk (k, k) (B₁.xL + 2, B₁.yB) :=
    (wLift ⟨k, by omega⟩).append wk_in
  let wk_R : octGridGraph.Walk (B₂.xL + 2, B₂.yT) (X_out, k + 1) :=
    wk_out.append (wDrop ⟨k + 1, hk⟩)
  have hwLift_mem : ∀ (i : Fin m) a, a ∈ (wLift i).support →
      (a.2 = i.1 ∧ i.1 ≤ a.1 ∧ a.1 ≤ xLift i) ∨
      (a.1 = xLift i ∧ i.1 ≤ a.2 ∧ a.2 ≤ Y_base + i.1) ∨
      (a.2 = Y_base + i.1 ∧ xLift i ≤ a.1 ∧ a.1 ≤ X_lift + 1) := by
    intro i a ha; have hi := i.2; have hxl := hxLift_bd i
    simp only [wLift, Walk.mem_support_append_iff, mem_support_octHoriz, mem_support_octVert] at ha
    rcases ha with (h | h) | h
    · exact Or.inl ⟨h.1, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨h.1, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨h.1, by omega, by omega⟩)
  have hwDrop_mem : ∀ (j : Fin m) a, a ∈ (wDrop j).support →
      (a.2 = Y_base + j.1 ∧ X_mid ≤ a.1 ∧ a.1 ≤ xDrop j) ∨
      (a.1 = xDrop j ∧ j.1 ≤ a.2 ∧ a.2 ≤ Y_base + j.1) ∨
      (a.2 = j.1 ∧ xDrop j ≤ a.1 ∧ a.1 ≤ X_out) := by
    intro j a ha; have hj := j.2; have hxd := hxDrop_bd j
    simp only [wDrop, Walk.mem_support_append_iff, mem_support_octHoriz, mem_support_octVert] at ha
    rcases ha with (h | h) | h
    · exact Or.inl ⟨h.1, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨h.1, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨h.1, by omega, by omega⟩)
  have hwk1_mem : ∀ a ∈ wk1_mid.support,
      (a.2 = Y_base + (k + 1) ∧ X_lift + 1 ≤ a.1 ∧ a.1 ≤ B₁.xL - 2) ∨
      (a.1 = B₁.xL - 2 ∧ Y_base + (k + 1) ≤ a.2 ∧ a.2 ≤ B₁.yT + 2) ∨
      (a.2 = B₁.yT + 2 ∧ B₁.xL - 2 ≤ a.1 ∧ a.1 ≤ B₁.xR + 2) ∨
      (a.1 = B₁.xR + 2 ∧ Y_base + k ≤ a.2 ∧ a.2 ≤ B₁.yT + 2) ∨
      (a.2 = Y_base + k ∧ B₁.xR + 2 ≤ a.1 ∧ a.1 ≤ X_mid) := by
    intro a ha
    simp only [wk1_mid, Walk.mem_support_append_iff, mem_support_octHoriz,
      mem_support_octVert] at ha
    rcases ha with (((h | h) | h) | h) | h
    · exact Or.inl ⟨h.1, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨h.1, by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, by omega, by omega⟩)))
  have hwMid_mem : ∀ (i : Fin m) (hi : i.1 ≠ k) a, a ∈ (wMid i hi).support →
      (i.1 = k + 1 ∧ a ∈ wk1_mid.support) ∨
      (i.1 < k ∧ a.2 = Y_base + i.1 ∧ X_lift + 1 ≤ a.1 ∧ a.1 ≤ X_mid) ∨
      (k + 2 ≤ i.1 ∧
        ((a.2 = Y_base + i.1 ∧ X_lift + 1 ≤ a.1 ∧ a.1 ≤ xUp i) ∨
         (a.1 = xUp i ∧ Y_base + i.1 ≤ a.2 ∧ a.2 ≤ yTop i) ∨
         (a.2 = yTop i ∧ xUp i ≤ a.1 ∧ a.1 ≤ xDn i) ∨
         (a.1 = xDn i ∧ Y_base + i.1 ≤ a.2 ∧ a.2 ≤ yTop i) ∨
         (a.2 = Y_base + i.1 ∧ xDn i ≤ a.1 ∧ a.1 ≤ X_mid))) := by
    intro i hi a ha; have hi2 := i.2
    have hxu := hxUp_bd i; have hyt := hyTop_bd i; have hxd := hxDn_bd i
    dsimp only [wMid] at ha
    split_ifs at ha with h1 h2
    · rw [Walk.support_copy] at ha; exact Or.inl ⟨h1, ha⟩
    · rw [Walk.support_copy, mem_support_octHoriz] at ha
      exact Or.inr (Or.inl ⟨h2, ha.1, by omega, by omega⟩)
    · rw [Walk.support_copy] at ha
      simp only [Walk.mem_support_append_iff, mem_support_octHoriz, mem_support_octVert] at ha
      refine Or.inr (Or.inr ⟨by omega, ?_⟩)
      rcases ha with (((h | h) | h) | h) | h
      · exact Or.inl ⟨h.1, by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨h.1, by omega, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h.1, by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, by omega, by omega⟩)))
  have hwk_in_mem : ∀ a ∈ wk_in.support,
      (a.2 = Y_base + k ∧ X_lift + 1 ≤ a.1 ∧ a.1 ≤ B₁.xL + 2) ∨
      (a.1 = B₁.xL + 2 ∧ Y_base + k ≤ a.2 ∧ a.2 ≤ B₁.yB) := by
    intro a ha
    simp only [wk_in, Walk.mem_support_append_iff, mem_support_octHoriz, mem_support_octVert] at ha
    rcases ha with h | h <;>
      [exact Or.inl ⟨h.1, by omega, by omega⟩; exact Or.inr ⟨h.1, by omega, by omega⟩]
  have hwk_out_mem : ∀ a ∈ wk_out.support,
      (a.1 = B₂.xL + 2 ∧ B₂.yT ≤ a.2 ∧ a.2 ≤ Y_high) ∨
      (a.2 = Y_high ∧ B₂.xL + 2 ≤ a.1 ∧ a.1 ≤ X_far + 1) ∨
      (a.1 = X_far + 1 ∧ Y_base + (k + 1) ≤ a.2 ∧ a.2 ≤ Y_high) ∨
      (a.2 = Y_base + (k + 1) ∧ X_far + 1 ≤ a.1 ∧ a.1 ≤ X_mid) := by
    intro a ha
    simp only [wk_out, Walk.mem_support_append_iff, mem_support_octHoriz, mem_support_octVert] at ha
    rcases ha with ((h | h) | h) | h
    · exact Or.inl ⟨h.1, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨h.1, by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.1, by omega, by omega⟩))
  have hwLift_bd : ∀ (i : Fin m) a, a ∈ (wLift i).support →
      a.1 ≤ X_lift + 1 ∧ (a.1 = X_lift + 1 → a.2 = Y_base + i.1) := by
    intro i a ha; have hi := i.2; have hxl := hxLift_bd i
    rcases hwLift_mem i a ha with h | h | h <;> omega
  have hwDrop_bd : ∀ (j : Fin m) a, a ∈ (wDrop j).support →
      X_mid ≤ a.1 ∧ a.1 ≤ X_out ∧ (a.1 = X_mid → a.2 = Y_base + j.1) := by
    intro j a ha; have hj := j.2; have hxd := hxDrop_bd j
    rcases hwDrop_mem j a ha with h | h | h <;> omega
  have hwMid_bd : ∀ (i : Fin m) (hi : i.1 ≠ k) a, a ∈ (wMid i hi).support →
      X_lift + 1 ≤ a.1 ∧ a.1 ≤ X_mid ∧ Y_base ≤ a.2 ∧
      (a.1 = X_lift + 1 → a.2 = Y_base + i.1) ∧
      (a.1 = X_mid → a.2 = Y_base + (swapFin m k hk i).1) := by
    intro i hi a ha; have hi2 := i.2
    have hxu := hxUp_bd i; have hyt := hyTop_bd i; have hxd := hxDn_bd i
    rcases hwMid_mem i hi a ha with ⟨h1, hm⟩ | ⟨h2, hy, hx1, hx2⟩ | ⟨h3, hm⟩
    · have hsw : (swapFin m k hk i).1 = k := by
        have : i = ⟨k + 1, hk⟩ := Fin.ext h1; rw [this, swapFin_apply_k1]
      rcases hwk1_mem a hm with h | h | h | h | h <;> omega
    · have hsw : (swapFin m k hk i).1 = i.1 := by
        rw [swapFin_apply_other m k hk hi (by omega)]
      omega
    · have hsw : (swapFin m k hk i).1 = i.1 := by
        rw [swapFin_apply_other m k hk hi (by omega)]
      rcases hm with h | h | h | h | h <;> omega
  have hwLift_disj : ∀ (i j : Fin m), i ≠ j →
      List.Disjoint (wLift i).support (wLift j).support := by
    have hlt : ∀ (i j : Fin m), i.1 < j.1 →
        List.Disjoint (wLift i).support (wLift j).support := fun i j hij a h1 h2 ↦ by
      have hi := i.2; have hj := j.2
      have hli : xLift j < xLift i := by dsimp [xLift]; omega
      have h1b := hxLift_bd i; have h2b := hxLift_bd j
      rcases hwLift_mem i a h1 with h1 | h1 | h1 <;>
        rcases hwLift_mem j a h2 with h2 | h2 | h2 <;> omega
    intro i j hij
    rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with h | h
    · exact hlt i j h
    · exact (hlt j i h).symm
  have hwDrop_disj : ∀ (i j : Fin m), i ≠ j →
      List.Disjoint (wDrop i).support (wDrop j).support := by
    have hlt : ∀ (i j : Fin m), i.1 < j.1 →
        List.Disjoint (wDrop i).support (wDrop j).support := fun i j hij a h1 h2 ↦ by
      have hi := i.2; have hj := j.2
      have hdi : xDrop i < xDrop j := by dsimp [xDrop]; omega
      have h1b := hxDrop_bd i; have h2b := hxDrop_bd j
      rcases hwDrop_mem i a h1 with h1 | h1 | h1 <;>
        rcases hwDrop_mem j a h2 with h2 | h2 | h2 <;> omega
    intro i j hij
    rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with h | h
    · exact hlt i j h
    · exact (hlt j i h).symm
  have hwMid_disj : ∀ (i j : Fin m) (hi : i.1 ≠ k) (hj : j.1 ≠ k), i ≠ j →
      List.Disjoint (wMid i hi).support (wMid j hj).support := by
    have hlt : ∀ (i j : Fin m) (hi : i.1 ≠ k) (hj : j.1 ≠ k), i.1 < j.1 →
        List.Disjoint (wMid i hi).support (wMid j hj).support := fun i j hi hj hij a h1 h2 ↦ by
      have hi2 := i.2; have hj2 := j.2
      have hxui := hxUp_bd i; have hyti := hyTop_bd i; have hxdi := hxDn_bd i
      have hxuj := hxUp_bd j; have hytj := hyTop_bd j; have hxdj := hxDn_bd j
      rcases hwMid_mem i hi a h1 with ⟨h1a, h1⟩ | ⟨h1a, h1b, h1c, h1d⟩ | ⟨h1a, h1⟩ <;>
        rcases hwMid_mem j hj a h2 with ⟨h2a, h2⟩ | ⟨h2a, h2b, h2c, h2d⟩ | ⟨h2a, h2⟩
      · omega
      · omega
      · rcases hwk1_mem a h1 with h1 | h1 | h1 | h1 | h1 <;>
          rcases h2 with h2 | h2 | h2 | h2 | h2 <;> omega
      · rcases hwk1_mem a h2 with h2 | h2 | h2 | h2 | h2 <;> omega
      · omega
      · rcases h2 with h2 | h2 | h2 | h2 | h2 <;> omega
      · omega
      · omega
      · have hxu_gt : xUp j < xUp i := by dsimp [xUp]; omega
        have hyt_lt : yTop i < yTop j := by dsimp [yTop]; omega
        have hxd_lt : xDn i < xDn j := by dsimp [xDn]; omega
        rcases h1 with h1 | h1 | h1 | h1 | h1 <;>
          rcases h2 with h2 | h2 | h2 | h2 | h2 <;> omega
    intro i j hi hj hij
    rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with h | h
    · exact hlt i j hi hj h
    · exact (hlt j i hj hi h).symm
  refine ⟨X_out, by omega, wk_L, wk_R, wOther, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [Walk.mem_support_append_iff] at ha
    rcases ha with ha | ha
    · have := hwLift_bd ⟨k, by omega⟩ a ha; omega
    · rcases hwk_in_mem a ha with h' | h' <;> omega
  · intro a ha
    rw [Walk.mem_support_append_iff] at ha
    rcases ha with ha | ha
    · rcases hwk_out_mem a ha with h' | h' | h' | h' <;> omega
    · exact (hwDrop_bd ⟨k + 1, hk⟩ a ha).2.1
  · intro i hi a ha; have hi2 := i.2
    have hxu := hxUp_bd i; have hyt := hyTop_bd i; have hxd := hxDn_bd i
    simp only [wOther, Walk.mem_support_append_iff] at ha
    rcases ha with (h | h) | h
    · have hb := hwLift_bd i a h
      exact ⟨by omega, Or.inl hb.1, Or.inl (by omega), Or.inl (by omega)⟩
    · have hb := hwMid_bd i hi a h
      refine ⟨by omega, Or.inr (Or.inl hb.2.2.1), ?_, ?_⟩
      · rcases hwMid_mem i hi a h with ⟨_, hm⟩ | ⟨_, _, _, _⟩ | ⟨_, hm⟩
        · rcases hwk1_mem a hm with h' | h' | h' | h' | h'
          · exact Or.inl (by omega)
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inr (Or.inr (by omega)))
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · rcases hm with h' | h' | h' | h' | h'
          · exact Or.inr (Or.inr (Or.inl (by omega)))
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inr (Or.inr (by omega)))
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (Or.inl (by omega)))
      · rcases hwMid_mem i hi a h with ⟨_, hm⟩ | ⟨_, _, _, _⟩ | ⟨_, hm⟩
        · rcases hwk1_mem a hm with h' | h' | h' | h' | h'
          · exact Or.inl (by omega)
          · exact Or.inl (by omega)
          · exact Or.inl (by omega)
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · rcases hm with h' | h' | h' | h' | h'
          · exact Or.inr (Or.inr (Or.inl (by omega)))
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inr (Or.inr (by omega)))
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (Or.inl (by omega)))
    · have hb := hwDrop_bd (swapFin m k hk i) a h
      exact ⟨hb.2.1, Or.inr (Or.inr (by omega)),
        Or.inr (Or.inl (by omega)), Or.inr (Or.inl (by omega))⟩
  · intro i j hi hj hij a h1 h2
    have hsw : swapFin m k hk i ≠ swapFin m k hk j := fun h ↦ hij ((swapFin m k hk).injective h)
    have hswv : (swapFin m k hk i).1 ≠ (swapFin m k hk j).1 := fun h ↦ hsw (Fin.ext h)
    have hijv : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    simp only [wOther, Walk.mem_support_append_iff] at h1 h2
    rcases h1 with (h1 | h1) | h1 <;> rcases h2 with (h2 | h2) | h2
    · exact hwLift_disj i j hij h1 h2
    · have b1 := hwLift_bd i a h1; have b2 := hwMid_bd j hj a h2; omega
    · have b1 := hwLift_bd i a h1; have b2 := hwDrop_bd (swapFin m k hk j) a h2; omega
    · have b1 := hwMid_bd i hi a h1; have b2 := hwLift_bd j a h2; omega
    · exact hwMid_disj i j hi hj hij h1 h2
    · have b1 := hwMid_bd i hi a h1; have b2 := hwDrop_bd (swapFin m k hk j) a h2; omega
    · have b1 := hwDrop_bd (swapFin m k hk i) a h1; have b2 := hwLift_bd j a h2; omega
    · have b1 := hwDrop_bd (swapFin m k hk i) a h1; have b2 := hwMid_bd j hj a h2; omega
    · exact hwDrop_disj _ _ hsw h1 h2
  · intro i hi a h1 h2; have hi2 := i.2
    have hxu := hxUp_bd i; have hyt := hyTop_bd i; have hxd := hxDn_bd i
    simp only [wk_L, wOther, Walk.mem_support_append_iff] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with (h2 | h2) | h2
    · exact hwLift_disj ⟨k, by omega⟩ i (fun h ↦ hi (congrArg Fin.val h).symm) h1 h2
    · have b1 := hwLift_bd ⟨k, by omega⟩ a h1; have b2 := hwMid_bd i hi a h2
      dsimp only [Fin.val_mk] at b1; omega
    · have b1 := hwLift_bd ⟨k, by omega⟩ a h1
      have b2 := hwDrop_bd (swapFin m k hk i) a h2; omega
    · have b2 := hwLift_bd i a h2
      rcases hwk_in_mem a h1 with h1 | h1 <;> omega
    · rcases hwk_in_mem a h1 with h1 | h1 <;>
        rcases hwMid_mem i hi a h2 with ⟨_, h2⟩ | ⟨_, _, _, _⟩ | ⟨_, h2⟩
      · rcases hwk1_mem a h2 with h2 | h2 | h2 | h2 | h2 <;> omega
      · omega
      · rcases h2 with h2 | h2 | h2 | h2 | h2 <;> omega
      · rcases hwk1_mem a h2 with h2 | h2 | h2 | h2 | h2 <;> omega
      · omega
      · rcases h2 with h2 | h2 | h2 | h2 | h2 <;> omega
    · have b2 := hwDrop_bd (swapFin m k hk i) a h2
      rcases hwk_in_mem a h1 with h1 | h1 <;> omega
  · intro i hi a h1 h2; have hi2 := i.2
    have hxu := hxUp_bd i; have hyt := hyTop_bd i; have hxd := hxDn_bd i
    have hsw : swapFin m k hk i ≠ ⟨k + 1, hk⟩ := by
      intro h
      have := (swapFin m k hk).injective (h.trans (swapFin_apply_k m k hk).symm)
      exact hi (congrArg Fin.val this)
    have hswv : (swapFin m k hk i).1 ≠ k + 1 := fun h ↦ hsw (Fin.ext h)
    simp only [wk_R, wOther, Walk.mem_support_append_iff] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with (h2 | h2) | h2
    · have b2 := hwLift_bd i a h2
      rcases hwk_out_mem a h1 with h1 | h1 | h1 | h1 <;> omega
    · rcases hwk_out_mem a h1 with h1 | h1 | h1 | h1 <;>
        rcases hwMid_mem i hi a h2 with ⟨_, h2⟩ | ⟨_, _, _, _⟩ | ⟨_, h2⟩
      · rcases hwk1_mem a h2 with h2 | h2 | h2 | h2 | h2 <;> omega
      · omega
      · rcases h2 with h2 | h2 | h2 | h2 | h2 <;> omega
      · rcases hwk1_mem a h2 with h2 | h2 | h2 | h2 | h2 <;> omega
      · omega
      · rcases h2 with h2 | h2 | h2 | h2 | h2 <;> omega
      · rcases hwk1_mem a h2 with h2 | h2 | h2 | h2 | h2 <;> omega
      · omega
      · rcases h2 with h2 | h2 | h2 | h2 | h2 <;> omega
      · rcases hwk1_mem a h2 with h2 | h2 | h2 | h2 | h2 <;> omega
      · omega
      · rcases h2 with h2 | h2 | h2 | h2 | h2 <;> omega
    · have b2 := hwDrop_bd (swapFin m k hk i) a h2
      rcases hwk_out_mem a h1 with h1 | h1 | h1 | h1 <;> omega
    · have b1 := hwDrop_bd ⟨k + 1, hk⟩ a h1; have b2 := hwLift_bd i a h2; omega
    · have b1 := hwDrop_bd ⟨k + 1, hk⟩ a h1; have b2 := hwMid_bd i hi a h2
      dsimp only [Fin.val_mk] at b1; omega
    · exact hwDrop_disj ⟨k + 1, hk⟩ _ hsw.symm h1 h2

/-- A clean two-block jump between `BrickWall.boxInt W B₁` and `BrickWall.boxInt W B₂` passing
through the bottom strip (avoiding `x ≤ X_lift + 1 ∨ Y_base ≤ y ∨ X_J + 4 ≤ x` outside `B₁, B₂`)
realizes an adjacent wire swap of wires `k` and `k + 1` by lifting wires above `Y_base` and
dropping after `X_J`. -/
theorem BrickWall.wireSwap_of_twoBlockJump_bot (W : BrickWall G)
    {Used : Set V} (hUsed : Disjoint Used W.allVerts)
    {m k Y_base X_lift X_J : ℕ} (hk : k + 1 < m)
    (hY_base : m + 12 ≤ Y_base) (hX_lift : Y_base + 2 * m + 6 ≤ X_lift) (hXJ : m ≤ X_J)
    {B₁ B₂ : BoxSpec}
    (hB1w : B₁.xL + 6 ≤ B₁.xR) (hB1h : B₁.yB + 6 ≤ B₁.yT)
    (hB2w : B₂.xL + 6 ≤ B₂.xR) (hB2h : B₂.yB + 6 ≤ B₂.yT)
    (hB_sep : B₁.xR + 6 ≤ B₂.xL)
    (hB1_yB : Y_base + m + 6 ≤ B₁.yB) (hB2_yB : Y_base + m + 6 ≤ B₂.yB)
    (hB1_xL_lift : X_lift + 2 * m + 10 ≤ B₁.xL)
    (hB1_xL_top : max B₁.yT B₂.yT + 2 * m + 16 ≤ B₁.xL)
    {a₁ a₂ : V} (ha₁ : a₁ ∈ BrickWall.boxInt W B₁) (ha₂ : a₂ ∈ BrickWall.boxInt W B₂)
    (J : G.Walk a₁ a₂)
    (hJ_Used : ∀ z ∈ J.support, z ∉ Used ∪ W.openRayPrefixes m)
    (hJ_tail : ∀ z ∈ J.support, ∀ j : Fin m, ∀ s,
      W.hi X_J j.1 < s → z ≠ (W.ray j.1).1 s)
    (hJ_tube : ∀ {p q : ℕ × ℕ} (_hp : p.2 ≤ p.1) (w : octGridGraph.Walk p q),
      (∀ a ∈ w.support, (a.1 ≤ X_lift + 1 ∨ Y_base ≤ a.2 ∨ X_J + 4 ≤ a.1) ∧
        (a.1 < B₁.xL ∨ B₁.xR < a.1 ∨ a.2 < B₁.yB ∨ B₁.yT < a.2) ∧
        (a.1 < B₂.xL ∨ B₂.xR < a.1 ∨ a.2 < B₂.yB ∨ B₂.yT < a.2)) →
      Disjoint {z | z ∈ J.support} (W.octWalkTube w)) :
    W.HasWireSwap Used m k hk := by
  classical
  have hB1o := B₁.hoct
  have hB2o := B₂.hoct
  obtain ⟨X_out, hX_out, wk_L, wk_R, wOther, hwk_L_le, hwk_R_le, hwOther_cond,
    hwOther_disj, hwk_L_disj, hwk_R_disj⟩ :=
    exists_botSwap_octWalks hk hY_base hX_lift hXJ hB1w hB1h hB2w hB2h hB_sep hB1_yB hB2_yB
      hB1_xL_lift hB1_xL_top
  let v1 : V := (W.ray B₁.yB).1 (W.lo (B₁.xL + 2) B₁.yB)
  let v2 : V := (W.ray B₂.yT).1 (W.lo (B₂.xL + 2) B₂.yT)
  have hv1 : v1 ∈ W.node (B₁.xL + 2) B₁.yB :=
    ⟨W.lo _ _, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩
  have hv2 : v2 ∈ W.node (B₂.xL + 2) B₂.yT :=
    ⟨W.lo _ _, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩
  obtain ⟨Pk1, hPk1⟩ := W.exists_liftOctWalk wk_L
    ⟨W.lo k k, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩ hv1
  obtain ⟨u1, hu1, Pe1, hPe1⟩ :=
    W.exists_walk_enter_boxInt_bot B₁ (by omega) (by omega) (by omega) hv1
  obtain ⟨Pi1, hPi1⟩ := W.exists_walk_in_boxInt B₁ (by omega) (by omega) hu1 ha₁
  obtain ⟨u2, hu2, Pe2, hPe2⟩ :=
    W.exists_walk_enter_boxInt_top B₂ (by omega) (by omega) (by omega) hv2
  obtain ⟨Pi2, hPi2⟩ := W.exists_walk_in_boxInt B₂ (by omega) (by omega) ha₂ hu2
  obtain ⟨Pk2, hPk2⟩ := W.exists_liftOctWalk wk_R hv2
    ⟨W.hi X_out (k + 1), ⟨W.lo_le_hi _ _, le_rfl⟩, rfl⟩
  let P_k : G.Walk ((W.ray k).1 0) ((W.ray (k + 1)).1 (W.hi X_out (k + 1))) :=
    (W.rayPrefixWalk k).append
      (Pk1.append (Pe1.append (Pi1.append (J.append (Pi2.append (Pe2.reverse.append Pk2))))))
  have hPk_mem : ∀ z ∈ P_k.support,
      z ∈ (W.rayPrefixWalk k).support ∨ z ∈ W.octWalkTube wk_L ∨
      z ∈ BrickWall.boxInt W B₁ ∨ z ∈ J.support ∨ z ∈ BrickWall.boxInt W B₂ ∨
      z ∈ W.octWalkTube wk_R := by
    intro z hz
    simp only [P_k, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hPk1 z h))
    · rcases hPe1 z h with hn | hi
      · exact Or.inr (Or.inl (Or.inl (Set.mem_iUnion.mpr
          ⟨(B₁.xL + 2, B₁.yB), Set.mem_iUnion.mpr ⟨Walk.end_mem_support wk_L, hn⟩⟩)))
      · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inl (hPi1 z h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hPi2 z h)))))
    · rcases hPe2 z h with hn | hi
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Set.mem_iUnion.mpr
          ⟨(B₂.xL + 2, B₂.yT), Set.mem_iUnion.mpr
            ⟨Walk.start_mem_support wk_R, hn⟩⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hPk2 z h)))))
  have hlift_other : ∀ (i : Fin m) (hi : i.1 ≠ k),
      ∃ Q : G.Walk ((W.ray i.1).1 0)
        ((W.ray (swapFin m k hk i).1).1 (W.hi X_out (swapFin m k hk i).1)),
        ∀ z ∈ Q.support,
          z ∈ (W.rayPrefixWalk i.1).support ∨ z ∈ W.octWalkTube (wOther i hi) := by
    intro i hi
    obtain ⟨Q2, hQ2⟩ := W.exists_liftOctWalk (wOther i hi)
      ⟨W.lo i.1 i.1, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩
      ⟨W.hi X_out (swapFin m k hk i).1, ⟨W.lo_le_hi _ _, le_rfl⟩, rfl⟩
    refine ⟨(W.rayPrefixWalk i.1).append Q2, fun z hz ↦ ?_⟩
    rw [Walk.mem_support_append_iff] at hz
    rcases hz with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (hQ2 z h2)
  let P : ∀ i : Fin m,
      G.Walk ((W.ray i.1).1 0)
        ((W.ray (swapFin m k hk i).1).1 (W.hi X_out (swapFin m k hk i).1)) := fun i ↦
    if h : i.1 = k then
      P_k.copy (by rw [h]) (by
        have hi : i = ⟨k, by omega⟩ := Fin.ext h
        rw [hi, swapFin_apply_k])
    else
      (hlift_other i h).choose
  have hP_sup : ∀ (i : Fin m) z, z ∈ (P i).support →
      (i.1 = k ∧ z ∈ P_k.support) ∨
      ∃ hi : i.1 ≠ k,
        z ∈ (W.rayPrefixWalk i.1).support ∨ z ∈ W.octWalkTube (wOther i hi) := by
    intro i z hz
    dsimp only [P] at hz
    split_ifs at hz with h
    · rw [Walk.support_copy] at hz; exact Or.inl ⟨h, hz⟩
    · exact Or.inr ⟨h, (hlift_other i h).choose_spec z hz⟩
  have hJ_disj_pref : ∀ i : Fin m,
      Disjoint {z | z ∈ J.support} {z | z ∈ (W.rayPrefixWalk i.1).support} := by
    intro i; rw [Set.disjoint_left]; intro z hz hp; have hi2 := i.2
    rcases W.rayPrefixWalk_subset_openRayPrefixes_union_node i hp with hop | hnode
    · exact hJ_Used z hz (Or.inr hop)
    · have hnil : z ∈ W.octWalkTube (Walk.nil : octGridGraph.Walk (i.1, i.1) (i.1, i.1)) :=
        Or.inl (Set.mem_iUnion.mpr ⟨(i.1, i.1), Set.mem_iUnion.mpr
          ⟨Walk.start_mem_support _, hnode⟩⟩)
      exact Set.disjoint_left.mp (hJ_tube le_rfl Walk.nil fun a ha ↦ by
        rw [Walk.support_nil, List.mem_singleton] at ha; subst ha
        exact ⟨Or.inl (by omega), Or.inr (Or.inr (Or.inl (by omega))),
          Or.inr (Or.inr (Or.inl (by omega)))⟩) hz hnil
  have hPk_disj_other : ∀ (i : Fin m) (hi : i.1 ≠ k) z, z ∈ P_k.support →
      (z ∈ (W.rayPrefixWalk i.1).support ∨ z ∈ W.octWalkTube (wOther i hi)) → False := by
    intro i hi z hzk hzo; have hi2 := i.2
    have hnot_k : (k, k) ∉ (wOther i hi).support := fun hm ↦
      hwk_L_disj i hi (Walk.start_mem_support wk_L) hm
    have hnot_iL : (i.1, i.1) ∉ wk_L.support := fun hm ↦
      hwk_L_disj i hi hm (Walk.start_mem_support (wOther i hi))
    have hnot_iR : (i.1, i.1) ∉ wk_R.support := fun hm ↦
      hwk_R_disj i hi hm (Walk.start_mem_support (wOther i hi))
    have hext1 : W.octWalkTube (wOther i hi) ⊆ BrickWall.boxExt W B₁ :=
      W.octWalkTube_subset_boxExt_of_outside B₁ le_rfl _ fun a ha ↦
        (hwOther_cond i hi a ha).2.2.1
    have hext2 : W.octWalkTube (wOther i hi) ⊆ BrickWall.boxExt W B₂ :=
      W.octWalkTube_subset_boxExt_of_outside B₂ le_rfl _ fun a ha ↦
        (hwOther_cond i hi a ha).2.2.2
    rcases hPk_mem z hzk with h1 | h1 | h1 | h1 | h1 | h1 <;> rcases hzo with h2 | h2
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_rayPrefixWalk hi.symm) h1 h2
    · exact Set.disjoint_left.mp
        (W.disjoint_rayPrefixWalk_octWalkTube_of_not_mem le_rfl _ hnot_k) h1 h2
    · exact Set.disjoint_left.mp
        (W.disjoint_rayPrefixWalk_octWalkTube_of_not_mem le_rfl wk_L hnot_iL) h2 h1
    · exact Set.disjoint_left.mp (W.octWalkTube_disjoint le_rfl le_rfl (hwk_L_disj i hi)) h1 h2
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_boxInt B₁ (by omega)) h2 h1
    · exact (hext1 h2).2 (Or.inl h1)
    · exact Set.disjoint_left.mp (hJ_disj_pref i) h1 h2
    · exact Set.disjoint_left.mp (hJ_tube le_rfl (wOther i hi) fun a ha ↦
        (hwOther_cond i hi a ha).2) h1 h2
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_boxInt B₂ (by omega)) h2 h1
    · exact (hext2 h2).2 (Or.inl h1)
    · exact Set.disjoint_left.mp
        (W.disjoint_rayPrefixWalk_octWalkTube_of_not_mem (by omega) wk_R hnot_iR) h2 h1
    · exact Set.disjoint_left.mp
        (W.octWalkTube_disjoint (by omega) le_rfl (hwk_R_disj i hi)) h1 h2
  refine ⟨X_out, by omega, P, ?_, ?_, ?_⟩
  · intro i j hij z hzi hzj
    rcases hP_sup i z hzi with ⟨hik, hzk⟩ | ⟨hi, hzo1⟩ <;>
      rcases hP_sup j z hzj with ⟨hjk, hzk'⟩ | ⟨hj, hzo2⟩
    · exact hij (Fin.ext (by omega))
    · exact hPk_disj_other j hj z hzk hzo2
    · exact hPk_disj_other i hi z hzk' hzo1
    · rcases hzo1 with h1 | h1 <;> rcases hzo2 with h2 | h2
      · exact Set.disjoint_left.mp
          (W.disjoint_rayPrefixWalk_rayPrefixWalk fun h ↦ hij (Fin.ext h)) h1 h2
      · have hnot : (i.1, i.1) ∉ (wOther j hj).support := fun hm ↦
          hwOther_disj i j hi hj hij (Walk.start_mem_support _) hm
        exact Set.disjoint_left.mp
          (W.disjoint_rayPrefixWalk_octWalkTube_of_not_mem le_rfl _ hnot) h1 h2
      · have hnot : (j.1, j.1) ∉ (wOther i hi).support := fun hm ↦
          hwOther_disj i j hi hj hij hm (Walk.start_mem_support _)
        exact Set.disjoint_left.mp
          (W.disjoint_rayPrefixWalk_octWalkTube_of_not_mem le_rfl _ hnot) h2 h1
      · exact Set.disjoint_left.mp
          (W.octWalkTube_disjoint le_rfl le_rfl (hwOther_disj i j hi hj hij)) h1 h2
  · intro i z hz hu
    rcases hP_sup i z hz with ⟨_, hzk⟩ | ⟨hi, h1 | h2⟩
    · rcases hPk_mem z hzk with h | h | h | h | h | h
      · exact Set.disjoint_left.mp hUsed hu (W.rayPrefixWalk_subset_allVerts k h)
      · exact Set.disjoint_left.mp hUsed hu
          (W.octVerts_subset_allVerts (W.octWalkTube_subset_octVerts le_rfl wk_L h))
      · exact Set.disjoint_left.mp hUsed hu
          (W.octVerts_subset_allVerts (BrickWall.boxInt_subset_octVerts W B₁ h))
      · exact hJ_Used z h (Or.inl hu)
      · exact Set.disjoint_left.mp hUsed hu
          (W.octVerts_subset_allVerts (BrickWall.boxInt_subset_octVerts W B₂ h))
      · exact Set.disjoint_left.mp hUsed hu
          (W.octVerts_subset_allVerts (W.octWalkTube_subset_octVerts (by omega) wk_R h))
    · exact Set.disjoint_left.mp hUsed hu (W.rayPrefixWalk_subset_allVerts i.1 h1)
    · exact Set.disjoint_left.mp hUsed hu
        (W.octVerts_subset_allVerts (W.octWalkTube_subset_octVerts le_rfl _ h2))
  · intro i z hz j s hs; have hj := j.2; have hi2 := i.2
    rcases hP_sup i z hz with ⟨_, hzk⟩ | ⟨hi, h1 | h2⟩
    · rcases hPk_mem z hzk with h | h | h | h | h | h
      · exact W.not_ray_gt_hi_of_mem_rayPrefixWalk (by omega) hs h
      · exact W.not_ray_gt_hi_of_mem_octWalkTube le_rfl wk_L hwk_L_le h (by omega) hs
      · exact W.not_ray_gt_hi_of_mem_boxInt (by omega) h hs
      · have hhi : W.hi X_J j.1 ≤ W.hi X_out j.1 := W.hi_le_hi (by omega) (by omega)
        exact hJ_tail z h j s (by omega)
      · exact W.not_ray_gt_hi_of_mem_boxInt (by omega) h hs
      · exact W.not_ray_gt_hi_of_mem_octWalkTube (by omega) wk_R hwk_R_le h (by omega) hs
    · exact W.not_ray_gt_hi_of_mem_rayPrefixWalk (by omega) hs h1
    · exact W.not_ray_gt_hi_of_mem_octWalkTube le_rfl (wOther i hi)
        (fun a ha ↦ (hwOther_cond i hi a ha).1) h2 (by omega) hs

end TwoBlockJumpBot

end SimpleGraph
