module

public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenOuterInner

/-!
# Thomassen Uncontraction for Outer Vertices

Completes the outer case (`contractProj s(x, y) x ∈ D.outer`) of Thomassen's convex-drawing
uncontraction theorem:

* `SimpleGraph.convexDrawing_uncontract_outer_boundary`: Case II.A, where `0 ∈ N_G(x)`,
  `d - 1 ∉ N_G(x)`, and `N_G(y) \ {x} = [p, d - 1]` (`0 < p < d - 1`), splitting `D.outer`
  at `z` into `y :: x :: ...`.
* `SimpleGraph.convexDrawing_uncontract_outer`: combines Cases II.A and II.B (plus `x ↔ y`
  symmetry via `contractEdgeSwapIso` and `outerFanOfSwap`) to handle any outer vertex
  `contractProj s(x, y) x ∈ D.outer`.
-/

@[expose] public section

namespace SimpleGraph

open Complex Function Set

section OuterBoundaryUncontraction

variable {V : Type*}

/-- Outer uncontraction (Case II.A): `z ∈ D.outer`, `0 < p < d - 1`, `N_G(y) \ {x} = [p, d - 1]`,
and `N_G(x) \ {y}` avoids `(p, d - 1]`. Splits `D.outer` at `z` into `y :: x :: ...`. -/
private lemma convexDrawing_uncontract_outer_boundary [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y)
    (D : ConvexDrawing (G.contractEdge s(x, y)))
    (fan : OuterVertexFan D (contractProj s(x, y) x))
    {p : Fin fan.d} (hp0 : 0 < p.val) (hplast : p.val < fan.d - 1)
    (hy_iff : ∀ i : Fin fan.d, G.Adj y (contractLift x y x (fan.w i)) ↔ p ≤ i)
    (hx_not_gt : ∀ i : Fin fan.d, p < i → ¬ G.Adj x (contractLift x y x (fan.w i))) :
    Nonempty (ConvexDrawing G) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let π := contractProj (V := V) s(x, y)
  let z := π x
  let liftX := contractLift x y x
  let liftY := contractLift x y y
  let d := fan.d
  have hd : 3 ≤ d := fan.hd
  have hp_lt := p.isLt
  let hpA : Prop := G.Adj x (liftX (fan.w p))
  have hw_ne_z : ∀ i : Fin d, fan.w i ≠ z := fun i h ↦
    ((fan.adj_z_iff (fan.w i)).mpr ⟨i, rfl⟩).ne h.symm
  have hv_ne_xy : ∀ i : Fin d, liftX (fan.w i) ≠ x ∧ liftX (fan.w i) ≠ y :=
    fun i ↦ contractLift_ne_xy_of_ne_z (hw_ne_z i)
  have hcover : ∀ i : Fin d, G.Adj x (liftX (fan.w i)) ∨ G.Adj y (liftX (fan.w i)) := fun i ↦
    (contractLift_adj_z_iff (hw_ne_z i)).mp ((fan.adj_z_iff (fan.w i)).mpr ⟨i, rfl⟩)
  have hx0 : G.Adj x (liftX (fan.w ⟨0, by omega⟩)) :=
    (hcover ⟨0, by omega⟩).resolve_right fun hy ↦ by
      have : p.val ≤ 0 := Fin.le_def.mp ((hy_iff _).mp hy); omega
  have hylast : G.Adj y (liftX (fan.w ⟨d - 1, by omega⟩)) :=
    (hy_iff ⟨d - 1, by omega⟩).mpr (Fin.le_def.mpr (show p.val ≤ d - 1 by omega))
  -- Step 1: obtain valid split direction u (0 < cross2D (r i) u for ALL i)
  let r : Fin d → ℂ := fun i ↦ D.ν (fan.w i) - D.ν z
  have hr0 : ∀ i : Fin d, r i ≠ 0 := fun i ↦
    sub_ne_zero.mpr (D.planar.injective_vertex.ne (hw_ne_z i))
  obtain ⟨u, hu0, hcr_all, hno_cross_idx⟩ :=
    exists_split_dir_outer_boundary hd hr0 fan.φ_strictMono fan.φ_zero fan.φ_last_lt_pi (p := p)
  have hcross_u_all : ∀ v : V, v ≠ x → v ≠ y → (G.Adj x v ∨ G.Adj y v) →
      cross2D u (D.ν (π v) - D.ν z) ≠ 0 := by
    intro v hvx hvy hadj
    have hπv : π v ≠ z := fun h ↦ (contractProj_eq_z_iff'.mp h).elim hvx hvy
    have hlv : contractLift x y x (π v) = v := contractLift_proj_of_ne hvx hvy
    have hzv : (G.contractEdge s(x, y)).Adj z (π v) := by
      rw [contractLift_adj_z_iff hπv, hlv]; exact hadj
    obtain ⟨i, hi⟩ := (fan.adj_z_iff (π v)).mp hzv
    rw [← hi, cross2D_skew]
    exact neg_ne_zero.mpr (ne_of_gt (hcr_all i))
  have hno_cross : ∀ (a b : V), a ≠ x → a ≠ y → b ≠ x → b ≠ y → a ≠ b →
      G.Adj x a → G.Adj y b →
      ¬ (cross2D (D.ν (π a) - D.ν z) u * cross2D (D.ν (π a) - D.ν z) (D.ν (π b) - D.ν z) < 0 ∧
         0 < cross2D u (D.ν (π a) - D.ν z) * cross2D u (D.ν (π b) - D.ν z)) := by
    intro a b hax hay hbx hby hab hxa hyb
    have hπa : π a ≠ z := fun h ↦ (contractProj_eq_z_iff'.mp h).elim hax hay
    have hπb : π b ≠ z := fun h ↦ (contractProj_eq_z_iff'.mp h).elim hbx hby
    have hla : contractLift x y x (π a) = a := contractLift_proj_of_ne hax hay
    have hlb : contractLift x y x (π b) = b := contractLift_proj_of_ne hbx hby
    have hadj_a : (G.contractEdge s(x, y)).Adj z (π a) := by
      rw [contractLift_adj_z_iff hπa, hla]; exact Or.inl hxa
    have hadj_b : (G.contractEdge s(x, y)).Adj z (π b) := by
      rw [contractLift_adj_z_iff hπb, hlb]; exact Or.inr hyb
    obtain ⟨i, hi⟩ := (fan.adj_z_iff (π a)).mp hadj_a
    obtain ⟨j, hj⟩ := (fan.adj_z_iff (π b)).mp hadj_b
    have hij : i ≠ j := fun h ↦ hab (by rw [← hla, ← hlb, ← hi, ← hj, h])
    have hxi : G.Adj x (liftX (fan.w i)) := by dsimp only [liftX]; rw [hi, hla]; exact hxa
    have hyj : G.Adj y (liftX (fan.w j)) := by dsimp only [liftX]; rw [hj, hlb]; exact hyb
    have hip : i ≤ p := by
      by_contra hgt; push Not at hgt; exact hx_not_gt i hgt hxi
    have hpj : p ≤ j := (hy_iff j).mp hyj
    rw [← hi, ← hj]
    exact hno_cross_idx i j hij hip hpj
  -- Step 2: outer' (yx-split of D.outer) and faces'
  let outer' : List V :=
    y :: x :: (fan.w ⟨0, by omega⟩ :: (fan.qMid ++ [fan.w ⟨d - 1, by omega⟩])).map liftX
  have houter'_cyc : G.IsCycleList outer' :=
    splitFace_yx_isCycleList hxy D.outer_cycle fan.outer_eq hx0 hylast
  let faceImg : Fin (d - 1) → List V := fun j ↦
    if p.val ≤ j.val then (fan.face j).map liftY
    else if ¬ hpA ∧ j.val + 1 = p.val then
      y :: x :: (fan.w ⟨j.val, by omega⟩ :: (fan.mid j ++ [fan.w ⟨j.val + 1, by omega⟩])).map liftX
    else (fan.face j).map liftX
  let otherFaces : Finset (List V) := (D.faces.filter (fun F ↦ z ∉ F)).image (List.map liftX)
  let zFaces : Finset (List V) := Finset.univ.image faceImg
  let triP : Finset (List V) := if hpA then {[y, x, liftX (fan.w p)]} else ∅
  let faces' : Finset (List V) := otherFaces ∪ zFaces ∪ triP
  -- Step 3: cycle validity
  have hfaceImg_cyc : ∀ j : Fin (d - 1), G.IsCycleList (faceImg j) := by
    intro j; have hj_lt := j.isLt
    dsimp only [faceImg]; split_ifs with h1 h2
    · refine liftFace_mem_isCycleList (Or.inr rfl) (D.faces_cycle _ (fan.face_mem j))
        (fan.face_rot j) ?_ ?_
      · rw [contractLift_eq_of_ne_z (a := y) (b := x) (hw_ne_z ⟨j.val, by omega⟩)]
        exact (hy_iff ⟨j.val, by omega⟩).mpr (Fin.le_def.mpr h1)
      · rw [contractLift_eq_of_ne_z (a := y) (b := x) (hw_ne_z ⟨j.val + 1, by omega⟩)]
        exact (hy_iff ⟨j.val + 1, by omega⟩).mpr (Fin.le_def.mpr (show p.val ≤ j.val + 1 by omega))
    · rcases h2 with ⟨_, hjp⟩
      have hxj : G.Adj x (liftX (fan.w ⟨j.val, by omega⟩)) :=
        (hcover ⟨j.val, by omega⟩).resolve_right fun hy ↦ by
          have : p.val ≤ j.val := Fin.le_def.mp ((hy_iff _).mp hy); omega
      have hyj1 : G.Adj y (liftX (fan.w ⟨j.val + 1, by omega⟩)) :=
        (hy_iff ⟨j.val + 1, by omega⟩).mpr (Fin.le_def.mpr (show p.val ≤ j.val + 1 by omega))
      exact splitFace_yx_isCycleList hxy (D.faces_cycle _ (fan.face_mem j)) (fan.face_rot j)
        hxj hyj1
    · refine liftFace_mem_isCycleList (Or.inl rfl) (D.faces_cycle _ (fan.face_mem j))
        (fan.face_rot j) ?_ ?_
      · exact (hcover ⟨j.val, by omega⟩).resolve_right fun hy ↦ by
          have : p.val ≤ j.val := Fin.le_def.mp ((hy_iff _).mp hy); omega
      · by_cases hjp : j.val + 1 = p.val
        · have heq : (⟨j.val + 1, by omega⟩ : Fin d) = p := Fin.ext hjp
          rw [heq]; by_contra hnp; exact h2 ⟨hnp, hjp⟩
        · exact (hcover ⟨j.val + 1, by omega⟩).resolve_right fun hy ↦ by
            have : p.val ≤ j.val + 1 := Fin.le_def.mp ((hy_iff _).mp hy); omega
  have hfaces'_cyc : ∀ F' ∈ faces', G.IsCycleList F' := by
    intro F' hF'
    simp only [faces', Finset.mem_union] at hF'
    rcases hF' with (hoth | hzF) | htP
    · rcases Finset.mem_image.mp hoth with ⟨F, hF, rfl⟩
      exact liftFace_notMem_isCycleList (D.faces_cycle F (Finset.mem_filter.mp hF).1)
        (Finset.mem_filter.mp hF).2
    · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
      exact hfaceImg_cyc j
    · dsimp only [triP] at htP; split_ifs at htP with hp
      · rw [Finset.mem_singleton.mp htP]
        exact isCycleList_triangle hxy.symm hp ((hy_iff p).mpr le_rfl).symm
      · exact (Finset.notMem_empty _ htP).elim
  -- Step 4: eventually planar + outer' convex + interior verts in outer' + faces convex
  have hev_planar := eventually_isPlanarDrawing_split hxy D hu0 hcross_u_all hno_cross
  have hev_outer_conv : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsStrictConvexPoly (splitVertexPos D u ε) outer' :=
    splitFace_yx_eventually_isStrictConvexPoly hxy.ne D D.outer_convex fan.outer_eq
      (hcr_all ⟨0, by omega⟩) (hcr_all ⟨d - 1, by omega⟩)
  let intVerts : Finset V := Finset.univ.filter (fun v ↦ v ≠ x ∧ v ≠ y ∧ π v ∉ D.outer)
  have hev_int_in_outer : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ v ∈ intVerts, D.ν (π v) ∈ polyOpen (splitVertexPos D u ε) outer' := by
    let ν₀ : V → ℂ := fun v ↦ D.ν (π v)
    have hO_rot_conv : IsStrictConvexPoly D.ν
        (z :: fan.w ⟨0, by omega⟩ :: (fan.qMid ++ [fan.w ⟨d - 1, by omega⟩])) := by
      rw [← fan.outer_eq]; exact (isStrictConvexPoly_rotate_iff fan.outerRot).mpr D.outer_convex
    have hO_lifted_conv : IsStrictConvexPoly ν₀
        (x :: liftX (fan.w ⟨0, by omega⟩) ::
          (fan.qMid.map liftX ++ [liftX (fan.w ⟨d - 1, by omega⟩)])) := by
      have heq : x :: liftX (fan.w ⟨0, by omega⟩) ::
          (fan.qMid.map liftX ++ [liftX (fan.w ⟨d - 1, by omega⟩)]) =
          (z :: fan.w ⟨0, by omega⟩ :: (fan.qMid ++ [fan.w ⟨d - 1, by omega⟩])).map liftX := by
        simp [liftX, z, π, contractLift_z]
      rw [heq]
      refine ⟨by simp,
        hO_rot_conv.2.1.map (contractLift_injective (Or.inl rfl)), fun i j hji hjn ↦ ?_⟩
      have hi : i.val < (z :: fan.w ⟨0, by omega⟩ ::
          (fan.qMid ++ [fan.w ⟨d - 1, by omega⟩])).length := by simpa using i.isLt
      have hj : j.val < (z :: fan.w ⟨0, by omega⟩ ::
          (fan.qMid ++ [fan.w ⟨d - 1, by omega⟩])).length := by simpa using j.isLt
      simp only [List.length_map, List.getElem_map, ν₀, π, liftX,
        contractProj_contractLift (Or.inl rfl)]
      exact hO_rot_conv.2.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩
        (fun h ↦ hji (Fin.ext (by simpa using congrArg Fin.val h))) (by simpa using hjn)
    have hz_not_tail : z ∉ fan.w ⟨0, by omega⟩ :: (fan.qMid ++ [fan.w ⟨d - 1, by omega⟩]) :=
      (List.nodup_cons.mp hO_rot_conv.2.1).1
    have hx_not_tail : x ∉ liftX (fan.w ⟨0, by omega⟩) ::
        (fan.qMid.map liftX ++ [liftX (fan.w ⟨d - 1, by omega⟩)]) := by
      have heq : liftX (fan.w ⟨0, by omega⟩) ::
          (fan.qMid.map liftX ++ [liftX (fan.w ⟨d - 1, by omega⟩)]) =
          (fan.w ⟨0, by omega⟩ :: (fan.qMid ++ [fan.w ⟨d - 1, by omega⟩])).map liftX := by simp
      rw [heq]; intro hx
      rcases List.mem_map.mp hx with ⟨q₀, hq₀, hq₀x⟩
      exact (contractLift_ne_xy_of_ne_z
        (fun h ↦ hz_not_tail (by subst q₀; exact hq₀))).1 hq₀x
    have hy_not_tail : y ∉ liftX (fan.w ⟨0, by omega⟩) ::
        (fan.qMid.map liftX ++ [liftX (fan.w ⟨d - 1, by omega⟩)]) := by
      have heq : liftX (fan.w ⟨0, by omega⟩) ::
          (fan.qMid.map liftX ++ [liftX (fan.w ⟨d - 1, by omega⟩)]) =
          (fan.w ⟨0, by omega⟩ :: (fan.qMid ++ [fan.w ⟨d - 1, by omega⟩])).map liftX := by simp
      rw [heq]; intro hy
      rcases List.mem_map.mp hy with ⟨q₀, _, hq₀y⟩
      exact contractLift_x_ne_y hxy.ne q₀ hq₀y
    have hupd_eq : ∀ ε : ℝ,
        Function.update (Function.update ν₀ x (ν₀ x)) y (ν₀ x + ε • u) =
          splitVertexPos D u ε := fun ε ↦ by
      ext v
      by_cases hvy : v = y
      · subst hvy; rw [Function.update_self, splitVertexPos_y]
      · rw [Function.update_of_ne hvy, splitVertexPos_of_ne D u ε hvy]
        by_cases hvx : v = x
        · subst hvx; rw [Function.update_self]
        · rw [Function.update_of_ne hvx]
    have houter'_eq : outer' = y :: x :: liftX (fan.w ⟨0, by omega⟩) ::
        (fan.qMid.map liftX ++ [liftX (fan.w ⟨d - 1, by omega⟩)]) := by simp [outer']
    refine exists_pos_forall_finset intVerts
      (fun v ε ↦ D.ν (π v) ∈ polyOpen (splitVertexPos D u ε) outer') fun v hv ↦ ?_
    have hv' := (Finset.mem_filter.mp hv).2
    have hopen_O : D.ν (π v) ∈ polyOpen D.ν D.outer := interior_vertex_mem_polyOpen_outer D hv'.2.2
    have hopen_rot : D.ν (π v) ∈ polyOpen D.ν
        (z :: fan.w ⟨0, by omega⟩ :: (fan.qMid ++ [fan.w ⟨d - 1, by omega⟩])) := by
      rw [← fan.outer_eq, polyOpen_rotate]; exact hopen_O
    have hopen_lifted : D.ν (π v) ∈ polyOpen ν₀
        (x :: liftX (fan.w ⟨0, by omega⟩) ::
          (fan.qMid.map liftX ++ [liftX (fan.w ⟨d - 1, by omega⟩)])) := by
      have heq : x :: liftX (fan.w ⟨0, by omega⟩) ::
          (fan.qMid.map liftX ++ [liftX (fan.w ⟨d - 1, by omega⟩)]) =
          (z :: fan.w ⟨0, by omega⟩ :: (fan.qMid ++ [fan.w ⟨d - 1, by omega⟩])).map liftX := by
        simp [liftX, z, π, contractLift_z]
      rw [heq, mem_polyOpen_iff]
      intro i
      have hi : i.val < (z :: fan.w ⟨0, by omega⟩ ::
          (fan.qMid ++ [fan.w ⟨d - 1, by omega⟩])).length := by simpa using i.isLt
      simp only [List.length_map, List.getElem_map, ν₀, π, liftX,
        contractProj_contractLift (Or.inl rfl)]
      exact (mem_polyOpen_iff).mp hopen_rot ⟨i.val, hi⟩
    have huprev : 0 < cross2D (ν₀ (liftX (fan.w ⟨d - 1, by omega⟩)) - ν₀ x) u := by
      dsimp only [ν₀, π, liftX]; rw [contractProj_contractLift (Or.inl rfl)]
      exact hcr_all ⟨d - 1, by omega⟩
    have hunext : 0 < cross2D (ν₀ (liftX (fan.w ⟨0, by omega⟩)) - ν₀ x) u := by
      dsimp only [ν₀, π, liftX]; rw [contractProj_contractLift (Or.inl rfl)]
      exact hcr_all ⟨0, by omega⟩
    obtain ⟨δ, hδ, hmem⟩ := eventually_mem_polyOpen_split_head_yx hO_lifted_conv hx_not_tail
      hy_not_tail hxy.ne u huprev hunext (fun _ _ ↦ rfl) hopen_lifted
    refine ⟨δ, hδ, fun ε h0 hlt ↦ ?_⟩
    rw [houter'_eq, ← hupd_eq ε]
    exact hmem ε h0 hlt
  have hev_faces_conv : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ F' ∈ faces', IsStrictConvexPoly (splitVertexPos D u ε) F' := by
    refine exists_pos_forall_finset faces'
      (fun F' ε ↦ IsStrictConvexPoly (splitVertexPos D u ε) F') fun F' hF' ↦ ?_
    simp only [faces', Finset.mem_union] at hF'
    rcases hF' with (hoth | hzF) | htP
    · rcases Finset.mem_image.mp hoth with ⟨F, hF, rfl⟩
      exact ⟨1, zero_lt_one, fun ε _ _ ↦
        liftFace_x_isStrictConvexPoly hxy.ne D u ε (D.faces_convex F (Finset.mem_filter.mp hF).1)⟩
    · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
      have hj_lt := j.isLt
      dsimp only [faceImg]; split_ifs with h1 h2
      · exact liftFace_y_eventually_isStrictConvexPoly D u (D.faces_convex _ (fan.face_mem j))
      · exact splitFace_yx_eventually_isStrictConvexPoly hxy.ne D
          (D.faces_convex _ (fan.face_mem j)) (fan.face_rot j)
          (hcr_all ⟨j.val, by omega⟩) (hcr_all ⟨j.val + 1, by omega⟩)
      · exact ⟨1, zero_lt_one, fun ε _ _ ↦
          liftFace_x_isStrictConvexPoly hxy.ne D u ε (D.faces_convex _ (fan.face_mem j))⟩
    · dsimp only [triP] at htP; split_ifs at htP with hp
      · rw [Finset.mem_singleton.mp htP]
        exact ⟨1, zero_lt_one, fun ε h0 _ ↦
          tri_yx_isStrictConvexPoly hxy.ne D h0 (hw_ne_z p) (hcr_all p)⟩
      · exact (Finset.notMem_empty _ htP).elim
  obtain ⟨ε₁, hε₁, hpl⟩ := hev_planar
  obtain ⟨ε₂, hε₂, hou⟩ := hev_outer_conv
  obtain ⟨ε₃, hε₃, hint⟩ := hev_int_in_outer
  obtain ⟨ε₄, hε₄, hfconv⟩ := hev_faces_conv
  let ε : ℝ := min ε₁ (min ε₂ (min ε₃ ε₄)) / 2
  have hmpos : 0 < min ε₁ (min ε₂ (min ε₃ ε₄)) := lt_min hε₁ (lt_min hε₂ (lt_min hε₃ hε₄))
  have hε0 : 0 < ε := half_pos hmpos
  have hε_lt1 : ε < ε₁ := lt_of_lt_of_le (half_lt_self hmpos) (min_le_left _ _)
  have hε_lt2 : ε < ε₂ :=
    lt_of_lt_of_le (half_lt_self hmpos) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_lt3 : ε < ε₃ := lt_of_lt_of_le (half_lt_self hmpos)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε_lt4 : ε < ε₄ := lt_of_lt_of_le (half_lt_self hmpos)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  -- Step 5: directed-edge characterizations
  have houter'_dir : ∀ a b : V, hasDirEdge outer' a b ↔
      (a = y ∧ b = x) ∨ (a = x ∧ b = liftX (fan.w ⟨0, by omega⟩)) ∨
      (a = liftX (fan.w ⟨d - 1, by omega⟩) ∧ b = y) ∨
      (a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ hasDirEdge D.outer (π a) (π b)) :=
    splitFace_yx_hasDirEdge D.outer_cycle.2.1 fan.outer_eq
  have hface_z_succ : ∀ j : Fin (d - 1), ∀ v,
      hasDirEdge (fan.face j) z v ↔ v = fan.w ⟨j.val, by omega⟩ := by
    intro j v
    rw [← hasDirEdge_rotate (fan.rot j), fan.face_rot j]
    have hnd : (z :: fan.w ⟨j.val, by omega⟩ ::
        (fan.mid j ++ [fan.w ⟨j.val + 1, by omega⟩])).Nodup := by
      rw [← fan.face_rot j]; exact List.nodup_rotate.mpr (D.faces_cycle _ (fan.face_mem j)).2.1
    constructor
    · intro h; exact hasDirEdge_unique_succ hnd h (hasDirEdge_head_succ _ _ _ _)
    · rintro rfl; exact hasDirEdge_head_succ _ _ _ _
  have hface_z_pred : ∀ j : Fin (d - 1), ∀ v,
      hasDirEdge (fan.face j) v z ↔ v = fan.w ⟨j.val + 1, by omega⟩ := by
    intro j v
    rw [← hasDirEdge_rotate (fan.rot j), fan.face_rot j]
    have hnd : (z :: fan.w ⟨j.val, by omega⟩ ::
        (fan.mid j ++ [fan.w ⟨j.val + 1, by omega⟩])).Nodup := by
      rw [← fan.face_rot j]; exact List.nodup_rotate.mpr (D.faces_cycle _ (fan.face_mem j)).2.1
    constructor
    · intro h; exact hasDirEdge_unique_pred hnd h (hasDirEdge_last_head _ _ _ _)
    · rintro rfl; exact hasDirEdge_last_head _ _ _ _
  have hfaceImg_dir_other : ∀ (j : Fin (d - 1)) {a b : V}, a ≠ x → a ≠ y → b ≠ x → b ≠ y →
      (hasDirEdge (faceImg j) a b ↔ hasDirEdge (fan.face j) (π a) (π b)) := by
    intro j a b hax hay hbx hby
    dsimp only [faceImg]; split_ifs with h1 h2
    · rw [liftFace_y_hasDirEdge hxy.ne]; simp [π, hax, hbx]
    · rw [splitFace_yx_hasDirEdge (D.faces_cycle _ (fan.face_mem j)).2.1 (fan.face_rot j)]
      simp [π, hax, hay, hbx, hby]
    · rw [liftFace_x_hasDirEdge hxy.ne]; simp [π, hay, hby]
  have hfaceImg_dir_yx : ∀ j : Fin (d - 1),
      hasDirEdge (faceImg j) y x ↔ (¬ hpA ∧ j.val + 1 = p.val) := by
    intro j; have hj_lt := j.isLt
    dsimp only [faceImg]; split_ifs with h1 h2
    · rw [liftFace_y_hasDirEdge hxy.ne]
      simp only [ne_eq, not_true_eq_false, and_false, false_and, false_iff]; omega
    · rw [splitFace_yx_hasDirEdge (D.faces_cycle _ (fan.face_mem j)).2.1 (fan.face_rot j)]
      simp [h2]
    · rw [liftFace_x_hasDirEdge hxy.ne]
      simp only [ne_eq, not_true_eq_false, false_and, false_iff]; exact h2
  have hfaceImg_dir_xy : ∀ j : Fin (d - 1), ¬ hasDirEdge (faceImg j) x y := by
    intro j; have hj_lt := j.isLt
    dsimp only [faceImg]; split_ifs with h1 h2
    · rw [liftFace_y_hasDirEdge hxy.ne]
      simp only [ne_eq, not_true_eq_false, false_and, not_false_eq_true]
    · rw [splitFace_yx_hasDirEdge (D.faces_cycle _ (fan.face_mem j)).2.1 (fan.face_rot j)]
      rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hxy.ne h1
      · exact (hv_ne_xy ⟨j.val, by omega⟩).2 h2.symm
      · exact (hv_ne_xy ⟨j.val + 1, by omega⟩).1 h1.symm
      · exact h1 rfl
    · rw [liftFace_x_hasDirEdge hxy.ne]
      simp only [ne_eq, not_true_eq_false, and_false, false_and, not_false_eq_true]
  have hfaceImg_dir_xv : ∀ (j : Fin (d - 1)) (i : Fin d),
      hasDirEdge (faceImg j) x (liftX (fan.w i)) ↔ j.val = i.val ∧ i.val < p.val := by
    intro j i; have hj_lt := j.isLt; have hvi := hv_ne_xy i
    dsimp only [faceImg]; split_ifs with h1 h2
    · rw [liftFace_y_hasDirEdge hxy.ne]
      simp only [ne_eq, not_true_eq_false, false_and, false_iff]; omega
    · rw [splitFace_yx_hasDirEdge (D.faces_cycle _ (fan.face_mem j)).2.1 (fan.face_rot j)]
      refine ⟨fun h ↦ ?_, fun ⟨heq, _⟩ ↦
        Or.inr (Or.inl ⟨rfl, by dsimp only [liftX]; congr 2; exact Fin.ext heq.symm⟩)⟩
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hxy.ne h1).elim
      · have hji : (⟨j.val, by omega⟩ : Fin d) = i :=
          fan.w_inj (contractLift_injective (Or.inl rfl) h2.symm)
        have hval := congrArg Fin.val hji; dsimp at hval; omega
      · exact ((hv_ne_xy ⟨j.val + 1, by omega⟩).1 h1.symm).elim
      · exact (h1 rfl).elim
    · rw [liftFace_x_hasDirEdge hxy.ne]
      simp only [hxy.ne, hvi.2, liftX, ne_eq, not_false_eq_true, true_and,
        contractProj_contractLift (Or.inl rfl)]
      change hasDirEdge (fan.face j) z (fan.w i) ↔ _
      rw [hface_z_succ j (fan.w i)]
      constructor
      · intro heq
        have hji : (⟨j.val, by omega⟩ : Fin d) = i := fan.w_inj heq.symm
        have hval := congrArg Fin.val hji; dsimp at hval; omega
      · rintro ⟨heq, _⟩; congr 1; exact Fin.ext heq.symm
  have hfaceImg_dir_vx : ∀ (j : Fin (d - 1)) (i : Fin d),
      hasDirEdge (faceImg j) (liftX (fan.w i)) x ↔
        j.val + 1 = i.val ∧ j.val < p.val ∧ ¬ (¬ hpA ∧ j.val + 1 = p.val) := by
    intro j i; have hj_lt := j.isLt; have hvi := hv_ne_xy i
    dsimp only [faceImg]; split_ifs with h1 h2
    · rw [liftFace_y_hasDirEdge hxy.ne]
      simp only [ne_eq, not_true_eq_false, and_false, false_and, false_iff]; omega
    · rw [splitFace_yx_hasDirEdge (D.faces_cycle _ (fan.face_mem j)).2.1 (fan.face_rot j)]
      refine ⟨fun h ↦ ?_, fun ⟨_, _, hn2⟩ ↦ (hn2 h2).elim⟩
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, _, h3, _⟩
      · exact (hvi.2 h1).elim
      · exact (hvi.1 h1).elim
      · exact (hxy.ne h2).elim
      · exact (h3 rfl).elim
    · rw [liftFace_x_hasDirEdge hxy.ne]
      simp only [hvi.2, hxy.ne, liftX, ne_eq, not_false_eq_true, true_and,
        contractProj_contractLift (Or.inl rfl)]
      change hasDirEdge (fan.face j) (fan.w i) z ↔ _
      rw [hface_z_pred j (fan.w i)]
      constructor
      · intro heq
        have hi : i = ⟨j.val + 1, by omega⟩ := fan.w_inj heq
        have hval := congrArg Fin.val hi; dsimp at hval
        exact ⟨hval.symm, by omega, h2⟩
      · rintro ⟨heq, _, _⟩; congr 1; exact Fin.ext heq.symm
  have hfaceImg_dir_yv : ∀ (j : Fin (d - 1)) (i : Fin d),
      hasDirEdge (faceImg j) y (liftX (fan.w i)) ↔ j.val = i.val ∧ p.val ≤ i.val := by
    intro j i; have hj_lt := j.isLt; have hvi := hv_ne_xy i
    dsimp only [faceImg]; split_ifs with h1 h2
    · rw [liftFace_y_hasDirEdge hxy.ne]
      simp only [hxy.ne.symm, hvi.1, liftX, ne_eq, not_false_eq_true, true_and,
        contractProj_contractLift (Or.inl rfl), contractProj_eq_z_iff'.mpr (Or.inr rfl)]
      change hasDirEdge (fan.face j) z (fan.w i) ↔ _
      rw [hface_z_succ j (fan.w i)]
      constructor
      · intro heq
        have hji : (⟨j.val, by omega⟩ : Fin d) = i := fan.w_inj heq.symm
        have hval := congrArg Fin.val hji; dsimp at hval; omega
      · rintro ⟨heq, _⟩; congr 1; exact Fin.ext heq.symm
    · rw [splitFace_yx_hasDirEdge (D.faces_cycle _ (fan.face_mem j)).2.1 (fan.face_rot j)]
      refine ⟨fun h ↦ ?_, fun h ↦ by omega⟩
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2, _⟩
      · exact (hvi.1 h2).elim
      · exact (hxy.ne.symm h1).elim
      · exact ((hv_ne_xy ⟨j.val + 1, by omega⟩).2 h1.symm).elim
      · exact (h2 rfl).elim
    · rw [liftFace_x_hasDirEdge hxy.ne]
      simp only [ne_eq, not_true_eq_false, false_and, false_iff]; omega
  have hfaceImg_dir_vy : ∀ (j : Fin (d - 1)) (i : Fin d),
      hasDirEdge (faceImg j) (liftX (fan.w i)) y ↔
        j.val + 1 = i.val ∧ (p.val ≤ j.val ∨ (¬ hpA ∧ j.val + 1 = p.val)) := by
    intro j i; have hj_lt := j.isLt; have hvi := hv_ne_xy i
    dsimp only [faceImg]; split_ifs with h1 h2
    · rw [liftFace_y_hasDirEdge hxy.ne]
      simp only [hvi.1, hxy.ne.symm, liftX, ne_eq, not_false_eq_true, true_and,
        contractProj_contractLift (Or.inl rfl), contractProj_eq_z_iff'.mpr (Or.inr rfl)]
      change hasDirEdge (fan.face j) (fan.w i) z ↔ _
      rw [hface_z_pred j (fan.w i)]
      constructor
      · intro heq
        have hi : i = ⟨j.val + 1, by omega⟩ := fan.w_inj heq
        have hval := congrArg Fin.val hi; dsimp at hval
        exact ⟨hval.symm, Or.inl h1⟩
      · rintro ⟨heq, _⟩; congr 1; exact Fin.ext heq.symm
    · rw [splitFace_yx_hasDirEdge (D.faces_cycle _ (fan.face_mem j)).2.1 (fan.face_rot j)]
      refine ⟨fun h ↦ ?_, fun ⟨heq, _⟩ ↦
        Or.inr (Or.inr (Or.inl ⟨by dsimp only [liftX]; congr 2; exact Fin.ext heq.symm, rfl⟩))⟩
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, h4, _⟩
      · exact (hvi.2 h1).elim
      · exact (hvi.1 h1).elim
      · have hi : i = ⟨j.val + 1, by omega⟩ := fan.w_inj (contractLift_injective (Or.inl rfl) h1)
        have hval := congrArg Fin.val hi; dsimp at hval
        exact ⟨hval.symm, Or.inr h2⟩
      · exact (h4 rfl).elim
    · rw [liftFace_x_hasDirEdge hxy.ne]
      simp only [ne_eq, not_true_eq_false, and_false, false_and, false_iff]
      rintro ⟨_, h1' | h2'⟩
      · exact h1 h1'
      · exact h2 h2'
  have huniq_other : ∀ {a b : V}, a ≠ x → a ≠ y → b ≠ x → b ≠ y →
      ∀ F' ∈ faces', hasDirEdge F' a b →
        ∃ F ∈ D.faces, hasDirEdge F (π a) (π b) ∧
          ((z ∉ F ∧ F' = F.map liftX) ∨
            (∃ j : Fin (d - 1), F = fan.face j ∧ F' = faceImg j)) := by
    intro a b hax hay hbx hby F' hF' hdir
    simp only [faces', Finset.mem_union] at hF'
    rcases hF' with (hoth | hzF) | htP
    · rcases Finset.mem_image.mp hoth with ⟨F, hF, rfl⟩
      rcases Finset.mem_filter.mp hF with ⟨hFm, hzF⟩
      rw [liftFace_notMem_hasDirEdge hzF] at hdir
      exact ⟨F, hFm, hdir.2.2.2.2, Or.inl ⟨hzF, rfl⟩⟩
    · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
      rw [hfaceImg_dir_other j hax hay hbx hby] at hdir
      exact ⟨fan.face j, fan.face_mem j, hdir, Or.inr ⟨j, rfl, rfl⟩⟩
    · exfalso; dsimp only [triP] at htP; split_ifs at htP with hp
      · rw [Finset.mem_singleton.mp htP, hasDirEdge_triangle_iff] at hdir
        rcases hdir with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> contradiction
      · exact Finset.notMem_empty _ htP
  have hmem_of_D : ∀ {F : List (Quotient (edgeSetoid s(x, y)))}, F ∈ D.faces →
      ∃ F' ∈ faces',
        ((z ∉ F ∧ F' = F.map liftX) ∨
          (∃ j : Fin (d - 1), F = fan.face j ∧ F' = faceImg j)) := by
    intro F hF
    by_cases hzF : z ∈ F
    · obtain ⟨j, rfl⟩ := (fan.mem_faces_z_iff F hF).mp hzF
      exact ⟨faceImg j, Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ j))), Or.inr ⟨j, rfl, rfl⟩⟩
    · exact ⟨F.map liftX, Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hF, hzF⟩))), Or.inl ⟨hzF, rfl⟩⟩
  have huniq_from_D : ∀ {a b : V}, a ≠ x → a ≠ y → b ≠ x → b ≠ y →
      (∃! F, F ∈ D.faces ∧ hasDirEdge F (π a) (π b)) →
      ∃! F', F' ∈ faces' ∧ hasDirEdge F' a b := by
    intro a b hax hay hbx hby ⟨F₀, ⟨hF₀m, hF₀d⟩, hF₀u⟩
    obtain ⟨F₀', hF₀'m, hF₀'eq⟩ := hmem_of_D hF₀m
    have hF₀'d : hasDirEdge F₀' a b := by
      rcases hF₀'eq with ⟨hzF, rfl⟩ | ⟨j, rfl, rfl⟩
      · exact (liftFace_notMem_hasDirEdge hzF a b).mpr ⟨hax, hay, hbx, hby, hF₀d⟩
      · exact (hfaceImg_dir_other j hax hay hbx hby).mpr hF₀d
    refine ⟨F₀', ⟨hF₀'m, hF₀'d⟩, fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
    obtain ⟨F, hFm, hFd, hFeq⟩ := huniq_other hax hay hbx hby F' hF'm hF'd
    have hFF₀ : F = F₀ := hF₀u F ⟨hFm, hFd⟩
    subst hFF₀
    rcases hF₀'eq with ⟨hzF, rfl⟩ | ⟨j₀, rfl, rfl⟩ <;> rcases hFeq with ⟨hzF', rfl⟩ | ⟨j, heq, rfl⟩
    · rfl
    · exact (hzF ((fan.mem_faces_z_iff _ hFm).mpr ⟨j, heq⟩)).elim
    · exact (hzF' ((fan.mem_faces_z_iff _ hFm).mpr ⟨j₀, rfl⟩)).elim
    · rw [fan.face_inj heq]
  have hno_other_incident : ∀ {a b : V}, (a = x ∨ a = y ∨ b = x ∨ b = y) →
      ∀ F' ∈ otherFaces, ¬ hasDirEdge F' a b := by
    intro a b hor F' hF' hdir
    rcases Finset.mem_image.mp hF' with ⟨F, hF, rfl⟩
    rw [liftFace_notMem_hasDirEdge (Finset.mem_filter.mp hF).2] at hdir
    rcases hor with rfl | rfl | rfl | rfl
    · exact hdir.1 rfl
    · exact hdir.2.1 rfl
    · exact hdir.2.2.1 rfl
    · exact hdir.2.2.2.1 rfl
  -- Shared unique-face helpers
  have huniq_xv : ∀ (i : Fin d), G.Adj x (liftX (fan.w i)) →
      ∃! F', F' ∈ faces' ∧ hasDirEdge F' x (liftX (fan.w i)) := by
    intro i hxi
    have hile : i.val ≤ p.val := by
      by_contra hgt; push Not at hgt; exact hx_not_gt i (Fin.lt_def.mpr hgt) hxi
    rcases eq_or_lt_of_le hile with heq | hlt
    · have hip : i = p := Fin.ext heq
      subst i
      refine ⟨[y, x, liftX (fan.w p)],
        ⟨Finset.mem_union_right _ (by simp [triP, hpA, hxi]),
         (hasDirEdge_triangle_iff ..).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩,
        fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
      simp only [faces', Finset.mem_union] at hF'm
      rcases hF'm with (hoth | hzF) | htP
      · exact (hno_other_incident (Or.inl rfl) F' hoth hF'd).elim
      · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
        have := ((hfaceImg_dir_xv j p).mp hF'd).2; omega
      · have hp : hpA := hxi
        simp only [triP, hp, ite_true, Finset.mem_singleton] at htP; exact htP
    · refine ⟨faceImg ⟨i.val, by omega⟩, ⟨Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
        (hfaceImg_dir_xv ⟨i.val, by omega⟩ i).mpr ⟨rfl, hlt⟩⟩, fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
      simp only [faces', Finset.mem_union] at hF'm
      rcases hF'm with (hoth | hzF) | htP
      · exact (hno_other_incident (Or.inl rfl) F' hoth hF'd).elim
      · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
        congr 1; exact Fin.ext ((hfaceImg_dir_xv j i).mp hF'd).1
      · dsimp only [triP] at htP; split_ifs at htP with hp
        · rw [Finset.mem_singleton.mp htP, hasDirEdge_triangle_iff] at hF'd
          rcases hF'd with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact (hxy.ne h1).elim
          · have hip : i = p := fan.w_inj (contractLift_injective (Or.inl rfl) h2)
            have := congrArg Fin.val hip; omega
          · exact ((hv_ne_xy p).1 h1.symm).elim
        · exact (Finset.notMem_empty _ htP).elim
  have huniq_vy : ∀ (i : Fin d), G.Adj y (liftX (fan.w i)) →
      ∃! F', F' ∈ faces' ∧ hasDirEdge F' (liftX (fan.w i)) y := by
    intro i hyi
    have hge : p.val ≤ i.val := Fin.le_def.mp ((hy_iff i).mp hyi)
    have hi_lt := i.isLt
    by_cases hip : hpA ∧ i = p
    · rcases hip with ⟨hp, hip_eq⟩; subst i
      refine ⟨[y, x, liftX (fan.w p)],
        ⟨Finset.mem_union_right _ (by simp [triP, hp]),
         (hasDirEdge_triangle_iff ..).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩,
        fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
      simp only [faces', Finset.mem_union] at hF'm
      rcases hF'm with (hoth | hzF) | htP
      · exact (hno_other_incident (Or.inr (Or.inr (Or.inr rfl))) F' hoth hF'd).elim
      · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
        rcases (hfaceImg_dir_vy j p).mp hF'd with ⟨h1, h2 | ⟨hnp, _⟩⟩
        · omega
        · exact (hnp hp).elim
      · simp only [triP, hp, ite_true, Finset.mem_singleton] at htP; exact htP
    · have hcond : p.val ≤ i.val - 1 ∨ (¬ hpA ∧ i.val - 1 + 1 = p.val) := by
        rcases eq_or_lt_of_le hge with heq | hlt
        · exact Or.inr ⟨fun hp ↦ hip ⟨hp, Fin.ext heq.symm⟩, by omega⟩
        · exact Or.inl (by omega)
      refine ⟨faceImg ⟨i.val - 1, by omega⟩, ⟨Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
        (hfaceImg_dir_vy ⟨i.val - 1, by omega⟩ i).mpr
          ⟨show i.val - 1 + 1 = i.val by omega, hcond⟩⟩,
        fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
      simp only [faces', Finset.mem_union] at hF'm
      rcases hF'm with (hoth | hzF) | htP
      · exact (hno_other_incident (Or.inr (Or.inr (Or.inr rfl))) F' hoth hF'd).elim
      · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
        have h := ((hfaceImg_dir_vy j i).mp hF'd).1
        congr 1; exact Fin.ext (show j.val = i.val - 1 by omega)
      · dsimp only [triP] at htP; split_ifs at htP with hp
        · rw [Finset.mem_singleton.mp htP, hasDirEdge_triangle_iff] at hF'd
          rcases hF'd with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact ((hv_ne_xy i).2 h1).elim
          · exact ((hv_ne_xy i).1 h1).elim
          · exact (hip ⟨hp, fan.w_inj (contractLift_injective (Or.inl rfl) h1)⟩).elim
        · exact (Finset.notMem_empty _ htP).elim
  have hou_ε : IsStrictConvexPoly (splitVertexPos D u ε) outer' := hou ε hε0 hε_lt2
  -- Step 6: Assemble ConvexDrawing G!
  refine ⟨{
    ν := splitVertexPos D u ε
    planar := hpl ε hε0 hε_lt1
    outer := outer'
    outer_cycle := houter'_cyc
    outer_convex := hou_ε
    verts_in_outer := fun v ↦ by
      by_cases hvmem : v ∈ outer'
      · obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem hvmem
        rw [← hvk]
        exact hou_ε.vertex_mem_polyClosed ⟨k, hk⟩
      · have hvy : v ≠ y := fun h ↦ hvmem (by subst v; exact List.mem_cons_self ..)
        have hvx : v ≠ x := fun h ↦
          hvmem (by subst v; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hπnot : π v ∉ D.outer := by
          intro hmem
          have hrot_mem : π v ∈ z :: fan.w ⟨0, by omega⟩ ::
              (fan.qMid ++ [fan.w ⟨d - 1, by omega⟩]) := by
            rw [← fan.outer_eq]; exact List.mem_rotate.mpr hmem
          have hne_z : π v ≠ z := fun h ↦ (contractProj_eq_z_iff'.mp h).elim hvx hvy
          have htail : π v ∈ fan.w ⟨0, by omega⟩ :: (fan.qMid ++ [fan.w ⟨d - 1, by omega⟩]) :=
            (List.mem_cons.mp hrot_mem).resolve_left hne_z
          have hv_in : v ∈ (fan.w ⟨0, by omega⟩ ::
              (fan.qMid ++ [fan.w ⟨d - 1, by omega⟩])).map liftX :=
            List.mem_map.mpr ⟨π v, htail, contractLift_proj_of_ne hvx hvy⟩
          exact hvmem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv_in))
        rw [splitVertexPos_of_ne D u ε hvy]
        exact polyOpen_subset_polyClosed _ outer'
          (hint ε hε0 hε_lt3 v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvx, hvy, hπnot⟩))
    faces := faces'
    faces_cycle := hfaces'_cyc
    faces_convex := hfconv ε hε0 hε_lt4
    inc_outer := fun a b hab ↦ ?_
    inc_inner := fun a b hab hno1 hno2 ↦ ?_
  }⟩
  · -- inc_outer
    rcases (houter'_dir a b).mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ |
      ⟨hax, hay, hbx, hby, hout⟩
    · -- y → x on outer'
      subst a; subst b
      refine ⟨?_, fun F' hF' hrev ↦ ?_⟩
      · by_cases hp : hpA
        · refine ⟨[y, x, liftX (fan.w p)],
            ⟨Finset.mem_union_right _ (by simp [triP, hp]),
             (hasDirEdge_triangle_iff ..).mpr (Or.inl ⟨rfl, rfl⟩)⟩, fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
          simp only [faces', Finset.mem_union] at hF'm
          rcases hF'm with (hoth | hzF) | htP
          · exact (hno_other_incident (Or.inr (Or.inl rfl)) F' hoth hF'd).elim
          · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
            exact (((hfaceImg_dir_yx j).mp hF'd).1 hp).elim
          · simp only [triP, hp, ite_true, Finset.mem_singleton] at htP; exact htP
        · refine ⟨faceImg ⟨p.val - 1, by omega⟩, ⟨Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
            (hfaceImg_dir_yx ⟨p.val - 1, by omega⟩).mpr
              ⟨hp, show p.val - 1 + 1 = p.val by omega⟩⟩,
            fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
          simp only [faces', Finset.mem_union] at hF'm
          rcases hF'm with (hoth | hzF) | htP
          · exact (hno_other_incident (Or.inr (Or.inl rfl)) F' hoth hF'd).elim
          · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
            have h := ((hfaceImg_dir_yx j).mp hF'd).2
            congr 1; exact Fin.ext (show j.val = p.val - 1 by omega)
          · simp only [triP, hp, ite_false] at htP; exact (Finset.notMem_empty _ htP).elim
      · simp only [faces', Finset.mem_union] at hF'
        rcases hF' with (hoth | hzF) | htP
        · exact hno_other_incident (Or.inl rfl) F' hoth hrev
        · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
          exact hfaceImg_dir_xy j hrev
        · dsimp only [triP] at htP; split_ifs at htP with hp
          · rw [Finset.mem_singleton.mp htP, hasDirEdge_triangle_iff] at hrev
            rcases hrev with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hxy.ne h1
            · exact (hv_ne_xy p).2 h2.symm
            · exact (hv_ne_xy p).1 h1.symm
          · exact Finset.notMem_empty _ htP
    · -- x → v 0 on outer'
      subst a; subst b
      refine ⟨huniq_xv ⟨0, by omega⟩ hx0, fun F' hF' hrev ↦ ?_⟩
      simp only [faces', Finset.mem_union] at hF'
      rcases hF' with (hoth | hzF) | htP
      · exact hno_other_incident (Or.inr (Or.inr (Or.inl rfl))) F' hoth hrev
      · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
        have h : j.val + 1 = 0 := ((hfaceImg_dir_vx j ⟨0, by omega⟩).mp hrev).1; omega
      · dsimp only [triP] at htP; split_ifs at htP with hp
        · rw [Finset.mem_singleton.mp htP, hasDirEdge_triangle_iff] at hrev
          rcases hrev with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
          · exact (hv_ne_xy ⟨0, by omega⟩).2 h1
          · exact (hv_ne_xy ⟨0, by omega⟩).1 h1
          · exact hxy.ne h2
        · exact Finset.notMem_empty _ htP
    · -- v (d - 1) → y on outer'
      subst a; subst b
      refine ⟨huniq_vy ⟨d - 1, by omega⟩ hylast, fun F' hF' hrev ↦ ?_⟩
      simp only [faces', Finset.mem_union] at hF'
      rcases hF' with (hoth | hzF) | htP
      · exact hno_other_incident (Or.inr (Or.inl rfl)) F' hoth hrev
      · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
        have h : j.val = d - 1 := ((hfaceImg_dir_yv j ⟨d - 1, by omega⟩).mp hrev).1
        have := j.isLt; omega
      · dsimp only [triP] at htP; split_ifs at htP with hp
        · rw [Finset.mem_singleton.mp htP, hasDirEdge_triangle_iff] at hrev
          rcases hrev with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hv_ne_xy ⟨d - 1, by omega⟩).1 h2
          · exact hxy.ne h1.symm
          · exact (hv_ne_xy p).2 h1.symm
        · exact Finset.notMem_empty _ htP
    · -- a, b ∉ {x, y} on outer'
      obtain ⟨h1, h2⟩ := D.inc_outer (π a) (π b) hout
      refine ⟨huniq_from_D hax hay hbx hby h1, fun F' hF' hrev ↦ ?_⟩
      obtain ⟨F, hFm, hFd, _⟩ := huniq_other hbx hby hax hay F' hF' hrev
      exact h2 F hFm hFd
  · -- inc_inner
    have hinner_dir : ∀ u' v' : V, G.Adj u' v' →
        ¬ hasDirEdge outer' u' v' → ¬ hasDirEdge outer' v' u' →
        ∃! F', F' ∈ faces' ∧ hasDirEdge F' u' v' := by
      intro u' v' hab hna hnb
      by_cases hax : u' = x
      · subst u'
        by_cases hby : v' = y
        · subst v'; exact (hnb ((houter'_dir y x).mpr (Or.inl ⟨rfl, rfl⟩))).elim
        · have hbx : v' ≠ x := hab.ne.symm
          have hπb : π v' ≠ z := fun h ↦ (contractProj_eq_z_iff'.mp h).elim hbx hby
          have hlb : contractLift x y x (π v') = v' := contractLift_proj_of_ne hbx hby
          have hadj_b : (G.contractEdge s(x, y)).Adj z (π v') := by
            rw [contractLift_adj_z_iff hπb, hlb]; exact Or.inl hab
          obtain ⟨i, hi⟩ := (fan.adj_z_iff (π v')).mp hadj_b
          have hbi : v' = liftX (fan.w i) := by dsimp only [liftX]; rw [hi, hlb]
          subst v'
          exact huniq_xv i hab
      · by_cases hay : u' = y
        · subst u'
          by_cases hbx : v' = x
          · subst v'; exact (hna ((houter'_dir y x).mpr (Or.inl ⟨rfl, rfl⟩))).elim
          · have hby : v' ≠ y := hab.ne.symm
            have hπb : π v' ≠ z := fun h ↦ (contractProj_eq_z_iff'.mp h).elim hbx hby
            have hlb : contractLift x y x (π v') = v' := contractLift_proj_of_ne hbx hby
            have hadj_b : (G.contractEdge s(x, y)).Adj z (π v') := by
              rw [contractLift_adj_z_iff hπb, hlb]; exact Or.inr hab
            obtain ⟨i, hi⟩ := (fan.adj_z_iff (π v')).mp hadj_b
            have hbi : v' = liftX (fan.w i) := by dsimp only [liftX]; rw [hi, hlb]
            subst v'
            have hge : p.val ≤ i.val := Fin.le_def.mp ((hy_iff i).mp hab)
            have hilt : i.val < d - 1 := by
              by_contra hge'
              have hil : i = ⟨d - 1, by omega⟩ :=
                Fin.ext (show i.val = d - 1 by have := i.isLt; omega)
              rw [hil] at hnb
              exact hnb ((houter'_dir _ y).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
            refine ⟨faceImg ⟨i.val, hilt⟩, ⟨Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
              (hfaceImg_dir_yv ⟨i.val, hilt⟩ i).mpr ⟨rfl, hge⟩⟩, fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
            simp only [faces', Finset.mem_union] at hF'm
            rcases hF'm with (hoth | hzF) | htP
            · exact (hno_other_incident (Or.inr (Or.inl rfl)) F' hoth hF'd).elim
            · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
              congr 1; exact Fin.ext ((hfaceImg_dir_yv j i).mp hF'd).1
            · dsimp only [triP] at htP; split_ifs at htP with hp
              · rw [Finset.mem_singleton.mp htP, hasDirEdge_triangle_iff] at hF'd
                rcases hF'd with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
                · exact ((hv_ne_xy i).1 h2).elim
                · exact (hxy.ne h1.symm).elim
                · exact ((hv_ne_xy p).2 h1.symm).elim
              · exact (Finset.notMem_empty _ htP).elim
        · by_cases hbx : v' = x
          · subst v'
            have hπa : π u' ≠ z := fun h ↦ (contractProj_eq_z_iff'.mp h).elim hax hay
            have hla : contractLift x y x (π u') = u' := contractLift_proj_of_ne hax hay
            have hadj_a : (G.contractEdge s(x, y)).Adj z (π u') := by
              rw [contractLift_adj_z_iff hπa, hla]; exact Or.inl hab.symm
            obtain ⟨i, hi⟩ := (fan.adj_z_iff (π u')).mp hadj_a
            have hai : u' = liftX (fan.w i) := by dsimp only [liftX]; rw [hi, hla]
            subst u'
            have hipos : 0 < i.val := by
              by_contra h0
              have hi0 : i = ⟨0, by omega⟩ := Fin.ext (show i.val = 0 by omega)
              rw [hi0] at hnb
              exact hnb ((houter'_dir x _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
            have hile : i.val ≤ p.val := by
              by_contra hgt; push Not at hgt; exact hx_not_gt i (Fin.lt_def.mpr hgt) hab.symm
            have hnotP : ¬ (¬ hpA ∧ i.val - 1 + 1 = p.val) := fun ⟨hnp, heq⟩ ↦
              hnp (show G.Adj x (liftX (fan.w p)) by
                rw [← Fin.ext (show i.val = p.val by omega)]; exact hab.symm)
            have hi_lt := i.isLt
            refine ⟨faceImg ⟨i.val - 1, by omega⟩, ⟨Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
              (hfaceImg_dir_vx ⟨i.val - 1, by omega⟩ i).mpr
                ⟨show i.val - 1 + 1 = i.val by omega, show i.val - 1 < p.val by omega, hnotP⟩⟩,
              fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
            simp only [faces', Finset.mem_union] at hF'm
            rcases hF'm with (hoth | hzF) | htP
            · exact (hno_other_incident (Or.inr (Or.inr (Or.inl rfl))) F' hoth hF'd).elim
            · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
              have h := ((hfaceImg_dir_vx j i).mp hF'd).1
              congr 1; exact Fin.ext (show j.val = i.val - 1 by omega)
            · dsimp only [triP] at htP; split_ifs at htP with hp
              · rw [Finset.mem_singleton.mp htP, hasDirEdge_triangle_iff] at hF'd
                rcases hF'd with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
                · exact ((hv_ne_xy i).2 h1).elim
                · exact ((hv_ne_xy i).1 h1).elim
                · exact (hxy.ne h2).elim
              · exact (Finset.notMem_empty _ htP).elim
          · by_cases hby : v' = y
            · subst v'
              have hπa : π u' ≠ z := fun h ↦ (contractProj_eq_z_iff'.mp h).elim hax hay
              have hla : contractLift x y x (π u') = u' := contractLift_proj_of_ne hax hay
              have hadj_a : (G.contractEdge s(x, y)).Adj z (π u') := by
                rw [contractLift_adj_z_iff hπa, hla]; exact Or.inr hab.symm
              obtain ⟨i, hi⟩ := (fan.adj_z_iff (π u')).mp hadj_a
              have hai : u' = liftX (fan.w i) := by dsimp only [liftX]; rw [hi, hla]
              subst u'
              exact huniq_vy i hab.symm
            · have hπab : (G.contractEdge s(x, y)).Adj (π u') (π v') := by
                refine ⟨fun heq ↦ ?_, u', v', hab, rfl, rfl⟩
                rcases contractProj_eq_iff.mp heq with rfl | hs
                · exact hab.ne rfl
                · rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact hax rfl
                  · exact hay rfl
              have hno1' : ¬ hasDirEdge D.outer (π u') (π v') := fun h ↦
                hna ((houter'_dir u' v').mpr (Or.inr (Or.inr (Or.inr ⟨hax, hay, hbx, hby, h⟩))))
              have hno2' : ¬ hasDirEdge D.outer (π v') (π u') := fun h ↦
                hnb ((houter'_dir v' u').mpr (Or.inr (Or.inr (Or.inr ⟨hbx, hby, hax, hay, h⟩))))
              exact huniq_from_D hax hay hbx hby (D.inc_inner (π u') (π v') hπab hno1' hno2').1
    exact ⟨hinner_dir a b hab hno1 hno2, hinner_dir b a hab.symm hno2 hno1⟩

/-- Canonical outer uncontraction when `N_G(y) \ {x} = [p, q]` (`p < q`) and `N_G(x) \ {y}`
avoids `(p, q)`. Dispatches to `outer_inner` or `outer_boundary` (after `x ↔ y` swap when
`0 ∉ N_G(x)` and `d - 1 ∈ N_G(x)`). -/
private lemma convexDrawing_uncontract_outer_canon [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (h3 : G.IsVertexConnected 3) {x y : V} (hxy : G.Adj x y)
    (D : ConvexDrawing (G.contractEdge s(x, y)))
    (fan : OuterVertexFan D (contractProj s(x, y) x))
    {p q : Fin fan.d} (hpq : p < q)
    (hy_iff : ∀ i : Fin fan.d, G.Adj y (contractLift x y x (fan.w i)) ↔ p ≤ i ∧ i ≤ q)
    (hx_not_in : ∀ i : Fin fan.d, p < i → i < q → ¬ G.Adj x (contractLift x y x (fan.w i))) :
    Nonempty (ConvexDrawing G) := by
  classical
  let d := fan.d
  have hd : 3 ≤ d := fan.hd
  have hpq_v : p.val < q.val := Fin.lt_def.mp hpq
  have hq_lt := q.isLt
  have hw_ne_z : ∀ i : Fin d, fan.w i ≠ contractProj s(x, y) x := fun i h ↦
    ((fan.adj_z_iff (fan.w i)).mpr ⟨i, rfl⟩).ne h.symm
  have hcover : ∀ i : Fin d,
      G.Adj x (contractLift x y x (fan.w i)) ∨ G.Adj y (contractLift x y x (fan.w i)) := fun i ↦
    (contractLift_adj_z_iff (hw_ne_z i)).mp ((fan.adj_z_iff (fan.w i)).mpr ⟨i, rfl⟩)
  have hA_ge2 : ∃ i₁ i₂ : Fin d, i₁ ≠ i₂ ∧
      G.Adj x (contractLift x y x (fan.w i₁)) ∧ G.Adj x (contractLift x y x (fan.w i₂)) := by
    have hdeg3 : 3 ≤ (G.neighborSet x).ncard := three_le_degree_of_isVertexConnected_three h3 x
    have hsub : (G.neighborSet x \ {y}).ncard ≥ 2 := by
      have h1 : (G.neighborSet x \ {y}).ncard + 1 = (G.neighborSet x).ncard := by
        rw [← Set.ncard_singleton y,
          ← Set.ncard_union_eq disjoint_sdiff_self_left (Set.toFinite _) (Set.toFinite _),
          Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hxy)]
      omega
    obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ :=
      (Set.one_lt_ncard (Set.toFinite _)).mp (by omega : 1 < (G.neighborSet x \ {y}).ncard)
    have to_idx : ∀ u ∈ G.neighborSet x \ {y},
        ∃ i : Fin d, contractLift x y x (fan.w i) = u ∧ G.Adj x (contractLift x y x (fan.w i)) := by
      intro u ⟨hxu, huy⟩
      have hux : u ≠ x := hxu.ne.symm
      have hπu : contractProj s(x, y) u ≠ contractProj s(x, y) x :=
        fun h ↦ (contractProj_eq_z_iff'.mp h).elim hux huy
      have hlu : contractLift x y x (contractProj s(x, y) u) = u := contractLift_proj_of_ne hux huy
      have hadj : (G.contractEdge s(x, y)).Adj
          (contractProj s(x, y) x) (contractProj s(x, y) u) := by
        rw [contractLift_adj_z_iff hπu, hlu]; exact Or.inl hxu
      obtain ⟨i, hi⟩ := (fan.adj_z_iff _).mp hadj
      exact ⟨i, by rw [hi, hlu], by rw [hi, hlu]; exact hxu⟩
    obtain ⟨i₁, hi1u, hi1x⟩ := to_idx u₁ hu₁
    obtain ⟨i₂, hi2u, hi2x⟩ := to_idx u₂ hu₂
    exact ⟨i₁, i₂, fun h ↦ hu12 (by rw [← hi1u, ← hi2u, h]), hi1x, hi2x⟩
  by_cases hx0 : G.Adj x (contractLift x y x (fan.w ⟨0, by omega⟩))
  · by_cases hxlast : G.Adj x (contractLift x y x (fan.w ⟨d - 1, by omega⟩))
    · exact convexDrawing_uncontract_outer_inner hxy D fan hpq hy_iff hx_not_in hx0 hxlast
    · -- Case II.A: 0 ∈ A, d - 1 ∉ A → q = d - 1, 0 < p < d - 1
      have hylast : G.Adj y (contractLift x y x (fan.w ⟨d - 1, by omega⟩)) :=
        (hcover ⟨d - 1, by omega⟩).resolve_left hxlast
      have hqlast : q.val = d - 1 := by
        have : d - 1 ≤ q.val := Fin.le_def.mp ((hy_iff _).mp hylast).2; omega
      have hp0 : 0 < p.val := by
        by_contra h0
        rcases hA_ge2 with ⟨i₁, i₂, hne, h1, h2⟩
        have hsub : ∀ i : Fin d, G.Adj x (contractLift x y x (fan.w i)) → i = ⟨0, by omega⟩ := by
          intro i hi
          have hi_lt := i.isLt
          by_cases hiz : i.val = 0
          · exact Fin.ext hiz
          · by_cases hil : i.val = d - 1
            · have hi_eq : i = ⟨d - 1, by omega⟩ := Fin.ext hil
              exact (hxlast (hi_eq ▸ hi)).elim
            · exact (hx_not_in i (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) hi).elim
        exact hne ((hsub i₁ h1).trans (hsub i₂ h2).symm)
      refine convexDrawing_uncontract_outer_boundary hxy D fan hp0 (by omega)
        (fun i ↦ ?_) (fun i hgt ↦ ?_)
      · rw [hy_iff i]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Fin.le_def.mpr (by have := i.isLt; omega)⟩⟩
      · have hi_lt := i.isLt
        by_cases hil : i.val = d - 1
        · have hi_eq : i = ⟨d - 1, by omega⟩ := Fin.ext hil
          intro hx; exact hxlast (hi_eq ▸ hx)
        · exact hx_not_in i hgt (Fin.lt_def.mpr (by omega))
  · by_cases hxlast : G.Adj x (contractLift x y x (fan.w ⟨d - 1, by omega⟩))
    · -- Case 0 ∉ A, d - 1 ∈ A → p = 0, A = [p', d - 1] with 0 < p' < d - 1; swap x ↔ y!
      have hy0 : G.Adj y (contractLift x y x (fan.w ⟨0, by omega⟩)) :=
        (hcover ⟨0, by omega⟩).resolve_left hx0
      have hp0 : p.val = 0 := by
        have : p.val ≤ 0 := Fin.le_def.mp ((hy_iff _).mp hy0).1; omega
      have hq_lt_last : q.val < d - 1 := by
        by_contra hge
        rcases hA_ge2 with ⟨i₁, i₂, hne, h1, h2⟩
        have hsub : ∀ i : Fin d, G.Adj x (contractLift x y x (fan.w i)) →
            i = ⟨d - 1, by omega⟩ := by
          intro i hi
          have hi_lt := i.isLt
          by_cases hiz : i.val = 0
          · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hiz
            exact (hx0 (hi_eq ▸ hi)).elim
          · by_cases hil : i.val = d - 1
            · exact Fin.ext hil
            · exact (hx_not_in i (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) hi).elim
        exact hne ((hsub i₁ h1).trans (hsub i₂ h2).symm)
      let p' : Fin d :=
        if G.Adj x (contractLift x y x (fan.w q)) then q else ⟨q.val + 1, by omega⟩
      have hp'_iff : ∀ i : Fin d, G.Adj x (contractLift x y x (fan.w i)) ↔ p' ≤ i := by
        intro i
        dsimp only [p']; split_ifs with hq
        · constructor
          · intro hxi
            by_contra hlt; push Not at hlt
            have hlt_v := Fin.lt_def.mp hlt
            by_cases hiz : i.val = 0
            · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hiz
              exact hx0 (hi_eq ▸ hxi)
            · exact hx_not_in i (Fin.lt_def.mpr (by omega)) hlt hxi
          · intro hge
            rcases eq_or_lt_of_le hge with rfl | hgt
            · exact hq
            · exact (hcover i).resolve_right fun hy ↦
                not_le_of_gt hgt ((hy_iff i).mp hy).2
        · constructor
          · intro hxi
            by_contra hlt; push Not at hlt
            have hlt_v : i.val < q.val + 1 := Fin.lt_def.mp hlt
            by_cases hiz : i.val = 0
            · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hiz
              exact hx0 (hi_eq ▸ hxi)
            · by_cases hiq : i = q
              · exact hq (hiq ▸ hxi)
              · exact hx_not_in i (Fin.lt_def.mpr (by omega))
                  (Fin.lt_def.mpr (by have : i.val ≠ q.val := fun h ↦ hiq (Fin.ext h); omega)) hxi
          · intro hge
            have hge_v : q.val + 1 ≤ i.val := Fin.le_def.mp hge
            have hgt : q < i := Fin.lt_def.mpr (by omega)
            exact (hcover i).resolve_right fun hy ↦ not_le_of_gt hgt ((hy_iff i).mp hy).2
      have hp'_pos : 0 < p'.val := by
        dsimp only [p']; split_ifs
        · omega
        · dsimp only; omega
      have hp'_lt_last : p'.val < d - 1 := by
        by_contra hge
        rcases hA_ge2 with ⟨i₁, i₂, hne, h1, h2⟩
        have hsub : ∀ i : Fin d, G.Adj x (contractLift x y x (fan.w i)) →
            i = ⟨d - 1, by omega⟩ := fun i hi ↦ by
          have := Fin.le_def.mp ((hp'_iff i).mp hi)
          have := i.isLt
          exact Fin.ext (show i.val = d - 1 by omega)
        exact hne ((hsub i₁ h1).trans (hsub i₂ h2).symm)
      have hy_not_gt : ∀ i : Fin d, p' < i → ¬ G.Adj y (contractLift x y x (fan.w i)) := by
        intro i hgt hyi
        have h1 := Fin.lt_def.mp hgt
        have h2 := Fin.le_def.mp ((hy_iff i).mp hyi).2
        dsimp only [p'] at h1; split_ifs at h1
        · omega
        · dsimp only at h1; omega
      let e := contractEdgeSwapIso (G := G) x y
      let D' := ConvexDrawing.ofIso e.symm D
      let fan' := outerFanOfSwap fan
      have hlift_eq : ∀ i : Fin d,
          contractLift y x y (fan'.w i) = contractLift x y x (fan.w i) := fun i ↦
        contractLift_swap_of_ne_z (G := G) (hw_ne_z i)
      exact convexDrawing_uncontract_outer_boundary hxy.symm D' fan' hp'_pos hp'_lt_last
        (fun i ↦ by rw [hlift_eq i]; exact hp'_iff i)
        (fun i hgt ↦ by rw [hlift_eq i]; exact hy_not_gt i hgt)
    · -- Both 0 ∉ A and d - 1 ∉ A → p = 0 and q = d - 1 → A = ∅, impossible!
      exfalso
      have hy0 : G.Adj y (contractLift x y x (fan.w ⟨0, by omega⟩)) :=
        (hcover ⟨0, by omega⟩).resolve_left hx0
      have hylast : G.Adj y (contractLift x y x (fan.w ⟨d - 1, by omega⟩)) :=
        (hcover ⟨d - 1, by omega⟩).resolve_left hxlast
      have hp0 : p.val = 0 := by have : p.val ≤ 0 := Fin.le_def.mp ((hy_iff _).mp hy0).1; omega
      have hqlast : q.val = d - 1 := by
        have : d - 1 ≤ q.val := Fin.le_def.mp ((hy_iff _).mp hylast).2; omega
      rcases hA_ge2 with ⟨i₁, _, _, h1, _⟩
      have hi_lt := i₁.isLt
      by_cases hiz : i₁.val = 0
      · have hi_eq : i₁ = ⟨0, by omega⟩ := Fin.ext hiz
        exact hx0 (hi_eq ▸ h1)
      · by_cases hil : i₁.val = d - 1
        · have hi_eq : i₁ = ⟨d - 1, by omega⟩ := Fin.ext hil
          exact hxlast (hi_eq ▸ h1)
        · exact hx_not_in i₁ (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) h1

/-- **Thomassen Outer Uncontraction**: if `G` is finite, `3`-vertex-connected, and
Kuratowski-planar, `x ~ y` is an edge whose contraction `G / s(x, y)` is `3`-vertex-connected,
and `D` is a convex drawing of `G / s(x, y)` with `contractProj s(x, y) x ∈ D.outer`, then `G`
admits a convex drawing. -/
theorem convexDrawing_uncontract_outer [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (hK : G.IsKuratowskiPlanar)
    {x y : V} (hxy : G.Adj x y) (h3c : (G.contractEdge s(x, y)).IsVertexConnected 3)
    (D : ConvexDrawing (G.contractEdge s(x, y)))
    (hz_mem : contractProj s(x, y) x ∈ D.outer) :
    Nonempty (ConvexDrawing G) := by
  classical
  obtain ⟨fan⟩ := exists_outer_vertex_fan h3c D hz_mem
  rcases exists_neighbor_arc_of_cycle_fan h3 hK hxy fan.w fan.adj_z_iff fan.cycle
      fan.cycle_isCycle fan.z_notMem_cycle fan.idx fan.idx_strictMono fan.cycle_get_idx with
    ⟨p, q, hpq, hx_iff, hy_not_in⟩ | ⟨p, q, hpq, hy_iff, hx_not_in⟩
  · let e := contractEdgeSwapIso (G := G) x y
    let D' := ConvexDrawing.ofIso e.symm D
    let fan' := outerFanOfSwap fan
    have hw_ne_z : ∀ i : Fin fan.d, fan.w i ≠ contractProj s(x, y) x := fun i h ↦
      ((fan.adj_z_iff (fan.w i)).mpr ⟨i, rfl⟩).ne h.symm
    have hlift_eq : ∀ i : Fin fan.d,
        contractLift y x y (fan'.w i) = contractLift x y x (fan.w i) := fun i ↦
      contractLift_swap_of_ne_z (G := G) (hw_ne_z i)
    exact convexDrawing_uncontract_outer_canon h3 hxy.symm D' fan' hpq
      (fun i ↦ by rw [hlift_eq i]; exact hx_iff i)
      (fun i h1 h2 ↦ by rw [hlift_eq i]; exact hy_not_in i h1 h2)
  · exact convexDrawing_uncontract_outer_canon h3 hxy D fan hpq hy_iff hx_not_in

end OuterBoundaryUncontraction

end SimpleGraph
