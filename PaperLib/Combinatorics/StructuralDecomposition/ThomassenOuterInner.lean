module

public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenSplitAngle

/-!
# Thomassen Outer Uncontraction: Interior-Split Case

Proves the first canonical case of outer-vertex uncontraction (`contractProj s(x, y) x ∈ D.outer`):
when both boundary neighbors `fan.w 0` and `fan.w (d - 1)` of the contracted vertex `z` are
adjacent to `x`, while `N_G(y) \ {x}` is a contiguous arc `[p, q]` (`0 ≤ p < q ≤ d - 1`).
In this case `outer' = D.outer.map (contractLift x y x)` stays unchanged and `y` moves strictly
into the interior `polyOpen D.ν D.outer`.

Also provides `SimpleGraph.outerFanOfSwap` transporting an `OuterVertexFan` across
`contractEdgeSwapIso x y`.

## Main declarations

* `SimpleGraph.outerFanOfSwap`: transport of `OuterVertexFan` under `x ↔ y` swap.
* `SimpleGraph.convexDrawing_uncontract_outer_inner`: outer uncontraction when both outer
  neighbors of `z` belong to `N_G(x)`.
-/

@[expose] public section

namespace SimpleGraph

open Complex Function Set

section OuterInnerUncontraction

variable {V : Type*}

/-- Transport an `OuterVertexFan` at `contractProj s(x, y) x` across `contractEdgeSwapIso x y` to
an `OuterVertexFan` at `contractProj s(y, x) y`. -/
noncomputable def outerFanOfSwap {G : SimpleGraph V} {x y : V}
    {D : ConvexDrawing (G.contractEdge s(x, y))}
    (fan : OuterVertexFan D (contractProj s(x, y) x)) :
    OuterVertexFan (ConvexDrawing.ofIso (contractEdgeSwapIso (G := G) x y).symm D)
      (contractProj s(y, x) y) := by
  classical
  let e := contractEdgeSwapIso (G := G) x y
  let D' := ConvexDrawing.ofIso e.symm D
  have he_inv : ∀ v, e (e.symm v) = v := e.apply_symm_apply
  have he_inv2 : ∀ v, e.symm (e v) = v := e.symm_apply_apply
  have hD'_ν : ∀ q₀, D'.ν (e q₀) = D.ν q₀ := fun q₀ ↦ by
    change D.ν (e.symm (e q₀)) = D.ν q₀; rw [he_inv2]
  have hD'_faces_iff : ∀ F, F ∈ D'.faces ↔ ∃ F₀ ∈ D.faces, F₀.map e = F :=
    fun _ ↦ @Finset.mem_image _ _
      (@instDecidableEqList _ (fun a b ↦ Classical.propDecidable (a = b))) _ _ _
  exact
    { d := fan.d
      hd := fan.hd
      w := fun i ↦ e (fan.w i)
      w_inj := e.injective.comp fan.w_inj
      adj_z_iff := fun v ↦ by
        rw [← contractEdgeSwapIso_z (G := G) x y]
        constructor
        · intro hadj
          have hadj' : (G.contractEdge s(x, y)).Adj (contractProj s(x, y) x) (e.symm v) := by
            rw [← e.map_rel_iff, he_inv]; exact hadj
          obtain ⟨i, hi⟩ := (fan.adj_z_iff _).mp hadj'
          exact ⟨i, by rw [hi, he_inv]⟩
        · rintro ⟨i, rfl⟩
          exact e.map_rel_iff.mpr ((fan.adj_z_iff _).mpr ⟨i, rfl⟩)
      outerRot := fan.outerRot
      qMid := fan.qMid.map e
      outer_eq := by
        change (D.outer.map e).rotate fan.outerRot = _
        rw [← List.map_rotate, fan.outer_eq]
        simp only [List.map_cons, List.map_append, List.map_nil]
        rw [contractEdgeSwapIso_z (G := G) x y]
      φ_strictMono := by
        intro i j hij
        dsimp only
        rw [← contractEdgeSwapIso_z (G := G) x y, hD'_ν, hD'_ν, hD'_ν, hD'_ν]
        exact fan.φ_strictMono hij
      φ_zero := by
        rw [← contractEdgeSwapIso_z (G := G) x y, hD'_ν, hD'_ν]
        exact fan.φ_zero
      φ_last_lt_pi := by
        rw [← contractEdgeSwapIso_z (G := G) x y, hD'_ν, hD'_ν, hD'_ν]
        exact fan.φ_last_lt_pi
      face := fun i ↦ (fan.face i).map e
      rot := fan.rot
      mid := fun i ↦ (fan.mid i).map e
      face_mem := fun i ↦ (hD'_faces_iff _).mpr ⟨fan.face i, fan.face_mem i, rfl⟩
      face_rot := fun i ↦ by
        rw [← List.map_rotate, fan.face_rot i]
        simp only [List.map_cons, List.map_append, List.map_nil]
        rw [contractEdgeSwapIso_z (G := G) x y]
      face_inj := fun i j hij ↦ fan.face_inj (List.map_injective_iff.mpr e.injective hij)
      mem_faces_z_iff := fun F hF ↦ by
        rcases (hD'_faces_iff F).mp hF with ⟨F₀, hF₀, rfl⟩
        rw [← contractEdgeSwapIso_z (G := G) x y, List.mem_map_of_injective e.injective,
          fan.mem_faces_z_iff F₀ hF₀]
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
        · rintro ⟨i, hi⟩; exact ⟨i, List.map_injective_iff.mpr e.injective hi⟩
      cycle := fan.cycle.map e
      cycle_isCycle := by
        refine ⟨by rw [List.length_map]; exact fan.cycle_isCycle.1,
          fan.cycle_isCycle.2.1.map e.injective, fun i ↦ ?_⟩
        have hi : i.val < fan.cycle.length := by simpa only [List.length_map] using i.isLt
        have hmod : (i.val + 1) % (fan.cycle.map e).length = (i.val + 1) % fan.cycle.length := by
          simp only [List.length_map]
        simp only [List.getElem_map, hmod]
        exact e.map_rel_iff.mpr (fan.cycle_isCycle.2.2 ⟨i.val, hi⟩)
      z_notMem_cycle := by
        rw [← contractEdgeSwapIso_z (G := G) x y, List.mem_map_of_injective e.injective]
        exact fan.z_notMem_cycle
      idx := fun i ↦ ⟨(fan.idx i).val, by rw [List.length_map]; exact (fan.idx i).isLt⟩
      idx_strictMono := fun i j hij ↦ fan.idx_strictMono hij
      cycle_get_idx := fun i ↦ by simp only [List.getElem_map, fan.cycle_get_idx i] }

/-- Outer uncontraction (Case II.B): `z ∈ D.outer`, both outer neighbors `fan.w 0` and
`fan.w (d - 1)` are adjacent to `x`, and `N_G(y) \ {x} = [p, q]` with `0 ≤ p < q ≤ d - 1`. -/
theorem convexDrawing_uncontract_outer_inner [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y)
    (D : ConvexDrawing (G.contractEdge s(x, y)))
    (fan : OuterVertexFan D (contractProj s(x, y) x))
    {p q : Fin fan.d} (hpq : p < q)
    (hy_iff : ∀ i : Fin fan.d, G.Adj y (contractLift x y x (fan.w i)) ↔ p ≤ i ∧ i ≤ q)
    (hx_not_in : ∀ i : Fin fan.d, p < i → i < q → ¬ G.Adj x (contractLift x y x (fan.w i)))
    (hx0 : G.Adj x (contractLift x y x (fan.w ⟨0, by have := fan.hd; omega⟩)))
    (hxlast : G.Adj x (contractLift x y x (fan.w ⟨fan.d - 1, by have := fan.hd; omega⟩))) :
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
  have hq_lt := q.isLt
  have hpq_v : p.val < q.val := Fin.lt_def.mp hpq
  let hpA : Prop := G.Adj x (liftX (fan.w p))
  let hqA : Prop := G.Adj x (liftX (fan.w q))
  have hw_ne_z : ∀ i : Fin d, fan.w i ≠ z := fun i h ↦
    ((fan.adj_z_iff (fan.w i)).mpr ⟨i, rfl⟩).ne h.symm
  have hv_ne_xy : ∀ i : Fin d, liftX (fan.w i) ≠ x ∧ liftX (fan.w i) ≠ y :=
    fun i ↦ contractLift_ne_xy_of_ne_z (hw_ne_z i)
  have hcover : ∀ i : Fin d, G.Adj x (liftX (fan.w i)) ∨ G.Adj y (liftX (fan.w i)) := fun i ↦
    (contractLift_adj_z_iff (hw_ne_z i)).mp ((fan.adj_z_iff (fan.w i)).mpr ⟨i, rfl⟩)
  have hp_pos_of_not_hpA : ¬ hpA → 0 < p.val := by
    intro hnp
    by_contra h0
    have hp0 : p = ⟨0, by omega⟩ := Fin.ext (show p.val = 0 by omega)
    exact hnp (show G.Adj x (liftX (fan.w p)) by rw [hp0]; exact hx0)
  have hq_lt_last_of_not_hqA : ¬ hqA → q.val < d - 1 := by
    intro hnq
    by_contra hge
    have hql : q = ⟨d - 1, by omega⟩ := Fin.ext (show q.val = d - 1 by omega)
    exact hnq (show G.Adj x (liftX (fan.w q)) by rw [hql]; exact hxlast)
  -- Step 1: obtain valid split direction u
  let r : Fin d → ℂ := fun i ↦ D.ν (fan.w i) - D.ν z
  have hr0 : ∀ i : Fin d, r i ≠ 0 := fun i ↦
    sub_ne_zero.mpr (D.planar.injective_vertex.ne (hw_ne_z i))
  obtain ⟨u, hu0, hcr_u_ne, hcr_le_p, hcr_ge_q, hno_cross_idx⟩ :=
    exists_split_dir_outer_inner hd hr0 fan.φ_strictMono fan.φ_zero fan.φ_last_lt_pi hpq
  have hcross_u_all : ∀ v : V, v ≠ x → v ≠ y → (G.Adj x v ∨ G.Adj y v) →
      cross2D u (D.ν (π v) - D.ν z) ≠ 0 := by
    intro v hvx hvy hadj
    have hπv : π v ≠ z := fun h ↦ (contractProj_eq_z_iff'.mp h).elim hvx hvy
    have hlv : contractLift x y x (π v) = v := contractLift_proj_of_ne hvx hvy
    have hzv : (G.contractEdge s(x, y)).Adj z (π v) := by
      rw [contractLift_adj_z_iff hπv, hlv]; exact hadj
    obtain ⟨i, hi⟩ := (fan.adj_z_iff (π v)).mp hzv
    rw [← hi]; exact hcr_u_ne i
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
    have hji_bounds := (hy_iff j).mp hyj
    have hi_out : i ≤ p ∨ q ≤ i := by
      rcases le_or_gt i p with h1 | h1
      · exact Or.inl h1
      · rcases le_or_gt q i with h2 | h2
        · exact Or.inr h2
        · exact (hx_not_in i h1 h2 hxi).elim
    rw [← hi, ← hj]
    exact hno_cross_idx i j hij hji_bounds.1 hji_bounds.2 hi_out
  -- Step 2: outer' and faces'
  let outer' : List V := D.outer.map liftX
  have houter'_cyc : G.IsCycleList outer' :=
    liftFace_mem_isCycleList (Or.inl rfl) D.outer_cycle fan.outer_eq hx0 hxlast
  let faceImg : Fin (d - 1) → List V := fun j ↦
    if p.val ≤ j.val ∧ j.val < q.val then (fan.face j).map liftY
    else if ¬ hpA ∧ j.val + 1 = p.val then
      y :: x :: (fan.w ⟨j.val, by omega⟩ :: (fan.mid j ++ [fan.w ⟨j.val + 1, by omega⟩])).map liftX
    else if ¬ hqA ∧ j.val = q.val then
      x :: y :: (fan.w ⟨j.val, by omega⟩ :: (fan.mid j ++ [fan.w ⟨j.val + 1, by omega⟩])).map liftX
    else (fan.face j).map liftX
  let otherFaces : Finset (List V) := (D.faces.filter (fun F ↦ z ∉ F)).image (List.map liftX)
  let zFaces : Finset (List V) := Finset.univ.image faceImg
  let triP : Finset (List V) := if hpA then {[y, x, liftX (fan.w p)]} else ∅
  let triQ : Finset (List V) := if hqA then {[x, y, liftX (fan.w q)]} else ∅
  let faces' : Finset (List V) := otherFaces ∪ zFaces ∪ triP ∪ triQ
  -- Step 3: cycle validity
  have hfaceImg_cyc : ∀ j : Fin (d - 1), G.IsCycleList (faceImg j) := by
    intro j
    have hj_lt := j.isLt
    dsimp only [faceImg]; split_ifs with h1 h2 h3
    · refine liftFace_mem_isCycleList (Or.inr rfl) (D.faces_cycle _ (fan.face_mem j))
        (fan.face_rot j) ?_ ?_
      · rw [contractLift_eq_of_ne_z (a := y) (b := x) (hw_ne_z ⟨j.val, by omega⟩)]
        exact (hy_iff ⟨j.val, by omega⟩).mpr
          ⟨Fin.le_def.mpr h1.1, Fin.le_def.mpr (show j.val ≤ q.val by omega)⟩
      · rw [contractLift_eq_of_ne_z (a := y) (b := x) (hw_ne_z ⟨j.val + 1, by omega⟩)]
        exact (hy_iff ⟨j.val + 1, by omega⟩).mpr
          ⟨Fin.le_def.mpr (show p.val ≤ j.val + 1 by omega),
           Fin.le_def.mpr (show j.val + 1 ≤ q.val by omega)⟩
    · rcases h2 with ⟨_, hjp⟩
      have hxj : G.Adj x (liftX (fan.w ⟨j.val, by omega⟩)) :=
        (hcover ⟨j.val, by omega⟩).resolve_right fun hy ↦ by
          have : p.val ≤ j.val := Fin.le_def.mp ((hy_iff _).mp hy).1; omega
      have hyj1 : G.Adj y (liftX (fan.w ⟨j.val + 1, by omega⟩)) :=
        (hy_iff ⟨j.val + 1, by omega⟩).mpr
          ⟨Fin.le_def.mpr (show p.val ≤ j.val + 1 by omega),
           Fin.le_def.mpr (show j.val + 1 ≤ q.val by omega)⟩
      exact splitFace_yx_isCycleList hxy (D.faces_cycle _ (fan.face_mem j)) (fan.face_rot j)
        hxj hyj1
    · rcases h3 with ⟨_, hjq⟩
      have hyj : G.Adj y (liftX (fan.w ⟨j.val, by omega⟩)) :=
        (hy_iff ⟨j.val, by omega⟩).mpr
          ⟨Fin.le_def.mpr (show p.val ≤ j.val by omega),
           Fin.le_def.mpr (show j.val ≤ q.val by omega)⟩
      have hxj1 : G.Adj x (liftX (fan.w ⟨j.val + 1, by omega⟩)) :=
        (hcover ⟨j.val + 1, by omega⟩).resolve_right fun hy ↦ by
          have : j.val + 1 ≤ q.val := Fin.le_def.mp ((hy_iff _).mp hy).2; omega
      exact splitFace_xy_isCycleList hxy (D.faces_cycle _ (fan.face_mem j)) (fan.face_rot j)
        hyj hxj1
    · refine liftFace_mem_isCycleList (Or.inl rfl) (D.faces_cycle _ (fan.face_mem j))
        (fan.face_rot j) ?_ ?_
      · by_cases hjq : j.val = q.val
        · have heq : (⟨j.val, by omega⟩ : Fin d) = q := Fin.ext hjq
          rw [heq]; by_contra hnq; exact h3 ⟨hnq, hjq⟩
        · exact (hcover ⟨j.val, by omega⟩).resolve_right fun hy ↦ by
            have hb := (hy_iff _).mp hy
            have h1' : p.val ≤ j.val := Fin.le_def.mp hb.1
            have h2' : j.val ≤ q.val := Fin.le_def.mp hb.2
            exact h1 ⟨h1', by omega⟩
      · by_cases hjp : j.val + 1 = p.val
        · have heq : (⟨j.val + 1, by omega⟩ : Fin d) = p := Fin.ext hjp
          rw [heq]; by_contra hnp; exact h2 ⟨hnp, hjp⟩
        · exact (hcover ⟨j.val + 1, by omega⟩).resolve_right fun hy ↦ by
            have hb := (hy_iff _).mp hy
            have h1' : p.val ≤ j.val + 1 := Fin.le_def.mp hb.1
            have h2' : j.val + 1 ≤ q.val := Fin.le_def.mp hb.2
            exact h1 ⟨by omega, by omega⟩
  have hfaces'_cyc : ∀ F' ∈ faces', G.IsCycleList F' := by
    intro F' hF'
    simp only [faces', Finset.mem_union] at hF'
    rcases hF' with ((hoth | hzF) | htP) | htQ
    · rcases Finset.mem_image.mp hoth with ⟨F, hF, rfl⟩
      exact liftFace_notMem_isCycleList (D.faces_cycle F (Finset.mem_filter.mp hF).1)
        (Finset.mem_filter.mp hF).2
    · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
      exact hfaceImg_cyc j
    · dsimp only [triP] at htP; split_ifs at htP with hp
      · rw [Finset.mem_singleton.mp htP]
        exact isCycleList_triangle hxy.symm hp ((hy_iff p).mpr ⟨le_rfl, hpq.le⟩).symm
      · exact (Finset.notMem_empty _ htP).elim
    · dsimp only [triQ] at htQ; split_ifs at htQ with hq
      · rw [Finset.mem_singleton.mp htQ]
        exact isCycleList_triangle hxy ((hy_iff q).mpr ⟨hpq.le, le_rfl⟩) hq.symm
      · exact (Finset.notMem_empty _ htQ).elim
  -- Step 4: eventually planar + y ∈ polyOpen outer + strictly convex faces
  have hev_planar := eventually_isPlanarDrawing_split hxy D hu0 hcross_u_all hno_cross
  have hev_y_in_outer : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      D.ν z + ε • u ∈ polyOpen D.ν D.outer := by
    have hO_conv : IsStrictConvexPoly D.ν
        (z :: fan.w ⟨0, by omega⟩ :: (fan.qMid ++ [fan.w ⟨d - 1, by omega⟩])) := by
      rw [← fan.outer_eq]; exact (isStrictConvexPoly_rotate_iff fan.outerRot).mpr D.outer_convex
    obtain ⟨ε₀, hε₀, hy⟩ := eventually_add_smul_mem_polyOpen_head hO_conv
      (hcr_le_p ⟨0, by omega⟩ (Fin.le_def.mpr (Nat.zero_le _)))
      (hcr_ge_q ⟨d - 1, by omega⟩ (Fin.le_def.mpr (show q.val ≤ d - 1 by omega)))
    refine ⟨ε₀, hε₀, fun ε h0 hlt ↦ ?_⟩
    rw [← polyOpen_rotate fan.outerRot, fan.outer_eq]
    exact hy ε h0 hlt
  have hev_faces_conv : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ F' ∈ faces', IsStrictConvexPoly (splitVertexPos D u ε) F' := by
    refine exists_pos_forall_finset faces'
      (fun F' ε ↦ IsStrictConvexPoly (splitVertexPos D u ε) F') fun F' hF' ↦ ?_
    simp only [faces', Finset.mem_union] at hF'
    rcases hF' with ((hoth | hzF) | htP) | htQ
    · rcases Finset.mem_image.mp hoth with ⟨F, hF, rfl⟩
      exact ⟨1, zero_lt_one, fun ε _ _ ↦
        liftFace_x_isStrictConvexPoly hxy.ne D u ε (D.faces_convex F (Finset.mem_filter.mp hF).1)⟩
    · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
      have hj_lt := j.isLt
      dsimp only [faceImg]; split_ifs with h1 h2 h3
      · exact liftFace_y_eventually_isStrictConvexPoly D u (D.faces_convex _ (fan.face_mem j))
      · rcases h2 with ⟨_, hjp⟩
        exact splitFace_yx_eventually_isStrictConvexPoly hxy.ne D
          (D.faces_convex _ (fan.face_mem j)) (fan.face_rot j)
          (hcr_le_p ⟨j.val, by omega⟩ (Fin.le_def.mpr (show j.val ≤ p.val by omega)))
          (hcr_le_p ⟨j.val + 1, by omega⟩ (Fin.le_def.mpr (show j.val + 1 ≤ p.val by omega)))
      · rcases h3 with ⟨_, hjq⟩
        exact splitFace_xy_eventually_isStrictConvexPoly hxy.ne D
          (D.faces_convex _ (fan.face_mem j)) (fan.face_rot j)
          (hcr_ge_q ⟨j.val, by omega⟩ (Fin.le_def.mpr (show q.val ≤ j.val by omega)))
          (hcr_ge_q ⟨j.val + 1, by omega⟩ (Fin.le_def.mpr (show q.val ≤ j.val + 1 by omega)))
      · exact ⟨1, zero_lt_one, fun ε _ _ ↦
          liftFace_x_isStrictConvexPoly hxy.ne D u ε (D.faces_convex _ (fan.face_mem j))⟩
    · dsimp only [triP] at htP; split_ifs at htP with hp
      · rw [Finset.mem_singleton.mp htP]
        exact ⟨1, zero_lt_one, fun ε h0 _ ↦
          tri_yx_isStrictConvexPoly hxy.ne D h0 (hw_ne_z p) (hcr_le_p p le_rfl)⟩
      · exact (Finset.notMem_empty _ htP).elim
    · dsimp only [triQ] at htQ; split_ifs at htQ with hq
      · rw [Finset.mem_singleton.mp htQ]
        exact ⟨1, zero_lt_one, fun ε h0 _ ↦
          tri_xy_isStrictConvexPoly hxy.ne D h0 (hw_ne_z q) (hcr_ge_q q le_rfl)⟩
      · exact (Finset.notMem_empty _ htQ).elim
  obtain ⟨ε₁, hε₁, hpl⟩ := hev_planar
  obtain ⟨ε₂, hε₂, hyin⟩ := hev_y_in_outer
  obtain ⟨ε₃, hε₃, hfconv⟩ := hev_faces_conv
  let ε : ℝ := min ε₁ (min ε₂ ε₃) / 2
  have hmpos : 0 < min ε₁ (min ε₂ ε₃) := lt_min hε₁ (lt_min hε₂ hε₃)
  have hε0 : 0 < ε := half_pos hmpos
  have hε_lt1 : ε < ε₁ := lt_of_lt_of_le (half_lt_self hmpos) (min_le_left _ _)
  have hε_lt2 : ε < ε₂ :=
    lt_of_lt_of_le (half_lt_self hmpos) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_lt3 : ε < ε₃ :=
    lt_of_lt_of_le (half_lt_self hmpos) (le_trans (min_le_right _ _) (min_le_right _ _))
  -- Step 5: directed-edge characterizations
  have houter_z_succ : ∀ v, hasDirEdge D.outer z v ↔ v = fan.w ⟨0, by omega⟩ := by
    intro v
    rw [← hasDirEdge_rotate fan.outerRot, fan.outer_eq]
    have hnd : (z :: fan.w ⟨0, by omega⟩ :: (fan.qMid ++ [fan.w ⟨d - 1, by omega⟩])).Nodup := by
      rw [← fan.outer_eq]; exact List.nodup_rotate.mpr D.outer_cycle.2.1
    constructor
    · intro h; exact hasDirEdge_unique_succ hnd h (hasDirEdge_head_succ _ _ _ _)
    · rintro rfl; exact hasDirEdge_head_succ _ _ _ _
  have houter_z_pred : ∀ v, hasDirEdge D.outer v z ↔ v = fan.w ⟨d - 1, by omega⟩ := by
    intro v
    rw [← hasDirEdge_rotate fan.outerRot, fan.outer_eq]
    have hnd : (z :: fan.w ⟨0, by omega⟩ :: (fan.qMid ++ [fan.w ⟨d - 1, by omega⟩])).Nodup := by
      rw [← fan.outer_eq]; exact List.nodup_rotate.mpr D.outer_cycle.2.1
    constructor
    · intro h; exact hasDirEdge_unique_pred hnd h (hasDirEdge_last_head _ _ _ _)
    · rintro rfl; exact hasDirEdge_last_head _ _ _ _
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
    dsimp only [faceImg]; split_ifs with h1 h2 h3
    · rw [liftFace_y_hasDirEdge hxy.ne]; simp [π, hax, hbx]
    · rw [splitFace_yx_hasDirEdge (D.faces_cycle _ (fan.face_mem j)).2.1 (fan.face_rot j)]
      simp [π, hax, hay, hbx, hby]
    · rw [splitFace_xy_hasDirEdge (D.faces_cycle _ (fan.face_mem j)).2.1 (fan.face_rot j)]
      simp [π, hax, hay, hbx, hby]
    · rw [liftFace_x_hasDirEdge hxy.ne]; simp [π, hay, hby]
  have hfaceImg_dir_yx : ∀ j : Fin (d - 1),
      hasDirEdge (faceImg j) y x ↔ (¬ hpA ∧ j.val + 1 = p.val) := by
    intro j; have hj_lt := j.isLt
    dsimp only [faceImg]; split_ifs with h1 h2 h3
    · rw [liftFace_y_hasDirEdge hxy.ne]; simp only [ne_eq, not_true_eq_false, and_false,
        false_and, false_iff]; omega
    · rw [splitFace_yx_hasDirEdge (D.faces_cycle _ (fan.face_mem j)).2.1 (fan.face_rot j)]
      simp [h2]
    · rw [splitFace_xy_hasDirEdge (D.faces_cycle _ (fan.face_mem j)).2.1 (fan.face_rot j)]
      refine ⟨fun h ↦ ?_, fun h ↦ by omega⟩
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2, _⟩
      · exact (hxy.ne.symm h1).elim
      · exact ((hv_ne_xy ⟨j.val, by omega⟩).1 h2.symm).elim
      · exact ((hv_ne_xy ⟨j.val + 1, by omega⟩).2 h1.symm).elim
      · exact (h2 rfl).elim
    · rw [liftFace_x_hasDirEdge hxy.ne]; simp only [ne_eq, not_true_eq_false, false_and,
        false_iff]; exact h2
  have hfaceImg_dir_xy : ∀ j : Fin (d - 1),
      hasDirEdge (faceImg j) x y ↔ (¬ hqA ∧ j.val = q.val) := by
    intro j; have hj_lt := j.isLt
    dsimp only [faceImg]; split_ifs with h1 h2 h3
    · rw [liftFace_y_hasDirEdge hxy.ne]; simp only [ne_eq, not_true_eq_false, false_and,
        false_iff]; omega
    · rw [splitFace_yx_hasDirEdge (D.faces_cycle _ (fan.face_mem j)).2.1 (fan.face_rot j)]
      refine ⟨fun h ↦ ?_, fun h ↦ by omega⟩
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hxy.ne h1).elim
      · exact ((hv_ne_xy ⟨j.val, by omega⟩).2 h2.symm).elim
      · exact ((hv_ne_xy ⟨j.val + 1, by omega⟩).1 h1.symm).elim
      · exact (h1 rfl).elim
    · rw [splitFace_xy_hasDirEdge (D.faces_cycle _ (fan.face_mem j)).2.1 (fan.face_rot j)]
      simp [h3]
    · rw [liftFace_x_hasDirEdge hxy.ne]; simp only [ne_eq, not_true_eq_false, and_false,
        false_and, false_iff]; exact h3
  have hfaceImg_dir_xv : ∀ (j : Fin (d - 1)) (i : Fin d),
      hasDirEdge (faceImg j) x (liftX (fan.w i)) ↔
        j.val = i.val ∧ ¬ (p.val ≤ i.val ∧ i.val < q.val) ∧ ¬ (¬ hqA ∧ i.val = q.val) := by
    intro j i; have hj_lt := j.isLt; have hvi := hv_ne_xy i
    dsimp only [faceImg]; split_ifs with h1 h2 h3
    · rw [liftFace_y_hasDirEdge hxy.ne]
      simp only [ne_eq, not_true_eq_false, false_and, false_iff]
      rintro ⟨heq, hn1, _⟩; exact hn1 (heq ▸ h1)
    · rw [splitFace_yx_hasDirEdge (D.faces_cycle _ (fan.face_mem j)).2.1 (fan.face_rot j)]
      refine ⟨fun h ↦ ?_, fun ⟨heq, _, _⟩ ↦
        Or.inr (Or.inl ⟨rfl, by dsimp only [liftX]; congr 2; exact Fin.ext heq.symm⟩)⟩
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hxy.ne h1).elim
      · have hji : (⟨j.val, by omega⟩ : Fin d) = i :=
          fan.w_inj (contractLift_injective (Or.inl rfl) h2.symm)
        have hval := congrArg Fin.val hji; dsimp at hval
        exact ⟨hval, by omega, by omega⟩
      · exact ((hv_ne_xy ⟨j.val + 1, by omega⟩).1 h1.symm).elim
      · exact (h1 rfl).elim
    · rw [splitFace_xy_hasDirEdge (D.faces_cycle _ (fan.face_mem j)).2.1 (fan.face_rot j)]
      refine ⟨fun h ↦ ?_, fun ⟨heq, _, hn3⟩ ↦ (hn3 ⟨h3.1, heq.symm.trans h3.2⟩).elim⟩
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hvi.2 h2).elim
      · exact (hxy.ne h1).elim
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
        have hval := congrArg Fin.val hji; dsimp at hval
        rw [← hval]; exact ⟨rfl, h1, h3⟩
      · rintro ⟨heq, _, _⟩; congr 1; exact Fin.ext heq.symm
  have hfaceImg_dir_vx : ∀ (j : Fin (d - 1)) (i : Fin d),
      hasDirEdge (faceImg j) (liftX (fan.w i)) x ↔
        j.val + 1 = i.val ∧ ¬ (p.val ≤ j.val ∧ j.val < q.val) ∧ ¬ (¬ hpA ∧ j.val + 1 = p.val) := by
    intro j i; have hj_lt := j.isLt; have hvi := hv_ne_xy i
    dsimp only [faceImg]; split_ifs with h1 h2 h3
    · rw [liftFace_y_hasDirEdge hxy.ne]
      simp only [ne_eq, not_true_eq_false, and_false, false_and, false_iff]
      rintro ⟨_, hn1, _⟩; exact hn1 h1
    · rw [splitFace_yx_hasDirEdge (D.faces_cycle _ (fan.face_mem j)).2.1 (fan.face_rot j)]
      refine ⟨fun h ↦ ?_, fun ⟨_, _, hn2⟩ ↦ (hn2 h2).elim⟩
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, _, h3, _⟩
      · exact (hvi.2 h1).elim
      · exact (hvi.1 h1).elim
      · exact (hxy.ne h2).elim
      · exact (h3 rfl).elim
    · rw [splitFace_xy_hasDirEdge (D.faces_cycle _ (fan.face_mem j)).2.1 (fan.face_rot j)]
      refine ⟨fun h ↦ ?_, fun ⟨heq, _, _⟩ ↦
        Or.inr (Or.inr (Or.inl ⟨by dsimp only [liftX]; congr 2; exact Fin.ext heq.symm, rfl⟩))⟩
      rcases h with ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨_, _, h3', _⟩
      · exact (hvi.1 h1').elim
      · exact (hvi.2 h1').elim
      · have hi : i = ⟨j.val + 1, by omega⟩ := fan.w_inj (contractLift_injective (Or.inl rfl) h1')
        have hval := congrArg Fin.val hi; dsimp at hval
        exact ⟨hval.symm, h1, h2⟩
      · exact (h3' rfl).elim
    · rw [liftFace_x_hasDirEdge hxy.ne]
      simp only [hvi.2, hxy.ne, liftX, ne_eq, not_false_eq_true, true_and,
        contractProj_contractLift (Or.inl rfl)]
      change hasDirEdge (fan.face j) (fan.w i) z ↔ _
      rw [hface_z_pred j (fan.w i)]
      constructor
      · intro heq
        have hi : i = ⟨j.val + 1, by omega⟩ := fan.w_inj heq
        have hval := congrArg Fin.val hi; dsimp at hval
        exact ⟨hval.symm, h1, h2⟩
      · rintro ⟨heq, _, _⟩; congr 1; exact Fin.ext heq.symm
  have hfaceImg_dir_yv : ∀ (j : Fin (d - 1)) (i : Fin d),
      hasDirEdge (faceImg j) y (liftX (fan.w i)) ↔
        j.val = i.val ∧ ((p.val ≤ i.val ∧ i.val < q.val) ∨ (¬ hqA ∧ i.val = q.val)) := by
    intro j i; have hj_lt := j.isLt; have hvi := hv_ne_xy i
    dsimp only [faceImg]; split_ifs with h1 h2 h3
    · rw [liftFace_y_hasDirEdge hxy.ne]
      simp only [hxy.ne.symm, hvi.1, liftX, ne_eq, not_false_eq_true, true_and,
        contractProj_contractLift (Or.inl rfl), contractProj_eq_z_iff'.mpr (Or.inr rfl)]
      change hasDirEdge (fan.face j) z (fan.w i) ↔ _
      rw [hface_z_succ j (fan.w i)]
      constructor
      · intro heq
        have hji : (⟨j.val, by omega⟩ : Fin d) = i := fan.w_inj heq.symm
        have hval := congrArg Fin.val hji; dsimp at hval
        rw [← hval]; exact ⟨rfl, Or.inl h1⟩
      · rintro ⟨heq, _⟩; congr 1; exact Fin.ext heq.symm
    · rw [splitFace_yx_hasDirEdge (D.faces_cycle _ (fan.face_mem j)).2.1 (fan.face_rot j)]
      refine ⟨fun h ↦ ?_, fun ⟨heq, hor⟩ ↦ by rcases hor with h1' | h3' <;> omega⟩
      rcases h with ⟨_, h2'⟩ | ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨_, h2', _⟩
      · exact (hvi.1 h2').elim
      · exact (hxy.ne.symm h1').elim
      · exact ((hv_ne_xy ⟨j.val + 1, by omega⟩).2 h1'.symm).elim
      · exact (h2' rfl).elim
    · rw [splitFace_xy_hasDirEdge (D.faces_cycle _ (fan.face_mem j)).2.1 (fan.face_rot j)]
      refine ⟨fun h ↦ ?_, fun ⟨heq, _⟩ ↦
        Or.inr (Or.inl ⟨rfl, by dsimp only [liftX]; congr 2; exact Fin.ext heq.symm⟩)⟩
      rcases h with ⟨h1', _⟩ | ⟨_, h2'⟩ | ⟨h1', _⟩ | ⟨_, h2', _⟩
      · exact (hxy.ne.symm h1').elim
      · have hji : (⟨j.val, by omega⟩ : Fin d) = i :=
          fan.w_inj (contractLift_injective (Or.inl rfl) h2'.symm)
        have hval := congrArg Fin.val hji; dsimp at hval
        rw [← hval]; exact ⟨rfl, Or.inr h3⟩
      · exact ((hv_ne_xy ⟨j.val + 1, by omega⟩).2 h1'.symm).elim
      · exact (h2' rfl).elim
    · rw [liftFace_x_hasDirEdge hxy.ne]
      simp only [ne_eq, not_true_eq_false, false_and, false_iff]
      rintro ⟨heq, h1' | h3'⟩
      · exact h1 (heq ▸ h1')
      · exact h3 (heq ▸ h3')
  have hfaceImg_dir_vy : ∀ (j : Fin (d - 1)) (i : Fin d),
      hasDirEdge (faceImg j) (liftX (fan.w i)) y ↔
        j.val + 1 = i.val ∧ ((p.val ≤ j.val ∧ j.val < q.val) ∨ (¬ hpA ∧ j.val + 1 = p.val)) := by
    intro j i; have hj_lt := j.isLt; have hvi := hv_ne_xy i
    dsimp only [faceImg]; split_ifs with h1 h2 h3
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
      rcases h with ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨_, _, _, h4', _⟩
      · exact (hvi.2 h1').elim
      · exact (hvi.1 h1').elim
      · have hi : i = ⟨j.val + 1, by omega⟩ := fan.w_inj (contractLift_injective (Or.inl rfl) h1')
        have hval := congrArg Fin.val hi; dsimp at hval
        exact ⟨hval.symm, Or.inr h2⟩
      · exact (h4' rfl).elim
    · rw [splitFace_xy_hasDirEdge (D.faces_cycle _ (fan.face_mem j)).2.1 (fan.face_rot j)]
      refine ⟨fun h ↦ ?_, fun ⟨_, hor⟩ ↦ by rcases hor with h1' | h2' <;> omega⟩
      rcases h with ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨_, h2'⟩ | ⟨_, _, _, h4', _⟩
      · exact (hvi.1 h1').elim
      · exact (hvi.2 h1').elim
      · exact (hxy.ne.symm h2').elim
      · exact (h4' rfl).elim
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
    rcases hF' with ((hoth | hzF) | htP) | htQ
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
    · exfalso; dsimp only [triQ] at htQ; split_ifs at htQ with hq
      · rw [Finset.mem_singleton.mp htQ, hasDirEdge_triangle_iff] at hdir
        rcases hdir with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> contradiction
      · exact Finset.notMem_empty _ htQ
  have hmem_of_D : ∀ {F : List (Quotient (edgeSetoid s(x, y)))}, F ∈ D.faces →
      ∃ F' ∈ faces',
        ((z ∉ F ∧ F' = F.map liftX) ∨
          (∃ j : Fin (d - 1), F = fan.face j ∧ F' = faceImg j)) := by
    intro F hF
    by_cases hzF : z ∈ F
    · obtain ⟨j, rfl⟩ := (fan.mem_faces_z_iff F hF).mp hzF
      exact ⟨faceImg j, Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))),
        Or.inr ⟨j, rfl, rfl⟩⟩
    · exact ⟨F.map liftX, Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hF, hzF⟩)))),
        Or.inl ⟨hzF, rfl⟩⟩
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
  -- Shared unique-face lemmas for x → v i and v i → x
  have huniq_xv : ∀ (i : Fin d), i.val < d - 1 → G.Adj x (liftX (fan.w i)) →
      ∃! F', F' ∈ faces' ∧ hasDirEdge F' x (liftX (fan.w i)) := by
    intro i hilt hxi
    by_cases hip : hpA ∧ i = p
    · rcases hip with ⟨hp, hip_eq⟩; subst i
      refine ⟨[y, x, liftX (fan.w p)],
        ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [triP, hp])),
         (hasDirEdge_triangle_iff ..).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩,
        fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
      simp only [faces', Finset.mem_union] at hF'm
      rcases hF'm with ((hoth | hzF) | htP) | htQ
      · exact (hno_other_incident (Or.inl rfl) F' hoth hF'd).elim
      · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
        exact (((hfaceImg_dir_xv j p).mp hF'd).2.1 ⟨le_rfl, hpq_v⟩).elim
      · simp only [triP, hp, ite_true, Finset.mem_singleton] at htP; exact htP
      · dsimp only [triQ] at htQ; split_ifs at htQ with hq
        · rw [Finset.mem_singleton.mp htQ, hasDirEdge_triangle_iff] at hF'd
          rcases hF'd with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact ((hv_ne_xy p).2 h2).elim
          · exact (hxy.ne h1).elim
          · exact ((hv_ne_xy q).1 h1.symm).elim
        · exact (Finset.notMem_empty _ htQ).elim
    · have hnotB : ¬ (p.val ≤ i.val ∧ i.val < q.val) := fun ⟨h1, h2⟩ ↦ by
        rcases eq_or_lt_of_le h1 with heq | hlt
        · have hip' : i = p := Fin.ext heq.symm
          exact hip ⟨show G.Adj x (liftX (fan.w p)) by rw [← hip']; exact hxi, hip'⟩
        · exact hx_not_in i (Fin.lt_def.mpr hlt) (Fin.lt_def.mpr h2) hxi
      have hnotQ : ¬ (¬ hqA ∧ i.val = q.val) := fun ⟨hnq, heq⟩ ↦
        hnq (show G.Adj x (liftX (fan.w q)) by rw [← Fin.ext heq]; exact hxi)
      refine ⟨faceImg ⟨i.val, hilt⟩, ⟨Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))),
        (hfaceImg_dir_xv ⟨i.val, hilt⟩ i).mpr ⟨rfl, hnotB, hnotQ⟩⟩, fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
      simp only [faces', Finset.mem_union] at hF'm
      rcases hF'm with ((hoth | hzF) | htP) | htQ
      · exact (hno_other_incident (Or.inl rfl) F' hoth hF'd).elim
      · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
        congr 1; exact Fin.ext ((hfaceImg_dir_xv j i).mp hF'd).1
      · dsimp only [triP] at htP; split_ifs at htP with hp
        · rw [Finset.mem_singleton.mp htP, hasDirEdge_triangle_iff] at hF'd
          rcases hF'd with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact (hxy.ne h1).elim
          · exact (hip ⟨hp, fan.w_inj (contractLift_injective (Or.inl rfl) h2)⟩).elim
          · exact ((hv_ne_xy p).1 h1.symm).elim
        · exact (Finset.notMem_empty _ htP).elim
      · dsimp only [triQ] at htQ; split_ifs at htQ with hq
        · rw [Finset.mem_singleton.mp htQ, hasDirEdge_triangle_iff] at hF'd
          rcases hF'd with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact ((hv_ne_xy i).2 h2).elim
          · exact (hxy.ne h1).elim
          · exact ((hv_ne_xy q).1 h1.symm).elim
        · exact (Finset.notMem_empty _ htQ).elim
  have huniq_vx : ∀ (i : Fin d), 0 < i.val → G.Adj x (liftX (fan.w i)) →
      ∃! F', F' ∈ faces' ∧ hasDirEdge F' (liftX (fan.w i)) x := by
    intro i hipos hxi
    have hi_lt := i.isLt
    by_cases hiq : hqA ∧ i = q
    · rcases hiq with ⟨hq, hiq_eq⟩; subst i
      refine ⟨[x, y, liftX (fan.w q)], ⟨Finset.mem_union_right _ (by simp [triQ, hq]),
        (hasDirEdge_triangle_iff ..).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩,
        fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
      simp only [faces', Finset.mem_union] at hF'm
      rcases hF'm with ((hoth | hzF) | htP) | htQ
      · exact (hno_other_incident (Or.inr (Or.inr (Or.inl rfl))) F' hoth hF'd).elim
      · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
        have h := (hfaceImg_dir_vx j q).mp hF'd
        exact (h.2.1 ⟨by omega, by omega⟩).elim
      · dsimp only [triP] at htP; split_ifs at htP with hp
        · rw [Finset.mem_singleton.mp htP, hasDirEdge_triangle_iff] at hF'd
          rcases hF'd with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
          · exact ((hv_ne_xy q).2 h1).elim
          · exact ((hv_ne_xy q).1 h1).elim
          · exact (hxy.ne h2).elim
        · exact (Finset.notMem_empty _ htP).elim
      · simp only [triQ, hq, ite_true, Finset.mem_singleton] at htQ; exact htQ
    · have hnotB : ¬ (p.val ≤ i.val - 1 ∧ i.val - 1 < q.val) := fun ⟨h1, h2⟩ ↦ by
        rcases eq_or_lt_of_le (show i.val ≤ q.val by omega) with heq | hlt
        · have hiq' : i = q := Fin.ext heq
          exact hiq ⟨show G.Adj x (liftX (fan.w q)) by rw [← hiq']; exact hxi, hiq'⟩
        · exact hx_not_in i (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr hlt) hxi
      have hnotP : ¬ (¬ hpA ∧ i.val - 1 + 1 = p.val) := fun ⟨hnp, heq⟩ ↦
        hnp (show G.Adj x (liftX (fan.w p)) by
          rw [← Fin.ext (show i.val = p.val by omega)]; exact hxi)
      refine ⟨faceImg ⟨i.val - 1, by omega⟩, ⟨Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))),
        (hfaceImg_dir_vx ⟨i.val - 1, by omega⟩ i).mpr ⟨show i.val - 1 + 1 = i.val by omega,
          hnotB, hnotP⟩⟩, fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
      simp only [faces', Finset.mem_union] at hF'm
      rcases hF'm with ((hoth | hzF) | htP) | htQ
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
      · dsimp only [triQ] at htQ; split_ifs at htQ with hq
        · rw [Finset.mem_singleton.mp htQ, hasDirEdge_triangle_iff] at hF'd
          rcases hF'd with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact ((hv_ne_xy i).1 h1).elim
          · exact ((hv_ne_xy i).2 h1).elim
          · exact (hiq ⟨hq, fan.w_inj (contractLift_injective (Or.inl rfl) h1)⟩).elim
        · exact (Finset.notMem_empty _ htQ).elim
  -- Step 6: Assemble ConvexDrawing G!
  refine ⟨{
    ν := splitVertexPos D u ε
    planar := hpl ε hε0 hε_lt1
    outer := outer'
    outer_cycle := houter'_cyc
    outer_convex := liftFace_x_isStrictConvexPoly hxy.ne D u ε D.outer_convex
    verts_in_outer := fun v ↦ by
      rw [liftFace_x_polyClosed hxy.ne D u ε D.outer]
      by_cases hvy : v = y
      · subst v; rw [splitVertexPos_y]
        exact polyOpen_subset_polyClosed D.ν D.outer (hyin ε hε0 hε_lt2)
      · rw [splitVertexPos_of_ne D u ε hvy]; exact D.verts_in_outer (π v)
    faces := faces'
    faces_cycle := hfaces'_cyc
    faces_convex := hfconv ε hε0 hε_lt3
    inc_outer := fun a b hab ↦ ?_
    inc_inner := fun a b hab hno1 hno2 ↦ ?_
  }⟩
  · -- inc_outer
    rw [liftFace_x_hasDirEdge hxy.ne] at hab
    rcases hab with ⟨hay, hby, hout⟩
    by_cases hax : a = x
    · subst a
      have hbw0 : π b = fan.w ⟨0, by omega⟩ := (houter_z_succ (π b)).mp hout
      have hbx : b ≠ x := fun h ↦ hw_ne_z ⟨0, by omega⟩ (hbw0.symm.trans (congrArg π h))
      have hb_eq : b = liftX (fan.w ⟨0, by omega⟩) := by
        dsimp only [liftX]; rw [← hbw0, contractLift_proj_of_ne hbx hby]
      subst b
      refine ⟨huniq_xv ⟨0, by omega⟩ (show 0 < d - 1 by omega) hx0, fun F' hF' hrev ↦ ?_⟩
      simp only [faces', Finset.mem_union] at hF'
      rcases hF' with ((hoth | hzF) | htP) | htQ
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
      · dsimp only [triQ] at htQ; split_ifs at htQ with hq
        · rw [Finset.mem_singleton.mp htQ, hasDirEdge_triangle_iff] at hrev
          rcases hrev with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hv_ne_xy ⟨0, by omega⟩).1 h1
          · exact (hv_ne_xy ⟨0, by omega⟩).2 h1
          · have hq0 : q = ⟨0, by omega⟩ :=
              (fan.w_inj (contractLift_injective (Or.inl rfl) h1)).symm
            have : q.val = 0 := congrArg Fin.val hq0; omega
        · exact Finset.notMem_empty _ htQ
    · by_cases hbx : b = x
      · subst b
        have hawl : π a = fan.w ⟨d - 1, by omega⟩ := (houter_z_pred (π a)).mp hout
        have ha_eq : a = liftX (fan.w ⟨d - 1, by omega⟩) := by
          dsimp only [liftX]; rw [← hawl, contractLift_proj_of_ne hax hay]
        subst a
        refine ⟨huniq_vx ⟨d - 1, by omega⟩ (show 0 < d - 1 by omega) hxlast, fun F' hF' hrev ↦ ?_⟩
        simp only [faces', Finset.mem_union] at hF'
        rcases hF' with ((hoth | hzF) | htP) | htQ
        · exact hno_other_incident (Or.inl rfl) F' hoth hrev
        · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
          have h : j.val = d - 1 := ((hfaceImg_dir_xv j ⟨d - 1, by omega⟩).mp hrev).1
          have := j.isLt; omega
        · dsimp only [triP] at htP; split_ifs at htP with hp
          · rw [Finset.mem_singleton.mp htP, hasDirEdge_triangle_iff] at hrev
            rcases hrev with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hxy.ne h1
            · have hpl : p = ⟨d - 1, by omega⟩ :=
                (fan.w_inj (contractLift_injective (Or.inl rfl) h2)).symm
              have : p.val = d - 1 := congrArg Fin.val hpl; omega
            · exact (hv_ne_xy p).1 h1.symm
          · exact Finset.notMem_empty _ htP
        · dsimp only [triQ] at htQ; split_ifs at htQ with hq
          · rw [Finset.mem_singleton.mp htQ, hasDirEdge_triangle_iff] at hrev
            rcases hrev with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact (hv_ne_xy ⟨d - 1, by omega⟩).2 h2
            · exact hxy.ne h1
            · exact (hv_ne_xy q).1 h1.symm
          · exact Finset.notMem_empty _ htQ
      · obtain ⟨h1, h2⟩ := D.inc_outer (π a) (π b) hout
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
        · subst v'
          by_cases hq : hqA
          · refine ⟨[x, y, liftX (fan.w q)], ⟨Finset.mem_union_right _ (by simp [triQ, hq]),
              (hasDirEdge_triangle_iff ..).mpr (Or.inl ⟨rfl, rfl⟩)⟩, fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
            simp only [faces', Finset.mem_union] at hF'm
            rcases hF'm with ((hoth | hzF) | htP) | htQ
            · exact (hno_other_incident (Or.inl rfl) F' hoth hF'd).elim
            · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
              exact (((hfaceImg_dir_xy j).mp hF'd).1 hq).elim
            · dsimp only [triP] at htP; split_ifs at htP with hp
              · rw [Finset.mem_singleton.mp htP, hasDirEdge_triangle_iff] at hF'd
                rcases hF'd with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
                · exact (hxy.ne h1).elim
                · exact ((hv_ne_xy p).2 h2.symm).elim
                · exact ((hv_ne_xy p).1 h1.symm).elim
              · exact (Finset.notMem_empty _ htP).elim
            · simp only [triQ, hq, ite_true, Finset.mem_singleton] at htQ; exact htQ
          · have hqlt : q.val < d - 1 := hq_lt_last_of_not_hqA hq
            refine ⟨faceImg ⟨q.val, hqlt⟩, ⟨Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))),
              (hfaceImg_dir_xy ⟨q.val, hqlt⟩).mpr ⟨hq, rfl⟩⟩, fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
            simp only [faces', Finset.mem_union] at hF'm
            rcases hF'm with ((hoth | hzF) | htP) | htQ
            · exact (hno_other_incident (Or.inl rfl) F' hoth hF'd).elim
            · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
              congr 1; exact Fin.ext ((hfaceImg_dir_xy j).mp hF'd).2
            · dsimp only [triP] at htP; split_ifs at htP with hp
              · rw [Finset.mem_singleton.mp htP, hasDirEdge_triangle_iff] at hF'd
                rcases hF'd with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
                · exact (hxy.ne h1).elim
                · exact ((hv_ne_xy p).2 h2.symm).elim
                · exact ((hv_ne_xy p).1 h1.symm).elim
              · exact (Finset.notMem_empty _ htP).elim
            · simp only [triQ, hq, ite_false] at htQ; exact (Finset.notMem_empty _ htQ).elim
        · have hbx : v' ≠ x := hab.ne.symm
          have hπb : π v' ≠ z := fun h ↦ (contractProj_eq_z_iff'.mp h).elim hbx hby
          have hlb : contractLift x y x (π v') = v' := contractLift_proj_of_ne hbx hby
          have hadj_b : (G.contractEdge s(x, y)).Adj z (π v') := by
            rw [contractLift_adj_z_iff hπb, hlb]; exact Or.inl hab
          obtain ⟨i, hi⟩ := (fan.adj_z_iff (π v')).mp hadj_b
          have hbi : v' = liftX (fan.w i) := by dsimp only [liftX]; rw [hi, hlb]
          subst v'
          have hilt : i.val < d - 1 := by
            by_contra hge
            have hil : i = ⟨d - 1, by omega⟩ :=
              Fin.ext (show i.val = d - 1 by have := i.isLt; omega)
            rw [hil] at hnb
            exact hnb ((liftFace_x_hasDirEdge hxy.ne D.outer _ _).mpr ⟨(hv_ne_xy _).2, hxy.ne,
              by dsimp only [liftX]; rw [contractProj_contractLift (Or.inl rfl)]
                 exact (houter_z_pred _).mpr rfl⟩)
          exact huniq_xv i hilt hab
      · by_cases hay : u' = y
        · subst u'
          by_cases hbx : v' = x
          · subst v'
            by_cases hp : hpA
            · refine ⟨[y, x, liftX (fan.w p)],
                ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [triP, hp])),
                 (hasDirEdge_triangle_iff ..).mpr (Or.inl ⟨rfl, rfl⟩)⟩, fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
              simp only [faces', Finset.mem_union] at hF'm
              rcases hF'm with ((hoth | hzF) | htP) | htQ
              · exact (hno_other_incident (Or.inr (Or.inl rfl)) F' hoth hF'd).elim
              · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
                exact (((hfaceImg_dir_yx j).mp hF'd).1 hp).elim
              · simp only [triP, hp, ite_true, Finset.mem_singleton] at htP; exact htP
              · dsimp only [triQ] at htQ; split_ifs at htQ with hq
                · rw [Finset.mem_singleton.mp htQ, hasDirEdge_triangle_iff] at hF'd
                  rcases hF'd with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact (hxy.ne h1.symm).elim
                  · exact ((hv_ne_xy q).1 h2.symm).elim
                  · exact ((hv_ne_xy q).2 h1.symm).elim
                · exact (Finset.notMem_empty _ htQ).elim
            · have hppos : 0 < p.val := hp_pos_of_not_hpA hp
              refine ⟨faceImg ⟨p.val - 1, by omega⟩, ⟨Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_image_of_mem _ (Finset.mem_univ _)))),
                (hfaceImg_dir_yx ⟨p.val - 1, by omega⟩).mpr
                  ⟨hp, show p.val - 1 + 1 = p.val by omega⟩⟩,
                fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
              simp only [faces', Finset.mem_union] at hF'm
              rcases hF'm with ((hoth | hzF) | htP) | htQ
              · exact (hno_other_incident (Or.inr (Or.inl rfl)) F' hoth hF'd).elim
              · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
                have h := ((hfaceImg_dir_yx j).mp hF'd).2
                congr 1; exact Fin.ext (show j.val = p.val - 1 by omega)
              · simp only [triP, hp, ite_false] at htP; exact (Finset.notMem_empty _ htP).elim
              · dsimp only [triQ] at htQ; split_ifs at htQ with hq
                · rw [Finset.mem_singleton.mp htQ, hasDirEdge_triangle_iff] at hF'd
                  rcases hF'd with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact (hxy.ne h1.symm).elim
                  · exact ((hv_ne_xy q).1 h2.symm).elim
                  · exact ((hv_ne_xy q).2 h1.symm).elim
                · exact (Finset.notMem_empty _ htQ).elim
          · have hby : v' ≠ y := hab.ne.symm
            have hπb : π v' ≠ z := fun h ↦ (contractProj_eq_z_iff'.mp h).elim hbx hby
            have hlb : contractLift x y x (π v') = v' := contractLift_proj_of_ne hbx hby
            have hadj_b : (G.contractEdge s(x, y)).Adj z (π v') := by
              rw [contractLift_adj_z_iff hπb, hlb]; exact Or.inr hab
            obtain ⟨i, hi⟩ := (fan.adj_z_iff (π v')).mp hadj_b
            have hbi : v' = liftX (fan.w i) := by dsimp only [liftX]; rw [hi, hlb]
            subst v'
            have hib := (hy_iff i).mp hab
            have hpi_v := Fin.le_def.mp hib.1; have hiq_v := Fin.le_def.mp hib.2
            by_cases hiq : hqA ∧ i = q
            · rcases hiq with ⟨hq, hiq_eq⟩; subst i
              refine ⟨[x, y, liftX (fan.w q)], ⟨Finset.mem_union_right _ (by simp [triQ, hq]),
                (hasDirEdge_triangle_iff ..).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩,
                fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
              simp only [faces', Finset.mem_union] at hF'm
              rcases hF'm with ((hoth | hzF) | htP) | htQ
              · exact (hno_other_incident (Or.inr (Or.inl rfl)) F' hoth hF'd).elim
              · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
                rcases ((hfaceImg_dir_yv j q).mp hF'd).2 with ⟨_, hlt⟩ | ⟨hnq, _⟩
                · omega
                · exact (hnq hq).elim
              · dsimp only [triP] at htP; split_ifs at htP with hp
                · rw [Finset.mem_singleton.mp htP, hasDirEdge_triangle_iff] at hF'd
                  rcases hF'd with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact ((hv_ne_xy q).1 h2).elim
                  · exact (hxy.ne h1.symm).elim
                  · exact ((hv_ne_xy p).2 h1.symm).elim
                · exact (Finset.notMem_empty _ htP).elim
              · simp only [triQ, hq, ite_true, Finset.mem_singleton] at htQ; exact htQ
            · have hilt : i.val < d - 1 := by
                rcases eq_or_lt_of_le hiq_v with heq | hlt
                · have hnq : ¬ hqA := fun hq ↦ hiq ⟨hq, Fin.ext heq⟩
                  have := hq_lt_last_of_not_hqA hnq; omega
                · omega
              have hcond : (p.val ≤ i.val ∧ i.val < q.val) ∨ (¬ hqA ∧ i.val = q.val) := by
                rcases eq_or_lt_of_le hiq_v with heq | hlt
                · exact Or.inr ⟨fun hq ↦ hiq ⟨hq, Fin.ext heq⟩, heq⟩
                · exact Or.inl ⟨hpi_v, hlt⟩
              refine ⟨faceImg ⟨i.val, hilt⟩, ⟨Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))),
                (hfaceImg_dir_yv ⟨i.val, hilt⟩ i).mpr ⟨rfl, hcond⟩⟩, fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
              simp only [faces', Finset.mem_union] at hF'm
              rcases hF'm with ((hoth | hzF) | htP) | htQ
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
              · dsimp only [triQ] at htQ; split_ifs at htQ with hq
                · rw [Finset.mem_singleton.mp htQ, hasDirEdge_triangle_iff] at hF'd
                  rcases hF'd with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact (hxy.ne h1.symm).elim
                  · exact (hiq ⟨hq, fan.w_inj (contractLift_injective (Or.inl rfl) h2)⟩).elim
                  · exact ((hv_ne_xy q).2 h1.symm).elim
                · exact (Finset.notMem_empty _ htQ).elim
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
              exact hnb ((liftFace_x_hasDirEdge hxy.ne D.outer _ _).mpr ⟨hxy.ne, (hv_ne_xy _).2,
                by dsimp only [liftX]; rw [contractProj_contractLift (Or.inl rfl)]
                   exact (houter_z_succ _).mpr rfl⟩)
            exact huniq_vx i hipos hab.symm
          · by_cases hby : v' = y
            · subst v'
              have hπa : π u' ≠ z := fun h ↦ (contractProj_eq_z_iff'.mp h).elim hax hay
              have hla : contractLift x y x (π u') = u' := contractLift_proj_of_ne hax hay
              have hadj_a : (G.contractEdge s(x, y)).Adj z (π u') := by
                rw [contractLift_adj_z_iff hπa, hla]; exact Or.inr hab.symm
              obtain ⟨i, hi⟩ := (fan.adj_z_iff (π u')).mp hadj_a
              have hai : u' = liftX (fan.w i) := by dsimp only [liftX]; rw [hi, hla]
              subst u'
              have hib := (hy_iff i).mp hab.symm
              have hpi_v := Fin.le_def.mp hib.1; have hiq_v := Fin.le_def.mp hib.2
              by_cases hip : hpA ∧ i = p
              · rcases hip with ⟨hp, hip_eq⟩; subst i
                refine ⟨[y, x, liftX (fan.w p)],
                  ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [triP, hp])),
                   (hasDirEdge_triangle_iff ..).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩,
                  fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
                simp only [faces', Finset.mem_union] at hF'm
                rcases hF'm with ((hoth | hzF) | htP) | htQ
                · exact (hno_other_incident (Or.inr (Or.inr (Or.inr rfl))) F' hoth hF'd).elim
                · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
                  rcases (hfaceImg_dir_vy j p).mp hF'd with ⟨h1, ⟨h2, _⟩ | ⟨hnp, _⟩⟩
                  · omega
                  · exact (hnp hp).elim
                · simp only [triP, hp, ite_true, Finset.mem_singleton] at htP; exact htP
                · dsimp only [triQ] at htQ; split_ifs at htQ with hq
                  · rw [Finset.mem_singleton.mp htQ, hasDirEdge_triangle_iff] at hF'd
                    rcases hF'd with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact ((hv_ne_xy p).1 h1).elim
                    · exact ((hv_ne_xy p).2 h1).elim
                    · exact (hxy.ne.symm h2).elim
                  · exact (Finset.notMem_empty _ htQ).elim
              · have hipos : 0 < i.val := by
                  rcases eq_or_lt_of_le hpi_v with heq | hlt
                  · have hnp : ¬ hpA := fun hp ↦ hip ⟨hp, Fin.ext heq.symm⟩
                    have := hp_pos_of_not_hpA hnp; omega
                  · omega
                have hcond : (p.val ≤ i.val - 1 ∧ i.val - 1 < q.val) ∨
                    (¬ hpA ∧ i.val - 1 + 1 = p.val) := by
                  rcases eq_or_lt_of_le hpi_v with heq | hlt
                  · exact Or.inr ⟨fun hp ↦ hip ⟨hp, Fin.ext heq.symm⟩, by omega⟩
                  · exact Or.inl ⟨by omega, by omega⟩
                have hi_lt := i.isLt
                refine ⟨faceImg ⟨i.val - 1, by omega⟩, ⟨Finset.mem_union_left _
                  (Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_image_of_mem _ (Finset.mem_univ _)))),
                  (hfaceImg_dir_vy ⟨i.val - 1, by omega⟩ i).mpr
                    ⟨show i.val - 1 + 1 = i.val by omega, hcond⟩⟩,
                  fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
                simp only [faces', Finset.mem_union] at hF'm
                rcases hF'm with ((hoth | hzF) | htP) | htQ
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
                · dsimp only [triQ] at htQ; split_ifs at htQ with hq
                  · rw [Finset.mem_singleton.mp htQ, hasDirEdge_triangle_iff] at hF'd
                    rcases hF'd with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact ((hv_ne_xy i).1 h1).elim
                    · exact ((hv_ne_xy i).2 h1).elim
                    · exact (hxy.ne.symm h2).elim
                  · exact (Finset.notMem_empty _ htQ).elim
            · have hπab : (G.contractEdge s(x, y)).Adj (π u') (π v') := by
                refine ⟨fun heq ↦ ?_, u', v', hab, rfl, rfl⟩
                rcases contractProj_eq_iff.mp heq with rfl | hs
                · exact hab.ne rfl
                · rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact hax rfl
                  · exact hay rfl
              have hno1' : ¬ hasDirEdge D.outer (π u') (π v') := fun h ↦
                hna ((liftFace_x_hasDirEdge hxy.ne D.outer u' v').mpr ⟨hay, hby, h⟩)
              have hno2' : ¬ hasDirEdge D.outer (π v') (π u') := fun h ↦
                hnb ((liftFace_x_hasDirEdge hxy.ne D.outer v' u').mpr ⟨hby, hay, h⟩)
              exact huniq_from_D hax hay hbx hby (D.inc_inner (π u') (π v') hπab hno1' hno2').1
    exact ⟨hinner_dir a b hab hno1 hno2, hinner_dir b a hab.symm hno2 hno1⟩

end OuterInnerUncontraction

end SimpleGraph
