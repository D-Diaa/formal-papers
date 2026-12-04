module

public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenSplitAngle

/-!
# Thomassen Uncontraction for Interior Vertices

Proves the interior case (`contractProj s(x, y) x ∉ D.outer`) of Thomassen's convex-drawing
uncontraction theorem: given a finite `3`-vertex-connected Kuratowski-planar graph `G`, an edge
`x ~ y` whose contraction `G / s(x, y)` is `3`-vertex-connected, and a `ConvexDrawing` `D` of
`G / s(x, y)` in which the contracted vertex `z = contractProj s(x, y) x` is not on `D.outer`,
constructs a `ConvexDrawing G`.

## Main declarations

* `SimpleGraph.convexDrawing_uncontract_interior`: uncontraction of an interior vertex in a
  `ConvexDrawing`.
-/

@[expose] public section

namespace SimpleGraph

open Complex Function Set

section InteriorUncontraction

variable {V : Type*}

private lemma next_prev_fin {d : ℕ} (hd : 0 < d) (i : Fin d) :
    (((i.val + d - 1) % d + 1) % d) = i.val := by
  have hi_lt := i.isLt
  by_cases hi : i.val = 0
  · have h1 : (0 + d - 1) % d = d - 1 := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [hi, h1, show d - 1 + 1 = d by omega, Nat.mod_self]
  · have h1 : (i.val + d - 1) % d = i.val - 1 := by
      rw [show i.val + d - 1 = d + (i.val - 1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    rw [h1, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi_lt]

private lemma prev_next_fin {d : ℕ} (hd : 0 < d) (i : Fin d) :
    (((i.val + 1) % d + d - 1) % d) = i.val := by
  have hi_lt := i.isLt
  by_cases hi : i.val + 1 = d
  · have h1 : (i.val + 1) % d = 0 := by rw [hi, Nat.mod_self]
    rw [h1, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · have h1 : (i.val + 1) % d = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, show i.val + 1 + d - 1 = d + i.val by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt hi_lt]

/-- Canonical interior uncontraction: `z ∉ D.outer` and `y` has the contiguous neighbor arc
`[p, q]` (`p < q`) on `fan`. -/
private lemma convexDrawing_uncontract_interior_canon [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (h3 : G.IsVertexConnected 3) {x y : V} (hxy : G.Adj x y)
    (D : ConvexDrawing (G.contractEdge s(x, y)))
    (hz_not : contractProj s(x, y) x ∉ D.outer)
    (fan : InteriorVertexFan D (contractProj s(x, y) x))
    {p q : Fin fan.d} (hpq : p < q)
    (hy_iff : ∀ i : Fin fan.d, G.Adj y (contractLift x y x (fan.w i)) ↔ p ≤ i ∧ i ≤ q)
    (hx_not_in : ∀ i : Fin fan.d, p < i → i < q → ¬ G.Adj x (contractLift x y x (fan.w i))) :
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
  let next : Fin d → Fin d := fun i ↦ ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩
  let prev : Fin d → Fin d := fun i ↦ ⟨(i.val + d - 1) % d, Nat.mod_lt _ (by omega)⟩
  have hnext_prev : ∀ i : Fin d, next (prev i) = i := fun i ↦ Fin.ext (next_prev_fin (by omega) i)
  have hprev_next : ∀ i : Fin d, prev (next i) = i := fun i ↦ Fin.ext (prev_next_fin (by omega) i)
  let pPrev : Fin d := prev p
  let qNext : Fin d := next q
  let hpA : Prop := G.Adj x (liftX (fan.w p))
  let hqA : Prop := G.Adj x (liftX (fan.w q))
  have hw_ne_z : ∀ i : Fin d, fan.w i ≠ z := fun i h ↦
    ((fan.adj_z_iff (fan.w i)).mpr ⟨i, rfl⟩).ne h.symm
  have hv_ne_xy : ∀ i : Fin d, liftX (fan.w i) ≠ x ∧ liftX (fan.w i) ≠ y :=
    fun i ↦ contractLift_ne_xy_of_ne_z (hw_ne_z i)
  have hcover : ∀ i : Fin d, G.Adj x (liftX (fan.w i)) ∨ G.Adj y (liftX (fan.w i)) := fun i ↦
    (contractLift_adj_z_iff (hw_ne_z i)).mp ((fan.adj_z_iff (fan.w i)).mpr ⟨i, rfl⟩)
  have hx_iff : ∀ i : Fin d, G.Adj x (liftX (fan.w i)) ↔
      (i < p ∨ q < i ∨ (hpA ∧ i = p) ∨ (hqA ∧ i = q)) := fun i ↦ by
    constructor
    · intro hxi
      rcases lt_trichotomy i p with hlt | rfl | hgt
      · exact Or.inl hlt
      · exact Or.inr (Or.inr (Or.inl ⟨hxi, rfl⟩))
      · rcases lt_trichotomy i q with hltq | rfl | hgtq
        · exact (hx_not_in i hgt hltq hxi).elim
        · exact Or.inr (Or.inr (Or.inr ⟨hxi, rfl⟩))
        · exact Or.inr (Or.inl hgtq)
    · rintro (hlt | hgt | ⟨h, rfl⟩ | ⟨h, rfl⟩)
      · exact (hcover i).resolve_right (fun hy ↦ not_le_of_gt hlt ((hy_iff i).mp hy).1)
      · exact (hcover i).resolve_right (fun hy ↦ not_le_of_gt hgt ((hy_iff i).mp hy).2)
      · exact h
      · exact h
  have hA_ge2 : ∃ i₁ i₂ : Fin d, i₁ ≠ i₂ ∧
      (i₁ < p ∨ q < i₁ ∨ (hpA ∧ i₁ = p) ∨ (hqA ∧ i₁ = q)) ∧
      (i₂ < p ∨ q < i₂ ∨ (hpA ∧ i₂ = p) ∨ (hqA ∧ i₂ = q)) := by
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
        ∃ i : Fin d, liftX (fan.w i) = u ∧ G.Adj x (liftX (fan.w i)) := by
      intro u ⟨hxu, huy⟩
      have hux : u ≠ x := hxu.ne.symm
      have hπu : π u ≠ z := fun h ↦ (contractProj_eq_z_iff'.mp h).elim hux huy
      have hlu : contractLift x y x (π u) = u := contractLift_proj_of_ne hux huy
      have hadj : (G.contractEdge s(x, y)).Adj z (π u) := by
        rw [contractLift_adj_z_iff hπu, hlu]; exact Or.inl hxu
      obtain ⟨i, hi⟩ := (fan.adj_z_iff _).mp hadj
      exact ⟨i, by dsimp only [liftX]; rw [hi, hlu], by dsimp only [liftX]; rw [hi, hlu]; exact hxu⟩
    obtain ⟨i₁, hi1u, hi1x⟩ := to_idx u₁ hu₁
    obtain ⟨i₂, hi2u, hi2x⟩ := to_idx u₂ hu₂
    refine ⟨i₁, i₂, fun h ↦ hu12 (by rw [← hi1u, ← hi2u, h]),
      (hx_iff i₁).mp hi1x, (hx_iff i₂).mp hi2x⟩
  -- Step 1: obtain valid split direction u
  let r : Fin d → ℂ := fun i ↦ D.ν (fan.w i) - D.ν z
  have hr0 : ∀ i : Fin d, r i ≠ 0 := fun i ↦
    sub_ne_zero.mpr (D.planar.injective_vertex.ne (hw_ne_z i))
  have hstep : ∀ i : Fin d, 0 < cross2D (r i) (r (next i)) := fun i ↦ by
    have hconv : IsStrictConvexPoly D.ν
        (z :: fan.w i :: (fan.mid i ++ [fan.w (next i)])) := by
      rw [← fan.face_rot i]
      exact (isStrictConvexPoly_rotate_iff (fan.rot i)).mpr (D.faces_convex _ (fan.face_mem i))
    set L := z :: fan.w i :: (fan.mid i ++ [fan.w (next i)]) with hLdef
    have hlen : L.length = (fan.mid i).length + 3 := by simp [hLdef]
    let i0 : Fin L.length := ⟨0, by omega⟩
    let ilast : Fin L.length := ⟨(fan.mid i).length + 2, by omega⟩
    have hpos := hconv.2.2 i0 ilast
      (fun h ↦ by have := congrArg Fin.val h; dsimp only [i0, ilast] at this; omega)
      (by dsimp only [i0, ilast]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have hL0 : L[i0.val] = z := rfl
    have hL1 : L[(i0.val + 1) % L.length]'(Nat.mod_lt _ (by omega)) = fan.w i := by
      have hmod : (i0.val + 1) % L.length = 1 := by
        dsimp only [i0]; rw [Nat.mod_eq_of_lt (by omega)]
      simp only [hmod]; rfl
    have hLl : L[ilast.val] = fan.w (next i) := by
      simp [hLdef, ilast, List.getElem_append_right]
    rwa [hL0, hL1, hLl] at hpos
  obtain ⟨u, hu0, hcr_u_ne, hcr_p, hcr_pPrev, hcr_q, hcr_qNext, hno_cross_idx⟩ :=
    exists_split_dir_interior hd hr0 fan.θ_strictMono hstep hpq hpA hqA hA_ge2
  -- Verify conditions of eventually_isPlanarDrawing_split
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
    rw [← hi, ← hj]
    exact hno_cross_idx i j hij hji_bounds.1 hji_bounds.2 ((hx_iff i).mp hxi)
  -- Step 2: Build the new face list and outer cycle
  let outer' : List V := D.outer.map liftX
  have houter'_cyc : G.IsCycleList outer' := liftFace_notMem_isCycleList D.outer_cycle hz_not
  have hpPrev_not_B : ¬ hpA → ¬ (p ≤ pPrev ∧ pPrev < q) := by
    intro hnp ⟨h1, h2⟩
    by_cases hp0 : p.val = 0
    · have hpv : pPrev.val = d - 1 := by
        dsimp only [pPrev, prev]; rw [hp0, zero_add, Nat.mod_eq_of_lt (by omega)]
      have := Fin.lt_def.mp h2; omega
    · have hpv : pPrev.val = p.val - 1 := by
        dsimp only [pPrev, prev]
        rw [show p.val + d - 1 = d + (p.val - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
      have := Fin.le_def.mp h1; omega
  have hpPrev_ne_q : ¬ hpA → pPrev ≠ q := by
    intro hnp heq
    have hqp : next q = p := by rw [← heq]; exact hnext_prev p
    have hp0 : p.val = 0 ∧ q.val = d - 1 := by
      have hv := congrArg Fin.val hqp; dsimp only [next] at hv
      by_cases hqd : q.val + 1 = d
      · rw [hqd, Nat.mod_self] at hv; exact ⟨hv.symm, by omega⟩
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    rcases hA_ge2 with ⟨i₁, i₂, hne, h1, h2⟩
    have hsub : ∀ i : Fin d, (i < p ∨ q < i ∨ (hpA ∧ i = p) ∨ (hqA ∧ i = q)) → i = q := by
      intro i hi
      rcases hi with h | h | ⟨h, _⟩ | ⟨_, h⟩
      · exfalso; have := Fin.lt_def.mp h; omega
      · exfalso; have := Fin.lt_def.mp h; have := i.isLt; omega
      · exact (hnp h).elim
      · exact h
    exact hne ((hsub i₁ h1).trans (hsub i₂ h2).symm)
  have hqNext_ne_p : ¬ hqA → qNext ≠ p := by
    intro hnq heq
    have hp0 : p.val = 0 ∧ q.val = d - 1 := by
      have hv := congrArg Fin.val heq; dsimp only [qNext, next] at hv
      by_cases hqd : q.val + 1 = d
      · rw [hqd, Nat.mod_self] at hv; exact ⟨hv.symm, by omega⟩
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    rcases hA_ge2 with ⟨i₁, i₂, hne, h1, h2⟩
    have hsub : ∀ i : Fin d, (i < p ∨ q < i ∨ (hpA ∧ i = p) ∨ (hqA ∧ i = q)) → i = p := by
      intro i hi
      rcases hi with h | h | ⟨_, h⟩ | ⟨h, _⟩
      · exfalso; have := Fin.lt_def.mp h; omega
      · exfalso; have := Fin.lt_def.mp h; have := i.isLt; omega
      · exact h
      · exact (hnq h).elim
    exact hne ((hsub i₁ h1).trans (hsub i₂ h2).symm)
  let faceImg : Fin d → List V := fun i ↦
    if p ≤ i ∧ i < q then (fan.face i).map liftY
    else if ¬ hpA ∧ i = pPrev then y :: x :: (fan.w pPrev :: (fan.mid pPrev ++ [fan.w p])).map liftX
    else if ¬ hqA ∧ i = q then x :: y :: (fan.w q :: (fan.mid q ++ [fan.w qNext])).map liftX
    else (fan.face i).map liftX
  let otherFaces : Finset (List V) := (D.faces.filter (fun F ↦ z ∉ F)).image (List.map liftX)
  let zFaces : Finset (List V) := Finset.univ.image faceImg
  let triP : Finset (List V) := if hpA then {[y, x, liftX (fan.w p)]} else ∅
  let triQ : Finset (List V) := if hqA then {[x, y, liftX (fan.w q)]} else ∅
  let faces' : Finset (List V) := otherFaces ∪ zFaces ∪ triP ∪ triQ
  have hrot_pPrev : (fan.face pPrev).rotate (fan.rot pPrev) =
      z :: fan.w pPrev :: (fan.mid pPrev ++ [fan.w p]) := by
    have h1 := fan.face_rot pPrev
    have h2 : (⟨(pPrev.val + 1) % fan.d, Nat.mod_lt _ (by omega)⟩ : Fin fan.d) = p :=
      hnext_prev p
    rw [h2] at h1; exact h1
  -- Step 3: Cycle validity of every face in faces'
  have hfaceImg_cyc : ∀ i : Fin d, G.IsCycleList (faceImg i) := by
    intro i
    have hi_lt := i.isLt
    dsimp only [faceImg]
    split_ifs with h1 h2 h3
    · refine liftFace_mem_isCycleList (Or.inr rfl) (D.faces_cycle _ (fan.face_mem i))
        (fan.face_rot i) ?_ ?_
      · rw [contractLift_eq_of_ne_z (a := y) (b := x) (hw_ne_z i)]
        exact (hy_iff i).mpr ⟨h1.1, h1.2.le⟩
      · change G.Adj y (liftY (fan.w (next i)))
        dsimp only [liftY]
        rw [contractLift_eq_of_ne_z (a := y) (b := x) (hw_ne_z (next i))]
        have hiq_v := Fin.lt_def.mp h1.2
        have hpi_v := Fin.le_def.mp h1.1
        have hni_val : (next i).val = i.val + 1 := by
          dsimp only [next]; rw [Nat.mod_eq_of_lt (by omega)]
        exact (hy_iff (next i)).mpr ⟨Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega)⟩
    · rcases h2 with ⟨hnp, hip⟩; subst i
      have hxpPrev : G.Adj x (liftX (fan.w pPrev)) := by
        refine (hcover pPrev).resolve_right fun hy ↦ ?_
        have hb := (hy_iff pPrev).mp hy
        rcases eq_or_lt_of_le hb.2 with heq | hlt
        · exact hpPrev_ne_q hnp heq
        · exact hpPrev_not_B hnp ⟨hb.1, hlt⟩
      exact splitFace_yx_isCycleList hxy (D.faces_cycle _ (fan.face_mem pPrev)) hrot_pPrev
        hxpPrev ((hy_iff p).mpr ⟨le_rfl, hpq.le⟩)
    · rcases h3 with ⟨hnq, hiq⟩; subst i
      have hxqNext : G.Adj x (liftX (fan.w qNext)) := by
        refine (hcover qNext).resolve_right fun hy ↦ ?_
        have hb := (hy_iff qNext).mp hy
        by_cases hqd : q.val + 1 = d
        · have hqv : qNext.val = 0 := by dsimp only [qNext, next]; rw [hqd, Nat.mod_self]
          have hp0 : p.val = 0 := by have := Fin.le_def.mp hb.1; omega
          exact hqNext_ne_p hnq (Fin.ext (by omega))
        · have hqv : qNext.val = q.val + 1 := by
            dsimp only [qNext, next]; rw [Nat.mod_eq_of_lt (by omega)]
          have := Fin.le_def.mp hb.2; omega
      exact splitFace_xy_isCycleList hxy (D.faces_cycle _ (fan.face_mem q)) (fan.face_rot q)
        ((hy_iff q).mpr ⟨hpq.le, le_rfl⟩) hxqNext
    · refine liftFace_mem_isCycleList (Or.inl rfl) (D.faces_cycle _ (fan.face_mem i))
        (fan.face_rot i) ?_ ?_
      · by_cases hiq : i = q
        · subst hiq; by_contra hnq; exact h3 ⟨hnq, rfl⟩
        · refine (hcover i).resolve_right fun hy ↦ ?_
          have hb := (hy_iff i).mp hy
          exact h1 ⟨hb.1, lt_of_le_of_ne hb.2 hiq⟩
      · change G.Adj x (liftX (fan.w (next i)))
        by_cases hnip : next i = p
        · rw [hnip]; by_contra hnp
          exact h2 ⟨hnp, by rw [← hprev_next i, hnip]⟩
        · refine (hcover (next i)).resolve_right fun hy ↦ ?_
          have hb := (hy_iff (next i)).mp hy
          have hgt : p < next i := lt_of_le_of_ne hb.1 (Ne.symm hnip)
          have hgt_v := Fin.lt_def.mp hgt
          have hle_v := Fin.le_def.mp hb.2
          have hid : i.val + 1 ≠ d := by
            intro heq
            have hnv : (next i).val = 0 := by dsimp only [next]; rw [heq, Nat.mod_self]
            omega
          have hnv : (next i).val = i.val + 1 := by
            dsimp only [next]; rw [Nat.mod_eq_of_lt (by omega)]
          exact h1 ⟨Fin.le_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
  have hfaces'_cyc : ∀ F' ∈ faces', G.IsCycleList F' := by
    intro F' hF'
    simp only [faces', Finset.mem_union] at hF'
    rcases hF' with ((hoth | hzF) | htP) | htQ
    · rcases Finset.mem_image.mp hoth with ⟨F, hF, rfl⟩
      rcases Finset.mem_filter.mp hF with ⟨hFm, hzF⟩
      exact liftFace_notMem_isCycleList (D.faces_cycle F hFm) hzF
    · rcases Finset.mem_image.mp hzF with ⟨i, _, rfl⟩
      exact hfaceImg_cyc i
    · dsimp only [triP] at htP; split_ifs at htP with hp
      · rw [Finset.mem_singleton.mp htP]
        exact isCycleList_triangle hxy.symm hp ((hy_iff p).mpr ⟨le_rfl, hpq.le⟩).symm
      · exact (Finset.notMem_empty _ htP).elim
    · dsimp only [triQ] at htQ; split_ifs at htQ with hq
      · rw [Finset.mem_singleton.mp htQ]
        exact isCycleList_triangle hxy ((hy_iff q).mpr ⟨hpq.le, le_rfl⟩) hq.symm
      · exact (Finset.notMem_empty _ htQ).elim
  -- Step 4: Eventually planar + strictly convex faces + y ∈ polyOpen outer
  have hev_planar := eventually_isPlanarDrawing_split hxy D hu0 hcross_u_all hno_cross
  have hev_y_in_outer : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      D.ν z + ε • u ∈ polyOpen D.ν D.outer := by
    have hz_open : D.ν z ∈ polyOpen D.ν D.outer :=
      interior_vertex_mem_polyOpen_outer D hz_not
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_polyOpen D.ν D.outer).mem_nhds hz_open)
    have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    refine ⟨δ / ‖u‖, div_pos hδ hunorm, fun ε hε0 hε ↦ hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε0.le]
    exact (lt_div_iff₀ hunorm).mp hε
  have hev_faces_conv : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ F' ∈ faces', IsStrictConvexPoly (splitVertexPos D u ε) F' := by
    refine exists_pos_forall_finset faces'
      (fun F' ε ↦ IsStrictConvexPoly (splitVertexPos D u ε) F') fun F' hF' ↦ ?_
    simp only [faces', Finset.mem_union] at hF'
    rcases hF' with ((hoth | hzF) | htP) | htQ
    · rcases Finset.mem_image.mp hoth with ⟨F, hF, rfl⟩
      exact ⟨1, zero_lt_one, fun ε _ _ ↦
        liftFace_x_isStrictConvexPoly hxy.ne D u ε (D.faces_convex F (Finset.mem_filter.mp hF).1)⟩
    · rcases Finset.mem_image.mp hzF with ⟨i, _, rfl⟩
      dsimp only [faceImg]; split_ifs with h1 h2 h3
      · exact liftFace_y_eventually_isStrictConvexPoly D u (D.faces_convex _ (fan.face_mem i))
      · rcases h2 with ⟨hnp, hip⟩; subst i
        exact splitFace_yx_eventually_isStrictConvexPoly hxy.ne D
          (D.faces_convex _ (fan.face_mem pPrev)) hrot_pPrev (hcr_pPrev hnp) hcr_p
      · rcases h3 with ⟨hnq, hiq⟩; subst i
        exact splitFace_xy_eventually_isStrictConvexPoly hxy.ne D
          (D.faces_convex _ (fan.face_mem q)) (fan.face_rot q) hcr_q (hcr_qNext hnq)
      · exact ⟨1, zero_lt_one, fun ε _ _ ↦
          liftFace_x_isStrictConvexPoly hxy.ne D u ε (D.faces_convex _ (fan.face_mem i))⟩
    · dsimp only [triP] at htP; split_ifs at htP with hp
      · rw [Finset.mem_singleton.mp htP]
        exact ⟨1, zero_lt_one, fun ε h0 _ ↦
          tri_yx_isStrictConvexPoly hxy.ne D h0 (hw_ne_z p) hcr_p⟩
      · exact (Finset.notMem_empty _ htP).elim
    · dsimp only [triQ] at htQ; split_ifs at htQ with hq
      · rw [Finset.mem_singleton.mp htQ]
        exact ⟨1, zero_lt_one, fun ε h0 _ ↦
          tri_xy_isStrictConvexPoly hxy.ne D h0 (hw_ne_z q) hcr_q⟩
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
  -- Step 5: Directed-edge characterizations of faceImg, otherFaces, triP, triQ
  have hface_z_succ : ∀ j : Fin d, ∀ v, hasDirEdge (fan.face j) z v ↔ v = fan.w j := by
    intro j v
    rw [← hasDirEdge_rotate (fan.rot j), fan.face_rot j]
    have hnd : (z :: fan.w j :: (fan.mid j ++ [fan.w (next j)])).Nodup := by
      rw [← fan.face_rot j]; exact List.nodup_rotate.mpr (D.faces_cycle _ (fan.face_mem j)).2.1
    constructor
    · intro h; exact hasDirEdge_unique_succ hnd h (hasDirEdge_head_succ _ _ _ _)
    · rintro rfl; exact hasDirEdge_head_succ _ _ _ _
  have hface_z_pred : ∀ j : Fin d, ∀ v, hasDirEdge (fan.face j) v z ↔ v = fan.w (next j) := by
    intro j v
    rw [← hasDirEdge_rotate (fan.rot j), fan.face_rot j]
    have hnd : (z :: fan.w j :: (fan.mid j ++ [fan.w (next j)])).Nodup := by
      rw [← fan.face_rot j]; exact List.nodup_rotate.mpr (D.faces_cycle _ (fan.face_mem j)).2.1
    constructor
    · intro h; exact hasDirEdge_unique_pred hnd h (hasDirEdge_last_head _ _ _ _)
    · rintro rfl; exact hasDirEdge_last_head _ _ _ _
  have hfaceImg_dir_other : ∀ (j : Fin d) {a b : V}, a ≠ x → a ≠ y → b ≠ x → b ≠ y →
      (hasDirEdge (faceImg j) a b ↔ hasDirEdge (fan.face j) (π a) (π b)) := by
    intro j a b hax hay hbx hby
    dsimp only [faceImg]; split_ifs with h1 h2 h3
    · rw [liftFace_y_hasDirEdge hxy.ne]; simp [π, hax, hbx]
    · rcases h2 with ⟨_, hjp⟩; subst j
      rw [splitFace_yx_hasDirEdge (D.faces_cycle _ (fan.face_mem pPrev)).2.1 hrot_pPrev]
      simp [π, hax, hay, hbx, hby]
    · rcases h3 with ⟨_, hjq⟩; subst j
      rw [splitFace_xy_hasDirEdge (D.faces_cycle _ (fan.face_mem q)).2.1 (fan.face_rot q)]
      simp [π, hax, hay, hbx, hby]
    · rw [liftFace_x_hasDirEdge hxy.ne]; simp [π, hay, hby]
  have hfaceImg_dir_yx : ∀ j : Fin d, hasDirEdge (faceImg j) y x ↔ (¬ hpA ∧ j = pPrev) := by
    intro j; dsimp only [faceImg]; split_ifs with h1 h2 h3
    · rw [liftFace_y_hasDirEdge hxy.ne]
      simp only [ne_eq, not_true_eq_false, and_false, false_and, false_iff]
      rintro ⟨hnp, rfl⟩; exact hpPrev_not_B hnp h1
    · rcases h2 with ⟨hnp, hjp⟩; subst j
      rw [splitFace_yx_hasDirEdge (D.faces_cycle _ (fan.face_mem pPrev)).2.1 hrot_pPrev]
      simp [hnp]
    · rcases h3 with ⟨hnq, hjq⟩; subst j
      rw [splitFace_xy_hasDirEdge (D.faces_cycle _ (fan.face_mem q)).2.1 (fan.face_rot q)]
      refine ⟨fun h ↦ ?_, fun h ↦ (hpPrev_ne_q h.1 h.2.symm).elim⟩
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2, _⟩
      · exact (hxy.ne.symm h1).elim
      · exact ((hv_ne_xy q).1 h2.symm).elim
      · exact ((hv_ne_xy qNext).2 h1.symm).elim
      · exact (h2 rfl).elim
    · rw [liftFace_x_hasDirEdge hxy.ne]
      simp only [ne_eq, not_true_eq_false, false_and, false_iff]; exact h2
  have hfaceImg_dir_xy : ∀ j : Fin d, hasDirEdge (faceImg j) x y ↔ (¬ hqA ∧ j = q) := by
    intro j; dsimp only [faceImg]; split_ifs with h1 h2 h3
    · rw [liftFace_y_hasDirEdge hxy.ne]
      simp only [ne_eq, not_true_eq_false, false_and, false_iff]
      rintro ⟨_, hjq⟩; subst j; exact lt_irrefl q h1.2
    · rcases h2 with ⟨hnp, hjp⟩; subst j
      rw [splitFace_yx_hasDirEdge (D.faces_cycle _ (fan.face_mem pPrev)).2.1 hrot_pPrev]
      refine ⟨fun h ↦ ?_, fun h ↦ (hpPrev_ne_q hnp h.2).elim⟩
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hxy.ne h1).elim
      · exact ((hv_ne_xy pPrev).2 h2.symm).elim
      · exact ((hv_ne_xy p).1 h1.symm).elim
      · exact (h1 rfl).elim
    · rcases h3 with ⟨hnq, hjq⟩; subst j
      rw [splitFace_xy_hasDirEdge (D.faces_cycle _ (fan.face_mem q)).2.1 (fan.face_rot q)]
      simp [hnq]
    · rw [liftFace_x_hasDirEdge hxy.ne]
      simp only [ne_eq, not_true_eq_false, and_false, false_and, false_iff]; exact h3
  have hfaceImg_dir_xv : ∀ (j i : Fin d),
      hasDirEdge (faceImg j) x (liftX (fan.w i)) ↔
        j = i ∧ ¬ (p ≤ i ∧ i < q) ∧ ¬ (¬ hqA ∧ i = q) := by
    intro j i
    have hvi := hv_ne_xy i
    dsimp only [faceImg]; split_ifs with h1 h2 h3
    · rw [liftFace_y_hasDirEdge hxy.ne]
      simp only [ne_eq, not_true_eq_false, false_and, false_iff]
      rintro ⟨rfl, hn1, _⟩; exact hn1 h1
    · rcases h2 with ⟨hnp, hjp⟩; subst j
      rw [splitFace_yx_hasDirEdge (D.faces_cycle _ (fan.face_mem pPrev)).2.1 hrot_pPrev]
      refine ⟨fun h ↦ ?_, fun ⟨heq, _, _⟩ ↦ Or.inr (Or.inl ⟨rfl, by dsimp only [liftX]; rw [heq]⟩)⟩
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hxy.ne h1).elim
      · have hji : pPrev = i := fan.w_inj (contractLift_injective (Or.inl rfl) h2.symm)
        subst i; exact ⟨rfl, hpPrev_not_B hnp, fun h ↦ hpPrev_ne_q hnp h.2⟩
      · exact ((hv_ne_xy p).1 h1.symm).elim
      · exact (h1 rfl).elim
    · rcases h3 with ⟨hnq, hjq⟩; subst j
      rw [splitFace_xy_hasDirEdge (D.faces_cycle _ (fan.face_mem q)).2.1 (fan.face_rot q)]
      refine ⟨fun h ↦ ?_, fun ⟨heq, _, hn3⟩ ↦ (hn3 ⟨hnq, heq.symm⟩).elim⟩
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hvi.2 h2).elim
      · exact (hxy.ne h1).elim
      · exact ((hv_ne_xy qNext).1 h1.symm).elim
      · exact (h1 rfl).elim
    · rw [liftFace_x_hasDirEdge hxy.ne]
      simp only [hxy.ne, hvi.2, liftX, ne_eq, not_false_eq_true, true_and,
        contractProj_contractLift (Or.inl rfl)]
      change hasDirEdge (fan.face j) z (fan.w i) ↔ _
      rw [hface_z_succ j (fan.w i)]
      constructor
      · intro heq
        have hji : j = i := fan.w_inj heq.symm
        subst i; exact ⟨rfl, h1, h3⟩
      · rintro ⟨rfl, _, _⟩; rfl
  have hfaceImg_dir_vx : ∀ (j i : Fin d),
      hasDirEdge (faceImg j) (liftX (fan.w i)) x ↔
        j = prev i ∧ ¬ (p ≤ prev i ∧ prev i < q) ∧ ¬ (¬ hpA ∧ prev i = pPrev) := by
    intro j i
    have hvi := hv_ne_xy i
    dsimp only [faceImg]; split_ifs with h1 h2 h3
    · rw [liftFace_y_hasDirEdge hxy.ne]; simp only [ne_eq, not_true_eq_false, and_false,
        false_and, false_iff]
      rintro ⟨rfl, hn1, _⟩; exact hn1 h1
    · rcases h2 with ⟨hnp, hjp⟩; subst j
      rw [splitFace_yx_hasDirEdge (D.faces_cycle _ (fan.face_mem pPrev)).2.1 hrot_pPrev]
      refine ⟨fun h ↦ ?_, fun ⟨heq, _, hn2⟩ ↦ (hn2 ⟨hnp, heq.symm⟩).elim⟩
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, _, h3, _⟩
      · exact (hvi.2 h1).elim
      · exact (hvi.1 h1).elim
      · exact (hxy.ne h2).elim
      · exact (h3 rfl).elim
    · rcases h3 with ⟨hnq, hjq⟩; subst j
      rw [splitFace_xy_hasDirEdge (D.faces_cycle _ (fan.face_mem q)).2.1 (fan.face_rot q)]
      refine ⟨fun h ↦ ?_, fun ⟨heq, _, _⟩ ↦
        Or.inr (Or.inr (Or.inl ⟨by
          have : i = qNext := by rw [← hnext_prev i, ← heq]
          dsimp only [liftX]; rw [this], rfl⟩))⟩
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, h3, _⟩
      · exact (hvi.1 h1).elim
      · exact (hvi.2 h1).elim
      · have hi : i = qNext := fan.w_inj (contractLift_injective (Or.inl rfl) h1)
        subst i; rw [hprev_next q]
        exact ⟨rfl, fun h ↦ lt_irrefl q h.2, fun h ↦ hpPrev_ne_q h.1 h.2.symm⟩
      · exact (h3 rfl).elim
    · rw [liftFace_x_hasDirEdge hxy.ne]
      simp only [hvi.2, hxy.ne, liftX, ne_eq, not_false_eq_true, true_and,
        contractProj_contractLift (Or.inl rfl)]
      change hasDirEdge (fan.face j) (fan.w i) z ↔ _
      rw [hface_z_pred j (fan.w i)]
      constructor
      · intro heq
        have hji : j = prev i := by rw [← hprev_next j, fan.w_inj heq]
        subst j; exact ⟨rfl, h1, h2⟩
      · rintro ⟨rfl, _, _⟩; rw [hnext_prev i]
  have hfaceImg_dir_yv : ∀ (j i : Fin d),
      hasDirEdge (faceImg j) y (liftX (fan.w i)) ↔
        j = i ∧ ((p ≤ i ∧ i < q) ∨ (¬ hqA ∧ i = q)) := by
    intro j i
    have hvi := hv_ne_xy i
    dsimp only [faceImg]; split_ifs with h1 h2 h3
    · rw [liftFace_y_hasDirEdge hxy.ne]
      simp only [hxy.ne.symm, hvi.1, liftX, ne_eq, not_false_eq_true, true_and,
        contractProj_contractLift (Or.inl rfl), contractProj_eq_z_iff'.mpr (Or.inr rfl)]
      change hasDirEdge (fan.face j) z (fan.w i) ↔ _
      rw [hface_z_succ j (fan.w i)]
      constructor
      · intro heq; have hji : j = i := fan.w_inj heq.symm; subst i; exact ⟨rfl, Or.inl h1⟩
      · rintro ⟨rfl, _⟩; rfl
    · rcases h2 with ⟨hnp, hjp⟩; subst j
      rw [splitFace_yx_hasDirEdge (D.faces_cycle _ (fan.face_mem pPrev)).2.1 hrot_pPrev]
      refine ⟨fun h ↦ ?_, fun ⟨heq, hor⟩ ↦ by
        rcases hor with h1' | h3'
        · rw [← heq] at h1'; exact (hpPrev_not_B hnp h1').elim
        · exact (hpPrev_ne_q hnp (heq.trans h3'.2)).elim⟩
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2, _⟩
      · exact (hvi.1 h2).elim
      · exact (hxy.ne.symm h1).elim
      · exact ((hv_ne_xy p).2 h1.symm).elim
      · exact (h2 rfl).elim
    · rcases h3 with ⟨hnq, hjq⟩; subst j
      rw [splitFace_xy_hasDirEdge (D.faces_cycle _ (fan.face_mem q)).2.1 (fan.face_rot q)]
      refine ⟨fun h ↦ ?_, fun ⟨heq, _⟩ ↦ Or.inr (Or.inl ⟨rfl, by dsimp only [liftX]; rw [heq]⟩)⟩
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2, _⟩
      · exact (hxy.ne.symm h1).elim
      · have hji : q = i := fan.w_inj (contractLift_injective (Or.inl rfl) h2.symm)
        subst i; exact ⟨rfl, Or.inr ⟨hnq, rfl⟩⟩
      · exact ((hv_ne_xy qNext).2 h1.symm).elim
      · exact (h2 rfl).elim
    · rw [liftFace_x_hasDirEdge hxy.ne]
      simp only [ne_eq, not_true_eq_false, false_and, false_iff]
      rintro ⟨rfl, h1' | h3'⟩
      · exact h1 h1'
      · exact h3 h3'
  have hfaceImg_dir_vy : ∀ (j i : Fin d),
      hasDirEdge (faceImg j) (liftX (fan.w i)) y ↔
        j = prev i ∧ ((p ≤ prev i ∧ prev i < q) ∨ (¬ hpA ∧ prev i = pPrev)) := by
    intro j i
    have hvi := hv_ne_xy i
    dsimp only [faceImg]; split_ifs with h1 h2 h3
    · rw [liftFace_y_hasDirEdge hxy.ne]
      simp only [hvi.1, hxy.ne.symm, liftX, ne_eq, not_false_eq_true, true_and,
        contractProj_contractLift (Or.inl rfl), contractProj_eq_z_iff'.mpr (Or.inr rfl)]
      change hasDirEdge (fan.face j) (fan.w i) z ↔ _
      rw [hface_z_pred j (fan.w i)]
      constructor
      · intro heq
        have hji : j = prev i := by rw [← hprev_next j, fan.w_inj heq]
        subst j; exact ⟨rfl, Or.inl h1⟩
      · rintro ⟨rfl, _⟩; rw [hnext_prev i]
    · rcases h2 with ⟨hnp, hjp⟩; subst j
      rw [splitFace_yx_hasDirEdge (D.faces_cycle _ (fan.face_mem pPrev)).2.1 hrot_pPrev]
      refine ⟨fun h ↦ ?_, fun ⟨heq, _⟩ ↦
        Or.inr (Or.inr (Or.inl ⟨by
          have : i = p := by rw [← hnext_prev i, ← heq]; exact hnext_prev p
          dsimp only [liftX]; rw [this], rfl⟩))⟩
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, h4, _⟩
      · exact (hvi.2 h1).elim
      · exact (hvi.1 h1).elim
      · have hi : i = p := fan.w_inj (contractLift_injective (Or.inl rfl) h1)
        subst i; exact ⟨rfl, Or.inr ⟨hnp, rfl⟩⟩
      · exact (h4 rfl).elim
    · rcases h3 with ⟨hnq, hjq⟩; subst j
      rw [splitFace_xy_hasDirEdge (D.faces_cycle _ (fan.face_mem q)).2.1 (fan.face_rot q)]
      refine ⟨fun h ↦ ?_, fun ⟨heq, hor⟩ ↦ by
        rcases hor with h1' | h2'
        · rw [← heq] at h1'; exact (lt_irrefl q h1'.2).elim
        · exact (hpPrev_ne_q h2'.1 (heq.trans h2'.2).symm).elim⟩
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, _, _, h4, _⟩
      · exact (hvi.1 h1).elim
      · exact (hvi.2 h1).elim
      · exact (hxy.ne.symm h2).elim
      · exact (h4 rfl).elim
    · rw [liftFace_x_hasDirEdge hxy.ne]
      simp only [ne_eq, not_true_eq_false, and_false, false_and, false_iff]
      rintro ⟨rfl, h1' | h2'⟩
      · exact h1 h1'
      · exact h2 h2'
  have huniq_other : ∀ {a b : V}, a ≠ x → a ≠ y → b ≠ x → b ≠ y →
      ∀ F' ∈ faces', hasDirEdge F' a b →
        ∃ F ∈ D.faces, hasDirEdge F (π a) (π b) ∧
          ((z ∉ F ∧ F' = F.map liftX) ∨ (∃ j : Fin d, F = fan.face j ∧ F' = faceImg j)) := by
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
        ((z ∉ F ∧ F' = F.map liftX) ∨ (∃ j : Fin d, F = fan.face j ∧ F' = faceImg j)) := by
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
      · subst hvy; rw [splitVertexPos_y]
        exact polyOpen_subset_polyClosed D.ν D.outer (hyin ε hε0 hε_lt2)
      · rw [splitVertexPos_of_ne D u ε hvy]; exact D.verts_in_outer (π v)
    faces := faces'
    faces_cycle := hfaces'_cyc
    faces_convex := hfconv ε hε0 hε_lt3
    inc_outer := fun a b hab ↦ by
      rw [liftFace_notMem_hasDirEdge hz_not] at hab
      rcases hab with ⟨hax, hay, hbx, hby, hout⟩
      obtain ⟨h1, h2⟩ := D.inc_outer (π a) (π b) hout
      refine ⟨huniq_from_D hax hay hbx hby h1, fun F' hF' hrev ↦ ?_⟩
      obtain ⟨F, hFm, hFd, _⟩ := huniq_other hbx hby hax hay F' hF' hrev
      exact h2 F hFm hFd
    inc_inner := fun a b hab hno1 hno2 ↦ ?_
  }⟩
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
        · refine ⟨faceImg q, ⟨Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)))),
            (hfaceImg_dir_xy q).mpr ⟨hq, rfl⟩⟩, fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
          simp only [faces', Finset.mem_union] at hF'm
          rcases hF'm with ((hoth | hzF) | htP) | htQ
          · exact (hno_other_incident (Or.inl rfl) F' hoth hF'd).elim
          · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
            rw [((hfaceImg_dir_xy j).mp hF'd).2]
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
            exact (((hfaceImg_dir_xv j p).mp hF'd).2.1 ⟨le_rfl, hpq⟩).elim
          · simp only [triP, hp, ite_true, Finset.mem_singleton] at htP; exact htP
          · dsimp only [triQ] at htQ; split_ifs at htQ with hq
            · rw [Finset.mem_singleton.mp htQ, hasDirEdge_triangle_iff] at hF'd
              rcases hF'd with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
              · exact ((hv_ne_xy p).2 h2).elim
              · exact (hxy.ne h1).elim
              · exact ((hv_ne_xy q).1 h1.symm).elim
            · exact (Finset.notMem_empty _ htQ).elim
        · have hnotB : ¬ (p ≤ i ∧ i < q) := fun ⟨h1, h2⟩ ↦ by
            rcases eq_or_lt_of_le h1 with rfl | hlt
            · exact hip ⟨hab, rfl⟩
            · exact hx_not_in i hlt h2 hab
          have hnotQ : ¬ (¬ hqA ∧ i = q) := fun ⟨hnq, heq⟩ ↦
            hnq (show G.Adj x (liftX (fan.w q)) by rw [← heq]; exact hab)
          refine ⟨faceImg i, ⟨Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))),
            (hfaceImg_dir_xv i i).mpr ⟨rfl, hnotB, hnotQ⟩⟩, fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
          simp only [faces', Finset.mem_union] at hF'm
          rcases hF'm with ((hoth | hzF) | htP) | htQ
          · exact (hno_other_incident (Or.inl rfl) F' hoth hF'd).elim
          · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
            rw [((hfaceImg_dir_xv j i).mp hF'd).1]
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
          · refine ⟨faceImg pPrev, ⟨Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ pPrev)))),
              (hfaceImg_dir_yx pPrev).mpr ⟨hp, rfl⟩⟩, fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
            simp only [faces', Finset.mem_union] at hF'm
            rcases hF'm with ((hoth | hzF) | htP) | htQ
            · exact (hno_other_incident (Or.inr (Or.inl rfl)) F' hoth hF'd).elim
            · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
              rw [((hfaceImg_dir_yx j).mp hF'd).2]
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
              · exact (lt_irrefl q hlt).elim
              · exact (hnq hq).elim
            · dsimp only [triP] at htP; split_ifs at htP with hp
              · rw [Finset.mem_singleton.mp htP, hasDirEdge_triangle_iff] at hF'd
                rcases hF'd with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
                · exact ((hv_ne_xy q).1 h2).elim
                · exact (hxy.ne h1.symm).elim
                · exact ((hv_ne_xy p).2 h1.symm).elim
              · exact (Finset.notMem_empty _ htP).elim
            · simp only [triQ, hq, ite_true, Finset.mem_singleton] at htQ; exact htQ
          · have hcond : (p ≤ i ∧ i < q) ∨ (¬ hqA ∧ i = q) := by
              rcases eq_or_lt_of_le hib.2 with rfl | hlt
              · exact Or.inr ⟨fun hq ↦ hiq ⟨hq, rfl⟩, rfl⟩
              · exact Or.inl ⟨hib.1, hlt⟩
            refine ⟨faceImg i, ⟨Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))),
              (hfaceImg_dir_yv i i).mpr ⟨rfl, hcond⟩⟩, fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
            simp only [faces', Finset.mem_union] at hF'm
            rcases hF'm with ((hoth | hzF) | htP) | htQ
            · exact (hno_other_incident (Or.inr (Or.inl rfl)) F' hoth hF'd).elim
            · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
              rw [((hfaceImg_dir_yv j i).mp hF'd).1]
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
          by_cases hiq : hqA ∧ i = q
          · rcases hiq with ⟨hq, hiq_eq⟩; subst i
            refine ⟨[x, y, liftX (fan.w q)], ⟨Finset.mem_union_right _ (by simp [triQ, hq]),
              (hasDirEdge_triangle_iff ..).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩,
              fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
            simp only [faces', Finset.mem_union] at hF'm
            rcases hF'm with ((hoth | hzF) | htP) | htQ
            · exact (hno_other_incident (Or.inr (Or.inr (Or.inl rfl))) F' hoth hF'd).elim
            · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
              have hpq_prev : p ≤ prev q ∧ prev q < q := by
                have hqv : (prev q).val = q.val - 1 := by
                  dsimp only [prev]
                  rw [show q.val + d - 1 = d + (q.val - 1) by omega, Nat.add_mod_left,
                    Nat.mod_eq_of_lt (by omega)]
                exact ⟨Fin.le_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
              exact (((hfaceImg_dir_vx j q).mp hF'd).2.1 hpq_prev).elim
            · dsimp only [triP] at htP; split_ifs at htP with hp
              · rw [Finset.mem_singleton.mp htP, hasDirEdge_triangle_iff] at hF'd
                rcases hF'd with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
                · exact ((hv_ne_xy q).2 h1).elim
                · exact ((hv_ne_xy q).1 h1).elim
                · exact (hxy.ne h2).elim
              · exact (Finset.notMem_empty _ htP).elim
            · simp only [triQ, hq, ite_true, Finset.mem_singleton] at htQ; exact htQ
          · have hnotB : ¬ (p ≤ prev i ∧ prev i < q) := by
              intro ⟨h1, h2⟩
              have hlt := Fin.lt_def.mp h2
              have hle := Fin.le_def.mp h1
              have hi_val : i.val = (prev i).val + 1 := by
                have hnp := next_prev_fin (by omega) i
                change ((prev i).val + 1) % d = i.val at hnp
                rw [Nat.mod_eq_of_lt (by omega)] at hnp; exact hnp.symm
              have hp_lt_i : p < i := Fin.lt_def.mpr (by omega)
              have hi_le_q : i ≤ q := Fin.le_def.mpr (by omega)
              rcases eq_or_lt_of_le hi_le_q with rfl | hlt'
              · exact hiq ⟨hab.symm, rfl⟩
              · exact hx_not_in i hp_lt_i hlt' hab.symm
            have hnotP : ¬ (¬ hpA ∧ prev i = pPrev) := by
              rintro ⟨hnp, heq⟩
              have hip : i = p := by rw [← hnext_prev i, heq]; exact hnext_prev p
              exact hnp (show G.Adj x (liftX (fan.w p)) by rw [← hip]; exact hab.symm)
            refine ⟨faceImg (prev i), ⟨Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (prev i))))),
              (hfaceImg_dir_vx (prev i) i).mpr ⟨rfl, hnotB, hnotP⟩⟩, fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
            simp only [faces', Finset.mem_union] at hF'm
            rcases hF'm with ((hoth | hzF) | htP) | htQ
            · exact (hno_other_incident (Or.inr (Or.inr (Or.inl rfl))) F' hoth hF'd).elim
            · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
              rw [((hfaceImg_dir_vx j i).mp hF'd).1]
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
                rcases ((hfaceImg_dir_vy j p).mp hF'd).2 with ⟨h1, h2⟩ | ⟨hnp, _⟩
                · by_cases hp0 : p.val = 0
                  · have hpv : (prev p).val = d - 1 := by
                      dsimp only [prev]; rw [hp0, zero_add, Nat.mod_eq_of_lt (by omega)]
                    have := Fin.lt_def.mp h2; omega
                  · have hpv : (prev p).val = p.val - 1 := by
                      dsimp only [prev]
                      rw [show p.val + d - 1 = d + (p.val - 1) by omega, Nat.add_mod_left,
                        Nat.mod_eq_of_lt (by omega)]
                    have := Fin.le_def.mp h1; omega
                · exact (hnp hp).elim
              · simp only [triP, hp, ite_true, Finset.mem_singleton] at htP; exact htP
              · dsimp only [triQ] at htQ; split_ifs at htQ with hq
                · rw [Finset.mem_singleton.mp htQ, hasDirEdge_triangle_iff] at hF'd
                  rcases hF'd with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact ((hv_ne_xy p).1 h1).elim
                  · exact ((hv_ne_xy p).2 h1).elim
                  · exact (hxy.ne.symm h2).elim
                · exact (Finset.notMem_empty _ htQ).elim
            · have hcond : (p ≤ prev i ∧ prev i < q) ∨ (¬ hpA ∧ prev i = pPrev) := by
                rcases eq_or_lt_of_le hib.1 with rfl | hlt
                · exact Or.inr ⟨fun hp ↦ hip ⟨hp, rfl⟩, rfl⟩
                · left
                  have hlt_v := Fin.lt_def.mp hlt
                  have hle_v := Fin.le_def.mp hib.2
                  have hi_lt := i.isLt
                  have hiv : (prev i).val = i.val - 1 := by
                    dsimp only [prev]
                    rw [show i.val + d - 1 = d + (i.val - 1) by omega, Nat.add_mod_left,
                      Nat.mod_eq_of_lt (by omega)]
                  exact ⟨Fin.le_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
              refine ⟨faceImg (prev i), ⟨Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (prev i))))),
                (hfaceImg_dir_vy (prev i) i).mpr ⟨rfl, hcond⟩⟩, fun F' ⟨hF'm, hF'd⟩ ↦ ?_⟩
              simp only [faces', Finset.mem_union] at hF'm
              rcases hF'm with ((hoth | hzF) | htP) | htQ
              · exact (hno_other_incident (Or.inr (Or.inr (Or.inr rfl))) F' hoth hF'd).elim
              · rcases Finset.mem_image.mp hzF with ⟨j, _, rfl⟩
                rw [((hfaceImg_dir_vy j i).mp hF'd).1]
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
              hna ((liftFace_notMem_hasDirEdge hz_not u' v').mpr ⟨hax, hay, hbx, hby, h⟩)
            have hno2' : ¬ hasDirEdge D.outer (π v') (π u') := fun h ↦
              hnb ((liftFace_notMem_hasDirEdge hz_not v' u').mpr ⟨hbx, hby, hax, hay, h⟩)
            exact huniq_from_D hax hay hbx hby (D.inc_inner (π u') (π v') hπab hno1' hno2').1
  exact ⟨hinner_dir a b hab hno1 hno2, hinner_dir b a hab.symm hno2 hno1⟩

/-- **Thomassen Interior Uncontraction**: if `G` is finite, `3`-vertex-connected, and
Kuratowski-planar, `x ~ y` is an edge whose contraction `G / s(x, y)` is `3`-vertex-connected,
and `D` is a convex drawing of `G / s(x, y)` with `contractProj s(x, y) x ∉ D.outer`, then `G`
admits a convex drawing. -/
theorem convexDrawing_uncontract_interior [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (hK : G.IsKuratowskiPlanar)
    {x y : V} (hxy : G.Adj x y) (h3c : (G.contractEdge s(x, y)).IsVertexConnected 3)
    (D : ConvexDrawing (G.contractEdge s(x, y)))
    (hz_not : contractProj s(x, y) x ∉ D.outer) :
    Nonempty (ConvexDrawing G) := by
  classical
  obtain ⟨fan⟩ := exists_interior_vertex_fan h3c D hz_not
  rcases exists_neighbor_arc_of_cycle_fan h3 hK hxy fan.w fan.adj_z_iff fan.cycle
      fan.cycle_isCycle fan.z_notMem_cycle fan.idx fan.idx_strictMono fan.cycle_get_idx with
    ⟨p, q, hpq, hx_iff, hy_not_in⟩ | ⟨p, q, hpq, hy_iff, hx_not_in⟩
  · let e := contractEdgeSwapIso (G := G) x y
    let D' : ConvexDrawing (G.contractEdge s(y, x)) := ConvexDrawing.ofIso e.symm D
    have he_inv : ∀ v, e (e.symm v) = v := e.apply_symm_apply
    have he_inv2 : ∀ v, e.symm (e v) = v := e.symm_apply_apply
    have hz_not' : contractProj s(y, x) y ∉ D'.outer := by
      intro hmem
      have hmem' : contractProj s(y, x) y ∈ D.outer.map e := hmem
      rcases List.mem_map.mp hmem' with ⟨q₀, hq₀, hq₀eq⟩
      have hq₀z : q₀ = contractProj s(x, y) x :=
        e.injective (hq₀eq.trans (contractEdgeSwapIso_z (G := G) x y).symm)
      exact hz_not (hq₀z ▸ hq₀)
    have hD'_ν : ∀ q₀, D'.ν (e q₀) = D.ν q₀ := fun q₀ ↦ by
      change D.ν (e.symm (e q₀)) = D.ν q₀; rw [he_inv2]
    have hD'_faces_iff : ∀ F, F ∈ D'.faces ↔ ∃ F₀ ∈ D.faces, F₀.map e = F :=
      fun _ ↦ @Finset.mem_image _ _
        (@instDecidableEqList _ (fun a b ↦ Classical.propDecidable (a = b))) _ _ _
    let fan' : InteriorVertexFan D' (contractProj s(y, x) y) :=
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
        θ_strictMono := by
          intro i j hij
          dsimp only
          rw [← contractEdgeSwapIso_z (G := G) x y, hD'_ν, hD'_ν, hD'_ν]
          exact fan.θ_strictMono hij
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
    have hw_ne_z : ∀ i : Fin fan.d, fan.w i ≠ contractProj s(x, y) x := fun i h ↦
      ((fan.adj_z_iff (fan.w i)).mpr ⟨i, rfl⟩).ne h.symm
    have hlift_eq : ∀ i : Fin fan.d,
        contractLift y x y (fan'.w i) = contractLift x y x (fan.w i) := fun i ↦
      contractLift_swap_of_ne_z (G := G) (hw_ne_z i)
    exact convexDrawing_uncontract_interior_canon h3 hxy.symm D' hz_not' fan' hpq
      (fun i ↦ by rw [hlift_eq i]; exact hx_iff i)
      (fun i h1 h2 ↦ by rw [hlift_eq i]; exact hy_not_in i h1 h2)
  · exact convexDrawing_uncontract_interior_canon h3 hxy D hz_not fan hpq hy_iff hx_not_in

end InteriorUncontraction

end SimpleGraph
