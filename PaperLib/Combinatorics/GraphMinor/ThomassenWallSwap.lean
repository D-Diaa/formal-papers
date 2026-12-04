module

public import PaperLib.Combinatorics.GraphMinor.ThomassenSingleJump

/-!
# Adjacent Wire Swaps on a Brick Wall

Proves `BrickWall.exists_wireSwap_of_brickWall`: in a locally finite, quasi-transitive,
quasi-4-connected, non-Wagner-planar graph, every `BrickWall G` realizes an adjacent wire swap
`W.HasWireSwap Used m k hk` avoiding any finite set `Used` disjoint from `W.allVerts`.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph

universe u

section WallSwapHelpers

variable {V : Type u} {G : SimpleGraph V}

private lemma finite_adj_set [G.LocallyFinite] {S : Set V} (hS : S.Finite) :
    {y : V | ∃ u ∈ S, G.Adj y u}.Finite := by
  have heq : {y : V | ∃ u ∈ S, G.Adj y u} = ⋃ u ∈ S, G.neighborSet u := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, SimpleGraph.mem_neighborSet, adj_comm,
      exists_prop]
  rw [heq]
  exact hS.biUnion fun u _ ↦ by
    rw [← SimpleGraph.coe_neighborFinset]
    exact (G.neighborFinset u).finite_toSet

private lemma exists_lt_map_eq_of_finite_tag {S : Set V} (hS : S.Finite)
    (f : ℕ → Fin 2 ⊕ {y // y ∈ S}) :
    ∃ n₁ n₂ : ℕ, n₁ < n₂ ∧ f n₁ = f n₂ := by
  classical
  let g : ℕ → Fin 2 ⊕ hS.toFinset := fun n ↦
    Sum.map id (fun y ↦ ⟨y.1, hS.mem_toFinset.mpr y.2⟩) (f n)
  obtain ⟨a, b, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite g
  have hfeq : f a = f b := by
    dsimp only [g] at heq
    cases ha : f a <;> cases hb : f b <;> rw [ha, hb] at heq
    · simp only [Sum.map_inl, id_eq, Sum.inl.injEq] at heq; exact congrArg Sum.inl heq
    · simp only [Sum.map_inl, Sum.map_inr, reduceCtorEq] at heq
    · simp only [Sum.map_inl, Sum.map_inr, reduceCtorEq] at heq
    · simp only [Sum.map_inr, Sum.inr.injEq, Subtype.mk.injEq] at heq
      exact congrArg Sum.inr (Subtype.ext heq)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨a, b, h, hfeq⟩
  · exact ⟨b, a, h, hfeq.symm⟩

private lemma extract_walk_to_adj_pref (W : BrickWall G) {Used' : Set V} {B : BoxSpec}
    {X_pref : ℕ} {a b : V} (ha : a ∈ BrickWall.boxInt W B) (hb : b ∈ BrickWall.boxExt W B)
    (hb_pref : b ∈ W.octPrefix X_pref) (J : G.Walk a b)
    (hJ_Used : ∀ z ∈ J.support, z ∉ Used')
    (hJ_oct : ∀ z ∈ J.support, z ∈ W.octVerts → z = a ∨ z = b) :
    ∃ y : V, (∃ u ∈ W.octPrefix X_pref, G.Adj y u) ∧
      ∃ J' : G.Walk a y,
        (∀ z ∈ J'.support, z ∉ Used') ∧
        (∀ z ∈ J'.support, z ∈ W.octVerts → z = a) := by
  classical
  have hab : a ≠ b := fun h ↦ hb.2 (Or.inl (h ▸ ha))
  have hpath := J.toPath.2.reverse
  have hsub : ∀ z ∈ J.toPath.1.reverse.support, z ∈ J.support := fun z hz ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact Walk.support_toPath_subset_support J hz
  generalize hq : J.toPath.1.reverse = q at hpath hsub
  cases q with
  | nil => exact (hab rfl).elim
  | @cons _ y _ hadj q' =>
    have hcons := (Walk.cons_isPath_iff hadj q').mp hpath
    refine ⟨y, ⟨b, hb_pref, hadj.symm⟩, q'.reverse, fun z hz ↦ ?_, fun z hz hoct ↦ ?_⟩
    · rw [Walk.support_reverse, List.mem_reverse] at hz
      exact hJ_Used z (hsub z (List.mem_cons_of_mem _ hz))
    · rw [Walk.support_reverse, List.mem_reverse] at hz
      rcases hJ_oct z (hsub z (List.mem_cons_of_mem _ hz)) hoct with rfl | rfl
      · rfl
      · exact (hcons.2 hz).elim

private lemma wireSwap_of_twoBoxBridge (W : BrickWall G)
    {Used : Set V} (hUsed : Disjoint Used W.allVerts)
    {m k : ℕ} (hk : k + 1 < m)
    {B₁ B₂ : BoxSpec}
    (hB1w : B₁.xL + 6 ≤ B₁.xR) (hB1h : B₁.yB + 6 ≤ B₁.yT)
    (hB2w : B₂.xL + 6 ≤ B₂.xR) (hB2h : B₂.yB + 6 ≤ B₂.yT)
    (hB_sep : B₁.xR + 6 ≤ B₂.xL)
    (hB1_yB : m + 6 ≤ B₁.yB) (hB2_yB : m + 6 ≤ B₂.yB)
    (hB1_diag : 2 * m + 10 ≤ B₁.xL - B₁.yT)
    (hB2_diag : 2 * m + 10 ≤ B₂.xL - B₂.yT)
    {a₁ a₂ y : V} (ha₁ : a₁ ∈ BrickWall.boxInt W B₁) (ha₂ : a₂ ∈ BrickWall.boxInt W B₂)
    (p₁ : G.Walk a₁ y) (p₂ : G.Walk a₂ y)
    (hp₁_U : ∀ z ∈ p₁.support, z ∉ Used ∪ W.openRayPrefixes m)
    (hp₁_oct : ∀ z ∈ p₁.support, z ∈ W.octVerts → z = a₁)
    (hp₂_U : ∀ z ∈ p₂.support, z ∉ Used ∪ W.openRayPrefixes m)
    (hp₂_oct : ∀ z ∈ p₂.support, z ∈ W.octVerts → z = a₂) :
    W.HasWireSwap Used m k hk := by
  have hB1o := B₁.hoct
  let X_J := max B₁.xR B₂.xR
  let J : G.Walk a₁ a₂ := p₁.append p₂.reverse
  refine W.wireSwap_of_twoBlockJump_diag hUsed hk (diagOff := 0) (X_J := X_J)
    (by dsimp [X_J]; omega) hB1w hB1h hB2w hB2h hB_sep hB1_yB hB2_yB (by omega) (by omega)
    ha₁ ha₂ J
    (fun z hz ↦ ?_) (fun z hz j s hs ↦ ?_) (fun hp w hw ↦ ?_)
  · simp only [J, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with h | h
    · exact hp₁_U z h
    · exact hp₂_U z h
  · simp only [J, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    by_cases hoct : z ∈ W.octVerts
    · rcases hz with h | h
      · rw [hp₁_oct z h hoct]
        exact W.not_ray_gt_hi_of_mem_boxInt (le_max_left _ _) ha₁ hs
      · rw [hp₂_oct z h hoct]
        exact W.not_ray_gt_hi_of_mem_boxInt (le_max_right _ _) ha₂ hs
    · exact W.not_ray_gt_hi_of_not_octVerts (by dsimp [X_J]; have := j.2; omega) hs hoct
  · rw [Set.disjoint_left]
    intro z hz hzt
    have hoct : z ∈ W.octVerts := W.octWalkTube_subset_octVerts hp w hzt
    simp only [J, Set.mem_ofPred_eq, Walk.mem_support_append_iff, Walk.support_reverse,
      List.mem_reverse] at hz
    rcases hz with h | h
    · rw [hp₁_oct z h hoct] at hzt
      exact (W.octWalkTube_subset_boxExt B₁ hp w
        (fun a ha ↦ (hw a ha).2.1) hzt).2 (Or.inl ha₁)
    · rw [hp₂_oct z h hoct] at hzt
      exact (W.octWalkTube_subset_boxExt B₂ hp w
        (fun a ha ↦ (hw a ha).2.2) hzt).2 (Or.inl ha₂)

private lemma wireSwap_of_twoBotJump (W : BrickWall G)
    {Used : Set V} (hUsed : Disjoint Used W.allVerts)
    {m k : ℕ} (Y_base X_lift X_pref : ℕ) (hk : k + 1 < m)
    (hY_base : m + 12 ≤ Y_base) (hX_lift : Y_base + 2 * m + 6 ≤ X_lift)
    (hX_pref : X_lift + 4 ≤ X_pref)
    {B₁ B₂ : BoxSpec}
    (hB1w : B₁.xL + 6 ≤ B₁.xR) (hB1h : B₁.yB + 6 ≤ B₁.yT)
    (hB2w : B₂.xL + 6 ≤ B₂.xR) (hB2h : B₂.yB + 6 ≤ B₂.yT)
    (hB_sep : B₁.xR + 6 ≤ B₂.xL)
    (hB1_yB : Y_base + m + 6 ≤ B₁.yB) (hB2_yB : Y_base + m + 6 ≤ B₂.yB)
    (hB1_xL_lift : X_lift + 2 * m + 10 ≤ B₁.xL)
    (hB1_xL_top : max B₁.yT B₂.yT + 2 * m + 16 ≤ B₁.xL)
    {a₁ b₁ w₁ a₂ b₂ w₂ : V} {x'₁ y'₁ x'₂ y'₂ : ℕ}
    (hxy₁ : y'₁ ≤ x'₁) (hx'₁ : X_pref < x'₁) (hy'₁ : y'₁ < m + 10)
    (hxy₂ : y'₂ ≤ x'₂) (hx'₂ : X_pref < x'₂) (hy'₂ : y'₂ < m + 10)
    (ha₁ : a₁ ∈ BrickWall.boxInt W B₁) (hw₁ : w₁ ∈ W.node x'₁ y'₁)
    (ha₂ : a₂ ∈ BrickWall.boxInt W B₂) (hw₂ : w₂ ∈ W.node x'₂ y'₂)
    (J₁ : G.Walk a₁ b₁) (P₁ : G.Walk b₁ w₁)
    (hJ₁_U : ∀ z ∈ J₁.support, z ∉ Used ∪ W.openRayPrefixes m)
    (hJ₁_oct : ∀ z ∈ J₁.support, z ∈ W.octVerts → z = a₁ ∨ z = b₁)
    (hP₁_ext : ∀ z ∈ P₁.support, z ∈ BrickWall.boxExt W B₁)
    (hP₁_near : ∀ z ∈ P₁.support, z ∈ W.nearNode x'₁ y'₁)
    (J₂ : G.Walk a₂ b₂) (P₂ : G.Walk b₂ w₂)
    (hJ₂_U : ∀ z ∈ J₂.support, z ∉ Used ∪ W.openRayPrefixes m)
    (hJ₂_oct : ∀ z ∈ J₂.support, z ∈ W.octVerts → z = a₂ ∨ z = b₂)
    (hP₂_ext : ∀ z ∈ P₂.support, z ∈ BrickWall.boxExt W B₂)
    (hP₂_near : ∀ z ∈ P₂.support, z ∈ W.nearNode x'₂ y'₂) :
    W.HasWireSwap Used m k hk := by
  have hUsed'_oct : Disjoint (Used ∪ W.openRayPrefixes m) W.octVerts :=
    Disjoint.union_left (hUsed.mono_right W.octVerts_subset_allVerts)
      (W.disjoint_openRayPrefixes_octVerts m)
  let X_J := max (max x'₁ x'₂) (max B₁.xR B₂.xR) + 2
  have hXJ_x1 : x'₁ + 2 ≤ X_J := by dsimp [X_J]; omega
  have hXJ_x2 : x'₂ + 2 ≤ X_J := by dsimp [X_J]; omega
  have hXJ_B1 : B₁.xR ≤ X_J := by dsimp [X_J]; omega
  have hXJ_B2 : B₂.xR ≤ X_J := by dsimp [X_J]; omega
  have hXJ_m : m ≤ X_J := by dsimp [X_J]; omega
  let w_bot : octGridGraph.Walk (x'₁, y'₁) (x'₂, y'₂) :=
    (octHoriz y'₁ x'₁ x'₂ hxy₁ (by omega)).append
      (octVert x'₂ y'₁ y'₂ (by omega) hxy₂)
  have hw_bot : ∀ c ∈ w_bot.support,
      X_pref < c.1 ∧ c.1 ≤ max x'₁ x'₂ ∧ c.2 < m + 10 := by
    intro c hc
    simp only [w_bot, Walk.mem_support_append_iff, mem_support_octHoriz, mem_support_octVert] at hc
    rcases hc with h | h <;> exact ⟨by omega, by omega, by omega⟩
  obtain ⟨Q_bot, hQ_bot⟩ := W.exists_liftOctWalk w_bot hw₁ hw₂
  let J : G.Walk a₁ a₂ :=
    ((J₁.append P₁).append Q_bot).append (P₂.reverse.append J₂.reverse)
  have hb₁_near : b₁ ∈ W.nearNode x'₁ y'₁ := hP₁_near b₁ (Walk.start_mem_support P₁)
  have hb₂_near : b₂ ∈ W.nearNode x'₂ y'₂ := hP₂_near b₂ (Walk.start_mem_support P₂)
  refine W.wireSwap_of_twoBlockJump_bot hUsed hk hY_base hX_lift hXJ_m hB1w hB1h hB2w hB2h hB_sep
    hB1_yB hB2_yB hB1_xL_lift hB1_xL_top ha₁ ha₂ J
    (fun z hz ↦ ?_) (fun z hz j s hs ↦ ?_) (fun hp w hw ↦ ?_)
  · simp only [J, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with ((h | h) | h) | (h | h)
    · exact hJ₁_U z h
    · exact Set.disjoint_right.mp hUsed'_oct (hP₁_ext z h).1
    · exact Set.disjoint_right.mp hUsed'_oct
        (W.octWalkTube_subset_octVerts hxy₁ w_bot (hQ_bot z h))
    · exact Set.disjoint_right.mp hUsed'_oct (hP₂_ext z h).1
    · exact hJ₂_U z h
  · simp only [J, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with ((h | h) | h) | (h | h)
    · by_cases hoct : z ∈ W.octVerts
      · rcases hJ₁_oct z h hoct with rfl | rfl
        · exact W.not_ray_gt_hi_of_mem_boxInt hXJ_B1 ha₁ hs
        · exact W.not_ray_gt_hi_of_mem_nearNode (by omega) hb₁_near hs
      · exact W.not_ray_gt_hi_of_not_octVerts (by have := j.2; omega) hs hoct
    · exact W.not_ray_gt_hi_of_mem_nearNode (by omega) (hP₁_near z h) hs
    · exact W.not_ray_gt_hi_of_mem_octWalkTube hxy₁ w_bot
        (fun c hc ↦ by have := (hw_bot c hc).2.1; omega) (hQ_bot z h) (by have := j.2; omega) hs
    · exact W.not_ray_gt_hi_of_mem_nearNode (by omega) (hP₂_near z h) hs
    · by_cases hoct : z ∈ W.octVerts
      · rcases hJ₂_oct z h hoct with rfl | rfl
        · exact W.not_ray_gt_hi_of_mem_boxInt hXJ_B2 ha₂ hs
        · exact W.not_ray_gt_hi_of_mem_nearNode (by omega) hb₂_near hs
      · exact W.not_ray_gt_hi_of_not_octVerts (by have := j.2; omega) hs hoct
  · have hnear1 : Disjoint (W.octWalkTube w) (W.nearNode x'₁ y'₁) :=
      W.disjoint_octWalkTube_nearNode hp w fun a ha ↦ by
        rcases (hw a ha).1 with h | h | h <;> omega
    have hnear2 : Disjoint (W.octWalkTube w) (W.nearNode x'₂ y'₂) :=
      W.disjoint_octWalkTube_nearNode hp w fun a ha ↦ by
        rcases (hw a ha).1 with h | h | h <;> omega
    have hbot_disj : Disjoint (W.octWalkTube w_bot) (W.octWalkTube w) :=
      W.octWalkTube_disjoint hxy₁ hp fun c hc1 hc2 ↦ by
        have h1 := hw_bot c hc1
        rcases (hw c hc2).1 with h | h | h <;> omega
    rw [Set.disjoint_left]
    intro z hz hzt
    have hoct : z ∈ W.octVerts := W.octWalkTube_subset_octVerts hp w hzt
    simp only [J, Set.mem_ofPred_eq, Walk.mem_support_append_iff, Walk.support_reverse,
      List.mem_reverse] at hz
    rcases hz with ((h | h) | h) | (h | h)
    · rcases hJ₁_oct z h hoct with rfl | rfl
      · exact (W.octWalkTube_subset_boxExt B₁ hp w
          (fun a ha ↦ (hw a ha).2.1) hzt).2 (Or.inl ha₁)
      · exact Set.disjoint_left.mp hnear1 hzt hb₁_near
    · exact Set.disjoint_left.mp hnear1 hzt (hP₁_near z h)
    · exact Set.disjoint_left.mp hbot_disj (hQ_bot z h) hzt
    · exact Set.disjoint_left.mp hnear2 hzt (hP₂_near z h)
    · rcases hJ₂_oct z h hoct with rfl | rfl
      · exact (W.octWalkTube_subset_boxExt B₂ hp w
          (fun a ha ↦ (hw a ha).2.2) hzt).2 (Or.inl ha₂)
      · exact Set.disjoint_left.mp hnear2 hzt hb₂_near

private lemma wireSwap_of_twoDiagJump (W : BrickWall G)
    {Used : Set V} (hUsed : Disjoint Used W.allVerts)
    {m k : ℕ} (hk : k + 1 < m)
    {B₁ B₂ : BoxSpec}
    (hB1w : B₁.xL + 6 ≤ B₁.xR) (hB1h : B₁.yB + 6 ≤ B₁.yT)
    (hB2w : B₂.xL + 6 ≤ B₂.xR) (hB2h : B₂.yB + 6 ≤ B₂.yT)
    (hB_sep : B₁.xR + 6 ≤ B₂.xL)
    (hB1_yB : m + 6 ≤ B₁.yB) (hB2_yB : m + 6 ≤ B₂.yB)
    (hB1_diag : (2 * m + 14) + 2 * m + 10 ≤ B₁.xL - B₁.yT)
    (hB2_diag : (2 * m + 14) + 2 * m + 10 ≤ B₂.xL - B₂.yT)
    {a₁ b₁ w₁ a₂ b₂ w₂ : V} {x'₁ y'₁ x'₂ y'₂ : ℕ}
    (hxy₁ : y'₁ ≤ x'₁) (hy'₁ : m + 10 ≤ y'₁) (hd₁ : x'₁ < y'₁ + 2 * m + 10)
    (hxy₂ : y'₂ ≤ x'₂) (hy'₂ : m + 10 ≤ y'₂) (hd₂ : x'₂ < y'₂ + 2 * m + 10)
    (ha₁ : a₁ ∈ BrickWall.boxInt W B₁) (hw₁ : w₁ ∈ W.node x'₁ y'₁)
    (ha₂ : a₂ ∈ BrickWall.boxInt W B₂) (hw₂ : w₂ ∈ W.node x'₂ y'₂)
    (J₁ : G.Walk a₁ b₁) (P₁ : G.Walk b₁ w₁)
    (hJ₁_U : ∀ z ∈ J₁.support, z ∉ Used ∪ W.openRayPrefixes m)
    (hJ₁_oct : ∀ z ∈ J₁.support, z ∈ W.octVerts → z = a₁ ∨ z = b₁)
    (hP₁_ext : ∀ z ∈ P₁.support, z ∈ BrickWall.boxExt W B₁)
    (hP₁_near : ∀ z ∈ P₁.support, z ∈ W.nearNode x'₁ y'₁)
    (J₂ : G.Walk a₂ b₂) (P₂ : G.Walk b₂ w₂)
    (hJ₂_U : ∀ z ∈ J₂.support, z ∉ Used ∪ W.openRayPrefixes m)
    (hJ₂_oct : ∀ z ∈ J₂.support, z ∈ W.octVerts → z = a₂ ∨ z = b₂)
    (hP₂_ext : ∀ z ∈ P₂.support, z ∈ BrickWall.boxExt W B₂)
    (hP₂_near : ∀ z ∈ P₂.support, z ∈ W.nearNode x'₂ y'₂) :
    W.HasWireSwap Used m k hk := by
  have hUsed'_oct : Disjoint (Used ∪ W.openRayPrefixes m) W.octVerts :=
    Disjoint.union_left (hUsed.mono_right W.octVerts_subset_allVerts)
      (W.disjoint_openRayPrefixes_octVerts m)
  let d : ℕ := 2 * m + 10
  let diagOff : ℕ := 2 * m + 14
  let X_J := max (max x'₁ x'₂) (max B₁.xR B₂.xR) + 2 * m + 14
  have hXJ_x1 : x'₁ + 2 ≤ X_J := by dsimp [X_J]; omega
  have hXJ_x2 : x'₂ + 2 ≤ X_J := by dsimp [X_J]; omega
  have hXJ_B1 : B₁.xR ≤ X_J := by dsimp [X_J]; omega
  have hXJ_B2 : B₂.xR ≤ X_J := by dsimp [X_J]; omega
  have hXJ_m : m ≤ X_J := by dsimp [X_J]; omega
  let w_mid : octGridGraph.Walk (y'₁ + d, y'₁) (y'₂ + d, y'₂) :=
    if h : y'₁ ≤ y'₂ then octDiag d y'₁ y'₂ h
    else (octDiag d y'₂ y'₁ (by omega)).reverse
  let w_diag : octGridGraph.Walk (x'₁, y'₁) (x'₂, y'₂) :=
    ((octHoriz y'₁ x'₁ (y'₁ + d) hxy₁ (by omega)).append w_mid).append
      (octHoriz y'₂ (y'₂ + d) x'₂ (by omega) hxy₂)
  have hw_diag : ∀ c ∈ w_diag.support,
      m + 10 ≤ c.2 ∧ c.1 ≤ c.2 + 2 * m + 11 ∧ c.1 ≤ X_J := by
    intro c hc
    simp only [w_diag, Walk.mem_support_append_iff, mem_support_octHoriz] at hc
    rcases hc with (h | h) | h
    · exact ⟨by omega, by dsimp [d] at *; omega, by dsimp [d, X_J] at *; omega⟩
    · dsimp only [w_mid] at h
      split_ifs at h with hle
      · obtain ⟨h1, h2, h3⟩ := mem_support_octDiag hle c h
        rcases h3 with h3 | ⟨_, h3⟩ <;>
          exact ⟨by omega, by dsimp [d] at *; omega, by dsimp [d, X_J] at *; omega⟩
      · rw [Walk.support_reverse, List.mem_reverse] at h
        obtain ⟨h1, h2, h3⟩ := mem_support_octDiag (by omega) c h
        rcases h3 with h3 | ⟨_, h3⟩ <;>
          exact ⟨by omega, by dsimp [d] at *; omega, by dsimp [d, X_J] at *; omega⟩
    · exact ⟨by omega, by dsimp [d] at *; omega, by dsimp [d, X_J] at *; omega⟩
  obtain ⟨Q_diag, hQ_diag⟩ := W.exists_liftOctWalk w_diag hw₁ hw₂
  let J : G.Walk a₁ a₂ :=
    ((J₁.append P₁).append Q_diag).append (P₂.reverse.append J₂.reverse)
  have hb₁_near : b₁ ∈ W.nearNode x'₁ y'₁ := hP₁_near b₁ (Walk.start_mem_support P₁)
  have hb₂_near : b₂ ∈ W.nearNode x'₂ y'₂ := hP₂_near b₂ (Walk.start_mem_support P₂)
  refine W.wireSwap_of_twoBlockJump_diag hUsed hk (diagOff := diagOff) (X_J := X_J) hXJ_m
    hB1w hB1h hB2w hB2h hB_sep hB1_yB hB2_yB hB1_diag hB2_diag ha₁ ha₂ J
    (fun z hz ↦ ?_) (fun z hz j s hs ↦ ?_) (fun hp w hw ↦ ?_)
  · simp only [J, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with ((h | h) | h) | (h | h)
    · exact hJ₁_U z h
    · exact Set.disjoint_right.mp hUsed'_oct (hP₁_ext z h).1
    · exact Set.disjoint_right.mp hUsed'_oct
        (W.octWalkTube_subset_octVerts hxy₁ w_diag (hQ_diag z h))
    · exact Set.disjoint_right.mp hUsed'_oct (hP₂_ext z h).1
    · exact hJ₂_U z h
  · simp only [J, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with ((h | h) | h) | (h | h)
    · by_cases hoct : z ∈ W.octVerts
      · rcases hJ₁_oct z h hoct with rfl | rfl
        · exact W.not_ray_gt_hi_of_mem_boxInt hXJ_B1 ha₁ hs
        · exact W.not_ray_gt_hi_of_mem_nearNode (by omega) hb₁_near hs
      · exact W.not_ray_gt_hi_of_not_octVerts (by have := j.2; omega) hs hoct
    · exact W.not_ray_gt_hi_of_mem_nearNode (by omega) (hP₁_near z h) hs
    · exact W.not_ray_gt_hi_of_mem_octWalkTube hxy₁ w_diag
        (fun c hc ↦ (hw_diag c hc).2.2) (hQ_diag z h) (by have := j.2; omega) hs
    · exact W.not_ray_gt_hi_of_mem_nearNode (by omega) (hP₂_near z h) hs
    · by_cases hoct : z ∈ W.octVerts
      · rcases hJ₂_oct z h hoct with rfl | rfl
        · exact W.not_ray_gt_hi_of_mem_boxInt hXJ_B2 ha₂ hs
        · exact W.not_ray_gt_hi_of_mem_nearNode (by omega) hb₂_near hs
      · exact W.not_ray_gt_hi_of_not_octVerts (by have := j.2; omega) hs hoct
  · have hnear1 : Disjoint (W.octWalkTube w) (W.nearNode x'₁ y'₁) :=
      W.disjoint_octWalkTube_nearNode hp w fun a ha ↦ by
        rcases (hw a ha).1 with h | h <;> dsimp [diagOff] at * <;> omega
    have hnear2 : Disjoint (W.octWalkTube w) (W.nearNode x'₂ y'₂) :=
      W.disjoint_octWalkTube_nearNode hp w fun a ha ↦ by
        rcases (hw a ha).1 with h | h <;> dsimp [diagOff] at * <;> omega
    have hdiag_disj : Disjoint (W.octWalkTube w_diag) (W.octWalkTube w) :=
      W.octWalkTube_disjoint hxy₁ hp fun c hc1 hc2 ↦ by
        have h1 := hw_diag c hc1
        rcases (hw c hc2).1 with h | h <;> dsimp [diagOff] at * <;> omega
    rw [Set.disjoint_left]
    intro z hz hzt
    have hoct : z ∈ W.octVerts := W.octWalkTube_subset_octVerts hp w hzt
    simp only [J, Set.mem_ofPred_eq, Walk.mem_support_append_iff, Walk.support_reverse,
      List.mem_reverse] at hz
    rcases hz with ((h | h) | h) | (h | h)
    · rcases hJ₁_oct z h hoct with rfl | rfl
      · exact (W.octWalkTube_subset_boxExt B₁ hp w
          (fun a ha ↦ (hw a ha).2.1) hzt).2 (Or.inl ha₁)
      · exact Set.disjoint_left.mp hnear1 hzt hb₁_near
    · exact Set.disjoint_left.mp hnear1 hzt (hP₁_near z h)
    · exact Set.disjoint_left.mp hdiag_disj (hQ_diag z h) hzt
    · exact Set.disjoint_left.mp hnear2 hzt (hP₂_near z h)
    · rcases hJ₂_oct z h hoct with rfl | rfl
      · exact (W.octWalkTube_subset_boxExt B₂ hp w
          (fun a ha ↦ (hw a ha).2.2) hzt).2 (Or.inl ha₂)
      · exact Set.disjoint_left.mp hnear2 hzt hb₂_near

end WallSwapHelpers

section MainWallSwap

variable {V : Type u} {G : SimpleGraph V}

/-- Every `BrickWall G` in a locally finite, quasi-transitive, quasi-4-connected,
non-Wagner-planar graph realizes an adjacent wire swap of wires `k` and `k + 1` among `m` wires
while avoiding any finite set `Used` disjoint from `W.allVerts`. -/
theorem BrickWall.exists_wireSwap_of_brickWall [G.LocallyFinite] (W : BrickWall G)
    (hqt : G.IsQuasiTransitive) (hq4c : G.IsQuasiFourConnected) (hnp : ¬ G.IsWagnerPlanar)
    {Used : Set V} (hUsed_fin : Used.Finite) (hUsed : Disjoint Used W.allVerts)
    {m k : ℕ} (hk : k + 1 < m) :
    W.HasWireSwap Used m k hk := by
  classical
  by_contra hno
  obtain ⟨R₀, M₀, hball⟩ := exists_uniform_nonplanar_ball hq4c.connected hqt hnp
  let Used' : Set V := Used ∪ W.openRayPrefixes m
  have hUsed'_fin : Used'.Finite := hUsed_fin.union (W.openRayPrefixes_finite m)
  have hUsed'_oct : Disjoint Used' W.octVerts :=
    Disjoint.union_left (hUsed.mono_right W.octVerts_subset_allVerts)
      (W.disjoint_openRayPrefixes_octVerts m)
  let Y_base : ℕ := m + 16
  let X_lift : ℕ := Y_base + 2 * m + 10
  let X_pref : ℕ := X_lift + 2 * m + 20
  let R : ℕ := M₀ + 7
  let yc : ℕ := Y_base + m + R + 20
  let step : ℕ := 2 * R + 12
  let xc : ℕ → ℕ := fun n ↦ (yc + 2 * R + 4 * m + 40) + step * n
  let N_Fin : Set V := {y : V | ∃ u ∈ Used' ∪ W.octPrefix X_pref, G.Adj y u}
  have hN_Fin : N_Fin.Finite := finite_adj_set (hUsed'_fin.union (W.octPrefix_finite X_pref))
  have hbox_ex : ∀ n : ℕ, ∃ (t : ℕ) (ht : 3 ≤ t) (htmax : t ≤ M₀ + 7),
      let B := BoxSpec.centered (xc n) yc t (by omega) (by dsimp [yc, R]; omega)
        (by dsimp [xc, yc, R, step]; omega)
      W.HasBoxCross Used' B ∨ W.HasBoxJump Used' B ∨ W.HasBoxToUsed Used' B := fun n ↦
    W.exists_boxCross_or_boxJump hUsed'_oct hq4c hball
      (by dsimp [yc, R]; omega) (by dsimp [xc, yc, R, step]; omega)
  choose t ht htmax hcase using hbox_ex
  let B : ℕ → BoxSpec := fun n ↦
    BoxSpec.centered (xc n) yc (t n) (by have := ht n; omega)
      (by have := htmax n; dsimp [yc, R]; omega)
      (by have := htmax n; dsimp [xc, yc, R, step]; omega)
  have hBw : ∀ n, (B n).xL + 6 ≤ (B n).xR := fun n ↦ by
    have := ht n; have := htmax n
    simp only [B, BoxSpec.centered_xL, BoxSpec.centered_xR, xc, yc, R]; omega
  have hBh : ∀ n, (B n).yB + 6 ≤ (B n).yT := fun n ↦ by
    have := ht n; have := htmax n
    simp only [B, BoxSpec.centered_yB, BoxSpec.centered_yT, yc, R]; omega
  have hB_yB : ∀ n, Y_base + m + 6 ≤ (B n).yB := fun n ↦ by
    have := htmax n; simp only [B, BoxSpec.centered_yB, yc, R]; omega
  have hB_yT : ∀ n, (B n).yT ≤ yc + R := fun n ↦ by
    have := htmax n; simp only [B, BoxSpec.centered_yT, R]; omega
  have hB_xL : ∀ n, yc + R + 4 * m + 40 + step * n ≤ (B n).xL := fun n ↦ by
    have := htmax n; simp only [B, BoxSpec.centered_xL, xc, R]; omega
  have hB_xR : ∀ n, (B n).xR ≤ yc + 3 * R + 4 * m + 40 + step * n := fun n ↦ by
    have := htmax n; simp only [B, BoxSpec.centered_xR, xc, R]; omega
  let Tag := Fin 2 ⊕ {y // y ∈ N_Fin}
  let witness (n : ℕ) (tag : Tag) : Prop :=
    match tag with
    | Sum.inl ⟨0, _⟩ =>
      ∃ (a b w : V) (x' y' : ℕ), y' ≤ x' ∧ X_pref < x' ∧ y' < m + 10 ∧
        a ∈ BrickWall.boxInt W (B n) ∧ w ∈ W.node x' y' ∧
        ∃ (J : G.Walk a b) (P : G.Walk b w),
          (∀ z ∈ J.support, z ∉ Used') ∧
          (∀ z ∈ J.support, z ∈ W.octVerts → z = a ∨ z = b) ∧
          (∀ z ∈ P.support, z ∈ BrickWall.boxExt W (B n)) ∧
          (∀ z ∈ P.support, z ∈ W.nearNode x' y')
    | Sum.inl ⟨1, _⟩ =>
      ∃ (a b w : V) (x' y' : ℕ), y' ≤ x' ∧ m + 10 ≤ y' ∧ x' < y' + 2 * m + 10 ∧
        a ∈ BrickWall.boxInt W (B n) ∧ w ∈ W.node x' y' ∧
        ∃ (J : G.Walk a b) (P : G.Walk b w),
          (∀ z ∈ J.support, z ∉ Used') ∧
          (∀ z ∈ J.support, z ∈ W.octVerts → z = a ∨ z = b) ∧
          (∀ z ∈ P.support, z ∈ BrickWall.boxExt W (B n)) ∧
          (∀ z ∈ P.support, z ∈ W.nearNode x' y')
    | Sum.inr y =>
      ∃ a ∈ BrickWall.boxInt W (B n), ∃ p : G.Walk a y.1,
        (∀ z ∈ p.support, z ∉ Used') ∧
        (∀ z ∈ p.support, z ∈ W.octVerts → z = a)
  have hex_tag : ∀ n : ℕ, ∃ tag : Tag, witness n tag := by
    intro n
    have hByB := hB_yB n; have hByT := hB_yT n; have hBxL := hB_xL n
    have hcn : W.HasBoxCross Used' (B n) ∨ W.HasBoxJump Used' (B n) ∨
        W.HasBoxToUsed Used' (B n) := hcase n
    rcases hcn with hcross | hjump | hused
    · exact (hno (W.wireSwap_of_boxCross hUsed hk (B := B n) (hBw n) (hBh n)
        (by dsimp [Y_base] at *; omega) (by omega) hcross)).elim
    · obtain ⟨a, b, ha, hb, J, hJ_U, hJ_oct⟩ := hjump
      obtain ⟨x', y', hxy', hout, hpref, w, hw, P, hP_ext, hP_near⟩ :=
        W.boxExt_exists_walk_to_node (B n) hb
      by_cases hxp : x' ≤ X_pref
      · have hb_pref : b ∈ W.octPrefix X_pref :=
          hpref X_pref (by dsimp [X_pref, X_lift, Y_base, yc] at *; omega) hxp
        obtain ⟨y, ⟨u, hu, hadj⟩, J', hJ'_U, hJ'_oct⟩ :=
          extract_walk_to_adj_pref W ha hb hb_pref J hJ_U hJ_oct
        exact ⟨Sum.inr ⟨y, ⟨u, Or.inr hu, hadj⟩⟩, a, ha, J', hJ'_U, hJ'_oct⟩
      · by_cases hy_bot : y' < m + 10
        · exact ⟨Sum.inl ⟨0, by decide⟩, a, b, w, x', y', hxy', by omega, hy_bot,
            ha, hw, J, P, hJ_U, hJ_oct, hP_ext, hP_near⟩
        · by_cases hd : x' < y' + 2 * m + 10
          · exact ⟨Sum.inl ⟨1, by decide⟩, a, b, w, x', y', hxy', by omega, hd,
              ha, hw, J, P, hJ_U, hJ_oct, hP_ext, hP_near⟩
          · refine (hno (W.wireSwap_of_singleJump hUsed hk (B := B n) (hBw n) (hBh n)
              (by dsimp [Y_base] at *; omega) (by omega) (by omega) (by omega) hout
              ha hb hw J (fun z hz ↦ ?_) P hP_ext hP_near)).elim
            by_cases ho : z ∈ W.octVerts
            · rcases hJ_oct z hz ho with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨ho, hJ_U z hz⟩)
    · obtain ⟨a, y, u, ha, _, hu, hadj, p, hp_U, hp_oct⟩ := hused
      exact ⟨Sum.inr ⟨y, ⟨u, Or.inl hu, hadj⟩⟩, a, ha, p, hp_U, hp_oct⟩
  choose tag htag using hex_tag
  obtain ⟨n₁, n₂, hlt, heq⟩ := exists_lt_map_eq_of_finite_tag hN_Fin tag
  have h1 := htag n₁
  have h2 := htag n₂
  rw [← heq] at h2
  have hByB1 := hB_yB n₁; have hByB2 := hB_yB n₂
  have hByT1 := hB_yT n₁; have hByT2 := hB_yT n₂
  have hBxL1 := hB_xL n₁; have hBxL2 := hB_xL n₂
  have hBxR1 := hB_xR n₁
  have hsep : (B n₁).xR + 6 ≤ (B n₂).xL := by
    have hmul : step * n₁ + step ≤ step * n₂ := by
      have : n₁ + 1 ≤ n₂ := hlt
      calc step * n₁ + step = step * (n₁ + 1) := by ring
        _ ≤ step * n₂ := Nat.mul_le_mul_left step this
    dsimp [step] at *; omega
  cases htg : tag n₁ with
  | inl i =>
    rcases i with ⟨i, hi⟩
    rw [htg] at h1 h2
    have hi01 : i = 0 ∨ i = 1 := by omega
    rcases hi01 with rfl | rfl
    · obtain ⟨a₁, b₁, w₁, x'₁, y'₁, hxy₁, hx'₁, hy'₁, ha₁, hw₁,
        J₁, P₁, hJ₁_U, hJ₁_oct, hP₁_ext, hP₁_near⟩ := h1
      obtain ⟨a₂, b₂, w₂, x'₂, y'₂, hxy₂, hx'₂, hy'₂, ha₂, hw₂,
        J₂, P₂, hJ₂_U, hJ₂_oct, hP₂_ext, hP₂_near⟩ := h2
      exact hno (wireSwap_of_twoBotJump W hUsed Y_base X_lift X_pref hk
        (by dsimp [Y_base]; omega) (by dsimp [X_lift, Y_base]; omega)
        (by dsimp [X_pref, X_lift]; omega) (hBw n₁) (hBh n₁) (hBw n₂) (hBh n₂) hsep
        hByB1 hByB2 (by dsimp [X_lift, Y_base, yc]; omega) (by omega)
        hxy₁ hx'₁ hy'₁ hxy₂ hx'₂ hy'₂ ha₁ hw₁ ha₂ hw₂
        J₁ P₁ hJ₁_U hJ₁_oct hP₁_ext hP₁_near
        J₂ P₂ hJ₂_U hJ₂_oct hP₂_ext hP₂_near)
    · obtain ⟨a₁, b₁, w₁, x'₁, y'₁, hxy₁, hy'₁, hd₁, ha₁, hw₁,
        J₁, P₁, hJ₁_U, hJ₁_oct, hP₁_ext, hP₁_near⟩ := h1
      obtain ⟨a₂, b₂, w₂, x'₂, y'₂, hxy₂, hy'₂, hd₂, ha₂, hw₂,
        J₂, P₂, hJ₂_U, hJ₂_oct, hP₂_ext, hP₂_near⟩ := h2
      exact hno (wireSwap_of_twoDiagJump W hUsed hk (hBw n₁) (hBh n₁) (hBw n₂) (hBh n₂) hsep
        (by dsimp [Y_base] at *; omega) (by dsimp [Y_base] at *; omega)
        (by omega) (by omega) hxy₁ hy'₁ hd₁ hxy₂ hy'₂ hd₂ ha₁ hw₁ ha₂ hw₂
        J₁ P₁ hJ₁_U hJ₁_oct hP₁_ext hP₁_near
        J₂ P₂ hJ₂_U hJ₂_oct hP₂_ext hP₂_near)
  | inr y =>
    rw [htg] at h1 h2
    obtain ⟨a₁, ha₁, p₁, hp₁_U, hp₁_oct⟩ := h1
    obtain ⟨a₂, ha₂, p₂, hp₂_U, hp₂_oct⟩ := h2
    exact hno (wireSwap_of_twoBoxBridge W hUsed hk (hBw n₁) (hBh n₁) (hBw n₂) (hBh n₂) hsep
      (by dsimp [Y_base] at *; omega) (by dsimp [Y_base] at *; omega)
      (by omega) (by omega) ha₁ ha₂ p₁ p₂ hp₁_U hp₁_oct hp₂_U hp₂_oct)

end MainWallSwap

end SimpleGraph
