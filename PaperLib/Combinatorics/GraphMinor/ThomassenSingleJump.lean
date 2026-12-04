module

public import PaperLib.Combinatorics.GraphMinor.ThomassenBlockSwap

/-!
# Single-Jump Exterior Wire Swaps on a Brick Half-Wall

Proves `BrickWall.wireSwap_of_singleJump`: a single exterior jump `J : G.Walk a b` from
`a ∈ BrickWall.boxInt W B` to `b ∈ BrickWall.boxExt W B` whose local push-out `P : G.Walk b w`
reaches an exterior fat node `W.node x' y'` in the interior region
`m + 10 ≤ y' ∧ y' + 2 * m + 10 ≤ x'` realizes an adjacent wire swap of wires `k` and `k + 1`,
covering all four positions of `(x', y')` relative to `B`.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph

universe u

section SingleJumpHelpers

variable {V : Type u} {G : SimpleGraph V}

/-- The bottom-left corner `(W.ray B.yB).1 (W.uUp B.xL B.yB)` has a neighbor in
`BrickWall.boxSide W B 3`. -/
lemma BrickWall.exists_adj_uUp_left_boxSideL (W : BrickWall G) (B : BoxSpec) :
    ∃ w ∈ BrickWall.boxSide W B 3, G.Adj ((W.ray B.yB).1 (W.uUp B.xL B.yB)) w := by
  have hlt : B.yB < B.xL := by have := B.hheight; have := B.hoct; omega
  have hne : (W.ray B.yB).1 (W.uUp B.xL B.yB) ≠
      (W.ray (B.yB + 1)).1 (W.uDown B.xL (B.yB + 1)) := fun heq ↦
    Set.disjoint_left.mp (W.ray_disjoint (by omega : B.yB ≠ B.yB + 1))
      ⟨_, rfl⟩ ⟨_, heq.symm⟩
  obtain ⟨w, hadj, rest, hp_eq⟩ := walk_cons_of_ne (W.vert B.xL B.yB hlt) hne
  refine ⟨w, ?_, hadj⟩
  have hw_sup : w ∈ (W.vert B.xL B.yB hlt).support := by
    rw [hp_eq]; exact List.mem_cons_of_mem _ rest.start_mem_support
  by_cases htop : w = (W.ray (B.yB + 1)).1 (W.uDown B.xL (B.yB + 1))
  · rw [htop]
    by_cases hyt : B.yB + 1 = B.yT
    · rw [hyt]; exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
        ⟨B.yB + 1, ⟨by omega, by have := B.hheight; omega⟩,
          W.uDown B.xL (B.yB + 1), W.uDown_mem_window _ _, rfl⟩))
  · exact Or.inr (Set.mem_iUnion.mpr
      ⟨B.yB, Set.mem_iUnion.mpr
        ⟨⟨le_rfl, by have := B.hheight; omega⟩, ⟨hw_sup, hadj.ne.symm, htop⟩⟩⟩)

/-- Shared disjointness facts for a single exterior jump `(J, P)` to `(x', y')`. -/
private lemma singleJump_JP_facts (W : BrickWall G)
    {Used : Set V} (hUsed : Disjoint Used W.allVerts)
    {m k : ℕ} (hk : k + 1 < m) {B : BoxSpec}
    (_hBw : B.xL + 6 ≤ B.xR) (_hBh : B.yB + 6 ≤ B.yT)
    (hB_yB : m + 10 ≤ B.yB) (_hB_diag : 2 * m + 10 ≤ B.xL - B.yT)
    {x' y' : ℕ} (hy' : m + 10 ≤ y') (_hdiag' : y' + 2 * m + 10 ≤ x')
    {a b w : V} (ha : a ∈ BrickWall.boxInt W B) (hb : b ∈ BrickWall.boxExt W B)
    (J : G.Walk a b)
    (hJ : ∀ z ∈ J.support, z = a ∨ z = b ∨
      (z ∉ W.octVerts ∧ z ∉ Used ∪ W.openRayPrefixes m))
    (P : G.Walk b w)
    (hP_ext : ∀ z ∈ P.support, z ∈ BrickWall.boxExt W B)
    (hP_near : ∀ z ∈ P.support, z ∈ W.nearNode x' y') :
    let Y_high := max B.yT y' + 6
    let X_far := max (max B.xR x' + 6) (Y_high + 2 + 3 * m)
    let X_out := X_far + 4 + m
    (∀ z ∈ J.support, z ∉ Used) ∧
    (∀ z ∈ P.support, z ∉ Used) ∧
    (∀ z ∈ J.support, ∀ j : Fin m, ∀ s, W.hi X_out j.1 < s → z ≠ (W.ray j.1).1 s) ∧
    (∀ z ∈ P.support, ∀ j : Fin m, ∀ s, W.hi X_out j.1 < s → z ≠ (W.ray j.1).1 s) ∧
    (∀ i : Fin m, Disjoint {z | z ∈ J.support} {z | z ∈ (W.rayPrefixWalk i.1).support}) ∧
    (∀ i : Fin m, Disjoint {z | z ∈ P.support} {z | z ∈ (W.rayPrefixWalk i.1).support}) ∧
    Disjoint {z | z ∈ J.support} (BrickWall.boxCycle W B) ∧
    Disjoint {z | z ∈ P.support} (BrickWall.boxCycle W B) ∧
    (∀ {p q : ℕ × ℕ} (_hp : p.2 ≤ p.1) (u : octGridGraph.Walk p q),
      W.octWalkTube u ⊆ BrickWall.boxExt W B ∪ BrickWall.boxCycle W B →
      (∀ c ∈ u.support,
        c.1 + 2 ≤ x' ∨ x' + 2 ≤ c.1 ∨ c.2 + 2 ≤ y' ∨ y' + 2 ≤ c.2) →
      Disjoint {z | z ∈ J.support} (W.octWalkTube u) ∧
      Disjoint {z | z ∈ P.support} (W.octWalkTube u)) := by
  have hBo := B.hoct
  intro Y_high X_far X_out
  have hb_near : b ∈ W.nearNode x' y' := hP_near b (Walk.start_mem_support P)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz hu
    rcases hJ z hz with rfl | rfl | ⟨_, hnotU⟩
    · exact Set.disjoint_left.mp hUsed hu
        (W.octVerts_subset_allVerts (BrickWall.boxInt_subset_octVerts W B ha))
    · exact Set.disjoint_left.mp hUsed hu (W.octVerts_subset_allVerts hb.1)
    · exact hnotU (Or.inl hu)
  · intro z hz hu
    exact Set.disjoint_left.mp hUsed hu (W.octVerts_subset_allVerts (hP_ext z hz).1)
  · intro z hz j s hs; have hj := j.2
    rcases hJ z hz with rfl | rfl | ⟨hnotO, _⟩
    · exact W.not_ray_gt_hi_of_mem_boxInt (by dsimp [X_out, X_far]; omega) ha hs
    · exact W.not_ray_gt_hi_of_mem_nearNode (by dsimp [X_out, X_far]; omega) hb_near hs
    · exact W.not_ray_gt_hi_of_not_octVerts (by dsimp [X_out, X_far, Y_high]; omega) hs hnotO
  · intro z hz j s hs
    exact W.not_ray_gt_hi_of_mem_nearNode (by dsimp [X_out, X_far]; omega) (hP_near z hz) hs
  · intro i; rw [Set.disjoint_left]; intro z hz hp; have hi2 := i.2
    rcases hJ z hz with rfl | rfl | ⟨_, hnotU⟩
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_boxInt B (by omega)) hp ha
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_nearNode (by omega)) hp hb_near
    · rcases W.rayPrefixWalk_subset_openRayPrefixes_union_node i hp with hop | hnode
      · exact hnotU (Or.inr hop)
      · exact (hJ z hz).elim (fun h ↦ Set.disjoint_left.mp
            (W.disjoint_rayPrefixWalk_boxInt B (by omega)) hp (h ▸ ha)) fun h ↦
          h.elim (fun h ↦ Set.disjoint_left.mp
            (W.disjoint_rayPrefixWalk_nearNode (by omega)) hp (h ▸ hb_near)) fun h ↦
          h.1 (W.node_subset_octVerts le_rfl hnode)
  · intro i; rw [Set.disjoint_left]; intro z hz hp; have hi2 := i.2
    exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_nearNode (by omega)) hp (hP_near z hz)
  · rw [Set.disjoint_left]; intro z hz hC
    rcases hJ z hz with rfl | rfl | ⟨hnotO, _⟩
    · exact Set.disjoint_left.mp (BrickWall.boxInt_disjoint_boxCycle W B) ha hC
    · exact hb.2 (Or.inr hC)
    · exact hnotO (BrickWall.boxCycle_subset_octVerts W B hC)
  · rw [Set.disjoint_left]; intro z hz hC
    exact (hP_ext z hz).2 (Or.inr hC)
  · intro p q hp u hsub hfar
    have hnear_disj := W.disjoint_octWalkTube_nearNode hp u hfar
    refine ⟨Set.disjoint_left.mpr fun z hz hzu ↦ ?_,
      Set.disjoint_left.mpr fun z hz hzu ↦ ?_⟩
    · rcases hJ z hz with rfl | rfl | ⟨hnotO, _⟩
      · rcases hsub hzu with hE | hC
        · exact hE.2 (Or.inl ha)
        · exact Set.disjoint_left.mp (BrickWall.boxInt_disjoint_boxCycle W B) ha hC
      · exact Set.disjoint_left.mp hnear_disj hzu hb_near
      · exact hnotO (W.octWalkTube_subset_octVerts hp u hzu)
    · exact Set.disjoint_left.mp hnear_disj hzu (hP_near z hz)

/-- Every frame wire stays at `L∞`-distance `≥ 2` from `(x', y')` in the interior region. -/
private lemma octFrameWalk_far_from_pt {m k Y_high X_far X_out x' y' : ℕ}
    {hk : k + 1 < m} {hY : m ≤ Y_high}
    {hXfar : Y_high + 2 + m + 0 + 2 * m ≤ X_far}
    {hXout : X_far + 4 + m ≤ X_out}
    (hy' : m + 10 ≤ y') (hdiag' : y' + 2 * m + 10 ≤ x')
    (hY' : y' + 4 ≤ Y_high) (hX' : x' + 4 ≤ X_far)
    {i : Fin m} (hi : i.1 < k ∨ k + 2 ≤ i.1) :
    ∀ c ∈ (octFrameWalk m k 0 Y_high X_far X_out hk hY hXfar hXout i).support,
      c.1 + 2 ≤ x' ∨ x' + 2 ≤ c.1 ∨ c.2 + 2 ≤ y' ∨ y' + 2 ≤ c.2 := by
  intro c hc
  by_contra h; push Not at h
  exact octFrameWalk_disjoint_cavity hi hc
    ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩

end SingleJumpHelpers

section SingleJumpFinish

variable {V : Type u} {G : SimpleGraph V}

/-- Shared assembly lemma for all four cases of `BrickWall.wireSwap_of_singleJump`. -/
private lemma singleJump_finish (W : BrickWall G)
    {Used : Set V} (hUsed : Disjoint Used W.allVerts)
    {m k : ℕ} (hk : k + 1 < m) {B : BoxSpec}
    (hBw : B.xL + 6 ≤ B.xR) (hBh : B.yB + 6 ≤ B.yT)
    (hB_yB : m + 10 ≤ B.yB) (hB_diag : 2 * m + 10 ≤ B.xL - B.yT)
    {x' y' : ℕ} (hy' : m + 10 ≤ y') (hdiag' : y' + 2 * m + 10 ≤ x')
    {a b w : V} (ha : a ∈ BrickWall.boxInt W B) (hb : b ∈ BrickWall.boxExt W B)
    (hw : w ∈ W.node x' y')
    (J : G.Walk a b)
    (hJ : ∀ z ∈ J.support, z = a ∨ z = b ∨
      (z ∉ W.octVerts ∧ z ∉ Used ∪ W.openRayPrefixes m))
    (P : G.Walk b w)
    (hP_ext : ∀ z ∈ P.support, z ∈ BrickWall.boxExt W B)
    (hP_near : ∀ z ∈ P.support, z ∈ W.nearNode x' y')
    {Y_high X_far X_out : ℕ}
    (hY_eq : Y_high = max B.yT y' + 6)
    (hXfar_eq : X_far = max (max B.xR x' + 6) (Y_high + 2 + 3 * m))
    (hXout_eq : X_out = X_far + 4 + m)
    {y_p y_p' y_j y_j' : ℕ}
    (hroles : (y_p = k ∧ y_p' = k + 1 ∧ y_j = k + 1 ∧ y_j' = k) ∨
      (y_p = k + 1 ∧ y_p' = k ∧ y_j = k ∧ y_j' = k + 1))
    {q_in q_out p_ent : ℕ × ℕ} (hq_out : q_out.2 ≤ q_out.1)
    (wp_in : octGridGraph.Walk (y_p, y_p) q_in)
    (wp_out : octGridGraph.Walk q_out (X_out, y_p'))
    (wj_in : octGridGraph.Walk (y_j, y_j) p_ent)
    (wj_out : octGridGraph.Walk (x', y') (X_out, y_j'))
    {v_in v_out v_ent u : V}
    (hv_in : v_in ∈ W.node q_in.1 q_in.2) (hv_out : v_out ∈ W.node q_out.1 q_out.2)
    (Q_pure : G.Walk v_in v_out)
    (hQ_pure : ∀ z ∈ Q_pure.support, z ∈ BrickWall.boxCycle W B ∧ z ∉ W.node p_ent.1 p_ent.2)
    (hv_ent : v_ent ∈ W.node p_ent.1 p_ent.2) (hu : u ∈ BrickWall.boxInt W B)
    (Pe : G.Walk v_ent u)
    (hPe : ∀ z ∈ Pe.support, z ∈ W.node p_ent.1 p_ent.2 ∨ z ∈ BrickWall.boxInt W B)
    (htp_in : W.octWalkTube wp_in ⊆ BrickWall.boxExt W B ∪ BrickWall.boxCycle W B)
    (htp_out : W.octWalkTube wp_out ⊆ BrickWall.boxExt W B ∪ BrickWall.boxCycle W B)
    (htj_in : W.octWalkTube wj_in ⊆ BrickWall.boxExt W B ∪ W.node p_ent.1 p_ent.2)
    (htj_out : W.octWalkTube wj_out ⊆ BrickWall.boxExt W B)
    (hfar_in : ∀ c ∈ wp_in.support,
      c.1 + 2 ≤ x' ∨ x' + 2 ≤ c.1 ∨ c.2 + 2 ≤ y' ∨ y' + 2 ≤ c.2)
    (hfar_out : ∀ c ∈ wp_out.support,
      c.1 + 2 ≤ x' ∨ x' + 2 ≤ c.1 ∨ c.2 + 2 ≤ y' ∨ y' + 2 ≤ c.2)
    (hd_11 : List.Disjoint wp_in.support wj_in.support)
    (hd_12 : List.Disjoint wp_in.support wj_out.support)
    (hd_21 : List.Disjoint wp_out.support wj_in.support)
    (hd_22 : List.Disjoint wp_out.support wj_out.support)
    (hn_pin : (y_j, y_j) ∉ wp_in.support)
    (hn_pout : (y_j, y_j) ∉ wp_out.support)
    (hn_jin : (y_p, y_p) ∉ wj_in.support)
    (hn_jout : (y_p, y_p) ∉ wj_out.support)
    (hbx_pin : ∀ c ∈ wp_in.support, c.1 ≤ X_out)
    (hbx_pout : ∀ c ∈ wp_out.support, c.1 ≤ X_out)
    (hbx_jin : ∀ c ∈ wj_in.support, c.1 ≤ X_out)
    (hbx_jout : ∀ c ∈ wj_out.support, c.1 ≤ X_out)
    (hcav_pin : ∀ c ∈ wp_in.support, k ≤ c.2 ∧ (c.2 ≤ k + 1 ∨
      (2 * m ≤ c.1 - c.2 ∧ c.2 ≤ Y_high ∧ c.1 ≤ X_far + 2)))
    (hcav_pout : ∀ c ∈ wp_out.support, k ≤ c.2 ∧ (c.2 ≤ k + 1 ∨
      (2 * m ≤ c.1 - c.2 ∧ c.2 ≤ Y_high ∧ c.1 ≤ X_far + 2)))
    (hcav_jin : ∀ c ∈ wj_in.support, k ≤ c.2 ∧ (c.2 ≤ k + 1 ∨
      (2 * m ≤ c.1 - c.2 ∧ c.2 ≤ Y_high ∧ c.1 ≤ X_far + 2)))
    (hcav_jout : ∀ c ∈ wj_out.support, k ≤ c.2 ∧ (c.2 ≤ k + 1 ∨
      (2 * m ≤ c.1 - c.2 ∧ c.2 ≤ Y_high ∧ c.1 ≤ X_far + 2))) :
    W.HasWireSwap Used m k hk := by
  have hBo := B.hoct
  subst hY_eq; subst hXfar_eq; subst hXout_eq
  have hY : m ≤ max B.yT y' + 6 := by omega
  have hXfar : max B.yT y' + 6 + 2 + m + 0 + 2 * m ≤
      max (max B.xR x' + 6) (max B.yT y' + 6 + 2 + 3 * m) := by omega
  have hXout : max (max B.xR x' + 6) (max B.yT y' + 6 + 2 + 3 * m) + 4 + m ≤
      max (max B.xR x' + 6) (max B.yT y' + 6 + 2 + 3 * m) + 4 + m := le_rfl
  obtain ⟨hJ_Used, hP_Used, hJ_tail, hP_tail, hJ_pref, hP_pref, hJ_cyc, hP_cyc, hJP_tube⟩ :=
    singleJump_JP_facts W hUsed hk hBw hBh hB_yB hB_diag hy' hdiag' ha hb J hJ P hP_ext hP_near
  have hyp_lt : y_p < m := by rcases hroles with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ <;> omega
  have hyj_lt : y_j < m := by rcases hroles with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega
  have hyp_ne : y_p ≠ y_j := by
    rcases hroles with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ <;> omega
  obtain ⟨Pp1, hPp1⟩ := W.exists_liftOctWalk wp_in
    ⟨W.lo y_p y_p, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩ hv_in
  obtain ⟨Pp2, hPp2⟩ := W.exists_liftOctWalk wp_out hv_out
    ⟨W.hi _ y_p', ⟨W.lo_le_hi _ _, le_rfl⟩, rfl⟩
  let P_pure : G.Walk ((W.ray y_p).1 0) ((W.ray y_p').1 (W.hi _ y_p')) :=
    (W.rayPrefixWalk y_p).append (Pp1.append (Q_pure.append Pp2))
  obtain ⟨Pj1, hPj1⟩ := W.exists_liftOctWalk wj_in
    ⟨W.lo y_j y_j, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩ hv_ent
  obtain ⟨Pi, hPi⟩ := W.exists_walk_in_boxInt B (by omega) (by omega) hu ha
  obtain ⟨Pj2, hPj2⟩ := W.exists_liftOctWalk wj_out hw
    ⟨W.hi _ y_j', ⟨W.lo_le_hi _ _, le_rfl⟩, rfl⟩
  let P_jump : G.Walk ((W.ray y_j).1 0) ((W.ray y_j').1 (W.hi _ y_j')) :=
    (W.rayPrefixWalk y_j).append
      (Pj1.append (Pe.append (Pi.append (J.append (P.append Pj2)))))
  have hPp_mem : ∀ z ∈ P_pure.support,
      z ∈ (W.rayPrefixWalk y_p).support ∨ z ∈ W.octWalkTube wp_in ∨
      z ∈ Q_pure.support ∨ z ∈ W.octWalkTube wp_out := by
    intro z hz
    simp only [P_pure, Walk.mem_support_append_iff] at hz
    rcases hz with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hPp1 z h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (hPp2 z h)))
  have hPj_mem : ∀ z ∈ P_jump.support,
      z ∈ (W.rayPrefixWalk y_j).support ∨ z ∈ W.octWalkTube wj_in ∨
      z ∈ BrickWall.boxInt W B ∨ z ∈ J.support ∨ z ∈ P.support ∨ z ∈ W.octWalkTube wj_out := by
    intro z hz
    simp only [P_jump, Walk.mem_support_append_iff] at hz
    rcases hz with h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hPj1 z h))
    · rcases hPe z h with hn | hi
      · exact Or.inr (Or.inl (Or.inl (Set.mem_iUnion.mpr
          ⟨p_ent, Set.mem_iUnion.mpr ⟨Walk.end_mem_support wj_in, hn⟩⟩)))
      · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inl (hPi z h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hPj2 z h)))))
  have htp_in_JP := hJP_tube le_rfl wp_in htp_in hfar_in
  have htp_out_JP := hJP_tube hq_out wp_out htp_out hfar_out
  have hdisj_pj : ∀ z ∈ P_pure.support, z ∉ P_jump.support := by
    intro z hzp hzj
    rcases hPp_mem z hzp with h1 | h1 | h1 | h1 <;>
      rcases hPj_mem z hzj with h2 | h2 | h2 | h2 | h2 | h2
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_rayPrefixWalk hyp_ne) h1 h2
    · exact Set.disjoint_left.mp
        (W.disjoint_rayPrefixWalk_octWalkTube_of_not_mem le_rfl wj_in hn_jin) h1 h2
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_boxInt B (by omega)) h1 h2
    · exact Set.disjoint_left.mp (hJ_pref ⟨y_p, hyp_lt⟩) h2 h1
    · exact Set.disjoint_left.mp (hP_pref ⟨y_p, hyp_lt⟩) h2 h1
    · exact Set.disjoint_left.mp
        (W.disjoint_rayPrefixWalk_octWalkTube_of_not_mem (by omega) wj_out hn_jout) h1 h2
    · exact Set.disjoint_left.mp
        (W.disjoint_rayPrefixWalk_octWalkTube_of_not_mem le_rfl wp_in hn_pin) h2 h1
    · exact Set.disjoint_left.mp (W.octWalkTube_disjoint le_rfl le_rfl hd_11) h1 h2
    · rcases htp_in h1 with hE | hC
      · exact hE.2 (Or.inl h2)
      · exact Set.disjoint_left.mp (BrickWall.boxInt_disjoint_boxCycle W B) h2 hC
    · exact Set.disjoint_left.mp htp_in_JP.1 h2 h1
    · exact Set.disjoint_left.mp htp_in_JP.2 h2 h1
    · exact Set.disjoint_left.mp (W.octWalkTube_disjoint le_rfl (by omega) hd_12) h1 h2
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_boxCycle B (by omega)) h2
        (hQ_pure z h1).1
    · rcases htj_in h2 with hE | hN
      · exact hE.2 (Or.inr (hQ_pure z h1).1)
      · exact (hQ_pure z h1).2 hN
    · exact Set.disjoint_left.mp (BrickWall.boxInt_disjoint_boxCycle W B) h2 (hQ_pure z h1).1
    · exact Set.disjoint_left.mp hJ_cyc h2 (hQ_pure z h1).1
    · exact Set.disjoint_left.mp hP_cyc h2 (hQ_pure z h1).1
    · exact (htj_out h2).2 (Or.inr (hQ_pure z h1).1)
    · exact Set.disjoint_left.mp
        (W.disjoint_rayPrefixWalk_octWalkTube_of_not_mem hq_out wp_out hn_pout) h2 h1
    · exact Set.disjoint_left.mp (W.octWalkTube_disjoint hq_out le_rfl hd_21) h1 h2
    · rcases htp_out h1 with hE | hC
      · exact hE.2 (Or.inl h2)
      · exact Set.disjoint_left.mp (BrickWall.boxInt_disjoint_boxCycle W B) h2 hC
    · exact Set.disjoint_left.mp htp_out_JP.1 h2 h1
    · exact Set.disjoint_left.mp htp_out_JP.2 h2 h1
    · exact Set.disjoint_left.mp (W.octWalkTube_disjoint hq_out (by omega) hd_22) h1 h2
  have hPp_Used : ∀ z ∈ P_pure.support, z ∉ Used := fun z hz hu' ↦ by
    rcases hPp_mem z hz with h | h | h | h
    · exact Set.disjoint_left.mp hUsed hu' (W.rayPrefixWalk_subset_allVerts y_p h)
    · exact Set.disjoint_left.mp hUsed hu'
        (W.octVerts_subset_allVerts (W.octWalkTube_subset_octVerts le_rfl wp_in h))
    · exact Set.disjoint_left.mp hUsed hu'
        (W.octVerts_subset_allVerts (BrickWall.boxCycle_subset_octVerts W B (hQ_pure z h).1))
    · exact Set.disjoint_left.mp hUsed hu'
        (W.octVerts_subset_allVerts (W.octWalkTube_subset_octVerts hq_out wp_out h))
  have hPj_Used : ∀ z ∈ P_jump.support, z ∉ Used := fun z hz hu' ↦ by
    rcases hPj_mem z hz with h | h | h | h | h | h
    · exact Set.disjoint_left.mp hUsed hu' (W.rayPrefixWalk_subset_allVerts y_j h)
    · exact Set.disjoint_left.mp hUsed hu'
        (W.octVerts_subset_allVerts (W.octWalkTube_subset_octVerts le_rfl wj_in h))
    · exact Set.disjoint_left.mp hUsed hu'
        (W.octVerts_subset_allVerts (BrickWall.boxInt_subset_octVerts W B h))
    · exact hJ_Used z h hu'
    · exact hP_Used z h hu'
    · exact Set.disjoint_left.mp hUsed hu'
        (W.octVerts_subset_allVerts (W.octWalkTube_subset_octVerts (by omega) wj_out h))
  have hPp_tail : ∀ z ∈ P_pure.support, ∀ j : Fin m, ∀ s,
      W.hi (max (max B.xR x' + 6) (max B.yT y' + 6 + 2 + 3 * m) + 4 + m) j.1 < s →
      z ≠ (W.ray j.1).1 s := fun z hz j s hs ↦ by
    have hj := j.2
    rcases hPp_mem z hz with h | h | h | h
    · exact W.not_ray_gt_hi_of_mem_rayPrefixWalk (by omega) hs h
    · exact W.not_ray_gt_hi_of_mem_octWalkTube le_rfl wp_in hbx_pin h (by omega) hs
    · exact W.not_ray_gt_hi_of_mem_boxCycle (by omega) (hQ_pure z h).1 hs
    · exact W.not_ray_gt_hi_of_mem_octWalkTube hq_out wp_out hbx_pout h (by omega) hs
  have hPj_tail : ∀ z ∈ P_jump.support, ∀ j : Fin m, ∀ s,
      W.hi (max (max B.xR x' + 6) (max B.yT y' + 6 + 2 + 3 * m) + 4 + m) j.1 < s →
      z ≠ (W.ray j.1).1 s := fun z hz j s hs ↦ by
    have hj := j.2
    rcases hPj_mem z hz with h | h | h | h | h | h
    · exact W.not_ray_gt_hi_of_mem_rayPrefixWalk (by omega) hs h
    · exact W.not_ray_gt_hi_of_mem_octWalkTube le_rfl wj_in hbx_jin h (by omega) hs
    · exact W.not_ray_gt_hi_of_mem_boxInt (by omega) h hs
    · exact hJ_tail z h j s hs
    · exact hP_tail z h j s hs
    · exact W.not_ray_gt_hi_of_mem_octWalkTube (by omega) wj_out hbx_jout h (by omega) hs
  have hPp_fr : ∀ i : Fin m, (i.1 < k ∨ k + 2 ≤ i.1) →
      Disjoint {z | z ∈ P_pure.support}
        ({z | z ∈ (W.rayPrefixWalk i.1).support} ∪
          W.octWalkTube (octFrameWalk m k 0 _ _ _ hk hY hXfar hXout i)) := fun i hi ↦ by
    have hfr := W.disjoint_octFrameWalk_box (diagOff := 0) (hk := hk) (hY := hY)
      (hXfar := hXfar) (hXout := hXout) (B := B) (by omega) (by omega) (by omega) (by omega) hi
    have hyp_rk : y_p = k ∨ y_p = k + 1 := by
      rcases hroles with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [Set.disjoint_left]; intro z hz hfr_mem; have hi2 := i.2
    rcases hPp_mem z hz with h | h | h | h
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefix_frame hyp_rk hi) h hfr_mem
    · exact Set.disjoint_left.mp
        (W.disjoint_cavity_octWalk_frame le_rfl wp_in (fun c hc ↦
          let h' := hcav_pin c hc
          ⟨h'.1, h'.2.elim Or.inl fun h'' ↦ Or.inr ⟨by omega, h''.2.1, h''.2.2⟩⟩) hi)
        h hfr_mem
    · rcases hfr_mem with hf1 | hf2
      · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_boxCycle B (by omega)) hf1
          (hQ_pure z h).1
      · exact (hfr hf2).2 (Or.inr (hQ_pure z h).1)
    · exact Set.disjoint_left.mp
        (W.disjoint_cavity_octWalk_frame hq_out wp_out (fun c hc ↦
          let h' := hcav_pout c hc
          ⟨h'.1, h'.2.elim Or.inl fun h'' ↦ Or.inr ⟨by omega, h''.2.1, h''.2.2⟩⟩) hi)
        h hfr_mem
  have hPj_fr : ∀ i : Fin m, (i.1 < k ∨ k + 2 ≤ i.1) →
      Disjoint {z | z ∈ P_jump.support}
        ({z | z ∈ (W.rayPrefixWalk i.1).support} ∪
          W.octWalkTube (octFrameWalk m k 0 _ _ _ hk hY hXfar hXout i)) := fun i hi ↦ by
    have hfr := W.disjoint_octFrameWalk_box (diagOff := 0) (hk := hk) (hY := hY)
      (hXfar := hXfar) (hXout := hXout) (B := B) (by omega) (by omega) (by omega) (by omega) hi
    have hfr_JP := hJP_tube le_rfl _ (hfr.trans Set.subset_union_left)
      (octFrameWalk_far_from_pt hy' hdiag' (by omega) (by omega) hi)
    have hyj_rk : y_j = k ∨ y_j = k + 1 := by
      rcases hroles with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
    rw [Set.disjoint_left]; intro z hz hfr_mem; have hi2 := i.2
    rcases hPj_mem z hz with h | h | h | h | h | h
    · exact Set.disjoint_left.mp (W.disjoint_rayPrefix_frame hyj_rk hi) h hfr_mem
    · exact Set.disjoint_left.mp
        (W.disjoint_cavity_octWalk_frame le_rfl wj_in (fun c hc ↦
          let h' := hcav_jin c hc
          ⟨h'.1, h'.2.elim Or.inl fun h'' ↦ Or.inr ⟨by omega, h''.2.1, h''.2.2⟩⟩) hi)
        h hfr_mem
    · rcases hfr_mem with hf1 | hf2
      · exact Set.disjoint_left.mp (W.disjoint_rayPrefixWalk_boxInt B (by omega)) hf1 h
      · exact (hfr hf2).2 (Or.inl h)
    · rcases hfr_mem with hf1 | hf2
      · exact Set.disjoint_left.mp (hJ_pref i) h hf1
      · exact Set.disjoint_left.mp hfr_JP.1 h hf2
    · rcases hfr_mem with hf1 | hf2
      · exact Set.disjoint_left.mp (hP_pref i) h hf1
      · exact Set.disjoint_left.mp hfr_JP.2 h hf2
    · exact Set.disjoint_left.mp
        (W.disjoint_cavity_octWalk_frame (by omega) wj_out (fun c hc ↦
          let h' := hcav_jout c hc
          ⟨h'.1, h'.2.elim Or.inl fun h'' ↦ Or.inr ⟨by omega, h''.2.1, h''.2.2⟩⟩) hi)
        h hfr_mem
  rcases hroles with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact W.hasWireSwap_of_frame_and_pair hUsed hk hY hXfar hXout P_pure P_jump
      hdisj_pj hPp_Used hPj_Used hPp_tail hPj_tail hPp_fr hPj_fr
  · exact W.hasWireSwap_of_frame_and_pair hUsed hk hY hXfar hXout P_jump P_pure
      (fun z h1 h2 ↦ hdisj_pj z h2 h1) hPj_Used hPp_Used hPj_tail hPp_tail hPj_fr hPp_fr

end SingleJumpFinish

section SingleJumpCases

variable {V : Type u} {G : SimpleGraph V}

/-- Case 1 (`B.xR < x'`) of `BrickWall.wireSwap_of_singleJump`. -/
private lemma wireSwap_of_singleJump_R (W : BrickWall G)
    {Used : Set V} (hUsed : Disjoint Used W.allVerts)
    {m k : ℕ} (hk : k + 1 < m) {B : BoxSpec}
    (hBw : B.xL + 6 ≤ B.xR) (hBh : B.yB + 6 ≤ B.yT)
    (hB_yB : m + 10 ≤ B.yB) (hB_diag : 2 * m + 10 ≤ B.xL - B.yT)
    {x' y' : ℕ} (hy' : m + 10 ≤ y') (hdiag' : y' + 2 * m + 10 ≤ x')
    (hR : B.xR < x')
    {a b w : V} (ha : a ∈ BrickWall.boxInt W B) (hb : b ∈ BrickWall.boxExt W B)
    (hw : w ∈ W.node x' y')
    (J : G.Walk a b)
    (hJ : ∀ z ∈ J.support, z = a ∨ z = b ∨
      (z ∉ W.octVerts ∧ z ∉ Used ∪ W.openRayPrefixes m))
    (P : G.Walk b w)
    (hP_ext : ∀ z ∈ P.support, z ∈ BrickWall.boxExt W B)
    (hP_near : ∀ z ∈ P.support, z ∈ W.nearNode x' y') :
    W.HasWireSwap Used m k hk := by
  have hBo := B.hoct
  let Y_high := max B.yT y' + 6
  let X_far := max (max B.xR x' + 6) (Y_high + 2 + 3 * m)
  let X_out := X_far + 4 + m
  have hY1 : B.yT + 6 ≤ Y_high := by dsimp [Y_high]; omega
  have hY2 : y' + 6 ≤ Y_high := by dsimp [Y_high]; omega
  have hXf1 : B.xR + 6 ≤ X_far := by dsimp [X_far]; omega
  have hXf2 : x' + 6 ≤ X_far := by dsimp [X_far]; omega
  have hXf3 : Y_high + 2 + 3 * m ≤ X_far := by dsimp [X_far]; omega
  have hXo : X_out = X_far + 4 + m := rfl
  let wp_in : octGridGraph.Walk (k, k) (B.xR - 1, B.yB) :=
    (octHoriz k k (B.xR - 1) le_rfl (by omega)).append
      (octVert (B.xR - 1) k B.yB (by omega) (by omega))
  let wp_out : octGridGraph.Walk (B.xR - 1, B.yT) (X_out, k + 1) :=
    (((((octVert (B.xR - 1) B.yT (B.yT + 2) (by omega) (by omega)).append
      (octHoriz (B.yT + 2) (B.xR - 1) ((B.yT + 2) + (2 * m + 2)) (by omega) (by omega))).append
      (octDiag (2 * m + 2) (B.yT + 2) Y_high (by omega))).append
      (octHoriz Y_high (Y_high + (2 * m + 2)) (X_far + 1) (by omega) (by omega))).append
      (octVert (X_far + 1) Y_high (k + 1) (by omega) (by omega))).append
      (octHoriz (k + 1) (X_far + 1) X_out (by omega) (by omega))
  let wj_in : octGridGraph.Walk (k + 1, k + 1) (B.xL + 2, B.yB) :=
    (octHoriz (k + 1) (k + 1) (B.xL + 2) le_rfl (by omega)).append
      (octVert (B.xL + 2) (k + 1) B.yB (by omega) (by omega))
  let wj_out : octGridGraph.Walk (x', y') (X_out, k) :=
    ((octHoriz y' x' X_far (by omega) (by omega)).append
      (octVert X_far y' k (by omega) (by omega))).append
      (octHoriz k X_far X_out (by omega) (by omega))
  have hpin : ∀ c ∈ wp_in.support,
      (c.2 = k ∧ k ≤ c.1 ∧ c.1 ≤ B.xR - 1) ∨
      (c.1 = B.xR - 1 ∧ k ≤ c.2 ∧ c.2 ≤ B.yB) := by
    intro c hc
    simp only [wp_in, Walk.mem_support_append_iff, mem_support_octHoriz, mem_support_octVert] at hc
    rcases hc with h | h
    · exact Or.inl ⟨h.1, by omega, by omega⟩
    · exact Or.inr ⟨h.1, by omega, by omega⟩
  have hpout : ∀ c ∈ wp_out.support,
      (c.1 = B.xR - 1 ∧ B.yT ≤ c.2 ∧ c.2 ≤ B.yT + 2) ∨
      (c.2 = B.yT + 2 ∧ (B.yT + 2) + (2 * m + 2) ≤ c.1 ∧ c.1 ≤ B.xR - 1) ∨
      (B.yT + 2 ≤ c.2 ∧ c.2 ≤ Y_high ∧
        c.2 + (2 * m + 2) ≤ c.1 ∧ c.1 ≤ c.2 + (2 * m + 3)) ∨
      (c.2 = Y_high ∧ Y_high + (2 * m + 2) ≤ c.1 ∧ c.1 ≤ X_far + 1) ∨
      (c.1 = X_far + 1 ∧ k + 1 ≤ c.2 ∧ c.2 ≤ Y_high) ∨
      (c.2 = k + 1 ∧ X_far + 1 ≤ c.1 ∧ c.1 ≤ X_out) := by
    intro c hc
    simp only [wp_out, Walk.mem_support_append_iff, mem_support_octHoriz,
      mem_support_octVert] at hc
    rcases hc with ((((h | h) | h) | h) | h) | h
    · exact Or.inl ⟨h.1, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨h.1, by omega, by omega⟩)
    · obtain ⟨h1, h2, h3⟩ := mem_support_octDiag (by omega) c h
      exact Or.inr (Or.inr (Or.inl ⟨h1, h2, by rcases h3 with h3 | ⟨_, h3⟩ <;> omega,
        by rcases h3 with h3 | ⟨_, h3⟩ <;> omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega, by omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, by omega, by omega⟩))))
  have hjin : ∀ c ∈ wj_in.support,
      (c.2 = k + 1 ∧ k + 1 ≤ c.1 ∧ c.1 ≤ B.xL + 2) ∨
      (c.1 = B.xL + 2 ∧ k + 1 ≤ c.2 ∧ c.2 ≤ B.yB) := by
    intro c hc
    simp only [wj_in, Walk.mem_support_append_iff, mem_support_octHoriz, mem_support_octVert] at hc
    rcases hc with h | h
    · exact Or.inl ⟨h.1, by omega, by omega⟩
    · exact Or.inr ⟨h.1, by omega, by omega⟩
  have hjout : ∀ c ∈ wj_out.support,
      (c.2 = y' ∧ x' ≤ c.1 ∧ c.1 ≤ X_far) ∨
      (c.1 = X_far ∧ k ≤ c.2 ∧ c.2 ≤ y') ∨
      (c.2 = k ∧ X_far ≤ c.1 ∧ c.1 ≤ X_out) := by
    intro c hc
    simp only [wj_out, Walk.mem_support_append_iff, mem_support_octHoriz,
      mem_support_octVert] at hc
    rcases hc with (h | h) | h
    · exact Or.inl ⟨h.1, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨h.1, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨h.1, by omega, by omega⟩)
  have hlo_uUp : W.lo (B.xR - 1) B.yB ≤ W.uUp B.xR B.yB := by
    have h1 := W.hi_lt_lo (show B.yB ≤ B.xR - 1 by omega) (show B.xR - 1 < B.xR by omega)
    have h2 := W.lo_le_hi (B.xR - 1) B.yB
    have h3 := (W.uUp_mem_window B.xR B.yB).1
    omega
  let Q_bot : G.Walk ((W.ray B.yB).1 (W.lo (B.xR - 1) B.yB))
      ((W.ray B.yB).1 (W.uUp B.xR B.yB)) := (W.ray B.yB).walkOfLe hlo_uUp
  let vB : V := (W.ray B.yB).1 (W.lo (B.xR - 1) B.yB)
  let vT : V := (W.ray B.yT).1 (W.lo (B.xR - 1) B.yT)
  let vE : V := (W.ray B.yB).1 (W.lo (B.xL + 2) B.yB)
  have hvB : vB ∈ W.node (B.xR - 1) B.yB := ⟨W.lo _ _, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩
  have hvT : vT ∈ W.node (B.xR - 1) B.yT := ⟨W.lo _ _, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩
  have hvE : vE ∈ W.node (B.xL + 2) B.yB := ⟨W.lo _ _, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩
  have hvT_s2 := W.node_subset_boxSideT B (by omega) (by omega) hvT
  obtain ⟨Q_cyc, hQ_cyc⟩ := W.exists_walk_boxCycle_avoid_side B 0
    ⟨BrickWall.boxSide_subset_boxCycle W B 1 (Or.inl (Or.inl rfl)), fun h0 ↦
      Set.disjoint_left.mp
        (BrickWall.boxSide_pairwise_disjoint W B (by decide : (1 : Fin 4) ≠ 0))
        (Or.inl (Or.inl rfl)) h0⟩
    ⟨BrickWall.boxSide_subset_boxCycle W B 2 hvT_s2, fun h0 ↦
      Set.disjoint_left.mp
        (BrickWall.boxSide_pairwise_disjoint W B (by decide : (2 : Fin 4) ≠ 0))
        hvT_s2 h0⟩
  let Q_pure : G.Walk vB vT := Q_bot.append Q_cyc
  have hQ_pure : ∀ z ∈ Q_pure.support,
      z ∈ BrickWall.boxCycle W B ∧ z ∉ W.node (B.xL + 2) B.yB := by
    intro z hz
    rw [Walk.mem_support_append_iff] at hz
    rcases hz with h1 | h2
    · obtain ⟨t, ht1, ht2, rfl⟩ := (W.ray B.yB).support_walkOfLe_subset hlo_uUp z h1
      refine ⟨?_, ?_⟩
      · rcases eq_or_lt_of_le ht2 with rfl | hlt
        · exact BrickWall.boxSide_subset_boxCycle W B 1 (Or.inl (Or.inl rfl))
        · have h1' := W.hi_lt_lo (show B.yB ≤ B.xL by omega) (show B.xL < B.xR - 1 by omega)
          have h2' := (W.uUp_mem_window B.xL B.yB).2
          exact BrickWall.boxSide_subset_boxCycle W B 0 ⟨t, ⟨by omega, hlt⟩, rfl⟩
      · rintro ⟨t', ⟨_, ht'2⟩, heq⟩
        have := (W.ray B.yB).injective heq
        have h1' := W.hi_lt_lo (show B.yB ≤ B.xL + 2 by omega) (show B.xL + 2 < B.xR - 1 by omega)
        omega
    · exact ⟨(hQ_cyc z h2).1, fun hN ↦
        (hQ_cyc z h2).2 (W.node_subset_boxSideB B (by omega) (by omega) hN)⟩
  obtain ⟨u, hu, Pe, hPe⟩ :=
    W.exists_walk_enter_boxInt_bot B (by omega) (by omega) (by omega) hvE
  refine singleJump_finish W hUsed hk hBw hBh hB_yB hB_diag hy' hdiag' ha hb hw J hJ P hP_ext
    hP_near rfl rfl rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (by omega)
    wp_in wp_out wj_in wj_out hvB hvT Q_pure hQ_pure hvE hu Pe hPe
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (W.octWalkTube_subset_boxExt_union_node B le_rfl wp_in (B.xR - 1, B.yB) fun c hc ↦ by
      rcases hpin c hc with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · by_cases hy : c.2 = B.yB
        · exact Or.inl (Prod.ext h.1 hy)
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))).trans
      (Set.union_subset_union_right _
        ((W.node_subset_boxSideB B (by omega) (by omega)).trans
          (BrickWall.boxSide_subset_boxCycle W B 0)))
  · exact (W.octWalkTube_subset_boxExt_union_node B (by omega) wp_out (B.xR - 1, B.yT)
      fun c hc ↦ by
        rcases hpout c hc with h | h | h | h | h | h
        · by_cases hy : c.2 = B.yT
          · exact Or.inl (Prod.ext h.1 hy)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inl (by omega)))).trans
      (Set.union_subset_union_right _
        ((W.node_subset_boxSideT B (by omega) (by omega)).trans
          (BrickWall.boxSide_subset_boxCycle W B 2)))
  · exact W.octWalkTube_subset_boxExt_union_node B le_rfl wj_in (B.xL + 2, B.yB) fun c hc ↦ by
      rcases hjin c hc with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · by_cases hy : c.2 = B.yB
        · exact Or.inl (Prod.ext h.1 hy)
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exact W.octWalkTube_subset_boxExt_of_outside B (by omega) wj_out fun c hc ↦ by
      rcases hjout c hc with h | h | h <;> exact Or.inr (Or.inl (by omega))
  · intro c hc; rcases hpin c hc with h | h
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inl (by omega)
  · intro c hc; rcases hpout c hc with h | h | h | h | h | h
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · by_contra h'; push Not at h'; omega
    · exact Or.inr (Or.inr (Or.inr (by omega)))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
  · intro c h1 h2; rcases hpin c h1 with h1 | h1 <;> rcases hjin c h2 with h2 | h2 <;> omega
  · intro c h1 h2; rcases hpin c h1 with h1 | h1 <;>
      rcases hjout c h2 with h2 | h2 | h2 <;> omega
  · intro c h1 h2; rcases hpout c h1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
      rcases hjin c h2 with h2 | h2 <;> omega
  · intro c h1 h2; rcases hpout c h1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
      rcases hjout c h2 with h2 | h2 | h2 <;> omega
  · intro hm; rcases hpin _ hm with h | h <;> omega
  · intro hm; rcases hpout _ hm with h | h | h | h | h | h <;> omega
  · intro hm; rcases hjin _ hm with h | h <;> omega
  · intro hm; rcases hjout _ hm with h | h | h <;> omega
  · intro c hc; rcases hpin c hc with h | h <;> omega
  · intro c hc; rcases hpout c hc with h | h | h | h | h | h <;> omega
  · intro c hc; rcases hjin c hc with h | h <;> omega
  · intro c hc; rcases hjout c hc with h | h | h <;> omega
  · intro c hc; rcases hpin c hc with h | h
    · exact ⟨by omega, Or.inl (by omega)⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
  · intro c hc; rcases hpout c hc with h | h | h | h | h | h
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inl (by omega)⟩
  · intro c hc; rcases hjin c hc with h | h
    · exact ⟨by omega, Or.inl (by omega)⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
  · intro c hc; rcases hjout c hc with h | h | h
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inl (by omega)⟩

/-- Case 2 (`B.xL ≤ x' ≤ B.xR ∧ y' < B.yB`) of `BrickWall.wireSwap_of_singleJump`. -/
private lemma wireSwap_of_singleJump_B (W : BrickWall G)
    {Used : Set V} (hUsed : Disjoint Used W.allVerts)
    {m k : ℕ} (hk : k + 1 < m) {B : BoxSpec}
    (hBw : B.xL + 6 ≤ B.xR) (hBh : B.yB + 6 ≤ B.yT)
    (hB_yB : m + 10 ≤ B.yB) (hB_diag : 2 * m + 10 ≤ B.xL - B.yT)
    {x' y' : ℕ} (hy' : m + 10 ≤ y') (hdiag' : y' + 2 * m + 10 ≤ x')
    (hxL : B.xL ≤ x') (hxR : x' ≤ B.xR) (hyB : y' < B.yB)
    {a b w : V} (ha : a ∈ BrickWall.boxInt W B) (hb : b ∈ BrickWall.boxExt W B)
    (hw : w ∈ W.node x' y')
    (J : G.Walk a b)
    (hJ : ∀ z ∈ J.support, z = a ∨ z = b ∨
      (z ∉ W.octVerts ∧ z ∉ Used ∪ W.openRayPrefixes m))
    (P : G.Walk b w)
    (hP_ext : ∀ z ∈ P.support, z ∈ BrickWall.boxExt W B)
    (hP_near : ∀ z ∈ P.support, z ∈ W.nearNode x' y') :
    W.HasWireSwap Used m k hk := by
  have hBo := B.hoct
  let Y_high := max B.yT y' + 6
  let X_far := max (max B.xR x' + 6) (Y_high + 2 + 3 * m)
  let X_out := X_far + 4 + m
  have hY_eq : Y_high = B.yT + 6 := by dsimp [Y_high]; omega
  have hXf1 : B.xR + 6 ≤ X_far := by dsimp [X_far]; omega
  have hXf2 : Y_high + 2 + 3 * m ≤ X_far := by dsimp [X_far]; omega
  have hXo : X_out = X_far + 4 + m := rfl
  let wp_in : octGridGraph.Walk (k, k) (B.xL, B.yB + 1) :=
    ((octHoriz k k (B.xL - 2) le_rfl (by omega)).append
      (octVert (B.xL - 2) k (B.yB + 1) (by omega) (by omega))).append
      (octHoriz (B.yB + 1) (B.xL - 2) B.xL (by omega) (by omega))
  let wp_out : octGridGraph.Walk (B.xR, B.yB + 1) (X_out, k + 1) :=
    ((((octHoriz (B.yB + 1) B.xR (B.xR + 2) (by omega) (by omega)).append
      (octVert (B.xR + 2) (B.yB + 1) Y_high (by omega) (by omega))).append
      (octHoriz Y_high (B.xR + 2) (X_far + 1) (by omega) (by omega))).append
      (octVert (X_far + 1) Y_high (k + 1) (by omega) (by omega))).append
      (octHoriz (k + 1) (X_far + 1) X_out (by omega) (by omega))
  let wj_in : octGridGraph.Walk (k + 1, k + 1) (B.xL + 2, B.yT) :=
    (((octHoriz (k + 1) (k + 1) (B.xL - 3) le_rfl (by omega)).append
      (octVert (B.xL - 3) (k + 1) (B.yT + 2) (by omega) (by omega))).append
      (octHoriz (B.yT + 2) (B.xL - 3) (B.xL + 2) (by omega) (by omega))).append
      (octVert (B.xL + 2) (B.yT + 2) B.yT (by omega) (by omega))
  let wj_out : octGridGraph.Walk (x', y') (X_out, k) :=
    (octVert x' y' k (by omega) (by omega)).append
      (octHoriz k x' X_out (by omega) (by omega))
  have hpin : ∀ c ∈ wp_in.support,
      (c.2 = k ∧ k ≤ c.1 ∧ c.1 ≤ B.xL - 2) ∨
      (c.1 = B.xL - 2 ∧ k ≤ c.2 ∧ c.2 ≤ B.yB + 1) ∨
      (c.2 = B.yB + 1 ∧ B.xL - 2 ≤ c.1 ∧ c.1 ≤ B.xL) := by
    intro c hc
    simp only [wp_in, Walk.mem_support_append_iff, mem_support_octHoriz, mem_support_octVert] at hc
    rcases hc with (h | h) | h
    · exact Or.inl ⟨h.1, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨h.1, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨h.1, by omega, by omega⟩)
  have hpout : ∀ c ∈ wp_out.support,
      (c.2 = B.yB + 1 ∧ B.xR ≤ c.1 ∧ c.1 ≤ B.xR + 2) ∨
      (c.1 = B.xR + 2 ∧ B.yB + 1 ≤ c.2 ∧ c.2 ≤ Y_high) ∨
      (c.2 = Y_high ∧ B.xR + 2 ≤ c.1 ∧ c.1 ≤ X_far + 1) ∨
      (c.1 = X_far + 1 ∧ k + 1 ≤ c.2 ∧ c.2 ≤ Y_high) ∨
      (c.2 = k + 1 ∧ X_far + 1 ≤ c.1 ∧ c.1 ≤ X_out) := by
    intro c hc
    simp only [wp_out, Walk.mem_support_append_iff, mem_support_octHoriz,
      mem_support_octVert] at hc
    rcases hc with (((h | h) | h) | h) | h
    · exact Or.inl ⟨h.1, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨h.1, by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, by omega, by omega⟩)))
  have hjin : ∀ c ∈ wj_in.support,
      (c.2 = k + 1 ∧ k + 1 ≤ c.1 ∧ c.1 ≤ B.xL - 3) ∨
      (c.1 = B.xL - 3 ∧ k + 1 ≤ c.2 ∧ c.2 ≤ B.yT + 2) ∨
      (c.2 = B.yT + 2 ∧ B.xL - 3 ≤ c.1 ∧ c.1 ≤ B.xL + 2) ∨
      (c.1 = B.xL + 2 ∧ B.yT ≤ c.2 ∧ c.2 ≤ B.yT + 2) := by
    intro c hc
    simp only [wj_in, Walk.mem_support_append_iff, mem_support_octHoriz, mem_support_octVert] at hc
    rcases hc with ((h | h) | h) | h
    · exact Or.inl ⟨h.1, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨h.1, by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.1, by omega, by omega⟩))
  have hjout : ∀ c ∈ wj_out.support,
      (c.1 = x' ∧ k ≤ c.2 ∧ c.2 ≤ y') ∨
      (c.2 = k ∧ x' ≤ c.1 ∧ c.1 ≤ X_out) := by
    intro c hc
    simp only [wj_out, Walk.mem_support_append_iff, mem_support_octHoriz,
      mem_support_octVert] at hc
    rcases hc with h | h
    · exact Or.inl ⟨h.1, by omega, by omega⟩
    · exact Or.inr ⟨h.1, by omega, by omega⟩
  let vL : V := (W.ray (B.yB + 1)).1 (W.lo B.xL (B.yB + 1))
  let vR : V := (W.ray (B.yB + 1)).1 (W.lo B.xR (B.yB + 1))
  let vE : V := (W.ray B.yT).1 (W.lo (B.xL + 2) B.yT)
  have hvL : vL ∈ W.node B.xL (B.yB + 1) := ⟨W.lo _ _, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩
  have hvR : vR ∈ W.node B.xR (B.yB + 1) := ⟨W.lo _ _, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩
  have hvE : vE ∈ W.node (B.xL + 2) B.yT := ⟨W.lo _ _, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩
  have hvL_s3 := W.node_subset_boxSideL B (by omega) (by omega) hvL
  have hvR_s1 := W.node_subset_boxSideR B (by omega) (by omega) hvR
  obtain ⟨Q_cyc, hQ_cyc⟩ := W.exists_walk_boxCycle_avoid_side B 2
    ⟨BrickWall.boxSide_subset_boxCycle W B 3 hvL_s3, fun h2 ↦
      Set.disjoint_left.mp
        (BrickWall.boxSide_pairwise_disjoint W B (by decide : (3 : Fin 4) ≠ 2))
        hvL_s3 h2⟩
    ⟨BrickWall.boxSide_subset_boxCycle W B 1 hvR_s1, fun h2 ↦
      Set.disjoint_left.mp
        (BrickWall.boxSide_pairwise_disjoint W B (by decide : (1 : Fin 4) ≠ 2))
        hvR_s1 h2⟩
  obtain ⟨u, hu, Pe, hPe⟩ :=
    W.exists_walk_enter_boxInt_top B (by omega) (by omega) (by omega) hvE
  refine singleJump_finish W hUsed hk hBw hBh hB_yB hB_diag hy' hdiag' ha hb hw J hJ P hP_ext
    hP_near rfl rfl rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (by omega)
    wp_in wp_out wj_in wj_out hvL hvR Q_cyc
    (fun z hz ↦ ⟨(hQ_cyc z hz).1, fun hN ↦
      (hQ_cyc z hz).2 (W.node_subset_boxSideT B (by omega) (by omega) hN)⟩)
    hvE hu Pe hPe ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (W.octWalkTube_subset_boxExt_union_node B le_rfl wp_in (B.xL, B.yB + 1) fun c hc ↦ by
      rcases hpin c hc with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · exact Or.inr (Or.inl (by omega))
      · by_cases hx : c.1 = B.xL
        · exact Or.inl (Prod.ext hx h.1)
        · exact Or.inr (Or.inl (by omega))).trans
      (Set.union_subset_union_right _
        ((W.node_subset_boxSideL B (by omega) (by omega)).trans
          (BrickWall.boxSide_subset_boxCycle W B 3)))
  · exact (W.octWalkTube_subset_boxExt_union_node B (by omega) wp_out (B.xR, B.yB + 1)
      fun c hc ↦ by
        rcases hpout c hc with h | h | h | h | h
        · by_cases hx : c.1 = B.xR
          · exact Or.inl (Prod.ext hx h.1)
          · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inl (by omega)))).trans
      (Set.union_subset_union_right _
        ((W.node_subset_boxSideR B (by omega) (by omega)).trans
          (BrickWall.boxSide_subset_boxCycle W B 1)))
  · exact W.octWalkTube_subset_boxExt_union_node B le_rfl wj_in (B.xL + 2, B.yT) fun c hc ↦ by
      rcases hjin c hc with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
      · by_cases hy : c.2 = B.yT
        · exact Or.inl (Prod.ext h.1 hy)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
  · exact W.octWalkTube_subset_boxExt_of_outside B (by omega) wj_out fun c hc ↦ by
      rcases hjout c hc with h | h <;> exact Or.inr (Or.inr (Or.inl (by omega)))
  · intro c hc; rcases hpin c hc with h | h | h
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  · intro c hc; rcases hpout c hc with h | h | h | h | h
    · exact Or.inr (Or.inr (Or.inr (by omega)))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inr (by omega)))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
  · intro c h1 h2; rcases hpin c h1 with h1 | h1 | h1 <;>
      rcases hjin c h2 with h2 | h2 | h2 | h2 <;> omega
  · intro c h1 h2; rcases hpin c h1 with h1 | h1 | h1 <;>
      rcases hjout c h2 with h2 | h2 <;> omega
  · intro c h1 h2; rcases hpout c h1 with h1 | h1 | h1 | h1 | h1 <;>
      rcases hjin c h2 with h2 | h2 | h2 | h2 <;> omega
  · intro c h1 h2; rcases hpout c h1 with h1 | h1 | h1 | h1 | h1 <;>
      rcases hjout c h2 with h2 | h2 <;> omega
  · intro hm; rcases hpin _ hm with h | h | h <;> omega
  · intro hm; rcases hpout _ hm with h | h | h | h | h <;> omega
  · intro hm; rcases hjin _ hm with h | h | h | h <;> omega
  · intro hm; rcases hjout _ hm with h | h <;> omega
  · intro c hc; rcases hpin c hc with h | h | h <;> omega
  · intro c hc; rcases hpout c hc with h | h | h | h | h <;> omega
  · intro c hc; rcases hjin c hc with h | h | h | h <;> omega
  · intro c hc; rcases hjout c hc with h | h <;> omega
  · intro c hc; rcases hpin c hc with h | h | h
    · exact ⟨by omega, Or.inl (by omega)⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
  · intro c hc; rcases hpout c hc with h | h | h | h | h
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inl (by omega)⟩
  · intro c hc; rcases hjin c hc with h | h | h | h
    · exact ⟨by omega, Or.inl (by omega)⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
  · intro c hc; rcases hjout c hc with h | h
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inl (by omega)⟩

/-- Case 3 (`B.xL ≤ x' ≤ B.xR ∧ B.yT < y'`) of `BrickWall.wireSwap_of_singleJump`. -/
private lemma wireSwap_of_singleJump_T (W : BrickWall G)
    {Used : Set V} (hUsed : Disjoint Used W.allVerts)
    {m k : ℕ} (hk : k + 1 < m) {B : BoxSpec}
    (hBw : B.xL + 6 ≤ B.xR) (hBh : B.yB + 6 ≤ B.yT)
    (hB_yB : m + 10 ≤ B.yB) (hB_diag : 2 * m + 10 ≤ B.xL - B.yT)
    {x' y' : ℕ} (hy' : m + 10 ≤ y') (hdiag' : y' + 2 * m + 10 ≤ x')
    (hxL : B.xL ≤ x') (hxR : x' ≤ B.xR) (hyT : B.yT < y')
    {a b w : V} (ha : a ∈ BrickWall.boxInt W B) (hb : b ∈ BrickWall.boxExt W B)
    (hw : w ∈ W.node x' y')
    (J : G.Walk a b)
    (hJ : ∀ z ∈ J.support, z = a ∨ z = b ∨
      (z ∉ W.octVerts ∧ z ∉ Used ∪ W.openRayPrefixes m))
    (P : G.Walk b w)
    (hP_ext : ∀ z ∈ P.support, z ∈ BrickWall.boxExt W B)
    (hP_near : ∀ z ∈ P.support, z ∈ W.nearNode x' y') :
    W.HasWireSwap Used m k hk := by
  have hBo := B.hoct
  let Y_high := max B.yT y' + 6
  let X_far := max (max B.xR x' + 6) (Y_high + 2 + 3 * m)
  let X_out := X_far + 4 + m
  have hY_eq : Y_high = y' + 6 := by dsimp [Y_high]; omega
  have hXf1 : B.xR + 6 ≤ X_far := by dsimp [X_far]; omega
  have hXf2 : Y_high + 2 + 3 * m ≤ X_far := by dsimp [X_far]; omega
  have hXo : X_out = X_far + 4 + m := rfl
  let wp_in : octGridGraph.Walk (k + 1, k + 1) (B.xL, B.yT - 1) :=
    ((octHoriz (k + 1) (k + 1) (B.xL - 2) le_rfl (by omega)).append
      (octVert (B.xL - 2) (k + 1) (B.yT - 1) (by omega) (by omega))).append
      (octHoriz (B.yT - 1) (B.xL - 2) B.xL (by omega) (by omega))
  let wp_out : octGridGraph.Walk (B.xR, B.yT - 1) (X_out, k) :=
    ((octHoriz (B.yT - 1) B.xR (B.xR + 2) (by omega) (by omega)).append
      (octVert (B.xR + 2) (B.yT - 1) k (by omega) (by omega))).append
      (octHoriz k (B.xR + 2) X_out (by omega) (by omega))
  let wj_in : octGridGraph.Walk (k, k) (B.xL + 2, B.yB) :=
    (octHoriz k k (B.xL + 2) le_rfl (by omega)).append
      (octVert (B.xL + 2) k B.yB (by omega) (by omega))
  let wj_out : octGridGraph.Walk (x', y') (X_out, k + 1) :=
    (((octVert x' y' Y_high (by omega) (by omega)).append
      (octHoriz Y_high x' (X_far + 1) (by omega) (by omega))).append
      (octVert (X_far + 1) Y_high (k + 1) (by omega) (by omega))).append
      (octHoriz (k + 1) (X_far + 1) X_out (by omega) (by omega))
  have hpin : ∀ c ∈ wp_in.support,
      (c.2 = k + 1 ∧ k + 1 ≤ c.1 ∧ c.1 ≤ B.xL - 2) ∨
      (c.1 = B.xL - 2 ∧ k + 1 ≤ c.2 ∧ c.2 ≤ B.yT - 1) ∨
      (c.2 = B.yT - 1 ∧ B.xL - 2 ≤ c.1 ∧ c.1 ≤ B.xL) := by
    intro c hc
    simp only [wp_in, Walk.mem_support_append_iff, mem_support_octHoriz, mem_support_octVert] at hc
    rcases hc with (h | h) | h
    · exact Or.inl ⟨h.1, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨h.1, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨h.1, by omega, by omega⟩)
  have hpout : ∀ c ∈ wp_out.support,
      (c.2 = B.yT - 1 ∧ B.xR ≤ c.1 ∧ c.1 ≤ B.xR + 2) ∨
      (c.1 = B.xR + 2 ∧ k ≤ c.2 ∧ c.2 ≤ B.yT - 1) ∨
      (c.2 = k ∧ B.xR + 2 ≤ c.1 ∧ c.1 ≤ X_out) := by
    intro c hc
    simp only [wp_out, Walk.mem_support_append_iff, mem_support_octHoriz,
      mem_support_octVert] at hc
    rcases hc with (h | h) | h
    · exact Or.inl ⟨h.1, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨h.1, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨h.1, by omega, by omega⟩)
  have hjin : ∀ c ∈ wj_in.support,
      (c.2 = k ∧ k ≤ c.1 ∧ c.1 ≤ B.xL + 2) ∨
      (c.1 = B.xL + 2 ∧ k ≤ c.2 ∧ c.2 ≤ B.yB) := by
    intro c hc
    simp only [wj_in, Walk.mem_support_append_iff, mem_support_octHoriz, mem_support_octVert] at hc
    rcases hc with h | h
    · exact Or.inl ⟨h.1, by omega, by omega⟩
    · exact Or.inr ⟨h.1, by omega, by omega⟩
  have hjout : ∀ c ∈ wj_out.support,
      (c.1 = x' ∧ y' ≤ c.2 ∧ c.2 ≤ Y_high) ∨
      (c.2 = Y_high ∧ x' ≤ c.1 ∧ c.1 ≤ X_far + 1) ∨
      (c.1 = X_far + 1 ∧ k + 1 ≤ c.2 ∧ c.2 ≤ Y_high) ∨
      (c.2 = k + 1 ∧ X_far + 1 ≤ c.1 ∧ c.1 ≤ X_out) := by
    intro c hc
    simp only [wj_out, Walk.mem_support_append_iff, mem_support_octHoriz,
      mem_support_octVert] at hc
    rcases hc with ((h | h) | h) | h
    · exact Or.inl ⟨h.1, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨h.1, by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.1, by omega, by omega⟩))
  let vL : V := (W.ray (B.yT - 1)).1 (W.lo B.xL (B.yT - 1))
  let vR : V := (W.ray (B.yT - 1)).1 (W.lo B.xR (B.yT - 1))
  let vE : V := (W.ray B.yB).1 (W.lo (B.xL + 2) B.yB)
  have hvL : vL ∈ W.node B.xL (B.yT - 1) := ⟨W.lo _ _, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩
  have hvR : vR ∈ W.node B.xR (B.yT - 1) := ⟨W.lo _ _, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩
  have hvE : vE ∈ W.node (B.xL + 2) B.yB := ⟨W.lo _ _, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩
  have hvL_s := W.node_subset_boxSideL B (by omega) (by omega) hvL
  have hvR_s := W.node_subset_boxSideR B (by omega) (by omega) hvR
  obtain ⟨Q_cyc, hQ_cyc⟩ := W.exists_walk_boxCycle_avoid_side B 0
    ⟨BrickWall.boxSide_subset_boxCycle W B 3 hvL_s, fun h0 ↦
      Set.disjoint_left.mp
        (BrickWall.boxSide_pairwise_disjoint W B (by decide : (3 : Fin 4) ≠ 0)) hvL_s h0⟩
    ⟨BrickWall.boxSide_subset_boxCycle W B 1 hvR_s, fun h0 ↦
      Set.disjoint_left.mp
        (BrickWall.boxSide_pairwise_disjoint W B (by decide : (1 : Fin 4) ≠ 0)) hvR_s h0⟩
  obtain ⟨u, hu, Pe, hPe⟩ :=
    W.exists_walk_enter_boxInt_bot B (by omega) (by omega) (by omega) hvE
  refine singleJump_finish W hUsed hk hBw hBh hB_yB hB_diag hy' hdiag' ha hb hw J hJ P hP_ext
    hP_near rfl rfl rfl (Or.inr ⟨rfl, rfl, rfl, rfl⟩) (by omega)
    wp_in wp_out wj_in wj_out hvL hvR Q_cyc
    (fun z hz ↦ ⟨(hQ_cyc z hz).1, fun hN ↦
      (hQ_cyc z hz).2 (W.node_subset_boxSideB B (by omega) (by omega) hN)⟩)
    hvE hu Pe hPe ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (W.octWalkTube_subset_boxExt_union_node B le_rfl wp_in (B.xL, B.yT - 1) fun c hc ↦ by
      rcases hpin c hc with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · exact Or.inr (Or.inl (by omega))
      · by_cases hx : c.1 = B.xL
        · exact Or.inl (Prod.ext hx h.1)
        · exact Or.inr (Or.inl (by omega))).trans
      (Set.union_subset_union_right _
        ((W.node_subset_boxSideL B (by omega) (by omega)).trans
          (BrickWall.boxSide_subset_boxCycle W B 3)))
  · exact (W.octWalkTube_subset_boxExt_union_node B (by omega) wp_out (B.xR, B.yT - 1)
      fun c hc ↦ by
        rcases hpout c hc with h | h | h
        · by_cases hx : c.1 = B.xR
          · exact Or.inl (Prod.ext hx h.1)
          · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inl (by omega)))).trans
      (Set.union_subset_union_right _
        ((W.node_subset_boxSideR B (by omega) (by omega)).trans
          (BrickWall.boxSide_subset_boxCycle W B 1)))
  · exact W.octWalkTube_subset_boxExt_union_node B le_rfl wj_in (B.xL + 2, B.yB) fun c hc ↦ by
      rcases hjin c hc with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · by_cases hy : c.2 = B.yB
        · exact Or.inl (Prod.ext h.1 hy)
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exact W.octWalkTube_subset_boxExt_of_outside B (by omega) wj_out fun c hc ↦ by
      rcases hjout c hc with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (by omega)))
      · exact Or.inr (Or.inr (Or.inr (by omega)))
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inl (by omega))
  · intro c hc; rcases hpin c hc with h | h | h
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (Or.inl (by omega)))
  · intro c hc; rcases hpout c hc with h | h | h
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
  · intro c h1 h2; rcases hpin c h1 with h1 | h1 | h1 <;>
      rcases hjin c h2 with h2 | h2 <;> omega
  · intro c h1 h2; rcases hpin c h1 with h1 | h1 | h1 <;>
      rcases hjout c h2 with h2 | h2 | h2 | h2 <;> omega
  · intro c h1 h2; rcases hpout c h1 with h1 | h1 | h1 <;>
      rcases hjin c h2 with h2 | h2 <;> omega
  · intro c h1 h2; rcases hpout c h1 with h1 | h1 | h1 <;>
      rcases hjout c h2 with h2 | h2 | h2 | h2 <;> omega
  · intro hm; rcases hpin _ hm with h | h | h <;> omega
  · intro hm; rcases hpout _ hm with h | h | h <;> omega
  · intro hm; rcases hjin _ hm with h | h <;> omega
  · intro hm; rcases hjout _ hm with h | h | h | h <;> omega
  · intro c hc; rcases hpin c hc with h | h | h <;> omega
  · intro c hc; rcases hpout c hc with h | h | h <;> omega
  · intro c hc; rcases hjin c hc with h | h <;> omega
  · intro c hc; rcases hjout c hc with h | h | h | h <;> omega
  · intro c hc; rcases hpin c hc with h | h | h
    · exact ⟨by omega, Or.inl (by omega)⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
  · intro c hc; rcases hpout c hc with h | h | h
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inl (by omega)⟩
  · intro c hc; rcases hjin c hc with h | h
    · exact ⟨by omega, Or.inl (by omega)⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
  · intro c hc; rcases hjout c hc with h | h | h | h
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inl (by omega)⟩

/-- Case 4 (`x' < B.xL`) of `BrickWall.wireSwap_of_singleJump`. -/
private lemma wireSwap_of_singleJump_L (W : BrickWall G)
    {Used : Set V} (hUsed : Disjoint Used W.allVerts)
    {m k : ℕ} (hk : k + 1 < m) {B : BoxSpec}
    (hBw : B.xL + 6 ≤ B.xR) (hBh : B.yB + 6 ≤ B.yT)
    (hB_yB : m + 10 ≤ B.yB) (hB_diag : 2 * m + 10 ≤ B.xL - B.yT)
    {x' y' : ℕ} (hy' : m + 10 ≤ y') (hdiag' : y' + 2 * m + 10 ≤ x')
    (hxL : x' < B.xL)
    {a b w : V} (ha : a ∈ BrickWall.boxInt W B) (hb : b ∈ BrickWall.boxExt W B)
    (hw : w ∈ W.node x' y')
    (J : G.Walk a b)
    (hJ : ∀ z ∈ J.support, z = a ∨ z = b ∨
      (z ∉ W.octVerts ∧ z ∉ Used ∪ W.openRayPrefixes m))
    (P : G.Walk b w)
    (hP_ext : ∀ z ∈ P.support, z ∈ BrickWall.boxExt W B)
    (hP_near : ∀ z ∈ P.support, z ∈ W.nearNode x' y') :
    W.HasWireSwap Used m k hk := by
  have hBo := B.hoct
  let Y_high := max B.yT y' + 6
  let X_far := max (max B.xR x' + 6) (Y_high + 2 + 3 * m)
  let X_out := X_far + 4 + m
  have hY1 : B.yT + 6 ≤ Y_high := by dsimp [Y_high]; omega
  have hY2 : y' + 6 ≤ Y_high := by dsimp [Y_high]; omega
  have hXf1 : B.xR + 6 ≤ X_far := by dsimp [X_far]; omega
  have hXf2 : x' + 6 ≤ X_far := by dsimp [X_far]; omega
  have hXf3 : Y_high + 2 + 3 * m ≤ X_far := by dsimp [X_far]; omega
  have hXo : X_out = X_far + 4 + m := rfl
  let wp_in : octGridGraph.Walk (k + 1, k + 1) (B.xL + 1, B.yB) :=
    (octHoriz (k + 1) (k + 1) (B.xL + 1) le_rfl (by omega)).append
      (octVert (B.xL + 1) (k + 1) B.yB (by omega) (by omega))
  let wp_out : octGridGraph.Walk (B.xR, B.yB + 1) (X_out, k) :=
    ((octHoriz (B.yB + 1) B.xR (B.xR + 2) (by omega) (by omega)).append
      (octVert (B.xR + 2) (B.yB + 1) k (by omega) (by omega))).append
      (octHoriz k (B.xR + 2) X_out (by omega) (by omega))
  let wj_in : octGridGraph.Walk (k, k) (B.xL + 3, B.yB) :=
    (octHoriz k k (B.xL + 3) le_rfl (by omega)).append
      (octVert (B.xL + 3) k B.yB (by omega) (by omega))
  let wj_out : octGridGraph.Walk (x', y') (X_out, k + 1) :=
    ((((octHoriz y' x' (y' + (2 * m + 2)) (by omega) (by omega)).append
      (octDiag (2 * m + 2) y' Y_high (by omega))).append
      (octHoriz Y_high (Y_high + (2 * m + 2)) (X_far + 1) (by omega) (by omega))).append
      (octVert (X_far + 1) Y_high (k + 1) (by omega) (by omega))).append
      (octHoriz (k + 1) (X_far + 1) X_out (by omega) (by omega))
  have hpin : ∀ c ∈ wp_in.support,
      (c.2 = k + 1 ∧ k + 1 ≤ c.1 ∧ c.1 ≤ B.xL + 1) ∨
      (c.1 = B.xL + 1 ∧ k + 1 ≤ c.2 ∧ c.2 ≤ B.yB) := by
    intro c hc
    simp only [wp_in, Walk.mem_support_append_iff, mem_support_octHoriz, mem_support_octVert] at hc
    rcases hc with h | h
    · exact Or.inl ⟨h.1, by omega, by omega⟩
    · exact Or.inr ⟨h.1, by omega, by omega⟩
  have hpout : ∀ c ∈ wp_out.support,
      (c.2 = B.yB + 1 ∧ B.xR ≤ c.1 ∧ c.1 ≤ B.xR + 2) ∨
      (c.1 = B.xR + 2 ∧ k ≤ c.2 ∧ c.2 ≤ B.yB + 1) ∨
      (c.2 = k ∧ B.xR + 2 ≤ c.1 ∧ c.1 ≤ X_out) := by
    intro c hc
    simp only [wp_out, Walk.mem_support_append_iff, mem_support_octHoriz,
      mem_support_octVert] at hc
    rcases hc with (h | h) | h
    · exact Or.inl ⟨h.1, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨h.1, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨h.1, by omega, by omega⟩)
  have hjin : ∀ c ∈ wj_in.support,
      (c.2 = k ∧ k ≤ c.1 ∧ c.1 ≤ B.xL + 3) ∨
      (c.1 = B.xL + 3 ∧ k ≤ c.2 ∧ c.2 ≤ B.yB) := by
    intro c hc
    simp only [wj_in, Walk.mem_support_append_iff, mem_support_octHoriz, mem_support_octVert] at hc
    rcases hc with h | h
    · exact Or.inl ⟨h.1, by omega, by omega⟩
    · exact Or.inr ⟨h.1, by omega, by omega⟩
  have hjout : ∀ c ∈ wj_out.support,
      (c.2 = y' ∧ y' + (2 * m + 2) ≤ c.1 ∧ c.1 ≤ x') ∨
      (y' ≤ c.2 ∧ c.2 ≤ Y_high ∧
        c.2 + (2 * m + 2) ≤ c.1 ∧ c.1 ≤ c.2 + (2 * m + 3)) ∨
      (c.2 = Y_high ∧ Y_high + (2 * m + 2) ≤ c.1 ∧ c.1 ≤ X_far + 1) ∨
      (c.1 = X_far + 1 ∧ k + 1 ≤ c.2 ∧ c.2 ≤ Y_high) ∨
      (c.2 = k + 1 ∧ X_far + 1 ≤ c.1 ∧ c.1 ≤ X_out) := by
    intro c hc
    simp only [wj_out, Walk.mem_support_append_iff, mem_support_octHoriz,
      mem_support_octVert] at hc
    rcases hc with (((h | h) | h) | h) | h
    · exact Or.inl ⟨h.1, by omega, by omega⟩
    · obtain ⟨h1, h2, h3⟩ := mem_support_octDiag (by omega) c h
      exact Or.inr (Or.inl ⟨h1, h2, by rcases h3 with h3 | ⟨_, h3⟩ <;> omega,
        by rcases h3 with h3 | ⟨_, h3⟩ <;> omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, by omega, by omega⟩)))
  have huUp_lo : W.uUp B.xL B.yB ≤ W.lo (B.xL + 1) B.yB := by
    have h1 := (W.uUp_mem_window B.xL B.yB).2
    have h2 := W.hi_lt_lo (show B.yB ≤ B.xL by omega) (by omega : B.xL < B.xL + 1)
    omega
  let Q_bot : G.Walk ((W.ray B.yB).1 (W.lo (B.xL + 1) B.yB))
      ((W.ray B.yB).1 (W.uUp B.xL B.yB)) := ((W.ray B.yB).walkOfLe huUp_lo).reverse
  obtain ⟨vL, hvL_side, hadjL⟩ := W.exists_adj_uUp_left_boxSideL B
  let vIn : V := (W.ray B.yB).1 (W.lo (B.xL + 1) B.yB)
  let vR : V := (W.ray (B.yB + 1)).1 (W.lo B.xR (B.yB + 1))
  let vE : V := (W.ray B.yB).1 (W.lo (B.xL + 3) B.yB)
  have hvIn : vIn ∈ W.node (B.xL + 1) B.yB := ⟨W.lo _ _, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩
  have hvR : vR ∈ W.node B.xR (B.yB + 1) := ⟨W.lo _ _, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩
  have hvE : vE ∈ W.node (B.xL + 3) B.yB := ⟨W.lo _ _, ⟨le_rfl, W.lo_le_hi _ _⟩, rfl⟩
  have hvR_s := W.node_subset_boxSideR B (by omega) (by omega) hvR
  obtain ⟨Q_cyc, hQ_cyc⟩ := W.exists_walk_boxCycle_avoid_side B 0
    ⟨BrickWall.boxSide_subset_boxCycle W B 3 hvL_side, fun h0 ↦
      Set.disjoint_left.mp
        (BrickWall.boxSide_pairwise_disjoint W B (by decide : (3 : Fin 4) ≠ 0))
        hvL_side h0⟩
    ⟨BrickWall.boxSide_subset_boxCycle W B 1 hvR_s, fun h0 ↦
      Set.disjoint_left.mp
        (BrickWall.boxSide_pairwise_disjoint W B (by decide : (1 : Fin 4) ≠ 0))
        hvR_s h0⟩
  let Q_pure : G.Walk vIn vR := Q_bot.append (Walk.cons hadjL Q_cyc)
  have hQ_pure : ∀ z ∈ Q_pure.support,
      z ∈ BrickWall.boxCycle W B ∧ z ∉ W.node (B.xL + 3) B.yB := by
    intro z hz
    simp only [Q_pure, Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hz
    rcases hz with h1 | rfl | h2
    · rw [Walk.support_reverse, List.mem_reverse] at h1
      obtain ⟨t, ht1, ht2, rfl⟩ := (W.ray B.yB).support_walkOfLe_subset huUp_lo z h1
      have hlo1 := W.lo_le_hi (B.xL + 1) B.yB
      have hhi13 := W.hi_lt_lo (show B.yB ≤ B.xL + 1 by omega) (by omega : B.xL + 1 < B.xL + 3)
      have hhi1R := W.hi_lt_lo (show B.yB ≤ B.xL + 1 by omega) (by omega : B.xL + 1 < B.xR)
      have huR := (W.uUp_mem_window B.xR B.yB).1
      refine ⟨BrickWall.boxSide_subset_boxCycle W B 0 ⟨t, ⟨ht1, by omega⟩, rfl⟩, ?_⟩
      rintro ⟨t', ⟨ht'1, _⟩, heq⟩
      have := (W.ray B.yB).injective heq; omega
    · have hlo1 := W.lo_le_hi (B.xL + 1) B.yB
      have hhi13 := W.hi_lt_lo (show B.yB ≤ B.xL + 1 by omega) (by omega : B.xL + 1 < B.xL + 3)
      have hhi1R := W.hi_lt_lo (show B.yB ≤ B.xL + 1 by omega) (by omega : B.xL + 1 < B.xR)
      have huR := (W.uUp_mem_window B.xR B.yB).1
      refine ⟨BrickWall.boxSide_subset_boxCycle W B 0
        ⟨W.uUp B.xL B.yB, ⟨le_rfl, by omega⟩, rfl⟩, ?_⟩
      rintro ⟨t', ⟨ht'1, _⟩, heq⟩
      have := (W.ray B.yB).injective heq; omega
    · exact ⟨(hQ_cyc z h2).1, fun hN ↦
        (hQ_cyc z h2).2 (W.node_subset_boxSideB B (by omega) (by omega) hN)⟩
  obtain ⟨u, hu, Pe, hPe⟩ :=
    W.exists_walk_enter_boxInt_bot B (by omega) (by omega) (by omega) hvE
  refine singleJump_finish W hUsed hk hBw hBh hB_yB hB_diag hy' hdiag' ha hb hw J hJ P hP_ext
    hP_near rfl rfl rfl (Or.inr ⟨rfl, rfl, rfl, rfl⟩) (by omega)
    wp_in wp_out wj_in wj_out hvIn hvR Q_pure hQ_pure hvE hu Pe hPe
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (W.octWalkTube_subset_boxExt_union_node B le_rfl wp_in (B.xL + 1, B.yB) fun c hc ↦ by
      rcases hpin c hc with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · by_cases hy : c.2 = B.yB
        · exact Or.inl (Prod.ext h.1 hy)
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))).trans
      (Set.union_subset_union_right _
        ((W.node_subset_boxSideB B (by omega) (by omega)).trans
          (BrickWall.boxSide_subset_boxCycle W B 0)))
  · exact (W.octWalkTube_subset_boxExt_union_node B (by omega) wp_out (B.xR, B.yB + 1)
      fun c hc ↦ by
        rcases hpout c hc with h | h | h
        · by_cases hx : c.1 = B.xR
          · exact Or.inl (Prod.ext hx h.1)
          · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inl (by omega)))).trans
      (Set.union_subset_union_right _
        ((W.node_subset_boxSideR B (by omega) (by omega)).trans
          (BrickWall.boxSide_subset_boxCycle W B 1)))
  · exact W.octWalkTube_subset_boxExt_union_node B le_rfl wj_in (B.xL + 3, B.yB) fun c hc ↦ by
      rcases hjin c hc with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · by_cases hy : c.2 = B.yB
        · exact Or.inl (Prod.ext h.1 hy)
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exact W.octWalkTube_subset_boxExt_of_outside B (by omega) wj_out fun c hc ↦ by
      rcases hjout c hc with h | h | h | h | h
      · exact Or.inl (by omega)
      · by_cases hy : B.yT < c.2
        · exact Or.inr (Or.inr (Or.inr hy))
        · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inr (by omega)))
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inl (by omega))
  · intro c hc; rcases hpin c hc with h | h
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inl (by omega))
  · intro c hc; rcases hpout c hc with h | h | h
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
  · intro c h1 h2; rcases hpin c h1 with h1 | h1 <;>
      rcases hjin c h2 with h2 | h2 <;> omega
  · intro c h1 h2; rcases hpin c h1 with h1 | h1 <;>
      rcases hjout c h2 with h2 | h2 | h2 | h2 | h2 <;> omega
  · intro c h1 h2; rcases hpout c h1 with h1 | h1 | h1 <;>
      rcases hjin c h2 with h2 | h2 <;> omega
  · intro c h1 h2; rcases hpout c h1 with h1 | h1 | h1 <;>
      rcases hjout c h2 with h2 | h2 | h2 | h2 | h2 <;> omega
  · intro hm; rcases hpin _ hm with h | h <;> omega
  · intro hm; rcases hpout _ hm with h | h | h <;> omega
  · intro hm; rcases hjin _ hm with h | h <;> omega
  · intro hm; rcases hjout _ hm with h | h | h | h | h <;> omega
  · intro c hc; rcases hpin c hc with h | h <;> omega
  · intro c hc; rcases hpout c hc with h | h | h <;> omega
  · intro c hc; rcases hjin c hc with h | h <;> omega
  · intro c hc; rcases hjout c hc with h | h | h | h | h <;> omega
  · intro c hc; rcases hpin c hc with h | h
    · exact ⟨by omega, Or.inl (by omega)⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
  · intro c hc; rcases hpout c hc with h | h | h
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inl (by omega)⟩
  · intro c hc; rcases hjin c hc with h | h
    · exact ⟨by omega, Or.inl (by omega)⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
  · intro c hc; rcases hjout c hc with h | h | h | h | h
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inl (by omega)⟩

/-- A single exterior jump `J : G.Walk a b` from `BrickWall.boxInt W B` to `BrickWall.boxExt W B`,
followed by a local push-out `P : G.Walk b w` inside `BrickWall.boxExt W B ∩ W.nearNode x' y'` to
an exterior node `(x', y')` in the interior region `{y' ≥ m + 10, x' - y' ≥ 2 * m + 10}`,
realizes an adjacent wire swap of wires `k` and `k + 1`. -/
theorem BrickWall.wireSwap_of_singleJump (W : BrickWall G)
    {Used : Set V} (hUsed : Disjoint Used W.allVerts)
    {m k : ℕ} (hk : k + 1 < m) {B : BoxSpec}
    (hBw : B.xL + 6 ≤ B.xR) (hBh : B.yB + 6 ≤ B.yT)
    (hB_yB : m + 10 ≤ B.yB) (hB_diag : 2 * m + 10 ≤ B.xL - B.yT)
    {x' y' : ℕ} (hy' : m + 10 ≤ y') (hdiag' : y' + 2 * m + 10 ≤ x')
    (hout : x' < B.xL ∨ B.xR < x' ∨ y' < B.yB ∨ B.yT < y')
    {a b w : V} (ha : a ∈ BrickWall.boxInt W B) (hb : b ∈ BrickWall.boxExt W B)
    (hw : w ∈ W.node x' y')
    (J : G.Walk a b)
    (hJ : ∀ z ∈ J.support, z = a ∨ z = b ∨
      (z ∉ W.octVerts ∧ z ∉ Used ∪ W.openRayPrefixes m))
    (P : G.Walk b w)
    (hP_ext : ∀ z ∈ P.support, z ∈ BrickWall.boxExt W B)
    (hP_near : ∀ z ∈ P.support, z ∈ W.nearNode x' y') :
    W.HasWireSwap Used m k hk := by
  by_cases hR : B.xR < x'
  · exact wireSwap_of_singleJump_R W hUsed hk hBw hBh hB_yB hB_diag hy' hdiag' hR ha hb hw J hJ P
      hP_ext hP_near
  · by_cases hL : x' < B.xL
    · exact wireSwap_of_singleJump_L W hUsed hk hBw hBh hB_yB hB_diag hy' hdiag' hL ha hb hw J
        hJ P hP_ext hP_near
    · have hxL : B.xL ≤ x' := by omega
      have hxR : x' ≤ B.xR := by omega
      rcases hout with h | h | hB | hT
      · exact absurd h hL
      · exact absurd h hR
      · exact wireSwap_of_singleJump_B W hUsed hk hBw hBh hB_yB hB_diag hy' hdiag' hxL hxR hB
          ha hb hw J hJ P hP_ext hP_near
      · exact wireSwap_of_singleJump_T W hUsed hk hBw hBh hB_yB hB_diag hy' hdiag' hxL hxR hT
          ha hb hw J hJ P hP_ext hP_near

end SingleJumpCases

end SimpleGraph
