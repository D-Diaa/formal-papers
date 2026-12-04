module

public import PaperLib.Combinatorics.GraphMinor.ThomassenWallSwap

/-!
# Thomassen's Quasi-4-Connected Planar or Infinite-Clique-Minor Dichotomy

Assembles the `K_∞` minor from a `BrickWall G` in a locally finite, quasi-transitive,
quasi-4-connected, non-Wagner-planar graph via monotone stage expansion (`spawn_wire`,
`touch_adjacent`, `swap_adjacent`, `bubble_down`), and combines with
`hasInfiniteCliqueMinor_or_exists_brickWall_of_isThick` to prove
`thomassen_isWagnerPlanar_or_hasInfiniteCliqueMinor_of_isQuasiFourConnected_aux`.
-/

@[expose] public section

namespace SimpleGraph

universe u

section DichotomyHelpers

variable {V : Type u} {G : SimpleGraph V}

private lemma connected_induce_union_adj_walk {S : Set V} (hS : (G.induce S).Connected)
    {u a b : V} (hu : u ∈ S) (hadj : G.Adj u a) (P : G.Walk a b) :
    (G.induce (S ∪ {z | z ∈ P.support})).Connected := by
  classical
  refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨u, Or.inl hu⟩⟩⟩
  have hreach : ∀ x : {v // v ∈ S ∪ {z | z ∈ P.support}},
      (G.induce (S ∪ {z | z ∈ P.support})).Reachable x ⟨u, Or.inl hu⟩ := by
    intro x
    rcases x.2 with hxS | hxP
    · obtain ⟨p⟩ := hS ⟨x.1, hxS⟩ ⟨u, hu⟩
      let ι : G.induce S →g G.induce (S ∪ {z | z ∈ P.support}) :=
        { toFun := fun v ↦ ⟨v.1, Or.inl v.2⟩, map_rel' := id }
      exact ⟨p.map ι⟩
    · let q : G.Walk x.1 u :=
        (P.takeUntil x.1 hxP).reverse.append (Walk.cons hadj.symm Walk.nil)
      refine ⟨liftWalkInduce q fun z hz ↦ ?_⟩
      simp only [q, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse,
        Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with h1 | rfl | rfl
      · exact Or.inr (Walk.support_takeUntil_subset_support P hxP h1)
      · exact Or.inr (Walk.start_mem_support P)
      · exact Or.inl hu
  exact (hreach x).trans (hreach y).symm

private lemma connected_induce_union_adj_set {S T : Set V}
    (hS : (G.induce S).Connected) (hT : (G.induce T).Connected)
    {u v : V} (hu : u ∈ S) (hv : v ∈ T) (hadj : G.Adj u v) :
    (G.induce (S ∪ T)).Connected := by
  refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨u, Or.inl hu⟩⟩⟩
  have hreach : ∀ x : {w // w ∈ S ∪ T},
      (G.induce (S ∪ T)).Reachable x ⟨u, Or.inl hu⟩ := by
    intro x
    rcases x.2 with hxS | hxT
    · obtain ⟨p⟩ := hS ⟨x.1, hxS⟩ ⟨u, hu⟩
      let ι : G.induce S →g G.induce (S ∪ T) :=
        { toFun := fun w ↦ ⟨w.1, Or.inl w.2⟩, map_rel' := id }
      exact ⟨p.map ι⟩
    · obtain ⟨p⟩ := hT ⟨x.1, hxT⟩ ⟨v, hv⟩
      let ι : G.induce T →g G.induce (S ∪ T) :=
        { toFun := fun w ↦ ⟨w.1, Or.inr w.2⟩, map_rel' := id }
      exact ⟨(p.map ι).concat hadj.symm⟩
  exact (hreach x).trans (hreach y).symm

private lemma connected_induce_union_mem_walk {S : Set V} (hS : (G.induce S).Connected)
    {a b : V} (ha : a ∈ S) (P : G.Walk a b) :
    (G.induce (S ∪ {z | z ∈ P.support})).Connected := by
  classical
  refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨a, Or.inl ha⟩⟩⟩
  have hreach : ∀ x : {v // v ∈ S ∪ {z | z ∈ P.support}},
      (G.induce (S ∪ {z | z ∈ P.support})).Reachable x ⟨a, Or.inl ha⟩ := by
    intro x
    rcases x.2 with hxS | hxP
    · obtain ⟨p⟩ := hS ⟨x.1, hxS⟩ ⟨a, ha⟩
      let ι : G.induce S →g G.induce (S ∪ {z | z ∈ P.support}) :=
        { toFun := fun v ↦ ⟨v.1, Or.inl v.2⟩, map_rel' := id }
      exact ⟨p.map ι⟩
    · let q : G.Walk x.1 a := (P.takeUntil x.1 hxP).reverse
      refine ⟨liftWalkInduce q fun z hz ↦ ?_⟩
      rw [Walk.support_reverse, List.mem_reverse] at hz
      exact Or.inr (Walk.support_takeUntil_subset_support P hxP hz)
  exact (hreach x).trans (hreach y).symm

private lemma shift_vert_support (W : BrickWall G) {X₁ : ℕ} (hX₁ : 1 ≤ X₁)
    {x' y' : ℕ} (hy' : y' < x') :
    ((W.shift X₁ hX₁).vert x' y' hy').support = (W.vert (X₁ + x') y' (by omega)).support :=
  Walk.support_copy _ _ _

private lemma shift_allVerts_subset (W : BrickWall G) {X₁ : ℕ} (hX₁ : 1 ≤ X₁) :
    (W.shift X₁ hX₁).allVerts ⊆ W.allVerts := by
  rintro z (hR | hV)
  · left
    simp only [Set.mem_iUnion] at hR ⊢
    obtain ⟨y, k, hk⟩ := hR
    exact ⟨y, W.shiftOff X₁ y + k, hk⟩
  · right
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hV ⊢
    obtain ⟨x, y, hy, hz⟩ := hV
    rw [shift_vert_support] at hz
    exact ⟨X₁ + x, y, by omega, hz⟩

private lemma shiftOff_eq_lo_of_lt (W : BrickWall G) {X₁ y : ℕ} (hy : y < X₁) :
    W.shiftOff X₁ y = W.lo (X₁ + y) y :=
  ite_eq_left_iff.mpr fun h ↦ (h hy).elim

private lemma ray_lt_shiftOff_not_mem_shift_allVerts (W : BrickWall G) {X₁ : ℕ}
    (hX₁ : 1 ≤ X₁) {y t : ℕ} (ht : t < W.shiftOff X₁ y) :
    (W.ray y).1 t ∉ (W.shift X₁ hX₁).allVerts := by
  rintro (hR | hV)
  · simp only [Set.mem_iUnion] at hR
    obtain ⟨y', k, hk⟩ := hR
    change (W.ray y').1 (W.shiftOff X₁ y' + k) = (W.ray y).1 t at hk
    by_cases hy : y' = y
    · subst hy
      have := (W.ray y').injective hk
      omega
    · exact Set.disjoint_left.mp (W.ray_disjoint hy)
        ⟨W.shiftOff X₁ y' + k, rfl⟩ ⟨t, hk.symm⟩
  · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hV
    obtain ⟨x', y', hy', hz⟩ := hV
    rw [shift_vert_support] at hz
    by_cases h1 : (W.ray y).1 t = (W.ray y').1 (W.uUp (X₁ + x') y')
    · by_cases hy : y = y'
      · subst hy
        have heq := (W.ray y).injective h1
        have hlo := W.shiftOff_le_lo X₁ (show y ≤ x' by omega)
        have hu := (W.uUp_mem_window (X₁ + x') y).1
        omega
      · exact Set.disjoint_left.mp (W.ray_disjoint hy) ⟨t, rfl⟩ ⟨_, h1.symm⟩
    · by_cases h2 : (W.ray y).1 t = (W.ray (y' + 1)).1 (W.uDown (X₁ + x') (y' + 1))
      · by_cases hy : y = y' + 1
        · subst hy
          have heq := (W.ray (y' + 1)).injective h2
          have hlo := W.shiftOff_le_lo X₁ (show y' + 1 ≤ x' by omega)
          have hd := (W.uDown_mem_window (X₁ + x') (y' + 1)).1
          omega
        · exact Set.disjoint_left.mp (W.ray_disjoint hy) ⟨t, rfl⟩ ⟨_, h2.symm⟩
      · exact W.vert_int_disjoint_ray (X₁ + x') y' (by omega) _ hz h1 h2 y ⟨t, rfl⟩

private lemma ray_adj_shift_zero (W : BrickWall G) {X₁ y : ℕ}
    (hX₁ : 1 ≤ X₁) (hy : y < X₁) :
    G.Adj ((W.ray y).1 (W.shiftOff X₁ y - 1)) (((W.shift X₁ hX₁).ray y).1 0) := by
  have hpos := W.shiftOff_pos hy
  have h := (W.ray y).adj (W.shiftOff X₁ y - 1)
  have heq : W.shiftOff X₁ y - 1 + 1 = W.shiftOff X₁ y + 0 := by omega
  change G.Adj ((W.ray y).1 (W.shiftOff X₁ y - 1)) ((W.ray y).1 (W.shiftOff X₁ y + 0))
  simpa only [heq] using h

private lemma walk_init_of_isPath {a b : V} (p : G.Walk a b) (hp : p.IsPath) (hne : a ≠ b) :
    ∃ (v : V) (q : G.Walk a v),
      G.Adj v b ∧ ∀ z ∈ q.support, z ∈ p.support ∧ z ≠ b := by
  have hpath := hp.reverse
  have hsub : ∀ z ∈ p.reverse.support, z ∈ p.support := fun z hz ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at hz; exact hz
  generalize hrev : p.reverse = rev at hpath hsub
  cases rev with
  | nil => exact (hne rfl).elim
  | @cons _ v _ hadj q' =>
    have hcons := (Walk.cons_isPath_iff hadj q').mp hpath
    refine ⟨v, q'.reverse, hadj.symm, fun z hz ↦ ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact ⟨hsub z (List.mem_cons_of_mem _ hz), fun heq ↦ hcons.2 (heq ▸ hz)⟩

private lemma vert_trunc_of_lt (W : BrickWall G) {x y : ℕ} (hy : y < x) :
    ∃ (v : V) (q : G.Walk ((W.ray y).1 (W.uUp x y)) v),
      G.Adj v ((W.ray (y + 1)).1 (W.uDown x (y + 1))) ∧
      ∀ z ∈ q.support, z ∈ (W.vert x y hy).support ∧
        z ≠ (W.ray (y + 1)).1 (W.uDown x (y + 1)) :=
  walk_init_of_isPath (W.vert x y hy) (W.vert_isPath x y hy) fun heq ↦
    Set.disjoint_left.mp (W.ray_disjoint (by omega : y ≠ y + 1)) ⟨_, rfl⟩ ⟨_, heq.symm⟩

end DichotomyHelpers

section WireStages

variable {V : Type u} {G : SimpleGraph V}

/-- State of `n` pairwise-disjoint finite connected branch sets disjoint from a `BrickWall G`,
each adjacent to the start of its assigned wire `slot i`. -/
private structure WireState (G : SimpleGraph V) (n : ℕ) where
  W : BrickWall G
  B : Fin n → Set V
  slot : Fin n ≃ Fin n
  hfin : ∀ i, (B i).Finite
  hne : ∀ i, (B i).Nonempty
  hconn : ∀ i, (G.induce (B i)).Connected
  hdisj : Pairwise (fun i j ↦ Disjoint (B i) (B j))
  hwall : Disjoint (⋃ i, B i) W.allVerts
  htip : ∀ i : Fin n, ∃ u ∈ B i, G.Adj u ((W.ray (slot i).1).1 0)

/-- Extend all `n` wires of `S` past a vertical bridge on column `k + 1` between rays `k` and
`k + 1`, making the branches at slots `k` and `k + 1` adjacent while preserving `slot`. -/
private lemma touch_adjacent {n k : ℕ} (S : WireState G n) (hk : k + 1 < n) :
    ∃ S' : WireState G n,
      (∀ i, S.B i ⊆ S'.B i) ∧ S'.slot = S.slot ∧
      ∃ u ∈ S'.B (S.slot.symm ⟨k, by omega⟩),
        ∃ v ∈ S'.B (S.slot.symm ⟨k + 1, hk⟩), G.Adj u v := by
  classical
  let X₁ : ℕ := n + 1
  have hX₁ : 1 ≤ X₁ := by omega
  have hseg_pos : ∀ r : Fin n, 1 ≤ S.W.shiftOff X₁ r.1 := fun r ↦
    S.W.shiftOff_pos (show r.1 < X₁ by have := r.2; omega)
  let seg : Fin n → Set V := fun r ↦
    (S.W.ray r.1).1 '' Set.Icc 0 (S.W.shiftOff X₁ r.1 - 1)
  have hseg_mem : ∀ r z, z ∈ seg r →
      ∃ t < S.W.shiftOff X₁ r.1, (S.W.ray r.1).1 t = z := by
    rintro r z ⟨t, ⟨_, ht2⟩, rfl⟩
    have := hseg_pos r
    exact ⟨t, by omega, rfl⟩
  have hseg_sub_all : ∀ r, seg r ⊆ S.W.allVerts := fun r z hz ↦ by
    obtain ⟨t, _, rfl⟩ := hseg_mem r z hz
    exact Or.inl (Set.mem_iUnion.mpr ⟨r.1, t, rfl⟩)
  have hseg_disj_W' : ∀ r, Disjoint (seg r) (S.W.shift X₁ hX₁).allVerts := fun r ↦
    Set.disjoint_left.mpr fun z hz hW' ↦ by
      obtain ⟨t, ht, rfl⟩ := hseg_mem r z hz
      exact ray_lt_shiftOff_not_mem_shift_allVerts S.W hX₁ ht hW'
  have hseg_disj : Pairwise fun r₁ r₂ : Fin n ↦ Disjoint (seg r₁) (seg r₂) := by
    intro r₁ r₂ hne
    rw [Set.disjoint_left]
    intro z h1 h2
    obtain ⟨t₁, _, rfl⟩ := hseg_mem r₁ z h1
    obtain ⟨t₂, _, heq⟩ := hseg_mem r₂ _ h2
    exact Set.disjoint_left.mp (S.W.ray_disjoint (fun h ↦ hne (Fin.ext h)))
      ⟨t₁, rfl⟩ ⟨t₂, heq⟩
  obtain ⟨v_pen, V_trunc, hv_adj, hV_trunc⟩ := vert_trunc_of_lt S.W (show k < k + 1 by omega)
  let i₀ : Fin n := S.slot.symm ⟨k, by omega⟩
  let i₁ : Fin n := S.slot.symm ⟨k + 1, hk⟩
  have hslot_i0 : (S.slot i₀).1 = k := by simp [i₀]
  have huUp_lt : S.W.uUp (k + 1) k < S.W.shiftOff X₁ k := by
    have h1 := (S.W.uUp_mem_window (k + 1) k).2
    have h2 := S.W.hi_lt_lo (show k ≤ k + 1 by omega)
      (show k + 1 < X₁ + k by dsimp [X₁]; omega)
    rw [shiftOff_eq_lo_of_lt S.W (show k < X₁ by dsimp [X₁]; omega)]
    omega
  have huDown_lt : S.W.uDown (k + 1) (k + 1) < S.W.shiftOff X₁ (k + 1) := by
    have h1 := (S.W.uDown_mem_window (k + 1) (k + 1)).2
    have h2 := S.W.hi_lt_lo (le_rfl : k + 1 ≤ k + 1)
      (show k + 1 < X₁ + (k + 1) by dsimp [X₁]; omega)
    rw [shiftOff_eq_lo_of_lt S.W (show k + 1 < X₁ by dsimp [X₁]; omega)]
    omega
  have ha_mem_seg : (S.W.ray k).1 (S.W.uUp (k + 1) k) ∈ seg ⟨k, by omega⟩ :=
    ⟨S.W.uUp (k + 1) k,
      ⟨Nat.zero_le _, by change _ ≤ S.W.shiftOff X₁ k - 1; omega⟩, rfl⟩
  have hb_mem_seg : (S.W.ray (k + 1)).1 (S.W.uDown (k + 1) (k + 1)) ∈ seg ⟨k + 1, hk⟩ :=
    ⟨S.W.uDown (k + 1) (k + 1),
      ⟨Nat.zero_le _, by change _ ≤ S.W.shiftOff X₁ (k + 1) - 1; omega⟩, rfl⟩
  have hV_sub_all : {z | z ∈ V_trunc.support} ⊆ S.W.allVerts := fun z hz ↦
    Or.inr (Set.mem_iUnion.mpr ⟨k + 1, Set.mem_iUnion.mpr
      ⟨k, Set.mem_iUnion.mpr ⟨by omega, (hV_trunc z hz).1⟩⟩⟩)
  have hV_disj_W' : Disjoint {z | z ∈ V_trunc.support} (S.W.shift X₁ hX₁).allVerts := by
    rw [Set.disjoint_left]
    intro z hz hW'
    obtain ⟨hv_mem, hv_neb⟩ := hV_trunc z hz
    by_cases hva : z = (S.W.ray k).1 (S.W.uUp (k + 1) k)
    · rw [hva] at hW'
      exact ray_lt_shiftOff_not_mem_shift_allVerts S.W hX₁ huUp_lt hW'
    · rcases hW' with hR | hV
      · simp only [Set.mem_iUnion] at hR
        obtain ⟨y', t', ht'⟩ := hR
        exact S.W.vert_int_disjoint_ray (k + 1) k (by omega) z hv_mem hva hv_neb y'
          ⟨S.W.shiftOff X₁ y' + t', ht'⟩
      · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hV
        obtain ⟨x', y', hy', hz'⟩ := hV
        rw [shift_vert_support] at hz'
        have hpair : (k + 1, k) ≠ (X₁ + x', y') := fun heq ↦ by
          have := congrArg Prod.fst heq; dsimp [X₁] at this; omega
        exact S.W.vert_int_disjoint_vert (k + 1) k (X₁ + x') y' (by omega) (by omega) hpair
          z hv_mem hva hv_neb hz'
  have hV_disj_seg : ∀ r : Fin n, r.1 ≠ k → Disjoint {z | z ∈ V_trunc.support} (seg r) := by
    intro r hr
    rw [Set.disjoint_left]
    intro z hz hzr
    obtain ⟨hv_mem, hv_neb⟩ := hV_trunc z hz
    obtain ⟨t, _, rfl⟩ := hseg_mem r z hzr
    by_cases hva : (S.W.ray r.1).1 t = (S.W.ray k).1 (S.W.uUp (k + 1) k)
    · exact Set.disjoint_left.mp (S.W.ray_disjoint hr) ⟨t, rfl⟩ ⟨_, hva.symm⟩
    · exact S.W.vert_int_disjoint_ray (k + 1) k (by omega) _ hv_mem hva hv_neb r.1 ⟨t, rfl⟩
  let B' : Fin n → Set V := fun i ↦
    if i = i₀ then (S.B i ∪ seg (S.slot i)) ∪ {z | z ∈ V_trunc.support}
    else S.B i ∪ seg (S.slot i)
  have hsub : ∀ i, S.B i ⊆ B' i := fun i ↦ by
    dsimp only [B']; split_ifs
    · exact fun z hz ↦ Or.inl (Or.inl hz)
    · exact fun z hz ↦ Or.inl hz
  have hseg_in_B' : ∀ i, seg (S.slot i) ⊆ B' i := fun i ↦ by
    dsimp only [B']; split_ifs
    · exact fun z hz ↦ Or.inl (Or.inr hz)
    · exact fun z hz ↦ Or.inr hz
  have hbase_conn : ∀ i, (G.induce (S.B i ∪ seg (S.slot i))).Connected := fun i ↦ by
    obtain ⟨u, hu, hadj⟩ := S.htip i
    exact connected_induce_union_adj_set (S.hconn i)
      ((S.W.ray (S.slot i).1).connected_induce_Icc (Nat.zero_le _))
      hu ⟨0, ⟨le_rfl, Nat.zero_le _⟩, rfl⟩ hadj
  have hS_disj_seg : ∀ i r, Disjoint (S.B i) (seg r) := fun i r ↦
    (S.hwall.mono_left (Set.subset_iUnion S.B i)).mono_right (hseg_sub_all r)
  have hS_disj_V : ∀ i, Disjoint (S.B i) {z | z ∈ V_trunc.support} := fun i ↦
    (S.hwall.mono_left (Set.subset_iUnion S.B i)).mono_right hV_sub_all
  refine ⟨⟨S.W.shift X₁ hX₁, B', S.slot, fun i ↦ ?_, fun i ↦ (S.hne i).mono (hsub i),
    fun i ↦ ?_, fun i j hij ↦ ?_, ?_, fun i ↦ ?_⟩, hsub, rfl, ?_⟩
  · have hsf : (seg (S.slot i)).Finite := (Set.finite_Icc 0 _).image _
    dsimp only [B']; split_ifs
    · exact ((S.hfin i).union hsf).union V_trunc.support.finite_toSet
    · exact (S.hfin i).union hsf
  · by_cases hi₀ : i = i₀
    · subst hi₀
      have hBeq : B' i₀ = (S.B i₀ ∪ seg (S.slot i₀)) ∪ {z | z ∈ V_trunc.support} := by
        simp only [B', ↓reduceIte]
      rw [hBeq]
      have hslot_eq : S.slot i₀ = ⟨k, by omega⟩ := S.slot.apply_symm_apply _
      have ha_in : (S.W.ray k).1 (S.W.uUp (k + 1) k) ∈ S.B i₀ ∪ seg (S.slot i₀) :=
        Or.inr (hslot_eq ▸ ha_mem_seg)
      exact connected_induce_union_mem_walk (hbase_conn i₀) ha_in V_trunc
    · have hBeq : B' i = S.B i ∪ seg (S.slot i) := by simp only [B', hi₀, ↓reduceIte]
      rw [hBeq]
      exact hbase_conn i
  · have hpair_base : Disjoint (S.B i ∪ seg (S.slot i)) (S.B j ∪ seg (S.slot j)) := by
      rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
      exact ⟨⟨S.hdisj hij, hS_disj_seg i (S.slot j)⟩,
        ⟨(hS_disj_seg j (S.slot i)).symm, hseg_disj (S.slot.injective.ne hij)⟩⟩
    dsimp only [B']; split_ifs with hi hj hj
    · exact (hij (hi.trans hj.symm)).elim
    · rw [Set.disjoint_union_left]
      have hne_k : (S.slot j).1 ≠ k := fun h ↦
        hj (S.slot.injective (Fin.ext (h.trans hslot_i0.symm)))
      exact ⟨hpair_base, Set.disjoint_union_right.mpr
        ⟨(hS_disj_V j).symm, hV_disj_seg (S.slot j) hne_k⟩⟩
    · rw [Set.disjoint_union_right]
      have hne_k : (S.slot i).1 ≠ k := fun h ↦
        hi (S.slot.injective (Fin.ext (h.trans hslot_i0.symm)))
      exact ⟨hpair_base, Set.disjoint_union_left.mpr
        ⟨hS_disj_V i, (hV_disj_seg (S.slot i) hne_k).symm⟩⟩
    · exact hpair_base
  · rw [Set.disjoint_iUnion_left]
    intro i
    have hB_W' : Disjoint (S.B i) (S.W.shift X₁ hX₁).allVerts :=
      (S.hwall.mono_left (Set.subset_iUnion S.B i)).mono_right (shift_allVerts_subset S.W hX₁)
    dsimp only [B']; split_ifs
    · exact Set.disjoint_union_left.mpr
        ⟨Set.disjoint_union_left.mpr ⟨hB_W', hseg_disj_W' (S.slot i)⟩, hV_disj_W'⟩
    · exact Set.disjoint_union_left.mpr ⟨hB_W', hseg_disj_W' (S.slot i)⟩
  · refine ⟨(S.W.ray (S.slot i).1).1 (S.W.shiftOff X₁ (S.slot i).1 - 1),
      hseg_in_B' i ⟨S.W.shiftOff X₁ (S.slot i).1 - 1, ⟨Nat.zero_le _, le_rfl⟩, rfl⟩,
      ray_adj_shift_zero S.W hX₁ (by have := (S.slot i).2; dsimp [X₁]; omega)⟩
  · have hslot_eq1 : S.slot i₁ = ⟨k + 1, hk⟩ := S.slot.apply_symm_apply _
    refine ⟨v_pen, ?_, (S.W.ray (k + 1)).1 (S.W.uDown (k + 1) (k + 1)), ?_, hv_adj⟩
    · change v_pen ∈ B' i₀
      simp only [B', ↓reduceIte]; exact Or.inr (Walk.end_mem_support V_trunc)
    · exact hseg_in_B' i₁ (hslot_eq1 ▸ hb_mem_seg)

/-- Realize an adjacent swap of slots `k` and `k + 1` on `S : WireState G n` via
`BrickWall.exists_wireSwap_of_brickWall`, preserving `S.B i ⊆ S'.B i`. -/
private lemma swap_adjacent [G.LocallyFinite]
    (hqt : G.IsQuasiTransitive) (hq4c : G.IsQuasiFourConnected) (hnp : ¬ G.IsWagnerPlanar)
    {n k : ℕ} (S : WireState G n) (hk : k + 1 < n) :
    ∃ S' : WireState G n,
      (∀ i, S.B i ⊆ S'.B i) ∧ S'.slot = S.slot.trans (swapFin n k hk) := by
  classical
  obtain ⟨X_out, hX_out, P, hP_disj, hP_Used, hP_tail⟩ :=
    S.W.exists_wireSwap_of_brickWall hqt hq4c hnp (Set.finite_iUnion S.hfin) S.hwall hk
  let Used_new : Set V := (⋃ i, S.B i) ∪ (⋃ j : Fin n, {z | z ∈ (P j).support})
  have hUsed_new_fin : Used_new.Finite :=
    (Set.finite_iUnion S.hfin).union (Set.finite_iUnion fun j ↦ (P j).support.finite_toSet)
  obtain ⟨X₁, hX₁, hX₁_ge, hshift_disj⟩ :=
    S.W.exists_shift_disjoint hUsed_new_fin (max (X_out + 1) (n + 1))
  have hhi_lt : ∀ r : Fin n, S.W.hi X_out r.1 < S.W.shiftOff X₁ r.1 := fun r ↦ by
    rw [shiftOff_eq_lo_of_lt S.W (by have := r.2; omega)]
    exact S.W.hi_lt_lo (by have := r.2; omega) (by omega)
  let tailWalk : ∀ r : Fin n,
      G.Walk ((S.W.ray r.1).1 (S.W.hi X_out r.1))
        ((S.W.ray r.1).1 (S.W.shiftOff X₁ r.1 - 1)) := fun r ↦
    (S.W.ray r.1).walkOfLe (by have := hhi_lt r; omega)
  let Q : ∀ j : Fin n,
      G.Walk ((S.W.ray j.1).1 0)
        ((S.W.ray (swapFin n k hk j).1).1 (S.W.shiftOff X₁ (swapFin n k hk j).1 - 1)) := fun j ↦
    (P j).append (tailWalk (swapFin n k hk j))
  let slot' : Fin n ≃ Fin n := S.slot.trans (swapFin n k hk)
  let B' : Fin n → Set V := fun i ↦ S.B i ∪ {z | z ∈ (Q (S.slot i)).support}
  have hQ_mem : ∀ j z, z ∈ (Q j).support →
      z ∈ (P j).support ∨
      ∃ t, S.W.hi X_out (swapFin n k hk j).1 < t ∧
        t < S.W.shiftOff X₁ (swapFin n k hk j).1 ∧
        (S.W.ray (swapFin n k hk j).1).1 t = z := by
    intro j z hz
    simp only [Q, Walk.mem_support_append_iff] at hz
    rcases hz with hP | hT
    · exact Or.inl hP
    · obtain ⟨t, ht1, ht2, rfl⟩ :=
        (S.W.ray (swapFin n k hk j).1).support_walkOfLe_subset _ z hT
      have hlt := hhi_lt (swapFin n k hk j)
      rcases eq_or_lt_of_le ht1 with rfl | hgt
      · exact Or.inl (Walk.end_mem_support (P j))
      · exact Or.inr ⟨t, hgt, by omega, rfl⟩
  have hQ_disj_B : ∀ j i, Disjoint {z | z ∈ (Q j).support} (S.B i) := by
    intro j i
    rw [Set.disjoint_left]
    intro z hz hBi
    rcases hQ_mem j z hz with hP | ⟨t, _, _, rfl⟩
    · exact hP_Used j z hP (Set.mem_iUnion.mpr ⟨i, hBi⟩)
    · exact Set.disjoint_left.mp S.hwall (Set.mem_iUnion.mpr ⟨i, hBi⟩)
        (Or.inl (Set.mem_iUnion.mpr ⟨(swapFin n k hk j).1, t, rfl⟩))
  have hQ_disj_Q : Pairwise fun j₁ j₂ : Fin n ↦
      Disjoint {z | z ∈ (Q j₁).support} {z | z ∈ (Q j₂).support} := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro z h1 h2
    rcases hQ_mem j₁ z h1 with hP1 | ⟨t₁, ht₁, _, rfl⟩
    · rcases hQ_mem j₂ z h2 with hP2 | ⟨t₂, ht₂, _, rfl⟩
      · exact hP_disj hne hP1 hP2
      · exact hP_tail j₁ _ hP1 (swapFin n k hk j₂) t₂ ht₂ rfl
    · rcases hQ_mem j₂ _ h2 with hP2 | ⟨t₂, _, _, heq⟩
      · exact hP_tail j₂ _ hP2 (swapFin n k hk j₁) t₁ ht₁ rfl
      · have hne' : (swapFin n k hk j₁).1 ≠ (swapFin n k hk j₂).1 := fun h ↦
          hne ((swapFin n k hk).injective (Fin.ext h))
        exact Set.disjoint_left.mp (S.W.ray_disjoint hne') ⟨t₁, rfl⟩ ⟨t₂, heq⟩
  refine ⟨⟨S.W.shift X₁ hX₁, B', slot',
    fun i ↦ (S.hfin i).union (Q (S.slot i)).support.finite_toSet,
    fun i ↦ (S.hne i).mono Set.subset_union_left, fun i ↦ ?_, fun i j hij ↦ ?_, ?_,
    fun i ↦ ?_⟩, fun _ ↦ Set.subset_union_left, rfl⟩
  · obtain ⟨u, hu, hadj⟩ := S.htip i
    exact connected_induce_union_adj_walk (S.hconn i) hu hadj (Q (S.slot i))
  · dsimp only [B']
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨S.hdisj hij, (hQ_disj_B (S.slot j) i).symm⟩,
      ⟨hQ_disj_B (S.slot i) j, hQ_disj_Q (S.slot.injective.ne hij)⟩⟩
  · rw [Set.disjoint_iUnion_left]
    intro i
    rw [Set.disjoint_left]
    rintro z (hBi | hQi) hW'
    · exact Set.disjoint_left.mp hshift_disj (Or.inl (Set.mem_iUnion.mpr ⟨i, hBi⟩)) hW'
    · rcases hQ_mem (S.slot i) z hQi with hP | ⟨t, _, ht2, rfl⟩
      · exact Set.disjoint_left.mp hshift_disj
          (Or.inr (Set.mem_iUnion.mpr ⟨S.slot i, hP⟩)) hW'
      · exact ray_lt_shiftOff_not_mem_shift_allVerts S.W hX₁ ht2 hW'
  · refine ⟨(S.W.ray (slot' i).1).1 (S.W.shiftOff X₁ (slot' i).1 - 1),
      Or.inr (Walk.end_mem_support (Q (S.slot i))),
      ray_adj_shift_zero S.W hX₁ (by have := (slot' i).2; omega)⟩

/-- Spawn a brand-new branch at `Fin.last n` on ray `n` and extend all `n + 1` wires to a shifted
wall. -/
private lemma spawn_wire {n : ℕ} (S : WireState G n) :
    ∃ S' : WireState G (n + 1),
      (∀ i : Fin n, S.B i ⊆ S'.B i.castSucc) ∧
      (∀ i : Fin n, S'.slot i.castSucc = (S.slot i).castSucc) ∧
      S'.slot (Fin.last n) = Fin.last n := by
  let X₁ : ℕ := n + 2
  have hX₁ : 1 ≤ X₁ := by omega
  let seg : Fin (n + 1) → Set V := fun r ↦
    (S.W.ray r.1).1 '' Set.Icc 0 (S.W.shiftOff X₁ r.1 - 1)
  have hseg_mem : ∀ r z, z ∈ seg r →
      ∃ t < S.W.shiftOff X₁ r.1, (S.W.ray r.1).1 t = z := by
    rintro r z ⟨t, ⟨_, ht2⟩, rfl⟩
    have hpos := S.W.shiftOff_pos (show r.1 < X₁ by have := r.2; omega)
    exact ⟨t, by omega, rfl⟩
  have hseg_sub_all : ∀ r, seg r ⊆ S.W.allVerts := fun r z hz ↦ by
    obtain ⟨t, _, rfl⟩ := hseg_mem r z hz
    exact Or.inl (Set.mem_iUnion.mpr ⟨r.1, t, rfl⟩)
  have hseg_disj_W' : ∀ r, Disjoint (seg r) (S.W.shift X₁ hX₁).allVerts := fun r ↦
    Set.disjoint_left.mpr fun z hz hW' ↦ by
      obtain ⟨t, ht, rfl⟩ := hseg_mem r z hz
      exact ray_lt_shiftOff_not_mem_shift_allVerts S.W hX₁ ht hW'
  have hseg_disj : Pairwise fun r₁ r₂ : Fin (n + 1) ↦ Disjoint (seg r₁) (seg r₂) := by
    intro r₁ r₂ hne
    rw [Set.disjoint_left]
    intro z h1 h2
    obtain ⟨t₁, _, rfl⟩ := hseg_mem r₁ z h1
    obtain ⟨t₂, _, heq⟩ := hseg_mem r₂ _ h2
    exact Set.disjoint_left.mp
      (S.W.ray_disjoint (fun h ↦ hne (Fin.ext h))) ⟨t₁, rfl⟩ ⟨t₂, heq⟩
  let slot' : Fin (n + 1) ≃ Fin (n + 1) :=
    { toFun := Fin.lastCases (Fin.last n) (fun i ↦ (S.slot i).castSucc)
      invFun := Fin.lastCases (Fin.last n) (fun i ↦ (S.slot.symm i).castSucc)
      left_inv := Fin.lastCases (by simp) (fun i ↦ by simp)
      right_inv := Fin.lastCases (by simp) (fun i ↦ by simp) }
  let B' : Fin (n + 1) → Set V :=
    Fin.lastCases (seg (Fin.last n)) (fun i ↦ S.B i ∪ seg (S.slot i).castSucc)
  have hS_disj_seg : ∀ i r, Disjoint (S.B i) (seg r) := fun i r ↦
    (S.hwall.mono_left (Set.subset_iUnion S.B i)).mono_right (hseg_sub_all r)
  refine ⟨⟨S.W.shift X₁ hX₁, B', slot', fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_,
    fun a b hab ↦ ?_, ?_, fun j ↦ ?_⟩,
    fun i ↦ by simp only [B', Fin.lastCases_castSucc]; exact Set.subset_union_left,
    fun i ↦ by simp [slot'], by simp [slot']⟩
  · refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [B', Fin.lastCases_last]; exact (Set.finite_Icc 0 _).image _
    · simp only [B', Fin.lastCases_castSucc]
      exact (S.hfin i).union ((Set.finite_Icc 0 _).image _)
  · refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [B', Fin.lastCases_last]
      exact ⟨(S.W.ray n).1 0, 0, ⟨le_rfl, Nat.zero_le _⟩, rfl⟩
    · simp only [B', Fin.lastCases_castSucc]
      exact (S.hne i).mono Set.subset_union_left
  · refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have hBeq : B' (Fin.last n) = seg (Fin.last n) := Fin.lastCases_last
      rw [hBeq]
      exact (S.W.ray n).connected_induce_Icc (Nat.zero_le _)
    · have hBeq : B' i.castSucc = S.B i ∪ seg (S.slot i).castSucc := Fin.lastCases_castSucc i
      rw [hBeq]
      obtain ⟨u, hu, hadj⟩ := S.htip i
      exact connected_induce_union_adj_set (S.hconn i)
        ((S.W.ray (S.slot i).1).connected_induce_Icc (Nat.zero_le _))
        hu ⟨0, ⟨le_rfl, Nat.zero_le _⟩, rfl⟩ hadj
  · refine Fin.lastCases (motive := fun a ↦ a ≠ b → Disjoint (B' a) (B' b)) ?_ ?_ a hab
    · refine Fin.lastCases
        (motive := fun b ↦ Fin.last n ≠ b → Disjoint (B' (Fin.last n)) (B' b))
        (fun h ↦ (h rfl).elim) (fun j _ ↦ ?_) b
      simp only [B', Fin.lastCases_last, Fin.lastCases_castSucc]
      exact Set.disjoint_union_right.mpr ⟨(hS_disj_seg j (Fin.last n)).symm,
        hseg_disj (Fin.castSucc_ne_last (S.slot j)).symm⟩
    · intro i
      refine Fin.lastCases
        (motive := fun b ↦ i.castSucc ≠ b → Disjoint (B' i.castSucc) (B' b))
        (fun _ ↦ ?_) (fun j hij ↦ ?_) b
      · simp only [B', Fin.lastCases_last, Fin.lastCases_castSucc]
        exact Set.disjoint_union_left.mpr ⟨hS_disj_seg i (Fin.last n),
          hseg_disj (Fin.castSucc_ne_last (S.slot i))⟩
      · simp only [B', Fin.lastCases_castSucc]
        have hij' : i ≠ j := fun h ↦ hij (congrArg Fin.castSucc h)
        rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
        exact ⟨⟨S.hdisj hij', hS_disj_seg i (S.slot j).castSucc⟩,
          ⟨(hS_disj_seg j (S.slot i).castSucc).symm,
            hseg_disj (Fin.castSucc_injective n |>.ne (S.slot.injective.ne hij'))⟩⟩
  · rw [Set.disjoint_iUnion_left]
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [B', Fin.lastCases_last]; exact hseg_disj_W' (Fin.last n)
    · simp only [B', Fin.lastCases_castSucc]
      have hB_W' : Disjoint (S.B i) (S.W.shift X₁ hX₁).allVerts :=
        (S.hwall.mono_left (Set.subset_iUnion S.B i)).mono_right (shift_allVerts_subset S.W hX₁)
      exact Set.disjoint_union_left.mpr ⟨hB_W', hseg_disj_W' (S.slot i).castSucc⟩
  · refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [B', slot', Equiv.coe_fn_mk, Fin.lastCases_last]
      exact ⟨(S.W.ray n).1 (S.W.shiftOff X₁ n - 1),
        ⟨S.W.shiftOff X₁ n - 1, ⟨Nat.zero_le _, le_rfl⟩, rfl⟩,
        ray_adj_shift_zero S.W hX₁ (by dsimp [X₁]; omega)⟩
    · simp only [B', slot', Equiv.coe_fn_mk, Fin.lastCases_castSucc]
      exact ⟨(S.W.ray (S.slot i).1).1 (S.W.shiftOff X₁ (S.slot i).1 - 1),
        Or.inr ⟨S.W.shiftOff X₁ (S.slot i).1 - 1, ⟨Nat.zero_le _, le_rfl⟩, rfl⟩,
        ray_adj_shift_zero S.W hX₁ (by have := (S.slot i).2; dsimp [X₁]; omega)⟩

/-- Bubble `Fin.last n` down from slot `k` to slot `0`, making it adjacent to every earlier branch
initially below slot `k`. -/
private lemma bubble_down [G.LocallyFinite]
    (hqt : G.IsQuasiTransitive) (hq4c : G.IsQuasiFourConnected) (hnp : ¬ G.IsWagnerPlanar)
    {n : ℕ} :
    ∀ (k : ℕ) (_ : k ≤ n) (S : WireState G (n + 1)),
      (S.slot (Fin.last n)).1 = k →
      ∃ S' : WireState G (n + 1),
        (∀ i, S.B i ⊆ S'.B i) ∧
        ∀ i : Fin n, (S.slot i.castSucc).1 < k →
          ∃ u ∈ S'.B (Fin.last n), ∃ v ∈ S'.B i.castSucc, G.Adj u v
  | 0, _, S, _ =>
    ⟨S, fun _ ↦ Set.Subset.rfl, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  | k + 1, hk, S, hlast => by
    have hkn : k + 1 < n + 1 := by omega
    obtain ⟨S₁, hsub₁, hslot₁, u₁, hu₁, v₁, hv₁, hadj₁⟩ := touch_adjacent S hkn
    obtain ⟨S₂, hsub₂, hslot₂⟩ := swap_adjacent hqt hq4c hnp S₁ hkn
    have hlast_eq : S.slot (Fin.last n) = ⟨k + 1, hkn⟩ := Fin.ext hlast
    have hlast₂ : (S₂.slot (Fin.last n)).1 = k := by
      rw [hslot₂, Equiv.trans_apply, hslot₁, hlast_eq, swapFin_apply_k1]
    obtain ⟨S₃, hsub₃, hih⟩ := bubble_down hqt hq4c hnp k (by omega) S₂ hlast₂
    refine ⟨S₃, fun i ↦ (hsub₁ i).trans ((hsub₂ i).trans (hsub₃ i)), fun i hi ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
    · have hi₂ : (S₂.slot i.castSucc).1 < k := by
        rw [hslot₂, Equiv.trans_apply, hslot₁,
          swapFin_apply_other (n + 1) k hkn (by omega) (by omega)]
        exact hlt
      exact hih i hi₂
    · have hsi : S.slot i.castSucc = ⟨k, by omega⟩ := Fin.ext heq
      have hsymm_k : S.slot.symm ⟨k, by omega⟩ = i.castSucc := by
        rw [← hsi, S.slot.symm_apply_apply]
      have hsymm_k1 : S.slot.symm ⟨k + 1, hkn⟩ = Fin.last n := by
        rw [← hlast_eq, S.slot.symm_apply_apply]
      rw [hsymm_k] at hu₁
      rw [hsymm_k1] at hv₁
      exact ⟨v₁, hsub₃ _ (hsub₂ _ hv₁), u₁, hsub₃ _ (hsub₂ _ hu₁), hadj₁.symm⟩

private structure CliqueStage (G : SimpleGraph V) (n : ℕ) where
  st : WireState G n
  hadj : ∀ i j : Fin n, i ≠ j → ∃ u ∈ st.B i, ∃ v ∈ st.B j, G.Adj u v

private def baseCliqueStage (W : BrickWall G) : CliqueStage G 0 where
  st :=
    { W := W
      B := Fin.elim0
      slot := Equiv.refl _
      hfin := fun i ↦ i.elim0
      hne := fun i ↦ i.elim0
      hconn := fun i ↦ i.elim0
      hdisj := fun i ↦ i.elim0
      hwall := by simp
      htip := fun i ↦ i.elim0 }
  hadj := fun i ↦ i.elim0

private lemma exists_nextCliqueStage [G.LocallyFinite]
    (hqt : G.IsQuasiTransitive) (hq4c : G.IsQuasiFourConnected) (hnp : ¬ G.IsWagnerPlanar)
    {n : ℕ} (C : CliqueStage G n) :
    ∃ C' : CliqueStage G (n + 1), ∀ i : Fin n, C.st.B i ⊆ C'.st.B i.castSucc := by
  obtain ⟨S₀, hsub₀, hslot₀, hlast₀⟩ := spawn_wire C.st
  obtain ⟨S₁, hsub₁, hbub⟩ :=
    bubble_down hqt hq4c hnp n le_rfl S₀ (by rw [hlast₀]; rfl)
  have hsub : ∀ i : Fin n, C.st.B i ⊆ S₁.B i.castSucc := fun i ↦
    (hsub₀ i).trans (hsub₁ i.castSucc)
  refine ⟨⟨S₁, fun a b hab ↦ ?_⟩, hsub⟩
  refine Fin.lastCases
    (motive := fun a ↦ a ≠ b → ∃ u ∈ S₁.B a, ∃ v ∈ S₁.B b, G.Adj u v) ?_ ?_ a hab
  · refine Fin.lastCases
      (motive := fun b ↦
        Fin.last n ≠ b → ∃ u ∈ S₁.B (Fin.last n), ∃ v ∈ S₁.B b, G.Adj u v)
      (fun h ↦ (h rfl).elim) (fun j _ ↦ ?_) b
    exact hbub j (by rw [hslot₀ j]; exact (C.st.slot j).2)
  · intro i
    refine Fin.lastCases
      (motive := fun b ↦
        i.castSucc ≠ b → ∃ u ∈ S₁.B i.castSucc, ∃ v ∈ S₁.B b, G.Adj u v)
      (fun _ ↦ ?_) (fun j hij ↦ ?_) b
    · obtain ⟨u, hu, v, hv, hadj⟩ := hbub i (by rw [hslot₀ i]; exact (C.st.slot i).2)
      exact ⟨v, hv, u, hu, hadj.symm⟩
    · obtain ⟨u, hu, v, hv, hadj⟩ := C.hadj i j (fun h ↦ hij (congrArg Fin.castSucc h))
      exact ⟨u, hsub i hu, v, hsub j hv, hadj⟩

/-- Every `BrickWall G` in a locally finite, quasi-transitive, quasi-4-connected,
non-Wagner-planar graph yields a countable clique minor `G.HasInfiniteCliqueMinor`. -/
theorem hasInfiniteCliqueMinor_of_brickWall [G.LocallyFinite] (W : BrickWall G)
    (hqt : G.IsQuasiTransitive) (hq4c : G.IsQuasiFourConnected) (hnp : ¬ G.IsWagnerPlanar) :
    G.HasInfiniteCliqueMinor := by
  classical
  let step : ∀ (n : ℕ) (C : CliqueStage G n),
      { C' : CliqueStage G (n + 1) // ∀ i : Fin n, C.st.B i ⊆ C'.st.B i.castSucc } :=
    fun _ C ↦
      ⟨(exists_nextCliqueStage hqt hq4c hnp C).choose,
        (exists_nextCliqueStage hqt hq4c hnp C).choose_spec⟩
  let S : ∀ n : ℕ, CliqueStage G n := Nat.rec (baseCliqueStage W) (fun n C ↦ (step n C).1)
  have hS_step : ∀ n (i : Fin n), (S n).st.B i ⊆ (S (n + 1)).st.B i.castSucc := fun n i ↦
    (step n (S n)).2 i
  have hS_mono : ∀ {m n k : ℕ} (hmn : m ≤ n) (hm : k < m),
      (S m).st.B ⟨k, hm⟩ ⊆ (S n).st.B ⟨k, lt_of_lt_of_le hm hmn⟩ := by
    intro m n k hmn hm
    induction hmn with
    | refl => exact Set.Subset.rfl
    | @step n' hmn' ih => exact ih.trans (hS_step n' ⟨k, lt_of_lt_of_le hm hmn'⟩)
  let Branch : ℕ → Set V := fun k ↦ ⋃ (n : ℕ) (h : k < n), (S n).st.B ⟨k, h⟩
  have hmem_Branch : ∀ {k n : ℕ} (h : k < n), (S n).st.B ⟨k, h⟩ ⊆ Branch k := by
    intro k n h
    exact Set.subset_iUnion₂ (s := fun n (h : k < n) ↦ (S n).st.B ⟨k, h⟩) n h
  refine ⟨Branch,
    fun k ↦ ((S (k + 1)).st.hne ⟨k, Nat.lt_succ_self k⟩).mono
      (hmem_Branch (Nat.lt_succ_self k)),
    fun k ↦ ?_, fun k₁ k₂ hne ↦ ?_, fun k₁ k₂ hadj ↦ ?_⟩
  · refine (connected_iff _).mpr ⟨fun x y ↦ ?_,
      ⟨let h := ((S (k + 1)).st.hne ⟨k, Nat.lt_succ_self k⟩).mono
        (hmem_Branch (Nat.lt_succ_self k)); ⟨h.choose, h.choose_spec⟩⟩⟩
    obtain ⟨n₁, h₁, hx₁⟩ := Set.mem_iUnion₂.mp x.2
    obtain ⟨n₂, h₂, hy₂⟩ := Set.mem_iUnion₂.mp y.2
    let N := max n₁ n₂
    have hkN : k < N := lt_of_lt_of_le h₁ (le_max_left _ _)
    have hxN : x.1 ∈ (S N).st.B ⟨k, hkN⟩ := hS_mono (le_max_left _ _) h₁ hx₁
    have hyN : y.1 ∈ (S N).st.B ⟨k, hkN⟩ := hS_mono (le_max_right _ _) h₂ hy₂
    obtain ⟨p⟩ := (S N).st.hconn ⟨k, hkN⟩ ⟨x.1, hxN⟩ ⟨y.1, hyN⟩
    let ι : G.induce ((S N).st.B ⟨k, hkN⟩) →g G.induce (Branch k) :=
      { toFun := fun v ↦ ⟨v.1, hmem_Branch hkN v.2⟩, map_rel' := id }
    exact ⟨p.map ι⟩
  · dsimp only
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨n₁, h₁, hv₁'⟩ := Set.mem_iUnion₂.mp hv₁
    obtain ⟨n₂, h₂, hv₂'⟩ := Set.mem_iUnion₂.mp hv₂
    let N := max n₁ n₂
    have hv₁N := hS_mono (le_max_left n₁ n₂) h₁ hv₁'
    have hv₂N := hS_mono (le_max_right n₁ n₂) h₂ hv₂'
    exact Set.disjoint_left.mp
      ((S N).st.hdisj (fun heq ↦ hne (congrArg Fin.val heq))) hv₁N hv₂N
  · have hne : k₁ ≠ k₂ := hadj
    let N := max k₁ k₂ + 1
    have h1 : k₁ < N := by dsimp [N]; omega
    have h2 : k₂ < N := by dsimp [N]; omega
    obtain ⟨u, hu, v, hv, huv⟩ :=
      (S N).hadj ⟨k₁, h1⟩ ⟨k₂, h2⟩ (fun h ↦ hne (congrArg Fin.val h))
    exact ⟨u, hmem_Branch h1 hu, v, hmem_Branch h2 hv, huv⟩

/-- **Thomassen's Thick-End Quasi-4-Connected Classification** (helper entry point). -/
theorem thomassen_isWagnerPlanar_or_hasInfiniteCliqueMinor_of_isQuasiFourConnected_aux
    {V : Type u} (G : SimpleGraph V) [G.LocallyFinite] (hqt : G.IsQuasiTransitive)
    (hq4c : G.IsQuasiFourConnected) (hthick : ∃ ω : G.GraphEnd, ω.IsThick) :
    G.IsWagnerPlanar ∨ G.HasInfiniteCliqueMinor := by
  by_cases hplan : G.IsWagnerPlanar
  · exact Or.inl hplan
  · right
    obtain ⟨ω, hω⟩ := hthick
    rcases hasInfiniteCliqueMinor_or_exists_brickWall_of_isThick G hq4c.connected hω with
      hKinf | hW
    · exact hKinf
    · obtain ⟨W⟩ := hW
      exact hasInfiniteCliqueMinor_of_brickWall W hqt hq4c hplan

end WireStages

end SimpleGraph
