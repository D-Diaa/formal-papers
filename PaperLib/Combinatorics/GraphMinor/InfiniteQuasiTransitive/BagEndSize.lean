module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.EndMenger

/-!
# Infinite-Bag End-Size Lower Bound

Proves `SimpleGraph.endSize_ge_succ_of_infinite_bag`: under property `(*_k)` on a canonical nested
tight tree decomposition of a locally finite connected quasi-transitive graph `G`, any end `ω`
whose end-component outside every `≤ k`-separator infinitely meets an infinite bag `treeBag 𝒩 t`
has end size at least `k + 1`.
-/

@[expose] public section

namespace SimpleGraph

universe u

section InfiniteBagEndSize

variable {V : Type u} {G : SimpleGraph V}

/-- Lifting a torso edge in `G.bagTorso 𝒩 O` to a `G`-walk avoiding a set `U`, provided neither
endpoint lies in `U` and no incident adhesion witnessing the edge has an attached side meeting `U`.
-/
private lemma lift_torso_edge_avoid [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩) (O : TreeNode 𝒩)
    {U : Set V} {x y : treeBag 𝒩 O} (hadj : (G.bagTorso 𝒩 O).Adj x y)
    (hxU : x.1 ∉ U) (hyU : y.1 ∉ U)
    (hbad : ∀ (P : TreeNode 𝒩) (e : Set V × Set V), e ∈ 𝒩 → O.1 \ P.1 = {e} →
      x.1 ∈ e.1 ∩ e.2 → y.1 ∈ e.1 ∩ e.2 → Disjoint (e.1 \ e.2) U) :
    ∃ w : G.Walk x.1 y.1, ∀ z ∈ w.support, z ∉ U := by
  rcases hadj.2 with hGadj | ⟨P, ⟨e, he, hdiff⟩, hxP, hyP⟩
  · refine ⟨Walk.cons hGadj Walk.nil, fun z hz ↦ ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hxU
    · exact (List.mem_singleton.mp hz') ▸ hyU
  · have hTD := isTreeDecomposition_treeGraph hconn h𝒩
    have hinter : treeBag 𝒩 O ∩ treeBag 𝒩 P = e.1 ∩ e.2 := by
      rw [← hTD.edgeSep_inter_eq ⟨e, he, hdiff⟩,
        edgeSep_treeGraph_eq_swap hconn h𝒩 he hdiff, Prod.fst_swap, Prod.snd_swap, Set.inter_comm]
    have hx_e : x.1 ∈ e.1 ∩ e.2 := hinter ▸ ⟨x.2, hxP⟩
    have hy_e : y.1 ∈ e.1 ∩ e.2 := hinter ▸ ⟨y.2, hyP⟩
    have hdisj := hbad P e he hdiff hx_e hy_e
    obtain ⟨w, hw⟩ := exists_walk_in_attachedSide h𝒩 he hx_e hy_e
    refine ⟨w, fun z hz ↦ ?_⟩
    rcases hw z hz with rfl | rfl | hzside
    · exact hxU
    · exact hyU
    · exact Set.disjoint_left.mp hdisj hzside

/-- Given a torso ray `r_t` in an infinite bag `O`, a finite forbidden set `U`, and `n : ℕ`, there
is a finite connected subset `W ⊆ V` disjoint from `U` meeting `treeBag 𝒩 O` in at least `n`
vertices. -/
private lemma exists_connected_bag_block [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩) (O : TreeNode 𝒩)
    (r_t : (G.bagTorso 𝒩 O).Ray) {U : Set V} (hUfin : U.Finite) (n : ℕ) :
    ∃ W : Set V, W.Finite ∧ Disjoint W U ∧ (G.induce W).Connected ∧
      n ≤ (W ∩ treeBag 𝒩 O).ncard := by
  classical
  let E_bad : Set (Set V × Set V) :=
    {e ∈ 𝒩 | ∃ P : TreeNode 𝒩, O.1 \ P.1 = {e} ∧ ((e.1 \ e.2) ∩ U).Nonempty}
  have hE_bad_fin : E_bad.Finite := by
    let pick : Set V × Set V → V := fun e ↦
      if h : ((e.1 \ e.2) ∩ U).Nonempty then h.choose else (hconn.nonempty).some
    have hmaps : ∀ e ∈ E_bad, pick e ∈ U := by
      intro e ⟨_, _, _, hne⟩
      dsimp only [pick]
      split_ifs
      exact hne.choose_spec.2
    have hinj : Set.InjOn pick E_bad := by
      intro e₁ ⟨he₁, P₁, hd₁, hne₁⟩ e₂ ⟨he₂, P₂, hd₂, hne₂⟩ heq
      by_contra hne
      have hPne : P₁ ≠ P₂ := fun hP ↦
        hne (Set.singleton_eq_singleton_iff.mp (hd₁.symm.trans (hP ▸ hd₂)))
      have h1 : pick e₁ ∈ e₁.1 \ e₁.2 := by dsimp [pick]; split_ifs; exact hne₁.choose_spec.1
      have h2 : pick e₂ ∈ e₂.1 \ e₂.2 := by dsimp [pick]; split_ifs; exact hne₂.choose_spec.1
      exact Set.disjoint_left.mp (disjoint_attachedSides_of_ne h𝒩 he₁ he₂ hd₁ hd₂ hPne)
        h1 (heq ▸ h2)
    exact (hUfin.subset (Set.image_subset_iff.mpr hmaps)).of_finite_image hinj
  let K_bag : Set (treeBag 𝒩 O) :=
    {x : treeBag 𝒩 O | x.1 ∈ U ∨ ∃ e ∈ E_bad, x.1 ∈ e.1 ∩ e.2}
  have hK_bag_fin : K_bag.Finite := by
    have h1 : {x : treeBag 𝒩 O | x.1 ∈ U}.Finite :=
      hUfin.preimage Subtype.val_injective.injOn
    have h2 : {x : treeBag 𝒩 O | ∃ e ∈ E_bad, x.1 ∈ e.1 ∩ e.2}.Finite :=
      (hE_bad_fin.biUnion fun e he ↦ h𝒩.fin e he.1).preimage Subtype.val_injective.injOn |>.subset
        fun x ⟨e, he, hxe⟩ ↦ Set.mem_biUnion he hxe
    exact h1.union h2
  obtain ⟨N, hN⟩ := r_t.eventually_notMem_of_finite hK_bag_fin
  let m := max n 1
  have hwalk_seg : ∀ j : ℕ, ∃ w : G.Walk (r_t.1 (N + j)).1 (r_t.1 (N + j + 1)).1,
      ∀ z ∈ w.support, z ∉ U := fun j ↦ by
    have h1 := hN (N + j) (Nat.le_add_right N j)
    have h2 := hN (N + j + 1) (by omega)
    refine lift_torso_edge_avoid hconn h𝒩 O (r_t.adj (N + j))
      (fun h ↦ h1 (.inl h)) (fun h ↦ h2 (.inl h)) fun P e he hdiff hxe _ ↦ ?_
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    exact h1 (.inr ⟨e, ⟨he, P, hdiff, Set.nonempty_iff_ne_empty.mpr hne⟩, hxe⟩)
  have hconcat : ∀ d : ℕ, ∃ w : G.Walk (r_t.1 N).1 (r_t.1 (N + d)).1,
      (∀ z ∈ w.support, z ∉ U) ∧ ∀ j ≤ d, (r_t.1 (N + j)).1 ∈ w.support := by
    intro d
    induction d with
    | zero =>
      refine ⟨.nil, fun z hz ↦ ?_, fun j hj ↦ ?_⟩
      · have : z = (r_t.1 N).1 := List.mem_singleton.mp hz
        subst this; exact fun h ↦ hN N le_rfl (.inl h)
      · have : j = 0 := Nat.eq_zero_of_le_zero hj
        subst this; exact Walk.start_mem_support _
    | succ d ih =>
      obtain ⟨w₁, hw₁U, hw₁mem⟩ := ih
      obtain ⟨w₂, hw₂U⟩ := hwalk_seg d
      refine ⟨w₁.append w₂, fun z hz ↦ ?_, fun j hj ↦ ?_⟩
      · rcases mem_support_append_or hz with h | h
        · exact hw₁U z h
        · exact hw₂U z h
      · rcases eq_or_lt_of_le hj with rfl | hlt
        · exact Walk.end_mem_support _
        · exact mem_support_append_left w₁ w₂ (hw₁mem j (Nat.lt_succ_iff.mp hlt))
  obtain ⟨w, hwU, hwmem⟩ := hconcat m
  let W : Set V := {v : V | v ∈ w.support}
  have hWfin : W.Finite := w.support.finite_toSet
  have hWdisj : Disjoint W U := Set.disjoint_left.mpr fun z hzW hzU ↦ hwU z hzW hzU
  have hWconn : (G.induce W).Connected := by
    refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨(r_t.1 N).1, Walk.start_mem_support w⟩⟩⟩
    have ha : (G.induce W).Reachable ⟨(r_t.1 N).1, Walk.start_mem_support w⟩ a :=
      ⟨(w.takeUntil a.1 a.2).induce W fun z hz ↦ Walk.support_takeUntil_subset_support w a.2 hz⟩
    have hb : (G.induce W).Reachable ⟨(r_t.1 N).1, Walk.start_mem_support w⟩ b :=
      ⟨(w.takeUntil b.1 b.2).induce W fun z hz ↦ Walk.support_takeUntil_subset_support w b.2 hz⟩
    exact ha.symm.trans hb
  have hWcard : n ≤ (W ∩ treeBag 𝒩 O).ncard := by
    let F : Set V := (fun j : Fin n ↦ (r_t.1 (N + j.1)).1) '' Set.univ
    have hFsub : F ⊆ W ∩ treeBag 𝒩 O := by
      rintro _ ⟨j, _, rfl⟩
      exact ⟨hwmem j.1 (by omega), (r_t.1 (N + j.1)).2⟩
    have hinj : Function.Injective (fun j : Fin n ↦ (r_t.1 (N + j.1)).1) := by
      intro i j hij
      have h1 := r_t.injective (Subtype.ext hij)
      exact Fin.ext (by omega)
    have hFcard : F.ncard = n := by
      rw [Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]
    have hle := Set.ncard_le_ncard hFsub (hWfin.subset Set.inter_subset_left)
    omega
  exact ⟨W, hWfin, hWdisj, hWconn, hWcard⟩

/-- Produces `r` pairwise disjoint finite connected vertex sets, each meeting `treeBag 𝒩 O` in at
least `n` vertices. -/
private lemma exists_disjoint_connected_bag_blocks [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩) (O : TreeNode 𝒩)
    (r_t : (G.bagTorso 𝒩 O).Ray) (r n : ℕ) :
    ∃ W : Fin r → Set V,
      (∀ i, (W i).Finite ∧ (G.induce (W i)).Connected ∧ n ≤ (W i ∩ treeBag 𝒩 O).ncard) ∧
      ∀ i j : Fin r, i ≠ j → Disjoint (W i) (W j) := by
  induction r with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ r ih =>
    obtain ⟨W, hW, hdisj⟩ := ih
    let U : Set V := ⋃ i : Fin r, W i
    have hUfin : U.Finite := Set.finite_iUnion fun i ↦ (hW i).1
    obtain ⟨Wnew, hWnew_fin, hWnew_disj, hWnew_conn, hWnew_card⟩ :=
      exists_connected_bag_block hconn h𝒩 O r_t hUfin n
    let W' : Fin (r + 1) → Set V := fun i ↦ if h : i.1 < r then W ⟨i.1, h⟩ else Wnew
    refine ⟨W', fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · by_cases hi : i.1 < r
      · have hEq : W' i = W ⟨i.1, hi⟩ := by simp [W', hi]
        rw [hEq]; exact hW ⟨i.1, hi⟩
      · have hEq : W' i = Wnew := by simp [W', hi]
        rw [hEq]; exact ⟨hWnew_fin, hWnew_conn, hWnew_card⟩
    · by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
      · simp only [W', hi, hj, ↓reduceDIte]
        have hne' : (⟨i.1, hi⟩ : Fin r) ≠ ⟨j.1, hj⟩ := fun h ↦
          hij (Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
        exact hdisj ⟨i.1, hi⟩ ⟨j.1, hj⟩ hne'
      · simp only [W', hi, hj, ↓reduceDIte]
        exact (hWnew_disj.mono_right (Set.subset_iUnion W ⟨i.1, hi⟩)).symm
      · simp only [W', hi, hj, ↓reduceDIte]
        exact hWnew_disj.mono_right (Set.subset_iUnion W ⟨j.1, hj⟩)
      · exact (hij (Fin.ext (by omega))).elim

/-- Minimal shrinking of a finite separator `S` between `x` and `y`: produces `S* ⊆ S` separating
`x` and `y` such that every `s ∈ S*` has a neighbor in both the `x`-component and `y`-component of
`G - S*`. -/
private lemma exists_minimal_xy_separator {S : Set V} (hSfin : S.Finite) {x y : V}
    (hxS : x ∉ S) (hyS : y ∉ S) (hne : G.componentComplMk hxS ≠ G.componentComplMk hyS) :
    ∃ (S' : Set V) (hS'sub : S' ⊆ S),
      let hx' : x ∉ S' := fun h ↦ hxS (hS'sub h)
      let hy' : y ∉ S' := fun h ↦ hyS (hS'sub h)
      G.componentComplMk hx' ≠ G.componentComplMk hy' ∧
      ∀ s ∈ S',
        (∃ a ∈ (G.componentComplMk hx' : Set V), G.Adj s a) ∧
        (∃ b ∈ (G.componentComplMk hy' : Set V), G.Adj s b) := by
  classical
  let Pset : Set ℕ := {d : ℕ | ∃ (S' : Set V) (hsub : S' ⊆ S), S'.ncard = d ∧
    G.componentComplMk (fun h ↦ hxS (hsub h)) ≠ G.componentComplMk (fun h ↦ hyS (hsub h))}
  have hPne : Pset.Nonempty := ⟨S.ncard, S, Set.Subset.rfl, rfl, hne⟩
  obtain ⟨S', hS'sub, hS'card, hne'⟩ := Nat.sInf_mem hPne
  have hS'fin : S'.Finite := hSfin.subset hS'sub
  let hx' : x ∉ S' := fun h ↦ hxS (hS'sub h)
  let hy' : y ∉ S' := fun h ↦ hyS (hS'sub h)
  refine ⟨S', hS'sub, hne', fun s hs ↦ ?_⟩
  let S₁ : Set V := S' \ {s}
  have hS₁sub : S₁ ⊆ S := Set.sdiff_subset.trans hS'sub
  have hS₁lt : S₁.ncard < S'.ncard := by
    have := Set.ncard_sdiff_singleton_add_one hs hS'fin
    change (S' \ {s}).ncard < S'.ncard
    omega
  have hEq : G.componentComplMk (fun h ↦ hxS (hS₁sub h)) =
      G.componentComplMk (fun h ↦ hyS (hS₁sub h)) := by
    by_contra hne₁
    have hle : sInf Pset ≤ S₁.ncard := Nat.sInf_le ⟨S₁, hS₁sub, rfl, hne₁⟩
    omega
  obtain ⟨p⟩ := ConnectedComponent.exact hEq
  let ι : G.induce S₁ᶜ →g G := { toFun := Subtype.val, map_rel' := id }
  let pg : G.Walk x y := (p.map ι).toPath.1
  have hpg_notS₁ : ∀ z ∈ pg.support, z ∉ S₁ := by
    intro z hz
    have hz' := Walk.support_toPath_subset_support (p.map ι) hz
    rw [Walk.support_map, List.mem_map] at hz'
    obtain ⟨u, _, rfl⟩ := hz'
    exact u.2
  have hs_in_pg : s ∈ pg.support := by
    by_contra hs_not
    have hpg_notS' : ∀ z ∈ pg.support, z ∉ S' := fun z hz hzS' ↦
      hpg_notS₁ z hz ⟨hzS', fun hzs ↦ hs_not (hzs ▸ hz)⟩
    have hreach : (G.induce S'ᶜ).Reachable ⟨x, hx'⟩ ⟨y, hy'⟩ := ⟨pg.induce S'ᶜ hpg_notS'⟩
    exact hne' (ConnectedComponent.sound hreach)
  have hleft : ∃ a ∈ (G.componentComplMk hx' : Set V), G.Adj s a := by
    let p_pre := pg.takeUntil s hs_in_pg
    have hne_xs : x ≠ s := fun h ↦ hx' (h ▸ hs)
    have hx_in : x ∈ ({s}ᶜ : Set V) := hne_xs
    have hs_out : s ∉ ({s}ᶜ : Set V) := fun h ↦ h rfl
    obtain ⟨a, b, ha, _, hb_eq, hab, hpre⟩ := walk_exists_first_exit p_pre hx_in hs_out
    have hbs : b = s := Classical.not_not.mp hb_eq
    subst hbs
    have hnotS' : ∀ z ∈ (p_pre.takeUntil a ha).support, z ∉ S' := fun z hz hzS' ↦ by
      have hz_pg : z ∈ pg.support := Walk.support_takeUntil_subset_support pg hs_in_pg
        (Walk.support_takeUntil_subset_support p_pre ha hz)
      exact hpg_notS₁ z hz_pg ⟨hzS', hpre z hz⟩
    have hreach : (G.induce S'ᶜ).Reachable ⟨x, hx'⟩ ⟨a, hnotS' a (Walk.end_mem_support _)⟩ :=
      ⟨(p_pre.takeUntil a ha).induce S'ᶜ hnotS'⟩
    exact ⟨a, ⟨hnotS' a (Walk.end_mem_support _), (ConnectedComponent.sound hreach).symm⟩, hab.symm⟩
  have hright : ∃ b ∈ (G.componentComplMk hy' : Set V), G.Adj s b := by
    have hs_rev : s ∈ pg.reverse.support := by rwa [Walk.support_reverse, List.mem_reverse]
    let p_pre := pg.reverse.takeUntil s hs_rev
    have hne_ys : y ≠ s := fun h ↦ hy' (h ▸ hs)
    have hy_in : y ∈ ({s}ᶜ : Set V) := hne_ys
    have hs_out : s ∉ ({s}ᶜ : Set V) := fun h ↦ h rfl
    obtain ⟨b, c, hb, _, hc_eq, hbc, hpre⟩ := walk_exists_first_exit p_pre hy_in hs_out
    have hcs : c = s := Classical.not_not.mp hc_eq
    subst hcs
    have hnotS' : ∀ z ∈ (p_pre.takeUntil b hb).support, z ∉ S' := fun z hz hzS' ↦ by
      have hz_rev : z ∈ pg.reverse.support :=
        Walk.support_takeUntil_subset_support pg.reverse hs_rev
          (Walk.support_takeUntil_subset_support p_pre hb hz)
      rw [Walk.support_reverse, List.mem_reverse] at hz_rev
      exact hpg_notS₁ z hz_rev ⟨hzS', hpre z hz⟩
    have hreach : (G.induce S'ᶜ).Reachable ⟨y, hy'⟩ ⟨b, hnotS' b (Walk.end_mem_support _)⟩ :=
      ⟨(p_pre.takeUntil b hb).induce S'ᶜ hnotS'⟩
    exact ⟨b, ⟨hnotS' b (Walk.end_mem_support _), (ConnectedComponent.sound hreach).symm⟩, hbc.symm⟩
  exact ⟨hleft, hright⟩

/-- Lifting a walk in `G.bagTorso 𝒩 O` to a `G`-walk whose every vertex lies within `G`-distance
`≤ max L 1` of `treeBag 𝒩 O`, where `L` bounds the attached walk length. -/
private lemma lift_torso_walk_bounded_dist [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩) (O : TreeNode 𝒩)
    {L : ℕ}
    (hL : ∀ e ∈ 𝒩, ∀ u ∈ e.1 ∩ e.2, ∀ v ∈ e.1 ∩ e.2,
      ∃ w : G.Walk u v, w.length ≤ L ∧ ∀ z ∈ w.support, z = u ∨ z = v ∨ z ∈ e.1 \ e.2)
    {x y : treeBag 𝒩 O} (q : (G.bagTorso 𝒩 O).Walk x y) :
    ∃ p : G.Walk x.1 y.1,
      ∀ z ∈ p.support, ∃ b ∈ treeBag 𝒩 O, G.edist z b ≤ ((max L 1 : ℕ) : ℕ∞) := by
  induction q with
  | @nil a =>
    refine ⟨.nil, fun z hz ↦ ?_⟩
    have : z = a.1 := List.mem_singleton.mp hz
    subst this
    exact ⟨a.1, a.2, by simp⟩
  | @cons a b c hadj tl ih =>
    obtain ⟨ptl, hptl⟩ := ih
    have hstep : ∃ w : G.Walk a.1 b.1, w.length ≤ max L 1 := by
      rcases hadj.2 with hGadj | ⟨P, ⟨e, he, hdiff⟩, haP, hbP⟩
      · exact ⟨Walk.cons hGadj Walk.nil, by simp⟩
      · have hTD := isTreeDecomposition_treeGraph hconn h𝒩
        have hinter : treeBag 𝒩 O ∩ treeBag 𝒩 P = e.1 ∩ e.2 := by
          rw [← hTD.edgeSep_inter_eq ⟨e, he, hdiff⟩,
            edgeSep_treeGraph_eq_swap hconn h𝒩 he hdiff,
            Prod.fst_swap, Prod.snd_swap, Set.inter_comm]
        obtain ⟨w, hwlen, _⟩ := hL e he a.1 (hinter ▸ ⟨a.2, haP⟩) b.1 (hinter ▸ ⟨b.2, hbP⟩)
        exact ⟨w, hwlen.trans (le_max_left L 1)⟩
    obtain ⟨w, hwlen⟩ := hstep
    refine ⟨w.append ptl, fun z hz ↦ ?_⟩
    rcases mem_support_append_or hz with hzw | hztl
    · refine ⟨a.1, a.2, ?_⟩
      classical
      have hd : G.edist a.1 z ≤ ((w.takeUntil z hzw).length : ℕ∞) := G.edist_le _
      have hle : (w.takeUntil z hzw).length ≤ max L 1 :=
        (Walk.length_takeUntil_le_length w hzw).trans hwlen
      rw [G.edist_comm]
      exact hd.trans (by exact_mod_cast hle)
    · exact hptl z hztl

/-- **Infinite-Bag End-Size Lower Bound**: under property `(*_k)` on a canonical nested tight tree
decomposition of a locally finite connected quasi-transitive graph, any end `ω` whose end-component
outside every `≤ k`-separator infinitely meets an infinite bag `treeBag 𝒩 t` has size at least
`k + 1`. -/
theorem endSize_ge_succ_of_infinite_bag [G.LocallyFinite] (hconn : G.Connected)
    (hqt : G.IsQuasiTransitive) {k : ℕ} {𝒩 : Set (Set V × Set V)}
    (h𝒩 : G.IsNestedTightFamily k 𝒩) (hinv : G.IsAutInvariant 𝒩)
    (hstar : ∀ (O : TreeNode 𝒩) (S : Set V), S.Finite → S.ncard ≤ k →
      ∀ C₁ C₂ : G.ComponentCompl S,
        ((C₁ : Set V) ∩ treeBag 𝒩 O).Infinite →
        ((C₂ : Set V) ∩ treeBag 𝒩 O).Infinite → C₁ = C₂)
    (t : TreeNode 𝒩) (htinf : (treeBag 𝒩 t).Infinite) (ω : G.GraphEnd)
    (hω : ∀ (S : Set V) (hS : S.Finite), S.ncard ≤ k →
      ((ω.endComponent hS : Set V) ∩ treeBag 𝒩 t).Infinite) :
    ((k + 1 : ℕ) : ℕ∞) ≤ ω.endSize := by
  classical
  by_contra hnot
  have hsize : ω.endSize ≤ (k : ℕ∞) := by
    have hlt : ω.endSize < ((k + 1 : ℕ) : ℕ∞) := lt_of_not_ge hnot
    have hne_top : ω.endSize ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne_top
    rw [← hm] at hlt ⊢
    have hmlt : m < k + 1 := by exact_mod_cast hlt
    exact_mod_cast Nat.le_of_lt_succ hmlt
  let _ : (G.bagTorso 𝒩 t).LocallyFinite := locallyFiniteBagTorso hconn h𝒩 t
  have : Infinite (treeBag 𝒩 t) := htinf.to_subtype
  obtain ⟨v₀, hv₀⟩ := htinf.nonempty
  obtain ⟨r_t, -⟩ := exists_ray_of_infinite_connected (connected_bagTorso hconn h𝒩 t htinf.nonempty)
    ⟨v₀, hv₀⟩
  obtain ⟨L, hL⟩ := exists_uniform_attached_walk_length hconn hqt h𝒩
  let L' : ℕ := max L 1
  have hstep : ∀ n : ℕ, ∃ (S : Set V) (hSfin : S.Finite) (s a b z : V),
      S.ncard ≤ k ∧ s ∈ S ∧ a ∉ S ∧ b ∉ S ∧
      G.Adj s a ∧ G.Adj s b ∧ z ∈ treeBag 𝒩 t ∧ G.edist s z ≤ (L' : ℕ∞) ∧
      ∃ (ha : a ∉ S) (hb : b ∉ S),
        G.componentComplMk ha ≠ G.componentComplMk hb ∧
        (∃ F : Set V, F.Finite ∧ n + 1 ≤ F.ncard ∧
          F ⊆ (G.componentComplMk ha : Set V) ∩ treeBag 𝒩 t) ∧
        ((G.componentComplMk hb : Set V) ∩ treeBag 𝒩 t).Infinite := by
    intro n
    obtain ⟨W, hW, hWdisj⟩ := exists_disjoint_connected_bag_blocks hconn h𝒩 t r_t (k + 1) (n + 1)
    let A : Set V := ⋃ i : Fin (k + 1), W i
    have hAfin : A.Finite := Set.finite_iUnion fun i ↦ (hW i).1
    obtain ⟨S₀, hS₀fin, hS₀card, hdisjAS₀⟩ :=
      exists_separator_avoid_endComponent_of_endSize_le hconn ω hsize hAfin
    have hex_i : ∃ i : Fin (k + 1), Disjoint (W i) S₀ := by
      by_contra hall
      push Not at hall
      have hne : ∀ i : Fin (k + 1), (W i ∩ S₀).Nonempty := fun i ↦
        Set.not_disjoint_iff_nonempty_inter.mp (hall i)
      let f : Fin (k + 1) → S₀ := fun i ↦ ⟨(hne i).choose, (hne i).choose_spec.2⟩
      have hfinj : Function.Injective f := fun i j hij ↦ by
        by_contra hne_ij
        have h1 : (hne i).choose ∈ W i := (hne i).choose_spec.1
        have h2 : (hne j).choose ∈ W j := (hne j).choose_spec.1
        have heq : (hne i).choose = (hne j).choose := congrArg (Subtype.val : S₀ → V) hij
        exact Set.disjoint_left.mp (hWdisj i j hne_ij) h1 (heq ▸ h2)
      have : Finite S₀ := hS₀fin.to_subtype
      have hcard := Nat.card_le_card_of_injective f hfinj
      rw [Nat.card_fin, Nat.card_coe_set_eq] at hcard
      omega
    obtain ⟨i₀, hi₀disj⟩ := hex_i
    let F : Set V := W i₀ ∩ treeBag 𝒩 t
    have hFfin : F.Finite := (hW i₀).1.subset Set.inter_subset_left
    have hFcard : n + 1 ≤ F.ncard := (hW i₀).2.2
    have hFne : F.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨x, hxW, hxbag⟩ := hFne
    have hxS₀ : x ∉ S₀ := fun h ↦ Set.disjoint_left.mp hi₀disj hxW h
    have hW_sub_Dx : W i₀ ⊆ (G.componentComplMk hxS₀ : Set V) := by
      intro w hwW
      have hwS₀ : w ∉ S₀ := fun h ↦ Set.disjoint_left.mp hi₀disj hwW h
      obtain ⟨p⟩ := (hW i₀).2.1.preconnected ⟨w, hwW⟩ ⟨x, hxW⟩
      let ι : G.induce (W i₀) →g G.induce S₀ᶜ :=
        { toFun := fun u ↦ ⟨u.1, fun h ↦ Set.disjoint_left.mp hi₀disj u.2 h⟩, map_rel' := id }
      exact ⟨hwS₀, ConnectedComponent.sound ⟨p.map ι⟩⟩
    obtain ⟨y, hyC, hybag⟩ := (hω S₀ hS₀fin hS₀card).nonempty
    have hyS₀ : y ∉ S₀ := hyC.1
    have hne_xy : G.componentComplMk hxS₀ ≠ G.componentComplMk hyS₀ := by
      intro heq
      have hxC : x ∈ (ω.endComponent hS₀fin : Set V) := ⟨hxS₀, heq.trans hyC.2⟩
      exact Set.disjoint_left.mp hdisjAS₀ (Set.mem_iUnion.mpr ⟨i₀, hxW⟩) hxC
    obtain ⟨S, hSsub, hne_S, htight_S⟩ := exists_minimal_xy_separator hS₀fin hxS₀ hyS₀ hne_xy
    have hSfin : S.Finite := hS₀fin.subset hSsub
    have hScard : S.ncard ≤ k := (Set.ncard_le_ncard hSsub hS₀fin).trans hS₀card
    let hxS : x ∉ S := fun h ↦ hxS₀ (hSsub h)
    let hyS : y ∉ S := fun h ↦ hyS₀ (hSsub h)
    obtain ⟨q⟩ := preconnected_bagTorso hconn h𝒩 t ⟨x, hxbag⟩ ⟨y, hybag⟩
    obtain ⟨plift, hplift⟩ := lift_torso_walk_bounded_dist hconn h𝒩 t hL q
    have hex_s : ∃ s ∈ plift.support, s ∈ S := by
      by_contra hno
      push Not at hno
      have hreach : (G.induce Sᶜ).Reachable ⟨x, hxS⟩ ⟨y, hyS⟩ := ⟨plift.induce Sᶜ hno⟩
      exact hne_S (ConnectedComponent.sound hreach)
    obtain ⟨s, hs_supp, hsS⟩ := hex_s
    obtain ⟨z, hzbag, hsz⟩ := hplift s hs_supp
    obtain ⟨⟨a, haDx, hsa⟩, ⟨b, hbCy, hsb⟩⟩ := htight_S s hsS
    have haS : a ∉ S := haDx.1
    have hbS : b ∉ S := hbCy.1
    have hDa_eq : G.componentComplMk haS = G.componentComplMk hxS := haDx.2
    have hCb_eq : G.componentComplMk hbS = G.componentComplMk hyS := hbCy.2
    have hDx_sub : (G.componentComplMk hxS₀ : Set V) ⊆ (G.componentComplMk hxS : Set V) := by
      intro w hw
      obtain ⟨p⟩ := ConnectedComponent.exact hw.2
      let ι : G.induce S₀ᶜ →g G.induce Sᶜ :=
        { toFun := fun u ↦ ⟨u.1, fun h ↦ u.2 (hSsub h)⟩, map_rel' := id }
      exact ⟨fun h ↦ hw.1 (hSsub h), ConnectedComponent.sound ⟨p.map ι⟩⟩
    have hCy_sub : (ω.endComponent hS₀fin : Set V) ⊆ (G.componentComplMk hyS : Set V) := by
      intro w hw
      have hw' : w ∈ (G.componentComplMk hyS₀ : Set V) := ⟨hw.1, hw.2.trans hyC.2.symm⟩
      obtain ⟨p⟩ := ConnectedComponent.exact hw'.2
      let ι : G.induce S₀ᶜ →g G.induce Sᶜ :=
        { toFun := fun u ↦ ⟨u.1, fun h ↦ u.2 (hSsub h)⟩, map_rel' := id }
      exact ⟨fun h ↦ hw.1 (hSsub h), ConnectedComponent.sound ⟨p.map ι⟩⟩
    have hFsub : F ⊆ (G.componentComplMk haS : Set V) ∩ treeBag 𝒩 t := fun w hw ↦
      ⟨hDa_eq ▸ hDx_sub (hW_sub_Dx hw.1), hw.2⟩
    have hsub_Cb : (ω.endComponent hS₀fin : Set V) ∩ treeBag 𝒩 t ⊆
        (G.componentComplMk hbS : Set V) ∩ treeBag 𝒩 t := fun w hw ↦
      ⟨hCb_eq ▸ hCy_sub hw.1, hw.2⟩
    have hCb_inf_n : ((G.componentComplMk hbS : Set V) ∩ treeBag 𝒩 t).Infinite :=
      (hω S₀ hS₀fin hS₀card).mono hsub_Cb
    refine ⟨S, hSfin, s, a, b, z, hScard, hsS, haS, hbS, hsa, hsb, hzbag, hsz, haS, hbS,
      by rw [hDa_eq, hCb_eq]; exact hne_S, ⟨F, hFfin, hFcard, hFsub⟩, hCb_inf_n⟩
  choose S hSfin s a b z hScard hsS haS hbS hsa hsb hzbag hsz haS' hbS' hne_ab hF_ex hCb_inf
    using hstep
  have : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
  let rep : MulAction.orbitRel.Quotient (G ≃g G) V → V := fun o ↦ o.exists_rep.choose
  have hrep (o : MulAction.orbitRel.Quotient (G ≃g G) V) :
      Quotient.mk (MulAction.orbitRel (G ≃g G) V) (rep o) = o := o.exists_rep.choose_spec
  let F₀ : Set V := Set.range rep
  have hF₀fin : F₀.Finite := Set.finite_range rep
  have hshift : ∀ n : ℕ, ∃ g : G ≃g G, g (s n) ∈ F₀ := fun n ↦ by
    let o := Quotient.mk (MulAction.orbitRel (G ≃g G) V) (s n)
    obtain ⟨g, hg⟩ := Quotient.exact (hrep o)
    exact ⟨g, ⟨o, hg.symm⟩⟩
  choose g hgF₀ using hshift
  let B_near : Set V := ⋃ u ∈ F₀, G.ball u ((L' + 1 : ℕ) : ℕ∞)
  have hB_near_fin : B_near.Finite := hF₀fin.biUnion fun u _ ↦ finite_ball u (L' + 1)
  let O_near : Set (TreeNode 𝒩) := ⋃ w ∈ B_near, {O : TreeNode 𝒩 | w ∈ treeBag 𝒩 O}
  have hO_near_fin : O_near.Finite :=
    hB_near_fin.biUnion fun w _ ↦ finite_bagFiber_treeGraph hconn h𝒩 w
  let N_near : Set V := ⋃ u ∈ F₀, G.neighborSet u
  have hN_near_fin : N_near.Finite := hF₀fin.biUnion fun u _ ↦ Set.toFinite (G.neighborSet u)
  let TupleSet : Set (TreeNode 𝒩 × V × V × V) :=
    O_near ×ˢ (F₀ ×ˢ (N_near ×ˢ N_near))
  have hTupleFin : TupleSet.Finite :=
    hO_near_fin.prod (hF₀fin.prod (hN_near_fin.prod hN_near_fin))
  have hTupleMem : ∀ n : ℕ,
      (t.smul hinv (g n), g n (s n), g n (a n), g n (b n)) ∈ TupleSet := fun n ↦ by
    refine ⟨?_, hgF₀ n, Set.mem_biUnion (hgF₀ n) ((g n).map_rel_iff.mpr (hsa n)),
      Set.mem_biUnion (hgF₀ n) ((g n).map_rel_iff.mpr (hsb n))⟩
    have hgz_bag : g n (z n) ∈ treeBag 𝒩 (t.smul hinv (g n)) := by
      rw [treeBag_smul]; exact ⟨z n, hzbag n, rfl⟩
    have hgz_ball : g n (z n) ∈ G.ball (g n (s n)) ((L' + 1 : ℕ) : ℕ∞) := by
      rw [mem_ball, G.edist_comm]
      have hne_top : G.edist (s n) (z n) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top L') (hsz n)
      obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne_top
      have hle1 : G.edist (g n (s n)) (g n (z n)) ≤ ((p.map (g n).toHom).length : ℕ∞) :=
        G.edist_le _
      rw [Walk.length_map, hp] at hle1
      exact hle1.trans_lt ((hsz n).trans_lt (by exact_mod_cast Nat.lt_succ_self L'))
    exact Set.mem_biUnion (Set.mem_biUnion (hgF₀ n) hgz_ball) hgz_bag
  obtain ⟨ψ, ⟨tStar, s₀, a₀, b₀⟩, hψ_mono, _, hψ_const⟩ :=
    exists_strictMono_const_of_finite_range hTupleFin hTupleMem
  have ht_const (m : ℕ) : t.smul hinv (g (ψ m)) = tStar := congrArg Prod.fst (hψ_const m)
  have ha_const (m : ℕ) : g (ψ m) (a (ψ m)) = a₀ := congrArg (fun x ↦ x.2.2.1) (hψ_const m)
  have hb_const (m : ℕ) : g (ψ m) (b (ψ m)) = b₀ := congrArg (fun x ↦ x.2.2.2) (hψ_const m)
  let S_sh (m : ℕ) : Set V := g (ψ m) '' S (ψ m)
  have hS_sh_fin (m : ℕ) : (S_sh m).Finite := (hSfin (ψ m)).image _
  have hS_sh_card (m : ℕ) : (S_sh m).ncard ≤ k := by
    rw [Set.ncard_image_of_injective _ (g (ψ m)).injective]; exact hScard (ψ m)
  obtain ⟨φ, T_inf, hφ_mono, hTfin, hTcard, hTsub, hTstab⟩ :=
    exists_subseq_stabilizing_finset (G := G) s₀ k S_sh hS_sh_fin hS_sh_card
  let idx (m : ℕ) : ℕ := ψ (φ m)
  have hidx_mono : StrictMono idx := hψ_mono.comp hφ_mono
  have ha₀_notT : a₀ ∉ T_inf := fun haT ↦ by
    obtain ⟨u, huS, hua⟩ := hTsub 0 haT
    have hua' : u = a (idx 0) := (g (idx 0)).injective (hua.trans (ha_const (φ 0)).symm)
    exact haS (idx 0) (hua' ▸ huS)
  have hb₀_notT : b₀ ∉ T_inf := fun hbT ↦ by
    obtain ⟨u, huS, hub⟩ := hTsub 0 hbT
    have hub' : u = b (idx 0) := (g (idx 0)).injective (hub.trans (hb_const (φ 0)).symm)
    exact hbS (idx 0) (hub' ▸ huS)
  let Ca : G.ComponentCompl T_inf := G.componentComplMk ha₀_notT
  let Cb : G.ComponentCompl T_inf := G.componentComplMk hb₀_notT
  have hCa_ne_Cb : Ca ≠ Cb := by
    intro hEq
    obtain ⟨p⟩ := ConnectedComponent.exact hEq
    let ι : G.induce T_infᶜ →g G := { toFun := Subtype.val, map_rel' := id }
    let pg : G.Walk a₀ b₀ := p.map ι
    have hpg_notT : ∀ w ∈ pg.support, w ∉ T_inf := fun w hw ↦ by
      rw [Walk.support_map, List.mem_map] at hw
      obtain ⟨u, _, rfl⟩ := hw; exact u.2
    obtain ⟨R, hR⟩ := exists_subset_ball_of_finite hconn s₀ pg.support.finite_toSet
    obtain ⟨N, hN⟩ := hTstab R
    have hpg_notSh : ∀ w ∈ pg.support, w ∉ S_sh (φ N) := fun w hw hwSh ↦ by
      have hmem : w ∈ (S_sh (φ N) \ T_inf) ∩ G.ball s₀ (R : ℕ∞) :=
        ⟨⟨hwSh, hpg_notT w hw⟩, hR hw⟩
      rw [hN N le_rfl] at hmem; exact hmem
    let pg_back : G.Walk (a (idx N)) (b (idx N)) :=
      (pg.map (g (idx N)).symm.toHom).copy
        (by rw [← ha_const (φ N)]; exact (g (idx N)).symm_apply_apply _)
        (by rw [← hb_const (φ N)]; exact (g (idx N)).symm_apply_apply _)
    have hback_notS : ∀ w ∈ pg_back.support, w ∉ S (idx N) := fun w hw hwS ↦ by
      rw [Walk.support_copy, Walk.support_map, List.mem_map] at hw
      obtain ⟨u, hu, rfl⟩ := hw
      have huSh : u ∈ S_sh (φ N) := ⟨(g (idx N)).symm u, hwS, (g (idx N)).apply_symm_apply u⟩
      exact hpg_notSh u hu huSh
    have hreach : (G.induce (S (idx N))ᶜ).Reachable ⟨a (idx N), haS' (idx N)⟩
        ⟨b (idx N), hbS' (idx N)⟩ := ⟨pg_back.induce _ hback_notS⟩
    exact hne_ab (idx N) (ConnectedComponent.sound hreach)
  have hCa_inf : ((Ca : Set V) ∩ treeBag 𝒩 tStar).Infinite := by
    intro hfin
    let M := ((Ca : Set V) ∩ treeBag 𝒩 tStar).ncard
    obtain ⟨Fm, hFm_fin, hFm_card, hFm_sub⟩ := hF_ex (idx M)
    have hsub_Ca : g (idx M) '' Fm ⊆ (Ca : Set V) ∩ treeBag 𝒩 tStar := by
      rintro _ ⟨w, hwFm, rfl⟩
      have ⟨hwC, hwbag⟩ := hFm_sub hwFm
      refine ⟨?_, ?_⟩
      · obtain ⟨p⟩ := ConnectedComponent.exact hwC.2
        let ι : G.induce (S (idx M))ᶜ →g G.induce T_infᶜ :=
          { toFun := fun u ↦ ⟨g (idx M) u.1, fun huT ↦ by
              obtain ⟨v, hvS, hvEq⟩ := hTsub M huT
              exact u.2 ((g (idx M)).injective hvEq ▸ hvS)⟩
            map_rel' := fun hadj ↦ (g (idx M)).map_rel_iff.mpr hadj }
        have hend : ι ⟨a (idx M), haS' (idx M)⟩ = ⟨a₀, ha₀_notT⟩ := Subtype.ext (ha_const (φ M))
        have hreach : (G.induce T_infᶜ).Reachable
            ⟨g (idx M) w, fun hwT ↦ by
              obtain ⟨v, hvS, hvEq⟩ := hTsub M hwT
              exact hwC.1 ((g (idx M)).injective hvEq ▸ hvS)⟩
            ⟨a₀, ha₀_notT⟩ := ⟨(p.map ι).copy rfl hend⟩
        exact ⟨fun hwT ↦ by
            obtain ⟨v, hvS, hvEq⟩ := hTsub M hwT
            exact hwC.1 ((g (idx M)).injective hvEq ▸ hvS),
          ConnectedComponent.sound hreach⟩
      · rw [← ht_const (φ M), treeBag_smul]; exact ⟨w, hwbag, rfl⟩
    have hcard_le := Set.ncard_le_ncard hsub_Ca hfin
    rw [Set.ncard_image_of_injective _ (g (idx M)).injective] at hcard_le
    have hMle : M ≤ idx M := hidx_mono.id_le M
    omega
  have hCb_inf' : ((Cb : Set V) ∩ treeBag 𝒩 tStar).Infinite := by
    have hsub_Cb : g (idx 0) '' ((G.componentComplMk (hbS' (idx 0)) : Set V) ∩ treeBag 𝒩 t) ⊆
        (Cb : Set V) ∩ treeBag 𝒩 tStar := by
      rintro _ ⟨w, ⟨hwC, hwbag⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨p⟩ := ConnectedComponent.exact hwC.2
        let ι : G.induce (S (idx 0))ᶜ →g G.induce T_infᶜ :=
          { toFun := fun u ↦ ⟨g (idx 0) u.1, fun huT ↦ by
              obtain ⟨v, hvS, hvEq⟩ := hTsub 0 huT
              exact u.2 ((g (idx 0)).injective hvEq ▸ hvS)⟩
            map_rel' := fun hadj ↦ (g (idx 0)).map_rel_iff.mpr hadj }
        have hend : ι ⟨b (idx 0), hbS' (idx 0)⟩ = ⟨b₀, hb₀_notT⟩ := Subtype.ext (hb_const (φ 0))
        have hreach : (G.induce T_infᶜ).Reachable
            ⟨g (idx 0) w, fun hwT ↦ by
              obtain ⟨v, hvS, hvEq⟩ := hTsub 0 hwT
              exact hwC.1 ((g (idx 0)).injective hvEq ▸ hvS)⟩
            ⟨b₀, hb₀_notT⟩ := ⟨(p.map ι).copy rfl hend⟩
        exact ⟨fun hwT ↦ by
            obtain ⟨v, hvS, hvEq⟩ := hTsub 0 hwT
            exact hwC.1 ((g (idx 0)).injective hvEq ▸ hvS),
          ConnectedComponent.sound hreach⟩
      · rw [← ht_const (φ 0), treeBag_smul]; exact ⟨w, hwbag, rfl⟩
    exact ((hCb_inf (idx 0)).image (g (idx 0)).injective.injOn).mono hsub_Cb
  exact hCa_ne_Cb (hstar tStar T_inf hTfin hTcard Ca Cb hCa_inf hCb_inf')

end InfiniteBagEndSize

end SimpleGraph
