module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.TutteTorso

/-!
# Level-1 Block-Cut Tree and Canonical Finite Tree Center

Canonical Level-1 block-cut tree `nestedOneSeps G`, Level-1 bag properties, and `finiteTreeCenter`.
-/

@[expose] public section

namespace SimpleGraph

variable {V W I J : Type*}

/-- Induced subgraph of a locally finite graph is locally finite. -/
@[instance_reducible]
noncomputable def locallyFiniteInduce {G : SimpleGraph V} [G.LocallyFinite] (S : Set V) :
    (G.induce S).LocallyFinite := fun v ↦
  Fintype.ofInjective (fun w : (G.induce S).neighborSet v ↦ (⟨w.1.1, w.2⟩ : G.neighborSet v.1))
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : G.neighborSet v.1 → V) h))

/-- Proper `1`-separations of `G`. -/
def oneSeps (G : SimpleGraph V) : Set (Set V × Set V) :=
  {s | G.IsSeparation s.1 s.2 ∧ (s.1 ∩ s.2).encard ≤ 1 ∧
    (s.1 \ s.2).Nonempty ∧ (s.2 \ s.1).Nonempty}

/-- Totally nested proper `1`-separations of `G`. -/
def nestedOneSeps (G : SimpleGraph V) : Set (Set V × Set V) :=
  {s ∈ oneSeps G | ∀ t ∈ oneSeps G, SepNested s t}

private lemma sep_or {G : SimpleGraph V} {A B : Set V} (h : G.IsSeparation A B) (z : V) :
    z ∈ A ∨ z ∈ B := show z ∈ A ∪ B from h.1.symm ▸ Set.mem_univ z

private lemma mem_comp_of_adj {G : SimpleGraph V} {K : Set V} {u v : V} {C : G.ComponentCompl K}
    (hu : u ∈ C) (hv : v ∉ K) (huv : G.Adj u v) : v ∈ C :=
  ⟨hv, (ConnectedComponent.eq.mpr (Adj.reachable (G := G.induce Kᶜ)
    (u := ⟨u, hu.1⟩) (v := ⟨v, hv⟩) huv).symm).trans hu.2⟩

private lemma oneSeps_swap {G : SimpleGraph V} {s : Set V × Set V} (hs : s ∈ oneSeps G) :
    s.swap ∈ oneSeps G :=
  ⟨hs.1.symm, by rw [Prod.fst_swap, Prod.snd_swap, Set.inter_comm]; exact hs.2.1,
    hs.2.2.2, hs.2.2.1⟩

private lemma mapSep_mem_oneSeps {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂)
    {s : Set V × Set V} (hs : s ∈ oneSeps G₁) : mapSep e.toEquiv s ∈ oneSeps G₂ :=
  ⟨hs.1.mapIso e, by
    rw [mapSep_fst, mapSep_snd, ← Set.image_inter e.toEquiv.injective,
      e.toEquiv.injective.encard_image]; exact hs.2.1,
    Set.image_sdiff e.toEquiv.injective s.1 s.2 ▸ hs.2.2.1.image e.toEquiv,
    Set.image_sdiff e.toEquiv.injective s.2 s.1 ▸ hs.2.2.2.image e.toEquiv⟩

lemma mapSep_mem_nestedOneSeps_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) {s : Set V × Set V} :
    mapSep e.toEquiv s ∈ nestedOneSeps G₂ ↔ s ∈ nestedOneSeps G₁ := by
  have hsym : e.symm.toEquiv = e.toEquiv.symm := rfl
  have h1 : ∀ {t}, mapSep e.toEquiv t ∈ oneSeps G₂ ↔ t ∈ oneSeps G₁ := fun {t} ↦
    ⟨fun h ↦ by have h' := mapSep_mem_oneSeps e.symm h; rwa [hsym, mapSep_symm_apply] at h',
      mapSep_mem_oneSeps e⟩
  refine ⟨fun ⟨hs, hn⟩ ↦ ⟨h1.mp hs, fun t ht ↦ (sepNested_mapSep_iff e.toEquiv).mp
    (hn _ (h1.mpr ht))⟩, fun ⟨hs, hn⟩ ↦ ⟨h1.mpr hs, fun t ht ↦ ?_⟩⟩
  have h := (sepNested_mapSep_iff e.toEquiv).mpr (hn _ (mapSep_mem_oneSeps e.symm ht))
  rwa [hsym, mapSep_apply_symm] at h

theorem oneSeps_inter_eq_singleton {G : SimpleGraph V} (hconn : G.Connected)
    {s : Set V × Set V} (hs : s ∈ oneSeps G) :
    ∃ x : V, s.1 ∩ s.2 = {x} := by
  obtain ⟨a, ha, -⟩ := hs.2.2.1; obtain ⟨b, hb, -⟩ := hs.2.2.2
  obtain ⟨p⟩ := hconn.preconnected a b
  obtain ⟨x, -, hx⟩ := hs.1.exists_mem_inter_of_walk ha hb p
  exact ⟨x, (Set.encard_le_one_iff_subsingleton.mp hs.2.1).eq_singleton_of_mem hx⟩

theorem isNestedTreeSet_nestedOneSeps {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) : G.IsNestedTreeSet (nestedOneSeps G) := by
  have htight : ∀ s ∈ nestedOneSeps G, G.IsTightSeparation s.1 s.2 := fun s ⟨hs, _⟩ ↦ by
    obtain ⟨a, ha⟩ := hs.2.2.1; obtain ⟨b, hb⟩ := hs.2.2.2
    let C₁ := G.componentComplMk (K := s.1 ∩ s.2) fun h ↦ ha.2 h.2
    let C₂ := G.componentComplMk (K := s.1 ∩ s.2) fun h ↦ hb.2 h.1
    have hadj : ∀ (C : G.ComponentCompl (s.1 ∩ s.2)) z, z ∈ s.1 ∩ s.2 → ∃ u ∈ C, G.Adj z u :=
      fun C z hz ↦ by
        obtain ⟨c, hc⟩ := C.nonempty; obtain ⟨p⟩ := hconn.preconnected c z
        induction p with
        | nil => exact (hc.1 hz).elim
        | @cons u v _ huv _ ih =>
          by_cases hv : v ∈ s.1 ∩ s.2
          · exact ⟨u, hc, Set.encard_le_one_iff_subsingleton.mp hs.2.1 hv hz ▸ huv.symm⟩
          · exact ih hz (mem_comp_of_adj hc hv huv)
    exact ⟨hs.1, C₁, C₂,
      fun _ ⟨_, hz⟩ ↦ let ⟨w⟩ := ConnectedComponent.exact hz.symm; walk_subset_sdiff_left hs.1 ha w,
      fun _ ⟨_, hz⟩ ↦ let ⟨w⟩ := ConnectedComponent.exact hz.symm
        walk_subset_sdiff_left hs.1.symm hb
          (w.map ⟨fun y ↦ ⟨y.1, by simpa [Set.inter_comm] using y.2⟩, id⟩),
      hadj C₁, hadj C₂⟩
  have hbetween : ∀ u v : V, {s ∈ nestedOneSeps G | u ∈ s.1 \ s.2 ∧ v ∈ s.2 \ s.1}.Finite :=
    fun u v ↦ (finite_orderOne_separations_between hconn u v).subset
      fun _ ⟨hs, hu, hv⟩ ↦ ⟨hs.1.1, hs.1.2.1, hu, hv⟩
  exact ⟨htight, fun _ hs ↦ ⟨oneSeps_swap hs.1, fun t ht ↦ (hs.2 t ht).swap_left⟩,
    fun _ hs t ht ↦ hs.2 t ht.1, hbetween, finite_mem_inter_of_finite_between htight hbetween⟩

private lemma oneComponentSep_mem_nestedOneSeps {G : SimpleGraph V} (hconn : G.Connected)
    {x : V} (C₀ : G.ComponentCompl ({x} : Set V)) (hother : ∃ C₁, C₁ ≠ C₀) :
    ((C₀ : Set V) ∪ {x}, (C₀ : Set V)ᶜ) ∈ nestedOneSeps G := by
  classical
  refine ⟨?_, fun t ht ↦ ?_⟩
  · exact ⟨⟨Set.eq_univ_of_forall fun z ↦ (Classical.em (z ∈ (C₀ : Set V))).imp .inl id,
      fun _ ⟨ha, ha2⟩ _ ⟨hb2, hb1⟩ hab ↦ ha.elim
        (fun ha ↦ hb2 (mem_comp_of_adj ha (fun h ↦ hb1 (.inr h)) hab))
        fun h ↦ ha2 fun hc ↦ hc.1 h⟩,
      (Set.encard_le_encard (s := ((C₀ : Set V) ∪ {x}) ∩ (C₀ : Set V)ᶜ)
        fun _ h ↦ h.1.resolve_left h.2).trans_eq (Set.encard_singleton x),
      let ⟨a, ha⟩ := C₀.nonempty; ⟨a, .inl ha, fun h ↦ h ha⟩,
      let ⟨C₁, hne⟩ := hother; let ⟨b, hb, hbC⟩ := C₁.nonempty
      have hb0 : b ∉ (C₀ : Set V) := fun h ↦ hne (hbC.symm.trans h.2)
      ⟨b, hb0, fun h ↦ h.elim hb0 hb⟩⟩
  · obtain ⟨y, hy_eq⟩ := oneSeps_inter_eq_singleton hconn ht
    by_cases hyx : y = x
    · subst hyx; obtain ⟨a, ha⟩ := C₀.nonempty
      wlog ha1 : a ∈ t.1 generalizing t with H
      · exact (H t.swap (oneSeps_swap ht)
          (by rw [Prod.fst_swap, Prod.snd_swap, Set.inter_comm, hy_eq])
          ((sep_or ht.1 a).resolve_left ha1)).swap_right
      have hC : (C₀ : Set V) ⊆ t.1 \ t.2 := fun _ hz ↦
        let ⟨w⟩ := ConnectedComponent.exact (ha.2.trans hz.2.symm)
        walk_subset_sdiff_left ht.1 ⟨ha1, fun h ↦ ha.1 (hy_eq ▸ ⟨ha1, h⟩)⟩
          (w.map ⟨fun u ↦ ⟨u.1, hy_eq.symm ▸ u.2⟩, id⟩)
      exact .inl ⟨fun _ hz ↦ hz.elim (fun h ↦ (hC h).1) fun h ↦ (hy_eq.symm ▸ h).1,
        fun _ hz hC' ↦ (hC hC').2 hz⟩
    · wlog hx1 : x ∈ t.1 generalizing t with H
      · exact (H t.swap (oneSeps_swap ht)
          (by rw [Prod.fst_swap, Prod.snd_swap, Set.inter_comm, hy_eq])
          ((sep_or ht.1 x).resolve_left hx1)).swap_right
      have hy' : ∀ {z}, z ∈ t.1 → z ∈ t.2 → z = y := fun h1 h2 ↦
        Set.mem_singleton_iff.mp (hy_eq ▸ ⟨h1, h2⟩)
      have hx2 : x ∉ t.2 := fun h ↦ hyx (hy' hx1 h).symm
      let M := G.componentComplMk (K := {x}) hyx
      have ht2 : t.2 ⊆ (M : Set V) := fun w hw ↦ by
        obtain ⟨p⟩ := hconn.preconnected w x
        suffices ∀ {u z} (p : G.Walk u z), u ∈ t.2 → z = x → u ∈ (M : Set V) from this p hw rfl
        intro _ _ p; induction p with
        | nil => exact fun hu hz ↦ (hx2 (hz ▸ hu)).elim
        | @cons u v _ huv _ ih =>
          intro hu hz
          by_cases hu1 : u ∈ t.1
          · exact hy' hu1 hu ▸ ⟨hyx, rfl⟩
          · exact mem_comp_of_adj
              (ih (Classical.byContradiction fun hv2 ↦
                ht.1.2 ⟨(sep_or ht.1 v).resolve_right hv2, hv2⟩ ⟨hu, hu1⟩ huv.symm) hz)
              (fun h ↦ hx2 (h ▸ hu)) huv.symm
      rcases eq_or_ne M C₀ with rfl | hMC
      · exact .inr (.inr (.inl ⟨fun z hzn ↦ (sep_or ht.1 z).resolve_right fun h ↦ hzn (ht2 h),
          fun _ hz ↦ .inl (ht2 hz)⟩))
      · have hd : ∀ z ∈ t.2, z ∉ (C₀ : Set V) := fun _ hz hC ↦ hMC ((ht2 hz).2.symm.trans hC.2)
        exact .inl ⟨fun z hz ↦ hz.elim
          (fun hC ↦ (sep_or ht.1 z).resolve_right fun h ↦ hd z h hC) (· ▸ hx1), hd⟩

private lemma levelOneBag_walk {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected)
    (O : TreeSetVertex (nestedOneSeps G)) {a b : treeSetBag (nestedOneSeps G) O}
    (p : G.Walk a.1 b.1) :
    ∃ q : (G.induce (treeSetBag (nestedOneSeps G) O)).Walk a b,
      ∀ z ∈ q.support, z.1 ∈ p.support := by
  set Y := treeSetBag (nestedOneSeps G) O
  have heq : G.subsetTorso Y = G.induce Y := by
    ext u v
    refine ⟨fun hadj ↦ hadj.2.elim id fun ⟨x, y, hux, hvy, ⟨q⟩⟩ ↦ False.elim ?_,
      fun h ↦ induce_le_subsetTorso G Y h⟩
    obtain ⟨s, hsO, hxs, hsub⟩ :=
      exists_sep_of_notMem_treeSetBag (isNestedTreeSet_nestedOneSeps hconn) O x.2
    have hsep := (O.2.1 hsO).1
    have hys := walk_subset_sdiff_left hsep.1 hxs
      (q.map ⟨fun w ↦ ⟨w.1, fun h ↦ w.2 (hsub h)⟩, id⟩)
    have hmem : ∀ {w : Y} {t : V}, t ∈ s.1 \ s.2 → G.Adj w.1 t → w.1 ∈ s.1 ∩ s.2 :=
      fun {w _} ht hwt ↦ have hw2 := Set.mem_iInter₂.mp w.2 s hsO
        ⟨Classical.byContradiction fun hw1 ↦ hsep.1.2 ht ⟨hw2, hw1⟩ hwt.symm, hw2⟩
    exact hadj.1 (Subtype.ext (Set.encard_le_one_iff_subsingleton.mp hsep.2.1
      (hmem hxs hux) (hmem hys hvy)))
  rw [← heq]; exact subsetTorso_walk_of_walk p

/-- Canonical isomorphism between subset torsos in `G.induce Y` and `G`. -/
def subsetTorsoInduceIso {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (O : TreeSetVertex (nestedOneSeps G))
    {S : Set V} (hSY : S ⊆ treeSetBag (nestedOneSeps G) O) :
    (G.induce (treeSetBag (nestedOneSeps G) O)).subsetTorso
      (Subtype.val ⁻¹' S : Set (treeSetBag (nestedOneSeps G) O)) ≃g G.subsetTorso S where
  toEquiv :=
    { toFun := fun u ↦ ⟨u.1.1, u.2⟩
      invFun := fun u ↦ ⟨⟨u.1, hSY u.2⟩, u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := fun {u v} ↦ by
    let Y := treeSetBag (nestedOneSeps G) O
    let S' : Set Y := Subtype.val ⁻¹' S
    change (G.subsetTorso S).Adj ⟨u.1.1, u.2⟩ ⟨v.1.1, v.2⟩ ↔
      ((G.induce Y).subsetTorso S').Adj u v
    refine ⟨fun hadj ↦ ?_, fun hadj ↦
      ⟨fun h ↦ hadj.1 (Subtype.ext (Subtype.ext (congrArg (Subtype.val : S → V) h))),
        hadj.2.elim .inl fun ⟨x, y, hux, hvy, ⟨p⟩⟩ ↦ .inr ⟨⟨x.1.1, x.2⟩, ⟨y.1.1, y.2⟩, hux, hvy,
          ⟨p.map (⟨fun z ↦ ⟨z.1.1, z.2⟩, id⟩ : _ →g G.induce Sᶜ)⟩⟩⟩⟩
    rcases hadj.2 with hGadj | ⟨x, y, hux, hvy, ⟨p⟩⟩
    · exact ⟨fun h ↦ hadj.1 (h ▸ rfl), .inl hGadj⟩
    · let f : G.induce Sᶜ →g G := ⟨Subtype.val, id⟩
      let w : G.Walk u.1.1 v.1.1 := Walk.cons hux ((p.map f).append (Walk.cons hvy.symm .nil))
      obtain ⟨q, hq⟩ := levelOneBag_walk hconn O w
      obtain ⟨s, hs⟩ := subsetTorso_walk_of_walk (G := G.induce Y) (S := S') (a := u) (b := v) q
      cases s with
      | nil => exact (hadj.1 rfl).elim
      | @cons _ c _ huc t =>
        have hcv : c.1.1 = v.1.1 := by
          have hcu : c.1.1 ≠ u.1.1 := fun h ↦ huc.ne (Subtype.ext (Subtype.ext h.symm))
          have hnc : ∀ a, f a ≠ c.1.1 := fun a h ↦ a.2 ((show a.1 = c.1.1 from h) ▸ c.2)
          simpa [w, hcu, hnc, (hnc y).symm] using
            hq c.1 (hs c (List.mem_cons_of_mem _ t.start_mem_support))
        exact (show c = v from Subtype.ext (Subtype.ext hcv)) ▸ huc

theorem levelOneBag_connected {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (O : TreeSetVertex (nestedOneSeps G)) :
    (G.induce (treeSetBag (nestedOneSeps G) O)).Connected := by
  have hN := isNestedTreeSet_nestedOneSeps hconn
  have hTD := hN.isTreeDecomposition hconn
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨O', hv₀⟩ := hTD.exists_mem_of_vertex v₀
  obtain ⟨p⟩ := hTD.isTree.1.preconnected O O'
  have hne : Nonempty (treeSetBag (nestedOneSeps G) O) := by
    cases p with
    | nil => exact ⟨⟨v₀, hv₀⟩⟩
    | @cons _ _ _ hOO₁ _ =>
      obtain ⟨s, hs, hsd⟩ := hOO₁
      obtain ⟨x, hx⟩ := oneSeps_inter_eq_singleton hconn hs.1
      have hI := hTD.edgeSep_inter_eq ⟨s, hs, hsd⟩
      rw [(hN.edgeSep_eq_of_sdiff hconn hs hsd).2] at hI
      exact ⟨⟨x, (Set.ext_iff.mp hI x |>.mp
        (by rw [Prod.fst_swap, Prod.snd_swap, Set.inter_comm, hx]; rfl)).1⟩⟩
  exact (connected_iff _).mpr ⟨fun a b ↦
    let ⟨p⟩ := hconn.preconnected a.1 b.1; let ⟨q, _⟩ := levelOneBag_walk hconn O p; ⟨q⟩, hne⟩

theorem levelOneBag_isVertexConnected_two_of_three_le {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (O : TreeSetVertex (nestedOneSeps G))
    (h3 : 3 ≤ ENat.card (treeSetBag (nestedOneSeps G) O)) :
    (G.induce (treeSetBag (nestedOneSeps G) O)).IsVertexConnected 2 := by
  set Y := treeSetBag (nestedOneSeps G) O
  rw [isVertexConnected_iff]
  refine ⟨by norm_num; exact h3, fun S hS ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hxS⟩
  · exact fun a b ↦ let ⟨p⟩ := (levelOneBag_connected hconn O).preconnected a.1 b.1
      ⟨p.induce _ fun _ _ h ↦ h⟩
  · obtain rfl : S = {x} :=
      (Set.encard_le_one_iff_subsingleton.mp (Order.le_of_lt_add_one hS)).eq_singleton_of_mem hxS
    intro a b; by_contra hnot
    have hax : a.1.1 ∉ ({x.1} : Set V) := fun h ↦ a.2 (Subtype.ext h)
    have hbx : b.1.1 ∉ ({x.1} : Set V) := fun h ↦ b.2 (Subtype.ext h)
    let C₀ := G.componentComplMk hax; let C₁ := G.componentComplMk hbx
    have hCne : C₁ ≠ C₀ := fun heq ↦ by
      obtain ⟨w⟩ := ConnectedComponent.exact heq.symm
      obtain ⟨q, hq⟩ := levelOneBag_walk hconn O (w.map ⟨Subtype.val, id⟩)
      exact hnot ⟨q.induce ({x}ᶜ : Set Y) fun z hz hzx ↦
        let ⟨c, _, hcz⟩ := List.mem_map.mp (Walk.support_map _ _ ▸ hq z hz)
        c.2 (hcz.trans (congrArg Subtype.val hzx))⟩
    exact ((isNestedTreeSet_nestedOneSeps hconn).bag_subset_or_subset O
        (oneComponentSep_mem_nestedOneSeps hconn C₀ ⟨C₁, hCne⟩)).elim
      (fun h ↦ (h b.1.2).elim (fun h ↦ hCne h.2) hbx) fun h ↦ h a.1.2 ⟨hax, rfl⟩

theorem levelOneBag_isTutte2SepTorso_of_lt_three {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (O : TreeSetVertex (nestedOneSeps G))
    (hlt : ¬ 3 ≤ ENat.card (treeSetBag (nestedOneSeps G) O)) :
    (G.induce (treeSetBag (nestedOneSeps G) O)).IsTutte2SepTorso := by
  classical
  set Y := treeSetBag (nestedOneSeps G) O
  have _ : Finite Y := ENat.card_lt_top.mp ((not_le.mp hlt).trans_le le_top)
  let _ : Fintype Y := Fintype.ofFinite Y
  have hcard : Fintype.card Y ≤ 2 := Nat.le_of_not_lt fun h ↦
    hlt (by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast h)
  let e := Fintype.equivFin Y
  refine .inr (.inr ⟨Fintype.card Y, hcard, ⟨{ toEquiv := e, map_rel_iff' := fun {a b} ↦ ?_ }⟩⟩)
  change (e a ≠ e b) ↔ (G.induce Y).Adj a b
  refine ⟨fun hne ↦ ?_, fun h heq ↦ h.ne (e.injective heq)⟩
  obtain ⟨p⟩ := (levelOneBag_connected hconn O).preconnected a b
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ w _ haw _ =>
    have hwb : w = b := e.injective (Fin.ext (by
      have := (e a).2; have := (e b).2; have := (e w).2
      have : (e a).1 ≠ (e b).1 := Fin.val_ne_of_ne hne
      have : (e w).1 ≠ (e a).1 := Fin.val_ne_of_ne (e.injective.ne haw.ne.symm); omega))
    exact hwb ▸ haw

/-- One canonical leaf-peeling step on a vertex subset `S`. -/
noncomputable def peelStep (T : SimpleGraph I) (S : Set I) : Set I :=
  if S.ncard ≤ 2 then S
  else {v ∈ S | ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ T.Adj v u ∧ T.Adj v w}

private lemma peelStep_subset (T : SimpleGraph I) (S : Set I) : peelStep T S ⊆ S := by
  unfold peelStep; split_ifs <;> [exact Set.Subset.rfl; exact fun _ hv ↦ hv.1]

/-- Canonical center of a finite nonempty connected subtree `S` of `T`. -/
noncomputable def finiteTreeCenter (T : SimpleGraph I) (S : Set I) : Set I :=
  (peelStep T)^[S.ncard] S

@[simp] theorem finiteTreeCenter_mapIso {T₁ : SimpleGraph I} {T₂ : SimpleGraph J}
    (e : T₁ ≃g T₂) (S : Set I) :
    finiteTreeCenter T₂ (e '' S) = e '' finiteTreeCenter T₁ S := by
  have hstep : Function.Semiconj (e '' ·) (peelStep T₁) (peelStep T₂) := fun A ↦ by
    unfold peelStep; rw [Set.ncard_image_of_injective A e.injective]
    split_ifs
    · rfl
    · ext y; obtain ⟨v, rfl⟩ := e.surjective y
      simp [e.injective.mem_set_image, e.injective.eq_iff, e.map_rel_iff]
  unfold finiteTreeCenter
  rw [Set.ncard_image_of_injective S e.injective]
  exact (hstep.iterate_right S.ncard S).symm

private lemma peelStep_iter_subset (T : SimpleGraph I) (S : Set I) (k : ℕ) :
    (peelStep T)^[k] S ⊆ S := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact (peelStep_subset T _).trans ih

theorem finiteTreeCenter_subset (T : SimpleGraph I) (S : Set I) :
    finiteTreeCenter T S ⊆ S :=
  peelStep_iter_subset T S S.ncard

theorem finiteTreeCenter_eq_singleton_or_pair_adj {T : SimpleGraph I} (hT : T.IsTree)
    {S : Set I} (hfin : S.Finite) (hconn : (T.induce S).Connected) :
    (∃ t ∈ S, finiteTreeCenter T S = {t}) ∨
      (∃ t₁ ∈ S, ∃ t₂ ∈ S,
        T.Adj t₁ t₂ ∧ finiteTreeCenter T S = {t₁, t₂}) := by
  classical
  have hiter : ∀ k : ℕ, (T.induce ((peelStep T)^[k] S)).Connected ∧
      (((peelStep T)^[k] S).ncard ≤ 2 ∨ ((peelStep T)^[k] S).ncard + k ≤ S.ncard) := fun k ↦ by
    induction k with
    | zero => rw [Function.iterate_zero_apply]; exact ⟨hconn, .inr (by omega)⟩
    | succ k ih =>
      obtain ⟨hc, hcard⟩ := ih
      rw [Function.iterate_succ_apply']
      set A := (peelStep T)^[k] S; set B := peelStep T A
      by_cases h2 : A.ncard ≤ 2
      · rw [show B = A by simp [B, peelStep, h2]]; exact ⟨hc, .inl h2⟩
      · have hfinA : A.Finite := hfin.subset (peelStep_iter_subset T S k)
        let _ : Fintype A := hfinA.fintype; let H := T.induce A
        have hpeel : B = {v ∈ A | ∃ u ∈ A, ∃ w ∈ A, u ≠ w ∧ T.Adj v u ∧ T.Adj v w} := by
          simp [B, peelStep, h2]
        have hdeg : ∀ v : A, v.1 ∈ B ↔ 1 < H.degree v := fun v ↦ by
          simp only [H, hpeel, ← card_neighborFinset_eq_degree, Finset.one_lt_card,
            mem_neighborFinset, induce_adj, Set.mem_ofPred_eq, Subtype.exists,
            ne_eq, Subtype.mk.injEq, v.2, true_and]
          grind
        have hE := (⟨hc, hT.isAcyclic.induce A⟩ : H.IsTree).card_edgeFinset
        have hsum := H.sum_degrees_eq_twice_card_edges
        have hcardA : A.ncard = Fintype.card A := Nat.card_eq_fintype_card
        have hne : B.Nonempty := by_contra fun h ↦ by
          have : ∑ v : A, H.degree v ≤ Fintype.card A := by
            simpa using Finset.sum_le_card_nsmul Finset.univ (fun v ↦ H.degree v) 1
              fun v _ ↦ Nat.le_of_not_lt fun hd ↦ h ⟨v.1, (hdeg v).mpr hd⟩
          omega
        have hlt : B.ncard < A.ncard := Set.ncard_lt_ncard ⟨peelStep_subset T A, fun hsub ↦ by
          have : Fintype.card A * 2 ≤ ∑ v : A, H.degree v := by
            simpa using Finset.card_nsmul_le_sum Finset.univ (fun v ↦ H.degree v) 2
              fun v _ ↦ (hdeg v).mp (hsub v.2)
          omega⟩ hfinA
        have hpre : (T.induce B).Preconnected := fun a b ↦ by
          obtain ⟨p⟩ := hc.preconnected
            ⟨a.1, peelStep_subset T A a.2⟩ ⟨b.1, peelStep_subset T A b.2⟩
          have hrec : ∀ {x y : A} (r : H.Walk x y), r.IsPath →
              ∀ (hx : x.1 ∈ B) (hy : y.1 ∈ B), (T.induce B).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
            intro x y r; induction r with
            | nil => exact fun _ _ _ ↦ ⟨.nil⟩
            | @cons x y _ hxy r₁ ih =>
              intro hr hx hw
              cases r₁ with
              | nil => exact ⟨Walk.cons (show (T.induce B).Adj ⟨x.1, hx⟩ ⟨y.1, hw⟩ from hxy) .nil⟩
              | @cons _ u _ hyu r₂ =>
                have hy : y.1 ∈ B := hpeel.symm ▸ ⟨y.2, x.1, x.2, u.1, u.2, fun h ↦
                  (Subtype.ext h ▸ (List.nodup_cons.mp hr.support_nodup).1)
                    (List.mem_cons_of_mem _ r₂.start_mem_support), hxy.symm, hyu⟩
                exact let ⟨q⟩ := ih hr.of_cons hy hw
                  ⟨Walk.cons (show (T.induce B).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ from hxy) q⟩
          exact hrec p.toPath.1 p.toPath.2 a.2 b.2
        exact ⟨(connected_iff _).mpr ⟨hpre, ⟨⟨hne.choose, hne.choose_spec⟩⟩⟩,
          .inr (hcard.elim (fun h ↦ (h2 h).elim) fun h ↦ by omega)⟩
  set C := finiteTreeCenter T S
  obtain ⟨hconnC, hcard⟩ := hiter S.ncard
  have hsub : C ⊆ S := finiteTreeCenter_subset T S
  have hle2 : C.ncard ≤ 2 := hcard.elim id fun (h : C.ncard + S.ncard ≤ S.ncard) ↦ by omega
  have hpos : 0 < C.ncard := (Set.ncard_pos (hfin.subset hsub)).mpr ⟨_, hconnC.nonempty.some.2⟩
  by_cases h1 : C.ncard = 1
  · obtain ⟨t, ht⟩ := Set.ncard_eq_one.mp h1
    exact .inl ⟨t, hsub (ht.symm ▸ Set.mem_singleton t), ht⟩
  · obtain ⟨t₁, t₂, hne12, hpair⟩ := Set.ncard_eq_two.mp (by omega : C.ncard = 2)
    have ht₁ : t₁ ∈ C := hpair.symm ▸ Set.mem_insert t₁ _
    have ht₂ : t₂ ∈ C := hpair.symm ▸ Set.mem_insert_of_mem t₁ rfl
    obtain ⟨p⟩ := hconnC.preconnected ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    exact .inr ⟨t₁, hsub ht₁, t₂, hsub ht₂, by
      cases p with
      | nil => exact (hne12 rfl).elim
      | @cons _ w _ h1w _ =>
        exact (show w.1 ∈ ({t₁, t₂} : Set I) from hpair ▸ w.2).elim
          (fun h ↦ (h1w.ne (Subtype.ext h.symm)).elim) (· ▸ h1w), hpair⟩

end SimpleGraph
