module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.BlockCutTree
public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.SubdivTree

/-!
# Canonical Tutte 2-Separation Decomposition

Proves `SimpleGraph.dromsServatius_exists_isTutte2SepDecomposition_proof`.
-/

@[expose] public section

namespace SimpleGraph

open Set

universe u

variable {V : Type u}

private abbrev L1V (G : SimpleGraph V) := TreeSetVertex (nestedOneSeps G)

private abbrev L1G (G : SimpleGraph V) := treeSetGraph (nestedOneSeps G)

private abbrev L1B (G : SimpleGraph V) := treeSetBag (nestedOneSeps G)

private abbrev BV (G : SimpleGraph V) (b : L1V G) :=
  TreeSetVertex (nestedTwoSeps (G.induce (L1B G b)))

private abbrev BG (G : SimpleGraph V) (b : L1V G) :=
  treeSetGraph (nestedTwoSeps (G.induce (L1B G b)))

private abbrev BB (G : SimpleGraph V) (b : L1V G) :=
  treeSetBag (nestedTwoSeps (G.induce (L1B G b)))

private abbrev BF (G : SimpleGraph V) (b : L1V G) (x : L1B G b) : Set (BV G b) :=
  {t | x ∈ BB G b t}

private noncomputable abbrev BC (G : SimpleGraph V) (b : L1V G) (x : L1B G b) :=
  finiteTreeCenter (BG G b) (BF G b x)

private def attSet (G : SimpleGraph V) (b b' : L1V G) (S : Set (BV G b)) : Prop :=
  ∃ x : L1B G b, x.1 ∈ L1B G b' ∧ BC G b x = S

private def SubE (G : SimpleGraph V) (b : L1V G) : Set (Sym2 (BV G b)) :=
  {e ∈ (BG G b).edgeSet | ∃ b', (L1G G).Adj b b' ∧ attSet G b b' {t | t ∈ e}}

private def subSet {G : SimpleGraph V} {b : L1V G} : BV G b ⊕ SubE G b → Set (BV G b)
  | .inl t => {t}
  | .inr e => {t | t ∈ e.1}

private abbrev bAtt (G : SimpleGraph V) (b b' : L1V G) (v : BV G b ⊕ SubE G b) :=
  attSet G b b' (subSet v)

private abbrev SG (G : SimpleGraph V) (b : L1V G) := subdivGraph (BG G b) (SubE G b)

private abbrev SB (G : SimpleGraph V) (b : L1V G) := subdivBag (BB G b) (SubE G b)

private abbrev TI (G : SimpleGraph V) := Σ b : L1V G, BV G b ⊕ SubE G b

private abbrev TT (G : SimpleGraph V) := gluedGraph (L1G G) (SG G) (bAtt G)

private abbrev TB (G : SimpleGraph V) (z : TI G) : Set V := Subtype.val '' SB G z.1 z.2

section Helpers

variable {G : SimpleGraph V}

private lemma SubE_sub (b : L1V G) : SubE G b ⊆ (BG G b).edgeSet := fun _ h ↦ h.1

private lemma subSet_inj {b : L1V G} : Function.Injective (@subSet V G b) := by
  have hne : ∀ {t : BV G b} {e : SubE G b}, ({t} : Set _) ≠ {w | w ∈ e.1} := by
    intro t e h; obtain ⟨u, v, huv, he⟩ := exists_adj_of_mem_edgeSet e.2.1
    have hm : ∀ w ∈ e.1, w = t := fun w hw ↦ (Set.ext_iff.mp h w).mpr hw
    exact huv.ne ((hm u (he ▸ Sym2.mem_mk_left _ _)).trans
      (hm v (he ▸ Sym2.mem_mk_right _ _)).symm)
  rintro (t₁ | e₁) (t₂ | e₂) h
  · exact congrArg Sum.inl (singleton_eq_singleton_iff.mp h)
  · exact (hne h).elim
  · exact (hne h.symm).elim
  · exact congrArg Sum.inr (Subtype.ext (Sym2.ext (Set.ext_iff.mp h)))

private def isoL1 (g : G ≃g G) : L1G G ≃g L1G G :=
  IsNestedTreeSet.mapTreeSetIso g.toEquiv fun _ ↦ (mapSep_mem_nestedOneSeps_iff g).symm

private lemma isoL1_bag (g : G ≃g G) (b : L1V G) : L1B G (isoL1 g b) = g.toEquiv '' L1B G b :=
  IsNestedTreeSet.treeSetBag_mapVertexOrientation g.toEquiv
    (fun _ ↦ (mapSep_mem_nestedOneSeps_iff g).symm) b

private def blockIso (g : G ≃g G) (b : L1V G) :
    G.induce (L1B G b) ≃g G.induce (L1B G (isoL1 g b)) where
  toFun x := ⟨g x.1, (isoL1_bag g b).symm ▸ ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨g.symm y.1, by
    obtain ⟨x, hx, hgx⟩ := (isoL1_bag g b).subset y.2; simpa [← hgx] using hx⟩
  left_inv x := Subtype.ext (g.symm_apply_apply x.1)
  right_inv y := Subtype.ext (g.apply_symm_apply y.1)
  map_rel_iff' := g.map_rel_iff

private def actL2 (g : G ≃g G) (b : L1V G) : BG G b ≃g BG G (isoL1 g b) :=
  IsNestedTreeSet.mapTreeSetIso (blockIso g b).toEquiv
    fun _ ↦ (mapSep_mem_nestedTwoSeps_iff (blockIso g b)).symm

private lemma actL2_bag (g : G ≃g G) (b : L1V G) (t : BV G b) :
    BB G (isoL1 g b) (actL2 g b t) = blockIso g b '' BB G b t :=
  IsNestedTreeSet.treeSetBag_mapVertexOrientation (blockIso g b).toEquiv
    (fun _ ↦ (mapSep_mem_nestedTwoSeps_iff (blockIso g b)).symm) t

private lemma attSet_iff (g : G ≃g G) {b b' : L1V G} (S : Set (BV G b)) :
    attSet G (isoL1 g b) (isoL1 g b') (actL2 g b '' S) ↔ attSet G b b' S :=
  Iff.symm <| Equiv.exists_congr (blockIso g b).toEquiv fun x ↦ and_congr
    (by change x.1 ∈ L1B G b' ↔ g x.1 ∈ L1B G (isoL1 g b')
        rw [isoL1_bag]; exact g.injective.mem_set_image.symm)
    (by dsimp only [RelIso.coe_fn_toEquiv, BC]
        rw [show BF G (isoL1 g b) (blockIso g b x) = actL2 g b '' BF G b x by
          ext y; obtain ⟨t, rfl⟩ := (actL2 g b).surjective y
          simp [(actL2 g b).injective.mem_set_image, actL2_bag,
            (blockIso g b).injective.mem_set_image], finiteTreeCenter_mapIso]
        exact (image_injective.mpr (actL2 g b).injective).eq_iff.symm)

private lemma actL2_mem_SubE_iff (g : G ≃g G) (b : L1V G) (e : Sym2 (BV G b)) :
    Sym2.map (actL2 g b) e ∈ SubE G (isoL1 g b) ↔ e ∈ SubE G b := by
  have hedge : e ∈ (BG G b).edgeSet ↔
      Sym2.map (actL2 g b) e ∈ (BG G (isoL1 g b)).edgeSet := by
    induction e using Sym2.ind; exact (actL2 g b).map_rel_iff.symm
  exact Iff.symm <| and_congr hedge <| Equiv.exists_congr (isoL1 g).toEquiv fun b' ↦
    and_congr (isoL1 g).map_rel_iff.symm <| by
      rw [show {t | t ∈ Sym2.map (actL2 g b) e} = actL2 g b '' {t | t ∈ e} from
        Set.ext fun _ ↦ Sym2.mem_map]
      exact (attSet_iff g {t | t ∈ e}).symm

private def actSubdiv (g : G ≃g G) (b : L1V G) :
    BV G b ⊕ SubE G b → BV G (isoL1 g b) ⊕ SubE G (isoL1 g b)
  | .inl t => .inl (actL2 g b t)
  | .inr e => .inr ⟨Sym2.map (actL2 g b) e.1, (actL2_mem_SubE_iff g b e.1).mpr e.2⟩

private lemma subSet_actSubdiv (g : G ≃g G) (b : L1V G) (v : BV G b ⊕ SubE G b) :
    subSet (actSubdiv g b v) = actL2 g b '' subSet v := by
  cases v with
  | inl t => exact (image_singleton (f := actL2 g b)).symm
  | inr e => exact Set.ext fun _ ↦ Sym2.mem_map

end Helpers

section LocallyFinite

variable {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected)
include hconn

private lemma n2_empty_of_lt_three (b : L1V G) (hlt : ¬ 3 ≤ ENat.card (L1B G b)) :
    nestedTwoSeps (G.induce (L1B G b)) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun s hs ↦ hlt ?_
  obtain ⟨u, hu1, hu2⟩ := hs.1.2.2.1; obtain ⟨v, hv2, hv1⟩ := hs.1.2.2.2
  obtain ⟨p⟩ := (levelOneBag_connected hconn b).preconnected u v
  obtain ⟨w, -, hw1, hw2⟩ := hs.1.1.exists_mem_inter_of_walk hu1 hv2 p
  have h3 : ({u, v, w} : Set (L1B G b)).encard = 3 := by
    rw [encard_insert_of_notMem (by rintro (rfl | rfl) <;> exact hu2 ‹_›),
      encard_pair fun (h : v = w) ↦ hv1 (h ▸ hw1)]; norm_num
  exact h3 ▸ encard_univ (L1B G b) ▸ encard_le_encard (subset_univ _)

private lemma n2_isNested (b : L1V G) :
    (G.induce (L1B G b)).IsNestedTreeSet (nestedTwoSeps (G.induce (L1B G b))) := by
  by_cases h3 : 3 ≤ ENat.card (L1B G b)
  · let _ := locallyFiniteInduce (G := G) (L1B G b)
    exact isNestedTreeSet_nestedTwoSeps (levelOneBag_isVertexConnected_two_of_three_le hconn b h3)
  · rw [n2_empty_of_lt_three hconn b h3]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp

private lemma bGraph_adj_inter_pair {b : L1V G} {t₁ t₂ : BV G b} (h : (BG G b).Adj t₁ t₂) :
    ∃ a c : L1B G b, a ≠ c ∧ BB G b t₁ ∩ BB G b t₂ = {a, c} := by
  have h3 : 3 ≤ ENat.card (L1B G b) := by
    by_contra hlt; obtain ⟨_, hs, -⟩ := h; rw [n2_empty_of_lt_three hconn b hlt] at hs; exact hs
  have hN := n2_isNested hconn b; obtain ⟨s, hs, hd⟩ := h
  obtain ⟨a, c, hac, hx⟩ :=
    twoSeps_inter_eq_pair (levelOneBag_isVertexConnected_two_of_three_le hconn b h3) hs.1
  exact ⟨a, c, hac, by
    rw [← (hN.isTreeDecomposition (levelOneBag_connected hconn b)).edgeSep_inter_eq ⟨s, hs, hd⟩,
      (hN.edgeSep_eq_of_sdiff (levelOneBag_connected hconn b) hs hd).2,
      Prod.fst_swap, Prod.snd_swap, inter_comm, hx]⟩

private lemma L1_inter_sing {b₁ b₂ : L1V G} (h : (L1G G).Adj b₁ b₂) :
    ∃ x : V, L1B G b₁ ∩ L1B G b₂ = {x} := by
  have hN := isNestedTreeSet_nestedOneSeps hconn; obtain ⟨s, hs, hd⟩ := h
  obtain ⟨x, hx⟩ := oneSeps_inter_eq_singleton hconn hs.1
  exact ⟨x, by
    rw [← (hN.isTreeDecomposition hconn).edgeSep_inter_eq ⟨s, hs, hd⟩,
      (hN.edgeSep_eq_of_sdiff hconn hs hd).2, Prod.fst_swap, Prod.snd_swap, inter_comm, hx]⟩

private lemma bAtt_eu ⦃b b' : L1V G⦄ (hbb' : (L1G G).Adj b b') : ∃! v, bAtt G b b' v := by
  obtain ⟨v₀, hv₀⟩ := L1_inter_sing hconn hbb'
  have h0 : v₀ ∈ L1B G b ∩ L1B G b' := hv₀.symm ▸ rfl
  let x₀ : L1B G b := ⟨v₀, h0.1⟩
  have hx : ∀ x : L1B G b, x.1 ∈ L1B G b' → x = x₀ :=
    fun x h ↦ Subtype.ext (hv₀.subset ⟨x.2, h⟩)
  have hN := n2_isNested hconn b
  have hTD := hN.isTreeDecomposition (levelOneBag_connected hconn b)
  have hfin : (BF G b x₀).Finite := by
    let E := {s ∈ nestedTwoSeps (G.induce (L1B G b)) | x₀ ∈ s.1 ∩ s.2}
    have hsub : ∀ {t₁ t₂ : BV G b}, t₁ ∈ BF G b x₀ → t₂ ∈ BF G b x₀ →
        t₁.1 ∩ E = t₂.1 ∩ E → t₁.1 ⊆ t₂.1 := by
      intro t₁ t₂ ht₁ ht₂ heq s hs₁; by_contra hs₂; have hsN := t₁.2.1 hs₁
      exact hs₂ (heq.subset ⟨hs₁, hsN,
        mem_treeSetBag_iff.mp ht₂ _ (t₂.swap_mem_of_notMem hsN hs₂),
        mem_treeSetBag_iff.mp ht₁ _ hs₁⟩).1
    exact (hN.2.2.2.2 x₀).powerset.subset
      (image_subset_iff.mpr fun _ _ ↦ inter_subset_right) |>.of_finite_image fun _ ht₁ _ ht₂ h ↦
        Subtype.ext (Subset.antisymm (hsub ht₁ ht₂ h) (hsub ht₂ ht₁ h.symm))
  rcases finiteTreeCenter_eq_singleton_or_pair_adj hTD.isTree hfin
      (hTD.connected_fiber x₀) with ⟨t, _, hC⟩ | ⟨t₁, _, t₂, _, hadj, hC⟩
  · exact ⟨.inl t, ⟨x₀, h0.2, hC⟩, fun _ ⟨_, h, e⟩ ↦ subSet_inj (e.symm.trans (hx _ h ▸ hC))⟩
  · have hC' : BC G b x₀ = {t | t ∈ s(t₁, t₂)} := by ext t; simp [hC, Sym2.mem_iff]
    exact ⟨.inr ⟨s(t₁, t₂), hadj, b', hbb', x₀, h0.2, hC'⟩, ⟨x₀, h0.2, hC'⟩,
      fun _ ⟨_, h, e⟩ ↦ subSet_inj (e.symm.trans (hx _ h ▸ hC'))⟩

private lemma bAtt_bag ⦃b b' : L1V G⦄ (hbb' : (L1G G).Adj b b') ⦃v⦄ (hv : bAtt G b b' v) :
    L1B G b ∩ L1B G b' ⊆ Subtype.val '' SB G b v := by
  obtain ⟨_, hv₀⟩ := L1_inter_sing hconn hbb'
  obtain ⟨x, hxb', hC⟩ := hv
  intro w hw
  refine ⟨x, ?_, (hv₀.subset ⟨x.2, hxb'⟩).trans (hv₀.subset hw).symm⟩
  have hsub : subSet v ⊆ BF G b x := hC ▸ finiteTreeCenter_subset _ _
  cases v with
  | inl t => exact hsub rfl
  | inr e => exact mem_iInter₂.mpr fun u hu ↦ hsub hu

private lemma sb_isTD (b : L1V G) :
    (G.induce (L1B G b)).IsTreeDecomposition (SG G b) (SB G b) :=
  subdivGraph_isTreeDecomposition
    ((n2_isNested hconn b).isTreeDecomposition (levelOneBag_connected hconn b)) (SubE_sub b)

private lemma sb_iUnion (b : L1V G) : (⋃ v, Subtype.val '' SB G b v) = L1B G b := by
  ext v; simp only [mem_iUnion, mem_image]
  exact ⟨fun ⟨_, x, _, h⟩ ↦ h ▸ x.2, fun hv ↦ by
    obtain ⟨t, ht⟩ := (sb_isTD hconn b).exists_mem_of_vertex ⟨v, hv⟩
    exact ⟨t, ⟨v, hv⟩, ht, rfl⟩⟩

private lemma tutte_isTD : G.IsTreeDecomposition (TT G) (TB G) := by
  refine gluedGraph_isTreeDecomposition ((isNestedTreeSet_nestedOneSeps hconn).isTreeDecomposition
      hconn) (fun b ↦ (sb_isTD hconn b).isTree) (bAtt_eu hconn)
    (fun _ _ ↦ Subtype.coe_image_subset _ _) (sb_iUnion hconn) (fun b u v hu hv hadj ↦ ?_)
    (fun b v ⟨t₁, x₁, hx₁, hv₁⟩ ⟨t₂, x₂, hx₂, hv₂⟩ ↦ ?_) (bAtt_bag hconn)
  · obtain ⟨t, h1, h2⟩ :=
      (sb_isTD hconn b).exists_bag_of_adj (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) hadj
    exact ⟨t, ⟨⟨u, hu⟩, h1, rfl⟩, ⟨⟨v, hv⟩, h2, rfl⟩⟩
  · cases Subtype.ext (hv₁.trans hv₂.symm)
    obtain ⟨p⟩ := (sb_isTD hconn b).preconnected_fiber x₁ ⟨t₁, hx₁⟩ ⟨t₂, hx₂⟩
    let φ : (SG G b).induce {t | x₁ ∈ SB G b t} →g
        (SG G b).induce {t | v ∈ Subtype.val '' SB G b t} :=
      ⟨fun z ↦ ⟨z.1, x₁, z.2, hv₁⟩, id⟩
    exact ⟨p.map φ⟩

private lemma tutte_isCanon : G.IsCanonicalTreeDecomposition (TT G) (TB G) := by
  have h1 : mapSep (1 : G ≃g G).toEquiv = id := funext mapSep_refl
  have hm : ∀ g₁ g₂ : G ≃g G,
      mapSep (g₁ * g₂).toEquiv = mapSep g₁.toEquiv ∘ mapSep g₂.toEquiv :=
    fun _ _ ↦ funext (mapSep_trans _ _)
  let f {b : L1V G} (s : Set (L1B G b) × Set (L1B G b)) := (Subtype.val '' s.1, Subtype.val '' s.2)
  let enc (z : TI G) := (z.1.1, (fun t : BV G z.1 ↦ f '' t.1) '' subSet z.2)
  have henc : ∀ (g : G ≃g G) (b : L1V G) (v : BV G b ⊕ SubE G b),
      enc ⟨isoL1 g b, actSubdiv g b v⟩ =
        (mapSep g.toEquiv '' (enc ⟨b, v⟩).1, image (mapSep g.toEquiv) '' (enc ⟨b, v⟩).2) :=
    fun g b v ↦ Prod.ext rfl (by
      dsimp only [enc]; rw [subSet_actSubdiv g b v, image_image, image_image]; congr 1; funext t
      change f '' (mapSep (blockIso g b).toEquiv '' t.1) = mapSep g.toEquiv '' (f '' t.1)
      rw [image_image, image_image]; congr 1; funext s
      exact Prod.ext (by simp only [f, mapSep_fst, image_image]; rfl)
        (by simp only [f, mapSep_snd, image_image]; rfl))
  have hinj : Function.Injective enc := by
    rintro ⟨b₁, v₁⟩ ⟨b₂, v₂⟩ h
    obtain ⟨hb, hv⟩ := Prod.mk.inj h
    cases Subtype.ext hb; congr 1
    exact subSet_inj <| image_injective.mpr (fun _ _ h ↦ Subtype.ext <|
      image_injective.mpr (fun _ _ hs ↦ Prod.ext
        (image_injective.mpr Subtype.val_injective (congrArg Prod.fst hs))
        (image_injective.mpr Subtype.val_injective (congrArg Prod.snd hs))) h) hv
  let act : MulAction (G ≃g G) (TI G) :=
    { smul g z := ⟨isoL1 g z.1, actSubdiv g z.1 z.2⟩
      one_smul z := hinj (by
        change enc ⟨isoL1 1 z.1, actSubdiv 1 z.1 z.2⟩ = enc z
        rw [henc]; exact Prod.ext (by simp [h1]) (by simp [h1]))
      mul_smul g₁ g₂ z := hinj (by
        change enc ⟨isoL1 (g₁ * g₂) z.1, actSubdiv (g₁ * g₂) z.1 z.2⟩ =
          enc ⟨isoL1 g₁ _, actSubdiv g₁ _ (actSubdiv g₂ z.1 z.2)⟩
        rw [henc, henc, henc]
        exact Prod.ext (by rw [hm, image_comp]) (by
          rw [show image (mapSep (g₁ * g₂).toEquiv) =
              image (mapSep g₁.toEquiv) ∘ image (mapSep g₂.toEquiv) from
            funext fun _ ↦ by rw [hm, image_comp]; rfl, image_comp])) }
  refine ⟨tutte_isTD hconn, act, ⟨fun g {x y} ↦ ?_⟩, fun g ⟨b, v⟩ ↦ ?_⟩
  · rcases x with ⟨bx, vx⟩; rcases y with ⟨by_, vy⟩
    change (TT G).Adj ⟨isoL1 g bx, actSubdiv g bx vx⟩ ⟨isoL1 g by_, actSubdiv g by_ vy⟩ ↔ _
    by_cases hxy : bx = by_
    · subst hxy; rw [gluedGraph_adj_same, gluedGraph_adj_same]
      cases vx <;> cases vy <;>
        simp only [actSubdiv, subdivGraph_adj_inl_inl, subdivGraph_adj_inl_inr,
          subdivGraph_adj_inr_inl, subdivGraph_adj_inr_inr, (actL2 g bx).map_rel_iff,
          Sym2.mem_map] <;>
        first
        | exact and_congr_right fun _ ↦ not_congr (actL2_mem_SubE_iff g bx s(_, _))
        | exact ⟨fun ⟨_, hw, h⟩ ↦ (actL2 g bx).injective h ▸ hw, fun h ↦ ⟨_, h, rfl⟩⟩
    · rw [gluedGraph_adj_of_ne (fun h ↦ hxy ((isoL1 g).injective h)), gluedGraph_adj_of_ne hxy]
      exact and_congr (isoL1 g).map_rel_iff (and_congr
        (by dsimp only [bAtt]; rw [subSet_actSubdiv g bx vx]; exact attSet_iff g _)
        (by dsimp only [bAtt]; rw [subSet_actSubdiv g by_ vy]; exact attSet_iff g _))
  · suffices SB G (isoL1 g b) (actSubdiv g b v) = blockIso g b '' SB G b v by
      change Subtype.val '' SB G (isoL1 g b) (actSubdiv g b v) = g '' (Subtype.val '' SB G b v)
      rw [this, image_image, image_image]; rfl
    cases v with
    | inl t => exact actL2_bag g b t
    | inr e =>
      obtain ⟨t₁, t₂, -, he⟩ := exists_adj_of_mem_edgeSet e.2.1
      dsimp only [SB, actSubdiv]
      rw [subdivBag_inr_eq_inter (show Sym2.map (actL2 g b) e.1 = _ by rw [he]; rfl),
        subdivBag_inr_eq_inter he, actL2_bag, actL2_bag, ← image_inter (blockIso g b).injective]

private lemma subdiv_to_block {b : L1V G} {u v : BV G b ⊕ SubE G b} (huv : (SG G b).Adj u v) :
    ∃ t₁ t₂ : BV G b, (BG G b).Adj t₁ t₂ ∧
      edgeSep (SG G b) (SB G b) u v = edgeSep (BG G b) (BB G b) t₁ t₂ ∧
      ((u = .inl t₁ ∧ v = .inl t₂) ∨
        ∃ e : SubE G b, e.1 = s(t₁, t₂) ∧
          ((u = .inl t₁ ∧ v = .inr e) ∨ (u = .inr e ∧ v = .inl t₂))) := by
  have hT := (n2_isNested hconn b).isTree (levelOneBag_connected hconn b)
  have hhalf : ∀ {a : BV G b} {e : SubE G b}, a ∈ e.1 →
      ∃ c, (BG G b).Adj a c ∧ e.1 = s(a, c) ∧
        edgeSep (SG G b) (SB G b) (.inl a) (.inr e) = edgeSep (BG G b) (BB G b) a c := by
    intro a e ha; obtain ⟨p, q, hpq, he⟩ := exists_adj_of_mem_edgeSet e.2.1
    rcases Sym2.mem_iff.mp (he ▸ ha) with rfl | rfl
    · exact ⟨q, hpq, he, subdivGraph_edgeSep_inl_inr hT (SubE_sub b) hpq he⟩
    · have he' := he.trans Sym2.eq_swap
      exact ⟨p, hpq.symm, he', subdivGraph_edgeSep_inl_inr hT (SubE_sub b) hpq.symm he'⟩
  rcases u with a | e <;> rcases v with c | e
  · exact ⟨a, c, huv.1, subdivGraph_edgeSep_inl_inl (SubE_sub b) huv.2, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨c, hac, he, hs⟩ := hhalf huv
    exact ⟨a, c, hac, hs, .inr ⟨e, he, .inl ⟨rfl, rfl⟩⟩⟩
  · obtain ⟨a, hca, he, hs⟩ := hhalf huv
    exact ⟨a, c, hca.symm, by rw [edgeSep_swap, hs, ← edgeSep_swap],
      .inr ⟨e, he.trans Sym2.eq_swap, .inr ⟨rfl, rfl⟩⟩⟩
  · exact huv.elim

private lemma inter_edgeSep {x y : TI G} (hne : x.1 ≠ y.1) (h : (TT G).Adj x y) :
    edgeSep (TT G) (TB G) x y = edgeSep (L1G G) (L1B G) x.1 y.1 :=
  let h' := (gluedGraph_adj_of_ne hne).mp h
  gluedGraph_edgeSep_inter (fun b ↦ (sb_isTD hconn b).isTree)
    (bAtt_eu hconn) (sb_iUnion hconn) h'.1 h'.2.1 h'.2.2

private lemma intra_inter_fst {b : L1V G} {u v : BV G b ⊕ SubE G b} :
    (edgeSep (TT G) (TB G) ⟨b, u⟩ ⟨b, v⟩).1 ∩ L1B G b =
      Subtype.val '' (edgeSep (SG G b) (SB G b) u v).1 := by
  refine (gluedGraph_edgeSep_intra_inter_fst
    ((isNestedTreeSet_nestedOneSeps hconn).isTreeDecomposition hconn)
    (fun c ↦ (sb_isTD hconn c).isTree) (bAtt_eu hconn)
    (X₂ := fun c w ↦ Subtype.val '' SB G c w) (fun _ _ ↦ Subtype.coe_image_subset _ _)
    (bAtt_bag hconn)).trans ?_
  ext z; simp only [edgeSep_fst, mem_iUnion, mem_image, exists_prop]; grind

private lemma intra_inter_snd {b : L1V G} {u v : BV G b ⊕ SubE G b} :
    (edgeSep (TT G) (TB G) ⟨b, u⟩ ⟨b, v⟩).2 ∩ L1B G b =
      Subtype.val '' (edgeSep (SG G b) (SB G b) u v).2 := by
  rw [← Prod.fst_swap, ← edgeSep_swap, intra_inter_fst hconn, edgeSep_swap, Prod.fst_swap]

private lemma intra_adh_pair {b : L1V G} {u v : BV G b ⊕ SubE G b} (huv : (SG G b).Adj u v) :
    ∃ a c : V, a ≠ c ∧ TB G ⟨b, u⟩ ∩ TB G ⟨b, v⟩ = {a, c} := by
  obtain ⟨t₁, t₂, ht, hsep, -⟩ := subdiv_to_block hconn huv
  obtain ⟨a, c, hac, hpair⟩ := bGraph_adj_inter_pair hconn ht
  refine ⟨a.1, c.1, Subtype.coe_ne_coe.mpr hac, ?_⟩
  rw [← image_inter Subtype.val_injective, ← (sb_isTD hconn b).edgeSep_inter_eq huv, hsep,
    ((n2_isNested hconn b).isTreeDecomposition (levelOneBag_connected hconn b)).edgeSep_inter_eq ht,
    hpair, image_pair]

private lemma adh_card {x y : TI G} (h : (TT G).Adj x y) :
    (TB G x ∩ TB G y).Finite ∧ (TB G x ∩ TB G y).ncard = if x.1 = y.1 then 2 else 1 := by
  rcases x with ⟨b₁, u⟩; rcases y with ⟨b₂, v⟩; split_ifs with he
  · dsimp at he; subst he
    obtain ⟨a, c, hac, hp⟩ := intra_adh_pair hconn (gluedGraph_adj_same.mp h)
    rw [hp]; exact ⟨toFinite _, ncard_pair hac⟩
  · have h' := (gluedGraph_adj_of_ne he).mp h
    obtain ⟨w, hw⟩ := L1_inter_sing hconn h'.1
    have h0 : w ∈ L1B G b₁ ∩ L1B G b₂ := hw.symm ▸ rfl
    have heq : TB G ⟨b₁, u⟩ ∩ TB G ⟨b₂, v⟩ = {w} := Subset.antisymm
      (fun _ ⟨hx, hy⟩ ↦ hw.subset
        ⟨Subtype.coe_image_subset _ _ hx, Subtype.coe_image_subset _ _ hy⟩)
      (by rintro _ rfl
          exact ⟨bAtt_bag hconn h'.1 h'.2.1 h0, bAtt_bag hconn h'.1.symm h'.2.2 ⟨h0.2, h0.1⟩⟩)
    rw [heq]; exact ⟨toFinite _, ncard_singleton w⟩

private lemma tutte_tight : G.HasTightEdgeSeparations (TT G) (TB G) := by
  have hTD := tutte_isTD hconn
  rintro ⟨b, u⟩ ⟨b', v⟩ hxy
  by_cases hne : b = b'
  · subst hne
    obtain ⟨t₁, t₂, ht, hsep_s, -⟩ := subdiv_to_block hconn (gluedGraph_adj_same.mp hxy)
    set Y := L1B G b
    set S := edgeSep (TT G) (TB G) ⟨b, u⟩ ⟨b, v⟩
    set S₀ := edgeSep (BG G b) (BB G b) t₁ t₂
    have hAY : S.1 ∩ Y = Subtype.val '' S₀.1 := (intra_inter_fst hconn).trans (hsep_s ▸ rfl)
    have hBY : S.2 ∩ Y = Subtype.val '' S₀.2 := (intra_inter_snd hconn).trans (hsep_s ▸ rfl)
    have hAB : S.1 ∩ S.2 = Subtype.val '' (S₀.1 ∩ S₀.2) := by
      have hs : S.1 ∩ S.2 ⊆ Y :=
        (hTD.edgeSep_inter_eq hxy).symm ▸ inter_subset_left.trans (Subtype.coe_image_subset _ _)
      rw [image_inter Subtype.val_injective, ← hAY, ← hBY]
      ext; exact ⟨fun h ↦ ⟨⟨h.1, hs h⟩, h.2, hs h⟩, fun h ↦ ⟨h.1.1, h.2.1⟩⟩
    have hsepAB := hTD.isSeparation_edgeSep hxy
    obtain ⟨-, C₁, C₂, hC₁s, hC₂s, hC₁a, hC₂a⟩ :=
      (n2_isNested hconn b).hasTightEdgeSeparations (levelOneBag_connected hconn b) ht
    let φ : (G.induce Y).induce (S₀.1 ∩ S₀.2)ᶜ →g G.induce (S.1 ∩ S.2)ᶜ :=
      ⟨fun q ↦ ⟨q.1.1, fun h ↦ q.2 (Subtype.val_injective.mem_set_image.mp (hAB.subset h))⟩, id⟩
    have hside {P Q P₀ Q₀} (hsep : G.IsSeparation P Q) (hP : P ∩ Y = Subtype.val '' P₀)
        (hQ : Q ∩ Y = Subtype.val '' Q₀) (hPQ : P ∩ Q = S.1 ∩ S.2)
        {C : (G.induce Y).ComponentCompl (S₀.1 ∩ S₀.2)} (hCs : (C : Set Y) ⊆ P₀ \ Q₀)
        (hCa : ∀ s ∈ S₀.1 ∩ S₀.2, ∃ u ∈ C, (G.induce Y).Adj s u) :
        ∃ D : G.ComponentCompl (S.1 ∩ S.2), (D : Set V) ⊆ P \ Q ∧
          ∀ s ∈ S.1 ∩ S.2, ∃ u ∈ D, G.Adj s u := by
      obtain ⟨w, hwC⟩ := C.nonempty
      have hws : w.1 ∈ P \ Q := ⟨(hP.symm.subset ⟨w, (hCs hwC).1, rfl⟩).1,
        fun hq ↦ (hCs hwC).2 (Subtype.val_injective.mem_set_image.mp (hQ.subset ⟨hq, w.2⟩))⟩
      have hwn : w.1 ∉ S.1 ∩ S.2 := fun h ↦ hws.2 (hPQ.symm ▸ h).2
      refine ⟨G.componentComplMk hwn, fun _ ⟨_, hz⟩ ↦ ?_, fun _ hs ↦ ?_⟩
      · obtain ⟨p⟩ := ConnectedComponent.exact hz.symm
        let ψ : G.induce (S.1 ∩ S.2)ᶜ →g G.induce (P ∩ Q)ᶜ := ⟨fun q ↦ ⟨q.1, hPQ.symm ▸ q.2⟩, id⟩
        exact walk_subset_sdiff_left hsep hws (p.map ψ)
      · obtain ⟨s₀, hs₀, rfl⟩ := hAB ▸ hs
        obtain ⟨u, ⟨hun, hueq⟩, hsu⟩ := hCa s₀ hs₀
        obtain ⟨p⟩ := ConnectedComponent.exact (hueq.trans hwC.2.symm)
        exact ⟨u.1, ⟨(φ ⟨u, hun⟩).2, ConnectedComponent.sound ⟨p.map φ⟩⟩, hsu⟩
    obtain ⟨D₁, hD₁s, hD₁a⟩ := hside hsepAB hAY hBY rfl hC₁s hC₁a
    obtain ⟨D₂, hD₂s, hD₂a⟩ := hside hsepAB.symm hBY hAY (inter_comm _ _) hC₂s hC₂a
    exact ⟨hsepAB, D₁, D₂, hD₁s, hD₂s, hD₁a, hD₂a⟩
  · show G.IsTightSeparation (edgeSep (TT G) (TB G) ⟨b, u⟩ ⟨b', v⟩).1
      (edgeSep (TT G) (TB G) ⟨b, u⟩ ⟨b', v⟩).2
    rw [inter_edgeSep hconn hne hxy]
    exact (isNestedTreeSet_nestedOneSeps hconn).hasTightEdgeSeparations hconn
      ((gluedGraph_adj_of_ne hne).mp hxy).1

private lemma tutte_distinct : HasDistinctEdgeSeparations (TT G) (TB G) := by
  have hN₁ := isNestedTreeSet_nestedOneSeps hconn
  have hTD₁ := hN₁.isTreeDecomposition hconn
  have hTD := tutte_isTD hconn
  rintro ⟨b₁, u₁⟩ ⟨b₁', v₁⟩ ⟨b₂, u₂⟩ ⟨b₂', v₂⟩ h₁ h₂ heq
  have hint : TB G ⟨b₁, u₁⟩ ∩ TB G ⟨b₁', v₁⟩ = TB G ⟨b₂, u₂⟩ ∩ TB G ⟨b₂', v₂⟩ := by
    rw [← hTD.edgeSep_inter_eq h₁, heq, hTD.edgeSep_inter_eq h₂]
  have hc := (adh_card hconn h₁).2.symm.trans ((congrArg ncard hint).trans (adh_card hconn h₂).2)
  by_cases hne₁ : b₁ = b₁' <;> by_cases hne₂ : b₂ = b₂' <;>
    simp only [hne₁, hne₂, ↓reduceIte] at hc <;> try contradiction
  · subst hne₁; subst hne₂
    have hu₁ := gluedGraph_adj_same.mp h₁; have hu₂ := gluedGraph_adj_same.mp h₂
    have hb_eq : b₁ = b₂ := by
      by_contra hne_b
      obtain ⟨a, c, hac, hp⟩ := intra_adh_pair hconn hu₁
      obtain ⟨p, hpp, -⟩ := hTD₁.isTree.existsUnique_path b₁ b₂
      cases p with
      | nil => exact hne_b rfl
      | @cons _ b' _ hb₁b' q =>
        obtain ⟨v₀, hv₀⟩ := L1_inter_sing hconn hb₁b'
        have hmem : ∀ w ∈ ({a, c} : Set V), w = v₀ := fun w hw ↦ by
          have hw1 : w ∈ L1B G b₁ := Subtype.coe_image_subset _ _ (hp ▸ hw).1
          have hw2 : w ∈ L1B G b₂ := Subtype.coe_image_subset _ _ (hint ▸ hp ▸ hw).1
          exact hv₀.subset ⟨hw1, (hTD₁.isTree.preconnected_induce_iff_forall_isPath_subset.mp
            (hTD₁.preconnected_fiber w)) hw1 hw2 hpp
            (List.mem_cons_of_mem _ q.start_mem_support)⟩
        exact hac ((hmem a (by simp)).trans (hmem c (by simp)).symm)
    subst hb_eq
    obtain ⟨a₁, c₁, ha₁c₁, hs₁, hc₁⟩ := subdiv_to_block hconn hu₁
    obtain ⟨a₂, c₂, ha₂c₂, hs₂, hc₂⟩ := subdiv_to_block hconn hu₂
    obtain ⟨rfl, rfl⟩ := (n2_isNested hconn b₁).hasDistinctEdgeSeparations
      (levelOneBag_connected hconn b₁) ha₁c₁ ha₂c₂ (hs₁.symm.trans <| (Prod.ext
        (image_injective.mpr Subtype.val_injective <| by
          rw [← intra_inter_fst hconn, ← intra_inter_fst hconn, heq])
        (image_injective.mpr Subtype.val_injective <| by
          rw [← intra_inter_snd hconn, ← intra_inter_snd hconn, heq])).trans hs₂)
    have hhalf_ne {e : SubE G b₁} (he : e.1 = s(a₁, c₁))
        (hsame : edgeSep (TT G) (TB G) ⟨b₁, .inl a₁⟩ ⟨b₁, .inr e⟩ =
          edgeSep (TT G) (TB G) ⟨b₁, .inr e⟩ ⟨b₁, .inl c₁⟩) : False := by
      obtain ⟨b', hb₁b', hatt⟩ := e.2.2
      obtain ⟨-, -, C₂, -, hC₂s, -, -⟩ := hN₁.hasTightEdgeSeparations hconn hb₁b'
      obtain ⟨z, hzC⟩ := C₂.nonempty
      obtain ⟨c', hc', hzc'⟩ := mem_iUnion₂.mp (hC₂s hzC).1
      change z ∈ L1B G c' at hzc'; rw [← sb_iUnion hconn c'] at hzc'
      obtain ⟨w, hzw⟩ := mem_iUnion.mp hzc'
      have hz_side : ∀ t, z ∈ (edgeSep (TT G) (TB G) ⟨b₁, .inr e⟩ ⟨b₁, .inl t⟩).1 :=
        fun t ↦ mem_biUnion (x := (⟨c', w⟩ : TI G)) (by
          rw [gluedGraph_treeSide_intra hTD₁.isTree (fun b ↦ (sb_isTD hconn b).isTree)
              (bAtt_eu hconn),
            gluedRetract_eq_of_mem_treeSide hTD₁.isTree (bAtt_eu hconn)
              hb₁b' hc' (v := .inr e) hatt]
          exact self_mem_treeSide _ _ _) hzw
      exact (hC₂s hzC).2 (mem_biUnion (self_mem_treeSide _ b₁ b') (Subtype.coe_image_subset _ _
        ((hTD.edgeSep_inter_eq (gluedGraph_adj_same.mpr (by
          rw [subdivGraph_adj_inl_inr, he]; exact Sym2.mem_mk_left _ _))).subset
          ⟨hsame.symm ▸ hz_side c₁,
            by rw [← Prod.fst_swap, ← edgeSep_swap]; exact hz_side a₁⟩).1))
    rcases hc₁ with ⟨rfl, rfl⟩ | ⟨e₁, he₁, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      rcases hc₂ with ⟨rfl, rfl⟩ | ⟨e₂, he₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      first
      | exact ⟨rfl, rfl⟩ | exact (hu₁.2 (he₂ ▸ e₂.2)).elim | exact (hu₂.2 (he₁ ▸ e₁.2)).elim
      | (cases Subtype.ext (he₁.trans he₂.symm);
         first | exact ⟨rfl, rfl⟩ | exact (hhalf_ne he₁ heq).elim
               | exact (hhalf_ne he₁ heq.symm).elim)
  · have h1' := (gluedGraph_adj_of_ne hne₁).mp h₁
    have h2' := (gluedGraph_adj_of_ne hne₂).mp h₂
    obtain ⟨rfl, rfl⟩ := hN₁.hasDistinctEdgeSeparations hconn h1'.1 h2'.1
      ((inter_edgeSep hconn hne₁ h₁).symm.trans (heq.trans (inter_edgeSep hconn hne₂ h₂)))
    exact ⟨congrArg (Sigma.mk b₁) ((bAtt_eu hconn h1'.1).unique h1'.2.1 h2'.2.1),
      congrArg (Sigma.mk b₁') ((bAtt_eu hconn h1'.1.symm).unique h1'.2.2 h2'.2.2)⟩

private lemma tutte_torso (z : TI G) : (G.subsetTorso (TB G z)).IsTutte2SepTorso := by
  classical
  rcases z with ⟨b, v⟩
  rw [← (subsetTorsoInduceIso hconn b (Subtype.coe_image_subset _ _)).isTutte2SepTorso_iff,
    preimage_image_eq _ Subtype.val_injective]
  cases v with
  | inl u =>
    dsimp only [SB]; rw [subdivBag_inl]
    by_cases h3 : 3 ≤ ENat.card (L1B G b)
    · let _ := locallyFiniteInduce (G := G) (L1B G b)
      exact isTutte2SepTorso_treeSetBag_nestedTwoSeps
        (levelOneBag_isVertexConnected_two_of_three_le hconn b h3) u
    · rw [show BB G b u = univ from eq_univ_iff_forall.mpr fun _ ↦
          mem_treeSetBag_iff.mpr fun _ hs ↦ (n2_empty_of_lt_three hconn b h3 ▸ u.2.1 hs).elim,
        (G.induce (L1B G b)).subsetTorsoUnivIso.isTutte2SepTorso_iff]
      exact levelOneBag_isTutte2SepTorso_of_lt_three hconn b h3
  | inr e =>
    obtain ⟨t₁, t₂, ht, he⟩ := exists_adj_of_mem_edgeSet e.2.1
    obtain ⟨a, c, hac, hpair⟩ := bGraph_adj_inter_pair hconn ht
    dsimp only [SB]; rw [subdivBag_inr_eq_inter he, hpair]
    have hN := n2_isNested hconn b
    obtain ⟨-, C₁, -, -, -, hC₁a, -⟩ :=
      hN.hasTightEdgeSeparations (levelOneBag_connected hconn b) ht
    revert C₁ hC₁a
    rw [(hN.isTreeDecomposition (levelOneBag_connected hconn b)).edgeSep_inter_eq ht, hpair]
    intro C₁ hC₁a
    obtain ⟨p, hpC, hap⟩ := hC₁a a (mem_insert a _)
    obtain ⟨q, hqC, hcq⟩ := hC₁a c (mem_insert_of_mem a rfl)
    have hadj : ((G.induce (L1B G b)).subsetTorso {a, c}).Adj ⟨a, mem_insert a _⟩
        ⟨c, mem_insert_of_mem a rfl⟩ :=
      ⟨by simp [hac], .inr ⟨⟨p, hpC.1⟩, ⟨q, hqC.1⟩, hap, hcq,
        ConnectedComponent.exact (hpC.2.trans hqC.2.symm)⟩⟩
    let f : ({a, c} : Set _) ≃ Fin 2 :=
      { toFun x := if x.1 = a then 0 else 1
        invFun i := if i = 0 then ⟨a, mem_insert a _⟩ else ⟨c, mem_insert_of_mem a rfl⟩
        left_inv := by rintro ⟨_, rfl | rfl⟩ <;> simp [hac.symm]
        right_inv := by intro i; fin_cases i <;> simp [hac.symm] }
    refine .inr (.inr ⟨2, le_rfl, ⟨{ toEquiv := f, map_rel_iff' := fun {x y} ↦
      ⟨fun hne ↦ ?_, fun h he ↦ h.ne (f.injective he)⟩ }⟩⟩)
    rcases x with ⟨_, rfl | rfl⟩ <;> rcases y with ⟨_, rfl | rfl⟩ <;>
      first | exact (hne rfl).elim | exact hadj | exact hadj.symm

end LocallyFinite

theorem dromsServatius_exists_isTutte2SepDecomposition_proof (G : SimpleGraph V)
    [G.LocallyFinite] (hconn : G.Connected) :
    ∃ (I : Type u) (T : SimpleGraph I) (X : I → Set V),
      G.IsTreeDecomposition T X ∧ G.IsTutte2SepDecomposition T X := by
  have hTD := tutte_isTD hconn
  have hadh : HasAdhesionLe (TT G) (TB G) 2 := fun _ _ h ↦
    ⟨(adh_card hconn h).1, by rw [(adh_card hconn h).2]; split_ifs <;> omega⟩
  have htight := tutte_tight hconn
  exact ⟨TI G, TT G, TB G, hTD, tutte_isCanon hconn, hadh, htight, tutte_distinct hconn,
    fun z ↦ ⟨isFaithfulMinor_subsetTorso_of_adhesionLe_two hTD hadh htight z,
      tutte_torso hconn z⟩⟩

end SimpleGraph
