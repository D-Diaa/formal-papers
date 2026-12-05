module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.Orientability

/-!
# Vertex-Splitting Core and Link Surgery on Surface Triangulations

Shared $1$-dimensional link-surgery lemmas, corner and link-decomposition definitions, and the
unified vertex-splitting complex `AbstractSimplicialComplex.splitComplex` underlying both
`cornerSplit` and `truncatedCornerSplit` on `Option ι`.

## Main declarations

- Link surgery: `AbstractSimplicialComplex.mem_vertices_iff_exists_adj`,
  `AbstractSimplicialComplex.embL`, `embL_adj`, `embL_pure`, `emb_core`, `embL_endpoints`,
  `isLinkCycle_of_emb`, `isLinkPath_of_emb`, `isLinkPath_singleEdge`,
  `isLinkCycle_closeLinkPath`, `isLinkPath_attachEdge`, `isLinkCycle_splitVertex`,
  `isLinkPath_splitVertex`, `isLinkCycle_subdivideEdge`.
- Corners and splits: `AbstractSimplicialComplex.IsCorner`,
  `AbstractSimplicialComplex.IsTruncatedCorner`, `AbstractSimplicialComplex.IsLinkArc`,
  `AbstractSimplicialComplex.IsTruncatedLinkSplit`, `AbstractSimplicialComplex.cornerSplit`,
  `AbstractSimplicialComplex.truncatedCornerSplit`.
- Unified splitting core: `AbstractSimplicialComplex.splitComplex`, `cornerSplit_eq_splitComplex`,
  `truncatedCornerSplit_eq_splitComplex`, `mem_splitComplex_none_v_t`, `mem_splitComplex_none_xy`,
  `mem_splitComplex_v_xy`, `mem_splitComplex_xyz`, `splitComplex_vertexLink_isPure_one`,
  `splitComplex_connected`, `splitComplex_faceCount_two`, `splitComplex_orientable_mp`,
  `orient_along_walk`.
-/

public section

namespace AbstractSimplicialComplex

/-! ### 1. Graph-surgery helpers for $1$-dimensional link complexes -/

section LinkSurgery

variable {ι κ : Type*}

private lemma card_triple [DecidableEq ι] {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset ι).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private lemma ncard_image_injOn {f : ι → κ} {S : Set ι} (hf : Set.InjOn f S) :
    (f '' S).ncard = S.ncard := by
  rw [Set.ncard_def, hf.encard_image, ← Set.ncard_def]

/-- In a pure $1$-dimensional pre-abstract simplicial complex, a vertex belongs to `L.vertices`
if and only if it has at least one neighbor in `L.oneSkeleton`. -/
theorem mem_vertices_iff_exists_adj {L : PreAbstractSimplicialComplex ι}
    (hpure : L.IsPure 1) (x : ι) : x ∈ L.vertices ↔ ∃ y, L.oneSkeleton.Adj x y := by
  classical
  refine ⟨fun hx ↦ ?_,
    fun ⟨_, h⟩ ↦ PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj h.symm⟩
  obtain ⟨e, he, hsub, hc⟩ := hpure.exists_coface (PreAbstractSimplicialComplex.mem_vertices.mp hx)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
  rcases Finset.mem_insert.mp (hsub (Finset.mem_singleton_self x)) with rfl | hxb
  · exact ⟨b, PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hab, he⟩⟩
  · rw [Finset.mem_singleton.mp hxb]
    exact ⟨a, PreAbstractSimplicialComplex.oneSkeleton_adj.mpr
      ⟨hab.symm, by rwa [Finset.pair_comm]⟩⟩

private lemma ncard_insert_sdiff_singleton {S : Set ι} (hfin : S.Finite) {a b : ι}
    (ha : a ∈ S) (hb : b ∉ S) : (insert b (S \ {a})).ncard = S.ncard := by
  rw [Set.ncard_insert_of_notMem (by rintro ⟨h, _⟩; exact hb h) hfin.sdiff]
  have hadd := Set.ncard_insert_of_notMem (a := a) (s := S \ {a}) (by simp) hfin.sdiff
  rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem ha] at hadd; omega

private lemma reachable_of_adj_mono {G H : SimpleGraph ι} (h : ∀ a b, G.Adj a b → H.Adj a b)
    {x y : ι} (hr : G.Reachable x y) : H.Reachable x y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr ⊢
  exact hr.rec .refl fun _ hadj ih ↦ ih.tail (h _ _ hadj)

/-- Pushforward of a pre-abstract simplicial complex on `ι` to `Option ι` along `Option.some`. -/
def embL (L : PreAbstractSimplicialComplex ι) :
    PreAbstractSimplicialComplex (Option ι) where
  faces := {ρ : Finset (Option ι) | ρ.Nonempty ∧ ∃ e ∈ L.faces, ρ = e.map Function.Embedding.some}
  isRelLowerSet_faces := by
    rintro σ ⟨_, e, he, rfl⟩; refine ⟨‹_›, fun {τ} hτσ hτ ↦ ⟨hτ, ?_⟩⟩
    classical
    refine ⟨τ.preimage some (Option.some_injective ι).injOn,
      (L.isRelLowerSet_faces he).2 (fun x hx ↦ ?_) ?_, ?_⟩
    · obtain ⟨a, ha, hax⟩ := Finset.mem_map.mp (hτσ (Finset.mem_preimage.mp hx))
      exact Option.some_injective _ hax ▸ ha
    · obtain ⟨y, hy⟩ := hτ
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp (hτσ hy)
      exact ⟨x, Finset.mem_preimage.mpr hy⟩
    · ext y
      simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.some_apply]
      exact ⟨fun hy ↦ let ⟨x, _, hx⟩ := Finset.mem_map.mp (hτσ hy)
          ⟨x, by simpa [← hx] using hy, hx⟩,
        fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx⟩

theorem embL_def (L : PreAbstractSimplicialComplex ι) :
    (embL L).faces =
      {ρ : Finset (Option ι) | ρ.Nonempty ∧ ∃ e ∈ L.faces, ρ = e.map Function.Embedding.some} := by
  rfl

@[simp, grind =]
theorem mem_embL_iff {L : PreAbstractSimplicialComplex ι} {ρ : Finset (Option ι)} :
    ρ ∈ embL L ↔ ρ.Nonempty ∧ ∃ e ∈ L.faces, ρ = e.map Function.Embedding.some := by rfl

/-- Characterization of adjacency in the $1$-skeleton of `embL L`. -/
theorem embL_adj (L : PreAbstractSimplicialComplex ι) (x y : Option ι) :
    (embL L).oneSkeleton.Adj x y ↔ ∃ a b, some a = x ∧ some b = y ∧ L.oneSkeleton.Adj a b := by
  classical
  rw [PreAbstractSimplicialComplex.oneSkeleton_adj]
  refine ⟨fun ⟨hne, _, e, he, hp⟩ ↦ ?_, fun ⟨a, b, ha, hb, h⟩ ↦ ?_⟩
  · rcases x with _ | a
    · exact absurd (hp ▸ by simp : none ∈ e.map Function.Embedding.some) (by simp)
    rcases y with _ | b
    · exact absurd (hp ▸ by simp : none ∈ e.map Function.Embedding.some) (by simp)
    refine ⟨a, b, rfl, rfl,
      PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨by simpa using hne, ?_⟩⟩
    have heq : ({a, b} : Finset ι) = e := by
      ext z; have hz : some z ∈ ({some a, some b} : Finset (Option ι)) ↔
        some z ∈ e.map Function.Embedding.some := by rw [hp]
      simpa using hz
    exact heq ▸ he
  · subst ha; subst hb
    obtain ⟨hab, hm⟩ := PreAbstractSimplicialComplex.oneSkeleton_adj.mp h
    exact ⟨by simp [hab], Finset.insert_nonempty _ _, {a, b}, hm,
      by ext z; simp [Finset.mem_insert, Finset.mem_singleton]⟩

/-- Pushing a pure $1$-dimensional complex forward along `Option.some` preserves purity. -/
theorem embL_pure {L : PreAbstractSimplicialComplex ι} (hL : L.IsPure 1) :
    (embL L).IsPure 1 := by
  refine PreAbstractSimplicialComplex.isPure_iff.mpr fun ρ ⟨hρne, e, he, hρ⟩ ↦ ?_
  obtain ⟨f, hf, hef, hfc⟩ := hL.exists_coface he
  exact ⟨f.map Function.Embedding.some,
    ⟨Finset.map_nonempty.mpr (Finset.card_pos.mp (by omega)), f, hf, rfl⟩,
    hρ ▸ Finset.map_subset_map.mpr hef, by rw [Finset.card_map, hfc]⟩

/-- An embedding inducing an isomorphism of $1$-skeleta between pure $1$-dimensional complexes
transports vertex sets, neighbor sets, and reachability. -/
theorem emb_core {L : PreAbstractSimplicialComplex ι} {L' : PreAbstractSimplicialComplex κ}
    (f : ι ↪ κ) (hpureL : L.IsPure 1) (hpure' : L'.IsPure 1)
    (hadj : ∀ x y : κ, L'.oneSkeleton.Adj x y ↔ ∃ a b, f a = x ∧ f b = y ∧ L.oneSkeleton.Adj a b) :
    L'.vertices = f '' L.vertices ∧
      (∀ a : ι, {y : κ | L'.oneSkeleton.Adj (f a) y} = f '' {b : ι | L.oneSkeleton.Adj a b}) ∧
      (∀ a b : ι, L.oneSkeleton.Reachable a b → L'.oneSkeleton.Reachable (f a) (f b)) := by
  refine ⟨Set.ext fun x ↦ ?_, fun a ↦ Set.ext fun y ↦ ?_, fun a b hr ↦ ?_⟩
  · rw [mem_vertices_iff_exists_adj hpure', Set.mem_image]
    exact ⟨fun ⟨y, hxy⟩ ↦ let ⟨a, _, hx, _, hab⟩ := (hadj x y).mp hxy
        ⟨a, PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hab.symm, hx⟩,
      fun ⟨a, ha, hx⟩ ↦ let ⟨b, hab⟩ := (mem_vertices_iff_exists_adj hpureL a).mp ha
        ⟨f b, (hadj x (f b)).mpr ⟨a, b, hx, rfl, hab⟩⟩⟩
  · simp only [Set.mem_ofPred_eq, hadj, Set.mem_image]
    exact ⟨fun ⟨a', b, ha', hb, h⟩ ↦ ⟨b, f.injective ha' ▸ h, hb⟩,
      fun ⟨b, h, hb⟩ ↦ ⟨a, b, rfl, hb, h⟩⟩
  · rw [SimpleGraph.reachable_iff_reflTransGen] at hr ⊢
    exact hr.rec .refl fun _ h ih ↦ ih.tail ((hadj _ _).mpr ⟨_, _, rfl, rfl, h⟩)

/-- Degree-`1` endpoints of `embL L` are the `Option.some`-image of the endpoints of `L`. -/
theorem embL_endpoints {L : PreAbstractSimplicialComplex ι} (hP : L.IsLinkPath)
    {S : Set ι} (hend : {x ∈ L.vertices | ({y | L.oneSkeleton.Adj x y}).ncard = 1} = S) :
    {x ∈ (embL L).vertices | ({y | (embL L).oneSkeleton.Adj x y}).ncard = 1} = some '' S := by
  have hpure := (PreAbstractSimplicialComplex.isLinkPath_iff.mp hP).2.1
  have hcore := emb_core Function.Embedding.some hpure (embL_pure hpure) (embL_adj L)
  ext x
  simp only [Set.mem_ofPred_eq, hcore.1, Set.mem_image, Function.Embedding.some_apply]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hd⟩
    have hnb := hcore.2.1 a; simp only [Function.Embedding.some_apply] at hnb
    rw [hnb, Set.ncard_image_of_injective _ (Option.some_injective ι)] at hd
    exact ⟨a, hend ▸ ⟨ha, hd⟩, rfl⟩
  · rintro ⟨a, haS, rfl⟩
    have ⟨ha, hd⟩ := hend.symm ▸ haS
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    have hnb := hcore.2.1 a; simp only [Function.Embedding.some_apply] at hnb
    rwa [hnb, Set.ncard_image_of_injective _ (Option.some_injective ι)]

/-- Transport of `IsLinkCycle` along an embedding identifying the $1$-skeleton. -/
theorem isLinkCycle_of_emb {L : PreAbstractSimplicialComplex ι}
    {L' : PreAbstractSimplicialComplex κ} (f : ι ↪ κ) (hpure : L'.IsPure 1)
    (hadj : ∀ x y : κ, L'.oneSkeleton.Adj x y ↔ ∃ a b, f a = x ∧ f b = y ∧ L.oneSkeleton.Adj a b)
    (hL : L.IsLinkCycle) : L'.IsLinkCycle := by
  obtain ⟨hfin, hpureL, hne, hreachL, hdeg⟩ := PreAbstractSimplicialComplex.isLinkCycle_iff.mp hL
  obtain ⟨hV, hnb, hreach⟩ := emb_core f hpureL hpure hadj
  refine PreAbstractSimplicialComplex.isLinkCycle_iff.mpr
    ⟨by rw [PreAbstractSimplicialComplex.isFinite_def, hV]; exact hfin.image f, hpure,
     by rw [← PreAbstractSimplicialComplex.vertices_nonempty_iff, hV]
        exact (PreAbstractSimplicialComplex.vertices_nonempty_iff.mpr hne).image f,
     fun x hx y hy ↦ by
       obtain ⟨a, ha, rfl⟩ := hV ▸ hx; obtain ⟨b, hb, rfl⟩ := hV ▸ hy
       exact hreach a b (hreachL a ha b hb),
     fun x hx ↦ by
       obtain ⟨a, ha, rfl⟩ := hV ▸ hx
       rw [hnb a, Set.ncard_image_of_injective _ f.injective]; exact hdeg a ha⟩

/-- Transport of `IsLinkPath` along an embedding identifying the $1$-skeleton. -/
theorem isLinkPath_of_emb {L : PreAbstractSimplicialComplex ι}
    {L' : PreAbstractSimplicialComplex κ} (f : ι ↪ κ) (hpure : L'.IsPure 1)
    (hadj : ∀ x y : κ, L'.oneSkeleton.Adj x y ↔ ∃ a b, f a = x ∧ f b = y ∧ L.oneSkeleton.Adj a b)
    (hL : L.IsLinkPath) : L'.IsLinkPath := by
  obtain ⟨hfin, hpureL, hne, hreachL, hdeg, hend2⟩ :=
    PreAbstractSimplicialComplex.isLinkPath_iff.mp hL
  obtain ⟨hV, hnb, hreach⟩ := emb_core f hpureL hpure hadj
  have hend : {x ∈ L'.vertices | ({y : κ | L'.oneSkeleton.Adj x y}).ncard = 1} =
      f '' {a ∈ L.vertices | ({b : ι | L.oneSkeleton.Adj a b}).ncard = 1} := Set.ext fun x ↦ by
    simp only [Set.mem_ofPred_eq, hV, Set.mem_image]
    exact ⟨fun ⟨⟨a, ha, hax⟩, hd⟩ ↦ ⟨a, ⟨ha, by
        rwa [← hax, hnb a, Set.ncard_image_of_injective _ f.injective] at hd⟩, hax⟩,
      fun ⟨a, ⟨ha, hd⟩, hax⟩ ↦ ⟨⟨a, ha, hax⟩, by
        rwa [← hax, hnb a, Set.ncard_image_of_injective _ f.injective]⟩⟩
  refine PreAbstractSimplicialComplex.isLinkPath_iff.mpr
    ⟨by rw [PreAbstractSimplicialComplex.isFinite_def, hV]; exact hfin.image f, hpure,
     by rw [← PreAbstractSimplicialComplex.vertices_nonempty_iff, hV]
        exact (PreAbstractSimplicialComplex.vertices_nonempty_iff.mpr hne).image f,
     fun x hx y hy ↦ by
       obtain ⟨a, ha, rfl⟩ := hV ▸ hx; obtain ⟨b, hb, rfl⟩ := hV ▸ hy
       exact hreach a b (hreachL a ha b hb),
     fun x hx ↦ by
       obtain ⟨a, ha, rfl⟩ := hV ▸ hx
       rw [hnb a, Set.ncard_image_of_injective _ f.injective]; exact hdeg a ha,
     by rw [hend, Set.ncard_image_of_injective _ f.injective]; exact hend2⟩

/-- A pure $1$-dimensional complex whose $1$-skeleton consists of a single edge `{a, b}` is a
link path. -/
theorem isLinkPath_singleEdge {L : PreAbstractSimplicialComplex ι} {a b : ι}
    (hab : a ≠ b) (hpure : L.IsPure 1)
    (hadj : ∀ x y, L.oneSkeleton.Adj x y ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) : L.IsLinkPath := by
  have hV : L.vertices = {a, b} := Set.ext fun x ↦ by
    rw [mem_vertices_iff_exists_adj hpure]; simp only [hadj, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.elim (Or.inl ∘ And.left) (Or.inr ∘ And.left),
      fun h ↦ h.elim (fun hx ↦ ⟨b, Or.inl ⟨hx, rfl⟩⟩) (fun hx ↦ ⟨a, Or.inr ⟨hx, rfl⟩⟩)⟩
  have hnb : ∀ x ∈ L.vertices, ({y | L.oneSkeleton.Adj x y}).ncard = 1 := fun x hx ↦ by
    rcases hV ▸ hx with hxa | hxb
    · rw [hxa, show {y | L.oneSkeleton.Adj a y} = {b} from Set.ext fun y ↦ by
        simp [hadj, hab], Set.ncard_singleton]
    · rw [Set.mem_singleton_iff.mp hxb, show {y | L.oneSkeleton.Adj b y} = {a} from
        Set.ext fun y ↦ by simp [hadj, hab.symm], Set.ncard_singleton]
  have hab_adj : L.oneSkeleton.Adj a b := (hadj a b).mpr (Or.inl ⟨rfl, rfl⟩)
  refine PreAbstractSimplicialComplex.isLinkPath_iff.mpr
    ⟨by rw [PreAbstractSimplicialComplex.isFinite_def, hV]; exact Set.toFinite _, hpure,
     PreAbstractSimplicialComplex.vertices_nonempty_iff.mp ⟨a, hV ▸ Or.inl rfl⟩,
     fun x hx y hy ↦ by
       rcases hV ▸ hx with rfl | hx' <;> rcases hV ▸ hy with rfl | hy'
       · rfl
       · rw [Set.mem_singleton_iff.mp hy']; exact hab_adj.reachable
       · rw [Set.mem_singleton_iff.mp hx']; exact hab_adj.symm.reachable
       · rw [Set.mem_singleton_iff.mp hx', Set.mem_singleton_iff.mp hy'],
     fun x hx ↦ Or.inl (hnb x hx), by
       rw [show {x ∈ L.vertices | ({y | L.oneSkeleton.Adj x y}).ncard = 1} = {a, b} from
         Set.ext fun x ↦ ⟨fun h ↦ hV ▸ h.1, fun hx ↦ ⟨hV ▸ hx, hnb x (hV ▸ hx)⟩⟩,
         Set.ncard_pair hab]⟩

/-- Closing a link path `P` with endpoints `{a, b}` by adjoining a fresh vertex `z` connected to
`a` and `b` produces a link cycle. -/
theorem isLinkCycle_closeLinkPath {P C : PreAbstractSimplicialComplex ι} {a b z : ι}
    (hP : P.IsLinkPath) (hab : a ≠ b) (hz : z ∉ P.vertices)
    (hend : {x ∈ P.vertices | ({y | P.oneSkeleton.Adj x y}).ncard = 1} = {a, b})
    (hpure : C.IsPure 1)
    (hadj : ∀ x y, C.oneSkeleton.Adj x y ↔
      P.oneSkeleton.Adj x y ∨ (x = z ∧ (y = a ∨ y = b)) ∨ (y = z ∧ (x = a ∨ x = b))) :
    C.IsLinkCycle := by
  obtain ⟨hfinP, hpureP, _, hreachP, hdegP, _⟩ := PreAbstractSimplicialComplex.isLinkPath_iff.mp hP
  have ha := hend.symm ▸ Set.mem_insert a {b}
  have hb := hend.symm ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
  have hV : C.vertices = insert z P.vertices := Set.ext fun x ↦ by
    rw [mem_vertices_iff_exists_adj hpure, Set.mem_insert_iff]
    exact ⟨fun ⟨y, hxy⟩ ↦ ((hadj x y).mp hxy).elim
        (fun h ↦ Or.inr (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj h.symm))
        (fun h ↦ h.elim (Or.inl ∘ And.left) (fun ⟨_, h'⟩ ↦ Or.inr (h'.elim (· ▸ ha.1) (· ▸ hb.1)))),
      fun hx ↦ hx.elim (fun hxz ↦ ⟨a, (hadj x a).mpr (Or.inr (Or.inl ⟨hxz, Or.inl rfl⟩))⟩)
        (fun hxP ↦ let ⟨y, hxy⟩ := (mem_vertices_iff_exists_adj hpureP x).mp hxP
          ⟨y, (hadj x y).mpr (Or.inl hxy)⟩)⟩
  have hza : C.oneSkeleton.Adj z a := (hadj z a).mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
  have hmono := fun x y ↦ reachable_of_adj_mono (x := x) (y := y)
    (fun _ _ h ↦ (hadj _ _).mpr (Or.inl h))
  refine PreAbstractSimplicialComplex.isLinkCycle_iff.mpr
    ⟨by rw [PreAbstractSimplicialComplex.isFinite_def, hV]; exact hfinP.insert z, hpure,
     PreAbstractSimplicialComplex.vertices_nonempty_iff.mp ⟨z, hV ▸ Set.mem_insert z _⟩,
     fun x hx y hy ↦ by
       rcases hV ▸ hx with rfl | hxP <;> rcases hV ▸ hy with rfl | hyP
       · rfl
       · exact hza.reachable.trans (hmono a y (hreachP a ha.1 y hyP))
       · exact (hmono x a (hreachP x hxP a ha.1)).trans hza.symm.reachable
       · exact hmono x y (hreachP x hxP y hyP),
     fun x hx ↦ ?_⟩
  rcases hV ▸ hx with hxz | hxP
  · rw [hxz, show {y | C.oneSkeleton.Adj z y} = {a, b} from Set.ext fun y ↦ by
      simp only [Set.mem_ofPred_eq, hadj, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ (hz
        (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj h1.symm)).elim)
        (fun h2 ↦ h2.elim And.right (fun ⟨_, h3⟩ ↦ (hz (h3.elim (· ▸ ha.1) (· ▸ hb.1))).elim)),
        fun hy ↦ Or.inr (Or.inl ⟨trivial, hy⟩)⟩, Set.ncard_pair hab]
  · have hxz : x ≠ z := fun h ↦ hz (h ▸ hxP)
    by_cases hxa : x = a ∨ x = b
    · rw [show {y | C.oneSkeleton.Adj x y} = insert z {y | P.oneSkeleton.Adj x y} from
        Set.ext fun y ↦ by
          simp only [Set.mem_ofPred_eq, hadj, Set.mem_insert_iff]
          exact ⟨fun h ↦ h.elim Or.inr (fun h2 ↦ h2.elim (fun ⟨h3, _⟩ ↦ (hxz h3).elim)
            (Or.inl ∘ And.left)), fun h ↦ h.elim (fun hy ↦ Or.inr (Or.inr ⟨hy, hxa⟩)) Or.inl⟩,
        Set.ncard_insert_of_notMem (fun h ↦ hz
          (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj h))
          (PreAbstractSimplicialComplex.finite_oneSkeleton_neighborSet hfinP x)]
      rcases hxa with rfl | rfl <;> [rw [ha.2]; rw [hb.2]]
    · push Not at hxa
      rw [show {y | C.oneSkeleton.Adj x y} = {y | P.oneSkeleton.Adj x y} from Set.ext fun y ↦ by
        simp only [Set.mem_ofPred_eq, hadj]
        exact ⟨fun h ↦ h.elim id (fun h2 ↦ h2.elim (fun ⟨h3, _⟩ ↦ (hxz h3).elim)
          (fun ⟨_, h3⟩ ↦ (h3.elim hxa.1 hxa.2).elim)), Or.inl⟩]
      exact (hdegP x hxP).resolve_left fun h1 ↦
        (hend ▸ ⟨hxP, h1⟩ : x ∈ ({a, b} : Set ι)).elim hxa.1 hxa.2

/-- Attaching a fresh vertex `z` by a single edge to a degree-`1` endpoint `a` of a link path `P`
produces a link path. -/
theorem isLinkPath_attachEdge {P Q : PreAbstractSimplicialComplex ι} {a z : ι}
    (hP : P.IsLinkPath) (haP : a ∈ P.vertices) (ha1 : ({y | P.oneSkeleton.Adj a y}).ncard = 1)
    (hz : z ∉ P.vertices) (hpure : Q.IsPure 1)
    (hadj : ∀ x y, Q.oneSkeleton.Adj x y ↔
      P.oneSkeleton.Adj x y ∨ (x = a ∧ y = z) ∨ (x = z ∧ y = a)) : Q.IsLinkPath := by
  obtain ⟨hfinP, hpureP, _, hreachP, hdegP, hendP⟩ :=
    PreAbstractSimplicialComplex.isLinkPath_iff.mp hP
  have haz : a ≠ z := fun h ↦ hz (h ▸ haP)
  have hV : Q.vertices = insert z P.vertices := Set.ext fun x ↦ by
    rw [mem_vertices_iff_exists_adj hpure, Set.mem_insert_iff]
    exact ⟨fun ⟨y, hxy⟩ ↦ ((hadj x y).mp hxy).elim
        (fun h ↦ Or.inr (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj h.symm))
        (fun h ↦ h.elim (fun ⟨hxa, _⟩ ↦ Or.inr (hxa ▸ haP)) (Or.inl ∘ And.left)),
      fun hx ↦ hx.elim (fun hxz ↦ ⟨a, (hadj x a).mpr (Or.inr (Or.inr ⟨hxz, rfl⟩))⟩)
        (fun hxP ↦ let ⟨y, hxy⟩ := (mem_vertices_iff_exists_adj hpureP x).mp hxP
          ⟨y, (hadj x y).mpr (Or.inl hxy)⟩)⟩
  have hza : Q.oneSkeleton.Adj z a := (hadj z a).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hdeg_z : ({y | Q.oneSkeleton.Adj z y}).ncard = 1 := by
    rw [show {y | Q.oneSkeleton.Adj z y} = {a} from Set.ext fun y ↦ by
      simp only [Set.mem_ofPred_eq, hadj, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ (hz
        (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj h1.symm)).elim)
        (fun h2 ↦ h2.elim (fun ⟨h3, _⟩ ↦ (haz.symm h3).elim) And.right),
        fun hy ↦ Or.inr (Or.inr ⟨trivial, hy⟩)⟩, Set.ncard_singleton]
  have hdeg_a : ({y | Q.oneSkeleton.Adj a y}).ncard = 2 := by
    rw [show {y | Q.oneSkeleton.Adj a y} = insert z {y | P.oneSkeleton.Adj a y} from
      Set.ext fun y ↦ by
        simp only [Set.mem_ofPred_eq, hadj, Set.mem_insert_iff]
        exact ⟨fun h ↦ h.elim Or.inr (fun h2 ↦ h2.elim (Or.inl ∘ And.right)
          (fun ⟨h3, _⟩ ↦ (haz h3).elim)),
          fun h ↦ h.elim (fun hy ↦ Or.inr (Or.inl ⟨trivial, hy⟩)) Or.inl⟩,
      Set.ncard_insert_of_notMem (fun h ↦ hz
        (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj h))
        (PreAbstractSimplicialComplex.finite_oneSkeleton_neighborSet hfinP a), ha1]
  have hnx : ∀ x, x ≠ z → x ≠ a → {y | Q.oneSkeleton.Adj x y} = {y | P.oneSkeleton.Adj x y} :=
    fun x hxz hxa ↦ Set.ext fun y ↦ by
      simp only [Set.mem_ofPred_eq, hadj]
      exact ⟨fun h ↦ h.elim id (fun h2 ↦ h2.elim (fun ⟨h3, _⟩ ↦ (hxa h3).elim)
        (fun ⟨h3, _⟩ ↦ (hxz h3).elim)), Or.inl⟩
  have hmono := fun x y ↦ reachable_of_adj_mono (x := x) (y := y)
    (fun _ _ h ↦ (hadj _ _).mpr (Or.inl h))
  refine PreAbstractSimplicialComplex.isLinkPath_iff.mpr
    ⟨by rw [PreAbstractSimplicialComplex.isFinite_def, hV]; exact hfinP.insert z, hpure,
     PreAbstractSimplicialComplex.vertices_nonempty_iff.mp ⟨z, hV ▸ Set.mem_insert z _⟩,
     fun x hx y hy ↦ by
       rcases hV ▸ hx with rfl | hxP <;> rcases hV ▸ hy with rfl | hyP
       · rfl
       · exact hza.reachable.trans (hmono a y (hreachP a haP y hyP))
       · exact (hmono x a (hreachP x hxP a haP)).trans hza.symm.reachable
       · exact hmono x y (hreachP x hxP y hyP),
     fun x hx ↦ by
       rcases hV ▸ hx with rfl | hxP
       · exact Or.inl hdeg_z
       · by_cases hxa : x = a
         · exact Or.inr (hxa ▸ hdeg_a)
         · rw [hnx x (fun h ↦ hz (h ▸ hxP)) hxa]; exact hdegP x hxP, ?_⟩
  let E : Set ι := {x ∈ P.vertices | ({y | P.oneSkeleton.Adj x y}).ncard = 1}
  have hend : {x ∈ Q.vertices | ({y | Q.oneSkeleton.Adj x y}).ncard = 1} = insert z (E \ {a}) :=
    Set.ext fun x ↦ by
      simp only [E, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, hV]
      refine ⟨fun ⟨hx, hd⟩ ↦ hx.elim Or.inl fun hxP ↦ ?_,
        fun hx ↦ hx.elim (fun h ↦ ⟨Or.inl h, h ▸ hdeg_z⟩) fun ⟨⟨hxP, hd⟩, hxa⟩ ↦
          ⟨Or.inr hxP, by rwa [hnx x (fun h ↦ hz (h ▸ hxP)) hxa]⟩⟩
      have hxa : x ≠ a := fun h ↦ by rw [h, hdeg_a] at hd; omega
      rw [hnx x (fun h ↦ hz (h ▸ hxP)) hxa] at hd; exact Or.inr ⟨⟨hxP, hd⟩, hxa⟩
  have hfinE : E.Finite := hfinP.subset fun _ h ↦ h.1
  rw [hend, ncard_insert_sdiff_singleton hfinE ⟨haP, ha1⟩ (fun h ↦ hz h.1), hendP]

private lemma splitVertex_core {L L' : PreAbstractSimplicialComplex ι} {v v' y₁ y₂ : ι}
    (hfin : L.IsFinite) (hpureL : L.IsPure 1) (hvL : v ∈ L.vertices)
    (hv' : v' ∉ L.vertices) (hyne : y₁ ≠ y₂)
    (hnb_v : {w | L.oneSkeleton.Adj v w} = {y₁, y₂})
    (hreachL : ∀ x ∈ L.vertices, ∀ y ∈ L.vertices, L.oneSkeleton.Reachable x y)
    (hpure' : L'.IsPure 1)
    (hadj : ∀ x y, L'.oneSkeleton.Adj x y ↔
      (L.oneSkeleton.Adj x y ∧ ¬ ((x = v ∧ y = y₁) ∨ (x = y₁ ∧ y = v))) ∨
      (x = v' ∧ (y = v ∨ y = y₁)) ∨ (y = v' ∧ (x = v ∨ x = y₁))) :
    L'.vertices = insert v' L.vertices ∧
      (∀ x ∈ L'.vertices, ∀ y ∈ L'.vertices, L'.oneSkeleton.Reachable x y) ∧
      ({w | L'.oneSkeleton.Adj v' w}).ncard = 2 ∧ ({w | L'.oneSkeleton.Adj v w}).ncard = 2 ∧
      ∀ x ∈ L.vertices, x ≠ v →
        ({w | L'.oneSkeleton.Adj x w}).ncard = ({w | L.oneSkeleton.Adj x w}).ncard := by
  have hvy₁ : L.oneSkeleton.Adj v y₁ :=
    show y₁ ∈ {w | L.oneSkeleton.Adj v w} from hnb_v ▸ Set.mem_insert y₁ {y₂}
  have hvy₂ : L.oneSkeleton.Adj v y₂ :=
    show y₂ ∈ {w | L.oneSkeleton.Adj v w} from
      hnb_v ▸ Set.mem_insert_of_mem y₁ (Set.mem_singleton y₂)
  have hy₁L : y₁ ∈ L.vertices := PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hvy₁
  have hv'_ne_v : v' ≠ v := fun h ↦ hv' (h ▸ hvL)
  have hV : L'.vertices = insert v' L.vertices := Set.ext fun x ↦ by
    rw [mem_vertices_iff_exists_adj hpure', Set.mem_insert_iff]
    refine ⟨fun ⟨y, hxy⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rcases (hadj x y).mp hxy with ⟨h, _⟩ | ⟨hxv', _⟩ | ⟨_, hx'⟩
      · exact Or.inr (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj h.symm)
      · exact Or.inl hxv'
      · exact Or.inr (hx'.elim (· ▸ hvL) (· ▸ hy₁L))
    · rcases hx with hxv' | hxL
      · exact ⟨v, (hadj x v).mpr (Or.inr (Or.inl ⟨hxv', Or.inl rfl⟩))⟩
      · by_cases hxv : x = v
        · exact ⟨v', (hadj x v').mpr (Or.inr (Or.inr ⟨rfl, Or.inl hxv⟩))⟩
        · by_cases hxy₁ : x = y₁
          · exact ⟨v', (hadj x v').mpr (Or.inr (Or.inr ⟨rfl, Or.inr hxy₁⟩))⟩
          · obtain ⟨y, hxy⟩ := (mem_vertices_iff_exists_adj hpureL x).mp hxL
            exact ⟨y, (hadj x y).mpr (Or.inl ⟨hxy, by tauto⟩)⟩
  have hv'v : L'.oneSkeleton.Adj v' v := (hadj v' v).mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
  have hv'y₁ : L'.oneSkeleton.Adj v' y₁ := (hadj v' y₁).mpr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
  have hreachL' : ∀ a b, L.oneSkeleton.Reachable a b → L'.oneSkeleton.Reachable a b := by
    intro a b hr; rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    refine hr.rec (SimpleGraph.Reachable.refl a) fun {u w} _ hab ih ↦ ih.trans ?_
    by_cases h1 : (u = v ∧ w = y₁) ∨ (u = y₁ ∧ w = v)
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hv'v.symm.reachable.trans hv'y₁.reachable
      · exact hv'y₁.symm.reachable.trans hv'v.reachable
    · exact ((hadj u w).mpr (Or.inl ⟨hab, h1⟩)).reachable
  have hnb_v' : {w | L'.oneSkeleton.Adj v' w} = {v, y₁} := Set.ext fun w ↦ by
    simp only [Set.mem_ofPred_eq, hadj, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ (hv'
      (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj h1.symm)).elim)
      (fun h2 ↦ h2.elim And.right (fun ⟨_, h3⟩ ↦ (hv' (h3.elim (· ▸ hvL) (· ▸ hy₁L))).elim)),
      fun hw ↦ Or.inr (Or.inl ⟨trivial, hw⟩)⟩
  have hnb_v_new : {w | L'.oneSkeleton.Adj v w} = {v', y₂} := Set.ext fun w ↦ by
    simp only [Set.mem_ofPred_eq, hadj, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨hvw, hn⟩ ↦ (hnb_v ▸ hvw : w ∈ ({y₁, y₂} : Set ι)).elim
        (fun h1 ↦ (hn (Or.inl ⟨trivial, h1⟩)).elim) Or.inr)
      (fun h2 ↦ h2.elim (fun ⟨h1, _⟩ ↦ (hv'_ne_v.symm h1).elim) (Or.inl ∘ And.left)),
      fun hw ↦ hw.elim (fun hwv' ↦ Or.inr (Or.inr ⟨hwv', Or.inl trivial⟩)) (fun hwy₂ ↦ Or.inl
        ⟨hwy₂ ▸ hvy₂, fun hc ↦ hc.elim (fun h ↦ hyne (hwy₂ ▸ h.2).symm) (fun h ↦ hvy₁.ne h.1)⟩)⟩
  have hv'_ne_y₂ : v' ≠ y₂ := fun h ↦
    hv' (h ▸ PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hvy₂)
  refine ⟨hV, fun x hx y hy ↦ by
      rcases hV ▸ hx with rfl | hxL <;> rcases hV ▸ hy with rfl | hyL
      · rfl
      · exact hv'v.reachable.trans (hreachL' v y (hreachL v hvL y hyL))
      · exact (hreachL' x v (hreachL x hxL v hvL)).trans hv'v.symm.reachable
      · exact hreachL' x y (hreachL x hxL y hyL),
    by rw [hnb_v', Set.ncard_pair hvy₁.ne], by rw [hnb_v_new, Set.ncard_pair hv'_ne_y₂],
    fun x hxL hxv ↦ ?_⟩
  have hxv' : x ≠ v' := fun h ↦ hv' (h ▸ hxL)
  by_cases hxy₁ : x = y₁
  · rw [show {w | L'.oneSkeleton.Adj x w} = insert v' ({w | L.oneSkeleton.Adj x w} \ {v}) from
      Set.ext fun w ↦ by
        simp only [Set.mem_ofPred_eq, hadj, Set.mem_insert_iff, Set.mem_sdiff,
          Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨hxw, hn⟩ ↦ Or.inr ⟨hxw, fun hwv ↦ hn (Or.inr ⟨hxy₁, hwv⟩)⟩)
          (fun h2 ↦ h2.elim (fun ⟨h1, _⟩ ↦ (hxv' h1).elim) (Or.inl ∘ And.left)),
          fun hw ↦ hw.elim (fun hwv' ↦ Or.inr (Or.inr ⟨hwv', Or.inr hxy₁⟩))
            (fun ⟨hxw, hwv⟩ ↦ Or.inl ⟨hxw, fun hc ↦ hc.elim (fun h ↦ hxv h.1) (fun h ↦ hwv h.2)⟩)⟩,
      ncard_insert_sdiff_singleton
        (PreAbstractSimplicialComplex.finite_oneSkeleton_neighborSet hfin x) (hxy₁ ▸ hvy₁.symm)
        (fun h ↦ hv' (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj h))]
  · rw [show {w | L'.oneSkeleton.Adj x w} = {w | L.oneSkeleton.Adj x w} from Set.ext fun w ↦ by
      simp only [Set.mem_ofPred_eq, hadj]
      exact ⟨fun h ↦ h.elim And.left (fun h2 ↦ h2.elim (fun ⟨h1, _⟩ ↦ (hxv' h1).elim)
        (fun ⟨_, h1⟩ ↦ (h1.elim hxv hxy₁).elim)),
        fun h ↦ Or.inl ⟨h, fun hc ↦ hc.elim (fun h1 ↦ hxv h1.1) (fun h1 ↦ hxy₁ h1.1)⟩⟩]

/-- Subdividing an incident edge `{v, y₁}` of a degree-`2` vertex `v` in a link cycle `L` by
inserting a fresh vertex `v'` preserves `IsLinkCycle`. -/
theorem isLinkCycle_splitVertex {L L' : PreAbstractSimplicialComplex ι} {v v' y₁ y₂ : ι}
    (hL : L.IsLinkCycle) (hvL : v ∈ L.vertices) (hv' : v' ∉ L.vertices) (hyne : y₁ ≠ y₂)
    (hnb_v : {w | L.oneSkeleton.Adj v w} = {y₁, y₂}) (hpure' : L'.IsPure 1)
    (hadj : ∀ x y, L'.oneSkeleton.Adj x y ↔
      (L.oneSkeleton.Adj x y ∧ ¬ ((x = v ∧ y = y₁) ∨ (x = y₁ ∧ y = v))) ∨
      (x = v' ∧ (y = v ∨ y = y₁)) ∨ (y = v' ∧ (x = v ∨ x = y₁))) : L'.IsLinkCycle := by
  classical
  obtain ⟨hfin, hpureL, _, hreachL, hdegL⟩ := PreAbstractSimplicialComplex.isLinkCycle_iff.mp hL
  obtain ⟨hV, hreach, hdv', hdv, hdx⟩ :=
    splitVertex_core hfin hpureL hvL hv' hyne hnb_v hreachL hpure' hadj
  refine PreAbstractSimplicialComplex.isLinkCycle_iff.mpr
    ⟨by rw [PreAbstractSimplicialComplex.isFinite_def, hV]; exact hfin.insert v', hpure',
     PreAbstractSimplicialComplex.vertices_nonempty_iff.mp ⟨v', hV ▸ Set.mem_insert v' _⟩,
     hreach, fun x hx ↦ (hV ▸ hx).elim (· ▸ hdv') fun hxL ↦
       if hxv : x = v then hxv ▸ hdv else by rw [hdx x hxL hxv]; exact hdegL x hxL⟩

/-- Subdividing an incident edge `{v, y₁}` of a degree-`2` vertex `v` in a link path `L` by
inserting a fresh vertex `v'` preserves `IsLinkPath`. -/
theorem isLinkPath_splitVertex {L L' : PreAbstractSimplicialComplex ι} {v v' y₁ y₂ : ι}
    (hL : L.IsLinkPath) (hvL : v ∈ L.vertices) (hv' : v' ∉ L.vertices) (hyne : y₁ ≠ y₂)
    (hnb_v : {w | L.oneSkeleton.Adj v w} = {y₁, y₂}) (hpure' : L'.IsPure 1)
    (hadj : ∀ x y, L'.oneSkeleton.Adj x y ↔
      (L.oneSkeleton.Adj x y ∧ ¬ ((x = v ∧ y = y₁) ∨ (x = y₁ ∧ y = v))) ∨
      (x = v' ∧ (y = v ∨ y = y₁)) ∨ (y = v' ∧ (x = v ∨ x = y₁))) : L'.IsLinkPath := by
  classical
  obtain ⟨hfin, hpureL, _, hreachL, hdegL, hendL⟩ :=
    PreAbstractSimplicialComplex.isLinkPath_iff.mp hL
  obtain ⟨hV, hreach, hdv', hdv, hdx⟩ :=
    splitVertex_core hfin hpureL hvL hv' hyne hnb_v hreachL hpure' hadj
  have hdvL : ({w | L.oneSkeleton.Adj v w}).ncard = 2 := by rw [hnb_v, Set.ncard_pair hyne]
  refine PreAbstractSimplicialComplex.isLinkPath_iff.mpr
    ⟨by rw [PreAbstractSimplicialComplex.isFinite_def, hV]; exact hfin.insert v', hpure',
     PreAbstractSimplicialComplex.vertices_nonempty_iff.mp ⟨v', hV ▸ Set.mem_insert v' _⟩,
     hreach, fun x hx ↦ (hV ▸ hx).elim (fun h ↦ Or.inr (h ▸ hdv')) fun hxL ↦
       if hxv : x = v then Or.inr (hxv ▸ hdv) else by rw [hdx x hxL hxv]; exact hdegL x hxL, ?_⟩
  rw [show {x ∈ L'.vertices | ({w | L'.oneSkeleton.Adj x w}).ncard = 1} =
        {x ∈ L.vertices | ({w | L.oneSkeleton.Adj x w}).ncard = 1} from Set.ext fun x ↦ by
      simp only [Set.mem_ofPred_eq, hV, Set.mem_insert_iff]
      exact ⟨fun ⟨hx, hd⟩ ↦ hx.elim (fun h ↦ by rw [h, hdv'] at hd; omega) fun hxL ↦
          if hxv : x = v then by rw [hxv, hdv] at hd; omega
          else ⟨hxL, by rwa [← hdx x hxL hxv]⟩,
        fun ⟨hxL, hd⟩ ↦ if hxv : x = v then by rw [hxv, hdvL] at hd; omega
          else ⟨Or.inr hxL, by rwa [hdx x hxL hxv]⟩⟩]
  exact hendL

/-- Subdividing any edge `{a, b}` of a link cycle `L` by inserting a fresh vertex `z` preserves
`IsLinkCycle`. -/
theorem isLinkCycle_subdivideEdge {L L' : PreAbstractSimplicialComplex ι} {a b z : ι}
    (hL : L.IsLinkCycle) (hab : L.oneSkeleton.Adj a b) (hz : z ∉ L.vertices)
    (hpure' : L'.IsPure 1)
    (hadj : ∀ x y, L'.oneSkeleton.Adj x y ↔
      (L.oneSkeleton.Adj x y ∧ ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))) ∨
      (x = z ∧ (y = a ∨ y = b)) ∨ (y = z ∧ (x = a ∨ x = b))) : L'.IsLinkCycle := by
  have haL : a ∈ L.vertices := PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hab.symm
  obtain ⟨c, d, hcd, hnb⟩ := Set.ncard_eq_two.mp
    ((PreAbstractSimplicialComplex.isLinkCycle_iff.mp hL).2.2.2.2 a haL)
  rcases (hnb ▸ hab : b ∈ ({c, d} : Set ι)) with rfl | hbd
  · exact isLinkCycle_splitVertex hL haL hz hcd hnb hpure' hadj
  · cases Set.mem_singleton_iff.mp hbd
    exact isLinkCycle_splitVertex hL haL hz hcd.symm (hnb.trans (Set.pair_comm _ _)) hpure' hadj

end LinkSurgery

/-! ### 2. Corners, link decompositions, and splitting constructions -/

section CornerDefs

variable {ι κ : Type*} {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}

/-- A corner `⟨u, v, w⟩` at vertex `v` in `K` consists of two distinct neighbors `u ≠ w` of `v`
in `K.oneSkeleton`. -/
def IsCorner (K : AbstractSimplicialComplex ι) (u v w : ι) : Prop :=
  u ≠ w ∧ K.oneSkeleton.Adj v u ∧ K.oneSkeleton.Adj v w

theorem isCorner_def (K : AbstractSimplicialComplex ι) (u v w : ι) :
    K.IsCorner u v w ↔ u ≠ w ∧ K.oneSkeleton.Adj v u ∧ K.oneSkeleton.Adj v w := by rfl

@[simp, grind =]
theorem isCorner_iff {u v w : ι} :
    K.IsCorner u v w ↔ u ≠ w ∧ K.oneSkeleton.Adj v u ∧ K.oneSkeleton.Adj v w := by rfl

theorem isCorner_comm {u v w : ι} : K.IsCorner u v w ↔ K.IsCorner w v u := by
  rw [isCorner_iff, isCorner_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3, h2⟩⟩

theorem isCorner_iff_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex)
    (u v w : ι) : L.IsCorner (e u) (e v) (e w) ↔ K.IsCorner u v w := by
  rw [isCorner_iff, isCorner_iff, (EquivLike.injective e).ne_iff,
    oneSkeleton_adj_iff_of_simplicialEquiv e, oneSkeleton_adj_iff_of_simplicialEquiv e]

/-- A truncated corner `⟨u, v]` at a boundary vertex `v` of `K` consists of an incident edge
`{u, v}` in `K.oneSkeleton` with `v` a boundary vertex. -/
def IsTruncatedCorner (K : AbstractSimplicialComplex ι) (u v : ι) : Prop :=
  K.oneSkeleton.Adj u v ∧ K.IsBoundaryVertex v

theorem isTruncatedCorner_def (K : AbstractSimplicialComplex ι) (u v : ι) :
    K.IsTruncatedCorner u v ↔ K.oneSkeleton.Adj u v ∧ K.IsBoundaryVertex v := by rfl

@[simp, grind =]
theorem isTruncatedCorner_iff {u v : ι} :
    K.IsTruncatedCorner u v ↔ K.oneSkeleton.Adj u v ∧ K.IsBoundaryVertex v := by rfl

theorem isTruncatedCorner_iff_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex)
    (u v : ι) : L.IsTruncatedCorner (e u) (e v) ↔ K.IsTruncatedCorner u v := by
  rw [isTruncatedCorner_iff, isTruncatedCorner_iff, oneSkeleton_adj_iff_of_simplicialEquiv e,
    isBoundaryVertex_iff_of_simplicialEquiv e]

/-- `E₁` is a link arc between distinct vertices `u` and `w` of a link cycle `L` when `L` is a
link cycle decomposed into two link-path subcomplexes `L₁, L₂` whose degree-`1` endpoints are
both `{u, w}`, whose vertex sets meet only at `{u, w}`, whose $1$-simplices partition those of
`L`, and with `E₁` equal to the $1$-simplices of `L₁`. -/
def IsLinkArc (L : PreAbstractSimplicialComplex ι) (u w : ι) (E₁ : Set (Finset ι)) : Prop :=
  L.IsLinkCycle ∧ u ≠ w ∧ ∃ L₁ L₂ : PreAbstractSimplicialComplex ι, L₁.IsLinkPath ∧ L₂.IsLinkPath ∧
    {x ∈ L₁.vertices | ({y : ι | L₁.oneSkeleton.Adj x y}).ncard = 1} = {u, w} ∧
    {x ∈ L₂.vertices | ({y : ι | L₂.oneSkeleton.Adj x y}).ncard = 1} = {u, w} ∧
    L₁.vertices ∩ L₂.vertices = {u, w} ∧ E₁ = {e ∈ L₁.faces | e.card = 2} ∧
    {e ∈ L.faces | e.card = 2} = {e ∈ L₁.faces | e.card = 2} ∪ {e ∈ L₂.faces | e.card = 2} ∧
    Disjoint {e ∈ L₁.faces | e.card = 2} {e ∈ L₂.faces | e.card = 2}

theorem isLinkArc_def (L : PreAbstractSimplicialComplex ι) (u w : ι) (E₁ : Set (Finset ι)) :
    IsLinkArc L u w E₁ ↔ L.IsLinkCycle ∧ u ≠ w ∧
      ∃ L₁ L₂ : PreAbstractSimplicialComplex ι, L₁.IsLinkPath ∧ L₂.IsLinkPath ∧
        {x ∈ L₁.vertices | ({y : ι | L₁.oneSkeleton.Adj x y}).ncard = 1} = {u, w} ∧
        {x ∈ L₂.vertices | ({y : ι | L₂.oneSkeleton.Adj x y}).ncard = 1} = {u, w} ∧
        L₁.vertices ∩ L₂.vertices = {u, w} ∧ E₁ = {e ∈ L₁.faces | e.card = 2} ∧
        {e ∈ L.faces | e.card = 2} = {e ∈ L₁.faces | e.card = 2} ∪ {e ∈ L₂.faces | e.card = 2} ∧
        Disjoint {e ∈ L₁.faces | e.card = 2} {e ∈ L₂.faces | e.card = 2} := by rfl

@[simp, grind =]
theorem isLinkArc_iff {L : PreAbstractSimplicialComplex ι} {u w : ι} {E₁ : Set (Finset ι)} :
    IsLinkArc L u w E₁ ↔ L.IsLinkCycle ∧ u ≠ w ∧
      ∃ L₁ L₂ : PreAbstractSimplicialComplex ι, L₁.IsLinkPath ∧ L₂.IsLinkPath ∧
        {x ∈ L₁.vertices | ({y : ι | L₁.oneSkeleton.Adj x y}).ncard = 1} = {u, w} ∧
        {x ∈ L₂.vertices | ({y : ι | L₂.oneSkeleton.Adj x y}).ncard = 1} = {u, w} ∧
        L₁.vertices ∩ L₂.vertices = {u, w} ∧ E₁ = {e ∈ L₁.faces | e.card = 2} ∧
        {e ∈ L.faces | e.card = 2} = {e ∈ L₁.faces | e.card = 2} ∪ {e ∈ L₂.faces | e.card = 2} ∧
        Disjoint {e ∈ L₁.faces | e.card = 2} {e ∈ L₂.faces | e.card = 2} := by rfl

/-- Any link arc between `u` and `w` in `K.vertexLink v` certifies that `⟨u, v, w⟩` is a corner. -/
theorem IsLinkArc.isCorner {u v w : ι} {E₁ : Set (Finset ι)}
    (h : IsLinkArc (K.vertexLink v) u w E₁) : K.IsCorner u v w := by
  obtain ⟨_, huw, L₁, L₂, hP₁, _, hend₁, _, _, _, hunion, _⟩ := isLinkArc_iff.mp h
  have hpure₁ := (PreAbstractSimplicialComplex.isLinkPath_iff.mp hP₁).2.1
  have hsub : L₁.vertices ⊆ (K.vertexLink v).vertices := fun x hx ↦ by
    obtain ⟨e, he, hxe, hc⟩ :=
      hpure₁.exists_coface (PreAbstractSimplicialComplex.mem_vertices.mp hx)
    have heL : e ∈ {e ∈ (K.vertexLink v).faces | e.card = 2} :=
      hunion.symm ▸ Set.mem_union_left _ ⟨he, hc⟩
    exact PreAbstractSimplicialComplex.mem_vertices_of_mem heL.1 (hxe (Finset.mem_singleton_self x))
  exact isCorner_iff.mpr ⟨huw,
    mem_vertices_vertexLink_iff.mp (hsub (hend₁.symm ▸ Set.mem_insert u {w}).1),
    mem_vertices_vertexLink_iff.mp
      (hsub (hend₁.symm ▸ Set.mem_insert_of_mem u (Set.mem_singleton w)).1)⟩

/-- `E₁` is a truncated link split of a link path `L` at a vertex `u ∈ L.vertices` if either `u`
is a degree-`1` endpoint of `L` and `E₁` is empty or all $1$-simplices of `L`, or `L` decomposes
into two link-path subcomplexes `L₁, L₂` sharing only the degree-`1` endpoint `u` whose
$1$-simplices partition those of `L` with `E₁` equal to the $1$-simplices of `L₁`. -/
def IsTruncatedLinkSplit (L : PreAbstractSimplicialComplex ι) (u : ι) (E₁ : Set (Finset ι)) :
    Prop :=
  L.IsLinkPath ∧ u ∈ L.vertices ∧
    ((({y : ι | L.oneSkeleton.Adj u y}).ncard = 1 ∧ (E₁ = ∅ ∨ E₁ = {e ∈ L.faces | e.card = 2})) ∨
      ∃ L₁ L₂ : PreAbstractSimplicialComplex ι, L₁.IsLinkPath ∧ L₂.IsLinkPath ∧
        u ∈ L₁.vertices ∧ ({y : ι | L₁.oneSkeleton.Adj u y}).ncard = 1 ∧
        u ∈ L₂.vertices ∧ ({y : ι | L₂.oneSkeleton.Adj u y}).ncard = 1 ∧
        L₁.vertices ∩ L₂.vertices = {u} ∧ E₁ = {e ∈ L₁.faces | e.card = 2} ∧
        {e ∈ L.faces | e.card = 2} = {e ∈ L₁.faces | e.card = 2} ∪ {e ∈ L₂.faces | e.card = 2} ∧
        Disjoint {e ∈ L₁.faces | e.card = 2} {e ∈ L₂.faces | e.card = 2})

theorem isTruncatedLinkSplit_def (L : PreAbstractSimplicialComplex ι) (u : ι)
    (E₁ : Set (Finset ι)) :
    IsTruncatedLinkSplit L u E₁ ↔ L.IsLinkPath ∧ u ∈ L.vertices ∧
      ((({y : ι | L.oneSkeleton.Adj u y}).ncard = 1 ∧
          (E₁ = ∅ ∨ E₁ = {e ∈ L.faces | e.card = 2})) ∨
        ∃ L₁ L₂ : PreAbstractSimplicialComplex ι, L₁.IsLinkPath ∧ L₂.IsLinkPath ∧
          u ∈ L₁.vertices ∧ ({y : ι | L₁.oneSkeleton.Adj u y}).ncard = 1 ∧
          u ∈ L₂.vertices ∧ ({y : ι | L₂.oneSkeleton.Adj u y}).ncard = 1 ∧
          L₁.vertices ∩ L₂.vertices = {u} ∧ E₁ = {e ∈ L₁.faces | e.card = 2} ∧
          {e ∈ L.faces | e.card = 2} = {e ∈ L₁.faces | e.card = 2} ∪ {e ∈ L₂.faces | e.card = 2} ∧
          Disjoint {e ∈ L₁.faces | e.card = 2} {e ∈ L₂.faces | e.card = 2}) := by rfl

@[simp, grind =]
theorem isTruncatedLinkSplit_iff {L : PreAbstractSimplicialComplex ι} {u : ι}
    {E₁ : Set (Finset ι)} :
    IsTruncatedLinkSplit L u E₁ ↔ L.IsLinkPath ∧ u ∈ L.vertices ∧
      ((({y : ι | L.oneSkeleton.Adj u y}).ncard = 1 ∧
          (E₁ = ∅ ∨ E₁ = {e ∈ L.faces | e.card = 2})) ∨
        ∃ L₁ L₂ : PreAbstractSimplicialComplex ι, L₁.IsLinkPath ∧ L₂.IsLinkPath ∧
          u ∈ L₁.vertices ∧ ({y : ι | L₁.oneSkeleton.Adj u y}).ncard = 1 ∧
          u ∈ L₂.vertices ∧ ({y : ι | L₂.oneSkeleton.Adj u y}).ncard = 1 ∧
          L₁.vertices ∩ L₂.vertices = {u} ∧ E₁ = {e ∈ L₁.faces | e.card = 2} ∧
          {e ∈ L.faces | e.card = 2} = {e ∈ L₁.faces | e.card = 2} ∪ {e ∈ L₂.faces | e.card = 2} ∧
          Disjoint {e ∈ L₁.faces | e.card = 2} {e ∈ L₂.faces | e.card = 2}) := by rfl

/-- Any truncated link split of `K.vertexLink v` at `u` certifies that `⟨u, v]` is a truncated
corner of `K`. -/
theorem IsTruncatedLinkSplit.isTruncatedCorner {u v : ι} {E₁ : Set (Finset ι)}
    (h : IsTruncatedLinkSplit (K.vertexLink v) u E₁) : K.IsTruncatedCorner u v :=
  isTruncatedCorner_iff.mpr
    ⟨(mem_vertices_vertexLink_iff.mp h.2.1).symm, isBoundaryVertex_iff.mpr h.1⟩

/-- The abstract simplicial complex on `Option ι` obtained from `K` by splitting a corner
`⟨u, v, w⟩` along a link edge set `E₁`: vertex `v` splits into `none` and `some v`, the two new
triangles `{none, some v, some u}` and `{none, some v, some w}` are inserted, link edges in `E₁`
attach to `none`, and remaining link edges at `v` remain attached to `some v`. -/
def cornerSplit (K : AbstractSimplicialComplex ι) (u v w : ι) (E₁ : Set (Finset ι)) :
    AbstractSimplicialComplex (Option ι) where
  faces := {σ : Finset (Option ι) | σ.Nonempty ∧
    (σ.card = 1 ∨
      (σ : Set (Option ι)) ⊆ {none, some v, some u} ∨
      (σ : Set (Option ι)) ⊆ {none, some v, some w} ∨
      (∃ τ ∈ K.faces, τ.card = 3 ∧ v ∉ τ ∧ (σ : Set (Option ι)) ⊆ Option.some '' (τ : Set ι)) ∨
      (∃ e ∈ E₁, e ∈ K.vertexLink v ∧ e.card = 2 ∧
        (σ : Set (Option ι)) ⊆ insert none (Option.some '' (e : Set ι))) ∨
      (∃ e ∉ E₁, e ∈ K.vertexLink v ∧ e.card = 2 ∧
        (σ : Set (Option ι)) ⊆ insert (some v) (Option.some '' (e : Set ι))))}
  isRelLowerSet_faces := by
    rintro σ ⟨hσ, h⟩; refine ⟨hσ, fun {ρ} hρσ hρ ↦ ⟨hρ, ?_⟩⟩
    have hc : (ρ : Set (Option ι)) ⊆ (σ : Set (Option ι)) := Finset.coe_subset.mpr hρσ
    rcases h with h1 | h2 | h3 | ⟨τ, a, b, c, s⟩ | ⟨e, a, b, c, s⟩ | ⟨e, a, b, c, s⟩
    · exact Or.inl (by have := Finset.card_le_card hρσ; have := Finset.card_pos.mpr hρ; omega)
    · exact Or.inr (Or.inl (hc.trans h2))
    · exact Or.inr (Or.inr (Or.inl (hc.trans h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨τ, a, b, c, hc.trans s⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, a, b, c, hc.trans s⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, a, b, c, hc.trans s⟩))))
  singleton_mem x := ⟨Finset.singleton_nonempty x, Or.inl (Finset.card_singleton x)⟩

theorem cornerSplit_def (K : AbstractSimplicialComplex ι) (u v w : ι) (E₁ : Set (Finset ι)) :
    (K.cornerSplit u v w E₁).faces = {σ : Finset (Option ι) | σ.Nonempty ∧
      (σ.card = 1 ∨
        (σ : Set (Option ι)) ⊆ {none, some v, some u} ∨
        (σ : Set (Option ι)) ⊆ {none, some v, some w} ∨
        (∃ τ ∈ K.faces, τ.card = 3 ∧ v ∉ τ ∧ (σ : Set (Option ι)) ⊆ Option.some '' (τ : Set ι)) ∨
        (∃ e ∈ E₁, e ∈ K.vertexLink v ∧ e.card = 2 ∧
          (σ : Set (Option ι)) ⊆ insert none (Option.some '' (e : Set ι))) ∨
        (∃ e ∉ E₁, e ∈ K.vertexLink v ∧ e.card = 2 ∧
          (σ : Set (Option ι)) ⊆ insert (some v) (Option.some '' (e : Set ι))))} := by rfl

@[simp, grind =]
theorem mem_cornerSplit_iff {u v w : ι} {E₁ : Set (Finset ι)} {σ : Finset (Option ι)} :
    σ ∈ K.cornerSplit u v w E₁ ↔ σ.Nonempty ∧
      (σ.card = 1 ∨
        (σ : Set (Option ι)) ⊆ {none, some v, some u} ∨
        (σ : Set (Option ι)) ⊆ {none, some v, some w} ∨
        (∃ τ ∈ K.faces, τ.card = 3 ∧ v ∉ τ ∧ (σ : Set (Option ι)) ⊆ Option.some '' (τ : Set ι)) ∨
        (∃ e ∈ E₁, e ∈ K.vertexLink v ∧ e.card = 2 ∧
          (σ : Set (Option ι)) ⊆ insert none (Option.some '' (e : Set ι))) ∨
        (∃ e ∉ E₁, e ∈ K.vertexLink v ∧ e.card = 2 ∧
          (σ : Set (Option ι)) ⊆ insert (some v) (Option.some '' (e : Set ι)))) := by rfl

/-- The abstract simplicial complex on `Option ι` obtained from `K` by splitting a truncated
corner `⟨u, v]` along a link edge set `E₁`: vertex `v` splits into `none` and `some v`, the
single new triangle `{none, some v, some u}` is inserted with `{none, some v}` on the boundary,
link edges in `E₁` attach to `none`, and remaining link edges at `v` remain attached to `some v`. -/
def truncatedCornerSplit (K : AbstractSimplicialComplex ι) (u v : ι) (E₁ : Set (Finset ι)) :
    AbstractSimplicialComplex (Option ι) where
  faces := {σ : Finset (Option ι) | σ.Nonempty ∧
    (σ.card = 1 ∨
      (σ : Set (Option ι)) ⊆ {none, some v, some u} ∨
      (∃ τ ∈ K.faces, τ.card = 3 ∧ v ∉ τ ∧ (σ : Set (Option ι)) ⊆ Option.some '' (τ : Set ι)) ∨
      (∃ e ∈ E₁, e ∈ K.vertexLink v ∧ e.card = 2 ∧
        (σ : Set (Option ι)) ⊆ insert none (Option.some '' (e : Set ι))) ∨
      (∃ e ∉ E₁, e ∈ K.vertexLink v ∧ e.card = 2 ∧
        (σ : Set (Option ι)) ⊆ insert (some v) (Option.some '' (e : Set ι))))}
  isRelLowerSet_faces := by
    rintro σ ⟨hσ, h⟩; refine ⟨hσ, fun {ρ} hρσ hρ ↦ ⟨hρ, ?_⟩⟩
    have hc : (ρ : Set (Option ι)) ⊆ (σ : Set (Option ι)) := Finset.coe_subset.mpr hρσ
    rcases h with h1 | h2 | ⟨τ, a, b, c, s⟩ | ⟨e, a, b, c, s⟩ | ⟨e, a, b, c, s⟩
    · exact Or.inl (by have := Finset.card_le_card hρσ; have := Finset.card_pos.mpr hρ; omega)
    · exact Or.inr (Or.inl (hc.trans h2))
    · exact Or.inr (Or.inr (Or.inl ⟨τ, a, b, c, hc.trans s⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, a, b, c, hc.trans s⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e, a, b, c, hc.trans s⟩)))
  singleton_mem x := ⟨Finset.singleton_nonempty x, Or.inl (Finset.card_singleton x)⟩

theorem truncatedCornerSplit_def (K : AbstractSimplicialComplex ι) (u v : ι)
    (E₁ : Set (Finset ι)) :
    (K.truncatedCornerSplit u v E₁).faces = {σ : Finset (Option ι) | σ.Nonempty ∧
      (σ.card = 1 ∨
        (σ : Set (Option ι)) ⊆ {none, some v, some u} ∨
        (∃ τ ∈ K.faces, τ.card = 3 ∧ v ∉ τ ∧ (σ : Set (Option ι)) ⊆ Option.some '' (τ : Set ι)) ∨
        (∃ e ∈ E₁, e ∈ K.vertexLink v ∧ e.card = 2 ∧
          (σ : Set (Option ι)) ⊆ insert none (Option.some '' (e : Set ι))) ∨
        (∃ e ∉ E₁, e ∈ K.vertexLink v ∧ e.card = 2 ∧
          (σ : Set (Option ι)) ⊆ insert (some v) (Option.some '' (e : Set ι))))} := by rfl

@[simp, grind =]
theorem mem_truncatedCornerSplit_iff {u v : ι} {E₁ : Set (Finset ι)} {σ : Finset (Option ι)} :
    σ ∈ K.truncatedCornerSplit u v E₁ ↔ σ.Nonempty ∧
      (σ.card = 1 ∨
        (σ : Set (Option ι)) ⊆ {none, some v, some u} ∨
        (∃ τ ∈ K.faces, τ.card = 3 ∧ v ∉ τ ∧ (σ : Set (Option ι)) ⊆ Option.some '' (τ : Set ι)) ∨
        (∃ e ∈ E₁, e ∈ K.vertexLink v ∧ e.card = 2 ∧
          (σ : Set (Option ι)) ⊆ insert none (Option.some '' (e : Set ι))) ∨
        (∃ e ∉ E₁, e ∈ K.vertexLink v ∧ e.card = 2 ∧
          (σ : Set (Option ι)) ⊆ insert (some v) (Option.some '' (e : Set ι)))) := by rfl

end CornerDefs

/-! ### 3. Unified core for vertex-splitting complexes -/

section SplitCore

variable {ι : Type*} {K : AbstractSimplicialComplex ι}

/-- Unified vertex-splitting complex on `Option ι` splitting `v` into `none` and `some v`,
inserting triangles `{none, some v, some t}` for `t ∈ S`, attaching link edges in `E₁` to `none`,
and keeping remaining link edges at `v` attached to `some v`. -/
def splitComplex (K : AbstractSimplicialComplex ι) (v : ι) (E₁ : Set (Finset ι))
    (S : Set ι) : AbstractSimplicialComplex (Option ι) where
  faces := {σ : Finset (Option ι) | σ.Nonempty ∧
    (σ.card = 1 ∨
      (∃ t ∈ S, (σ : Set (Option ι)) ⊆ {none, some v, some t}) ∨
      (∃ τ ∈ K.faces, τ.card = 3 ∧ v ∉ τ ∧ (σ : Set (Option ι)) ⊆ Option.some '' (τ : Set ι)) ∨
      (∃ e ∈ E₁, e ∈ K.vertexLink v ∧ e.card = 2 ∧
        (σ : Set (Option ι)) ⊆ insert none (Option.some '' (e : Set ι))) ∨
      (∃ e ∉ E₁, e ∈ K.vertexLink v ∧ e.card = 2 ∧
        (σ : Set (Option ι)) ⊆ insert (some v) (Option.some '' (e : Set ι))))}
  isRelLowerSet_faces := by
    rintro σ ⟨hσ, h⟩; refine ⟨hσ, fun {ρ} hρσ hρ ↦ ⟨hρ, ?_⟩⟩
    have hc : (ρ : Set (Option ι)) ⊆ (σ : Set (Option ι)) := Finset.coe_subset.mpr hρσ
    rcases h with h1 | ⟨t, ht, s⟩ | ⟨τ, a, b, c, s⟩ | ⟨e, a, b, c, s⟩ | ⟨e, a, b, c, s⟩
    · exact Or.inl (by have := Finset.card_le_card hρσ; have := Finset.card_pos.mpr hρ; omega)
    · exact Or.inr (Or.inl ⟨t, ht, hc.trans s⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨τ, a, b, c, hc.trans s⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, a, b, c, hc.trans s⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e, a, b, c, hc.trans s⟩)))
  singleton_mem x := ⟨Finset.singleton_nonempty x, Or.inl (Finset.card_singleton x)⟩

theorem splitComplex_def (K : AbstractSimplicialComplex ι) (v : ι) (E₁ : Set (Finset ι))
    (S : Set ι) :
    (splitComplex K v E₁ S).faces = {σ : Finset (Option ι) | σ.Nonempty ∧
      (σ.card = 1 ∨
        (∃ t ∈ S, (σ : Set (Option ι)) ⊆ {none, some v, some t}) ∨
        (∃ τ ∈ K.faces, τ.card = 3 ∧ v ∉ τ ∧ (σ : Set (Option ι)) ⊆ Option.some '' (τ : Set ι)) ∨
        (∃ e ∈ E₁, e ∈ K.vertexLink v ∧ e.card = 2 ∧
          (σ : Set (Option ι)) ⊆ insert none (Option.some '' (e : Set ι))) ∨
        (∃ e ∉ E₁, e ∈ K.vertexLink v ∧ e.card = 2 ∧
          (σ : Set (Option ι)) ⊆ insert (some v) (Option.some '' (e : Set ι))))} := by rfl

@[simp, grind =]
theorem mem_splitComplex_iff {v : ι} {E₁ : Set (Finset ι)} {S : Set ι}
    {σ : Finset (Option ι)} :
    σ ∈ splitComplex K v E₁ S ↔ σ.Nonempty ∧
      (σ.card = 1 ∨
        (∃ t ∈ S, (σ : Set (Option ι)) ⊆ {none, some v, some t}) ∨
        (∃ τ ∈ K.faces, τ.card = 3 ∧ v ∉ τ ∧ (σ : Set (Option ι)) ⊆ Option.some '' (τ : Set ι)) ∨
        (∃ e ∈ E₁, e ∈ K.vertexLink v ∧ e.card = 2 ∧
          (σ : Set (Option ι)) ⊆ insert none (Option.some '' (e : Set ι))) ∨
        (∃ e ∉ E₁, e ∈ K.vertexLink v ∧ e.card = 2 ∧
          (σ : Set (Option ι)) ⊆ insert (some v) (Option.some '' (e : Set ι)))) := by rfl

/-- `cornerSplit` is the `S = {u, w}` specialization of `splitComplex`. -/
theorem cornerSplit_eq_splitComplex (K : AbstractSimplicialComplex ι) (u v w : ι)
    (E₁ : Set (Finset ι)) : K.cornerSplit u v w E₁ = splitComplex K v E₁ {u, w} :=
  SetLike.ext fun _ ↦ by simp [cornerSplit, splitComplex, or_assoc]

/-- `truncatedCornerSplit` is the `S = {u}` specialization of `splitComplex`. -/
theorem truncatedCornerSplit_eq_splitComplex (K : AbstractSimplicialComplex ι) (u v : ι)
    (E₁ : Set (Finset ι)) : K.truncatedCornerSplit u v E₁ = splitComplex K v E₁ {u} :=
  SetLike.ext fun _ ↦ by simp [truncatedCornerSplit, splitComplex]

private lemma subset_insert_none_some_eq [DecidableEq ι] {x y : ι} {e : Finset ι}
    (hxy : x ≠ y) (hc : e.card = 2)
    (hsub : ∀ a ∈ ({x, y} : Finset ι), some a ∈ insert none (Option.some '' (e : Set ι))) :
    e = {x, y} := by
  have hse : ({x, y} : Finset ι) ⊆ e := fun a ha ↦ by
    rcases hsub a ha with h1 | ⟨b, hb, hba⟩
    · simp at h1
    · exact Option.some_injective _ hba ▸ hb
  exact (Finset.eq_of_subset_of_card_le hse (by rw [hc, Finset.card_pair hxy])).symm

private lemma subset_insert_v_some_eq [DecidableEq ι] {v x y : ι} {e : Finset ι}
    (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) (hc : e.card = 2)
    (hsub : ∀ a ∈ ({x, y} : Finset ι), some a ∈ insert (some v) (Option.some '' (e : Set ι))) :
    e = {x, y} := by
  have hse : ({x, y} : Finset ι) ⊆ e := fun a ha ↦ by
    rcases hsub a ha with h1 | ⟨b, hb, hba⟩
    · rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact (hvx (Option.some_injective _ h1).symm).elim
      · exact (hvy (Option.some_injective _ (Finset.mem_singleton.mp ha' ▸ h1)).symm).elim
    · exact Option.some_injective _ hba ▸ hb
  exact (Finset.eq_of_subset_of_card_le hse (by rw [hc, Finset.card_pair hxy])).symm

/-- Membership of a new triangle `{none, some v, some t}` in `splitComplex`. -/
theorem mem_splitComplex_none_v_t [DecidableEq ι] {v t : ι} {E₁ : Set (Finset ι)} {S : Set ι}
    (htv : t ≠ v) :
    ({none, some v, some t} : Finset (Option ι)) ∈ splitComplex K v E₁ S ↔ t ∈ S := by
  have hc3 : ({none, some v, some t} : Finset (Option ι)).card = 3 :=
    card_triple (by simp) (by simp) (by simp [htv.symm])
  refine ⟨fun h ↦ ?_, fun ht ↦ mem_splitComplex_iff.mpr
    ⟨Finset.insert_nonempty _ _, Or.inr (Or.inl ⟨t, ht, by simp⟩)⟩⟩
  rcases (mem_splitComplex_iff.mp h).2 with hc1 | ⟨t', ht', hsub⟩ | ⟨_, _, _, _, hsub⟩ |
    ⟨e, _, helk, _, hsub⟩ | ⟨_, _, _, _, hsub⟩
  · omega
  · have hm : some t ∈ ({none, some v, some t'} : Set (Option ι)) := hsub (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Option.some.injEq, reduceCtorEq,
      false_or] at hm
    exact hm.elim (fun h1 ↦ (htv h1).elim) (· ▸ ht')
  · obtain ⟨_, _, h1⟩ := hsub (by simp : (none : Option ι) ∈ _); simp at h1
  · rcases hsub (by simp : (some v : Option ι) ∈ _) with h1 | ⟨x, hx, hxv⟩
    · simp at h1
    · exact ((mem_vertexLink_iff.mp helk).2.1 (Option.some_injective _ hxv ▸ hx)).elim
  · rcases hsub (by simp : (none : Option ι) ∈ _) with h1 | ⟨_, _, h1⟩ <;> simp at h1

/-- Membership of a triangle `{none, some x, some y}` in `splitComplex`. -/
theorem mem_splitComplex_none_xy [DecidableEq ι] {v x y : ι} {E₁ : Set (Finset ι)}
    {S : Set ι} (hxy : x ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) :
    ({none, some x, some y} : Finset (Option ι)) ∈ splitComplex K v E₁ S ↔
      ({x, y} : Finset ι) ∈ E₁ ∧ ({v, x, y} : Finset ι) ∈ K := by
  have hc3 : ({none, some x, some y} : Finset (Option ι)).card = 3 :=
    card_triple (by simp) (by simp) (by simp [hxy])
  refine ⟨fun h ↦ ?_, fun ⟨he1, hmem⟩ ↦ mem_splitComplex_iff.mpr ⟨Finset.insert_nonempty _ _,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨{x, y}, he1, mem_vertexLink_iff.mpr
      ⟨Finset.insert_nonempty _ _, by simp [hvx, hvy], hmem⟩, Finset.card_pair hxy, fun a ha ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha; rcases ha with rfl | rfl | rfl <;> simp⟩)))⟩⟩
  rcases (mem_splitComplex_iff.mp h).2 with hc1 | ⟨t, _, hsub⟩ | ⟨_, _, _, _, hsub⟩ |
    ⟨e, he1, helk, hc, hsub⟩ | ⟨_, _, _, _, hsub⟩
  · omega
  · have hx : some x ∈ ({none, some v, some t} : Set (Option ι)) := hsub (by simp)
    have hy : some y ∈ ({none, some v, some t} : Set (Option ι)) := hsub (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Option.some.injEq, reduceCtorEq,
      false_or] at hx hy
    exact (hxy ((hx.resolve_left hvx.symm).trans (hy.resolve_left hvy.symm).symm)).elim
  · obtain ⟨_, _, h1⟩ := hsub (by simp : (none : Option ι) ∈ _); simp at h1
  · have heq := subset_insert_none_some_eq hxy hc fun a ha ↦ hsub (by
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · simp
      · rw [Finset.mem_singleton.mp ha']; simp)
    exact ⟨heq ▸ he1, (mem_vertexLink_iff.mp (heq ▸ helk)).2.2⟩
  · rcases hsub (by simp : (none : Option ι) ∈ _) with h1 | ⟨_, _, h1⟩ <;> simp at h1

/-- Membership of a triangle `{some v, some x, some y}` in `splitComplex`. -/
theorem mem_splitComplex_v_xy [DecidableEq ι] {v x y : ι} {E₁ : Set (Finset ι)} {S : Set ι}
    (hxy : x ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) :
    ({some v, some x, some y} : Finset (Option ι)) ∈ splitComplex K v E₁ S ↔
      ({x, y} : Finset ι) ∉ E₁ ∧ ({v, x, y} : Finset ι) ∈ K := by
  have hc3 : ({some v, some x, some y} : Finset (Option ι)).card = 3 :=
    card_triple (by simp [hvx]) (by simp [hvy]) (by simp [hxy])
  refine ⟨fun h ↦ ?_, fun ⟨he1, hmem⟩ ↦ mem_splitComplex_iff.mpr ⟨Finset.insert_nonempty _ _,
    Or.inr (Or.inr (Or.inr (Or.inr ⟨{x, y}, he1, mem_vertexLink_iff.mpr
      ⟨Finset.insert_nonempty _ _, by simp [hvx, hvy], hmem⟩, Finset.card_pair hxy, fun a ha ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha; rcases ha with rfl | rfl | rfl <;> simp⟩)))⟩⟩
  rcases (mem_splitComplex_iff.mp h).2 with hc1 | ⟨t, _, hsub⟩ | ⟨_, _, _, hvτ, hsub⟩ |
    ⟨e, _, _, hc, hsub⟩ | ⟨e, he1, helk, hc, hsub⟩
  · omega
  · have hx : some x ∈ ({none, some v, some t} : Set (Option ι)) := hsub (by simp)
    have hy : some y ∈ ({none, some v, some t} : Set (Option ι)) := hsub (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Option.some.injEq, reduceCtorEq,
      false_or] at hx hy
    exact (hxy ((hx.resolve_left hvx.symm).trans (hy.resolve_left hvy.symm).symm)).elim
  · obtain ⟨a, ha, hav⟩ := hsub (by simp : (some v : Option ι) ∈ _)
    exact (hvτ (Option.some_injective _ hav ▸ ha)).elim
  · have hse : ({v, x, y} : Finset ι) ⊆ e := fun a ha ↦ by
      have ha' : some a ∈ (({some v, some x, some y} : Finset (Option ι)) : Set (Option ι)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> simp
      rcases hsub ha' with h1 | ⟨b, hb, hba⟩
      · simp at h1
      · exact Option.some_injective _ hba ▸ hb
    have hle := Finset.card_le_card hse; rw [card_triple hvx hvy hxy, hc] at hle; omega
  · have heq := subset_insert_v_some_eq hvx hvy hxy hc fun a ha ↦ hsub (by
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · simp
      · rw [Finset.mem_singleton.mp ha']; simp)
    exact ⟨heq ▸ he1, (mem_vertexLink_iff.mp (heq ▸ helk)).2.2⟩

/-- Membership of a triangle `{some x, some y, some z}` avoiding `v` in `splitComplex`. -/
theorem mem_splitComplex_xyz [DecidableEq ι] {v x y z : ι} {E₁ : Set (Finset ι)} {S : Set ι}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z) :
    ({some x, some y, some z} : Finset (Option ι)) ∈ splitComplex K v E₁ S ↔
      ({x, y, z} : Finset ι) ∈ K := by
  have hc3 : ({some x, some y, some z} : Finset (Option ι)).card = 3 :=
    card_triple (by simp [hxy]) (by simp [hxz]) (by simp [hyz])
  refine ⟨fun h ↦ ?_, fun hmem ↦ mem_splitComplex_iff.mpr ⟨Finset.insert_nonempty _ _,
    Or.inr (Or.inr (Or.inl ⟨{x, y, z}, hmem, card_triple hxy hxz hyz, by simp [hvx, hvy, hvz],
      fun a ha ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha; rcases ha with rfl | rfl | rfl <;> simp⟩))⟩⟩
  have hmem3 : ∀ a ∈ ({x, y, z} : Finset ι),
      some a ∈ (({some x, some y, some z} : Finset (Option ι)) : Set (Option ι)) := fun a ha ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp
  rcases (mem_splitComplex_iff.mp h).2 with hc1 | ⟨t, _, hsub⟩ | ⟨τ, hτ, hc, _, hsub⟩ |
    ⟨e, _, _, hc, hsub⟩ | ⟨e, _, _, hc, hsub⟩
  · omega
  · have hx : some x ∈ ({none, some v, some t} : Set (Option ι)) := hsub (by simp)
    have hy : some y ∈ ({none, some v, some t} : Set (Option ι)) := hsub (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Option.some.injEq, reduceCtorEq,
      false_or] at hx hy
    exact (hxy ((hx.resolve_left hvx.symm).trans (hy.resolve_left hvy.symm).symm)).elim
  · have hse : ({x, y, z} : Finset ι) ⊆ τ := fun a ha ↦ by
      obtain ⟨b, hb, hba⟩ := hsub (hmem3 a ha); exact Option.some_injective _ hba ▸ hb
    exact (Finset.eq_of_subset_of_card_le hse (by rw [hc, card_triple hxy hxz hyz])).symm ▸ hτ
  · have hse : ({x, y, z} : Finset ι) ⊆ e := fun a ha ↦ by
      rcases hsub (hmem3 a ha) with h1 | ⟨b, hb, hba⟩
      · simp at h1
      · exact Option.some_injective _ hba ▸ hb
    have hle := Finset.card_le_card hse; rw [card_triple hxy hxz hyz, hc] at hle; omega
  · have hse : ({x, y, z} : Finset ι) ⊆ e := fun a ha ↦ by
      rcases hsub (hmem3 a ha) with h1 | ⟨b, hb, hba⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact (hvx (Option.some_injective _ h1).symm).elim
        · exact (hvy (Option.some_injective _ h1).symm).elim
        · exact (hvz (Option.some_injective _ h1).symm).elim
      · exact Option.some_injective _ hba ▸ hb
    have hle := Finset.card_le_card hse; rw [card_triple hxy hxz hyz, hc] at hle; omega

/-- Every vertex link of `splitComplex K v E₁ S` is pure $1$-dimensional whenever `v ∉ S`. -/
theorem splitComplex_vertexLink_isPure_one {v : ι} {E₁ : Set (Finset ι)} {S : Set ι}
    (hSv : ∀ t ∈ S, t ≠ v) (a : Option ι) :
    ((splitComplex K v E₁ S).vertexLink a).IsPure 1 := by
  classical
  refine PreAbstractSimplicialComplex.isPure_iff.mpr fun ρ hρ ↦ ?_
  obtain ⟨hρne, haρ, hmem⟩ := mem_vertexLink_iff.mp hρ
  have hge2 : 2 ≤ (insert a ρ).card := by
    rw [Finset.card_insert_of_notMem haρ]; have := Finset.card_pos.mpr hρne; omega
  have hgen : ∃ T : Finset (Option ι), T ∈ splitComplex K v E₁ S ∧ T.card = 3 ∧ insert a ρ ⊆ T := by
    rcases (mem_splitComplex_iff.mp hmem).2 with hc1 | ⟨t, ht, hsub⟩ | ⟨τ, hτ, hc, hvτ, hsub⟩ |
      ⟨e, he1, helk, hc, hsub⟩ | ⟨e, he1, helk, hc, hsub⟩
    · omega
    · refine ⟨{none, some v, some t}, mem_splitComplex_iff.mpr
        ⟨Finset.insert_nonempty _ _, Or.inr (Or.inl ⟨t, ht, by simp⟩)⟩,
        card_triple (by simp) (by simp) (by simp [(hSv t ht).symm]),
        fun x hx ↦ by simpa using hsub (Finset.mem_coe.mpr hx)⟩
    · refine ⟨τ.map ⟨some, Option.some_injective ι⟩, mem_splitComplex_iff.mpr
        ⟨Finset.map_nonempty.mpr (Finset.card_pos.mp (by omega)),
          Or.inr (Or.inr (Or.inl ⟨τ, hτ, hc, hvτ, by simp⟩))⟩,
        by rw [Finset.card_map, hc], fun x hx ↦ by
          obtain ⟨b, hb, rfl⟩ := hsub (Finset.mem_coe.mpr hx)
          exact Finset.mem_map.mpr ⟨b, hb, rfl⟩⟩
    · refine ⟨insert none (e.map ⟨some, Option.some_injective ι⟩), mem_splitComplex_iff.mpr
        ⟨Finset.insert_nonempty _ _, Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he1, helk, hc, by simp⟩)))⟩,
        by rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, hc], fun x hx ↦ by
          rcases hsub (Finset.mem_coe.mpr hx) with rfl | ⟨b, hb, rfl⟩
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨b, hb, rfl⟩)⟩
    · refine ⟨insert (some v) (e.map ⟨some, Option.some_injective ι⟩), mem_splitComplex_iff.mpr
        ⟨Finset.insert_nonempty _ _, Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he1, helk, hc, by simp⟩)))⟩,
        by rw [Finset.card_insert_of_notMem (by simp [(mem_vertexLink_iff.mp helk).2.1]),
          Finset.card_map, hc], fun x hx ↦ by
          rcases hsub (Finset.mem_coe.mpr hx) with rfl | ⟨b, hb, rfl⟩
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨b, hb, rfl⟩)⟩
  obtain ⟨T, hTK, hTc, hsub⟩ := hgen
  have haT : a ∈ T := hsub (Finset.mem_insert_self a ρ)
  refine ⟨T.erase a, mem_vertexLink_iff.mpr ⟨Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem haT, hTc]; omega), Finset.notMem_erase a T,
    by rwa [Finset.insert_erase haT]⟩, fun x hx ↦ Finset.mem_erase.mpr
    ⟨fun h ↦ haρ (h ▸ hx), hsub (Finset.mem_insert_of_mem hx)⟩,
    by rw [Finset.card_erase_of_mem haT, hTc]⟩

/-- The $1$-skeleton of `splitComplex K v E₁ S` is connected whenever `K` is a surface
triangulation and `S` is nonempty. -/
theorem splitComplex_connected {v : ι} {E₁ : Set (Finset ι)} {S : Set ι}
    (hK : K.IsSurfaceTriangulation) (hSne : S.Nonempty) :
    (splitComplex K v E₁ S).oneSkeleton.Connected := by
  classical
  obtain ⟨t, htS⟩ := hSne
  have hnv : (splitComplex K v E₁ S).oneSkeleton.Adj none (some v) :=
    oneSkeleton_adj.mpr ⟨by simp, mem_splitComplex_iff.mpr ⟨Finset.insert_nonempty _ _,
      Or.inr (Or.inl ⟨t, htS, by simp [Set.insert_subset_iff]⟩)⟩⟩
  have hstep : ∀ x y : ι, K.oneSkeleton.Adj x y →
      (splitComplex K v E₁ S).oneSkeleton.Reachable (some x) (some y) := fun x y hxy ↦ by
    obtain ⟨hxyne, hmem⟩ := oneSkeleton_adj.mp hxy
    obtain ⟨τ, hτ, hsub, hcard⟩ := hK.isPure_two.exists_coface hmem
    by_cases hvτ : v ∈ τ
    · have her : τ.erase v ∈ K.vertexLink v := mem_vertexLink_iff.mpr
        ⟨Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvτ, hcard]; omega),
         Finset.notMem_erase v τ, by rwa [Finset.insert_erase hvτ]⟩
      have herc : (τ.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvτ, hcard]
      have hxτ : x ∈ τ := hsub (Finset.mem_insert_self x {y})
      have hyτ : y ∈ τ := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      by_cases h1 : τ.erase v ∈ E₁
      · have hlink : ∀ a b : Option ι, a ≠ b →
            a ∈ insert none (Option.some '' (τ.erase v : Set ι)) →
            b ∈ insert none (Option.some '' (τ.erase v : Set ι)) →
            (splitComplex K v E₁ S).oneSkeleton.Adj a b := fun a b hab ha hb ↦
          oneSkeleton_adj.mpr ⟨hab, mem_splitComplex_iff.mpr ⟨Finset.insert_nonempty _ _,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨τ.erase v, h1, her, herc, fun z hz ↦ by
              simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                Set.mem_singleton_iff] at hz; exact hz.elim (· ▸ ha) (· ▸ hb)⟩)))⟩⟩
        by_cases hxv : x = v
        · subst hxv
          exact hnv.symm.reachable.trans (hlink none (some y) (by simp) (Set.mem_insert _ _)
            (Set.mem_insert_of_mem _ ⟨y, Finset.mem_erase.mpr ⟨hxyne.symm, hyτ⟩, rfl⟩)).reachable
        · by_cases hyv : y = v
          · subst hyv
            exact (hlink (some x) none (by simp)
              (Set.mem_insert_of_mem _ ⟨x, Finset.mem_erase.mpr ⟨hxyne, hxτ⟩, rfl⟩)
              (Set.mem_insert _ _)).reachable.trans hnv.reachable
          · exact (hlink (some x) (some y) (by simp [hxyne])
              (Set.mem_insert_of_mem _ ⟨x, Finset.mem_erase.mpr ⟨hxv, hxτ⟩, rfl⟩)
              (Set.mem_insert_of_mem _ ⟨y, Finset.mem_erase.mpr ⟨hyv, hyτ⟩, rfl⟩)).reachable
      · refine (oneSkeleton_adj.mpr ⟨by simp [hxyne], mem_splitComplex_iff.mpr
          ⟨Finset.insert_nonempty _ _, Or.inr (Or.inr (Or.inr (Or.inr ⟨τ.erase v, h1, her, herc,
            fun z hz ↦ by
              simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                Set.mem_singleton_iff] at hz
              rcases hz with rfl | rfl
              · exact if hxv : x = v then hxv ▸ Set.mem_insert _ _
                  else Set.mem_insert_of_mem _ ⟨x, Finset.mem_erase.mpr ⟨hxv, hxτ⟩, rfl⟩
              · exact if hyv : y = v then hyv ▸ Set.mem_insert _ _
                  else Set.mem_insert_of_mem _ ⟨y, Finset.mem_erase.mpr ⟨hyv, hyτ⟩, rfl⟩⟩)))⟩⟩)
          |>.reachable
    · refine (oneSkeleton_adj.mpr ⟨by simp [hxyne], mem_splitComplex_iff.mpr
        ⟨Finset.insert_nonempty _ _, Or.inr (Or.inr (Or.inl ⟨τ, hτ, hcard, hvτ, fun z hz ↦ by
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl
          · exact ⟨x, hsub (Finset.mem_insert_self _ _), rfl⟩
          · exact ⟨y, hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), rfl⟩⟩))⟩⟩)
        |>.reachable
  have hsome : ∀ x y : ι, (splitComplex K v E₁ S).oneSkeleton.Reachable (some x) (some y) :=
    fun x y ↦ by
      have hr := (SimpleGraph.reachable_iff_reflTransGen x y).mp
        (hK.oneSkeleton_connected.preconnected x y)
      exact hr.rec (SimpleGraph.Reachable.refl _) fun _ hab ih ↦ ih.trans (hstep _ _ hab)
  refine ⟨fun a b ↦ ?_⟩
  rcases a with _ | x <;> rcases b with _ | y
  · exact SimpleGraph.Reachable.refl none
  · exact hnv.reachable.trans (hsome v y)
  · exact (hsome x v).trans hnv.symm.reachable
  · exact hsome x y

/-- Exact $2$-simplex count of `splitComplex K v E₁ S` for finite `ι` and `v ∉ S`. -/
theorem splitComplex_faceCount_two {v : ι} {E₁ : Set (Finset ι)} {S : Set ι}
    (hfin : Finite ι) (hSv : ∀ t ∈ S, t ≠ v) :
    (splitComplex K v E₁ S).faceCount 2 = K.faceCount 2 + S.ncard := by
  classical
  let K' := splitComplex K v E₁ S
  let someEmb : ι ↪ Option ι := Function.Embedding.some
  let f : Finset ι → Finset (Option ι) := fun τ ↦
    if v ∈ τ ∧ τ.erase v ∈ E₁ then insert none ((τ.erase v).map someEmb) else τ.map someEmb
  let g : ι → Finset (Option ι) := fun t ↦ {none, some v, some t}
  let A : Set (Finset ι) := {τ | τ ∈ K.toPreAbstractSimplicialComplex ∧ τ.card = 3}
  let B : Set (Finset (Option ι)) := {σ | σ ∈ K'.toPreAbstractSimplicialComplex ∧ σ.card = 3}
  have hf_inj : Set.InjOn f A := fun τ₁ _ τ₂ _ heq ↦ by
    have hrec : ∀ τ : Finset ι, (f τ).image (Option.elim' v id) = τ := fun τ ↦ by
      ext x; simp only [f]; split_ifs with h
      · simp only [Finset.image_insert, Option.elim'_none, Finset.mem_insert, Finset.mem_image,
          Finset.mem_map, Finset.mem_erase, someEmb, Function.Embedding.some_apply]
        exact ⟨fun h1 ↦ h1.elim (· ▸ h.1) (fun ⟨_, ⟨a, ⟨_, ha⟩, rfl⟩, hax⟩ ↦ hax ▸ ha),
          fun hx ↦ if hxv : x = v then Or.inl hxv else Or.inr ⟨some x, ⟨x, ⟨hxv, hx⟩, rfl⟩, rfl⟩⟩
      · simp only [Finset.mem_image, Finset.mem_map, someEmb, Function.Embedding.some_apply]
        exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨some x, ⟨x, hx, rfl⟩, rfl⟩⟩
    rw [← hrec τ₁, ← hrec τ₂, heq]
  have hg_inj : Set.InjOn g S := fun t₁ ht₁ t₂ _ heq ↦ by
    have hm : some t₁ ∈ g t₂ := heq ▸ (by simp [g] : some t₁ ∈ g t₁)
    simp only [g, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, reduceCtorEq,
      false_or] at hm
    exact hm.resolve_left (hSv t₁ ht₁)
  have hB : B = f '' A ∪ g '' S := Set.ext fun σ ↦ by
    simp only [B, Set.mem_ofPred_eq, mem_toPreAbstractSimplicialComplex, Set.mem_union,
      Set.mem_image, A]
    constructor
    · rintro ⟨hσ, hc3⟩
      rcases (mem_splitComplex_iff.mp hσ).2 with hc1 | ⟨t, ht, hsub⟩ | ⟨τ, hτ, hc, hvτ, hsub⟩ |
        ⟨e, he1, helk, hc, hsub⟩ | ⟨e, he1, helk, hc, hsub⟩
      · omega
      · refine Or.inr ⟨t, ht, (Finset.eq_of_subset_of_card_le
          (fun x hx ↦ by simpa [g] using hsub (Finset.mem_coe.mpr hx)) (by
            rw [hc3]; exact (card_triple (by simp) (by simp) (by simp [(hSv t ht).symm])).le)).symm⟩
      · refine Or.inl ⟨τ, ⟨hτ, hc⟩, ?_⟩
        have hsub' : σ ⊆ τ.map someEmb := fun x hx ↦ by
          obtain ⟨a, ha, rfl⟩ := hsub (Finset.mem_coe.mpr hx); exact Finset.mem_map.mpr ⟨a, ha, rfl⟩
        have heq := Finset.eq_of_subset_of_card_le hsub' (by rw [hc3, Finset.card_map, hc])
        simp only [f, hvτ, false_and, ↓reduceIte]; exact heq.symm
      · obtain ⟨_, hve, hins⟩ := mem_vertexLink_iff.mp helk
        refine Or.inl ⟨insert v e, ⟨hins, by rw [Finset.card_insert_of_notMem hve, hc]⟩, ?_⟩
        have hsub' : σ ⊆ insert none (e.map someEmb) := fun x hx ↦ by
          rcases hsub (Finset.mem_coe.mpr hx) with rfl | ⟨a, ha, rfl⟩
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
        have heq := Finset.eq_of_subset_of_card_le hsub'
          (by rw [hc3, Finset.card_insert_of_notMem (by simp [someEmb]), Finset.card_map, hc])
        simp only [f, Finset.mem_insert_self, Finset.erase_insert hve, he1, and_self, ↓reduceIte]
        exact heq.symm
      · obtain ⟨_, hve, hins⟩ := mem_vertexLink_iff.mp helk
        refine Or.inl ⟨insert v e, ⟨hins, by rw [Finset.card_insert_of_notMem hve, hc]⟩, ?_⟩
        have hsub' : σ ⊆ (insert v e).map someEmb := fun x hx ↦ by
          rcases hsub (Finset.mem_coe.mpr hx) with rfl | ⟨a, ha, rfl⟩
          · exact Finset.mem_map.mpr ⟨v, Finset.mem_insert_self _ _, rfl⟩
          · exact Finset.mem_map.mpr ⟨a, Finset.mem_insert_of_mem ha, rfl⟩
        have heq := Finset.eq_of_subset_of_card_le hsub'
          (by rw [hc3, Finset.card_map, Finset.card_insert_of_notMem hve, hc])
        simp only [f, Finset.mem_insert_self, Finset.erase_insert hve, he1, and_false, ↓reduceIte]
        exact heq.symm
    · rintro (⟨τ, ⟨hτ, hc⟩, rfl⟩ | ⟨t, ht, rfl⟩)
      · simp only [f]; split_ifs with h
        · have herc : (τ.erase v).card = 2 := by rw [Finset.card_erase_of_mem h.1, hc]
          have her : τ.erase v ∈ K.vertexLink v := mem_vertexLink_iff.mpr
            ⟨Finset.card_pos.mp (by omega), Finset.notMem_erase v τ,
              by rwa [Finset.insert_erase h.1]⟩
          refine ⟨mem_splitComplex_iff.mpr ⟨Finset.insert_nonempty _ _, Or.inr (Or.inr (Or.inr
            (Or.inl ⟨τ.erase v, h.2, her, herc, by rw [Finset.coe_insert, Finset.coe_map]; rfl⟩)))⟩,
            by rw [Finset.card_insert_of_notMem (by simp [someEmb]), Finset.card_map, herc]⟩
        · by_cases hvτ : v ∈ τ
          · have hnot : τ.erase v ∉ E₁ := fun h1 ↦ h ⟨hvτ, h1⟩
            have herc : (τ.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvτ, hc]
            have her : τ.erase v ∈ K.vertexLink v := mem_vertexLink_iff.mpr
              ⟨Finset.card_pos.mp (by omega), Finset.notMem_erase v τ,
                by rwa [Finset.insert_erase hvτ]⟩
            refine ⟨mem_splitComplex_iff.mpr
              ⟨Finset.map_nonempty.mpr (Finset.card_pos.mp (by omega)),
              Or.inr (Or.inr (Or.inr (Or.inr ⟨τ.erase v, hnot, her, herc, fun z hz ↦ ?_⟩)))⟩,
              by rw [Finset.card_map, hc]⟩
            obtain ⟨a, ha, rfl⟩ := by simpa [someEmb] using hz
            exact if hav : a = v then hav ▸ Set.mem_insert _ _
              else Set.mem_insert_of_mem _ ⟨a, Finset.mem_erase.mpr ⟨hav, ha⟩, rfl⟩
          · exact ⟨mem_splitComplex_iff.mpr
              ⟨Finset.map_nonempty.mpr (Finset.card_pos.mp (by omega)),
              Or.inr (Or.inr (Or.inl ⟨τ, hτ, hc, hvτ, by simp [someEmb]⟩))⟩,
              by rw [Finset.card_map, hc]⟩
      · exact ⟨(mem_splitComplex_none_v_t (hSv t ht)).mpr ht,
          card_triple (by simp) (by simp) (by simp [(hSv t ht).symm])⟩
  have hdisj : Disjoint (f '' A) (g '' S) := Set.disjoint_left.mpr fun σ h1 h2 ↦ by
    obtain ⟨τ, _, rfl⟩ := h1; obtain ⟨t, _, heq⟩ := h2
    simp only [f] at heq; split_ifs at heq with h
    · have hm : some v ∈ insert none ((τ.erase v).map someEmb) := heq ▸ (by simp [g] : some v ∈ g t)
      simp [someEmb] at hm
    · have hm : none ∈ τ.map someEmb := heq ▸ (by simp [g] : none ∈ g t)
      simp [someEmb] at hm
  rw [faceCount_def, PreAbstractSimplicialComplex.faceCount_def,
    faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
  change B.ncard = A.ncard + S.ncard
  rw [hB, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    ncard_image_injOn hf_inj, ncard_image_injOn hg_inj]

/-- Combinatorial orientability descends from `splitComplex K v E₁ S` to `K` whenever every
crossing vertex between `E₁` and its complement at `v` belongs to `S`. -/
theorem splitComplex_orientable_mp [DecidableEq ι] {v : ι} {E₁ : Set (Finset ι)} {S : Set ι}
    (hcross : ∀ b c d : ι, v ≠ b → v ≠ c → v ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ({v, b, c} : Finset ι) ∈ K → ({v, b, d} : Finset ι) ∈ K →
      ({b, c} : Finset ι) ∈ E₁ → ({b, d} : Finset ι) ∉ E₁ → b ∈ S)
    (h : (splitComplex K v E₁ S).IsCombinatoriallyOrientable) : K.IsCombinatoriallyOrientable := by
  classical
  obtain ⟨o', halt', hcompat'⟩ := isCombinatoriallyOrientable_iff_finset.mp h
  let φ : ι → Option ι := fun x ↦ if x = v then none else some x
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    by_cases ha : a = v <;> by_cases hb : b = v
    · exact ha.trans hb.symm
    · simp [φ, ha, hb] at hab
    · simp [φ, ha, hb] at hab
    · simp only [φ, ha, hb, ↓reduceIte, Option.some.injEq] at hab; exact hab
  let o : ι → ι → ι → Bool := fun a b c ↦
    if v ∈ ({a, b, c} : Finset ι) ∧ (({a, b, c} : Finset ι).erase v) ∈ E₁ then
      o' (φ a) (φ b) (φ c)
    else o' (some a) (some b) (some c)
  have hmem_lift : ∀ a b c : ι, a ≠ b → b ≠ c → a ≠ c → ({a, b, c} : Finset ι) ∈ K →
      if v ∈ ({a, b, c} : Finset ι) ∧ (({a, b, c} : Finset ι).erase v) ∈ E₁ then
        ({φ a, φ b, φ c} : Finset (Option ι)) ∈ splitComplex K v E₁ S
      else ({some a, some b, some c} : Finset (Option ι)) ∈ splitComplex K v E₁ S := by
    intro a b c hab hbc hac hmem
    have her_of : ∀ hv : v ∈ ({a, b, c} : Finset ι),
        ({a, b, c} : Finset ι).erase v ∈ K.vertexLink v ∧
          (({a, b, c} : Finset ι).erase v).card = 2 := fun hv ↦
      have hc2 : (({a, b, c} : Finset ι).erase v).card = 2 := by
        rw [Finset.card_erase_of_mem hv, card_triple hab hac hbc]
      ⟨mem_vertexLink_iff.mpr ⟨Finset.card_pos.mp (by omega), Finset.notMem_erase v _,
        by rwa [Finset.insert_erase hv]⟩, hc2⟩
    split_ifs with h1
    · obtain ⟨her, hc2⟩ := her_of h1.1
      refine mem_splitComplex_iff.mpr ⟨Finset.insert_nonempty _ _, Or.inr (Or.inr (Or.inr
        (Or.inl ⟨_, h1.2, her, hc2, fun z hz ↦ by
          have hφm : ∀ x ∈ ({a, b, c} : Finset ι),
              φ x ∈ insert none (Option.some '' (({a, b, c} : Finset ι).erase v : Set ι)) :=
            fun x hx ↦ by
              simp only [φ]; split_ifs with hxv
              · exact Set.mem_insert _ _
              · exact Set.mem_insert_of_mem _ ⟨x, Finset.mem_erase.mpr ⟨hxv, hx⟩, rfl⟩
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl <;> exact hφm _ (by simp)⟩)))⟩
    · by_cases hv : v ∈ ({a, b, c} : Finset ι)
      · obtain ⟨her, hc2⟩ := her_of hv
        refine mem_splitComplex_iff.mpr ⟨Finset.insert_nonempty _ _, Or.inr (Or.inr (Or.inr
          (Or.inr ⟨_, fun h2 ↦ h1 ⟨hv, h2⟩, her, hc2, fun z hz ↦ by
            have hsm : ∀ x ∈ ({a, b, c} : Finset ι),
                some x ∈ insert (some v) (some '' (({a, b, c} : Finset ι).erase v : Set ι)) :=
              fun x hx ↦ if hxv : x = v then hxv ▸ Set.mem_insert _ _
                else Set.mem_insert_of_mem _ ⟨x, Finset.mem_erase.mpr ⟨hxv, hx⟩, rfl⟩
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl | rfl <;> exact hsm _ (by simp)⟩)))⟩
      · exact mem_splitComplex_iff.mpr ⟨Finset.insert_nonempty _ _, Or.inr (Or.inr
          (Or.inl ⟨{a, b, c}, hmem, card_triple hab hac hbc, hv, fun z hz ↦ by
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hz; rcases hz with rfl | rfl | rfl <;> simp⟩))⟩
  have halt : ∀ a b c : ι, a ≠ b → b ≠ c → a ≠ c → ({a, b, c} : Finset ι) ∈ K →
      o b a c = !o a b c ∧ o a c b = !o a b c := fun a b c hab hbc hac hmem ↦ by
    have hs1 : ({b, a, c} : Finset ι) = {a, b, c} := by ext x; simp; tauto
    have hs2 : ({a, c, b} : Finset ι) = {a, b, c} := by ext x; simp; tauto
    have hm := hmem_lift a b c hab hbc hac hmem
    simp only [o, hs1, hs2]; split_ifs at hm ⊢
    · exact halt' (φ a) (φ b) (φ c) (hφ_inj.ne hab) (hφ_inj.ne hbc) (hφ_inj.ne hac) hm
    · exact halt' (some a) (some b) (some c) (by simp [hab]) (by simp [hbc]) (by simp [hac]) hm
  have hcross_ne : ∀ b c d : ι, v ≠ b → v ≠ c → v ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ({v, b, c} : Finset ι) ∈ K → ({v, b, d} : Finset ι) ∈ K →
      ({b, c} : Finset ι) ∈ E₁ → ({b, d} : Finset ι) ∉ E₁ →
      o' none (some b) (some c) ≠ o' (some v) (some b) (some d) := by
    intro b c d hvb hvc hvd hbc hbd hcd hv1 hv2 he1 he2
    have hbS : b ∈ S := hcross b c d hvb hvc hvd hbc hbd hcd hv1 hv2 he1 he2
    have hnew : ({none, some b, some v} : Finset (Option ι)) ∈ splitComplex K v E₁ S := by
      convert (mem_splitComplex_none_v_t hvb.symm).mpr hbS using 1; ext z; simp; tauto
    have hne1 := hcompat' none (some b) (some c) (some v) (by simp) (by simp)
      (by simp [hbc]) (by simp) (by simp [hvb.symm]) (by simp [hvc.symm])
      ((mem_splitComplex_none_xy hbc hvb hvc).mpr ⟨he1, hv1⟩) hnew
    have hne2 := hcompat' (some v) (some b) none (some d) (by simp [hvb]) (by simp)
      (by simp) (by simp [hvd]) (by simp [hbd]) (by simp)
      (by convert hnew using 1; ext z; simp; tauto)
      ((mem_splitComplex_v_xy hbd hvb hvd).mpr ⟨he2, hv2⟩)
    have hf1 := (halt' none (some b) (some v) (by simp) (by simp [hvb.symm]) (by simp) hnew).1
    have hf2 := (halt' (some b) none (some v) (by simp) (by simp) (by simp [hvb.symm])
      (by convert hnew using 1; ext z; simp; tauto)).2
    have hf3 := (halt' (some b) (some v) none (by simp [hvb.symm]) (by simp) (by simp)
      (by convert hnew using 1; ext z; simp; tauto)).1
    have h13 : o' none (some b) (some v) = !o' (some v) (some b) none := by
      rw [hf3, hf2, hf1]; cases o' none (some b) (some v) <;> decide
    rw [h13] at hne1
    exact fun heq ↦ by
      rw [heq] at hne1
      cases h2 : o' (some v) (some b) none <;> cases h3 : o' (some v) (some b) (some d) <;>
        [exact hne2 (h2.trans h3.symm); exact hne1 (by rw [h2, h3]; rfl);
         exact hne1 (by rw [h2, h3]; rfl); exact hne2 (h2.trans h3.symm)]
  have haux : ∀ b c d : ι, v ≠ b → v ≠ c → v ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ({v, b, c} : Finset ι) ∈ K → ({v, b, d} : Finset ι) ∈ K → o v b c ≠ o v b d := by
    intro b c d hvb hvc hvd hbc hbd hcd hv1 hv2
    have her : ∀ {p q}, v ≠ p → v ≠ q → ({v, p, q} : Finset ι).erase v = {p, q} :=
      fun {p q} hvp hvq ↦ by
        ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hzv, hz⟩ ↦ hz.elim (fun h ↦ (hzv h).elim) id,
          fun hz ↦ ⟨hz.elim (· ▸ hvp.symm) (· ▸ hvq.symm), Or.inr hz⟩⟩
    have her1 := her hvb hvc; have her2 := her hvb hvd
    have hφv : φ v = none := by simp [φ]
    have hφb : φ b = some b := by simp [φ, hvb.symm]
    have hφc : φ c = some c := by simp [φ, hvc.symm]
    have hφd : φ d = some d := by simp [φ, hvd.symm]
    by_cases he1 : ({b, c} : Finset ι) ∈ E₁ <;> by_cases he2 : ({b, d} : Finset ι) ∈ E₁
    · simp only [o, Finset.mem_insert_self, her1, her2, he1, he2, and_self, ↓reduceIte,
        hφv, hφb, hφc, hφd]
      exact hcompat' none (some b) (some c) (some d) (by simp) (by simp) (by simp [hbc])
        (by simp) (by simp [hbd]) (by simp [hcd])
        ((mem_splitComplex_none_xy hbc hvb hvc).mpr ⟨he1, hv1⟩)
        ((mem_splitComplex_none_xy hbd hvb hvd).mpr ⟨he2, hv2⟩)
    · simp only [o, Finset.mem_insert_self, her1, her2, he1, he2, and_self, and_false, ↓reduceIte,
        hφv, hφb, hφc]
      exact hcross_ne b c d hvb hvc hvd hbc hbd hcd hv1 hv2 he1 he2
    · simp only [o, Finset.mem_insert_self, her1, her2, he1, he2, and_self, and_false, ↓reduceIte,
        hφv, hφb, hφd]
      exact (hcross_ne b d c hvb hvd hvc hbd hbc hcd.symm hv2 hv1 he2 he1).symm
    · simp only [o, Finset.mem_insert_self, her1, her2, he1, he2, and_false, ↓reduceIte]
      exact hcompat' (some v) (some b) (some c) (some d) (by simp [hvb]) (by simp [hvc])
        (by simp [hbc]) (by simp [hvd]) (by simp [hbd]) (by simp [hcd])
        ((mem_splitComplex_v_xy hbc hvb hvc).mpr ⟨he1, hv1⟩)
        ((mem_splitComplex_v_xy hbd hvb hvd).mpr ⟨he2, hv2⟩)
  refine isCombinatoriallyOrientable_iff_finset.mpr
    ⟨o, halt, fun a b c d hab hac hbc had hbd hcd h1 h2 ↦ ?_⟩
  by_cases hav : a = v
  · subst hav; exact haux b c d hab hac had hbc hbd hcd h1 h2
  · by_cases hbv : b = v
    · subst hbv
      have hne := haux a c d hab.symm hbc hbd hac had hcd
        (by convert h1 using 1; ext z; simp; tauto) (by convert h2 using 1; ext z; simp; tauto)
      rw [(halt a b c hab hbc hac h1).1, (halt a b d hab hbd had h2).1] at hne
      exact fun heq ↦ hne (congrArg (!·) heq)
    · have hm1 := hmem_lift a b c hab hbc hac h1
      have hm2 := hmem_lift a b d hab hbd had h2
      have hφa : φ a = some a := by simp [φ, hav]
      have hφb : φ b = some b := by simp [φ, hbv]
      have hlast : ∀ z, v ∈ ({a, b, z} : Finset ι) → φ z = none := fun z hv ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        have hzv : z = v := hv.elim (fun h ↦ (hav h.symm).elim)
          (fun h ↦ h.elim (fun h' ↦ (hbv h'.symm).elim) Eq.symm)
        simp [φ, hzv]
      simp only [o] at *; split_ifs at hm1 hm2 ⊢ with hc1 hc2 hc2
      · rw [hφa, hφb] at hm1 hm2 ⊢
        exact hcompat' (some a) (some b) (φ c) (φ d) (by simp [hab])
          (by rw [← hφa]; exact hφ_inj.ne hac) (by rw [← hφb]; exact hφ_inj.ne hbc)
          (by rw [← hφa]; exact hφ_inj.ne had) (by rw [← hφb]; exact hφ_inj.ne hbd)
          (hφ_inj.ne hcd) hm1 hm2
      · rw [hφa, hφb, hlast c hc1.1] at hm1 ⊢
        exact hcompat' (some a) (some b) none (some d) (by simp [hab]) (by simp)
          (by simp) (by simp [had]) (by simp [hbd]) (by simp) hm1 hm2
      · rw [hφa, hφb, hlast d hc2.1] at hm2 ⊢
        exact hcompat' (some a) (some b) (some c) none (by simp [hab]) (by simp [hac])
          (by simp [hbc]) (by simp) (by simp) (by simp) hm1 hm2
      · exact hcompat' (some a) (some b) (some c) (some d) (by simp [hab]) (by simp [hac])
          (by simp [hbc]) (by simp [had]) (by simp [hbd]) (by simp [hcd]) hm1 hm2

private lemma triple_comm23 [DecidableEq ι] (a b c : ι) :
    ({a, c, b} : Finset ι) = {a, b, c} := by ext x; simp [or_comm]

/-- Along any path in a subgraph `G` of `(K.vertexLink v).oneSkeleton` ending at a degree-`1`
vertex `c` with unique neighbor `w₁`, a compatible alternating orientation `o` satisfies
`o v a b = o v w₁ c`. -/
theorem orient_along_walk [DecidableEq ι] {o : ι → ι → ι → Bool} {v : ι}
    {G : SimpleGraph ι} (hG : ∀ x y, G.Adj x y → (K.vertexLink v).oneSkeleton.Adj x y)
    (halt : ∀ a b c : ι, a ≠ b → b ≠ c → a ≠ c → ({a, b, c} : Finset ι) ∈ K →
      o b a c = !o a b c ∧ o a c b = !o a b c)
    (hcompat : ∀ a b c d : ι, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → c ≠ d →
      ({a, b, c} : Finset ι) ∈ K → ({a, b, d} : Finset ι) ∈ K → o a b c ≠ o a b d)
    {a b c : ι} (hab : G.Adj a b) (q : G.Walk b c) (hp : (SimpleGraph.Walk.cons hab q).IsPath)
    {w₁ : ι} (hw₁ : ∀ x, G.Adj c x → x = w₁) : o v a b = o v w₁ c := by
  induction q generalizing a with
  | nil => rw [← hw₁ a hab.symm]
  | @cons b d c hbd q' ih =>
    have had : a ≠ d := fun h ↦ by
      subst h
      have hnd := hp.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 (List.mem_cons_of_mem b (SimpleGraph.Walk.start_mem_support q'))
    obtain ⟨habne, hva, hvb, hm1⟩ := oneSkeleton_vertexLink_adj_iff.mp (hG a b hab)
    obtain ⟨hbdne, _, hvd, hm2⟩ := oneSkeleton_vertexLink_adj_iff.mp (hG b d hbd)
    have hne_o := hcompat v b a d hvb hva habne.symm hvd hbdne had
      (triple_comm23 v a b ▸ hm1) hm2
    have hflip := (halt v a b hva habne hvb hm1).2
    have hstep : o v a b = o v b d := by
      cases h1 : o v a b <;> cases h2 : o v b a <;> cases h3 : o v b d <;>
        simp_all only [Bool.not_true, Bool.not_false, ne_eq, not_true_eq_false, not_false_eq_true,
          Bool.false_eq_true, Bool.true_eq_false]
    exact hstep.trans (ih hbd hp.of_cons hw₁)

end SplitCore

end AbstractSimplicialComplex
