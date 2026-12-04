module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Tangles

/-!
# Tree Edge Subdivision and Tree-of-Trees Gluing
-/

@[expose] public section

namespace SimpleGraph

section AcyclicityCriterion

variable {V : Type*}

private theorem reachLift {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (f : α → β) (hstep : ∀ ⦃u v : α⦄, G₁.Adj u v → G₂.Reachable (f u) (f v))
    {a b : α} (hr : G₁.Reachable a b) : G₂.Reachable (f a) (f b) := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact .refl _
  | cons h _ ih => exact (hstep h).trans ih

private theorem walkInd {W : Type*} {G₁ : SimpleGraph W} {R : W → Type*}
    {α : Type*} {G₂ : SimpleGraph α} (emb : ∀ w, R w → α) {w₀ : W}
    (hblk : ∀ w, G₁.Reachable w₀ w → ∀ (u v : R w), G₂.Reachable (emb w u) (emb w v))
    (hstep : ∀ ⦃w₁ w₂⦄, G₁.Reachable w₀ w₁ → G₁.Adj w₁ w₂ →
      ∃ (a₁ : R w₁) (a₂ : R w₂), G₂.Adj (emb w₁ a₁) (emb w₂ a₂))
    {w₂ : W} (hr : G₁.Reachable w₀ w₂) (u : R w₀) (v : R w₂) :
    G₂.Reachable (emb w₀ u) (emb w₂ v) := by
  obtain ⟨p⟩ := hr
  suffices ∀ {x y} (q : G₁.Walk x y), G₁.Reachable w₀ x → ∀ (u : R x) (v : R y),
      G₂.Reachable (emb x u) (emb y v) from this p (.refl _) u v
  intro _ _ q
  induction q with
  | nil => exact hblk _
  | @cons _ _ _ hab _ ih =>
    intro hx u v
    obtain ⟨a₁, a₂, h⟩ := hstep hx hab
    exact ((hblk _ hx u a₁).trans h.reachable).trans (ih (hx.trans hab.reachable) a₂ v)

private theorem acyc {G : SimpleGraph V}
    (h : ∀ ⦃u v : V⦄, G.Adj u v → ¬ (G.deleteEdges {s(u, v)}).Reachable u v) : G.IsAcyclic := by
  rintro v (_ | ⟨hvu, q⟩) hc
  · exact hc.ne_nil rfl
  · exact h hvu.symm <| reachable_deleteEdges_iff_exists_walk.mpr
      ⟨q, by have := hc.edges_nodup; simp_all [Sym2.eq_swap]⟩

theorem IsTree.existsUnique_adj_treeSide {T : SimpleGraph V} (hT : T.IsTree)
    {b c : V} (hcb : c ≠ b) : ∃! b' : V, T.Adj b b' ∧ c ∈ treeSide T b' b := by
  classical
  obtain ⟨p, hp, huniq⟩ := hT.existsUnique_path b c
  cases p with
  | nil => exact (hcb rfl).elim
  | @cons _ b₀ _ hbb₀ q₀ =>
    refine ⟨b₀, ⟨hbb₀, reachable_deleteEdges_iff_exists_walk.mpr ⟨q₀, fun hm ↦
      (List.nodup_cons.mp hp.support_nodup).1 (Walk.snd_mem_support_of_mem_edges q₀ hm)⟩⟩,
      fun b' ⟨hbb', ⟨w⟩⟩ ↦ ?_⟩
    let q := (w.map (Hom.ofLE (deleteEdges_le _))).toPath
    cases huniq (Walk.cons hbb' q.1) (Walk.IsPath.cons q.2 fun hb ↦
      hT.notMem_treeSide hbb'.symm
        ⟨w.takeUntil b (by simpa [q] using Walk.support_bypass_subset_support _ hb)⟩); rfl

private lemma treeSide_compl {T : SimpleGraph V} (hT : T.IsTree) {a b : V} (hab : T.Adj a b)
    (x : V) : x ∈ treeSide T b a ↔ x ∉ treeSide T a b :=
  ⟨fun h1 h2 ↦ Set.disjoint_left.mp (hT.disjoint_treeSide hab) h2 h1,
   fun h ↦ (show x ∈ treeSide T a b ∪ treeSide T b a from
     hT.treeSide_union_eq_univ hab ▸ Set.mem_univ x).resolve_left h⟩

end AcyclicityCriterion

section SubdivTree

variable {V J : Type*}

/-- Edge-subdivision graph of `T` on `E`. -/
def subdivGraph (T : SimpleGraph J) (E : Set (Sym2 J)) : SimpleGraph (J ⊕ E) where
  Adj
    | .inl u, .inl v => T.Adj u v ∧ s(u, v) ∉ E
    | .inl u, .inr e => u ∈ e.1
    | .inr e, .inl u => u ∈ e.1
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (u | e) (v | f) h
    · exact ⟨h.1.symm, Sym2.eq_swap (a := u) ▸ h.2⟩
    all_goals exact h⟩
  loopless := ⟨by
    rintro (u | e) h
    · exact T.loopless.irrefl u h.1
    · exact h⟩

@[simp, grind =] lemma subdivGraph_adj_inl_inl {T : SimpleGraph J} {E : Set (Sym2 J)} {u v : J} :
    (subdivGraph T E).Adj (.inl u) (.inl v) ↔ T.Adj u v ∧ s(u, v) ∉ E := Iff.rfl

@[simp, grind =] lemma subdivGraph_adj_inl_inr {T : SimpleGraph J} {E : Set (Sym2 J)}
    {u : J} {e : E} :
    (subdivGraph T E).Adj (.inl u) (.inr e) ↔ u ∈ e.1 := Iff.rfl

@[simp, grind =] lemma subdivGraph_adj_inr_inl {T : SimpleGraph J} {E : Set (Sym2 J)}
    {e : E} {u : J} :
    (subdivGraph T E).Adj (.inr e) (.inl u) ↔ u ∈ e.1 := Iff.rfl

@[simp, grind =] lemma subdivGraph_adj_inr_inr {T : SimpleGraph J} {E : Set (Sym2 J)}
    {e f : E} :
    (subdivGraph T E).Adj (.inr e) (.inr f) ↔ False := Iff.rfl

/-- Bag assignment on `subdivGraph T E`. -/
def subdivBag (X : J → Set V) (E : Set (Sym2 J)) : (J ⊕ E) → Set V
  | .inl u => X u
  | .inr e => ⋂ (u : J) (_ : u ∈ e.1), X u

@[simp, grind =] lemma subdivBag_inl {X : J → Set V} {E : Set (Sym2 J)} (u : J) :
    subdivBag X E (.inl u) = X u := rfl

@[simp, grind =] lemma subdivBag_inr {X : J → Set V} {E : Set (Sym2 J)} (e : E) :
    subdivBag X E (.inr e) = ⋂ (u : J) (_ : u ∈ e.1), X u := rfl

theorem subdivBag_inr_eq_inter {X : J → Set V} {E : Set (Sym2 J)} {e : E} {u v : J}
    (he : e.1 = s(u, v)) : subdivBag X E (.inr e) = X u ∩ X v := by
  ext x; simp [he, Sym2.mem_iff]

theorem exists_adj_of_mem_edgeSet {T : SimpleGraph J} {e : Sym2 J} (he : e ∈ T.edgeSet) :
    ∃ u v : J, T.Adj u v ∧ e = s(u, v) := by
  induction e using Sym2.ind with | _ u v => exact ⟨u, v, he, rfl⟩

section SubdivAux

variable {T : SimpleGraph J} {E : Set (Sym2 J)}

private lemma eqPair {e : Sym2 J} (he : e ∈ T.edgeSet) {a c : J}
    (ha : a ∈ e) (hc : c ∈ e) (hne : a ≠ c) : e = s(a, c) ∧ T.Adj a c := by
  obtain ⟨u, v, huv, rfl⟩ := exists_adj_of_mem_edgeSet he
  simp only [Sym2.mem_iff] at ha hc
  rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> simp_all [Sym2.eq_swap, huv.symm]

private theorem sProj (hE : E ⊆ T.edgeSet) {g : Sym2 (J ⊕ E)} {e₀ : Sym2 J}
    (h1 : ∀ a c : J, s(a, c) ∉ E → s(a, c) = e₀ → s(Sum.inl a, Sum.inl c) = g)
    (h2 : ∀ (f : E) (a c : J), f.1 = s(a, c) → f.1 = e₀ →
      s(Sum.inl a, Sum.inr f) = g ∨ s(Sum.inr f, Sum.inl c) = g) :
    ∀ {a b : J}, ((subdivGraph T E).deleteEdges {g}).Walk (.inl a) (.inl b) →
      (T.deleteEdges {e₀}).Reachable a b
  | _, _, .nil => .refl _
  | a, _, .cons (v := .inl c) haz q =>
    have ⟨ha, hne⟩ := deleteEdges_adj.mp haz
    (Adj.reachable (deleteEdges_adj.mpr ⟨ha.1, fun h ↦ hne (h1 a c ha.2 h)⟩)).trans
      (sProj hE h1 h2 q)
  | _, _, .cons (v := .inr _) _ (.cons (v := .inr _) hez _) => (deleteEdges_adj.mp hez).1.elim
  | a, _, .cons (v := .inr f) haz (.cons (v := .inl c) hez r) => by
    by_cases hac : a = c
    · exact hac ▸ sProj hE h1 h2 r
    · have ⟨ha1, ha2⟩ := deleteEdges_adj.mp haz; have ⟨he1, he2⟩ := deleteEdges_adj.mp hez
      obtain ⟨hf, hadj⟩ := eqPair (hE f.2) ha1 he1 hac
      exact (Adj.reachable (deleteEdges_adj.mpr ⟨hadj, fun h ↦
        (h2 f a c hf (hf.trans h)).elim ha2 he2⟩)).trans (sProj hE h1 h2 r)
termination_by _ _ w => w.length
decreasing_by all_goals simp

private theorem sLift {g : Sym2 (J ⊕ E)} {e₀ : Sym2 J}
    (h1 : ∀ ⦃u v : J⦄, s(u, v) ≠ e₀ → s(u, v) ∉ E → s(Sum.inl u, Sum.inl v) ≠ g)
    (h2 : ∀ ⦃u v : J⦄ (h : s(u, v) ∈ E), s(u, v) ≠ e₀ →
      s(Sum.inl u, Sum.inr ⟨s(u, v), h⟩) ≠ g ∧ s(Sum.inr ⟨s(u, v), h⟩, Sum.inl v) ≠ g)
    {a b : J} : (T.deleteEdges {e₀}).Reachable a b →
    ((subdivGraph T E).deleteEdges {g}).Reachable (.inl a) (.inl b) :=
  reachLift Sum.inl fun u v huv ↦ by
    classical
    have ⟨hadj, hns⟩ := deleteEdges_adj.mp huv
    by_cases h : s(u, v) ∈ E
    · let m : J ⊕ E := .inr ⟨s(u, v), h⟩
      exact (Adj.reachable (v := m) (deleteEdges_adj.mpr ⟨Sym2.mem_mk_left u v, (h2 h hns).1⟩))
        |>.trans (Adj.reachable (deleteEdges_adj.mpr ⟨Sym2.mem_mk_right u v, (h2 h hns).2⟩))
    · exact Adj.reachable (deleteEdges_adj.mpr ⟨⟨hadj, h⟩, h1 hns h⟩)

private theorem sProjLL (hE : E ⊆ T.edgeSet) {u v a b : J} (hnotE : s(u, v) ∉ E)
    (w : ((subdivGraph T E).deleteEdges {s(.inl u, .inl v)}).Walk (.inl a) (.inl b)) :
    (T.deleteEdges {s(u, v)}).Reachable a b :=
  sProj (e₀ := s(u, v)) hE (fun _ _ _ h ↦ by simpa [Sym2.eq_iff] using h)
    (fun f _ _ _ h ↦ (hnotE (h ▸ f.2)).elim) w

private theorem sProjLR (hE : E ⊆ T.edgeSet) {u v a b : J} {e : E} (he : e.1 = s(u, v))
    (w : ((subdivGraph T E).deleteEdges {s(.inl u, .inr e)}).Walk (.inl a) (.inl b)) :
    (T.deleteEdges {s(u, v)}).Reachable a b :=
  sProj (e₀ := s(u, v)) hE (fun _ _ hn h ↦ (hn (h ▸ he ▸ e.2)).elim) (fun f c d hcd hf ↦ by
    cases Subtype.ext (hf.trans he.symm)
    rcases Sym2.eq_iff.mp (hcd.symm.trans hf) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Sym2.eq_swap]) w

private theorem sPreconn (hE : E ⊆ T.edgeSet) {P : Set J} {Q : Set (J ⊕ E)}
    (hQ1 : ∀ u, .inl u ∈ Q ↔ u ∈ P) (hQ2 : ∀ e : E, .inr e ∈ Q ↔ ∀ u ∈ e.1, u ∈ P)
    (hP : (T.induce P).Preconnected) : ((subdivGraph T E).induce Q).Preconnected := by
  classical
  have hstep : ∀ x : Q, ∃ u : P,
      ((subdivGraph T E).induce Q).Reachable x ⟨.inl u.1, (hQ1 u.1).mpr u.2⟩
    | ⟨.inl u, hu⟩ => ⟨⟨u, (hQ1 u).mp hu⟩, .refl _⟩
    | ⟨.inr e, he⟩ => let ⟨u, _, _, h⟩ := exists_adj_of_mem_edgeSet (hE e.2)
        have hu : u ∈ e.1 := h ▸ Sym2.mem_mk_left _ _
        ⟨⟨u, (hQ2 e).mp he u hu⟩, Adj.reachable hu⟩
  intro x y; obtain ⟨u, hxu⟩ := hstep x; obtain ⟨v, hyv⟩ := hstep y
  refine (hxu.trans (reachLift (fun a : P ↦ (⟨.inl a.1, (hQ1 a.1).mpr a.2⟩ : Q))
    (fun c d hcd ↦ ?_) (hP u v))).trans hyv.symm
  by_cases h : s(c.1, d.1) ∈ E
  · exact (Adj.reachable (v := ⟨.inr ⟨s(c.1, d.1), h⟩, (hQ2 _).mpr (by simp [Sym2.mem_iff])⟩)
      (Sym2.mem_mk_left _ _)).trans (Adj.reachable (Sym2.mem_mk_right _ _))
  · exact Adj.reachable ⟨hcd, h⟩

private theorem sUnion {X : J → Set V} {a b : J} {x₀ y : J ⊕ E}
    (hiff : ∀ z : J, Sum.inl z ∈ treeSide (subdivGraph T E) x₀ y ↔ z ∈ treeSide T a b)
    (h0 : ∀ f : E, x₀ = .inr f → subdivBag X E (.inr f) ⊆ ⋃ t ∈ treeSide T a b, X t) :
    (⋃ x ∈ treeSide (subdivGraph T E) x₀ y, subdivBag X E x) =
      ⋃ t ∈ treeSide T a b, X t := by
  ext v; simp only [Set.mem_iUnion, exists_prop]
  refine ⟨?_, fun ⟨t, ht, hv⟩ ↦ ⟨.inl t, (hiff t).mpr ht, hv⟩⟩
  rintro ⟨x | f, ⟨w⟩, hv⟩
  · exact ⟨x, (hiff x).mp ⟨w⟩, hv⟩
  · match w.reverse with
    | .nil => simpa only [Set.mem_iUnion, exists_prop] using h0 f rfl hv
    | .cons (v := .inl c) hfz q =>
      have h1 := (deleteEdges_adj.mp hfz).1
      exact ⟨c, (hiff c).mp ⟨q.reverse⟩, Set.mem_iInter₂.mp hv c h1⟩
    | .cons (v := .inr _) hfz _ => exact (deleteEdges_adj.mp hfz).1.elim

end SubdivAux

theorem subdivGraph_isTree {T : SimpleGraph J} (hT : T.IsTree) {E : Set (Sym2 J)}
    (hE : E ⊆ T.edgeSet) : (subdivGraph T E).IsTree := by
  refine ⟨(connected_iff _).mpr ⟨fun x y ↦ ?_, let ⟨u₀⟩ := hT.1.nonempty; ⟨.inl u₀⟩⟩, acyc ?_⟩
  · exact reachLift Subtype.val (fun _ _ h ↦ Adj.reachable (G := subdivGraph T E) h)
      (sPreconn hE (P := Set.univ) (Q := Set.univ) (by simp) (by simp)
        (fun u v ↦ reachLift (G₂ := T.induce Set.univ) (fun w ↦ ⟨w, trivial⟩)
          (fun _ _ h ↦ Adj.reachable (G := T.induce Set.univ) h)
          (hT.1.preconnected u.1 v.1)) ⟨x, trivial⟩ ⟨y, trivial⟩)
  · have hhalf (u : J) (f : E) (huf : u ∈ f.1) :
        ¬ ((subdivGraph T E).deleteEdges {s(.inl u, .inr f)}).Reachable (.inl u) (.inr f) := by
      rintro ⟨w⟩
      match w.reverse with
      | .cons (v := .inl c) hfz q =>
        have ⟨h1, h2⟩ := deleteEdges_adj.mp hfz
        obtain ⟨hf, huc⟩ := eqPair (hE f.2) huf h1 fun h ↦ h2 (by simp [h, Sym2.eq_swap])
        exact hT.notMem_treeSide huc (sProjLR hE hf q.reverse)
      | .cons (v := .inr _) hfz _ => exact (deleteEdges_adj.mp hfz).1
    rintro (u | e) (v | f) hadj hreach
    · rcases hreach with ⟨w⟩; exact hT.notMem_treeSide hadj.1 (sProjLL hE hadj.2 w)
    · exact hhalf u f hadj hreach
    · exact hhalf v e hadj (by rw [Sym2.eq_swap] at hreach; exact hreach.symm)
    · exact hadj

theorem subdivGraph_isTreeDecomposition {G : SimpleGraph V} {T : SimpleGraph J}
    {X : J → Set V} (hTD : G.IsTreeDecomposition T X) {E : Set (Sym2 J)}
    (hE : E ⊆ T.edgeSet) :
    G.IsTreeDecomposition (subdivGraph T E) (subdivBag X E) :=
  ⟨subdivGraph_isTree hTD.isTree hE,
   by ext v; simpa using Or.inl (hTD.exists_mem_of_vertex v),
   fun _ _ h ↦ let ⟨t, hu, hv⟩ := hTD.exists_bag_of_adj h; ⟨.inl t, hu, hv⟩,
   fun v ↦ sPreconn hE (fun _ ↦ Iff.rfl) (fun _ ↦ Set.mem_iInter₂) (hTD.preconnected_fiber v)⟩

theorem subdivGraph_edgeSep_inl_inl {T : SimpleGraph J} {X : J → Set V}
    {E : Set (Sym2 J)} (hE : E ⊆ T.edgeSet) {u v : J} (hnotE : s(u, v) ∉ E) :
    edgeSep (subdivGraph T E) (subdivBag X E) (.inl u) (.inl v) = edgeSep T X u v := by
  have hs {a b : J} (hn : s(a, b) ∉ E) :
      (⋃ x ∈ treeSide (subdivGraph T E) (.inl a) (.inl b), subdivBag X E x) =
        ⋃ t ∈ treeSide T a b, X t :=
    sUnion (fun _ ↦ ⟨fun ⟨w⟩ ↦ sProjLL hE hn w,
      sLift (fun _ _ hne _ h ↦ hne (by simpa [Sym2.eq_iff] using h)) (fun _ _ _ _ ↦ by simp)⟩)
      (fun _ h ↦ nomatch h)
  exact Prod.ext (hs hnotE) (hs (by rwa [Sym2.eq_swap]))

theorem subdivGraph_edgeSep_inl_inr {T : SimpleGraph J} (hT : T.IsTree) {X : J → Set V}
    {E : Set (Sym2 J)} (hE : E ⊆ T.edgeSet) {u v : J} {e : E}
    (huv : T.Adj u v) (he : e.1 = s(u, v)) :
    edgeSep (subdivGraph T E) (subdivBag X E) (.inl u) (.inr e) = edgeSep T X u v := by
  have hiff (z : J) :
      Sum.inl z ∈ treeSide (subdivGraph T E) (.inl u) (.inr e) ↔ z ∈ treeSide T u v :=
    ⟨fun ⟨w⟩ ↦ sProjLR hE he w, sLift (fun _ _ _ _ ↦ by simp) (fun _ _ h hne ↦
      ⟨fun h' ↦ hne (by
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Sum.inl.injEq,
          Sum.inr.injEq, reduceCtorEq, and_false, or_false] at h'
        exact (congrArg Subtype.val h'.2).trans he),
       fun h' ↦ hne (by
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Sum.inl.injEq,
          Sum.inr.injEq, reduceCtorEq, and_false, false_or] at h'
        exact (congrArg Subtype.val h'.1).trans he)⟩)⟩
  refine Prod.ext (sUnion hiff (fun _ h ↦ nomatch h)) (sUnion (fun z ↦ ?_) (fun f hf z hz ↦ ?_))
  · rw [treeSide_compl (subdivGraph_isTree hT hE) (by simp [he]), treeSide_compl hT huv, hiff]
  · cases hf; rw [subdivBag_inr_eq_inter he] at hz
    exact Set.mem_biUnion (self_mem_treeSide _ _ _) hz.2

end SubdivTree

section GluedTree

variable {V B : Type*} {I : B → Type*}

/-- Glued tree-of-trees graph on `Σ b, I b`. -/
def gluedGraph (T₁ : SimpleGraph B) (T₂ : ∀ b : B, SimpleGraph (I b))
    (attach : ∀ b₁ : B, B → I b₁ → Prop) : SimpleGraph (Σ b : B, I b) where
  Adj x y :=
    (∃ h : x.1 = y.1, (T₂ y.1).Adj (h ▸ x.2) y.2) ∨
      (T₁.Adj x.1 y.1 ∧ attach x.1 y.1 x.2 ∧ attach y.1 x.1 y.2)
  symm := ⟨by
    rintro ⟨b₁, v₁⟩ ⟨b₂, v₂⟩ (⟨h, hadj⟩ | ⟨hadj, h1, h2⟩)
    · dsimp at h hadj; subst h; exact .inl ⟨rfl, hadj.symm⟩
    · exact .inr ⟨hadj.symm, h2, h1⟩⟩
  loopless := ⟨by
    rintro ⟨b, v⟩ (⟨_, h⟩ | ⟨h, -⟩)
    · exact (T₂ b).loopless.irrefl _ h
    · exact T₁.loopless.irrefl _ h⟩

@[simp, grind =] lemma gluedGraph_adj_iff {T₁ : SimpleGraph B} {T₂ : ∀ b : B, SimpleGraph (I b)}
    {attach : ∀ b₁ : B, B → I b₁ → Prop} {x y : Σ b : B, I b} :
    (gluedGraph T₁ T₂ attach).Adj x y ↔
      (∃ h : x.1 = y.1, (T₂ y.1).Adj (h ▸ x.2) y.2) ∨
        (T₁.Adj x.1 y.1 ∧ attach x.1 y.1 x.2 ∧ attach y.1 x.1 y.2) := Iff.rfl

lemma gluedGraph_adj_same {T₁ : SimpleGraph B} {T₂ : ∀ b : B, SimpleGraph (I b)}
    {attach : ∀ b₁ : B, B → I b₁ → Prop} {b : B} {u v : I b} :
    (gluedGraph T₁ T₂ attach).Adj ⟨b, u⟩ ⟨b, v⟩ ↔ (T₂ b).Adj u v :=
  ⟨fun h ↦ h.elim (fun ⟨_, h⟩ ↦ h) fun ⟨h, _⟩ ↦ (T₁.loopless.irrefl _ h).elim, (.inl ⟨rfl, ·⟩)⟩

lemma gluedGraph_adj_of_ne {T₁ : SimpleGraph B} {T₂ : ∀ b : B, SimpleGraph (I b)}
    {attach : ∀ b₁ : B, B → I b₁ → Prop} {x y : Σ b : B, I b} (hne : x.1 ≠ y.1) :
    (gluedGraph T₁ T₂ attach).Adj x y ↔
      T₁.Adj x.1 y.1 ∧ attach x.1 y.1 x.2 ∧ attach y.1 x.1 y.2 :=
  ⟨fun h ↦ h.elim (fun ⟨h, _⟩ ↦ (hne h).elim) id, .inr⟩

/-- Retraction of `Σ c, I c` onto `I b`. -/
noncomputable def gluedRetract {T₁ : SimpleGraph B} (hT₁ : T₁.IsTree)
    {attach : ∀ b₁ : B, B → I b₁ → Prop}
    (hattach : ∀ ⦃b₁ b₂ : B⦄, T₁.Adj b₁ b₂ → ∃! v : I b₁, attach b₁ b₂ v)
    (b : B) (z : Σ c : B, I c) : I b := by
  classical
  exact if h : z.1 = b then h ▸ z.2
    else (hattach (hT₁.existsUnique_adj_treeSide h).choose_spec.1.1).choose

@[simp, grind =] lemma gluedRetract_same {T₁ : SimpleGraph B} (hT₁ : T₁.IsTree)
    {attach : ∀ b₁ : B, B → I b₁ → Prop}
    (hattach : ∀ ⦃b₁ b₂ : B⦄, T₁.Adj b₁ b₂ → ∃! v : I b₁, attach b₁ b₂ v)
    (b : B) (v : I b) :
    gluedRetract hT₁ hattach b ⟨b, v⟩ = v := by
  classical simp [gluedRetract]

theorem gluedRetract_eq_of_mem_treeSide {T₁ : SimpleGraph B} (hT₁ : T₁.IsTree)
    {attach : ∀ b₁ : B, B → I b₁ → Prop}
    (hattach : ∀ ⦃b₁ b₂ : B⦄, T₁.Adj b₁ b₂ → ∃! v : I b₁, attach b₁ b₂ v)
    {b b' : B} (hbb' : T₁.Adj b b') {z : Σ c : B, I c} (hz : z.1 ∈ treeSide T₁ b' b)
    {v : I b} (hv : attach b b' v) :
    gluedRetract hT₁ hattach b z = v := by
  classical
  have hne : z.1 ≠ b := fun h ↦ hT₁.notMem_treeSide hbb'.symm (h ▸ hz)
  simp only [gluedRetract, hne, ↓reduceDIte]
  have hs := (hT₁.existsUnique_adj_treeSide hne).choose_spec
  exact (hattach hbb').unique (hs.2 b' ⟨hbb', hz⟩ ▸ (hattach hs.1.1).choose_spec.1) hv

section GluedAux

variable {T₁ : SimpleGraph B} {T₂ : ∀ b : B, SimpleGraph (I b)}
  {attach : ∀ b₁ : B, B → I b₁ → Prop}

private lemma sym2_fst {x₁ x₂ y₁ y₂ : Σ c : B, I c}
    (h : s(x₁, x₂) ∈ ({s(y₁, y₂)} : Set _)) : s(x₁.1, x₂.1) = s(y₁.1, y₂.1) := by
  simpa using congrArg (Sym2.map Sigma.fst) (Set.mem_singleton_iff.mp h)

private theorem gProj (hattach : ∀ ⦃b₁ b₂ : B⦄, T₁.Adj b₁ b₂ → ∃! v : I b₁, attach b₁ b₂ v)
    {a c : Σ b : B, I b} (hac : T₁.Adj a.1 c.1) (ha : attach a.1 c.1 a.2) (hc : attach c.1 a.1 c.2)
    {x y : Σ b : B, I b} :
    ((gluedGraph T₁ T₂ attach).deleteEdges {s(a, c)}).Reachable x y →
    (T₁.deleteEdges {s(a.1, c.1)}).Reachable x.1 y.1 :=
  reachLift Sigma.fst fun u v huv ↦ by
    have ⟨h1, h2⟩ := deleteEdges_adj.mp huv
    rcases h1 with ⟨heq, _⟩ | ⟨hadj, hu, hv⟩
    · exact heq ▸ .refl _
    · refine Adj.reachable (deleteEdges_adj.mpr ⟨hadj, fun hm ↦ h2 ?_⟩)
      rcases a, c, u, v with ⟨⟨a₁, a₂⟩, ⟨c₁, c₂⟩, ⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩
      dsimp at hac ha hc hadj hu hv
      simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hm ⊢
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [(hattach hac).unique hu ha, (hattach hac.symm).unique hv hc]
      · simp [(hattach hac.symm).unique hu hc, (hattach hac).unique hv ha]

private theorem gRet (hT₁ : T₁.IsTree)
    (hattach : ∀ ⦃b₁ b₂ : B⦄, T₁.Adj b₁ b₂ → ∃! v : I b₁, attach b₁ b₂ v)
    {b : B} {u v : I b} {x y : Σ c : B, I c} :
    ((gluedGraph T₁ T₂ attach).deleteEdges {s(⟨b, u⟩, ⟨b, v⟩)}).Reachable x y →
    ((T₂ b).deleteEdges {s(u, v)}).Reachable
      (gluedRetract hT₁ hattach b x) (gluedRetract hT₁ hattach b y) :=
  reachLift (gluedRetract hT₁ hattach b) fun a c hac ↦ by
    have hr := @gluedRetract_eq_of_mem_treeSide B I T₁ hT₁ attach hattach
    have hcross {a c : Σ d, I d} (ha : a.1 = b) (hc : c.1 ≠ b)
        (h : (gluedGraph T₁ T₂ attach).Adj a c) :
        gluedRetract hT₁ hattach b a = gluedRetract hT₁ hattach b c := by
      cases a; dsimp at ha; subst ha
      have h' := (gluedGraph_adj_of_ne hc.symm).mp h
      rw [gluedRetract_same, hr h'.1 (self_mem_treeSide _ _ _) h'.2.1]
    have ⟨h1, h2⟩ := deleteEdges_adj.mp hac
    rcases eq_or_ne a.1 b with ha | ha <;> rcases eq_or_ne c.1 b with hc | hc
    · rcases a, c with ⟨⟨ba, va⟩, ⟨bc, vc⟩⟩; dsimp at ha hc; subst ha hc
      rw [gluedRetract_same, gluedRetract_same]
      exact Adj.reachable (deleteEdges_adj.mpr ⟨gluedGraph_adj_same.mp h1,
        fun hm ↦ h2 (by simpa using hm)⟩)
    · rw [hcross ha hc h1]
    · rw [(hcross hc ha h1.symm).symm]
    · have hb' := (hT₁.existsUnique_adj_treeSide ha).choose_spec.1
      obtain ⟨a₀, ha₀, -⟩ := hattach hb'.1
      rw [hr hb'.1 hb'.2 ha₀, hr hb'.1 (h1.elim (fun ⟨h, _⟩ ↦ h ▸ hb'.2) fun ⟨hadj, _⟩ ↦
        hb'.2.trans (Adj.reachable (deleteEdges_adj.mpr ⟨hadj, fun h ↦ by
          simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
            Prod.swap_prod_mk] at h
          grind⟩))) ha₀]

end GluedAux

theorem gluedGraph_isTree {T₁ : SimpleGraph B} (hT₁ : T₁.IsTree)
    {T₂ : ∀ b : B, SimpleGraph (I b)} (hT₂ : ∀ b, (T₂ b).IsTree)
    {attach : ∀ b₁ : B, B → I b₁ → Prop}
    (hattach : ∀ ⦃b₁ b₂ : B⦄, T₁.Adj b₁ b₂ → ∃! v : I b₁, attach b₁ b₂ v) :
    (gluedGraph T₁ T₂ attach).IsTree := by
  refine ⟨(connected_iff _).mpr ⟨fun x y ↦ ?_,
      let ⟨b₀⟩ := hT₁.1.nonempty; let ⟨v₀⟩ := (hT₂ b₀).1.nonempty; ⟨⟨b₀, v₀⟩⟩⟩, acyc ?_⟩
  · exact walkInd (G₂ := gluedGraph T₁ T₂ attach) Sigma.mk
      (fun b _ u v ↦ reachLift (G₂ := gluedGraph T₁ T₂ attach) (Sigma.mk b)
        (fun _ _ h ↦ Adj.reachable (.inl ⟨rfl, h⟩)) ((hT₂ b).1.preconnected u v))
      (fun _ _ _ h ↦ let ⟨a₁, h₁, _⟩ := hattach h; let ⟨a₂, h₂, _⟩ := hattach h.symm
        ⟨a₁, a₂, .inr ⟨h, h₁, h₂⟩⟩)
      (hT₁.1.preconnected x.1 y.1) x.2 y.2
  · rintro ⟨bx, vx⟩ ⟨by_, vy⟩ (⟨heq, hadj⟩ | ⟨hadj, hx, hy⟩) hreach
    · dsimp at heq hadj; subst heq
      exact (hT₂ bx).notMem_treeSide hadj (by simpa using gRet hT₁ hattach hreach)
    · exact hT₁.notMem_treeSide hadj (gProj hattach hadj hx hy hreach)

theorem gluedGraph_treeSide_inter {T₁ : SimpleGraph B}
    {T₂ : ∀ b : B, SimpleGraph (I b)} (hT₂ : ∀ b, (T₂ b).IsTree)
    {attach : ∀ b₁ : B, B → I b₁ → Prop}
    (hattach : ∀ ⦃b₁ b₂ : B⦄, T₁.Adj b₁ b₂ → ∃! v : I b₁, attach b₁ b₂ v)
    {x y : Σ b : B, I b} (hadj : T₁.Adj x.1 y.1)
    (hx : attach x.1 y.1 x.2) (hy : attach y.1 x.1 y.2) (z : Σ b : B, I b) :
    z ∈ treeSide (gluedGraph T₁ T₂ attach) x y ↔ z.1 ∈ treeSide T₁ x.1 y.1 :=
  ⟨gProj hattach hadj hx hy, fun hz ↦
    walkInd (G₂ := (gluedGraph T₁ T₂ attach).deleteEdges {s(x, y)}) Sigma.mk
      (fun b _ u v ↦ reachLift (Sigma.mk b) (fun _ _ h ↦ Adj.reachable
        ((deleteEdges_adj (G := gluedGraph T₁ T₂ attach)).mpr
          ⟨.inl ⟨rfl, h⟩, fun hm ↦ hadj.ne (by
            have := sym2_fst hm
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at this
            grind)⟩))
        ((hT₂ b).1.preconnected u v))
      (fun _ _ _ h ↦ have ⟨h1, h2⟩ := deleteEdges_adj.mp h
        let ⟨a₁, ha₁, _⟩ := hattach h1; let ⟨a₂, ha₂, _⟩ := hattach h1.symm
        ⟨a₁, a₂, (deleteEdges_adj (G := gluedGraph T₁ T₂ attach)).mpr
          ⟨.inr ⟨h1, ha₁, ha₂⟩, fun hm ↦ h2 (sym2_fst hm)⟩⟩)
      hz x.2 z.2⟩

theorem gluedGraph_treeSide_intra {T₁ : SimpleGraph B} (hT₁ : T₁.IsTree)
    {T₂ : ∀ b : B, SimpleGraph (I b)} (hT₂ : ∀ b, (T₂ b).IsTree)
    {attach : ∀ b₁ : B, B → I b₁ → Prop}
    (hattach : ∀ ⦃b₁ b₂ : B⦄, T₁.Adj b₁ b₂ → ∃! v : I b₁, attach b₁ b₂ v)
    {b : B} {u v : I b} (z : Σ c : B, I c) :
    z ∈ treeSide (gluedGraph T₁ T₂ attach) ⟨b, u⟩ ⟨b, v⟩ ↔
      gluedRetract hT₁ hattach b z ∈ treeSide (T₂ b) u v := by
  classical
  refine ⟨fun hz ↦ by simpa using gRet hT₁ hattach hz, fun h ↦ ?_⟩
  refine (reachLift (G₂ := (gluedGraph T₁ T₂ attach).deleteEdges {s(⟨b, u⟩, ⟨b, v⟩)})
    (Sigma.mk b) (fun _ _ h ↦ have ⟨h1, h2⟩ := deleteEdges_adj.mp h
      Adj.reachable (deleteEdges_adj.mpr ⟨.inl ⟨rfl, h1⟩, fun hm ↦ h2 (by simpa using hm)⟩))
    h).trans ?_
  by_cases hzb : z.1 = b
  · cases z; dsimp at hzb; subst hzb; rw [gluedRetract_same]
  · obtain ⟨b', ⟨hbb', hside⟩, -⟩ := hT₁.existsUnique_adj_treeSide hzb
    obtain ⟨a, ha, -⟩ := hattach hbb'; obtain ⟨a', ha', -⟩ := hattach hbb'.symm
    rw [gluedRetract_eq_of_mem_treeSide hT₁ hattach hbb' hside ha]
    have hfst {x₁ x₂ : Σ c, I c} (h : s(x₁, x₂) ∈ ({s(⟨b, u⟩, ⟨b, v⟩)} : Set _)) :
        x₁.1 = b ∧ x₂.1 = b := by simpa using sym2_fst h
    have hne {w} (hw : w ∈ treeSide T₁ b' b) : w ≠ b :=
      fun h ↦ hT₁.notMem_treeSide hbb'.symm (h ▸ hw)
    exact (Adj.reachable ((deleteEdges_adj (G := gluedGraph T₁ T₂ attach)).mpr
      ⟨.inr ⟨hbb', ha, ha'⟩, fun hm ↦ hbb'.ne (hfst hm).2.symm⟩)).trans
      (walkInd (G₂ := (gluedGraph T₁ T₂ attach).deleteEdges {s(⟨b, u⟩, ⟨b, v⟩)}) Sigma.mk
        (fun w hw u₁ u₂ ↦ reachLift (Sigma.mk w) (fun _ _ h ↦ Adj.reachable
          ((deleteEdges_adj (G := gluedGraph T₁ T₂ attach)).mpr
            ⟨.inl ⟨rfl, h⟩, fun hm ↦ hne hw (hfst hm).1⟩)) ((hT₂ w).1.preconnected u₁ u₂))
        (fun _ _ hw h ↦ have h1 := (deleteEdges_adj.mp h).1
          let ⟨a₁, h₁, _⟩ := hattach h1; let ⟨a₂, h₂, _⟩ := hattach h1.symm
          ⟨a₁, a₂, (deleteEdges_adj (G := gluedGraph T₁ T₂ attach)).mpr
            ⟨.inr ⟨h1, h₁, h₂⟩, fun hm ↦ hne hw (hfst hm).1⟩⟩)
        hside a' z.2)

theorem gluedGraph_isTreeDecomposition {G : SimpleGraph V} {T₁ : SimpleGraph B}
    {Y : B → Set V} (hTD₁ : G.IsTreeDecomposition T₁ Y)
    {T₂ : ∀ b : B, SimpleGraph (I b)} (hT₂ : ∀ b, (T₂ b).IsTree)
    {attach : ∀ b₁ : B, B → I b₁ → Prop}
    (hattach : ∀ ⦃b₁ b₂ : B⦄, T₁.Adj b₁ b₂ → ∃! v : I b₁, attach b₁ b₂ v)
    {X₂ : ∀ b : B, I b → Set V}
    (hsub : ∀ b t, X₂ b t ⊆ Y b)
    (hcov : ∀ b, (⋃ t, X₂ b t) = Y b)
    (hedge : ∀ b ⦃u v : V⦄, u ∈ Y b → v ∈ Y b → G.Adj u v → ∃ t, u ∈ X₂ b t ∧ v ∈ X₂ b t)
    (hfib : ∀ b v, ((T₂ b).induce {t | v ∈ X₂ b t}).Preconnected)
    (hattach_bag : ∀ ⦃b₁ b₂ : B⦄, T₁.Adj b₁ b₂ → ∀ ⦃t₁ : I b₁⦄, attach b₁ b₂ t₁ →
      Y b₁ ∩ Y b₂ ⊆ X₂ b₁ t₁) :
    G.IsTreeDecomposition (gluedGraph T₁ T₂ attach) (fun z ↦ X₂ z.1 z.2) := by
  refine ⟨gluedGraph_isTree hTD₁.isTree hT₂ hattach, ?_,
    fun _ _ h ↦ let ⟨b, hu, hv⟩ := hTD₁.exists_bag_of_adj h
      let ⟨t, h1, h2⟩ := hedge b hu hv h; ⟨⟨b, t⟩, h1, h2⟩, ?_⟩
  · ext v; obtain ⟨b, hb⟩ := hTD₁.exists_mem_of_vertex v
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp ((hcov b).symm ▸ hb)
    simpa using ⟨b, t, ht⟩
  · intro v ⟨⟨b₁, t₁⟩, h₁⟩ ⟨⟨b₂, t₂⟩, h₂⟩
    let S : Set (Σ c, I c) := {z | v ∈ X₂ z.1 z.2}
    let F := (gluedGraph T₁ T₂ attach).induce S
    exact walkInd (G₂ := F) (fun (b : {b | v ∈ Y b}) (t : {t : I b.1 | v ∈ X₂ b.1 t}) ↦
        ⟨⟨b.1, t.1⟩, t.2⟩)
      (fun b _ u w ↦ reachLift (G₂ := F) (fun t : {t | v ∈ X₂ b.1 t} ↦ ⟨⟨b.1, t.1⟩, t.2⟩)
        (fun _ _ h ↦ Adj.reachable (.inl ⟨rfl, h⟩)) (hfib b.1 v u w))
      (fun b c _ hbc ↦ let ⟨a₁, h₁, _⟩ := hattach hbc; let ⟨a₂, h₂, _⟩ := hattach hbc.symm
        ⟨⟨a₁, hattach_bag hbc h₁ ⟨b.2, c.2⟩⟩, ⟨a₂, hattach_bag hbc.symm h₂ ⟨c.2, b.2⟩⟩,
          .inr ⟨hbc, h₁, h₂⟩⟩)
      (hTD₁.preconnected_fiber v ⟨b₁, hsub b₁ t₁ h₁⟩ ⟨b₂, hsub b₂ t₂ h₂⟩) ⟨t₁, h₁⟩ ⟨t₂, h₂⟩

theorem gluedGraph_edgeSep_inter {T₁ : SimpleGraph B}
    {T₂ : ∀ b : B, SimpleGraph (I b)} (hT₂ : ∀ b, (T₂ b).IsTree)
    {attach : ∀ b₁ : B, B → I b₁ → Prop}
    (hattach : ∀ ⦃b₁ b₂ : B⦄, T₁.Adj b₁ b₂ → ∃! v : I b₁, attach b₁ b₂ v)
    {Y : B → Set V} {X₂ : ∀ b : B, I b → Set V} (hcov : ∀ b, (⋃ t, X₂ b t) = Y b)
    {x y : Σ b : B, I b} (hadj : T₁.Adj x.1 y.1)
    (hx : attach x.1 y.1 x.2) (hy : attach y.1 x.1 y.2) :
    edgeSep (gluedGraph T₁ T₂ attach) (fun z ↦ X₂ z.1 z.2) x y = edgeSep T₁ Y x.1 y.1 := by
  have hs {a c : Σ b : B, I b} (hac : T₁.Adj a.1 c.1) (ha : attach a.1 c.1 a.2)
      (hc : attach c.1 a.1 c.2) :
      (⋃ z ∈ treeSide (gluedGraph T₁ T₂ attach) a c, X₂ z.1 z.2) =
        ⋃ b ∈ treeSide T₁ a.1 c.1, Y b := by
    ext v; simp only [Set.mem_iUnion, exists_prop, gluedGraph_treeSide_inter hT₂ hattach hac ha hc]
    exact ⟨fun ⟨⟨b, t⟩, hb, hv⟩ ↦ ⟨b, hb, (hcov b) ▸ Set.mem_iUnion.mpr ⟨t, hv⟩⟩,
      fun ⟨b, hb, hv⟩ ↦ let ⟨t, ht⟩ := Set.mem_iUnion.mp ((hcov b).symm ▸ hv); ⟨⟨b, t⟩, hb, ht⟩⟩
  exact Prod.ext (hs hadj hx hy) (hs hadj.symm hy hx)

theorem gluedGraph_edgeSep_intra_inter_fst {G : SimpleGraph V} {T₁ : SimpleGraph B}
    {Y : B → Set V} (hTD₁ : G.IsTreeDecomposition T₁ Y)
    {T₂ : ∀ b : B, SimpleGraph (I b)} (hT₂ : ∀ b, (T₂ b).IsTree)
    {attach : ∀ b₁ : B, B → I b₁ → Prop}
    (hattach : ∀ ⦃b₁ b₂ : B⦄, T₁.Adj b₁ b₂ → ∃! v : I b₁, attach b₁ b₂ v)
    {X₂ : ∀ b : B, I b → Set V}
    (hsub : ∀ b t, X₂ b t ⊆ Y b)
    (hattach_bag : ∀ ⦃b₁ b₂ : B⦄, T₁.Adj b₁ b₂ → ∀ ⦃t₁ : I b₁⦄, attach b₁ b₂ t₁ →
      Y b₁ ∩ Y b₂ ⊆ X₂ b₁ t₁)
    {b : B} {u v : I b} :
    (edgeSep (gluedGraph T₁ T₂ attach) (fun z ↦ X₂ z.1 z.2) ⟨b, u⟩ ⟨b, v⟩).1 ∩ Y b =
      (edgeSep (T₂ b) (X₂ b) u v).1 := by
  classical
  ext w; simp only [Set.mem_inter_iff, edgeSep_fst, Set.mem_iUnion, exists_prop,
    gluedGraph_treeSide_intra hTD₁.isTree hT₂ hattach]
  refine ⟨fun ⟨⟨⟨c, t⟩, hret, hwt⟩, hwb⟩ ↦ ?_,
    fun ⟨t, ht, hwt⟩ ↦ ⟨⟨⟨b, t⟩, by simpa using ht, hwt⟩, hsub b t hwt⟩⟩
  by_cases hcb : c = b
  · subst hcb; exact ⟨t, by simpa using hret, hwt⟩
  · obtain ⟨b', ⟨hbb', hcb'⟩, -⟩ := hTD₁.isTree.existsUnique_adj_treeSide hcb
    obtain ⟨a, ha, -⟩ := hattach hbb'
    rw [gluedRetract_eq_of_mem_treeSide hTD₁.isTree hattach hbb' hcb' ha] at hret
    exact ⟨a, hret, hattach_bag hbb' ha (by
      rw [← hTD₁.edgeSep_inter_eq hbb']
      exact ⟨Set.mem_biUnion (self_mem_treeSide _ _ _) hwb, Set.mem_biUnion hcb' (hsub c t hwt)⟩)⟩

end GluedTree

end SimpleGraph
