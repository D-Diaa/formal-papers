module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Tangles

/-! # Nested Separation Tree-Sets and Canonical Tree Decompositions -/

@[expose] public section

namespace SimpleGraph

section SeparationOrder

variable {V W : Type*}

/-- Partial order on oriented graph separations: `(A, B) ≤ (C, D)` iff `A ⊆ C ∧ D ⊆ B`. -/
def SepLe (s t : Set V × Set V) : Prop := s.1 ⊆ t.1 ∧ t.2 ⊆ s.2

@[simp, grind =]
lemma sepLe_iff {s t : Set V × Set V} : SepLe s t ↔ s.1 ⊆ t.1 ∧ t.2 ⊆ s.2 := Iff.rfl

/-- Strict partial order on oriented graph separations. -/
def SepLt (s t : Set V × Set V) : Prop := SepLe s t ∧ s ≠ t

@[simp, grind =]
lemma sepLt_iff {s t : Set V × Set V} : SepLt s t ↔ SepLe s t ∧ s ≠ t := Iff.rfl

/-- Two separations are nested if some orientations are comparable under `SepLe`. -/
def SepNested (s t : Set V × Set V) : Prop :=
  SepLe s t ∨ SepLe s t.swap ∨ SepLe s.swap t ∨ SepLe s.swap t.swap

@[simp, grind =]
lemma sepNested_iff {s t : Set V × Set V} :
    SepNested s t ↔ SepLe s t ∨ SepLe s t.swap ∨ SepLe s.swap t ∨ SepLe s.swap t.swap := Iff.rfl

/-- Transport of an oriented separation along a bijection. -/
def mapSep (e : V ≃ W) (s : Set V × Set V) : Set W × Set W := (e '' s.1, e '' s.2)

@[simp, grind =]
lemma mapSep_fst (e : V ≃ W) (s : Set V × Set V) : (mapSep e s).1 = e '' s.1 := rfl

@[simp, grind =]
lemma mapSep_snd (e : V ≃ W) (s : Set V × Set V) : (mapSep e s).2 = e '' s.2 := rfl

@[simp]
lemma mapSep_swap (e : V ≃ W) (s : Set V × Set V) : mapSep e s.swap = (mapSep e s).swap := rfl

@[simp]
lemma mapSep_refl (s : Set V × Set V) : mapSep (Equiv.refl V) s = s := by simp [mapSep]

lemma mapSep_trans {U : Type*} (e₁ : V ≃ W) (e₂ : W ≃ U) (s : Set V × Set V) :
    mapSep (e₁.trans e₂) s = mapSep e₂ (mapSep e₁ s) := by simp [mapSep, Set.image_image]

lemma mapSep_symm_apply (e : V ≃ W) (s : Set V × Set V) :
    mapSep e.symm (mapSep e s) = s := by simp [← mapSep_trans]

lemma mapSep_apply_symm (e : V ≃ W) (s : Set W × Set W) :
    mapSep e (mapSep e.symm s) = s := by simp [← mapSep_trans]

lemma mapSep_injective (e : V ≃ W) : Function.Injective (mapSep e) :=
  Function.LeftInverse.injective (mapSep_symm_apply e)

lemma mapSep_surjective (e : V ≃ W) : Function.Surjective (mapSep e) :=
  Function.RightInverse.surjective (mapSep_apply_symm e)

lemma SepLe.refl (s : Set V × Set V) : SepLe s s := ⟨Set.Subset.rfl, Set.Subset.rfl⟩

lemma SepLe.trans {r s t : Set V × Set V} (h1 : SepLe r s) (h2 : SepLe s t) : SepLe r t :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

lemma SepLe.antisymm {s t : Set V × Set V} (h1 : SepLe s t) (h2 : SepLe t s) : s = t :=
  Prod.ext (h1.1.antisymm h2.1) (h2.2.antisymm h1.2)

lemma SepLe.swap {s t : Set V × Set V} (h : SepLe s t) : SepLe t.swap s.swap := ⟨h.2, h.1⟩

lemma SepLt.swap {s t : Set V × Set V} (h : SepLt s t) : SepLt t.swap s.swap :=
  ⟨h.1.swap, fun heq ↦ h.2 (Prod.swap_injective heq).symm⟩

lemma SepLe.trans_lt {r s t : Set V × Set V} (h1 : SepLe r s) (h2 : SepLt s t) : SepLt r t :=
  ⟨h1.trans h2.1, fun heq ↦ h2.2 (h2.1.antisymm (heq ▸ h1))⟩

lemma SepNested.symm {s t : Set V × Set V} (h : SepNested s t) : SepNested t s := by grind

lemma SepNested.swap_left {s t : Set V × Set V} (h : SepNested s t) : SepNested s.swap t := by grind

lemma SepNested.swap_right {s t : Set V × Set V} (h : SepNested s t) : SepNested s t.swap :=
  (h.symm.swap_left).symm

lemma sepLe_mapSep_iff (e : V ≃ W) {s t : Set V × Set V} :
    SepLe (mapSep e s) (mapSep e t) ↔ SepLe s t := by
  simp only [sepLe_iff, mapSep_fst, mapSep_snd, Set.image_subset_image_iff e.injective]

lemma sepNested_mapSep_iff (e : V ≃ W) {s t : Set V × Set V} :
    SepNested (mapSep e s) (mapSep e t) ↔ SepNested s t := by
  simp only [sepNested_iff, ← mapSep_swap, sepLe_mapSep_iff]

lemma IsTightSeparation.sdiff_nonempty_left {G : SimpleGraph V} {A B : Set V}
    (h : G.IsTightSeparation A B) : (A \ B).Nonempty := by
  obtain ⟨-, C₁, -, hC₁, -⟩ := h; exact C₁.nonempty.mono hC₁

lemma IsTightSeparation.not_sepLe_swap {G : SimpleGraph V} {s : Set V × Set V}
    (h : G.IsTightSeparation s.1 s.2) : ¬ SepLe s s.swap := fun hle ↦
  let ⟨_, hu⟩ := h.sdiff_nonempty_left; hu.2 (hle.1 hu.1)

theorem IsSeparation.mapIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {A B : Set V} (h : G.IsSeparation A B) : H.IsSeparation (e '' A) (e '' B) :=
  ⟨by rw [← Set.image_union, h.1, Set.image_univ_of_surjective e.surjective],
    by rintro _ ⟨⟨u, hu, rfl⟩, huB⟩ _ ⟨⟨v, hv, rfl⟩, hvA⟩ hadj
       exact h.2 ⟨hu, by simpa using huB⟩ ⟨hv, by simpa using hvA⟩ (e.map_rel_iff.mp hadj)⟩

theorem IsTightSeparation.mapIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {A B : Set V} (h : G.IsTightSeparation A B) : H.IsTightSeparation (e '' A) (e '' B) := by
  obtain ⟨hsep, C₁, C₂, h1, h2, hn1, hn2⟩ := h
  let hiso : G.induce (A ∩ B)ᶜ ≃g H.induce ((e '' A) ∩ (e '' B))ᶜ :=
    { toFun x := ⟨e x.1, by simpa using x.2⟩
      invFun y := ⟨e.symm y.1, fun hx ↦ y.2 ⟨⟨_, hx.1, e.apply_symm_apply _⟩,
        ⟨_, hx.2, e.apply_symm_apply _⟩⟩⟩
      left_inv x := Subtype.ext (e.symm_apply_apply _)
      right_inv y := Subtype.ext (e.apply_symm_apply _)
      map_rel_iff' := e.map_rel_iff }
  have hsub {C : G.ComponentCompl (A ∩ B)} {S T : Set V} (hC : (C : Set V) ⊆ S \ T) :
      (C.map hiso.toHom : Set W) ⊆ e '' S \ e '' T := fun y ⟨hy, heq⟩ ↦ by
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx' : x ∈ (A ∩ B)ᶜ := fun ⟨ha, hb⟩ ↦ hy ⟨⟨_, ha, rfl⟩, ⟨_, hb, rfl⟩⟩
    have hx := hC ⟨hx', hiso.connectedComponentEquiv.injective (by
      change (G.componentComplMk _).map hiso.toHom = C.map hiso.toHom
      rw [← heq]; exact ConnectedComponent.map_mk hiso.toHom ⟨x, hx'⟩)⟩
    simpa using hx
  have hadj {C : G.ComponentCompl (A ∩ B)} (hn : ∀ x ∈ A ∩ B, ∃ u ∈ C, G.Adj x u) :
      ∀ s ∈ (e '' A) ∩ (e '' B), ∃ u ∈ C.map hiso.toHom, H.Adj s u := fun y hy ↦ by
    obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨u, ⟨hu, hcu⟩, huv⟩ := hn x (by simpa using hy)
    exact ⟨e u, ⟨(hiso ⟨u, hu⟩).2, hcu ▸ (ConnectedComponent.map_mk hiso.toHom ⟨u, hu⟩).symm⟩,
      e.map_rel_iff.mpr huv⟩
  exact ⟨hsep.mapIso e, C₁.map hiso.toHom, C₂.map hiso.toHom, hsub h1, hsub h2, hadj hn1, hadj hn2⟩

theorem finite_mem_inter_of_finite_between {G : SimpleGraph V} [G.LocallyFinite]
    {N : Set (Set V × Set V)}
    (htight : ∀ s ∈ N, G.IsTightSeparation s.1 s.2)
    (hfin : ∀ u v : V, {s ∈ N | u ∈ s.1 \ s.2 ∧ v ∈ s.2 \ s.1}.Finite)
    (v : V) : {s ∈ N | v ∈ s.1 ∩ s.2}.Finite :=
  ((G.neighborFinset v).finite_toSet.biUnion fun u _ ↦
    (G.neighborFinset v).finite_toSet.biUnion fun w _ ↦ hfin u w).subset fun s ⟨hsN, hv⟩ ↦ by
      obtain ⟨-, _, _, h1, h2, hn1, hn2⟩ := htight s hsN
      obtain ⟨u, hu, huv⟩ := hn1 v hv; obtain ⟨w, hw, hwv⟩ := hn2 v hv
      exact Set.mem_iUnion₂.mpr ⟨u, by simpa, Set.mem_iUnion₂.mpr ⟨w, by simpa, hsN, h1 hu, h2 hw⟩⟩

end SeparationOrder

section NestedTreeSet

variable {V : Type*}

/-- Nested tree-set of tight separations. -/
def IsNestedTreeSet (G : SimpleGraph V) (N : Set (Set V × Set V)) : Prop :=
  (∀ s ∈ N, G.IsTightSeparation s.1 s.2) ∧
  (∀ s ∈ N, s.swap ∈ N) ∧
  (∀ s ∈ N, ∀ t ∈ N, SepNested s t) ∧
  (∀ u v : V, {s ∈ N | u ∈ s.1 \ s.2 ∧ v ∈ s.2 \ s.1}.Finite) ∧
  (∀ v : V, {s ∈ N | v ∈ s.1 ∩ s.2}.Finite)

@[simp, grind =]
lemma isNestedTreeSet_iff {G : SimpleGraph V} {N : Set (Set V × Set V)} :
    G.IsNestedTreeSet N ↔
      (∀ s ∈ N, G.IsTightSeparation s.1 s.2) ∧
      (∀ s ∈ N, s.swap ∈ N) ∧
      (∀ s ∈ N, ∀ t ∈ N, SepNested s t) ∧
      (∀ u v : V, {s ∈ N | u ∈ s.1 \ s.2 ∧ v ∈ s.2 \ s.1}.Finite) ∧
      (∀ v : V, {s ∈ N | v ∈ s.1 ∩ s.2}.Finite) := Iff.rfl

/-- Consistent downward-closed locally finite orientation of `N`. -/
def IsVertexOrientation (N : Set (Set V × Set V)) (O : Set (Set V × Set V)) : Prop :=
  O ⊆ N ∧
  (∀ s ∈ N, s ∈ O ↔ s.swap ∉ O) ∧
  (∀ s ∈ N, ∀ t ∈ O, SepLe s t → s ∈ O) ∧
  (∀ v : V, {s ∈ O | v ∈ s.1 \ s.2}.Finite)

@[simp, grind =]
lemma isVertexOrientation_iff {N O : Set (Set V × Set V)} :
    IsVertexOrientation N O ↔
      O ⊆ N ∧
      (∀ s ∈ N, s ∈ O ↔ s.swap ∉ O) ∧
      (∀ s ∈ N, ∀ t ∈ O, SepLe s t → s ∈ O) ∧
      (∀ v : V, {s ∈ O | v ∈ s.1 \ s.2}.Finite) := Iff.rfl

/-- Vertex type of the canonical tree of `N`. -/
abbrev TreeSetVertex (N : Set (Set V × Set V)) : Type _ :=
  {O : Set (Set V × Set V) // IsVertexOrientation N O}

lemma TreeSetVertex.swap_mem_of_notMem {N : Set (Set V × Set V)} (O : TreeSetVertex N)
    {s : Set V × Set V} (hsN : s ∈ N) (hsO : s ∉ O.1) : s.swap ∈ O.1 :=
  not_not.mp ((O.2.2.1 s hsN).not.mp hsO)

lemma TreeSetVertex.eq_of_subset {N : Set (Set V × Set V)} {O₁ O₂ : TreeSetVertex N}
    (h : O₁.1 ⊆ O₂.1) : O₁ = O₂ :=
  Subtype.ext (h.antisymm fun s hs₂ ↦ by_contra fun hs₁ ↦
    (O₂.2.2.1 s (O₂.2.1 hs₂)).mp hs₂ (h (O₁.swap_mem_of_notMem (O₂.2.1 hs₂) hs₁)))

lemma TreeSetVertex.sdiff_swap {N : Set (Set V × Set V)} {O₁ O₂ : TreeSetVertex N}
    {s : Set V × Set V} (hsN : s ∈ N) (hdiff : O₁.1 \ O₂.1 = {s}) :
    O₂.1 \ O₁.1 = {s.swap} := by
  have hs : s ∈ O₁.1 \ O₂.1 := hdiff ▸ Set.mem_singleton s
  ext t
  refine ⟨fun ⟨ht₂, ht₁⟩ ↦ ?_, fun h ↦ h ▸ ⟨O₂.swap_mem_of_notMem hsN hs.2,
    fun h₁ ↦ (O₁.2.2.1 s hsN).mp hs.1 h₁⟩⟩
  have hsw : t.swap ∈ O₁.1 \ O₂.1 :=
    ⟨O₁.swap_mem_of_notMem (O₂.2.1 ht₂) ht₁, (O₂.2.2.1 t (O₂.2.1 ht₂)).mp ht₂⟩
  rw [hdiff] at hsw; grind

/-- Canonical tree graph on vertex orientations of `N`. -/
def treeSetGraph (N : Set (Set V × Set V)) : SimpleGraph (TreeSetVertex N) where
  Adj O₁ O₂ := ∃ s ∈ N, O₁.1 \ O₂.1 = {s}
  symm := ⟨fun _ O₂ ⟨s, hsN, h⟩ ↦
    ⟨s.swap, O₂.2.1 (O₂.swap_mem_of_notMem hsN (h ▸ Set.mem_singleton s).2),
      TreeSetVertex.sdiff_swap hsN h⟩⟩
  loopless := ⟨fun O ⟨s, _, h⟩ ↦
    let hs : s ∈ O.1 \ O.1 := h ▸ Set.mem_singleton s; hs.2 hs.1⟩

@[simp, grind =]
lemma treeSetGraph_adj_iff {N : Set (Set V × Set V)} {O₁ O₂ : TreeSetVertex N} :
    (treeSetGraph N).Adj O₁ O₂ ↔ ∃ s ∈ N, O₁.1 \ O₂.1 = {s} := Iff.rfl

/-- Bag of a vertex orientation `O`. -/
def treeSetBag (N : Set (Set V × Set V)) (O : TreeSetVertex N) : Set V :=
  ⋂ s ∈ O.1, s.2

@[simp, grind =]
lemma mem_treeSetBag_iff {N : Set (Set V × Set V)} {O : TreeSetVertex N} {v : V} :
    v ∈ treeSetBag N O ↔ ∀ s ∈ O.1, v ∈ s.2 := by
  simp [treeSetBag]

namespace IsNestedTreeSet

variable {G : SimpleGraph V} {N : Set (Set V × Set V)}

lemma exists_walk_subset_union (hN : G.IsNestedTreeSet N) (hconn : G.Connected)
    (O₁ O₂ : TreeSetVertex N) :
    ∃ p : (treeSetGraph N).Walk O₁ O₂, ∀ O ∈ p.support, O.1 ⊆ O₁.1 ∪ O₂.1 := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have hfin (A : TreeSetVertex N) : (A.1 \ O₂.1).Finite :=
    (((A.2.2.2.2 v₀).union ((O₂.2.2.2.2 v₀).image Prod.swap)).union (hN.2.2.2.2 v₀)).subset
      fun s ⟨hs1, hs2⟩ ↦ by
        have hsN := A.2.1 hs1
        by_cases h1 : v₀ ∈ s.1
        · by_cases h2 : v₀ ∈ s.2
          · exact .inr ⟨hsN, h1, h2⟩
          · exact .inl (.inl ⟨hs1, h1, h2⟩)
        · exact .inl (.inr ⟨s.swap, ⟨O₂.swap_mem_of_notMem hsN hs2,
            ((hN.1 s hsN).1.1.symm ▸ Set.mem_univ v₀).resolve_left h1, h1⟩, by simp⟩)
  induction hcard : (O₁.1 \ O₂.1).ncard generalizing O₁ with
  | zero =>
    obtain rfl := TreeSetVertex.eq_of_subset (Set.sdiff_eq_empty.mp
      ((Set.ncard_eq_zero (hs := hfin O₁)).mp hcard))
    exact ⟨.nil, fun O hO ↦ (List.mem_singleton.mp hO) ▸ Set.subset_union_left⟩
  | succ n ih =>
    obtain ⟨s, hs, hsmax⟩ :=
      @Set.Finite.exists_maximal _ ⟨SepLe⟩ ⟨@SepLe.trans _⟩ _ (hfin O₁)
        (Set.nonempty_of_ncard_ne_zero (by omega))
    have hsN := O₁.2.1 hs.1; have hsw2 := O₂.swap_mem_of_notMem hsN hs.2
    have hne : s ≠ s.swap := fun heq ↦ (hN.1 s hsN).not_sepLe_swap (heq ▸ SepLe.refl s)
    have hmax {t} (ht : t ∈ O₁.1) (hst : SepLe s t) : t = s :=
      SepLe.antisymm (hsmax ⟨ht, fun ht2 ↦ hs.2 (O₂.2.2.2.1 s hsN t ht2 hst)⟩ hst) hst
    let O' : Set (Set V × Set V) := insert s.swap (O₁.1 \ {s})
    have hO' : IsVertexOrientation N O' := by
      refine ⟨Set.insert_subset (hN.2.1 s hsN) (Set.sdiff_subset.trans O₁.2.1),
        fun t htN ↦ by have := O₁.2.2.1 t htN; grind,
        fun r hrN t htO' hrt ↦ ?_, fun v ↦ ((O₁.2.2.2.2 v).insert s.swap).subset
          fun t ⟨ht, hv⟩ ↦ ht.imp id fun h ↦ ⟨h.1, hv⟩⟩
      rcases htO' with rfl | ⟨htO, hts⟩
      · rcases eq_or_ne r s.swap with rfl | h
        · exact .inl rfl
        · refine .inr ⟨(O₁.2.2.1 r hrN).mpr fun hrsw ↦ h (Prod.swap_injective
            (by simp [hmax hrsw (by simpa using hrt.swap)])),
            fun hrs ↦ (hN.1 r hrN).not_sepLe_swap (hrs ▸ hrt)⟩
      · exact .inr ⟨O₁.2.2.2.1 r hrN t htO hrt, fun hrs ↦ hts (hmax htO (hrs ▸ hrt))⟩
    obtain ⟨q, hq⟩ := ih ⟨O', hO'⟩ (by
      rw [show O' \ O₂.1 = (O₁.1 \ O₂.1) \ {s} from Set.ext fun t ↦ by grind,
        Set.ncard_sdiff_singleton_of_mem hs, hcard]; omega)
    refine ⟨Walk.cons ⟨s, hsN, Set.ext fun t ↦ by grind⟩ q, fun O hO ↦ ?_⟩
    rcases List.mem_cons.mp hO with rfl | hOq
    · exact Set.subset_union_left
    · exact (hq O hOq).trans (Set.union_subset
        (Set.insert_subset (.inr hsw2) (Set.sdiff_subset.trans Set.subset_union_left))
        Set.subset_union_right)

lemma eq_of_sdiff_eq_singleton (hN : G.IsNestedTreeSet N)
    {O₁ O₂ P₁ P₂ : TreeSetVertex N} {s : Set V × Set V} (hsN : s ∈ N)
    (h1 : O₁.1 \ O₂.1 = {s}) (h2 : P₁.1 \ P₂.1 = {s}) : O₁ = P₁ ∧ O₂ = P₂ := by
  have hmax {A B : TreeSetVertex N} (hAB : A.1 \ B.1 = {s}) {t} (ht : t ∈ A.1) (hst : SepLe s t) :
      t = s := by_contra fun hne ↦ (hAB ▸ Set.mem_singleton s).2
    (B.2.2.2.1 s hsN t (by_contra fun htB ↦ hne (Set.mem_singleton_iff.mp (hAB ▸ ⟨ht, htB⟩))) hst)
  have hsO₁ : s ∈ O₁.1 := (h1 ▸ Set.mem_singleton s).1
  have hsP₁ : s ∈ P₁.1 := (h2 ▸ Set.mem_singleton s).1
  have hO₁P₁ : O₁ = P₁ := TreeSetVertex.eq_of_subset fun r hrO₁ ↦ by_contra fun hrP₁ ↦ by
    have hrN := O₁.2.1 hrO₁
    rcases hN.2.2.1 r hrN s hsN with h | h | h | h
    · exact hrP₁ (P₁.2.2.2.1 r hrN s hsP₁ h)
    · exact (O₁.2.2.1 s hsN).mp hsO₁ ((Prod.swap_injective (by
        simpa using hmax h2 (P₁.swap_mem_of_notMem hrN hrP₁) (by simpa using h.swap))) ▸ hrO₁)
    · exact (O₁.2.2.1 r hrN).mp hrO₁ (O₁.2.2.2.1 r.swap (hN.2.1 r hrN) s hsO₁ h)
    · exact hrP₁ (hmax h1 hrO₁ (by simpa using h.swap) ▸ hsP₁)
  subst hO₁P₁
  refine ⟨rfl, Subtype.ext <| Set.ext fun r ↦ ?_⟩
  have := congrArg (r ∈ ·) (h1.trans h2.symm)
  have := congrArg (r ∈ ·)
    ((TreeSetVertex.sdiff_swap hsN h1).trans (TreeSetVertex.sdiff_swap hsN h2).symm)
  grind

lemma exists_vertexOrientation_of_eq_or_adj (hN : G.IsNestedTreeSet N)
    {u v : V} (huv : u = v ∨ G.Adj u v) :
    ∃ O : TreeSetVertex N, u ∈ treeSetBag N O ∧ v ∈ treeSetBag N O := by
  suffices ∃ O ⊆ N, (∀ s ∈ N, s ∈ O ↔ s.swap ∉ O) ∧ (∀ s ∈ N, ∀ t ∈ O, SepLe s t → s ∈ O) ∧
      ∀ s ∈ O, u ∈ s.2 ∧ v ∈ s.2 by
    obtain ⟨O, hsub, h1, h2, huvO⟩ := this
    exact ⟨⟨O, hsub, h1, h2, fun w ↦ ((hN.2.2.2.1 w u).union (hN.2.2.2.2 u)).subset
      fun s ⟨hsO, hw⟩ ↦ by
        by_cases h : u ∈ s.1
        · exact .inr ⟨hsub hsO, h, (huvO s hsO).1⟩
        · exact .inl ⟨hsub hsO, hw, (huvO s hsO).1, h⟩⟩,
      mem_treeSetBag_iff.mpr fun s hs ↦ (huvO s hs).1,
      mem_treeSetBag_iff.mpr fun s hs ↦ (huvO s hs).2⟩
  by_cases hex : ∃ s ∈ N, u ∈ s.1 ∩ s.2 ∧ v ∈ s.1 ∩ s.2
  · obtain ⟨s, hsN, hu, hv⟩ := hex
    have htight := hN.1 s hsN
    refine ⟨{r ∈ N | SepLe r s ∨ SepLt r s.swap}, fun _ h ↦ h.1, fun r hrN ↦ ⟨?_, ?_⟩,
      fun a haN _ ⟨_, hb⟩ hab ↦ ⟨haN, hb.imp hab.trans hab.trans_lt⟩,
      fun _ ⟨_, h⟩ ↦ h.elim (fun h ↦ ⟨h.2 hu.2, h.2 hv.2⟩) (fun h ↦ ⟨h.1.2 hu.1, h.1.2 hv.1⟩)⟩
    · rintro ⟨-, hrs | hrsw⟩ ⟨-, hsws | hswsw⟩
      · let ⟨_, hx⟩ := htight.symm.sdiff_nonempty_left; exact hx.2 (hrs.1 (hsws.2 hx.1))
      · exact hswsw.2 (hswsw.1.antisymm hrs.swap)
      · exact hrsw.2 (hrsw.1.antisymm (by simpa using hsws.swap))
      · let ⟨_, hx⟩ := htight.sdiff_nonempty_left; exact hx.2 (hrsw.1.1 (hswsw.1.2 hx.1))
    · have := hN.2.2.1 r hrN s hsN; have := hN.2.1 r hrN; grind
  · let P₀ : Set (Set V × Set V) := {s ∈ N | ¬ (u ∈ s.1 ∧ v ∈ s.1)}
    have hP₀ : ∀ s ∈ P₀, u ∈ s.2 ∧ v ∈ s.2 := fun s ⟨hsN, hnot⟩ ↦ by
      have hsep := (hN.1 s hsN).1
      have hu : u ∈ s.1 ∪ s.2 := hsep.1.symm ▸ Set.mem_univ u
      have hv : v ∈ s.1 ∪ s.2 := hsep.1.symm ▸ Set.mem_univ v
      rcases huv with rfl | hadj
      · grind
      · have := @hsep.2 u; have := @hsep.2 v; grind [hadj.symm]
    exact ⟨P₀, fun _ h ↦ h.1, fun s hsN ↦ ⟨fun hs hsw ↦ hsw.2 (hP₀ s hs), fun hsw ↦ ⟨hsN,
      fun h1 ↦ by
        have h2 : u ∈ s.2 ∧ v ∈ s.2 := by_contra fun h2 ↦ hsw ⟨hN.2.1 s hsN, h2⟩
        exact hex ⟨s, hsN, ⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩⟩⟩,
      fun s hsN t ht hst ↦ ⟨hsN, fun h ↦ ht.2 ⟨hst.1 h.1, hst.1 h.2⟩⟩, hP₀⟩

lemma not_reachable_deleteEdge_of_sdiff (hN : G.IsNestedTreeSet N)
    {O₁ O₂ : TreeSetVertex N} {s : Set V × Set V} (hsN : s ∈ N)
    (hdiff : O₁.1 \ O₂.1 = {s}) :
    ∀ {P Q : TreeSetVertex N},
      ((treeSetGraph N).deleteEdges {s(O₁, O₂)}).Reachable P Q → (s ∈ P.1 ↔ s ∈ Q.1) := by
  intro P Q ⟨w⟩
  induction w with
  | nil => rfl
  | @cons A B _ hAB _ ih =>
    obtain ⟨⟨t, htN, htAB⟩, hne⟩ := deleteEdges_adj.mp hAB
    have hstep {X Y : TreeSetVertex N} {r} (hXY : X.1 \ Y.1 = {r}) (hne' : s(X, Y) ≠ s(O₁, O₂))
        (hsX : s ∈ X.1) : s ∈ Y.1 := by_contra fun hsY ↦ by
      have hr : s = r := by rw [← Set.mem_singleton_iff, ← hXY]; exact ⟨hsX, hsY⟩
      obtain ⟨rfl, rfl⟩ := hN.eq_of_sdiff_eq_singleton hsN (hr ▸ hXY) hdiff
      exact hne' rfl
    exact Iff.trans ⟨hstep htAB hne, hstep (TreeSetVertex.sdiff_swap htN htAB)
      (fun h ↦ hne (Sym2.eq_swap.trans h))⟩ ih

theorem isTree (hN : G.IsNestedTreeSet N) (hconn : G.Connected) :
    (treeSetGraph N).IsTree := by
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨O₀, -⟩ := hN.exists_vertexOrientation_of_eq_or_adj (.inl (rfl : v₀ = v₀))
  refine ⟨(connected_iff _).mpr ⟨fun O₁ O₂ ↦ ⟨(hN.exists_walk_subset_union hconn O₁ O₂).choose⟩,
    ⟨O₀⟩⟩, fun O p hp ↦ ?_⟩
  cases p with
  | nil => exact (hp.ne_nil rfl).elim
  | @cons _ O' _ hadj q =>
    have ⟨s, hsN, hdiff⟩ := hadj
    exact (hdiff ▸ Set.mem_singleton s).2 ((hN.not_reachable_deleteEdge_of_sdiff hsN hdiff
      (reachable_deleteEdges_iff_exists_walk.mpr ⟨q, fun hm ↦
        ((Walk.cons_isCycle_iff q hadj).mp hp).2 (Sym2.eq_swap ▸ hm)⟩)).mpr
      (hdiff ▸ Set.mem_singleton s).1)

theorem isTreeDecomposition (hN : G.IsNestedTreeSet N) (hconn : G.Connected) :
    G.IsTreeDecomposition (treeSetGraph N) (treeSetBag N) :=
  ⟨hN.isTree hconn, Set.iUnion_eq_univ_iff.mpr fun v ↦
    let ⟨O, hv, _⟩ := hN.exists_vertexOrientation_of_eq_or_adj (.inl (rfl : v = v)); ⟨O, hv⟩,
    fun _ _ hadj ↦ hN.exists_vertexOrientation_of_eq_or_adj (.inr hadj),
    fun v ⟨O₁, hO₁⟩ ⟨O₂, hO₂⟩ ↦ let ⟨p, hp⟩ := hN.exists_walk_subset_union hconn O₁ O₂
      ⟨p.induce {O | v ∈ treeSetBag N O} fun O hOp ↦ mem_treeSetBag_iff.mpr fun s hsO ↦
        (hp O hOp hsO).elim (mem_treeSetBag_iff.mp hO₁ s) (mem_treeSetBag_iff.mp hO₂ s)⟩⟩

theorem edgeSep_eq_of_sdiff (hN : G.IsNestedTreeSet N) (hconn : G.Connected)
    {O₁ O₂ : TreeSetVertex N} {s : Set V × Set V} (hsN : s ∈ N)
    (hdiff : O₁.1 \ O₂.1 = {s}) :
    edgeSep (treeSetGraph N) (treeSetBag N) O₂ O₁ = s ∧
      edgeSep (treeSetGraph N) (treeSetBag N) O₁ O₂ = s.swap := by
  have hsnd {A B : TreeSetVertex N} {r} (hrN : r ∈ N) (hAB : A.1 \ B.1 = {r}) :
      (edgeSep (treeSetGraph N) (treeSetBag N) B A).2 = r.2 := by
    ext v; simp only [edgeSep_snd, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨O, hO, hvO⟩ ↦ mem_treeSetBag_iff.mp hvO r
      ((hN.not_reachable_deleteEdge_of_sdiff hrN hAB hO).mp (hAB ▸ Set.mem_singleton r).1),
      fun hv2 ↦ ?_⟩
    by_cases hv1 : v ∈ r.1
    · refine ⟨A, self_mem_treeSide _ A B, mem_treeSetBag_iff.mpr fun t htA ↦ ?_⟩
      have htN := A.2.1 htA
      rcases hN.2.2.1 t htN r hrN with h | h | h | h
      · exact h.2 hv2
      · exact h.2 hv1
      · exact ((A.2.2.1 t htN).mp htA
          (A.2.2.2.1 t.swap (hN.2.1 t htN) r (hAB ▸ Set.mem_singleton r).1 h)).elim
      · exact by_contra fun hv ↦ (hAB ▸ Set.mem_singleton r).2 (B.2.2.2.1 r hrN t
          (by_contra fun htB ↦ hv ((show t = r from by
            rw [← Set.mem_singleton_iff, ← hAB]; exact ⟨htA, htB⟩) ▸ hv2)) (by simpa using h.swap))
    · obtain ⟨O, hvO, -⟩ := hN.exists_vertexOrientation_of_eq_or_adj (.inl (rfl : v = v))
      have hrO : r ∈ O.1 := by_contra fun hn ↦
        hv1 (mem_treeSetBag_iff.mp hvO r.swap (O.swap_mem_of_notMem hrN hn))
      refine ⟨O, ((hN.isTree hconn).treeSide_union_eq_univ ⟨r, hrN, hAB⟩ ▸
        Set.mem_univ O).resolve_right fun hO ↦ (hAB ▸ Set.mem_singleton r).2 (by
          rw [mem_treeSide_iff, Sym2.eq_swap] at hO
          exact (hN.not_reachable_deleteEdge_of_sdiff hrN hAB hO).mpr hrO), hvO⟩
  have heq : edgeSep (treeSetGraph N) (treeSetBag N) O₂ O₁ = s :=
    Prod.ext (hsnd (hN.2.1 s hsN) (TreeSetVertex.sdiff_swap hsN hdiff)) (hsnd hsN hdiff)
  exact ⟨heq, by rw [edgeSep_swap, heq]⟩

theorem hasTightEdgeSeparations (hN : G.IsNestedTreeSet N) (hconn : G.Connected) :
    G.HasTightEdgeSeparations (treeSetGraph N) (treeSetBag N) := fun _ _ ⟨s, hsN, hdiff⟩ ↦ by
  rw [(hN.edgeSep_eq_of_sdiff hconn hsN hdiff).2]; exact (hN.1 s hsN).symm

theorem hasDistinctEdgeSeparations (hN : G.IsNestedTreeSet N) (hconn : G.Connected) :
    HasDistinctEdgeSeparations (treeSetGraph N) (treeSetBag N) := by
  rintro O₁ O₂ P₁ P₂ ⟨s₁, hs₁N, hdiff₁⟩ ⟨s₂, hs₂N, hdiff₂⟩ heq
  rw [(hN.edgeSep_eq_of_sdiff hconn hs₁N hdiff₁).2,
    (hN.edgeSep_eq_of_sdiff hconn hs₂N hdiff₂).2] at heq
  obtain rfl := Prod.swap_injective heq
  exact hN.eq_of_sdiff_eq_singleton hs₁N hdiff₁ hdiff₂

theorem hasAdhesionLe (hN : G.IsNestedTreeSet N) (hconn : G.Connected) {k : ℕ}
    (hk : ∀ s ∈ N, (s.1 ∩ s.2).encard ≤ k) :
    HasAdhesionLe (treeSetGraph N) (treeSetBag N) k := fun O₁ O₂ hadj ↦ by
  have ⟨s, hsN, hdiff⟩ := hadj
  have henc : (treeSetBag N O₁ ∩ treeSetBag N O₂).encard ≤ k := by
    rw [← (hN.isTreeDecomposition hconn).edgeSep_inter_eq hadj,
      (hN.edgeSep_eq_of_sdiff hconn hsN hdiff).2, Set.inter_comm]
    exact hk s hsN
  have hfin := Set.encard_lt_top_iff.mp (henc.trans_lt (ENat.natCast_lt_top k))
  exact ⟨hfin, Nat.cast_le.mp (hfin.cast_ncard_eq.symm ▸ henc)⟩

theorem bag_subset_or_subset (_hN : G.IsNestedTreeSet N) (O : TreeSetVertex N)
    {s : Set V × Set V} (hsN : s ∈ N) :
    treeSetBag N O ⊆ s.1 ∨ treeSetBag N O ⊆ s.2 := by
  by_cases hsO : s ∈ O.1
  · exact .inr fun v hv ↦ mem_treeSetBag_iff.mp hv s hsO
  · exact .inl fun v hv ↦ mem_treeSetBag_iff.mp hv s.swap (O.swap_mem_of_notMem hsN hsO)

/-- Transport of a vertex orientation along a bijection preserving the tree-set. -/
def mapVertexOrientation {W : Type*} (e : V ≃ W)
    {N₁ : Set (Set V × Set V)} {N₂ : Set (Set W × Set W)}
    (hmap : ∀ s, s ∈ N₁ ↔ mapSep e s ∈ N₂)
    (O : TreeSetVertex N₁) : TreeSetVertex N₂ :=
  ⟨mapSep e '' O.1, ⟨by rintro _ ⟨s, hs, rfl⟩; exact (hmap s).mp (O.2.1 hs), fun t htN₂ ↦ by
    obtain ⟨s, rfl⟩ := mapSep_surjective e t
    rw [← mapSep_swap]
    simp only [Set.mem_image, (mapSep_injective e).eq_iff, exists_eq_right]
    exact O.2.2.1 s ((hmap s).mpr htN₂),
    by rintro a haN₂ _ ⟨b, hbO, rfl⟩ hab
       obtain ⟨a₀, rfl⟩ := mapSep_surjective e a
       exact ⟨a₀, O.2.2.2.1 a₀ ((hmap a₀).mpr haN₂) b hbO ((sepLe_mapSep_iff e).mp hab), rfl⟩,
    fun w ↦ by
      obtain ⟨v, rfl⟩ := e.surjective w
      exact ((O.2.2.2.2 v).image (mapSep e)).subset <| by
        rintro _ ⟨⟨s, hsO, rfl⟩, h1, h2⟩
        exact ⟨s, ⟨hsO, by simpa using h1, by simpa using h2⟩, rfl⟩⟩⟩

@[simp]
lemma mapVertexOrientation_val {W : Type*} (e : V ≃ W)
    {N₁ : Set (Set V × Set V)} {N₂ : Set (Set W × Set W)}
    (hmap : ∀ s, s ∈ N₁ ↔ mapSep e s ∈ N₂) (O : TreeSetVertex N₁) :
    (mapVertexOrientation e hmap O).1 = mapSep e '' O.1 := rfl

/-- Graph isomorphism between canonical trees induced by a tree-set-preserving bijection. -/
def mapTreeSetIso {W : Type*} (e : V ≃ W)
    {N₁ : Set (Set V × Set V)} {N₂ : Set (Set W × Set W)}
    (hmap : ∀ s, s ∈ N₁ ↔ mapSep e s ∈ N₂) :
    treeSetGraph N₁ ≃g treeSetGraph N₂ where
  toFun := mapVertexOrientation e hmap
  invFun := mapVertexOrientation e.symm fun t ↦ by
    simpa [mapSep_apply_symm] using (hmap (mapSep e.symm t)).symm
  left_inv O := Subtype.ext <| by simp [Set.image_image, mapSep_symm_apply]
  right_inv O := Subtype.ext <| by simp [Set.image_image, mapSep_apply_symm]
  map_rel_iff' {O₁ O₂} := by
    simp only [Equiv.coe_fn_mk, treeSetGraph_adj_iff, mapVertexOrientation_val,
      ← Set.image_sdiff (mapSep_injective e)]
    refine ⟨fun ⟨t, ht, h⟩ ↦ ?_,
      fun ⟨s, hs, h⟩ ↦ ⟨mapSep e s, (hmap s).mp hs, by rw [h, Set.image_singleton]⟩⟩
    obtain ⟨s, rfl⟩ := mapSep_surjective e t
    exact ⟨s, (hmap s).mpr ht,
      Set.image_injective.mpr (mapSep_injective e) (by rw [h, Set.image_singleton])⟩

lemma treeSetBag_mapVertexOrientation {W : Type*} (e : V ≃ W)
    {N₁ : Set (Set V × Set V)} {N₂ : Set (Set W × Set W)}
    (hmap : ∀ s, s ∈ N₁ ↔ mapSep e s ∈ N₂) (O : TreeSetVertex N₁) :
    treeSetBag N₂ (mapVertexOrientation e hmap O) = e '' treeSetBag N₁ O := by
  ext w; obtain ⟨v, rfl⟩ := e.surjective w; simp only [mem_treeSetBag_iff, mapVertexOrientation_val,
    Set.mem_image, e.injective.eq_iff, exists_eq_right]
  exact ⟨fun h s hs ↦ by simpa using h _ ⟨s, hs, rfl⟩,
    by rintro h _ ⟨s, hs, rfl⟩; simpa using h s hs⟩

end IsNestedTreeSet

end NestedTreeSet

section FaithfulMinor

variable {V I : Type*}

theorem isFaithfulMinor_subsetTorso_of_adhesionLe_two {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (hTD : G.IsTreeDecomposition T X) (hadh : HasAdhesionLe T X 2)
    (htight : G.HasTightEdgeSeparations T X) (t : I) :
    IsFaithfulMinor (G.subsetTorso (X t)) G := by
  let comp (s : I) (hs : T.Adj t s) := (htight hs.symm).2.choose
  have hsub {s} (hs : T.Adj t s) := (htight hs.symm).2.choose_spec.choose_spec.1
  have hadjC {s} (hs : T.Adj t s) {v} (hv : v ∈ X s ∩ X t) :=
    (htight hs.symm).2.choose_spec.choose_spec.2.2.1 v ((hTD.edgeSep_inter_eq hs.symm).symm ▸ hv)
  have hdisjX {s} (hs : T.Adj t s) {w} (hw : w ∈ comp s hs) : w ∉ X t :=
    fun h ↦ (hsub hs hw).2 (Set.mem_biUnion (self_mem_treeSide T t s) h)
  let B (u : X t) : Set V :=
    {z | z = u.1 ∨ ∃ (s : I) (hs : T.Adj t s) (hne : (X s ∩ X t).Nonempty),
      hne.choose = u.1 ∧ z ∈ comp s hs}
  refine ⟨B, ⟨fun u ↦ ⟨u.1, .inl rfl⟩, fun u ↦ (connected_iff _).mpr ⟨?_, ⟨⟨u.1, .inl rfl⟩⟩⟩,
    fun u v hne ↦ Set.disjoint_left.mpr ?_, fun u v hadj ↦ ?_⟩, fun u ↦ .inl rfl⟩
  · have hto : ∀ x : B u, (G.induce (B u)).Reachable ⟨u.1, .inl rfl⟩ x := by
      rintro ⟨x, rfl | ⟨s, hs, hne, hown, hxC⟩⟩
      · exact .refl _
      · obtain ⟨w, hwC, huw⟩ := hadjC hs (hown ▸ hne.choose_spec)
        obtain ⟨p⟩ := ConnectedComponent.exact (hwC.2.trans hxC.2.symm)
        refine ⟨Walk.cons (show (G.induce (B u)).Adj ⟨u.1, .inl rfl⟩
          ⟨w, .inr ⟨s, hs, hne, hown, hwC⟩⟩ from huw)
          ((p.map ⟨Subtype.val, id⟩).induce _ fun _ hz ↦ ?_)⟩
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (Walk.support_map _ _ ▸ hz)
        exact .inr ⟨s, hs, hne, hown, y.2, (ConnectedComponent.eq.mpr
          (p.reachable_of_mem_support p.start_mem_support hy).symm).trans hwC.2⟩
    exact fun x y ↦ (hto x).symm.trans (hto y)
  · rintro x (rfl | ⟨s₁, hs₁, _, hown₁, hxC₁⟩) (heq | ⟨s₂, hs₂, _, hown₂, hxC₂⟩)
    · exact hne (Subtype.ext heq)
    · exact hdisjX hs₂ hxC₂ u.2
    · exact hdisjX hs₁ hxC₁ (heq ▸ v.2)
    · rcases eq_or_ne s₁ s₂ with rfl | hseq
      · exact hne (Subtype.ext (hown₁.symm.trans hown₂))
      · obtain ⟨r₁, ⟨p⟩, hxr₁⟩ := Set.mem_iUnion₂.mp (hsub hs₁ hxC₁).1
        exact (hsub hs₂ hxC₂).2 (Set.mem_biUnion
          ((deleteEdges_adj.mpr ⟨hs₁, by simp [hseq, hs₂.ne]⟩).reachable.trans
            (reachable_deleteEdges_iff_exists_walk.mpr ⟨p.map (Hom.ofLE (deleteEdges_le _)),
              fun hm ↦ hTD.isTree.notMem_treeSide hs₁.symm
                (p.reachable_of_mem_support p.start_mem_support
                  (by simpa [Walk.support_map] using Walk.fst_mem_support_of_mem_edges _ hm))⟩))
          hxr₁)
  · rcases hadj.2 with hGadj | ⟨x, y, hux, hvy, ⟨w⟩⟩
    · exact ⟨u.1, .inl rfl, v.1, .inl rfl, hGadj⟩
    · obtain ⟨r, hrx⟩ := hTD.exists_mem_of_vertex x.1
      obtain ⟨p, hp, -⟩ := hTD.isTree.existsUnique_path t r
      cases p with
      | nil => exact (x.2 hrx).elim
      | @cons _ s _ hts q =>
        have hx₁ : x.1 ∈ (edgeSep T X s t).1 := Set.mem_biUnion
          (reachable_deleteEdges_iff_exists_walk.mpr ⟨q, fun hm ↦
            (List.nodup_cons.mp hp.support_nodup).1
              (Walk.fst_mem_support_of_mem_edges q (Sym2.eq_swap ▸ hm))⟩) hrx
        have hsep := hTD.isSeparation_edgeSep hts.symm
        have hinter := hTD.edgeSep_inter_eq hts.symm
        have hmem_inter {z} {a : X t} (hz : z ∈ (edgeSep T X s t).1 \ (edgeSep T X s t).2)
            (haz : G.Adj a.1 z) : a.1 ∈ X s ∩ X t :=
          let h := Set.mem_biUnion (self_mem_treeSide T t s) a.2
          hinter ▸ Set.mem_inter (by_contra fun h₁ ↦ hsep.2 hz ⟨h, h₁⟩ haz.symm) h
        have hu_inter := hmem_inter ⟨hx₁, fun hx₂ ↦ x.2 (hinter ▸ Set.mem_inter hx₁ hx₂).2⟩ hux
        have hy₂ : y.1 ∉ (edgeSep T X s t).2 := fun hy₂ ↦ by
          obtain ⟨z, hz, hz_in⟩ := hsep.exists_mem_inter_of_walk hx₁ hy₂ (w.map ⟨Subtype.val, id⟩)
          obtain ⟨z₀, -, rfl⟩ := List.mem_map.mp (Walk.support_map _ _ ▸ hz)
          exact z₀.2 (hinter ▸ hz_in).2
        have hv_inter := hmem_inter ⟨(hsep.1.symm ▸ Set.mem_univ y.1).resolve_right hy₂, hy₂⟩ hvy
        have hne : (X s ∩ X t).Nonempty := ⟨u.1, hu_inter⟩
        have hpair : ({u.1, v.1} : Set V) = X s ∩ X t := Set.eq_of_subset_of_ncard_le
          (by rintro _ (rfl | rfl) <;> assumption)
          (by rw [Set.ncard_pair (Subtype.coe_ne_coe.mpr hadj.1)]; exact (hadh hts.symm).2)
          (hadh hts.symm).1
        have hown : hne.choose ∈ ({u.1, v.1} : Set V) := hpair.symm ▸ hne.choose_spec
        rcases hown with hown | hown
        · obtain ⟨z, hzC, hvz⟩ := hadjC hts hv_inter
          exact ⟨z, .inr ⟨s, hts, hne, hown, hzC⟩, v.1, .inl rfl, hvz.symm⟩
        · obtain ⟨z, hzC, huz⟩ := hadjC hts hu_inter
          exact ⟨u.1, .inl rfl, z, .inr ⟨s, hts, hne, hown, hzC⟩, huz⟩

end FaithfulMinor

end SimpleGraph

