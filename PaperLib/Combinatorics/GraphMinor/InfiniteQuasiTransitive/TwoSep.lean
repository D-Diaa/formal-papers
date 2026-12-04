module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.TreeSet

/-! Separation finiteness, subset-torso walk projection, and `nestedTwoSeps`. -/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*}

private lemma adj_mem_left {G : SimpleGraph V} {A B : Set V} (h : G.IsSeparation A B)
    {x y : V} (hx : x ∈ A \ B) (hxy : G.Adj x y) : y ∈ A :=
  by_contra fun hy ↦ h.2 hx ⟨(h.1.symm ▸ Set.mem_univ y).resolve_left hy, hy⟩ hxy

lemma walk_subset_sdiff_left {G : SimpleGraph V} {A B : Set V} (hsep : G.IsSeparation A B)
    {u v : ((A ∩ B)ᶜ : Set V)} (hu : u.1 ∈ A \ B)
    (p : (G.induce ((A ∩ B)ᶜ : Set V)).Walk u v) : v.1 ∈ A \ B := by
  induction p with
  | nil => exact hu
  | @cons _ y _ hxy _ ih =>
    have hyA := adj_mem_left hsep hu hxy
    exact ih ⟨hyA, fun hB ↦ y.2 ⟨hyA, hB⟩⟩

lemma mem_componentCompl_cast {G : SimpleGraph V} {K₁ K₂ : Set V} (h : K₁ = K₂)
    (C : G.ComponentCompl K₁) {x : V} : x ∈ (h ▸ C : G.ComponentCompl K₂) ↔ x ∈ C := by
  subst h; rfl

private lemma comp_sub_sdiff {G : SimpleGraph V} {A B K : Set V} (h : G.IsSeparation A B)
    (hK : A ∩ B = K) {C : G.ComponentCompl K} {x : V} (hxC : x ∈ C) (hx : x ∈ A \ B) :
    (C : Set V) ⊆ A \ B := by
  subst hK; intro y hy
  obtain ⟨p⟩ := ConnectedComponent.exact (hxC.2.trans hy.2.symm)
  exact walk_subset_sdiff_left h hx p

private lemma comp_adj_mem {G : SimpleGraph V} {K : Set V} {C : G.ComponentCompl K}
    {x y : V} (hx : x ∈ C) (hxy : G.Adj x y) (hy : y ∉ K) : y ∈ C :=
  ⟨hy, (ConnectedComponent.eq.mpr
    (show (G.induce Kᶜ).Adj ⟨x, hx.1⟩ ⟨y, hy⟩ from hxy).reachable.symm).trans hx.2⟩

private lemma pair_eq {a b x y : V} (hx : x ∈ ({a, b} : Set V)) (hy : y ∈ ({a, b} : Set V))
    (hxy : x ≠ y) : ({a, b} : Set V) = {x, y} := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  all_goals first | exact (hxy rfl).elim | rfl | exact Set.pair_comm _ _

private lemma finite_separations_with_inter {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {K : Set V} (hK : K.Finite) :
    {s : Set V × Set V | G.IsSeparation s.1 s.2 ∧ s.1 ∩ s.2 = K}.Finite := by
  classical
  rw [← hK.coe_toFinset]; generalize hK.toFinset = K₀
  have _ : Finite (G.ComponentCompl K₀) :=
    @componentCompl_finite _ G _ ⟨hconn.preconnected⟩ K₀
  refine Set.finite_coe_iff.mp (Finite.of_injective
    (f := fun s ↦ {C : G.ComponentCompl K₀ | (C : Set V) ⊆ s.1.1 \ s.1.2}) ?_)
  rintro ⟨⟨A₁, B₁⟩, h₁, hK₁⟩ ⟨⟨A₂, B₂⟩, h₂, hK₂⟩ heq
  have hA : A₁ = A₂ := by
    ext x; by_cases hx : x ∈ (K₀ : Set V)
    · exact ⟨fun _ ↦ (hK₂.symm ▸ hx).1, fun _ ↦ (hK₁.symm ▸ hx).1⟩
    · let C := G.componentComplMk hx
      have hiff : ∀ {A B}, G.IsSeparation A B → A ∩ B = K₀ →
          (x ∈ A ↔ (C : Set V) ⊆ A \ B) := fun hs hAB ↦
        ⟨fun hA ↦ comp_sub_sdiff hs hAB ⟨hx, rfl⟩
          ⟨hA, fun hB ↦ hx (hAB ▸ ⟨hA, hB⟩)⟩, fun h ↦ (h ⟨hx, rfl⟩).1⟩
      rw [hiff h₁ hK₁, hiff h₂ hK₂]; exact Set.ext_iff.mp heq C
  refine Subtype.ext (Prod.ext hA ?_)
  ext x; subst hA; by_cases hx : x ∈ A₁
  · simpa [hx] using Set.ext_iff.mp (hK₁.trans hK₂.symm) x
  · exact ⟨fun _ ↦ (h₂.1.symm ▸ Set.mem_univ x).resolve_left hx,
      fun _ ↦ (h₁.1.symm ▸ Set.mem_univ x).resolve_left hx⟩

theorem finite_orderOne_separations_between {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (u v : V) :
    {s : Set V × Set V | G.IsSeparation s.1 s.2 ∧ (s.1 ∩ s.2).encard ≤ 1 ∧
      u ∈ s.1 \ s.2 ∧ v ∈ s.2 \ s.1}.Finite := by
  obtain ⟨p⟩ := hconn.preconnected u v
  refine ((List.finite_toSet p.support).biUnion fun z _ ↦
    finite_separations_with_inter hconn (K := {z}) (by simp)).subset
    fun s ⟨h, hc, hu, hv⟩ ↦ ?_
  obtain ⟨z, hzp, hz⟩ := h.exists_mem_inter_of_walk hu.1 hv.1 p
  exact Set.mem_biUnion hzp ⟨h, by
    ext w; exact ⟨fun hw ↦ Set.encard_le_one_iff_subsingleton.mp hc hw hz, (· ▸ hz)⟩⟩

theorem subsetTorso_walk_of_walk {G : SimpleGraph V} {S : Set V} {a b : S}
    (w : G.Walk a.1 b.1) :
    ∃ p : (G.subsetTorso S).Walk a b, ∀ z ∈ p.support, z.1 ∈ w.support := by
  classical
  suffices ∀ {u y} (w : G.Walk u y) (hy : y ∈ S),
      ((hu : u ∈ S) → ∃ p : (G.subsetTorso S).Walk ⟨u, hu⟩ ⟨y, hy⟩,
        ∀ z ∈ p.support, z.1 ∈ w.support) ∧
      ((hu : u ∉ S) → ∃ (c : S) (y' : ↥Sᶜ) (p : (G.subsetTorso S).Walk c ⟨y, hy⟩),
        (G.induce Sᶜ).Reachable ⟨u, hu⟩ y' ∧ G.Adj c.1 y'.1 ∧
        ∀ z ∈ p.support, z.1 ∈ w.support) from (this w b.2).1 a.2
  intro u y w; induction w with
  | nil => exact fun hy ↦ ⟨fun _ ↦ ⟨.nil, by simp⟩, fun hu ↦ (hu hy).elim⟩
  | @cons u v y huv q ih =>
    intro hy; obtain ⟨ih₁, ih₂⟩ := ih hy
    if hv : v ∈ S then
      obtain ⟨p, hp⟩ := ih₁ hv
      refine ⟨fun hu ↦ ⟨.cons ⟨fun h ↦ huv.ne (congrArg Subtype.val h), .inl huv⟩ p,
        fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ h ▸ .head _) fun h ↦ .tail _ (hp z h)⟩,
        fun hu ↦ ⟨⟨v, hv⟩, ⟨u, hu⟩, p, .refl _, huv.symm,
          fun z hz ↦ .tail _ (hp z hz)⟩⟩
    else
      obtain ⟨c, y', p, hr, hc, hp⟩ := ih₂ hv
      refine ⟨fun hu ↦ ?_, fun hu ↦ ⟨c, y', p,
        (show (G.induce Sᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv).reachable.trans hr,
        hc, fun z hz ↦ .tail _ (hp z hz)⟩⟩
      if huc : (⟨u, hu⟩ : S) = c then
        subst huc; exact ⟨p, fun z hz ↦ .tail _ (hp z hz)⟩
      else
        exact ⟨.cons ⟨huc, .inr ⟨⟨v, hv⟩, y', huv, hc, hr⟩⟩ p, fun z hz ↦
          (List.mem_cons.mp hz).elim (fun h ↦ h ▸ .head _) fun h ↦ .tail _ (hp z h)⟩

/-- The set of proper separations of order at most `2` in `H`. -/
def twoSeps (H : SimpleGraph V) : Set (Set V × Set V) :=
  {s | H.IsSeparation s.1 s.2 ∧ (s.1 ∩ s.2).encard ≤ 2 ∧
    (s.1 \ s.2).Nonempty ∧ (s.2 \ s.1).Nonempty}

@[simp, grind =]
lemma mem_twoSeps_iff {H : SimpleGraph V} {s : Set V × Set V} :
    s ∈ twoSeps H ↔ H.IsSeparation s.1 s.2 ∧ (s.1 ∩ s.2).encard ≤ 2 ∧
      (s.1 \ s.2).Nonempty ∧ (s.2 \ s.1).Nonempty := Iff.rfl

/-- The set of totally nested `2`-separations of `H`. -/
def nestedTwoSeps (H : SimpleGraph V) : Set (Set V × Set V) :=
  {s ∈ twoSeps H | ∀ t ∈ twoSeps H, SepNested s t}

@[simp, grind =]
lemma mem_nestedTwoSeps_iff {H : SimpleGraph V} {s : Set V × Set V} :
    s ∈ nestedTwoSeps H ↔ s ∈ twoSeps H ∧ ∀ t ∈ twoSeps H, SepNested s t := Iff.rfl

lemma twoSeps_swap {H : SimpleGraph V} {s : Set V × Set V} (hs : s ∈ twoSeps H) :
    s.swap ∈ twoSeps H :=
  ⟨hs.1.symm, by simpa [Set.inter_comm] using hs.2.1, hs.2.2.2, hs.2.2.1⟩

private lemma mapSep_mem_twoSeps {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} (e : H₁ ≃g H₂)
    {s : Set V × Set V} (hs : s ∈ twoSeps H₁) : mapSep e.toEquiv s ∈ twoSeps H₂ :=
  ⟨hs.1.mapIso e, by
    simpa [← Set.image_inter e.injective, e.injective.injOn.encard_image] using hs.2.1,
    by simpa [← Set.image_sdiff e.injective] using hs.2.2.1.image e,
    by simpa [← Set.image_sdiff e.injective] using hs.2.2.2.image e⟩

private lemma mapSep_mem_nestedTwoSeps {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (e : H₁ ≃g H₂) {s : Set V × Set V} (hs : s ∈ nestedTwoSeps H₁) :
    mapSep e.toEquiv s ∈ nestedTwoSeps H₂ :=
  ⟨mapSep_mem_twoSeps e hs.1, fun t ht ↦ mapSep_apply_symm e.toEquiv t ▸
    (sepNested_mapSep_iff e.toEquiv).mpr (hs.2 _ (mapSep_mem_twoSeps e.symm ht))⟩

lemma mapSep_mem_nestedTwoSeps_iff {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (e : H₁ ≃g H₂) {s : Set V × Set V} :
    mapSep e.toEquiv s ∈ nestedTwoSeps H₂ ↔ s ∈ nestedTwoSeps H₁ :=
  ⟨fun h ↦ mapSep_symm_apply e.toEquiv s ▸ mapSep_mem_nestedTwoSeps e.symm h,
    mapSep_mem_nestedTwoSeps e⟩

private lemma exists_adj_comp {H : SimpleGraph V} (h2 : H.IsVertexConnected 2)
    {K : Set V} {u v : V} (huv : u ≠ v) (hK : K = {u, v}) (C : H.ComponentCompl K) :
    ∀ x ∈ K, ∃ w ∈ C, H.Adj x w := by
  subst hK
  have h1 : ∀ {a b : V}, a ≠ b → ({u, v} : Set V) = {a, b} → ∃ w ∈ C, H.Adj a w := by
    classical
    intro a b hab hE
    obtain ⟨x, hxC⟩ := C.nonempty
    obtain ⟨w⟩ := (isVertexConnected_iff.mp h2).2 (s := {b}) (by simp)
      ⟨x, fun h ↦ hxC.1 (hE ▸ .inr h)⟩ ⟨a, hab⟩
    suffices ∀ {z y} (p : (H.induce {b}ᶜ).Walk z y),
        y.1 = a → z.1 ∈ C → ∃ c ∈ C, H.Adj a c from this w rfl hxC
    intro _ _ p; induction p with
    | nil => exact fun h hz ↦ (hz.1 (hE ▸ h ▸ .inl rfl)).elim
    | @cons y₁ y₂ _ h _ ih =>
      exact fun hy hz ↦ if h₂ : y₂.1 = a then ⟨y₁.1, hz, h₂ ▸ h.symm⟩
        else ih hy (comp_adj_mem hz h fun hm ↦ (hE ▸ hm).elim h₂ y₂.2)
  rintro _ (rfl | rfl)
  · exact h1 huv rfl
  · exact h1 huv.symm (Set.pair_comm _ _)

theorem twoSeps_inter_eq_pair {H : SimpleGraph V} (h2 : H.IsVertexConnected 2)
    {s : Set V × Set V} (hs : s ∈ twoSeps H) :
    ∃ u v : V, u ≠ v ∧ s.1 ∩ s.2 = {u, v} := by
  refine Set.encard_eq_two.mp (le_antisymm hs.2.1 (not_lt.mp fun hlt ↦ ?_))
  obtain ⟨a, ha⟩ := hs.2.2.1; obtain ⟨b, hb⟩ := hs.2.2.2
  obtain ⟨p⟩ := (isVertexConnected_iff.mp h2).2 hlt
    ⟨a, fun h ↦ ha.2 h.2⟩ ⟨b, fun h ↦ hb.2 h.1⟩
  exact hb.2 (walk_subset_sdiff_left hs.1 ha p).1

theorem isTightSeparation_of_mem_twoSeps {H : SimpleGraph V} (h2 : H.IsVertexConnected 2)
    {s : Set V × Set V} (hs : s ∈ twoSeps H) : H.IsTightSeparation s.1 s.2 := by
  obtain ⟨u, v, huv, hinter⟩ := twoSeps_inter_eq_pair h2 hs
  obtain ⟨a, ha⟩ := hs.2.2.1; obtain ⟨b, hb⟩ := hs.2.2.2
  have haK : a ∉ s.1 ∩ s.2 := fun h ↦ ha.2 h.2
  have hbK : b ∉ s.1 ∩ s.2 := fun h ↦ hb.2 h.1
  exact ⟨hs.1, H.componentComplMk haK, H.componentComplMk hbK,
    comp_sub_sdiff hs.1 rfl ⟨haK, rfl⟩ ha,
    comp_sub_sdiff hs.1.symm (Set.inter_comm _ _) ⟨hbK, rfl⟩ hb,
    exists_adj_comp h2 huv hinter _, exists_adj_comp h2 huv hinter _⟩

theorem isNestedTreeSet_nestedTwoSeps {H : SimpleGraph V} [H.LocallyFinite]
    (h2 : H.IsVertexConnected 2) : H.IsNestedTreeSet (nestedTwoSeps H) := by
  have ht : ∀ s ∈ nestedTwoSeps H, H.IsTightSeparation s.1 s.2 :=
    fun _ hs ↦ isTightSeparation_of_mem_twoSeps h2 hs.1
  have hb : ∀ u v, {s ∈ nestedTwoSeps H | u ∈ s.1 \ s.2 ∧ v ∈ s.2 \ s.1}.Finite := by
    intro u v
    have hconn := h2.connected (by decide)
    obtain ⟨p⟩ := hconn.preconnected u v
    refine ((List.finite_toSet p.support).biUnion
      (t := fun x ↦ {s ∈ nestedTwoSeps H |
        u ∈ s.1 \ s.2 ∧ v ∈ s.2 \ s.1 ∧ x ∈ s.1 ∩ s.2})
      fun x _ ↦ ?_).subset fun s ⟨hs, hu, hv⟩ ↦ by
        obtain ⟨x, hx, hxI⟩ := hs.1.1.exists_mem_inter_of_walk hu.1 hv.1 p
        exact Set.mem_biUnion hx ⟨hs, hu, hv, hxI⟩
    by_cases hx : x = u ∨ x = v
    · exact Set.finite_empty.subset fun _ ⟨_, hu, hv, hxI⟩ ↦
        hx.elim (fun h ↦ hu.2 (h ▸ hxI.2)) (fun h ↦ hv.2 (h ▸ hxI.1))
    · obtain ⟨q₀⟩ := (isVertexConnected_iff.mp h2).2 (s := {x}) (by simp)
        ⟨u, fun h ↦ hx (.inl h.symm)⟩ ⟨v, fun h ↦ hx (.inr h.symm)⟩
      refine ((List.finite_toSet q₀.support).biUnion fun y _ ↦
        finite_separations_with_inter hconn (K := {x, y.1}) (by simp)).subset
        fun s ⟨hs, hu, hv, hxI⟩ ↦ ?_
      obtain ⟨y, hyq, hyI⟩ :=
        hs.1.1.exists_mem_inter_of_walk hu.1 hv.1 (q₀.map ⟨Subtype.val, id⟩)
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (Walk.support_map _ _ ▸ hyq)
      obtain ⟨a, b, -, hab⟩ := twoSeps_inter_eq_pair h2 hs.1
      exact Set.mem_biUnion hz ⟨hs.1.1,
        hab.trans (pair_eq (hab ▸ hxI) (hab ▸ hyI) (Ne.symm z.2))⟩
  exact ⟨ht, fun _ hs ↦ ⟨twoSeps_swap hs.1, fun t ht ↦ (hs.2 t ht).swap_left⟩,
    fun _ hs t ht ↦ hs.2 t ht.1, hb, finite_mem_inter_of_finite_between ht hb⟩

/-- A component `C₀` of `H - {u, v}` defines the separation `(C₀ ∪ {u, v}, C₀ᶜ)`. -/
def componentSep {H : SimpleGraph V} {u v : V} (C₀ : H.ComponentCompl ({u, v} : Set V)) :
    Set V × Set V :=
  ((C₀ : Set V) ∪ {u, v}, (C₀ : Set V)ᶜ)

@[simp, grind =]
lemma componentSep_fst {H : SimpleGraph V} {u v : V} (C₀ : H.ComponentCompl ({u, v} : Set V)) :
    (componentSep C₀).1 = (C₀ : Set V) ∪ {u, v} := rfl

@[simp, grind =]
lemma componentSep_snd {H : SimpleGraph V} {u v : V} (C₀ : H.ComponentCompl ({u, v} : Set V)) :
    (componentSep C₀).2 = (C₀ : Set V)ᶜ := rfl

lemma componentSep_sdiff_left {H : SimpleGraph V} {u v : V}
    (C₀ : H.ComponentCompl ({u, v} : Set V)) :
    (componentSep C₀).1 \ (componentSep C₀).2 = (C₀ : Set V) := by
  ext x; exact ⟨fun h ↦ not_not.mp h.2, fun h ↦ ⟨.inl h, not_not.mpr h⟩⟩

lemma componentSep_mem_twoSeps {H : SimpleGraph V} {u v : V}
    (C₀ : H.ComponentCompl ({u, v} : Set V)) (C₁ : H.ComponentCompl ({u, v} : Set V))
    (hne : C₁ ≠ C₀) : componentSep C₀ ∈ twoSeps H := by
  refine ⟨⟨by ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ (em _).imp .inl id⟩,
    fun x hx y hy hxy ↦ hy.1 (comp_adj_mem (not_not.mp hx.2) hxy fun h ↦ hy.2 (.inr h))⟩,
    le_trans (Set.encard_le_encard (t := {u, v}) fun _ h ↦ h.1.resolve_left h.2)
      ((Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; norm_num)),
    componentSep_sdiff_left C₀ ▸ C₀.nonempty, ?_⟩
  obtain ⟨y, hy⟩ := C₁.nonempty
  have hy0 : y ∉ C₀ := fun h ↦ hne (hy.2.symm.trans h.2)
  exact ⟨y, hy0, fun h ↦ h.elim hy0 hy.1⟩

private lemma comp_meets_sep {H : SimpleGraph V} (h2 : H.IsVertexConnected 2) {u v : V}
    (huv : u ≠ v) {t : Set V × Set V} (ht : H.IsSeparation t.1 t.2)
    (hopp : (u ∈ t.1 \ t.2 ∧ v ∈ t.2 \ t.1) ∨ (v ∈ t.1 \ t.2 ∧ u ∈ t.2 \ t.1))
    (M : H.ComponentCompl {u, v}) : ∃ z ∈ M, z ∈ t.1 ∩ t.2 := by
  have h : ∀ {A B}, H.IsSeparation A B → u ∈ A \ B → v ∈ B \ A →
      ∃ z ∈ M, z ∈ A ∩ B := by
    intro A B hs hu hv
    obtain ⟨wu, hwu, huw⟩ := exists_adj_comp h2 huv rfl M u (.inl rfl)
    obtain ⟨wv, hwv, hvw⟩ := exists_adj_comp h2 huv rfl M v (.inr rfl)
    obtain ⟨q⟩ := ConnectedComponent.exact (hwu.2.trans hwv.2.symm)
    suffices ∀ {a b} (p : (H.induce {u, v}ᶜ).Walk a b),
        a.1 ∈ M → a.1 ∈ A → b.1 ∈ B → ∃ z ∈ M, z ∈ A ∩ B
      from this q hwu (adj_mem_left hs hu huw) (adj_mem_left hs.symm hv hvw)
    intro _ _ p; induction p with
    | nil => exact fun hm ha hb ↦ ⟨_, hm, ha, hb⟩
    | @cons a w _ h _ ih =>
      intro hm ha hb
      by_cases haB : a.1 ∈ B
      · exact ⟨_, hm, ha, haB⟩
      · exact ih (comp_adj_mem hm h w.2) (adj_mem_left hs ⟨ha, haB⟩ h) hb
  rcases hopp with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · exact h ht hu hv
  · obtain ⟨z, hzM, hz⟩ := h ht.symm hu hv; exact ⟨z, hzM, hz.2, hz.1⟩

theorem crossing_componentSep_structure {H : SimpleGraph V} (h2 : H.IsVertexConnected 2)
    {u v : V} (huv : u ≠ v) (C₀ : H.ComponentCompl ({u, v} : Set V))
    (hmem : componentSep C₀ ∈ twoSeps H)
    {t : Set V × Set V} (ht : t ∈ twoSeps H) (hcross : ¬ SepNested (componentSep C₀) t) :
    ¬ H.Adj u v ∧
    ((u ∈ t.1 \ t.2 ∧ v ∈ t.2 \ t.1) ∨ (v ∈ t.1 \ t.2 ∧ u ∈ t.2 \ t.1)) ∧
    ∃ c d : V, c ≠ d ∧ t.1 ∩ t.2 = {c, d} ∧
      c ∈ (componentSep C₀).1 \ (componentSep C₀).2 ∧
      d ∈ (componentSep C₀).2 \ (componentSep C₀).1 := by
  classical
  have hsame : ∀ {r : Set V × Set V}, r ∈ twoSeps H → u ∈ r.1 → v ∈ r.1 →
      SepNested (componentSep C₀) r := by
    intro r hr hur hvr
    obtain ⟨c, d, hcd, hcd_eq⟩ := twoSeps_inter_eq_pair h2 hr
    have hcov : ∀ {y}, y ∉ r.1 → y ∈ r.2 :=
      fun h1 ↦ (hr.1.1.symm ▸ Set.mem_univ _).resolve_left h1
    by_cases hdisj : r.2 ⊆ (C₀ : Set V)ᶜ
    · exact .inl ⟨Set.union_subset (fun _ hC ↦ by_contra fun h1 ↦ hdisj (hcov h1) hC)
        (Set.pair_subset hur hvr), hdisj⟩
    · obtain ⟨w, hwr2, hwC⟩ := Set.not_subset.mp hdisj
      rw [Set.mem_compl_iff, not_not] at hwC
      by_cases heq : ({c, d} : Set V) = {u, v}
      · have hru : r.1 ∩ r.2 = {u, v} := hcd_eq.trans heq
        have hsub := comp_sub_sdiff hr.1.symm (Set.inter_comm _ _ ▸ hru) hwC
          ⟨hwr2, fun h1 ↦ hwC.1 (hru ▸ ⟨h1, hwr2⟩)⟩
        exact .inr (.inl ⟨Set.union_subset (hsub.trans Set.sdiff_subset)
          (hru.symm.subset.trans Set.inter_subset_right), fun _ h1 hC ↦ (hsub hC).2 h1⟩)
      · have hcomp : ∀ y ∈ r.2 \ r.1, ∃ M : H.ComponentCompl {u, v},
            y ∈ (M : Set V) ∧ ({c, d} : Set V) ⊆ (M : Set V) ∪ {u, v} := by
          intro y hy
          have hyn : y ∉ ({u, v} : Set V) := fun h ↦ hy.2 (Set.pair_subset hur hvr h)
          have hyc : y ∉ ({c, d} : Set V) := fun h ↦ hy.2 (hcd_eq.symm ▸ h).1
          let M := H.componentComplMk hyn; let K := H.componentComplMk hyc
          have hKM : ∀ {a b}, (H.induce {c, d}ᶜ).Walk a b →
              a.1 ∈ r.2 \ r.1 → a.1 ∈ M → b.1 ∈ M := by
            intro _ _ p; induction p with
            | nil => exact fun _ h ↦ h
            | @cons _ z _ h _ ih =>
              intro ha haM
              have hz2 := adj_mem_left hr.1.symm ha h
              have hz1 : z.1 ∉ r.1 := fun h1 ↦ z.2 (hcd_eq.subset ⟨h1, hz2⟩)
              exact ih ⟨hz2, hz1⟩ (comp_adj_mem haM h fun hu ↦
                hz1 (Set.pair_subset hur hvr hu))
          refine ⟨M, ⟨hyn, rfl⟩, fun z hz ↦ ?_⟩
          if hzu : z ∈ ({u, v} : Set V) then exact .inr hzu
          else
            obtain ⟨x, hxK, hzx⟩ := exists_adj_comp h2 hcd rfl K z hz
            obtain ⟨p⟩ := ConnectedComponent.exact hxK.2.symm
            exact .inl (comp_adj_mem (hKM p hy ⟨hyn, rfl⟩) hzx.symm hzu)
        have hM_eq : ∀ {M : H.ComponentCompl {u, v}},
            ({c, d} : Set V) ⊆ (M : Set V) ∪ {u, v} → M = C₀ := by
          intro M hcdM
          if hw1 : w ∈ r.1 then
            exact ((hcdM (hcd_eq ▸ ⟨hw1, hwr2⟩)).resolve_right hwC.1).2.symm.trans hwC.2
          else
            obtain ⟨Mw, hww, hcdw⟩ := hcomp w ⟨hwr2, hw1⟩
            have hMw : Mw = C₀ := hww.2.symm.trans hwC.2; subst hMw
            by_contra hne
            have hsub : ({c, d} : Set V) ⊆ {u, v} := fun z hz ↦
              (hcdM hz).elim (fun h1 ↦ (hcdw hz).elim
                (fun h2 ↦ (hne (h1.2.symm.trans h2.2)).elim) id) id
            exact heq (pair_eq (hsub (.inl rfl)) (hsub (.inr rfl)) hcd).symm
        obtain ⟨y₀, hy₀⟩ := hr.2.2.2; obtain ⟨M₀, -, hcdM₀⟩ := hcomp y₀ hy₀
        have hcdC₀ := hM_eq hcdM₀ ▸ hcdM₀
        have hall : ∀ y ∈ r.2 \ r.1, y ∈ C₀ := fun y hy ↦
          let ⟨_, hyM, hcdM⟩ := hcomp y hy; hM_eq hcdM ▸ hyM
        exact .inr (.inr (.inl ⟨fun y hy ↦ by_contra fun h1 ↦ hy (hall y ⟨hcov h1, h1⟩),
          fun y hy ↦ if h1 : y ∈ r.1 then hcdC₀ (hcd_eq ▸ ⟨h1, hy⟩)
            else .inl (hall y ⟨hy, h1⟩)⟩))
  have hopp : (u ∈ t.1 \ t.2 ∧ v ∈ t.2 \ t.1) ∨ (v ∈ t.1 \ t.2 ∧ u ∈ t.2 \ t.1) := by
    have := ht.1.1.symm ▸ Set.mem_univ u; have := ht.1.1.symm ▸ Set.mem_univ v
    have : ¬ (u ∈ t.1 ∧ v ∈ t.1) := fun ⟨hu, hv⟩ ↦ hcross (hsame ht hu hv)
    have : ¬ (u ∈ t.2 ∧ v ∈ t.2) :=
      fun ⟨hu, hv⟩ ↦ hcross (hsame (twoSeps_swap ht) hu hv).swap_right
    simp only [Set.mem_union, Set.mem_sdiff] at *; tauto
  obtain ⟨y₁, hy₁⟩ := hmem.2.2.2
  have hy₁n : y₁ ∉ ({u, v} : Set V) := fun h ↦ hy₁.2 (.inr h)
  let C₁ := H.componentComplMk hy₁n
  have hne : C₁ ≠ C₀ := fun h ↦ hy₁.1 (h ▸ ⟨hy₁n, rfl⟩)
  obtain ⟨c, hc, hcI⟩ := comp_meets_sep h2 huv ht.1 hopp C₀
  obtain ⟨d, hd, hdI⟩ := comp_meets_sep h2 huv ht.1 hopp C₁
  have hd0 : d ∉ C₀ := fun h ↦ hne (hd.2.symm.trans h.2)
  have hcd : c ≠ d := fun h ↦ hd0 (h ▸ hc)
  obtain ⟨a, b, -, hab⟩ := twoSeps_inter_eq_pair h2 ht
  exact ⟨fun hadj ↦ hopp.elim (fun ⟨hu, hv⟩ ↦ ht.1.2 hu hv hadj)
    (fun ⟨hv, hu⟩ ↦ ht.1.2 hv hu hadj.symm), hopp, c, d, hcd,
    hab.trans (pair_eq (hab ▸ hcI) (hab ▸ hdI) hcd),
    componentSep_sdiff_left C₀ ▸ hc, ⟨hd0, fun h ↦ h.elim hd0 hd.1⟩⟩

theorem componentSep_mem_nestedTwoSeps_of_adj_or_three {H : SimpleGraph V}
    (h2 : H.IsVertexConnected 2) {u v : V} (huv : u ≠ v)
    (C₀ : H.ComponentCompl ({u, v} : Set V)) (hmem : componentSep C₀ ∈ twoSeps H)
    (hcond : H.Adj u v ∨ ∃ C₁ C₂ : H.ComponentCompl ({u, v} : Set V),
      C₀ ≠ C₁ ∧ C₀ ≠ C₂ ∧ C₁ ≠ C₂) :
    componentSep C₀ ∈ nestedTwoSeps H := by
  refine ⟨hmem, fun t ht ↦ by_contra fun hcross ↦ ?_⟩
  obtain ⟨hnadj, hopp, c, d, -, hcd, hc, -⟩ :=
    crossing_componentSep_structure h2 huv C₀ hmem ht hcross
  rcases hcond with hadj | ⟨C₁, C₂, h01, h02, h12⟩
  · exact hnadj hadj
  · have hc0 : c ∈ C₀ := not_not.mp hc.2
    obtain ⟨z₁, h₁, hz₁⟩ := comp_meets_sep h2 huv ht.1 hopp C₁
    obtain ⟨z₂, h₂, hz₂⟩ := comp_meets_sep h2 huv ht.1 hopp C₂
    rw [hcd] at hz₁ hz₂
    rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl
    all_goals first
      | exact h01 (hc0.2.symm.trans h₁.2)
      | exact h02 (hc0.2.symm.trans h₂.2)
      | exact h12 (h₁.2.symm.trans h₂.2)

end SimpleGraph
