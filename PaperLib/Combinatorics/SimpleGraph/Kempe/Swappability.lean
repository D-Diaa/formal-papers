module

public import PaperLib.Combinatorics.SimpleGraph.Kempe.DegreeChoosability
public import PaperLib.Combinatorics.SimpleGraph.Kempe.Mixing

import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Greedy Deletion, Excess-Degree, and Neighborhood-Sharing Swappability

Bridges from degree-swappability to Erdős–Rubin–Taylor degree-choosability and Gallai trees,
the Las Vergnas–Meyniel single-vertex excess-list deletion lemma, degenerate-ordering and
non-regular $\Delta$-swappability criteria, and Cranston–Mahmoud's excess-degree, missing-color,
common-neighbor, and small-overlap swappability lemmas.

## Main declarations

- **Bridges**: `SimpleGraph.IsDegreeSwappable.isDegreeChoosable`,
  `SimpleGraph.IsDegreeSwappable.not_isGallaiTree`.
- **Single-vertex deletion & orderings**: `SimpleGraph.isListSwappable_of_induce_compl_singleton`,
  `SimpleGraph.isListSwappable_of_equiv_fin`, `SimpleGraph.isListSwappable_of_linearOrder`,
  `SimpleGraph.IsDegenerate.isKSwappable_succ`, `SimpleGraph.IsDegenerate.isKSwappable_of_pos`,
  `SimpleGraph.IsDegenerate.isListSwappable_of_pos`,
  `SimpleGraph.isKSwappable_maxDegree_of_connected_of_not_isRegularOfDegree`.
- **Excess-degree**: `SimpleGraph.isListSwappable_of_connected_of_forall_degree_le_of_exists_lt`,
  `SimpleGraph.isListSwappable_of_induce_compl_connected`,
  `SimpleGraph.isListSwappable_of_connected_of_induce_compl_connected`.
- **Edge-deletion & missing-color**: `SimpleGraph.listKempeEquiv_deleteEdges_pair_iff_of_disjoint`,
  `SimpleGraph.isListSwappable_deleteEdges_pair_iff_of_disjoint`,
  `SimpleGraph.listMixes_biUnion_listColoringsWith_sdiff`,
  `SimpleGraph.listMixes_listColoringsWith_of_mem_sdiff`.
- **Common-neighbor & small-overlap**: `SimpleGraph.listMixes_listColoringsWith_inter_of_mem_inter`,
  `SimpleGraph.listMixes_listColoringsWith_inter_union_of_mem_sdiff`,
  `SimpleGraph.listMixes_biUnion_listColoringsWith_of_neighborSet_eq`,
  `SimpleGraph.isListSwappable_of_deleteEdges_connected_of_card_inter_le_one`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Bridges to Degree-Choosability and Gallai Trees -/

section Bridges

variable {V : Type*}

/-- Every finite degree-swappable simple graph is degree-choosable. -/
theorem IsDegreeSwappable.isDegreeChoosable [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsDegreeSwappable) : G.IsDegreeChoosable := by
  rw [isDegreeChoosable_iff]; intro L hdeg
  choose L' hL'sub hL'card using fun v ↦ Finset.exists_subset_card_eq (hdeg v)
  obtain ⟨c, hc⟩ := hasListColoring_iff_exists_respectsList.mp
    (hG.isListSwappable hL'card).hasListColoring
  exact hasListColoring_iff_exists_respectsList.mpr ⟨c, hc.mono hL'sub⟩

/-- No finite degree-swappable simple graph is a Gallai tree. -/
theorem IsDegreeSwappable.not_isGallaiTree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsDegreeSwappable) : ¬ G.IsGallaiTree :=
  fun hgt ↦ not_isDegreeChoosable_of_isGallaiTree hgt hG.isDegreeChoosable

end Bridges

/-! ### 2. Single-Vertex Excess-List Deletion (Las Vergnas–Meyniel) -/

section SingleVertexDeletion

variable {V α : Type*}

private lemma exists_mem_notMem_of_card_inter_lt [DecidableEq α] {s t : Finset α}
    (h : (s ∩ t).card < s.card) : ∃ x ∈ s, x ∉ t := by
  by_contra hall; push Not at hall
  have := Finset.card_le_card fun x hx ↦ Finset.mem_inter.mpr ⟨hx, hall x hx⟩; omega

private def bicolor_compl_walk_of_notMem_support {G : SimpleGraph V} {v : V}
    {c : G.Coloring α} {a b : α} :
    ∀ {x y : {z : V | c z = a ∨ c z = b}}
      (p : (G.induce {z : V | c z = a ∨ c z = b}).Walk x y),
      (hx : x.1 ∈ ({v}ᶜ : Set V)) → (hy : y.1 ∈ ({v}ᶜ : Set V)) →
      (∀ z ∈ p.support, z.1 ≠ v) →
      ((G.induce ({v}ᶜ : Set V)).induce {z : ({v}ᶜ : Set V) | c z.1 = a ∨ c z.1 = b}).Walk
        ⟨⟨x.1, hx⟩, x.2⟩ ⟨⟨y.1, hy⟩, y.2⟩
  | _, _, .nil, _, _, _ => .nil
  | x, _, .cons (v := z) hadj q, hx, hy, hnot =>
    let hz : z.1 ∈ ({v}ᶜ : Set V) := hnot z (List.mem_cons_of_mem x q.start_mem_support)
    .cons (show ((G.induce ({v}ᶜ : Set V)).induce _).Adj ⟨⟨x.1, hx⟩, x.2⟩ ⟨⟨z.1, hz⟩, z.2⟩
      from hadj) (bicolor_compl_walk_of_notMem_support q hz hy
      fun w hw ↦ hnot w (List.mem_cons_of_mem x hw))

private lemma kempeComponent_induce_compl_subset {G : SimpleGraph V} {v : V}
    {c : G.Coloring α} {a b : α} {u w : ({v}ᶜ : Set V)}
    (hw : w ∈ (c.induce ({v}ᶜ : Set V)).kempeComponent a b u) :
    w.1 ∈ c.kempeComponent a b u.1 := by
  obtain ⟨hu, hw', ⟨p⟩⟩ := Coloring.mem_kempeComponent_iff.mp hw
  let φ : ((G.induce ({v}ᶜ : Set V)).induce {x : ({v}ᶜ : Set V) |
      (c.induce ({v}ᶜ : Set V)) x = a ∨ (c.induce ({v}ᶜ : Set V)) x = b}) →g
      G.induce {x : V | c x = a ∨ c x = b} :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_rel' := id }
  exact ⟨hu, hw', ⟨p.map φ⟩⟩

private lemma kempeComponent_induce_compl_iff {G : SimpleGraph V} {v : V}
    {c : G.Coloring α} {a b : α} {u w : ({v}ᶜ : Set V)}
    (hv : v ∉ c.kempeComponent a b u.1) :
    w ∈ (c.induce ({v}ᶜ : Set V)).kempeComponent a b u ↔ w.1 ∈ c.kempeComponent a b u.1 := by
  classical
  refine ⟨kempeComponent_induce_compl_subset, fun hw ↦ ?_⟩
  obtain ⟨hu, hw', ⟨p⟩⟩ := Coloring.mem_kempeComponent_iff.mp hw
  exact ⟨hu, hw', ⟨bicolor_compl_walk_of_notMem_support p u.2 w.2 fun z hz hzv ↦
    hv ⟨hu, hzv ▸ z.2, ⟨(p.takeUntil z hz).copy rfl (Subtype.ext hzv)⟩⟩⟩⟩

private lemma exists_two_adj_of_path_mem {G : SimpleGraph V} {S : Set V}
    {u w : S} (p : (G.induce S).Path u w) {v : S} (hvu : v ≠ u) (hvw : v ≠ w)
    (hv : v ∈ p.1.support) :
    ∃ y₁ y₂ : S, y₁ ≠ y₂ ∧ (G.induce S).Adj v y₁ ∧ (G.induce S).Adj v y₂ := by
  classical
  let h1 := p.1.takeUntil v hv; let h2 := p.1.dropUntil v hv
  have hne1 : ¬ h1.Nil := Walk.not_nil_of_ne hvu.symm
  have hne2 : ¬ h2.Nil := Walk.not_nil_of_ne hvw
  refine ⟨h1.penultimate, h2.snd, fun heq ↦ ?_, (h1.adj_penultimate hne1).symm, h2.adj_snd hne2⟩
  have hspec : h1.support ++ h2.support.tail = p.1.support := by
    rw [← Walk.support_append]; exact congrArg Walk.support (Walk.take_spec p.1 hv)
  have hmem : h2.snd ∈ h2.support.tail := by
    revert hne2; cases h2 with
    | nil => intro h; exact (h Walk.Nil.nil).elim
    | cons _ q => intro _; simp [q.start_mem_support]
  exact List.disjoint_of_nodup_append (hspec ▸ p.2.support_nodup)
    (h1.getVert_mem_support (h1.length - 1)) (show h1.penultimate ∈ h2.support.tail from heq ▸ hmem)

private lemma kempeComponent_induce_compl_iff_card_le_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {c : G.Coloring α}
    {a b : α} (hva : c v = a)
    (hcard : by classical exact ((G.neighborFinset v).filter (fun y ↦ c y = b)).card ≤ 1)
    {u w : ({v}ᶜ : Set V)} :
    w ∈ (c.induce ({v}ᶜ : Set V)).kempeComponent a b u ↔ w.1 ∈ c.kempeComponent a b u.1 := by
  classical
  refine ⟨kempeComponent_induce_compl_subset, fun hw ↦ ?_⟩
  obtain ⟨hu, hw', ⟨p⟩⟩ := Coloring.mem_kempeComponent_iff.mp hw; let q := p.toPath
  refine ⟨hu, hw', ⟨bicolor_compl_walk_of_notMem_support q.1 u.2 w.2 fun z hz hzv ↦ ?_⟩⟩
  have hv_mem : (⟨v, Or.inl hva⟩ : {x : V | c x = a ∨ c x = b}) ∈ q.1.support := by
    rwa [show (⟨v, Or.inl hva⟩ : {x : V | c x = a ∨ c x = b}) = z from Subtype.ext hzv.symm]
  obtain ⟨y₁, y₂, hyne, hadj1, hadj2⟩ := exists_two_adj_of_path_mem q
    (fun h ↦ u.2 (by simpa using congrArg Subtype.val h.symm))
    (fun h ↦ w.2 (by simpa using congrArg Subtype.val h.symm)) hv_mem
  have hyb : ∀ (y : {x : V | c x = a ∨ c x = b}), (G.induce _).Adj ⟨v, Or.inl hva⟩ y →
      y.1 ∈ (G.neighborFinset v).filter (fun z ↦ c z = b) := fun y hy ↦
    Finset.mem_filter.mpr ⟨(mem_neighborFinset G v y.1).mpr hy,
      y.2.elim (fun hya ↦ absurd (hva.trans hya.symm) (c.valid hy)) id⟩
  have hle := Finset.card_le_card (show ({y₁.1, y₂.1} : Finset V) ⊆ _ from fun z hz ↦
    (Finset.mem_insert.mp hz).elim (fun h ↦ h ▸ hyb y₁ hadj1)
      fun hz' ↦ Finset.mem_singleton.mp hz' ▸ hyb y₂ hadj2)
  rw [Finset.card_pair (fun h ↦ hyne (Subtype.ext h))] at hle; omega

private lemma kempeSwap_compl_lift_of_iff {G : SimpleGraph V} {L : V → Finset α} {v : V}
    {L' : ({v}ᶜ : Set V) → Finset α} (hsub : ∀ x : ({v}ᶜ : Set V), L' x ⊆ L x.1)
    {ψ φ : G.Coloring α} (hφ : φ.RespectsList L)
    (hφ_ind : φ.induce ({v}ᶜ : Set V) = ψ.induce ({v}ᶜ : Set V)) {a b : α} {u : ({v}ᶜ : Set V)}
    (hval : (G.induce ({v}ᶜ : Set V)).IsListValidKempeSwap L' (ψ.induce ({v}ᶜ : Set V)) a b u)
    (hiff : ∀ w : ({v}ᶜ : Set V),
      w ∈ (ψ.induce ({v}ᶜ : Set V)).kempeComponent a b u ↔ w.1 ∈ φ.kempeComponent a b u.1)
    (hv_mem : φ.kempeSwap a b u.1 v ∈ L v) :
    (φ.kempeSwap a b u.1).RespectsList L ∧
      (φ.kempeSwap a b u.1).induce ({v}ᶜ : Set V) = (ψ.induce ({v}ᶜ : Set V)).kempeSwap a b u ∧
      G.ListKempeEquiv L φ (φ.kempeSwap a b u.1) := by
  classical
  have hx_eq : ∀ x (hx : x ≠ v), φ x = ψ x := fun x hx ↦ DFunLike.congr_fun hφ_ind ⟨x, hx⟩
  have hψ'L : (φ.kempeSwap a b u.1).RespectsList L := fun x ↦ by
    by_cases hxv : x = v
    · exact hxv ▸ hv_mem
    · by_cases hm : (⟨x, hxv⟩ : ({v}ᶜ : Set V)) ∈ (ψ.induce _).kempeComponent a b u
      · rw [φ.kempeSwap_apply_of_mem_swap ((hiff ⟨x, hxv⟩).mp hm)]
        have hvalx := hval ⟨x, hxv⟩; rw [(ψ.induce _).kempeSwap_apply_of_mem_swap hm] at hvalx
        exact hsub ⟨x, hxv⟩ (by simpa [hx_eq x hxv] using hvalx)
      · rw [φ.kempeSwap_apply_of_notMem (mt (hiff ⟨x, hxv⟩).mpr hm)]; exact hφ x
  refine ⟨hψ'L, ?_, ListKempeEquiv.of_kempeSwap hφ hψ'L⟩
  ext ⟨x, hxv⟩; simp only [Coloring.induce_apply]
  by_cases hm : (⟨x, hxv⟩ : ({v}ᶜ : Set V)) ∈ (ψ.induce _).kempeComponent a b u
  · rw [φ.kempeSwap_apply_of_mem_swap ((hiff ⟨x, hxv⟩).mp hm),
      (ψ.induce _).kempeSwap_apply_of_mem_swap hm]; simp [hx_eq x hxv]
  · rw [φ.kempeSwap_apply_of_notMem (mt (hiff ⟨x, hxv⟩).mpr hm),
      (ψ.induce _).kempeSwap_apply_of_notMem hm]; exact hx_eq x hxv

private lemma lift_kempeSwap_compl_step_aux [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset α} {v : V}
    (hv : G.degree v < (L v).card) {ψ : G.Coloring α} (hψ : ψ.RespectsList L)
    {a b : α} {u : ({v}ᶜ : Set V)} (hva : ψ v = a) (hvu : v ∈ ψ.kempeComponent a b u.1)
    (hval : (G.induce ({v}ᶜ : Set V)).IsListValidKempeSwap (fun x ↦ L x.1)
      (ψ.induce ({v}ᶜ : Set V)) a b u) :
    ∃ ψ' : G.Coloring α, ψ'.RespectsList L ∧
      ψ'.induce ({v}ᶜ : Set V) = (ψ.induce ({v}ᶜ : Set V)).kempeSwap a b u ∧
      G.ListKempeEquiv L ψ ψ' := by
  classical
  let Nb := (G.neighborFinset v).filter (fun y ↦ ψ y = b)
  by_cases hcase : Nb.card ≤ 1 ∧ b ∈ L v
  · obtain ⟨hL, hind, heq⟩ := kempeSwap_compl_lift_of_iff (fun _ ↦ Finset.Subset.rfl) hψ rfl hval
      (fun _ ↦ kempeComponent_induce_compl_iff_card_le_one hva hcase.1)
      (by rw [ψ.kempeSwap_apply_of_mem_left hvu hva]; exact hcase.2)
    exact ⟨_, hL, hind, heq⟩
  · let used : Finset α := ((G.neighborFinset v).image ψ) ∪ {a, b}
    have hb_img : b ∈ (G.neighborFinset v).image ψ := by
      obtain ⟨_, _, ⟨p⟩⟩ := Coloring.mem_kempeComponent_iff.mp hvu
      have hvy := p.reverse.adj_snd (Walk.not_nil_of_ne fun h ↦ u.2 (congrArg Subtype.val h).symm)
      exact Finset.mem_image.mpr ⟨_, (mem_neighborFinset G v _).mpr hvy,
        p.reverse.snd.2.elim (fun h ↦ absurd (hva.trans h.symm) (ψ.valid hvy)) id⟩
    have hused_eq : used = insert a ((G.neighborFinset v).image ψ) := by ext z; simp [used, hb_img]
    have hcard_inter : (L v ∩ used).card ≤ G.degree v := by
      by_cases hNb2 : 2 ≤ Nb.card
      · obtain ⟨y₁, hy₁, y₂, hy₂, hyne⟩ := Finset.one_lt_card.mp hNb2
        have hsub_img : (G.neighborFinset v).image ψ ⊆
            ((G.neighborFinset v).erase y₁).image ψ := fun z hz ↦ by
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz; by_cases hwy : w = y₁
          · exact Finset.mem_image.mpr ⟨y₂, Finset.mem_erase.mpr ⟨hyne.symm,
              (Finset.mem_filter.mp hy₂).1⟩, by rw [(Finset.mem_filter.mp hy₂).2,
                ← (Finset.mem_filter.mp hy₁).2, ← hwy]⟩
          · exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hwy, hw⟩, rfl⟩
        have : 1 ≤ G.degree v := card_neighborFinset_eq_degree (G := G) (v := v) ▸
          Finset.card_pos.mpr ⟨y₁, (Finset.mem_filter.mp hy₁).1⟩
        have hsub_le : ((G.neighborFinset v).image ψ).card ≤ G.degree v - 1 := by
          refine (Finset.card_le_card hsub_img).trans (Finset.card_image_le.trans ?_)
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hy₁).1, card_neighborFinset_eq_degree]
        exact (Finset.card_le_card Finset.inter_subset_right).trans
          ((hused_eq ▸ Finset.card_insert_le _ _).trans (by omega))
      · have hbL : b ∉ L v := fun hbL ↦ hcase ⟨by omega, hbL⟩
        have hsub : L v ∩ used ⊆ insert a (((G.neighborFinset v).image ψ).erase b) := fun z hz ↦ by
          obtain ⟨hzL, hzused⟩ := Finset.mem_inter.mp hz; rw [hused_eq] at hzused
          exact (Finset.mem_insert.mp hzused).elim (fun h ↦ h ▸ Finset.mem_insert_self _ _)
            fun hzimg ↦ Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨fun h ↦ hbL (h ▸ hzL), hzimg⟩)
        have := Finset.card_pos.mpr ⟨b, hb_img⟩
        have : ((G.neighborFinset v).image ψ).card ≤ G.degree v :=
          card_neighborFinset_eq_degree (G := G) (v := v) ▸ Finset.card_image_le
        refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
        rw [Finset.card_erase_of_mem hb_img]; omega
    obtain ⟨γ, hγL, hγ_not⟩ := exists_mem_notMem_of_card_inter_lt (hcard_inter.trans_lt hv)
    have hγ_adj : ∀ y : V, G.Adj v y → ψ y ≠ γ := fun y hvy heq ↦ hγ_not
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, (mem_neighborFinset G v y).mpr hvy, heq⟩))
    let ψ₁ := ψ.recolorVertex v γ hγ_adj
    have hψ₁L : ψ₁.RespectsList L := fun x ↦ by
      by_cases hxv : x = v <;> [subst hxv; (rw [ψ.recolorVertex_of_ne v γ hγ_adj hxv]; exact hψ x)]
      simpa [ψ₁] using hγL
    have hψ₁_ind : ψ₁.induce ({v}ᶜ : Set V) = ψ.induce ({v}ᶜ : Set V) := by
      ext ⟨x, hxv⟩; exact ψ.recolorVertex_of_ne v γ hγ_adj hxv
    have hv_notMem : v ∉ ψ₁.kempeComponent a b u.1 := fun hmem ↦ by
      obtain ⟨_, hvb, _⟩ := Coloring.mem_kempeComponent_iff.mp hmem
      rw [ψ.recolorVertex_self v γ hγ_adj] at hvb
      exact hvb.elim (fun h ↦ hγ_not (Finset.mem_union_right _ (by simp [h])))
        (fun h ↦ hγ_not (Finset.mem_union_right _ (by simp [h])))
    obtain ⟨hψ₂L, hψ₂_ind, h12⟩ := kempeSwap_compl_lift_of_iff (fun _ ↦ Finset.Subset.rfl)
      hψ₁L hψ₁_ind hval (fun _ ↦ by rw [← hψ₁_ind]; exact kempeComponent_induce_compl_iff hv_notMem)
      (by rw [ψ₁.kempeSwap_apply_of_notMem hv_notMem]; exact hψ₁L v)
    exact ⟨_, hψ₂L, hψ₂_ind, (ListKempeEquiv.of_recolorVertex hψ v γ hγ_adj hγL).trans h12⟩

/-- **Single-vertex excess-list deletion (Las Vergnas–Meyniel)**: if `G.degree v < (L v).card` and
`G - v` is `L`-swappable, then `G` is `L`-swappable. -/
theorem isListSwappable_of_induce_compl_singleton [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} {v : V} (hv : G.degree v < (L v).card)
    (hsub : (G.induce ({v}ᶜ : Set V)).IsListSwappable (fun x ↦ L x.1)) :
    G.IsListSwappable L := by
  classical
  obtain ⟨c₀', hc₀'⟩ := hasListColoring_iff_exists_respectsList.mp hsub.hasListColoring
  let used₀ : Finset α := (G.neighborFinset v).attach.image
    fun u ↦ c₀' ⟨u.1, fun h ↦ (G.ne_of_adj ((mem_neighborFinset G v u.1).mp u.2)).symm h⟩
  have hused₀_lt : (L v ∩ used₀).card < (L v).card := by
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := L v) (s₂ := used₀))
    have : used₀.card ≤ G.degree v := by
      rw [← card_neighborFinset_eq_degree, ← Finset.card_attach (s := G.neighborFinset v)]
      exact Finset.card_image_le
    omega
  obtain ⟨a₀, ha₀L, ha₀_not⟩ := exists_mem_notMem_of_card_inter_lt hused₀_lt
  have ha₀_adj : ∀ u : V, G.Adj v u → ∀ hu : u ∈ ({v}ᶜ : Set V), c₀' ⟨u, hu⟩ ≠ a₀ :=
    fun u huv _ heq ↦ ha₀_not (Finset.mem_image.mpr
      ⟨⟨u, (mem_neighborFinset G v u).mpr huv⟩, Finset.mem_attach _ _, heq⟩)
  let c₀ : G.Coloring α := Coloring.mk (fun x ↦ if hx : x = v then a₀ else c₀' ⟨x, hx⟩)
    fun {x y} hxy ↦ by
      by_cases hx : x = v <;> by_cases hy : y = v <;> simp only [hx, hy, ↓reduceDIte]
      · exact absurd (hx.trans hy.symm) hxy.ne
      · exact (ha₀_adj y (hx ▸ hxy) hy).symm
      · exact ha₀_adj x (hy ▸ hxy).symm hx
      · exact c₀'.valid hxy
  have hc₀L : c₀.RespectsList L := fun x ↦ by
    change (if h : x = v then a₀ else c₀' ⟨x, h⟩) ∈ L x
    by_cases hx : x = v <;> simp only [hx, ↓reduceDIte] <;> [exact ha₀L; exact hc₀' ⟨x, hx⟩]
  refine isListSwappable_iff.mpr ⟨hasListColoring_iff_exists_respectsList.mpr ⟨c₀, hc₀L⟩,
    fun c₁ c₂ hc₁ hc₂ ↦ ?_⟩
  suffices h : ∀ d' : (G.induce ({v}ᶜ : Set V)).Coloring α,
      (G.induce ({v}ᶜ : Set V)).ListKempeEquiv (fun x ↦ L x.1) (c₁.induce ({v}ᶜ : Set V)) d' →
      ∃ ψ : G.Coloring α, ψ.RespectsList L ∧ ψ.induce ({v}ᶜ : Set V) = d' ∧
        G.ListKempeEquiv L c₁ ψ by
    obtain ⟨ψ, hψL, hψ_ind, h1⟩ := h _ (hsub.2 _ _ (hc₁.induce _) (hc₂.induce _))
    have hadj : ∀ y : V, G.Adj v y → ψ y ≠ c₂ v := fun y hvy ↦ by
      have hy := DFunLike.congr_fun hψ_ind ⟨y, hvy.ne.symm⟩
      simp only [Coloring.induce_apply] at hy; rw [hy]; exact (c₂.valid hvy).symm
    have hrec_eq : ψ.recolorVertex v (c₂ v) hadj = c₂ := by
      ext x; by_cases hxv : x = v <;> [rw [hxv, ψ.recolorVertex_self];
        (rw [ψ.recolorVertex_of_ne v (c₂ v) hadj hxv];
          simpa using DFunLike.congr_fun hψ_ind ⟨x, hxv⟩)]
    exact h1.trans (hrec_eq ▸ ListKempeEquiv.of_recolorVertex hψL v (c₂ v) hadj (hc₂ v))
  intro d' hd'; rw [listKempeEquiv_iff] at hd'; induction hd' with
  | refl => exact ⟨c₁, hc₁, rfl, ListKempeEquiv.refl c₁⟩
  | @tail b' _ _ hstep ih =>
    obtain ⟨ψ, hψL, rfl, hc₁ψ⟩ := ih; obtain ⟨_, a, b, u, rfl, hval⟩ := listKempeStep_iff.mp hstep
    by_cases hvu : v ∈ ψ.kempeComponent a b u.1
    · rcases ψ.kempeComponent_subset_bicolor a b u.1 hvu with hva | hvb
      · obtain ⟨ψ', hψ'L, hψ'_ind, hψψ'⟩ := lift_kempeSwap_compl_step_aux hv hψL hva hvu hval
        exact ⟨ψ', hψ'L, hψ'_ind, hc₁ψ.trans hψψ'⟩
      · obtain ⟨ψ', hψ'L, hψ'_ind, hψψ'⟩ := lift_kempeSwap_compl_step_aux hv hψL hvb
          (ψ.kempeComponent_symm a b u.1 ▸ hvu) ((isListValidKempeSwap_symm _ _ _ a b u).mp hval)
        exact ⟨ψ', hψ'L, by simpa [Coloring.kempeSwap_symm] using hψ'_ind, hc₁ψ.trans hψψ'⟩
    · obtain ⟨hψ'L, hψ'_ind, hψψ'⟩ := kempeSwap_compl_lift_of_iff
        (fun _ ↦ Finset.Subset.rfl) hψL rfl hval (fun _ ↦ kempeComponent_induce_compl_iff hvu)
        (by rw [ψ.kempeSwap_apply_of_notMem hvu]; exact hψL v)
      exact ⟨_, hψ'L, hψ'_ind, hc₁ψ.trans hψψ'⟩

end SingleVertexDeletion

/-! ### 3. Degenerate Orderings and Excess-Degree Swappability -/

section OrderingAndExcessDegree

variable {V α : Type*}

/-- **Vertex-order swappability**: if a finite graph admits a vertex ordering `σ : Fin n ≃ V`
such that every vertex `σ i` has fewer than `(L (σ i)).card` earlier neighbors, then `G` is
`L`-swappable. -/
theorem isListSwappable_of_equiv_fin {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (σ : Fin n ≃ V)
    (hord : ∀ i : Fin n,
      ((Finset.univ.filter (· < i)).filter (fun j ↦ G.Adj (σ i) (σ j))).card < (L (σ i)).card) :
    G.IsListSwappable L := by
  induction n generalizing V with
  | zero =>
    have : IsEmpty V := σ.symm.isEmpty
    exact isListSwappable_iff.mpr
      ⟨hasListColoring_iff_exists_respectsList.mpr ⟨Coloring.ofIsEmpty, fun v ↦ isEmptyElim v⟩,
        fun c₁ c₂ _ _ ↦ by rw [show c₁ = c₂ from by ext v; exact isEmptyElim v]⟩
  | succ m ih =>
    let _ : Fintype V := Fintype.ofEquiv (Fin (m + 1)) σ; classical
    let v : V := σ (Fin.last m)
    let σ' : Fin m ≃ ({v}ᶜ : Set V) :=
      { toFun := fun k ↦ ⟨σ k.castSucc, fun h ↦ Fin.castSucc_ne_last k (σ.injective h)⟩
        invFun := fun x ↦ (σ.symm x.1).castPred fun h ↦ x.2 (by simpa [v] using congrArg σ h)
        left_inv := fun k ↦ Fin.ext (by simp), right_inv := fun x ↦ Subtype.ext (by simp) }
    refine isListSwappable_of_induce_compl_singleton ?_ (ih σ' fun k ↦ ?_)
    · rw [← card_neighborFinset_eq_degree]
      refine (Finset.card_le_card (s := G.neighborFinset v)
        (t := ((Finset.univ.filter (· < Fin.last m)).filter
          (fun j ↦ G.Adj (σ (Fin.last m)) (σ j))).map σ.toEmbedding) fun u hu ↦ ?_).trans_lt
        (by simpa [Finset.card_map] using hord (Fin.last m))
      rw [mem_neighborFinset] at hu
      exact Finset.mem_map.mpr ⟨σ.symm u, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_last_iff_ne_last.mpr fun h ↦
          hu.ne (by rw [← σ.apply_symm_apply u, h])⟩, by simpa [v] using hu⟩,
        σ.apply_symm_apply u⟩
    · have himg : ((Finset.univ.filter (· < k)).filter
          (fun j ↦ (G.induce ({v}ᶜ : Set V)).Adj (σ' k) (σ' j))).map Fin.castSuccEmb ⊆
          (Finset.univ.filter (· < k.castSucc)).filter (fun j ↦ G.Adj (σ k.castSucc) (σ j)) := by
        intro j hj; obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
        exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hj'.1, hj'.2⟩
      exact ((Finset.card_map Fin.castSuccEmb).symm.le.trans (Finset.card_le_card himg)).trans_lt
        (hord k.castSucc)

/-- **Linear-order swappability**: if every vertex `x` in a linearly ordered finite graph has
fewer than `(L x).card` smaller neighbors, then `G` is `L`-swappable. -/
theorem isListSwappable_of_linearOrder [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α}
    (hord : ∀ x : V, ((G.neighborFinset x).filter (· < x)).card < (L x).card) :
    G.IsListSwappable L := by
  let e : Fin (Fintype.card V) ≃o V := Fintype.orderIsoFinOfCardEq V rfl
  refine isListSwappable_of_equiv_fin e.toEquiv fun i ↦ ?_
  have hsub : ((Finset.univ.filter (· < i)).filter
      (fun j ↦ G.Adj (e i) (e j))).map e.toEquiv.toEmbedding ⊆
      (G.neighborFinset (e i)).filter (· < e i) := fun u hu ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨(mem_neighborFinset G _ _).mpr hj.2, e.lt_iff_lt.mpr hj.1⟩
  exact ((Finset.card_map _).symm.le.trans (Finset.card_le_card hsub)).trans_lt (hord (e i))

/-- Every `d`-degenerate simple graph is `(d + 1)`-swappable. -/
theorem IsDegenerate.isKSwappable_succ {G : SimpleGraph V} {d : ℕ} (h : G.IsDegenerate d) :
    G.IsKSwappable (d + 1) := by
  classical
  rw [isKSwappable_iff, isFSwappable_iff]; intro L hL
  obtain ⟨σ, hσ⟩ := isDegenerate_iff.mp h; refine isListSwappable_of_equiv_fin σ fun i ↦ ?_
  rw [show (Finset.univ.filter (· < i)).filter (fun j ↦ G.Adj (σ i) (σ j)) =
    G.earlierNeighborFinset σ i by ext j; simp [mem_earlierNeighborFinset, G.adj_comm], hL (σ i)]
  exact (isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp hσ i).trans_lt
    (Nat.lt_succ_self d)

/-- Every `(k - 1)`-degenerate simple graph with `1 ≤ k` is `k`-swappable. -/
theorem IsDegenerate.isKSwappable_of_pos {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (h : G.IsDegenerate (k - 1)) : G.IsKSwappable k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); exact h.isKSwappable_succ

/-- Every `(k - 1)`-degenerate simple graph (`1 ≤ k`) is `L`-swappable for any `k`-assignment `L`
over any color type `α`. -/
theorem IsDegenerate.isListSwappable_of_pos {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (h : G.IsDegenerate (k - 1)) {L : V → Finset α} (hL : ∀ v : V, (L v).card = k) :
    G.IsListSwappable L := by
  obtain ⟨σ, _⟩ := isDegenerate_iff.mp h; have : Finite V := Finite.of_equiv _ σ
  exact (h.isKSwappable_of_pos hk).isListSwappable hL

private lemma dist_reverse_snd_lt {W : Type*} {H : SimpleGraph W} {w z : W} (hzw : z ≠ w)
    {p : H.Walk w z} (hp : p.length = H.dist w z) : H.dist w p.reverse.snd < H.dist w z := by
  have hne : ¬ p.reverse.Nil := Walk.not_nil_of_ne hzw
  have := Walk.length_tail_add_one hne
  have : H.dist w p.reverse.snd ≤ p.reverse.tail.length := dist_comm ▸ dist_le _
  have : p.reverse.length = H.dist w z := by simpa using hp
  omega

private lemma card_filter_lt_lt_degree_of_adj_lt [Fintype V] (ordV : LinearOrder V)
    {G : SimpleGraph V} [DecidableRel G.Adj] {z u : V} (hadj : G.Adj z u)
    (hlt : (@LT.lt V ordV.toLT) z u) :
    (@Finset.filter V (fun y ↦ (@LT.lt V ordV.toLT) y z) _ (G.neighborFinset z)).card <
      G.degree z :=
  card_neighborFinset_eq_degree (G := G) (v := z) ▸ Finset.card_lt_card
    ⟨Finset.filter_subset _ _, fun hsub ↦ lt_asymm hlt
      (Finset.mem_filter.mp (hsub ((mem_neighborFinset G z u).mpr hadj))).2⟩

/-- **Excess-degree swappability**: a finite connected graph with `G.degree v ≤ (L v).card` for all
`v` and strict inequality `G.degree w < (L w).card` at some vertex `w` is `L`-swappable. -/
theorem isListSwappable_of_connected_of_forall_degree_le_of_exists_lt [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset α} (hconn : G.Connected)
    (hdeg : ∀ v : V, G.degree v ≤ (L v).card) (hlt : ∃ w : V, G.degree w < (L w).card) :
    G.IsListSwappable L := by
  classical
  obtain ⟨w, hw⟩ := hlt; let σ₀ : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let key : V → ℕᵒᵈ ×ₗ Fin (Fintype.card V) := fun z ↦ (OrderDual.toDual (G.dist w z), σ₀.symm z)
  let ordV : LinearOrder V := LinearOrder.lift' key fun _ _ h ↦ σ₀.symm.injective (congrArg (·.2) h)
  refine @isListSwappable_of_linearOrder V α _ ordV G _ L fun z ↦ ?_
  by_cases hzw : z = w
  · subst hzw; exact (Finset.card_filter_le _ _).trans_lt (by rwa [card_neighborFinset_eq_degree])
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist w z
    exact (card_filter_lt_lt_degree_of_adj_lt ordV (p.reverse.adj_snd (Walk.not_nil_of_ne hzw))
      (Prod.Lex.lt_iff.mpr (Or.inl (show OrderDual.toDual (G.dist w z) <
        OrderDual.toDual (G.dist w p.reverse.snd) from dist_reverse_snd_lt hzw hp)))).trans_le
      (hdeg z)

/-- Every finite connected non-regular simple graph is `G.maxDegree`-swappable. -/
theorem isKSwappable_maxDegree_of_connected_of_not_isRegularOfDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : ¬ G.IsRegularOfDegree G.maxDegree) : G.IsKSwappable G.maxDegree := by
  rw [isKSwappable_iff, isFSwappable_iff]; intro L hL
  refine isListSwappable_of_connected_of_forall_degree_le_of_exists_lt hconn
    (fun v ↦ by rw [hL v]; exact G.degree_le_maxDegree v) ?_
  by_contra hall; push Not at hall
  exact hreg fun v ↦ le_antisymm (G.degree_le_maxDegree v) (by rw [← hL v]; exact hall v)

/-- **Rooted first-vertex swappability**: if `G - x` is connected, `1 ≤ (L x).card`,
`G.degree v.1 ≤ (L v.1).card` for all `v ≠ x`, and some `w ≠ x` satisfies
`G.degree w.1 < (L w.1).card`, then `G` is `L`-swappable (without assuming `G` is connected). -/
theorem isListSwappable_of_induce_compl_connected [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} {x : V}
    (hconn : (G.induce ({x}ᶜ : Set V)).Connected) (hxL : 1 ≤ (L x).card)
    (hdeg : ∀ v : ({x}ᶜ : Set V), G.degree v.1 ≤ (L v.1).card)
    (hlt : ∃ w : ({x}ᶜ : Set V), G.degree w.1 < (L w.1).card) :
    G.IsListSwappable L := by
  classical
  obtain ⟨w, hw⟩ := hlt; let σ₀ : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let H := G.induce ({x}ᶜ : Set V)
  let key : V → ℕ ×ₗ ℕᵒᵈ ×ₗ Fin (Fintype.card V) := fun z ↦
    if hz : z = x then (0, OrderDual.toDual 0, σ₀.symm z)
    else (1, OrderDual.toDual (H.dist w ⟨z, hz⟩), σ₀.symm z)
  have hkey_inj : Function.Injective key := fun a b h ↦ by
    by_cases ha : a = x <;> by_cases hb : b = x <;> simp only [key, ha, hb, ↓reduceDIte] at h
    · exact ha.trans hb.symm
    · have : (0 : ℕ) = 1 := congrArg Prod.fst h; omega
    · have : (1 : ℕ) = 0 := congrArg Prod.fst h; omega
    · exact σ₀.symm.injective (congrArg (·.2.2) h)
  let ordV : LinearOrder V := LinearOrder.lift' key hkey_inj
  refine @isListSwappable_of_linearOrder V α _ ordV G _ L fun z ↦ ?_
  by_cases hzx : z = x
  · subst hzx
    have hempty : (@Finset.filter V (fun y ↦ (@LT.lt V ordV.toLT) y z) _
        (G.neighborFinset z)) = ∅ := by
      ext y; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hlt; change key y < key z at hlt
      by_cases hy : y = z <;> [subst hy; simp only [key, hy, ↓reduceDIte] at hlt]
      · exact lt_irrefl _ hlt
      · rcases Prod.Lex.lt_iff.mp hlt with h0 | ⟨h0, _⟩ <;>
          [change (1 : ℕ) < 0 at h0; change (1 : ℕ) = 0 at h0] <;> omega
    rw [hempty, Finset.card_empty]; exact hxL
  · let z' : ({x}ᶜ : Set V) := ⟨z, hzx⟩
    by_cases hzw : z' = w
    · rw [show z = w.1 from congrArg Subtype.val hzw]
      exact (Finset.card_filter_le _ _).trans_lt (by rwa [card_neighborFinset_eq_degree])
    · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist w z'
      let u' : ({x}ᶜ : Set V) := p.reverse.snd; have hu'x : u'.1 ≠ x := u'.2
      have hlt_ord : (@LT.lt V ordV.toLT) z u'.1 := by
        change key z < key u'.1; simp only [key, hzx, hu'x, ↓reduceDIte]
        exact Prod.Lex.lt_iff.mpr
          (Or.inr ⟨rfl, Prod.Lex.lt_iff.mpr (Or.inl (dist_reverse_snd_lt hzw hp))⟩)
      exact (card_filter_lt_lt_degree_of_adj_lt ordV
        (p.reverse.adj_snd (Walk.not_nil_of_ne hzw)) hlt_ord).trans_le (hdeg z')

/-- **Excess-degree swappability with a non-cut singleton**: if `G` and `G - x` are connected,
`1 ≤ (L x).card`, `G.degree v ≤ (L v).card` for all `v ≠ x`, and some vertex `w` satisfies
`G.degree w < (L w).card`, then `G` is `L`-swappable. -/
theorem isListSwappable_of_connected_of_induce_compl_connected [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} {x : V} (hconn : G.Connected)
    (hconn_sub : (G.induce ({x}ᶜ : Set V)).Connected) (hxL : 1 ≤ (L x).card)
    (hdeg : ∀ v : V, v ≠ x → G.degree v ≤ (L v).card) (hlt : ∃ w : V, G.degree w < (L w).card) :
    G.IsListSwappable L := by
  obtain ⟨w, hw⟩ := hlt; by_cases hwx : w = x
  · subst hwx; exact isListSwappable_of_connected_of_forall_degree_le_of_exists_lt hconn
      (fun v ↦ by by_cases hvx : v = w <;> [exact hvx ▸ hw.le; exact hdeg v hvx]) ⟨w, hw⟩
  · exact isListSwappable_of_induce_compl_connected hconn_sub hxL (fun v ↦ hdeg v.1 v.2)
      ⟨⟨w, hwx⟩, hw⟩

end OrderingAndExcessDegree

/-! ### 4. Edge-Deletion Reduction and Missing-Color Mixing -/

section EdgeDeletionAndMissingColor

variable {V α : Type*}

private def toDeleteEdgesPair (G : SimpleGraph V) (u v : V) (c : G.Coloring α) :
    (G.deleteEdges {s(u, v)}).Coloring α :=
  c.comp (Hom.ofLE (G.deleteEdges_le {s(u, v)}))

private lemma exists_coloring_of_deleteEdges_pair_disjoint {G : SimpleGraph V}
    {L : V → Finset α} {u v : V} (hdisj : Disjoint (L u) (L v))
    {c' : (G.deleteEdges {s(u, v)}).Coloring α} (hc' : c'.RespectsList L) :
    ∃ c : G.Coloring α, c.RespectsList L ∧ toDeleteEdgesPair G u v c = c' := by
  refine ⟨Coloring.mk c' fun {p q} hpq ↦ ?_, hc', by ext w; rfl⟩
  by_cases h' : (G.deleteEdges {s(u, v)}).Adj p q
  · exact c'.valid h'
  · have heq : s(p, q) = s(u, v) := by by_contra hne; exact h' (deleteEdges_adj.mpr ⟨hpq, hne⟩)
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun h ↦ Finset.disjoint_left.mp hdisj (hc' _) (h ▸ hc' _)
    · exact fun h ↦ Finset.disjoint_left.mp hdisj (hc' _) (h.symm ▸ hc' _)

private lemma degree_deleteEdges_pair_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (u v z : V) [DecidableRel (G.deleteEdges {s(u, v)}).Adj] :
    (G.deleteEdges {s(u, v)}).degree z ≤ G.degree z :=
  card_neighborFinset_eq_degree (G := G.deleteEdges {s(u, v)}) (v := z) ▸
    card_neighborFinset_eq_degree (G := G) (v := z) ▸ Finset.card_le_card fun _ hy ↦
      (mem_neighborFinset _ _ _).mpr (G.deleteEdges_le _ ((mem_neighborFinset _ _ _).mp hy))

private lemma degree_deleteEdges_pair_lt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v a b : V} (hab : G.Adj a b) (heq : s(a, b) = s(u, v))
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] :
    (G.deleteEdges {s(u, v)}).degree a < G.degree a := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_lt_card ⟨fun _ hy ↦ (mem_neighborFinset _ _ _).mpr
    (G.deleteEdges_le _ ((mem_neighborFinset _ _ _).mp hy)), fun hsub ↦ ?_⟩
  have hmem := hsub ((mem_neighborFinset G a b).mpr hab)
  rw [mem_neighborFinset, deleteEdges_adj] at hmem; exact hmem.2 heq

private lemma kempeComponent_deleteEdges_pair_eq_of_disjoint {G : SimpleGraph V}
    {L : V → Finset α} {u v : V} (hdisj : Disjoint (L u) (L v))
    {c : G.Coloring α} (hc : c.RespectsList L) {a b : α} {z : V}
    (hvalid : G.IsListValidKempeSwap L c a b z ∨
      (G.deleteEdges {s(u, v)}).IsListValidKempeSwap L (toDeleteEdgesPair G u v c) a b z) :
    c.kempeComponent a b z = (toDeleteEdgesPair G u v c).kempeComponent a b z := by
  classical
  let G' := G.deleteEdges {s(u, v)}; let c' : G'.Coloring α := toDeleteEdgesPair G u v c
  have hsub_right : c'.kempeComponent a b z ⊆ c.kempeComponent a b z := fun w hw ↦ by
    obtain ⟨hz, hw', ⟨p⟩⟩ := Coloring.mem_kempeComponent_iff.mp hw
    let φ : G'.induce {x | c' x = a ∨ c' x = b} →g G.induce {x | c x = a ∨ c x = b} :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, map_rel' := fun h ↦ G.deleteEdges_le _ h }
    exact ⟨hz, hw', ⟨p.map φ⟩⟩
  refine Set.Subset.antisymm (fun w hw ↦ ?_) hsub_right
  obtain ⟨hz, _, ⟨p⟩⟩ := Coloring.mem_kempeComponent_iff.mp hw
  suffices hwalk : ∀ {x y : {x : V | c x = a ∨ c x = b}},
      (G.induce {x | c x = a ∨ c x = b}).Walk x y →
      x.1 ∈ c'.kempeComponent a b z → y.1 ∈ c'.kempeComponent a b z from
    hwalk p (Coloring.mem_kempeComponent_self_iff.mpr hz)
  intro x y q hx'; induction q with
  | nil => exact hx'
  | @cons x₀ y₀ _ hxy q' ih =>
    apply ih
    have haux : ∀ {H : SimpleGraph V} {d : H.Coloring α} (hd : d.RespectsList L),
        H.IsListValidKempeSwap L d a b z → x₀.1 ∈ d.kempeComponent a b z →
        a ∈ L x₀.1 ∧ b ∈ L x₀.1 := fun {H} {d} hd hvd hx ↦ by
      have hiff := (isListValidKempeSwap_iff_forall_mem_kempeComponent hd a b z).mp hvd x₀.1 hx
      exact (d.kempeComponent_subset_bicolor a b z hx).elim
        (fun h ↦ ⟨Eq.mp (congrArg (· ∈ L x₀.1) h) (hd x₀.1), hiff.1 h⟩)
        (fun h ↦ ⟨hiff.2 h, Eq.mp (congrArg (· ∈ L x₀.1) h) (hd x₀.1)⟩)
    have hx_ab := hvalid.elim (fun hv ↦ haux hc hv (hsub_right hx'))
      (fun hv ↦ haux (H := G') hc hv hx')
    refine c'.kempeComponent_adj_mem hx' (deleteEdges_adj.mpr ⟨hxy, fun heq ↦ ?_⟩) y₀.2
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
    rcases heq with ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩
    · exact y₀.2.elim (fun h ↦ Finset.disjoint_left.mp hdisj (hxu ▸ hx_ab.1) (h ▸ hyv ▸ hc _))
        (fun h ↦ Finset.disjoint_left.mp hdisj (hxu ▸ hx_ab.2) (h ▸ hyv ▸ hc _))
    · exact y₀.2.elim (fun h ↦ Finset.disjoint_right.mp hdisj (hxv ▸ hx_ab.1) (h ▸ hyu ▸ hc _))
        (fun h ↦ Finset.disjoint_right.mp hdisj (hxv ▸ hx_ab.2) (h ▸ hyu ▸ hc _))

private lemma kempeSwap_toDeleteEdgesPair {G : SimpleGraph V}
    {L : V → Finset α} {u v : V} (hdisj : Disjoint (L u) (L v))
    {c : G.Coloring α} (hc : c.RespectsList L) {a b : α} {z : V}
    (hvalid : G.IsListValidKempeSwap L c a b z ∨
      (G.deleteEdges {s(u, v)}).IsListValidKempeSwap L (toDeleteEdgesPair G u v c) a b z) :
    toDeleteEdgesPair G u v (c.kempeSwap a b z) = (toDeleteEdgesPair G u v c).kempeSwap a b z := by
  classical
  have hcomp := kempeComponent_deleteEdges_pair_eq_of_disjoint hdisj hc hvalid
  ext w; change c.kempeSwap a b z w = (toDeleteEdgesPair G u v c).kempeSwap a b z w
  by_cases hm : w ∈ c.kempeComponent a b z <;>
    [rw [c.kempeSwap_apply_of_mem_swap hm,
      (toDeleteEdgesPair G u v c).kempeSwap_apply_of_mem_swap (hcomp ▸ hm)];
     rw [c.kempeSwap_apply_of_notMem hm,
      (toDeleteEdgesPair G u v c).kempeSwap_apply_of_notMem (hcomp ▸ hm)]] <;> rfl

/-- Deleting an edge `s(u, v)` whose endpoint lists are disjoint preserves and reflects
`ListKempeEquiv`. -/
theorem listKempeEquiv_deleteEdges_pair_iff_of_disjoint {G : SimpleGraph V}
    {L : V → Finset α} {u v : V} (hdisj : Disjoint (L u) (L v))
    {c₁ c₂ : G.Coloring α} :
    G.ListKempeEquiv L c₁ c₂ ↔
      (G.deleteEdges {s(u, v)}).ListKempeEquiv L
        (c₁.comp (Hom.ofLE (G.deleteEdges_le {s(u, v)})))
        (c₂.comp (Hom.ofLE (G.deleteEdges_le {s(u, v)}))) := by
  let G' := G.deleteEdges {s(u, v)}
  change G.ListKempeEquiv L c₁ c₂ ↔
    G'.ListKempeEquiv L (toDeleteEdgesPair G u v c₁) (toDeleteEdgesPair G u v c₂)
  constructor
  · intro h; rw [listKempeEquiv_iff] at h; induction h with
    | refl => exact ListKempeEquiv.refl _
    | @tail b _ _ hstep ih =>
      obtain ⟨hb, x, y, z, rfl, hval⟩ := listKempeStep_iff.mp hstep
      have hsw := kempeSwap_toDeleteEdgesPair hdisj hb (Or.inl hval)
      have hval' : G'.IsListValidKempeSwap L (toDeleteEdgesPair G u v b) x y z := by
        rw [isListValidKempeSwap_iff] at hval ⊢; rwa [← hsw]
      exact ih.trans (hsw ▸ ListKempeEquiv.of_kempeSwap (c := toDeleteEdgesPair G u v b) hb hval')
  · intro h; by_cases hc₁ : c₁.RespectsList L
    · have hc₂ := ListKempeEquiv.respectsList_right_of_left h hc₁; rw [listKempeEquiv_iff] at h
      suffices ∀ d' : G'.Coloring α,
          Relation.ReflTransGen (G'.ListKempeStep L) (toDeleteEdgesPair G u v c₁) d' →
          ∀ d : G.Coloring α, toDeleteEdgesPair G u v d = d' → d.RespectsList L →
          G.ListKempeEquiv L c₁ d from this (toDeleteEdgesPair G u v c₂) h c₂ rfl hc₂
      intro d' hd'; induction hd' with
      | refl => intro d hd _; rw [show c₁ = d from by ext w; exact (DFunLike.congr_fun hd w).symm]
      | @tail b' _ _ hstep ih =>
        intro d hd hdL; obtain ⟨hb', x, y, z, rfl, hval⟩ := listKempeStep_iff.mp hstep
        obtain ⟨bG, hbG, hbg'⟩ := exists_coloring_of_deleteEdges_pair_disjoint hdisj hb'
        have hsw := kempeSwap_toDeleteEdgesPair hdisj hbG (Or.inr (hbg' ▸ hval))
        have hbeq : bG.kempeSwap x y z = d := by
          ext w; exact DFunLike.congr_fun (hsw.trans (hbg'.symm ▸ hd.symm)) w
        refine (ih bG hbg' hbG).trans (hbeq ▸ ListKempeEquiv.of_kempeSwap hbG ?_)
        rw [isListValidKempeSwap_iff, hbeq]; exact hdL
    · rw [listKempeEquiv_iff] at h
      rcases Relation.ReflTransGen.cases_head h with heq' | ⟨_, hstep, _⟩
      · rw [show c₁ = c₂ from by ext w; exact DFunLike.congr_fun heq' w]
      · exact absurd (listKempeStep_iff.mp hstep).1 hc₁

/-- Deleting an edge `s(u, v)` whose endpoint lists are disjoint preserves and reflects
`IsListSwappable`. -/
theorem isListSwappable_deleteEdges_pair_iff_of_disjoint {G : SimpleGraph V}
    {L : V → Finset α} {u v : V} (hdisj : Disjoint (L u) (L v)) :
    G.IsListSwappable L ↔ (G.deleteEdges {s(u, v)}).IsListSwappable L := by
  rw [isListSwappable_iff, isListSwappable_iff]; constructor
  · rintro ⟨hcol, hmix⟩; obtain ⟨c₀, hc₀⟩ := hasListColoring_iff_exists_respectsList.mp hcol
    refine ⟨hasListColoring_iff_exists_respectsList.mpr ⟨toDeleteEdgesPair G u v c₀, hc₀⟩,
      fun c₁' c₂' hc₁' hc₂' ↦ ?_⟩
    obtain ⟨c₁, hc₁, rfl⟩ := exists_coloring_of_deleteEdges_pair_disjoint hdisj hc₁'
    obtain ⟨c₂, hc₂, rfl⟩ := exists_coloring_of_deleteEdges_pair_disjoint hdisj hc₂'
    exact (listKempeEquiv_deleteEdges_pair_iff_of_disjoint hdisj).mp (hmix c₁ c₂ hc₁ hc₂)
  · rintro ⟨hcol', hmix'⟩; obtain ⟨c₀', hc₀'⟩ := hasListColoring_iff_exists_respectsList.mp hcol'
    obtain ⟨c₀, hc₀, _⟩ := exists_coloring_of_deleteEdges_pair_disjoint hdisj hc₀'
    exact ⟨hasListColoring_iff_exists_respectsList.mpr ⟨c₀, hc₀⟩, fun c₁ c₂ hc₁ hc₂ ↦
      (listKempeEquiv_deleteEdges_pair_iff_of_disjoint hdisj).mpr
        (hmix' (toDeleteEdgesPair G u v c₁) (toDeleteEdgesPair G u v c₂) hc₁ hc₂)⟩

private lemma listMixes_sdiff_subset_aux [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableEq α] {L : V → Finset α} {w x : V}
    (hconn : (G.induce ({x}ᶜ : Set V)).Connected) (hwx : G.Adj w x)
    (hdeg : ∀ v : V, G.degree v ≤ (L v).card) {A : Finset α} (hAne : A.Nonempty)
    (hAsub : A ⊆ L x \ L w) :
    (⋃ a ∈ A, G.listColoringsWith L x a).Nonempty ∧
      G.ListMixes L (⋃ a ∈ A, G.listColoringsWith L x a) := by
  classical
  let LA := Function.update L x A; let G' := G.deleteEdges {s(w, x)}
  have hLA_sub : ∀ z, LA z ⊆ L z := fun z ↦ by
    by_cases hzx : z = x <;> [subst hzx; simp [LA, Function.update_of_ne hzx]]
    simpa [LA] using hAsub.trans Finset.sdiff_subset
  have hdisj : Disjoint (LA w) (LA x) := by
    simp only [LA, Function.update_self, Function.update_of_ne hwx.ne]
    exact Finset.disjoint_right.mpr fun a ha hwa ↦ (Finset.mem_sdiff.mp (hAsub ha)).2 hwa
  let hiso : G'.induce ({x}ᶜ : Set V) ≃g G.induce ({x}ᶜ : Set V) :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {p q} ↦ ⟨fun h ↦ show (G'.induce _).Adj p q from
        deleteEdges_adj.mpr ⟨h, fun heq ↦ by
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
          rcases heq with ⟨_, hqx⟩ | ⟨hpx, _⟩ <;> [exact q.2 hqx; exact p.2 hpx]⟩,
        fun h ↦ G.deleteEdges_le {s(w, x)} h⟩ }
  have hswap := (isListSwappable_deleteEdges_pair_iff_of_disjoint hdisj).mpr
    (isListSwappable_of_induce_compl_connected (hiso.symm.connected_iff.mp hconn)
      (by simpa [LA] using hAne.card_pos)
      (fun v ↦ by simpa [LA, Function.update_of_ne v.2] using
        (degree_deleteEdges_pair_le w x v.1).trans (hdeg v.1))
      ⟨⟨w, hwx.ne⟩, by simpa [LA, Function.update_of_ne hwx.ne] using
        (degree_deleteEdges_pair_lt hwx rfl).trans_le (hdeg w)⟩)
  have heq_set : {c : G.Coloring α | c.RespectsList LA} = ⋃ a ∈ A, G.listColoringsWith L x a := by
    ext c; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_listColoringsWith_iff,
      Coloring.respectsList_iff]
    refine ⟨fun hc ↦ ⟨c x, by simpa [LA] using hc x, fun v ↦ hLA_sub v (hc v), rfl⟩,
      fun ⟨a, haA, hcL, hcx⟩ v ↦ ?_⟩
    by_cases hvx : v = x <;> [subst hvx; simpa [LA, Function.update_of_ne hvx] using hcL v]
    simpa [LA, ← hcx] using haA
  obtain ⟨c₀, hc₀⟩ := hasListColoring_iff_exists_respectsList.mp hswap.hasListColoring
  refine ⟨⟨c₀, heq_set ▸ hc₀⟩, ?_⟩; rw [listMixes_iff, ← heq_set]
  exact fun c₁ hc₁ c₂ hc₂ ↦ (hswap.2 c₁ c₂ hc₁ hc₂).mono_list hLA_sub

/-- **Missing-color mixing (union form)**: if `G - x` is connected, `G.Adj w x`, and
`G.degree v ≤ (L v).card` for all `v`, then `⋃ a ∈ L x \ L w, G.listColoringsWith L x a`
`L`-mixes. -/
theorem listMixes_biUnion_listColoringsWith_sdiff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableEq α] {L : V → Finset α} {w x : V}
    (hconn : (G.induce ({x}ᶜ : Set V)).Connected) (hwx : G.Adj w x)
    (hdeg : ∀ v : V, G.degree v ≤ (L v).card) :
    G.ListMixes L (⋃ a ∈ L x \ L w, G.listColoringsWith L x a) := by
  by_cases hne : (L x \ L w).Nonempty
  · exact (listMixes_sdiff_subset_aux hconn hwx hdeg hne Finset.Subset.rfl).2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp [listMixes_iff]

/-- **Missing-color mixing (singleton form)**: if `G - x` is connected, `G.Adj w x`,
`G.degree v ≤ (L v).card` for all `v`, and `a ∈ L x \ L w`, then `G.listColoringsWith L x a`
is nonempty and `L`-mixes. -/
theorem listMixes_listColoringsWith_of_mem_sdiff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableEq α] {L : V → Finset α} {w x : V} {a : α}
    (hconn : (G.induce ({x}ᶜ : Set V)).Connected) (hwx : G.Adj w x)
    (hdeg : ∀ v : V, G.degree v ≤ (L v).card) (ha : a ∈ L x \ L w) :
    (G.listColoringsWith L x a).Nonempty ∧ G.ListMixes L (G.listColoringsWith L x a) := by
  simpa using listMixes_sdiff_subset_aux hconn hwx hdeg (Finset.singleton_nonempty a)
    (Finset.singleton_subset_iff.mpr ha)

end EdgeDeletionAndMissingColor

/-! ### 5. Common-Neighbor Mixing Lemma -/

section CommonNeighbors

variable {V α : Type*}

private lemma first_entry_kempeComponent_compl {G : SimpleGraph V} {w : V}
    {ψ : G.Coloring α} {x y : α} {u : ({w}ᶜ : Set V)} :
    ∀ {s t : {z : V | ψ z = x ∨ ψ z = y}},
      (G.induce {z : V | ψ z = x ∨ ψ z = y}).Walk s t →
      (hs : s.1 ≠ w) → ⟨s.1, hs⟩ ∈ (ψ.induce ({w}ᶜ : Set V)).kempeComponent x y u → t.1 = w →
      ∃ z₀ : ({w}ᶜ : Set V), G.Adj w z₀.1 ∧ z₀ ∈ (ψ.induce ({w}ᶜ : Set V)).kempeComponent x y u
  | s, _, .nil, hs, _, rfl => (hs rfl).elim
  | s, _, .cons (v := next) hadj r', hs, hs_mem, ht => by
    by_cases hn : next.1 = w
    · exact ⟨⟨s.1, hs⟩, hn ▸ hadj.symm, hs_mem⟩
    · exact first_entry_kempeComponent_compl r' hn
        ((ψ.induce ({w}ᶜ : Set V)).kempeComponent_adj_mem hs_mem hadj next.2) ht

private lemma listMixes_pin_compl_singleton {G : SimpleGraph V}
    {L : V → Finset α} {w : V} {a : α} (ha : a ∈ L w)
    {L' : ({w}ᶜ : Set V) → Finset α} (hsub : ∀ z : ({w}ᶜ : Set V), L' z ⊆ L z.1)
    (herase : ∀ z : ({w}ᶜ : Set V), G.Adj w z.1 → a ∉ L' z)
    (hswap : (G.induce ({w}ᶜ : Set V)).IsListSwappable L') :
    let S := {c : G.Coloring α | c.RespectsList L ∧ c w = a ∧ ∀ z : ({w}ᶜ : Set V), c z.1 ∈ L' z}
    S.Nonempty ∧ G.ListMixes L S := by
  classical
  obtain ⟨c₀', hc₀'⟩ := hasListColoring_iff_exists_respectsList.mp hswap.hasListColoring
  let c₀ : G.Coloring α := Coloring.mk (fun z ↦ if hz : z = w then a else c₀' ⟨z, hz⟩)
    fun {p q} hpq ↦ by
      by_cases hp : p = w <;> by_cases hq : q = w <;> simp only [hp, hq, ↓reduceDIte]
      · exact absurd (hp.trans hq.symm) hpq.ne
      · exact fun h ↦ herase ⟨q, hq⟩ (hp ▸ hpq) (h ▸ hc₀' ⟨q, hq⟩)
      · exact fun h ↦ herase ⟨p, hp⟩ (hq ▸ hpq.symm) (h ▸ hc₀' ⟨p, hp⟩)
      · exact c₀'.valid hpq
  have hc₀_mem : c₀.RespectsList L ∧ c₀ w = a ∧ ∀ z : ({w}ᶜ : Set V), c₀ z.1 ∈ L' z := by
    refine ⟨fun z ↦ ?_, dite_eq_left rfl, fun z ↦ ?_⟩
    · change (if hz : z = w then a else c₀' ⟨z, hz⟩) ∈ L z
      by_cases hz : z = w
      · simp [hz, ha]
      · simp only [hz, ↓reduceDIte]; exact hsub ⟨z, hz⟩ (hc₀' ⟨z, hz⟩)
    · change (if h : z.1 = w then a else c₀' ⟨z.1, h⟩) ∈ L' z
      by_cases h : z.1 = w
      · exact absurd h z.2
      · simp only [h, ↓reduceDIte]; exact hc₀' z
  refine ⟨⟨c₀, hc₀_mem⟩, fun c₁ hc₁ c₂ hc₂ ↦ ?_⟩
  suffices h : ∀ d' : (G.induce ({w}ᶜ : Set V)).Coloring α,
      (G.induce ({w}ᶜ : Set V)).ListKempeEquiv L' (c₁.induce ({w}ᶜ : Set V)) d' →
      ∃ ψ : G.Coloring α, ψ.RespectsList L ∧ ψ w = a ∧ ψ.induce ({w}ᶜ : Set V) = d' ∧
        G.ListKempeEquiv L c₁ ψ by
    obtain ⟨ψ, _, hψw, hψ_ind, hc₁ψ⟩ := h (c₂.induce ({w}ᶜ : Set V)) (hswap.2 _ _ hc₁.2.2 hc₂.2.2)
    have hψc₂ : ψ = c₂ := by
      ext z; by_cases hzw : z = w <;> [subst hzw; exact DFunLike.congr_fun hψ_ind ⟨z, hzw⟩]
      exact hψw.trans hc₂.2.1.symm
    rwa [← hψc₂]
  intro d' hd'; rw [listKempeEquiv_iff] at hd'; induction hd' with
  | refl => exact ⟨c₁, hc₁.1, hc₁.2.1, rfl, ListKempeEquiv.refl c₁⟩
  | @tail b' _ _ hstep ih =>
    obtain ⟨ψ, hψL, hψw, rfl, hc₁ψ⟩ := ih
    obtain ⟨hb', x, y, u, rfl, hval⟩ := listKempeStep_iff.mp hstep
    by_cases hxy : x = y
    · subst hxy; exact ⟨ψ, hψL, hψw, by simp, hc₁ψ⟩
    · have hw_not : w ∉ ψ.kempeComponent x y u.1 := fun hmem ↦ by
        obtain ⟨hu, hwb, ⟨p⟩⟩ := Coloring.mem_kempeComponent_iff.mp hmem
        obtain ⟨z₀, hadj, hz₀⟩ := first_entry_kempeComponent_compl p u.2
          (Coloring.mem_kempeComponent_self_iff.mpr hu) rfl
        have hz₀_L' := (isListValidKempeSwap_iff_forall_mem_kempeComponent hb' x y u).mp hval z₀ hz₀
        refine herase z₀ hadj ?_
        rcases (ψ.induce ({w}ᶜ : Set V)).kempeComponent_subset_bicolor x y u hz₀ with hx | hy
        · exact (hψw ▸ hwb : a = x ∨ a = y).elim (fun h ↦ h ▸ hx ▸ hb' z₀) (fun h ↦ h ▸ hz₀_L'.1 hx)
        · exact (hψw ▸ hwb : a = x ∨ a = y).elim (fun h ↦ h ▸ hz₀_L'.2 hy) (fun h ↦ h ▸ hy ▸ hb' z₀)
      obtain ⟨hψ'L, hψ'_ind, hψψ'⟩ := kempeSwap_compl_lift_of_iff hsub hψL rfl hval
        (fun _ ↦ kempeComponent_induce_compl_iff hw_not)
        (by rw [ψ.kempeSwap_apply_of_notMem hw_not]; exact hψw ▸ ha)
      exact ⟨_, hψ'L, by rw [ψ.kempeSwap_apply_of_notMem hw_not, hψw], hψ'_ind, hc₁ψ.trans hψψ'⟩

private lemma connected_induce_compl_of_pair {G : SimpleGraph V} {v w₁ w₂ : V}
    (hconn : (G.induce ({w₁, w₂}ᶜ : Set V)).Connected)
    (hnadj : ¬ G.Adj w₁ w₂) (hvw₂ : G.Adj v w₂) :
    (G.induce ({w₁}ᶜ : Set V)).Connected := by
  have hv₁ : v ∈ ({w₁}ᶜ : Set V) := fun h ↦ hnadj (h ▸ hvw₂)
  have : Nonempty ({w₁}ᶜ : Set V) := ⟨⟨v, hv₁⟩⟩
  refine Connected.mk fun a b ↦ ?_
  have hreach : ∀ x : ({w₁}ᶜ : Set V), (G.induce ({w₁}ᶜ : Set V)).Reachable ⟨v, hv₁⟩ x := fun x ↦ by
    by_cases hx₂ : x.1 = w₂
    · exact Adj.reachable (show G.Adj v x.1 from hx₂.symm ▸ hvw₂)
    · obtain ⟨p⟩ := hconn ⟨v, fun h ↦ h.elim (hv₁ ·) (hvw₂.ne ·)⟩
        ⟨x.1, fun h ↦ h.elim (x.2 ·) (hx₂ ·)⟩
      let φ : G.induce ({w₁, w₂}ᶜ : Set V) →g G.induce ({w₁}ᶜ : Set V) :=
        { toFun := fun z ↦ ⟨z.1, fun h ↦ z.2 (Or.inl h)⟩, map_rel' := id }
      exact ⟨p.map φ⟩
  exact (hreach a).symm.trans (hreach b)

private lemma degree_induce_compl_singleton_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (w : V) (z : ({w}ᶜ : Set V))
    [DecidableRel (G.induce ({w}ᶜ : Set V)).Adj] :
    (G.induce ({w}ᶜ : Set V)).degree z + (if G.Adj w z.1 then 1 else 0) ≤ G.degree z.1 := by
  let emb : ({w}ᶜ : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : ((G.induce ({w}ᶜ : Set V)).neighborFinset z).map emb ⊆
      (G.neighborFinset z.1).erase w := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact Finset.mem_erase.mpr ⟨x.2,
      (mem_neighborFinset G _ _).mpr ((mem_neighborFinset (G.induce ({w}ᶜ : Set V)) z x).mp hx)⟩
  have h1 := (Finset.card_map emb).symm.le.trans (Finset.card_le_card hsub)
  rw [card_neighborFinset_eq_degree] at h1
  split_ifs with hadj
  · have : 0 < G.degree z.1 := card_neighborFinset_eq_degree (G := G) (v := z.1) ▸
      Finset.card_pos.mpr ⟨w, (mem_neighborFinset G _ _).mpr hadj.symm⟩
    rw [Finset.card_erase_of_mem ((mem_neighborFinset G _ _).mpr hadj.symm),
      card_neighborFinset_eq_degree] at h1; omega
  · rw [Finset.erase_eq_of_notMem fun h ↦ hadj ((mem_neighborFinset G _ _).mp h).symm,
      card_neighborFinset_eq_degree] at h1; simpa using h1

private lemma listMixes_mem_pin_compl_pair [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableEq α] {L : V → Finset α} {v w₁ w₂ : V}
    (hw : w₁ ≠ w₂) (hconn : (G.induce ({w₁, w₂}ᶜ : Set V)).Connected)
    (hvw₁ : G.Adj v w₁) (hvw₂ : G.Adj v w₂) (hnadj : ¬ G.Adj w₁ w₂)
    (hdeg : ∀ z : V, G.degree z ≤ (L z).card) {A : Finset α} {c₂ : α}
    (hAne : A.Nonempty) (hAsub : A ⊆ L w₁) (hc₂ : c₂ ∈ L w₂)
    (hdisjA : Disjoint ((L v).erase c₂) A) :
    let S := {c : G.Coloring α | c.RespectsList L ∧ c w₂ = c₂ ∧ c w₁ ∈ A}
    S.Nonempty ∧ G.ListMixes L S := by
  classical
  let G₂ := G.induce ({w₂}ᶜ : Set V)
  let w₁' : ({w₂}ᶜ : Set V) := ⟨w₁, hw⟩; let v' : ({w₂}ᶜ : Set V) := ⟨v, hvw₂.ne⟩
  let L₂ : ({w₂}ᶜ : Set V) → Finset α :=
    fun z ↦ if z = w₁' then A else if G.Adj w₂ z.1 then (L z.1).erase c₂ else L z.1
  have hL₂_sub : ∀ z : ({w₂}ᶜ : Set V), L₂ z ⊆ L z.1 := fun z ↦ by
    dsimp [L₂]; split_ifs with h1 <;> [exact h1 ▸ hAsub; exact Finset.erase_subset _ _;
      exact Finset.Subset.rfl]
  have hL₂_erase : ∀ z : ({w₂}ᶜ : Set V), G.Adj w₂ z.1 → c₂ ∉ L₂ z := fun z h ↦ by
    dsimp [L₂]; split_ifs with h1
    · exact absurd (congrArg Subtype.val h1 ▸ h) fun h' ↦ hnadj h'.symm
    · simp
  have hv_ne : v' ≠ w₁' := fun h ↦ hvw₁.ne (congrArg Subtype.val h)
  have hdisj : Disjoint (L₂ v') (L₂ w₁') := by simpa [L₂, v', hv_ne, hvw₂.symm] using hdisjA
  let G₂' := G₂.deleteEdges {s(v', w₁')}
  let φ : G₂'.induce ({w₁'}ᶜ : Set ({w₂}ᶜ : Set V)) ≃g G.induce ({w₁, w₂}ᶜ : Set V) :=
    { toFun := fun z ↦ ⟨z.1.1, fun h ↦ h.elim (fun h1 ↦ z.2 (Subtype.ext h1)) (z.1.2 ·)⟩
      invFun := fun z ↦ ⟨⟨z.1, fun h ↦ z.2 (Or.inr h)⟩,
        fun h ↦ z.2 (Or.inl (congrArg Subtype.val h))⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {p q} ↦ ⟨fun h ↦ show (G₂'.induce _).Adj p q from
        deleteEdges_adj.mpr ⟨show G₂.Adj p.1 q.1 from h, fun heq ↦ by
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
          rcases heq with ⟨_, hq⟩ | ⟨hp, _⟩ <;> [exact q.2 hq; exact p.2 hp]⟩,
        fun h ↦ G₂.deleteEdges_le {s(v', w₁')} h⟩ }
  have hG₂'_swap : G₂'.IsListSwappable L₂ := by
    refine isListSwappable_of_induce_compl_connected (φ.symm.connected_iff.mp hconn)
      (by simpa [L₂] using hAne.card_pos) (fun z ↦ ?_) ⟨⟨v', hv_ne⟩, ?_⟩
    · have hle := degree_deleteEdges_pair_le (G := G₂) v' w₁' z.1
      have h1 := degree_induce_compl_singleton_le (G := G) w₂ z.1; have hzw₁ : z.1 ≠ w₁' := z.2
      dsimp only [G₂, G₂'] at hle ⊢; dsimp only [L₂]; simp only [hzw₁, ↓reduceIte]
      split_ifs at h1 ⊢
      · have := Finset.pred_card_le_card_erase (s := L z.1.1) (a := c₂)
        have := hdeg z.1.1; omega
      · have := hdeg z.1.1; omega
    · have hv_lt := degree_deleteEdges_pair_lt (G := G₂) (show G₂.Adj v' w₁' from hvw₁) rfl
      have hv_deg := degree_induce_compl_singleton_le (G := G) w₂ v'
      dsimp only [G₂, G₂', v'] at hv_lt hv_deg ⊢
      simp only [L₂, v', hv_ne, ↓reduceIte, hvw₂.symm] at hv_deg ⊢
      have := Finset.pred_card_le_card_erase (s := L v) (a := c₂); have := hdeg v; omega
  obtain ⟨⟨c₀, hc₀⟩, hmix⟩ := listMixes_pin_compl_singleton hc₂ hL₂_sub hL₂_erase
    ((isListSwappable_deleteEdges_pair_iff_of_disjoint hdisj).mpr hG₂'_swap)
  have heq_set : {c : G.Coloring α | c.RespectsList L ∧ c w₂ = c₂ ∧
      ∀ z : ({w₂}ᶜ : Set V), c z.1 ∈ L₂ z} =
      {c : G.Coloring α | c.RespectsList L ∧ c w₂ = c₂ ∧ c w₁ ∈ A} := by
    ext c; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hL, h2, hz⟩ ↦ ⟨hL, h2, by simpa [L₂, w₁'] using hz w₁'⟩,
      fun ⟨hL, h2, h1⟩ ↦ ⟨hL, h2, fun z ↦ ?_⟩⟩
    dsimp [L₂]; split_ifs with hzw₁ hadj
    · exact hzw₁ ▸ h1
    · exact Finset.mem_erase.mpr ⟨fun h ↦ (c.valid hadj) (h2.trans h.symm), hL z.1⟩
    · exact hL z.1
  rw [heq_set] at hc₀ hmix; exact ⟨⟨c₀, hc₀⟩, hmix⟩

/-- **Common-neighbor mixing (part 1)**: if `G - {w₁, w₂}` is connected, `w₁ ≠ w₂`,
`¬ G.Adj w₁ w₂`, `G.Adj v w₁`, `G.Adj v w₂`, `G.degree z ≤ (L z).card` for all `z`, and
`a ∈ L w₁ ∩ L w₂`, then `G.listColoringsWith L w₁ a ∩ G.listColoringsWith L w₂ a` is nonempty and
`L`-mixes. -/
theorem listMixes_listColoringsWith_inter_of_mem_inter [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableEq α] {L : V → Finset α} {v w₁ w₂ : V} {a : α}
    (hw : w₁ ≠ w₂) (hconn : (G.induce ({w₁, w₂}ᶜ : Set V)).Connected)
    (hvw₁ : G.Adj v w₁) (hvw₂ : G.Adj v w₂) (hnadj : ¬ G.Adj w₁ w₂)
    (hdeg : ∀ z : V, G.degree z ≤ (L z).card) (ha : a ∈ L w₁ ∩ L w₂) :
    (G.listColoringsWith L w₁ a ∩ G.listColoringsWith L w₂ a).Nonempty ∧
      G.ListMixes L (G.listColoringsWith L w₁ a ∩ G.listColoringsWith L w₂ a) := by
  have h := listMixes_mem_pin_compl_pair hw hconn hvw₁ hvw₂ hnadj hdeg (Finset.singleton_nonempty a)
    (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp ha).1) (Finset.mem_inter.mp ha).2
    (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase a (L v)))
  rwa [show {c : G.Coloring α | c.RespectsList L ∧ c w₂ = a ∧ c w₁ ∈ ({a} : Finset α)} =
      G.listColoringsWith L w₁ a ∩ G.listColoringsWith L w₂ a by
    ext c; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_listColoringsWith_iff,
      Finset.mem_singleton]; tauto] at h

/-- **Common-neighbor mixing (part 2)**: under the same hypotheses, if `a ∈ L w₁ ∩ L w₂` and
`b ∈ L w₁ \ L v`, then `(G.listColoringsWith L w₁ a ∩ G.listColoringsWith L w₂ a) ∪
G.listColoringsWith L w₁ b` is nonempty and `L`-mixes. -/
theorem listMixes_listColoringsWith_inter_union_of_mem_sdiff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableEq α] {L : V → Finset α} {v w₁ w₂ : V} {a b : α}
    (hw : w₁ ≠ w₂) (hconn : (G.induce ({w₁, w₂}ᶜ : Set V)).Connected)
    (hvw₁ : G.Adj v w₁) (hvw₂ : G.Adj v w₂) (hnadj : ¬ G.Adj w₁ w₂)
    (hdeg : ∀ z : V, G.degree z ≤ (L z).card) (ha : a ∈ L w₁ ∩ L w₂) (hb : b ∈ L w₁ \ L v) :
    ((G.listColoringsWith L w₁ a ∩ G.listColoringsWith L w₂ a) ∪
        G.listColoringsWith L w₁ b).Nonempty ∧
      G.ListMixes L ((G.listColoringsWith L w₁ a ∩ G.listColoringsWith L w₂ a) ∪
        G.listColoringsWith L w₁ b) := by
  have hconn₁ := connected_induce_compl_of_pair hconn hnadj hvw₂
  obtain ⟨hb_ne, hb_mix⟩ := listMixes_listColoringsWith_of_mem_sdiff hconn₁ hvw₁ hdeg hb
  by_cases hab : a = b
  · subst hab; rw [Set.union_eq_right.mpr Set.inter_subset_left]; exact ⟨hb_ne, hb_mix⟩
  · have ha₁ := (Finset.mem_inter.mp ha).1; have ha₂ := (Finset.mem_inter.mp ha).2
    have hb₁ := (Finset.mem_sdiff.mp hb).1; have hbv := (Finset.mem_sdiff.mp hb).2
    obtain ⟨⟨c_ba, hc_ba⟩, _⟩ := listMixes_mem_pin_compl_pair hw hconn hvw₁ hvw₂ hnadj hdeg
      (Finset.singleton_nonempty b) (Finset.singleton_subset_iff.mpr hb₁) ha₂
      (Finset.disjoint_singleton_right.mpr fun h ↦ hbv (Finset.mem_of_mem_erase h))
    obtain ⟨_, hS₀_mix⟩ := listMixes_mem_pin_compl_pair hw hconn hvw₁ hvw₂ hnadj hdeg
      (Finset.insert_nonempty a {b}) (Finset.insert_subset_iff.mpr ⟨ha₁,
        Finset.singleton_subset_iff.mpr hb₁⟩) ha₂ (Finset.disjoint_left.mpr fun x hx hmem ↦
          (Finset.mem_insert.mp hmem).elim (fun h ↦ (Finset.mem_erase.mp hx).1 h)
            fun hx' ↦ hbv (Finset.mem_singleton.mp hx' ▸ Finset.mem_of_mem_erase hx))
    have hc_ba_mem := Finset.mem_singleton.mp hc_ba.2.2
    have hmix_all := hS₀_mix.union_of_nonempty_inter hb_mix ⟨c_ba, ⟨hc_ba.1, hc_ba.2.1,
      Finset.mem_insert_of_mem (hc_ba_mem ▸ Finset.mem_singleton_self b)⟩, hc_ba.1, hc_ba_mem⟩
    refine ⟨⟨c_ba, Or.inr ⟨hc_ba.1, hc_ba_mem⟩⟩, hmix_all.mono ?_⟩
    rintro c (⟨⟨hcL, hcw₁⟩, ⟨_, hcw₂⟩⟩ | hcb)
    · exact Or.inl ⟨hcL, hcw₂, hcw₁ ▸ Finset.mem_insert_self a {b}⟩
    · exact Or.inr hcb

/-- **Common-neighbor mixing (part 3)**: if `G - {w₁, w₂}` is connected, `w₁ ≠ w₂`,
`¬ G.Adj w₁ w₂`, `G.Adj v w₁`, `G.Adj v w₂`, `G.neighborSet w₁ = G.neighborSet w₂`,
`G.degree z ≤ (L z).card` for all `z`, `a ∈ L w₁ ∩ L w₂`, and `b ∈ L w₁ \ L v`, then
`(⋃ c ∈ L w₁ ∩ L w₂, (G.listColoringsWith L w₁ c ∪ G.listColoringsWith L w₂ c)) ∪
(⋃ d ∈ L w₁ \ L v, G.listColoringsWith L w₁ d)` is nonempty and `L`-mixes. -/
theorem listMixes_biUnion_listColoringsWith_of_neighborSet_eq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableEq α] {L : V → Finset α} {v w₁ w₂ : V} {a b : α}
    (hw : w₁ ≠ w₂) (hconn : (G.induce ({w₁, w₂}ᶜ : Set V)).Connected)
    (hvw₁ : G.Adj v w₁) (hvw₂ : G.Adj v w₂) (hnadj : ¬ G.Adj w₁ w₂)
    (hnb : G.neighborSet w₁ = G.neighborSet w₂)
    (hdeg : ∀ z : V, G.degree z ≤ (L z).card) (ha : a ∈ L w₁ ∩ L w₂) (hb : b ∈ L w₁ \ L v) :
    let S := (⋃ c ∈ L w₁ ∩ L w₂, G.listColoringsWith L w₁ c ∪ G.listColoringsWith L w₂ c) ∪
      (⋃ d ∈ L w₁ \ L v, G.listColoringsWith L w₁ d)
    S.Nonempty ∧ G.ListMixes L S := by
  classical
  have hconn₁ := connected_induce_compl_of_pair hconn hnadj hvw₂
  have hB_mix := listMixes_biUnion_listColoringsWith_sdiff hconn₁ hvw₁ hdeg
  obtain ⟨b₀, hb₀⟩ := (listMixes_listColoringsWith_of_mem_sdiff hconn₁ hvw₁ hdeg hb).1
  obtain ⟨c₀, hc₀⟩ := (listMixes_listColoringsWith_inter_union_of_mem_sdiff hw hconn
    hvw₁ hvw₂ hnadj hdeg ha hb).1
  have hrecol : ∀ {φ : G.Coloring α} {x y : V} {c : α}, x ≠ y →
      G.neighborSet x = G.neighborSet y → c ∈ L x ∩ L y → φ.RespectsList L → φ x = c →
      ∃ φ' ∈ G.listColoringsWith L x c ∩ G.listColoringsWith L y c, G.ListKempeEquiv L φ φ' :=
    fun {φ x y c} hxy hnb_xy hcL hφL hφx ↦ by
      have hadj : ∀ z : V, G.Adj y z → φ z ≠ c := fun z hz ↦
        hφx ▸ (φ.valid (by change z ∈ G.neighborSet x; rw [hnb_xy]; exact hz)).symm
      let φ' := φ.recolorVertex y c hadj
      have hφ'L : φ'.RespectsList L := fun z ↦ by
        by_cases hzy : z = y <;> [subst hzy; (rw [φ.recolorVertex_of_ne y c hadj hzy]; exact hφL z)]
        simpa [φ'] using (Finset.mem_inter.mp hcL).2
      exact ⟨φ', ⟨⟨hφ'L, by rw [φ.recolorVertex_of_ne y c hadj hxy, hφx]⟩,
        ⟨hφ'L, φ.recolorVertex_self y c hadj⟩⟩,
        ListKempeEquiv.of_recolorVertex hφL y c hadj (Finset.mem_inter.mp hcL).2⟩
  have hto_b₀ : ∀ φ ∈ (⋃ c ∈ L w₁ ∩ L w₂, G.listColoringsWith L w₁ c ∪
      G.listColoringsWith L w₂ c) ∪ (⋃ d ∈ L w₁ \ L v, G.listColoringsWith L w₁ d),
      G.ListKempeEquiv L φ b₀ := by
    rintro φ (hA | hB)
    · simp only [Set.mem_iUnion, Set.mem_union, mem_listColoringsWith_iff, exists_prop] at hA
      obtain ⟨c, hc, hφ⟩ := hA
      have hmix_c := (listMixes_listColoringsWith_inter_union_of_mem_sdiff hw hconn hvw₁ hvw₂
        hnadj hdeg hc hb).2
      rcases hφ with ⟨hφL, hφw₁⟩ | ⟨hφL, hφw₂⟩
      · obtain ⟨φ', hφ', hstep⟩ := hrecol hw hnb hc hφL hφw₁
        exact hstep.trans (hmix_c φ' (Or.inl hφ') b₀ (Or.inr hb₀))
      · obtain ⟨φ', hφ', hstep⟩ := hrecol hw.symm hnb.symm
          (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hc).2, (Finset.mem_inter.mp hc).1⟩)
          hφL hφw₂
        exact hstep.trans (hmix_c φ' (Or.inl ⟨hφ'.2, hφ'.1⟩) b₀ (Or.inr hb₀))
    · exact hB_mix φ hB b₀ (Set.mem_biUnion hb hb₀)
  exact ⟨⟨c₀, hc₀.elim (fun h ↦ Or.inl (Set.mem_biUnion ha (Or.inl h.1)))
    (fun h ↦ Or.inr (Set.mem_biUnion hb h))⟩,
    fun φ₁ hφ₁ φ₂ hφ₂ ↦ (hto_b₀ φ₁ hφ₁).trans (hto_b₀ φ₂ hφ₂).symm⟩

end CommonNeighbors

/-! ### 6. Small-Overlap Edge-Deletion Lemma -/

section SmallOverlap

variable {V α : Type*}

/-- **Small-overlap edge-deletion lemma**: if `G.Adj v w`, `G - vw` is connected and
degree-choosable, `G.degree u ≤ (L u).card` for all `u`, and `(L v ∩ L w).card ≤ 1`, then `G`
is `L`-swappable. -/
theorem isListSwappable_of_deleteEdges_connected_of_card_inter_le_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq α] {L : V → Finset α} {v w : V}
    (hvw : G.Adj v w) (hconn : (G.deleteEdges {s(v, w)}).Connected)
    [DecidableRel (G.deleteEdges {s(v, w)}).Adj]
    (hdc : (G.deleteEdges {s(v, w)}).IsDegreeChoosable)
    (hdeg : ∀ u : V, G.degree u ≤ (L u).card) (hinter : (L v ∩ L w).card ≤ 1) :
    G.IsListSwappable L := by
  have hdeg_lt_v := degree_deleteEdges_pair_lt hvw rfl
  have hdeg_lt_w := degree_deleteEdges_pair_lt hvw.symm Sym2.eq_swap
  have hdeg_le : ∀ u, (G.deleteEdges {s(v, w)}).degree u ≤ G.degree u :=
    fun u ↦ degree_deleteEdges_pair_le v w u
  classical
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hinter with h0 | h1
  · exact (isListSwappable_deleteEdges_pair_iff_of_disjoint
      (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0))).mpr
      (isListSwappable_of_connected_of_forall_degree_le_of_exists_lt hconn
        (fun u ↦ (hdeg_le u).trans (hdeg u)) ⟨v, hdeg_lt_v.trans_le (hdeg v)⟩)
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    have hav : a ∈ L v := (Finset.mem_inter.mp (ha ▸ Finset.mem_singleton_self a)).1
    have haw : a ∈ L w := (Finset.mem_inter.mp (ha ▸ Finset.mem_singleton_self a)).2
    let L₁ := Function.update L v ((L v).erase a); let L₂ := Function.update L w ((L w).erase a)
    let L₃ := Function.update L₁ w ((L w).erase a)
    have hdisj₁ : Disjoint (L₁ v) (L₁ w) := by
      simp only [L₁, Function.update_self, Function.update_of_ne hvw.ne.symm]
      exact Finset.disjoint_left.mpr fun x hx hxw ↦ (Finset.mem_erase.mp hx).1
        (Finset.mem_singleton.mp (ha ▸ Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hx, hxw⟩))
    have hdisj₂ : Disjoint (L₂ v) (L₂ w) := by
      simp only [L₂, Function.update_self, Function.update_of_ne hvw.ne]
      exact Finset.disjoint_left.mpr fun x hxv hx ↦ (Finset.mem_erase.mp hx).1
        (Finset.mem_singleton.mp (ha ▸ Finset.mem_inter.mpr ⟨hxv, Finset.mem_of_mem_erase hx⟩))
    have hswap_erase : ∀ {x y : V}, y ≠ x → a ∈ L x →
        Disjoint (Function.update L x ((L x).erase a) v)
          (Function.update L x ((L x).erase a) w) →
        (G.deleteEdges {s(v, w)}).degree x < G.degree x →
        (G.deleteEdges {s(v, w)}).degree y < G.degree y →
        G.IsListSwappable (Function.update L x ((L x).erase a)) := by
      intro x y hne hx hdisj_xy hlt_x hlt_y
      refine (isListSwappable_deleteEdges_pair_iff_of_disjoint hdisj_xy).mpr
        (isListSwappable_of_connected_of_forall_degree_le_of_exists_lt hconn (fun u ↦ ?_)
          ⟨y, by rw [Function.update_of_ne hne]; exact hlt_y.trans_le (hdeg y)⟩)
      by_cases hux : u = x
      · subst hux; rw [Function.update_self, Finset.card_erase_of_mem hx]; have := hdeg u; omega
      · rw [Function.update_of_ne hux]; exact (hdeg_le u).trans (hdeg u)
    have hswap₁ := hswap_erase hvw.ne.symm hav hdisj₁ hdeg_lt_v hdeg_lt_w
    have hswap₂ := hswap_erase hvw.ne haw hdisj₂ hdeg_lt_w hdeg_lt_v
    have hdeg₃ : ∀ u, (G.deleteEdges {s(v, w)}).degree u ≤ (L₃ u).card := fun u ↦ by
      by_cases huw : u = w
      · rw [huw]; simp only [L₃, Function.update_self, Finset.card_erase_of_mem haw]
        have := hdeg w; omega
      · by_cases huv : u = v
        · rw [huv]; simp only [L₃, Function.update_of_ne hvw.ne, L₁, Function.update_self,
            Finset.card_erase_of_mem hav]; have := hdeg v; omega
        · simp only [L₃, Function.update_of_ne huw, L₁, Function.update_of_ne huv]
          exact (hdeg_le u).trans (hdeg u)
    obtain ⟨c₀', hc₀'⟩ := hasListColoring_iff_exists_respectsList.mp (hdc.hasListColoring hdeg₃)
    have hdisj₃ : Disjoint (L₃ v) (L₃ w) := by
      simpa [L₃, Function.update_of_ne hvw.ne] using
        Finset.disjoint_of_subset_right (Finset.erase_subset _ _)
          (by simpa [L₁, hvw.ne.symm] using hdisj₁)
    obtain ⟨c₀, hc₀, _⟩ := exists_coloring_of_deleteEdges_pair_disjoint hdisj₃ hc₀'
    have hL₁_sub : ∀ u, L₁ u ⊆ L u := fun u ↦ by
      by_cases h : u = v <;> simp [L₁, h, Finset.erase_subset]
    have hL₂_sub : ∀ u, L₂ u ⊆ L u := fun u ↦ by
      by_cases h : u = w <;> simp [L₂, h, Finset.erase_subset]
    have hc₀₁ : c₀.RespectsList L₁ := fun u ↦ by
      by_cases huw : u = w
      · subst huw; simpa [L₁, L₃, Function.update_of_ne hvw.ne.symm] using
          Finset.mem_of_mem_erase (by simpa [L₃] using hc₀ u)
      · simpa [L₃, Function.update_of_ne huw] using hc₀ u
    have hc₀₂ : c₀.RespectsList L₂ := fun u ↦ by
      by_cases huw : u = w
      · subst huw; simpa [L₂, L₃] using hc₀ u
      · simpa [L₂, Function.update_of_ne huw] using hL₁_sub u (hc₀₁ u)
    have hmix_union := ListMixes.union_of_nonempty_inter
      (fun x₁ hx₁ x₂ hx₂ ↦ (hswap₁.2 x₁ x₂ hx₁ hx₂).mono_list hL₁_sub)
      (fun x₁ hx₁ x₂ hx₂ ↦ (hswap₂.2 x₁ x₂ hx₁ hx₂).mono_list hL₂_sub)
      (⟨c₀, hc₀₁, hc₀₂⟩ : ({c | c.RespectsList L₁} ∩ {c | c.RespectsList L₂}).Nonempty)
    have hmem : ∀ c : G.Coloring α, c.RespectsList L →
        c ∈ {c | c.RespectsList L₁} ∪ {c | c.RespectsList L₂} := fun c hc ↦ by
      by_cases hcv : c v = a
      · refine Or.inr fun u ↦ ?_; by_cases huw : u = w
        · subst huw; simpa [L₂] using Finset.mem_erase.mpr
            ⟨fun hcw ↦ c.valid hvw (hcv.trans hcw.symm), hc u⟩
        · simp [L₂, Function.update_of_ne huw, hc u]
      · refine Or.inl fun u ↦ ?_; by_cases huv : u = v
        · subst huv; simpa [L₁] using Finset.mem_erase.mpr ⟨hcv, hc u⟩
        · simp [L₁, Function.update_of_ne huv, hc u]
    exact isListSwappable_iff.mpr
      ⟨hasListColoring_iff_exists_respectsList.mpr ⟨c₀, fun u ↦ hL₁_sub u (hc₀₁ u)⟩,
        fun c₁ c₂ hc₁ hc₂ ↦ hmix_union c₁ (hmem c₁ hc₁) c₂ (hmem c₂ hc₂)⟩

end SmallOverlap

end SimpleGraph
