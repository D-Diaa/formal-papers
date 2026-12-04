module

public import PaperLib.Combinatorics.SimpleGraph.Kempe.Mixing

import PaperLib.Combinatorics.SimpleGraph.Kempe.RubinBlock
import PaperLib.Combinatorics.SimpleGraph.Kempe.Swappability
import PaperLib.Combinatorics.SimpleGraph.Kempe.Versatility

/-!
# Induced-Subgraph Swappability Lifting and Key Lemma

Lifting `f`-swappability and degree-swappability from an induced subgraph `G.induce S` to `G`
and proving the Key Lemma (`isDegreeSwappable_of_induce_isDegreeSwappable`), together with
concrete `[Nontrivial]` witnesses `isDegreeSwappable_completeBipartiteGraph_two_three` and
`isKSwappable_cubicWithK23`.

## Main declarations

- `SimpleGraph.isFSwappable_of_induce_isFSwappable`,
  `SimpleGraph.isDegreeSwappable_of_induce_isDegreeSwappable`,
  `SimpleGraph.isDegreeSwappable_of_induce_iso_isDegreeSwappable`,
  `SimpleGraph.isKSwappable_of_connected_of_isRegularOfDegree_of_induce_isDegreeSwappable`
- `SimpleGraph.isDegreeSwappable_completeBipartiteGraph_two_three`,
  `SimpleGraph.isKSwappable_cubicWithK23`
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Degree and Fiber Helpers -/

section FiberAndExtension

private lemma degree_eq_induce_add_compl_filter {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj]
    [DecidablePred (· ∈ Sᶜ)] (v : S) :
    G.degree v.1 = (G.induce S).degree v + ((G.neighborFinset v.1).filter (· ∈ Sᶜ)).card := by
  classical
  let emb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : ((G.induce S).neighborFinset v).map emb = (G.neighborFinset v.1).filter (· ∈ S) := by
    ext u; simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, Finset.mem_filter,
      mem_neighborFinset, Subtype.exists]
    exact ⟨fun ⟨_, hz, hvz, hzu⟩ ↦ hzu ▸ ⟨hvz, hz⟩, fun ⟨hvu, hu⟩ ↦ ⟨u, hu, hvu, rfl⟩⟩
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, ← Finset.card_map emb, hmap,
    show (G.neighborFinset v.1).filter (· ∈ Sᶜ) = (G.neighborFinset v.1).filter (· ∉ S) from
      Finset.filter_congr fun _ _ ↦ Iff.rfl, Finset.card_filter_add_card_filter_not]

private lemma degree_connectedComponent_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (C : G.ConnectedComponent) [Fintype C]
    [DecidableRel C.toSimpleGraph.Adj] (v : C) : C.toSimpleGraph.degree v = G.degree v.1 := by
  let emb : C ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : (C.toSimpleGraph.neighborFinset v).map emb = G.neighborFinset v.1 := by
    ext u; simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, mem_neighborFinset,
      Subtype.exists]
    exact ⟨fun ⟨_, _, hvz, hzu⟩ ↦ hzu ▸ hvz,
      fun hvu ↦ ⟨u, (C.mem_supp_congr_adj hvu).mp v.2, hvu, rfl⟩⟩
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, ← Finset.card_map emb, hmap]

private lemma induce_isListSwappable_of_compl_coloring {V α : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Set V} [Fintype S]
    [DecidableRel (G.induce S).Adj] {L : V → Finset α} (c' : (G.induce Sᶜ).Coloring α)
    (hdeg : ∀ x : S, G.degree x.1 ≤ (L x.1).card)
    (hS : (G.induce S).IsFSwappable
      (fun x : S ↦ (L x.1).card - (G.degree x.1 - (G.induce S).degree x))) :
    let L_S : S → Finset α := fun x ↦ by
      classical exact (L x.1).filter fun col ↦ ∀ y : (Sᶜ : Set V), G.Adj x.1 y.1 → c' y ≠ col
    (G.induce S).IsListSwappable L_S := by
  classical
  let L_S : S → Finset α := fun x ↦
    (L x.1).filter fun col ↦ ∀ y : (Sᶜ : Set V), G.Adj x.1 y.1 → c' y ≠ col
  have hcard_ge (x : S) :
      (L x.1).card - (G.degree x.1 - (G.induce S).degree x) ≤ (L_S x).card := by
    have hsplit := degree_eq_induce_add_compl_filter (G := G) S x
    have hsub : L x.1 \ L_S x ⊆ ((G.neighborFinset x.1).filter (· ∈ Sᶜ)).attach.image
        (fun y ↦ c' ⟨y.1, (Finset.mem_filter.mp y.2).2⟩) := fun col hcol ↦ by
      rcases Finset.mem_sdiff.mp hcol with ⟨h1, h2⟩
      simp only [L_S, Finset.mem_filter, not_and] at h2
      have hfail := h2 h1; push Not at hfail; obtain ⟨y, hxy, hyc⟩ := hfail
      exact Finset.mem_image.mpr ⟨⟨y.1, Finset.mem_filter.mpr
        ⟨(mem_neighborFinset G x.1 y.1).mpr hxy, y.2⟩⟩, Finset.mem_attach _ _, hyc⟩
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_attach] at hle
    have := Finset.card_sdiff_add_card_eq_card (show L_S x ⊆ L x.1 from Finset.filter_subset _ _)
    omega
  have hdeg_S (x : S) : (G.induce S).degree x ≤ (L_S x).card := by
    have := degree_eq_induce_add_compl_filter (G := G) S x
    have := hdeg x; have := hcard_ge x; omega
  change (G.induce S).IsListSwappable L_S
  refine isListSwappable_iff_forall_connectedComponent.mpr fun C ↦ ?_
  by_cases hlt : ∃ v : C, C.toSimpleGraph.degree v < (L_S v.1).card
  · exact isListSwappable_of_connected_of_forall_degree_le_of_exists_lt C.connected_toSimpleGraph
      (fun v ↦ (degree_connectedComponent_eq C v).symm ▸ hdeg_S v.1) hlt
  · push Not at hlt
    refine ((isFSwappable_iff_forall_connectedComponent.mp hS) C).isListSwappable fun v ↦ ?_
    have h1 := hlt v; have h2 := hcard_ge v.1; have h3 := degree_connectedComponent_eq C v
    have h4 := degree_eq_induce_add_compl_filter (G := G) S v.1; have h5 := hdeg v.1; omega

private lemma fiber_nonempty_and_mixes {V α : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} [Fintype S] [DecidableRel (G.induce S).Adj]
    {L : V → Finset α} (hdeg : ∀ x : S, G.degree x.1 ≤ (L x.1).card)
    (hS : (G.induce S).IsFSwappable
      (fun x : S ↦ (L x.1).card - (G.degree x.1 - (G.induce S).degree x)))
    {c' : (G.induce Sᶜ).Coloring α} (hc' : c'.RespectsList (L ∘ Subtype.val)) :
    (∃ c : G.Coloring α, c.RespectsList L ∧ c.induce Sᶜ = c') ∧
    (∀ c₁ c₂ : G.Coloring α, c₁.RespectsList L → c₁.induce Sᶜ = c' →
      c₂.RespectsList L → c₂.induce Sᶜ = c' → G.ListKempeEquiv L c₁ c₂) := by
  classical
  let H := G.induce S
  let L_S : S → Finset α := fun x ↦
    (L x.1).filter fun col ↦ ∀ y : (Sᶜ : Set V), G.Adj x.1 y.1 → c' y ≠ col
  have hL_S_sub (x : S) : L_S x ⊆ L x.1 := Finset.filter_subset _ _
  have hL_S_adj (x : S) (col : α) (h : col ∈ L_S x) (y : (Sᶜ : Set V)) (hxy : G.Adj x.1 y.1) :
      c' y ≠ col := (Finset.mem_filter.mp h).2 y hxy
  have hswap : H.IsListSwappable L_S := induce_isListSwappable_of_compl_coloring c' hdeg hS
  let glue {cS : H.Coloring α} (hcS : cS.RespectsList L_S) : G.Coloring α :=
    Coloring.mk (fun v ↦ if hv : v ∈ S then cS ⟨v, hv⟩ else c' ⟨v, hv⟩) fun {u v} huv heq ↦ by
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp only [hu, hv, ↓reduceDIte] at heq
      · exact cS.valid (show H.Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv) heq
      · exact hL_S_adj ⟨u, hu⟩ (cS ⟨u, hu⟩) (hcS ⟨u, hu⟩) ⟨v, hv⟩ huv heq.symm
      · exact hL_S_adj ⟨v, hv⟩ (cS ⟨v, hv⟩) (hcS ⟨v, hv⟩) ⟨u, hu⟩ huv.symm heq
      · exact c'.valid (show (G.induce Sᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv) heq
  have hglue_compl {cS : H.Coloring α} (hcS : cS.RespectsList L_S) :
      (glue hcS).induce Sᶜ = c' := by
    ext u; change (if hv : u.1 ∈ S then cS ⟨u.1, hv⟩ else c' ⟨u.1, hv⟩) = c' u
    simp [show u.1 ∉ S from u.2]
  have hglue_mem {cS : H.Coloring α} (hcS : cS.RespectsList L_S) (x : S) :
      glue hcS x.1 = cS x := by
    change (if hv : x.1 ∈ S then cS ⟨x.1, hv⟩ else c' ⟨x.1, hv⟩) = cS x; simp [x.2]
  have hglue_L {d : H.Coloring α} (hd : d.RespectsList L_S) : (glue hd).RespectsList L :=
    fun v ↦ by
      by_cases hv : v ∈ S
      · rw [hglue_mem hd ⟨v, hv⟩]; exact hL_S_sub _ (hd ⟨v, hv⟩)
      · exact (DFunLike.congr_fun (hglue_compl hd) ⟨v, hv⟩) ▸ hc' ⟨v, hv⟩
  obtain ⟨d₀, hd₀⟩ := hasListColoring_iff_exists_respectsList.mp hswap.hasListColoring
  refine ⟨⟨glue hd₀, hglue_L hd₀, hglue_compl hd₀⟩, fun c₁ c₂ hc₁ hc₁' hc₂ hc₂' ↦ ?_⟩
  have hres {c : G.Coloring α} (hc : c.RespectsList L) (hcind : c.induce Sᶜ = c') :
      (c.induce S).RespectsList L_S := fun x ↦
    Finset.mem_filter.mpr ⟨hc x.1, fun y hxy ↦ by rw [← hcind]; exact (c.valid hxy.symm ·)⟩
  have hglue_eq {c : G.Coloring α} (hc : c.RespectsList L) (hcind : c.induce Sᶜ = c') :
      glue (hres hc hcind) = c := by
    ext v; by_cases hv : v ∈ S
    · exact hglue_mem (hres hc hcind) ⟨v, hv⟩
    · exact (DFunLike.congr_fun (hglue_compl (hres hc hcind)) ⟨v, hv⟩).trans
        (DFunLike.congr_fun hcind ⟨v, hv⟩).symm
  have hstep_lift {d₁ d₂ : H.Coloring α} (hstep : H.ListKempeStep L_S d₁ d₂)
      (hd₁ : d₁.RespectsList L_S) (hd₂ : d₂.RespectsList L_S) :
      G.ListKempeEquiv L (glue hd₁) (glue hd₂) := by
    obtain ⟨_, a, b, u, rfl, hval⟩ := listKempeStep_iff.mp hstep
    let c := glue hd₁
    by_cases hu_ab : d₁ u = a ∨ d₁ u = b
    · have hcomp_eq : c.kempeComponent a b u.1 = Subtype.val '' d₁.kempeComponent a b u := by
        ext z; simp only [Set.mem_image]; constructor
        · intro hz; obtain ⟨_, _, ⟨p⟩⟩ := Coloring.mem_kempeComponent_iff.mp hz
          have hwalk : ∀ {x y : {v : V | c v = a ∨ c v = b}},
              (G.induce {v : V | c v = a ∨ c v = b}).Walk x y →
              (hx : x.1 ∈ S) → ⟨x.1, hx⟩ ∈ d₁.kempeComponent a b u →
              ∃ hy : y.1 ∈ S, ⟨y.1, hy⟩ ∈ d₁.kempeComponent a b u := by
            intro x y q; induction q with
            | nil => exact fun hx hm ↦ ⟨hx, hm⟩
            | @cons x' w' _ hxw _ ih =>
              intro hx' hx'_mem; let xv : S := ⟨x'.1, hx'⟩
              have hvx := (isListValidKempeSwap_iff_forall_mem_kempeComponent hd₁ a b u).mp
                hval xv hx'_mem
              have hma := (d₁.kempeComponent_subset_bicolor a b u hx'_mem).elim (· ▸ hd₁ xv) hvx.2
              have hmb := (d₁.kempeComponent_subset_bicolor a b u hx'_mem).elim hvx.1 (· ▸ hd₁ xv)
              have hw'S : w'.1 ∈ S := by
                by_contra hwnS
                have hcw' := DFunLike.congr_fun (hglue_compl hd₁) ⟨w'.1, hwnS⟩
                exact w'.2.elim (fun h ↦ hL_S_adj xv a hma ⟨w'.1, hwnS⟩ hxw (hcw'.symm.trans h))
                  (fun h ↦ hL_S_adj xv b hmb ⟨w'.1, hwnS⟩ hxw (hcw'.symm.trans h))
              exact ih hw'S (d₁.kempeComponent_adj_mem hx'_mem hxw
                ((hglue_mem hd₁ ⟨w'.1, hw'S⟩) ▸ w'.2))
          obtain ⟨hzS, hzm⟩ := hwalk p u.2 (Coloring.mem_kempeComponent_self_iff.mpr hu_ab)
          exact ⟨⟨z, hzS⟩, hzm, rfl⟩
        · rintro ⟨⟨z, hzS⟩, hz_mem, rfl⟩
          obtain ⟨_, _, ⟨p⟩⟩ := Coloring.mem_kempeComponent_iff.mp hz_mem
          have hbic (v : S) (hv : d₁ v = a ∨ d₁ v = b) : c v.1 = a ∨ c v.1 = b := by
            rwa [hglue_mem hd₁ v]
          let φ : H.induce {v : S | d₁ v = a ∨ d₁ v = b} →g
              G.induce {v : V | c v = a ∨ c v = b} := ⟨fun v ↦ ⟨v.1.1, hbic v.1 v.2⟩, id⟩
          exact ⟨hbic u hu_ab, hbic ⟨z, hzS⟩ (d₁.kempeComponent_subset_bicolor a b u hz_mem),
            ⟨p.map φ⟩⟩
      have hswap_eq : c.kempeSwap a b u.1 = glue hd₂ := by
        ext v; by_cases hv : v ∈ S
        · rw [hglue_mem hd₂ ⟨v, hv⟩]
          have hcv : c v = d₁ ⟨v, hv⟩ := hglue_mem hd₁ ⟨v, hv⟩
          by_cases hmem : v ∈ c.kempeComponent a b u.1
          · have hmem' : (⟨v, hv⟩ : S) ∈ d₁.kempeComponent a b u := by
              obtain ⟨x, hx, hxv⟩ := hcomp_eq ▸ hmem; exact (Subtype.ext hxv : x = ⟨v, hv⟩) ▸ hx
            rcases c.kempeComponent_subset_bicolor a b u.1 hmem with hva | hvb
            · rw [c.kempeSwap_apply_of_mem_left hmem hva,
                d₁.kempeSwap_apply_of_mem_left hmem' (hcv.symm.trans hva)]
            · rw [c.kempeSwap_apply_of_mem_right hmem hvb,
                d₁.kempeSwap_apply_of_mem_right hmem' (hcv.symm.trans hvb)]
          · rw [c.kempeSwap_apply_of_notMem hmem, d₁.kempeSwap_apply_of_notMem
              (fun h ↦ hmem (hcomp_eq ▸ ⟨⟨v, hv⟩, h, rfl⟩)), hcv]
        · rw [c.kempeSwap_apply_of_notMem (fun h ↦ by
            obtain ⟨x, _, hxv⟩ := hcomp_eq ▸ h; exact hv (hxv ▸ x.2))]
          exact (DFunLike.congr_fun (hglue_compl hd₁) ⟨v, hv⟩).trans
            (DFunLike.congr_fun (hglue_compl hd₂) ⟨v, hv⟩).symm
      exact hswap_eq ▸ ListKempeEquiv.of_kempeSwap (hglue_L hd₁)
        (isListValidKempeSwap_iff.mpr (hswap_eq ▸ hglue_L hd₂))
    · push Not at hu_ab
      suffices hc_eq : glue hd₁ = glue hd₂ by rw [hc_eq]
      ext v; by_cases hv : v ∈ S
      · rw [hglue_mem hd₁ ⟨v, hv⟩, hglue_mem hd₂ ⟨v, hv⟩, d₁.kempeSwap_of_notMem hu_ab.1 hu_ab.2]
      · exact (DFunLike.congr_fun (hglue_compl hd₁) ⟨v, hv⟩).trans
          (DFunLike.congr_fun (hglue_compl hd₂) ⟨v, hv⟩).symm
  have hequiv := listKempeEquiv_iff.mp (hswap.2 _ _ (hres hc₁ hc₁') (hres hc₂ hc₂'))
  rw [← hglue_eq hc₁ hc₁', ← hglue_eq hc₂ hc₂']
  suffices h : ∀ d : H.Coloring α, Relation.ReflTransGen (H.ListKempeStep L_S) (c₁.induce S) d →
      ∀ hd : d.RespectsList L_S, G.ListKempeEquiv L (glue (hres hc₁ hc₁')) (glue hd) from
    h _ hequiv (hres hc₂ hc₂')
  intro d hd; induction hd with
  | refl => exact fun _ ↦ ListKempeEquiv.refl _
  | @tail b d _ hstep ih =>
    intro hd'; have hb := (listKempeStep_iff.mp hstep).1
    exact (ih hb).trans (hstep_lift hstep hb hd')

private lemma lift_listKempeStep_induce {V α : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} [Fintype S] [DecidableRel (G.induce S).Adj]
    {L : V → Finset α} (hdeg : ∀ x : S, G.degree x.1 ≤ (L x.1).card)
    (hS : (G.induce S).IsFSwappable
      (fun x : S ↦ (L x.1).card - (G.degree x.1 - (G.induce S).degree x)))
    {c₁' c₂' : (G.induce Sᶜ).Coloring α}
    (hstep : (G.induce Sᶜ).ListKempeStep (L ∘ Subtype.val) c₁' c₂') :
    ∃ c₁ c₂ : G.Coloring α, c₁.RespectsList L ∧ c₁.induce Sᶜ = c₁' ∧
      c₂.RespectsList L ∧ c₂.induce Sᶜ = c₂' ∧ G.ListKempeEquiv L c₁ c₂ := by
  classical
  obtain ⟨hc₁', a, b, w, rfl, hval⟩ := listKempeStep_iff.mp hstep
  by_cases hw_ab : c₁' w = a ∨ c₁' w = b
  · let H := G.induce S
    let U : Finset H.ConnectedComponent → Set V :=
      fun 𝒦 ↦ {v : V | ∀ hv : v ∈ S, H.connectedComponentMk ⟨v, hv⟩ ∈ 𝒦}
    have hSU : ∀ 𝒦, Sᶜ ⊆ U 𝒦 := fun _ _ hv hS' ↦ absurd hS' hv
    have hclaim : ∀ 𝒦 : Finset H.ConnectedComponent,
        ∃ d : (G.induce (U 𝒦)).Coloring α, d.RespectsList (L ∘ Subtype.val) ∧
          (∀ u : (Sᶜ : Set V), d ⟨u.1, hSU 𝒦 u.2⟩ = c₁' u) ∧
          (G.induce (U 𝒦)).IsVersatileAt (L ∘ Subtype.val) d a b ⟨w.1, hSU 𝒦 w.2⟩ ∧
          (∀ u : (Sᶜ : Set V),
            (d.kempeSwap a b ⟨w.1, hSU 𝒦 w.2⟩) ⟨u.1, hSU 𝒦 u.2⟩ = (c₁'.kempeSwap a b w) u) := by
      intro 𝒦; induction 𝒦 using Finset.induction_on with
      | empty =>
        let φ₀ : G.induce (U ∅) ≃g G.induce Sᶜ :=
          { toFun := fun x ↦ ⟨x.1, fun hv ↦ Finset.notMem_empty _ (x.2 hv)⟩
            invFun := fun x ↦ ⟨x.1, hSU ∅ x.2⟩, left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Subtype.ext rfl, map_rel_iff' := Iff.rfl }
        have hsw : (c₁'.comap φ₀.toHom).kempeSwap a b ⟨w.1, hSU ∅ w.2⟩ =
            (c₁'.kempeSwap a b w).comap φ₀.toHom := by
          ext x; exact (DFunLike.congr_fun (Coloring.kempeSwap_congr φ₀.symm
            (Function.Embedding.refl α) c₁' a b w) x).symm
        exact ⟨c₁'.comap φ₀.toHom, fun x ↦ hc₁' (φ₀ x), fun _ ↦ rfl,
          ⟨hw_ab, fun x ↦ by rw [hsw]; exact hval (φ₀ x)⟩, fun u ↦ by rw [hsw]; rfl⟩
      | @insert C 𝒦 hC ih =>
        obtain ⟨d, hd_L, hd_agree, hd_vers, hd_swap⟩ := ih
        let G' := G.induce (U (insert C 𝒦))
        let T : Set (U (insert C 𝒦)) := {z | ∃ hz : z.1 ∈ S, H.connectedComponentMk ⟨z.1, hz⟩ = C}
        let φT : G'.induce T ≃g C.toSimpleGraph :=
          { toFun := fun z ↦ ⟨⟨z.1.1, z.2.choose⟩, z.2.choose_spec⟩
            invFun := fun x ↦ ⟨⟨x.1.1, fun _ ↦ Finset.mem_insert.mpr (Or.inl x.2)⟩, ⟨x.1.2, x.2⟩⟩
            left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl), map_rel_iff' := Iff.rfl }
        let φTc : G'.induce Tᶜ ≃g G.induce (U 𝒦) :=
          { toFun := fun z ↦ ⟨z.1.1, fun hz ↦
              (Finset.mem_insert.mp (z.1.2 hz)).resolve_left fun hCeq ↦ z.2 ⟨hz, hCeq⟩⟩
            invFun := fun x ↦ ⟨⟨x.1, fun hz ↦ Finset.mem_insert_of_mem (x.2 hz)⟩,
              fun ⟨hz, hCeq⟩ ↦ hC (hCeq ▸ x.2 hz)⟩
            left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ ↦ Subtype.ext rfl, map_rel_iff' := Iff.rfl }
        let d' : (G'.induce Tᶜ).Coloring α := d.comap φTc.toHom
        let w' : (Tᶜ : Set (U (insert C 𝒦))) := φTc.symm ⟨w.1, hSU 𝒦 w.2⟩
        have hsw' : d'.kempeSwap a b w' = (d.kempeSwap a b ⟨w.1, hSU 𝒦 w.2⟩).comap φTc.toHom := by
          ext x; exact (DFunLike.congr_fun (Coloring.kempeSwap_congr φTc.symm
            (Function.Embedding.refl α) d a b ⟨w.1, hSU 𝒦 w.2⟩) x).symm
        have hd'_L : d'.RespectsList ((L ∘ Subtype.val) ∘ Subtype.val) := fun x ↦ hd_L (φTc x)
        have hd'_vers : (G'.induce Tᶜ).IsVersatileAt ((L ∘ Subtype.val) ∘ Subtype.val) d' a b w' :=
          ⟨hd_vers.1, fun x ↦ by rw [hsw']; exact hd_vers.2 (φTc x)⟩
        have hdeg_T : ∀ z : U (insert C 𝒦), z ∈ T → G'.degree z = G.degree z.1 := by
          rintro z ⟨hzS, hzC⟩
          let emb : U (insert C 𝒦) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
          have hmap : (G'.neighborFinset z).map emb = G.neighborFinset z.1 := by
            ext y; simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, mem_neighborFinset,
              Subtype.exists]
            refine ⟨fun ⟨_, _, hzq, hqy⟩ ↦ hqy ▸ hzq, fun hzy ↦ ⟨y, fun hyS ↦ ?_, hzy, rfl⟩⟩
            exact Finset.mem_insert.mpr (Or.inl (hzC ▸ (ConnectedComponent.eq.mpr
              (show H.Adj ⟨z.1, hzS⟩ ⟨y, hyS⟩ from hzy).reachable).symm))
          rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
            ← Finset.card_map emb, hmap]
        have hdeg_le : ∀ z ∈ T, G'.degree z ≤ ((L ∘ Subtype.val) z).card := fun z hz ↦ by
          rw [hdeg_T z hz]; exact hdeg ⟨z.1, hz.choose⟩
        have hT_conn : (G'.induce T).Connected := φT.symm.connected_iff.mp C.connected_toSimpleGraph
        obtain ⟨d_next, h1, h2, h3, h5⟩ : ∃ d_next : G'.Coloring α,
            d_next.RespectsList (L ∘ Subtype.val) ∧ d_next.induce Tᶜ = d' ∧
            G'.IsVersatileAt (L ∘ Subtype.val) d_next a b w'.1 ∧
            (d_next.kempeSwap a b w'.1).induce Tᶜ = d'.kempeSwap a b w' := by
          by_cases hlt : ∃ z ∈ T, G'.degree z < ((L ∘ Subtype.val) z).card
          · obtain ⟨d_next, h1, h2, h3, _, h5⟩ :=
              exists_isVersatileAt_extend_of_exists_degree_lt hT_conn hdeg_le hlt hd'_L hd'_vers
            exact ⟨d_next, h1, h2, h3, h5⟩
          · push Not at hlt
            have hC_deg : C.toSimpleGraph.IsDegreeSwappable := by
              rw [isDegreeSwappable_iff]
              convert (isFSwappable_iff_forall_connectedComponent.mp hS) C using 2 with v
              let z : T := ⟨⟨v.1.1, fun _ ↦ Finset.mem_insert.mpr (Or.inl v.2)⟩, ⟨v.1.2, v.2⟩⟩
              have hltz : (L v.1.1).card ≤ G'.degree z.1 := hlt z.1 z.2
              have := hdeg v.1; have hdz : G'.degree z.1 = G.degree v.1.1 := hdeg_T z.1 z.2
              have := degree_eq_induce_add_compl_filter (G := G) S v.1
              have hCeq : C.toSimpleGraph.degree v = (G.induce S).degree v.1 := by
                convert degree_connectedComponent_eq C v
              dsimp only [H]; omega
            obtain ⟨d_next, h1, h2, h3, _, h5⟩ := exists_isVersatileAt_extend_of_not_isGallaiTree
              hT_conn (fun hgt ↦ hC_deg.not_isGallaiTree (φT.isGallaiTree_iff.mp hgt))
              hdeg_le hd'_L hd'_vers
            exact ⟨d_next, h1, h2, h3, h5⟩
        rw [show w'.1 = ⟨w.1, hSU (insert C 𝒦) w.2⟩ from rfl] at h3 h5
        refine ⟨d_next, h1, fun u ↦ (DFunLike.congr_fun h2 (φTc.symm ⟨u.1, hSU 𝒦 u.2⟩)).trans
            (hd_agree u), h3, fun u ↦ ?_⟩
        have h5u := DFunLike.congr_fun h5 (φTc.symm ⟨u.1, hSU 𝒦 u.2⟩)
        rw [Coloring.induce_apply] at h5u
        exact (h5u.trans (DFunLike.congr_fun hsw' _)).trans (hd_swap u)
    obtain ⟨d, hd_L, hd_agree, hd_vers, hd_swap⟩ := hclaim Finset.univ
    let φ_univ : G.induce (U Finset.univ) ≃g G :=
      { toFun := Subtype.val, invFun := fun v ↦ ⟨v, fun _ ↦ Finset.mem_univ _⟩
        left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    let c₁ : G.Coloring α := d.comap φ_univ.symm.toHom
    have hsw_univ : c₁.kempeSwap a b w.1 =
        (d.kempeSwap a b ⟨w.1, hSU Finset.univ w.2⟩).comap φ_univ.symm.toHom := by
      ext x; exact (DFunLike.congr_fun (Coloring.kempeSwap_congr φ_univ
        (Function.Embedding.refl α) d a b ⟨w.1, hSU Finset.univ w.2⟩) x).symm
    exact ⟨c₁, c₁.kempeSwap a b w.1, fun v ↦ hd_L (φ_univ.symm v), by ext u; exact hd_agree u,
      fun v ↦ by rw [hsw_univ]; exact hd_vers.2 (φ_univ.symm v),
      by ext u; rw [Coloring.induce_apply, hsw_univ]; exact hd_swap u,
      ListKempeEquiv.of_kempeSwap (fun v ↦ hd_L (φ_univ.symm v)) fun v ↦ by
        rw [hsw_univ]; exact hd_vers.2 (φ_univ.symm v)⟩
  · push Not at hw_ab; obtain ⟨⟨c₁, hc₁, hc₁_ind⟩, _⟩ := fiber_nonempty_and_mixes hdeg hS hc₁'
    rw [c₁'.kempeSwap_of_notMem hw_ab.1 hw_ab.2]
    exact ⟨c₁, c₁, hc₁, hc₁_ind, hc₁, hc₁_ind, ListKempeEquiv.refl c₁⟩

end FiberAndExtension

/-! ### 2. Induced-Subgraph Swappability Lifting and Key Lemma -/

section MainTheorems

/-- **Induced-subgraph `f`-swappability lifting theorem**: if `G.induce Sᶜ` is `f`-swappable,
`G.degree x.1 ≤ f x.1` for all `x : S`, and `G.induce S` is
`(fun x ↦ f x.1 - (G.degree x.1 - (G.induce S).degree x))`-swappable, then `G` is `f`-swappable. -/
theorem isFSwappable_of_induce_isFSwappable {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} [Fintype S] [DecidableRel (G.induce S).Adj] {f : V → ℕ}
    (hSc : (G.induce Sᶜ).IsFSwappable (f ∘ Subtype.val))
    (hdeg : ∀ x : S, G.degree x.1 ≤ f x.1)
    (hS : (G.induce S).IsFSwappable
      (fun x : S ↦ f x.1 - (G.degree x.1 - (G.induce S).degree x))) :
    G.IsFSwappable f := by
  rw [isFSwappable_iff]; intro L hL
  have hdegL (x : S) : G.degree x.1 ≤ (L x.1).card := (hdeg x).trans_eq (hL x.1).symm
  have hSL : (G.induce S).IsFSwappable
      (fun x : S ↦ (L x.1).card - (G.degree x.1 - (G.induce S).degree x)) := by
    convert hS using 2 with x; rw [hL x.1]
  have hSc_swap : (G.induce Sᶜ).IsListSwappable (L ∘ Subtype.val) :=
    (isFSwappable_iff.mp hSc) (L ∘ Subtype.val) fun v ↦ hL v.1
  obtain ⟨c₀', hc₀'⟩ := hasListColoring_iff_exists_respectsList.mp hSc_swap.hasListColoring
  obtain ⟨⟨c₀, hc₀, _⟩, _⟩ := fiber_nonempty_and_mixes hdegL hSL hc₀'
  refine isListSwappable_iff.mpr ⟨hasListColoring_iff_exists_respectsList.mpr ⟨c₀, hc₀⟩,
    fun c₁ c₂ hc₁ hc₂ ↦ ?_⟩
  suffices h : ∀ d' : (G.induce Sᶜ).Coloring ℕ,
      Relation.ReflTransGen ((G.induce Sᶜ).ListKempeStep (L ∘ Subtype.val)) (c₁.induce Sᶜ) d' →
      ∃ d : G.Coloring ℕ, d.RespectsList L ∧ d.induce Sᶜ = d' ∧ G.ListKempeEquiv L c₁ d by
    obtain ⟨d, hd, hd_ind, hc₁d⟩ := h _ (listKempeEquiv_iff.mp
      (hSc_swap.2 (c₁.induce Sᶜ) (c₂.induce Sᶜ) (hc₁.induce Sᶜ) (hc₂.induce Sᶜ)))
    exact hc₁d.trans ((fiber_nonempty_and_mixes hdegL hSL (hc₂.induce Sᶜ)).2 d c₂ hd hd_ind hc₂ rfl)
  intro d' hd'; induction hd' with
  | refl => exact ⟨c₁, hc₁, rfl, ListKempeEquiv.refl c₁⟩
  | @tail b' d' _ hstep ih =>
    obtain ⟨b_G, hb_G, hb_ind, h1b⟩ := ih
    obtain ⟨a_G, c_G, ha_G, ha_ind, hc_G, hc_ind, hac⟩ := lift_listKempeStep_induce hdegL hSL hstep
    exact ⟨c_G, hc_G, hc_ind, h1b.trans (((fiber_nonempty_and_mixes hdegL hSL
      (listKempeStep_iff.mp hstep).1).2 b_G a_G hb_G hb_ind ha_G ha_ind).trans hac)⟩

/-- **Key Lemma for induced degree-swappable subgraphs**: any finite connected simple graph
containing a nonempty induced degree-swappable subgraph is degree-swappable. -/
theorem isDegreeSwappable_of_induce_isDegreeSwappable {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {S : Set V} [Fintype S]
    [DecidableRel (G.induce S).Adj] (hSne : S.Nonempty) (hS : (G.induce S).IsDegreeSwappable) :
    G.IsDegreeSwappable := by
  classical
  rw [isDegreeSwappable_iff]
  refine isFSwappable_of_induce_isFSwappable (S := S) (f := fun v ↦ G.degree v)
    ?_ (fun _ ↦ le_rfl) ?_
  · rw [isFSwappable_iff_forall_connectedComponent]; intro D; rw [isFSwappable_iff]; intro L_D hL_D
    obtain ⟨v₀, hv₀⟩ := D.nonempty_supp; obtain ⟨s₀, hs₀⟩ := hSne; obtain ⟨p⟩ := hconn v₀.1 s₀
    let emb : D.supp ↪ V := ⟨fun u ↦ u.1.1, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩
    have hex : ∀ {x y : V} (hx : x ∈ Sᶜ) (hxD : ⟨x, hx⟩ ∈ D.supp),
        G.Walk x y → y ∈ S → ∃ w : D.supp, D.toSimpleGraph.degree w < G.degree w.1.1 := by
      intro x y hx hxD q hy; induction q with
      | nil => exact absurd hy hx
      | @cons x' z _ hxz q' ih =>
        by_cases hz : z ∈ S
        · refine ⟨⟨⟨x', hx⟩, hxD⟩, ?_⟩
          have hsub : (D.toSimpleGraph.neighborFinset ⟨⟨x', hx⟩, hxD⟩).map emb ⊆
              (G.neighborFinset x').erase z := fun u hu ↦ by
            obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_map.mp hu
            exact Finset.mem_erase.mpr ⟨fun (h : q₀.1.1 = z) ↦ q₀.1.2 (h ▸ hz),
              (mem_neighborFinset G x' q₀.1.1).mpr
                ((mem_neighborFinset D.toSimpleGraph _ _).mp hq₀)⟩
          have hcard := (Finset.card_map emb).symm.trans_le (Finset.card_le_card hsub)
          rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem
            ((mem_neighborFinset G x' z).mpr hxz), card_neighborFinset_eq_degree] at hcard
          have hpos : 0 < G.degree x' := card_neighborFinset_eq_degree (G := G) (v := x') ▸
            Finset.card_pos.mpr ⟨z, (mem_neighborFinset G x' z).mpr hxz⟩
          change D.toSimpleGraph.degree ⟨⟨x', hx⟩, hxD⟩ < G.degree x'; omega
        · exact ih hz ((D.mem_supp_congr_adj (show (G.induce Sᶜ).Adj ⟨x', hx⟩ ⟨z, hz⟩ from
            hxz)).mp hxD) hy
    obtain ⟨w, hw_lt⟩ := hex v₀.2 hv₀ p hs₀
    have hdeg_le (u : D.supp) : D.toSimpleGraph.degree u ≤ (L_D u).card := by
      rw [hL_D u]; dsimp only [Function.comp_apply]
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, ← Finset.card_map emb]
      exact Finset.card_le_card fun _ hy ↦ by
        obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_map.mp hy
        exact (mem_neighborFinset G u.1.1 q₀.1.1).mpr
          ((mem_neighborFinset D.toSimpleGraph u q₀).mp hq₀)
    exact isListSwappable_of_connected_of_forall_degree_le_of_exists_lt D.connected_toSimpleGraph
      hdeg_le ⟨w, (hL_D w).symm ▸ hw_lt⟩
  · convert isDegreeSwappable_iff.mp hS using 2 with x
    have := degree_eq_induce_add_compl_filter (G := G) S x; omega

/-- **Key Lemma (isomorphism form)**: if `G` is finite and connected, `W` is nonempty, and
`G.induce S ≃g H` with `H.IsDegreeSwappable`, then `G.IsDegreeSwappable`. -/
theorem isDegreeSwappable_of_induce_iso_isDegreeSwappable {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hconn : G.Connected) {S : Set V} (e : G.induce S ≃g H) (hH : H.IsDegreeSwappable) :
    G.IsDegreeSwappable := by
  classical have := Fintype.ofFinite S
  exact isDegreeSwappable_of_induce_isDegreeSwappable hconn
    ⟨(e.symm (Classical.arbitrary W)).1, (e.symm _).2⟩ ((e.isDegreeSwappable_iff).mpr hH)

/-- **Regular Key Lemma**: any finite connected `k`-regular graph containing a nonempty induced
degree-swappable subgraph is `k`-swappable. -/
theorem isKSwappable_of_connected_of_isRegularOfDegree_of_induce_isDegreeSwappable
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree k) {S : Set V} [Fintype S]
    [DecidableRel (G.induce S).Adj] (hSne : S.Nonempty) (hS : (G.induce S).IsDegreeSwappable) :
    G.IsKSwappable k :=
  (isDegreeSwappable_of_induce_isDegreeSwappable hconn hSne hS).isKSwappable_of_isRegularOfDegree
    hreg

end MainTheorems

/-! ### 3. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private lemma respectsList_recolorVertex {V α : Type*} {G : SimpleGraph V} {L : V → Finset α}
    {c : G.Coloring α} (hc : c.RespectsList L) {v : V} {a : α}
    (ha : ∀ u : V, G.Adj v u → c u ≠ a) (haL : a ∈ L v) :
    (c.recolorVertex v a ha).RespectsList L := fun z ↦ by
  by_cases hz : z = v
  exacts [by subst hz; simpa using haL, (c.recolorVertex_of_ne _ _ ha hz).symm ▸ hc z]

private lemma k23_adj_inl_inr (i : Fin 2) (j : Fin 3) :
    (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inl i) (Sum.inr j) := Or.inl ⟨rfl, rfl⟩

private lemma k23_no_adj_left {a b : Fin 2}
    (h : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inl a) (Sum.inl b)) : False :=
  by rcases h with ⟨_, h1⟩ | ⟨h1, _⟩ <;> simp at h1

private lemma k23_no_adj_right {a b : Fin 3}
    (h : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inr a) (Sum.inr b)) : False :=
  by rcases h with ⟨h1, _⟩ | ⟨_, h1⟩ <;> simp at h1

private lemma k23_degree_left [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj]
    (i : Fin 2) : (completeBipartiteGraph (Fin 2) (Fin 3)).degree (Sum.inl i) = 3 := by
  classical rw [← card_neighborSet_eq_degree]
  exact (Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ match x with | Sum.inl _ => (k23_no_adj_left hx).elim | Sum.inr j => j
      invFun := fun j ↦ ⟨Sum.inr j, k23_adj_inl_inr i j⟩
      left_inv := fun ⟨x, hx⟩ ↦ by rcases x with _ | _ <;> [exact (k23_no_adj_left hx).elim; rfl]
      right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin 3)

private lemma k23_degree_right [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj]
    (j : Fin 3) : (completeBipartiteGraph (Fin 2) (Fin 3)).degree (Sum.inr j) = 2 := by
  classical rw [← card_neighborSet_eq_degree]
  exact (Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ match x with | Sum.inl i => i | Sum.inr _ => (k23_no_adj_right hx).elim
      invFun := fun i ↦ ⟨Sum.inl i, (k23_adj_inl_inr i j).symm⟩
      left_inv := fun ⟨x, hx⟩ ↦ by rcases x with _ | _ <;> [rfl; exact (k23_no_adj_right hx).elim]
      right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin 2)

private lemma k23_recolor_right_to {L : (Fin 2 ⊕ Fin 3) → Finset ℕ}
    {d : (completeBipartiteGraph (Fin 2) (Fin 3)).Coloring ℕ} (hd : d.RespectsList L)
    (r : Fin 3 → ℕ) (hrL : ∀ j : Fin 3, r j ∈ L (Sum.inr j))
    (h0 : ∀ j : Fin 3, d (Sum.inl 0) ≠ r j) (h1 : ∀ j : Fin 3, d (Sum.inl 1) ≠ r j) :
    ∃ d' : (completeBipartiteGraph (Fin 2) (Fin 3)).Coloring ℕ, d'.RespectsList L ∧
      d' (Sum.inl 0) = d (Sum.inl 0) ∧ d' (Sum.inl 1) = d (Sum.inl 1) ∧
      (∀ j : Fin 3, d' (Sum.inr j) = r j) ∧
      (completeBipartiteGraph (Fin 2) (Fin 3)).ListKempeEquiv L d d' := by
  let K23 := completeBipartiteGraph (Fin 2) (Fin 3)
  have step (j : Fin 3) (d' : K23.Coloring ℕ) (hd' : d'.RespectsList L)
      (h0' : d' (Sum.inl 0) = d (Sum.inl 0)) (h1' : d' (Sum.inl 1) = d (Sum.inl 1)) :
      ∃ d'' : K23.Coloring ℕ, d''.RespectsList L ∧ d'' (Sum.inl 0) = d (Sum.inl 0) ∧
        d'' (Sum.inl 1) = d (Sum.inl 1) ∧ d'' (Sum.inr j) = r j ∧
        (∀ k ≠ j, d'' (Sum.inr k) = d' (Sum.inr k)) ∧ K23.ListKempeEquiv L d' d'' := by
    have hadj : ∀ z, K23.Adj (Sum.inr j) z → d' z ≠ r j := fun z hz ↦ by
      rcases z with i | _
      exacts [by fin_cases i <;> [exact h0' ▸ h0 j; exact h1' ▸ h1 j], (k23_no_adj_right hz).elim]
    exact ⟨d'.recolorVertex (Sum.inr j) (r j) hadj, respectsList_recolorVertex hd' hadj (hrL j),
      (d'.recolorVertex_of_ne _ _ hadj (by simp)).trans h0',
      (d'.recolorVertex_of_ne _ _ hadj (by simp)).trans h1', d'.recolorVertex_self _ _ hadj,
      fun k hkj ↦ d'.recolorVertex_of_ne _ _ hadj (fun h ↦ hkj (Sum.inr.inj h)),
      ListKempeEquiv.of_recolorVertex hd' (Sum.inr j) (r j) hadj (hrL j)⟩
  obtain ⟨d₁, hd₁, h10, h11, h1r0, _, hs1⟩ := step 0 d hd rfl rfl
  obtain ⟨d₂, hd₂, h20, h21, h2r1, h2k, hs2⟩ := step 1 d₁ hd₁ h10 h11
  obtain ⟨d₃, hd₃, h30, h31, h3r2, h3k, hs3⟩ := step 2 d₂ hd₂ h20 h21
  refine ⟨d₃, hd₃, h30, h31, fun j ↦ ?_, (hs1.trans hs2).trans hs3⟩
  fin_cases j <;> first
    | exact (h3k 0 (by decide)).trans ((h2k 0 (by decide)).trans h1r0)
    | exact (h3k 1 (by decide)).trans h2r1 | exact h3r2

private lemma k23_listKempeEquiv_of_inl_eq {L : (Fin 2 ⊕ Fin 3) → Finset ℕ}
    {c₀ d : (completeBipartiteGraph (Fin 2) (Fin 3)).Coloring ℕ}
    (hc₀ : c₀.RespectsList L) (hd : d.RespectsList L)
    (h0 : d (Sum.inl 0) = c₀ (Sum.inl 0)) (h1 : d (Sum.inl 1) = c₀ (Sum.inl 1)) :
    (completeBipartiteGraph (Fin 2) (Fin 3)).ListKempeEquiv L d c₀ := by
  obtain ⟨d', _, hd'0, hd'1, hd'r, heq⟩ := k23_recolor_right_to hd (fun j ↦ c₀ (Sum.inr j))
    (fun j ↦ hc₀ (Sum.inr j)) (fun j ↦ h0 ▸ c₀.valid (k23_adj_inl_inr 0 j))
    (fun j ↦ h1 ▸ c₀.valid (k23_adj_inl_inr 1 j))
  suffices hfin : d' = c₀ from hfin ▸ heq
  ext v; rcases v with i | j
  exacts [by fin_cases i <;> [exact hd'0.trans h0; exact hd'1.trans h1], hd'r j]

private lemma k23_isListSwappable_of_card_inter_le_one
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj]
    {L : (Fin 2 ⊕ Fin 3) → Finset ℕ}
    (hL : ∀ v, (L v).card = (completeBipartiteGraph (Fin 2) (Fin 3)).degree v)
    (i : Fin 2) (j : Fin 3) (hinter : (L (Sum.inl i) ∩ L (Sum.inr j)).card ≤ 1) :
    (completeBipartiteGraph (Fin 2) (Fin 3)).IsListSwappable L := by
  classical
  let K23 := completeBipartiteGraph (Fin 2) (Fin 3)
  let G' := K23.deleteEdges {s(Sum.inl i, Sum.inr j)}
  let i' : Fin 2 := i + 1; let j1 : Fin 3 := j + 1; let j2 : Fin 3 := j + 2
  have hii' : i' ≠ i := by fin_cases i <;> decide
  have hj1 : j1 ≠ j := by fin_cases j <;> decide
  have hj2 : j2 ≠ j := by fin_cases j <;> decide
  have hj12 : j1 ≠ j2 := by fin_cases j <;> decide
  have hG'_adj (a : Fin 2) (b : Fin 3) (hab : a ≠ i ∨ b ≠ j) : G'.Adj (Sum.inl a) (Sum.inr b) :=
    deleteEdges_adj.mpr ⟨k23_adj_inl_inr a b, fun h ↦ by
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h) with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact hab.elim (fun ha ↦ ha (Sum.inl.inj h1)) (fun hb ↦ hb (Sum.inr.inj h2))
      · cases h1⟩
  have hconn : G'.Connected := Connected.mk fun u v ↦ by
    have hreach (x : Fin 2 ⊕ Fin 3) : G'.Reachable (Sum.inl i') x := by
      rcases x with a | b
      · by_cases hai : a = i
        · exact hai ▸ (Adj.reachable (hG'_adj i' j1 (Or.inl hii'))).trans
            (Adj.reachable (hG'_adj i j1 (Or.inr hj1)).symm)
        · exact (show a = i' by revert a hai; fin_cases i <;> decide) ▸ Reachable.refl _
      · exact Adj.reachable (hG'_adj i' b (Or.inl hii'))
    exact (hreach u).symm.trans (hreach v)
  let C : Set (Fin 2 ⊕ Fin 3) := {Sum.inl 0, Sum.inl 1, Sum.inr j1, Sum.inr j2}
  let g : Fin 4 → C
    | 0 => ⟨Sum.inl 0, Or.inl rfl⟩ | 1 => ⟨Sum.inr j1, Or.inr (Or.inr (Or.inl rfl))⟩
    | 2 => ⟨Sum.inl 1, Or.inr (Or.inl rfl)⟩ | 3 => ⟨Sum.inr j2, Or.inr (Or.inr (Or.inr rfl))⟩
  let φ : cycleGraph 4 ≃g G'.induce C :=
    { toFun := g
      invFun := fun ⟨x, _⟩ ↦ match x with
        | Sum.inl 0 => 0 | Sum.inl 1 => 2 | Sum.inr b => if b = j1 then 1 else 3
      left_inv := fun x ↦ by fin_cases x <;> simp [g, hj12.symm]
      right_inv := fun ⟨x, hx⟩ ↦
        Subtype.ext (by rcases hx with rfl | rfl | rfl | rfl <;> simp [g, hj12.symm])
      map_rel_iff' := fun {x y} ↦ by
        fin_cases x <;> fin_cases y <;> simp only [g] <;> first
          | exact ⟨fun h ↦ (k23_no_adj_left (K23.deleteEdges_le _ h)).elim,
              fun h ↦ absurd h (by decide)⟩
          | exact ⟨fun h ↦ (k23_no_adj_right (K23.deleteEdges_le _ h)).elim,
              fun h ↦ absurd h (by decide)⟩
          | exact ⟨fun _ ↦ by decide, fun _ ↦ hG'_adj _ _ (Or.inr hj1)⟩
          | exact ⟨fun _ ↦ by decide, fun _ ↦ hG'_adj _ _ (Or.inr hj2)⟩
          | exact ⟨fun _ ↦ by decide, fun _ ↦ (hG'_adj _ _ (Or.inr hj1)).symm⟩
          | exact ⟨fun _ ↦ by decide, fun _ ↦ (hG'_adj _ _ (Or.inr hj2)).symm⟩ }
  exact isListSwappable_of_deleteEdges_connected_of_card_inter_le_one (k23_adj_inl_inr i j) hconn
    ((isDegreeChoosable_iff_not_isGallaiTree hconn).mpr
      ((exists_induce_isGoodCycle_iff_not_isGallaiTree hconn).mp
        ⟨C, φ.isGoodCycle_iff.mp isGoodCycle_cycleGraph_four⟩)) (fun v ↦ (hL v).symm.le) hinter

private lemma k23_isListSwappable_of_mem_all_right
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj]
    {L : (Fin 2 ⊕ Fin 3) → Finset ℕ}
    (hL : ∀ v, (L v).card = (completeBipartiteGraph (Fin 2) (Fin 3)).degree v)
    (hsub : ∀ (i : Fin 2) (j : Fin 3), L (Sum.inr j) ⊆ L (Sum.inl i))
    {a : ℕ} (haR : ∀ j : Fin 3, a ∈ L (Sum.inr j)) :
    (completeBipartiteGraph (Fin 2) (Fin 3)).IsListSwappable L := by
  classical
  let K23 := completeBipartiteGraph (Fin 2) (Fin 3)
  have haL (i : Fin 2) : a ∈ L (Sum.inl i) := hsub i 0 (haR 0)
  have hex (i : Fin 2) : ∃ z ∈ L (Sum.inl i), z ≠ a := by
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < ((L (Sum.inl i)).erase a).card by
      rw [Finset.card_erase_of_mem (haL i), (hL _).trans (k23_degree_left i)]; omega)
    exact ⟨z, (Finset.mem_erase.mp hz).2, (Finset.mem_erase.mp hz).1⟩
  obtain ⟨x, hxL, hxa⟩ := hex 0; obtain ⟨y, hyL, hya⟩ := hex 1
  let c₀ : K23.Coloring ℕ := Coloring.mk
    (fun v ↦ match v with | Sum.inl 0 => x | Sum.inl 1 => y | Sum.inr _ => a)
    fun {u v} huv heq ↦ by
      rcases u with i | _ <;> rcases v with i' | _ <;> first
        | exact (k23_no_adj_left huv).elim | exact (k23_no_adj_right huv).elim
        | fin_cases i <;> [exact hxa heq; exact hya heq]
        | fin_cases i' <;> [exact hxa heq.symm; exact hya heq.symm]
  have hc₀ : c₀.RespectsList L := fun v ↦ by
    rcases v with i | j; exacts [by fin_cases i <;> [exact hxL; exact hyL], haR j]
  have hne (d : K23.Coloring ℕ) (hd : d.RespectsList L) (h0 : d (Sum.inl 0) ≠ a)
      (h1 : d (Sum.inl 1) ≠ a) : K23.ListKempeEquiv L d c₀ := by
    obtain ⟨d₃, hd₃, _, _, hr, hs⟩ :=
      k23_recolor_right_to hd (fun _ ↦ a) haR (fun _ ↦ h0) (fun _ ↦ h1)
    have hadj0 : ∀ z, K23.Adj (Sum.inl 0) z → d₃ z ≠ x := fun z hz ↦ by
      rcases z with _ | j; exacts [(k23_no_adj_left hz).elim, (hr j).symm ▸ hxa.symm]
    let d₄ := d₃.recolorVertex (Sum.inl 0) x hadj0
    have hadj1 : ∀ z, K23.Adj (Sum.inl 1) z → d₄ z ≠ y := fun z hz ↦ by
      rcases z with _ | j; exacts [(k23_no_adj_left hz).elim,
        by rw [d₃.recolorVertex_of_ne (Sum.inl 0) x hadj0 (by simp), hr j]; exact hya.symm]
    have hd₅ : d₄.recolorVertex (Sum.inl 1) y hadj1 = c₀ := by
      ext v; rcases v with i | j
      · fin_cases i; exacts [(d₄.recolorVertex_of_ne _ _ hadj1 (by decide)).trans
          (d₃.recolorVertex_self _ _ hadj0), d₄.recolorVertex_self _ _ hadj1]
      · exact (d₄.recolorVertex_of_ne _ _ hadj1 (by simp)).trans
          ((d₃.recolorVertex_of_ne _ _ hadj0 (by simp)).trans (hr j))
    exact hs.trans ((ListKempeEquiv.of_recolorVertex hd₃ (Sum.inl 0) x hadj0 hxL).trans
      (hd₅ ▸ ListKempeEquiv.of_recolorVertex (respectsList_recolorVertex hd₃ hadj0 hxL)
        (Sum.inl 1) y hadj1 hyL))
  have hto (d : K23.Coloring ℕ) (hd : d.RespectsList L) : K23.ListKempeEquiv L d c₀ := by
    by_cases h01 : d (Sum.inl 0) ≠ a ∧ d (Sum.inl 1) ≠ a
    · exact hne d hd h01.1 h01.2
    · have stepL (i₀ i₁ : Fin 2) (hii : i₀ ≠ i₁) (hi₀ : d (Sum.inl i₀) = a) :
          ∃ d₁ : K23.Coloring ℕ, d₁.RespectsList L ∧ d₁ (Sum.inl 0) = a ∧
            d₁ (Sum.inl 1) = a ∧ K23.ListKempeEquiv L d d₁ := by
        have hadj : ∀ z, K23.Adj (Sum.inl i₁) z → d z ≠ a := fun z hz ↦ by
          rcases z with _ | j
          exacts [(k23_no_adj_left hz).elim, hi₀ ▸ (d.valid (k23_adj_inl_inr i₀ j)).symm]
        have h1 (i : Fin 2) : (d.recolorVertex (Sum.inl i₁) a hadj) (Sum.inl i) = a := by
          fin_cases i <;> fin_cases i₀ <;> fin_cases i₁ <;> first
            | exact absurd rfl hii | exact d.recolorVertex_self _ _ hadj
            | exact (d.recolorVertex_of_ne _ _ hadj (by simp)).trans hi₀
        exact ⟨_, respectsList_recolorVertex hd hadj (haL i₁), h1 0, h1 1,
          ListKempeEquiv.of_recolorVertex hd (Sum.inl i₁) a hadj (haL i₁)⟩
      obtain ⟨d₁, hd₁, h10, h11, hs_a⟩ := if h0 : d (Sum.inl 0) = a then
        stepL 0 1 (by decide) h0 else stepL 1 0 (by decide) (by tauto)
      let z := d₁ (Sum.inr 0); have hza : z ≠ a := h10 ▸ (d₁.valid (k23_adj_inl_inr 0 0)).symm
      have hval : K23.IsListValidKempeSwap L d₁ a z (Sum.inl 0) :=
        (isListValidKempeSwap_iff_forall_mem_kempeComponent hd₁ a z (Sum.inl 0)).mpr fun u _ ↦ by
          rcases u with i | j
          exacts [⟨fun _ ↦ hsub i 0 (hd₁ (Sum.inr 0)), fun _ ↦ haL i⟩,
            ⟨fun h ↦ absurd h.symm (h10 ▸ d₁.valid (k23_adj_inl_inr 0 j)), fun _ ↦ haR j⟩]
      have hm0 : Sum.inl 0 ∈ d₁.kempeComponent a z (Sum.inl 0) :=
        Coloring.mem_kempeComponent_self_iff.mpr (Or.inl h10)
      have hm1 : Sum.inl 1 ∈ d₁.kempeComponent a z (Sum.inl 0) := d₁.kempeComponent_adj_mem
        (d₁.kempeComponent_adj_mem hm0 (k23_adj_inl_inr 0 0) (Or.inr rfl))
        (k23_adj_inl_inr 1 0).symm (Or.inl h11)
      exact (hs_a.trans (ListKempeEquiv.of_kempeSwap hd₁ hval)).trans
        (hne _ hval (by rw [d₁.kempeSwap_apply_of_mem_left hm0 h10]; exact hza)
          (by rw [d₁.kempeSwap_apply_of_mem_left hm1 h11]; exact hza))
  exact isListSwappable_iff.mpr ⟨hasListColoring_iff_exists_respectsList.mpr ⟨c₀, hc₀⟩,
    fun d₁ d₂ hd₁ hd₂ ↦ (hto d₁ hd₁).trans (hto d₂ hd₂).symm⟩

private lemma k23_three_distinct_step {L : (Fin 2 ⊕ Fin 3) → Finset ℕ}
    {c₀ d : (completeBipartiteGraph (Fin 2) (Fin 3)).Coloring ℕ}
    (hc₀ : c₀.RespectsList L) (hd : d.RespectsList L) {a p q : ℕ} (haq : a ≠ q) (hpq : p ≠ q)
    {jp jq jr : Fin 3} (hjpq : jp ≠ jq) (hjpr : jp ≠ jr) (hjqr : jq ≠ jr)
    (hL_inl : ∀ i : Fin 2, L (Sum.inl i) = {a, p, q}) (hRp : L (Sum.inr jp) = {a, p})
    (hRq : L (Sum.inr jq) = {a, q}) (hRr : L (Sum.inr jr) = {p, q})
    (hc0_0 : c₀ (Sum.inl 0) = a) (hc0_1 : c₀ (Sum.inl 1) = a) (hdp : d (Sum.inl 0) = p) :
    (completeBipartiteGraph (Fin 2) (Fin 3)).ListKempeEquiv L d c₀ := by
  let K23 := completeBipartiteGraph (Fin 2) (Fin 3)
  have hj_cases (j : Fin 3) : j = jp ∨ j = jq ∨ j = jr := by
    revert j hjpq hjpr hjqr; fin_cases jp <;> fin_cases jq <;> fin_cases jr <;> decide
  have hdrp : d (Sum.inr jp) = a := by
    simpa [hRp, hdp ▸ (d.valid (k23_adj_inl_inr 0 jp)).symm] using hd (Sum.inr jp)
  have hdrr : d (Sum.inr jr) = q := by
    simpa [hRr, hdp ▸ (d.valid (k23_adj_inl_inr 0 jr)).symm] using hd (Sum.inr jr)
  have hd1p : d (Sum.inl 1) = p := by
    simpa [hL_inl 1, hdrp ▸ d.valid (k23_adj_inl_inr 1 jp),
      hdrr ▸ d.valid (k23_adj_inl_inr 1 jr)] using hd (Sum.inl 1)
  have hadj_q : ∀ z, K23.Adj (Sum.inr jq) z → d z ≠ q := fun z hz ↦ by
    rcases z with i | _; exacts [by fin_cases i <;> [exact hdp ▸ hpq; exact hd1p ▸ hpq],
      (k23_no_adj_right hz).elim]
  let d₁ := d.recolorVertex (Sum.inr jq) q hadj_q
  have hd₁ : d₁.RespectsList L := respectsList_recolorVertex hd hadj_q (by rw [hRq]; simp)
  have h10 : d₁ (Sum.inl 0) = p := (d.recolorVertex_of_ne _ _ hadj_q (by simp)).trans hdp
  have h11 : d₁ (Sum.inl 1) = p := (d.recolorVertex_of_ne _ _ hadj_q (by simp)).trans hd1p
  have h1rq : d₁ (Sum.inr jq) = q := d.recolorVertex_self _ _ hadj_q
  have h1rr : d₁ (Sum.inr jr) = q :=
    (d.recolorVertex_of_ne _ _ hadj_q (fun h ↦ hjqr.symm (Sum.inr.inj h))).trans hdrr
  have hval : K23.IsListValidKempeSwap L d₁ a p (Sum.inl 0) :=
    (isListValidKempeSwap_iff_forall_mem_kempeComponent hd₁ a p (Sum.inl 0)).mpr fun u _ ↦ by
      rcases u with i | j; exacts [by rw [hL_inl i]; simp,
        by rcases hj_cases j with rfl | rfl | rfl
           exacts [by rw [hRp]; simp,
             ⟨fun h ↦ (haq (h.symm.trans h1rq)).elim, fun h ↦ (hpq (h.symm.trans h1rq)).elim⟩,
             ⟨fun h ↦ (haq (h.symm.trans h1rr)).elim, fun h ↦ (hpq (h.symm.trans h1rr)).elim⟩]]
  have hmem0 : Sum.inl 0 ∈ d₁.kempeComponent a p (Sum.inl 0) :=
    Coloring.mem_kempeComponent_self_iff.mpr (Or.inr h10)
  have hmem1 : Sum.inl 1 ∈ d₁.kempeComponent a p (Sum.inl 0) := d₁.kempeComponent_adj_mem
    (d₁.kempeComponent_adj_mem hmem0 (k23_adj_inl_inr 0 jp)
      (Or.inl ((d.recolorVertex_of_ne _ _ hadj_q (fun h ↦ hjpq (Sum.inr.inj h))).trans hdrp)))
    (k23_adj_inl_inr 1 jp).symm (Or.inr h11)
  exact ((ListKempeEquiv.of_recolorVertex hd (Sum.inr jq) q hadj_q (by rw [hRq]; simp)).trans
    (ListKempeEquiv.of_kempeSwap hd₁ hval)).trans (k23_listKempeEquiv_of_inl_eq hc₀ hval
      ((d₁.kempeSwap_apply_of_mem_right hmem0 h10).trans hc0_0.symm)
      ((d₁.kempeSwap_apply_of_mem_right hmem1 h11).trans hc0_1.symm))

private lemma k23_isListSwappable_of_triple {L : (Fin 2 ⊕ Fin 3) → Finset ℕ}
    {j₁ j₂ j₃ : Fin 3} (hj₁₂ : j₁ ≠ j₂) (hj₁₃ : j₁ ≠ j₃) (hj₂₃ : j₂ ≠ j₃)
    {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hL_inl : ∀ i : Fin 2, L (Sum.inl i) = {a, b, c})
    (hR1 : L (Sum.inr j₁) = {a, b}) (hR2 : L (Sum.inr j₂) = {a, c})
    (hR3 : L (Sum.inr j₃) = {b, c}) :
    (completeBipartiteGraph (Fin 2) (Fin 3)).IsListSwappable L := by
  let K23 := completeBipartiteGraph (Fin 2) (Fin 3)
  have hj_cases (j : Fin 3) : j = j₁ ∨ j = j₂ ∨ j = j₃ := by
    revert j hj₁₂ hj₁₃ hj₂₃; fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;> decide
  let c₀ : K23.Coloring ℕ := Coloring.mk
    (fun v ↦ match v with | Sum.inl _ => a | Sum.inr j => if j = j₂ then c else b)
    fun {u v} huv heq ↦ by
      rcases u with _ | _ <;> rcases v with _ | _ <;> first
        | exact (k23_no_adj_left huv).elim | exact (k23_no_adj_right huv).elim
        | (dsimp only at heq; split_ifs at heq <;> first | exact hac heq | exact hab heq)
        | (dsimp only at heq; split_ifs at heq <;> first | exact hac heq.symm | exact hab heq.symm)
  have hc₀ : c₀.RespectsList L := fun v ↦ by
    rcases v with i | j; exacts [by change a ∈ L (Sum.inl i); rw [hL_inl i]; simp,
      by change (if j = j₂ then c else b) ∈ L (Sum.inr j)
         rcases hj_cases j with rfl | rfl | rfl <;> simp [hR1, hR2, hR3, hj₁₂, hj₂₃.symm]]
  have hto (d : K23.Coloring ℕ) (hd : d.RespectsList L) : K23.ListKempeEquiv L d c₀ := by
    have hd0 : d (Sum.inl 0) ∈ ({a, b, c} : Finset ℕ) := hL_inl 0 ▸ hd (Sum.inl 0)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd0
    rcases hd0 with h0a | h0b | h0c
    · have hrb : d (Sum.inr j₁) = b := by
        simpa [hR1, h0a ▸ (d.valid (k23_adj_inl_inr 0 j₁)).symm] using hd (Sum.inr j₁)
      have hrc : d (Sum.inr j₂) = c := by
        simpa [hR2, h0a ▸ (d.valid (k23_adj_inl_inr 0 j₂)).symm] using hd (Sum.inr j₂)
      have hd1a : d (Sum.inl 1) = a := by
        simpa [hL_inl 1, hrb ▸ d.valid (k23_adj_inl_inr 1 j₁),
          hrc ▸ d.valid (k23_adj_inl_inr 1 j₂)] using hd (Sum.inl 1)
      exact k23_listKempeEquiv_of_inl_eq hc₀ hd h0a hd1a
    · exact k23_three_distinct_step hc₀ hd hac hbc hj₁₂ hj₁₃ hj₂₃ hL_inl hR1 hR2 hR3 rfl rfl h0b
    · exact k23_three_distinct_step hc₀ hd hab hbc.symm hj₁₂.symm hj₂₃ hj₁₃
        (fun i ↦ (hL_inl i).trans (by ext; simp; tauto)) hR2 hR1 (hR3.trans (Finset.pair_comm b c))
        rfl rfl h0c
  exact isListSwappable_iff.mpr ⟨hasListColoring_iff_exists_respectsList.mpr ⟨c₀, hc₀⟩,
    fun d₁ d₂ hd₁ hd₂ ↦ (hto d₁ hd₁).trans (hto d₂ hd₂).symm⟩

private lemma k23_isListSwappable_of_three_distinct
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj]
    {L : (Fin 2 ⊕ Fin 3) → Finset ℕ}
    (hL : ∀ v, (L v).card = (completeBipartiteGraph (Fin 2) (Fin 3)).degree v)
    (hsub : ∀ (i : Fin 2) (j : Fin 3), L (Sum.inr j) ⊆ L (Sum.inl i))
    (hj01 : L (Sum.inr 0) ≠ L (Sum.inr 1)) (hj02 : L (Sum.inr 0) ≠ L (Sum.inr 2))
    (hj12 : L (Sum.inr 1) ≠ L (Sum.inr 2)) :
    (completeBipartiteGraph (Fin 2) (Fin 3)).IsListSwappable L := by
  classical
  obtain ⟨a, b, hab, hR0⟩ := Finset.card_eq_two.mp ((hL _).trans (k23_degree_right 0))
  have ha0 : a ∈ L (Sum.inr 0) := hR0 ▸ Finset.mem_insert_self _ _
  have hb0 : b ∈ L (Sum.inr 0) := hR0 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < (L (Sum.inl 0) \ {a, b}).card by
    have := Finset.card_sdiff_add_card_eq_card (Finset.insert_subset_iff.mpr
      ⟨hsub 0 0 ha0, Finset.singleton_subset_iff.mpr (hsub 0 0 hb0)⟩)
    have := (hL (Sum.inl 0)).trans (k23_degree_left 0); have := Finset.card_pair hab; omega)
  rcases Finset.mem_sdiff.mp hc with ⟨hcL0, hcab⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcab
  have hca : c ≠ a := hcab.1; have hcb : c ≠ b := hcab.2
  have mk_inl (i : Fin 2) (hci : c ∈ L (Sum.inl i)) : L (Sum.inl i) = {a, b, c} :=
    (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hsub i 0 ha0,
      Finset.insert_subset_iff.mpr ⟨hsub i 0 hb0, Finset.singleton_subset_iff.mpr hci⟩⟩)
      (by rw [(hL _).trans (k23_degree_left i), Finset.card_insert_of_notMem
        (by simp [hab, hca.symm]), Finset.card_insert_of_notMem (by simp [hcb.symm])]; simp)).symm
  have hL0_eq := mk_inl 0 hcL0
  have hmem_c (j : Fin 3) (hj0 : j ≠ 0) : c ∈ L (Sum.inr j) := by
    by_contra hnc; have heq := Finset.eq_of_subset_of_card_le (fun w hw ↦ by
      have := (hL0_eq ▸ hsub 0 j) hw; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl; exacts [ha0, hb0, (hnc hw).elim])
      (by rw [(hL _).trans (k23_degree_right 0), (hL _).trans (k23_degree_right j)])
    fin_cases j <;> [exact absurd rfl hj0; exact hj01 heq.symm; exact hj02 heq.symm]
  have hL_inl (i : Fin 2) : L (Sum.inl i) = {a, b, c} := mk_inl i (hsub i 1 (hmem_c 1 (by decide)))
  have hpair (j : Fin 3) (hj0 : j ≠ 0) : L (Sum.inr j) = {a, c} ∨ L (Sum.inr j) = {b, c} := by
    by_cases ha : a ∈ L (Sum.inr j)
    · exact Or.inl (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
        ⟨ha, Finset.singleton_subset_iff.mpr (hmem_c j hj0)⟩)
        (by rw [(hL _).trans (k23_degree_right j), Finset.card_pair hca.symm])).symm
    · exact Or.inr (Finset.eq_of_subset_of_card_le (fun w hw ↦ by
        have := (hL0_eq ▸ hsub 0 j) hw; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl; exacts [(ha hw).elim, by simp, by simp])
        (by rw [(hL _).trans (k23_degree_right j), Finset.card_pair hcb.symm]))
  rcases hpair 1 (by decide) with h1 | h1 <;> rcases hpair 2 (by decide) with h2 | h2
  exacts [absurd (h1.trans h2.symm) hj12,
    k23_isListSwappable_of_triple (by decide) (by decide) (by decide)
      hab hca.symm hcb.symm hL_inl hR0 h1 h2,
    k23_isListSwappable_of_triple (by decide) (by decide) (by decide)
      hab hca.symm hcb.symm hL_inl hR0 h2 h1,
    absurd (h1.trans h2.symm) hj12]

private lemma fin3_exists_ne (j₁ j₂ : Fin 3) (h : j₁ ≠ j₂) :
    ∃ j₃ : Fin 3, j₃ ≠ j₁ ∧ j₃ ≠ j₂ ∧ ∀ j : Fin 3, j = j₁ ∨ j = j₂ ∨ j = j₃ := by
  revert j₁ j₂ h; decide

/-- Concrete `[Nontrivial]` degree-swappable witness: `completeBipartiteGraph (Fin 2) (Fin 3)`
(`K_{2,3}`). -/
theorem isDegreeSwappable_completeBipartiteGraph_two_three
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin 3)).IsDegreeSwappable := by
  classical
  rw [isDegreeSwappable_iff, isFSwappable_iff]; intro L hL
  by_cases hsub : ∀ (i : Fin 2) (j : Fin 3), L (Sum.inr j) ⊆ L (Sum.inl i)
  · by_cases hall : ∃ a, ∀ j : Fin 3, a ∈ L (Sum.inr j)
    · exact k23_isListSwappable_of_mem_all_right hL hsub hall.choose_spec
    · have hne (j₁ j₂ : Fin 3) (hj : j₁ ≠ j₂) : L (Sum.inr j₁) ≠ L (Sum.inr j₂) := fun heq ↦ by
        obtain ⟨j₃, _, _, hj_cases⟩ := fin3_exists_ne j₁ j₂ hj
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (L (Sum.inr j₁) ∩ L (Sum.inr j₃)).card by
          have := Finset.card_le_card (Finset.union_subset (hsub 0 j₁) (hsub 0 j₃))
          have := Finset.card_inter_add_card_union (L (Sum.inr j₁)) (L (Sum.inr j₃))
          have := (hL (Sum.inl 0)).trans (k23_degree_left 0)
          have := (hL (Sum.inr j₁)).trans (k23_degree_right j₁)
          have := (hL (Sum.inr j₃)).trans (k23_degree_right j₃); omega)
        refine hall ⟨a, fun j ↦ ?_⟩; rcases hj_cases j with rfl | rfl | rfl
        exacts [(Finset.mem_inter.mp ha).1, heq ▸ (Finset.mem_inter.mp ha).1,
          (Finset.mem_inter.mp ha).2]
      exact k23_isListSwappable_of_three_distinct hL hsub
        (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide))
  · push Not at hsub; obtain ⟨i, j, hij⟩ := hsub
    obtain ⟨x, hxR, hxL⟩ := Finset.not_subset.mp hij
    refine k23_isListSwappable_of_card_inter_le_one hL i j ?_
    have hsub1 : L (Sum.inl i) ∩ L (Sum.inr j) ⊆ (L (Sum.inr j)).erase x := fun z hz ↦
      Finset.mem_erase.mpr
        ⟨fun h ↦ hxL (h ▸ (Finset.mem_inter.mp hz).1), (Finset.mem_inter.mp hz).2⟩
    have := (Finset.card_le_card hsub1).trans (Finset.card_erase_of_mem hxR).le
    have := (hL (Sum.inr j)).trans (k23_degree_right j); omega

/-- A connected `3`-regular simple graph on `Fin 8` containing an induced `K_{2,3}` on `{0,…,4}`. -/
def cubicWithK23 : SimpleGraph (Fin 8) where
  Adj u v := ((u.val < 2 ∧ 2 ≤ v.val ∧ v.val < 5) || (v.val < 2 ∧ 2 ≤ u.val ∧ u.val < 5) ||
    (2 ≤ u.val ∧ u.val < 5 ∧ v.val = u.val + 3) || (2 ≤ v.val ∧ v.val < 5 ∧ u.val = v.val + 3) ||
    (5 ≤ u.val ∧ 5 ≤ v.val ∧ u ≠ v)) = true
  symm := ⟨fun u v ↦ by revert u v; decide⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

instance : DecidableRel cubicWithK23.Adj := fun u v ↦ by delta cubicWithK23; infer_instance

/-- Concrete `[Nontrivial]` `3`-swappable witness via
`isKSwappable_of_connected_of_isRegularOfDegree_of_induce_isDegreeSwappable`:
`cubicWithK23` is `3`-swappable. -/
theorem isKSwappable_cubicWithK23 : cubicWithK23.IsKSwappable 3 := by
  have hconn : cubicWithK23.Connected := Connected.mk fun u v ↦ by
    have r (y : Fin 8) (h : cubicWithK23.Adj 0 y) := Adj.reachable h
    have h0 (x : Fin 8) : cubicWithK23.Reachable 0 x := by
      fin_cases x <;> first
        | exact Reachable.refl 0 | exact r _ (by decide)
        | exact (r 2 (by decide)).trans (Adj.reachable (by decide))
        | exact (r 3 (by decide)).trans (Adj.reachable (by decide))
        | exact (r 4 (by decide)).trans (Adj.reachable (by decide))
    exact (h0 u).symm.trans (h0 v)
  have hreg : cubicWithK23.IsRegularOfDegree 3 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree]; fin_cases v <;> decide
  classical
  let S : Set (Fin 8) := {v : Fin 8 | v.val < 5}
  let e : cubicWithK23.induce S ≃g completeBipartiteGraph (Fin 2) (Fin 3) :=
    { toFun := fun x ↦ if h : x.1.val < 2 then Sum.inl ⟨x.1.val, h⟩
        else Sum.inr ⟨x.1.val - 2, by have := x.2; dsimp [S] at this; omega⟩
      invFun := Sum.elim (fun i ↦ ⟨⟨i.1, by omega⟩, by dsimp [S]; omega⟩)
        (fun j ↦ ⟨⟨j.1 + 2, by omega⟩, by dsimp [S]; omega⟩)
      left_inv := fun ⟨x, hx⟩ ↦ by fin_cases x <;> first | exact absurd hx (by decide) | rfl
      right_inv := fun x ↦ by rcases x with i | j <;> [fin_cases i <;> rfl; fin_cases j <;> rfl]
      map_rel_iff' := fun {x y} ↦ by
        rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
        fin_cases x <;> fin_cases y <;> first
          | exact absurd hx (by decide) | exact absurd hy (by decide)
          | simp [cubicWithK23, completeBipartiteGraph] }
  exact isKSwappable_of_connected_of_isRegularOfDegree_of_induce_isDegreeSwappable hconn hreg
    ⟨0, by decide⟩ (e.isDegreeSwappable_iff.mpr isDegreeSwappable_completeBipartiteGraph_two_three)

end Witnesses

end SimpleGraph
