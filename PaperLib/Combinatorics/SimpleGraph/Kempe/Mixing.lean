module

public import PaperLib.Combinatorics.SimpleGraph.Kempe.Defs

/-!
# Swappability, Polymorphic Transfer, and Mixing Combinators

Swappability predicates (`IsListSwappable`, `IsFSwappable`, `IsDegreeSwappable`, `IsKSwappable`),
polymorphic color-type transfer, graph isomorphism invariance, connected-component reduction,
mixing combinators (`ListMixes`, `ListMixesWith`, `listColoringsWith`), and concrete
`[Nontrivial]` witnesses on `⊤ : SimpleGraph (Fin 2)` and `⊤ : SimpleGraph (Fin 3)`.

## Main declarations

- **Swappability**: `SimpleGraph.IsListSwappable`, `SimpleGraph.IsListSwappable.hasListColoring`,
  `SimpleGraph.IsFSwappable`, `SimpleGraph.IsDegreeSwappable`, `SimpleGraph.IsKSwappable`.
- **Transfer and reductions**: `SimpleGraph.IsFSwappable.isListSwappable`,
  `SimpleGraph.Iso.isListSwappable_iff`, `SimpleGraph.Iso.isFSwappable_iff`,
  `SimpleGraph.Iso.isDegreeSwappable_iff`, `SimpleGraph.Iso.isKSwappable_iff`,
  `SimpleGraph.IsDegreeSwappable.isKSwappable_of_isRegularOfDegree`,
  `SimpleGraph.isListSwappable_iff_forall_connectedComponent`,
  `SimpleGraph.isFSwappable_iff_forall_connectedComponent`.
- **Mixing combinators**: `SimpleGraph.ListMixes`, `SimpleGraph.ListMixesWith`,
  `SimpleGraph.listColoringsWith`, `SimpleGraph.isListSwappable_of_listMixes`,
  `SimpleGraph.isListSwappable_of_forall_listMixesWith`.
- **Witnesses**: `SimpleGraph.isKSwappable_top_fin_two_two`,
  `SimpleGraph.not_isKSwappable_top_fin_two_one`,
  `SimpleGraph.not_isKSwappable_top_fin_three_two`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Swappability Predicates -/

section Swappability

variable {V W α β : Type*}

/-- A simple graph `G` is *`L`-swappable* (`IsListSwappable G L`) if it admits at least one
`L`-list coloring and every two `L`-list colorings of `G` are `L`-Kempe equivalent. -/
def IsListSwappable (G : SimpleGraph V) (L : V → Finset α) : Prop :=
  G.HasListColoring L ∧
    ∀ c₁ c₂ : G.Coloring α, c₁.RespectsList L → c₂.RespectsList L →
      G.ListKempeEquiv L c₁ c₂

/-- Definitional expansion of `SimpleGraph.IsListSwappable`. -/
lemma isListSwappable_def (G : SimpleGraph V) (L : V → Finset α) :
    G.IsListSwappable L =
      (G.HasListColoring L ∧
        ∀ c₁ c₂ : G.Coloring α, c₁.RespectsList L → c₂.RespectsList L →
          G.ListKempeEquiv L c₁ c₂) := rfl

/-- Logical characterization of `SimpleGraph.IsListSwappable`. -/
@[simp, grind =]
theorem isListSwappable_iff {G : SimpleGraph V} {L : V → Finset α} :
    G.IsListSwappable L ↔
      G.HasListColoring L ∧
        ∀ c₁ c₂ : G.Coloring α, c₁.RespectsList L → c₂.RespectsList L →
          G.ListKempeEquiv L c₁ c₂ := Iff.rfl

/-- An `L`-swappable graph admits at least one `L`-list coloring. -/
theorem IsListSwappable.hasListColoring {G : SimpleGraph V} {L : V → Finset α}
    (h : G.IsListSwappable L) : G.HasListColoring L :=
  h.1

/-- A simple graph `G` is *`f`-swappable* (`IsFSwappable G f`) if it is `L`-swappable for every
list assignment `L : V → Finset ℕ` with `(L v).card = f v` at every vertex `v`. -/
def IsFSwappable (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v : V, (L v).card = f v) → G.IsListSwappable L

/-- Definitional expansion of `SimpleGraph.IsFSwappable`. -/
lemma isFSwappable_def (G : SimpleGraph V) (f : V → ℕ) :
    G.IsFSwappable f =
      ∀ L : V → Finset ℕ, (∀ v : V, (L v).card = f v) → G.IsListSwappable L := rfl

/-- Logical characterization of `SimpleGraph.IsFSwappable`. -/
@[simp, grind =]
theorem isFSwappable_iff {G : SimpleGraph V} {f : V → ℕ} :
    G.IsFSwappable f ↔
      ∀ L : V → Finset ℕ, (∀ v : V, (L v).card = f v) → G.IsListSwappable L := Iff.rfl

/-- A finite simple graph `G` is *degree-swappable* (`IsDegreeSwappable G`) if it is
`G.degree`-swappable. -/
def IsDegreeSwappable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.IsFSwappable (fun v ↦ G.degree v)

/-- Definitional expansion of `SimpleGraph.IsDegreeSwappable`. -/
lemma isDegreeSwappable_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsDegreeSwappable = G.IsFSwappable (fun v ↦ G.degree v) := rfl

/-- Logical characterization of `SimpleGraph.IsDegreeSwappable`. -/
@[simp, grind =]
theorem isDegreeSwappable_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.IsDegreeSwappable ↔ G.IsFSwappable (fun v ↦ G.degree v) := Iff.rfl

/-- A simple graph `G` is *`k`-swappable* (`IsKSwappable G k`) if it is `(fun _ ↦ k)`-swappable. -/
def IsKSwappable (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.IsFSwappable (fun _ ↦ k)

/-- Definitional expansion of `SimpleGraph.IsKSwappable`. -/
lemma isKSwappable_def (G : SimpleGraph V) (k : ℕ) :
    G.IsKSwappable k = G.IsFSwappable (fun _ ↦ k) := rfl

/-- Logical characterization of `SimpleGraph.IsKSwappable`. -/
@[simp, grind =]
theorem isKSwappable_iff {G : SimpleGraph V} {k : ℕ} :
    G.IsKSwappable k ↔ G.IsFSwappable (fun _ ↦ k) := Iff.rfl

end Swappability

/-! ### 2. Polymorphic Transfer, Isomorphism Invariance, and Component Reduction -/

section TransferAndReduction

variable {V W α : Type*}

/-- Polymorphic color-type transfer: on a finite vertex type, `f`-swappability on `ℕ`-valued lists
implies `L`-swappability for lists `L : V → Finset α` over any color type `α` with
`(L v).card = f v`. -/
theorem IsFSwappable.isListSwappable [Finite V] {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsFSwappable f) {L : V → Finset α} (hcard : ∀ v : V, (L v).card = f v) :
    G.IsListSwappable L := by
  classical
  have := Fintype.ofFinite V
  set U : Finset α := Finset.univ.biUnion L
  let e : U ≃ Fin U.card := U.equivFin
  let ι : Fin U.card ↪ α :=
    ⟨fun i ↦ (e.symm i).1, fun _ _ h ↦ e.symm.injective (Subtype.ext h)⟩
  let L₀ : V → Finset (Fin U.card) :=
    fun v ↦ (L v).preimage ι fun _ _ _ _ h ↦ ι.injective h
  have hL₀_map : ∀ v : V, (L₀ v).map ι = L v := fun v ↦ by
    ext x
    simp only [L₀, Finset.mem_map]
    refine ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ Finset.mem_preimage.mp hi, fun hx ↦ ?_⟩
    have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hx⟩
    have hι : ι (e ⟨x, hxU⟩) = x := congrArg Subtype.val (e.symm_apply_apply ⟨x, hxU⟩)
    exact ⟨e ⟨x, hxU⟩, Finset.mem_preimage.mpr (hι.symm ▸ hx), hι⟩
  let L_nat : V → Finset ℕ := fun v ↦ (L₀ v).map Fin.valEmbedding
  have hcard_nat : ∀ v : V, (L_nat v).card = f v := fun v ↦ by
    rw [Finset.card_map, ← hcard v, ← hL₀_map v, Finset.card_map]
  obtain ⟨hcol_nat, hmix_nat⟩ := (isFSwappable_iff.mp hf) L_nat hcard_nat
  obtain ⟨c_nat, hc_nat⟩ := hasListColoring_iff_exists_respectsList.mp hcol_nat
  obtain ⟨c₀, hc₀, _⟩ := hc_nat.exists_eq_recolorOfEmbedding Fin.valEmbedding
  have hcol : G.HasListColoring L := by
    refine hasListColoring_iff_exists_respectsList.mpr ⟨G.recolorOfEmbedding ι c₀, ?_⟩
    simpa [hL₀_map] using hc₀.map_emb ι
  refine isListSwappable_iff.mpr ⟨hcol, fun c₁ c₂ hc₁ hc₂ ↦ ?_⟩
  have hc₁' : c₁.RespectsList (fun v ↦ (L₀ v).map ι) := by
    simpa [hL₀_map] using hc₁
  have hc₂' : c₂.RespectsList (fun v ↦ (L₀ v).map ι) := by
    simpa [hL₀_map] using hc₂
  obtain ⟨c₁₀, hc₁₀, rfl⟩ := hc₁'.exists_eq_recolorOfEmbedding ι
  obtain ⟨c₂₀, hc₂₀, rfl⟩ := hc₂'.exists_eq_recolorOfEmbedding ι
  have hnat_eq := hmix_nat _ _ (hc₁₀.map_emb Fin.valEmbedding) (hc₂₀.map_emb Fin.valEmbedding)
  simpa [hL₀_map] using
    ListKempeEquiv.map_emb ι ((ListKempeEquiv.map_emb_iff Fin.valEmbedding).mp hnat_eq)

/-- On a finite graph, degree-swappability implies `L`-swappability for every polymorphic
degree-assignment `L : V → Finset α`. -/
theorem IsDegreeSwappable.isListSwappable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsDegreeSwappable) {L : V → Finset α} (hcard : ∀ v : V, (L v).card = G.degree v) :
    G.IsListSwappable L :=
  (isDegreeSwappable_iff.mp hG).isListSwappable hcard

/-- On a finite vertex type, `k`-swappability implies `L`-swappability for every polymorphic
`k`-assignment `L : V → Finset α`. -/
theorem IsKSwappable.isListSwappable [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsKSwappable k) {L : V → Finset α} (hcard : ∀ v : V, (L v).card = k) :
    G.IsListSwappable L :=
  (isKSwappable_iff.mp hG).isListSwappable hcard

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsListSwappable`. -/
theorem Iso.isListSwappable_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (L : V → Finset α) :
    G'.IsListSwappable (fun w ↦ L (e.symm w)) ↔ G.IsListSwappable L := by
  simp only [SimpleGraph.isListSwappable_iff, hasListColoring_iff_exists_respectsList]
  constructor
  · rintro ⟨⟨c', hc'⟩, hmix'⟩
    have hc : (c'.comap e.toHom).RespectsList L :=
      Coloring.respectsList_iff.mpr fun v ↦ by
        simpa using Coloring.respectsList_iff.mp hc' (e v)
    refine ⟨⟨c'.comap e.toHom, hc⟩, fun c₁ c₂ hc₁ hc₂ ↦ ?_⟩
    exact (ListKempeEquiv.congr e).mp
      (hmix' (c₁.comap e.symm.toHom) (c₂.comap e.symm.toHom) (hc₁.comap_iso e) (hc₂.comap_iso e))
  · rintro ⟨⟨c, hc⟩, hmix⟩
    refine ⟨⟨c.comap e.symm.toHom, hc.comap_iso e⟩, fun c₁' c₂' hc₁' hc₂' ↦ ?_⟩
    have h₁ : (c₁'.comap e.toHom).RespectsList L :=
      Coloring.respectsList_iff.mpr fun v ↦ by
        simpa using Coloring.respectsList_iff.mp hc₁' (e v)
    have h₂ : (c₂'.comap e.toHom).RespectsList L :=
      Coloring.respectsList_iff.mpr fun v ↦ by
        simpa using Coloring.respectsList_iff.mp hc₂' (e v)
    have hc1 : (c₁'.comap e.toHom).comap e.symm.toHom = c₁' := by ext w; simp
    have hc2 : (c₂'.comap e.toHom).comap e.symm.toHom = c₂' := by ext w; simp
    simpa [hc1, hc2] using (ListKempeEquiv.congr e).mpr (hmix _ _ h₁ h₂)

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsFSwappable`. -/
theorem Iso.isFSwappable_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (f : W → ℕ) : G.IsFSwappable (f ∘ e) ↔ G'.IsFSwappable f := by
  simp only [SimpleGraph.isFSwappable_iff]
  constructor
  · intro hG L' hL'
    have h := (e.isListSwappable_iff (fun v ↦ L' (e v))).mpr (hG _ fun v ↦ hL' (e v))
    simpa using h
  · intro hG' L hL
    exact (e.isListSwappable_iff L).mp
      (hG' (fun w ↦ L (e.symm w)) fun w ↦ by simp [hL (e.symm w)])

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsDegreeSwappable`. -/
theorem Iso.isDegreeSwappable_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj] (e : G ≃g G') :
    G.IsDegreeSwappable ↔ G'.IsDegreeSwappable := by
  have hdeg : (fun v ↦ G.degree v) = (fun w ↦ G'.degree w) ∘ e :=
    funext fun v ↦ (e.degree_eq v).symm
  rw [SimpleGraph.isDegreeSwappable_iff, SimpleGraph.isDegreeSwappable_iff, hdeg]
  exact e.isFSwappable_iff (fun w ↦ G'.degree w)

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsKSwappable`. -/
theorem Iso.isKSwappable_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (k : ℕ) :
    G.IsKSwappable k ↔ G'.IsKSwappable k :=
  e.isFSwappable_iff (fun _ ↦ k)

/-- A finite `k`-regular degree-swappable graph is `k`-swappable. -/
theorem IsDegreeSwappable.isKSwappable_of_isRegularOfDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hdeg : G.IsDegreeSwappable) (hreg : G.IsRegularOfDegree k) :
    G.IsKSwappable k := by
  rw [isKSwappable_iff, isFSwappable_iff]
  intro L hL
  exact (isDegreeSwappable_iff.mp hdeg) L fun v ↦ (hL v).trans (hreg v).symm

private lemma mem_kempeComponent_subset_supp {G : SimpleGraph V} (c : G.Coloring α)
    (a b : α) {C : G.ConnectedComponent} {v : V} (hv : v ∈ C.supp) :
    c.kempeComponent a b v ⊆ C.supp := fun u hu ↦ by
  obtain ⟨_, _, ⟨w⟩⟩ := Coloring.mem_kempeComponent_iff.mp hu
  exact (ConnectedComponent.eq.mpr ⟨w.map (Embedding.induce _).toHom⟩).symm.trans hv

private lemma kempeComponent_induce_supp {G : SimpleGraph V} (c : G.Coloring α)
    (a b : α) (C : G.ConnectedComponent) (v : C.supp) :
    (c.induce C.supp).kempeComponent a b v =
      Subtype.val ⁻¹' c.kempeComponent a b v.1 := by
  ext ⟨u, hu⟩
  simp only [Set.mem_preimage, Coloring.mem_kempeComponent_iff]
  constructor
  · rintro ⟨hv', hu', ⟨w⟩⟩
    let φ : (G.induce C.supp).induce {x : C.supp | c x.1 = a ∨ c x.1 = b} →g
        G.induce {x : V | c x = a ∨ c x = b} :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_rel' := id }
    exact ⟨hv', hu', ⟨w.map φ⟩⟩
  · rintro ⟨hv', hu', ⟨w⟩⟩
    have hwalk : ∀ {x y : {z : V | c z = a ∨ c z = b}}
        (q : (G.induce {z : V | c z = a ∨ c z = b}).Walk x y)
        (hx : x.1 ∈ C.supp) (hy : y.1 ∈ C.supp),
        ((G.induce C.supp).induce {z : C.supp | c z.1 = a ∨ c z.1 = b}).Reachable
          ⟨⟨x.1, hx⟩, x.2⟩ ⟨⟨y.1, hy⟩, y.2⟩ := by
      intro x y q hx hy
      induction q with
      | nil => exact Reachable.refl _
      | @cons x' z' _ hxz _ ih =>
        have hz' : z'.1 ∈ C.supp := (C.mem_supp_congr_adj hxz).mp hx
        exact (Adj.reachable (by exact hxz)).trans (ih hz' hy)
    exact ⟨hv', hu', hwalk w v.2 hu⟩

private lemma kempeSwap_induce_supp {G : SimpleGraph V} (c : G.Coloring α)
    (a b : α) (C : G.ConnectedComponent) (v : C.supp) :
    (c.kempeSwap a b v.1).induce C.supp = (c.induce C.supp).kempeSwap a b v := by
  classical
  ext ⟨u, hu⟩
  have hcomp := kempeComponent_induce_supp c a b C v
  change c.kempeSwap a b v.1 u = (c.induce C.supp).kempeSwap a b v ⟨u, hu⟩
  by_cases hmem : u ∈ c.kempeComponent a b v.1
  · have hmem' : (⟨u, hu⟩ : C.supp) ∈ (c.induce C.supp).kempeComponent a b v := hcomp ▸ hmem
    rw [c.kempeSwap_apply_of_mem_swap hmem, (c.induce C.supp).kempeSwap_apply_of_mem_swap hmem']
    rfl
  · have hnmem' : (⟨u, hu⟩ : C.supp) ∉ (c.induce C.supp).kempeComponent a b v := hcomp ▸ hmem
    rw [c.kempeSwap_apply_of_notMem hmem, (c.induce C.supp).kempeSwap_apply_of_notMem hnmem']
    rfl

private noncomputable def extendFromComponent {G : SimpleGraph V} (c_out : G.Coloring α)
    (C : G.ConnectedComponent) (b : (G.induce C.supp).Coloring α) : G.Coloring α := by
  classical
  refine Coloring.mk (fun v ↦ if hv : v ∈ C.supp then b ⟨v, hv⟩ else c_out v) fun {u w} huw ↦ ?_
  by_cases hu : u ∈ C.supp <;> by_cases hw : w ∈ C.supp
  · simp only [hu, hw, ↓reduceDIte]; exact b.valid huw
  · exact absurd ((C.mem_supp_congr_adj huw).mp hu) hw
  · exact absurd ((C.mem_supp_congr_adj huw).mpr hw) hu
  · simp only [hu, hw, ↓reduceDIte]; exact c_out.valid huw

private lemma extendFromComponent_apply_mem {G : SimpleGraph V} (c_out : G.Coloring α)
    (C : G.ConnectedComponent) (b : (G.induce C.supp).Coloring α) {v : V} (hv : v ∈ C.supp) :
    extendFromComponent c_out C b v = b ⟨v, hv⟩ := by
  classical change (if hv' : v ∈ C.supp then b ⟨v, hv'⟩ else c_out v) = _; simp [hv]

private lemma extendFromComponent_apply_notMem {G : SimpleGraph V} (c_out : G.Coloring α)
    (C : G.ConnectedComponent) (b : (G.induce C.supp).Coloring α) {v : V} (hv : v ∉ C.supp) :
    extendFromComponent c_out C b v = c_out v := by
  classical change (if hv' : v ∈ C.supp then b ⟨v, hv'⟩ else c_out v) = _; simp [hv]

private lemma extendFromComponent_respectsList {G : SimpleGraph V} {L : V → Finset α}
    (C : G.ConnectedComponent) {c_out : G.Coloring α} (hc_out : c_out.RespectsList L)
    {d : (G.induce C.supp).Coloring α} (hd : d.RespectsList (fun w ↦ L w.1)) :
    (extendFromComponent c_out C d).RespectsList L :=
  Coloring.respectsList_iff.mpr fun u ↦ by
    by_cases hu : u ∈ C.supp
    · rw [extendFromComponent_apply_mem c_out C d hu]
      exact Coloring.respectsList_iff.mp hd ⟨u, hu⟩
    · rw [extendFromComponent_apply_notMem c_out C d hu]
      exact Coloring.respectsList_iff.mp hc_out u

private lemma listKempeEquiv_induce_supp {G : SimpleGraph V} {L : V → Finset α}
    (C : G.ConnectedComponent) {c₁ c₂ : G.Coloring α} (h : G.ListKempeEquiv L c₁ c₂) :
    (G.induce C.supp).ListKempeEquiv (fun v ↦ L v.1) (c₁.induce C.supp) (c₂.induce C.supp) := by
  rw [listKempeEquiv_iff] at h
  induction h with
  | refl => exact ListKempeEquiv.refl _
  | @tail b' _ _ hstep ih =>
    rw [listKempeStep_iff] at hstep; obtain ⟨hc, a, b, v, rfl, hval⟩ := hstep
    refine ih.trans ?_
    by_cases hv : v ∈ C.supp
    · rw [kempeSwap_induce_supp _ a b C ⟨v, hv⟩]
      refine ListKempeEquiv.of_kempeSwap (hc.induce C.supp) ?_
      rw [isListValidKempeSwap_iff, ← kempeSwap_induce_supp _ a b C ⟨v, hv⟩]
      exact hval.induce C.supp
    · have heq : (b'.kempeSwap a b v).induce C.supp = b'.induce C.supp := by
        ext ⟨u, hu⟩
        have hnmem : u ∉ b'.kempeComponent a b v := fun hmem ↦ by
          obtain ⟨_, _, ⟨w⟩⟩ := Coloring.mem_kempeComponent_iff.mp hmem
          exact hv ((ConnectedComponent.eq.mpr ⟨w.map (Embedding.induce _).toHom⟩).trans hu)
        exact b'.kempeSwap_apply_of_notMem hnmem
      rw [heq]

private lemma listKempeEquiv_lift_supp {G : SimpleGraph V} {L : V → Finset α}
    (C : G.ConnectedComponent) {c_out : G.Coloring α} (hc_out : c_out.RespectsList L)
    {c₁' c₂' : (G.induce C.supp).Coloring α}
    (h : (G.induce C.supp).ListKempeEquiv (fun v ↦ L v.1) c₁' c₂') :
    G.ListKempeEquiv L (extendFromComponent c_out C c₁') (extendFromComponent c_out C c₂') := by
  rw [listKempeEquiv_iff] at h
  induction h with
  | refl => exact ListKempeEquiv.refl _
  | @tail b _ _ hstep ih =>
    rw [listKempeStep_iff] at hstep; obtain ⟨hb_list, x, y, v, rfl, hval⟩ := hstep
    have hswap : (extendFromComponent c_out C b).kempeSwap x y v.1 =
        extendFromComponent c_out C (b.kempeSwap x y v) := by
      ext u
      by_cases hu : u ∈ C.supp
      · have hsw := DFunLike.congr_fun
          (kempeSwap_induce_supp (extendFromComponent c_out C b) x y C v) ⟨u, hu⟩
        have hind : (extendFromComponent c_out C b).induce C.supp = b := by
          ext ⟨w, hw⟩; exact extendFromComponent_apply_mem c_out C b hw
        rw [hind] at hsw; rw [extendFromComponent_apply_mem c_out C _ hu]; exact hsw
      · have hnmem : u ∉ (extendFromComponent c_out C b).kempeComponent x y v.1 := fun hmem ↦
          hu (mem_kempeComponent_subset_supp _ x y v.2 hmem)
        rw [Coloring.kempeSwap_apply_of_notMem hnmem, extendFromComponent_apply_notMem c_out C b hu,
          extendFromComponent_apply_notMem c_out C _ hu]
    refine ih.trans ?_
    rw [← hswap]
    refine ListKempeEquiv.of_kempeSwap (extendFromComponent_respectsList C hc_out hb_list) ?_
    rw [isListValidKempeSwap_iff, hswap]
    exact extendFromComponent_respectsList C hc_out (isListValidKempeSwap_iff.mp hval)

/-- On a graph with finitely many connected components, `L`-swappability reduces to
`(L ∘ Subtype.val)`-swappability on every connected component. -/
theorem isListSwappable_iff_forall_connectedComponent {G : SimpleGraph V}
    [Finite G.ConnectedComponent] {L : V → Finset α} :
    G.IsListSwappable L ↔
      ∀ C : G.ConnectedComponent, C.toSimpleGraph.IsListSwappable (fun v ↦ L v.1) := by
  classical
  simp only [isListSwappable_iff, hasListColoring_iff_exists_respectsList]
  constructor
  · rintro ⟨⟨c, hc⟩, hmix⟩ C
    refine ⟨⟨c.induce C.supp, hc.induce C.supp⟩, fun c₁' c₂' hc₁' hc₂' ↦ ?_⟩
    have hmk_ind : ∀ d : (G.induce C.supp).Coloring α,
        (extendFromComponent c C d).induce C.supp = d := fun d ↦ by
      ext ⟨v, hv⟩; exact extendFromComponent_apply_mem c C d hv
    have heq := listKempeEquiv_induce_supp C (hmix (extendFromComponent c C c₁')
      (extendFromComponent c C c₂')
      (extendFromComponent_respectsList C hc hc₁') (extendFromComponent_respectsList C hc hc₂'))
    rwa [hmk_ind c₁', hmk_ind c₂'] at heq
  · intro hcomp
    choose col hcol_list using fun C ↦ (hcomp C).1
    let c₀ : G.Coloring α := G.homOfConnectedComponents col
    have hc₀_list : c₀.RespectsList L := Coloring.respectsList_iff.mpr fun v ↦ by
      simpa [c₀, homOfConnectedComponents_apply] using
        Coloring.respectsList_iff.mp (hcol_list (G.connectedComponentMk v))
          ⟨v, ConnectedComponent.connectedComponentMk_mem⟩
    refine ⟨⟨c₀, hc₀_list⟩, fun c₁ c₂ hc₁ hc₂ ↦ ?_⟩
    have := Fintype.ofFinite G.ConnectedComponent
    suffices ∀ (S : Finset G.ConnectedComponent) (d : G.Coloring α),
        d.RespectsList L → (∀ C ∉ S, ∀ v ∈ C.supp, d v = c₂ v) →
        G.ListKempeEquiv L d c₂ from
      this Finset.univ c₁ hc₁ fun _ hC ↦ (hC (Finset.mem_univ _)).elim
    intro S; induction S using Finset.induction_on with
    | empty =>
      intro d _ hd_eq
      have heq : d = c₂ := by
        ext v; exact hd_eq (G.connectedComponentMk v) (Finset.notMem_empty _) v rfl
      rw [heq]
    | @insert C S' hCS' ih =>
      intro d hd_list hd_eq
      let d_next := extendFromComponent d C (c₂.induce C.supp)
      have hd_next_list : d_next.RespectsList L :=
        extendFromComponent_respectsList C hd_list (hc₂.induce C.supp)
      have hcomp_eq := (hcomp C).2 (d.induce C.supp) (c₂.induce C.supp)
        (hd_list.induce C.supp) (hc₂.induce C.supp)
      have hd_ext : extendFromComponent d C (d.induce C.supp) = d := by
        ext v; by_cases hv : v ∈ C.supp
        · exact extendFromComponent_apply_mem d C _ hv
        · exact extendFromComponent_apply_notMem d C _ hv
      have hstep1 : G.ListKempeEquiv L d d_next := by
        simpa [hd_ext] using listKempeEquiv_lift_supp C hd_list hcomp_eq
      have hd_next_eq : ∀ D ∉ S', ∀ v ∈ D.supp, d_next v = c₂ v := by
        intro D hDS' v hvD
        by_cases hDC : D = C
        · subst hDC; exact extendFromComponent_apply_mem d D _ hvD
        · have hvC : v ∉ C.supp := fun hvC ↦ hDC (ConnectedComponent.eq_of_common_vertex hvD hvC)
          have hDS : D ∉ insert C S' := fun h ↦ (Finset.mem_insert.mp h).elim hDC hDS'
          rw [extendFromComponent_apply_notMem d C _ hvC, hd_eq D hDS v hvD]
      exact hstep1.trans (ih d_next hd_next_list hd_next_eq)

/-- On a graph with finitely many connected components, `f`-swappability reduces to
`(f ∘ Subtype.val)`-swappability on every connected component. -/
theorem isFSwappable_iff_forall_connectedComponent {G : SimpleGraph V}
    [Finite G.ConnectedComponent] {f : V → ℕ} :
    G.IsFSwappable f ↔
      ∀ C : G.ConnectedComponent, C.toSimpleGraph.IsFSwappable (fun v ↦ f v.1) := by
  classical
  simp only [isFSwappable_iff]
  constructor
  · intro hG C L_C hL_C
    let L : V → Finset ℕ := fun v ↦ if hv : v ∈ C.supp then L_C ⟨v, hv⟩ else Finset.range (f v)
    have hL_card : ∀ v : V, (L v).card = f v := fun v ↦ by
      by_cases hv : v ∈ C.supp
      · simp only [L, hv, ↓reduceDIte]; exact hL_C ⟨v, hv⟩
      · simp only [L, hv, ↓reduceDIte, Finset.card_range]
    have hsw := (isListSwappable_iff_forall_connectedComponent.mp (hG L hL_card)) C
    have hL_eq : (fun v : C ↦ L v.1) = L_C := funext fun v ↦ by
      simp only [L, show (v : V) ∈ C.supp from v.2, ↓reduceDIte]
    simpa [hL_eq] using hsw
  · intro hcomp L hL
    exact isListSwappable_iff_forall_connectedComponent.mpr
      fun C ↦ hcomp C (fun v ↦ L v.1) fun v ↦ hL v.1

end TransferAndReduction

/-! ### 3. Mixing Combinators and Pinned Coloring Slices -/

section MixingCombinators

variable {V α : Type*}

/-- A set `S` of colorings *`L`-mixes* if all pairs of colorings in `S` are `L`-Kempe
equivalent. -/
def ListMixes (G : SimpleGraph V) (L : V → Finset α) (S : Set (G.Coloring α)) : Prop :=
  ∀ c₁ ∈ S, ∀ c₂ ∈ S, G.ListKempeEquiv L c₁ c₂

/-- Definitional expansion of `SimpleGraph.ListMixes`. -/
lemma listMixes_def (G : SimpleGraph V) (L : V → Finset α) (S : Set (G.Coloring α)) :
    G.ListMixes L S = ∀ c₁ ∈ S, ∀ c₂ ∈ S, G.ListKempeEquiv L c₁ c₂ := rfl

/-- Logical characterization of `SimpleGraph.ListMixes`. -/
@[simp, grind =]
theorem listMixes_iff {G : SimpleGraph V} {L : V → Finset α} {S : Set (G.Coloring α)} :
    G.ListMixes L S ↔ ∀ c₁ ∈ S, ∀ c₂ ∈ S, G.ListKempeEquiv L c₁ c₂ := Iff.rfl

/-- A coloring `c` *`L`-mixes with* a set `S` (`ListMixesWith G L c S`) if `c` is `L`-Kempe
equivalent to some coloring in `S`. -/
def ListMixesWith (G : SimpleGraph V) (L : V → Finset α) (c : G.Coloring α)
    (S : Set (G.Coloring α)) : Prop :=
  ∃ c' ∈ S, G.ListKempeEquiv L c c'

/-- Definitional expansion of `SimpleGraph.ListMixesWith`. -/
lemma listMixesWith_def (G : SimpleGraph V) (L : V → Finset α) (c : G.Coloring α)
    (S : Set (G.Coloring α)) :
    G.ListMixesWith L c S = ∃ c' ∈ S, G.ListKempeEquiv L c c' := rfl

/-- Logical characterization of `SimpleGraph.ListMixesWith`. -/
@[simp, grind =]
theorem listMixesWith_iff {G : SimpleGraph V} {L : V → Finset α} {c : G.Coloring α}
    {S : Set (G.Coloring α)} :
    G.ListMixesWith L c S ↔ ∃ c' ∈ S, G.ListKempeEquiv L c c' := Iff.rfl

/-- The set of `L`-list colorings of `G` that assign color `a` to vertex `v`. -/
def listColoringsWith (G : SimpleGraph V) (L : V → Finset α) (v : V) (a : α) :
    Set (G.Coloring α) :=
  {c : G.Coloring α | c.RespectsList L ∧ c v = a}

/-- Definitional expansion of `SimpleGraph.listColoringsWith`. -/
lemma listColoringsWith_def (G : SimpleGraph V) (L : V → Finset α) (v : V) (a : α) :
    G.listColoringsWith L v a = {c : G.Coloring α | c.RespectsList L ∧ c v = a} := rfl

/-- Membership characterization for `SimpleGraph.listColoringsWith`. -/
@[simp, grind =]
theorem mem_listColoringsWith_iff {G : SimpleGraph V} {L : V → Finset α} {v : V} {a : α}
    {c : G.Coloring α} :
    c ∈ G.listColoringsWith L v a ↔ c.RespectsList L ∧ c v = a := Iff.rfl

/-- Passing to a subset preserves `SimpleGraph.ListMixes`. -/
theorem ListMixes.mono {G : SimpleGraph V} {L : V → Finset α} {S T : Set (G.Coloring α)}
    (hT : G.ListMixes L T) (hST : S ⊆ T) : G.ListMixes L S :=
  listMixes_iff.mpr fun _ hc₁ _ hc₂ ↦ (listMixes_iff.mp hT) _ (hST hc₁) _ (hST hc₂)

/-- Two mixing sets connected by an `L`-Kempe equivalence have a mixing union. -/
theorem ListMixes.union_of_exists_equiv {G : SimpleGraph V} {L : V → Finset α}
    {S T : Set (G.Coloring α)} (hS : G.ListMixes L S) (hT : G.ListMixes L T)
    (hex : ∃ c₁ ∈ S, ∃ c₂ ∈ T, G.ListKempeEquiv L c₁ c₂) : G.ListMixes L (S ∪ T) := by
  rw [listMixes_iff] at hS hT ⊢
  obtain ⟨a₁, ha₁, a₂, ha₂, haeq⟩ := hex
  rintro c₁ (hc₁ | hc₁) c₂ (hc₂ | hc₂)
  · exact hS c₁ hc₁ c₂ hc₂
  · exact (hS c₁ hc₁ a₁ ha₁).trans (haeq.trans (hT a₂ ha₂ c₂ hc₂))
  · exact (hT c₁ hc₁ a₂ ha₂).trans (haeq.symm.trans (hS a₁ ha₁ c₂ hc₂))
  · exact hT c₁ hc₁ c₂ hc₂

/-- Two mixing sets with a common coloring have a mixing union. -/
theorem ListMixes.union_of_nonempty_inter {G : SimpleGraph V} {L : V → Finset α}
    {S T : Set (G.Coloring α)} (hS : G.ListMixes L S) (hT : G.ListMixes L T)
    (hne : (S ∩ T).Nonempty) : G.ListMixes L (S ∪ T) :=
  let ⟨c₀, hc₀S, hc₀T⟩ := hne
  hS.union_of_exists_equiv hT ⟨c₀, hc₀S, c₀, hc₀T, ListKempeEquiv.refl _⟩

/-- An indexed union of mixing sets sharing a common coloring is mixing. -/
theorem ListMixes.iUnion_of_common {ι : Type*} {G : SimpleGraph V} {L : V → Finset α}
    {S : ι → Set (G.Coloring α)} (hS : ∀ i : ι, G.ListMixes L (S i))
    (hcommon : ∃ c₀ : G.Coloring α, ∀ i : ι, c₀ ∈ S i) : G.ListMixes L (⋃ i, S i) := by
  rw [listMixes_iff]
  obtain ⟨c₀, hc₀⟩ := hcommon
  intro c₁ hc₁ c₂ hc₂
  rw [Set.mem_iUnion] at hc₁ hc₂
  obtain ⟨i, hi⟩ := hc₁
  obtain ⟨j, hj⟩ := hc₂
  exact ((listMixes_iff.mp (hS i)) c₁ hi c₀ (hc₀ i)).trans
    ((listMixes_iff.mp (hS j)) c₀ (hc₀ j) c₂ hj)

/-- A union of a family of mixing sets sharing a common coloring is mixing. -/
theorem ListMixes.sUnion_of_common {G : SimpleGraph V} {L : V → Finset α}
    {ℱ : Set (Set (G.Coloring α))} (hℱ : ∀ S ∈ ℱ, G.ListMixes L S)
    (hcommon : ∃ c₀ : G.Coloring α, ∀ S ∈ ℱ, c₀ ∈ S) : G.ListMixes L (⋃₀ ℱ) := by
  rw [Set.sUnion_eq_iUnion]
  exact ListMixes.iUnion_of_common (fun S : ℱ ↦ hℱ S.1 S.2)
    (hcommon.imp fun c₀ hc₀ S ↦ hc₀ S.1 S.2)

/-- A bounded indexed union of mixing sets sharing a common coloring is mixing. -/
theorem ListMixes.biUnion_of_common {ι : Type*} {G : SimpleGraph V} {L : V → Finset α}
    {s : Set ι} {S : ι → Set (G.Coloring α)} (hS : ∀ i ∈ s, G.ListMixes L (S i))
    (hcommon : ∃ c₀ : G.Coloring α, ∀ i ∈ s, c₀ ∈ S i) :
    G.ListMixes L (⋃ i ∈ s, S i) := by
  rw [Set.biUnion_eq_iUnion]
  exact ListMixes.iUnion_of_common (fun i : s ↦ hS i.1 i.2)
    (hcommon.imp fun c₀ hc₀ i ↦ hc₀ i.1 i.2)

/-- Inserting a coloring that mixes with `S` into a mixing set `S` preserves `ListMixes`. -/
theorem ListMixes.insert_of_listMixesWith {G : SimpleGraph V} {L : V → Finset α}
    {S : Set (G.Coloring α)} {c : G.Coloring α} (hS : G.ListMixes L S)
    (hc : G.ListMixesWith L c S) : G.ListMixes L (insert c S) := by
  rw [listMixes_iff] at hS ⊢
  obtain ⟨c₀, hc₀, heq⟩ := listMixesWith_iff.mp hc
  rintro c₁ (rfl | hc₁) c₂ (rfl | hc₂)
  · exact ListKempeEquiv.refl _
  · exact heq.trans (hS c₀ hc₀ c₂ hc₂)
  · exact (hS c₁ hc₁ c₀ hc₀).trans heq.symm
  · exact hS c₁ hc₁ c₂ hc₂

/-- If `G` has an `L`-list coloring and all `L`-list colorings mix, then `G` is `L`-swappable. -/
theorem isListSwappable_of_listMixes {G : SimpleGraph V} {L : V → Finset α}
    (hcol : G.HasListColoring L) (hmix : G.ListMixes L {c | c.RespectsList L}) :
    G.IsListSwappable L :=
  isListSwappable_iff.mpr ⟨hcol, fun c₁ c₂ hc₁ hc₂ ↦ (listMixes_iff.mp hmix) c₁ hc₁ c₂ hc₂⟩

/-- If `G` has an `L`-list coloring and every `L`-list coloring mixes with a mixing set `S`, then
`G` is `L`-swappable. -/
theorem isListSwappable_of_forall_listMixesWith {G : SimpleGraph V} {L : V → Finset α}
    (hcol : G.HasListColoring L) {S : Set (G.Coloring α)} (hS : G.ListMixes L S)
    (hall : ∀ c : G.Coloring α, c.RespectsList L → G.ListMixesWith L c S) :
    G.IsListSwappable L := by
  refine isListSwappable_iff.mpr ⟨hcol, fun c₁ c₂ hc₁ hc₂ ↦ ?_⟩
  obtain ⟨c₁', hc₁', h₁⟩ := listMixesWith_iff.mp (hall c₁ hc₁)
  obtain ⟨c₂', hc₂', h₂⟩ := listMixesWith_iff.mp (hall c₂ hc₂)
  exact h₁.trans (((listMixes_iff.mp hS) c₁' hc₁' c₂' hc₂').trans h₂.symm)

end MixingCombinators

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private lemma listKempeEquiv_top_fin_two_of_ne {L : Fin 2 → Finset ℕ}
    {c₁ c₂ : (⊤ : SimpleGraph (Fin 2)).Coloring ℕ} (hc₁ : c₁.RespectsList L)
    (hc₂ : c₂.RespectsList L) (v : Fin 2) (hv : c₁ (1 - v) ≠ c₂ v) :
    (⊤ : SimpleGraph (Fin 2)).ListKempeEquiv L c₁ c₂ := by
  have hc₂m := Coloring.respectsList_iff.mp hc₂
  have hc₁m := Coloring.respectsList_iff.mp hc₁
  have ha0 : ∀ u : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj v u → c₁ u ≠ c₂ v := fun u _ ↦ by
    have huv : u = 1 - v := by fin_cases v <;> fin_cases u <;> simp_all
    exact huv ▸ hv
  let c' := c₁.recolorVertex v (c₂ v) ha0
  have ha1 : ∀ u : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj (1 - v) u → c' u ≠ c₂ (1 - v) := by
    intro u _; have hu_eq : u = v := by fin_cases v <;> fin_cases u <;> simp_all
    subst hu_eq
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj u (1 - u) := by fin_cases u <;> decide
    simpa [c'] using c₂.valid hadj
  have hc' : c'.RespectsList L := Coloring.respectsList_iff.mpr fun i ↦ by
    by_cases hi : i = v
    · subst hi; simpa [c'] using hc₂m i
    · rw [c₁.recolorVertex_of_ne v (c₂ v) ha0 hi]; exact hc₁m i
  have h1 := ListKempeEquiv.of_recolorVertex hc₁ v (c₂ v) ha0 (hc₂m v)
  have h2 := ListKempeEquiv.of_recolorVertex hc' (1 - v) (c₂ (1 - v)) ha1 (hc₂m (1 - v))
  have hfin : c'.recolorVertex (1 - v) (c₂ (1 - v)) ha1 = c₂ := by
    ext i; fin_cases v <;> fin_cases i <;> simp [c', Coloring.recolorVertex_of_ne]
  rw [← hfin]; exact h1.trans h2

/-- Positive `[Nontrivial]` witness: `K_2 = ⊤ : SimpleGraph (Fin 2)` is `2`-swappable. -/
theorem isKSwappable_top_fin_two_two : (⊤ : SimpleGraph (Fin 2)).IsKSwappable 2 := by
  rw [isKSwappable_iff, isFSwappable_iff]
  intro L hL
  have hcol : (⊤ : SimpleGraph (Fin 2)).HasListColoring L := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hL 0]; omega)
    have hcard_er : 0 < ((L 1).erase a).card := by
      have h1 := Finset.pred_card_le_card_erase (s := L 1) (a := a); rw [hL 1] at h1; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hcard_er
    obtain ⟨hne, hbL⟩ := Finset.mem_erase.mp hb
    refine hasListColoring_iff_exists_respectsList.mpr
      ⟨Coloring.mk (fun i ↦ if i = 0 then a else b) fun {u v} huv ↦ ?_,
        Coloring.respectsList_iff.mpr fun i ↦ ?_⟩
    · fin_cases u <;> fin_cases v <;> first | exact (huv rfl).elim | exact hne | exact hne.symm
    · fin_cases i <;> assumption
  refine isListSwappable_iff.mpr ⟨hcol, fun c₁ c₂ hc₁ hc₂ ↦ ?_⟩
  by_cases h01 : c₁ 1 ≠ c₂ 0
  · exact listKempeEquiv_top_fin_two_of_ne hc₁ hc₂ 0 h01
  · push Not at h01
    by_cases h10 : c₁ 0 ≠ c₂ 1
    · exact listKempeEquiv_top_fin_two_of_ne hc₁ hc₂ 1 h10
    · push Not at h10
      have h0_mem : (0 : Fin 2) ∈ c₁.kempeComponent (c₁ 0) (c₁ 1) 0 :=
        Coloring.mem_kempeComponent_self_iff.mpr (Or.inl rfl)
      have h1_mem : (1 : Fin 2) ∈ c₁.kempeComponent (c₁ 0) (c₁ 1) 0 :=
        Coloring.kempeComponent_adj_mem h0_mem (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
          (Or.inr rfl)
      have hsw : c₁.kempeSwap (c₁ 0) (c₁ 1) 0 = c₂ := by
        ext i; fin_cases i
        · exact (c₁.kempeSwap_apply_of_mem_left h0_mem rfl).trans h01
        · exact (c₁.kempeSwap_apply_of_mem_right h1_mem rfl).trans h10
      exact hsw ▸ ListKempeEquiv.of_kempeSwap hc₁ (by rw [isListValidKempeSwap_iff, hsw]; exact hc₂)

/-- Negative `[Nontrivial]` witness: `K_2 = ⊤ : SimpleGraph (Fin 2)` is not `1`-swappable. -/
theorem not_isKSwappable_top_fin_two_one : ¬ (⊤ : SimpleGraph (Fin 2)).IsKSwappable 1 := by
  rw [isKSwappable_iff, isFSwappable_iff]
  intro h
  have hsw := h (fun _ : Fin 2 ↦ ({0} : Finset ℕ)) fun _ ↦ Finset.card_singleton 0
  obtain ⟨c, hc⟩ := hasListColoring_iff_exists_respectsList.mp (isListSwappable_iff.mp hsw).1
  have hcm := Coloring.respectsList_iff.mp hc
  exact c.valid (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
    ((Finset.mem_singleton.mp (hcm 0)).trans (Finset.mem_singleton.mp (hcm 1)).symm)

/-- Negative `[Nontrivial]` witness: `K_3 = ⊤ : SimpleGraph (Fin 3)` is not `2`-swappable. -/
theorem not_isKSwappable_top_fin_three_two : ¬ (⊤ : SimpleGraph (Fin 3)).IsKSwappable 2 := by
  rw [isKSwappable_iff, isFSwappable_iff]
  intro h
  have hsw := h (fun _ : Fin 3 ↦ ({0, 1} : Finset ℕ)) fun _ ↦ rfl
  obtain ⟨c, hc⟩ := hasListColoring_iff_exists_respectsList.mp (isListSwappable_iff.mp hsw).1
  have hc' : ∀ i : Fin 3, c i = 0 ∨ c i = 1 := fun i ↦ by
    simpa using Coloring.respectsList_iff.mp hc i
  rcases hc' 0 with h0 | h0 <;> rcases hc' 1 with h1 | h1 <;> rcases hc' 2 with h2 | h2 <;>
    first
    | exact c.valid (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1) (h0.trans h1.symm)
    | exact c.valid (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2) (h0.trans h2.symm)
    | exact c.valid (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2) (h1.trans h2.symm)

end Witnesses

end SimpleGraph
