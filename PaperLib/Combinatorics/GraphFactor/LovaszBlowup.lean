module

public import PaperLib.Combinatorics.GraphFactor.LovaszOddComponents
public import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds
public import Mathlib.Combinatorics.SimpleGraph.Tutte

import Mathlib.Tactic.FinCases

/-!
# Symmetric Twin-Copy Blow-Up Graph and Gallai–Edmonds Barrier Reduction

This module constructs the symmetric twin-copy blow-up graph (`SimpleGraph.LovaszBlowupVert`,
`SimpleGraph.lovaszBlowupGraph`), proves that a perfect matching in $G^*$ projects to a
$(g, f)$-factor of $G$, reduces arbitrary Tutte violators of $G^*$ via the Gallai–Edmonds
decomposition to $(S, T)$-barrier blow-up sets (`SimpleGraph.lovaszBlowupSet`), and bounds the
odd-component count of $G^* - U_{S, T}$ by Lovász's expression.

## Main declarations

- `SimpleGraph.LovaszBlowupVert`, `SimpleGraph.lovaszBlowupGraph`,
  `SimpleGraph.lovaszBlowupGraph_def`, `SimpleGraph.lovaszBlowupGraph_adj_inl_inl`,
  `SimpleGraph.lovaszBlowupGraph_adj_inl_inr`, `SimpleGraph.lovaszBlowupGraph_adj_inr_inl`,
  `SimpleGraph.lovaszBlowupGraph_adj_inr_inr`: vertex type and adjacency of the symmetric twin-copy
  blow-up graph $G^*$ associated to `G` and `(g, f)`.
- `SimpleGraph.lovaszBlowupSet`, `SimpleGraph.ncard_lovaszBlowupSet`,
  `SimpleGraph.hasGFFactor_of_maxMatchedOn_lovaszBlowupGraph_eq`,
  `SimpleGraph.exists_disjoint_isTutteViolator_lovaszBlowupSet`,
  `SimpleGraph.oddComponents_lovaszBlowupSet_le`: matching-to-factor projection, Gallai–Edmonds
  barrier reduction, and odd-component region bound.
-/

namespace SimpleGraph

section Helpers

private theorem even_ncard_of_involutive {α : Type*} {s : Set α} (hs : s.Finite)
    (f : α → α) (hf_mem : ∀ x ∈ s, f x ∈ s) (hf_inv : ∀ x ∈ s, f (f x) = x)
    (hf_ne : ∀ x ∈ s, f x ≠ x) : Even s.ncard := by
  suffices ∀ n : ℕ, ∀ t : Set α, t.Finite → t.ncard = n →
      (∀ x ∈ t, f x ∈ t) → (∀ x ∈ t, f (f x) = x) → (∀ x ∈ t, f x ≠ x) → Even n from
    this s.ncard s hs rfl hf_mem hf_inv hf_ne
  intro n; refine Nat.strongRecOn n fun n ih t ht hcard hmem hinv hne ↦ ?_
  rcases t.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [Set.ncard_empty] at hcard; subst hcard; exact ⟨0, rfl⟩
  · let p : Set α := {x, f x}
    have hp_sub : p ⊆ t := fun y hy ↦ hy.elim (fun h ↦ h ▸ hx) (fun h ↦ h ▸ hmem x hx)
    have hp_card : p.ncard = 2 := Set.ncard_pair (hne x hx).symm
    have hsum : (t \ p).ncard + 2 = n := by
      rw [← hp_card, ← Set.ncard_union_eq Set.disjoint_sdiff_left ht.sdiff (Set.toFinite p),
        Set.sdiff_union_of_subset hp_sub, hcard]
    have ht'_mem : ∀ y ∈ t \ p, f y ∈ t \ p := fun y ⟨hyt, hyp⟩ ↦
      ⟨hmem y hyt, fun hfy ↦ by
        rcases hfy with hfx | hffx
        · exact hyp (Or.inr (by rw [← hinv y hyt, hfx]; rfl))
        · exact hyp (Or.inl (by rw [← hinv y hyt, hffx, hinv x hx]))⟩
    obtain ⟨r, hr⟩ := ih (t \ p).ncard (by omega) (t \ p) ht.sdiff rfl ht'_mem
      (fun y hy ↦ hinv y hy.1) (fun y hy ↦ hne y hy.1)
    exact ⟨r + 1, by omega⟩

private theorem ncard_le_two_of_forall_triple {α : Type*} {s : Set α} (hs : s.Finite)
    (h : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a = b ∨ a = c ∨ b = c) : s.ncard ≤ 2 := by
  by_contra hgt; push Not at hgt
  obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (s := s) (by omega)
  have hb_card : (s \ {a}).ncard = s.ncard - 1 := by
    have := Set.ncard_sdiff_singleton_add_one ha hs; omega
  obtain ⟨b, hb, hba⟩ : ∃ b ∈ s, b ≠ a := by
    obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero (s := s \ {a}) (by omega); exact ⟨b, hb.1, hb.2⟩
  have hc_card : ((s \ {a}) \ {b}).ncard = (s \ {a}).ncard - 1 := by
    have := Set.ncard_sdiff_singleton_add_one (s := s \ {a}) ⟨hb, hba⟩ hs.sdiff; omega
  obtain ⟨c, ⟨hc, hca⟩, hcb⟩ := Set.nonempty_of_ncard_ne_zero (s := (s \ {a}) \ {b}) (by omega)
  rcases h a ha b hb c hc with rfl | rfl | rfl <;> contradiction

private theorem deleteVerts_top_coe_adj {W : Type*} {H : SimpleGraph W} {U : Set W}
    {a b : ((⊤ : H.Subgraph).deleteVerts U).verts} :
    ((⊤ : H.Subgraph).deleteVerts U).coe.Adj a b ↔ H.Adj a.1 b.1 := by
  change ((⊤ : H.Subgraph).deleteVerts U).Adj a.1 b.1 ↔ H.Adj a.1 b.1
  rw [Subgraph.deleteVerts_adj]
  exact ⟨fun ⟨_, _, _, _, hadj⟩ ↦ hadj,
    fun hadj ↦ ⟨Set.mem_univ _, a.2.2, Set.mem_univ _, b.2.2, hadj⟩⟩

private theorem finite_dart {V : Type*} [Finite V] (G : SimpleGraph V) : Finite G.Dart :=
  Finite.of_injective Dart.toProd Dart.toProd_injective

end Helpers

end SimpleGraph

@[expose] public section

namespace SimpleGraph

section BlowupDefs

variable {V : Type*}

/-- Vertex type of the symmetric twin-copy blow-up graph $G^*$ associated to `G` and lower capacity
`g : V → ℕ`: two copies (`Fin 2`) of the disjoint union of `G.Dart` and internal fibers
`Fin (G.degree v - g v)`. -/
abbrev LovaszBlowupVert (G : SimpleGraph V) [G.LocallyFinite] (g : V → ℕ) :=
  Fin 2 × (G.Dart ⊕ Σ v : V, Fin (G.degree v - g v))

/-- The symmetric twin-copy blow-up graph $G^*$ associated to `G` and `(g, f)`: within each copy
`c : Fin 2`, opposite darts are adjacent and each dart `(v, w)` is joined to all internal fiber
vertices at `v`; across copies, each slack vertex (`G.degree v - f v ≤ i`) is joined to its twin. -/
def lovaszBlowupGraph (G : SimpleGraph V) [G.LocallyFinite] (g f : V → ℕ) :
    SimpleGraph (LovaszBlowupVert G g) where
  Adj x y := match x.2, y.2 with
    | .inl d₁, .inl d₂ => x.1 = y.1 ∧ d₂ = d₁.symm
    | .inl d, .inr p => x.1 = y.1 ∧ d.fst = p.1
    | .inr p, .inl d => x.1 = y.1 ∧ d.fst = p.1
    | .inr p₁, .inr p₂ => x.1 ≠ y.1 ∧ p₁ = p₂ ∧ G.degree p₁.1 - f p₁.1 ≤ p₁.2.1
  symm.symm := by
    rintro ⟨c₁, d₁ | p₁⟩ ⟨c₂, d₂ | p₂⟩ h
    · exact ⟨h.1.symm, by rw [h.2, Dart.symm_symm]⟩
    · exact ⟨h.1.symm, h.2⟩
    · exact ⟨h.1.symm, h.2⟩
    · obtain ⟨hc, rfl, hle⟩ := h; exact ⟨hc.symm, rfl, hle⟩
  loopless.irrefl := by
    rintro ⟨c, d | p⟩ h
    · exact d.symm_ne h.2.symm
    · exact h.1 rfl

theorem lovaszBlowupGraph_def (G : SimpleGraph V) [G.LocallyFinite] (g f : V → ℕ) :
    (G.lovaszBlowupGraph g f).Adj = fun x y ↦ match x.2, y.2 with
      | .inl d₁, .inl d₂ => x.1 = y.1 ∧ d₂ = d₁.symm
      | .inl d, .inr p => x.1 = y.1 ∧ d.fst = p.1
      | .inr p, .inl d => x.1 = y.1 ∧ d.fst = p.1
      | .inr p₁, .inr p₂ => x.1 ≠ y.1 ∧ p₁ = p₂ ∧ G.degree p₁.1 - f p₁.1 ≤ p₁.2.1 := rfl

@[simp, grind =]
theorem lovaszBlowupGraph_adj_inl_inl (G : SimpleGraph V) [G.LocallyFinite] (g f : V → ℕ)
    (c₁ c₂ : Fin 2) (d₁ d₂ : G.Dart) :
    (G.lovaszBlowupGraph g f).Adj (c₁, .inl d₁) (c₂, .inl d₂) ↔ c₁ = c₂ ∧ d₂ = d₁.symm := Iff.rfl

@[simp, grind =]
theorem lovaszBlowupGraph_adj_inl_inr (G : SimpleGraph V) [G.LocallyFinite] (g f : V → ℕ)
    (c₁ c₂ : Fin 2) (d : G.Dart) (p : Σ v : V, Fin (G.degree v - g v)) :
    (G.lovaszBlowupGraph g f).Adj (c₁, .inl d) (c₂, .inr p) ↔ c₁ = c₂ ∧ d.fst = p.1 := Iff.rfl

@[simp, grind =]
theorem lovaszBlowupGraph_adj_inr_inl (G : SimpleGraph V) [G.LocallyFinite] (g f : V → ℕ)
    (c₁ c₂ : Fin 2) (p : Σ v : V, Fin (G.degree v - g v)) (d : G.Dart) :
    (G.lovaszBlowupGraph g f).Adj (c₁, .inr p) (c₂, .inl d) ↔ c₁ = c₂ ∧ d.fst = p.1 := Iff.rfl

@[simp, grind =]
theorem lovaszBlowupGraph_adj_inr_inr (G : SimpleGraph V) [G.LocallyFinite] (g f : V → ℕ)
    (c₁ c₂ : Fin 2) (p₁ p₂ : Σ v : V, Fin (G.degree v - g v)) :
    (G.lovaszBlowupGraph g f).Adj (c₁, .inr p₁) (c₂, .inr p₂) ↔
      c₁ ≠ c₂ ∧ p₁ = p₂ ∧ G.degree p₁.1 - f p₁.1 ≤ p₁.2.1 := Iff.rfl

end BlowupDefs

end SimpleGraph

end

namespace SimpleGraph

section GallaiEdmondsBarrierHelpers

private def deleteVertsInclHom {W : Type*} (H : SimpleGraph W) (U : Set W) (x : W) :
    ((⊤ : H.Subgraph).deleteVerts U).coe →g ((⊤ : H.Subgraph).deleteVerts (U \ {x})).coe where
  toFun y := ⟨y.1, ⟨Set.mem_univ _, fun hy ↦ y.2.2 hy.1⟩⟩
  map_rel' h :=
    (deleteVerts_top_coe_adj (U := U \ {x})).mpr ((deleteVerts_top_coe_adj (U := U)).mp h)

private theorem deleteVertsInclHom_injective {W : Type*} (H : SimpleGraph W) (U : Set W) (x : W) :
    Function.Injective (deleteVertsInclHom H U x) := fun _ _ hab ↦
  Subtype.ext (congrArg (fun z : ((⊤ : H.Subgraph).deleteVerts (U \ {x})).verts ↦ z.1) hab)

private theorem supp_map_deleteVertsInclHom {W : Type*} {H : SimpleGraph W} {U : Set W} {x : W}
    {C : ((⊤ : H.Subgraph).deleteVerts U).coe.ConnectedComponent}
    (hCN : ¬ ∃ y : ((⊤ : H.Subgraph).deleteVerts U).verts, y ∈ C.supp ∧ H.Adj x y.1) :
    (C.map (deleteVertsInclHom H U x)).supp = deleteVertsInclHom H U x '' C.supp := by
  let ι := deleteVertsInclHom H U x
  have hwalk : ∀ {a z : ((⊤ : H.Subgraph).deleteVerts (U \ {x})).verts},
      ((⊤ : H.Subgraph).deleteVerts (U \ {x})).coe.Walk a z →
      (∃ y, y ∈ C.supp ∧ a = ι y) → ∃ y', y' ∈ C.supp ∧ z = ι y' := by
    intro a z p; induction p with
    | nil => exact id
    | @cons a b z hab p ih =>
      rintro ⟨y, hyC, rfl⟩
      have hb_ne : b.1 ≠ x := fun hbx ↦ hCN ⟨y, hyC, by
        have h : H.Adj y.1 b.1 := (deleteVerts_top_coe_adj (U := U \ {x})).mp hab
        rw [hbx] at h; exact h.symm⟩
      let y₁ : ((⊤ : H.Subgraph).deleteVerts U).verts :=
        ⟨b.1, ⟨Set.mem_univ _, fun hbU ↦ b.2.2 ⟨hbU, hb_ne⟩⟩⟩
      have hy₁C : y₁ ∈ C.supp := by
        rw [ConnectedComponent.mem_supp_iff] at hyC ⊢
        exact (ConnectedComponent.sound ((deleteVerts_top_coe_adj (U := U)).mpr
          ((deleteVerts_top_coe_adj (U := U \ {x})).mp hab)).reachable).symm.trans hyC
      exact ih ⟨y₁, hy₁C, Subtype.ext rfl⟩
  ext z; constructor
  · intro hz; obtain ⟨y, hyC⟩ := C.nonempty_supp
    have hmap : C.map ι = ((⊤ : H.Subgraph).deleteVerts (U \ {x})).coe.connectedComponentMk
        (ι y) := by
      rw [← (ConnectedComponent.mem_supp_iff C y).mp hyC]; rfl
    have hreach : ((⊤ : H.Subgraph).deleteVerts (U \ {x})).coe.Reachable (ι y) z := by
      rw [← ConnectedComponent.eq, ← hmap, (ConnectedComponent.mem_supp_iff _ z).mp hz]
    obtain ⟨p⟩ := hreach
    obtain ⟨y', hy'C, hy'z⟩ := hwalk p ⟨y, hyC, rfl⟩
    exact ⟨y', hy'C, hy'z.symm⟩
  · rintro ⟨y, hyC, rfl⟩
    rw [ConnectedComponent.mem_supp_iff, ← (ConnectedComponent.mem_supp_iff _ _).mp hyC]; rfl

private theorem isTutteViolator_sdiff_singleton_of_ncard_neighborComponents_le_two
    {W : Type*} [Finite W] {H : SimpleGraph W} {U : Set W} {x : W}
    (hU : H.IsTutteViolator U) (hx : x ∈ U)
    (hN : ({C : ((⊤ : H.Subgraph).deleteVerts U).coe.ConnectedComponent |
      ∃ y : ((⊤ : H.Subgraph).deleteVerts U).verts, y ∈ C.supp ∧ H.Adj x y.1}).ncard ≤ 2) :
    H.IsTutteViolator (U \ {x}) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let HU := ((⊤ : H.Subgraph).deleteVerts U).coe
  let HU' := ((⊤ : H.Subgraph).deleteVerts (U \ {x})).coe
  let N : Set HU.ConnectedComponent :=
    {C | ∃ y : ((⊤ : H.Subgraph).deleteVerts U).verts, y ∈ C.supp ∧ H.Adj x y.1}
  let ι := deleteVertsInclHom H U x; have hι_inj := deleteVertsInclHom_injective H U x
  let x' : ((⊤ : H.Subgraph).deleteVerts (U \ {x})).verts :=
    ⟨x, ⟨Set.mem_univ _, fun h ↦ h.2 rfl⟩⟩
  let Kx : HU'.ConnectedComponent := HU'.connectedComponentMk x'
  let φ : HU.ConnectedComponent → HU'.ConnectedComponent := ConnectedComponent.map ι
  have hφ_in : ∀ C ∈ N, φ C = Kx := fun C ⟨y, hyC, hxy⟩ ↦ by
    rw [← (ConnectedComponent.mem_supp_iff _ _).mp hyC]
    exact ConnectedComponent.sound ((deleteVerts_top_coe_adj (U := U \ {x})).mpr hxy.symm).reachable
  have hφ_ne_Kx : ∀ {C : HU.ConnectedComponent}, C ∉ N → φ C ≠ Kx := fun {C} hCN hEq ↦ by
    have hxmem : x' ∈ (φ C).supp := by rw [hEq, ConnectedComponent.mem_supp_iff]
    rw [supp_map_deleteVertsInclHom hCN] at hxmem; obtain ⟨y, -, hyx⟩ := hxmem
    exact y.2.2 (congrArg Subtype.val hyx ▸ hx)
  have hφ_injOn : Set.InjOn φ Nᶜ := fun C₁ hC₁ C₂ hC₂ hEq ↦ by
    obtain ⟨y, hy₁⟩ := C₁.nonempty_supp
    have hmem : ι y ∈ (φ C₂).supp := by
      rw [← hEq, supp_map_deleteVertsInclHom hC₁]; exact ⟨y, hy₁, rfl⟩
    rw [supp_map_deleteVertsInclHom hC₂] at hmem; obtain ⟨y', hy₂, hyy'⟩ := hmem
    rw [hι_inj hyy'] at hy₂; exact ConnectedComponent.eq_of_common_vertex hy₁ hy₂
  have hKx_supp : Kx.supp = insert x' (⋃ C ∈ N, ι '' C.supp) := by
    ext z; constructor
    · intro hz; by_cases hzx : z = x'
      · exact Or.inl hzx
      · refine Or.inr ?_
        let y : ((⊤ : H.Subgraph).deleteVerts U).verts :=
          ⟨z.1, ⟨Set.mem_univ _, fun hzU ↦ z.2.2 ⟨hzU, fun h ↦ hzx (Subtype.ext h)⟩⟩⟩
        let C : HU.ConnectedComponent := HU.connectedComponentMk y
        have hφC : φ C = Kx := by rw [← (ConnectedComponent.mem_supp_iff _ _).mp hz]; rfl
        exact Set.mem_biUnion (by_contra fun hnot ↦ hφ_ne_Kx hnot hφC)
          ⟨y, (ConnectedComponent.mem_supp_iff C y).mpr rfl, Subtype.ext rfl⟩
    · rintro (rfl | hz)
      · exact (ConnectedComponent.mem_supp_iff Kx x').mpr rfl
      · obtain ⟨C, hCN, y, hyC, rfl⟩ := Set.mem_iUnion₂.mp hz
        rw [ConnectedComponent.mem_supp_iff, ← hφ_in C hCN,
          ← (ConnectedComponent.mem_supp_iff _ _).mp hyC]; rfl
  let O_out := HU.oddComponents \ N; let O_in := HU.oddComponents ∩ N
  have hHU_split : HU.oddComponents.ncard = O_out.ncard + O_in.ncard := by
    rw [← Set.ncard_union_eq Set.disjoint_sdiff_inter (Set.toFinite _) (Set.toFinite _),
      Set.sdiff_union_inter]
  have hO_out_le : O_out.ncard ≤ (HU'.oddComponents \ {Kx}).ncard := by
    let g : O_out → (HU'.oddComponents \ {Kx} : Set HU'.ConnectedComponent) :=
      fun ⟨C, hCodd, hCN⟩ ↦ ⟨φ C, ⟨by
        change Odd (φ C).supp.ncard
        rw [supp_map_deleteVertsInclHom hCN, Set.ncard_image_of_injective _ hι_inj]; exact hCodd,
        hφ_ne_Kx hCN⟩⟩
    have hg_inj : Function.Injective g := by
      rintro ⟨C₁, _, h₁⟩ ⟨C₂, _, h₂⟩ hEq
      exact Subtype.ext (hφ_injOn h₁ h₂ (congrArg Subtype.val hEq))
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective g hg_inj
  have hO_in_le : O_in.ncard ≤ 2 :=
    (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans hN
  have hodd_bound : HU.oddComponents.ncard ≤ HU'.oddComponents.ncard + 1 := by
    by_cases h2 : O_in.ncard ≤ 1
    · have := Set.ncard_le_ncard (Set.sdiff_subset (t := {Kx})) (Set.toFinite HU'.oddComponents)
      omega
    · have hO_in_eq2 : O_in.ncard = 2 := by omega
      have hKx_card : Kx.supp.ncard = 1 + ∑ C ∈ N.toFinset, C.supp.ncard := by
        rw [Set.ncard_eq_toFinset_card' Kx.supp]
        have hfin_eq : Kx.supp.toFinset =
            insert x' (N.toFinset.biUnion fun C ↦ (ι '' C.supp).toFinset) := by
          ext z; simp [hKx_supp]
        rw [hfin_eq, Finset.card_insert_of_notMem]
        · rw [Finset.card_biUnion]
          · rw [add_comm]; congr 1; refine Finset.sum_congr rfl fun C _ ↦ ?_
            rw [← Set.ncard_eq_toFinset_card', Set.ncard_image_of_injective _ hι_inj]
          · intro C₁ _ C₂ _ hne; refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
            rw [Set.mem_toFinset] at hz₁ hz₂
            obtain ⟨y₁, hy₁, rfl⟩ := hz₁; obtain ⟨y₂, hy₂, hy⟩ := hz₂
            rw [hι_inj hy] at hy₂; exact ConnectedComponent.eq_of_common_vertex hy₁ hy₂
        · simp only [Finset.mem_biUnion, Set.mem_toFinset, Set.mem_image, not_exists, not_and]
          exact fun _ _ y _ hyx ↦ y.2.2 (congrArg Subtype.val hyx ▸ hx)
      have hKx_odd : Kx ∈ HU'.oddComponents := by
        change Odd Kx.supp.ncard; rw [hKx_card]
        have heven_sum : Even (∑ C ∈ N.toFinset, C.supp.ncard) := by
          have hpart := Finset.sum_filter_add_sum_filter_not N.toFinset
            (fun C ↦ Odd C.supp.ncard) (fun C ↦ C.supp.ncard)
          have hfilt : N.toFinset.filter (fun C ↦ Odd C.supp.ncard) = O_in.toFinset := by
            ext C; rw [Finset.mem_filter, Set.mem_toFinset, Set.mem_toFinset]; exact and_comm
          have hcard2 : O_in.toFinset.card = 2 := by
            rw [← Set.ncard_eq_toFinset_card', hO_in_eq2]
          obtain ⟨C₁, C₂, hne, hC12⟩ := Finset.card_eq_two.mp hcard2
          have hC1_in : C₁ ∈ O_in.toFinset := hC12 ▸ Finset.mem_insert_self C₁ {C₂}
          have hC2_in : C₂ ∈ O_in.toFinset :=
            hC12 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self C₂)
          have hev1 : Even (∑ C ∈ O_in.toFinset, C.supp.ncard) := by
            rw [hC12, Finset.sum_pair hne]
            exact ((Set.mem_toFinset.mp hC1_in).1).add_odd (Set.mem_toFinset.mp hC2_in).1
          have hev2 : Even (∑ C ∈ N.toFinset.filter (fun C ↦ ¬ Odd C.supp.ncard), C.supp.ncard) :=
            Finset.even_sum _ fun C hC ↦ Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hC).2
          rw [← hpart, hfilt]; exact hev1.add hev2
        obtain ⟨r, hr⟩ := heven_sum; exact ⟨r, by omega⟩
      have := Set.ncard_sdiff_singleton_add_one hKx_odd (Set.toFinite _); omega
  have hU_card : (U \ {x}).ncard + 1 = U.ncard :=
    Set.ncard_sdiff_singleton_add_one hx (Set.toFinite U)
  change (U \ {x}).ncard < HU'.oddComponents.ncard; change U.ncard < HU.oddComponents.ncard at hU
  omega

private theorem isTutteViolator_gallaiEdmondsA_of_lt {W : Type*} [Fintype W] {H : SimpleGraph W}
    (heven : Even (Finset.univ : Finset W).card)
    (hlt : H.maxMatchedOn Finset.univ < (Finset.univ : Finset W).card) :
    H.IsTutteViolator (H.gallaiEdmondsA Finset.univ : Set W) := by
  classical
  let U₀ : Finset W := Finset.univ; let D := H.gallaiEdmondsD U₀; let A := H.gallaiEdmondsA U₀
  obtain ⟨hodd, hform⟩ := H.gallai_edmonds_structure U₀
  change U₀.card + A.card = H.maxMatchedOn U₀ + (H.gallaiEdmondsComps U₀).card at hform
  obtain ⟨hCbasic, hCclosed, _, _⟩ := H.gallaiEdmondsComps_props U₀
  have hlt_comps : A.card < (H.gallaiEdmondsComps U₀).card := by
    obtain ⟨r₁, hr₁⟩ := heven; obtain ⟨r₂, hr₂⟩ := H.even_maxMatchedOn U₀
    change (U₀ : Finset W).card = r₁ + r₁ at hr₁
    change H.maxMatchedOn U₀ = r₂ + r₂ at hr₂; change H.maxMatchedOn U₀ < U₀.card at hlt; omega
  let HA := ((⊤ : H.Subgraph).deleteVerts (A : Set W)).coe
  have hnotA_of_D : ∀ x ∈ D, x ∉ (A : Set W) := fun x hxD hxA ↦
    Finset.disjoint_left.mp (H.disjoint_gallaiEdmondsD_gallaiEdmondsA U₀) hxD hxA
  have hex_comp : ∀ K ∈ H.gallaiEdmondsComps U₀,
      ∃ C ∈ HA.oddComponents, deletedCompVerts C = (K : Set W) := by
    intro K hK; obtain ⟨⟨x₀, hx₀K⟩, hKD, hKconn⟩ := hCbasic K hK
    let v₀ : ((⊤ : H.Subgraph).deleteVerts (A : Set W)).verts :=
      ⟨x₀, ⟨Set.mem_univ _, hnotA_of_D x₀ (hKD hx₀K)⟩⟩
    let C : HA.ConnectedComponent := HA.connectedComponentMk v₀
    have hverts : deletedCompVerts C = (K : Set W) := by
      ext x; rw [mem_deletedCompVerts_iff, Finset.mem_coe]; constructor
      · rintro ⟨hxV, hxC⟩
        have hreach : HA.Reachable v₀ ⟨x, hxV⟩ :=
          ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff C _).mp hxC).symm
        obtain ⟨p⟩ := hreach
        have hwalk : ∀ {a b}, HA.Walk a b → a.1 ∈ K → b.1 ∈ K := by
          intro a b w; induction w with
          | nil => exact id
          | @cons a b _ hab _ ih =>
            intro haK; have hadj := deleteVerts_top_coe_adj.mp hab
            exact ih (hCclosed K hK a.1 haK b.1 (by_contra fun hbNotD ↦
              b.2.2 (mem_gallaiEdmondsA.mpr ⟨Finset.mem_univ _, hbNotD, a.1, hKD haK, hadj⟩)) hadj)
        exact hwalk p hx₀K
      · intro hxK
        have hxV : x ∈ ((⊤ : H.Subgraph).deleteVerts (A : Set W)).verts :=
          ⟨Set.mem_univ _, hnotA_of_D x (hKD hxK)⟩
        refine ⟨hxV, (ConnectedComponent.mem_supp_iff C ⟨x, hxV⟩).mpr ?_⟩
        obtain ⟨p⟩ := hKconn.preconnected ⟨x, hxK⟩ ⟨x₀, hx₀K⟩
        have hlift : ∀ {a b : (K : Set W)}, (H.induce (K : Set W)).Walk a b →
            HA.Reachable ⟨a.1, ⟨Set.mem_univ _, hnotA_of_D a.1 (hKD a.2)⟩⟩
              ⟨b.1, ⟨Set.mem_univ _, hnotA_of_D b.1 (hKD b.2)⟩⟩ := by
          intro a b w; induction w with
          | nil => exact Reachable.refl _
          | @cons a b _ hab _ ih => exact (deleteVerts_top_coe_adj.mpr hab).reachable.trans ih
        exact ConnectedComponent.sound (hlift p)
    have hC_odd : C ∈ HA.oddComponents := by
      change Odd C.supp.ncard
      have hcard : C.supp.ncard = K.card := by
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective, ← deletedCompVerts_def,
          hverts, Set.ncard_coe_finset]
      exact hcard ▸ hodd K hK
    exact ⟨C, hC_odd, hverts⟩
  let φ : {K // K ∈ H.gallaiEdmondsComps U₀} → HA.oddComponents :=
    fun ⟨K, hK⟩ ↦ ⟨(hex_comp K hK).choose, (hex_comp K hK).choose_spec.1⟩
  have hφ_inj : Function.Injective φ := fun ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩ hEq ↦ Subtype.ext (Finset.coe_inj.mp
    (by
      have h1 := (hex_comp K₁ hK₁).choose_spec.2
      have h2 := (hex_comp K₂ hK₂).choose_spec.2
      rw [← h1, ← h2]
      exact congrArg (fun x : HA.oddComponents ↦ deletedCompVerts x.1) hEq))
  have hcomps_le : (H.gallaiEdmondsComps U₀).card ≤ HA.oddComponents.ncard := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective φ hφ_inj
  rw [IsTutteViolator, Set.ncard_coe_finset]; exact lt_of_lt_of_le hlt_comps hcomps_le

private theorem mem_gallaiEdmondsD_aut_iff {W : Type*} [Fintype W] {H : SimpleGraph W}
    {τ : W → W} (hinv : Function.Involutive τ)
    (hadj : ∀ {x y : W}, H.Adj (τ x) (τ y) ↔ H.Adj x y) (x : W) :
    τ x ∈ H.gallaiEdmondsD Finset.univ ↔ x ∈ H.gallaiEdmondsD Finset.univ := by
  have hdir : ∀ z : W, z ∈ H.gallaiEdmondsD Finset.univ → τ z ∈ H.gallaiEdmondsD Finset.univ := by
    intro z hz; obtain ⟨-, m, hm, hmax, hmz⟩ := mem_gallaiEdmondsD.mp hz
    let m' : W → Option W := fun w ↦ (m (τ w)).map τ
    have hm' : H.IsMatchOn Finset.univ m' := by
      refine ⟨fun u v huv ↦ ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩, fun u v huv ↦ ?_⟩
      · obtain ⟨w, hmw, rfl⟩ := Option.map_eq_some_iff.mp huv
        simpa [hinv u] using hadj.mpr (hm.1 (τ u) w hmw).2.2
      · obtain ⟨w, hmw, rfl⟩ := Option.map_eq_some_iff.mp huv
        simp [m', hinv w, hm.2 (τ u) w hmw, hinv u]
    have hcard : matchedOn Finset.univ m' = matchedOn Finset.univ m := by
      rw [matchedOn_def, matchedOn_def]
      have hmap : (Finset.univ.filter fun w ↦ (m w).isSome).map ⟨τ, hinv.injective⟩ =
          Finset.univ.filter fun w ↦ (m' w).isSome := by
        ext w; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Option.isSome_map, m']
        exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ by simpa [hinv u] using hu, fun hw ↦ ⟨τ w, hw, hinv w⟩⟩
      rw [← hmap, Finset.card_map]
    exact mem_gallaiEdmondsD.mpr
      ⟨Finset.mem_univ _, m', hm', hcard.trans hmax, by simp [m', hinv z, hmz]⟩
  exact ⟨fun h ↦ hinv x ▸ hdir (τ x) h, hdir x⟩

private theorem mem_gallaiEdmondsA_aut_iff {W : Type*} [Fintype W] {H : SimpleGraph W}
    {τ : W → W} (hinv : Function.Involutive τ)
    (hadj : ∀ {x y : W}, H.Adj (τ x) (τ y) ↔ H.Adj x y) (x : W) :
    τ x ∈ H.gallaiEdmondsA Finset.univ ↔ x ∈ H.gallaiEdmondsA Finset.univ := by
  simp only [mem_gallaiEdmondsA, Finset.mem_univ, true_and, mem_gallaiEdmondsD_aut_iff hinv hadj]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨u, hu, h⟩ ↦ ⟨τ u, (mem_gallaiEdmondsD_aut_iff hinv hadj u).mpr hu,
        by simpa [hinv x] using hadj.mpr h⟩,
      fun ⟨u, hu, h⟩ ↦ ⟨τ u, (mem_gallaiEdmondsD_aut_iff hinv hadj u).mpr hu, hadj.mpr h⟩⟩

private theorem not_adj_aut_of_mem_gallaiEdmondsD {W : Type*} [Fintype W] {H : SimpleGraph W}
    {τ : W → W} (hinv : Function.Involutive τ) (hne : ∀ w, τ w ≠ w)
    (hadj : ∀ {x y : W}, H.Adj (τ x) (τ y) ↔ H.Adj x y)
    {x : W} (hxD : x ∈ H.gallaiEdmondsD Finset.univ) : ¬ H.Adj x (τ x) := by
  classical
  intro hxτ
  obtain ⟨hCbasic, hCclosed, _, hCun⟩ := H.gallaiEdmondsComps_props Finset.univ
  obtain ⟨K, hK, hxK⟩ := Finset.mem_biUnion.mp (hCun.symm ▸ hxD :
    x ∈ (H.gallaiEdmondsComps Finset.univ).biUnion id)
  obtain ⟨_, hKD, hKconn⟩ := hCbasic K hK
  have hτxK : τ x ∈ K :=
    hCclosed K hK x hxK (τ x) ((mem_gallaiEdmondsD_aut_iff hinv hadj x).mpr hxD) hxτ
  have hτ_mem : ∀ w ∈ (K : Set W), τ w ∈ (K : Set W) := fun w hwK ↦ by
    obtain ⟨p⟩ := hKconn.preconnected ⟨x, hxK⟩ ⟨w, hwK⟩
    have hwalk : ∀ {a b : (K : Set W)}, (H.induce (K : Set W)).Walk a b →
        τ a.1 ∈ K → τ b.1 ∈ K := by
      intro a b q; induction q with
      | nil => exact id
      | @cons a b _ hab _ ih =>
        intro hτa
        exact ih (hCclosed K hK (τ a.1) hτa (τ b.1)
          ((mem_gallaiEdmondsD_aut_iff hinv hadj b.1).mpr (hKD b.2)) (hadj.mpr hab))
    exact hwalk p hτxK
  obtain ⟨r, hr⟩ := even_ncard_of_involutive (Set.toFinite (K : Set W)) τ hτ_mem
    (fun w _ ↦ hinv w) (fun w _ ↦ hne w)
  rw [Set.ncard_coe_finset] at hr
  obtain ⟨m, hm⟩ := (H.gallai_edmonds_structure Finset.univ).1 K hK; omega

private theorem rematch_not_mem_gallaiEdmondsA {W : Type*} [Fintype W] {H : SimpleGraph W}
    {z₀ z₁ : W} (hz₀ : z₀ ∈ H.gallaiEdmondsD Finset.univ)
    (hz₁ : z₁ ∈ H.gallaiEdmondsA Finset.univ)
    (hadj_D : ∀ u ∈ H.gallaiEdmondsD Finset.univ, H.Adj z₁ u → H.Adj u z₀) : False := by
  classical
  obtain ⟨-, m, hm, hmax, hmz₀⟩ := mem_gallaiEdmondsD.mp hz₀
  obtain ⟨u, huD, hmz₁⟩ := (H.gallai_edmonds_tightness hm hmax).1 z₁ hz₁
  have hz₁u : H.Adj z₁ u := (hm.1 z₁ u hmz₁).2.2; have huz₀ : H.Adj u z₀ := hadj_D u huD hz₁u
  have hmuz₁ : m u = some z₁ := hm.2 z₁ u hmz₁
  have hz₁NotD : z₁ ∉ H.gallaiEdmondsD Finset.univ := (mem_gallaiEdmondsA.mp hz₁).2.1
  have hz₁z₀ : z₁ ≠ z₀ := fun h ↦ hz₁NotD (h ▸ hz₀)
  have huz₁ : u ≠ z₁ := hz₁u.ne.symm; have huz₀_ne : u ≠ z₀ := huz₀.ne
  let m' : W → Option W := fun x ↦
    if x = z₁ then none else if x = u then some z₀ else if x = z₀ then some u else m x
  have hm_other : ∀ x y, x ≠ z₁ → x ≠ u → x ≠ z₀ → m x = some y →
      y ≠ z₁ ∧ y ≠ u ∧ y ≠ z₀ := fun x y hx1 hxu hx0 hxy ↦
    ⟨fun hy ↦ hxu (Option.some.inj (hmz₁.symm.trans (hm.2 x z₁ (hy ▸ hxy)))).symm,
     fun hy ↦ hx1 (Option.some.inj (hmuz₁.symm.trans (hm.2 x u (hy ▸ hxy)))).symm,
     fun hy ↦ by have := hm.2 x z₀ (hy ▸ hxy); rw [hmz₀] at this; cases this⟩
  have hm' : H.IsMatchOn Finset.univ m' := by
    refine ⟨fun x y hxy ↦ ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩, fun x y hxy ↦ ?_⟩
    · dsimp only [m'] at hxy; split_ifs at hxy with h1 h2 h3
      · cases hxy; exact h2 ▸ huz₀
      · cases hxy; exact h3 ▸ huz₀.symm
      · exact (hm.1 x y hxy).2.2
    · dsimp only [m'] at hxy ⊢; split_ifs at hxy with h1 h2 h3
      · cases hxy; subst h2; simp [hz₁z₀.symm, huz₀_ne.symm]
      · cases hxy; subst h3; simp [huz₁]
      · obtain ⟨hy1, hyu, hy0⟩ := hm_other x y h1 h2 h3 hxy; simp [hy1, hyu, hy0, hm.2 x y hxy]
  have hcard : matchedOn Finset.univ m' = matchedOn Finset.univ m := by
    let sw := Equiv.swap z₀ z₁
    have hmap : (Finset.univ.filter fun x ↦ (m x).isSome).map sw.toEmbedding =
        Finset.univ.filter fun x ↦ (m' x).isSome := by
      ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply, ← Equiv.eq_symm_apply, Equiv.symm_swap, exists_eq_right, sw]
      by_cases hx0 : x = z₀
      · subst hx0
        have hswap : Equiv.swap x z₁ x = z₁ := Equiv.swap_apply_left x z₁
        have hm1 : (m z₁).isSome = true := by rw [hmz₁]; rfl
        have hm'1 : (m' x).isSome = true := by
          change (if x = z₁ then none else if x = u then some x
            else if x = x then some u else m x).isSome = true
          simp [hz₁z₀.symm, huz₀_ne.symm]
        rw [hswap, hm1, hm'1]
      · by_cases hx1 : x = z₁
        · subst hx1; simp [Equiv.swap_apply_right, hmz₀, m']
        · by_cases hxu : x = u
          · subst hxu
            have hswap : Equiv.swap z₀ z₁ x = x := Equiv.swap_apply_of_ne_of_ne hx0 hx1
            have hm1 : (m x).isSome = true := by rw [hmuz₁]; rfl
            have hm'1 : (m' x).isSome = true := by
              change (if x = z₁ then none else if x = x then some z₀
                else if x = z₀ then some x else m x).isSome = true
              simp [huz₁]
            rw [hswap, hm1, hm'1]
          · simp [Equiv.swap_apply_of_ne_of_ne hx0 hx1, m', hx1, hxu, hx0]
    rw [matchedOn_def, matchedOn_def, ← hmap, Finset.card_map]
  exact hz₁NotD (mem_gallaiEdmondsD.mpr
    ⟨Finset.mem_univ _, m', hm', hcard.trans hmax, by simp [m']⟩)

end GallaiEdmondsBarrierHelpers

section BlowupHelpers

variable {V : Type*}

private def lovaszSwap {G : SimpleGraph V} [G.LocallyFinite] {g : V → ℕ}
    (x : LovaszBlowupVert G g) : LovaszBlowupVert G g := (1 - x.1, x.2)

private theorem lovaszSwap_involutive {G : SimpleGraph V} [G.LocallyFinite] {g : V → ℕ} :
    Function.Involutive (lovaszSwap (G := G) (g := g)) := by
  rintro ⟨c, z⟩; fin_cases c <;> simp [lovaszSwap]

private theorem lovaszSwap_ne {G : SimpleGraph V} [G.LocallyFinite] {g : V → ℕ}
    (x : LovaszBlowupVert G g) : lovaszSwap x ≠ x := by
  rcases x with ⟨c, z⟩; fin_cases c <;> simp [lovaszSwap]

private theorem lovaszBlowupGraph_adj_lovaszSwap {G : SimpleGraph V} [G.LocallyFinite]
    {g f : V → ℕ} {x y : LovaszBlowupVert G g} :
    (G.lovaszBlowupGraph g f).Adj (lovaszSwap x) (lovaszSwap y) ↔
      (G.lovaszBlowupGraph g f).Adj x y := by
  rcases x with ⟨c₁, d₁ | p₁⟩ <;> rcases y with ⟨c₂, d₂ | p₂⟩ <;>
    fin_cases c₁ <;> fin_cases c₂ <;> simp [lovaszSwap]

private theorem ncard_dart_fst_mem_snd_mem (G : SimpleGraph V) (A B : Set V) :
    {d : G.Dart | d.fst ∈ A ∧ d.snd ∈ B}.ncard = G.orderedEdgeCount' A B := by
  rw [orderedEdgeCount_def', ← Set.ncard_image_of_injective _ Dart.toProd_injective]
  congr 1; ext ⟨u, v⟩; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨d, ⟨ha, hb⟩, hp⟩ ↦ by
      have hp1 : d.fst = u := congrArg Prod.fst hp; have hp2 : d.snd = v := congrArg Prod.snd hp
      exact ⟨hp1 ▸ ha, hp2 ▸ hb, hp1 ▸ hp2 ▸ d.adj⟩,
    fun ⟨hu, hv, hadj⟩ ↦ ⟨⟨(u, v), hadj⟩, ⟨hu, hv⟩, rfl⟩⟩

private theorem ncard_sigma_fin_lt {h : V → ℕ} (k : V → ℕ) (hle : ∀ v, k v ≤ h v) (A : Finset V) :
    {p : Σ v : V, Fin (h v) | p.1 ∈ (A : Set V) ∧ p.2.1 < k p.1}.ncard = ∑ v ∈ A, k v := by
  let e : (Σ v : V, Fin (k v)) → Σ v : V, Fin (h v) := fun ⟨v, i⟩ ↦ ⟨v, Fin.castLE (hle v) i⟩
  have he : Function.Injective e := fun ⟨v₁, _⟩ ⟨v₂, _⟩ hEq ↦ by
    obtain rfl : v₁ = v₂ := congrArg Sigma.fst hEq
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (congrArg (fun p : Σ v, Fin (h v) ↦ p.2.1) hEq)))
  have himg : e '' ((A.sigma fun v ↦ (Finset.univ : Finset (Fin (k v))) :
      Finset (Σ v : V, Fin (k v))) : Set (Σ v : V, Fin (k v))) =
      {p : Σ v : V, Fin (h v) | p.1 ∈ (A : Set V) ∧ p.2.1 < k p.1} := by
    ext ⟨v, i⟩; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ,
      and_true, Set.mem_ofPred_eq, e]
    refine ⟨?_, fun ⟨hv, hi⟩ ↦ ⟨⟨v, ⟨i.1, hi⟩⟩, hv, rfl⟩⟩
    rintro ⟨⟨v', j⟩, hv', hEq⟩; obtain rfl : v' = v := congrArg Sigma.fst hEq
    exact ⟨hv', (congrArg (fun p : Σ w, Fin (h w) ↦ p.2.1) hEq) ▸ j.isLt⟩
  rw [← himg, Set.ncard_image_of_injective _ he, Set.ncard_coe_finset, Finset.card_sigma]; simp

private theorem ncard_univ_fin2_prod {α : Type*} [Finite α] (s : Set α) :
    ((Set.univ : Set (Fin 2)) ×ˢ s).ncard = 2 * s.ncard := by
  have hunion : (Set.univ : Set (Fin 2)) ×ˢ s =
      (Prod.mk (0 : Fin 2) '' s) ∪ (Prod.mk (1 : Fin 2) '' s) := by
    ext ⟨c, x⟩; fin_cases c <;> simp
  have hdisj : Disjoint (Prod.mk (0 : Fin 2) '' s) (Prod.mk (1 : Fin 2) '' s) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (Prod.mk_right_injective 0),
    Set.ncard_image_of_injective _ (Prod.mk_right_injective 1), two_mul]

end BlowupHelpers

end SimpleGraph

public section

namespace SimpleGraph

section BlowupSufficiency

variable {V : Type*}

/-- A perfect matching (maximum matching of cardinality `Fintype.card (LovaszBlowupVert G g)`) in
the twin-copy blow-up `G.lovaszBlowupGraph g f` projects to a `(g, f)`-factor of `G`. -/
theorem hasGFFactor_of_maxMatchedOn_lovaszBlowupGraph_eq [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {g f : V → ℕ} (hgf : ∀ v, g v ≤ f v) (hfd : ∀ v, f v ≤ G.degree v)
    [Fintype (LovaszBlowupVert G g)]
    (hperf : (G.lovaszBlowupGraph g f).maxMatchedOn Finset.univ =
      (Finset.univ : Finset (LovaszBlowupVert G g)).card) : G.HasGFFactor g f := by
  have : Finite G.Dart := finite_dart G
  let W := LovaszBlowupVert G g; let H := G.lovaszBlowupGraph g f
  obtain ⟨m, hm, hmax⟩ := H.exists_isMatchOn_maxMatchedOn Finset.univ
  have hcard_unm := matchedOn_add_unmatchedOn (Finset.univ : Finset W) m
  have hunm_zero : unmatchedOn Finset.univ m = 0 := by
    change matchedOn Finset.univ m = H.maxMatchedOn Finset.univ at hmax
    change matchedOn Finset.univ m + unmatchedOn Finset.univ m = Finset.univ.card at hcard_unm
    change H.maxMatchedOn Finset.univ = (Finset.univ : Finset W).card at hperf
    omega
  have hall_some : ∀ x : W, ∃ y, m x = some y := fun x ↦ by
    by_contra hnone; push Not at hnone
    have hpos : 0 < unmatchedOn Finset.univ m := Finset.card_pos.mpr
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, Option.eq_none_iff_forall_not_mem.mpr hnone⟩⟩
    omega
  let F : SimpleGraph V :=
    { Adj := fun u w ↦ ∃ d : G.Dart, d.fst = u ∧ d.snd = w ∧ m (0, .inl d) = some (0, .inl d.symm)
      symm.symm := fun _ _ ⟨d, h1, h2, hmd⟩ ↦ ⟨d.symm, h2, h1, by
        have := hm.2 _ _ hmd; rwa [Dart.symm_symm]⟩
      loopless.irrefl := fun _ ⟨d, h1, h2, _⟩ ↦ d.fst_ne_snd (h1.trans h2.symm) }
  refine ⟨F, isGFFactor_iff.mpr ⟨fun _ _ ⟨d, h1, h2, _⟩ ↦ h1 ▸ h2 ▸ d.adj, fun v ↦ ?_⟩⟩
  let Dv : Set G.Dart := {d | d.fst = v}
  let Dv_in : Set G.Dart := {d | d.fst = v ∧ m (0, .inl d) = some (0, .inl d.symm)}
  let Dv_out : Set G.Dart := {d | d.fst = v ∧ m (0, .inl d) ≠ some (0, .inl d.symm)}
  have hDv_card : Dv.ncard = G.degree v := by
    have h1 : Dv = {d : G.Dart | d.fst ∈ ({v} : Set V) ∧ d.snd ∈ Set.univ} := by ext d; simp [Dv]
    rw [h1, ncard_dart_fst_mem_snd_mem, orderedEdgeCount_singleton_left, Set.inter_univ,
      G.ncard_neighborSet]
  have hDv_in_card : Dv_in.ncard = (F.neighborSet v).ncard := by
    let e : Dv_in → F.neighborSet v := fun ⟨d, hd⟩ ↦ ⟨d.snd, ⟨d, hd.1, rfl, hd.2⟩⟩
    have he_bij : Function.Bijective e :=
      ⟨fun ⟨_, hd₁⟩ ⟨_, hd₂⟩ h ↦ Subtype.ext (Dart.ext _ _
          (Prod.ext (hd₁.1.trans hd₂.1.symm) (congrArg Subtype.val h))),
       fun ⟨w, ⟨d, h1, h2, h3⟩⟩ ↦ ⟨⟨d, ⟨h1, h3⟩⟩, Subtype.ext h2⟩⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.ofBijective e he_bij)
  have hDv_split : Dv_in.ncard + Dv_out.ncard = G.degree v := by
    have hun : Dv_in ∪ Dv_out = Dv := by
      ext d; simp only [Set.mem_union, Set.mem_ofPred_eq, Dv_in, Dv_out, Dv]; tauto
    have hdisj : Disjoint Dv_in Dv_out :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hun, hDv_card]
  have hDv_out_le : Dv_out.ncard ≤ G.degree v - g v := by
    let emb : G.Dart → Option W := fun d ↦ some (0, .inl d)
    have hemb_inj : Function.Injective emb := fun _ _ h ↦
      Sum.inl.inj (Prod.mk.inj (Option.some.inj h)).2
    have hsub : emb '' Dv_out ⊆
        (fun i : Fin (G.degree v - g v) ↦ m (0, .inr ⟨v, i⟩)) '' Set.univ := by
      rintro _ ⟨d, ⟨hdv, hdne⟩, rfl⟩
      obtain ⟨⟨c, d₂ | ⟨v', i⟩⟩, hdy⟩ := hall_some (0, .inl d)
      · obtain ⟨rfl, rfl⟩ := (lovaszBlowupGraph_adj_inl_inl G g f 0 c d d₂).mp (hm.1 _ _ hdy).2.2
        exact (hdne hdy).elim
      · obtain ⟨rfl, rfl⟩ := (lovaszBlowupGraph_adj_inl_inr G g f 0 c d ⟨v', i⟩).mp
          (hm.1 _ _ hdy).2.2
        subst hdv; exact ⟨i, Set.mem_univ i, hm.2 _ _ hdy⟩
    calc Dv_out.ncard = (emb '' Dv_out).ncard := (Set.ncard_image_of_injective _ hemb_inj).symm
      _ ≤ ((fun i : Fin (G.degree v - g v) ↦ m (0, .inr ⟨v, i⟩)) '' Set.univ).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (Set.univ : Set (Fin (G.degree v - g v))).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = G.degree v - g v := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hDv_out_ge : G.degree v - f v ≤ Dv_out.ncard := by
    let Mand : Set (Fin (G.degree v - g v)) := {i | i.1 < G.degree v - f v}
    have hMand_card : Mand.ncard = G.degree v - f v := by
      have hle_ab : G.degree v - f v ≤ G.degree v - g v := by have := hgf v; omega
      have himg : Fin.castLE hle_ab '' (Set.univ : Set (Fin (G.degree v - f v))) = Mand := by
        ext i; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq, Mand]
        exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.isLt, fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩⟩
      rw [← himg, Set.ncard_image_of_injective _ (Fin.castLE_injective hle_ab),
        Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    let emb : Fin (G.degree v - g v) → Option W := fun i ↦ some (0, .inr ⟨v, i⟩)
    have hemb_inj : Function.Injective emb := fun _ _ h ↦
      eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Prod.mk.inj (Option.some.inj h)).2)).2
    have hsub : emb '' Mand ⊆ (fun d : G.Dart ↦ m (0, .inl d)) '' Dv_out := by
      rintro _ ⟨i, hi, rfl⟩; obtain ⟨⟨c, d | p₂⟩, hiy⟩ := hall_some (0, .inr ⟨v, i⟩)
      · obtain ⟨rfl, hfst⟩ := (lovaszBlowupGraph_adj_inr_inl G g f 0 c ⟨v, i⟩ d).mp
          (hm.1 _ _ hiy).2.2
        exact ⟨d, ⟨hfst, fun hsymm ↦ by rw [hm.2 _ _ hiy] at hsymm; cases hsymm⟩, hm.2 _ _ hiy⟩
      · obtain ⟨-, -, hle⟩ := (lovaszBlowupGraph_adj_inr_inr G g f 0 c ⟨v, i⟩ p₂).mp
          (hm.1 _ _ hiy).2.2
        dsimp only at hle; change i.1 < G.degree v - f v at hi; omega
    calc G.degree v - f v = (emb '' Mand).ncard := by
          rw [Set.ncard_image_of_injective _ hemb_inj, hMand_card]
      _ ≤ ((fun d : G.Dart ↦ m (0, .inl d)) '' Dv_out).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ Dv_out.ncard := Set.ncard_image_le (Set.toFinite _)
  have := hgf v; have := hfd v
  change g v ≤ (F.neighborSet v).ncard ∧ (F.neighborSet v).ncard ≤ f v; omega

/-- The `(S, T)`-barrier blow-up vertex set inside `LovaszBlowupVert G g`: all dart vertices over
`S` together with all internal fiber vertices over `T` across both copies `Fin 2`. -/
@[expose]
def lovaszBlowupSet (G : SimpleGraph V) [G.LocallyFinite] (g : V → ℕ) (S T : Set V) :
    Set (LovaszBlowupVert G g) :=
  {w | match w.2 with | .inl d => d.fst ∈ S | .inr p => p.1 ∈ T}

/-- Cardinality formula for `SimpleGraph.lovaszBlowupSet`:
`2 * (∑ x ∈ S, G.degree x) + 2 * ∑ y ∈ T, (G.degree y - g y)`. -/
theorem ncard_lovaszBlowupSet [Finite V] (G : SimpleGraph V) [G.LocallyFinite] (g : V → ℕ)
    (S T : Finset V) :
    (lovaszBlowupSet G g (S : Set V) (T : Set V)).ncard =
      2 * (∑ x ∈ S, G.degree x) + 2 * ∑ y ∈ T, (G.degree y - g y) := by
  have : Finite G.Dart := finite_dart G
  let Base := G.Dart ⊕ Σ v : V, Fin (G.degree v - g v)
  let BS : Set Base := Sum.inl '' {d : G.Dart | d.fst ∈ (S : Set V) ∧ d.snd ∈ Set.univ}
  let BT : Set Base := Sum.inr '' {p : Σ v : V, Fin (G.degree v - g v) |
    p.1 ∈ (T : Set V) ∧ p.2.1 < G.degree p.1 - g p.1}
  have hprod : lovaszBlowupSet G g (S : Set V) (T : Set V) =
      (Set.univ : Set (Fin 2)) ×ˢ (BS ∪ BT) := by
    ext ⟨c, d | ⟨v, i⟩⟩
    · simp only [lovaszBlowupSet, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, Set.mem_union,
        Set.mem_image, true_and, BS, BT]
      constructor
      · intro hd; exact Or.inl ⟨d, ⟨hd, Set.mem_univ d.snd⟩, rfl⟩
      · rintro (⟨d', ⟨hd, _⟩, heq⟩ | ⟨_, _, heq⟩)
        · exact (Sum.inl.inj heq) ▸ hd
        · cases heq
    · simp only [lovaszBlowupSet, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, Set.mem_union,
        Set.mem_image, true_and, BS, BT]
      refine ⟨fun hv ↦ Or.inr ⟨⟨v, i⟩, ⟨hv, i.isLt⟩, rfl⟩, fun h ↦ ?_⟩
      rcases h with ⟨_, _, h⟩ | ⟨p, ⟨hv, _⟩, h⟩
      · cases h
      · have hp1 : p.1 = v := congrArg Sigma.fst (Sum.inr.inj h); exact hp1 ▸ hv
  have hdisj : Disjoint BS BT := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
  rw [hprod, ncard_univ_fin2_prod, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective, ncard_dart_fst_mem_snd_mem,
    orderedEdgeCount_univ_right, Set.ncard_image_of_injective _ Sum.inr_injective,
    ncard_sigma_fin_lt (fun v ↦ G.degree v - g v) (fun _ ↦ le_rfl), Nat.mul_add]

/-- Gallai–Edmonds barrier reduction on the twin-copy blow-up: if `G.lovaszBlowupGraph g f` has
no perfect matching, there exist disjoint `S, T : Finset V` such that
`lovaszBlowupSet G g S T` is a Tutte violator and every vertex outside `S ∪ T` has
`0 < G.degree v - g v` and `0 < G.degree v`. -/
theorem exists_disjoint_isTutteViolator_lovaszBlowupSet [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {g f : V → ℕ} [Fintype (LovaszBlowupVert G g)]
    (hlt : (G.lovaszBlowupGraph g f).maxMatchedOn Finset.univ <
      (Finset.univ : Finset (LovaszBlowupVert G g)).card) :
    ∃ S T : Finset V, Disjoint S T ∧
      (∀ v, v ∉ S → v ∉ T → 0 < G.degree v - g v ∧ 0 < G.degree v) ∧
      (G.lovaszBlowupGraph g f).IsTutteViolator
        (lovaszBlowupSet G g (S : Set V) (T : Set V)) := by
  let W := LovaszBlowupVert G g; let H := G.lovaszBlowupGraph g f
  let D := H.gallaiEdmondsD Finset.univ; let A := H.gallaiEdmondsA Finset.univ
  have heven : Even (Finset.univ : Finset W).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_univ]
    exact even_ncard_of_involutive (Set.toFinite _) lovaszSwap (fun _ _ ↦ Set.mem_univ _)
      (fun x _ ↦ lovaszSwap_involutive x) (fun x _ ↦ lovaszSwap_ne x)
  have hA_viol : H.IsTutteViolator (A : Set W) := isTutteViolator_gallaiEdmondsA_of_lt heven hlt
  have hA_swap : ∀ x : W, lovaszSwap x ∈ A ↔ x ∈ A :=
    mem_gallaiEdmondsA_aut_iff lovaszSwap_involutive lovaszBlowupGraph_adj_lovaszSwap
  have hno_slack_D : ∀ (c : Fin 2) (p : Σ v : V, Fin (G.degree v - g v)),
      G.degree p.1 - f p.1 ≤ p.2.1 → ((c, .inr p) : W) ∉ D := fun c p hle hpD ↦
    not_adj_aut_of_mem_gallaiEdmondsD lovaszSwap_involutive lovaszSwap_ne
      lovaszBlowupGraph_adj_lovaszSwap hpD
      ((lovaszBlowupGraph_adj_inr_inr G g f c (1 - c) p p).mpr
        ⟨by fin_cases c <;> decide, rfl, hle⟩)
  have hd_of_adj_D : ∀ {v : V} {i : Fin (G.degree v - g v)} {u : W},
      u ∈ D → H.Adj (0, .inr ⟨v, i⟩) u → ∃ d : G.Dart, u = (0, .inl d) ∧ d.fst = v := by
    rintro v i ⟨c, d | p₂⟩ huD hadj
    · obtain ⟨rfl, hfst⟩ := (lovaszBlowupGraph_adj_inr_inl G g f 0 c ⟨v, i⟩ d).mp hadj
      exact ⟨d, rfl, hfst⟩
    · obtain ⟨-, rfl, hle⟩ := (lovaszBlowupGraph_adj_inr_inr G g f 0 c ⟨v, i⟩ p₂).mp hadj
      exact (hno_slack_D c ⟨v, i⟩ hle huD).elim
  let S : Finset V := (Set.toFinite
    {v : V | 0 < G.degree v ∧ ∀ d : G.Dart, d.fst = v → ((0, .inl d) : W) ∈ A}).toFinset
  let T : Finset V := (Set.toFinite
    {v : V | v ∉ S ∧ ∀ i : Fin (G.degree v - g v), ((0, .inr ⟨v, i⟩) : W) ∈ A}).toFinset
  have hST : Disjoint S T :=
    Finset.disjoint_left.mpr fun v hvS hvT ↦ ((Set.Finite.mem_toFinset _).mp hvT).1 hvS
  have hnotST_inr : ∀ {v : V}, v ∉ S → v ∉ T →
      ∃ i₀ : Fin (G.degree v - g v), ((0, .inr ⟨v, i₀⟩) : W) ∉ A := fun {v} hvS hvT ↦ by
    simpa [T, hvS] using hvT
  have hnotST_pos : ∀ v : V, v ∉ S → v ∉ T → 0 < G.degree v - g v ∧ 0 < G.degree v :=
    fun v hvS hvT ↦ let ⟨i₀, _⟩ := hnotST_inr hvS hvT
      ⟨Nat.zero_lt_of_lt i₀.isLt, by have := Nat.zero_lt_of_lt i₀.isLt; omega⟩
  have hnotST_dart : ∀ {v : V}, v ∉ S → v ∉ T →
      ∃ d₀ : G.Dart, d₀.fst = v ∧ ((0, .inl d₀) : W) ∉ A := fun {v} hvS hvT ↦ by
    have hdeg := (hnotST_pos v hvS hvT).2
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hdeg, true_and, not_forall] at hvS
    obtain ⟨d₀, hd₀⟩ := hvS
    refine ⟨d₀, ?_, ?_⟩ <;> contrapose! hd₀
    · exact fun h ↦ by contradiction
    · exact fun _ ↦ hd₀
  let U_ST := lovaszBlowupSet G g (S : Set V) (T : Set V)
  have hU_sub_A : U_ST ⊆ (A : Set W) := by
    rintro ⟨c, d | ⟨y, i⟩⟩ hw
    · have h0 : ((0, .inl d) : W) ∈ A := ((Set.Finite.mem_toFinset _).mp hw).2 d rfl
      fin_cases c <;> [exact h0; exact (hA_swap (0, .inl d)).mpr h0]
    · have h0 : ((0, .inr ⟨y, i⟩) : W) ∈ A := ((Set.Finite.mem_toFinset _).mp hw).2 i
      fin_cases c <;> [exact h0; exact (hA_swap (0, .inr ⟨y, i⟩)).mpr h0]
  have hdiff_dart : ∀ w ∈ (A : Set W) \ U_ST,
      ∃ (c : Fin 2) (d : G.Dart), w = (c, .inl d) ∧ d.fst ∉ S := by
    rintro ⟨c, d | ⟨v, i⟩⟩ ⟨hwA, hwU⟩
    · exact ⟨c, d, rfl, hwU⟩
    · exfalso; have hvNotT : v ∉ T := hwU
      have hiA : ((0, .inr ⟨v, i⟩) : W) ∈ A := by
        fin_cases c <;> [exact hwA; exact (hA_swap (0, .inr ⟨v, i⟩)).mp hwA]
      obtain ⟨-, -, u₁, hu₁D, hu₁adj⟩ := mem_gallaiEdmondsA.mp hiA
      obtain ⟨d₁, rfl, hd₁v⟩ := hd_of_adj_D hu₁D hu₁adj.symm
      by_cases hvS : v ∈ S
      · exact Finset.disjoint_left.mp (H.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ) hu₁D
          (((Set.Finite.mem_toFinset _).mp hvS).2 d₁ hd₁v)
      · obtain ⟨i₀, hi₀NotA⟩ := hnotST_inr hvS hvNotT
        let z₀ : W := (0, .inr ⟨v, i₀⟩)
        have hz₀D : z₀ ∈ D := by_contra fun hz₀NotD ↦ hi₀NotA (mem_gallaiEdmondsA.mpr
          ⟨Finset.mem_univ _, hz₀NotD, _, hu₁D,
            (lovaszBlowupGraph_adj_inl_inr G g f 0 0 d₁ ⟨v, i₀⟩).mpr ⟨rfl, hd₁v⟩⟩)
        exact rematch_not_mem_gallaiEdmondsA hz₀D hiA fun u huD hadj ↦ by
          obtain ⟨d₂, rfl, hd₂v⟩ := hd_of_adj_D huD hadj
          exact (lovaszBlowupGraph_adj_inl_inr G g f 0 0 d₂ ⟨v, i₀⟩).mpr ⟨rfl, hd₂v⟩
  have hreduce : ∀ n : ℕ, ∀ W' : Set W, (W' \ U_ST).ncard = n →
      U_ST ⊆ W' → W' ⊆ (A : Set W) → H.IsTutteViolator W' → H.IsTutteViolator U_ST := by
    intro n; refine Nat.strongRecOn n fun n ih W' hcard hUW' hW'A hW'viol ↦ ?_
    rcases (W' \ U_ST).eq_empty_or_nonempty with hemp | ⟨x, hxW', hxU⟩
    · exact (Set.Subset.antisymm (Set.sdiff_eq_empty.mp hemp) hUW') ▸ hW'viol
    · obtain ⟨c, d, rfl, hdNotS⟩ := hdiff_dart x ⟨hW'A hxW', hxU⟩
      have hstep : H.IsTutteViolator (W' \ {(c, .inl d)}) := by
        refine isTutteViolator_sdiff_singleton_of_ncard_neighborComponents_le_two hW'viol hxW'
          (ncard_le_two_of_forall_triple (Set.toFinite _) ?_)
        let HW' := ((⊤ : H.Subgraph).deleteVerts W').coe
        by_cases hdT : d.fst ∈ T
        · have honly_symm : ∀ {y : ((⊤ : H.Subgraph).deleteVerts W').verts},
              H.Adj (c, .inl d) y.1 → y.1 = (c, .inl d.symm) := by
            rintro ⟨⟨c₂, d₂ | ⟨v', j⟩⟩, hy⟩ hadj
            · obtain ⟨rfl, rfl⟩ := (lovaszBlowupGraph_adj_inl_inl G g f c c₂ d d₂).mp hadj; rfl
            · obtain ⟨rfl, hfst⟩ := (lovaszBlowupGraph_adj_inl_inr G g f c c₂ d ⟨v', j⟩).mp hadj
              have hvT : v' ∈ (T : Set V) := by
                change d.fst = v' at hfst; exact hfst ▸ Finset.mem_coe.mpr hdT
              exact (hy.2 (hUW' hvT)).elim
          rintro C₁ ⟨y₁, hy₁C, hy₁a⟩ C₂ ⟨y₂, hy₂C, hy₂a⟩ _ -; refine Or.inl ?_
          rw [← (ConnectedComponent.mem_supp_iff C₁ y₁).mp hy₁C,
            ← (ConnectedComponent.mem_supp_iff C₂ y₂).mp hy₂C,
            (Subtype.ext ((honly_symm hy₁a).trans (honly_symm hy₂a).symm) : y₁ = y₂)]
        · obtain ⟨d₀, hd₀v, hd₀NotA⟩ := hnotST_dart hdNotS hdT
          have hd₀cNotA : ((c, .inl d₀) : W) ∉ A := by
            fin_cases c <;> [exact hd₀NotA; exact fun h ↦ hd₀NotA ((hA_swap (0, .inl d₀)).mp h)]
          let y_hub : ((⊤ : H.Subgraph).deleteVerts W').verts :=
            ⟨(c, .inl d₀), ⟨Set.mem_univ _, fun h ↦ hd₀cNotA (hW'A h)⟩⟩
          let C_hub : HW'.ConnectedComponent := HW'.connectedComponentMk y_hub
          have hor : ∀ {C : HW'.ConnectedComponent}
              {y : ((⊤ : H.Subgraph).deleteVerts W').verts},
              y ∈ C.supp → H.Adj (c, .inl d) y.1 → y.1 = (c, .inl d.symm) ∨ C = C_hub := by
            rintro C ⟨⟨c₂, d₂ | ⟨v', j⟩⟩, hy⟩ hyC hadj
            · obtain ⟨rfl, rfl⟩ := (lovaszBlowupGraph_adj_inl_inl G g f c c₂ d d₂).mp hadj
              exact Or.inl rfl
            · obtain ⟨rfl, hfst⟩ := (lovaszBlowupGraph_adj_inl_inr G g f c c₂ d ⟨v', j⟩).mp hadj
              refine Or.inr ?_; rw [← (ConnectedComponent.mem_supp_iff C _).mp hyC]
              exact ConnectedComponent.sound (deleteVerts_top_coe_adj.mpr
                ((lovaszBlowupGraph_adj_inr_inl G g f c c ⟨v', j⟩ d₀).mpr
                  ⟨rfl, hd₀v.trans hfst⟩)).reachable
          have heq_comp : ∀ {C₁ C₂ : HW'.ConnectedComponent}
              {y₁ y₂ : ((⊤ : H.Subgraph).deleteVerts W').verts},
              y₁ ∈ C₁.supp → y₂ ∈ C₂.supp → y₁.1 = y₂.1 → C₁ = C₂ := by
            intro C₁ C₂ y₁ y₂ h₁ h₂ hy
            rw [← (ConnectedComponent.mem_supp_iff C₁ y₁).mp h₁,
              ← (ConnectedComponent.mem_supp_iff C₂ y₂).mp h₂, Subtype.ext hy]
          rintro C₁ ⟨y₁, hy₁C, hy₁a⟩ C₂ ⟨y₂, hy₂C, hy₂a⟩ C₃ ⟨y₃, hy₃C, hy₃a⟩
          rcases hor hy₁C hy₁a with h₁ | rfl
          · rcases hor hy₂C hy₂a with h₂ | rfl
            · exact Or.inl (heq_comp hy₁C hy₂C (h₁.trans h₂.symm))
            · rcases hor hy₃C hy₃a with h₃ | rfl
              · exact Or.inr (Or.inl (heq_comp hy₁C hy₃C (h₁.trans h₃.symm)))
              · exact Or.inr (Or.inr rfl)
          · rcases hor hy₂C hy₂a with h₂ | rfl
            · rcases hor hy₃C hy₃a with h₃ | rfl
              · exact Or.inr (Or.inr (heq_comp hy₂C hy₃C (h₂.trans h₃.symm)))
              · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
      have hdiff_eq : (W' \ {(c, .inl d)}) \ U_ST = (W' \ U_ST) \ {(c, .inl d)} := by
        ext z; simp only [Set.mem_sdiff, Set.mem_singleton_iff]; tauto
      have hlt_n : ((W' \ {(c, .inl d)}) \ U_ST).ncard < n := by
        rw [hdiff_eq]
        have := Set.ncard_sdiff_singleton_add_one (s := W' \ U_ST) ⟨hxW', hxU⟩ (Set.toFinite _)
        omega
      exact ih _ hlt_n _ rfl (fun z hz ↦ ⟨hUW' hz, fun heq ↦ hxU (heq ▸ hz)⟩)
        (Set.sdiff_subset.trans hW'A) hstep
  exact ⟨S, T, hST, hnotST_pos, hreduce _ (A : Set W) rfl hU_sub_A Set.Subset.rfl hA_viol⟩

private theorem even_ncard_supp_of_tau_mem [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {g f : V → ℕ} {U : Set (LovaszBlowupVert G g)} (hU_swap : ∀ w, lovaszSwap w ∈ U ↔ w ∈ U)
    {K : ((⊤ : (G.lovaszBlowupGraph g f).Subgraph).deleteVerts U).coe.ConnectedComponent}
    {u : ((⊤ : (G.lovaszBlowupGraph g f).Subgraph).deleteVerts U).verts}
    (huK : u ∈ K.supp)
    (hτuK : (⟨lovaszSwap u.1, ⟨Set.mem_univ _, fun h ↦ u.2.2 ((hU_swap u.1).mp h)⟩⟩ :
      ((⊤ : (G.lovaszBlowupGraph g f).Subgraph).deleteVerts U).verts) ∈ K.supp) :
    Even K.supp.ncard := by
  let H' := ((⊤ : (G.lovaszBlowupGraph g f).Subgraph).deleteVerts U).coe
  let V' := ((⊤ : (G.lovaszBlowupGraph g f).Subgraph).deleteVerts U).verts
  let τ' : V' → V' := fun ⟨w, hw⟩ ↦
    ⟨lovaszSwap w, ⟨Set.mem_univ _, fun h ↦ hw.2 ((hU_swap w).mp h)⟩⟩
  have hτ'_adj : ∀ {a b : V'}, H'.Adj (τ' a) (τ' b) ↔ H'.Adj a b := fun {a b} ↦
    deleteVerts_top_coe_adj.trans
      (lovaszBlowupGraph_adj_lovaszSwap.trans deleteVerts_top_coe_adj.symm)
  have : Finite G.Dart := finite_dart G
  have : Finite V' := Subtype.finite
  refine even_ncard_of_involutive (Set.toFinite _) τ' ?_
    (fun ⟨w, _⟩ _ ↦ Subtype.ext (lovaszSwap_involutive w))
    (fun ⟨w, _⟩ _ h ↦ lovaszSwap_ne w (congrArg Subtype.val h))
  intro x hxK
  obtain ⟨p⟩ := ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff K x).mp hxK |>.trans
    ((ConnectedComponent.mem_supp_iff K u).mp huK).symm)
  have hwalk : ∀ {a b : V'}, H'.Walk a b → H'.Reachable (τ' a) (τ' b) := by
    intro a b q; induction q with
    | nil => exact Reachable.refl _
    | cons hab _ ih => exact (hτ'_adj.mpr hab).reachable.trans ih
  rw [ConnectedComponent.mem_supp_iff, ← (ConnectedComponent.mem_supp_iff K _).mp hτuK]
  exact ConnectedComponent.sound (hwalk p)

private def lovaszInReg {G : SimpleGraph V} [G.LocallyFinite] {g f : V → ℕ} {S T : Finset V}
    (c : Fin 2)
    (C : ((⊤ : G.Subgraph).deleteVerts ((S : Set V) ∪ (T : Set V))).coe.ConnectedComponent)
    (w : ((⊤ : (G.lovaszBlowupGraph g f).Subgraph).deleteVerts
      (lovaszBlowupSet G g (S : Set V) (T : Set V))).verts) : Prop :=
  w.1.1 = c ∧ match w.1.2 with
    | .inr p => p.1 ∈ deletedCompVerts C
    | .inl d => d.fst ∈ deletedCompVerts C ∨ (d.fst ∈ (T : Set V) ∧ d.snd ∈ deletedCompVerts C)

private noncomputable def lovaszBaseVert {G : SimpleGraph V} [G.LocallyFinite] {g f : V → ℕ}
    {S T : Finset V}
    (hpos : ∀ v, v ∉ S → v ∉ T → 0 < G.degree v - g v ∧ 0 < G.degree v)
    (c : Fin 2)
    (C : ((⊤ : G.Subgraph).deleteVerts ((S : Set V) ∪ (T : Set V))).coe.ConnectedComponent) :
    ((⊤ : (G.lovaszBlowupGraph g f).Subgraph).deleteVerts
      (lovaszBlowupSet G g (S : Set V) (T : Set V))).verts :=
  let v₀ := (deletedCompVerts_nonempty C).some
  have hv₀U := notMem_of_mem_deletedCompVerts (deletedCompVerts_nonempty C).some_mem
  ⟨(c, .inr ⟨v₀, ⟨0, (hpos v₀ (fun h ↦ hv₀U (Or.inl h)) (fun h ↦ hv₀U (Or.inr h))).1⟩⟩),
    ⟨Set.mem_univ _, fun h ↦ hv₀U (Or.inr h)⟩⟩

private theorem reachable_lovaszBaseVert_of_inReg {G : SimpleGraph V} [G.LocallyFinite]
    {g f : V → ℕ} {S T : Finset V}
    (hpos : ∀ v, v ∉ S → v ∉ T → 0 < G.degree v - g v ∧ 0 < G.degree v)
    (c : Fin 2)
    (C : ((⊤ : G.Subgraph).deleteVerts ((S : Set V) ∪ (T : Set V))).coe.ConnectedComponent)
    {w : ((⊤ : (G.lovaszBlowupGraph g f).Subgraph).deleteVerts
      (lovaszBlowupSet G g (S : Set V) (T : Set V))).verts}
    (hw : lovaszInReg c C w) :
    ((⊤ : (G.lovaszBlowupGraph g f).Subgraph).deleteVerts
      (lovaszBlowupSet G g (S : Set V) (T : Set V))).coe.Reachable
      (lovaszBaseVert hpos c C) w := by
  let H' := ((⊤ : (G.lovaszBlowupGraph g f).Subgraph).deleteVerts
    (lovaszBlowupSet G g (S : Set V) (T : Set V))).coe
  let V' := ((⊤ : (G.lovaszBlowupGraph g f).Subgraph).deleteVerts
    (lovaszBlowupSet G g (S : Set V) (T : Set V))).verts
  let GS := ((⊤ : G.Subgraph).deleteVerts ((S : Set V) ∪ (T : Set V))).coe
  have hv_not : ∀ {u : V}, u ∈ deletedCompVerts C → u ∉ S ∧ u ∉ T := fun hu ↦
    let h := notMem_of_mem_deletedCompVerts hu; ⟨fun hs ↦ h (Or.inl hs), fun ht ↦ h (Or.inr ht)⟩
  let mkBase (u : V) (hu : u ∈ deletedCompVerts C) : V' :=
    ⟨(c, .inr ⟨u, ⟨0, (hpos u (hv_not hu).1 (hv_not hu).2).1⟩⟩), ⟨Set.mem_univ _, (hv_not hu).2⟩⟩
  have hreach_mkBase : ∀ (u : V) (hu : u ∈ deletedCompVerts C),
      H'.Reachable (lovaszBaseVert hpos c C) (mkBase u hu) := fun u hu ↦ by
    obtain ⟨hv₀V, hv₀C⟩ := mem_deletedCompVerts_iff.mp (deletedCompVerts_nonempty C).some_mem
    obtain ⟨huV, huC⟩ := mem_deletedCompVerts_iff.mp hu
    obtain ⟨p⟩ := ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff C _).mp hv₀C |>.trans
      ((ConnectedComponent.mem_supp_iff C _).mp huC).symm)
    have hwalk : ∀ {a b : ((⊤ : G.Subgraph).deleteVerts ((S : Set V) ∪ (T : Set V))).verts},
        GS.Walk a b → ∀ (ha : a.1 ∈ deletedCompVerts C) (hb : b.1 ∈ deletedCompVerts C),
        H'.Reachable (mkBase a.1 ha) (mkBase b.1 hb) := by
      intro a b q; induction q with
      | nil => intro _ _; exact Reachable.refl _
      | @cons a x b hax _ ih =>
        intro ha hb
        have hx := mem_deletedCompVerts_of_adj ha (deleteVerts_top_coe_adj.mp hax) x.2.2
        let d : G.Dart := ⟨(a.1, x.1), deleteVerts_top_coe_adj.mp hax⟩
        let wd : V' := ⟨(c, .inl d), ⟨Set.mem_univ _, (hv_not ha).1⟩⟩
        let wd' : V' := ⟨(c, .inl d.symm), ⟨Set.mem_univ _, (hv_not hx).1⟩⟩
        have hw1 : H'.Adj (mkBase a.1 ha) wd := deleteVerts_top_coe_adj.mpr ⟨rfl, rfl⟩
        have hw2 : H'.Adj wd wd' := deleteVerts_top_coe_adj.mpr ⟨rfl, rfl⟩
        have hw3 : H'.Adj wd' (mkBase x.1 hx) := deleteVerts_top_coe_adj.mpr ⟨rfl, rfl⟩
        exact ((hw1.reachable.trans hw2.reachable).trans hw3.reachable).trans (ih hx hb)
    exact hwalk p (deletedCompVerts_nonempty C).some_mem hu
  rcases w with ⟨⟨c', d | ⟨u, i⟩⟩, hwV⟩
  · obtain ⟨rfl, hwR⟩ := hw
    rcases hwR with hdfst | ⟨hdT, hdsnd⟩
    · exact (hreach_mkBase d.fst hdfst).trans
        (deleteVerts_top_coe_adj.mpr ((lovaszBlowupGraph_adj_inr_inl G g f c' c'
          ⟨d.fst, ⟨0, (hpos d.fst (hv_not hdfst).1 (hv_not hdfst).2).1⟩⟩ d).mpr
            ⟨rfl, rfl⟩)).reachable
    · let wd' : V' := ⟨(c', .inl d.symm), ⟨Set.mem_univ _, (hv_not hdsnd).1⟩⟩
      have h1 : H'.Adj (mkBase d.snd hdsnd) wd' := deleteVerts_top_coe_adj.mpr ⟨rfl, rfl⟩
      have h2 : H'.Adj wd' ⟨(c', .inl d), hwV⟩ :=
        deleteVerts_top_coe_adj.mpr ((lovaszBlowupGraph_adj_inl_inl G g f c' c' d.symm d).mpr
          ⟨rfl, (Dart.symm_symm d).symm⟩)
      exact (hreach_mkBase d.snd hdsnd).trans (h1.reachable.trans h2.reachable)
  · obtain ⟨rfl, hwR⟩ := hw
    have hdeg_pos : 0 < (G.neighborSet u).ncard :=
      (G.ncard_neighborSet u).trans_gt (hpos u (hv_not hwR).1 (hv_not hwR).2).2
    obtain ⟨u', hu'⟩ := Set.nonempty_of_ncard_ne_zero hdeg_pos.ne'
    let d : G.Dart := ⟨(u, u'), hu'⟩
    let wd : V' := ⟨(c', .inl d), ⟨Set.mem_univ _, (hv_not hwR).1⟩⟩
    have h1 : H'.Adj (mkBase u hwR) wd := deleteVerts_top_coe_adj.mpr ⟨rfl, rfl⟩
    have h2 : H'.Adj wd ⟨(c', .inr ⟨u, i⟩), hwV⟩ := deleteVerts_top_coe_adj.mpr ⟨rfl, rfl⟩
    exact (hreach_mkBase u hwR).trans (h1.reachable.trans h2.reachable)

private theorem lovaszInReg_closed {G : SimpleGraph V} [G.LocallyFinite] {g f : V → ℕ}
    {S T : Finset V} (c : Fin 2)
    (C : ((⊤ : G.Subgraph).deleteVerts ((S : Set V) ∪ (T : Set V))).coe.ConnectedComponent)
    (heq_gf : ∀ u ∈ deletedCompVerts C, g u = f u)
    {a b : ((⊤ : (G.lovaszBlowupGraph g f).Subgraph).deleteVerts
      (lovaszBlowupSet G g (S : Set V) (T : Set V))).verts}
    (ha : lovaszInReg c C a)
    (hadj : ((⊤ : (G.lovaszBlowupGraph g f).Subgraph).deleteVerts
      (lovaszBlowupSet G g (S : Set V) (T : Set V))).coe.Adj a b) :
    lovaszInReg c C b := by
  rcases a with ⟨⟨ca, da | ⟨va, ia⟩⟩, haV⟩ <;> rcases b with ⟨⟨cb, db | ⟨vb, ib⟩⟩, hbV⟩ <;>
    obtain ⟨rfl, haR⟩ := ha
  · obtain ⟨rfl, rfl⟩ := (lovaszBlowupGraph_adj_inl_inl G g f ca cb da db).mp
      (deleteVerts_top_coe_adj.mp hadj)
    refine ⟨rfl, ?_⟩
    rcases haR with haF | ⟨_, haS⟩
    · have hnotS : da.symm.fst ∉ (S : Set V) := hbV.2
      by_cases hT : da.symm.fst ∈ (T : Set V)
      · exact Or.inr ⟨hT, haF⟩
      · exact Or.inl (mem_deletedCompVerts_of_adj haF da.adj (fun h ↦ h.elim hnotS hT))
    · exact Or.inl haS
  · obtain ⟨rfl, hfst⟩ := (lovaszBlowupGraph_adj_inl_inr G g f ca cb da ⟨vb, ib⟩).mp
      (deleteVerts_top_coe_adj.mp hadj)
    refine ⟨rfl, ?_⟩
    change da.fst = vb at hfst
    rcases haR with haF | ⟨hT, _⟩
    · exact hfst ▸ haF
    · exact (hbV.2 (hfst ▸ hT)).elim
  · obtain ⟨rfl, hfst⟩ := (lovaszBlowupGraph_adj_inr_inl G g f ca cb ⟨va, ia⟩ db).mp
      (deleteVerts_top_coe_adj.mp hadj)
    change db.fst = va at hfst
    exact ⟨rfl, Or.inl (hfst ▸ haR)⟩
  · obtain ⟨-, hpeq, hle⟩ := (lovaszBlowupGraph_adj_inr_inr G g f ca cb ⟨va, ia⟩ ⟨vb, ib⟩).mp
      (deleteVerts_top_coe_adj.mp hadj)
    dsimp only at hle
    have := heq_gf va haR; have := ia.isLt; omega

private theorem mem_lovaszOddComponents_of_odd_inReg [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite]
    {g f : V → ℕ} (hfd : ∀ v, f v ≤ G.degree v) {S T : Finset V} (hST : Disjoint S T)
    (c : Fin 2)
    (C : ((⊤ : G.Subgraph).deleteVerts ((S : Set V) ∪ (T : Set V))).coe.ConnectedComponent)
    (heq_gf : ∀ u ∈ deletedCompVerts C, g u = f u)
    (hodd_set : Odd {w : ((⊤ : (G.lovaszBlowupGraph g f).Subgraph).deleteVerts
      (lovaszBlowupSet G g (S : Set V) (T : Set V))).verts | lovaszInReg c C w}.ncard) :
    C ∈ G.lovaszOddComponents g f S T := by
  have : Finite G.Dart := finite_dart G
  have hTS_not : ∀ {y : V}, y ∈ (T : Set V) → y ∉ (S : Set V) :=
    fun hy ↦ Set.disjoint_right.mp (Finset.disjoint_coe.mpr hST) hy
  let W := LovaszBlowupVert G g
  let V' := ((⊤ : (G.lovaszBlowupGraph g f).Subgraph).deleteVerts
    (lovaszBlowupSet G g (S : Set V) (T : Set V))).verts
  refine ⟨heq_gf, ?_⟩
  let imgSet : Set W := Subtype.val '' {w : V' | lovaszInReg c C w}
  have hcard_img : imgSet.ncard = {w : V' | lovaszInReg c C w}.ncard :=
    Set.ncard_image_of_injective _ Subtype.val_injective
  let A1 : Set W := {w | w.1 = c ∧ ∃ p, w.2 = .inr p ∧ p.1 ∈ deletedCompVerts C}
  let A2 : Set W := {w | w.1 = c ∧ ∃ d : G.Dart, w.2 = .inl d ∧ d.fst ∈ deletedCompVerts C}
  let A3 : Set W :=
    {w | w.1 = c ∧ ∃ d : G.Dart, w.2 = .inl d ∧
      d.fst ∈ (T : Set V) ∧ d.snd ∈ deletedCompVerts C}
  have hun_img : imgSet = A1 ∪ (A2 ∪ A3) := by
    ext ⟨c', d | ⟨v, i⟩⟩
    · simp only [imgSet, Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, A1, A2, A3, lovaszInReg]
      constructor
      · rintro ⟨⟨⟨c₁, d₁ | p₁⟩, _⟩, ⟨hc₁, h⟩, hEq⟩
        · obtain ⟨hc', h2⟩ := Prod.mk.inj hEq
          have hc : c' = c := hc'.symm.trans hc₁
          have hd : d = d₁ := (Sum.inl.inj h2).symm
          exact h.elim (fun h1 ↦ Or.inr (Or.inl ⟨hc, d, rfl, hd ▸ h1⟩))
            (fun h2 ↦ Or.inr (Or.inr ⟨hc, d, rfl, hd ▸ h2⟩))
        · cases (Prod.mk.inj hEq).2
      · rintro (⟨_, p, h, _⟩ | ⟨rfl, d', h, h1⟩ | ⟨rfl, d', h, h1, h2⟩)
        · cases h
        · have hd : d' = d := (Sum.inl.inj h).symm
          exact ⟨⟨(c', .inl d), ⟨Set.mem_univ _,
            fun hs ↦ notMem_of_mem_deletedCompVerts h1 (Or.inl (hd ▸ hs))⟩⟩,
            ⟨rfl, Or.inl (hd ▸ h1)⟩, rfl⟩
        · have hd : d' = d := (Sum.inl.inj h).symm
          exact ⟨⟨(c', .inl d), ⟨Set.mem_univ _, hTS_not (hd ▸ h1)⟩⟩,
            ⟨rfl, Or.inr ⟨hd ▸ h1, hd ▸ h2⟩⟩, rfl⟩
    · simp only [imgSet, Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, A1, A2, A3, lovaszInReg]
      constructor
      · rintro ⟨⟨⟨c₁, d₁ | p₁⟩, _⟩, ⟨hc₁, h⟩, hEq⟩
        · cases (Prod.mk.inj hEq).2
        · obtain ⟨hc', h2⟩ := Prod.mk.inj hEq
          exact Or.inl ⟨hc'.symm.trans hc₁, ⟨v, i⟩, rfl, (Sum.inr.inj h2) ▸ h⟩
      · rintro (⟨rfl, p', h, h1⟩ | ⟨_, d, h, _⟩ | ⟨_, d, h, _⟩)
        · have hp : p' = ⟨v, i⟩ := (Sum.inr.inj h).symm
          exact ⟨⟨(c', .inr ⟨v, i⟩), ⟨Set.mem_univ _,
            fun ht ↦ notMem_of_mem_deletedCompVerts (hp ▸ h1) (Or.inr ht)⟩⟩,
            ⟨rfl, hp ▸ h1⟩, rfl⟩
        · cases h
        · cases h
  have hd12 : Disjoint A1 (A2 ∪ A3) := Set.disjoint_left.mpr fun _ ⟨_, _, hp, _⟩ h ↦
    h.elim (fun ⟨_, _, hd, _⟩ ↦ by rw [hp] at hd; cases hd)
      (fun ⟨_, _, hd, _⟩ ↦ by rw [hp] at hd; cases hd)
  have hd23 : Disjoint A2 A3 := Set.disjoint_left.mpr fun _ hA2 hA3 ↦ by
    obtain ⟨_, d₁, h₁, h1⟩ := hA2; obtain ⟨_, d₂, h₂, h2, _⟩ := hA3
    exact notMem_of_mem_deletedCompVerts h1 (Or.inr (Sum.inl.inj (h₁.symm.trans h₂) ▸ h2))
  have hA1 : A1.ncard = ∑ u ∈ deletedCompFinset C, (G.degree u - f u) := by
    let f1 : (Σ v : V, Fin (G.degree v - g v)) → W := fun p ↦ (c, .inr p)
    have hf1 : Function.Injective f1 := fun _ _ h ↦ Sum.inr.inj (Prod.mk.inj h).2
    have himg1 : f1 '' {p : Σ v : V, Fin (G.degree v - g v) |
        p.1 ∈ (deletedCompFinset C : Set V) ∧ p.2.1 < G.degree p.1 - g p.1} = A1 := by
      ext ⟨c', z⟩; simp only [Set.mem_image, Set.mem_ofPred_eq, coe_deletedCompFinset, A1, f1]
      exact ⟨fun ⟨p, ⟨hpC, _⟩, hp⟩ ↦ by cases hp; exact ⟨rfl, p, rfl, hpC⟩,
        fun ⟨hc, p, hp, hpC⟩ ↦ ⟨p, ⟨hpC, p.2.isLt⟩, Prod.ext hc.symm hp.symm⟩⟩
    rw [← himg1, Set.ncard_image_of_injective _ hf1,
      ncard_sigma_fin_lt (fun v ↦ G.degree v - g v) (fun _ ↦ le_rfl)]
    exact Finset.sum_congr rfl fun u hu ↦ by rw [heq_gf u (mem_deletedCompFinset_iff.mp hu)]
  have hA2 : A2.ncard = ∑ u ∈ deletedCompFinset C, G.degree u := by
    let f2 : G.Dart → W := fun d ↦ (c, .inl d)
    have hf2 : Function.Injective f2 := fun _ _ h ↦ Sum.inl.inj (Prod.mk.inj h).2
    have himg2 : f2 '' {d : G.Dart | d.fst ∈ (deletedCompFinset C : Set V) ∧ d.snd ∈ Set.univ} =
        A2 := by
      ext ⟨c', z⟩; simp only [Set.mem_image, Set.mem_ofPred_eq, coe_deletedCompFinset,
        Set.mem_univ, and_true, A2, f2]
      exact ⟨fun ⟨d, hd, h⟩ ↦ by cases h; exact ⟨rfl, d, rfl, hd⟩,
        fun ⟨hc, d, hz, hd⟩ ↦ ⟨d, hd, Prod.ext hc.symm hz.symm⟩⟩
    rw [← himg2, Set.ncard_image_of_injective _ hf2, ncard_dart_fst_mem_snd_mem,
      orderedEdgeCount_univ_right]
  have hA3 : A3.ncard = G.orderedEdgeCount' (deletedCompVerts C) T := by
    let f3 : G.Dart → W := fun d ↦ (c, .inl d)
    have hf3 : Function.Injective f3 := fun _ _ h ↦ Sum.inl.inj (Prod.mk.inj h).2
    have himg3 : f3 '' {d : G.Dart | d.fst ∈ (T : Set V) ∧ d.snd ∈ deletedCompVerts C} = A3 := by
      ext ⟨c', z⟩; simp only [Set.mem_image, Set.mem_ofPred_eq, A3, f3]
      exact ⟨fun ⟨d, hd, h⟩ ↦ by cases h; exact ⟨rfl, d, rfl, hd⟩,
        fun ⟨hc, d, hz, hd⟩ ↦ ⟨d, hd, Prod.ext hc.symm hz.symm⟩⟩
    rw [← himg3, Set.ncard_image_of_injective _ hf3, ncard_dart_fst_mem_snd_mem,
      orderedEdgeCount_comm]
  have hsum_card : {w : V' | lovaszInReg c C w}.ncard =
      (∑ u ∈ deletedCompFinset C, (G.degree u - f u)) +
        (∑ u ∈ deletedCompFinset C, G.degree u) + G.orderedEdgeCount' (deletedCompVerts C) T := by
    rw [← hcard_img, hun_img, Set.ncard_union_eq hd12 (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hd23 (Set.toFinite _) (Set.toFinite _), hA1, hA2, hA3, add_assoc]
  have hsum_eq : (∑ u ∈ deletedCompFinset C, (G.degree u - f u)) +
      (∑ u ∈ deletedCompFinset C, f u) = ∑ u ∈ deletedCompFinset C, G.degree u := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by have := hfd u; omega
  have hle_sum : ∑ u ∈ deletedCompFinset C, (G.degree u - f u) ≤
      ∑ u ∈ deletedCompFinset C, G.degree u := Finset.sum_le_sum fun u _ ↦ Nat.sub_le _ _
  rw [hsum_card] at hodd_set; obtain ⟨m, hm⟩ := hodd_set
  have hsub_le : ∑ u ∈ deletedCompFinset C, (G.degree u - f u) ≤ 2 * m + 1 := by omega
  refine ⟨m + (∑ u ∈ deletedCompFinset C, f u) - ∑ u ∈ deletedCompFinset C, G.degree u, ?_⟩
  have hdeg_le : ∑ u ∈ deletedCompFinset C, G.degree u ≤
      m + ∑ u ∈ deletedCompFinset C, f u := by omega
  omega

/-- Odd-component upper bound for `G.lovaszBlowupGraph g f - lovaszBlowupSet G g S T`. -/
theorem oddComponents_lovaszBlowupSet_le [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {g f : V → ℕ} (hgf : ∀ v, g v ≤ f v) (hfd : ∀ v, f v ≤ G.degree v)
    {S T : Finset V} (hST : Disjoint S T)
    (hpos : ∀ v, v ∉ S → v ∉ T → 0 < G.degree v - g v ∧ 0 < G.degree v) :
    (((⊤ : (G.lovaszBlowupGraph g f).Subgraph).deleteVerts
      (lovaszBlowupSet G g (S : Set V) (T : Set V))).coe.oddComponents).ncard ≤
      2 * (∑ x ∈ S, (G.degree x - f x)) + 2 * G.orderedEdgeCount' S T +
        2 * G.lovaszOddComponentsCard g f S T := by
  have : Finite G.Dart := finite_dart G
  let H := G.lovaszBlowupGraph g f
  let U := lovaszBlowupSet G g (S : Set V) (T : Set V)
  let H' := ((⊤ : H.Subgraph).deleteVerts U).coe; let V' := ((⊤ : H.Subgraph).deleteVerts U).verts
  have hU_swap : ∀ w, lovaszSwap w ∈ U ↔ w ∈ U := by rintro ⟨c, d | p⟩ <;> rfl
  have hST_not : ∀ {x : V}, x ∈ (S : Set V) → x ∉ (T : Set V) :=
    fun hx ↦ Set.disjoint_left.mp (Finset.disjoint_coe.mpr hST) hx
  have hTS_not : ∀ {y : V}, y ∈ (T : Set V) → y ∉ (S : Set V) :=
    fun hy ↦ Set.disjoint_right.mp (Finset.disjoint_coe.mpr hST) hy
  let GS := ((⊤ : G.Subgraph).deleteVerts ((S : Set V) ∪ (T : Set V))).coe
  have hbase_reg : ∀ c C, lovaszInReg (f := f) (S := S) (T := T) c C (lovaszBaseVert hpos c C) :=
    fun c C ↦ ⟨rfl, (deletedCompVerts_nonempty C).some_mem⟩
  have hcomp_of_inReg : ∀ {K : H'.ConnectedComponent} {v₀ : V'} (hv₀K : v₀ ∈ K.supp)
      (c : Fin 2) (C : GS.ConnectedComponent) (hv₀R : lovaszInReg c C v₀), K ∈ H'.oddComponents →
      ∃ c' : Fin 2, ∃ C' ∈ G.lovaszOddComponents g f S T,
        K = H'.connectedComponentMk (lovaszBaseVert hpos c' C') := by
    intro K v₀ hv₀K c C hv₀R hKodd
    have hK_eq : K = H'.connectedComponentMk (lovaszBaseVert hpos c C) := by
      rw [← (ConnectedComponent.mem_supp_iff K v₀).mp hv₀K]
      exact (ConnectedComponent.sound (reachable_lovaszBaseVert_of_inReg hpos c C hv₀R)).symm
    have hC_eq : ∀ u ∈ deletedCompVerts C, g u = f u := fun u hu ↦ by_contra fun hne ↦ by
      have huS : u ∉ S := fun hs ↦ notMem_of_mem_deletedCompVerts hu (Or.inl hs)
      have huT : u ∉ T := fun ht ↦ notMem_of_mem_deletedCompVerts hu (Or.inr ht)
      have hlt_ab : G.degree u - f u < G.degree u - g u := by
        have := hpos u huS huT; have := hfd u; have := hgf u; omega
      let i_sl : Fin (G.degree u - g u) := ⟨G.degree u - f u, hlt_ab⟩
      let w₀ : V' := ⟨(0, .inr ⟨u, i_sl⟩), ⟨Set.mem_univ _, huT⟩⟩
      let w₁ : V' := ⟨(1, .inr ⟨u, i_sl⟩), ⟨Set.mem_univ _, huT⟩⟩
      have hadj_twin : H'.Adj w₀ w₁ := deleteVerts_top_coe_adj.mpr
        ((lovaszBlowupGraph_adj_inr_inr G g f 0 1 ⟨u, i_sl⟩ ⟨u, i_sl⟩).mpr
          ⟨by decide, rfl, le_rfl⟩)
      have hK_eq_0 : H'.connectedComponentMk (lovaszBaseVert hpos 0 C) = K := by
        fin_cases c
        · exact hK_eq.symm
        · exact (ConnectedComponent.sound
            ((reachable_lovaszBaseVert_of_inReg hpos 0 C ⟨rfl, hu⟩).trans
              (hadj_twin.reachable.trans
                (reachable_lovaszBaseVert_of_inReg hpos 1 C ⟨rfl, hu⟩).symm))).trans hK_eq.symm
      have hw₀K : w₀ ∈ K.supp := by
        rw [ConnectedComponent.mem_supp_iff, ← hK_eq_0]
        exact (ConnectedComponent.sound (reachable_lovaszBaseVert_of_inReg hpos 0 C ⟨rfl, hu⟩)).symm
      have hw₁K : w₁ ∈ K.supp := by
        rw [ConnectedComponent.mem_supp_iff, ← (ConnectedComponent.mem_supp_iff K w₀).mp hw₀K]
        exact (ConnectedComponent.sound hadj_twin.reachable).symm
      have hev := even_ncard_supp_of_tau_mem hU_swap hw₀K hw₁K
      obtain ⟨m, hm⟩ := hKodd; obtain ⟨r, hr⟩ := hev; omega
    have hK_supp : K.supp = {w : V' | lovaszInReg c C w} := by
      ext w; rw [ConnectedComponent.mem_supp_iff, hK_eq]; constructor
      · intro hmk; obtain ⟨q⟩ := ConnectedComponent.eq.mp hmk.symm
        have hwalk : ∀ {a b : V'}, H'.Walk a b → lovaszInReg c C a → lovaszInReg c C b := by
          intro a b r; induction r with
          | nil => exact id
          | cons hab _ ih => intro ha; exact ih (lovaszInReg_closed c C hC_eq ha hab)
        exact hwalk q (hbase_reg c C)
      · exact fun hw ↦ ConnectedComponent.sound (reachable_lovaszBaseVert_of_inReg hpos c C hw).symm
    exact ⟨c, C, mem_lovaszOddComponents_of_odd_inReg hfd hST c C hC_eq (hK_supp ▸ hKodd), hK_eq⟩
  let P_S : Set H'.ConnectedComponent :=
    {K | ∃ v₀ ∈ K.supp, ∃ (c : Fin 2) (p : Σ v : V, Fin (G.degree v - g v)),
      v₀.1 = (c, .inr p) ∧ p.1 ∈ S}
  let P_ST : Set H'.ConnectedComponent :=
    {K | ∃ v₀ ∈ K.supp, ∃ (c : Fin 2) (d : G.Dart),
      v₀.1 = (c, .inl d) ∧ d.fst ∈ T ∧ d.snd ∈ S}
  let P_C : Set H'.ConnectedComponent :=
    {K | ∃ c : Fin 2, ∃ C ∈ G.lovaszOddComponents g f S T,
      K = H'.connectedComponentMk (lovaszBaseVert hpos c C)}
  have hodd_sub : H'.oddComponents ⊆ P_S ∪ P_ST ∪ P_C := by
    intro K hKodd; obtain ⟨v₀, hv₀K⟩ := K.nonempty_supp
    rcases hv₀ : v₀.1 with ⟨c, d | p⟩
    · have hdS : d.fst ∉ (S : Set V) := by have := v₀.2.2; rw [hv₀] at this; exact this
      by_cases hdT : d.fst ∈ (T : Set V)
      · by_cases hsndS : d.snd ∈ (S : Set V)
        · exact Or.inl (Or.inr ⟨v₀, hv₀K, c, d, hv₀, hdT, hsndS⟩)
        · by_cases hsndT : d.snd ∈ (T : Set V)
          · exfalso
            let w' : V' := ⟨(c, .inl d.symm), ⟨Set.mem_univ _, hTS_not hsndT⟩⟩
            have hadj : H'.Adj v₀ w' := deleteVerts_top_coe_adj.mpr (by
              rw [hv₀]; exact (lovaszBlowupGraph_adj_inl_inl G g f c c d d.symm).mpr ⟨rfl, rfl⟩)
            have honly : ∀ {a b : V'}, (a = v₀ ∨ a = w') → H'.Adj a b → (b = v₀ ∨ b = w') := by
              rintro a b (rfl | rfl) hab
              · obtain ⟨⟨cb, db | pb⟩, hbV⟩ := b
                · have hb := deleteVerts_top_coe_adj.mp hab
                  rw [hv₀, lovaszBlowupGraph_adj_inl_inl] at hb
                  exact Or.inr (Subtype.ext (Prod.ext hb.1.symm (congrArg Sum.inl hb.2)))
                · have hb := deleteVerts_top_coe_adj.mp hab
                  rw [hv₀, lovaszBlowupGraph_adj_inl_inr] at hb
                  have hpT : pb.1 ∈ (T : Set V) := hb.2 ▸ hdT
                  exact (hbV.2 hpT).elim
              · obtain ⟨⟨cb, db | pb⟩, hbV⟩ := b
                · have hb := deleteVerts_top_coe_adj.mp hab
                  rw [lovaszBlowupGraph_adj_inl_inl] at hb
                  exact Or.inl (Subtype.ext (by
                    change (cb, Sum.inl db) = v₀.1
                    rw [hv₀, ← hb.1, hb.2, Dart.symm_symm]))
                · have hb := deleteVerts_top_coe_adj.mp hab
                  rw [lovaszBlowupGraph_adj_inl_inr] at hb
                  have hpT : pb.1 ∈ (T : Set V) := hb.2 ▸ hsndT
                  exact (hbV.2 hpT).elim
            have hK_pair : K.supp = {v₀, w'} := by
              ext x; constructor
              · intro hx; obtain ⟨q⟩ := ConnectedComponent.eq.mp
                  ((ConnectedComponent.mem_supp_iff K v₀).mp hv₀K |>.trans
                    ((ConnectedComponent.mem_supp_iff K x).mp hx).symm)
                have hwalk : ∀ {a b : V'}, H'.Walk a b →
                    (a = v₀ ∨ a = w') → (b = v₀ ∨ b = w') := fun q ↦ by
                  induction q with
                  | nil => exact id
                  | cons hab _ ih => intro ha; exact ih (honly ha hab)
                exact hwalk q (Or.inl rfl)
              · rintro (rfl | rfl)
                · exact hv₀K
                · rw [ConnectedComponent.mem_supp_iff,
                    ← (ConnectedComponent.mem_supp_iff K v₀).mp hv₀K]
                  exact (ConnectedComponent.sound hadj.reachable).symm
            have hne_pair : v₀ ≠ w' := fun heq ↦ d.symm_ne
              (Sum.inl.inj (Prod.mk.inj (hv₀.symm.trans (congrArg Subtype.val heq))).2).symm
            have hcard2 : K.supp.ncard = 2 := by rw [hK_pair, Set.ncard_pair hne_pair]
            obtain ⟨m, hm⟩ := hKodd; omega
          · let C : GS.ConnectedComponent :=
              GS.connectedComponentMk ⟨d.snd, ⟨Set.mem_univ _, fun h ↦ h.elim hsndS hsndT⟩⟩
            have hdC : d.snd ∈ deletedCompVerts C :=
              mem_deletedCompVerts_iff.mpr ⟨_, (ConnectedComponent.mem_supp_iff C _).mpr rfl⟩
            exact Or.inr (hcomp_of_inReg hv₀K c C ⟨hv₀ ▸ rfl, hv₀ ▸ Or.inr ⟨hdT, hdC⟩⟩ hKodd)
      · let C : GS.ConnectedComponent :=
          GS.connectedComponentMk ⟨d.fst, ⟨Set.mem_univ _, fun h ↦ h.elim hdS hdT⟩⟩
        have hdC : d.fst ∈ deletedCompVerts C :=
          mem_deletedCompVerts_iff.mpr ⟨_, (ConnectedComponent.mem_supp_iff C _).mpr rfl⟩
        exact Or.inr (hcomp_of_inReg hv₀K c C ⟨hv₀ ▸ rfl, hv₀ ▸ Or.inl hdC⟩ hKodd)
    · have hpT : p.1 ∉ (T : Set V) := by have := v₀.2.2; rw [hv₀] at this; exact this
      by_cases hpS : p.1 ∈ (S : Set V)
      · exact Or.inl (Or.inl ⟨v₀, hv₀K, c, p, hv₀, hpS⟩)
      · let C : GS.ConnectedComponent :=
          GS.connectedComponentMk ⟨p.1, ⟨Set.mem_univ _, fun h ↦ h.elim hpS hpT⟩⟩
        have hpC : p.1 ∈ deletedCompVerts C :=
          mem_deletedCompVerts_iff.mpr ⟨_, (ConnectedComponent.mem_supp_iff C _).mpr rfl⟩
        exact Or.inr (hcomp_of_inReg hv₀K c C ⟨hv₀ ▸ rfl, hv₀ ▸ hpC⟩ hKodd)
  have hPS_le : (H'.oddComponents ∩ P_S).ncard ≤ 2 * ∑ x ∈ S, (G.degree x - f x) := by
    let MandS : Set (Fin 2 × Σ v : V, Fin (G.degree v - g v)) :=
      {q | q.2.1 ∈ (S : Set V) ∧ q.2.2.1 < G.degree q.2.1 - f q.2.1}
    have hMandS_card : MandS.ncard = 2 * ∑ x ∈ S, (G.degree x - f x) := by
      have hprod : MandS = (Set.univ : Set (Fin 2)) ×ˢ
          {p : Σ v : V, Fin (G.degree v - g v) |
            p.1 ∈ (S : Set V) ∧ p.2.1 < G.degree p.1 - f p.1} := by
        ext ⟨c, p⟩; simp [MandS]
      rw [hprod, ncard_univ_fin2_prod,
        ncard_sigma_fin_lt (fun v ↦ G.degree v - f v) (fun v ↦ by have := hgf v; omega)]
    let φ : MandS → V' := fun ⟨⟨c, p⟩, hpS, _⟩ ↦ ⟨(c, .inr p), ⟨Set.mem_univ _, hST_not hpS⟩⟩
    let ψ : MandS → H'.ConnectedComponent := fun q ↦ H'.connectedComponentMk (φ q)
    have hsub : H'.oddComponents ∩ P_S ⊆ ψ '' Set.univ := by
      rintro K ⟨hKodd, v₀, hv₀K, c, p, hv₀, hpS⟩
      by_cases hsl : G.degree p.1 - f p.1 ≤ p.2.1
      · exfalso
        have hpT : p.1 ∉ (T : Set V) := by have := v₀.2.2; rw [hv₀] at this; exact this
        let w₀ : V' := ⟨(0, .inr p), ⟨Set.mem_univ _, hpT⟩⟩
        let w₁ : V' := ⟨(1, .inr p), ⟨Set.mem_univ _, hpT⟩⟩
        have hadj : H'.Adj w₀ w₁ := deleteVerts_top_coe_adj.mpr
          ((lovaszBlowupGraph_adj_inr_inr G g f 0 1 p p).mpr ⟨by decide, rfl, hsl⟩)
        have hvw : v₀ = w₀ ∨ v₀ = w₁ := by
          fin_cases c <;> [exact Or.inl (Subtype.ext hv₀); exact Or.inr (Subtype.ext hv₀)]
        have hw₀K : w₀ ∈ K.supp := hvw.elim (fun h ↦ h ▸ hv₀K) fun h ↦ by
          rw [ConnectedComponent.mem_supp_iff,
            ← (ConnectedComponent.mem_supp_iff K w₁).mp (h ▸ hv₀K)]
          exact ConnectedComponent.sound hadj.reachable
        have hw₁K : w₁ ∈ K.supp := by
          rw [ConnectedComponent.mem_supp_iff, ← (ConnectedComponent.mem_supp_iff K w₀).mp hw₀K]
          exact (ConnectedComponent.sound hadj.reachable).symm
        have hev := even_ncard_supp_of_tau_mem hU_swap hw₀K hw₁K
        obtain ⟨m, hm⟩ := hKodd; obtain ⟨r, hr⟩ := hev; omega
      · refine ⟨⟨(c, p), hpS, Nat.lt_of_not_le hsl⟩, Set.mem_univ _, ?_⟩
        rw [← (ConnectedComponent.mem_supp_iff K v₀).mp hv₀K]
        exact congrArg H'.connectedComponentMk (Subtype.ext hv₀.symm)
    calc (H'.oddComponents ∩ P_S).ncard ≤ (ψ '' Set.univ).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (Set.univ : Set MandS).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = MandS.ncard := by rw [Set.ncard_univ, Nat.card_coe_set_eq]
      _ = 2 * ∑ x ∈ S, (G.degree x - f x) := hMandS_card
  have hPST_le : P_ST.ncard ≤ 2 * G.orderedEdgeCount' S T := by
    let D_TS : Set (Fin 2 × G.Dart) := {q | q.2.fst ∈ (T : Set V) ∧ q.2.snd ∈ (S : Set V)}
    have hD_TS_card : D_TS.ncard = 2 * G.orderedEdgeCount' S T := by
      have hprod : D_TS = (Set.univ : Set (Fin 2)) ×ˢ
          {d : G.Dart | d.fst ∈ (T : Set V) ∧ d.snd ∈ (S : Set V)} := by
        ext ⟨c, d⟩; simp [D_TS]
      rw [hprod, ncard_univ_fin2_prod, ncard_dart_fst_mem_snd_mem, orderedEdgeCount_comm]
    let ψ : D_TS → H'.ConnectedComponent :=
      fun ⟨⟨c, d⟩, hdT, _⟩ ↦ H'.connectedComponentMk ⟨(c, .inl d), ⟨Set.mem_univ _, hTS_not hdT⟩⟩
    have hsub : P_ST ⊆ ψ '' Set.univ := by
      rintro K ⟨v₀, hv₀K, c, d, hv₀, hdT, hsndS⟩
      refine ⟨⟨(c, d), hdT, hsndS⟩, Set.mem_univ _, ?_⟩
      rw [← (ConnectedComponent.mem_supp_iff K v₀).mp hv₀K]
      exact congrArg H'.connectedComponentMk (Subtype.ext hv₀.symm)
    calc P_ST.ncard ≤ (ψ '' Set.univ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (Set.univ : Set D_TS).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = D_TS.ncard := by rw [Set.ncard_univ, Nat.card_coe_set_eq]
      _ = 2 * G.orderedEdgeCount' S T := hD_TS_card
  have hPC_le : P_C.ncard ≤ 2 * G.lovaszOddComponentsCard g f S T := by
    let Pairs : Set (Fin 2 × GS.ConnectedComponent) :=
      (Set.univ : Set (Fin 2)) ×ˢ G.lovaszOddComponents g f S T
    let ψ : Pairs → H'.ConnectedComponent :=
      fun ⟨⟨c, C⟩, _⟩ ↦ H'.connectedComponentMk (lovaszBaseVert hpos c C)
    have hsub : P_C ⊆ ψ '' Set.univ := fun K ⟨c, C, hC, hEq⟩ ↦
      ⟨⟨(c, C), Set.mem_univ _, hC⟩, Set.mem_univ _, hEq.symm⟩
    calc P_C.ncard ≤ (ψ '' Set.univ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (Set.univ : Set Pairs).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = Pairs.ncard := by rw [Set.ncard_univ, Nat.card_coe_set_eq]
      _ = 2 * G.lovaszOddComponentsCard g f S T :=
          ncard_univ_fin2_prod (G.lovaszOddComponents g f S T)
  have hsplit : H'.oddComponents ⊆ (H'.oddComponents ∩ P_S) ∪ P_ST ∪ P_C := fun K hK ↦
    (hodd_sub hK).elim (fun h ↦ h.elim (fun hPS ↦ Or.inl (Or.inl ⟨hK, hPS⟩))
      (fun hPST ↦ Or.inl (Or.inr hPST))) (fun hPC ↦ Or.inr hPC)
  calc H'.oddComponents.ncard ≤ ((H'.oddComponents ∩ P_S) ∪ P_ST ∪ P_C).ncard :=
        Set.ncard_le_ncard hsplit (Set.toFinite _)
    _ ≤ ((H'.oddComponents ∩ P_S) ∪ P_ST).ncard + P_C.ncard := Set.ncard_union_le _ _
    _ ≤ (H'.oddComponents ∩ P_S).ncard + P_ST.ncard + P_C.ncard :=
        Nat.add_le_add_right (Set.ncard_union_le _ _) _
    _ ≤ 2 * (∑ x ∈ S, (G.degree x - f x)) + 2 * G.orderedEdgeCount' S T +
          2 * G.lovaszOddComponentsCard g f S T := by omega

end BlowupSufficiency

end SimpleGraph
