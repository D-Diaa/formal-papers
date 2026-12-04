/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SurfaceEmbedding.FacialDistance

import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-!
# Strong-Embedding Genus Lower Bounds via Facial Distance

This module proves strong-embedding genus lower bounds from facial distance in a closed surface
embedding `Φ₀` of `G - xy`:

1. **Strong-polyhedral genus bound (`genus_ge_div_three_of_isStrongPolyhedral`)**:
   If `G.Adj x y` and `Φ₀` is a strongly polyhedral embedding of `G - xy`, then every strong
   embedding `Ψ` of `G` (orientable or non-orientable) has `Φ₀.facialDist x y / 3 ≤ Ψ.genus`.
2. **Polyhedral non-orientable genus bound (`genus_ge_of_isPolyhedral_not_isOrientable`,
   `genus_ge_div_three_of_isPolyhedral_not_isOrientable`)**:
   If `Φ₀` is polyhedral, then every non-orientable strong embedding `Ψ` of `G` has
   `(Φ₀.facialDist x y + 1) / 2 ≤ Ψ.genus` (hence `Φ₀.facialDist x y / 3 ≤ Ψ.genus`).
3. **Polyhedral orientable genus bound (`genus_ge_of_isPolyhedral_isOrientable`)**:
   If `Φ₀` is polyhedral and `2 ≤ Φ₀.facialDist x y`, then every orientable strong embedding `Ψ`
   of `G` has `(Φ₀.facialDist x y + 3) / 4 ≤ Ψ.genus`.
4. **Small facial-distance polyhedral bound (`genus_ge_div_three_of_isPolyhedral_of_le_eleven`)**:
   If `Φ₀` is polyhedral and `Φ₀.facialDist x y ≤ 11`, then every strong embedding `Ψ` of `G`
   (orientable or non-orientable) satisfies `Φ₀.facialDist x y / 3 ≤ Ψ.genus`.

## Main declarations

* `SimpleGraph.SurfaceEmbedding.genus_ge_div_three_of_isStrongPolyhedral`.
* `SimpleGraph.SurfaceEmbedding.genus_ge_of_isPolyhedral_not_isOrientable`,
  `SimpleGraph.SurfaceEmbedding.genus_ge_div_three_of_isPolyhedral_not_isOrientable`,
  `SimpleGraph.SurfaceEmbedding.genus_ge_of_isPolyhedral_isOrientable`,
  `SimpleGraph.SurfaceEmbedding.genus_ge_div_three_of_isPolyhedral_of_le_eleven`.
-/

public section

universe u w w₁ w₂

namespace SimpleGraph.SurfaceEmbedding

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

variable {V : Type u} {G : SimpleGraph V}

/-- Deleting a single geometric edge `{e₀, rev e₀}` from a `SerreGraph`. -/
private abbrev deleteEdge (Γ : SerreGraph.{u, w}) (e₀ : Γ.E) : SerreGraph.{u, w} :=
  { V := Γ.V
    E := {e : Γ.E // e ≠ e₀ ∧ e ≠ Γ.rev e₀}
    src e := Γ.src e.1
    rev e := ⟨Γ.rev e.1,
      fun h ↦ e.2.2 ((congrArg Γ.rev h).symm.trans (Γ.rev_rev e.1)).symm,
      fun h ↦ e.2.1 (((congrArg Γ.rev h).symm.trans (Γ.rev_rev e.1)).symm.trans
        (Γ.rev_rev e₀))⟩
    rev_rev e := Subtype.ext (Γ.rev_rev e.1)
    rev_ne e h := Γ.rev_ne e.1 (congrArg Subtype.val h) }

/-- Deleting a single geometric edge `{e₀, rev e₀}` from a finite connected 2-regular `SerreGraph`
leaves a connected graph (via parity of the sum of degrees in a putative component). -/
private lemma connected_delete_single_edge_of_two_regular
    {Γ : SerreGraph.{u, w}} [Finite Γ.V] [Finite Γ.E]
    (hconn : Γ.Connected)
    (hdeg : ∀ v : Γ.V, Nat.card {e : Γ.E // Γ.src e = v} = 2)
    (e₀ : Γ.E) :
    (deleteEdge Γ e₀).Preconnected := by
  classical
  let H := deleteEdge Γ e₀
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  let _ : Fintype Γ.E := Fintype.ofFinite Γ.E
  let _ : Fintype H.E := Fintype.ofFinite H.E
  refine H.preconnected_iff.mpr fun u₀ v₀ ↦ ?_
  by_contra hnot
  let C : Finset Γ.V := Finset.univ.filter fun w ↦ Nonempty (H.Path u₀ w)
  have hu₀C : u₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Quiver.Path.nil⟩⟩
  have hv₀C : v₀ ∉ C := fun h ↦ hnot (Finset.mem_filter.mp h).2
  have hclosed : ∀ e : H.E, Γ.src e.1 ∈ C → Γ.tgt e.1 ∈ C := by
    intro e hsrc
    obtain ⟨p⟩ := (Finset.mem_filter.mp hsrc).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.comp (H.dart e).toPath⟩⟩
  have hcross : (Γ.src e₀ ∈ C ∧ Γ.tgt e₀ ∉ C) ∨ (Γ.tgt e₀ ∈ C ∧ Γ.src e₀ ∉ C) := by
    obtain ⟨p⟩ := (Γ.preconnected_iff.mp (Γ.connected_iff.mp hconn).2) u₀ v₀
    have aux : ∀ {a b : Γ.V} (q : Γ.Path a b), a ∈ C → b ∉ C →
        (Γ.src e₀ ∈ C ∧ Γ.tgt e₀ ∉ C) ∨ (Γ.tgt e₀ ∈ C ∧ Γ.src e₀ ∉ C) := by
      intro a b q
      induction q with
      | nil => intro ha hb; exact (hb ha).elim
      | @cons m n q' d ih =>
        intro ha hb
        by_cases hm : m ∈ C
        · by_cases hd : d.1 = e₀ ∨ d.1 = Γ.rev e₀
          · rcases hd with heq | hrev
            · have hs : Γ.src e₀ = m := heq ▸ d.2.1
              have ht : Γ.tgt e₀ = n := heq ▸ d.2.2
              exact .inl ⟨hs.symm ▸ hm, ht.symm ▸ hb⟩
            · have hs : Γ.tgt e₀ = m := by rw [← Γ.src_rev, ← hrev]; exact d.2.1
              have ht : Γ.src e₀ = n := by rw [← Γ.tgt_rev, ← hrev]; exact d.2.2
              exact .inr ⟨hs.symm ▸ hm, ht.symm ▸ hb⟩
          · push Not at hd
            have hm' : Γ.src d.1 ∈ C := d.2.1.symm ▸ hm
            have hn' : Γ.tgt d.1 ∈ C := hclosed ⟨d.1, hd.1, hd.2⟩ hm'
            have hn : n ∈ C := d.2.2 ▸ hn'
            exact (hb hn).elim
        · exact ih ha hm
    exact aux p hu₀C hv₀C
  have hex_cross : ∃ e₁ : Γ.E, (e₁ = e₀ ∨ e₁ = Γ.rev e₀) ∧ Γ.src e₁ ∈ C ∧ Γ.tgt e₁ ∉ C := by
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨e₀, .inl rfl, h1, h2⟩
    · exact ⟨Γ.rev e₀, .inr rfl, h1, by rw [Γ.tgt_rev]; exact h2⟩
  obtain ⟨e₁, he₁_eq, hsrc₁, htgt₁⟩ := hex_cross
  have hrev_pair : ∀ e : Γ.E, (e ≠ e₀ ∧ e ≠ Γ.rev e₀) ↔ (e ≠ e₁ ∧ e ≠ Γ.rev e₁) := fun e ↦ by
    rcases he₁_eq with rfl | rfl
    · exact Iff.rfl
    · rw [Γ.rev_rev]; exact and_comm
  let E_C : Finset H.E := Finset.univ.filter fun e ↦ Γ.src e.1 ∈ C
  have heven : Even E_C.card := by
    have hcard_even : ∀ (s : Finset H.E),
        (∀ x ∈ s, H.rev x ∈ s) → Even s.card := by
      intro s
      induction s using Finset.strongInduction with
      | H s ih =>
        intro hcl
        by_cases hemp : s = ∅
        · subst hemp; exact ⟨0, rfl⟩
        · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have hrx : H.rev x ∈ s := hcl x hx
          have hne : H.rev x ≠ x := H.rev_ne x
          let s' := (s.erase x).erase (H.rev x)
          have hsub : s' ⊂ s := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩
            · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
            · have : x ∈ s' := heq.symm ▸ hx
              exact (Finset.mem_erase.mp (Finset.mem_erase.mp this).2).1 rfl
          have hcl' : ∀ y ∈ s', H.rev y ∈ s' := fun y hy ↦ by
            have hy1 := Finset.mem_erase.mp hy
            have hy2 := Finset.mem_erase.mp hy1.2
            refine Finset.mem_erase.mpr ⟨fun h ↦ hy2.1 (by rw [← H.rev_rev y, h, H.rev_rev]),
              Finset.mem_erase.mpr ⟨fun h ↦ hy1.1 (by rw [← H.rev_rev y, h]), hcl y hy2.2⟩⟩
          have hev' := ih s' hsub hcl'
          have hcard : s.card = s'.card + 2 := by
            have h1 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
            have h2 : s'.card + 1 = (s.erase x).card :=
              Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hne, hrx⟩)
            omega
          rw [hcard]
          exact hev'.add even_two
    exact hcard_even E_C fun e he ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclosed e (Finset.mem_filter.mp he).2⟩
  have hsum : E_C.card = ∑ w ∈ C, (Finset.univ.filter fun e : H.E ↦ Γ.src e.1 = w).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := fun e : H.E ↦ Γ.src e.1)
      (s := E_C) (t := C) (fun e he ↦ (Finset.mem_filter.mp he).2)
    rw [h1]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, E_C]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hw, h⟩⟩
  have hdeg_w : ∀ w ∈ C,
      (Finset.univ.filter fun e : H.E ↦ Γ.src e.1 = w).card = if w = Γ.src e₁ then 1 else 2 := by
    intro w hw
    have htot : (Finset.univ.filter fun e : Γ.E ↦ Γ.src e = w).card = 2 := by
      have h := hdeg w
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
      exact h
    have hbij : (Finset.univ.filter fun e : H.E ↦ Γ.src e.1 = w).card =
        (Finset.univ.filter fun e : Γ.E ↦ Γ.src e = w ∧ e ≠ e₁ ∧ e ≠ Γ.rev e₁).card := by
      refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun e he ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact ⟨he, (hrev_pair e.1).mp e.2⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact ⟨⟨e, (hrev_pair e).mpr he.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.1⟩, rfl⟩
    rw [hbij]
    have hrev_ne_w : Γ.src (Γ.rev e₁) ≠ w := fun h ↦ by
      have ht : Γ.tgt e₁ = w := (Γ.src_rev e₁).symm.trans h
      exact htgt₁ (ht.symm ▸ hw)
    by_cases hw1 : w = Γ.src e₁
    · subst hw1
      have herase : (Finset.univ.filter fun e : Γ.E ↦ Γ.src e = Γ.src e₁ ∧ e ≠ e₁ ∧ e ≠ Γ.rev e₁) =
          (Finset.univ.filter fun e : Γ.E ↦ Γ.src e = Γ.src e₁).erase e₁ := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro ⟨hs, h1, _⟩; exact ⟨h1, hs⟩
        · rintro ⟨h1, hs⟩; exact ⟨hs, h1, fun h ↦ hrev_ne_w (h ▸ hs)⟩
      rw [ite_eq_left rfl, herase]
      have hmem1 : e₁ ∈ Finset.univ.filter fun e : Γ.E ↦ Γ.src e = Γ.src e₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have h1 := Finset.card_erase_add_one hmem1
      omega
    · have hsame : (Finset.univ.filter fun e : Γ.E ↦ Γ.src e = w ∧ e ≠ e₁ ∧ e ≠ Γ.rev e₁) =
          (Finset.univ.filter fun e : Γ.E ↦ Γ.src e = w) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun heq ↦ hw1 (h.symm.trans (congrArg Γ.src heq)),
          fun heq ↦ hrev_ne_w (heq ▸ h)⟩⟩
      rw [ite_eq_right hw1, hsame, htot]
  rw [Finset.sum_congr rfl hdeg_w, Finset.sum_ite, Finset.filter_eq' C (Γ.src e₁),
    ite_eq_left hsrc₁, Finset.sum_singleton, Finset.sum_const, smul_eq_mul] at hsum
  obtain ⟨k, hk⟩ := heven
  omega

/-- **Strong-polyhedral strong-embedding genus bound**:
if `G.Adj x y` and `Φ₀` is a strongly polyhedral embedding of `G - xy`, then every strong
embedding `Ψ` of `G` (orientable or non-orientable) has genus at least `Φ₀.facialDist x y / 3`. -/
theorem genus_ge_div_three_of_isStrongPolyhedral
    {x y : V} (hxy : G.Adj x y)
    (Φ₀ : (G.deleteEdges {s(x, y)}).SurfaceEmbedding.{u, w₁})
    (hpoly : Φ₀.IsStrongPolyhedral)
    (Ψ : G.SurfaceEmbedding.{u, w₂}) (hstrong : Ψ.IsStrong) :
    Φ₀.facialDist x y / 3 ≤ Ψ.genus := by
  classical
  set q := Φ₀.facialDist x y with hq_def
  set k := q / 3 with hk_def
  by_cases hk0 : k = 0
  · rw [hk0]; exact Nat.zero_le _
  have hq3 : 3 ≤ q := by omega
  obtain ⟨hpoly1, hpoly2⟩ := Φ₀.isStrongPolyhedral_iff.mp hpoly
  have hstrong₀ : Φ₀.IsStrong := hpoly1.isStrong
  obtain ⟨_, _, hex_C⟩ := exists_layer_nonfacial_faces hxy Φ₀ hstrong₀ (by omega) Ψ hstrong
  let G₀ := G.deleteEdges {s(x, y)}
  let ιHom : G₀ →g G := SimpleGraph.Hom.ofLE (G.deleteEdges_le {s(x, y)})
  let f : Fin k → Φ₀.Face := fun i ↦ (hex_C (3 * i.1 + 1) (by omega)).choose
  have hf_notfac : ∀ i : Fin k, ¬ Ψ.IsFacialCycle ((Φ₀.faceWalk (f i)).map ιHom) :=
    fun i ↦ (hex_C (3 * i.1 + 1) (by omega)).choose_spec.2.1
  have hf_layer : ∀ (i : Fin k) (w : V), w ∈ Φ₀.faceVertices (f i) →
      Φ₀.facialLayer x w = 3 * i.1 + 1 ∨ Φ₀.facialLayer x w = 3 * i.1 + 2 :=
    fun i ↦ (hex_C (3 * i.1 + 1) (by omega)).choose_spec.2.2
  let base : Fin k → V := fun i ↦ Φ₀.faceVertex (f i) ⟨0, Φ₀.sides_pos (f i)⟩
  let cyc : ∀ i : Fin k, G.Walk (base i) (base i) := fun i ↦ (Φ₀.faceWalk (f i)).map ιHom
  have hcyc_isCycle : ∀ i : Fin k, (cyc i).IsCycle := fun i ↦
    ((Φ₀.isStrong_iff_forall_isCycle.mp hstrong₀) (f i)).map (fun _ _ h ↦ h)
  have hsupp_eq : ∀ i : Fin k, {v : V | v ∈ (cyc i).support} = Φ₀.faceVertices (f i) := by
    intro i; ext v
    simp only [Set.mem_ofPred_eq, cyc, Walk.support_map, List.mem_map, ιHom, Hom.ofLE_apply,
      exists_eq_right, Φ₀.mem_support_faceWalk_iff]
  have hedges_eq : ∀ i : Fin k, {e : Sym2 V | e ∈ (cyc i).edges} = Φ₀.faceEdges (f i) := by
    intro i; ext e
    simp only [Set.mem_ofPred_eq, cyc, Walk.edges_map, List.mem_map]
    constructor
    · rintro ⟨e', he', rfl⟩
      have hid : Sym2.map (⇑ιHom) e' = e' := congrFun Sym2.map_id' e'
      rw [hid]; exact Φ₀.mem_edges_faceWalk_iff.mp he'
    · intro he; exact ⟨e, Φ₀.mem_edges_faceWalk_iff.mpr he, congrFun Sym2.map_id' e⟩
  have hdisj : Pairwise fun i j : Fin k ↦
      Disjoint {v | v ∈ (cyc i).support} {v | v ∈ (cyc j).support} := by
    intro i j hij
    rw [hsupp_eq i, hsupp_eq j, Set.disjoint_left]
    intro v hvi hvj
    rcases hf_layer i v hvi with h1 | h1 <;> rcases hf_layer j v hvj with h2 | h2 <;>
      exact hij (Fin.ext (by omega))
  set U : Set V := cycleFamilyVertices base cyc Set.univ
  have hU_iff : ∀ v : V, v ∈ U ↔ ∃ i : Fin k, v ∈ Φ₀.faceVertices (f i) := fun v ↦ by
    simp only [U, mem_cycleFamilyVertices_iff, Set.mem_univ, true_and]
    exact exists_congr fun i ↦ Set.ext_iff.mp (hsupp_eq i) v
  have hx_notU : x ∉ U := by
    rw [hU_iff]; rintro ⟨i, hi⟩
    have := hf_layer i x hi; rw [Φ₀.facialLayer_self] at this; omega
  have hy_notU : y ∉ U := by
    rw [hU_iff]; rintro ⟨i, hi⟩
    have := hf_layer i y hi
    rw [Φ₀.facialLayer_of_ne (G.ne_of_adj hxy).symm] at this
    omega
  have hind : ∀ ⦃u v : V⦄, u ∈ U → v ∈ U → G.Adj u v →
      s(u, v) ∈ cycleFamilyEdges base cyc Set.univ := by
    intro u v hu hv huv
    have hnot_xy : s(u, v) ≠ s(x, y) := fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hx_notU hu
      · exact hx_notU hv
    have huv₀ : G₀.Adj u v := deleteEdges_adj.mpr ⟨huv, hnot_xy⟩
    obtain ⟨i, hui⟩ := (hU_iff u).mp hu
    obtain ⟨j, hvj⟩ := (hU_iff v).mp hv
    have hlip1 := Φ₀.facialLayer_le_add_one_of_adj (x := x) huv₀
    have hlip2 := Φ₀.facialLayer_le_add_one_of_adj (x := x) huv₀.symm
    have hij : i = j := by
      rcases hf_layer i u hui with h1 | h1 <;> rcases hf_layer j v hvj with h2 | h2 <;>
        exact Fin.ext (by omega)
    subst hij
    have hind_f := (Φ₀.isInducedCycleFace_iff (f i)).mp ((Φ₀.isPolyhedral_iff.mp hpoly1) (f i)).1
    obtain ⟨i₁, rfl⟩ := Φ₀.mem_faceVertices_iff.mp hui
    obtain ⟨i₂, rfl⟩ := Φ₀.mem_faceVertices_iff.mp hvj
    have he_f : s(Φ₀.faceVertex (f i) i₁, Φ₀.faceVertex (f i) i₂) ∈ Φ₀.faceEdges (f i) :=
      hind_f.2.2 i₁ i₂ huv₀
    have he_cyc : s(Φ₀.faceVertex (f i) i₁, Φ₀.faceVertex (f i) i₂) ∈ (cyc i).edges :=
      (Set.ext_iff.mp (hedges_eq i) _).mpr he_f
    exact mem_cycleFamilyEdges_iff.mpr ⟨i, trivial, he_cyc⟩
  have hpreconn₀ : (G₀.induce Uᶜ).Preconnected := by
    let H₀ := G₀.induce Uᶜ
    have hface_not_range : ∀ A : Φ₀.Face, A ∉ Set.range f →
        (Φ₀.faceVertices A \ U).Nonempty ∧
        ∀ ⦃a b : V⦄ (ha : a ∈ Φ₀.faceVertices A \ U) (hb : b ∈ Φ₀.faceVertices A \ U),
          H₀.Reachable ⟨a, ha.2⟩ ⟨b, hb.2⟩ := by
      intro A hA
      have huniq : ∀ i j : Fin k,
          (Φ₀.faceVertices A ∩ Φ₀.faceVertices (f i)).Nonempty →
          (Φ₀.faceVertices A ∩ Φ₀.faceVertices (f j)).Nonempty → i = j := by
        intro i j ⟨u, huA, hui⟩ ⟨v, hvA, hvj⟩
        have h1 := Φ₀.facialLayer_le_add_one_of_mem_faceVertices (x := x) huA hvA
        have h2 := Φ₀.facialLayer_le_add_one_of_mem_faceVertices (x := x) hvA huA
        rcases hf_layer i u hui with ha | ha <;> rcases hf_layer j v hvj with hb | hb <;>
          exact Fin.ext (by omega)
      by_cases hmeet : ∃ i : Fin k, (Φ₀.faceVertices A ∩ Φ₀.faceVertices (f i)).Nonempty
      · obtain ⟨i, hi⟩ := hmeet
        have hdiff_eq : Φ₀.faceVertices A \ U = Φ₀.faceVertices A \ Φ₀.faceVertices (f i) := by
          ext w; simp only [Set.mem_sdiff, hU_iff, not_exists]
          exact ⟨fun ⟨hwA, hno⟩ ↦ ⟨hwA, hno i⟩,
            fun ⟨hwA, hnoi⟩ ↦ ⟨hwA, fun j hwj ↦ (huniq i j hi ⟨w, hwA, hwj⟩ ▸ hnoi) hwj⟩⟩
        have hAne : A ≠ f i := fun heq ↦ hA ⟨i, heq.symm⟩
        have hconn_d := hpoly2 A (f i) hAne
        refine ⟨let ⟨z⟩ := hconn_d.nonempty; ⟨z.1, hdiff_eq.symm ▸ z.2⟩, fun a b ha hb ↦ ?_⟩
        obtain ⟨p⟩ := hconn_d.preconnected ⟨a, hdiff_eq ▸ ha⟩ ⟨b, hdiff_eq ▸ hb⟩
        let φ : G₀.induce (Φ₀.faceVertices A \ Φ₀.faceVertices (f i)) →g H₀ :=
          { toFun := fun z ↦ ⟨z.1, ((Set.ext_iff.mp hdiff_eq z.1).mpr z.2).2⟩
            map_rel' := fun h ↦ h }
        exact ⟨p.map φ⟩
      · push Not at hmeet
        have hdiff_eq : Φ₀.faceVertices A \ U = Φ₀.faceVertices A := by
          ext w; simp only [Set.mem_sdiff, hU_iff, not_exists, and_iff_left_iff_imp]
          intro hwA i hwi
          exact Set.eq_empty_iff_forall_notMem.mp (hmeet i) w ⟨hwA, hwi⟩
        refine ⟨⟨Φ₀.faceVertex A ⟨0, Φ₀.sides_pos A⟩,
          hdiff_eq.symm ▸ Φ₀.mem_faceVertices_iff.mpr ⟨⟨0, Φ₀.sides_pos A⟩, rfl⟩⟩,
          fun a b ha hb ↦ ?_⟩
        have hsub_compl : ∀ w ∈ (Φ₀.faceWalk A).support, w ∈ Uᶜ := fun w hw ↦
          (hdiff_eq.symm ▸ Φ₀.mem_support_faceWalk_iff.mp hw).2
        have hreach_base : ∀ (w : V) (hw : w ∈ Φ₀.faceVertices A),
            H₀.Reachable ⟨Φ₀.faceVertex A ⟨0, Φ₀.sides_pos A⟩,
              hsub_compl _ (Φ₀.mem_support_faceWalk_iff.mpr
                (Φ₀.mem_faceVertices_iff.mpr ⟨⟨0, Φ₀.sides_pos A⟩, rfl⟩))⟩
              ⟨w, (hdiff_eq.symm ▸ hw).2⟩ := by
          intro w hw
          have hw_s : w ∈ (Φ₀.faceWalk A).support := Φ₀.mem_support_faceWalk_iff.mpr hw
          let p := (Φ₀.faceWalk A).takeUntil w hw_s
          have hp_sub : ∀ z ∈ p.support, z ∈ Uᶜ :=
            fun z hz ↦ hsub_compl z (Walk.support_takeUntil_subset_support _ hw_s hz)
          exact ⟨p.induce Uᶜ hp_sub⟩
        exact (hreach_base a ha.1).symm.trans (hreach_base b hb.1)
    let faceRel (A B : Φ₀.Face) : Prop :=
      ∀ ⦃a b : V⦄ (ha : a ∈ Φ₀.faceVertices A \ U) (hb : b ∈ Φ₀.faceVertices B \ U),
        H₀.Reachable ⟨a, ha.2⟩ ⟨b, hb.2⟩
    have hfaceRel_of_share : ∀ {A B : Φ₀.Face} {w : V},
        A ∉ Set.range f → B ∉ Set.range f →
        w ∈ Φ₀.faceVertices A → w ∈ Φ₀.faceVertices B → w ∉ U → faceRel A B := by
      intro A B w hA hB hwA hwB hwU a b ha hb
      exact ((hface_not_range A hA).2 ha ⟨hwA, hwU⟩).trans
        ((hface_not_range B hB).2 ⟨hwB, hwU⟩ hb)
    have hfaceRel_at_vert : ∀ (v : V) {A B : Φ₀.Face},
        A ∉ Set.range f → B ∉ Set.range f →
        v ∈ Φ₀.faceVertices A → v ∈ Φ₀.faceVertices B → faceRel A B := by
      intro v A B hA hB hvA hvB
      by_cases hvU : v ∈ U
      · obtain ⟨i₀, hvi₀⟩ := (hU_iff v).mp hvU
        let S₀ := Φ₀.toSurfaceModel
        obtain ⟨k₀, hk₀⟩ := Φ₀.mem_faceVertices_iff.mp hvi₀
        let c₀ : S₀.Corner := ⟨f i₀, k₀⟩
        have hc₀_v : S₀.cornerVertex c₀ = v := by
          have h1 : S₀.graph.src (S₀.outgoing c₀) = S₀.cornerVertex c₀ := S₀.src_outgoing c₀
          have h2 : (S₀.outgoing c₀ : G₀.Dart).fst = v := by
            rw [S₀.outgoing_def]; exact hk₀
          exact h1.symm.trans h2
        have hc_eq_c₀ : ∀ c : S₀.Corner, S₀.cornerVertex c = v → c.1 = f i₀ → c = c₀ := by
          intro c hcv hcf
          rcases c with ⟨fc, kc⟩
          dsimp only at hcf; subst hcf
          have hkv : Φ₀.faceVertex (f i₀) kc = v := by
            have h1 : S₀.graph.src (S₀.outgoing ⟨f i₀, kc⟩) = S₀.cornerVertex ⟨f i₀, kc⟩ :=
              S₀.src_outgoing ⟨f i₀, kc⟩
            have h2 : (S₀.outgoing ⟨f i₀, kc⟩ : G₀.Dart) = Φ₀.side (f i₀) kc :=
              S₀.outgoing_def ⟨f i₀, kc⟩
            change (Φ₀.side (f i₀) kc).fst = v
            exact (congrArg (fun z : G₀.Dart ↦ z.fst) h2.symm).trans (h1.trans hcv)
          have hkinj : Function.Injective (Φ₀.faceVertex (f i₀)) :=
            ((Φ₀.isStrong_iff.mp hstrong₀) (f i₀)).2
          have hkeq : kc = k₀ := hkinj (hkv.trans hk₀.symm)
          subst hkeq; rfl
        have hc_not_range : ∀ c : S₀.Corner, S₀.cornerVertex c = v → c ≠ c₀ →
            c.1 ∉ Set.range f := by
          rintro ⟨fc, kc⟩ hcv hne ⟨j, hj⟩
          dsimp only at hj; subst hj
          have hvj : v ∈ Φ₀.faceVertices (f j) := by
            refine Φ₀.mem_faceVertices_iff.mpr ⟨kc, ?_⟩
            have h1 : S₀.graph.src (S₀.outgoing ⟨f j, kc⟩) = S₀.cornerVertex ⟨f j, kc⟩ :=
              S₀.src_outgoing ⟨f j, kc⟩
            have h2 : (S₀.outgoing ⟨f j, kc⟩ : G₀.Dart) = Φ₀.side (f j) kc :=
              S₀.outgoing_def ⟨f j, kc⟩
            change (Φ₀.side (f j) kc).fst = v
            exact (congrArg (fun z : G₀.Dart ↦ z.fst) h2.symm).trans (h1.trans hcv)
          have hjeq : j = i₀ := by
            by_contra hne'
            exact Set.disjoint_left.mp (hdisj hne') (hsupp_eq j ▸ hvj) (hsupp_eq i₀ ▸ hvi₀)
          subst hjeq
          exact hne (hc_eq_c₀ ⟨f j, kc⟩ hcv rfl)
        let Γ := S₀.vertexLink v
        have _ : Finite G₀.Dart := Φ₀.finite_dart
        have _ : Finite Γ.V := inferInstanceAs (Finite {d : G₀.Dart // d.fst = v})
        have _ : Finite S₀.Corner := inferInstance
        have _ : Finite Γ.E :=
          inferInstanceAs (Finite ({c : S₀.Corner // S₀.cornerVertex c = v} × Bool))
        obtain ⟨_, hconn_v, _⟩ := (S₀.hasSurfaceLink_iff v).mp (Φ₀.hasSurfaceLink v)
        have hreg_v : ∀ d : Γ.V, Nat.card {e : Γ.E // Γ.src e = d} = 2 := by
          rintro ⟨d, hd⟩
          have hld : S₀.linkDegree d = 2 :=
            (S₀.linkDegree_eq_sideCount_rev_add_sideCount d).trans
              (isClosed_iff_forall_sideCount_eq_two.mp Φ₀.toSurfaceModel_isClosed d)
          have hdef : Nat.card {e : (S₀.vertexLink (S₀.graph.src d)).E //
              ((S₀.vertexLink (S₀.graph.src d)).src e).1 = d} = 2 :=
            (S₀.linkDegree_def d).symm.trans hld
          have hsrc : S₀.graph.src d = v := hd
          have heqv : {e : Γ.E // Γ.src e = ⟨d, hd⟩} ≃
              {e : (S₀.vertexLink (S₀.graph.src d)).E //
                ((S₀.vertexLink (S₀.graph.src d)).src e).1 = d} :=
            { toFun := fun ⟨⟨⟨c, hc⟩, b⟩, hs⟩ ↦
                ⟨(⟨c, hc.trans hsrc.symm⟩, b), by
                  cases b
                  · exact (S₀.vertexLink_src_false ⟨c, hc.trans hsrc.symm⟩).trans
                      ((S₀.vertexLink_src_false ⟨c, hc⟩).symm.trans (congrArg Subtype.val hs))
                  · exact (S₀.vertexLink_src_true ⟨c, hc.trans hsrc.symm⟩).trans
                      ((S₀.vertexLink_src_true ⟨c, hc⟩).symm.trans (congrArg Subtype.val hs))⟩
              invFun := fun ⟨⟨⟨c, hc⟩, b⟩, hs⟩ ↦
                ⟨(⟨c, hc.trans hsrc⟩, b), Subtype.ext (by
                  cases b
                  · exact (S₀.vertexLink_src_false ⟨c, hc.trans hsrc⟩).trans
                      ((S₀.vertexLink_src_false ⟨c, hc⟩).symm.trans hs)
                  · exact (S₀.vertexLink_src_true ⟨c, hc.trans hsrc⟩).trans
                      ((S₀.vertexLink_src_true ⟨c, hc⟩).symm.trans hs))⟩
              left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
              right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl }
          exact (Nat.card_congr heqv).trans hdef
        let e₀ : Γ.E := (⟨c₀, hc₀_v⟩, true)
        have hpre_del := connected_delete_single_edge_of_two_regular hconn_v hreg_v e₀
        have hshare_dart : ∀ (c₁ c₂ : {c : S₀.Corner // S₀.cornerVertex c = v}) (d : Γ.V)
            (b₁ b₂ : Bool),
            c₁.1 ≠ c₀ → c₂.1 ≠ c₀ →
            Γ.src (c₁, b₁) = d → Γ.src (c₂, b₂) = d →
            faceRel c₁.1.1 c₂.1.1 := by
          intro c₁ c₂ d b₁ b₂ hne1 hne2 hs1 hs2
          have hnr1 : c₁.1.1 ∉ Set.range f := hc_not_range c₁.1 c₁.2 hne1
          have hnr2 : c₂.1.1 ∉ Set.range f := hc_not_range c₂.1 c₂.2 hne2
          by_cases heqc : c₁ = c₂
          · subst heqc; exact (hface_not_range c₁.1.1 hnr1).2
          · have hd_not_fi : d.1.edge ∉ Φ₀.faceEdges (f i₀) := by
              intro hmem
              obtain ⟨k, hk⟩ := Φ₀.mem_faceEdges_iff.mp hmem
              have hpair : s((Φ₀.side (f i₀) k).fst, (Φ₀.side (f i₀) k).snd) =
                  s(d.1.fst, d.1.snd) := hk
              have hc₀_inc : ∃ b₀ : Bool, Γ.src (⟨c₀, hc₀_v⟩, b₀) = d := by
                rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have hk_eq : k = k₀ :=
                    ((Φ₀.isStrong_iff.mp hstrong₀) (f i₀)).2 (by
                      have hd_fst : d.1.fst = v := d.2
                      rw [Φ₀.faceVertex_def, h1, hd_fst, ← hk₀])
                  subst hk_eq
                  refine ⟨true, Subtype.ext ?_⟩
                  rw [S₀.vertexLink_src_true ⟨c₀, hc₀_v⟩, S₀.outgoing_def]
                  exact Dart.ext _ _ (Prod.ext h1 h2)
                · have hnext_eq : finRotate (Φ₀.sides (f i₀)) k = k₀ :=
                    ((Φ₀.isStrong_iff.mp hstrong₀) (f i₀)).2 (by
                      rw [Φ₀.faceVertex_def, ← Φ₀.tgt_side (f i₀) k]
                      exact h2.trans (d.2.trans hk₀.symm))
                  have hprev : (finRotate (Φ₀.sides (f i₀))).symm k₀ = k := by
                    rw [← hnext_eq, Equiv.symm_apply_apply]
                  refine ⟨false, Subtype.ext ?_⟩
                  rw [S₀.vertexLink_src_false ⟨c₀, hc₀_v⟩, S₀.incoming_def]
                  change (Φ₀.side (f i₀) ((finRotate (Φ₀.sides (f i₀))).symm k₀)).symm = d.1
                  rw [hprev]
                  exact Dart.ext _ _ (Prod.ext h2 h1)
              obtain ⟨b₀, hb₀⟩ := hc₀_inc
              let x₀ : {e : Γ.E // Γ.src e = d} := ⟨(⟨c₀, hc₀_v⟩, b₀), hb₀⟩
              let x₁ : {e : Γ.E // Γ.src e = d} := ⟨(c₁, b₁), hs1⟩
              let x₂ : {e : Γ.E // Γ.src e = d} := ⟨(c₂, b₂), hs2⟩
              have h01 : x₀ ≠ x₁ := fun h ↦ hne1 (congrArg (fun z ↦ z.1.1.1) h).symm
              have h02 : x₀ ≠ x₂ := fun h ↦ hne2 (congrArg (fun z ↦ z.1.1.1) h).symm
              have h12 : x₁ ≠ x₂ := fun h ↦ heqc (congrArg (fun z ↦ z.1.1) h)
              have hcard_le : 3 ≤ Nat.card {e : Γ.E // Γ.src e = d} := by
                let _ : Fintype {e : Γ.E // Γ.src e = d} := Fintype.ofFinite _
                rw [Nat.card_eq_fintype_card]
                have h3 : ({x₀, x₁, x₂} : Finset {e : Γ.E // Γ.src e = d}).card = 3 := by
                  rw [Finset.card_insert_of_notMem, Finset.card_pair h12]
                  simp [h01, h02]
                exact h3 ▸ Finset.card_le_univ _
              have := hreg_v d
              omega
            have hw_notU : d.1.snd ∉ U := by
              rw [hU_iff]; rintro ⟨j, hwj⟩
              have h1 : d.1.toProd.1 = v := d.2
              have hadj : G₀.Adj v d.1.snd := by have h := d.1.adj; rwa [h1] at h
              have hlip1 := Φ₀.facialLayer_le_add_one_of_adj (x := x) hadj
              have hlip2 := Φ₀.facialLayer_le_add_one_of_adj (x := x) hadj.symm
              have hjeq : j = i₀ := by
                rcases hf_layer i₀ v hvi₀ with ha | ha <;>
                  rcases hf_layer j d.1.snd hwj with hb | hb <;>
                  exact Fin.ext (by omega)
              subst hjeq
              have hind_fi :=
                (Φ₀.isInducedCycleFace_iff (f j)).mp ((Φ₀.isPolyhedral_iff.mp hpoly1) (f j)).1
              obtain ⟨k1, hk1⟩ := Φ₀.mem_faceVertices_iff.mp hvi₀
              obtain ⟨k2, hk2⟩ := Φ₀.mem_faceVertices_iff.mp hwj
              have he_fi : s(v, d.1.snd) ∈ Φ₀.faceEdges (f j) := by
                have h := hind_fi.2.2 k1 k2 (by rw [hk1, hk2]; exact hadj)
                rwa [hk1, hk2] at h
              exact hd_not_fi (by change s(d.1.toProd.1, d.1.snd) ∈ _; rw [h1]; exact he_fi)
            have hmem_snd : ∀ (c : {c : S₀.Corner // S₀.cornerVertex c = v}) (b : Bool),
                Γ.src (c, b) = d → d.1.snd ∈ Φ₀.faceVertices c.1.1 := by
              rintro ⟨⟨fc, kc⟩, hcv⟩ b hsb
              cases b
              · have h1 : (S₀.incoming ⟨fc, kc⟩ : G₀.Dart).symm = d.1 :=
                  (S₀.vertexLink_src_false ⟨⟨fc, kc⟩, hcv⟩).symm.trans (congrArg Subtype.val hsb)
                have hinc : (S₀.incoming ⟨fc, kc⟩ : G₀.Dart) =
                    Φ₀.side fc ((finRotate (Φ₀.sides fc)).symm kc) := S₀.incoming_def ⟨fc, kc⟩
                refine Φ₀.mem_faceVertices_iff.mpr ⟨(finRotate (Φ₀.sides fc)).symm kc, ?_⟩
                change (Φ₀.side fc ((finRotate (Φ₀.sides fc)).symm kc)).fst = d.1.snd
                have h2 : (S₀.incoming ⟨fc, kc⟩ : G₀.Dart).fst = d.1.snd :=
                  congrArg (fun z : G₀.Dart ↦ z.snd) h1
                exact (congrArg (fun z : G₀.Dart ↦ z.fst) hinc.symm).trans h2
              · have h1 : (S₀.outgoing ⟨fc, kc⟩ : G₀.Dart) = d.1 :=
                  (S₀.vertexLink_src_true ⟨⟨fc, kc⟩, hcv⟩).symm.trans (congrArg Subtype.val hsb)
                have hout : (S₀.outgoing ⟨fc, kc⟩ : G₀.Dart) = Φ₀.side fc kc :=
                  S₀.outgoing_def ⟨fc, kc⟩
                refine Φ₀.mem_faceVertices_iff.mpr ⟨finRotate (Φ₀.sides fc) kc, ?_⟩
                rw [Φ₀.faceVertex_def fc (finRotate (Φ₀.sides fc) kc), ← Φ₀.tgt_side fc kc]
                exact congrArg (fun z : G₀.Dart ↦ z.snd) (hout.symm.trans h1)
            exact hfaceRel_of_share hnr1 hnr2 (hmem_snd c₁ b₁ hs1) (hmem_snd c₂ b₂ hs2) hw_notU
        obtain ⟨kA, hkA⟩ := Φ₀.mem_faceVertices_iff.mp hvA
        obtain ⟨kB, hkB⟩ := Φ₀.mem_faceVertices_iff.mp hvB
        let cA : {c : S₀.Corner // S₀.cornerVertex c = v} :=
          ⟨⟨A, kA⟩, (S₀.src_outgoing ⟨A, kA⟩).symm.trans
            ((congrArg (fun z : G₀.Dart ↦ z.fst) (S₀.outgoing_def ⟨A, kA⟩)).trans hkA)⟩
        let cB : {c : S₀.Corner // S₀.cornerVertex c = v} :=
          ⟨⟨B, kB⟩, (S₀.src_outgoing ⟨B, kB⟩).symm.trans
            ((congrArg (fun z : G₀.Dart ↦ z.fst) (S₀.outgoing_def ⟨B, kB⟩)).trans hkB)⟩
        have hcA_ne : cA.1 ≠ c₀ := fun h ↦ hA ⟨i₀, (congrArg Sigma.fst h).symm⟩
        have hcB_ne : cB.1 ≠ c₀ := fun h ↦ hB ⟨i₀, (congrArg Sigma.fst h).symm⟩
        let Hdel := deleteEdge Γ e₀
        obtain ⟨p⟩ := (Hdel.preconnected_iff.mp hpre_del) (Γ.src (cA, true)) (Γ.src (cB, true))
        have hwalk_link : ∀ {d₁ d₂ : Hdel.V} (q : Hdel.Path d₁ d₂)
            (c₁ c₂ : {c : S₀.Corner // S₀.cornerVertex c = v}) (b₁ b₂ : Bool),
            c₁.1 ≠ c₀ → c₂.1 ≠ c₀ →
            Γ.src (c₁, b₁) = d₁ → Γ.src (c₂, b₂) = d₂ → faceRel c₁.1.1 c₂.1.1 := by
          intro d₁ d₂ q
          induction q with
          | nil =>
            intro c₁ c₂ b₁ b₂ h1 h2 hs1 hs2
            exact hshare_dart c₁ c₂ d₁ b₁ b₂ h1 h2 hs1 hs2
          | @cons m n q' e ih =>
            intro c₁ c₂ b₁ b₂ h1 h2 hs1 hs2
            rcases e with ⟨⟨⟨cm, bm⟩, hne_e₀, hne_re₀⟩, hm_src, hn_tgt⟩
            have hcm_ne : cm.1 ≠ c₀ := by
              intro heq
              cases bm
              · exact hne_re₀ (Prod.ext (Subtype.ext heq) rfl)
              · exact hne_e₀ (Prod.ext (Subtype.ext heq) rfl)
            have hnr_m : cm.1.1 ∉ Set.range f := hc_not_range cm.1 cm.2 hcm_ne
            have h1m : faceRel c₁.1.1 cm.1.1 := ih c₁ cm b₁ bm h1 hcm_ne hs1 hm_src
            have h2m : faceRel cm.1.1 c₂.1.1 :=
              hshare_dart cm c₂ n (!bm) b₂ hcm_ne h2 hn_tgt hs2
            obtain ⟨z, hz⟩ := (hface_not_range cm.1.1 hnr_m).1
            intro a b ha hb
            exact (h1m ha hz).trans (h2m hz hb)
        exact hwalk_link p cA cB true true hcA_ne hcB_ne rfl rfl
      · exact hfaceRel_of_share hA hB hvA hvB hvU
    have hex_face_of_adj : ∀ {u v : V}, G₀.Adj u v →
        ∃ A : Φ₀.Face, A ∉ Set.range f ∧ u ∈ Φ₀.faceVertices A ∧ v ∈ Φ₀.faceVertices A := by
      intro u v huv
      obtain ⟨A₁, A₂, hA12, he1, he2, _⟩ :=
        exists_unique_two_faces_of_mem_edgeSet_of_isStrong hstrong₀ (G₀.mem_edgeSet.mpr huv)
      have hmem_uv : ∀ A : Φ₀.Face, s(u, v) ∈ Φ₀.faceEdges A →
          u ∈ Φ₀.faceVertices A ∧ v ∈ Φ₀.faceVertices A := fun A heA ↦ by
        obtain ⟨k, hk⟩ := Φ₀.mem_faceEdges_iff.mp heA
        constructor
        · have hm : u ∈ (Φ₀.side A k).edge := by rw [hk]; exact Sym2.mem_mk_left _ _
          rcases Sym2.mem_iff.mp hm with rfl | rfl
          · exact Φ₀.mem_faceVertices_iff.mpr ⟨k, rfl⟩
          · exact Φ₀.mem_faceVertices_iff.mpr ⟨finRotate (Φ₀.sides A) k, by
              rw [Φ₀.faceVertex_def, ← Φ₀.tgt_side A k]⟩
        · have hm : v ∈ (Φ₀.side A k).edge := by rw [hk]; exact Sym2.mem_mk_right _ _
          rcases Sym2.mem_iff.mp hm with rfl | rfl
          · exact Φ₀.mem_faceVertices_iff.mpr ⟨k, rfl⟩
          · exact Φ₀.mem_faceVertices_iff.mpr ⟨finRotate (Φ₀.sides A) k, by
              rw [Φ₀.faceVertex_def, ← Φ₀.tgt_side A k]⟩
      by_cases h1 : A₁ ∈ Set.range f
      · obtain ⟨i₁, rfl⟩ := h1
        have h2 : A₂ ∉ Set.range f := by
          rintro ⟨i₂, rfl⟩
          have hne : i₁ ≠ i₂ := fun h ↦ hA12 (congrArg f h)
          exact Set.disjoint_left.mp (hdisj hne)
            (hsupp_eq i₁ ▸ (hmem_uv (f i₁) he1).1) (hsupp_eq i₂ ▸ (hmem_uv (f i₂) he2).1)
        exact ⟨A₂, h2, hmem_uv A₂ he2⟩
      · exact ⟨A₁, h1, hmem_uv A₁ he1⟩
    intro ⟨a, haU⟩ ⟨b, hbU⟩
    by_cases hab : a = b
    · subst hab; exact Reachable.refl _
    · obtain ⟨p⟩ := (G₀.toSerreGraph.preconnected_iff.mp
        ((G₀.toSerreGraph.connected_iff.mp Φ₀.connected).2)) a b
      have hpath_rel : ∀ {u w : V} (q : G₀.toSerreGraph.Path u w),
          ∀ {Au Aw : Φ₀.Face}, Au ∉ Set.range f → Aw ∉ Set.range f →
          u ∈ Φ₀.faceVertices Au → w ∈ Φ₀.faceVertices Aw → faceRel Au Aw := by
        intro u w q
        induction q with
        | nil => exact fun hAu hAw hu hw ↦ hfaceRel_at_vert u hAu hAw hu hw
        | @cons m n q' d ih =>
          intro Au An hAu hAn hu hn
          have h1 : d.1.toProd.1 = m := d.2.1
          have h2 : d.1.toProd.2 = n := d.2.2
          have hadj : G₀.Adj m n := by have h := d.1.adj; rwa [h1, h2] at h
          obtain ⟨Ad, hAd, hm_d, hn_d⟩ := hex_face_of_adj hadj
          have hr1 : faceRel Au Ad := ih hAu hAd hu hm_d
          have hr2 : faceRel Ad An := hfaceRel_at_vert n hAd hAn hn_d hn
          obtain ⟨z, hz⟩ := (hface_not_range Ad hAd).1
          intro x₁ x₂ hx₁ hx₂
          exact (hr1 hx₁ hz).trans (hr2 hz hx₂)
      have hex_face_at : ∀ v : V, v ∉ U →
          ∃ A : Φ₀.Face, A ∉ Set.range f ∧ v ∈ Φ₀.faceVertices A := by
        intro v _
        obtain ⟨u, hvu⟩ : ∃ u, v ≠ u := if h : v = x then ⟨y, h ▸ G.ne_of_adj hxy⟩ else ⟨x, h⟩
        obtain ⟨r⟩ := (G₀.toSerreGraph.preconnected_iff.mp
          ((G₀.toSerreGraph.connected_iff.mp Φ₀.connected).2)) v u
        have hstep : ∀ {v₁ v₂ : V} (r' : G₀.toSerreGraph.Path v₁ v₂), v₁ ≠ v₂ →
            ∃ w, G₀.Adj v₁ w := by
          intro v₁ v₂ r'; induction r' with
          | nil => intro h0; exact (h0 rfl).elim
          | @cons m n r'' e' ih =>
            intro h0
            by_cases hm : v₁ = m
            · subst hm
              have h1 : e'.1.toProd.1 = v₁ := e'.2.1
              have h2 : e'.1.toProd.2 = n := e'.2.2
              exact ⟨n, by have h := e'.1.adj; rwa [h1, h2] at h⟩
            · exact ih hm
        obtain ⟨w, hvw⟩ := hstep r hvu
        obtain ⟨A, hA, hvA, _⟩ := hex_face_of_adj hvw
        exact ⟨A, hA, hvA⟩
      obtain ⟨Aa, hAa, haA⟩ := hex_face_at a haU
      obtain ⟨Ab, hAb, hbB⟩ := hex_face_at b hbU
      exact hpath_rel p hAa hAb haA hbB ⟨haA, haU⟩ ⟨hbB, hbU⟩
  have hpreconn : (G.induce Uᶜ).Preconnected := fun u v ↦ by
    obtain ⟨p⟩ := hpreconn₀ u v
    exact ⟨p.map ({ toFun := id, map_rel' := fun h ↦ G.deleteEdges_le {s(x, y)} h } :
      (G₀.induce Uᶜ) →g (G.induce Uᶜ))⟩
  have hhom : Ψ.IsHomologicallyIndependent base cyc :=
    Ψ.isHomologicallyIndependent_of_induced_nonseparating hcyc_isCycle hdisj
      (G.isInducedAndNonseparating_iff base cyc |>.mpr ⟨hind, hpreconn⟩) hf_notfac
  have hcard := Ψ.card_le_genus_of_isHomologicallyIndependent hcyc_isCycle hdisj hhom
  simpa [Fintype.card_fin] using hcard

/-- Shared Euler-characteristic lower bound for polyhedral embeddings `Φ₀` of `G - xy` with
`2 ≤ Φ₀.facialDist x y`: `((Φ₀.facialDist x y + 1) / 2 : ℤ) ≤ 2 - Ψ.eulerChar`. -/
private lemma half_facialDist_le_two_sub_eulerChar_of_isPolyhedral
    {x y : V} (hxy : G.Adj x y)
    (Φ₀ : (G.deleteEdges {s(x, y)}).SurfaceEmbedding.{u, w₁})
    (hpoly : Φ₀.IsPolyhedral) (hq : 2 ≤ Φ₀.facialDist x y)
    (Ψ : G.SurfaceEmbedding.{u, w₂}) (hstrong : Ψ.IsStrong) :
    (((Φ₀.facialDist x y + 1) / 2 : ℕ) : ℤ) ≤ 2 - Ψ.eulerChar := by
  classical
  set q := Φ₀.facialDist x y
  set m := (q + 1) / 2
  have hstrong₀ : Φ₀.IsStrong := hpoly.isStrong
  obtain ⟨F_Ψ, _, hex_C⟩ := exists_layer_nonfacial_faces hxy Φ₀ hstrong₀ hq Ψ hstrong
  let G₀ := G.deleteEdges {s(x, y)}
  let ιHom : G₀ →g G := SimpleGraph.Hom.ofLE (G.deleteEdges_le {s(x, y)})
  let f : Fin m → Φ₀.Face := fun i ↦ (hex_C (2 * i.1) (by omega)).choose
  have hf_touch : ∀ i : Fin m, ∃ e ∈ Φ₀.faceEdges (f i), e ∈ Ψ.faceEdges F_Ψ :=
    fun i ↦ (hex_C (2 * i.1) (by omega)).choose_spec.1
  have hf_notfac : ∀ i : Fin m, ¬ Ψ.IsFacialCycle ((Φ₀.faceWalk (f i)).map ιHom) :=
    fun i ↦ (hex_C (2 * i.1) (by omega)).choose_spec.2.1
  have hf_layer : ∀ (i : Fin m) (w : V), w ∈ Φ₀.faceVertices (f i) →
      Φ₀.facialLayer x w = 2 * i.1 ∨ Φ₀.facialLayer x w = 2 * i.1 + 1 :=
    fun i ↦ (hex_C (2 * i.1) (by omega)).choose_spec.2.2
  let base : Fin m → V := fun i ↦ Φ₀.faceVertex (f i) ⟨0, Φ₀.sides_pos (f i)⟩
  let cyc : ∀ i : Fin m, G.Walk (base i) (base i) := fun i ↦ (Φ₀.faceWalk (f i)).map ιHom
  have hcyc_isCycle : ∀ i : Fin m, (cyc i).IsCycle := fun i ↦
    ((Φ₀.isStrong_iff_forall_isCycle.mp hstrong₀) (f i)).map (fun _ _ h ↦ h)
  have hsupp_eq : ∀ i : Fin m, {v : V | v ∈ (cyc i).support} = Φ₀.faceVertices (f i) := by
    intro i; ext v
    simp only [Set.mem_ofPred_eq, cyc, Walk.support_map, List.mem_map, ιHom, Hom.ofLE_apply,
      exists_eq_right, Φ₀.mem_support_faceWalk_iff]
  have hedges_eq : ∀ i : Fin m, {e : Sym2 V | e ∈ (cyc i).edges} = Φ₀.faceEdges (f i) := by
    intro i; ext e
    simp only [Set.mem_ofPred_eq, cyc, Walk.edges_map, List.mem_map]
    constructor
    · rintro ⟨e', he', rfl⟩
      have hid : Sym2.map (⇑ιHom) e' = e' := congrFun Sym2.map_id' e'
      rw [hid]; exact Φ₀.mem_edges_faceWalk_iff.mp he'
    · intro he; exact ⟨e, Φ₀.mem_edges_faceWalk_iff.mpr he, congrFun Sym2.map_id' e⟩
  have hdisj : Pairwise fun i j : Fin m ↦
      Disjoint {v | v ∈ (cyc i).support} {v | v ∈ (cyc j).support} := by
    intro i j hij
    rw [hsupp_eq i, hsupp_eq j, Set.disjoint_left]
    intro v hvi hvj
    rcases hf_layer i v hvi with h1 | h1 <;> rcases hf_layer j v hvj with h2 | h2 <;>
      exact hij (Fin.ext (by omega))
  have htouch : ∀ i : Fin m, ∃ e ∈ (cyc i).edges, e ∈ Ψ.faceEdges F_Ψ := fun i ↦ by
    obtain ⟨e, he1, he2⟩ := hf_touch i
    exact ⟨e, (Set.ext_iff.mp (hedges_eq i) e).mpr he1, he2⟩
  have hnonsep : ∀ i : Fin m, ¬ Ψ.IsSurfaceSeparating base cyc {i} := by
    intro i hsep
    let base1 : Unit → V := fun _ ↦ base i
    let cyc1 : ∀ u : Unit, G.Walk (base1 u) (base1 u) := fun _ ↦ cyc i
    have hV1 : cycleFamilyVertices base1 cyc1 Set.univ = Φ₀.faceVertices (f i) := by
      ext v
      simp only [mem_cycleFamilyVertices_iff, Set.mem_univ, true_and, cyc1]
      exact ⟨fun ⟨_, h⟩ ↦ (Set.ext_iff.mp (hsupp_eq i) v).mp h,
        fun h ↦ ⟨(), (Set.ext_iff.mp (hsupp_eq i) v).mpr h⟩⟩
    have hE1 : cycleFamilyEdges base1 cyc1 Set.univ = Φ₀.faceEdges (f i) := by
      ext e
      simp only [mem_cycleFamilyEdges_iff, Set.mem_univ, true_and, cyc1]
      exact ⟨fun ⟨_, h⟩ ↦ (Set.ext_iff.mp (hedges_eq i) e).mp h,
        fun h ↦ ⟨(), (Set.ext_iff.mp (hedges_eq i) e).mpr h⟩⟩
    have hnot_both : ¬ (x ∈ Φ₀.faceVertices (f i) ∧ y ∈ Φ₀.faceVertices (f i)) := by
      rintro ⟨hx, hy⟩
      have h1 := hf_layer i x hx; rw [Φ₀.facialLayer_self] at h1
      have h2 := hf_layer i y hy; rw [Φ₀.facialLayer_of_ne (G.ne_of_adj hxy).symm] at h2
      omega
    have hind_f := (Φ₀.isInducedCycleFace_iff (f i)).mp ((Φ₀.isPolyhedral_iff.mp hpoly) (f i)).1
    have hnonsep_f := (Φ₀.isNonseparatingFace_iff (f i)).mp ((Φ₀.isPolyhedral_iff.mp hpoly) (f i)).2
    have hind1 : G.IsInducedAndNonseparating base1 cyc1 := by
      rw [G.isInducedAndNonseparating_iff]
      refine ⟨?_, ?_⟩
      · intro u v hu hv huv
        rw [hV1] at hu hv; rw [hE1]
        have hne_xy : s(u, v) ≠ s(x, y) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnot_both ⟨hu, hv⟩
          · exact hnot_both ⟨hv, hu⟩
        obtain ⟨k1, hk1⟩ := Φ₀.mem_faceVertices_iff.mp hu
        obtain ⟨k2, hk2⟩ := Φ₀.mem_faceVertices_iff.mp hv
        have huv₀ : G₀.Adj (Φ₀.faceVertex (f i) k1) (Φ₀.faceVertex (f i) k2) := by
          rw [hk1, hk2]; exact deleteEdges_adj.mpr ⟨huv, hne_xy⟩
        have he_f := hind_f.2.2 k1 k2 huv₀
        rwa [hk1, hk2] at he_f
      · rw [hV1]
        intro u v
        obtain ⟨p⟩ := hnonsep_f u v
        exact ⟨p.map ({ toFun := id, map_rel' := fun h ↦ G.deleteEdges_le {s(x, y)} h } :
          (G₀.induce (Φ₀.faceVertices (f i))ᶜ) →g (G.induce (Φ₀.faceVertices (f i))ᶜ))⟩
    have hhom1 : Ψ.IsHomologicallyIndependent base1 cyc1 :=
      Ψ.isHomologicallyIndependent_of_induced_nonseparating (fun _ ↦ hcyc_isCycle i)
        (fun a b h ↦ (h (Subsingleton.elim a b)).elim) hind1 (fun _ ↦ hf_notfac i)
    obtain ⟨_, Ω, hΩ⟩ := (Ψ.isSurfaceSeparating_iff base cyc {i}).mp hsep
    have hE_eq : cycleFamilyEdges base cyc {i} = cycleFamilyEdges base1 cyc1 Set.univ := by
      ext e
      simp only [mem_cycleFamilyEdges_iff, Set.mem_singleton_iff, Set.mem_univ, true_and,
        exists_eq_left, cyc1]
      exact ⟨fun h ↦ ⟨(), h⟩, fun ⟨_, h⟩ ↦ h⟩
    exact (Ψ.isHomologicallyIndependent_iff base1 cyc1).mp hhom1 Set.univ
      ((Ψ.isSurfaceSeparating_iff base1 cyc1 Set.univ).mpr ⟨⟨(), trivial⟩, Ω, hE_eq ▸ hΩ⟩)
  have hbound := Ψ.card_le_two_sub_eulerChar_of_shared_face_nonseparating hcyc_isCycle hdisj
    F_Ψ htouch hnonsep
  simpa [Fintype.card_fin] using hbound

/-- **Polyhedral non-orientable strong-embedding genus bound**:
if `G.Adj x y` and `Φ₀` is a polyhedral embedding of `G - xy`, then every non-orientable strong
embedding `Ψ` of `G` has genus at least `(Φ₀.facialDist x y + 1) / 2`. -/
theorem genus_ge_of_isPolyhedral_not_isOrientable
    {x y : V} (hxy : G.Adj x y)
    (Φ₀ : (G.deleteEdges {s(x, y)}).SurfaceEmbedding.{u, w₁})
    (hpoly : Φ₀.IsPolyhedral)
    (Ψ : G.SurfaceEmbedding.{u, w₂}) (hstrong : Ψ.IsStrong) (hno : ¬ Ψ.IsOrientable) :
    (Φ₀.facialDist x y + 1) / 2 ≤ Ψ.genus := by
  by_cases hq : 2 ≤ Φ₀.facialDist x y
  · have h1 := half_facialDist_le_two_sub_eulerChar_of_isPolyhedral hxy Φ₀ hpoly hq Ψ hstrong
    have h2 := Ψ.eulerChar_eq_two_sub_genus hno
    omega
  · have h1 := Ψ.one_le_genus_of_not_isOrientable hno
    omega

/-- **Corollary**: under a polyhedral embedding `Φ₀` of `G - xy`, every non-orientable strong
embedding `Ψ` of `G` satisfies `Φ₀.facialDist x y / 3 ≤ Ψ.genus`. -/
theorem genus_ge_div_three_of_isPolyhedral_not_isOrientable
    {x y : V} (hxy : G.Adj x y)
    (Φ₀ : (G.deleteEdges {s(x, y)}).SurfaceEmbedding.{u, w₁})
    (hpoly : Φ₀.IsPolyhedral)
    (Ψ : G.SurfaceEmbedding.{u, w₂}) (hstrong : Ψ.IsStrong) (hno : ¬ Ψ.IsOrientable) :
    Φ₀.facialDist x y / 3 ≤ Ψ.genus := by
  have h := genus_ge_of_isPolyhedral_not_isOrientable hxy Φ₀ hpoly Ψ hstrong hno
  omega

/-- **Polyhedral orientable strong-embedding genus bound**:
if `G.Adj x y` and `Φ₀` is a polyhedral embedding of `G - xy` with `2 ≤ Φ₀.facialDist x y`, then
every orientable strong embedding `Ψ` of `G` has genus at least `(Φ₀.facialDist x y + 3) / 4`. -/
theorem genus_ge_of_isPolyhedral_isOrientable
    {x y : V} (hxy : G.Adj x y)
    (Φ₀ : (G.deleteEdges {s(x, y)}).SurfaceEmbedding.{u, w₁})
    (hpoly : Φ₀.IsPolyhedral) (hq : 2 ≤ Φ₀.facialDist x y)
    (Ψ : G.SurfaceEmbedding.{u, w₂}) (hstrong : Ψ.IsStrong) (ho : Ψ.IsOrientable) :
    (Φ₀.facialDist x y + 3) / 4 ≤ Ψ.genus := by
  have h1 := half_facialDist_le_two_sub_eulerChar_of_isPolyhedral hxy Φ₀ hpoly hq Ψ hstrong
  have h2 := Ψ.eulerChar_eq_two_sub_two_mul_genus ho
  omega

/-- Under plain polyhedrality `Φ₀.IsPolyhedral` alone, every strong embedding `Ψ` of `G`
(orientable or non-orientable) already satisfies the full bound `Φ₀.facialDist x y / 3 ≤ Ψ.genus`
whenever `Φ₀.facialDist x y ≤ 11`. -/
theorem genus_ge_div_three_of_isPolyhedral_of_le_eleven
    {x y : V} (hxy : G.Adj x y)
    (Φ₀ : (G.deleteEdges {s(x, y)}).SurfaceEmbedding.{u, w₁})
    (hpoly : Φ₀.IsPolyhedral) (hq : Φ₀.facialDist x y ≤ 11)
    (Ψ : G.SurfaceEmbedding.{u, w₂}) (hstrong : Ψ.IsStrong) :
    Φ₀.facialDist x y / 3 ≤ Ψ.genus := by
  by_cases ho : Ψ.IsOrientable
  · by_cases h2 : 2 ≤ Φ₀.facialDist x y
    · have := genus_ge_of_isPolyhedral_isOrientable hxy Φ₀ hpoly h2 Ψ hstrong ho; omega
    · omega
  · exact genus_ge_div_three_of_isPolyhedral_not_isOrientable hxy Φ₀ hpoly Ψ hstrong ho

end SimpleGraph.SurfaceEmbedding
