/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import PaperLib.Combinatorics.ExtremalGraphTheory.VertexBipancyclicity

/-!
# Edge-Transitive Bipartiteness and Cartesian Product Graph Symmetry

This module develops symmetry, bipartiteness, metric, regularity, and Hamiltonicity results for
simple graphs and their Cartesian (box) products `G □ H`:

* **Box-product automorphisms and isomorphism invariance of vertex- and edge-transitivity**:
  `SimpleGraph.boxProdAutomorphism`, `SimpleGraph.boxProdAutomorphism_def`,
  `SimpleGraph.boxProdAutomorphism_apply`, `SimpleGraph.boxProdAutomorphism_symm_apply`,
  `SimpleGraph.IsVertexTransitive.of_iso`, `SimpleGraph.Iso.isVertexTransitive_congr`,
  `SimpleGraph.IsEdgeTransitive.of_iso`, and `SimpleGraph.Iso.isEdgeTransitive_congr`.
* **Godsil--Royle Lemma 3.2.1 and non-edge-transitivity criteria**:
  `SimpleGraph.IsEdgeTransitive.isBipartite_of_not_isVertexTransitive`,
  `SimpleGraph.not_isEdgeTransitive_of_not_isVertexTransitive_of_not_isBipartite`, and
  `SimpleGraph.IsRegularOfDegree.not_isEdgeTransitive`, together with positive and
  hypothesis-sharpness witnesses
  `SimpleGraph.exists_isEdgeTransitive_not_isVertexTransitive_isBipartite` and
  `SimpleGraph.exists_isEdgeTransitive_not_isVertexTransitive_not_isBipartite`.
* **Cartesian box-product invariants**:
  `SimpleGraph.IsVertexTransitive.boxProd`, `SimpleGraph.isBipartite_boxProd`,
  `SimpleGraph.not_isBipartite_boxProd_left`, `SimpleGraph.not_isBipartite_boxProd_right`,
  `SimpleGraph.IsRegularOfDegree.boxProd`, `SimpleGraph.ediam_boxProd`,
  `SimpleGraph.diam_boxProd`, and `SimpleGraph.dist_boxProd_of_connected`.
* **Cartesian box-product Hamiltonicity**:
  `SimpleGraph.IsHamiltonian.of_iso`, `SimpleGraph.IsHamiltonian.boxProd_of_even_card_left`, and
  `SimpleGraph.IsHamiltonian.boxProd_of_even_card_right`.

## Main declarations

* `SimpleGraph.boxProdAutomorphism`, `SimpleGraph.boxProdAutomorphism_def`,
  `SimpleGraph.boxProdAutomorphism_apply`, `SimpleGraph.boxProdAutomorphism_symm_apply`
* `SimpleGraph.IsVertexTransitive.of_iso`, `SimpleGraph.Iso.isVertexTransitive_congr`,
  `SimpleGraph.IsEdgeTransitive.of_iso`, `SimpleGraph.Iso.isEdgeTransitive_congr`
* `SimpleGraph.IsEdgeTransitive.isBipartite_of_not_isVertexTransitive`,
  `SimpleGraph.not_isEdgeTransitive_of_not_isVertexTransitive_of_not_isBipartite`, and
  `SimpleGraph.IsRegularOfDegree.not_isEdgeTransitive`
* `SimpleGraph.exists_isEdgeTransitive_not_isVertexTransitive_isBipartite`,
  `SimpleGraph.exists_isEdgeTransitive_not_isVertexTransitive_not_isBipartite`
* `SimpleGraph.IsVertexTransitive.boxProd`, `SimpleGraph.isBipartite_boxProd`,
  `SimpleGraph.not_isBipartite_boxProd_left`, `SimpleGraph.not_isBipartite_boxProd_right`,
  `SimpleGraph.IsRegularOfDegree.boxProd`, `SimpleGraph.ediam_boxProd`,
  `SimpleGraph.diam_boxProd`, `SimpleGraph.dist_boxProd_of_connected`
* `SimpleGraph.IsHamiltonian.of_iso`, `SimpleGraph.IsHamiltonian.boxProd_of_even_card_left`,
  `SimpleGraph.IsHamiltonian.boxProd_of_even_card_right`
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Box-Product Automorphisms and Symmetry Invariance -/

section Automorphisms

/-- Product automorphism of `G □ H` induced by automorphisms `φ` of `G` and `ψ` of `H`. -/
def boxProdAutomorphism {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (φ : G ≃g G) (ψ : H ≃g H) : G □ H ≃g G □ H where
  toEquiv := φ.toEquiv.prodCongr ψ.toEquiv
  map_rel_iff' {x y} := by
    simp [boxProd_adj, φ.map_adj_iff, ψ.map_adj_iff]

/-- Definitional characterization of the underlying bijection of `boxProdAutomorphism`. -/
theorem boxProdAutomorphism_def {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (φ : G ≃g G) (ψ : H ≃g H) :
    (boxProdAutomorphism φ ψ).toEquiv = φ.toEquiv.prodCongr ψ.toEquiv := rfl

/-- Forward evaluation of `boxProdAutomorphism`. -/
@[simp, grind =]
theorem boxProdAutomorphism_apply {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (φ : G ≃g G) (ψ : H ≃g H) (x : α × β) :
    boxProdAutomorphism φ ψ x = (φ x.1, ψ x.2) := rfl

/-- Inverse evaluation of `boxProdAutomorphism`. -/
@[simp, grind =]
theorem boxProdAutomorphism_symm_apply {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (φ : G ≃g G) (ψ : H ≃g H) (y : α × β) :
    (boxProdAutomorphism φ ψ).symm y = (φ.symm y.1, ψ.symm y.2) := rfl

/-- Vertex-transitivity transfers forward along a graph isomorphism `e : G ≃g H`. -/
theorem IsVertexTransitive.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : G.IsVertexTransitive) : H.IsVertexTransitive := by
  intro u v
  obtain ⟨φ, hφ⟩ := h (e.symm u) (e.symm v)
  exact ⟨(e.symm.trans φ).trans e, by simp [hφ]⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsVertexTransitive`. -/
theorem Iso.isVertexTransitive_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsVertexTransitive ↔ H.IsVertexTransitive :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Edge-transitivity transfers forward along a graph isomorphism `e : G ≃g H`. -/
theorem IsEdgeTransitive.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : G.IsEdgeTransitive) : H.IsEdgeTransitive := by
  intro u₁ v₁ u₂ v₂ h₁ h₂
  obtain ⟨σ, hσ⟩ := h (e.symm.map_adj_iff.mpr h₁) (e.symm.map_adj_iff.mpr h₂)
  refine ⟨(e.symm.trans σ).trans e, ?_⟩
  have hmap := congrArg (Sym2.map e) hσ
  simpa [Sym2.map_mk] using hmap

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsEdgeTransitive`. -/
theorem Iso.isEdgeTransitive_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsEdgeTransitive ↔ H.IsEdgeTransitive :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

end Automorphisms

/-! ### 2. Godsil--Royle Lemma 3.2.1 and Non-Edge-Transitivity Criteria -/

section EdgeTransitiveBipartite

/-- **Godsil--Royle Lemma 3.2.1**: an edge-transitive simple graph with no isolated vertices that
is not vertex-transitive must be bipartite. -/
theorem IsEdgeTransitive.isBipartite_of_not_isVertexTransitive {V : Type*} {G : SimpleGraph V}
    (het : G.IsEdgeTransitive) (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w)
    (hnvt : ¬ G.IsVertexTransitive) : G.IsBipartite := by
  have hne : Nonempty V := by
    by_contra hem
    rw [not_nonempty_iff] at hem
    exact hnvt fun u ↦ isEmptyElim u
  obtain ⟨u₀⟩ := hne
  obtain ⟨w₀, hw₀⟩ := hnoiso u₀
  let S : Set V := { x : V | ∃ φ : G ≃g G, φ u₀ = x }
  have hnot_all : ¬ ∀ z : V, z ∈ S := by
    intro hall
    apply hnvt
    intro a b
    obtain ⟨α, hα⟩ := hall a
    obtain ⟨β, hβ⟩ := hall b
    refine ⟨α.symm.trans β, ?_⟩
    simp [← hα, hβ]
  have hedge_hit : ∀ {x y : V}, G.Adj x y → x ∈ S ∨ y ∈ S := by
    intro x y hxy
    obtain ⟨σ, hσ⟩ := het hw₀ hxy
    rcases Sym2.eq_iff.mp hσ with ⟨hx, _⟩ | ⟨hy, _⟩
    · exact Or.inl ⟨σ, hx⟩
    · exact Or.inr ⟨σ, hy⟩
  have hnot_both : ∀ {x y : V}, G.Adj x y → ¬ (x ∈ S ∧ y ∈ S) := by
    intro x y hxy ⟨⟨φx, hφx⟩, ⟨φy, hφy⟩⟩
    apply hnot_all
    intro z
    obtain ⟨z', hz'⟩ := hnoiso z
    obtain ⟨τ, hτ⟩ := het hxy hz'
    rcases Sym2.eq_iff.mp hτ with ⟨hzx, _⟩ | ⟨_, hzy⟩
    · exact ⟨φx.trans τ, by simp [hφx, hzx]⟩
    · exact ⟨φy.trans τ, by simp [hφy, hzy]⟩
  have hbip : G.IsBipartiteWith S Sᶜ := by
    refine ⟨disjoint_compl_right, fun x y hxy ↦ ?_⟩
    rcases hedge_hit hxy with hx | hy
    · refine Or.inl ⟨hx, fun hy ↦ hnot_both hxy ⟨hx, hy⟩⟩
    · by_cases hx : x ∈ S
      · exact (hnot_both hxy ⟨hx, hy⟩).elim
      · exact Or.inr ⟨hx, hy⟩
  exact hbip.isBipartite

/-- Contrapositive of Godsil--Royle Lemma 3.2.1: a simple graph with no isolated vertices that is
neither vertex-transitive nor bipartite cannot be edge-transitive. -/
theorem not_isEdgeTransitive_of_not_isVertexTransitive_of_not_isBipartite
    {V : Type*} {G : SimpleGraph V} (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w)
    (hnvt : ¬ G.IsVertexTransitive) (hnbip : ¬ G.IsBipartite) : ¬ G.IsEdgeTransitive :=
  fun het ↦ hnbip (het.isBipartite_of_not_isVertexTransitive hnoiso hnvt)

/-- Regularity criterion for non-edge-transitivity: a `d`-regular graph with `d > 0` that is
neither vertex-transitive nor bipartite is not edge-transitive. -/
theorem IsRegularOfDegree.not_isEdgeTransitive
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d)
    (hreg : G.IsRegularOfDegree d) (hnvt : ¬ G.IsVertexTransitive) (hnbip : ¬ G.IsBipartite) :
    ¬ G.IsEdgeTransitive := by
  refine not_isEdgeTransitive_of_not_isVertexTransitive_of_not_isBipartite (fun v ↦ ?_) hnvt hnbip
  have hpos : 0 < (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree, hreg v]
    exact hd
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  exact ⟨w, (G.mem_neighborFinset v w).mp hw⟩

/-- Positive witness for Godsil--Royle Lemma 3.2.1: `pathGraph 3` on `Fin 3` has no isolated
vertices, is edge-transitive, is not vertex-transitive, and is bipartite. -/
theorem exists_isEdgeTransitive_not_isVertexTransitive_isBipartite :
    ∃ G : SimpleGraph (Fin 3),
      (∀ v, ∃ w, G.Adj v w) ∧ G.IsEdgeTransitive ∧ ¬ G.IsVertexTransitive ∧ G.IsBipartite := by
  refine ⟨pathGraph 3, ?_, ?_, ?_, IsBipartite.pathGraph 3⟩
  · intro v
    fin_cases v
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  · let τ : pathGraph 3 ≃g pathGraph 3 :=
      { toEquiv := Equiv.swap (0 : Fin 3) 2
        map_rel_iff' := by decide }
    intro u₁ v₁ u₂ v₂ h₁ h₂
    fin_cases u₁ <;> fin_cases v₁ <;> fin_cases u₂ <;> fin_cases v₂ <;>
      first
      | contradiction
      | exact ⟨Iso.refl, by decide⟩
      | exact ⟨τ, by decide⟩
  · intro hvt
    obtain ⟨φ, hφ⟩ := hvt 0 1
    have hdeg := φ.degree_eq 0
    rw [hφ] at hdeg
    have h0 : (pathGraph 3).degree 0 = 1 := by decide
    have h1 : (pathGraph 3).degree 1 = 2 := by decide
    omega

/-- Sharpness witness for the no-isolated-vertex hypothesis in Godsil--Royle Lemma 3.2.1: the
disjoint union `K₃ ⊔ K₁` on `Fin 4` is edge-transitive, not vertex-transitive, and not bipartite.
-/
theorem exists_isEdgeTransitive_not_isVertexTransitive_not_isBipartite :
    ∃ G : SimpleGraph (Fin 4), G.IsEdgeTransitive ∧ ¬ G.IsVertexTransitive ∧ ¬ G.IsBipartite := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun i j ↦ i ≠ j ∧ i ≠ 3 ∧ j ≠ 3
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  refine ⟨G, ?_, ?_, ?_⟩
  · intro u₁ v₁ u₂ v₂ h₁ h₂
    have hne1 : u₁ ≠ v₁ := h₁.1
    have hne2 : u₂ ≠ v₂ := h₂.1
    have hu1 : u₁ ≠ 3 := h₁.2.1
    have hv1 : v₁ ≠ 3 := h₁.2.2
    have hu2 : u₂ ≠ 3 := h₂.2.1
    have hv2 : v₂ ≠ 3 := h₂.2.2
    let σ₁ : Equiv.Perm (Fin 4) := Equiv.swap u₁ u₂
    let σ : Equiv.Perm (Fin 4) := Equiv.swap (σ₁ v₁) v₂ * σ₁
    have hσ₁_three : σ₁ 3 = 3 := Equiv.swap_apply_of_ne_of_ne hu1.symm hu2.symm
    have hσ₁_v1_ne_3 : σ₁ v₁ ≠ 3 := fun h ↦ by
      rw [← hσ₁_three] at h
      exact hv1 (σ₁.injective h)
    have hσ_three : σ 3 = 3 := by
      change Equiv.swap (σ₁ v₁) v₂ (σ₁ 3) = 3
      rw [hσ₁_three, Equiv.swap_apply_of_ne_of_ne hσ₁_v1_ne_3.symm hv2.symm]
    have hσu : σ u₁ = u₂ := by
      change Equiv.swap (σ₁ v₁) v₂ (σ₁ u₁) = u₂
      have h1 : σ₁ u₁ = u₂ := Equiv.swap_apply_left u₁ u₂
      rw [h1, Equiv.swap_apply_of_ne_of_ne (by rw [← h1]; exact σ₁.injective.ne hne1) hne2]
    have hσv : σ v₁ = v₂ := Equiv.swap_apply_left _ _
    refine ⟨{ toEquiv := σ, map_rel_iff' := fun {a b} ↦ ?_ }, ?_⟩
    · simp only [G, σ.injective.ne_iff]
      have ha_iff : σ a ≠ 3 ↔ a ≠ 3 := by
        rw [ne_eq, ne_eq, not_iff_not, ← hσ_three, σ.injective.eq_iff, hσ_three]
      have hb_iff : σ b ≠ 3 ↔ b ≠ 3 := by
        rw [ne_eq, ne_eq, not_iff_not, ← hσ_three, σ.injective.eq_iff, hσ_three]
      rw [ha_iff, hb_iff]
    · change s(σ u₁, σ v₁) = s(u₂, v₂)
      rw [hσu, hσv]
  · intro hvt
    obtain ⟨φ, hφ⟩ := hvt 0 3
    have h01 : G.Adj 0 1 := ⟨by decide, by decide, by decide⟩
    have h3 : G.Adj (φ 0) (φ 1) := φ.map_adj_iff.mpr h01
    rw [hφ] at h3
    exact h3.2.1 rfl
  · rintro ⟨c⟩
    have h01 : c 0 ≠ c 1 := c.valid ⟨by decide, by decide, by decide⟩
    have h02 : c 0 ≠ c 2 := c.valid ⟨by decide, by decide, by decide⟩
    have h12 : c 1 ≠ c 2 := c.valid ⟨by decide, by decide, by decide⟩
    omega

end EdgeTransitiveBipartite

/-! ### 3. Cartesian Box-Product Invariants -/

section BoxProdInvariants

theorem isBipartite_boxProd {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (hG : G.IsBipartite) (hH : H.IsBipartite) : (G □ H).IsBipartite := by
  obtain ⟨cG⟩ := hG
  obtain ⟨cH⟩ := hH
  refine ⟨Coloring.mk (fun x ↦ cG x.1 + cH x.2) ?_⟩
  intro x y hxy
  rw [boxProd_adj] at hxy
  rcases hxy with ⟨hGxy, hy⟩ | ⟨hHxy, hx⟩
  · intro h
    rw [hy] at h
    exact cG.valid hGxy (add_right_cancel h)
  · intro h
    rw [hx] at h
    exact cH.valid hHxy (add_left_cancel h)

/-- If the left factor `G` is not bipartite and `β` is nonempty, then `G □ H` is not bipartite. -/
theorem not_isBipartite_boxProd_left' {α β : Type*} [Nonempty β]
    {G : SimpleGraph α} {H : SimpleGraph β} (hG : ¬ G.IsBipartite) :
    ¬ (G □ H).IsBipartite := by
  intro hGH
  obtain ⟨b⟩ := ‹Nonempty β›
  exact hG (hGH.of_hom (G.boxProdLeft H b).toHom)

/-- If the right factor `H` is not bipartite and `α` is nonempty, then `G □ H` is not bipartite.
-/
private theorem not_isBipartite_boxProd_right {α β : Type*} [Nonempty α]
    {G : SimpleGraph α} {H : SimpleGraph β} (hH : ¬ H.IsBipartite) :
    ¬ (G □ H).IsBipartite := by
  intro hGH
  obtain ⟨a⟩ := ‹Nonempty α›
  exact hH (hGH.of_hom (G.boxProdRight H a).toHom)

/-- The Cartesian box product of a `d₁`-regular graph and a `d₂`-regular graph is
`(d₁ + d₂)`-regular. -/
theorem IsRegularOfDegree.boxProd' {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {d₁ d₂ : ℕ} (hG : G.IsRegularOfDegree d₁) (hH : H.IsRegularOfDegree d₂) :
    (G □ H).IsRegularOfDegree (d₁ + d₂) := by
  intro x
  rw [degree_boxProd, hG x.1, hH x.2]

/-- Extended diameter of a Cartesian box product of nonempty graphs equals the sum of extended
diameters: `(G □ H).ediam = G.ediam + H.ediam`. -/
theorem ediam_boxProd' {α β : Type*} [Nonempty α] [Nonempty β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    (G □ H).ediam = G.ediam + H.ediam := by
  apply le_antisymm
  · refine ediam_le_of_edist_le fun x y ↦ ?_
    rw [edist_boxProd]
    exact add_le_add edist_le_ediam edist_le_ediam
  · by_cases hG : G.ediam = ⊤
    · obtain ⟨b⟩ := ‹Nonempty β›
      have htop : (G □ H).ediam = ⊤ := by
        rw [eq_top_iff, ← hG, ediam_def]
        refine iSup_le fun p ↦ ?_
        calc
          G.edist p.1 p.2 = G.edist p.1 p.2 + H.edist b b := by simp
          _ = (G □ H).edist (p.1, b) (p.2, b) := (edist_boxProd (p.1, b) (p.2, b)).symm
          _ ≤ (G □ H).ediam := edist_le_ediam
      rw [htop, hG, top_add]
    · by_cases hH : H.ediam = ⊤
      · obtain ⟨a⟩ := ‹Nonempty α›
        have htop : (G □ H).ediam = ⊤ := by
          rw [eq_top_iff, ← hH, ediam_def]
          refine iSup_le fun q ↦ ?_
          calc
            H.edist q.1 q.2 = G.edist a a + H.edist q.1 q.2 := by simp
            _ = (G □ H).edist (a, q.1) (a, q.2) := (edist_boxProd (a, q.1) (a, q.2)).symm
            _ ≤ (G □ H).ediam := edist_le_ediam
        rw [htop, hH, add_top]
      · obtain ⟨a₁, a₂, ha⟩ := exists_edist_eq_ediam_of_ne_top hG
        obtain ⟨b₁, b₂, hb⟩ := exists_edist_eq_ediam_of_ne_top hH
        calc
          G.ediam + H.ediam = G.edist a₁ a₂ + H.edist b₁ b₂ := by rw [ha, hb]
          _ = (G □ H).edist (a₁, b₁) (a₂, b₂) := (edist_boxProd (a₁, b₁) (a₂, b₂)).symm
          _ ≤ (G □ H).ediam := edist_le_ediam

/-- Diameter of a Cartesian box product of nonempty graphs with finite extended diameters equals
the sum of diameters: `(G □ H).diam = G.diam + H.diam`. -/
theorem diam_boxProd' {α β : Type*} [Nonempty α] [Nonempty β]
    {G : SimpleGraph α} {H : SimpleGraph β} (hG : G.ediam ≠ ⊤) (hH : H.ediam ≠ ⊤) :
    (G □ H).diam = G.diam + H.diam := by
  simp only [diam, ediam_boxProd']
  exact ENat.toNat_add hG hH

/-- Graph distance in the Cartesian box product of connected graphs is additive:
`(G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2`. -/
theorem dist_boxProd_of_connected' {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (hG : G.Connected) (hH : H.Connected) (x y : α × β) :
    (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 := by
  simp only [dist, edist_boxProd]
  exact ENat.toNat_add (edist_ne_top_iff_reachable.mpr (hG x.1 y.1))
    (edist_ne_top_iff_reachable.mpr (hH x.2 y.2))

end BoxProdInvariants

/-! ### 4. Cartesian Box-Product Hamiltonicity -/

section BoxProdHamiltonian

/-- Hamiltonicity transfers forward along a graph isomorphism `e : G ≃g H`. -/
theorem IsHamiltonian.of_iso {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) (hG : G.IsHamiltonian) : H.IsHamiltonian := by
  intro hcard
  have hcard' : Fintype.card α ≠ 1 := by rwa [e.card_eq]
  obtain ⟨a, p, hp⟩ := hG hcard'
  exact ⟨e a, p.map e.toHom, hp.map e.bijective⟩

private def Copy.boxProd' {α₁ α₂ β₁ β₂ : Type*}
    {G₁ : SimpleGraph α₁} {G₂ : SimpleGraph α₂} {H₁ : SimpleGraph β₁} {H₂ : SimpleGraph β₂}
    (f : Copy G₁ G₂) (g : Copy H₁ H₂) : Copy (G₁ □ H₁) (G₂ □ H₂) where
  toHom :=
    { toFun := fun x ↦ (f x.1, g x.2)
      map_rel' := by
        intro x y h
        rw [boxProd_adj] at h ⊢
        rcases h with ⟨hG, hy⟩ | ⟨hH, hx⟩
        · exact Or.inl ⟨f.toHom.map_adj hG, congrArg g hy⟩
        · exact Or.inr ⟨g.toHom.map_adj hH, congrArg f hx⟩ }
  injective' x y h := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    exact Prod.ext (f.injective h1) (g.injective h2)

private def cycleGraphIsoOfEq {m n : ℕ} (h : m = n) : cycleGraph m ≃g cycleGraph n :=
  h ▸ Iso.refl

private lemma snake_cycleGraph_isContained_boxProd {m r : ℕ} (hm : 2 ≤ m) (hr : 3 ≤ r) :
    cycleGraph (2 * m * r) ⊑ cycleGraph (2 * m) □ cycleGraph r := by
  have hm2 : 0 < 2 * m := by omega
  have hrpos : 0 < r := by omega
  have hNpos : 0 < 2 * m * r := Nat.mul_pos hm2 hrpos
  have : NeZero (2 * m * r) := ⟨hNpos.ne'⟩
  have hN_gt1 : 1 < 2 * m * r := by nlinarith
  let f : Fin (2 * m * r) → Fin (2 * m) × Fin r := fun t ↦
    (⟨t.1 / r, Nat.div_lt_of_lt_mul (by linarith [t.2])⟩,
     ⟨if (t.1 / r) % 2 = 0 then t.1 % r else r - 1 - t.1 % r, by
       split_ifs
       · exact Nat.mod_lt _ hrpos
       · omega⟩)
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ h
    have hq : t₁.1 / r = t₂.1 / r := congrArg (fun p ↦ p.1.1) h
    have hs : (if (t₁.1 / r) % 2 = 0 then t₁.1 % r else r - 1 - t₁.1 % r) =
        (if (t₂.1 / r) % 2 = 0 then t₂.1 % r else r - 1 - t₂.1 % r) :=
      congrArg (fun p ↦ p.2.1) h
    rw [hq] at hs
    have hmod1 : t₁.1 % r < r := Nat.mod_lt _ hrpos
    have hmod2 : t₂.1 % r < r := Nat.mod_lt _ hrpos
    have hmod : t₁.1 % r = t₂.1 % r := by split_ifs at hs <;> omega
    apply Fin.ext
    calc
      t₁.1 = r * (t₁.1 / r) + t₁.1 % r := (Nat.div_add_mod t₁.1 r).symm
      _ = r * (t₂.1 / r) + t₂.1 % r := by rw [hq, hmod]
      _ = t₂.1 := Nat.div_add_mod t₂.1 r
  have h1_val : (1 : Fin (2 * m * r)).1 = 1 := by
    change 1 % (2 * m * r) = 1
    exact Nat.mod_eq_of_lt hN_gt1
  have hadj_succ : ∀ t : Fin (2 * m * r),
      (cycleGraph (2 * m) □ cycleGraph r).Adj (f t) (f (t + 1)) := by
    intro t
    have ht : t.1 < 2 * m * r := t.2
    have hq_lt : t.1 / r < 2 * m := Nat.div_lt_of_lt_mul (by linarith)
    have hj_lt : t.1 % r < r := Nat.mod_lt _ hrpos
    have hdiv_mod : r * (t.1 / r) + t.1 % r = t.1 := Nat.div_add_mod t.1 r
    by_cases hrow : t.1 % r + 1 < r
    · have ht1 : t.1 + 1 < 2 * m * r := by
        calc
          t.1 + 1 = r * (t.1 / r) + (t.1 % r + 1) := by omega
          _ < r * (t.1 / r) + r := by omega
          _ = r * (t.1 / r + 1) := by ring
          _ ≤ r * (2 * m) := Nat.mul_le_mul_left r (by omega)
          _ = 2 * m * r := Nat.mul_comm r (2 * m)
      have hsucc : (t + 1).1 = t.1 + 1 := by
        rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt ht1]
      have hdiv_succ : (t + 1).1 / r = t.1 / r := by
        rw [hsucc, show t.1 + 1 = (t.1 % r + 1) + r * (t.1 / r) by omega,
          Nat.add_mul_div_left _ _ hrpos, Nat.div_eq_of_lt hrow, zero_add]
      have hmod_succ : (t + 1).1 % r = t.1 % r + 1 := by
        rw [hsucc, show t.1 + 1 = (t.1 % r + 1) + r * (t.1 / r) by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrow]
      rw [boxProd_adj]
      refine Or.inr ⟨?_, Fin.ext (by simp [f, hdiv_succ])⟩
      rw [cycleGraph_adj']
      simp only [f, hdiv_succ, hmod_succ]
      by_cases heven : (t.1 / r) % 2 = 0
      · simp only [heven, ↓reduceIte]
        right
        rw [Fin.coe_sub_iff_le.mpr (Fin.mk_le_mk.mpr (by omega))]
        dsimp
        omega
      · simp only [heven, ↓reduceIte]
        left
        rw [Fin.coe_sub_iff_le.mpr (Fin.mk_le_mk.mpr (by omega))]
        dsimp
        omega
    · have hj_eq : t.1 % r = r - 1 := by omega
      by_cases hlast_row : t.1 / r + 1 < 2 * m
      · have ht1 : t.1 + 1 = r * (t.1 / r + 1) := by
          calc
            t.1 + 1 = r * (t.1 / r) + t.1 % r + 1 := by rw [hdiv_mod]
            _ = r * (t.1 / r) + (r - 1 + 1) := by rw [hj_eq, add_assoc]
            _ = r * (t.1 / r) + r := by rw [Nat.sub_add_cancel (by omega)]
            _ = r * (t.1 / r + 1) := by ring
        have hlt_N : t.1 + 1 < 2 * m * r := by
          rw [ht1]
          calc
            r * (t.1 / r + 1) < r * (2 * m) := Nat.mul_lt_mul_of_pos_left hlast_row hrpos
            _ = 2 * m * r := Nat.mul_comm r (2 * m)
        have hsucc : (t + 1).1 = t.1 + 1 := by
          rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt hlt_N]
        have hdiv_succ : (t + 1).1 / r = t.1 / r + 1 := by
          rw [hsucc, ht1, Nat.mul_div_right _ hrpos]
        have hmod_succ : (t + 1).1 % r = 0 := by
          rw [hsucc, ht1, Nat.mul_mod_right]
        rw [boxProd_adj]
        refine Or.inl ⟨?_, Fin.ext ?_⟩
        · rw [cycleGraph_adj']
          right
          simp only [f, hdiv_succ]
          rw [Fin.coe_sub_iff_le.mpr (Fin.mk_le_mk.mpr (by omega))]
          dsimp
          omega
        · simp only [f, hdiv_succ, hmod_succ, hj_eq]
          by_cases heven : (t.1 / r) % 2 = 0
          · have hodd : (t.1 / r + 1) % 2 ≠ 0 := by omega
            simp [heven, hodd]
          · have heven' : (t.1 / r + 1) % 2 = 0 := by omega
            simp [heven, heven']
      · have hq_eq : t.1 / r = 2 * m - 1 := by omega
        have ht1 : t.1 + 1 = 2 * m * r := by
          calc
            t.1 + 1 = r * (t.1 / r) + t.1 % r + 1 := by rw [hdiv_mod]
            _ = r * (2 * m - 1) + (r - 1 + 1) := by rw [hq_eq, hj_eq, add_assoc]
            _ = r * (2 * m - 1) + r * 1 := by rw [Nat.sub_add_cancel (by omega), mul_one]
            _ = r * (2 * m - 1 + 1) := (Nat.mul_add r (2 * m - 1) 1).symm
            _ = r * (2 * m) := by rw [Nat.sub_add_cancel (by omega)]
            _ = 2 * m * r := Nat.mul_comm r (2 * m)
        have hsucc : (t + 1).1 = 0 := by
          rw [Fin.val_add, h1_val, ht1, Nat.mod_self]
        have hdiv_succ : (t + 1).1 / r = 0 := by rw [hsucc, Nat.zero_div]
        have hmod_succ : (t + 1).1 % r = 0 := by rw [hsucc, Nat.zero_mod]
        rw [boxProd_adj]
        refine Or.inl ⟨?_, Fin.ext ?_⟩
        · rw [cycleGraph_adj']
          right
          simp only [f, hdiv_succ, hq_eq]
          rw [Fin.coe_sub_iff_lt.mpr (Fin.mk_lt_mk.mpr (by omega))]
          dsimp
          omega
        · simp only [f, hdiv_succ, hmod_succ, hq_eq, hj_eq]
          have hodd : (2 * m - 1) % 2 ≠ 0 := by omega
          simp [hodd]
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro u v huv
  rw [cycleGraph_adj'] at huv
  rcases huv with huv | hvu
  · have hu : u = v + 1 := by
      apply Fin.ext
      rcases Nat.lt_or_ge u.1 v.1 with hlt | hle
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at huv
        have hv1 : v.1 + 1 = 2 * m * r := by omega
        rw [Fin.val_add, h1_val, hv1, Nat.mod_self]
        omega
      · rw [Fin.sub_val_of_le (Fin.le_def.mpr hle)] at huv
        have hv1 : v.1 + 1 < 2 * m * r := by omega
        rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt hv1]
        omega
    rw [hu]
    exact (hadj_succ v).symm
  · have hv : v = u + 1 := by
      apply Fin.ext
      rcases Nat.lt_or_ge v.1 u.1 with hlt | hle
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at hvu
        have hu1 : u.1 + 1 = 2 * m * r := by omega
        rw [Fin.val_add, h1_val, hu1, Nat.mod_self]
        omega
      · rw [Fin.sub_val_of_le (Fin.le_def.mpr hle)] at hvu
        have hu1 : u.1 + 1 < 2 * m * r := by omega
        rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt hu1]
        omega
    rw [hv]
    exact hadj_succ u

/-- If `G` and `H` are finite Hamiltonian graphs and `Fintype.card α` is even, then `G □ H` is
Hamiltonian. -/
theorem IsHamiltonian.boxProd_of_even_card_left {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {G : SimpleGraph α} {H : SimpleGraph β}
    (hG : G.IsHamiltonian) (hH : H.IsHamiltonian) (heven : Even (Fintype.card α)) :
    (G □ H).IsHamiltonian := by
  have : Nonempty α := hG.nonempty
  have : Nonempty β := hH.nonempty
  have hα_ne0 : Fintype.card α ≠ 0 := Fintype.card_ne_zero
  have hα_ne2 : Fintype.card α ≠ 2 := fun h2 ↦ not_isHamiltonian_of_card_eq_two h2 hG
  obtain ⟨m, hm_eq⟩ := heven
  have hm2 : 2 ≤ m := by omega
  have hcard_α : Fintype.card α = 2 * m := by omega
  have hβ_ne0 : Fintype.card β ≠ 0 := Fintype.card_ne_zero
  by_cases hβ1 : Fintype.card β = 1
  · obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hβ1
    let e : G ≃g G □ H :=
      { toFun := fun a ↦ (a, default)
        invFun := fun x ↦ x.1
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ Prod.ext rfl (Subsingleton.elim default x.2)
        map_rel_iff' := by simp }
    exact hG.of_iso e
  · have hβ_ne2 : Fintype.card β ≠ 2 := fun h2 ↦ not_isHamiltonian_of_card_eq_two h2 hH
    have hr3 : 3 ≤ Fintype.card β := by omega
    have hα3 : 3 ≤ Fintype.card α := by omega
    have hprod3 : 3 ≤ Fintype.card (α × β) := by
      rw [Fintype.card_prod, hcard_α]
      nlinarith
    obtain ⟨fG⟩ := (isHamiltonian_iff_cycleGraph_isContained hα3).mp hG
    obtain ⟨fH⟩ := (isHamiltonian_iff_cycleGraph_isContained hr3).mp hH
    have fG' : Copy (cycleGraph (2 * m)) G :=
      fG.comp (cycleGraphIsoOfEq hcard_α.symm).toCopy
    have hprod_cont : cycleGraph (2 * m * Fintype.card β) ⊑ G □ H :=
      (snake_cycleGraph_isContained_boxProd hm2 hr3).trans ⟨Copy.boxProd' fG' fH⟩
    have hcard_prod : Fintype.card (α × β) = 2 * m * Fintype.card β := by
      rw [Fintype.card_prod, hcard_α]
    rw [isHamiltonian_iff_cycleGraph_isContained hprod3]
    exact IsContained.trans ⟨(cycleGraphIsoOfEq hcard_prod).toCopy⟩ hprod_cont

/-- If `G` and `H` are finite Hamiltonian graphs and `Fintype.card β` is even, then `G □ H` is
Hamiltonian. -/
theorem IsHamiltonian.boxProd_of_even_card_right {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {G : SimpleGraph α} {H : SimpleGraph β}
    (hG : G.IsHamiltonian) (hH : H.IsHamiltonian) (heven : Even (Fintype.card β)) :
    (G □ H).IsHamiltonian :=
  (hH.boxProd_of_even_card_left hG heven).of_iso (boxProdComm H G)

end BoxProdHamiltonian

end SimpleGraph
