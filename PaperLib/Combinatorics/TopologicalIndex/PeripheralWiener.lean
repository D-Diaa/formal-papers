/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
public import PaperLib.Combinatorics.WienerIndex.EdgeCut
public import PaperLib.Combinatorics.VertexSpan.BridgeMetric

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Graph Peripheries, Peripheral and Terminal Wiener Indices, and Tree Cut Formulas

Metric theory of graph peripheries and peripheral graphs, Cartesian box-product distances,
eccentricities, and peripheries, the complement diameter bound for graphs of diameter at least `4`,
the peripheral and terminal Wiener indices (along with canonical finite-sum bridges to
`SimpleGraph.wienerIndex` and `SimpleGraph.leafSet`), the Narayankar–Lokesh bounds and box-product
formulas, and tree edge-cut decompositions on simple graphs `G : SimpleGraph V`.

All results are proved under standard Lean axioms.

## Main declarations

- **Periphery & peripheral graphs**: `SimpleGraph.periphery`, `SimpleGraph.peripheryFinset`,
  `SimpleGraph.IsPeripheralGraph`, `SimpleGraph.periphery_nonempty`,
  `SimpleGraph.mem_periphery_of_dist_eq_diam`, `SimpleGraph.two_le_ncard_periphery`,
  `SimpleGraph.dist_le_diam_sub_one_of_notMem_periphery`,
  `SimpleGraph.periphery_eq_univ_iff_radius_eq_ediam`,
  `SimpleGraph.isPeripheralGraph_iff_center_eq_univ`,
  `SimpleGraph.isPeripheralGraph_iff_card_peripheryFinset_eq`.
- **Box-product metrics & complement diameter**: `SimpleGraph.dist_boxProd_of_connected`,
  `SimpleGraph.eccent_boxProd`, `SimpleGraph.ediam_boxProd`, `SimpleGraph.diam_boxProd`,
  `SimpleGraph.Connected.diam_boxProd`, `SimpleGraph.periphery_boxProd`,
  `SimpleGraph.peripheryFinset_boxProd`, `SimpleGraph.card_peripheryFinset_boxProd`,
  `SimpleGraph.eccent_piBoxProd_eq_sum`, `SimpleGraph.eccent_piBoxProd`,
  `SimpleGraph.periphery_piBoxProd`, `SimpleGraph.edist_compl_le_two_of_four_le_diam`,
  `SimpleGraph.connected_compl_of_four_le_diam`, `SimpleGraph.ediam_compl_le_two_of_four_le_diam`,
  `SimpleGraph.diam_compl_le_two_of_four_le_diam`.
- **Peripheral & terminal Wiener indices and canonical bridges**:
  `SimpleGraph.peripheralDistanceNumber`, `SimpleGraph.peripheralWienerIndex`,
  `SimpleGraph.terminalWienerIndex`, `SimpleGraph.wienerIndex_eq_sum_powersetCard_two`,
  `SimpleGraph.top_wienerIndex`, `SimpleGraph.peripheralWienerIndex_bounds_of_wienerIndex`,
  `SimpleGraph.wienerIndex_boxProd`, `SimpleGraph.peripheralWienerIndex_boxProd`.
- **Tree edge-cut formulas**: `SimpleGraph.edgeVertexSideProd`,
  `SimpleGraph.edgePeripheralSideProd`, `SimpleGraph.IsTree.wienerIndex_eq_sum_edgeVertexSideProd`,
  `SimpleGraph.IsTree.peripheralWienerIndex_eq_finsum_edgeSet`,
  `SimpleGraph.IsTree.peripheralWienerIndex_eq_sum_edgeFinset`.
-/

public section

namespace SimpleGraph

/-! ### 1. Periphery and Peripheral Graphs -/

section Periphery

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma connected_ediam_ne_top [Finite V] (hG : G.Connected) : G.ediam ≠ ⊤ :=
  have := hG.nonempty; G.connected_iff_ediam_ne_top.mp hG

private lemma connected_eccent_ne_top [Finite V] (hG : G.Connected) (u : V) : G.eccent u ≠ ⊤ :=
  ne_top_of_le_ne_top (connected_ediam_ne_top hG) G.eccent_le_ediam

private lemma iso_eccent_eq (f : G ≃g H) (u : V) : H.eccent (f u) = G.eccent u := by
  rw [eccent, eccent, ← f.surjective.iSup_comp (H.edist (f u))]; exact iSup_congr (f.edist_eq u)

private lemma iso_ediam_eq (f : G ≃g H) : H.ediam = G.ediam := by
  rw [ediam, ediam, ← f.surjective.iSup_comp H.eccent]; exact iSup_congr (iso_eccent_eq f)

/-- The **periphery** of `G`: the set of vertices `u` with `G.eccent u = G.ediam`. -/
@[expose] def periphery (G : SimpleGraph V) : Set V := {u | G.eccent u = G.ediam}

theorem periphery_def (G : SimpleGraph V) : G.periphery = {u | G.eccent u = G.ediam} := rfl

@[simp, grind =]
theorem mem_periphery_iff {u : V} : u ∈ G.periphery ↔ G.eccent u = G.ediam := Iff.rfl

/-- Every finite nonempty simple graph has a nonempty periphery. -/
theorem periphery_nonempty [Nonempty V] [Finite V] (G : SimpleGraph V) : G.periphery.Nonempty :=
  G.exists_eccent_eq_ediam_of_finite

/-- In a finite connected graph, both endpoints of any diametral pair lie in the periphery. -/
theorem mem_periphery_of_dist_eq_diam [Finite V] (hG : G.Connected) {u v : V}
    (h : G.dist u v = G.diam) : u ∈ G.periphery ∧ v ∈ G.periphery := by
  have hed : G.edist u v = G.ediam := by
    rw [← (hG u v).coe_dist_eq_edist, h, natCast_diam_eq_ediam_iff.mpr (connected_ediam_ne_top hG)]
  exact ⟨le_antisymm G.eccent_le_ediam (hed ▸ G.edist_le_eccent),
    le_antisymm G.eccent_le_ediam (by rw [← hed, edist_comm]; exact G.edist_le_eccent)⟩

/-- Every nontrivial finite connected graph has at least two peripheral vertices. -/
theorem two_le_ncard_periphery [Finite V] [Nontrivial V] (hG : G.Connected) :
    2 ≤ G.periphery.ncard := by
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  have hne : u ≠ v := fun heq ↦
    G.connected_iff_diam_ne_zero.mp hG (by simpa [heq] using huv.symm)
  obtain ⟨hu, hv⟩ := mem_periphery_of_dist_eq_diam hG huv
  exact (Set.ncard_pair hne).symm.trans_le
    (Set.ncard_le_ncard (by rintro x (rfl | rfl) <;> assumption))

/-- In a finite connected graph, any distance from `u ∉ G.periphery` is at most `G.diam - 1`. -/
theorem dist_le_diam_sub_one_of_notMem_periphery [Finite V] (hG : G.Connected) {u v : V}
    (hu : u ∉ G.periphery) : G.dist u v ≤ G.diam - 1 := by
  have hlt : (G.eccent u).toNat < G.diam := Nat.cast_lt (α := ℕ∞).mp (by
    rw [ENat.natCast_toNat (connected_eccent_ne_top hG u),
      natCast_diam_eq_ediam_iff.mpr (connected_ediam_ne_top hG)]
    exact lt_of_le_of_ne G.eccent_le_ediam hu)
  have hle : G.dist u v ≤ (G.eccent u).toNat :=
    ENat.toNat_le_toNat G.edist_le_eccent (connected_eccent_ne_top hG u)
  omega

/-- Graph isomorphisms preserve peripheral vertices. -/
theorem Iso.mem_periphery_iff (e : G ≃g H) {u : V} : e u ∈ H.periphery ↔ u ∈ G.periphery := by
  rw [SimpleGraph.mem_periphery_iff, SimpleGraph.mem_periphery_iff, iso_eccent_eq e u,
    iso_ediam_eq e]

/-- Graph isomorphisms map `G.periphery` onto `H.periphery`. -/
theorem Iso.image_periphery (e : G ≃g H) : e '' G.periphery = H.periphery :=
  Set.ext fun w ↦ ⟨fun ⟨u, hu, hw⟩ ↦ hw ▸ e.mem_periphery_iff.mpr hu, fun hw ↦
    ⟨e.symm w, e.mem_periphery_iff.mp (by simpa using hw), e.apply_symm_apply w⟩⟩

/-- Graph isomorphisms preserve `periphery.ncard`. -/
theorem Iso.ncard_periphery_eq (e : G ≃g H) : G.periphery.ncard = H.periphery.ncard := by
  rw [← e.image_periphery, Set.ncard_image_of_injective _ e.injective]

/-- On a subsingleton vertex type, every vertex belongs to the periphery. -/
theorem periphery_of_subsingleton [Subsingleton V] (G : SimpleGraph V) : G.periphery = Set.univ :=
  Set.eq_univ_of_forall fun u ↦ by
    simp [eccent_eq_zero_of_subsingleton u, ediam_eq_zero_of_subsingleton]

@[simp]
theorem periphery_top : (⊤ : SimpleGraph V).periphery = Set.univ := by
  cases subsingleton_or_nontrivial V; · exact periphery_of_subsingleton _
  ext u; simp

@[simp]
theorem periphery_bot : (⊥ : SimpleGraph V).periphery = Set.univ := by
  cases subsingleton_or_nontrivial V; · exact periphery_of_subsingleton _
  ext u; simp

/-- On a finite vertex type, the `Finset` of peripheral vertices of `G`. -/
noncomputable def peripheryFinset [Fintype V] (G : SimpleGraph V) : Finset V := by
  classical exact G.periphery.toFinset

theorem peripheryFinset_def [Fintype V] (G : SimpleGraph V) :
    G.peripheryFinset = (Set.toFinite G.periphery).toFinset := by
  classical ext u; simp [peripheryFinset]

@[simp]
theorem coe_peripheryFinset [Fintype V] (G : SimpleGraph V) :
    (G.peripheryFinset : Set V) = G.periphery := by
  classical simp [peripheryFinset]

@[simp, grind =]
theorem mem_peripheryFinset [Fintype V] {u : V} : u ∈ G.peripheryFinset ↔ u ∈ G.periphery := by
  classical simp [peripheryFinset]

/-- The cardinality of `G.peripheryFinset` equals `G.periphery.ncard`. -/
theorem card_peripheryFinset_eq_ncard_periphery [Fintype V] (G : SimpleGraph V) :
    G.peripheryFinset.card = G.periphery.ncard := by
  rw [← coe_peripheryFinset, Set.ncard_coe_finset]

/-- Every nontrivial finite connected graph satisfies `2 ≤ G.peripheryFinset.card`. -/
theorem two_le_card_peripheryFinset [Fintype V] [Nontrivial V] (hG : G.Connected) :
    2 ≤ G.peripheryFinset.card :=
  G.card_peripheryFinset_eq_ncard_periphery.symm ▸ two_le_ncard_periphery hG

/-- Graph isomorphisms preserve `peripheryFinset.card`. -/
theorem Iso.card_peripheryFinset_eq [Fintype V] [Fintype W] (e : G ≃g H) :
    G.peripheryFinset.card = H.peripheryFinset.card := by
  rw [card_peripheryFinset_eq_ncard_periphery, card_peripheryFinset_eq_ncard_periphery,
    e.ncard_periphery_eq]

/-- A simple graph `G` is a **peripheral graph** if `G.periphery = Set.univ`. -/
@[expose] def IsPeripheralGraph (G : SimpleGraph V) : Prop := G.periphery = Set.univ

theorem isPeripheralGraph_def (G : SimpleGraph V) :
    G.IsPeripheralGraph = (G.periphery = Set.univ) := rfl

@[simp, grind =]
theorem isPeripheralGraph_iff : G.IsPeripheralGraph ↔ G.periphery = Set.univ := Iff.rfl

/-- On a nonempty vertex set, `G.periphery = Set.univ` iff `G.radius = G.ediam`. -/
theorem periphery_eq_univ_iff_radius_eq_ediam [Nonempty V] :
    G.periphery = Set.univ ↔ G.radius = G.ediam := by
  rw [radius_eq_ediam_iff, Set.eq_univ_iff_forall]
  refine ⟨fun h ↦ ⟨G.ediam, h⟩, fun ⟨e, he⟩ u ↦ ?_⟩
  rw [mem_periphery_iff, he u]
  exact le_antisymm ((he Classical.ofNonempty) ▸ G.eccent_le_ediam) (iSup_le fun v ↦ (he v).le)

/-- A simple graph is a peripheral graph if and only if its center is all of `V`. -/
theorem isPeripheralGraph_iff_center_eq_univ : G.IsPeripheralGraph ↔ G.center = Set.univ := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Set.eq_univ_of_forall fun u ↦ IsEmpty.elim hV u]
  · rw [isPeripheralGraph_iff, periphery_eq_univ_iff_radius_eq_ediam,
      center_eq_univ_iff_radius_eq_ediam]

/-- On a finite vertex set, `G` is peripheral iff `G.peripheryFinset.card = Fintype.card V`. -/
theorem isPeripheralGraph_iff_card_peripheryFinset_eq [Fintype V] :
    G.IsPeripheralGraph ↔ G.peripheryFinset.card = Fintype.card V := by
  rw [isPeripheralGraph_iff, ← coe_peripheryFinset, Finset.coe_eq_univ, Finset.card_eq_iff_eq_univ]

/-- The complete graph `⊤` is a peripheral graph. -/
theorem isPeripheralGraph_top : (⊤ : SimpleGraph V).IsPeripheralGraph := by simp

/-- The empty graph `⊥` is a peripheral graph. -/
theorem isPeripheralGraph_bot : (⊥ : SimpleGraph V).IsPeripheralGraph := by simp

/-- Graph isomorphisms preserve `IsPeripheralGraph`. -/
theorem Iso.isPeripheralGraph_iff (e : G ≃g H) : G.IsPeripheralGraph ↔ H.IsPeripheralGraph := by
  simp only [SimpleGraph.isPeripheralGraph_iff, Set.eq_univ_iff_forall]
  exact ⟨fun h w ↦ by simpa using e.mem_periphery_iff.mpr (h (e.symm w)),
    fun h u ↦ e.mem_periphery_iff.mp (h (e u))⟩

end Periphery

/-! ### 2. Cartesian Box-Product Metrics and Peripheries -/

section BoxProdPeriphery

private lemma iSup_prod_add_enat {α β : Type*} [Nonempty α] [Nonempty β]
    (f : α → ℕ∞) (g : β → ℕ∞) :
    (⨆ p : α × β, (f p.1 + g p.2)) = (⨆ a, f a) + (⨆ b, g b) := by
  refine le_antisymm (iSup_le fun p ↦ add_le_add (le_iSup f p.1) (le_iSup g p.2)) ?_
  by_cases hf : (⨆ a, f a) = ⊤
  · rw [hf, top_add, eq_top_iff.symm, iSup_eq_top]
    exact fun c hc ↦ let ⟨a₀, ha₀⟩ := (iSup_eq_top.mp hf) c hc
      ⟨(a₀, Classical.ofNonempty), ha₀.trans_le le_self_add⟩
  · by_cases hg : (⨆ b, g b) = ⊤
    · rw [hg, add_top, eq_top_iff.symm, iSup_eq_top]
      exact fun c hc ↦ let ⟨b₀, hb₀⟩ := (iSup_eq_top.mp hg) c hc
        ⟨(Classical.ofNonempty, b₀), hb₀.trans_le le_add_self⟩
    · obtain ⟨a₀, ha₀⟩ := ENat.exists_eq_iSup_of_lt_top (lt_top_iff_ne_top.mpr hf)
      obtain ⟨b₀, hb₀⟩ := ENat.exists_eq_iSup_of_lt_top (lt_top_iff_ne_top.mpr hg)
      exact ha₀ ▸ hb₀ ▸ le_iSup (fun p : α × β ↦ f p.1 + g p.2) (a₀, b₀)

section BinaryBoxProd

variable {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}

private lemma dist_boxProd_of_reachable {x y : α × β} (h₁ : G.Reachable x.1 y.1)
    (h₂ : H.Reachable x.2 y.2) : (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 := by
  rw [dist, edist_boxProd, ENat.toNat_add (edist_ne_top_iff_reachable.mpr h₁)
    (edist_ne_top_iff_reachable.mpr h₂), ← dist, ← dist]

/-- Natural-number distance on `G □ H` for connected graphs `G` and `H`. -/
theorem dist_boxProd_of_connected (hG : G.Connected) (hH : H.Connected) (x y : α × β) :
    (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 :=
  dist_boxProd_of_reachable (hG x.1 y.1) (hH x.2 y.2)

/-- Extended vertex eccentricity on `G □ H` over nonempty factors is coordinate-additive. -/
theorem eccent_boxProd [Nonempty α] [Nonempty β] (x : α × β) :
    (G □ H).eccent x = G.eccent x.1 + H.eccent x.2 := by
  simp_rw [eccent, edist_boxProd]; exact iSup_prod_add_enat (G.edist x.1) (H.edist x.2)

/-- Extended diameter of `G □ H` over nonempty factors is the sum of the factor diameters. -/
theorem ediam_boxProd [Nonempty α] [Nonempty β] : (G □ H).ediam = G.ediam + H.ediam := by
  simp_rw [ediam, eccent_boxProd]; exact iSup_prod_add_enat G.eccent H.eccent

/-- Natural-number diameter of `G □ H` over nonempty factors with finite extended diameters. -/
theorem diam_boxProd [Nonempty α] [Nonempty β] (hG : G.ediam ≠ ⊤) (hH : H.ediam ≠ ⊤) :
    (G □ H).diam = G.diam + H.diam := by
  rw [diam, ediam_boxProd, ENat.toNat_add hG hH, ← diam, ← diam]

/-- Natural-number diameter of `G □ H` for finite connected graphs `G` and `H`. -/
theorem Connected.diam_boxProd [Finite α] [Finite β] (hG : G.Connected) (hH : H.Connected) :
    (G □ H).diam = G.diam + H.diam :=
  have := hG.nonempty; have := hH.nonempty
  SimpleGraph.diam_boxProd (connected_ediam_ne_top hG) (connected_ediam_ne_top hH)

/-- On finite connected graphs `G` and `H`, `(G □ H).periphery = G.periphery ×ˢ H.periphery`. -/
theorem periphery_boxProd [Finite α] [Finite β] (hG : G.Connected) (hH : H.Connected) :
    (G □ H).periphery = G.periphery ×ˢ H.periphery := by
  have := hG.nonempty; have := hH.nonempty
  have hdG := connected_ediam_ne_top hG; have hdH := connected_ediam_ne_top hH
  ext x; simp only [mem_periphery_iff, Set.mem_prod, eccent_boxProd, ediam_boxProd]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  have heG := connected_eccent_ne_top hG x.1; have heH := connected_eccent_ne_top hH x.2
  have hle1 : (G.eccent x.1).toNat ≤ G.diam := ENat.toNat_le_toNat G.eccent_le_ediam hdG
  have hle2 : (H.eccent x.2).toNat ≤ H.diam := ENat.toNat_le_toNat H.eccent_le_ediam hdH
  have hnat : (G.eccent x.1).toNat + (H.eccent x.2).toNat = G.diam + H.diam := by
    have h' := congrArg ENat.toNat h
    rwa [ENat.toNat_add heG heH, ENat.toNat_add hdG hdH, ← diam, ← diam] at h'
  exact ⟨by rw [← ENat.natCast_toNat heG, show (G.eccent x.1).toNat = G.diam by omega,
      natCast_diam_eq_ediam_iff.mpr hdG],
    by rw [← ENat.natCast_toNat heH, show (H.eccent x.2).toNat = H.diam by omega,
      natCast_diam_eq_ediam_iff.mpr hdH]⟩

/-- On finite connected `G` and `H`, `(G □ H).peripheryFinset` factors as a product. -/
theorem peripheryFinset_boxProd [Fintype α] [Fintype β] (hG : G.Connected) (hH : H.Connected) :
    (G □ H).peripheryFinset = G.peripheryFinset ×ˢ H.peripheryFinset := by
  ext x; simp [periphery_boxProd hG hH]

/-- On finite connected `G` and `H`, `(G □ H).peripheryFinset.card` factors multiplicatively. -/
theorem card_peripheryFinset_boxProd [Fintype α] [Fintype β]
    (hG : G.Connected) (hH : H.Connected) :
    (G □ H).peripheryFinset.card = G.peripheryFinset.card * H.peripheryFinset.card := by
  rw [peripheryFinset_boxProd hG hH, Finset.card_product]

end BinaryBoxProd

section IndexedBoxProd

variable {ι : Type*} {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)}

/-- Extended vertex eccentricity on `piBoxProd G` over `[Fintype ι]` equals the coordinate sum. -/
theorem eccent_piBoxProd_eq_sum [Fintype ι] (x : ∀ i, V i) :
    (piBoxProd G).eccent x = ∑ i, (G i).eccent (x i) := by
  refine le_antisymm ((eccent_le_iff _ _).mpr fun y ↦ by
    rw [edist_piBoxProd]; exact Finset.sum_le_sum fun i _ ↦ (G i).edist_le_eccent) ?_
  by_cases htop : ∃ i₀, (G i₀).eccent (x i₀) = ⊤
  · obtain ⟨i₀, hi₀⟩ := htop; classical
    suffices (piBoxProd G).eccent x = ⊤ from this ▸ le_top
    rw [eccent, iSup_eq_top]; intro b hb; obtain ⟨v₀, hlt⟩ := (iSup_eq_top.mp hi₀) b hb
    refine ⟨Function.update x i₀ v₀, ?_⟩; rw [edist_piBoxProd]
    exact hlt.trans_le ((by simp : (G i₀).edist (x i₀) v₀ =
      (G i₀).edist (x i₀) (Function.update x i₀ v₀ i₀)).trans_le
      (Finset.single_le_sum (f := fun i ↦ (G i).edist (x i) (Function.update x i₀ v₀ i))
        (fun _ _ ↦ by simp) (Finset.mem_univ i₀)))
  · push Not at htop
    choose y hy using fun i ↦
      have : Nonempty (V i) := ⟨x i⟩
      ENat.exists_eq_iSup_of_lt_top (lt_top_iff_ne_top.mpr (htop i))
    exact (Finset.sum_congr rfl fun i _ ↦ (hy i).symm).trans
      (edist_piBoxProd G x y).symm |>.trans_le (piBoxProd G).edist_le_eccent

/-- Extended vertex eccentricity on a finite indexed Cartesian box product `piBoxProd G`. -/
theorem eccent_piBoxProd [Finite ι] (x : ∀ i, V i) :
    (piBoxProd G).eccent x = ∑ᶠ i, (G i).eccent (x i) := by
  have _ : Fintype ι := Fintype.ofFinite ι
  rw [eccent_piBoxProd_eq_sum, finsum_eq_sum_of_fintype]

/-- On finite connected factors, `(piBoxProd G).periphery` is the product of the peripheries. -/
theorem periphery_piBoxProd [Finite ι] [∀ i, Finite (V i)] (hG : ∀ i, (G i).Connected) :
    (piBoxProd G).periphery = Set.univ.pi fun i ↦ (G i).periphery := by
  have _ : Fintype ι := Fintype.ofFinite ι
  have _ : ∀ i, Nonempty (V i) := fun i ↦ (hG i).nonempty
  ext x; simp only [mem_periphery_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
    eccent_piBoxProd_eq_sum, ediam_piBoxProd]
  refine ⟨fun h i ↦ ?_, fun h ↦ Finset.sum_congr rfl fun i _ ↦ h i⟩
  have hle : ∀ j ∈ (Finset.univ : Finset ι), ((G j).eccent (x j)).toNat ≤ (G j).diam :=
    fun j _ ↦ ENat.toNat_le_toNat (G j).eccent_le_ediam (connected_ediam_ne_top (hG j))
  have hsum_nat : ∑ j : ι, ((G j).eccent (x j)).toNat = ∑ j : ι, (G j).diam :=
    Nat.cast_injective (R := ℕ∞) (by
      rw [Nat.cast_sum, Nat.cast_sum,
        Finset.sum_congr rfl fun j _ ↦ ENat.natCast_toNat (connected_eccent_ne_top (hG j) (x j)),
        Finset.sum_congr rfl fun j _ ↦
          natCast_diam_eq_ediam_iff.mpr (connected_ediam_ne_top (hG j))]
      exact h)
  have hi := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_nat i (Finset.mem_univ i)
  rw [← ENat.natCast_toNat (connected_eccent_ne_top (hG i) (x i)), hi,
    natCast_diam_eq_ediam_iff.mpr (connected_ediam_ne_top (hG i))]

end IndexedBoxProd

end BoxProdPeriphery

/-! ### 3. Complement Diameter Bound (`4 ≤ G.diam → Gᶜ.diam ≤ 2`) -/

section ComplementDiam

variable {V : Type*} {G : SimpleGraph V}

private lemma edist_le_three_of_adj {x y u v : V} (hxy : G.edist x y = 1)
    (hu : G.edist u x ≤ 1) (hv : G.edist v y ≤ 1) : G.edist u v ≤ 3 :=
  (G.edist_triangle.trans (add_le_add_right G.edist_triangle _)).trans
    (by rw [hxy, G.edist_comm (u := y)]; exact add_le_add hu (add_le_add_right hv 1))

/-- Whenever `4 ≤ G.diam` (with no finiteness hypothesis on `V`), every pair `x ≠ y` satisfies
`Gᶜ.edist x y ≤ 2`. -/
theorem edist_compl_le_two_of_four_le_diam (hd : 4 ≤ G.diam) {x y : V} (hxy : x ≠ y) :
    Gᶜ.edist x y ≤ 2 := by
  by_cases hadj : G.Adj x y
  · by_contra hgt; push Not at hgt
    have hno : ¬ ∃ z : V, Gᶜ.Adj x z ∧ Gᶜ.Adj z y := fun ⟨z, hxz, hzy⟩ ↦ not_le_of_gt hgt <|
      (Gᶜ.edist_triangle (v := z)).trans_eq
        (by rw [edist_eq_one_iff_adj.mpr hxz, edist_eq_one_iff_adj.mpr hzy]; rfl)
    have hcov : ∀ z : V, G.edist z x ≤ 1 ∨ G.edist z y ≤ 1 := fun z ↦ by
      rcases eq_or_ne z x with rfl | hzx; · exact Or.inl (by simp)
      rcases eq_or_ne z y with rfl | hzy; · exact Or.inr (by simp)
      have hnot : ¬ (¬ G.Adj x z ∧ ¬ G.Adj z y) := fun ⟨h1, h2⟩ ↦
        hno ⟨z, by simp [hzx.symm, h1], by simp [hzy, h2]⟩
      push Not at hnot
      by_cases h1 : G.Adj x z
      · exact Or.inl (by rw [edist_eq_one_iff_adj.mpr h1.symm])
      · exact Or.inr (by rw [edist_eq_one_iff_adj.mpr (hnot h1)])
    have h1 := edist_eq_one_iff_adj.mpr hadj; have h1' := edist_eq_one_iff_adj.mpr hadj.symm
    have hediam : G.ediam ≤ 3 := ediam_le_of_edist_le fun u v ↦ by
      rcases hcov u with hu | hu <;> rcases hcov v with hv | hv
      · exact (G.edist_triangle (v := x)).trans
          (by rw [G.edist_comm (u := x)]; exact (add_le_add hu hv).trans (by decide))
      · exact edist_le_three_of_adj h1 hu hv
      · exact edist_le_three_of_adj h1' hu hv
      · exact (G.edist_triangle (v := y)).trans
          (by rw [G.edist_comm (u := y)]; exact (add_le_add hu hv).trans (by decide))
    have hdiam_le : G.diam ≤ 3 := ENat.toNat_le_toNat hediam (by simp)
    omega
  · rw [edist_eq_one_iff_adj.mpr (by simp [hxy, hadj])]; decide

/-- Whenever `4 ≤ G.diam`, the complement graph `Gᶜ` is connected. -/
theorem connected_compl_of_four_le_diam (hd : 4 ≤ G.diam) : Gᶜ.Connected := by
  have : Nontrivial V := G.nontrivial_of_diam_ne_zero (by omega)
  refine ⟨fun x y ↦ ?_⟩; rcases eq_or_ne x y with rfl | hxy; · exact Reachable.refl x
  exact edist_ne_top_iff_reachable.mp
    (ne_top_of_le_ne_top (by simp) (edist_compl_le_two_of_four_le_diam hd hxy))

/-- Whenever `4 ≤ G.diam`, the complement graph `Gᶜ` has extended diameter at most `2`. -/
theorem ediam_compl_le_two_of_four_le_diam (hd : 4 ≤ G.diam) : Gᶜ.ediam ≤ 2 :=
  ediam_le_of_edist_le fun x y ↦ by
    rcases eq_or_ne x y with rfl | hxy; · simp
    exact edist_compl_le_two_of_four_le_diam hd hxy

/-- Whenever `4 ≤ G.diam`, the complement graph `Gᶜ` has natural-number diameter at most `2`. -/
theorem diam_compl_le_two_of_four_le_diam (hd : 4 ≤ G.diam) : Gᶜ.diam ≤ 2 :=
  ENat.toNat_le_toNat (ediam_compl_le_two_of_four_le_diam hd) (by simp)

end ComplementDiam

/-! ### 4. Peripheral & Terminal Wiener Indices and Canonical Bridges -/

section DistanceIndices

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The **peripheral distance number** $PD_G(v) = \sum_{u \in \mathrm{Peri}(G)} d_G(u, v)$. -/
@[expose] noncomputable def peripheralDistanceNumber (G : SimpleGraph V) (v : V) : ℕ :=
  ∑ᶠ u ∈ G.periphery, G.dist u v

/-- The **peripheral Wiener index** `PW(G)` over `G.periphery`. -/
@[expose] noncomputable def peripheralWienerIndex (G : SimpleGraph V) : ℕ :=
  (∑ᶠ u ∈ G.periphery, ∑ᶠ v ∈ G.periphery, G.dist u v) / 2

/-- The **terminal Wiener index** `TW(G)` over `G.leafSet`. -/
@[expose] noncomputable def terminalWienerIndex (G : SimpleGraph V) : ℕ :=
  (∑ᶠ u ∈ G.leafSet, ∑ᶠ v ∈ G.leafSet, G.dist u v) / 2

section IndexDefs

variable (G)

theorem peripheralDistanceNumber_def (v : V) :
    G.peripheralDistanceNumber v = ∑ᶠ u ∈ G.periphery, G.dist u v := rfl

theorem peripheralWienerIndex_def :
    G.peripheralWienerIndex = (∑ᶠ u ∈ G.periphery, ∑ᶠ v ∈ G.periphery, G.dist u v) / 2 := rfl

theorem terminalWienerIndex_def :
    G.terminalWienerIndex = (∑ᶠ u ∈ G.leafSet, ∑ᶠ v ∈ G.leafSet, G.dist u v) / 2 := rfl

end IndexDefs

private lemma sup_pair_symm {α : Type*} [DecidableEq α] {f : α → α → ℕ}
    (hsymm : ∀ a b, f a b = f b a) (hdiag : ∀ a, f a a = 0) (x y : α) :
    ({x, y} : Finset α).sup (fun u ↦ ({x, y} : Finset α).sup (fun v ↦ f u v)) = f x y := by
  simp [hdiag, hsymm y x]

private lemma sum_product_eq_two_mul_sum_powersetCard_two {α : Type*}
    (s : Finset α) {f : α → α → ℕ} (hsymm : ∀ a b, f a b = f b a) (hdiag : ∀ a, f a a = 0) :
    ∑ a ∈ s, ∑ b ∈ s, f a b =
      2 * ∑ p ∈ s.powersetCard 2, p.sup (fun u ↦ p.sup (fun v ↦ f u v)) := by
  classical
  have hterm : ∀ p ∈ s.powersetCard 2,
      2 * p.sup (fun u ↦ p.sup (fun v ↦ f u v)) = ∑ a ∈ p, ∑ b ∈ p, f a b := fun p hp ↦ by
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
    rw [sup_pair_symm hsymm hdiag x y]; simp [hxy, hdiag, hsymm y x, two_mul]
  have hexpand : ∀ p ∈ s.powersetCard 2, (∑ a ∈ p, ∑ b ∈ p, f a b) =
      ∑ a ∈ s, ∑ b ∈ s, if a ∈ p ∧ b ∈ p then f a b else (0 : ℕ) := fun p hp ↦ by
    have hpsub : p ⊆ s := (Finset.mem_powersetCard.mp hp).1
    rw [← Finset.sum_subset hpsub (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← Finset.sum_subset hpsub (fun b _ hb ↦ by simp [hb])]
    exact Finset.sum_congr rfl fun b hb ↦ by simp [ha, hb]
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_congr rfl hexpand]; symm
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b hb ↦ ?_
  by_cases hab : a = b; · subst hab; simp [hdiag]
  rw [Finset.sum_eq_single ({a, b} : Finset α)]; · simp
  · intro p hp hne; rw [ite_eq_right_iff]; rintro ⟨hap, hbp⟩
    have hsub := Finset.insert_subset hap (Finset.singleton_subset_iff.mpr hbp)
    exact (hne (Finset.eq_of_subset_of_card_le hsub
      (by rw [(Finset.mem_powersetCard.mp hp).2, Finset.card_pair hab])).symm).elim
  · exact fun hnot ↦ (hnot (Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb), Finset.card_pair hab⟩)).elim

private lemma two_mul_finsum_dist_div_two {S : Set V} {s : Finset V} (hs : (s : Set V) = S) :
    2 * ((∑ᶠ u ∈ S, ∑ᶠ v ∈ S, G.dist u v) / 2) = ∑ u ∈ s, ∑ v ∈ s, G.dist u v := by
  have hfin : (∑ᶠ u ∈ S, ∑ᶠ v ∈ S, G.dist u v) = ∑ u ∈ s, ∑ v ∈ s, G.dist u v := by
    rw [← hs, finsum_mem_coe_finset]
    exact Finset.sum_congr rfl fun _ _ ↦ finsum_mem_coe_finset _ _
  have hdvd : 2 ∣ ∑ u ∈ s, ∑ v ∈ s, G.dist u v := by
    rw [sum_product_eq_two_mul_sum_powersetCard_two s (fun _ _ ↦ G.dist_comm) (fun _ ↦ dist_self)]
    exact dvd_mul_right 2 _
  rw [hfin, Nat.mul_div_cancel' hdvd]

private lemma finsum_dist_div_two_eq_powersetCard {S : Set V} {s : Finset V}
    (hs : (s : Set V) = S) :
    (∑ᶠ u ∈ S, ∑ᶠ v ∈ S, G.dist u v) / 2 =
      ∑ p ∈ s.powersetCard 2, p.sup (fun u ↦ p.sup (fun v ↦ G.dist u v)) := by
  have h2 := G.two_mul_finsum_dist_div_two hs
  rw [sum_product_eq_two_mul_sum_powersetCard_two s (fun _ _ ↦ G.dist_comm)
    (fun _ ↦ dist_self)] at h2; omega

section FiniteBridges

variable [Fintype V] (G)

private lemma two_mul_wienerIndex_eq_sum_aux :
    2 * G.wienerIndex = ∑ u : V, ∑ v : V, G.dist u v := by
  rw [G.two_mul_wienerIndex, wienerDoubleSum_def]; simp_rw [distSum_def]

/-- Canonical `G.wienerIndex` as a sum over unordered `2`-element vertex subsets. -/
theorem wienerIndex_eq_sum_powersetCard_two :
    G.wienerIndex =
      ∑ p ∈ (Finset.univ : Finset V).powersetCard 2, p.sup (fun u ↦ p.sup (G.dist u)) := by
  have h2 := G.two_mul_wienerIndex_eq_sum_aux
  rw [sum_product_eq_two_mul_sum_powersetCard_two Finset.univ
    (fun _ _ ↦ G.dist_comm) (fun _ ↦ dist_self)] at h2
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2

/-- The Wiener index of the complete graph `⊤` on `V` is `|V| choose 2`. -/
theorem top_wienerIndex :
    (⊤ : SimpleGraph V).wienerIndex = (Fintype.card V).choose 2 := by
  classical
  rw [wienerIndex_eq_sum_powersetCard_two, ← Finset.card_univ, ← Finset.card_powersetCard,
    Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
  rw [sup_pair_symm (fun _ _ ↦ SimpleGraph.dist_comm) (fun _ ↦ dist_self) x y, dist_top_of_ne hxy]

/-- On a finite graph, `G.peripheralDistanceNumber v = ∑ u ∈ G.peripheryFinset, G.dist u v`. -/
theorem peripheralDistanceNumber_eq_sum_peripheryFinset (v : V) :
    G.peripheralDistanceNumber v = ∑ u ∈ G.peripheryFinset, G.dist u v := by
  rw [peripheralDistanceNumber_def, ← coe_peripheryFinset, finsum_mem_coe_finset]

/-- Twice `G.peripheralWienerIndex` equals the double distance sum over `G.peripheryFinset`. -/
theorem two_mul_peripheralWienerIndex_eq_sum :
    2 * G.peripheralWienerIndex = ∑ u ∈ G.peripheryFinset, ∑ v ∈ G.peripheryFinset, G.dist u v :=
  G.two_mul_finsum_dist_div_two G.coe_peripheryFinset

/-- Twice `G.peripheralWienerIndex` equals the sum of `peripheralDistanceNumber` on the
periphery. -/
theorem two_mul_peripheralWienerIndex_eq_sum_peripheralDistanceNumber :
    2 * G.peripheralWienerIndex = ∑ v ∈ G.peripheryFinset, G.peripheralDistanceNumber v := by
  rw [two_mul_peripheralWienerIndex_eq_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ (G.peripheralDistanceNumber_eq_sum_peripheryFinset v).symm

/-- `G.peripheralWienerIndex` as a sum over `G.peripheryFinset.powersetCard 2`. -/
theorem peripheralWienerIndex_eq_sum_powersetCard_two :
    G.peripheralWienerIndex =
      ∑ p ∈ G.peripheryFinset.powersetCard 2, p.sup (fun u ↦ p.sup (G.dist u)) :=
  G.finsum_dist_div_two_eq_powersetCard G.coe_peripheryFinset

/-- Twice `G.terminalWienerIndex` equals the double distance sum over `G.leafFinset`. -/
theorem two_mul_terminalWienerIndex_eq_sum :
    2 * G.terminalWienerIndex = ∑ u ∈ G.leafFinset, ∑ v ∈ G.leafFinset, G.dist u v :=
  G.two_mul_finsum_dist_div_two G.coe_leafFinset

/-- `G.terminalWienerIndex` as a sum over `G.leafFinset.powersetCard 2`. -/
theorem terminalWienerIndex_eq_sum_powersetCard_two :
    G.terminalWienerIndex =
      ∑ p ∈ G.leafFinset.powersetCard 2, p.sup (fun u ↦ p.sup (G.dist u)) :=
  G.finsum_dist_div_two_eq_powersetCard G.coe_leafFinset

/-- Exact rational division formula for `SimpleGraph.peripheralWienerIndex`. -/
theorem cast_peripheralWienerIndex_rat :
    (G.peripheralWienerIndex : ℚ) =
      (∑ u ∈ G.peripheryFinset, ∑ v ∈ G.peripheryFinset, (G.dist u v : ℚ)) / 2 := by
  rw [eq_div_iff (by norm_num), mul_comm]; exact_mod_cast G.two_mul_peripheralWienerIndex_eq_sum

/-- Exact rational division formula for `SimpleGraph.terminalWienerIndex`. -/
theorem cast_terminalWienerIndex_rat :
    (G.terminalWienerIndex : ℚ) =
      (∑ u ∈ G.leafFinset, ∑ v ∈ G.leafFinset, (G.dist u v : ℚ)) / 2 := by
  rw [eq_div_iff (by norm_num), mul_comm]; exact_mod_cast G.two_mul_terminalWienerIndex_eq_sum

end FiniteBridges

private lemma finsum_mem_comp_equiv {α β : Type*} (e : α ≃ β) {s : Set α} {t : Set β}
    (hst : ∀ a, a ∈ s ↔ e a ∈ t) {f : α → ℕ} {g : β → ℕ} (hfg : ∀ a, f a = g (e a)) :
    (∑ᶠ a ∈ s, f a) = ∑ᶠ b ∈ t, g b := by
  rw [← finsum_subtype_eq_finsum_cond (· ∈ s), ← finsum_subtype_eq_finsum_cond (· ∈ t),
    ← finsum_comp_equiv (e.subtypeEquiv hst)]; exact finsum_congr fun a ↦ hfg a.1

@[simp]
theorem Iso.peripheralDistanceNumber_eq (e : G ≃g H) (v : V) :
    H.peripheralDistanceNumber (e v) = G.peripheralDistanceNumber v :=
  (finsum_mem_comp_equiv e.toEquiv (fun _ ↦ e.mem_periphery_iff.symm)
    (fun u ↦ (e.dist_eq u v).symm)).symm

/-- Graph isomorphisms preserve `peripheralWienerIndex`. -/
theorem Iso.peripheralWienerIndex_eq (e : G ≃g H) :
    G.peripheralWienerIndex = H.peripheralWienerIndex :=
  congrArg (· / 2) <| finsum_mem_comp_equiv e.toEquiv (fun _ ↦ e.mem_periphery_iff.symm) fun u ↦
    finsum_mem_comp_equiv e.toEquiv (fun _ ↦ e.mem_periphery_iff.symm) fun v ↦ (e.dist_eq u v).symm

/-- Graph isomorphisms preserve `terminalWienerIndex`. -/
theorem Iso.terminalWienerIndex_eq (e : G ≃g H) :
    G.terminalWienerIndex = H.terminalWienerIndex := by
  have hleaf : ∀ z : V, z ∈ G.leafSet ↔ e z ∈ H.leafSet :=
    fun z ↦ (mem_leafSet_iff.trans (e.isLeaf_iff z)).trans mem_leafSet_iff.symm
  exact congrArg (· / 2) <| finsum_mem_comp_equiv e.toEquiv hleaf fun u ↦
    finsum_mem_comp_equiv e.toEquiv hleaf fun v ↦ (e.dist_eq u v).symm

/-- On a finite peripheral graph, `peripheralWienerIndex` coincides with `wienerIndex`. -/
theorem IsPeripheralGraph.peripheralWienerIndex_eq [Fintype V] (hG : G.IsPeripheralGraph) :
    G.peripheralWienerIndex = G.wienerIndex := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [G.two_mul_peripheralWienerIndex_eq_sum, G.two_mul_wienerIndex_eq_sum_aux]
  have hpf : G.peripheryFinset = Finset.univ := by ext u; simp [isPeripheralGraph_iff.mp hG]
  rw [hpf]

/-- On a subsingleton vertex type, `peripheralDistanceNumber` vanishes. -/
theorem peripheralDistanceNumber_of_subsingleton [Subsingleton V] (G : SimpleGraph V) (v : V) :
    G.peripheralDistanceNumber v = 0 := by
  rw [peripheralDistanceNumber_def, periphery_of_subsingleton, finsum_mem_univ]
  exact finsum_eq_zero_of_forall_eq_zero fun u ↦ by rw [Subsingleton.elim u v, dist_self]

/-- On a subsingleton vertex type, `peripheralWienerIndex` vanishes. -/
theorem peripheralWienerIndex_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.peripheralWienerIndex = 0 := by
  rw [peripheralWienerIndex_def, periphery_of_subsingleton]
  simp only [finsum_mem_univ]
  rw [finsum_eq_zero_of_forall_eq_zero fun u ↦
    finsum_eq_zero_of_forall_eq_zero fun v ↦ by rw [Subsingleton.elim u v, dist_self]]
  rfl

/-- On a subsingleton vertex type, `terminalWienerIndex` vanishes. -/
theorem terminalWienerIndex_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.terminalWienerIndex = 0 := by
  have hempty : G.leafSet = ∅ := Set.eq_empty_of_forall_notMem fun v ⟨w, hw, _⟩ ↦
    G.ne_of_adj hw (Subsingleton.elim v w)
  simp [terminalWienerIndex_def, hempty]

@[simp]
theorem peripheralDistanceNumber_bot (v : V) :
    (⊥ : SimpleGraph V).peripheralDistanceNumber v = 0 := by
  simp [peripheralDistanceNumber_def]

@[simp]
theorem peripheralWienerIndex_bot : (⊥ : SimpleGraph V).peripheralWienerIndex = 0 := by
  simp [peripheralWienerIndex_def]

@[simp]
theorem terminalWienerIndex_bot : (⊥ : SimpleGraph V).terminalWienerIndex = 0 := by
  simp [terminalWienerIndex_def]

@[simp]
theorem peripheralWienerIndex_top [Fintype V] :
    (⊤ : SimpleGraph V).peripheralWienerIndex = (Fintype.card V).choose 2 := by
  rw [isPeripheralGraph_top.peripheralWienerIndex_eq, top_wienerIndex]

end DistanceIndices

/-! ### 5. Narayankar–Lokesh Bounds, Box-Product Formulas, and Tree Edge Cuts -/

section BoundsAndCuts

/-- **Narayankar–Lokesh bounds** relating `peripheralWienerIndex` and `wienerIndex` in `ℤ`. -/
theorem peripheralWienerIndex_bounds_of_wienerIndex {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    (G.wienerIndex : ℤ) - ((G.diam : ℤ) - 1) *
        (((Fintype.card V).choose 2 : ℤ) - (G.peripheryFinset.card.choose 2 : ℤ)) ≤
      (G.peripheralWienerIndex : ℤ) ∧
    (G.peripheralWienerIndex : ℤ) ≤ (G.wienerIndex : ℤ) - ((Fintype.card V).choose 2 : ℤ) +
      (G.peripheryFinset.card.choose 2 : ℤ) := by
  classical
  cases subsingleton_or_nontrivial V with
  | inl _ =>
    have : Unique V := _root_.uniqueOfSubsingleton hG.nonempty.some
    have hk : G.peripheryFinset.card = 1 :=
      (isPeripheralGraph_iff_card_peripheryFinset_eq.mp
        (isPeripheralGraph_iff.mpr (periphery_of_subsingleton G))).trans Fintype.card_unique
    have hw0 : G.wienerIndex = 0 := by
      have h2 := G.two_mul_wienerIndex_eq_sum_aux
      have hsum : (∑ u : V, ∑ v : V, G.dist u v) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by
          rw [Subsingleton.elim u v, dist_self]
      omega
    simp [G.peripheralWienerIndex_of_subsingleton, hw0, hk]
  | inr _ =>
    let U := (Finset.univ : Finset V).powersetCard 2; let P := G.peripheryFinset.powersetCard 2
    let w : Finset V → ℕ := fun p ↦ p.sup (fun u ↦ p.sup (G.dist u))
    have hPU : P ⊆ U := Finset.powersetCard_mono (Finset.subset_univ _)
    have hW : G.wienerIndex = G.peripheralWienerIndex + ∑ p ∈ U \ P, w p := by
      rw [G.wienerIndex_eq_sum_powersetCard_two, G.peripheralWienerIndex_eq_sum_powersetCard_two,
        ← Finset.sum_sdiff hPU, add_comm]
    have hd_pos : 1 ≤ G.diam := Nat.one_le_iff_ne_zero.mpr (G.connected_iff_diam_ne_zero.mp hG)
    have hlow : (U \ P).card ≤ ∑ p ∈ U \ P, w p :=
      (Finset.card_eq_sum_ones _).trans_le <| Finset.sum_le_sum fun p hp ↦ by
        obtain ⟨x, y, hxy, rfl⟩ :=
          Finset.card_eq_two.mp (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp).1).2
        exact (hG.pos_dist_of_ne hxy).trans_eq
          (sup_pair_symm (f := G.dist) (fun _ _ ↦ G.dist_comm) (fun _ ↦ dist_self) x y).symm
    have hhigh : ∑ p ∈ U \ P, w p ≤ (G.diam - 1) * (U \ P).card := by
      refine (Finset.sum_le_sum (g := fun _ ↦ G.diam - 1) fun p hp ↦ ?_).trans_eq
        (by simp [Nat.mul_comm])
      obtain ⟨hpU, hpP⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hpU).2
      change ({x, y} : Finset V).sup (fun u ↦ ({x, y} : Finset V).sup (G.dist u)) ≤ G.diam - 1
      rw [sup_pair_symm (fun _ _ ↦ G.dist_comm) (fun _ ↦ dist_self) x y]
      have hnb : ¬ (x ∈ G.periphery ∧ y ∈ G.periphery) := fun ⟨hx, hy⟩ ↦ hpP
        (Finset.mem_powersetCard.mpr ⟨Finset.insert_subset (mem_peripheryFinset.mpr hx)
          (Finset.singleton_subset_iff.mpr (mem_peripheryFinset.mpr hy)), Finset.card_pair hxy⟩)
      exact if hx : x ∈ G.periphery then
        G.dist_comm ▸ dist_le_diam_sub_one_of_notMem_periphery hG fun hy ↦ hnb ⟨hx, hy⟩
      else dist_le_diam_sub_one_of_notMem_periphery hG hx
    have hW_int : (G.wienerIndex : ℤ) = (G.peripheralWienerIndex : ℤ) + (∑ p ∈ U \ P, w p : ℕ) :=
      mod_cast hW
    have hsdiff_int : ((U \ P).card : ℤ) =
        ((Fintype.card V).choose 2 : ℤ) - (G.peripheryFinset.card.choose 2 : ℤ) := by
      rw [Finset.card_sdiff_of_subset hPU, Nat.cast_sub (Finset.card_le_card hPU),
        Finset.card_powersetCard, Finset.card_univ, Finset.card_powersetCard]
    have hlow_int : ((U \ P).card : ℤ) ≤ (∑ p ∈ U \ P, w p : ℕ) := mod_cast hlow
    have hhigh_int : ((∑ p ∈ U \ P, w p : ℕ) : ℤ) ≤ ((G.diam : ℤ) - 1) * ((U \ P).card : ℤ) :=
      (Int.ofNat_le.mpr hhigh).trans_eq (by rw [Nat.cast_mul, Nat.cast_sub hd_pos]; rfl)
    rw [hsdiff_int] at hlow_int hhigh_int; constructor <;> linarith

private lemma sum_product_dist_boxProd {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (hG : G.Connected) (hH : H.Connected) (S : Finset α) (T : Finset β) :
    ∑ x ∈ S ×ˢ T, ∑ y ∈ S ×ˢ T, (G □ H).dist x y =
      T.card ^ 2 * (∑ a₁ ∈ S, ∑ a₂ ∈ S, G.dist a₁ a₂) +
        S.card ^ 2 * (∑ b₁ ∈ T, ∑ b₂ ∈ T, H.dist b₁ b₂) := by
  simp_rw [dist_boxProd_of_connected hG hH, Finset.sum_product, Finset.sum_add_distrib]; congr 1
  · rw [Finset.sum_congr rfl fun a₁ (_ : a₁ ∈ S) ↦ (by
      simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]; ring :
      (∑ _ ∈ T, ∑ a₂ ∈ S, ∑ _ ∈ T, G.dist a₁ a₂) = T.card ^ 2 * ∑ a₂ ∈ S, G.dist a₁ a₂),
      ← Finset.mul_sum]
  · rw [Finset.sum_congr rfl fun _ (_ : _ ∈ S) ↦ (by
      simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] :
      (∑ b₁ ∈ T, ∑ _ ∈ S, ∑ b₂ ∈ T, H.dist b₁ b₂) = S.card * ∑ b₁ ∈ T, ∑ b₂ ∈ T, H.dist b₁ b₂),
      Finset.sum_const, smul_eq_mul]; ring

/-- Exact Wiener index of the Cartesian box product `G □ H` of two finite connected graphs. -/
theorem wienerIndex_boxProd {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} (hG : G.Connected) (hH : H.Connected) :
    (G □ H).wienerIndex =
      Fintype.card β ^ 2 * G.wienerIndex + Fintype.card α ^ 2 * H.wienerIndex := by
  have hprod := (G □ H).two_mul_wienerIndex_eq_sum_aux
  rw [← Finset.univ_product_univ, sum_product_dist_boxProd hG hH, Finset.card_univ,
    Finset.card_univ, ← G.two_mul_wienerIndex_eq_sum_aux,
    ← H.two_mul_wienerIndex_eq_sum_aux] at hprod
  linarith

/-- **Cartesian box-product formula for the peripheral Wiener index** on finite connected graphs. -/
theorem peripheralWienerIndex_boxProd {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} (hG : G.Connected) (hH : H.Connected) :
    (G □ H).peripheralWienerIndex = H.peripheryFinset.card ^ 2 * G.peripheralWienerIndex +
      G.peripheryFinset.card ^ 2 * H.peripheralWienerIndex := by
  have hprod := (G □ H).two_mul_peripheralWienerIndex_eq_sum
  rw [peripheryFinset_boxProd hG hH, sum_product_dist_boxProd hG hH,
    ← G.two_mul_peripheralWienerIndex_eq_sum, ← H.two_mul_peripheralWienerIndex_eq_sum] at hprod
  linarith

section TreeEdgeCuts

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Product of bridge-side cardinalities across `e = s(x, y)`. -/
@[expose] noncomputable def edgeVertexSideProd (G : SimpleGraph V) (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun x y ↦ (G.bridgeReachSet x y).ncard * (G.bridgeReachSet y x).ncard,
    fun _ _ ↦ Nat.mul_comm _ _⟩ e

theorem edgeVertexSideProd_def (G : SimpleGraph V) (e : Sym2 V) : G.edgeVertexSideProd e =
    Sym2.lift ⟨fun x y ↦ (G.bridgeReachSet x y).ncard * (G.bridgeReachSet y x).ncard,
      fun _ _ ↦ Nat.mul_comm _ _⟩ e := rfl

@[simp]
theorem edgeVertexSideProd_mk (G : SimpleGraph V) (x y : V) : G.edgeVertexSideProd s(x, y) =
    (G.bridgeReachSet x y).ncard * (G.bridgeReachSet y x).ncard := rfl

/-- Product of peripheral side cardinalities across `e = s(x, y)`. -/
@[expose] noncomputable def edgePeripheralSideProd (G : SimpleGraph V) (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun x y ↦ (G.bridgeReachSet x y ∩ G.periphery).ncard *
    (G.bridgeReachSet y x ∩ G.periphery).ncard, fun _ _ ↦ Nat.mul_comm _ _⟩ e

theorem edgePeripheralSideProd_def (G : SimpleGraph V) (e : Sym2 V) : G.edgePeripheralSideProd e =
    Sym2.lift ⟨fun x y ↦ (G.bridgeReachSet x y ∩ G.periphery).ncard *
      (G.bridgeReachSet y x ∩ G.periphery).ncard, fun _ _ ↦ Nat.mul_comm _ _⟩ e := rfl

@[simp]
theorem edgePeripheralSideProd_mk (G : SimpleGraph V) (x y : V) :
    G.edgePeripheralSideProd s(x, y) = (G.bridgeReachSet x y ∩ G.periphery).ncard *
      (G.bridgeReachSet y x ∩ G.periphery).ncard := rfl

/-- Graph isomorphisms preserve `edgeVertexSideProd`. -/
theorem Iso.edgeVertexSideProd_eq (f : G ≃g H) (e : Sym2 V) :
    H.edgeVertexSideProd (Sym2.map f e) = G.edgeVertexSideProd e := by
  induction e using Sym2.ind with | _ x y =>
    change H.edgeVertexSideProd s(f x, f y) = G.edgeVertexSideProd s(x, y)
    rw [edgeVertexSideProd_mk, edgeVertexSideProd_mk, ← f.image_bridgeReachSet x y,
      ← f.image_bridgeReachSet y x, Set.ncard_image_of_injective _ f.injective,
      Set.ncard_image_of_injective _ f.injective]

/-- Graph isomorphisms preserve `edgePeripheralSideProd`. -/
theorem Iso.edgePeripheralSideProd_eq (f : G ≃g H) (e : Sym2 V) :
    H.edgePeripheralSideProd (Sym2.map f e) = G.edgePeripheralSideProd e := by
  induction e using Sym2.ind with | _ x y =>
    change H.edgePeripheralSideProd s(f x, f y) = G.edgePeripheralSideProd s(x, y)
    rw [edgePeripheralSideProd_mk, edgePeripheralSideProd_mk, ← f.image_bridgeReachSet x y,
      ← f.image_bridgeReachSet y x, ← f.image_periphery, ← Set.image_inter f.injective,
      ← Set.image_inter f.injective, Set.ncard_image_of_injective _ f.injective,
      Set.ncard_image_of_injective _ f.injective]

private lemma IsTree.finsum_dist_div_two_eq_finsum_edgeSet [Finite V] (hT : G.IsTree)
    (S : Set V) :
    (∑ᶠ u ∈ S, ∑ᶠ v ∈ S, G.dist u v) / 2 = ∑ᶠ e ∈ G.edgeSet, Sym2.lift ⟨fun x y ↦
      (G.bridgeReachSet x y ∩ S).ncard * (G.bridgeReachSet y x ∩ S).ncard,
      fun _ _ ↦ Nat.mul_comm _ _⟩ e := by
  classical
  have _ : Fintype V := Fintype.ofFinite V; let s := S.toFinset
  rw [← G.coe_edgeFinset, finsum_mem_coe_finset]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [G.two_mul_finsum_dist_div_two S.coe_toFinset]
  have hdist : ∀ u v : V, G.dist u v =
      ∑ e ∈ G.edgeFinset, if e ∈ (hT.uniquePath u v).edges then 1 else 0 := fun u v ↦ by
    have hsub : (hT.uniquePath u v).edges.toFinset ⊆ G.edgeFinset := fun e he ↦
      G.mem_edgeFinset.mpr ((hT.uniquePath u v).edges_subset_edgeSet (List.mem_toFinset.mp he))
    rw [← hT.uniquePath_length_eq_dist u v, ← Walk.length_edges,
      ← List.toFinset_card_of_nodup (hT.uniquePath_isPath u v).isTrail.edges_nodup,
      Finset.card_eq_sum_ones,
      ← Finset.sum_subset hsub (fun e _ he ↦ by simp [List.mem_toFinset.not.mp he])]
    exact Finset.sum_congr rfl fun e he ↦ by simp [List.mem_toFinset.mp he]
  simp_rw [hdist]
  rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    have hbr := (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) (G.mem_edgeFinset.mp he)
    have hcompl : (G.edgeSide x y)ᶜ = G.edgeSide y x := hbr.compl_edgeSide hT.connected.preconnected
    have hcompl' : (G.edgeSide y x)ᶜ = G.edgeSide x y := by rw [← hcompl, compl_compl]
    have hdisj : Disjoint (G.edgeSide x y ∩ s) (G.edgeSide y x ∩ s) :=
      hbr.disjoint_edgeSide.mono Finset.inter_subset_left Finset.inter_subset_left
    have hunion : (G.edgeSide x y ∩ s) ∪ (G.edgeSide y x ∩ s) = s := by
      ext z; simp only [Finset.mem_union, Finset.mem_inter, ← hcompl, Finset.mem_compl]; tauto
    have hside : ∀ (a b : V), (∀ u v : V, u ∈ G.edgeSide a b →
          (s(a, b) ∈ (hT.uniquePath u v).edges ↔ v ∈ G.edgeSide b a)) →
        (∑ u ∈ G.edgeSide a b ∩ s, ∑ v ∈ s,
          if s(a, b) ∈ (hT.uniquePath u v).edges then 1 else 0) =
          (G.edgeSide a b ∩ s).card * (G.edgeSide b a ∩ s).card := fun a b hiff ↦ by
      have hinner : ∀ u ∈ G.edgeSide a b ∩ s,
          (∑ v ∈ s, if s(a, b) ∈ (hT.uniquePath u v).edges then 1 else 0) =
            (G.edgeSide b a ∩ s).card := fun u hu ↦ by
        rw [Finset.sum_congr rfl (fun v hv ↦ by
            simp [hiff u v (Finset.mem_inter.mp hu).1, hv] :
            ∀ v ∈ s, (if s(a, b) ∈ (hT.uniquePath u v).edges then 1 else 0) =
              if v ∈ G.edgeSide b a ∩ s then 1 else 0),
          ← Finset.sum_subset (s₁ := G.edgeSide b a ∩ s) Finset.inter_subset_right
            (fun v _ hv ↦ ite_eq_right_iff.mpr fun h ↦ (hv h).elim),
          Finset.sum_congr rfl (fun v hv ↦ ite_eq_left_iff.mpr fun h ↦ (h hv).elim)]; simp
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    have hsplit : ∑ u ∈ s, ∑ v ∈ s, (if s(x, y) ∈ (hT.uniquePath u v).edges then 1 else 0) =
        (∑ u ∈ G.edgeSide x y ∩ s, ∑ v ∈ s,
          if s(x, y) ∈ (hT.uniquePath u v).edges then 1 else 0) +
        (∑ u ∈ G.edgeSide y x ∩ s, ∑ v ∈ s,
          if s(y, x) ∈ (hT.uniquePath u v).edges then 1 else 0) := by
      simp_rw [Sym2.eq_swap (a := y)]; rw [← Finset.sum_union hdisj, hunion]
    rw [hsplit, hside x y fun u v hu ↦ by
        rw [(hT.uniquePath_isPath u v).mem_edges_iff_notMem_edgeSide hT.isAcyclic hu,
          ← Finset.mem_compl, hcompl],
      hside y x fun u v hu ↦ by
        rw [(hT.uniquePath_isPath u v).mem_edges_iff_notMem_edgeSide hT.isAcyclic hu,
          ← Finset.mem_compl, hcompl']]
    dsimp only [Sym2.lift_mk]
    rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, Finset.coe_inter, Finset.coe_inter,
      G.coe_edgeSide_eq_bridgeReachSet, G.coe_edgeSide_eq_bridgeReachSet, S.coe_toFinset]; ring

/-- **Wiener's tree edge-cut theorem** for canonical `G.wienerIndex` over `G.edgeFinset`. -/
theorem IsTree.wienerIndex_eq_sum_edgeVertexSideProd [Fintype V] [DecidableRel G.Adj]
    (hT : G.IsTree) : G.wienerIndex = ∑ e ∈ G.edgeFinset, G.edgeVertexSideProd e := by
  have h := hT.finsum_dist_div_two_eq_finsum_edgeSet Set.univ
  simp only [finsum_mem_univ, Set.inter_univ, ← edgeVertexSideProd_def] at h
  rw [← G.coe_edgeFinset, finsum_mem_coe_finset] at h
  rw [G.wienerIndex_def, wienerDoubleSum_def]
  simpa [distSum_def, finsum_eq_sum_of_fintype] using h

/-- **Peripheral Wiener tree edge-cut theorem** (`∑ᶠ` over `G.edgeSet`, no `[DecidableRel]`). -/
theorem IsTree.peripheralWienerIndex_eq_finsum_edgeSet [Finite V] (hT : G.IsTree) :
    G.peripheralWienerIndex = ∑ᶠ e ∈ G.edgeSet, G.edgePeripheralSideProd e :=
  hT.finsum_dist_div_two_eq_finsum_edgeSet G.periphery

/-- **Peripheral Wiener tree edge-cut theorem** (`Finset.sum` over `G.edgeFinset`). -/
theorem IsTree.peripheralWienerIndex_eq_sum_edgeFinset [Fintype V] [DecidableRel G.Adj]
    (hT : G.IsTree) : G.peripheralWienerIndex = ∑ e ∈ G.edgeFinset, G.edgePeripheralSideProd e := by
  rw [hT.peripheralWienerIndex_eq_finsum_edgeSet, ← G.coe_edgeFinset, finsum_mem_coe_finset]

end TreeEdgeCuts

/-! ### 6. Concrete Examples (`pathGraph 3` and `cycleGraph 4`) -/

section Examples

/-- The periphery of `pathGraph 3` consists of its two endpoints `0` and `2`. -/
theorem periphery_pathGraph_three : (pathGraph 3).periphery = ({0, 2} : Set (Fin 3)) := by
  have hecc : ∀ i : Fin 3, (pathGraph 3).eccent i = ↑(max i.val (2 - i.val)) := fun i ↦
    le_antisymm ((eccent_le_iff _ _).mpr fun j ↦ by rw [edist_pathGraph]; fin_cases i <;>
      fin_cases j <;> decide) <| by
      fin_cases i <;>
        [exact (le_of_eq (by simp [edist_pathGraph])).trans (edist_le_eccent (v := 2));
         exact (le_of_eq (by simp [edist_pathGraph])).trans (edist_le_eccent (v := 0));
         exact (le_of_eq (by simp [edist_pathGraph])).trans (edist_le_eccent (v := 0))]
  ext i; rw [mem_periphery_iff, hecc i, ediam_pathGraph]; fin_cases i <;> decide

/-- `pathGraph 3` is not a peripheral graph. -/
theorem not_isPeripheralGraph_pathGraph_three : ¬ (pathGraph 3).IsPeripheralGraph := by
  rw [isPeripheralGraph_iff, periphery_pathGraph_three]
  intro h; have h1 := h.symm ▸ Set.mem_univ (1 : Fin 3); revert h1; decide

/-- The leaf set of `pathGraph 3` is `{0, 2}`. -/
theorem leafSet_pathGraph_three : (pathGraph 3).leafSet = ({0, 2} : Set (Fin 3)) := by
  ext i; rw [mem_leafSet_iff, isLeaf_iff_degree_eq_one]; fin_cases i <;> decide

/-- Explicit peripheral Wiener index `(pathGraph 3).peripheralWienerIndex = 2`. -/
theorem peripheralWienerIndex_pathGraph_three : (pathGraph 3).peripheralWienerIndex = 2 := by
  have hp : (pathGraph 3).peripheryFinset = {0, 2} := by ext i; simp [periphery_pathGraph_three]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    (((pathGraph 3).two_mul_peripheralWienerIndex_eq_sum.trans (by rw [hp])).trans
      (by simp_rw [dist_pathGraph]; decide))

/-- Explicit terminal Wiener index `(pathGraph 3).terminalWienerIndex = 2`. -/
theorem terminalWienerIndex_pathGraph_three : (pathGraph 3).terminalWienerIndex = 2 := by
  rw [terminalWienerIndex_def, leafSet_pathGraph_three, ← periphery_pathGraph_three,
    ← peripheralWienerIndex_def, peripheralWienerIndex_pathGraph_three]

private def cycleGraphFourIsoBoxProd : cycleGraph 4 ≃g pathGraph 2 □ pathGraph 2 where
  toFun | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 1) | 3 => (1, 0)
  invFun | (0, 0) => 0 | (0, 1) => 1 | (1, 1) => 2 | (1, 0) => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  map_rel_iff' {i j} := by
    simp only [Equiv.coe_fn_mk, boxProd_adj, pathGraph_adj, cycleGraph_adj]
    fin_cases i <;> fin_cases j <;> decide

/-- `cycleGraph 4` is a peripheral graph. -/
theorem isPeripheralGraph_cycleGraph_four : (cycleGraph 4).IsPeripheralGraph := by
  rw [cycleGraphFourIsoBoxProd.isPeripheralGraph_iff, isPeripheralGraph_iff,
    periphery_boxProd (connected_pathGraph_add_one 1) (connected_pathGraph_add_one 1),
    pathGraph_two_eq_top, periphery_top]; simp

/-- `cycleGraph 4` has no leaves (`leafSet = ∅`). -/
theorem leafSet_cycleGraph_four : (cycleGraph 4).leafSet = ∅ := by
  ext i; rw [mem_leafSet_iff, isLeaf_iff_degree_eq_one]; fin_cases i <;> decide

/-- Explicit peripheral Wiener index `(cycleGraph 4).peripheralWienerIndex = 8`. -/
theorem peripheralWienerIndex_cycleGraph_four : (cycleGraph 4).peripheralWienerIndex = 8 := by
  have hw4 : (cycleGraph 4).wienerIndex = 8 := by
    rw [cycleGraphFourIsoBoxProd.wienerIndex_eq,
      wienerIndex_boxProd (connected_pathGraph_add_one 1) (connected_pathGraph_add_one 1),
      pathGraph_two_eq_top, top_wienerIndex]
    decide
  rw [isPeripheralGraph_cycleGraph_four.peripheralWienerIndex_eq, hw4]

/-- Explicit terminal Wiener index `(cycleGraph 4).terminalWienerIndex = 0`. -/
theorem terminalWienerIndex_cycleGraph_four : (cycleGraph 4).terminalWienerIndex = 0 := by
  rw [terminalWienerIndex_def, leafSet_cycleGraph_four]; simp

end Examples

end BoundsAndCuts

end SimpleGraph
