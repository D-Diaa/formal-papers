module

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import TauCeti.Combinatorics.Graph.LineGraph

import PaperLib.Combinatorics.EdgeColoring.LineGraphGallai
import PaperLib.Combinatorics.SimpleGraph.Kempe.DegreeChoosability

/-!
# Precoloring Extension for Edge Colorings of Multigraphs

This module establishes precoloring extension for proper edge colorings of loopless multigraphs
with finitely many edges, following the list-edge-coloring method of Edwards, Girão,
van den Heuvel, Kang, Puleo, and Sereni (2018) via the degree-choosability characterization of
Gallai trees due to Borodin (1977) and Erdős, Rubin, and Taylor (1980).

Given a loopless multigraph `G : Graph α β` with `[Finite E(G)]`, maximum vertex incidence count
at most `Δ` (`3 ≤ Δ`), and a proper precoloring `c₀ : β → γ` on an edge subset `P ⊆ E(G)` incident
to at most `Δ - 2` precolored edges at each vertex, any palette `γ` of cardinality at least
`2 * Δ - 2` admits a global proper edge coloring `c : G.EdgeColoring γ` extending `c₀` on `P`.

## Main declarations

- **Line-graph degree identity and bounds**: `Graph.degree_lineGraph_add_ncard_eq`,
  `Graph.degree_lineGraph_le`, `Graph.degree_lineGraph_le_two_mul_sub_two`.
- **Precoloring predicates and API**: `Graph.IsProperPrecoloring`,
  `Graph.isProperPrecoloring_def`, `Graph.isProperPrecoloring_iff`,
  `Graph.isProperPrecoloring_empty`, `Graph.ExtendsPrecoloring`, `Graph.extendsPrecoloring_def`,
  `Graph.extendsPrecoloring_iff`, `Graph.extendsPrecoloring_empty`.
- **Precoloring extension and corollaries**:
  `Graph.exists_edgeColoring_extending_of_precolorDegree_le`,
  `Graph.nonempty_edgeColoring_two_mul_sub_two`,
  `Graph.exists_edgeColoring_matching_at_vertex`.
- **Sharpness and non-vacuity witnesses**:
  `Graph.incidenceCount_ofSimpleGraph_cycleGraph_three`,
  `Graph.not_nonempty_edgeColoring_ofSimpleGraph_cycleGraph_three`,
  `Graph.precolorObstruction`, `Graph.precolorObstructionColoring`,
  `Graph.precolorObstruction_incidenceCount_le`, `Graph.isProperPrecoloring_precolorObstruction`,
  `Graph.not_exists_edgeColoring_extending_precolorObstruction`,
  `Graph.exists_edgeColoring_extending_precolorObstruction_reduced`.
-/

public section

namespace Graph

section LineGraphDegree

variable {α β : Type*}

/-- **Exact line-graph degree identity for loopless multigraphs.** For any edge `e : E(G)` linking
`u` and `v` in a loopless multigraph `G` with finitely many edges, the degree of `e` in
`G.lineGraph` plus the multiplicity of `{u, v}` plus `1` equals the sum of the incidence counts at
`u` and `v`. -/
theorem degree_lineGraph_add_ncard_eq (G : Graph α β) [G.Loopless] [Fintype E(G)]
    [DecidableRel G.lineGraph.Adj] {e : E(G)} {u v : α} (hlink : G.IsLink e.1 u v) :
    G.lineGraph.degree e + {f : β | G.IsLink f u v}.ncard + 1 =
      G.incidenceCount u + G.incidenceCount v := by
  have huv : u ≠ v := hlink.ne
  have hinter : G.incidenceSet u ∩ G.incidenceSet v = {f : β | G.IsLink f u v} := by
    ext f
    simp only [Set.mem_inter_iff, mem_incidenceSet, Set.mem_ofPred_eq]
    refine ⟨fun ⟨⟨w, hfuw⟩, hfv⟩ ↦ ?_, fun hf ↦ ⟨hf.inc_left, hf.inc_right⟩⟩
    rcases hfv.eq_or_eq_of_isLink hfuw with rfl | rfl
    · exact (huv rfl).elim
    · exact hfuw
  have himg : Subtype.val '' G.lineGraph.neighborSet e =
      (G.incidenceSet u ∪ G.incidenceSet v) \ {e.1} := by
    ext g
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, lineGraph_adj, Set.mem_sdiff,
      Set.mem_union, mem_incidenceSet, Set.mem_singleton_iff]
    constructor
    · rintro ⟨f, ⟨hne, x, hex, hfx⟩, rfl⟩
      refine ⟨?_, fun hge ↦ hne (Subtype.ext hge.symm)⟩
      rcases hex.eq_or_eq_of_isLink hlink with rfl | rfl
      · exact Or.inl hfx
      · exact Or.inr hfx
    · rintro ⟨hinc, hne⟩
      have hgE : g ∈ E(G) := hinc.elim Inc.edge_mem Inc.edge_mem
      refine ⟨⟨g, hgE⟩, ⟨fun h ↦ hne (congrArg Subtype.val h.symm), ?_⟩, rfl⟩
      rcases hinc with hgu | hgv
      · exact ⟨u, hlink.inc_left, hgu⟩
      · exact ⟨v, hlink.inc_right, hgv⟩
  have hfin_u : (G.incidenceSet u).Finite := G.finite_incidenceSet u
  have hfin_v : (G.incidenceSet v).Finite := G.finite_incidenceSet v
  have hdeg : ((G.incidenceSet u ∪ G.incidenceSet v) \ {e.1}).ncard = G.lineGraph.degree e := by
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective,
      SimpleGraph.ncard_neighborSet]
  have hsdiff : ((G.incidenceSet u ∪ G.incidenceSet v) \ {e.1}).ncard + 1 =
      (G.incidenceSet u ∪ G.incidenceSet v).ncard :=
    Set.ncard_sdiff_singleton_add_one (Or.inl hlink.inc_left) (hfin_u.union hfin_v)
  have hunion := Set.ncard_union_add_ncard_inter (G.incidenceSet u) (G.incidenceSet v) hfin_u hfin_v
  rw [hinter, ← incidenceCount_def, ← incidenceCount_def] at hunion
  omega

/-- **Line-graph degree bound for loopless multigraphs.** For any edge `e : E(G)` linking `u` and
`v` in a loopless multigraph `G` with finitely many edges,
`G.lineGraph.degree e + {f | G.IsLink f u v}.ncard + 1 ≤ G.incidenceCount u + G.incidenceCount v`.
-/
theorem degree_lineGraph_le (G : Graph α β) [G.Loopless] [Fintype E(G)]
    [DecidableRel G.lineGraph.Adj] {e : E(G)} {u v : α} (hlink : G.IsLink e.1 u v) :
    G.lineGraph.degree e + {f : β | G.IsLink f u v}.ncard + 1 ≤
      G.incidenceCount u + G.incidenceCount v :=
  (G.degree_lineGraph_add_ncard_eq hlink).le

/-- **Uniform `2 * Δ - 2` line-graph degree bound.** In a loopless multigraph `G` with finitely
many edges whose vertices have incidence count at most `Δ`, every edge has degree at most
`2 * Δ - 2` in `G.lineGraph`. -/
theorem degree_lineGraph_le_two_mul_sub_two (G : Graph α β) [G.Loopless] [Fintype E(G)]
    [DecidableRel G.lineGraph.Adj] {Δ : ℕ} (hdeg : ∀ x ∈ V(G), G.incidenceCount x ≤ Δ)
    (e : E(G)) : G.lineGraph.degree e ≤ 2 * Δ - 2 := by
  obtain ⟨u, v, hlink⟩ := (G.edge_mem_iff_exists_isLink e.1).mp e.2
  have hfin : {f : β | G.IsLink f u v}.Finite :=
    (Set.finite_coe_iff.mp inferInstance).subset fun _ hf ↦ hf.edge_mem
  have hpos : 0 < {f : β | G.IsLink f u v}.ncard := Set.Nonempty.ncard_pos hfin ⟨e.1, hlink⟩
  have hu := hdeg u hlink.left_mem
  have hv := hdeg v hlink.right_mem
  have heq := G.degree_lineGraph_add_ncard_eq hlink
  omega

end LineGraphDegree

section PrecoloringDefs

variable {α β γ : Type*}

/-- A subset `P : Set β` of edge identities together with a color assignment `c₀ : β → γ` is a
**proper precoloring** of a multigraph `G` if `P ⊆ E(G)` and any two distinct edges in `P` sharing
an incident vertex receive distinct colors under `c₀`. -/
def IsProperPrecoloring (G : Graph α β) (P : Set β) (c₀ : β → γ) : Prop :=
  P ⊆ E(G) ∧
    ∀ ⦃e₁ e₂ : β⦄ ⦃x : α⦄, e₁ ∈ P → e₂ ∈ P → e₁ ≠ e₂ → G.Inc e₁ x → G.Inc e₂ x → c₀ e₁ ≠ c₀ e₂

/-- Definitional expansion of `Graph.IsProperPrecoloring`. -/
theorem isProperPrecoloring_def (G : Graph α β) (P : Set β) (c₀ : β → γ) :
    G.IsProperPrecoloring P c₀ =
      (P ⊆ E(G) ∧ ∀ ⦃e₁ e₂ : β⦄ ⦃x : α⦄,
        e₁ ∈ P → e₂ ∈ P → e₁ ≠ e₂ → G.Inc e₁ x → G.Inc e₂ x → c₀ e₁ ≠ c₀ e₂) := by
  rfl

@[simp, grind =]
theorem isProperPrecoloring_iff {G : Graph α β} {P : Set β} {c₀ : β → γ} :
    G.IsProperPrecoloring P c₀ ↔
      P ⊆ E(G) ∧ ∀ ⦃e₁ e₂ : β⦄ ⦃x : α⦄,
        e₁ ∈ P → e₂ ∈ P → e₁ ≠ e₂ → G.Inc e₁ x → G.Inc e₂ x → c₀ e₁ ≠ c₀ e₂ := by
  rfl

/-- The empty edge set carries a proper precoloring for any color function. -/
theorem isProperPrecoloring_empty (G : Graph α β) (c₀ : β → γ) :
    G.IsProperPrecoloring ∅ c₀ :=
  ⟨Set.empty_subset _, fun _ _ _ h ↦ False.elim h⟩

/-- A proper edge coloring `c : G.EdgeColoring γ` **extends** the precoloring `(P, c₀)` if `c`
agrees with `c₀` on every edge of `G` belonging to `P`. -/
def ExtendsPrecoloring (G : Graph α β) (P : Set β) (c₀ : β → γ) (c : G.EdgeColoring γ) : Prop :=
  ∀ e : E(G), e.1 ∈ P → c e = c₀ e.1

/-- Definitional expansion of `Graph.ExtendsPrecoloring`. -/
theorem extendsPrecoloring_def (G : Graph α β) (P : Set β) (c₀ : β → γ) (c : G.EdgeColoring γ) :
    G.ExtendsPrecoloring P c₀ c = ∀ e : E(G), e.1 ∈ P → c e = c₀ e.1 := by
  rfl

@[simp, grind =]
theorem extendsPrecoloring_iff {G : Graph α β} {P : Set β} {c₀ : β → γ} {c : G.EdgeColoring γ} :
    G.ExtendsPrecoloring P c₀ c ↔ ∀ e : E(G), e.1 ∈ P → c e = c₀ e.1 := by
  rfl

/-- Every proper edge coloring extends the empty precoloring. -/
theorem extendsPrecoloring_empty (G : Graph α β) (c₀ : β → γ) (c : G.EdgeColoring γ) :
    G.ExtendsPrecoloring ∅ c₀ c :=
  fun _ h ↦ False.elim h

end PrecoloringDefs

section MultigraphComponentHelpers

private lemma even_of_disjoint_union_const_on_cycle {γ : Type*} [DecidableEq γ] {r : ℕ}
    (C_P : Fin (r + 3) → Finset γ) (hpos : 0 < (C_P 0).card)
    (hdisj : ∀ i : Fin (r + 3), Disjoint (C_P i) (C_P (i + 1)))
    (hunion : ∀ i : Fin (r + 3), C_P i ∪ C_P (i + 1) = C_P (i + 1) ∪ C_P (i + 1 + 1)) :
    Even (r + 3) := by
  have hstep2 : ∀ i : Fin (r + 3), C_P i = C_P (i + 1 + 1) := fun i ↦
    calc C_P i = (C_P i ∪ C_P (i + 1)) \ C_P (i + 1) :=
          (Finset.union_sdiff_cancel_right (hdisj i)).symm
      _ = (C_P (i + 1) ∪ C_P (i + 1 + 1)) \ C_P (i + 1) := by rw [hunion i]
      _ = C_P (i + 1 + 1) := Finset.union_sdiff_cancel_left (hdisj (i + 1))
  let twoStep : ℕ → Fin (r + 3) := Nat.rec 0 fun _ x ↦ x + 1 + 1
  have hC_twoStep : ∀ t : ℕ, C_P 0 = C_P (twoStep t) := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih => exact ih.trans (hstep2 (twoStep t))
  have hval_twoStep : ∀ t : ℕ, (twoStep t).val = (2 * t) % (r + 3) := fun t ↦ by
    induction t with
    | zero => simp [twoStep]
    | succ t ih =>
      change (twoStep t + 1 + 1).val = (2 * (t + 1)) % (r + 3)
      rw [Fin.val_add, Fin.val_add, Fin.val_one' (r + 3),
        Nat.mod_eq_of_lt (by omega : 1 < r + 3), Nat.mod_add_mod, ih, add_assoc, Nat.mod_add_mod,
        show 2 * t + (1 + 1) = 2 * (t + 1) by omega]
  rcases Nat.even_or_odd (r + 3) with heven | ⟨k, hk⟩
  · exact heven
  · exfalso
    have h1 : twoStep (k + 1) = 1 := by
      apply Fin.ext
      rw [hval_twoStep (k + 1), Fin.val_one' (r + 3), Nat.mod_eq_of_lt (by omega : 1 < r + 3),
        show 2 * (k + 1) = 1 + (r + 3) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : 1 < r + 3)]
    have heq01 : C_P 0 = C_P 1 := h1 ▸ hC_twoStep (k + 1)
    have hempty : C_P 0 = ∅ := disjoint_self.mp (heq01 ▸ hdisj 0)
    simp [hempty] at hpos

private lemma exists_simpleGraph_of_mult_one_component {α β : Type*} {H : Graph α β} [H.Loopless]
    [Finite E(H)] (C : H.lineGraph.ConnectedComponent)
    (hmult : ∀ ⦃e : E(H)⦄ ⦃u v : α⦄, e ∈ C.supp → H.IsLink e.1 u v →
      {f : β | H.IsLink f u v}.ncard = 1) :
    ∃ (V_C : Set α) (_ : Fintype V_C) (S_C : SimpleGraph V_C)
      (φ : C.toSimpleGraph ≃g S_C.lineGraph),
      S_C.Connected ∧
      (∀ x : V_C, x.1 ∈ V(H) ∧ (∃ e ∈ C.supp, H.Inc e.1 x.1) ∧
        (S_C.neighborSet x).ncard = H.incidenceCount x.1) ∧
      (∀ (e : C) (x y : V_C), (φ e).1 = s(x, y) ↔ H.IsLink e.1.1 x.1 y.1) := by
  classical
  have _ := Fintype.ofFinite E(H)
  let V_C : Set α := {u : α | ∃ e ∈ C.supp, H.Inc e.1 u}
  have hmem_supp : ∀ ⦃u : α⦄ ⦃f : β⦄, u ∈ V_C → (hf : H.Inc f u) → ⟨f, hf.edge_mem⟩ ∈ C.supp := by
    rintro u f ⟨e₀, he₀, hinc₀⟩ hf
    by_cases hef : (⟨f, hf.edge_mem⟩ : E(H)) = e₀
    · exact hef ▸ he₀
    · exact C.mem_supp_of_adj_mem_supp he₀ (H.lineGraph_adj.mpr ⟨Ne.symm hef, u, hinc₀, hf⟩)
  have hV_fin : V_C.Finite := by
    have hsub : V_C ⊆ ⋃ e : E(H), {u : α | H.Inc e.1 u} :=
      fun _ ⟨e, _, h⟩ ↦ Set.mem_iUnion.mpr ⟨e, h⟩
    refine (Set.finite_iUnion fun e ↦ ?_).subset hsub
    obtain ⟨u, v, hlink⟩ := (H.edge_mem_iff_exists_isLink e.1).mp e.2
    refine ((Set.finite_singleton v).insert u).subset fun w hw ↦ ?_
    rcases hw.eq_or_eq_of_isLink hlink with rfl | rfl <;> simp
  let _ : Fintype V_C := hV_fin.fintype
  let S_C : SimpleGraph V_C :=
    { Adj := fun x y ↦ H.Adj x.1 y.1
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun x ⟨e, hlink⟩ ↦ H.not_isLoopAt e x.1 hlink⟩ }
  have huniq : ∀ ⦃f₁ f₂ : β⦄ ⦃u v : α⦄, u ∈ V_C → H.IsLink f₁ u v → H.IsLink f₂ u v → f₁ = f₂ :=
    fun f₁ f₂ u v hu hf₁ hf₂ ↦
      (Set.ncard_le_one_iff ((Set.finite_coe_iff.mp inferInstance).subset
        fun _ (hg : _ ∈ {f : β | H.IsLink f u v}) ↦ hg.edge_mem)).mp
        (hmult (hmem_supp hu hf₁.inc_left) hf₁).le hf₁ hf₂
  have hdeg_eq : ∀ x : V_C, (S_C.neighborSet x).ncard = H.incidenceCount x.1 := fun x ↦ by
    rw [incidenceCount_def]
    symm
    refine Set.ncard_congr
      (fun f (hf : f ∈ H.incidenceSet x.1) ↦
        (⟨hf.choose, ⟨f, hf.choose_spec.edge_mem⟩, hmem_supp x.2 hf.choose_spec.inc_left,
          hf.choose_spec.inc_right⟩ : V_C))
      (fun f hf ↦ ⟨f, hf.choose_spec⟩)
      (fun _ _ hf₁ hf₂ heq ↦ huniq x.2 hf₁.choose_spec ((Subtype.mk.inj heq) ▸ hf₂.choose_spec))
      (fun _ ⟨f, hf⟩ ↦ ⟨f, hf.inc_left, Subtype.ext (hf.inc_left.choose_spec.right_unique hf)⟩)
  let toEdge : C → S_C.edgeSet := fun e ↦
    let hex := (H.edge_mem_iff_exists_isLink e.1.1).mp e.1.2
    let u : V_C := ⟨hex.choose, e.1, e.2, hex.choose_spec.choose_spec.inc_left⟩
    let v : V_C := ⟨hex.choose_spec.choose, e.1, e.2, hex.choose_spec.choose_spec.inc_right⟩
    ⟨s(u, v), (S_C.mem_edgeSet).mpr ⟨e.1.1, hex.choose_spec.choose_spec⟩⟩
  have hspec : ∀ (e : C) (x y : V_C), (toEdge e).1 = s(x, y) ↔ H.IsLink e.1.1 x.1 y.1 := by
    intro e x y
    let hex := (H.edge_mem_iff_exists_isLink e.1.1).mp e.1.2
    have hlink := hex.choose_spec.choose_spec
    change s((⟨hex.choose, _⟩ : V_C), ⟨hex.choose_spec.choose, _⟩) = s(x, y) ↔ _
    rw [Sym2.eq_iff]
    refine ⟨?_, fun hxy ↦ (hlink.eq_and_eq_or_eq_and_eq hxy).imp
      (fun ⟨hx, hy⟩ ↦ ⟨Subtype.ext hx, Subtype.ext hy⟩)
      (fun ⟨hx, hy⟩ ↦ ⟨Subtype.ext hx, Subtype.ext hy⟩)⟩
    rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · rw [← congrArg Subtype.val hx, ← congrArg Subtype.val hy]; exact hlink
    · rw [← congrArg Subtype.val hy, ← congrArg Subtype.val hx]; exact hlink.symm
  have htoEdge_inj : Function.Injective toEdge := fun e₁ e₂ h ↦ by
    obtain ⟨x, y, he₂⟩ : ∃ x y : V_C, (toEdge e₂).1 = s(x, y) :=
      Sym2.ind (fun x y ↦ ⟨x, y, rfl⟩) (toEdge e₂).1
    exact Subtype.ext (Subtype.ext (huniq x.2
      ((hspec e₁ x y).mp ((congrArg Subtype.val h).trans he₂)) ((hspec e₂ x y).mp he₂)))
  have htoEdge_surj : Function.Surjective toEdge := by
    rintro ⟨w, hw⟩
    refine Sym2.ind (fun x y hxy ↦ ?_) w hw
    obtain ⟨f, hf⟩ : H.Adj x.1 y.1 := (S_C.mem_edgeSet).mp hxy
    exact ⟨⟨⟨f, hf.edge_mem⟩, hmem_supp x.2 hf.inc_left⟩, Subtype.ext ((hspec _ x y).mpr hf)⟩
  let φ : C.toSimpleGraph ≃g S_C.lineGraph :=
    { toEquiv := Equiv.ofBijective toEdge ⟨htoEdge_inj, htoEdge_surj⟩
      map_rel_iff' := fun {e₁ e₂} ↦ by
        change S_C.lineGraph.Adj (toEdge e₁) (toEdge e₂) ↔ H.lineGraph.Adj e₁.1 e₂.1
        rw [SimpleGraph.lineGraph_adj_iff_exists, H.lineGraph_adj]
        have hmem_iff : ∀ (e : C) (z : V_C), z ∈ (toEdge e).1 ↔ H.Inc e.1.1 z.1 := fun e z ↦ by
          obtain ⟨x, y, he⟩ : ∃ x y : V_C, (toEdge e).1 = s(x, y) :=
            Sym2.ind (fun x y ↦ ⟨x, y, rfl⟩) (toEdge e).1
          have hlink := (hspec e x y).mp he
          rw [he, Sym2.mem_iff]
          exact ⟨fun h ↦ h.elim (fun hzx ↦ (congrArg Subtype.val hzx) ▸ hlink.inc_left)
            (fun hzy ↦ (congrArg Subtype.val hzy) ▸ hlink.inc_right),
            fun hinc ↦ (hinc.eq_or_eq_of_isLink hlink).imp Subtype.ext Subtype.ext⟩
        constructor
        · rintro ⟨hne, z, hz₁, hz₂⟩
          exact ⟨Subtype.val_injective.ne (htoEdge_inj.ne_iff.mp hne),
            z.1, (hmem_iff e₁ z).mp hz₁, (hmem_iff e₂ z).mp hz₂⟩
        · rintro ⟨hne, z, hz₁, hz₂⟩
          let z_C : V_C := ⟨z, e₁.1, e₁.2, hz₁⟩
          exact ⟨htoEdge_inj.ne (fun h ↦ hne (congrArg Subtype.val h)),
            z_C, (hmem_iff e₁ z_C).mpr hz₁, (hmem_iff e₂ z_C).mpr hz₂⟩ }
  have hinc_reach : ∀ {e : E(H)} {x y : V_C}, H.Inc e.1 x.1 → H.Inc e.1 y.1 →
      S_C.Reachable x y := fun {e x y} hx hy ↦ by
    by_cases hxy : x = y
    · exact hxy ▸ SimpleGraph.Reachable.refl x
    · obtain ⟨w, hlink⟩ := hx
      rcases hy.eq_or_eq_of_isLink hlink with hyx | hyw
      · exact (hxy (Subtype.ext hyx.symm)).elim
      · exact SimpleGraph.Adj.reachable ⟨e.1, hyw ▸ hlink⟩
  have hwalk : ∀ {e₁ e₂ : E(H)} (p : H.lineGraph.Walk e₁ e₂) (he₁ : e₁ ∈ C.supp)
      {x y : V_C}, H.Inc e₁.1 x.1 → H.Inc e₂.1 y.1 → S_C.Reachable x y := by
    intro e₁ e₂ p
    induction p with
    | nil => exact fun _ _ _ hx hy ↦ hinc_reach hx hy
    | @cons a b _ hadj q ih =>
      intro ha x y hx hy
      obtain ⟨_, z, haz, hbz⟩ := H.lineGraph_adj.mp hadj
      exact (hinc_reach hx haz).trans
        (ih (C.mem_supp_of_adj_mem_supp ha hadj) (x := ⟨z, a, ha, haz⟩) hbz hy)
  obtain ⟨e₀, he₀⟩ := C.nonempty_supp
  obtain ⟨u₀, _, hlink₀⟩ := (H.edge_mem_iff_exists_isLink e₀.1).mp e₀.2
  have _ : Nonempty V_C := ⟨⟨u₀, e₀, he₀, hlink₀.inc_left⟩⟩
  have hconn : S_C.Connected := SimpleGraph.Connected.mk fun x y ↦ by
    obtain ⟨e₁, he₁, hx₁⟩ := x.2
    obtain ⟨e₂, he₂, hy₂⟩ := y.2
    obtain ⟨p⟩ := C.reachable_of_mem_supp he₁ he₂
    exact hwalk p he₁ hx₁ hy₂
  refine ⟨V_C, inferInstance, S_C, φ, hconn, fun x ↦ ?_, hspec⟩
  obtain ⟨e, he, ⟨w, hlink⟩⟩ := x.2
  exact ⟨hlink.left_mem, ⟨e, he, hlink.inc_left⟩, hdeg_eq x⟩

end MultigraphComponentHelpers

section PrecoloringExtension

variable {α β γ : Type*}

/-- **Precoloring extension for edge colorings of multigraphs** (Edwards, Girão, van den Heuvel,
Kang, Puleo, and Sereni 2018, Theorem 9): let `G` be a loopless multigraph with finitely many
edges and maximum vertex incidence count at most `Δ` (`3 ≤ Δ`). If `(P, c₀)` is a proper
precoloring of `G` with at most `Δ - 2` precolored edges incident to each vertex, and `γ` is a
finite palette with `2 * Δ - 2 ≤ Fintype.card γ`, then `G` admits a global proper edge coloring
`c : G.EdgeColoring γ` extending `c₀` on `P`. -/
theorem exists_edgeColoring_extending_of_precolorDegree_le (G : Graph α β) [G.Loopless]
    [Finite E(G)] [Fintype γ] {Δ : ℕ} (hΔ : 3 ≤ Δ)
    (hdeg : ∀ x ∈ V(G), G.incidenceCount x ≤ Δ) {P : Set β} {c₀ : β → γ}
    (hpre : G.IsProperPrecoloring P c₀)
    (hpre_deg : ∀ x ∈ V(G), (G.incidenceSet x ∩ P).ncard ≤ Δ - 2)
    (hcard : 2 * Δ - 2 ≤ Fintype.card γ) :
    ∃ c : G.EdgeColoring γ, G.ExtendsPrecoloring P c₀ c := by
  classical
  have _ := Fintype.ofFinite E(G)
  set G' := G.deleteEdges P
  have _ : G'.Loopless := ⟨fun e x h ↦ G.not_isLoopAt e x (deleteEdges_isLoopAt.mp h).1⟩
  have hfinG' : E(G').Finite := (Set.finite_coe_iff.mp inferInstance).subset Set.sdiff_subset
  let _ : Fintype E(G') := hfinG'.fintype
  let P_fin (x : α) : Finset β := ((G.finite_incidenceSet x).inter_of_left P).toFinset
  let C_P (x : α) : Finset γ := (P_fin x).image c₀
  have hCP_card : ∀ x : α, (C_P x).card = (G.incidenceSet x ∩ P).ncard := fun x ↦ by
    have hinj : Set.InjOn c₀ (P_fin x : Set β) := fun e₁ he₁ e₂ he₂ heq ↦ by
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at he₁ he₂
      by_contra hne
      exact hpre.2 he₁.2 he₂.2 hne he₁.1 he₂.1 heq
    rw [Finset.card_image_of_injOn hinj, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  let forb (e : E(G')) : Finset γ :=
    Finset.univ.filter fun c ↦ ∃ f : E(G), f.1 ∈ P ∧ c₀ f.1 = c ∧ ∃ x, G.Inc e.1 x ∧ G.Inc f.1 x
  let L (e : E(G')) : Finset γ := (forb e)ᶜ
  have hforb_eq : ∀ {e : E(G')} {u v : α}, G'.IsLink e.1 u v → forb e = C_P u ∪ C_P v := by
    intro e u v hlink'
    have hlink : G.IsLink e.1 u v := deleteEdges_le.isLink_mono hlink'
    ext c
    simp only [forb, C_P, P_fin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_inter_iff, mem_incidenceSet]
    constructor
    · rintro ⟨f, hfP, rfl, x, hex, hfx⟩
      rcases hex.eq_or_eq_of_isLink hlink with rfl | rfl
      · exact Or.inl ⟨f.1, ⟨hfx, hfP⟩, rfl⟩
      · exact Or.inr ⟨f.1, ⟨hfx, hfP⟩, rfl⟩
    · rintro (⟨f, ⟨hfu, hfP⟩, rfl⟩ | ⟨f, ⟨hfv, hfP⟩, rfl⟩)
      · exact ⟨⟨f, hfu.edge_mem⟩, hfP, rfl, u, hlink.inc_left, hfu⟩
      · exact ⟨⟨f, hfv.edge_mem⟩, hfP, rfl, v, hlink.inc_right, hfv⟩
  have hkey : ∀ {e : E(G')} {u v : α}, G'.IsLink e.1 u v →
      G'.lineGraph.degree e ≤ (L e).card ∧
      (G'.lineGraph.degree e = (L e).card →
        {f : β | G'.IsLink f u v}.ncard = 1 ∧
        G'.incidenceCount u + (G.incidenceSet u ∩ P).ncard = Δ ∧
        G'.incidenceCount v + (G.incidenceSet v ∩ P).ncard = Δ ∧
        Disjoint (C_P u) (C_P v)) := by
    intro e u v hlink'
    have hlink : G.IsLink e.1 u v := deleteEdges_le.isLink_mono hlink'
    have hu_sum : G'.incidenceCount u + (G.incidenceSet u ∩ P).ncard = G.incidenceCount u :=
      G.incidenceCount_deleteEdges_add_ncard_inter P u (G.finite_incidenceSet u)
    have hv_sum : G'.incidenceCount v + (G.incidenceSet v ∩ P).ncard = G.incidenceCount v :=
      G.incidenceCount_deleteEdges_add_ncard_inter P v (G.finite_incidenceSet v)
    have hu_le := hdeg u hlink.left_mem
    have hv_le := hdeg v hlink.right_mem
    have hpu := hpre_deg u hlink.left_mem
    have hpv := hpre_deg v hlink.right_mem
    have hdeg_lg := G'.degree_lineGraph_add_ncard_eq hlink'
    have hfin_uv : {f : β | G'.IsLink f u v}.Finite := hfinG'.subset fun _ hf ↦ hf.edge_mem
    have hmult_pos : 0 < {f : β | G'.IsLink f u v}.ncard :=
      Set.Nonempty.ncard_pos hfin_uv ⟨e.1, hlink'⟩
    have hunion := Finset.card_union_add_card_inter (C_P u) (C_P v)
    rw [← hforb_eq hlink', hCP_card u, hCP_card v] at hunion
    have hL_card : (L e).card = Fintype.card γ - (forb e).card := Finset.card_compl (forb e)
    have hforb_le : (forb e).card ≤ Fintype.card γ := Finset.card_le_univ (forb e)
    refine ⟨by omega, fun heq ↦ ⟨by omega, by omega, by omega, ?_⟩⟩
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
  have hcomp_deg : ∀ (C : G'.lineGraph.ConnectedComponent) (x : C),
      C.toSimpleGraph.degree x = G'.lineGraph.degree x.1 := fun C x ↦ by
    rw [← SimpleGraph.ncard_neighborSet, ← SimpleGraph.ncard_neighborSet]
    exact Set.ncard_congr (fun y _ ↦ y.1) (fun _ hy ↦ hy) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun z hz ↦ ⟨⟨z, C.mem_supp_of_adj_mem_supp x.2 hz⟩, hz, rfl⟩)
  have hcomp_col : ∀ C : G'.lineGraph.ConnectedComponent,
      C.toSimpleGraph.HasListColoring (fun x ↦ L x.1) := fun C ↦ by
    have hdeg_le : ∀ x : C, C.toSimpleGraph.degree x ≤ (L x.1).card := fun x ↦ by
      obtain ⟨u, v, hlink'⟩ := (G'.edge_mem_iff_exists_isLink x.1.1).mp x.1.2
      exact (hcomp_deg C x).trans_le (hkey hlink').1
    by_cases hlt : ∃ x : C, C.toSimpleGraph.degree x < (L x.1).card
    · exact SimpleGraph.hasListColoring_of_connected_of_exists_degree_lt
        C.connected_toSimpleGraph hdeg_le hlt
    push Not at hlt
    have hdeg_eq : ∀ x : C, G'.lineGraph.degree x.1 = (L x.1).card := fun x ↦
      (hcomp_deg C x).symm.trans (le_antisymm (hdeg_le x) (hlt x))
    have hmult1 : ∀ ⦃e : E(G')⦄ ⦃u v : α⦄, e ∈ C.supp → G'.IsLink e.1 u v →
        {f : β | G'.IsLink f u v}.ncard = 1 := fun e u v he hlink' ↦
      ((hkey hlink').2 (hdeg_eq ⟨e, he⟩)).1
    obtain ⟨V_C, _, S_C, φ, hS_conn, hS_vert, hφ_spec⟩ :=
      exists_simpleGraph_of_mult_one_component C hmult1
    have hS_deg_eq : ∀ z : V_C, S_C.degree z = G'.incidenceCount z.1 := fun z ↦ by
      rw [← SimpleGraph.ncard_neighborSet, (hS_vert z).2.2]
    have hS_tight : ∀ z : V_C, S_C.degree z + (G.incidenceSet z.1 ∩ P).ncard = Δ ∧
        (G.incidenceSet z.1 ∩ P).ncard ≤ Δ - 2 := fun z ↦ by
      obtain ⟨_, ⟨e_z, he_z, w_z, hlink_z⟩, _⟩ := hS_vert z
      have hlink_G : G.IsLink e_z.1 z.1 w_z := deleteEdges_le.isLink_mono hlink_z
      rw [hS_deg_eq z]
      exact ⟨((hkey hlink_z).2 (hdeg_eq ⟨e_z, he_z⟩)).2.1, hpre_deg z.1 hlink_G.left_mem⟩
    have hS_deg2 : ∀ z : V_C, 2 ≤ S_C.degree z := fun z ↦ by
      have ht := hS_tight z
      omega
    by_cases hreg : S_C.IsRegularOfDegree 2
    · obtain ⟨hcard3, ⟨ψ₀⟩⟩ :=
        SimpleGraph.nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hS_conn hreg
      obtain ⟨r, hr⟩ : ∃ r, Fintype.card V_C = r + 3 := ⟨Fintype.card V_C - 3, by omega⟩
      have hcyc_nonempty : Nonempty (SimpleGraph.cycleGraph (r + 3) ≃g S_C) := hr ▸ ⟨ψ₀.symm⟩
      obtain ⟨ψ⟩ := hcyc_nonempty
      let e_cyc : SimpleGraph.cycleGraph (r + 3) ≃g C.toSimpleGraph :=
        (SimpleGraph.isoCycleGraphLineGraph ψ).trans φ.symm
      have hlink_cyc : ∀ i : Fin (r + 3),
          G'.IsLink (e_cyc i).1.1 (ψ i).1 (ψ (i + 1)).1 := fun i ↦
        (hφ_spec (e_cyc i) (ψ i) (ψ (i + 1))).mp
          (by simp [e_cyc, SimpleGraph.coe_isoCycleGraphLineGraph_apply])
      have hcard2 : ∀ i : Fin (r + 3), (L (e_cyc i).1).card = 2 := fun i ↦ by
        rw [← hdeg_eq (e_cyc i)]
        have hlg := G'.degree_lineGraph_add_ncard_eq (hlink_cyc i)
        have hm1 := hmult1 (e_cyc i).2 (hlink_cyc i)
        have hd1 : G'.incidenceCount (ψ i).1 = 2 := (hS_deg_eq (ψ i)).symm.trans (hreg (ψ i))
        have hd2 : G'.incidenceCount (ψ (i + 1)).1 = 2 :=
          (hS_deg_eq (ψ (i + 1))).symm.trans (hreg (ψ (i + 1)))
        omega
      by_cases hne_L : ∃ i : Fin (r + 3), L (e_cyc i).1 ≠ L (e_cyc (i + 1)).1
      · exact (SimpleGraph.hasListColoring_cycleGraph_of_exists_ne hcard2 hne_L).of_iso
      · push Not at hne_L
        have hL_const : ∀ i : Fin (r + 3), L (e_cyc i).1 = L (e_cyc 0).1 := by
          have hnat : ∀ (d : ℕ) (hd : d < r + 3), L (e_cyc ⟨d, hd⟩).1 = L (e_cyc 0).1 := fun d ↦ by
            induction d with
            | zero => exact fun _ ↦ rfl
            | succ d ih =>
              intro hd
              have hstep : (⟨d, by omega⟩ : Fin (r + 3)) + 1 = ⟨d + 1, hd⟩ := by
                ext
                rw [Fin.val_add, Fin.val_one' (r + 3), Nat.mod_eq_of_lt (by omega : 1 < r + 3)]
                exact Nat.mod_eq_of_lt hd
              rw [← hstep, ← hne_L ⟨d, by omega⟩, ih (by omega)]
          exact fun i ↦ hnat i.val i.isLt
        have hforb_cyc : ∀ i : Fin (r + 3),
            C_P (ψ i).1 ∪ C_P (ψ (i + 1)).1 = forb (e_cyc i).1 :=
          fun i ↦ (hforb_eq (hlink_cyc i)).symm
        have heven : Even (r + 3) := by
          refine even_of_disjoint_union_const_on_cycle (fun i ↦ C_P (ψ i).1) ?_ ?_ ?_
          · rw [hCP_card]
            have ht0 := (hS_tight (ψ 0)).1
            have hr0 : S_C.degree (ψ 0) = 2 := hreg (ψ 0)
            omega
          · exact fun i ↦ ((hkey (hlink_cyc i)).2 (hdeg_eq (e_cyc i))).2.2.2
          · intro i
            rw [hforb_cyc i, hforb_cyc (i + 1)]
            have hcompl : (forb (e_cyc i).1)ᶜ = (forb (e_cyc (i + 1)).1)ᶜ := hne_L i
            simpa using congrArg Compl.compl hcompl
        have hcol_const := SimpleGraph.hasListColoring_cycleGraph_even_const heven (hcard2 0)
        have hfun : (fun i : Fin (r + 3) ↦ L (e_cyc i).1) = fun _ ↦ L (e_cyc 0).1 :=
          funext hL_const
        exact (hfun ▸ hcol_const).of_iso
    · have hng : ¬ S_C.lineGraph.IsGallaiTree :=
        SimpleGraph.not_isGallaiTree_lineGraph_of_not_isRegularOfDegree_two hS_conn hS_deg2 hreg
      have hng' : ¬ C.toSimpleGraph.IsGallaiTree :=
        fun h ↦ hng ((SimpleGraph.Iso.isGallaiTree_iff φ).mp h)
      exact SimpleGraph.hasListColoring_of_connected_of_not_isGallaiTree
        C.connected_toSimpleGraph hng' hdeg_le
  choose c_comp hc_comp using fun C ↦ SimpleGraph.hasListColoring_iff.mp (hcomp_col C)
  let c_rem : G'.lineGraph.Coloring γ := G'.lineGraph.homOfConnectedComponents c_comp
  have hc_rem_mem : ∀ e : E(G'), c_rem e ∈ L e := fun e ↦
    hc_comp (G'.lineGraph.connectedComponentMk e)
      ⟨e, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
  refine ⟨EdgeColoring.mk (fun e ↦ if he : e.1 ∈ P then c₀ e.1 else c_rem ⟨e.1, ⟨e.2, he⟩⟩)
    ?_, fun e he ↦ ?_⟩
  · intro e₁ e₂ x he₁₂ hinc₁ hinc₂
    by_cases hp₁ : e₁.1 ∈ P <;> by_cases hp₂ : e₂.1 ∈ P
    · simp only [hp₁, hp₂, ↓reduceDIte]
      exact hpre.2 hp₁ hp₂ (Subtype.val_injective.ne he₁₂) hinc₁ hinc₂
    · simp only [hp₁, hp₂, ↓reduceDIte]
      intro heq
      have hmem : c_rem ⟨e₂.1, ⟨e₂.2, hp₂⟩⟩ ∉ forb ⟨e₂.1, ⟨e₂.2, hp₂⟩⟩ :=
        Finset.mem_compl.mp (hc_rem_mem ⟨e₂.1, ⟨e₂.2, hp₂⟩⟩)
      exact hmem (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, e₁, hp₁, heq, x, hinc₂, hinc₁⟩)
    · simp only [hp₁, hp₂, ↓reduceDIte]
      intro heq
      have hmem : c_rem ⟨e₁.1, ⟨e₁.2, hp₁⟩⟩ ∉ forb ⟨e₁.1, ⟨e₁.2, hp₁⟩⟩ :=
        Finset.mem_compl.mp (hc_rem_mem ⟨e₁.1, ⟨e₁.2, hp₁⟩⟩)
      exact hmem (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, e₂, hp₂, heq.symm, x, hinc₁, hinc₂⟩)
    · simp only [hp₁, hp₂, ↓reduceDIte]
      have hadj : G'.lineGraph.Adj ⟨e₁.1, ⟨e₁.2, hp₁⟩⟩ ⟨e₂.1, ⟨e₂.2, hp₂⟩⟩ :=
        G'.lineGraph_adj.mpr ⟨fun h ↦ he₁₂ (Subtype.ext (Subtype.mk.inj h)),
          x, deleteEdges_inc.mpr ⟨hinc₁, hp₁⟩, deleteEdges_inc.mpr ⟨hinc₂, hp₂⟩⟩
      exact c_rem.valid hadj
  · simp [EdgeColoring.coe_mk, he]

/-- **Unprecolored `2 * Δ - 2` edge-coloring theorem**: every loopless multigraph `G` with finitely
many edges and maximum vertex incidence count at most `Δ` (`3 ≤ Δ`) admits a proper edge coloring
with any finite palette `γ` of cardinality at least `2 * Δ - 2`. -/
theorem nonempty_edgeColoring_two_mul_sub_two (G : Graph α β) [G.Loopless] [Finite E(G)]
    [Fintype γ] {Δ : ℕ} (hΔ : 3 ≤ Δ) (hdeg : ∀ x ∈ V(G), G.incidenceCount x ≤ Δ)
    (hcard : 2 * Δ - 2 ≤ Fintype.card γ) :
    Nonempty (G.EdgeColoring γ) := by
  have ⟨i₀⟩ : Nonempty γ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨c, _⟩ := G.exists_edgeColoring_extending_of_precolorDegree_le hΔ hdeg
    (G.isProperPrecoloring_empty (fun _ ↦ i₀)) (fun x _ ↦ by simp) hcard
  exact ⟨c⟩

/-- **Prescribed edge colors at a single vertex**: in a loopless multigraph `G` with finitely many
edges and maximum vertex incidence count at most `Δ` (`3 ≤ Δ`), any color assignment `c₀ : β → γ`
that is injective on the edges incident to a single vertex `v₀` extends to a global proper edge
coloring `c : G.EdgeColoring γ` whenever `2 * Δ - 2 ≤ Fintype.card γ`. -/
theorem exists_edgeColoring_matching_at_vertex (G : Graph α β) [G.Loopless] [Finite E(G)]
    [Fintype γ] {Δ : ℕ} (hΔ : 3 ≤ Δ) (hdeg : ∀ x ∈ V(G), G.incidenceCount x ≤ Δ)
    (hcard : 2 * Δ - 2 ≤ Fintype.card γ) (v₀ : α) {c₀ : β → γ}
    (hinj : Set.InjOn c₀ (G.incidenceSet v₀)) :
    ∃ c : G.EdgeColoring γ, ∀ e : E(G), G.Inc e.1 v₀ → c e = c₀ e.1 := by
  classical
  have _ := Fintype.ofFinite E(G)
  obtain ⟨c₁⟩ := G.nonempty_edgeColoring_two_mul_sub_two (γ := γ) hΔ hdeg hcard
  let I₀ : Finset E(G) := Finset.univ.filter fun e ↦ G.Inc e.1 v₀
  have hc₁_inj : Set.InjOn c₁ (I₀ : Set E(G)) := fun e₁ he₁ e₂ he₂ heq ↦
    c₁.injOn_incidenceSet v₀ (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2 heq
  have hc₀_inj : Set.InjOn (fun e : E(G) ↦ c₀ e.1) (I₀ : Set E(G)) := fun e₁ he₁ e₂ he₂ heq ↦
    Subtype.ext (hinj (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2 heq)
  let A : Finset γ := I₀.image c₁
  let B : Finset γ := I₀.image fun e ↦ c₀ e.1
  have hcard_AB : A.card = B.card := by
    rw [Finset.card_image_of_injOn hc₁_inj, Finset.card_image_of_injOn hc₀_inj]
  have hcard_compl : Fintype.card (Aᶜ : Finset γ) = Fintype.card (Bᶜ : Finset γ) := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Finset.card_compl, hcard_AB]
  let e_compl : (Aᶜ : Finset γ) ≃ (Bᶜ : Finset γ) := Fintype.equivOfCardEq hcard_compl
  let σ : γ → γ := fun x ↦
    if hx : x ∈ A then c₀ (Finset.mem_image.mp hx).choose.1
    else (e_compl ⟨x, Finset.mem_compl.mpr hx⟩).1
  have hσ_mem : ∀ (x : γ) (hx : x ∈ A), σ x ∈ B := fun x hx ↦ by
    simp only [σ, hx, ↓reduceDIte]
    exact Finset.mem_image.mpr ⟨(Finset.mem_image.mp hx).choose,
      (Finset.mem_image.mp hx).choose_spec.1, rfl⟩
  have hσ_inj : Function.Injective σ := fun x y hxy ↦ by
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simp only [σ, hx, hy, ↓reduceDIte] at hxy
      have hex := (Finset.mem_image.mp hx).choose_spec
      have hey := (Finset.mem_image.mp hy).choose_spec
      have he_eq := hc₀_inj hex.1 hey.1 hxy
      rw [← hex.2, ← hey.2, he_eq]
    · exfalso
      have hB : σ x ∈ B := hσ_mem x hx
      simp only [σ, hy, ↓reduceDIte] at hxy
      exact (Finset.mem_compl.mp (e_compl ⟨y, Finset.mem_compl.mpr hy⟩).2) (hxy ▸ hB)
    · exfalso
      have hB : σ y ∈ B := hσ_mem y hy
      simp only [σ, hx, ↓reduceDIte] at hxy
      exact (Finset.mem_compl.mp (e_compl ⟨x, Finset.mem_compl.mpr hx⟩).2) (hxy.symm ▸ hB)
    · simp only [σ, hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (e_compl.injective (Subtype.ext hxy))
  refine ⟨EdgeColoring.mk (fun e ↦ σ (c₁ e))
    (fun e₁ e₂ x he₁₂ h₁ h₂ ↦ hσ_inj.ne (c₁.ne_of_inc he₁₂ h₁ h₂)), fun e he ↦ ?_⟩
  have heI : e ∈ I₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩
  have hc₁A : c₁ e ∈ A := Finset.mem_image.mpr ⟨e, heI, rfl⟩
  simp only [EdgeColoring.coe_mk, σ, hc₁A, ↓reduceDIte]
  have hch := (Finset.mem_image.mp hc₁A).choose_spec
  exact congrArg (fun f : E(G) ↦ c₀ f.1) (hc₁_inj hch.1 heI hch.2)

end PrecoloringExtension

section SharpnessWitnesses

/-- Every vertex of the `3`-cycle `Graph.ofSimpleGraph (SimpleGraph.cycleGraph 3)` has incidence
count `2`. -/
theorem incidenceCount_ofSimpleGraph_cycleGraph_three (x : Fin 3) :
    (Graph.ofSimpleGraph (SimpleGraph.cycleGraph 3)).incidenceCount x = 2 := by
  rw [incidenceCount_ofSimpleGraph, SimpleGraph.cycleGraph_degree_three_le]

/-- **Sharpness of `3 ≤ Δ`**: the loopless `3`-cycle has maximum incidence count `Δ = 2`, yet
admits no proper edge coloring with `2 * Δ - 2 = 2` colors (`Fin 2`). -/
theorem not_nonempty_edgeColoring_ofSimpleGraph_cycleGraph_three :
    ¬ Nonempty ((Graph.ofSimpleGraph (SimpleGraph.cycleGraph 3)).EdgeColoring (Fin 2)) := by
  rintro ⟨c⟩
  let G₃ := Graph.ofSimpleGraph (SimpleGraph.cycleGraph 3)
  have h01 : (s(0, 1) : Sym2 (Fin 3)) ∈ (SimpleGraph.cycleGraph 3).edgeSet := by decide
  have h12 : (s(1, 2) : Sym2 (Fin 3)) ∈ (SimpleGraph.cycleGraph 3).edgeSet := by decide
  have h02 : (s(0, 2) : Sym2 (Fin 3)) ∈ (SimpleGraph.cycleGraph 3).edgeSet := by decide
  let e01 : E(G₃) := ⟨s(0, 1), h01⟩; let e12 : E(G₃) := ⟨s(1, 2), h12⟩
  let e02 : E(G₃) := ⟨s(0, 2), h02⟩
  have hn1 := Fin.val_ne_of_ne <| c.ne_of_inc (e := e01) (f := e12) (x := 1)
    (ne_of_apply_ne Subtype.val (by decide : (s(0, 1) : Sym2 (Fin 3)) ≠ s(1, 2)))
    ((inc_ofSimpleGraph _).mpr ⟨h01, by simp [e01]⟩)
    ((inc_ofSimpleGraph _).mpr ⟨h12, by simp [e12]⟩)
  have hn2 := Fin.val_ne_of_ne <| c.ne_of_inc (e := e01) (f := e02) (x := 0)
    (ne_of_apply_ne Subtype.val (by decide : (s(0, 1) : Sym2 (Fin 3)) ≠ s(0, 2)))
    ((inc_ofSimpleGraph _).mpr ⟨h01, by simp [e01]⟩)
    ((inc_ofSimpleGraph _).mpr ⟨h02, by simp [e02]⟩)
  have hn3 := Fin.val_ne_of_ne <| c.ne_of_inc (e := e12) (f := e02) (x := 2)
    (ne_of_apply_ne Subtype.val (by decide : (s(1, 2) : Sym2 (Fin 3)) ≠ s(0, 2)))
    ((inc_ofSimpleGraph _).mpr ⟨h12, by simp [e12]⟩)
    ((inc_ofSimpleGraph _).mpr ⟨h02, by simp [e02]⟩)
  have := (c e01).isLt; have := (c e12).isLt; have := (c e02).isLt; omega

private def precolorObstructionSimpleGraph : SimpleGraph (Fin 6) where
  Adj u v := s(u, v) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(1, 5)} : Finset (Sym2 (Fin 6)))
  symm := ⟨fun u v h ↦ by simpa only [Sym2.eq_swap] using h⟩
  loopless := ⟨fun x ↦ by fin_cases x <;> decide⟩

private instance instDecidableAdjPrecolorObstructionSimpleGraph :
    DecidableRel precolorObstructionSimpleGraph.Adj :=
  fun u v ↦ Finset.decidableMem (s(u, v)) _

/-- The `6`-vertex double-claw tree (`Δ = 3`) with central edge `{0, 1}`, leaf edges `{0, 2}` and
`{0, 3}` at `0`, and leaf edges `{1, 4}` and `{1, 5}` at `1`. -/
def precolorObstruction : Graph (Fin 6) (Sym2 (Fin 6)) :=
  Graph.ofSimpleGraph precolorObstructionSimpleGraph

instance instLooplessPrecolorObstruction : precolorObstruction.Loopless :=
  inferInstanceAs (Graph.ofSimpleGraph precolorObstructionSimpleGraph).Loopless

instance instFiniteEdgeSetPrecolorObstruction : Finite E(precolorObstruction) :=
  Subtype.finite

@[simp]
theorem precolorObstruction_vertexSet : V(precolorObstruction) = Set.univ := by rfl

/-- Color assignment assigning distinct colors `0, 1, 2, 3 : Fin 4` to the four leaf edges
`{0, 2}, {0, 3}, {1, 4}, {1, 5}` of `Graph.precolorObstruction`. -/
def precolorObstructionColoring (e : Sym2 (Fin 6)) : Fin 4 :=
  if e = s(0, 2) then 0 else if e = s(0, 3) then 1 else if e = s(1, 4) then 2 else 3

theorem precolorObstructionColoring_def :
    precolorObstructionColoring = fun e : Sym2 (Fin 6) ↦
      if e = s(0, 2) then 0 else if e = s(0, 3) then 1 else if e = s(1, 4) then 2 else 3 := by
  rfl

@[simp, grind =]
theorem precolorObstructionColoring_apply (e : Sym2 (Fin 6)) :
    precolorObstructionColoring e =
      if e = s(0, 2) then 0 else if e = s(0, 3) then 1 else if e = s(1, 4) then 2 else 3 := by
  rfl

/-- Every vertex of `Graph.precolorObstruction` has incidence count at most `3`. -/
theorem precolorObstruction_incidenceCount_le (x : Fin 6) :
    precolorObstruction.incidenceCount x ≤ 3 := by
  rw [precolorObstruction, incidenceCount_ofSimpleGraph]
  fin_cases x <;> decide

/-- Precoloring all four leaf edges of `Graph.precolorObstruction` yields a proper precoloring of
precolored degree at most `2 = Δ - 1` at every vertex. -/
theorem isProperPrecoloring_precolorObstruction :
    precolorObstruction.IsProperPrecoloring {s(0, 2), s(0, 3), s(1, 4), s(1, 5)}
      precolorObstructionColoring ∧
    ∀ x : Fin 6,
      (precolorObstruction.incidenceSet x ∩ {s(0, 2), s(0, 3), s(1, 4), s(1, 5)}).ncard ≤ 2 := by
  refine ⟨⟨?_, ?_⟩, fun x ↦ ?_⟩
  · intro e he
    change e ∈ precolorObstructionSimpleGraph.edgeSet
    rcases he with rfl | rfl | rfl | rfl <;> decide
  · intro e₁ e₂ x he₁ he₂ hne hinc₁ hinc₂
    rw [precolorObstruction, inc_ofSimpleGraph] at hinc₁ hinc₂
    change (if e₁ = s(0, 2) then (0 : Fin 4) else if e₁ = s(0, 3) then 1
      else if e₁ = s(1, 4) then 2 else 3) ≠
      (if e₂ = s(0, 2) then 0 else if e₂ = s(0, 3) then 1 else if e₂ = s(1, 4) then 2 else 3)
    rcases he₁ with rfl | rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl | rfl <;>
      fin_cases x <;> revert hne hinc₁ hinc₂ <;> decide
  · have hsub : precolorObstruction.incidenceSet x ∩ {s(0, 2), s(0, 3), s(1, 4), s(1, 5)} ⊆
        if x = 0 ∨ x = 2 ∨ x = 3 then {s(0, 2), s(0, 3)} else {s(1, 4), s(1, 5)} := by
      intro e ⟨he_inc, he_mem⟩
      rw [mem_incidenceSet, precolorObstruction, inc_ofSimpleGraph] at he_inc
      rcases he_mem with rfl | rfl | rfl | rfl <;> fin_cases x <;> simp at he_inc ⊢
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    fin_cases x <;> simp [Set.ncard_pair (by decide : (s(0, 2) : Sym2 (Fin 6)) ≠ s(0, 3)),
      Set.ncard_pair (by decide : (s(1, 4) : Sym2 (Fin 6)) ≠ s(1, 5))]

/-- **Sharpness of `Δ - 2` precolored degree**: although `Graph.precolorObstruction` has maximum
incidence count `Δ = 3`, palette size `Fintype.card (Fin 4) = 4 = 2 * Δ - 2`, and precolored degree
at most `2 = Δ - 1` on `{s(0, 2), s(0, 3), s(1, 4), s(1, 5)}`, no `Fin 4` proper edge coloring
extends this precoloring because `{0, 1}` is adjacent to all four colors `0, 1, 2, 3`. -/
theorem not_exists_edgeColoring_extending_precolorObstruction :
    ¬ ∃ c : precolorObstruction.EdgeColoring (Fin 4),
      precolorObstruction.ExtendsPrecoloring {s(0, 2), s(0, 3), s(1, 4), s(1, 5)}
        precolorObstructionColoring c := by
  rintro ⟨c, hext⟩
  have h01 : (s(0, 1) : Sym2 (Fin 6)) ∈ precolorObstructionSimpleGraph.edgeSet := by decide
  have h02 : (s(0, 2) : Sym2 (Fin 6)) ∈ precolorObstructionSimpleGraph.edgeSet := by decide
  have h03 : (s(0, 3) : Sym2 (Fin 6)) ∈ precolorObstructionSimpleGraph.edgeSet := by decide
  have h14 : (s(1, 4) : Sym2 (Fin 6)) ∈ precolorObstructionSimpleGraph.edgeSet := by decide
  have h15 : (s(1, 5) : Sym2 (Fin 6)) ∈ precolorObstructionSimpleGraph.edgeSet := by decide
  let e01 : E(precolorObstruction) := ⟨s(0, 1), h01⟩
  let e02 : E(precolorObstruction) := ⟨s(0, 2), h02⟩
  let e03 : E(precolorObstruction) := ⟨s(0, 3), h03⟩
  let e14 : E(precolorObstruction) := ⟨s(1, 4), h14⟩
  let e15 : E(precolorObstruction) := ⟨s(1, 5), h15⟩
  have hc02 : c e02 = 0 := by simpa [e02] using hext e02 (by simp [e02])
  have hc03 : c e03 = 1 := by simpa [e03] using hext e03 (by simp [e03])
  have hc14 : c e14 = 2 := by simpa [e14] using hext e14 (by simp [e14])
  have hc15 : c e15 = 3 := by simpa [e15] using hext e15 (by simp [e15])
  have hne0 := Fin.val_ne_of_ne <| hc02 ▸ c.ne_of_inc (e := e01) (f := e02) (x := 0)
    (ne_of_apply_ne Subtype.val (by decide : (s(0, 1) : Sym2 (Fin 6)) ≠ s(0, 2)))
    ((inc_ofSimpleGraph _).mpr ⟨h01, by simp [e01]⟩)
    ((inc_ofSimpleGraph _).mpr ⟨h02, by simp [e02]⟩)
  have hne1 := Fin.val_ne_of_ne <| hc03 ▸ c.ne_of_inc (e := e01) (f := e03) (x := 0)
    (ne_of_apply_ne Subtype.val (by decide : (s(0, 1) : Sym2 (Fin 6)) ≠ s(0, 3)))
    ((inc_ofSimpleGraph _).mpr ⟨h01, by simp [e01]⟩)
    ((inc_ofSimpleGraph _).mpr ⟨h03, by simp [e03]⟩)
  have hne2 := Fin.val_ne_of_ne <| hc14 ▸ c.ne_of_inc (e := e01) (f := e14) (x := 1)
    (ne_of_apply_ne Subtype.val (by decide : (s(0, 1) : Sym2 (Fin 6)) ≠ s(1, 4)))
    ((inc_ofSimpleGraph _).mpr ⟨h01, by simp [e01]⟩)
    ((inc_ofSimpleGraph _).mpr ⟨h14, by simp [e14]⟩)
  have hne3 := Fin.val_ne_of_ne <| hc15 ▸ c.ne_of_inc (e := e01) (f := e15) (x := 1)
    (ne_of_apply_ne Subtype.val (by decide : (s(0, 1) : Sym2 (Fin 6)) ≠ s(1, 5)))
    ((inc_ofSimpleGraph _).mpr ⟨h01, by simp [e01]⟩)
    ((inc_ofSimpleGraph _).mpr ⟨h15, by simp [e15]⟩)
  have := (c e01).isLt; omega

/-- **Non-vacuity at `Δ - 2` precolored degree**: restricting the precolored set on
`Graph.precolorObstruction` to `{s(0, 2), s(1, 4)}` reduces the precolored degree at every vertex
to at most `1 = Δ - 2`, and `Graph.exists_edgeColoring_extending_of_precolorDegree_le` yields a
global `Fin 4` proper edge coloring extending the precoloring. -/
theorem exists_edgeColoring_extending_precolorObstruction_reduced :
    ∃ c : precolorObstruction.EdgeColoring (Fin 4),
      precolorObstruction.ExtendsPrecoloring {s(0, 2), s(1, 4)}
        precolorObstructionColoring c := by
  have hpre := isProperPrecoloring_precolorObstruction.1
  have hsubP : ({s(0, 2), s(1, 4)} : Set (Sym2 (Fin 6))) ⊆ {s(0, 2), s(0, 3), s(1, 4), s(1, 5)} :=
    by rintro e (rfl | rfl) <;> simp
  refine precolorObstruction.exists_edgeColoring_extending_of_precolorDegree_le
    (Δ := 3) (by decide) (fun x _ ↦ precolorObstruction_incidenceCount_le x)
    ⟨hsubP.trans hpre.1, fun _ _ _ h₁ h₂ ↦ hpre.2 (hsubP h₁) (hsubP h₂)⟩ (fun x _ ↦ ?_) (by decide)
  by_cases h02 : s(0, 2) ∈ precolorObstruction.incidenceSet x
  · have hnot14 : s(1, 4) ∉ precolorObstruction.incidenceSet x := by
      rw [mem_incidenceSet, precolorObstruction, inc_ofSimpleGraph] at h02 ⊢
      fin_cases x <;> revert h02 <;> decide
    refine (Set.ncard_le_ncard (t := {s(0, 2)}) ?_).trans (by simp)
    rintro e ⟨he_inc, rfl | rfl⟩
    · rfl
    · exact (hnot14 he_inc).elim
  · refine (Set.ncard_le_ncard (t := {s(1, 4)}) ?_).trans (by simp)
    rintro e ⟨he_inc, rfl | rfl⟩
    · exact (h02 he_inc).elim
    · rfl

end SharpnessWitnesses

end Graph
