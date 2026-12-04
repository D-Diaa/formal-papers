module

public import PaperLib.Combinatorics.Hypergraph.ExpansionEmbedding
public import PaperLib.Combinatorics.Hypergraph.PairCodegree

/-!
# Fullness and Three-Uniform Expansion Embeddings of Trees and Cycles

This module proves that every `(3 * k)`-full nonempty `3`-uniform hypergraph over
`TauCeti.UniformHypergraph` embeds the `3`-uniform expansion of every `k`-edge finite tree and of
the `k`-cycle `SimpleGraph.cycleGraph k` (`3 ≤ k`), verified under standard Lean axioms.

## Main declarations

- `TauCeti.UniformHypergraph.le_degree_shadowGraph_of_isDFull`
  (`\label{prop:hg_full_exp_shadow_deg}`)
- `SimpleGraph.IsTree.exists_uniformExpansion_three_embeds_of_isDFull`
  (`\label{thm:hg_full_exp_tree}`)
- `TauCeti.UniformHypergraph.exists_cycleGraph_uniformExpansion_three_embeds_of_isDFull`
  (`\label{thm:hg_full_exp_cycle}`)
- `TauCeti.UniformHypergraph.exists_fullExpansion_positive_witnesses`,
  `TauCeti.UniformHypergraph.exists_fullExpansion_negative_witnesses`
  (`\label{rem:hg_full_exp_witnesses}`)
-/

public section

open Finset

/-! ### 1. Shadow degree lower bound and greedy extension helpers -/

namespace TauCeti.UniformHypergraph

section ShadowHelpers

private lemma exists_shadowGraph_adj_notMem_of_isDFull {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {d : ℕ} (hfull : H.IsDFull d)
    {v : V} (hv : ∃ u : V, H.shadowGraph.Adj v u)
    {avoid : Finset V} (havoid : #avoid < d) :
    ∃ w : V, w ∉ avoid ∧ H.shadowGraph.Adj v w := by
  rcases hv with ⟨u, huv⟩
  have hcodeg : d ≤ H.codegree {u, v} :=
    isDFull_three_iff_shadowGraph.mp hfull u v huv.symm
  have hcard_N : #(H.neighborhood {u, v}) = H.codegree {u, v} :=
    H.card_neighborhood_eq_codegree (by decide : 1 ≤ 3) (card_pair huv.ne.symm)
  have hdiff : (H.neighborhood {u, v} \ avoid).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      omega
  rcases hdiff with ⟨w, hw⟩
  rcases Finset.mem_sdiff.mp hw with ⟨hwN, hw_not⟩
  rcases (H.mem_neighborhood_iff_insert (by decide : 1 ≤ 3)
      (card_pair huv.ne.symm)).mp hwN with ⟨hw_uv, hw_edge⟩
  refine ⟨w, hw_not, fun h ↦ hw_uv (by simp [h]), insert w {u, v}, hw_edge, fun z hz ↦ ?_⟩
  simp only [mem_insert, mem_singleton] at hz ⊢
  tauto

/-- In a `d`-full `3`-uniform hypergraph `H` on a finite vertex type, every non-isolated vertex
has degree at least `d` in the shadow simple graph `H.shadowGraph`. -/
theorem le_degree_shadowGraph_of_isDFull {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {d : ℕ} (hfull : H.IsDFull d)
    {v : V} (hv : ∃ e ∈ H.edges, v ∈ e) [DecidableRel H.shadowGraph.Adj] :
    d ≤ H.shadowGraph.degree v := by
  rcases hv with ⟨e, heH, hve⟩
  have her : #(e.erase v) = 2 := by rw [card_erase_of_mem hve, H.edge_card e heH]
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #(e.erase v))
  have huv : u ≠ v := (mem_erase.mp hu).1
  have hue : u ∈ e := (mem_erase.mp hu).2
  have hadj : H.shadowGraph.Adj u v := ⟨huv, e, heH, fun z hz ↦ by
    simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption⟩
  have hcodeg : d ≤ H.codegree {u, v} := isDFull_three_iff_shadowGraph.mp hfull u v hadj
  rw [← H.card_pairNeighborhood_eq_codegree huv] at hcodeg
  have hsub : H.pairNeighborhood u v ⊆ H.shadowGraph.neighborFinset v := fun w hw ↦ by
    rcases mem_pairNeighborhood_iff.mp hw with ⟨_, hwv, hwe⟩
    rw [SimpleGraph.mem_neighborFinset, shadowGraph_adj]
    refine ⟨hwv.symm, {u, v, w}, hwe, fun z hz ↦ ?_⟩
    simp only [mem_insert, mem_singleton] at hz ⊢; tauto
  rw [← H.shadowGraph.card_neighborFinset_eq_degree]
  exact hcodeg.trans (card_le_card hsub)

end ShadowHelpers

end TauCeti.UniformHypergraph

/-! ### 2. Tree expansion embedding from `3k`-fullness -/

namespace SimpleGraph

section TreeFullExpansion

private lemma exists_tree_hom_injective {V : Type*} {G : SimpleGraph V}
    (r₀ : V) (hr₀ : ∃ r₁ : V, G.Adj r₀ r₁) (d : ℕ)
    (hext : ∀ v : V, (∃ u : V, G.Adj v u) →
      ∀ avoid : Finset V, #avoid < d → ∃ w : V, w ∉ avoid ∧ G.Adj v w) :
    ∀ (n : ℕ) {U : Type*} [Fintype U]
      (T : SimpleGraph U) [DecidableRel T.Adj],
      T.IsTree → Fintype.card U = n → #T.edgeFinset ≤ d →
        ∃ φ : U ↪ V, (∀ u₁ u₂ : U, T.Adj u₁ u₂ → G.Adj (φ u₁) (φ u₂)) ∧
          (∀ u : U, ∃ w : V, G.Adj (φ u) w) := by
  intro n
  induction n with
  | zero =>
    intro U _ T _ hT hcard _
    have := hT.connected.nonempty
    have hpos : 0 < Fintype.card U := Fintype.card_pos
    omega
  | succ n ih =>
    intro U _ T _ hT hcard hedge
    classical
    by_cases hn : n = 0
    · subst hn
      have hsub : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨⟨fun _ ↦ r₀, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
        fun u₁ u₂ hadj ↦ absurd (Subsingleton.elim u₁ u₂) hadj.ne, fun _ ↦ hr₀⟩
    · have hnt : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨x, hx⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨y, hadj_xy, hy_uniq⟩ := T.degree_eq_one_iff_existsUnique_adj.mp hx
      let U' := ↥({x}ᶜ : Set U)
      let T' : SimpleGraph U' := T.induce ({x}ᶜ : Set U)
      have hT' : T'.IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hx, hT.isAcyclic.induce {x}ᶜ⟩
      have hcard' : Fintype.card U' = n := by
        have hcomp := Fintype.card_subtype_compl (fun u : U ↦ u = x)
        have hsing : Fintype.card {u : U // u = x} = 1 := by simp
        have hU' : Fintype.card U' = Fintype.card {u : U // ¬ u = x} := rfl
        omega
      have hedge' : #T'.edgeFinset ≤ d := by
        have h1 := hT'.card_edgeFinset; have h2 := hT.card_edgeFinset; omega
      obtain ⟨φ', hφ'_adj, hφ'_noniso⟩ := ih T' hT' hcard' hedge'
      let y' : U' := ⟨y, hadj_xy.ne.symm⟩
      let avoid : Finset V := (Finset.univ.image φ').erase (φ' y')
      have havoid_lt : #avoid < d := by
        have h1 : #avoid + 1 = #(Finset.univ.image φ') :=
          Finset.card_erase_add_one (Finset.mem_image_of_mem φ' (Finset.mem_univ y'))
        have h2 : #(Finset.univ.image φ') ≤ Fintype.card U' :=
          (Finset.card_image_le).trans_eq (by simp)
        have h3 := hT.card_edgeFinset
        omega
      obtain ⟨w, hw_not_avoid, hw_adj⟩ := hext (φ' y') (hφ'_noniso y') avoid havoid_lt
      have hw_not_img : w ∉ Finset.univ.image φ' := fun hmem ↦ by
        by_cases heq : w = φ' y'
        · exact hw_adj.ne heq.symm
        · exact hw_not_avoid (Finset.mem_erase.mpr ⟨heq, hmem⟩)
      let φ_fun : U → V := fun u ↦ if hu : u = x then w else φ' ⟨u, hu⟩
      have hφ_inj : Function.Injective φ_fun := fun a b hab ↦ by
        by_cases ha : a = x <;> by_cases hb : b = x
        · exact ha.trans hb.symm
        · simp only [φ_fun, ha, hb, ↓reduceDIte] at hab
          exact absurd (hab ▸ Finset.mem_image_of_mem φ' (Finset.mem_univ _)) hw_not_img
        · simp only [φ_fun, ha, hb, ↓reduceDIte] at hab
          exact absurd (hab.symm ▸ Finset.mem_image_of_mem φ' (Finset.mem_univ _)) hw_not_img
        · simp only [φ_fun, ha, hb, ↓reduceDIte] at hab
          exact congrArg Subtype.val (φ'.injective hab)
      refine ⟨⟨φ_fun, hφ_inj⟩, fun a b hab ↦ ?_, fun a ↦ ?_⟩
      · by_cases ha : a = x <;> by_cases hb : b = x
        · exact absurd (ha.trans hb.symm) hab.ne
        · subst ha; have hby := hy_uniq b hab; subst hby
          simpa [φ_fun, hb, y'] using hw_adj.symm
        · subst hb; have hay := hy_uniq a hab.symm; subst hay
          simpa [φ_fun, ha, y'] using hw_adj
        · simpa [φ_fun, ha, hb] using hφ'_adj ⟨a, ha⟩ ⟨b, hb⟩ hab
      · by_cases ha : a = x
        · subst ha; exact ⟨φ' y', by simpa [φ_fun] using hw_adj.symm⟩
        · simpa [φ_fun, ha] using hφ'_noniso ⟨a, ha⟩

/-- Every `(3 * #T.edgeFinset)`-full nonempty `3`-uniform hypergraph `H` embeds the `3`-uniform
expansion `T.uniformExpansion 3` of any finite tree `T`. -/
theorem IsTree.exists_uniformExpansion_three_embeds_of_isDFull
    {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
    {T : SimpleGraph U} [DecidableRel T.Adj] (hT : T.IsTree)
    {H : TauCeti.UniformHypergraph 3 V}
    (hfull : H.IsDFull (3 * #T.edgeFinset)) (hne : H.edges.Nonempty) :
    (T.uniformExpansion 3).Embeds H := by
  classical
  rcases hne with ⟨e₀, he₀⟩
  by_cases hk0 : #T.edgeFinset = 0
  · have hU1 : Fintype.card U = 1 := by have := hT.card_edgeFinset; omega
    have hsub : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨v₀, _⟩ := Finset.card_pos.mp (by rw [H.edge_card e₀ he₀]; decide : 0 < #e₀)
    let f : U ⊕ (↥T.edgeFinset × Fin (3 - 2)) → V := fun _ ↦ v₀
    have hnot : ∀ ed : ↥T.edgeFinset, False := fun ed ↦ by
      have hpos : 0 < #T.edgeFinset := Finset.card_pos.mpr ⟨ed.1, ed.2⟩
      omega
    have hf_inj : Function.Injective f := by
      rintro (u₁ | ⟨ed₁, _⟩) (u₂ | ⟨ed₂, _⟩) _
      · exact congrArg Sum.inl (Subsingleton.elim u₁ u₂)
      · exact (hnot ed₂).elim
      · exact (hnot ed₁).elim
      · exact (hnot ed₁).elim
    have hf_hom : (T.uniformExpansion 3).IsHom H f :=
      TauCeti.UniformHypergraph.isHom_iff.mpr fun g hg ↦ by
        rcases (mem_edges_uniformExpansion_iff.mp hg).2 with ⟨ed, _⟩
        exact (hnot ed).elim
    exact TauCeti.UniformHypergraph.embeds_iff.mpr
      ⟨f, TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨hf_inj, hf_hom⟩⟩
  · have hk_pos : 1 ≤ #T.edgeFinset := Nat.pos_of_ne_zero hk0
    obtain ⟨r₀, r₁, r₂, hr01, _, _, rfl⟩ := Finset.card_eq_three.mp (H.edge_card e₀ he₀)
    have hr₀ : H.shadowGraph.Adj r₀ r₁ :=
      ⟨hr01, {r₀, r₁, r₂}, he₀, fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto⟩
    obtain ⟨φ, hφ_adj, _⟩ := exists_tree_hom_injective r₀ ⟨r₁, hr₀⟩ (3 * #T.edgeFinset)
      (fun _ hv _ havoid ↦
        TauCeti.UniformHypergraph.exists_shadowGraph_adj_notMem_of_isDFull hfull hv havoid)
      (Fintype.card U) T hT rfl (by omega)
    have hcard : Fintype.card U ≤ 2 * #T.edgeFinset := by
      have := hT.card_edgeFinset; omega
    refine TauCeti.UniformHypergraph.exists_uniformExpansion_three_embeds_of_partial
      hk_pos hcard φ ∅ (fun e ↦ (Finset.notMem_empty _ e.2).elim)
      (by intro e₁; exact (Finset.notMem_empty _ e₁.2).elim)
      (fun e _ ↦ (Finset.notMem_empty _ e.2).elim)
      (fun e ↦ (Finset.notMem_empty _ e.2).elim) ?_
    intro e _
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with | _ a b =>
    have hadj : T.Adj a b := T.mem_edgeFinset.mp hs
    have himg : (s(a, b) : Sym2 U).toFinset.image φ = {φ a, φ b} := by
      ext z; simp [Sym2.mem_iff]; tauto
    rw [himg]
    exact (TauCeti.UniformHypergraph.isDFull_three_iff_shadowGraph.mp hfull)
      (φ a) (φ b) (hφ_adj a b hadj)

end TreeFullExpansion

end SimpleGraph

/-! ### 3. Cycle expansion embedding from `3k`-fullness -/

namespace TauCeti.UniformHypergraph

section CycleFullExpansion

private lemma card_edgeFinset_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    #(SimpleGraph.cycleGraph k).edgeFinset = k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsum := (SimpleGraph.cycleGraph (n + 3)).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin (n + 3), (SimpleGraph.cycleGraph (n + 3)).degree v = 2 :=
    fun _ ↦ SimpleGraph.cycleGraph_degree_three_le
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

private lemma exists_linkGraph_adj_notMem_of_isDFull {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {d : ℕ} (hfull : H.IsDFull d) {u x : V}
    (hx : ∃ y : V, (H.linkGraph u).Adj x y) {avoid : Finset V} (havoid : #avoid < d) :
    ∃ z : V, z ∉ avoid ∧ (H.linkGraph u).Adj x z := by
  rcases hx with ⟨y, hxy, he⟩
  have hux : u ≠ x := by
    rintro rfl
    have hcard := H.edge_card ({u, u, y} : Finset V) he
    have hle : #({u, u, y} : Finset V) ≤ 2 := by
      rw [insert_eq_of_mem (by simp)]; exact (card_pair hxy).le
    omega
  have hadj_ux : H.shadowGraph.Adj u x := ⟨hux, {u, x, y}, he, fun t ht ↦ by
    simp only [mem_insert, mem_singleton] at ht ⊢; tauto⟩
  have hcodeg : d ≤ H.codegree {u, x} := isDFull_three_iff_shadowGraph.mp hfull u x hadj_ux
  have hcard_N : #(H.neighborhood {u, x}) = H.codegree {u, x} :=
    H.card_neighborhood_eq_codegree (by decide : 1 ≤ 3) (card_pair hux)
  have hdiff : (H.neighborhood {u, x} \ avoid).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      omega
  rcases hdiff with ⟨z, hz⟩
  rcases Finset.mem_sdiff.mp hz with ⟨hzN, hz_not⟩
  rcases (H.mem_neighborhood_iff_insert (by decide : 1 ≤ 3) (card_pair hux)).mp hzN with
    ⟨hz_ux, hz_edge⟩
  have he_eq : ({u, x, z} : Finset V) = insert z {u, x} := by
    ext t; simp only [mem_insert, mem_singleton]; tauto
  exact ⟨z, hz_not, fun h ↦ hz_ux (by simp [h]), he_eq ▸ hz_edge⟩

private lemma exists_linkGraph_path {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {d : ℕ} (hfull : H.IsDFull d)
    {u w₀ w₁ : V} (hw₀u : w₀ ≠ u) (hw₁u : w₁ ≠ u) (hadj₀ : (H.linkGraph u).Adj w₀ w₁) :
    ∀ m : ℕ, 2 ≤ m → m ≤ d →
      ∃ p : Fin m → V, Function.Injective p ∧ (∀ i : Fin m, p i ≠ u) ∧
        ∀ i : ℕ, (hi : i + 1 < m) → (H.linkGraph u).Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩) := by
  intro m hm hd
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm2 : m ≤ 1
    · have hm1 : m = 1 := by omega
      subst hm1
      refine ⟨fun i ↦ if i.1 = 0 then w₀ else w₁, fun i₁ i₂ hEq ↦ ?_,
        fun i ↦ by fin_cases i <;> assumption, fun i hi ↦ by
          have hi0 : i = 0 := by omega
          subst hi0; exact hadj₀⟩
      fin_cases i₁ <;> fin_cases i₂
      · rfl
      · exact absurd hEq hadj₀.ne
      · exact absurd hEq.symm hadj₀.ne
      · rfl
    · obtain ⟨p, hp_inj, hp_ne, hp_adj⟩ := ih (by omega) (by omega)
      let v := p ⟨m - 1, by omega⟩
      have hidx : (⟨m - 2 + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hv_noniso : ∃ y : V, (H.linkGraph u).Adj v y :=
        ⟨p ⟨m - 2, by omega⟩, (hidx ▸ hp_adj (m - 2) (by omega)).symm⟩
      let avoid : Finset V := Finset.univ.image p
      have havoid : #avoid < d := by
        have h1 : #avoid ≤ Fintype.card (Fin m) := (Finset.card_image_le).trans_eq (by simp)
        rw [Fintype.card_fin] at h1; omega
      obtain ⟨z, hz_avoid, hz_adj⟩ := exists_linkGraph_adj_notMem_of_isDFull hfull hv_noniso havoid
      have hz_u : z ≠ u := fun h ↦ H.not_linkGraph_adj_self_right u v (h ▸ hz_adj)
      let p' : Fin (m + 1) → V := fun i ↦ if hi : i.1 < m then p ⟨i.1, hi⟩ else z
      refine ⟨p', fun i₁ i₂ hEq ↦ ?_, fun i ↦ ?_, fun i hi ↦ ?_⟩
      · by_cases h1 : i₁.1 < m <;> by_cases h2 : i₂.1 < m <;>
          simp only [p', h1, h2, ↓reduceDIte] at hEq
        · exact Fin.ext (show i₁.1 = i₂.1 from
            congrArg (Fin.val : Fin m → ℕ) (hp_inj hEq))
        · exact absurd (hEq ▸ Finset.mem_image_of_mem p (Finset.mem_univ _)) hz_avoid
        · exact absurd (hEq.symm ▸ Finset.mem_image_of_mem p (Finset.mem_univ _)) hz_avoid
        · exact Fin.ext (by omega)
      · by_cases hi : i.1 < m <;> simp only [p', hi, ↓reduceDIte]
        · exact hp_ne ⟨i.1, hi⟩
        · exact hz_u
      · by_cases hi' : i + 1 < m
        · simp only [p', show i < m by omega, hi', ↓reduceDIte]; exact hp_adj i hi'
        · have hi_eq : i = m - 1 := by omega
          subst hi_eq
          simp only [p', show m - 1 < m by omega, show ¬ m - 1 + 1 < m by omega, ↓reduceDIte]
          exact hz_adj

private lemma fin_sub_val_eq_one {k : ℕ} {a b : Fin k} (hk : 3 ≤ k) (h : (b - a).val = 1) :
    (a.1 + 1 < k ∧ b.1 = a.1 + 1) ∨ (a.1 = k - 1 ∧ b.1 = 0) := by
  have hsub : (b ≤ a ∧ a.1 - b.1 = k - 1) ∨ (a ≤ b ∧ b.1 - a.1 = 1) := by
    rcases lt_or_ge b a with hlt | hle
    · have h1 : (b - a).val = k - (a.1 - b.1) := by rw [Fin.coe_sub_iff_lt.mpr hlt]; omega
      exact Or.inl ⟨hlt.le, by omega⟩
    · exact Or.inr ⟨hle, by have h1 : (b - a).val = b.1 - a.1 := Fin.sub_val_of_le hle; omega⟩
  rcases hsub with ⟨_, hdiff⟩ | ⟨_, hdiff⟩ <;> [right; left] <;> omega

/-- For every `k ≥ 3`, every `(3 * k)`-full nonempty `3`-uniform hypergraph `H` embeds the
`3`-uniform expansion `(SimpleGraph.cycleGraph k).uniformExpansion 3`. -/
theorem exists_cycleGraph_uniformExpansion_three_embeds_of_isDFull
    {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} {k : ℕ}
    (hk : 3 ≤ k) (hfull : H.IsDFull (3 * k)) (hne : H.edges.Nonempty) :
    ((SimpleGraph.cycleGraph k).uniformExpansion 3).Embeds H := by
  classical
  rcases hne with ⟨e₀, he₀⟩
  obtain ⟨u, w₀, w₁, huw0, huw1, hw01, rfl⟩ := Finset.card_eq_three.mp (H.edge_card e₀ he₀)
  have hadj₀ : (H.linkGraph u).Adj w₀ w₁ := ⟨hw01, he₀⟩
  obtain ⟨p, hp_inj, hp_ne, hp_adj⟩ :=
    exists_linkGraph_path hfull huw0.symm huw1.symm hadj₀ (k - 1) (by omega) (by omega)
  let φ_fun : Fin k → V := fun i ↦ if hi : i.1 = 0 then u else p ⟨i.1 - 1, by omega⟩
  have hφ_inj : Function.Injective φ_fun := fun a b hEq ↦ by
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · exact Fin.ext (ha.trans hb.symm)
    · simp only [φ_fun, ha, hb, ↓reduceDIte] at hEq; exact absurd hEq.symm (hp_ne _)
    · simp only [φ_fun, ha, hb, ↓reduceDIte] at hEq; exact absurd hEq (hp_ne _)
    · simp only [φ_fun, ha, hb, ↓reduceDIte] at hEq
      have hval : a.1 - 1 = b.1 - 1 := congrArg (Fin.val : Fin (k - 1) → ℕ) (hp_inj hEq)
      exact Fin.ext (by omega)
  let φ : Fin k ↪ V := ⟨φ_fun, hφ_inj⟩
  have hφ0 : ∀ i : Fin k, i.1 = 0 → φ i = u := fun i hi ↦ by
    change φ_fun i = u; simp [φ_fun, hi]
  have hφ_pos : ∀ i : Fin k, i.1 ≠ 0 → ∀ j : Fin (k - 1), j.1 + 1 = i.1 → φ i = p j :=
    fun i hi j hj ↦ by
      change φ_fun i = p j
      simp only [φ_fun, hi, ↓reduceDIte]
      exact congrArg p (Fin.ext (by dsimp; omega))
  have hstep : ∀ a b : Fin k, (b - a).val = 1 → H.shadowGraph.Adj (φ a) (φ b) := by
    intro a b hsub
    rcases fin_sub_val_eq_one hk hsub with ⟨ha_top, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
    · by_cases ha0 : a.1 = 0
      · rw [hφ0 a ha0, hφ_pos b (by omega) ⟨0, by omega⟩ (by dsimp; omega)]
        have hadj_01 := hp_adj 0 (by omega)
        rw [linkGraph_adj] at hadj_01
        refine ⟨(hp_ne ⟨0, by omega⟩).symm, {u, p ⟨0, by omega⟩, p ⟨1, by omega⟩},
          hadj_01.2, fun z hz ↦ ?_⟩
        simp only [mem_insert, mem_singleton] at hz ⊢; tauto
      · rw [hφ_pos a ha0 ⟨a.1 - 1, by omega⟩ (by dsimp; omega),
          hφ_pos b (by omega) ⟨a.1, by omega⟩ (by dsimp; omega)]
        have hadj_p := hp_adj (a.1 - 1) (by omega)
        have hidx : (⟨a.1 - 1 + 1, by omega⟩ : Fin (k - 1)) = ⟨a.1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at hadj_p
        exact H.linkGraph_le_shadowGraph u hadj_p
    · rw [hφ_pos a (by omega) ⟨k - 2, by omega⟩ (by dsimp; omega), hφ0 b hb_eq]
      have hadj_last := hp_adj (k - 3) (by omega)
      have hidx : (⟨k - 3 + 1, by omega⟩ : Fin (k - 1)) = ⟨k - 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, linkGraph_adj] at hadj_last
      refine ⟨hp_ne ⟨k - 2, by omega⟩, {u, p ⟨k - 3, by omega⟩, p ⟨k - 2, by omega⟩},
        hadj_last.2, fun z hz ↦ ?_⟩
      simp only [mem_insert, mem_singleton] at hz ⊢; tauto
  have hφ_adj : ∀ a b : Fin k, (SimpleGraph.cycleGraph k).Adj a b →
      H.shadowGraph.Adj (φ a) (φ b) := fun a b hab ↦ by
    rcases SimpleGraph.cycleGraph_adj'.mp hab with hba | hab'
    · exact (hstep b a hba).symm
    · exact hstep a b hab'
  have hedge : #(SimpleGraph.cycleGraph k).edgeFinset = k := card_edgeFinset_cycleGraph hk
  have hm : 1 ≤ #(SimpleGraph.cycleGraph k).edgeFinset := by omega
  have hcard : Fintype.card (Fin k) ≤ 2 * #(SimpleGraph.cycleGraph k).edgeFinset := by
    rw [Fintype.card_fin, hedge]; omega
  refine exists_uniformExpansion_three_embeds_of_partial hm hcard φ ∅
    (fun e ↦ (Finset.notMem_empty _ e.2).elim)
    (by intro e₁; exact (Finset.notMem_empty _ e₁.2).elim)
    (fun e _ ↦ (Finset.notMem_empty _ e.2).elim)
    (fun e ↦ (Finset.notMem_empty _ e.2).elim) ?_
  intro e _
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ a b =>
  have hadj : (SimpleGraph.cycleGraph k).Adj a b :=
    (SimpleGraph.cycleGraph k).mem_edgeFinset.mp hs
  have himg : (s(a, b) : Sym2 (Fin k)).toFinset.image φ = {φ a, φ b} := by
    ext z; simp [Sym2.mem_iff]; tauto
  rw [himg, hedge]
  exact (isDFull_three_iff_shadowGraph.mp hfull) (φ a) (φ b) (hφ_adj a b hadj)

end CycleFullExpansion

/-! ### 4. Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Positive non-vacuity witnesses: `complete 3 (Fin 5)` is `3`-full and nonempty, embedding
`(SimpleGraph.pathGraph 2).uniformExpansion 3`; and `complete 3 (Fin 11)` is `9`-full and
nonempty, embedding `(SimpleGraph.cycleGraph 3).uniformExpansion 3`. -/
theorem exists_fullExpansion_positive_witnesses :
    (complete 3 (Fin 5)).IsDFull 3 ∧
      (complete 3 (Fin 5)).edges.Nonempty ∧
      ((SimpleGraph.pathGraph 2).uniformExpansion 3).Embeds (complete 3 (Fin 5)) ∧
      (complete 3 (Fin 11)).IsDFull (3 * 3) ∧
      (complete 3 (Fin 11)).edges.Nonempty ∧
      ((SimpleGraph.cycleGraph 3).uniformExpansion 3).Embeds (complete 3 (Fin 11)) := by
  have hfull5 : (complete 3 (Fin 5)).IsDFull 3 := fun s hs ↦ by
    rw [codegree_complete (by decide : 2 ≤ 3) (card_eq_of_mem_shadow hs)]
    simp only [Fintype.card_fin]; decide
  have hne5 : (complete 3 (Fin 5)).edges.Nonempty :=
    ⟨{0, 1, 2}, mem_edges_complete.mpr (by decide)⟩
  have htree : (SimpleGraph.pathGraph 2).IsTree := SimpleGraph.isTree_pathGraph.mpr (by decide)
  have hedge_p2 : #(SimpleGraph.pathGraph 2).edgeFinset = 1 := by
    have hce := htree.card_edgeFinset
    rw [Fintype.card_fin] at hce
    omega
  have hfull11 : (complete 3 (Fin 11)).IsDFull (3 * 3) := fun s hs ↦ by
    rw [codegree_complete (by decide : 2 ≤ 3) (card_eq_of_mem_shadow hs)]
    simp only [Fintype.card_fin]; decide
  have hne11 : (complete 3 (Fin 11)).edges.Nonempty :=
    ⟨{0, 1, 2}, mem_edges_complete.mpr (by decide)⟩
  exact ⟨hfull5, hne5, htree.exists_uniformExpansion_three_embeds_of_isDFull
      (by rwa [hedge_p2, mul_one]) hne5,
    hfull11, hne11, exists_cycleGraph_uniformExpansion_three_embeds_of_isDFull
      (k := 3) le_rfl hfull11 hne11⟩

/-- Negative sharpness witnesses showing nonemptiness (`H.edges.Nonempty`) cannot be dropped in
either embedding theorem (even when `k = 0`), and confirming `(SimpleGraph.cycleGraph 3)`'s
`3`-uniform expansion has `6` vertices and does not embed into `complete 3 (Fin 5)`. -/
theorem exists_fullExpansion_negative_witnesses :
    (empty 3 (Fin 4)).IsDFull 3 ∧
      (empty 3 (Fin 4)).IsDFull (3 * 3) ∧
      ¬ (empty 3 (Fin 4)).edges.Nonempty ∧
      ¬ ((SimpleGraph.pathGraph 2).uniformExpansion 3).Embeds (empty 3 (Fin 4)) ∧
      ¬ ((SimpleGraph.cycleGraph 3).uniformExpansion 3).Embeds (empty 3 (Fin 4)) ∧
      ¬ ((SimpleGraph.pathGraph 1).uniformExpansion 3).Embeds (empty 3 Empty) ∧
      ¬ ((SimpleGraph.cycleGraph 3).uniformExpansion 3).Embeds (complete 3 (Fin 5)) := by
  refine ⟨isDFull_empty 3, isDFull_empty (3 * 3), by simp, ?_, ?_, ?_, ?_⟩
  · rw [embeds_iff]; rintro ⟨f, hf⟩
    have hemp := isHom_empty_right_iff.mp (isEmbed_iff.mp hf).2
    have hcard : #((SimpleGraph.pathGraph 2).uniformExpansion 3).edges = 1 := by
      rw [SimpleGraph.card_edges_uniformExpansion,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : 2 ≤ 3) h)]
      have htree : (SimpleGraph.pathGraph 2).IsTree := SimpleGraph.isTree_pathGraph.mpr (by decide)
      have hce := htree.card_edgeFinset
      rw [Fintype.card_fin] at hce
      omega
    rw [hemp, Finset.card_empty] at hcard
    exact one_ne_zero hcard.symm
  · rw [embeds_iff]; rintro ⟨f, hf⟩
    have hemp := isHom_empty_right_iff.mp (isEmbed_iff.mp hf).2
    have hcard : #((SimpleGraph.cycleGraph 3).uniformExpansion 3).edges = 3 := by
      rw [SimpleGraph.card_edges_uniformExpansion,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : 2 ≤ 3) h),
        card_edgeFinset_cycleGraph (k := 3) le_rfl]
    rw [hemp, Finset.card_empty] at hcard
    omega
  · rw [embeds_iff]; rintro ⟨f, _⟩
    exact (f (Sum.inl 0)).elim
  · rw [embeds_iff]; rintro ⟨f, hf⟩
    have hinj := (isEmbed_iff.mp hf).1
    have hcard := Fintype.card_le_of_injective f hinj
    have hC3 : #(SimpleGraph.cycleGraph 3).edgeFinset = 3 :=
      card_edgeFinset_cycleGraph (k := 3) le_rfl
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
      hC3] at hcard
    omega

end Witnesses

end TauCeti.UniformHypergraph
