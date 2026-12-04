module

public import PaperLib.Combinatorics.ExtremalGraphTheory.ZykovSymmetrization
public import PaperLib.Combinatorics.Hypergraph.Expansion
public import PaperLib.Combinatorics.Hypergraph.TuranDensity
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Combinatorics.SimpleGraph.Crosscut
public import PaperLib.Combinatorics.SimpleGraph.TriangleBlowup

import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Uniform Star Hypergraphs, Clique Three-Graphs, and Shadow Turán Bounds

This module develops $3$-uniform star hypergraphs, triangle $3$-graphs of simple graphs,
$\delta$-closeness to star $3$-graphs, and the shadow Turán upper bound for triangle blowups:

1. **Triangle 3-graph (`PaperLib.SimpleGraph.cliqueThreeGraph`)**: the $3$-uniform hypergraph
   of triangles of a simple graph `G`, with edge count `G.triangleCount`.
2. **Star 3-graph (`PaperLib.UniformHypergraph.starThreeGraph`)**: the $3$-uniform hypergraph on
   `Fin n` of all $3$-subsets meeting `{0, ..., t - 1}`, its exact edge count
   `n.choose 3 - (n - t).choose 3`, and non-embeddability of `F.uniformExpansion 3` whenever
   `(t + 1 : ℕ∞) ≤ F.vertexCoverNum`.
3. **Stability target (`PaperLib.UniformHypergraph.IsDeltaCloseToStarThreeGraph`)**:
   $\delta$-closeness to a $t$-star $3$-graph, with $\delta$-monotonicity.
4. **Shadow Turán bound**:
   `¬ PaperLib.SimpleGraph.triangleBlowup F ⊑ G →`
   `¬ (F.uniformExpansion 3).Embeds (PaperLib.SimpleGraph.cliqueThreeGraph G)`
   and `generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 3))`
   `(PaperLib.SimpleGraph.triangleBlowup F) ≤ singleTuranNumber (F.uniformExpansion 3) n`.
5. **Non-vacuity and sharpness witnesses**: explicit private witnesses (under standard Lean axioms)
   on `Fin 3` and `Fin 4`.

## Main declarations

- `PaperLib.SimpleGraph.cliqueThreeGraph`, `PaperLib.SimpleGraph.cliqueThreeGraph_def`,
  `PaperLib.SimpleGraph.mem_edges_cliqueThreeGraph_iff`,
  `PaperLib.SimpleGraph.card_edges_cliqueThreeGraph_eq_triangleCount`
- `PaperLib.UniformHypergraph.starThreeGraph`, `PaperLib.UniformHypergraph.starThreeGraph_def`,
  `PaperLib.UniformHypergraph.mem_edges_starThreeGraph_iff`,
  `PaperLib.UniformHypergraph.card_edges_starThreeGraph_eq`,
  `PaperLib.UniformHypergraph.not_embeds_uniformExpansion_starThreeGraph`,
  `PaperLib.UniformHypergraph.card_edges_starThreeGraph_le_singleTuranNumber`
- `PaperLib.UniformHypergraph.IsDeltaCloseToStarThreeGraph`,
  `PaperLib.UniformHypergraph.isDeltaCloseToStarThreeGraph_def`,
  `PaperLib.UniformHypergraph.isDeltaCloseToStarThreeGraph_iff`,
  `PaperLib.UniformHypergraph.IsDeltaCloseToStarThreeGraph.mono_delta`
- `PaperLib.SimpleGraph.cliqueThreeGraph_not_embeds_uniformExpansion_of_triangleBlowup_free`,
  `PaperLib.SimpleGraph.generalizedTuranNumber_triangle_triangleBlowup_le_singleTuranNumber`
-/

public section

open Finset SimpleGraph

/-! ### 1. Triangle 3-graph -/

namespace PaperLib.SimpleGraph

section CliqueThreeGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The $3$-uniform hypergraph of triangles (`3`-cliques) of a finite simple graph `G`. -/
@[expose] def cliqueThreeGraph : TauCeti.UniformHypergraph 3 V where
  edges := G.cliqueFinset 3
  edge_card _ he := (G.mem_cliqueFinset_iff.mp he).card_eq

/-- Definitional unfolding of `cliqueThreeGraph G`. -/
lemma cliqueThreeGraph_def :
    cliqueThreeGraph G =
      ⟨G.cliqueFinset 3, fun _ he ↦ (G.mem_cliqueFinset_iff.mp he).card_eq⟩ := by rfl

/-- Membership characterization for hyperedges of `cliqueThreeGraph G`. -/
@[simp, grind =] lemma mem_edges_cliqueThreeGraph_iff {e : Finset V} :
    e ∈ (cliqueThreeGraph G).edges ↔ G.IsNClique 3 e := by
  rw [cliqueThreeGraph_def, G.mem_cliqueFinset_iff]

/-- The number of hyperedges of `cliqueThreeGraph G` equals `G.triangleCount`. -/
@[simp] theorem card_edges_cliqueThreeGraph_eq_triangleCount :
    #(cliqueThreeGraph G).edges = G.triangleCount := by
  rw [cliqueThreeGraph_def, G.triangleCount_def]

end CliqueThreeGraph

end PaperLib.SimpleGraph

/-! ### 2. Star 3-graph, Turán lower bound, and $\delta$-closeness -/

namespace PaperLib.UniformHypergraph

open TauCeti (UniformHypergraph)
open TauCeti.UniformHypergraph

section StarThreeGraph

/-- The $3$-uniform star hypergraph on `Fin n` with `t`-vertex center `{0, ..., t - 1}`,
consisting of all $3$-element subsets of `Fin n` containing at least one vertex `< t`. -/
@[expose] def starThreeGraph (n t : ℕ) : UniformHypergraph 3 (Fin n) where
  edges := (Finset.univ.powersetCard 3).filter fun e ↦ ∃ i ∈ e, i.1 < t
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

/-- Definitional unfolding of `starThreeGraph n t`. -/
lemma starThreeGraph_def (n t : ℕ) :
    starThreeGraph n t =
      ⟨(Finset.univ.powersetCard 3).filter fun e ↦ ∃ i ∈ e, i.1 < t,
        fun _ he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2⟩ := by rfl

/-- Membership characterization for hyperedges of `starThreeGraph n t`. -/
@[grind =] lemma mem_edges_starThreeGraph_iff {n t : ℕ} {e : Finset (Fin n)} :
    e ∈ (starThreeGraph n t).edges ↔ e.card = 3 ∧ ∃ i ∈ e, i.1 < t := by
  rw [starThreeGraph_def]
  simp [Finset.mem_powersetCard]

/-- For `t ≤ n`, `starThreeGraph n t` has `n.choose 3 - (n - t).choose 3` hyperedges. -/
theorem card_edges_starThreeGraph_eq {n t : ℕ} (ht : t ≤ n) :
    #(starThreeGraph n t).edges = n.choose 3 - (n - t).choose 3 := by
  let P := (Finset.univ : Finset (Fin n)).powersetCard 3
  let Q := P.filter fun e ↦ ∀ i ∈ e, t ≤ i.1
  have hpart : #(starThreeGraph n t).edges + #Q = #P := by
    rw [starThreeGraph_def]
    simpa [Q, not_exists, not_lt] using Finset.card_filter_add_card_filter_not
      (s := P) (p := fun e : Finset (Fin n) ↦ ∃ i ∈ e, i.1 < t)
  have hP : #P = n.choose 3 := by simp [P]
  let f : Fin (n - t) ↪ Fin n :=
    ⟨fun i ↦ ⟨t + i.1, by omega⟩, fun i j h ↦ Fin.ext (by simp only [Fin.mk.injEq] at h; omega)⟩
  have hQ : #Q = (n - t).choose 3 := by
    have hcard_nt : #(Finset.univ : Finset (Fin (n - t))) = n - t := Finset.card_fin (n - t)
    rw [← hcard_nt, ← Finset.card_powersetCard 3]
    symm
    refine Finset.card_bij (fun s _ ↦ s.map f) ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_map, hs.2]
      · intro i hi
        rcases Finset.mem_map.mp hi with ⟨j, _, rfl⟩
        exact Nat.le_add_right t j.1
    · intro s₁ _ s₂ _ hEq
      exact Finset.map_injective f hEq
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heP, hege⟩
      rw [Finset.mem_powersetCard] at heP
      let s : Finset (Fin (n - t)) := e.attach.map
        ⟨fun i ↦ ⟨i.1.1 - t, Nat.sub_lt_sub_right (hege i.1 i.2) i.1.isLt⟩, fun i j h ↦ by
          have hi := hege i.1 i.2
          have hj := hege j.1 j.2
          exact Subtype.ext (Fin.ext (by simp only [Fin.mk.injEq] at h; omega))⟩
      refine ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_map, Finset.card_attach, heP.2]
      · ext x
        simp only [s, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          have hyge := hege y hy
          convert hy using 1
          exact Fin.ext (Nat.add_sub_cancel' hyge)
        · intro hx
          have hxge := hege x hx
          refine ⟨⟨x.1 - t, Nat.sub_lt_sub_right hxge x.isLt⟩, ⟨x, hx, rfl⟩, ?_⟩
          exact Fin.ext (Nat.add_sub_cancel' hxge)
  omega

/-- If `F.vertexCoverNum ≥ t + 1`, then `F.uniformExpansion 3` does not embed into
`starThreeGraph n t`. -/
theorem not_embeds_uniformExpansion_starThreeGraph {U : Type*} [Fintype U] [DecidableEq U]
    {F : SimpleGraph U} [DecidableRel F.Adj] {n t : ℕ}
    (hcov : (t + 1 : ℕ∞) ≤ F.vertexCoverNum) :
    ¬ (F.uniformExpansion 3).Embeds (starThreeGraph n t) := by
  classical
  rintro hemb
  rcases embeds_iff.mp hemb with ⟨φ, hφ⟩
  rcases isEmbed_iff.mp hφ with ⟨hφ_inj, hφ_hom⟩
  let S : Finset U := Finset.univ.filter fun u : U ↦ (φ (Sum.inl u)).1 < t
  let Ebad : Finset ↥F.edgeFinset := Finset.univ.filter fun e ↦ ∀ u ∈ e.1, u ∉ S
  let i₀ : Fin (3 - 2) := ⟨0, by omega⟩
  have hEbad_lt : ∀ e ∈ Ebad, (φ (Sum.inr (e, i₀))).1 < t := by
    intro e he
    have he_not : ∀ u ∈ e.1, u ∉ S := (Finset.mem_filter.mp he).2
    let f : Finset (U ⊕ (↥F.edgeFinset × Fin (3 - 2))) :=
      e.1.toFinset.image Sum.inl ∪ (Finset.univ : Finset (Fin (3 - 2))).image fun i ↦ Sum.inr (e, i)
    have hf_mem : f ∈ (F.uniformExpansion 3).edges :=
      SimpleGraph.mem_edges_uniformExpansion_iff.mpr ⟨by omega, e, rfl⟩
    have himg := (mem_edges_starThreeGraph_iff.mp ((isHom_iff.mp hφ_hom) f hf_mem)).2
    rcases himg with ⟨x, hx_mem, hx_lt⟩
    rcases Finset.mem_image.mp hx_mem with ⟨y, hy_mem, rfl⟩
    rcases Finset.mem_union.mp hy_mem with hyL | hyR
    · rcases Finset.mem_image.mp hyL with ⟨u, hu, rfl⟩
      have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hx_lt⟩
      exact absurd huS (he_not u (Sym2.mem_toFinset.mp hu))
    · rcases Finset.mem_image.mp hyR with ⟨i, _, rfl⟩
      have hi : i = i₀ := Fin.ext (by omega)
      simpa [hi] using hx_lt
  let A : Finset (Fin n) := S.image fun u ↦ φ (Sum.inl u)
  let B : Finset (Fin n) := Ebad.image fun e ↦ φ (Sum.inr (e, i₀))
  have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
    rcases Finset.mem_image.mp hxA with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hxB with ⟨e, _, hEq⟩
    exact Sum.inl_ne_inr (hφ_inj hEq.symm)
  have hsubAB : A ∪ B ⊆ Finset.univ.filter fun i : Fin n ↦ i.1 < t := by
    intro x hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ x, ?_⟩
    rcases Finset.mem_union.mp hx with hxA | hxB
    · rcases Finset.mem_image.mp hxA with ⟨u, hu, rfl⟩
      exact (Finset.mem_filter.mp hu).2
    · rcases Finset.mem_image.mp hxB with ⟨e, he, rfl⟩
      exact hEbad_lt e he
  have hcard_lt : #(Finset.univ.filter fun i : Fin n ↦ i.1 < t) ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp
    · have hbij : #(Finset.univ.filter fun i : Fin n ↦ i.1 < t) ≤
          #(Finset.univ : Finset (Fin t)) := by
        refine Finset.card_le_card_of_injOn (fun i : Fin n ↦ ⟨i.1 % t, Nat.mod_lt i.1 htpos⟩)
          ?_ ?_
        · intro _ _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
        · intro a ha b hb hEq
          have ha' : a.1 < t := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
          have hb' : b.1 < t := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
          simp only [Fin.mk.injEq, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hEq
          exact Fin.ext hEq
      simpa using hbij
  have hsum_le : S.card + Ebad.card ≤ t := by
    have hA : A.card = S.card :=
      Finset.card_image_of_injective S fun _ _ h ↦ Sum.inl.inj (hφ_inj h)
    have hB : B.card = Ebad.card :=
      Finset.card_image_of_injective Ebad fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj (hφ_inj h))).1
    rw [← hA, ← hB, ← Finset.card_union_of_disjoint hdisjAB]
    exact (Finset.card_le_card hsubAB).trans hcard_lt
  have hne_e : ∀ e : ↥F.edgeFinset, e.1.toFinset.Nonempty := fun e ↦
    Finset.card_pos.mp (by rw [F.card_toFinset_mem_edgeFinset e]; omega)
  let pick : ↥F.edgeFinset → U := fun e ↦ (hne_e e).choose
  have hpick_mem : ∀ e : ↥F.edgeFinset, pick e ∈ e.1 := fun e ↦
    Sym2.mem_toFinset.mp (hne_e e).choose_spec
  let S' : Finset U := S ∪ Ebad.image pick
  have hvc : F.IsVertexCover (S' : Set U) := by
    intro u v hadj
    by_cases hu : u ∈ S
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _ hu))
    · by_cases hv : v ∈ S
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_union_left _ hv))
      · let e : ↥F.edgeFinset := ⟨s(u, v), F.mem_edgeFinset.mpr hadj⟩
        have heE : e ∈ Ebad := Finset.mem_filter.mpr ⟨Finset.mem_univ e, fun w hw ↦ by
          rw [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl <;> assumption⟩
        have hpe := hpick_mem e
        rw [Sym2.mem_iff] at hpe
        rcases hpe with hpu | hpv
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨e, heE, hpu⟩)))
        · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨e, heE, hpv⟩)))
  have hS'_card : S'.card ≤ t := by
    calc S'.card ≤ S.card + (Ebad.image pick).card := Finset.card_union_le _ _
      _ ≤ S.card + Ebad.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ t := hsum_le
  have hle_cov : F.vertexCoverNum ≤ (t : ℕ∞) := by
    calc F.vertexCoverNum ≤ (S' : Set U).encard := hvc.vertexCoverNum_le
      _ = (S'.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard S'
      _ ≤ (t : ℕ∞) := Nat.cast_le.mpr hS'_card
  have hle_t : (t + 1 : ℕ∞) ≤ (t : ℕ∞) := hcov.trans hle_cov
  rw [← Nat.cast_one, ← Nat.cast_add, Nat.cast_le] at hle_t
  omega

/-- Lower bound on `singleTuranNumber (F.uniformExpansion 3) n` from `starThreeGraph n t`. -/
theorem card_edges_starThreeGraph_le_singleTuranNumber {U : Type*} [Fintype U] [DecidableEq U]
    {F : SimpleGraph U} [DecidableRel F.Adj] {n t : ℕ}
    (hcov : (t + 1 : ℕ∞) ≤ F.vertexCoverNum) :
    #(starThreeGraph n t).edges ≤ singleTuranNumber (F.uniformExpansion 3) n :=
  card_edges_le_singleTuranNumber (not_embeds_uniformExpansion_starThreeGraph hcov)

end StarThreeGraph

section DeltaClose

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A $3$-uniform hypergraph `H` on `n = Fintype.card V` vertices is `δ`-close to the $t$-star
hypergraph if there exists a `t`-vertex subset `L` whose complement induces at most `δ n^2`
hyperedges and whose members each have degree at least `(1 / 2 - δ) n^2`. -/
@[expose] def IsDeltaCloseToStarThreeGraph (H : UniformHypergraph 3 V) (t : ℕ) (δ : ℝ) : Prop :=
  ∃ L : Finset V, L.card = t ∧
    ((#(H.induce (Lᶜ)).edges : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 2) ∧
    ∀ v ∈ L, (1 / 2 - δ) * (Fintype.card V : ℝ) ^ 2 ≤ (H.degree v : ℝ)

/-- Definitional unfolding of `IsDeltaCloseToStarThreeGraph`. -/
lemma isDeltaCloseToStarThreeGraph_def (H : UniformHypergraph 3 V) (t : ℕ) (δ : ℝ) :
    IsDeltaCloseToStarThreeGraph H t δ =
      (∃ L : Finset V, L.card = t ∧
        ((#(H.induce (Lᶜ)).edges : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 2) ∧
        ∀ v ∈ L, (1 / 2 - δ) * (Fintype.card V : ℝ) ^ 2 ≤ (H.degree v : ℝ)) := by rfl

/-- Characterization lemma for `IsDeltaCloseToStarThreeGraph`. -/
lemma isDeltaCloseToStarThreeGraph_iff {H : UniformHypergraph 3 V} {t : ℕ} {δ : ℝ} :
    IsDeltaCloseToStarThreeGraph H t δ ↔
      ∃ L : Finset V, L.card = t ∧
        ((#(H.induce (Lᶜ)).edges : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 2) ∧
        ∀ v ∈ L, (1 / 2 - δ) * (Fintype.card V : ℝ) ^ 2 ≤ (H.degree v : ℝ) :=
  Iff.rfl

/-- `IsDeltaCloseToStarThreeGraph` is monotone in `δ`. -/
theorem IsDeltaCloseToStarThreeGraph.mono_delta {H : UniformHypergraph 3 V} {t : ℕ} {δ₁ δ₂ : ℝ}
    (h : IsDeltaCloseToStarThreeGraph H t δ₁) (hδ : δ₁ ≤ δ₂) :
    IsDeltaCloseToStarThreeGraph H t δ₂ := by
  rcases h with ⟨L, hL, hind, hdeg⟩
  have hsq : 0 ≤ (Fintype.card V : ℝ) ^ 2 := by positivity
  refine ⟨L, hL, hind.trans ?_, fun v hv ↦ ?_⟩
  · nlinarith
  · exact le_trans (by nlinarith) (hdeg v hv)

end DeltaClose

end PaperLib.UniformHypergraph

/-! ### 3. Shadow Turán bound for triangle blowups -/

namespace PaperLib.SimpleGraph

section ShadowTuran

/-- If `G` is `F.triangleBlowup`-free, then `F.uniformExpansion 3` does not embed into
`cliqueThreeGraph G`. -/
theorem cliqueThreeGraph_not_embeds_uniformExpansion_of_triangleBlowup_free
    {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {F : SimpleGraph U} [DecidableRel F.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : ¬ PaperLib.SimpleGraph.triangleBlowup F ⊑ G) :
    ¬ (F.uniformExpansion 3).Embeds (cliqueThreeGraph G) := by
  intro hemb
  rcases TauCeti.UniformHypergraph.embeds_iff.mp hemb with ⟨φ, hφ⟩
  rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hφ with ⟨hφ_inj, hφ_hom⟩
  let i₀ : Fin (3 - 2) := ⟨0, by omega⟩
  let ψ : U ⊕ F.edgeFinset → V := Sum.elim (fun u ↦ φ (Sum.inl u))
    (fun e ↦ φ (Sum.inr (e, i₀)))
  have hψ_inj : Function.Injective ψ := by
    rintro (u₁ | e₁) (u₂ | e₂) hEq
    · exact congrArg Sum.inl (Sum.inl.inj (hφ_inj hEq))
    · exact absurd (hφ_inj hEq) Sum.inl_ne_inr
    · exact absurd (hφ_inj hEq) Sum.inr_ne_inl
    · exact congrArg Sum.inr (Prod.mk.inj (Sum.inr.inj (hφ_inj hEq))).1
  have hedge_clique : ∀ e : ↥F.edgeFinset,
      G.IsNClique 3 ((e.1.toFinset.image Sum.inl ∪
        (Finset.univ : Finset (Fin (3 - 2))).image (fun i ↦ Sum.inr (e, i))).image φ) := by
    intro e
    have hf_mem : (e.1.toFinset.image Sum.inl ∪
        (Finset.univ : Finset (Fin (3 - 2))).image (fun i ↦ Sum.inr (e, i))) ∈
        (F.uniformExpansion 3).edges :=
      mem_edges_uniformExpansion_iff.mpr ⟨by omega, e, rfl⟩
    exact (mem_edges_cliqueThreeGraph_iff G).mp
      ((TauCeti.UniformHypergraph.isHom_iff.mp hφ_hom) _ hf_mem)
  let hψ_hom : PaperLib.SimpleGraph.triangleBlowup F →g G :=
    { toFun := ψ
      map_rel' := by
        rintro (u₁ | e₁) (u₂ | e₂) hadj
        · rw [PaperLib.SimpleGraph.triangleBlowup_adj_inl_inl] at hadj
          let e : ↥F.edgeFinset := ⟨s(u₁, u₂), F.mem_edgeFinset.mpr hadj⟩
          have hcl := (hedge_clique e).1
          have hm₁ : ψ (Sum.inl u₁) ∈ ((e.1.toFinset.image Sum.inl ∪
              (Finset.univ : Finset (Fin (3 - 2))).image (fun i ↦ Sum.inr (e, i))).image φ) :=
            Finset.mem_image_of_mem φ (Finset.mem_union_left _
              (Finset.mem_image_of_mem Sum.inl (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u₁ u₂))))
          have hm₂ : ψ (Sum.inl u₂) ∈ ((e.1.toFinset.image Sum.inl ∪
              (Finset.univ : Finset (Fin (3 - 2))).image (fun i ↦ Sum.inr (e, i))).image φ) :=
            Finset.mem_image_of_mem φ (Finset.mem_union_left _
              (Finset.mem_image_of_mem Sum.inl (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u₁ u₂))))
          exact hcl hm₁ hm₂ (hψ_inj.ne (by simp [hadj.ne]))
        · rw [PaperLib.SimpleGraph.triangleBlowup_adj_inl_inr] at hadj
          have hcl := (hedge_clique e₂).1
          have hm₁ : ψ (Sum.inl u₁) ∈ ((e₂.1.toFinset.image Sum.inl ∪
              (Finset.univ : Finset (Fin (3 - 2))).image (fun i ↦ Sum.inr (e₂, i))).image φ) :=
            Finset.mem_image_of_mem φ (Finset.mem_union_left _
              (Finset.mem_image_of_mem Sum.inl (Sym2.mem_toFinset.mpr hadj)))
          have hm₂ : ψ (Sum.inr e₂) ∈ ((e₂.1.toFinset.image Sum.inl ∪
              (Finset.univ : Finset (Fin (3 - 2))).image (fun i ↦ Sum.inr (e₂, i))).image φ) :=
            Finset.mem_image_of_mem φ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ i₀)))
          exact hcl hm₁ hm₂ (hψ_inj.ne Sum.inl_ne_inr)
        · rw [PaperLib.SimpleGraph.triangleBlowup_adj_inr_inl] at hadj
          have hcl := (hedge_clique e₁).1
          have hm₁ : ψ (Sum.inr e₁) ∈ ((e₁.1.toFinset.image Sum.inl ∪
              (Finset.univ : Finset (Fin (3 - 2))).image (fun i ↦ Sum.inr (e₁, i))).image φ) :=
            Finset.mem_image_of_mem φ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ i₀)))
          have hm₂ : ψ (Sum.inl u₂) ∈ ((e₁.1.toFinset.image Sum.inl ∪
              (Finset.univ : Finset (Fin (3 - 2))).image (fun i ↦ Sum.inr (e₁, i))).image φ) :=
            Finset.mem_image_of_mem φ (Finset.mem_union_left _
              (Finset.mem_image_of_mem Sum.inl (Sym2.mem_toFinset.mpr hadj)))
          exact hcl hm₁ hm₂ (hψ_inj.ne Sum.inr_ne_inl)
        · exact absurd hadj (PaperLib.SimpleGraph.not_triangleBlowup_adj_inr_inr e₁ e₂) }
  exact hfree (Copy.mk hψ_hom hψ_inj).isContained

/-- The generalized Turán number `ex(n, K_3, F.triangleBlowup)` is bounded above by
`singleTuranNumber (F.uniformExpansion 3) n`. -/
theorem generalizedTuranNumber_triangle_triangleBlowup_le_singleTuranNumber
    {U : Type*} [Fintype U] [DecidableEq U] (F : SimpleGraph U) [DecidableRel F.Adj] (n : ℕ) :
    generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 3))
      (PaperLib.SimpleGraph.triangleBlowup F) ≤
      TauCeti.UniformHypergraph.singleTuranNumber (F.uniformExpansion 3) n := by
  classical
  refine generalizedExtremalNumber_le_iff.mpr fun G hfree ↦ ?_
  have hnot_free : ¬ PaperLib.SimpleGraph.triangleBlowup F ⊑ G := hfree
  have hnot_emb := cliqueThreeGraph_not_embeds_uniformExpansion_of_triangleBlowup_free hnot_free
  rw [PaperLib.SimpleGraph.copyCount_top_fin_three_eq_triangleCount,
    ← card_edges_cliqueThreeGraph_eq_triangleCount G]
  exact TauCeti.UniformHypergraph.card_edges_le_singleTuranNumber hnot_emb

end ShadowTuran

end PaperLib.SimpleGraph

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

namespace PaperLib.SimpleGraph

/-- Concrete witness on `Fin 3`: `cliqueThreeGraph (completeGraph (Fin 3))` has `1` hyperedge
(`Finset.univ`), whereas `cliqueThreeGraph (emptyGraph (Fin 3))` has `0` hyperedges. -/
private theorem cliqueThreeGraph_complete_fin_three_witness :
    #(cliqueThreeGraph (⊤ : SimpleGraph (Fin 3))).edges = 1 ∧
      (Finset.univ : Finset (Fin 3)) ∈ (cliqueThreeGraph (⊤ : SimpleGraph (Fin 3))).edges ∧
      #(cliqueThreeGraph (⊥ : SimpleGraph (Fin 3))).edges = 0 := by
  refine ⟨by decide, by decide, by decide⟩

end PaperLib.SimpleGraph

namespace PaperLib.UniformHypergraph

open TauCeti.UniformHypergraph

/-- Concrete witness on `Fin 4`: `starThreeGraph 4 1` has `3` hyperedges, contains `{0, 1, 2}`,
and omits `{1, 2, 3}`. -/
private theorem starThreeGraph_four_one_witness :
    #(starThreeGraph 4 1).edges = 3 ∧
      ({0, 1, 2} : Finset (Fin 4)) ∈ (starThreeGraph 4 1).edges ∧
      ({1, 2, 3} : Finset (Fin 4)) ∉ (starThreeGraph 4 1).edges := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_edges_starThreeGraph_eq (by omega)]; norm_num
  · rw [mem_edges_starThreeGraph_iff]
    exact ⟨by decide, 0, by decide, by decide⟩
  · rw [mem_edges_starThreeGraph_iff]
    rintro ⟨_, i, hi, hilt⟩
    fin_cases i <;> simp at hi hilt

/-- Positive witness: `starThreeGraph 4 1` is `(1 / 3)`-close to a `1`-star $3$-graph. -/
private theorem isDeltaCloseToStarThreeGraph_witness_pos :
    IsDeltaCloseToStarThreeGraph (starThreeGraph 4 1) 1 (1 / 3) := by
  refine ⟨{0}, Finset.card_singleton 0, ?_, ?_⟩
  · have hemp : ((starThreeGraph 4 1).induce ({0}ᶜ : Finset (Fin 4))).edges = ∅ := by
      ext e
      simp only [mem_induce_edges_iff, mem_edges_starThreeGraph_iff,
        Finset.notMem_empty, iff_false, not_and]
      rintro ⟨_, i, hi, hilt⟩ hsub
      have h0 : i = 0 := Fin.ext (by omega)
      exact (Finset.mem_compl.mp (hsub hi)) (Finset.mem_singleton.mpr h0)
    rw [hemp, Finset.card_empty]
    norm_num [Fintype.card_fin]
  · intro v hv
    rw [Finset.mem_singleton.mp hv]
    have hdeg0 : (starThreeGraph 4 1).degree 0 = 3 := by
      rw [degree_def, incEdges_def]
      have hfilt : (starThreeGraph 4 1).edges.filter ((0 : Fin 4) ∈ ·) =
          (starThreeGraph 4 1).edges := by
        refine Finset.filter_true_of_mem fun e he ↦ ?_
        rcases (mem_edges_starThreeGraph_iff.mp he).2 with ⟨i, hi, hilt⟩
        have h0 : i = 0 := Fin.ext (by omega)
        exact h0 ▸ hi
      rw [hfilt, card_edges_starThreeGraph_eq (by omega)]
      norm_num
    rw [hdeg0]
    norm_num [Fintype.card_fin]

/-- Negative witness: `starThreeGraph 4 1` is not `(1 / 4)`-close to a `1`-star $3$-graph,
because every vertex has degree at most `3 < (1 / 2 - 1 / 4) * 4^2 = 4`. -/
private theorem isDeltaCloseToStarThreeGraph_witness_neg :
    ¬ IsDeltaCloseToStarThreeGraph (starThreeGraph 4 1) 1 (1 / 4) := by
  rintro ⟨L, hL, _, hdeg⟩
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hL
  have hvL : v ∈ L := hv ▸ Finset.mem_singleton_self v
  have hdv := hdeg v hvL
  have hle3 : (starThreeGraph 4 1).degree v ≤ 3 := by
    rw [degree_def, incEdges_def]
    calc #((starThreeGraph 4 1).edges.filter (v ∈ ·))
        ≤ #(starThreeGraph 4 1).edges := Finset.card_filter_le _ _
      _ = 3 := by rw [card_edges_starThreeGraph_eq (by omega)]; norm_num
  have hle3R : ((starThreeGraph 4 1).degree v : ℝ) ≤ 3 := by exact_mod_cast hle3
  norm_num [Fintype.card_fin] at hdv
  linarith

end PaperLib.UniformHypergraph

end Witnesses
