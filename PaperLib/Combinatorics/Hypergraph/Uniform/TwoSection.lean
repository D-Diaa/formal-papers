/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Hypergraph.Uniform.ComplementComap
public import PaperLib.Combinatorics.Hypergraph.TuranDensity
public import PaperLib.Combinatorics.Hypergraph.Berge
public import PaperLib.Combinatorics.Hypergraph.CutNorm

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The 2-Section Graph, Berge Subhypergraphs, Turán Bounds, and Tuple Discrepancy

This module studies the 2-section (Gaifman) simple graph of a uniform hypergraph, its projection
properties for Berge subhypergraphs and Berge cycles, extremal Turán edge bounds on set-based
uniform hypergraphs, and order-`d` cut-norm discrepancy of the associated symmetric `k`-tuple
hypergraphs, proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.UniformHypergraph.twoSection`: the 2-section (Gaifman) simple graph on `V` in which
  distinct vertices are adjacent iff they lie in a common hyperedge of `H`.
- `PaperLib.FinUniformHypergraph.twoSection`: the 2-section simple graph of a finite-edge
  `k`-uniform hypergraph.
- `PaperLib.FinUniformHypergraph.bergeCopyToTwoSectionCopy`: canonical projection of a Berge copy
  `BergeCopy F H` onto a subgraph copy `SimpleGraph.Copy F (twoSection H)`.
- `PaperLib.UniformHypergraph.toSymUniform`: symmetric `k`-tuple indicator hypergraph associated to
  a `k`-uniform hypergraph on a finite vertex set.

## Main results

- `PaperLib.UniformHypergraph.isFree_finsetEquiv_iff`,
  `PaperLib.UniformHypergraph.card_edgeFinset_le_turanNumber`,
  `PaperLib.UniformHypergraph.edgeDensity_le_turanNumber_div_choose`: `ℱ`-freeness equivalence and
  normalized extremal Turán upper bounds for `Combinatorics.UniformHypergraph`.
- `PaperLib.UniformHypergraph.twoSection_eq_toSimpleGraph`,
  `PaperLib.UniformHypergraph.twoSection_top_of_two_le`,
  `PaperLib.UniformHypergraph.twoSection_colorable_of_isPartitePartition`: basic properties of the
  2-section graph and `k`-colorability for `k`-partite `k`-uniform hypergraphs.
- `PaperLib.FinUniformHypergraph.containsBerge_twoSection_isContained`,
  `PaperLib.FinUniformHypergraph.twoUniform_containsBerge_iff_isContained`,
  `PaperLib.FinUniformHypergraph.isBergeFree_cycleGraph_of_isAcyclic_twoSection`: subgraph
  projection of Berge copies into the 2-section, exact `k = 2` characterization of Berge
  containment, and Berge-cycle freeness when the 2-section is acyclic.
- `PaperLib.UniformHypergraph.edgeCount_toSymUniform`,
  `PaperLib.UniformHypergraph.edgeDensity_toSymUniform`,
  `PaperLib.UniformHypergraph.discrepancy_bot_toSymUniform`,
  `PaperLib.FinUniformHypergraph.discrepancy_complete_toSymUniform_le`,
  `PaperLib.UniformHypergraph.discrepancy_top_toSymUniform_le`: tuple edge density, vanishing on
  the empty hypergraph, and the diagonal-collision discrepancy bound
  `disc_d(K_V^{(k)}) ≤ 1 - |V|^{\underline{k}} / |V|^k` on complete `k`-uniform hypergraphs.

## References

- Claude Berge (1989), *Hypergraphs: Combinatorics of Finite Sets*, North-Holland Mathematical
  Library, Vol. 45, `doi:10.1016/S0924-6509(08)X7007-2`.
- Ervin Győri and Nathan Lemons (2012), *Hypergraphs with no cycle of a given length*,
  Combinatorics, Probability and Computing 21, pp. 193–201, `doi:10.1017/S0963548311000691`.
- W. Timothy Gowers (2007), *Hypergraph regularity and the multidimensional Szemerédi theorem*,
  Annals of Mathematics 166, pp. 897–946, `doi:10.4007/annals.2007.166.897`.
- Stasys Jukna (2011), *Extremal Combinatorics*, 2nd ed., Springer,
  `doi:10.1007/978-3-642-17364-6`.
-/

public section

open Finset
open scoped BigOperators
open Combinatorics.UniformHypergraph

namespace PaperLib

/-! ### Turán Freeness and Extremal Density Bounds -/

namespace UniformHypergraph

section TuranBounds

variable {r : ℕ} {U V : Type*}

/-- `Embeds` on finite-edge hypergraphs coerced via `ofTauCeti` agrees with
`TauCeti.UniformHypergraph.Embeds`. -/
theorem embeds_ofFinset_iff [DecidableEq V]
    (F : TauCeti.UniformHypergraph r U) (H : TauCeti.UniformHypergraph r V) :
    Embeds (ofTauCeti F) (ofTauCeti H) ↔ F.Embeds H := by
  rw [embeds_iff, TauCeti.UniformHypergraph.embeds_iff]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨f.injective, ?_⟩⟩
    rw [TauCeti.UniformHypergraph.isHom_iff]
    intro e he
    have hmem : e.map f ∈ (ofTauCeti H).edges := hf ((mem_edges_ofTauCeti F).mpr he)
    rwa [mem_edges_ofTauCeti, Finset.map_eq_image] at hmem
  · rintro ⟨f, hf⟩
    rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hf with ⟨hinj, hhom⟩
    refine ⟨⟨f, hinj⟩, fun e he ↦ ?_⟩
    rw [mem_edges_ofTauCeti, Finset.map_eq_image]
    exact (TauCeti.UniformHypergraph.isHom_iff.mp hhom) e ((mem_edges_ofTauCeti F).mp he)

/-- Subhypergraph embedding equivalence under `Combinatorics.UniformHypergraph.equivTauCeti`. -/
theorem embeds_finsetEquiv_iff [Fintype U] [Fintype V] [DecidableEq V]
    (F : Combinatorics.UniformHypergraph U r) (H : Combinatorics.UniformHypergraph V r) :
    Embeds F H ↔ (equivTauCeti F).Embeds (equivTauCeti H) := by
  classical
  rw [← embeds_ofFinset_iff, equivTauCeti_apply, equivTauCeti_apply,
    Combinatorics.UniformHypergraph.ofTauCeti_toTauCeti,
    Combinatorics.UniformHypergraph.ofTauCeti_toTauCeti]

/-- `ℱ`-freeness of `equivTauCeti H` is equivalent to forbidding `Embeds (ofTauCeti F.2) H` for
every `F ∈ ℱ`. -/
theorem isFree_finsetEquiv_iff [Fintype V] [DecidableEq V]
    (ℱ : Set (Σ m : ℕ, TauCeti.UniformHypergraph r (Fin m)))
    (H : Combinatorics.UniformHypergraph V r) :
    (equivTauCeti H).IsFree ℱ ↔ ∀ F ∈ ℱ, ¬ Embeds (ofTauCeti F.2) H := by
  classical
  rw [TauCeti.UniformHypergraph.isFree_iff]
  refine forall₂_congr fun F _ ↦ not_congr ?_
  have h1 := embeds_ofFinset_iff F.2 (equivTauCeti H)
  conv_lhs at h1 =>
    rw [equivTauCeti_apply, Combinatorics.UniformHypergraph.ofTauCeti_toTauCeti]
  exact h1.symm

/-- Any `ℱ`-free `r`-uniform hypergraph on a finite vertex set `V` has at most
`turanNumber r ℱ (Fintype.card V)` hyperedges. -/
theorem card_edgeFinset_le_turanNumber [Fintype V]
    {ℱ : Set (Σ m : ℕ, TauCeti.UniformHypergraph r (Fin m))}
    {H : Combinatorics.UniformHypergraph V r} [DecidablePred (· ∈ H.edges)]
    (hno : ∀ F ∈ ℱ, ¬ Embeds (ofTauCeti F.2) H) :
    H.edgeFinset.card ≤ TauCeti.UniformHypergraph.turanNumber r ℱ (Fintype.card V) := by
  classical
  have hfree : (equivTauCeti H).IsFree ℱ := (isFree_finsetEquiv_iff ℱ H).mpr hno
  have hle := TauCeti.UniformHypergraph.card_edges_le_turanNumber_of_fintype hfree
  rwa [card_edges_finsetEquiv] at hle

/-- Normalized Turán density bound for an `ℱ`-free `r`-uniform hypergraph on `V`. -/
theorem edgeDensity_le_turanNumber_div_choose [Fintype V]
    {ℱ : Set (Σ m : ℕ, TauCeti.UniformHypergraph r (Fin m))}
    {H : Combinatorics.UniformHypergraph V r} [DecidablePred (· ∈ H.edges)]
    (hno : ∀ F ∈ ℱ, ¬ Embeds (ofTauCeti F.2) H) :
    (H.edgeFinset.card : ℝ) / ((Fintype.card V).choose r : ℝ) ≤
      (TauCeti.UniformHypergraph.turanNumber r ℱ (Fintype.card V) : ℝ) /
        ((Fintype.card V).choose r : ℝ) :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_edgeFinset_le_turanNumber hno)) (by positivity)

end TuranBounds

/-! ### The 2-Section (Gaifman) Simple Graph -/

section TwoSection

variable {k : ℕ} {V : Type*}

/-- The **2-section** (Gaifman / primal graph) of a uniform hypergraph `H` on `V`: two distinct
vertices are adjacent if and only if they belong to a common hyperedge of `H`. -/
def twoSection (H : Combinatorics.UniformHypergraph V k) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ he ↦ ⟨he.1, he.2.2, he.2.1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `twoSection`. -/
@[grind =]
theorem twoSection_adj_iff (H : Combinatorics.UniformHypergraph V k) {u v : V} :
    (twoSection H).Adj u v ↔ u ≠ v ∧ ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e :=
  Iff.rfl

/-- At uniformity `k = 2`, `twoSection H` coincides with `H.toSimpleGraph`. -/
@[simp]
theorem twoSection_eq_toSimpleGraph (H : Combinatorics.UniformHypergraph V 2) :
    twoSection H = H.toSimpleGraph := by
  ext u v
  rw [twoSection_adj_iff, Combinatorics.UniformHypergraph.toSimpleGraph_adj_def]

/-- The 2-section of the empty uniform hypergraph is `⊥`. -/
@[simp]
theorem twoSection_bot (V : Type*) (k : ℕ) :
    twoSection (⊥ : Combinatorics.UniformHypergraph V k) = ⊥ := by
  ext u v
  simp only [twoSection_adj_iff, edges_bot, Set.mem_empty_iff_false, false_and, exists_false,
    and_false, SimpleGraph.bot_adj]

/-- When `2 ≤ k ≤ |V|`, the 2-section of the complete `k`-uniform hypergraph on `V` is `⊤`. -/
theorem twoSection_top_of_two_le [Fintype V] {k : ℕ}
    (hk : 2 ≤ k) (hkV : k ≤ Fintype.card V) :
    twoSection (⊤ : Combinatorics.UniformHypergraph V k) = ⊤ := by
  classical
  ext u v
  simp only [twoSection_adj_iff, mem_edges_top, SimpleGraph.top_adj]
  refine ⟨fun h ↦ h.1, fun huv ↦ ⟨huv, ?_⟩⟩
  have hsub_le : ({u, v} : Finset V).card ≤ k := by
    rw [Finset.card_pair huv]; exact hk
  have htop_le : k ≤ (Finset.univ : Finset V).card := by
    simpa only [card_univ] using hkV
  obtain ⟨e, huv_sub, _, he_card⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ ({u, v} : Finset V)) hsub_le htop_le
  exact ⟨e, he_card, huv_sub (Finset.mem_insert_self u {v}),
    huv_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩

/-- Monotonicity of `twoSection` with respect to subhypergraph inclusion. -/
theorem twoSection_mono {H₁ H₂ : Combinatorics.UniformHypergraph V k} (h : H₁ ≤ H₂) :
    twoSection H₁ ≤ twoSection H₂ := by
  intro u v ⟨huv, e, he, hu, hv⟩
  exact ⟨huv, e, h he, hu, hv⟩

/-- Every `k`-partite `k`-uniform hypergraph has `k`-colorable 2-section graph. -/
theorem twoSection_colorable_of_isPartitePartition {H : Combinatorics.UniformHypergraph V k}
    {f : V → Fin k} (hf : H.IsPartitePartition f) :
    (twoSection H).Colorable k := by
  rw [Combinatorics.UniformHypergraph.isPartitePartition_iff] at hf
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro u v hadj hEq
  rcases hadj with ⟨huv, e, he, hu, hv⟩
  exact huv (hf he hu hv hEq)

end TwoSection

end UniformHypergraph

/-! ### Finite-Edge 2-Section and Berge Subhypergraphs -/

namespace FinUniformHypergraph

section BergeTwoSection

variable {k : ℕ} {V W : Type*}

/-- The 2-section (Gaifman) simple graph of a finite-edge `k`-uniform hypergraph `H`. -/
def twoSection (H : TauCeti.UniformHypergraph k V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ he ↦ ⟨he.1, he.2.2, he.2.1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `FinUniformHypergraph.twoSection`. -/
@[grind =]
theorem twoSection_adj_iff (H : TauCeti.UniformHypergraph k V) {u v : V} :
    (twoSection H).Adj u v ↔ u ≠ v ∧ ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e :=
  Iff.rfl

/-- `ofTauCeti` intertwines `FinUniformHypergraph.twoSection` and
`UniformHypergraph.twoSection`. -/
@[simp]
theorem twoSection_toSet (H : TauCeti.UniformHypergraph k V) :
    UniformHypergraph.twoSection (ofTauCeti H) = twoSection H := by
  ext u v
  simp only [UniformHypergraph.twoSection_adj_iff, twoSection_adj_iff, mem_edges_ofTauCeti]

/-- Every Berge copy `b : BergeCopy F H` projects onto a subgraph copy of `F` inside
`twoSection H`. -/
def bergeCopyToTwoSectionCopy {F : SimpleGraph W} {H : TauCeti.UniformHypergraph k V}
    (b : TauCeti.UniformHypergraph.BergeCopy F H) :
    SimpleGraph.Copy F (twoSection H) where
  toHom :=
    { toFun := b.toVert
      map_rel' := by
        intro u v huv
        have hadj : F.Adj u v := huv
        have hne : b.toVert u ≠ b.toVert v := fun h ↦ F.ne_of_adj hadj (b.toVert.injective h)
        have he_mem : s(u, v) ∈ F.edgeSet := F.mem_edgeSet.mpr hadj
        let e := b.toEdge ⟨s(u, v), he_mem⟩
        refine ⟨hne, e.1, e.2, ?_, ?_⟩
        · exact b.mem_toEdge ⟨s(u, v), he_mem⟩ (Sym2.mem_mk_left u v)
        · exact b.mem_toEdge ⟨s(u, v), he_mem⟩ (Sym2.mem_mk_right u v) }
  injective' := b.toVert.injective

/-- If `H` contains a Berge copy of `F`, then `F` embeds as a subgraph into `twoSection H`. -/
theorem containsBerge_twoSection_isContained {F : SimpleGraph W}
    {H : TauCeti.UniformHypergraph k V} (h : H.ContainsBerge F) :
    SimpleGraph.IsContained F (twoSection H) := by
  rw [TauCeti.UniformHypergraph.containsBerge_iff] at h
  rcases h with ⟨b⟩
  exact ⟨bergeCopyToTwoSectionCopy b⟩

/-- At uniformity `k = 2`, `G.toUniformHypergraph` contains a Berge copy of `F` if and only if
`F` is contained as a subgraph of `G`. -/
theorem twoUniform_containsBerge_iff_isContained [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W) :
    G.toUniformHypergraph.ContainsBerge F ↔ SimpleGraph.IsContained F G := by
  classical
  have h2sec : twoSection G.toUniformHypergraph = G := by
    ext u v
    rw [twoSection_adj_iff]
    constructor
    · rintro ⟨huv, e, he, hu, hv⟩
      rw [SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.isNClique_iff] at he
      exact he.1 hu hv huv
    · intro hadj
      refine ⟨G.ne_of_adj hadj, {u, v}, ?_, Finset.mem_insert_self u {v},
        Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
      rw [SimpleGraph.insert_mem_toUniformHypergraph_edges]
      exact hadj
  constructor
  · intro h
    have hc := containsBerge_twoSection_isContained h
    rwa [h2sec] at hc
  · rintro ⟨c⟩
    rw [TauCeti.UniformHypergraph.containsBerge_iff]
    refine ⟨⟨c.toEmbedding, ?_, ?_⟩⟩
    · refine ⟨fun e ↦ ⟨(e.1.map c.toEmbedding).toFinset, ?_⟩, ?_⟩
      · rcases e with ⟨e, he⟩
        refine Sym2.ind (fun u v huv ↦ ?_) e he
        rw [show (s(u, v).map c.toEmbedding).toFinset =
            {c.toEmbedding u, c.toEmbedding v} by ext w; simp,
          SimpleGraph.insert_mem_toUniformHypergraph_edges]
        exact c.toHom.map_rel (F.mem_edgeSet.mp huv)
      · intro e₁ e₂ hEq
        have hval : (e₁.1.map c.toEmbedding).toFinset = (e₂.1.map c.toEmbedding).toFinset :=
          congrArg Subtype.val hEq
        apply Subtype.ext
        rcases e₁ with ⟨e₁, he₁⟩
        rcases e₂ with ⟨e₂, he₂⟩
        revert hval
        refine Sym2.ind (fun u₁ v₁ _ ↦ ?_) e₁ he₁
        refine Sym2.ind (fun u₂ v₂ _ ↦ ?_) e₂ he₂
        intro hval
        dsimp only at hval
        have hs1 : (Sym2.map (⇑c.toEmbedding) s(u₁, v₁)).toFinset =
            {c.toEmbedding u₁, c.toEmbedding v₁} := by ext w; simp
        have hs2 : (Sym2.map (⇑c.toEmbedding) s(u₂, v₂)).toFinset =
            {c.toEmbedding u₂, c.toEmbedding v₂} := by ext w; simp
        rw [hs1, hs2] at hval
        ext w
        have hw : c.toEmbedding w ∈ ({c.toEmbedding u₁, c.toEmbedding v₁} : Finset V) ↔
            c.toEmbedding w ∈ ({c.toEmbedding u₂, c.toEmbedding v₂} : Finset V) := by rw [hval]
        simp only [Finset.mem_insert, Finset.mem_singleton, c.toEmbedding.injective.eq_iff] at hw
        simpa only [Sym2.mem_iff] using hw
    · intro e w hw
      rcases e with ⟨e, he⟩
      refine Sym2.ind (fun u v _ hw' ↦ ?_) e he hw
      simp only [Sym2.mem_iff] at hw'
      rcases hw' with rfl | rfl <;>
        exact Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨_, by simp, rfl⟩)

/-- If the 2-section graph of `H` is acyclic, then `H` contains no Berge cycle of length `m ≥ 3`. -/
theorem isBergeFree_cycleGraph_of_isAcyclic_twoSection {H : TauCeti.UniformHypergraph k V}
    (hacyc : (twoSection H).IsAcyclic) {m : ℕ} (hm : 3 ≤ m) :
    H.IsBergeFree (SimpleGraph.cycleGraph m) := by
  rw [TauCeti.UniformHypergraph.isBergeFree_iff]
  intro hberge
  have hcont := containsBerge_twoSection_isContained hberge
  obtain ⟨_, p, hp, _⟩ := (SimpleGraph.cycleGraph_isContained_iff (by omega)).mp hcont
  exact hacyc p hp

end BergeTwoSection

/-! ### Complete-Hypergraph Cut-Norm Discrepancy Bound -/

/-- Order-`d` cut-norm discrepancy of the complete `k`-uniform hypergraph on `V` is bounded above
by the diagonal collision probability `1 - |V|^{\underline{k}} / |V|^k`. -/
theorem discrepancy_complete_toSymUniform_le {V : Type*} [Fintype V] [Nonempty V] (k d : ℕ) :
    (TauCeti.UniformHypergraph.complete k V).toSymUniform.discrepancy d ≤
      1 - ((Fintype.card V).descFactorial k : ℝ) / ((Fintype.card V : ℝ) ^ k) := by
  classical
  let H := (TauCeti.UniformHypergraph.complete k V).toSymUniform
  have hp_eq : H.edgeDensity =
      ((Fintype.card V).descFactorial k : ℝ) / ((Fintype.card V : ℝ) ^ k) := by
    rw [Hypergraph.SymUniform.edgeDensity_def,
      TauCeti.UniformHypergraph.edgeCount_toSymUniform,
      TauCeti.UniformHypergraph.card_edges_complete,
      ← Nat.descFactorial_eq_factorial_mul_choose]
  rw [← hp_eq, Hypergraph.SymUniform.discrepancy_def, Hypergraph.cutNorm_le_iff]
  intro S
  let cyl : (Fin k → V) → ℝ := fun x ↦
    ∏ B : {B : Finset (Fin k) // B.card = d},
      if (fun j : ↥B.1 ↦ x j.1) ∈ S B then (1 : ℝ) else 0
  have hcyl_mem : ∀ x, cyl x ∈ Set.Icc 0 1 := by
    intro x
    refine ⟨Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num, ?_⟩
    refine Finset.prod_le_one₀ (fun _ _ ↦ by split_ifs <;> norm_num) ?_
    intro _ _
    split_ifs <;> norm_num
  have hexp_zero : (𝔼 x : Fin k → V, (H.indicator x - H.edgeDensity)) = 0 :=
    H.expect_indicator_sub_edgeDensity
  have hpos_bound : (𝔼 x : Fin k → V, (H.indicator x - H.edgeDensity) * cyl x) ≤
      1 - H.edgeDensity := by
    calc (𝔼 x : Fin k → V, (H.indicator x - H.edgeDensity) * cyl x)
        ≤ 𝔼 x : Fin k → V, (1 - H.edgeDensity) * cyl x := by
            refine Finset.expect_le_expect fun x _ ↦ ?_
            exact mul_le_mul_of_nonneg_right (by linarith [H.indicator_le_one x]) (hcyl_mem x).1
      _ ≤ 𝔼 _x : Fin k → V, (1 - H.edgeDensity) := by
            refine Finset.expect_le_expect fun x _ ↦ ?_
            have h1p : 0 ≤ 1 - H.edgeDensity := sub_nonneg.mpr H.edgeDensity_le_one
            calc (1 - H.edgeDensity) * cyl x
                ≤ (1 - H.edgeDensity) * 1 := mul_le_mul_of_nonneg_left (hcyl_mem x).2 h1p
              _ = 1 - H.edgeDensity := mul_one _
      _ = 1 - H.edgeDensity := Fintype.expect_const _
  have hneg_bound : -(𝔼 x : Fin k → V, (H.indicator x - H.edgeDensity) * cyl x) ≤
      1 - H.edgeDensity := by
    have hrewrite :
        -(𝔼 x : Fin k → V, (H.indicator x - H.edgeDensity) * cyl x) =
          𝔼 x : Fin k → V, (H.indicator x - H.edgeDensity) * (1 - cyl x) := by
      have hsub :
          (𝔼 x : Fin k → V, (H.indicator x - H.edgeDensity) * (1 - cyl x)) =
            (𝔼 x : Fin k → V, (H.indicator x - H.edgeDensity)) -
              (𝔼 x : Fin k → V, (H.indicator x - H.edgeDensity) * cyl x) := by
        rw [← Finset.expect_sub_distrib]
        refine Finset.expect_congr rfl fun x _ ↦ by ring
      rw [hsub, hexp_zero, zero_sub]
    rw [hrewrite]
    calc (𝔼 x : Fin k → V, (H.indicator x - H.edgeDensity) * (1 - cyl x))
        ≤ 𝔼 x : Fin k → V, (1 - H.edgeDensity) * (1 - cyl x) := by
            refine Finset.expect_le_expect fun x _ ↦ ?_
            exact mul_le_mul_of_nonneg_right (by linarith [H.indicator_le_one x])
              (sub_nonneg.mpr (hcyl_mem x).2)
      _ ≤ 𝔼 _x : Fin k → V, (1 - H.edgeDensity) := by
            refine Finset.expect_le_expect fun x _ ↦ ?_
            have h1p : 0 ≤ 1 - H.edgeDensity := sub_nonneg.mpr H.edgeDensity_le_one
            calc (1 - H.edgeDensity) * (1 - cyl x)
                ≤ (1 - H.edgeDensity) * 1 :=
                  mul_le_mul_of_nonneg_left (by linarith [(hcyl_mem x).1]) h1p
              _ = 1 - H.edgeDensity := mul_one _
      _ = 1 - H.edgeDensity := Fintype.expect_const _
  exact abs_le.mpr ⟨by linarith, hpos_bound⟩

end FinUniformHypergraph

/-! ### Symmetric `k`-Tuple Hypergraph Discrepancy on `Combinatorics.UniformHypergraph` -/

namespace UniformHypergraph

section SymUniformDiscrepancy

variable {k : ℕ} {V : Type*}

/-- Canonical embedding of `H : Combinatorics.UniformHypergraph V k` (`[Fintype V]`) into the
symmetric `k`-tuple hypergraph `Hypergraph.SymUniform k V`. -/
noncomputable def toSymUniform [Fintype V] (H : Combinatorics.UniformHypergraph V k) :
    Hypergraph.SymUniform k V :=
  (equivTauCeti H).toSymUniform

/-- `toSymUniform` on `ofTauCeti H` agrees with `H.toSymUniform`. -/
@[simp]
theorem toSymUniform_ofFinset [Fintype V] (H : TauCeti.UniformHypergraph k V) :
    toSymUniform (ofTauCeti H) = H.toSymUniform := by
  classical
  rw [toSymUniform, equivTauCeti_apply, toTauCeti_ofTauCeti]

/-- Each hyperedge of `H` contributes `k!` ordered tuples to `toSymUniform H`. -/
theorem edgeCount_toSymUniform [Fintype V] (H : Combinatorics.UniformHypergraph V k)
    [DecidablePred (· ∈ H.edges)] :
    (toSymUniform H).edgeCount = k.factorial * H.edgeFinset.card := by
  rw [toSymUniform, TauCeti.UniformHypergraph.edgeCount_toSymUniform, card_edges_finsetEquiv]

/-- Ordered-tuple edge density of `toSymUniform H` equals `k! · |E(H)| / |V|^k`. -/
theorem edgeDensity_toSymUniform [Fintype V] (H : Combinatorics.UniformHypergraph V k)
    [DecidablePred (· ∈ H.edges)] :
    (toSymUniform H).edgeDensity =
      ((k.factorial : ℝ) * (H.edgeFinset.card : ℝ)) / ((Fintype.card V : ℝ) ^ k) := by
  rw [Hypergraph.SymUniform.edgeDensity_def, edgeCount_toSymUniform]
  push_cast
  rfl

/-- Order-`d` discrepancy of `toSymUniform (ofTauCeti H)` coincides with
`H.toSymUniform.discrepancy d`. -/
theorem discrepancy_toSymUniform_ofFinset [Fintype V]
    (d : ℕ) (H : TauCeti.UniformHypergraph k V) :
    (toSymUniform (ofTauCeti H)).discrepancy d = H.toSymUniform.discrepancy d := by
  rw [toSymUniform_ofFinset]

/-- Order-`d` discrepancy vanishes on the empty `k`-uniform hypergraph `⊥`. -/
@[simp]
theorem discrepancy_bot_toSymUniform [Fintype V] (d : ℕ) :
    (toSymUniform (⊥ : Combinatorics.UniformHypergraph V k)).discrepancy d = 0 := by
  have hemp : toSymUniform (⊥ : Combinatorics.UniformHypergraph V k) =
      Hypergraph.SymUniform.empty k V := by
    rw [toSymUniform, finsetEquiv_bot]
    ext x
    rw [TauCeti.UniformHypergraph.toSymUniform_def, Hypergraph.SymUniform.edgeSet_empty]
    simp only [TauCeti.UniformHypergraph.edges_empty, notMem_empty, and_false,
      Set.mem_ofPred_eq, Set.mem_empty_iff_false]
  rw [hemp, Hypergraph.SymUniform.discrepancy_empty]

/-- Order-`d` discrepancy on the complete `k`-uniform hypergraph `⊤` is bounded above by
`1 - |V|^{\underline{k}} / |V|^k`. -/
theorem discrepancy_top_toSymUniform_le [Fintype V] [Nonempty V] (d : ℕ) :
    (toSymUniform (⊤ : Combinatorics.UniformHypergraph V k)).discrepancy d ≤
      1 - ((Fintype.card V).descFactorial k : ℝ) / ((Fintype.card V : ℝ) ^ k) := by
  rw [toSymUniform, finsetEquiv_top]
  exact FinUniformHypergraph.discrepancy_complete_toSymUniform_le k d

/-- Order-`d` quasirandomness of `toSymUniform (ofTauCeti H)` agrees with
`H.toSymUniform.IsQuasirandomOfOrder d ε`. -/
theorem isQuasirandomOfOrder_toSymUniform_ofFinset_iff [Fintype V]
    (d : ℕ) (ε : ℝ) (H : TauCeti.UniformHypergraph k V) :
    (toSymUniform (ofTauCeti H)).IsQuasirandomOfOrder d ε ↔
      H.toSymUniform.IsQuasirandomOfOrder d ε := by
  rw [toSymUniform_ofFinset]

end SymUniformDiscrepancy

end UniformHypergraph

section Examples

example : UniformHypergraph.twoSection fanoHypergraph = (⊤ : SimpleGraph (Fin 7)) := by
  ext u v
  simp only [UniformHypergraph.twoSection_adj_iff, mem_edges_fanoHypergraph, fanoEdgeFinset_def,
    SimpleGraph.top_adj]
  revert u v
  decide

example : (equivTauCeti fanoHypergraph).ContainsBerge (SimpleGraph.cycleGraph 3) := by
  let H := equivTauCeti fanoHypergraph
  have he01 : ({0, 1, 3} : Finset (Fin 7)) ∈ H.edges := by
    rw [mem_edges_equivTauCeti, mem_edges_fanoHypergraph, fanoEdgeFinset_def]
    decide
  have he12 : ({1, 2, 4} : Finset (Fin 7)) ∈ H.edges := by
    rw [mem_edges_equivTauCeti, mem_edges_fanoHypergraph, fanoEdgeFinset_def]
    decide
  have he02 : ({6, 0, 2} : Finset (Fin 7)) ∈ H.edges := by
    rw [mem_edges_equivTauCeti, mem_edges_fanoHypergraph, fanoEdgeFinset_def]
    decide
  let pickEdge : Sym2 (Fin 3) → Finset (Fin 7) := fun s ↦
    if s = s(0, 1) then {0, 1, 3}
    else if s = s(1, 2) then {1, 2, 4}
    else {6, 0, 2}
  have hcases : ∀ e : (SimpleGraph.cycleGraph 3).edgeSet,
      e.1 = s(0, 1) ∨ e.1 = s(1, 2) ∨ e.1 = s(0, 2) := by
    rintro ⟨e, he⟩
    refine Sym2.ind (fun u v huv ↦ ?_) e he
    revert u v huv
    decide
  have hp1 : pickEdge s(0, 1) = {0, 1, 3} := by decide
  have hp2 : pickEdge s(1, 2) = {1, 2, 4} := by decide
  have hp3 : pickEdge s(0, 2) = {6, 0, 2} := by decide
  rw [TauCeti.UniformHypergraph.containsBerge_iff]
  refine ⟨⟨⟨fun i ↦ ⟨i.1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using h)⟩, ?_, ?_⟩⟩
  · refine ⟨fun e ↦ ⟨pickEdge e.1, ?_⟩, ?_⟩
    · rcases hcases e with h | h | h
      · rw [h, hp1]; exact he01
      · rw [h, hp2]; exact he12
      · rw [h, hp3]; exact he02
    · intro e₁ e₂ hEq
      have hval : pickEdge e₁.1 = pickEdge e₂.1 := congrArg Subtype.val hEq
      rcases hcases e₁ with h1 | h1 | h1 <;> rcases hcases e₂ with h2 | h2 | h2
      · exact Subtype.ext (h1.trans h2.symm)
      · rw [h1, h2, hp1, hp2] at hval; exact absurd hval (by decide)
      · rw [h1, h2, hp1, hp3] at hval; exact absurd hval (by decide)
      · rw [h1, h2, hp2, hp1] at hval; exact absurd hval (by decide)
      · exact Subtype.ext (h1.trans h2.symm)
      · rw [h1, h2, hp2, hp3] at hval; exact absurd hval (by decide)
      · rw [h1, h2, hp3, hp1] at hval; exact absurd hval (by decide)
      · rw [h1, h2, hp3, hp2] at hval; exact absurd hval (by decide)
      · exact Subtype.ext (h1.trans h2.symm)
  · intro e w hw
    change (⟨w.1, by omega⟩ : Fin 7) ∈ pickEdge e.1
    rcases hcases e with h1 | h1 | h1
    · rw [h1, Sym2.mem_iff] at hw
      rw [h1, hp1]
      rcases hw with rfl | rfl <;> decide
    · rw [h1, Sym2.mem_iff] at hw
      rw [h1, hp2]
      rcases hw with rfl | rfl <;> decide
    · rw [h1, Sym2.mem_iff] at hw
      rw [h1, hp3]
      rcases hw with rfl | rfl <;> decide

example :
    (UniformHypergraph.toSymUniform (⊥ : Combinatorics.UniformHypergraph (Fin 4) 3)).discrepancy 2 =
        0 ∧
      (UniformHypergraph.toSymUniform
        (⊤ : Combinatorics.UniformHypergraph (Fin 4) 3)).discrepancy 2 ≤ 5 / 8 := by
  refine ⟨UniformHypergraph.discrepancy_bot_toSymUniform 2, ?_⟩
  have htop := UniformHypergraph.discrepancy_top_toSymUniform_le (V := Fin 4) (k := 3) 2
  norm_num [Nat.descFactorial] at htop ⊢
  linarith

end Examples

end PaperLib
