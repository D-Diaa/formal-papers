module

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FinCases

/-!
# Modular Edge Colorings (`1 mod k`) and the Mod `k` Chromatic Index

This module develops $1 \bmod k$ edge colorings of simple graphs (`SimpleGraph V`), the mod-$k$
edge-chromatic index $\chi'_k(G)$, structural closure and decomposition rules, the
Botler–Colucci–Kohayakawa additive-constant conjecture predicate, and concrete exact evaluations
including subgraph non-monotonicity:

1. **Modular edge colorings (`SimpleGraph.EdgeLabeling.IsModEdgeColoring`)**: an edge labeling
   `C : G.EdgeLabeling α` is a $1 \bmod k$ edge coloring if every vertex having at least one
   incident edge of color `c` has a finite color-`c` neighborhood of cardinality congruent to `1`
   modulo `k`. Provides finite-degree equivalence, proper-coloring embedding, injective palette
   relabelling, isomorphism pullback, and constant-color sufficiency.
2. **Mod-$k$ colorability and mod-$k$ chromatic index (`SimpleGraph.IsModEdgeColorable`,
   `SimpleGraph.modEdgeChromaticIndex`)**: the `ℕ∞`-valued infimum of `n : ℕ` for which `G` admits
   a $1 \bmod k$ edge coloring with palette `Fin n`. Establishes threshold characterizations,
   isomorphism invariance, Vizing and line-graph chromatic bounds, disjoint union / subgraph
   splitting (`isModEdgeColorable_of_sdiff`, `isModEdgeColorable_add_one_of_forall_modEq_one`), and
   total edge-count bounds.
3. **Conjecture predicate (`SimpleGraph.BotlerColucciKohayakawaConjecture`)**: canonical `Prop`
   stating existence of an absolute constant `C : ℕ` with `χ'_k(G) ≤ k + C` for all `k ≥ 2` and
   all finite graphs, with a universe-polymorphic characterization.
4. **Exact benchmarks and subgraph non-monotonicity**: exact evaluations $\chi'_k(K_2) = 1$,
   $\chi'_k(K_3) = 3$, $\chi'_k(K_{1,k}) = k$, and $\chi'_k(K_{1,k+1}) = 1$ for $k \ge 2$,
   witnessing that $\chi'_k$ is **not** monotone under induced or spanning subgraphs.

## Main declarations

- `SimpleGraph.EdgeLabeling.IsModEdgeColoring`,
  `SimpleGraph.EdgeLabeling.isModEdgeColoring_iff_degree`
- `SimpleGraph.IsModEdgeColorable`, `SimpleGraph.isModEdgeColorable_of_sdiff`,
  `SimpleGraph.isModEdgeColorable_add_one_of_forall_modEq_one`
- `SimpleGraph.modEdgeChromaticIndex`, `SimpleGraph.modEdgeChromaticIndex_le_iff`,
  `SimpleGraph.modEdgeChromaticIndex_le_chromaticNumber_lineGraph`,
  `SimpleGraph.modEdgeChromaticIndex_le_maxDegree_add_one`
- `SimpleGraph.BotlerColucciKohayakawaConjecture`,
  `SimpleGraph.botlerColucciKohayakawaConjecture_iff_forall_fintype`
- `SimpleGraph.modEdgeChromaticIndex_top_fin_two`,
  `SimpleGraph.modEdgeChromaticIndex_top_fin_three`, `SimpleGraph.modEdgeChromaticIndex_starGraph`,
  `SimpleGraph.modEdgeChromaticIndex_starGraph_succ`,
  `SimpleGraph.not_mono_modEdgeChromaticIndex`
-/

@[expose] public section

open Finset

namespace SimpleGraph

namespace EdgeLabeling

section Basic

variable {V W α β : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- An edge labeling `C : G.EdgeLabeling α` is a *`1 mod k` edge coloring* of `G` if, in every
color class `C.labelGraph c`, every vertex incident to at least one edge of color `c` has a finite
neighborhood of cardinality congruent to `1` modulo `k`. -/
def IsModEdgeColoring (C : G.EdgeLabeling α) (k : ℕ) : Prop :=
  ∀ (c : α) (v : V), ((C.labelGraph c).neighborSet v).Nonempty →
    ((C.labelGraph c).neighborSet v).Finite ∧ ((C.labelGraph c).neighborSet v).ncard ≡ 1 [MOD k]

/-- Definitional expansion of `EdgeLabeling.IsModEdgeColoring`. -/
lemma isModEdgeColoring_def (C : G.EdgeLabeling α) (k : ℕ) :
    C.IsModEdgeColoring k ↔
      ∀ (c : α) (v : V), ((C.labelGraph c).neighborSet v).Nonempty →
        ((C.labelGraph c).neighborSet v).Finite ∧
          ((C.labelGraph c).neighborSet v).ncard ≡ 1 [MOD k] :=
  Iff.rfl

/-- Characterization of `EdgeLabeling.IsModEdgeColoring`. -/
@[simp, grind =]
theorem isModEdgeColoring_iff {C : G.EdgeLabeling α} {k : ℕ} :
    C.IsModEdgeColoring k ↔
      ∀ (c : α) (v : V), ((C.labelGraph c).neighborSet v).Nonempty →
        ((C.labelGraph c).neighborSet v).Finite ∧
          ((C.labelGraph c).neighborSet v).ncard ≡ 1 [MOD k] :=
  Iff.rfl

/-- On a finite simple graph with decidable adjacency and decidable palette equality, `C` is a
`1 mod k` edge coloring iff every nonzero degree in each color class `C.labelGraph c` satisfies
`(C.labelGraph c).degree v ≡ 1 [MOD k]`. -/
theorem isModEdgeColoring_iff_degree [Fintype V] [DecidableRel G.Adj] [DecidableEq α]
    {C : G.EdgeLabeling α} {k : ℕ} :
    C.IsModEdgeColoring k ↔
      ∀ (c : α) (v : V), (C.labelGraph c).degree v ≠ 0 →
        (C.labelGraph c).degree v ≡ 1 [MOD k] := by
  have hncard : ∀ (c : α) (v : V),
      ((C.labelGraph c).neighborSet v).ncard = (C.labelGraph c).degree v := fun c v ↦ by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have hne : ∀ (c : α) (v : V),
      ((C.labelGraph c).neighborSet v).Nonempty ↔ (C.labelGraph c).degree v ≠ 0 := fun c v ↦ by
    rw [← Nat.pos_iff_ne_zero, degree_pos_iff_exists_adj]
    exact Iff.rfl
  refine ⟨fun h c v hdeg ↦ ?_, fun h c v hne' ↦ ⟨Set.toFinite _, ?_⟩⟩
  · rw [← hncard c v]
    exact (h c v ((hne c v).mpr hdeg)).2
  · rw [hncard c v]
    exact h c v ((hne c v).mp hne')

/-- Post-composing a `1 mod k` edge coloring with an injective map on colors preserves `1 mod k`
edge-colorings. -/
theorem IsModEdgeColoring.compRight_of_injective {C : G.EdgeLabeling α} {k : ℕ}
    (hC : C.IsModEdgeColoring k) {f : α → β} (hf : Function.Injective f) :
    (C.compRight f).IsModEdgeColoring k := by
  intro b v ⟨u, hu⟩
  obtain ⟨hvu, hcol⟩ := (labelGraph_adj v u).mp hu
  set a : α := C ⟨s(v, u), hvu⟩
  have hlg : (C.compRight f).labelGraph b = C.labelGraph a := by
    ext x y
    simp only [labelGraph_adj, compRight_apply, ← hcol, hf.eq_iff]
    rfl
  rw [hlg]
  exact hC a v ⟨u, (labelGraph_adj v u).mpr ⟨hvu, rfl⟩⟩

/-- Pulling back a `1 mod k` edge coloring along a graph isomorphism yields a `1 mod k` edge
coloring. -/
theorem IsModEdgeColoring.pullback_of_iso {C : G.EdgeLabeling α} {k : ℕ}
    (hC : C.IsModEdgeColoring k) (φ : H ≃g G) :
    (C.pullback φ.toHom).IsModEdgeColoring k := by
  intro c v ⟨u, hu⟩
  have himg : φ '' ((C.pullback φ.toHom).labelGraph c).neighborSet v =
      (C.labelGraph c).neighborSet (φ v) := by
    ext w
    simp only [Set.mem_image, mem_neighborSet, labelGraph_adj, pullback_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, ⟨hvz, hzcol⟩, rfl⟩
      exact ⟨φ.map_rel_iff.mpr hvz, hzcol⟩
    · rintro ⟨hvw, hwcol⟩
      refine ⟨φ.symm w, ⟨?_, ?_⟩, φ.apply_symm_apply w⟩
      · exact φ.map_rel_iff.mp (by simpa [φ.apply_symm_apply] using hvw)
      · have hmap : φ.toHom.mapEdgeSet ⟨s(v, φ.symm w),
            φ.map_rel_iff.mp (by simpa [φ.apply_symm_apply] using hvw)⟩ =
            ⟨s(φ v, w), hvw⟩ := by
          ext; simp [φ.apply_symm_apply]
        rwa [hmap]
  obtain ⟨hvu, hcol⟩ := (labelGraph_adj v u).mp hu
  have hadjG : (C.labelGraph c).Adj (φ v) (φ u) :=
    (labelGraph_adj (φ v) (φ u)).mpr ⟨φ.map_rel_iff.mpr hvu, hcol⟩
  obtain ⟨hfin, hmod⟩ := hC c (φ v) ⟨φ u, hadjG⟩
  rw [← himg] at hfin hmod
  exact ⟨(Set.finite_image_iff φ.injective.injOn).mp hfin,
    (Set.ncard_image_of_injective _ φ.injective) ▸ hmod⟩

/-- Every proper edge coloring is a `1 mod k` edge coloring for every modulus `k : ℕ`. -/
theorem isModEdgeColoring_of_isProperEdgeColoring {C : G.EdgeLabeling α}
    (hC : G.IsProperEdgeColoring C) (k : ℕ) : C.IsModEdgeColoring k := by
  intro c v ⟨u, hu⟩
  obtain ⟨hvu, hucol⟩ := (labelGraph_adj v u).mp hu
  have hns : (C.labelGraph c).neighborSet v = {u} := by
    ext w
    simp only [mem_neighborSet, labelGraph_adj, Set.mem_singleton_iff]
    exact ⟨fun ⟨hvw, hwcol⟩ ↦ isProperEdgeColoring_iff_forall_adj.mp hC v w u hvw hvu
      (hwcol.trans hucol.symm), fun h ↦ h ▸ ⟨hvu, hucol⟩⟩
  rw [hns]
  exact ⟨Set.finite_singleton u, by rw [Set.ncard_singleton]⟩

/-- Every edge labeling on the edgeless graph `⊥` is vacuously a `1 mod k` edge coloring. -/
theorem isModEdgeColoring_bot (C : (⊥ : SimpleGraph V).EdgeLabeling α) (k : ℕ) :
    C.IsModEdgeColoring k := by
  intro c v ⟨u, hu⟩
  exact False.elim (by simpa using C.labelGraph_le hu)

/-- A monochromatic edge labeling of `G` is a `1 mod k` edge coloring whenever every active vertex
of `G` has finite neighborhood of cardinality congruent to `1` modulo `k`. -/
theorem isModEdgeColoring_const_of_degree_modEq_one {k : ℕ} {a : α}
    (hG : ∀ v : V, (G.neighborSet v).Nonempty →
      (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≡ 1 [MOD k]) :
    EdgeLabeling.IsModEdgeColoring (fun _ : G.edgeSet ↦ a : G.EdgeLabeling α) k := by
  let C₀ : G.EdgeLabeling α := fun _ ↦ a
  change C₀.IsModEdgeColoring k
  intro c v ⟨u, hu⟩
  obtain ⟨hvu, hca⟩ := (labelGraph_adj v u).mp ((mem_neighborSet _ v u).mp hu)
  have hlg : C₀.labelGraph c = G := by
    ext x y
    rw [labelGraph_adj]
    exact ⟨fun ⟨hxy, _⟩ ↦ hxy, fun hxy ↦ ⟨hxy, hca⟩⟩
  rw [hlg]
  exact hG v ⟨u, hvu⟩

end Basic

end EdgeLabeling

section ColorableAndIndex

variable {V W : Type*}

/-- A simple graph `G` is *`1 mod k` `n`-edge-colorable* if it admits a `1 mod k` edge coloring
with color palette `Fin n`. -/
def IsModEdgeColorable (G : SimpleGraph V) (k n : ℕ) : Prop :=
  ∃ C : G.EdgeLabeling (Fin n), C.IsModEdgeColoring k

/-- Definitional expansion of `SimpleGraph.IsModEdgeColorable`. -/
lemma isModEdgeColorable_def (G : SimpleGraph V) (k n : ℕ) :
    G.IsModEdgeColorable k n ↔ ∃ C : G.EdgeLabeling (Fin n), C.IsModEdgeColoring k :=
  Iff.rfl

/-- Logical characterization of `SimpleGraph.IsModEdgeColorable`. -/
@[simp, grind =]
theorem isModEdgeColorable_iff {G : SimpleGraph V} {k n : ℕ} :
    G.IsModEdgeColorable k n ↔ ∃ C : G.EdgeLabeling (Fin n), C.IsModEdgeColoring k :=
  Iff.rfl

/-- Increasing the color budget preserves `IsModEdgeColorable`. -/
theorem IsModEdgeColorable.mono_colors {G : SimpleGraph V} {k m n : ℕ}
    (h : G.IsModEdgeColorable k m) (hmn : m ≤ n) : G.IsModEdgeColorable k n :=
  let ⟨C, hC⟩ := h
  ⟨C.compRight (Fin.castLE hmn), hC.compRight_of_injective (Fin.castLE_injective hmn)⟩

/-- Graph isomorphisms preserve and reflect `IsModEdgeColorable`. -/
theorem Iso.isModEdgeColorable_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {k n : ℕ} : G.IsModEdgeColorable k n ↔ H.IsModEdgeColorable k n :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨C.pullback φ.symm.toHom, hC.pullback_of_iso φ.symm⟩,
    fun ⟨C, hC⟩ ↦ ⟨C.pullback φ.toHom, hC.pullback_of_iso φ⟩⟩

/-- Proper `n`-colorability of `G.lineGraph` implies `1 mod k` `n`-edge-colorability of `G`. -/
theorem isModEdgeColorable_of_colorable_lineGraph {G : SimpleGraph V} {n : ℕ}
    (h : G.lineGraph.Colorable n) (k : ℕ) : G.IsModEdgeColorable k n := by
  obtain ⟨C, hC⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.mp h
  exact ⟨C, EdgeLabeling.isModEdgeColoring_of_isProperEdgeColoring hC k⟩

/-- The edgeless graph `⊥` is `1 mod k` `0`-edge-colorable. -/
theorem isModEdgeColorable_bot (k : ℕ) : (⊥ : SimpleGraph V).IsModEdgeColorable k 0 :=
  ⟨fun e ↦ False.elim (by simpa using e.2), EdgeLabeling.isModEdgeColoring_bot _ k⟩

/-- By Vizing's theorem, every finite simple graph is `1 mod k` `(G.maxDegree + 1)`-edge-colorable.
-/
theorem isModEdgeColorable_maxDegree_add_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : G.IsModEdgeColorable k (G.maxDegree + 1) :=
  isModEdgeColorable_of_colorable_lineGraph G.colorable_lineGraph_maxDegree_add_one k

/-- Any finite simple graph is `1 mod k` `#G.edgeFinset`-edge-colorable (giving each edge its own
color). -/
theorem isModEdgeColorable_card_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : G.IsModEdgeColorable k #G.edgeFinset := by
  let e : G.edgeSet ≃ Fin #G.edgeFinset :=
    Fintype.equivFinOfCardEq (by simp [edgeFinset_card])
  exact ⟨(fun x ↦ e x : G.EdgeLabeling (Fin #G.edgeFinset)),
    EdgeLabeling.isModEdgeColoring_of_isProperEdgeColoring
      (fun _ _ hadj hcol ↦ hadj.ne (e.injective hcol)) k⟩

/-- Every simple graph on a finite vertex type admits a `1 mod k` edge coloring with finitely many
colors. -/
theorem exists_isModEdgeColorable_of_finite [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ∃ n : ℕ, G.IsModEdgeColorable k n := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact ⟨#G.edgeFinset, G.isModEdgeColorable_card_edgeFinset k⟩

private lemma mem_edgeSet_sdiff {G H : SimpleGraph V} {e : Sym2 V} :
    e ∈ (G \ H).edgeSet ↔ e ∈ G.edgeSet ∧ e ∉ H.edgeSet := by
  induction e using Sym2.inductionOn with
  | _ x y => simp only [mem_edgeSet, sdiff_adj]

/-- **Disjoint-palette edge-coloring union**: if `H ≤ G`, `H` is `1 mod k` `n₁`-edge-colorable,
and `G \ H` is `1 mod k` `n₂`-edge-colorable, then `G` is `1 mod k` `(n₁ + n₂)`-edge-colorable. -/
theorem isModEdgeColorable_of_sdiff {H G : SimpleGraph V} {k n₁ n₂ : ℕ} (hHG : H ≤ G)
    (hH : H.IsModEdgeColorable k n₁) (hdiff : (G \ H).IsModEdgeColorable k n₂) :
    G.IsModEdgeColorable k (n₁ + n₂) := by
  classical
  obtain ⟨C₁, hC₁⟩ := hH
  obtain ⟨C₂, hC₂⟩ := hdiff
  let C : G.EdgeLabeling (Fin n₁ ⊕ Fin n₂) := fun e ↦
    if h : e.1 ∈ H.edgeSet then Sum.inl (C₁ ⟨e.1, h⟩)
    else Sum.inr (C₂ ⟨e.1, mem_edgeSet_sdiff.mpr ⟨e.2, h⟩⟩)
  have hC : C.IsModEdgeColoring k := by
    intro c v ⟨u, hu⟩
    cases c with
    | inl a =>
      have hlg : C.labelGraph (Sum.inl a) = C₁.labelGraph a := by
        ext x y
        rw [EdgeLabeling.labelGraph_adj, EdgeLabeling.labelGraph_adj]
        dsimp only [C]
        split_ifs with hxyH
        · exact ⟨fun ⟨_, ha⟩ ↦ ⟨hxyH, Sum.inl.inj ha⟩,
            fun ⟨_, ha⟩ ↦ ⟨hHG hxyH, congrArg Sum.inl ha⟩⟩
        · exact ⟨fun ⟨_, hbad⟩ ↦ hbad.elim, fun ⟨h1, _⟩ ↦ (hxyH h1).elim⟩
      rw [hlg]
      exact hC₁ a v ⟨u, hlg ▸ hu⟩
    | inr b =>
      have hlg : C.labelGraph (Sum.inr b) = C₂.labelGraph b := by
        ext x y
        rw [EdgeLabeling.labelGraph_adj, EdgeLabeling.labelGraph_adj]
        dsimp only [C]
        split_ifs with hxyH
        · exact ⟨fun ⟨_, hbad⟩ ↦ hbad.elim, fun ⟨hdiff', _⟩ ↦ (hdiff'.2 hxyH).elim⟩
        · exact ⟨fun ⟨hxyG, hb⟩ ↦ ⟨⟨hxyG, hxyH⟩, Sum.inr.inj hb⟩,
            fun ⟨hdiff', hb⟩ ↦ ⟨hdiff'.1, congrArg Sum.inr hb⟩⟩
      rw [hlg]
      exact hC₂ b v ⟨u, hlg ▸ hu⟩
  exact ⟨C.compRight finSumFinEquiv, hC.compRight_of_injective finSumFinEquiv.injective⟩

/-- **Single-color subgraph absorption**: if `H ≤ G` has all active degrees congruent to `1` modulo
`k` and `G \ H` is `1 mod k` `n`-edge-colorable, then `G` is `1 mod k` `(n + 1)`-edge-colorable.
-/
theorem isModEdgeColorable_add_one_of_forall_modEq_one {H G : SimpleGraph V} {k n : ℕ}
    (hHG : H ≤ G)
    (hH : ∀ v : V, (H.neighborSet v).Nonempty →
      (H.neighborSet v).Finite ∧ (H.neighborSet v).ncard ≡ 1 [MOD k])
    (hdiff : (G \ H).IsModEdgeColorable k n) :
    G.IsModEdgeColorable k (n + 1) := by
  have h1 : H.IsModEdgeColorable k 1 :=
    ⟨fun _ ↦ (0 : Fin 1), EdgeLabeling.isModEdgeColoring_const_of_degree_modEq_one hH⟩
  rw [Nat.add_comm]
  exact isModEdgeColorable_of_sdiff hHG h1 hdiff

/-- The *mod `k` edge-chromatic index* $\chi'_k(G) \in \mathbb{N} \cup \{\infty\}$ of a simple
graph `G`: the infimum of all `n : ℕ` for which `G` admits a `1 mod k` edge coloring with palette
`Fin n`. -/
noncomputable def modEdgeChromaticIndex (G : SimpleGraph V) (k : ℕ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : G.IsModEdgeColorable k n), (n : ℕ∞)

/-- Definitional expansion of `SimpleGraph.modEdgeChromaticIndex`. -/
lemma modEdgeChromaticIndex_def (G : SimpleGraph V) (k : ℕ) :
    G.modEdgeChromaticIndex k = ⨅ (n : ℕ) (_ : G.IsModEdgeColorable k n), (n : ℕ∞) :=
  rfl

/-- Any `1 mod k` `n`-edge-coloring witnesses `G.modEdgeChromaticIndex k ≤ n`. -/
theorem IsModEdgeColorable.modEdgeChromaticIndex_le {G : SimpleGraph V} {k n : ℕ}
    (h : G.IsModEdgeColorable k n) : G.modEdgeChromaticIndex k ≤ n := by
  rw [modEdgeChromaticIndex_def]
  exact iInf₂_le n h

/-- Upper-bound threshold characterization: `G.modEdgeChromaticIndex k ≤ n` holds if and only if
`G` is `1 mod k` `n`-edge-colorable. -/
theorem modEdgeChromaticIndex_le_iff {G : SimpleGraph V} {k n : ℕ} :
    G.modEdgeChromaticIndex k ≤ n ↔ G.IsModEdgeColorable k n := by
  refine ⟨fun h ↦ ?_, IsModEdgeColorable.modEdgeChromaticIndex_le⟩
  have hex : ∃ m : ℕ, G.IsModEdgeColorable k m := by
    by_contra hnone
    push Not at hnone
    have htop : G.modEdgeChromaticIndex k = ⊤ := by
      rw [modEdgeChromaticIndex_def]
      exact le_antisymm le_top (le_iInf₂ fun m hm ↦ (hnone m hm).elim)
    rw [htop] at h
    exact ENat.natCast_ne_top n (top_le_iff.mp h)
  have hne : ({m : ℕ | G.IsModEdgeColorable k m} : Set ℕ).Nonempty := hex
  have hs : G.modEdgeChromaticIndex k = sInf {m : ℕ | G.IsModEdgeColorable k m} := by
    rw [ENat.natCast_sInf hne, modEdgeChromaticIndex_def]
    simp only [Set.mem_ofPred_eq]
  rw [hs, Nat.cast_le] at h
  exact (Nat.sInf_mem hne).mono_colors h

/-- Lower-bound characterization of `SimpleGraph.modEdgeChromaticIndex`. -/
theorem le_modEdgeChromaticIndex_iff {G : SimpleGraph V} {k n : ℕ} :
    (n : ℕ∞) ≤ G.modEdgeChromaticIndex k ↔ ∀ m < n, ¬ G.IsModEdgeColorable k m := by
  refine ⟨fun h m hm hcol ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h.trans hcol.modEdgeChromaticIndex_le
    norm_cast at h1
    omega
  · by_contra hlt
    push Not at hlt
    obtain ⟨m, hm_eq, hm_lt⟩ : ∃ m : ℕ, (m : ℕ∞) = G.modEdgeChromaticIndex k ∧ m < n := by
      have hne : G.modEdgeChromaticIndex k ≠ ⊤ := (hlt.trans_le le_top).ne
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
      refine ⟨m, hm, ?_⟩
      rw [← hm] at hlt
      exact_mod_cast hlt
    exact h m hm_lt (modEdgeChromaticIndex_le_iff.mp hm_eq.ge)

/-- Exact natural-number evaluation criterion for `SimpleGraph.modEdgeChromaticIndex`. -/
theorem modEdgeChromaticIndex_eq_iff {G : SimpleGraph V} {k n : ℕ} :
    G.modEdgeChromaticIndex k = n ↔
      G.IsModEdgeColorable k n ∧ ∀ m < n, ¬ G.IsModEdgeColorable k m := by
  rw [le_antisymm_iff, modEdgeChromaticIndex_le_iff, le_modEdgeChromaticIndex_iff]

/-- Graph isomorphisms preserve `SimpleGraph.modEdgeChromaticIndex`. -/
theorem Iso.modEdgeChromaticIndex_eq {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (k : ℕ) : G.modEdgeChromaticIndex k = H.modEdgeChromaticIndex k := by
  simp only [modEdgeChromaticIndex_def, φ.isModEdgeColorable_iff]

/-- The edgeless graph `⊥` has mod `k` edge-chromatic index `0`. -/
@[simp]
theorem modEdgeChromaticIndex_bot (k : ℕ) : (⊥ : SimpleGraph V).modEdgeChromaticIndex k = 0 :=
  le_antisymm (by simpa using (isModEdgeColorable_bot (V := V) k).modEdgeChromaticIndex_le)
    bot_le

/-- The mod `k` edge-chromatic index is bounded above by the ordinary chromatic index
`G.lineGraph.chromaticNumber`. -/
theorem modEdgeChromaticIndex_le_chromaticNumber_lineGraph (G : SimpleGraph V) (k : ℕ) :
    G.modEdgeChromaticIndex k ≤ G.lineGraph.chromaticNumber := by
  by_cases htop : G.lineGraph.chromaticNumber = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hn]
    have hcol : G.lineGraph.Colorable n := chromaticNumber_le_iff_colorable.mp hn.symm.le
    exact (isModEdgeColorable_of_colorable_lineGraph hcol k).modEdgeChromaticIndex_le

/-- By Vizing's theorem, every finite simple graph satisfies
`G.modEdgeChromaticIndex k ≤ G.maxDegree + 1`. -/
theorem modEdgeChromaticIndex_le_maxDegree_add_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    G.modEdgeChromaticIndex k ≤ (G.maxDegree + 1 : ℕ) :=
  (G.isModEdgeColorable_maxDegree_add_one k).modEdgeChromaticIndex_le

/-- Disjoint-edge-set coloring bound: if `H ≤ G` has all active degrees `≡ 1 [MOD k]`, then
`G.modEdgeChromaticIndex k ≤ (G \ H).modEdgeChromaticIndex k + 1`. -/
theorem modEdgeChromaticIndex_le_add_one_of_sdiff {H G : SimpleGraph V} {k : ℕ} (hHG : H ≤ G)
    (hH : ∀ v : V, (H.neighborSet v).Nonempty →
      (H.neighborSet v).Finite ∧ (H.neighborSet v).ncard ≡ 1 [MOD k]) :
    G.modEdgeChromaticIndex k ≤ (G \ H).modEdgeChromaticIndex k + 1 := by
  by_cases htop : (G \ H).modEdgeChromaticIndex k = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hn]
    have hdiff : (G \ H).IsModEdgeColorable k n := modEdgeChromaticIndex_le_iff.mp hn.symm.le
    exact_mod_cast
      (isModEdgeColorable_add_one_of_forall_modEq_one hHG hH hdiff).modEdgeChromaticIndex_le

end ColorableAndIndex

section Conjecture

universe u

/-- **Botler–Colucci–Kohayakawa additive-constant conjecture** (*J. Graph Theory* 102 (2023),
197–200): the statement that there exists a universal constant `C : ℕ` such that every integer
`k ≥ 2` and every finite simple graph `G` satisfy `G.modEdgeChromaticIndex k ≤ k + C`. -/
def BotlerColucciKohayakawaConjecture : Prop :=
  ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.modEdgeChromaticIndex k ≤ ((k + C : ℕ) : ℕ∞)

/-- Definitional expansion of `SimpleGraph.BotlerColucciKohayakawaConjecture`. -/
lemma botlerColucciKohayakawaConjecture_def :
    BotlerColucciKohayakawaConjecture ↔
      ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.modEdgeChromaticIndex k ≤ ((k + C : ℕ) : ℕ∞) :=
  Iff.rfl

/-- Logical characterization of `SimpleGraph.BotlerColucciKohayakawaConjecture`. -/
@[simp, grind =]
theorem botlerColucciKohayakawaConjecture_iff :
    BotlerColucciKohayakawaConjecture ↔
      ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.modEdgeChromaticIndex k ≤ ((k + C : ℕ) : ℕ∞) :=
  Iff.rfl

/-- Universe-polymorphic characterization of `SimpleGraph.BotlerColucciKohayakawaConjecture` over
all finite vertex types `V : Type u`. -/
theorem botlerColucciKohayakawaConjecture_iff_forall_fintype :
    BotlerColucciKohayakawaConjecture ↔
      ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.modEdgeChromaticIndex k ≤ ((k + C : ℕ) : ℕ∞) := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun k hk V _ G ↦ ?_⟩, fun ⟨C, hC⟩ ↦ ⟨C, fun k hk n G ↦ ?_⟩⟩
  · let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    rw [(Iso.map e G).modEdgeChromaticIndex_eq k]
    exact hC k hk (Fintype.card V) (G.map e.toEmbedding)
  · rw [(Iso.map Equiv.ulift.{u}.symm G).modEdgeChromaticIndex_eq k]
    exact hC k hk (ULift.{u} (Fin n)) (G.map Equiv.ulift.{u}.symm.toEmbedding)

end Conjecture

section Witnesses

private lemma degree_labelGraph_le {V α : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableEq α] (C : G.EdgeLabeling α) (c : α) (v : V) :
    (C.labelGraph c).degree v ≤ G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card fun w hw ↦
    (mem_neighborFinset _ _ _).mpr (C.labelGraph_le ((mem_neighborFinset _ _ _).mp hw))

/-- On `K_2`, `χ'_k(K_2) = 1` for every modulus `k : ℕ`. -/
theorem modEdgeChromaticIndex_top_fin_two (k : ℕ) :
    (⊤ : SimpleGraph (Fin 2)).modEdgeChromaticIndex k = 1 := by
  refine modEdgeChromaticIndex_eq_iff.mpr ⟨?_, fun m hm ⟨C, _⟩ ↦ ?_⟩
  · refine ⟨fun _ ↦ 0, EdgeLabeling.isModEdgeColoring_const_of_degree_modEq_one fun v _ ↦ ?_⟩
    refine ⟨Set.toFinite _, ?_⟩
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
    have hdeg : (⊤ : SimpleGraph (Fin 2)).degree v = 1 := by fin_cases v <;> decide
    rw [hdeg]
  · have hm0 : m = 0 := by omega
    subst hm0
    exact Fin.elim0 (C ⟨s(0, 1), by decide⟩)

/-- On `K_3`, `χ'_k(K_3) = 3` for every `k ≥ 2`: three colors suffice by proper coloring, while
any `2`-coloring places two incident edges in the same color class, forcing degree `2 ≢ 1 [MOD k]`.
-/
theorem modEdgeChromaticIndex_top_fin_three {k : ℕ} (hk : 2 ≤ k) :
    (⊤ : SimpleGraph (Fin 3)).modEdgeChromaticIndex k = 3 := by
  refine modEdgeChromaticIndex_eq_iff.mpr ⟨?_, fun m hm ⟨C, hC⟩ ↦ ?_⟩
  · exact isModEdgeColorable_of_colorable_lineGraph
      (colorable_lineGraph_iff_exists_isProperEdgeColoring.mpr
        ⟨topFinThreeEdgeColoring, isProperEdgeColoring_topFinThree⟩) k
  · obtain ⟨C', hC'⟩ := IsModEdgeColorable.mono_colors ⟨C, hC⟩ (Nat.le_of_lt_succ hm)
    let e : Fin 3 → (⊤ : SimpleGraph (Fin 3)).edgeSet
      | 0 => ⟨s(1, 2), by decide⟩
      | 1 => ⟨s(0, 2), by decide⟩
      | 2 => ⟨s(0, 1), by decide⟩
    obtain ⟨i, j, hij, hceq⟩ := Fintype.exists_ne_map_eq_of_card_lt (C' ∘ e) (by decide :
      Fintype.card (Fin 2) < Fintype.card (Fin 3))
    let c : Fin 2 := C' (e i)
    have hex_v : ∃ v : Fin 3,
        v ∈ (e i).1 ∧ v ∈ (e j).1 ∧ (e i).1 ≠ (e j).1 := by
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact by decide
    obtain ⟨v, hvi, hvj, hij_edge⟩ := hex_v
    obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp hvi
    obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp hvj
    have hvw₁ : (C'.labelGraph c).Adj v w₁ := by
      have hadj : (⊤ : SimpleGraph (Fin 3)).Adj v w₁ := by
        have h := (e i).2
        rw [hw₁, mem_edgeSet] at h
        exact h
      refine (EdgeLabeling.labelGraph_adj v w₁).mpr ⟨hadj, ?_⟩
      change C' ⟨s(v, w₁), hadj⟩ = C' (e i)
      congr 1; exact Subtype.ext hw₁.symm
    have hvw₂ : (C'.labelGraph c).Adj v w₂ := by
      have hadj : (⊤ : SimpleGraph (Fin 3)).Adj v w₂ := by
        have h := (e j).2
        rw [hw₂, mem_edgeSet] at h
        exact h
      refine (EdgeLabeling.labelGraph_adj v w₂).mpr ⟨hadj, ?_⟩
      change C' ⟨s(v, w₂), hadj⟩ = C' (e i)
      exact (congrArg C' (Subtype.ext hw₂.symm)).trans hceq.symm
    have hw₁₂ : w₁ ≠ w₂ := fun heqw ↦ hij_edge (hw₁.trans (heqw ▸ hw₂.symm))
    have hdeg_ge : 2 ≤ (C'.labelGraph c).degree v := by
      rw [← card_neighborFinset_eq_degree]
      refine (Finset.card_pair hw₁₂).symm.le.trans (Finset.card_le_card fun x hx ↦ ?_)
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (mem_neighborFinset _ _ _).mpr hvw₁
      · rw [Finset.mem_singleton.mp hx']
        exact (mem_neighborFinset _ _ _).mpr hvw₂
    have hdeg_le : (C'.labelGraph c).degree v ≤ 2 := by
      have hsub := degree_labelGraph_le C' c v
      have htop2 : (⊤ : SimpleGraph (Fin 3)).degree v = 2 := by
        fin_cases v <;> decide
      omega
    have hdeg_eq : (C'.labelGraph c).degree v = 2 := le_antisymm hdeg_le hdeg_ge
    have hmod := (EdgeLabeling.isModEdgeColoring_iff_degree.mp hC') c v (by omega)
    rw [hdeg_eq, Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < k)] at hmod
    rcases eq_or_lt_of_le hk with rfl | hk3
    · omega
    · rw [Nat.mod_eq_of_lt hk3] at hmod
      omega

/-- Exact value on the `k`-leaf star graph: `χ'_k(K_{1,k}) = k` for `k ≥ 2`. -/
theorem modEdgeChromaticIndex_starGraph {k : ℕ} (hk : 2 ≤ k) :
    (starGraph (0 : Fin (k + 1))).modEdgeChromaticIndex k = k := by
  let G := starGraph (0 : Fin (k + 1))
  refine modEdgeChromaticIndex_eq_iff.mpr ⟨?_, fun m hm ⟨C, hC⟩ ↦ ?_⟩
  · have hcol : G.lineGraph.Colorable k := by
      rw [colorable_lineGraph_iff_exists_isProperEdgeColoring]
      let f : ∀ x y : Fin (k + 1), G.Adj x y → Fin k := fun x y h ↦
        if hx0 : x = 0 then ⟨y.val - 1, by
          have hy0 : y ≠ 0 := hx0 ▸ (starGraph_adj.mp h).1.symm
          have hypos : 0 < y.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hy0)
          omega⟩
        else ⟨x.val - 1, by
          have hxpos : 0 < x.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hx0)
          omega⟩
      have hf_symm : ∀ x y (h : G.Adj x y), f y x h.symm = f x y h := by
        intro x y h
        simp only [f]
        rcases (starGraph_adj.mp h).2 with rfl | rfl
        · have hy : y ≠ 0 := (starGraph_adj.mp h).1.symm
          simp [hy]
        · have hx : x ≠ 0 := (starGraph_adj.mp h).1
          simp [hx]
      refine ⟨EdgeLabeling.mk f hf_symm, ?_⟩
      rw [isProperEdgeColoring_iff_forall_adj]
      intro v w₁ w₂ h₁ h₂ hcol
      simp only [f] at hcol
      rcases (starGraph_adj.mp h₁).2 with rfl | hw₁0
      · have hw₁ : w₁ ≠ 0 := (starGraph_adj.mp h₁).1.symm
        have hw₂ : w₂ ≠ 0 := (starGraph_adj.mp h₂).1.symm
        change f 0 w₁ h₁ = f 0 w₂ h₂ at hcol
        dsimp only [f] at hcol
        split_ifs at hcol with hv0
        · have hv1 : w₁.val - 1 = w₂.val - 1 := congrArg Fin.val hcol
          have hpos₁ : 0 < w₁.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hw₁)
          have hpos₂ : 0 < w₂.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hw₂)
          exact Fin.ext (by omega)
        · exact (hv0 rfl).elim
      · have hw₂0 : w₂ = 0 :=
          ((starGraph_adj.mp h₂).2).resolve_left (hw₁0 ▸ (starGraph_adj.mp h₁).1)
        exact hw₁0.trans hw₂0.symm
    exact isModEdgeColorable_of_colorable_lineGraph hcol k
  · let edgeOf : Fin k → G.edgeSet := fun i ↦
      ⟨s(0, i.succ), (starGraph_adj.mpr ⟨(Fin.succ_ne_zero i).symm, Or.inl rfl⟩)⟩
    have hlt : Fintype.card (Fin m) < Fintype.card (Fin k) := by simpa using hm
    obtain ⟨i, j, hij, hceq⟩ := Fintype.exists_ne_map_eq_of_card_lt (C ∘ edgeOf) hlt
    set c : Fin m := C (edgeOf i)
    have hadj_i : (C.labelGraph c).Adj 0 i.succ :=
      (EdgeLabeling.labelGraph_adj 0 i.succ).mpr ⟨(edgeOf i).2, rfl⟩
    have hadj_j : (C.labelGraph c).Adj 0 j.succ :=
      (EdgeLabeling.labelGraph_adj 0 j.succ).mpr ⟨(edgeOf j).2, hceq.symm⟩
    have hmod := (EdgeLabeling.isModEdgeColoring_iff_degree.mp hC) c 0
      (Nat.pos_iff_ne_zero.mp ((degree_pos_iff_exists_adj (C.labelGraph c) 0).mpr
        ⟨i.succ, hadj_i⟩))
    have hdeg_ge : 2 ≤ (C.labelGraph c).degree 0 := by
      rw [← card_neighborFinset_eq_degree]
      refine (Finset.card_pair (Fin.succ_injective k |>.ne hij)).symm.le.trans
        (Finset.card_le_card fun x hx ↦ ?_)
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (mem_neighborFinset _ _ _).mpr hadj_i
      · rw [Finset.mem_singleton.mp hx']
        exact (mem_neighborFinset _ _ _).mpr hadj_j
    have hdeg_le : (C.labelGraph c).degree 0 ≤ k := by
      have hsub := degree_labelGraph_le C c 0
      rwa [degree_starGraph_center, Fintype.card_fin, Nat.add_sub_cancel] at hsub
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < k)] at hmod
    rcases eq_or_lt_of_le hdeg_le with hkeq | hklt
    · rw [hkeq, Nat.mod_self] at hmod; omega
    · rw [Nat.mod_eq_of_lt hklt] at hmod; omega

/-- Adding one more leaf drops the mod `k` chromatic index to `1`: `χ'_k(K_{1, k + 1}) = 1` for
`k ≥ 2`, since every leaf has degree `1` and the center has degree `k + 1 ≡ 1 [MOD k]`. -/
theorem modEdgeChromaticIndex_starGraph_succ {k : ℕ} (hk : 2 ≤ k) :
    (starGraph (0 : Fin (k + 2))).modEdgeChromaticIndex k = 1 := by
  let G := starGraph (0 : Fin (k + 2))
  refine modEdgeChromaticIndex_eq_iff.mpr ⟨?_, fun m hm ⟨C, _⟩ ↦ ?_⟩
  · refine ⟨fun _ ↦ 0, EdgeLabeling.isModEdgeColoring_const_of_degree_modEq_one fun v _ ↦ ?_⟩
    refine ⟨Set.toFinite _, ?_⟩
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
    by_cases hv : v = 0
    · subst hv
      rw [degree_starGraph_center, Fintype.card_fin, show k + 2 - 1 = k + 1 by omega]
      rw [Nat.ModEq, Nat.add_mod_left]
    · rw [degree_starGraph_of_ne_center hv]
  · have hm0 : m = 0 := by omega
    subst hm0
    exact Fin.elim0 (C ⟨s(0, 1), starGraph_adj.mpr ⟨fun h ↦ by
      have := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2)] at this, Or.inl rfl⟩⟩)

/-- **Subgraph non-monotonicity of `modEdgeChromaticIndex`**: `K_{1, k}` embeds as an induced
subgraph of `K_{1, k + 1}` via `Fin.castSucc`, yet for `k ≥ 2` we have
`χ'_k(K_{1, k + 1}) = 1 < k = χ'_k(K_{1, k})`. -/
theorem not_mono_modEdgeChromaticIndex {k : ℕ} (hk : 2 ≤ k) :
    ∃ (f : starGraph (0 : Fin (k + 1)) ↪g starGraph (0 : Fin (k + 2))),
      f (0 : Fin (k + 1)) = 0 ∧
        (starGraph (0 : Fin (k + 2))).modEdgeChromaticIndex k <
          (starGraph (0 : Fin (k + 1))).modEdgeChromaticIndex k := by
  refine ⟨⟨Fin.castSuccEmb, fun {a b} ↦ ?_⟩, rfl, ?_⟩
  · simp [starGraph_adj, Fin.castSucc_eq_zero_iff]
  · rw [modEdgeChromaticIndex_starGraph hk, modEdgeChromaticIndex_starGraph_succ hk]
    exact_mod_cast (by omega : 1 < k)

end Witnesses

end SimpleGraph
