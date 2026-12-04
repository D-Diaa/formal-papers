module

public import PaperLib.Combinatorics.SimpleGraph.CliqueCover
public import PaperLib.NumberTheory.PseudoCographsPolar.PolarGraph

import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic

/-!
# Induced Stars and Claw Numbers of Simple Graphs

This module develops induced stars (`PaperLib.Combinatorics.IntervalGraph.HasInducedStar`) and the
claw number (`PaperLib.Combinatorics.IntervalGraph.clawNumber`, the maximum $v \ge 0$ such that
$K_{1,v}$ embeds as an induced subgraph) on canonical `SimpleGraph` carriers, together with
hereditary monotonicity, disconnected-union bounds, independence and clique-cover upper bounds,
the cluster-graph characterization $\psi(G) \le 1$, and exact evaluation on complete bipartite
stars $K_{1,w}$.

## Main declarations

- **Induced stars**: `PaperLib.Combinatorics.IntervalGraph.HasInducedStar`,
  `PaperLib.Combinatorics.IntervalGraph.hasInducedStar_def`,
  `PaperLib.Combinatorics.IntervalGraph.hasInducedStar_iff`,
  `PaperLib.Combinatorics.IntervalGraph.HasInducedStar.mono`,
  `PaperLib.Combinatorics.IntervalGraph.hasInducedStar_zero`,
  `PaperLib.Combinatorics.IntervalGraph.Embedding.hasInducedStar`,
  `PaperLib.Combinatorics.IntervalGraph.Iso.hasInducedStar_iff`.
- **Claw number & characterizations**: `PaperLib.Combinatorics.IntervalGraph.clawNumber`,
  `PaperLib.Combinatorics.IntervalGraph.clawNumber_def`,
  `PaperLib.Combinatorics.IntervalGraph.clawNumber_le_iff`,
  `PaperLib.Combinatorics.IntervalGraph.clawNumber_le_iff_not_hasInducedStar`,
  `PaperLib.Combinatorics.IntervalGraph.hasInducedStar_le_clawNumber`,
  `PaperLib.Combinatorics.IntervalGraph.clawNumber_eq_zero_iff`,
  `PaperLib.Combinatorics.IntervalGraph.clawNumber_bot`.
- **Hereditary & union bounds**:
  `PaperLib.Combinatorics.IntervalGraph.clawNumber_le_of_embedding`,
  `PaperLib.Combinatorics.IntervalGraph.Iso.clawNumber_eq`,
  `PaperLib.Combinatorics.IntervalGraph.clawNumber_induce_le`,
  `PaperLib.Combinatorics.IntervalGraph.clawNumber_induce_iUnion_le`.
- **Structural bounds & witnesses**:
  `PaperLib.Combinatorics.IntervalGraph.clawNumber_le_card_sub_one`,
  `PaperLib.Combinatorics.IntervalGraph.clawNumber_le_indepNum`,
  `PaperLib.Combinatorics.IntervalGraph.clawNumber_le_of_isCliqueCoverable`,
  `PaperLib.Combinatorics.IntervalGraph.clawNumber_le_one_iff_isClusterGraph`,
  `PaperLib.Combinatorics.IntervalGraph.clawNumber_completeBipartiteGraph_unit`.
-/

public section

namespace PaperLib.Combinatorics.IntervalGraph

open _root_.SimpleGraph

section InducedStars

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` contains an **induced star $K_{1,v}$** (`HasInducedStar G v`) if there exist
a center vertex `c : V` and a `v`-element finite set `s : Finset V` of neighbors of `c` that form an
independent set in `G`. -/
@[expose]
def HasInducedStar (G : SimpleGraph V) (v : ℕ) : Prop :=
  ∃ (c : V) (s : Finset V),
    (s : Set V) ⊆ G.neighborSet c ∧ G.IsIndepSet (s : Set V) ∧ s.card = v

/-- Definitional expansion of `PaperLib.Combinatorics.IntervalGraph.HasInducedStar`. -/
lemma hasInducedStar_def (G : SimpleGraph V) (v : ℕ) :
    HasInducedStar G v =
      (∃ (c : V) (s : Finset V),
        (s : Set V) ⊆ G.neighborSet c ∧ G.IsIndepSet (s : Set V) ∧ s.card = v) := rfl

@[grind =]
theorem hasInducedStar_iff {v : ℕ} :
    HasInducedStar G v ↔
      ∃ (c : V) (s : Finset V),
        (s : Set V) ⊆ G.neighborSet c ∧ G.IsIndepSet (s : Set V) ∧ s.card = v := Iff.rfl

/-- Downward monotonicity of `HasInducedStar`: if `G` contains an induced $K_{1,v_2}$ and
`v₁ ≤ v₂`, then `G` contains an induced $K_{1,v_1}$. -/
theorem HasInducedStar.mono {v₁ v₂ : ℕ} (h : HasInducedStar G v₂) (hle : v₁ ≤ v₂) :
    HasInducedStar G v₁ := by
  obtain ⟨c, s, hsub, hind, rfl⟩ := h
  obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq hle
  have ht_coe : (t : Set V) ⊆ (s : Set V) := Finset.coe_subset.mpr hts
  exact ⟨c, t, ht_coe.trans hsub, fun x hx y hy hne ↦ hind (ht_coe hx) (ht_coe hy) hne, hcard⟩

/-- Every graph on a nonempty vertex type contains an induced $K_{1,0}$. -/
theorem hasInducedStar_zero [Nonempty V] (G : SimpleGraph V) : HasInducedStar G 0 := by
  obtain ⟨c⟩ := ‹Nonempty V›
  exact ⟨c, ∅, by simp, by simp, rfl⟩

/-- Pushing an induced star forward along an induced graph embedding `f : G ↪g H`. -/
theorem Embedding.hasInducedStar (f : G ↪g H) {v : ℕ} (h : HasInducedStar G v) :
    HasInducedStar H v := by
  classical
  obtain ⟨c, s, hsub, hind, hcard⟩ := h
  refine ⟨f c, s.image f, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨x, hxs, rfl⟩
    exact f.map_adj_iff.mpr (hsub (Finset.mem_coe.mpr hxs))
  · intro y₁ hy₁ y₂ hy₂ hne hadj
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₁) with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₂) with ⟨x₂, hx₂, rfl⟩
    exact hind (Finset.mem_coe.mpr hx₁) (Finset.mem_coe.mpr hx₂)
      (fun h ↦ hne (congrArg f h)) (f.map_adj_iff.mp hadj)
  · rw [Finset.card_image_of_injective _ f.injective, hcard]

/-- Graph isomorphisms preserve `HasInducedStar`. -/
theorem Iso.hasInducedStar_iff (e : G ≃g H) {v : ℕ} :
    HasInducedStar G v ↔ HasInducedStar H v :=
  ⟨Embedding.hasInducedStar e.toEmbedding, Embedding.hasInducedStar e.symm.toEmbedding⟩

end InducedStars

section ClawNumber

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The **claw number** $\psi(G)$ of a simple graph `G`: the largest `v : ℕ` such that `G` contains
an induced star $K_{1,v}$ (`HasInducedStar G v`). -/
@[expose]
noncomputable def clawNumber (G : SimpleGraph V) : ℕ :=
  sSup {v : ℕ | HasInducedStar G v}

/-- Definitional expansion of `PaperLib.Combinatorics.IntervalGraph.clawNumber`. -/
lemma clawNumber_def (G : SimpleGraph V) :
    clawNumber G = sSup {v : ℕ | HasInducedStar G v} := rfl

private lemma bddAbove_hasInducedStar [Finite V] (G : SimpleGraph V) :
    BddAbove {v : ℕ | HasInducedStar G v} := by
  have := Fintype.ofFinite V
  refine ⟨Fintype.card V, ?_⟩
  rintro v ⟨_, s, _, _, rfl⟩
  exact s.card_le_univ

/-- On a finite vertex type, `clawNumber G ≤ w` holds iff every independent set of neighbors of any
vertex `c` has cardinality at most `w`. -/
theorem clawNumber_le_iff [Finite V] {G : SimpleGraph V} {w : ℕ} :
    clawNumber G ≤ w ↔
      ∀ (c : V) (s : Finset V),
        (s : Set V) ⊆ G.neighborSet c → G.IsIndepSet (s : Set V) → s.card ≤ w := by
  by_cases hV : Nonempty V
  · have hne : {v : ℕ | HasInducedStar G v}.Nonempty := ⟨0, hasInducedStar_zero G⟩
    rw [clawNumber_def, csSup_le_iff (bddAbove_hasInducedStar G) hne]
    constructor
    · intro h c s hsub hind
      exact h s.card ⟨c, s, hsub, hind, rfl⟩
    · rintro h v ⟨c, s, hsub, hind, rfl⟩
      exact h c s hsub hind
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have hemp : {v : ℕ | HasInducedStar G v} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨c, _⟩
      exact IsEmpty.false c
    rw [clawNumber_def, hemp]
    simp only [csSup_empty, bot_eq_zero]
    exact ⟨fun _ c ↦ IsEmpty.elim ‹IsEmpty V› c, fun _ ↦ Nat.zero_le w⟩

/-- On a finite vertex type, `clawNumber G ≤ w` holds iff `G` does not contain an induced star
$K_{1,w+1}$. -/
theorem clawNumber_le_iff_not_hasInducedStar [Finite V] {G : SimpleGraph V} {w : ℕ} :
    clawNumber G ≤ w ↔ ¬ HasInducedStar G (w + 1) := by
  rw [clawNumber_le_iff]
  constructor
  · rintro h ⟨c, s, hsub, hind, hcard⟩
    have hle := h c s hsub hind
    omega
  · intro hnot c s hsub hind
    by_contra hgt
    exact hnot (HasInducedStar.mono ⟨c, s, hsub, hind, rfl⟩ (by omega))

/-- Every induced star $K_{1,v}$ in a finite graph `G` gives the lower bound `v ≤ clawNumber G`. -/
theorem hasInducedStar_le_clawNumber [Finite V] {G : SimpleGraph V} {v : ℕ}
    (h : HasInducedStar G v) : v ≤ clawNumber G :=
  le_csSup (bddAbove_hasInducedStar G) h

/-- A finite graph has claw number `0` if and only if it is the edgeless graph `⊥`. -/
theorem clawNumber_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    clawNumber G = 0 ↔ G = ⊥ := by
  rw [← Nat.le_zero, clawNumber_le_iff]
  constructor
  · intro h
    ext u v
    simp only [bot_adj, iff_false]
    intro huv
    have hle := h u {v} (by simp [huv]) (by simp)
    simp at hle
  · rintro rfl c s hsub _
    have hs : s = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      exact hsub (Finset.mem_coe.mpr hx)
    simp [hs]

/-- The edgeless graph `⊥` on any finite vertex type has claw number `0`. -/
@[simp]
theorem clawNumber_bot [Finite V] : clawNumber (⊥ : SimpleGraph V) = 0 :=
  (clawNumber_eq_zero_iff ⊥).mpr rfl

/-- Hereditary monotonicity of `clawNumber` along induced graph embeddings `f : G ↪g H`. -/
theorem clawNumber_le_of_embedding [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) : clawNumber G ≤ clawNumber H := by
  have : Finite V := Finite.of_injective f f.injective
  rw [clawNumber_le_iff]
  intro c s hsub hind
  exact hasInducedStar_le_clawNumber (Embedding.hasInducedStar f ⟨c, s, hsub, hind, rfl⟩)

/-- Graph isomorphisms preserve the claw number. -/
theorem Iso.clawNumber_eq [Finite V] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    clawNumber G = clawNumber H := by
  have : Finite W := Finite.of_equiv V e.toEquiv
  exact le_antisymm (clawNumber_le_of_embedding e.toEmbedding)
    (clawNumber_le_of_embedding e.symm.toEmbedding)

/-- Induced subgraphs `G.induce s` have claw number at most `clawNumber G`. -/
theorem clawNumber_induce_le [Finite V] (G : SimpleGraph V) (s : Set V) :
    clawNumber (G.induce s) ≤ clawNumber G :=
  clawNumber_le_of_embedding (Embedding.induce s)

/-- If `(P i)_{i : ι}` is a family of subsets of `V` with no edges of `G` between distinct subsets
and every `G.induce (P i)` has claw number at most `v`, then `G.induce (⋃ i, P i)` has claw number
at most `v`. -/
theorem clawNumber_induce_iUnion_le [Finite V] {G : SimpleGraph V} {ι : Type*}
    {P : ι → Set V} {v : ℕ}
    (hno : ∀ i j, i ≠ j → ∀ u ∈ P i, ∀ w ∈ P j, ¬ G.Adj u w)
    (hcl : ∀ i, clawNumber (G.induce (P i)) ≤ v) :
    clawNumber (G.induce (⋃ i, P i)) ≤ v := by
  classical
  rw [clawNumber_le_iff]
  intro c s hsub hind
  obtain ⟨i₀, hc₀⟩ := Set.mem_iUnion.mp c.2
  have hs_mem : ∀ x ∈ s, x.1 ∈ P i₀ := by
    intro x hx
    by_contra hx_not
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp x.2
    have hij : i₀ ≠ j := fun h ↦ hx_not (h ▸ hxj)
    have hadj : G.Adj c.1 x.1 := hsub (Finset.mem_coe.mpr hx)
    exact hno i₀ j hij c.1 hc₀ x.1 hxj hadj
  let f : {x : ⋃ i, P i // x ∈ s} → P i₀ := fun x ↦ ⟨x.1.1, hs_mem x.1 x.2⟩
  have hf_inj : Function.Injective f := fun x y h ↦
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : P i₀ → V) h))
  let t : Finset (P i₀) := s.attach.image f
  have ht_sub : (t : Set (P i₀)) ⊆ (G.induce (P i₀)).neighborSet ⟨c.1, hc₀⟩ := by
    intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨⟨x, hxs⟩, _, rfl⟩
    exact hsub (Finset.mem_coe.mpr hxs)
  have ht_ind : (G.induce (P i₀)).IsIndepSet (t : Set (P i₀)) := by
    intro y₁ hy₁ y₂ hy₂ hne hadj
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₁) with ⟨⟨x₁, hx₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₂) with ⟨⟨x₂, hx₂⟩, _, rfl⟩
    have hx_ne : x₁ ≠ x₂ := fun h ↦ hne (by subst h; rfl)
    exact hind (Finset.mem_coe.mpr hx₁) (Finset.mem_coe.mpr hx₂) hx_ne hadj
  have ht_card : t.card = s.card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_attach]
  exact ht_card ▸ (clawNumber_le_iff.mp (hcl i₀) ⟨c.1, hc₀⟩ t ht_sub ht_ind)

/-- Every graph on a finite vertex type `V` has claw number at most `Fintype.card V - 1`. -/
theorem clawNumber_le_card_sub_one [Fintype V] (G : SimpleGraph V) :
    clawNumber G ≤ Fintype.card V - 1 := by
  classical
  rw [clawNumber_le_iff]
  intro c s hsub _
  have hc_notMem : c ∉ s := fun hc ↦ G.loopless.irrefl c (hsub (Finset.mem_coe.mpr hc))
  have hs_sub : s ⊆ Finset.univ.erase c := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hc_notMem (h ▸ hx), Finset.mem_univ x⟩
  exact (Finset.card_le_card hs_sub).trans (by simp [Finset.card_erase_of_mem])

/-- For every finite simple graph `G`, `clawNumber G ≤ G.indepNum` ($\psi(G) \le \alpha(G)$). -/
theorem clawNumber_le_indepNum [Finite V] (G : SimpleGraph V) :
    clawNumber G ≤ G.indepNum := by
  rw [clawNumber_le_iff]
  intro _ s _ hind
  exact hind.card_le_indepNum

/-- Every finite `k`-clique-coverable graph has claw number at most `k`. -/
theorem clawNumber_le_of_isCliqueCoverable [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : PaperLib.SimpleGraph.IsCliqueCoverable G k) : clawNumber G ≤ k :=
  (clawNumber_le_indepNum G).trans h.indepNum_le

/-- A finite simple graph `G` has claw number at most `1` if and only if it is a cluster graph
(`G.IsClusterGraph`, i.e., a disjoint union of cliques / induced-$P_3$-free). -/
theorem clawNumber_le_one_iff_isClusterGraph [Finite V] {G : SimpleGraph V} :
    clawNumber G ≤ 1 ↔ G.IsClusterGraph := by
  classical
  rw [clawNumber_le_iff_not_hasInducedStar, isClusterGraph_iff]
  constructor
  · intro hnot u v w huv hvw huw
    by_contra hnadj
    refine hnot ⟨v, {u, w}, ?_, ?_, Finset.card_pair huw⟩
    · intro x hx
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxw
      · exact huv.symm
      · rw [Finset.mem_singleton.mp hxw]; exact hvw
    · intro x hx y hy hne hadj
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxw <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hyw
      · exact hne rfl
      · rw [Finset.mem_singleton.mp hyw] at hadj; exact hnadj hadj
      · rw [Finset.mem_singleton.mp hxw] at hadj; exact hnadj hadj.symm
      · exact hne ((Finset.mem_singleton.mp hxw).trans (Finset.mem_singleton.mp hyw).symm)
  · rintro hcl ⟨c, s, hsub, hind, hcard⟩
    obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hcard
    have hcu : G.Adj c u := hsub (by simp)
    have hcw : G.Adj c w := hsub (by simp)
    exact hind (by simp) (by simp) huw (hcl hcu.symm hcw huw)

/-- Non-vacuity and sharpness witness: the star graph $K_{1,w}$
(`completeBipartiteGraph Unit (Fin w)`) has exact claw number `w`. -/
theorem clawNumber_completeBipartiteGraph_unit (w : ℕ) :
    clawNumber (completeBipartiteGraph Unit (Fin w)) = w := by
  refine le_antisymm ?_ ?_
  · rw [clawNumber_le_iff]
    rintro (u | i) s hsub hind
    · by_cases hw : w = 0
      · subst hw
        have hs : s = ∅ := by
          ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
          have hadj := hsub (Finset.mem_coe.mpr hx)
          rcases x with _ | j
          · simp [completeBipartiteGraph] at hadj
          · exact Fin.elim0 j
        simp [hs]
      · have hpos : 0 < w := Nat.pos_of_ne_zero hw
        let g : {x // x ∈ s} → Fin w := fun x ↦
          match h : x.1 with
          | Sum.inl _ => ⟨0, hpos⟩
          | Sum.inr j => j
        have hg_inj : Function.Injective g := by
          rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
          have hadj₁ := hsub (Finset.mem_coe.mpr hx₁)
          have hadj₂ := hsub (Finset.mem_coe.mpr hx₂)
          rcases x₁ with _ | j₁ <;> rcases x₂ with _ | j₂
          · simp [completeBipartiteGraph] at hadj₁
          · simp [completeBipartiteGraph] at hadj₁
          · simp [completeBipartiteGraph] at hadj₂
          · dsimp [g] at heq; exact Subtype.ext (congrArg Sum.inr heq)
        simpa using Fintype.card_le_of_injective g hg_inj
    · have hs_sub : (s : Set (Unit ⊕ Fin w)) ⊆ {Sum.inl ()} := by
        intro x hx
        have hadj := hsub hx
        rcases x with ⟨⟩ | j
        · rfl
        · simp [completeBipartiteGraph] at hadj
      have hcard_le : s.card ≤ ({Sum.inl ()} : Finset (Unit ⊕ Fin w)).card :=
        Finset.card_le_card (Finset.coe_subset.mp (by simpa using hs_sub))
      by_cases hw : w = 0
      · subst hw; exact Fin.elim0 i
      · simp only [Finset.card_singleton] at hcard_le; omega
  · let leaves : Finset (Unit ⊕ Fin w) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    refine hasInducedStar_le_clawNumber ⟨Sum.inl (), leaves, ?_, ?_, by simp [leaves]⟩
    · intro x hx
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨j, _, rfl⟩
      simp [completeBipartiteGraph]
    · intro x hx y hy _ hadj
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨j₁, _, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨j₂, _, rfl⟩
      simp [completeBipartiteGraph] at hadj

end ClawNumber

end PaperLib.Combinatorics.IntervalGraph
